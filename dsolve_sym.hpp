// dsolve_sym.hpp -- inline definitions of struct Engine members declared
// in symbolic.hpp (split phase 2, round 513).
// simplifyTree, symbolic dsolve1/dsolve2, iterated integrals, integral().
// Included by symbolic.hpp after the class definition; not a standalone header.
inline bool Engine::structZero(Id i, int depth) const {
    if (depth > 64) return false;
    const Node nd = t[i];
    switch (nd.op) {
        case Op::Const: return nd.v == 0.0L;
        case Op::Mul: return structZero(nd.a, depth + 1) || structZero(nd.b, depth + 1);
        case Op::Div: return structZero(nd.a, depth + 1);
        case Op::Neg: return structZero(nd.a, depth + 1);
        case Op::Add: case Op::Sub:
            return structZero(nd.a, depth + 1) && structZero(nd.b, depth + 1);
        case Op::PowI: return nd.n > 0 && structZero(nd.a, depth + 1);
        default: return false;
    }
}
inline bool Engine::hasNonFiniteConst(Id i, std::unordered_map<Id, char>& seen) const {
    if (!seen.emplace(i, 1).second) return false;
    const Node nd = t[i];
    if (nd.op == Op::Const) return !std::isfinite(static_cast<double>(nd.v));
    if (nd.op == Op::Param || nd.op == Op::Var || nd.op == Op::VarY ||
        nd.op == Op::VarYp || nd.op == Op::VarZ || nd.op == Op::VarU) return false;
    if (hasNonFiniteConst(nd.a, seen)) return true;
    if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
        nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
        nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min ||
        nd.op == Op::CGammaInc || nd.op == Op::SCHyp2F1)
        return hasNonFiniteConst(nd.b, seen);
    if (nd.op == Op::Int || nd.op == Op::Pw)
        return hasNonFiniteConst(nd.b, seen) || hasNonFiniteConst(nd.c, seen);
    return false;
}
// Fully bound (no x, no unbound parameter, no free y/z) yet
// non-finite at the bound values: e.g. F(lo) with ln|Q(lo)| when
// Q(lo) = 0 at a bound c = 0, where the integrand itself is
// removable ((x^3+2x)/(x^2+x) at 0). The closed form would give
// inf-inf = NaN; integral() falls back to quadrature instead.
inline bool Engine::boundNonFinite(Id e) {
    return !t[e].hasX && !hasUnboundParam(e) && !hasFreeYZ(e) &&
           !std::isfinite(evalL(e));
}
// A bound parameter value that breaks a rule's condition shows up
// as an x-free denominator evaluating to 0 (exp(a*x)/a at a=0,
// x^(a+1)/(a+1) at a=-1, a^x/ln(a) at a=1): fall back then.
inline bool Engine::hasZeroBoundDenom(Id i, std::unordered_map<Id, char>& seen) {
    if (!seen.emplace(i, 1).second) return false;
    const Node nd = t[i];
    if (nd.op == Op::Div && !t[nd.b].hasX && hasParam(nd.b) &&
        !hasUnboundParam(nd.b) && evalL(nd.b) == 0.0L)
        return true;
    if (nd.op == Op::Const || nd.op == Op::Param || nd.op == Op::Var ||
        nd.op == Op::VarY || nd.op == Op::VarYp || nd.op == Op::VarZ ||
        nd.op == Op::VarU) return false;
    if (hasZeroBoundDenom(nd.a, seen)) return true;
    if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
        nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
        nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min ||
        nd.op == Op::CGammaInc || nd.op == Op::SCHyp2F1)
        return hasZeroBoundDenom(nd.b, seen);
    if (nd.op == Op::Int || nd.op == Op::Pw)
        return hasZeroBoundDenom(nd.b, seen) || hasZeroBoundDenom(nd.c, seen);
    return false;
}

// Structural cleanup of a parameter-path result: rebuild through
// the folding constructors so substituted limits read cleanly
// (exp(a*0)/a -> 1/a, a*0+b -> b, -cos(b)/a subtracted -> +cos(b)/a,
// 0.5*b^2 -> b^2/2). Exact identities only; memoized for shared
// subtrees. Only used on antiderParam() results, never on the
// numeric antider() path.
inline Id Engine::simplifyTree(Id i, std::unordered_map<Id, Id>& memo) {
    if (auto it = memo.find(i); it != memo.end()) return it->second;
    const Node nd = t[i];
    Id r;
    switch (nd.op) {
        case Op::Const: case Op::Var: case Op::VarY: case Op::VarYp:
        case Op::VarZ: case Op::VarU: case Op::Param:
            r = i; break;
        case Op::Neg: {
            const Id a = simplifyTree(nd.a, memo);
            r = t[a].op == Op::Neg ? t[a].a : ng(a);
            break;
        }
        case Op::Add: {
            const Id a = simplifyTree(nd.a, memo), b = simplifyTree(nd.b, memo);
            if (t[b].op == Op::Neg) r = sub(a, t[b].a);
            else if (t[a].op == Op::Neg) r = sub(b, t[a].a);
            else r = add(a, b);
            break;
        }
        case Op::Sub: {
            const Id a = simplifyTree(nd.a, memo), b = simplifyTree(nd.b, memo);
            r = t[b].op == Op::Neg ? add(a, t[b].a) : sub(a, b);
            break;
        }
        case Op::Mul: {
            const Id a = simplifyTree(nd.a, memo), b = simplifyTree(nd.b, memo);
            if (t[a].op == Op::Const && t[a].v != 0.0L) {
                const long double inv = 1.0L / t[a].v;
                if (inv == std::floor(inv) && std::fabs(inv) > 1.0L && std::fabs(inv) <= 1e6L) {
                    r = dv(b, cst(inv));
                    break;
                }
                if (t[a].v == -1.0L) { r = ng(b); break; }
            }
            if (t[b].op == Op::Const && t[b].v == -1.0L) { r = ng(a); break; }
            // 4*(a*b) -> 4*a*b (reassociate constant into product)
            if (t[a].op == Op::Const && t[b].op == Op::Mul && t[t[b].a].op != Op::Const) {
                r = simplifyTree(mul(mul(a, t[b].a), t[b].b), memo);
                break;
            }
            // a*4 -> 4*a (constant first, part 4 Cramer forms)
            if (t[b].op == Op::Const && t[a].op != Op::Const && t[a].op != Op::Mul &&
                t[a].op != Op::Div && t[a].op != Op::Add && t[a].op != Op::Sub) {
                r = simplifyTree(mul(b, a), memo);
                break;
            }
            // (2*x)*(2*y) -> 4*x*y and a*(2*y) -> 2*a*y (partial
            // derivatives, multivariable part 1): pull constant
            // factors out of both sides / the right side. The
            // reassociation above then canonicalises const-first;
            // (2*x)*y is already canonical and is left alone, so
            // this cannot loop.
            if (t[a].op == Op::Mul && t[t[a].a].op == Op::Const &&
                t[b].op == Op::Mul && t[t[b].a].op == Op::Const) {
                r = simplifyTree(mul(cst(t[t[a].a].v * t[t[b].a].v),
                                     mul(t[a].b, t[b].b)), memo);
                break;
            }
            if (t[b].op == Op::Mul && t[t[b].a].op == Op::Const &&
                t[a].op != Op::Const &&
                !(t[a].op == Op::Mul && t[t[a].a].op == Op::Const)) {
                r = simplifyTree(mul(t[t[b].a].v == 1.0L ? cst(1.0L) : cst(t[t[b].a].v),
                                     mul(a, t[b].b)), memo);
                break;
            }
            if (t[b].op == Op::PowI && t[b].n == -1) { r = dv(a, t[b].a); break; }
            if (t[a].op == Op::PowI && t[a].n == -1) { r = dv(b, t[a].a); break; }
            if (t[a].op == Op::Neg && t[b].op == Op::Neg) r = mul(t[a].a, t[b].a);
            else if (t[a].op == Op::Neg) r = ng(mul(t[a].a, b));
            else if (t[b].op == Op::Neg) r = ng(mul(a, t[b].a));
            else r = mul(a, b);
            break;
        }
        case Op::Div: {
            const Id a = simplifyTree(nd.a, memo), b = simplifyTree(nd.b, memo);
            if (t[b].op == Op::Const && t[b].v == -1.0L) r = ng(a);
            else if (t[b].op == Op::Const && t[a].op == Op::Mul &&
                t[t[a].a].op == Op::Const)  // (2*x)/2 -> x, (2*a*x^2)/2 -> a*x^2
                r = simplifyTree(mul(cst(t[t[a].a].v / t[b].v), t[a].b), memo);
            else if (t[a].op == Op::Neg && t[b].op == Op::Neg) r = dv(t[a].a, t[b].a);
            else if (t[a].op == Op::Neg) r = ng(dv(t[a].a, b));
            else if (t[b].op == Op::Neg) r = ng(dv(a, t[b].a));
            else r = dv(a, b);
            break;
        }
        case Op::PowI: {
            const Id a = simplifyTree(nd.a, memo);
            // |u|^(even) = u^(even)
            r = t[a].op == Op::Abs && nd.n != 0 && nd.n % 2 == 0
                    ? ipw(t[a].a, nd.n) : ipw(a, nd.n);
            break;
        }
        case Op::Pow: {
            const Id a = simplifyTree(nd.a, memo), b = simplifyTree(nd.b, memo);
            // (u^2)^(1/2) = |u|
            r = t[b].op == Op::Const && t[b].v == 0.5L &&
                        t[a].op == Op::PowI && t[a].n == 2
                    ? simplifyTree(mk(Op::Abs, t[a].a), memo) : pw(a, b);
            break;
        }
        // Sign identities (part 22), exact wherever the original
        // is defined: sqrt(u^(2k)) = |u|^k, sqrt(u*u) = |u|,
        // sqrt(exp(u)) = exp(u/2), |-|u|| = |u|, |-u| = |u|,
        // |u^(even)| = u^(even), |exp/cosh/sqrt| drops the abs,
        // ln(exp(u)) = u, ln(u^(2k)) = 2k*ln|u| (domain u != 0
        // on both sides), cbrt(u^(3k)) = u^k.
        case Op::Sqrt: {
            const Id a = simplifyTree(nd.a, memo);
            if (t[a].op == Op::PowI && t[a].n != 0 && t[a].n % 2 == 0)
                r = simplifyTree(ipw(mk(Op::Abs, t[a].a), t[a].n / 2), memo);
            else if (t[a].op == Op::Mul && sameExpr(t[a].a, t[a].b))
                r = mk(Op::Abs, t[a].a);
            else if (t[a].op == Op::Exp)
                r = mk(Op::Exp, mul(cst(0.5L), t[a].a));
            else r = mk(Op::Sqrt, a);
            break;
        }
        case Op::Abs: {
            const Id a = simplifyTree(nd.a, memo);
            if (t[a].op == Op::Neg || t[a].op == Op::Abs)
                r = simplifyTree(mk(Op::Abs, t[a].a), memo);
            else if ((t[a].op == Op::PowI && t[a].n != 0 && t[a].n % 2 == 0) ||
                     t[a].op == Op::Exp || t[a].op == Op::Cosh ||
                     t[a].op == Op::Sqrt)
                r = a;
            // Part 24: a provable sign (structural or declared
            // with --assume) drops/flips the abs exactly:
            // |a| = a under --assume a>=0, |a| = -a under a<=0,
            // |x^2+1| = x^2+1 with no assumption at all.
            else if (signClass(a) == 1 || signClass(a) == 2) r = a;
            else if (signClass(a) == -1 || signClass(a) == -2) r = ng(a);
            else if (signClass(a) == 0) r = cst(0.0L);
            else r = mk(Op::Abs, a);
            break;
        }
        case Op::Ln: {
            const Id a = simplifyTree(nd.a, memo);
            if (t[a].op == Op::Exp) r = t[a].a;
            else if (t[a].op == Op::Abs && signClass(t[a].a) == 2)
                r = mk(Op::Ln, t[a].a);  // ln|a| = ln(a) under --assume a>0
            else if (t[a].op == Op::Abs && signClass(t[a].a) == -2)
                r = mk(Op::Ln, ng(t[a].a));  // ln|a| = ln(-a) under a<0
            else if (t[a].op == Op::PowI && t[a].n != 0 && t[a].n % 2 == 0)
                r = mul(cst(static_cast<long double>(t[a].n)),
                        simplifyTree(mk(Op::Ln, mk(Op::Abs, t[a].a)), memo));
            else r = mk(Op::Ln, a);
            break;
        }
        case Op::Cbrt: {
            const Id a = simplifyTree(nd.a, memo);
            r = t[a].op == Op::PowI && t[a].n != 0 && t[a].n % 3 == 0
                    ? ipw(t[a].a, t[a].n / 3) : mk(Op::Cbrt, a);
            break;
        }
        case Op::Hypot: case Op::Atan2: case Op::Max: case Op::Min:
            r = mk(nd.op, simplifyTree(nd.a, memo), simplifyTree(nd.b, memo));
            break;
        case Op::SHyp2F1: {
            const auto p = symHypParams[static_cast<std::size_t>(nd.n)];
            r = shypNode(simplifyTree(p[0], memo),
                         simplifyTree(p[1], memo),
                         simplifyTree(p[2], memo),
                         simplifyTree(nd.a, memo));
            break;
        }
        case Op::SCHyp2F1: {
            const auto p = symCHypParams[static_cast<std::size_t>(nd.n)];
            std::array<Id, 6> q;
            for (int j = 0; j < 6; ++j)
                q[static_cast<std::size_t>(j)] =
                    simplifyTree(p[static_cast<std::size_t>(j)], memo);
            r = schypNode(q, simplifyTree(nd.a, memo),
                          simplifyTree(nd.b, memo),
                          nd.v == 2.0L ? 2 : 1);
            break;
        }
        // Binary special-function nodes (round 503: CDilog with
        // symbolic children reaches simplifyTree for the first
        // time; the unary default below would drop zi and k).
        case Op::CDilog:
            r = cdilogNode(simplifyTree(nd.a, memo),
                           simplifyTree(nd.b, memo),
                           nd.v == 2.0L ? 2 : 1);
            break;
        case Op::CGammaInc:
            r = cgammaincNode(simplifyTree(nd.a, memo),
                              simplifyTree(nd.b, memo),
                              nd.v == 2.0L ? 2 : 1);
            break;
        case Op::Hyp2F1:
            r = hypNode(hypParams[static_cast<std::size_t>(nd.n)],
                        simplifyTree(nd.a, memo),
                        simplifyTree(nd.b, memo),
                        nd.v == 2.0L ? 2 : 1);
            break;
        case Op::AppellF1:
            r = appellNode(appellParams[static_cast<std::size_t>(nd.n)],
                           simplifyTree(nd.a, memo),
                           simplifyTree(nd.b, memo));
            break;
        case Op::Pw:
            r = piecewiseNode(simplifyTree(nd.a, memo),
                              simplifyTree(nd.b, memo),
                              simplifyTree(nd.c, memo));
            break;
        case Op::Int: r = i; break;
        default: r = mk(nd.op, simplifyTree(nd.a, memo)); break;
    }
    memo[i] = r;
    return r;
}
inline Id Engine::simplifyTree(Id i) {
    std::unordered_map<Id, Id> memo;
    return simplifyTree(i, memo);
}

// ---------- symbolic parameters, part 5: general ODE solution ----------
// dsolve(f[, x0, y0]): y' = f(x, y) with f = A*y + g(x), A x-free
// (constant or parameter expression), returns the general solution
// as an expression in x with arbitrary constant C1 (a Param, so
// --set C1=... binds it), or the particular solution through
// y(x0) = y0 (x0, y0 may be parameters) when the IC is given.
// dsolve2(a, b, g[, x0, y0, dy0]): y'' + a*y' + b*y = g(x), a, b
// x-free, g = 0, x-free, or polynomial in x of degree <= 3 with
// x-free coefficients; general solution with C1, C2, or the IC
// solution. Conditions (documented here; conditional results are
// part 6): A != 0 in the poly-particular formula, b != 0 for an
// x-free g (resp. a != 0 when b = 0), D = a^2 - 4*b != 0 and
// D >= 0 for the symbolic distinct-real-root basis (when a, b are
// fully bound the branch -- distinct / repeated / trig -- is chosen
// from the bound values instead), Wronskian != 0 for the IC solve.
// Outside the scope: NIL, and the parser raises a clear error --
// never a silently wrong closed form.
inline bool Engine::scanOp(Id root, Op want) const {
    std::vector<Id> st{root};
    std::vector<char> seen(t.size(), 0);
    while (!st.empty()) {
        const Id i = st.back(); st.pop_back();
        if (i >= t.size() || seen[i]) continue;
        seen[i] = 1;
        const Node nd = t[i];
        if (nd.op == want) return true;
        if (nd.op == Op::Const || nd.op == Op::Var || nd.op == Op::VarY ||
            nd.op == Op::VarYp || nd.op == Op::VarZ || nd.op == Op::VarU ||
            nd.op == Op::Param) continue;
        st.push_back(nd.a);
        if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
            nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
            nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min ||
            nd.op == Op::CGammaInc)
            st.push_back(nd.b);
        if (nd.op == Op::Int || nd.op == Op::Pw) { st.push_back(nd.b); st.push_back(nd.c); }
    }
    return false;
}
inline bool Engine::hasVarY(Id root) const { return scanOp(root, Op::VarY); }
// f = A*y + g with A, g y-free; false when f is nonlinear in y.
inline bool Engine::splitLinearY(Id f, Id& A, Id& g, int depth) {
    if (depth > 64) return false;
    if (!hasVarY(f)) { A = cst(0); g = f; return true; }
    const Node nd = t[f];
    Id A1, g1, A2, g2;
    switch (nd.op) {
        case Op::VarY: A = cst(1); g = cst(0); return true;
        case Op::Neg:
            if (!splitLinearY(nd.a, A1, g1, depth + 1)) return false;
            A = ng(A1); g = ng(g1); return true;
        case Op::Add: case Op::Sub:
            if (!splitLinearY(nd.a, A1, g1, depth + 1) ||
                !splitLinearY(nd.b, A2, g2, depth + 1)) return false;
            A = nd.op == Op::Add ? add(A1, A2) : sub(A1, A2);
            g = nd.op == Op::Add ? add(g1, g2) : sub(g1, g2);
            return true;
        case Op::Mul:
            if (!hasVarY(nd.a) && splitLinearY(nd.b, A1, g1, depth + 1)) {
                A = mul(nd.a, A1); g = mul(nd.a, g1); return true;
            }
            if (!hasVarY(nd.b) && splitLinearY(nd.a, A1, g1, depth + 1)) {
                A = mul(nd.b, A1); g = mul(nd.b, g1); return true;
            }
            return false;
        case Op::Div:
            if (hasVarY(nd.b) || !splitLinearY(nd.a, A1, g1, depth + 1)) return false;
            A = dv(A1, nd.b); g = dv(g1, nd.b); return true;
        case Op::PowI:
            if (nd.n != 1) return false;
            return splitLinearY(nd.a, A, g, depth + 1);
        default: return false;
    }
}
// Coefficients of f as a polynomial in x of degree <= maxDeg with
// x-free coefficients (degree 0 allowed, unlike polyCoefExpr).
inline bool Engine::polyCoefExprUpTo(Id f, std::vector<Id>& c, int maxDeg) {
    PolyMap p;
    std::unordered_map<std::string, Id> atoms;
    atoms.emplace("x", X);
    if (!polyOf(f, p, atoms)) return false;
    std::map<int, Id> byDeg;
    for (const auto& [m, cf] : p) {
        MonoKey rest = m;
        int xe = 0;
        for (const auto& [key, e] : m) {
            if (key == "x") { xe = e; continue; }
            auto it = atoms.find(key);
            if (it == atoms.end() || t[it->second].hasX) return false;
        }
        if (xe < 0 || xe > maxDeg) return false;
        rest.erase("x");
        bool neg = false;
        const Id mn = monoNode(rest, cf, atoms, neg);
        const Id term = neg ? ng(mn) : mn;
        auto it = byDeg.find(xe);
        byDeg[xe] = it == byDeg.end() ? term : add(it->second, term);
    }
    const int deg = byDeg.empty() ? 0 : byDeg.rbegin()->first;
    c.assign(static_cast<std::size_t>(deg) + 1, cst(0));
    for (const auto& [xe, id] : byDeg) c[static_cast<std::size_t>(xe)] = id;
    return true;
}
// Value of an x/y-free expression when fully bound, else NaN.
inline double Engine::boundVal(Id i) {
    if (t[i].hasX || hasVarY(i) || hasUnboundParam(i)) return std::numeric_limits<double>::quiet_NaN();
    return eval(i);
}
inline Id Engine::substAt(Id f, Id x0) {
    std::unordered_map<Id, Id> memo;
    const Id r = substX(f, x0, memo);
    if (r == NIL) return NIL;
    std::unordered_map<Id, char> seen;
    if (hasNonFiniteConst(r, seen)) return NIL;
    return simplifyTree(r);
}
// Particular solution of y' = A*y + g, A x-free nonzero (symbolic
// condition A != 0), g y-free. NIL outside the scope.
inline Id Engine::particular1(Id A, Id g) {
    if (isC(g, 0)) return cst(0);
    if (!t[g].hasX) return simplifyTree(dv(ng(g), A));
    std::vector<Id> c;
    if (polyCoefExprUpTo(g, c, 6)) {
        // y_p = -sum_k g^(k) / A^(k+1); terminates for polynomial g.
        Id term = g, sum = dv(g, A);
        for (std::size_t k = 1; k < c.size(); ++k) {
            term = diff(term);
            if (isC(term, 0)) break;
            sum = add(sum, dv(term, ipw(A, static_cast<int>(k) + 1)));
        }
        return simplifyTree(ng(sum));
    }
    // g = c*exp(B*x+D) / c*sin(B*x+D) / c*cos(B*x+D), B, D, c
    // x-free: undetermined coefficients (conditions B != A for
    // exp -- resonance B = A falls through to the integrating
    // factor when bound -- and A^2 + B^2 != 0 for sin/cos).
    {
        Id coeff = cst(1), core = g;
        while (t[core].op == Op::Mul) {
            if (!t[t[core].a].hasX) { coeff = mul(coeff, t[core].a); core = t[core].b; }
            else if (!t[t[core].b].hasX) { coeff = mul(coeff, t[core].b); core = t[core].a; }
            else break;
        }
        const Op op = t[core].op;
        if (op == Op::Exp || op == Op::Sin || op == Op::Cos) {
            Id B, D;
            if (linParam(t[core].a, B, D) && !isC(B, 0)) {
                const Id arg = t[core].a;
                if (op == Op::Exp) {
                    if (boundVal(sub(B, A)) != 0.0)
                        return simplifyTree(mul(coeff, dv(mk(Op::Exp, arg), sub(B, A))));
                } else {
                    const Id den = add(ipw(A, 2), ipw(B, 2));
                    const Id num = op == Op::Sin
                        ? ng(add(mul(A, mk(Op::Sin, arg)), mul(B, mk(Op::Cos, arg))))
                        : sub(mul(B, mk(Op::Sin, arg)), mul(A, mk(Op::Cos, arg)));
                    return simplifyTree(mul(coeff, dv(num, den)));
                }
            }
        }
    }
    // Integrating factor: y_p = exp(A*x) * int exp(-A*x)*g dx,
    // when the antiderivative closes in the part-3 scope (numeric
    // A with elementary g, or g = c*exp(B*x) with symbolic A, B).
    const Id H = antiderParam(mul(mk(Op::Exp, ng(mul(A, X))), g), 0);
    if (H == NIL || scanOp(H, Op::Int)) return NIL;
    return simplifyTree(mul(mk(Op::Exp, mul(A, X)), H));
}
inline Id Engine::dsolve1(Id f, bool hasIC, Id x0, Id y0) {
    Id A, g;
    if (!splitLinearY(f, A, g) || t[A].hasX) return NIL;
    if (boundVal(A) == 0.0) A = cst(0);  // bound A = 0: quadrature form
    if (isC(A, 0)) {
        const Id F = antiderParam(g, 0);
        if (F == NIL || scanOp(F, Op::Int)) return NIL;
        if (!hasIC) return simplifyTree(add(F, param("C1")));
        const Id F0 = substAt(F, x0);
        if (F0 == NIL) return NIL;
        return simplifyTree(add(sub(F, F0), y0));
    }
    const Id yp = particular1(A, g);
    if (yp == NIL) return NIL;
    if (!hasIC)
        return simplifyTree(add(mul(param("C1"), mk(Op::Exp, mul(A, X))), yp));
    const Id yp0 = substAt(yp, x0);
    if (yp0 == NIL) return NIL;
    return simplifyTree(add(yp, mul(sub(y0, yp0),
                                    mk(Op::Exp, mul(A, sub(X, x0))))));
}
inline Id Engine::dsolve2(Id a, Id b, Id g, bool hasIC, Id x0, Id y0, Id dy0) {
    if (t[a].hasX || t[b].hasX || hasVarY(a) || hasVarY(b) || hasVarY(g))
        return NIL;
    const double av = boundVal(a), bv = boundVal(b);
    // Particular solution.
    Id yp = cst(0);
    if (!isC(g, 0)) {
        if (!t[g].hasX) {
            if (bv == 0.0)
                yp = av == 0.0 ? dv(mul(g, ipw(X, 2)), cst(2))
                               : dv(mul(g, X), a);
            else
                yp = dv(g, b);  // condition b != 0 when symbolic
        } else {
            std::vector<Id> c;
            if (!polyCoefExprUpTo(g, c, 3)) return NIL;
            if (bv == 0.0) {
                // u = y': u' + a*u = g, then integrate u_p.
                const Id up = boundVal(a) == 0.0 ? antiderParam(g, 0)
                                                  : particular1(ng(a), g);
                if (up == NIL || scanOp(up, Op::Int)) return NIL;
                yp = antiderParam(up, 0);
                if (yp == NIL || scanOp(yp, Op::Int)) return NIL;
            } else {
                // Undetermined coefficients p_0..p_d by Cramer:
                // b*p_k + a*(k+1)*p_{k+1} + (k+2)(k+1)*p_{k+2} = g_k.
                const int n = static_cast<int>(c.size());
                std::vector<Id> M(static_cast<std::size_t>(n) * n, cst(0));
                for (int k = 0; k < n; ++k) {
                    M[static_cast<std::size_t>(k) * n + k] = b;
                    if (k + 1 < n)
                        M[static_cast<std::size_t>(k) * n + k + 1] =
                            mul(a, cst(k + 1));
                    if (k + 2 < n)
                        M[static_cast<std::size_t>(k) * n + k + 2] =
                            cst((k + 2) * (k + 1));
                }
                yp = cst(0);
                for (int j = 0; j < n; ++j)
                    yp = add(yp, mul(cramerParam(M, c, n, j + 1, false), ipw(X, j)));
            }
        }
        yp = simplifyTree(yp);
    }
    // Homogeneous basis.
    Id phi1, phi2;
    if (std::isfinite(av) && std::isfinite(bv)) {
        const double D = av * av - 4.0 * bv;
        if (D > 0.0) {
            const double sq = std::sqrt(D);
            phi1 = mk(Op::Exp, mul(cst((-av - sq) / 2.0), X));
            phi2 = mk(Op::Exp, mul(cst((-av + sq) / 2.0), X));
        } else if (D == 0.0) {
            phi1 = mk(Op::Exp, mul(cst(-av / 2.0), X));
            phi2 = mul(X, phi1);
        } else {
            const double al = -av / 2.0, be = std::sqrt(-D) / 2.0;
            const Id e = mk(Op::Exp, mul(cst(al), X));
            phi1 = mul(e, mk(Op::Cos, mul(cst(be), X)));
            phi2 = mul(e, mk(Op::Sin, mul(cst(be), X)));
        }
    } else {
        // Symbolic: distinct-root basis. D != 0 is registered
        // explicitly (part 6; at D = 0 the basis collapses to one
        // exponential); D >= 0 for real roots is inferred from
        // the sqrt(D) in the result.
        const Id D = sub(ipw(a, 2), mul(cst(4), b));
        addCond(0, D);
        const Id sq = mk(Op::Sqrt, D);
        const Id r1 = dv(sub(ng(a), sq), cst(2));
        const Id r2 = dv(sub(sq, a), cst(2));
        phi1 = mk(Op::Exp, mul(r1, X));
        phi2 = mk(Op::Exp, mul(r2, X));
    }
    if (!hasIC)
        return simplifyTree(add(add(mul(param("C1"), phi1),
                                    mul(param("C2"), phi2)), yp));
    const Id p10 = substAt(phi1, x0), p20 = substAt(phi2, x0);
    const Id d10 = substAt(diff(phi1), x0), d20 = substAt(diff(phi2), x0);
    const Id yp0 = substAt(yp, x0), dyp0 = substAt(diff(yp), x0);
    if (p10 == NIL || p20 == NIL || d10 == NIL || d20 == NIL ||
        yp0 == NIL || dyp0 == NIL) return NIL;
    const std::vector<Id> M{p10, p20, d10, d20};
    const std::vector<Id> rhs{sub(y0, yp0), sub(dy0, dyp0)};
    const Id C1 = cramerParam(M, rhs, 2, 1, false);
    const Id C2 = cramerParam(M, rhs, 2, 2, false);
    return simplifyTree(add(add(mul(C1, phi1), mul(C2, phi2)), yp));
}

// int(f, n, lo, hi): tenta a forma fechada, senão deixa para a quadratura
// ---------- multivariable part 3: iterated integrals ----------
// partialIntegral(f, var, lo, hi): definite integral of f(x,y,z)
// wrt variable var (0/1/2 = x/y/z) from lo to hi; lo/hi are free of
// var (the parser enforces it) and may depend on the other
// variables and on parameters, +-inf included. Symbolic first:
// swap var with x, take the antiderivative through antiderParam()
// (which delegates to the full antider() when no other variable or
// parameter is present, and treats the other variables as
// x-free coefficients otherwise -- the lean scope of symbolic
// part 3), substitute the limits, swap back. Conditions are the
// antiderivative's own (exp(x*y) wrt x -> exp(x*y)/y needs y != 0,
// surfaced by conditionsOf; a bound value breaking one falls
// back, as in integral()). Outside that scope -- or when f/limits
// already contain an Int node (nested numeric inner integral) --
// the result is a pint node (Op::Int with n = -(var+1)) evaluated
// by the same adaptive quadrature as int(), varying var; nested
// pint nodes give reliable numeric double/triple integrals.
// Never a silently wrong closed form.
inline Id Engine::swapVarX(Id root, int var) {
    if (var == 0) return root;
    const Op vop = var == 1 ? Op::VarY : Op::VarZ;
    const Id vnode = var == 1 ? Y : Z;
    std::unordered_map<Id, Id> memo;
    std::function<Id(Id)> rec = [&](Id i) -> Id {
        const Node nd = t[i];
        if (nd.op == Op::Var) return vnode;
        if (nd.op == vop) return X;
        if (nd.op == Op::Const || nd.op == Op::VarY || nd.op == Op::VarZ ||
            nd.op == Op::VarYp || nd.op == Op::VarU || nd.op == Op::Param) return i;
        if (auto it = memo.find(i); it != memo.end()) return it->second;
        Id r;
        if (nd.op == Op::Pw)
            throw std::runtime_error(
                "piecewise: pint/int2/int3 wrt y/z nao suportado ainda (selecao em x)");
        if (nd.op == Op::Int) {  // bound variable swaps along (order 1)
            const int bound = nd.n > 0 ? 0 : -nd.n - 1;
            const int nb = bound == 0 ? var : bound == var ? 0 : bound;
            r = mk(Op::Int, rec(nd.a), rec(nd.b), rec(nd.c), -(nb + 1));
        } else if (nd.op == Op::PowI) {
            r = mk(Op::PowI, rec(nd.a), 0, 0, nd.n);
        } else if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
                   nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
                   nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min) {
            r = mk(nd.op, rec(nd.a), rec(nd.b));
        } else {
            r = mk(nd.op, rec(nd.a));
        }
        memo[i] = r;
        return r;
    };
    return rec(root);
}
inline Id Engine::partialIntegral(Id f, int var, Id lo, Id hi) {
    if (symbolic && !scanOp(f, Op::Int) && !scanOp(lo, Op::Int) &&
        !scanOp(hi, Op::Int)) {
        const Id fs = swapVarX(f, var);
        const Id los = swapVarX(lo, var), his = swapVarX(hi, var);
        const Id F = antiderParam(fs, 0);
        if (F != NIL) {
            std::unordered_map<Id, Id> m1, m2;
            const Id Fhi = substX(F, his, m1);
            const Id Flo = substX(F, los, m2);
            if (Fhi != NIL && Flo != NIL) {
                Id result = simplifyTree(structZero(Flo) ? Fhi : sub(Fhi, Flo));
                std::unordered_map<Id, char> seen;
                if (!hasNonFiniteConst(result, seen) &&
                    !hasZeroBoundDenom(result, seen))
                    return simplifyTree(swapVarX(result, var));
            }
        }
    }
    return mk(Op::Int, f, lo, hi, -(var + 1));
}
// Heavy pass, item 2 part 2: numeric fallback into the parametric
// families. antider() refused g; try antiderParam() with
// paramForce so its families run on numeric coefficients too
// (measured: 10 of the 102 Timofeev pendings close this way).
// The result is accepted only after a derivative check: dF/dx
// must match g at >= 3 sample points where both are finite, and
// at every such point (tolerance 1e-7 relative, long double).
// That rejects branch-broken forms (e.g. a real form for the
// purely imaginary (-cos^2-5*sin^2)^(3/2)*cos, where g is never
// finite on the real line) and cancellation-ruined ones; on
// rejection the conditions registered along the way roll back
// and the caller falls back to quadrature. Domain/branch: the
// accepted F is verified only where g is real and finite at the
// sample points; its printed conditions carry the domain.
inline Id Engine::antiderParamFallback(Id g) {
    if (hasFreeYZ(g) || hasParam(g)) return NIL;
    const std::size_t condMark = conds.size();
    paramForce = true;
    const Id F = antiderParam(g, 0);
    paramForce = false;
    if (F == NIL || scanOp(F, Op::Int) || hasParam(F)) {
        conds.resize(condMark);
        return NIL;
    }
    const Id dF = diff(F);
    static const long double pts[] = {-3.7L, -2.3L, -1.4L, -0.83L,
                                      -0.37L, -0.11L, 0.13L, 0.41L,
                                      0.73L, 1.19L, 1.87L, 2.63L,
                                      3.91L};
    int good = 0;
    for (long double x : pts) {
        const long double fv = evalAtL(g, x);
        const long double dv = evalAtL(dF, x);
        if (!std::isfinite(fv) || !std::isfinite(dv)) continue;
        const long double scale =
            std::max({1.0L, std::fabs(fv), std::fabs(dv)});
        if (std::fabs(dv - fv) > 1e-7L * scale) {
            conds.resize(condMark);
            return NIL;
        }
        ++good;
    }
    if (good < 3) {
        conds.resize(condMark);
        return NIL;
    }
    return F;
}
inline Id Engine::integral(Id f, int n, Id lo, Id hi) {
    const bool dl = loDefault;
    loDefault = false;
    // Round 517 (speed item 4): 0/x guard for the 2F1 families,
    // done centrally instead of as a 0/x term in each family's
    // antiderivative (rounds 376/468/490 style).  Under the default
    // lower limit, if the integrand is non-finite at lo and F
    // contains a special-kernel node (Hyp2F1/AppellF1/SHyp2F1/
    // SCHyp2F1/CGammaInc), F(lo) is singular for the pole families
    // (z = e^{i*0} = 1 and kin) and evaluating it only burns kernel
    // time for a value the singular path discards -- keep the raw
    // antiderivative without evaluating F(lo) at all.  This is
    // exactly what a 0/x term would force (F(lo) = NaN), without
    // polluting the printed form.  Domain/branch: unchanged; the
    // raw F is the same antiderivative the singular path kept.
    auto hasKernelNode = [&](Id root) {
        std::vector<Id> st{root};
        std::unordered_map<Id, char> seen;
        while (!st.empty()) {
            const Id i = st.back(); st.pop_back();
            if (i >= t.size() || !seen.emplace(i, 1).second) continue;
            const Node nd = t[i];
            if (nd.op == Op::Hyp2F1 || nd.op == Op::AppellF1 ||
                nd.op == Op::SHyp2F1 || nd.op == Op::SCHyp2F1 ||
                nd.op == Op::CGammaInc)
                return true;
            if (nd.op == Op::Const || nd.op == Op::Var ||
                nd.op == Op::VarY || nd.op == Op::VarYp ||
                nd.op == Op::VarZ || nd.op == Op::VarU ||
                nd.op == Op::Param)
                continue;
            st.push_back(nd.a);
            if (nd.op == Op::Add || nd.op == Op::Sub ||
                nd.op == Op::Mul || nd.op == Op::Div ||
                nd.op == Op::Pow || nd.op == Op::Hypot ||
                nd.op == Op::Atan2 || nd.op == Op::Max ||
                nd.op == Op::Min || nd.op == Op::CGammaInc ||
                nd.op == Op::SCHyp2F1 || nd.op == Op::Hyp2F1 ||
                nd.op == Op::AppellF1)
                st.push_back(nd.b);
            if (nd.op == Op::Int || nd.op == Op::Pw) {
                st.push_back(nd.b);
                st.push_back(nd.c);
            }
        }
        return false;
    };
    if (n == 1 && t[f].op == Op::Pw && !t[lo].hasX && !t[hi].hasX &&
        t[hi].op != Op::Var) {
        // Definite piecewise (scope (e)): split at the clamped
        // threshold c = max(lo, min(t, hi)), exact for lo <= hi
        // (provable by sign or bound values; otherwise the
        // antiderivative path below decides). This keeps a
        // symbolic threshold symbolic instead of an Int node:
        // int(piecewise(x,a,2*x),1,0,2) splits at max(0,min(a,2)).
        const int sc = signClass(sub(hi, lo));
        const bool ordered = sc == 0 || sc == 1 || sc == 2 ||
            (!hasFreeYZ(lo) && !hasUnboundParam(lo) && !hasFreeYZ(hi) &&
             !hasUnboundParam(hi) && evalL(lo) <= evalL(hi));
        if (ordered) {
            const Id c = mk(Op::Max, lo, mk(Op::Min, t[f].b, hi));
            return add(integral(t[f].a, 1, lo, c),
                       integral(t[f].c, 1, c, hi));
        }
    }
    // Symbolic parameters (part 3): antider() would read a Param's
    // Node::v (= 0) as a numeric coefficient and silently close to a
    // wrong form, so a parameter in the integrand or the limits
    // goes through antiderParam() instead, with F(lo)/F(hi)
    // substituted symbolically (int(x,1,a,b) = b^2/2-a^2/2). Outside
    // its lean scope, or when a bound value breaks a rule condition
    // (zero x-free denominator), fall back to quadrature (exact
    // value when bound; the Int node prints symbolically when not).
    if (symbolic && (hasParam(f) || hasParam(lo) || hasParam(hi)) &&
        !t[lo].hasX && (t[hi].op == Op::Var || !t[hi].hasX)) {
        Id g = f;
        bool ok = true;
        const std::size_t condMark = conds.size();
        for (int j = 0; j < n; ++j) {
            const Id F = antiderParam(g, 0);
            if (F == NIL) { ok = false; break; }
            if (dl && t[hi].op == Op::Var && hasKernelNode(F) &&
                !hasUnboundParam(g) && !hasUnboundParam(lo) &&
                !hasFreeYZ(g) && !scanOp(g, Op::Int) &&
                !std::isfinite(evalAtL(g, evalL(lo)))) {
                g = F;  // 0/x guard, round 517: keep raw F
                continue;
            }
            std::unordered_map<Id, Id> memo;
            const Id Flo = substX(F, lo, memo);
            if (Flo == NIL) {
                // Undecidable selection at the default lower
                // limit (piecewise threshold symbolic): the plain
                // antiderivative is the indefinite answer.
                if (dl && t[hi].op == Op::Var) { g = F; continue; }
                ok = false;
                break;
            }
            std::unordered_map<Id, char> seen;
            if (hasNonFiniteConst(Flo, seen) || boundNonFinite(Flo)) {
                if (dl && t[hi].op == Op::Var) { g = F; continue; }
                ok = false;
                break;
            }
            g = simplifyTree(structZero(Flo) ? F : sub(F, Flo));
            {
                std::unordered_map<Id, char> seen2;
                if (hasNonFiniteConst(g, seen2)) {
                    // F(lo) folded to inf/NaN only in simplifyTree
                    // (ln|ln(0/a)+1|): same singular-lo handling.
                    if (dl && t[hi].op == Op::Var) { g = F; continue; }
                    ok = false;
                    break;
                }
            }
        }
        if (ok) {
            Id result = g;
            if (t[hi].op != Op::Var) {
                std::unordered_map<Id, Id> memo;
                result = substX(g, hi, memo);
                if (result != NIL) result = simplifyTree(result);
                std::unordered_map<Id, char> seen;
                if (result == NIL || hasNonFiniteConst(result, seen) ||
                    boundNonFinite(result)) ok = false;
            }
            if (ok) {
                std::unordered_map<Id, char> seen;
                if (!hasZeroBoundDenom(result, seen)) return result;
            }
        }
        conds.resize(condMark);  // fallback: no condition was used
        return integ(f, n, lo, hi);
    }
    if (symbolic && !hasParam(f) && !hasParam(lo) && !hasParam(hi) &&
        !t[lo].hasX && (t[hi].op == Op::Var || !t[hi].hasX)) {
        const std::size_t condMark = conds.size();
        if (kPrecise) {  // modo preciso: F(hi) - F(lo) em long double
            const long double a = t[lo].v;
            Id g = f;
            bool ok = true;
            for (int j = 0; j < n; ++j) {
                Id F = antider(g, 0);
                // Item 2 parts 1-2: families that only exist on
                // the parametric side (ln(L)/M dilog first, now
                // all of them) via the verified fallback.
                if (F == NIL) F = antiderParamFallback(g);
                if (F == NIL) { ok = false; break; }
                if (dl && t[hi].op == Op::Var && hasKernelNode(F) &&
                    !scanOp(g, Op::Int) &&
                    !std::isfinite(evalAtL(g, a))) {
                    g = F;  // 0/x guard, round 517: keep raw F
                    continue;
                }
                const long double Fa = evalAtL(F, a);
                // Round 366: a pole at lo can give a huge finite Fa
                // instead of inf when a partial-fraction root lands
                // 1 ulp off the pole (e.g. u=1 for 1/(1-cosh x) in
                // long double: Fa ~ -2^64); treat |Fa| > 1e15 as
                // singular under the default lower limit, as inf.
                if (!std::isfinite(Fa) || (dl && t[hi].op == Op::Var && std::fabs(Fa) > 1e15L)) {
                    if (dl && t[hi].op == Op::Var) { g = F; continue; }  // F(0) singular: usa a primitiva simples
                    ok = false;
                    break;
                }
                g = sub(F, cst(Fa));
            }
            if (ok) {
                if (t[hi].op == Op::Var) return g;
                const long double r = evalAtL(g, t[hi].v);
                if (std::isfinite(r)) return cst(r);
            }
        } else {
            const double a = t[lo].v;
            Id g = f;
            bool ok = true;
            for (int j = 0; j < n; ++j) {
                Id F = antider(g, 0);
                // Item 2 parts 1-2: families that only exist on
                // the parametric side (ln(L)/M dilog first, now
                // all of them) via the verified fallback.
                if (F == NIL) F = antiderParamFallback(g);
                if (F == NIL) { ok = false; break; }
                if (dl && t[hi].op == Op::Var && hasKernelNode(F) &&
                    !scanOp(g, Op::Int) &&
                    !std::isfinite(evalAt(g, a))) {
                    g = F;  // 0/x guard, round 517: keep raw F
                    continue;
                }
                const double Fa = evalAt(F, a);
                if (!std::isfinite(Fa) || (dl && t[hi].op == Op::Var && std::fabs(Fa) > 1e15)) {
                    if (dl && t[hi].op == Op::Var) { g = F; continue; }  // F(0) singular: usa a primitiva simples
                    ok = false;
                    break;
                }
                g = sub(F, cst(Fa));
            }
            if (ok) {
                if (t[hi].op == Op::Var) return g;
                const double r = evalAt(g, t[hi].v);
                if (std::isfinite(r)) return cst(r);
            }
        }
        conds.resize(condMark);  // quadrature fallback: no cond used
    }
    return integ(f, n, lo, hi);
}
