// integrate_param_a.hpp -- inline definitions of struct Engine
// members declared in symbolic.hpp (split phase 2, round 524).
// Integration with symbolic coefficients (first half): evaluation
// helpers and parametric families. Included after the class body
// by symbolic.hpp; not a standalone header.

inline double Engine::evalAt(Id F, double a) {
    const double saved = xv;
    xv = a;
    const double r = eval(F);
    xv = saved;
    return r;
}

// evalAt in long double (precise mode, item 9, part 1): the definite
// integral with a closed form evaluates F(hi) - F(lo) in long double
// instead of double -- without this, int(1/(1+x^2),1,0,inf) kept
// the pi/2 error in double (~6e-17) instead of ~1e-19.
inline long double Engine::evalAtL(Id F, long double a) {
    const long double saved = xvl;
    xvl = a;
    const long double r = evalL(F);
    xvl = saved;
    return r;
}

// ---------- symbolic parameters, part 3: diff/int with parameters ----------
// diff() already treats a parameter as an x-independent constant
// (d(sin(a*x),1) = cos(a*x)*a, d(x^a,1) = a*x^(a-1), d(a^x,1) =
// a^x*ln(a)). antiderParam() is the matching antiderivative for the
// lean scope: polynomial in x with x-free coefficients (parameters
// included, via the part-2 polyOf), x-free factors pulled out, and
// elementary functions of an affine argument L = A*x+B with A, B
// x-free (A may be a parameter expression), plus x^a / L^c / a^L.
// Conditions (documented here; conditional results are part 6):
// A != 0 for the affine rules, exponent != -1 for L^c (resp. != 1
// for 1/L^c), base > 0 and != 1 for a^L, L > 0 for ln(L)/sqrt(L)
// as in the integrand's own domain. When every parameter is bound
// and a condition fails at the bound value (a denominator that is
// x-free evaluates to 0, e.g. exp(a*x)/a at a=0), integral()
// falls back to quadrature instead of returning inf/NaN. Anything
// outside this scope returns NIL and also falls back (quadrature
// when bound, the printed Int node when unbound) -- never a
// silently wrong closed form.
inline bool Engine::linParam(Id i, Id& A, Id& B, int depth) {
    if (depth > 64) return false;
    const Node nd = t[i];
    if (!nd.hasX) { A = cst(0); B = i; return true; }
    Id A1, B1, A2, B2;
    switch (nd.op) {
        case Op::Var: A = cst(1); B = cst(0); return true;
        case Op::Neg:
            if (!linParam(nd.a, A1, B1, depth + 1)) return false;
            A = ng(A1); B = ng(B1); return true;
        case Op::Add: case Op::Sub:
            if (!linParam(nd.a, A1, B1, depth + 1) || !linParam(nd.b, A2, B2, depth + 1))
                return false;
            A = nd.op == Op::Add ? add(A1, A2) : sub(A1, A2);
            B = nd.op == Op::Add ? add(B1, B2) : sub(B1, B2);
            return true;
        case Op::Mul:
            if (!t[nd.a].hasX && linParam(nd.b, A1, B1, depth + 1)) {
                A = mul(nd.a, A1); B = mul(nd.a, B1); return true;
            }
            if (!t[nd.b].hasX && linParam(nd.a, A1, B1, depth + 1)) {
                A = mul(nd.b, A1); B = mul(nd.b, B1); return true;
            }
            return false;
        case Op::Div:
            if (t[nd.b].hasX || !linParam(nd.a, A1, B1, depth + 1)) return false;
            A = dv(A1, nd.b); B = dv(B1, nd.b); return true;
        case Op::PowI:
            if (nd.n != 1) return false;
            return linParam(nd.a, A, B, depth + 1);
        default: return false;
    }
}
// Polynomial in x whose coefficients are x-free (parameters, y/z,
// sin(a), ...): integrate term by term, x^-1 -> ln|x|.
inline Id Engine::antiderParamPoly(Id f) {
    PolyMap p;
    std::unordered_map<std::string, Id> atoms;
    atoms.emplace("x", X);
    if (!polyOf(f, p, atoms)) return NIL;
    std::map<int, std::vector<std::pair<MonoKey, long double>>, std::greater<int>> groups;
    for (const auto& [m, c] : p) {
        MonoKey rest = m;
        int xe = 0;
        for (const auto& [key, e] : m) {
            if (key == "x") { xe = e; continue; }
            auto it = atoms.find(key);
            if (it == atoms.end() || t[it->second].hasX) return NIL;  // x inside an atom
        }
        rest.erase("x");
        groups[xe].push_back({rest, c});
    }
    if (groups.empty()) return cst(0);
    Id result = 0;
    bool have = false;
    for (auto& [xe, terms] : groups) {
        Id term;
        if (xe == -1) {
            Id coeff = 0;
            bool hc = false;
            for (const auto& [m, c] : terms) {
                bool neg = false;
                const Id mn = monoNode(m, c, atoms, neg);
                const Id s = neg ? ng(mn) : mn;
                coeff = hc ? add(coeff, s) : s;
                hc = true;
            }
            term = mul(coeff, mk(Op::Ln, mk(Op::Abs, X)));
        } else if (terms.size() == 1 && !terms[0].first.empty()) {
            // Single monomial coefficient: a*x^2 -> a*x^3/3 (fold the
            // numeric coefficient into an integer denominator when
            // it lands on one, e.g. (a/2)*x^2 -> a*x^3/6).
            const long double c = terms[0].second;
            bool neg = false;
            const Id mono = monoNode(terms[0].first, 1.0L, atoms, neg);
            const long double den = static_cast<long double>(xe + 1) / c;
            if (den == std::floor(den) && den != 0.0L && std::fabs(den) <= 1e6L)
                term = den == 1.0L ? mul(mono, ipw(X, xe + 1))
                                   : dv(mul(mono, ipw(X, xe + 1)), cst(den));
            else {
                bool n2 = false;
                term = dv(mul(monoNode(terms[0].first, c, atoms, n2), ipw(X, xe + 1)),
                          cst(static_cast<long double>(xe + 1)));
                if (n2) term = ng(term);
            }
        } else {
            Id coeff = 0;
            bool hc = false;
            for (const auto& [m, c] : terms) {
                bool neg = false;
                const Id mn = monoNode(m, c, atoms, neg);
                const Id s = neg ? ng(mn) : mn;
                coeff = hc ? add(coeff, s) : s;
                hc = true;
            }
            term = dv(mul(coeff, ipw(X, xe + 1)), cst(static_cast<long double>(xe + 1)));
        }
        result = have ? add(result, term) : term;
        have = true;
    }
    return result;
}

// Polynomial in x with x-free coefficients (parameters included),
// degree <= maxDeg: coef[k] is the x^k coefficient (0 when absent),
// deg the highest degree present. Coefficients are rebuilt from
// polyOf monomials, so a*x^2+b*x+c, x^2+a and (x+a)^2+b all read
// the same way. Negative powers and x inside an atom refuse.
inline bool Engine::polyParamCoeffs(Id f, int maxDeg, std::vector<Id>& coef, int& deg) {
    PolyMap pm;
    std::unordered_map<std::string, Id> atoms;
    atoms.emplace("x", X);
    if (!polyOf(f, pm, atoms)) return false;
    coef.assign(static_cast<std::size_t>(maxDeg) + 1, cst(0));
    std::vector<bool> have(static_cast<std::size_t>(maxDeg) + 1, false);
    deg = -1;
    for (const auto& [m, c] : pm) {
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
        const Id mn = monoNode(rest, c, atoms, neg);
        const Id term = neg ? ng(mn) : mn;
        coef[static_cast<std::size_t>(xe)] =
            have[static_cast<std::size_t>(xe)]
                ? add(coef[static_cast<std::size_t>(xe)], term)
                : term;
        have[static_cast<std::size_t>(xe)] = true;
        if (xe > deg) deg = xe;
    }
    return true;
}
// Quadratic in x with x-free coefficients: den = A*x^2 + B*x + C,
// A not identically zero.
inline bool Engine::quadParam(Id den, Id& A, Id& B, Id& C) {
    std::vector<Id> coef;
    int deg = -1;
    if (!polyParamCoeffs(den, 2, coef, deg) || deg != 2) return false;
    if (structZero(coef[2])) return false;
    A = coef[2];
    B = coef[1];
    C = coef[0];
    return true;
}
// Provable sign of an x-free expression (assumptions embryo,
// scope c): 1 = >= 0, -1 = <= 0, 0 = identically zero,
// 2 = unknown. Part 22: the structural rules moved to
// EngineBase::signClass (strict/non-strict, also valid in x);
// this wrapper keeps the x-free guard the branch rules rely on
// and the fully-bound value check (sqrt(2)-1 > 0), then maps
// the class down. D = -(4*a^2) still reads as <= 0 and
// A = -a^2 still picks the asin branch of the sqrt-quadratic
// core instead of registering the impossible condition
// -a^2 > 0; new readings include sinh(a^2) >= 0,
// ln(exp(a^2+1)) >= 0, hypot(a,b) >= 0 and (a^2)^(1/2) >= 0.
inline int Engine::signOf(Id e, int depth) {
    if (depth > 64 || t[e].hasX) return 2;
    if (structZero(e)) return 0;
    long double v;
    if (boundVal(e, v)) {
        if (v > 0.0L) return 1;
        if (v < 0.0L) return -1;
        if (v == 0.0L) return 0;
        return 2;  // NaN
    }
    const int sc = signClass(e);
    return sc == 3 ? 2 : sc > 0 ? 1 : sc < 0 ? -1 : 0;
}
// Heavy pass, item 1 part 3: general polynomial numerator over the
// symbolic quadratic, P(x)/(A*x^2+B*x+C) with deg P >= 2 (<= 16)
// and every coefficient x-free. Polynomial long division with
// x-free coefficient expressions reduces it to a quotient
// polynomial (integrated term by term) plus an affine remainder
// over Q, which the part-2 rule closes -- so x^2/(a+x^2) and
// (x^3+2*x)/(a*x^2+b*x+c) close where only affine numerators did.
// A bound to 0 divides by the real (linear or constant)
// denominator instead; an unbound A registers the explicit
// condition A != 0 the division needs. Domain: Q != 0 on the
// interval, as in the integrand; the remainder inherits the
// part-2 D-branch/condition behaviour.
inline Id Engine::antiderParamQuadDiv(const std::vector<Id>& nc, int ndeg,
                       Id A, Id B, Id C, Id den) {
    auto boundZero = [this](Id e) {
        return !hasUnboundParam(e) && !hasFreeYZ(e) && evalL(e) == 0.0L;
    };
    auto integrateQuotient = [this](const std::vector<Id>& q) {
        Id result = 0;
        bool have = false;
        for (std::size_t k = 0; k < q.size(); ++k) {
            if (structZero(q[k])) continue;
            const Id term = dv(mul(q[k], ipw(X, static_cast<int>(k) + 1)),
                               cst(static_cast<long double>(k) + 1.0L));
            result = have ? add(result, term) : term;
            have = true;
        }
        return have ? result : cst(0);
    };
    if (boundZero(A)) {
        if (boundZero(B)) {
            std::vector<Id> q(nc.begin(), nc.begin() + ndeg + 1);
            for (Id& e : q) e = dv(e, C);
            return integrateQuotient(q);
        }
        if (hasUnboundParam(B)) addCond(0, B);  // B != 0
        std::vector<Id> r(nc.begin(), nc.begin() + ndeg + 1);
        std::vector<Id> q(static_cast<std::size_t>(ndeg), cst(0));
        for (int k = ndeg; k >= 1; --k) {
            q[static_cast<std::size_t>(k) - 1] =
                dv(r[static_cast<std::size_t>(k)], B);
            r[static_cast<std::size_t>(k) - 1] = sub(
                r[static_cast<std::size_t>(k) - 1],
                mul(q[static_cast<std::size_t>(k) - 1], C));
        }
        Id result = integrateQuotient(q);
        if (!structZero(r[0]))
            result = add(result, dv(mul(r[0], mk(Op::Ln, mk(Op::Abs, den))), B));
        return result;
    }
    if (hasUnboundParam(A)) addCond(0, A);  // A != 0
    std::vector<Id> r(nc.begin(), nc.begin() + ndeg + 1);
    std::vector<Id> q(static_cast<std::size_t>(ndeg) - 1, cst(0));
    for (int k = ndeg; k >= 2; --k) {
        const Id qq = dv(r[static_cast<std::size_t>(k)], A);
        q[static_cast<std::size_t>(k) - 2] = qq;
        r[static_cast<std::size_t>(k) - 1] =
            sub(r[static_cast<std::size_t>(k) - 1], mul(qq, B));
        r[static_cast<std::size_t>(k) - 2] =
            sub(r[static_cast<std::size_t>(k) - 2], mul(qq, C));
    }
    Id result = integrateQuotient(q);
    if (!structZero(r[1]) || !structZero(r[0])) {
        const Id rem = antiderParamQuad(add(mul(r[1], X), r[0]), den);
        if (rem == NIL) return NIL;
        result = add(result, rem);
    }
    return result;
}
// Heavy pass, item 1 part 2: (p*x+q)/(A*x^2+B*x+C) with every
// coefficient x-free (symbolic parameters included) -- the first
// integration family generalised past numeric coefficients, so
// int(1/(a+x^2),1) closes where only int(1/(2+x^2),1) did.
//   = p/(2A) ln|Q| + (q - p*B/(2A)) * core,
//   core = int dx/Q, D = 4*A*C - B^2, u = 2*A*x + B:
//   D > 0: (2/sqrt(D)) atan(u/sqrt(D))
//   D < 0: (1/sqrt(-D)) ln|(u-sqrt(-D))/(u+sqrt(-D))|
//   D = 0: -2/u
// When D is fully bound the branch is chosen by its sign, so a
// bound value always gets the real form (a=-1 in 1/(a+x^2) gives
// the log form, never NaN from sqrt(D)); when D still mentions an
// unbound parameter the atan form is returned with the explicit
// condition D > 0 registered (conditionsOf prints it, and a later
// binding that violates it is a clear error, not a silent NaN).
// A = 0 at a bound value shows up as a zero x-free denominator
// and integral() falls back to quadrature, as with the affine
// rules. Domain: Q != 0 on the interval, as in the integrand.
inline Id Engine::antiderParamQuad(Id num, Id den) {
    Id p, q, A, B, C;
    if (!quadParam(den, A, B, C)) return NIL;
    {
        std::vector<Id> nc;
        int ndeg = -1;
        if (polyParamCoeffs(num, 16, nc, ndeg) && ndeg >= 2)
            return antiderParamQuadDiv(nc, ndeg, A, B, C, den);
    }
    if (!linParam(num, p, q)) return NIL;
    if (!hasUnboundParam(A) && !hasFreeYZ(A) && evalL(A) == 0.0L) {
        // A bound to 0: the denominator is really linear (or
        // constant); the quadratic form would divide by A or,
        // with p = 0, silently produce inf-inf. (p*x+q)/(B*x+C)
        // = p/B*x + (q-p*C/B)/B*ln|B*x+C|.
        if (!hasUnboundParam(B) && !hasFreeYZ(B) && evalL(B) == 0.0L)
            return dv(add(mul(dv(p, cst(2)), ipw(X, 2)), mul(q, X)), C);
        Id r = dv(mul(p, X), B);
        const Id rem = structZero(p) ? q : sub(q, dv(mul(p, C), B));
        if (!structZero(rem))
            r = add(r, dv(mul(rem, mk(Op::Ln, mk(Op::Abs, den))), B));
        return r;
    }
    const Id twoA = mul(cst(2), A);
    const Id rem = structZero(p) ? q : sub(q, dv(mul(p, B), twoA));
    // Simplified D (part 9): 4*A*C-B^2 collapses to 4*a^2 for
    // 1+(a*x+b)^2 and to -(4*a^2) for 1-(a*x+b)^2, so signOf
    // picks the real branch and the registered condition is
    // the satisfiable 4*a^2 > 0 either way -- never the
    // impossible -(4*a^2) > 0 the unsimplified form produced.
    const Id D = expandPoly(sub(mul(cst(4), mul(A, C)), ipw(B, 2)));
    const Id u = add(mul(mul(cst(2), A), X), B);
    Id core = 0;
    if (structZero(rem)) {
        // Pure log term: no core, and no D > 0 condition to register.
    } else if (!hasUnboundParam(D) && !hasFreeYZ(D)) {
        const long double dvv = evalL(D);
        if (dvv > 0.0L) {
            const Id s = mk(Op::Sqrt, D);
            core = dv(mul(cst(2), mk(Op::Atan, dv(u, s))), s);
        } else if (dvv < 0.0L) {
            const Id s = mk(Op::Sqrt, expandPoly(ng(D)));
            core = dv(mk(Op::Ln, mk(Op::Abs, dv(sub(u, s), add(u, s)))), s);
        } else {
            core = dv(cst(-2), u);
        }
    } else if (signOf(D) == 0) {
        core = dv(cst(-2), u);  // D identically 0, e.g. (x+a)^2
    } else if (signOf(D) == -1) {
        const Id nD = expandPoly(ng(D));
        const Id s = mk(Op::Sqrt, nD);
        core = dv(mk(Op::Ln, mk(Op::Abs, dv(sub(u, s), add(u, s)))), s);
        addCond(2, nD);  // -D > 0
    } else {
        const Id s = mk(Op::Sqrt, D);
        core = dv(mul(cst(2), mk(Op::Atan, dv(u, s))), s);
        addCond(2, D);  // D > 0
    }
    Id result = 0;
    bool have = false;
    if (!structZero(p)) {
        result = dv(mul(p, mk(Op::Ln, mk(Op::Abs, den))), twoA);
        have = true;
    }
    if (!structZero(rem)) {
        const Id term = mul(rem, core);
        result = have ? add(result, term) : term;
        have = true;
    }
    return have ? result : cst(0);
}

// Heavy pass, item 1 part 15: powers of a symbolic quadratic.
// (a) P(x)/Q^k, Q = A*x^2+B*x+C, 2 <= k <= 8, deg P <= 12 with
// ndeg + 2k <= 16 (printed-tree cap, as in part 5), every
// coefficient x-free -- (u+v*x)/(a+2*b*x+c*x^2)^k for k = 2,3,4
// and (A*x+B)/(a*x^2+2*b*x+c)^2 close where only k = 1 did.
// Reduction on monomials F(m,k) = int x^m/Q^k dx, memoised:
//   F(0,k) = J_k,  J_1 = part-2 core (D = 4AC-B^2 branch),
//   J_k = (2Ax+B)/((k-1) D Q^(k-1)) + 2A(2k-3)/((k-1) D) J_(k-1)
//   F(1,k) = Q^(1-k)/(2A(1-k)) - (B/2A) J_k        (k >= 2)
//   F(m,k) = F(m-2,k-1)/A - (B F(m-1,k) + C F(m-2,k))/A  (m >= 2)
// from x^2 = (Q - B*x - C)/A. Degeneracies: A bound to 0 makes
// the denominator (B*x+C)^k and D identically 0 (or bound to 0)
// makes Q^k = A^k (x+B/2A)^(2k); both go through the Taylor
// shift below. An unbound A registers A != 0; the J_1 branch
// registers D > 0 (atan form) or -D > 0 (log form) exactly as
// part 2, so a binding with D = 0 or the wrong sign is a clear
// condition violation / quadrature fallback, never a silent
// NaN. Domain: Q != 0 on the interval, as in the integrand.
// int P(x)/(alpha*(x-r)^m) dx by expanding P in y = x-r
// (Taylor shift, binomial coefficients): term d_j*y^(j-m)/alpha
// integrates to d_j/alpha*ln|y| when j-m = -1, else
// d_j/(alpha*(j-m+1))*y^(j-m+1).
inline Id Engine::antiderParamShiftedPow(const std::vector<Id>& nc, int ndeg,
                          Id alpha, Id r, int m) {
    Id result = 0;
    bool have = false;
    const Id y = sub(X, r);
    for (int j = 0; j <= ndeg; ++j) {
        Id d = 0;
        bool hd = false;
        for (int i = j; i <= ndeg; ++i) {
            if (structZero(nc[static_cast<std::size_t>(i)])) continue;
            long double binom = 1.0L;
            for (int t2 = 1; t2 <= j; ++t2)
                binom = binom * (i - j + t2) / t2;
            Id term = mul(nc[static_cast<std::size_t>(i)], cst(binom));
            if (i > j) term = mul(term, ipw(r, i - j));
            d = hd ? add(d, term) : term;
            hd = true;
        }
        if (!hd || structZero(d)) continue;
        const int e = j - m;
        const Id term = e == -1
            ? dv(mul(d, mk(Op::Ln, mk(Op::Abs, y))), alpha)
            : dv(mul(d, ipw(y, e + 1)),
                 mul(alpha, cst(static_cast<long double>(e) + 1.0L)));
        result = have ? add(result, term) : term;
        have = true;
    }
    return have ? result : cst(0);
}
inline Id Engine::antiderParamQuadPow(Id num, Id base, int k) {
    Id A, B, C;
    if (!quadParam(base, A, B, C)) return NIL;
    std::vector<Id> nc;
    int ndeg = -1;
    if (!polyParamCoeffs(num, 12, nc, ndeg)) return NIL;
    if (ndeg < 0) return cst(0);
    if (ndeg + 2 * k > 16) return NIL;
    long double av, bv, dvv;
    if (boundVal(A, av) && av == 0.0L) {
        if (boundVal(B, bv) && bv == 0.0L) {
            // Constant denominator C^k: integrate P term by term.
            Id result = 0;
            bool have = false;
            for (int j = 0; j <= ndeg; ++j) {
                if (structZero(nc[static_cast<std::size_t>(j)])) continue;
                const Id term = dv(
                    mul(nc[static_cast<std::size_t>(j)], ipw(X, j + 1)),
                    mul(ipw(C, k),
                        cst(static_cast<long double>(j) + 1.0L)));
                result = have ? add(result, term) : term;
                have = true;
            }
            return have ? result : cst(0);
        }
        if (!boundVal(B, bv)) addCond(0, B);  // B != 0
        return antiderParamShiftedPow(nc, ndeg, ipw(B, k),
                                      dv(ng(C), B), k);
    }
    const Id D = expandPoly(sub(mul(cst(4), mul(A, C)), ipw(B, 2)));
    if ((boundVal(D, dvv) && dvv == 0.0L) || signOf(D) == 0) {
        if (!boundVal(A, av)) addCond(0, A);  // A != 0
        return antiderParamShiftedPow(
            nc, ndeg, ipw(A, k), dv(ng(B), mul(cst(2), A)), 2 * k);
    }
    if (!boundVal(A, av)) addCond(0, A);  // A != 0
    const Id u = add(mul(mul(cst(2), A), X), B);
    // J[kk] = int dx/Q^kk, kk = 1..k, built lazily.
    std::vector<Id> J(static_cast<std::size_t>(k) + 1, 0);
    std::vector<bool> Jdone(static_cast<std::size_t>(k) + 1, false);
    std::function<Id(int)> buildJ = [&](int kk) -> Id {
        if (Jdone[static_cast<std::size_t>(kk)])
            return J[static_cast<std::size_t>(kk)];
        Id r;
        if (kk == 1) {
            if (boundVal(D, dvv)) {
                if (dvv > 0.0L) {
                    const Id s = mk(Op::Sqrt, D);
                    r = dv(mul(cst(2), mk(Op::Atan, dv(u, s))), s);
                } else {
                    const Id s = mk(Op::Sqrt, expandPoly(ng(D)));
                    r = dv(mk(Op::Ln, mk(Op::Abs,
                                         dv(sub(u, s), add(u, s)))), s);
                }
            } else if (signOf(D) == -1) {
                const Id nD = expandPoly(ng(D));
                const Id s = mk(Op::Sqrt, nD);
                r = dv(mk(Op::Ln, mk(Op::Abs,
                                     dv(sub(u, s), add(u, s)))), s);
                addCond(2, nD);  // -D > 0
            } else {
                const Id s = mk(Op::Sqrt, D);
                r = dv(mul(cst(2), mk(Op::Atan, dv(u, s))), s);
                addCond(2, D);  // D > 0
            }
        } else {
            const Id den = mul(cst(static_cast<long double>(kk) - 1.0L),
                               D);
            r = add(dv(u, mul(den, ipw(base, kk - 1))),
                    dv(mul(mul(mul(cst(2), A),
                               cst(2.0L * kk - 3.0L)),
                           buildJ(kk - 1)),
                       den));
        }
        J[static_cast<std::size_t>(kk)] = r;
        Jdone[static_cast<std::size_t>(kk)] = true;
        return r;
    };
    // F(m, kk) memoised; Id 0 is x itself, hence the done flags.
    Id memo[13][9];
    bool done[13][9] = {};
    std::function<Id(int, int)> F = [&](int m, int kk) -> Id {
        if (done[m][kk]) return memo[m][kk];
        Id r;
        if (m == 0) {
            r = buildJ(kk);
        } else if (m == 1) {
            if (kk == 1) {
                r = dv(mk(Op::Ln, mk(Op::Abs, base)), mul(cst(2), A));
                if (!structZero(B))
                    r = sub(r, dv(mul(B, buildJ(1)),
                                  mul(cst(2), A)));
            } else {
                r = dv(ipw(base, 1 - kk),
                       mul(mul(cst(2), A),
                           cst(1.0L - static_cast<long double>(kk))));
                if (!structZero(B))
                    r = sub(r, dv(mul(B, buildJ(kk)),
                                  mul(cst(2), A)));
            }
        } else {
            r = kk == 1
                ? dv(ipw(X, m - 1),
                     mul(A, cst(static_cast<long double>(m) - 1.0L)))
                : dv(F(m - 2, kk - 1), A);
            if (!structZero(B))
                r = sub(r, dv(mul(B, F(m - 1, kk)), A));
            if (!structZero(C))
                r = sub(r, dv(mul(C, F(m - 2, kk)), A));
        }
        memo[m][kk] = r;
        done[m][kk] = true;
        return r;
    };
    Id result = 0;
    bool have = false;
    for (int m = 0; m <= ndeg; ++m) {
        if (structZero(nc[static_cast<std::size_t>(m)])) continue;
        const Id term = mul(nc[static_cast<std::size_t>(m)], F(m, k));
        result = have ? add(result, term) : term;
        have = true;
    }
    return have ? result : cst(0);
}
// (b) P(x)*sqrt(Q), deg P >= 1, Q a symbolic quadratic:
// P*sqrt(Q) = (P*Q)/sqrt(Q), so the part-5 reduction closes it
// -- x*sqrt(2*r*x-x^2) and x^2*sqrt(2*r*x-x^2) close where only
// sqrt(Q) and P/sqrt(Q) did. Degree cap mirrors part 5
// (deg(P*Q) <= 12, or <= 16 when B or C is zero). Domain and
// conditions are part 5's: Q >= 0 on the interval.
inline Id Engine::antiderParamPolyTimesSqrtQuad(Id f) {
    std::vector<Id> fs;
    flatten(f, fs);
    for (std::size_t i = 0; i < fs.size(); ++i) {
        const Node fn = t[fs[i]];
        Id base = 0;
        if (fn.op == Op::Sqrt) base = fn.a;
        else if (fn.op == Op::Pow && isC(fn.b, 0.5L)) base = fn.a;
        else continue;
        Id A, B, C;
        if (!quadParam(base, A, B, C)) continue;
        Id num = 0;
        bool hn = false;
        for (std::size_t j = 0; j < fs.size(); ++j) {
            if (j == i) continue;
            num = hn ? mul(num, fs[j]) : fs[j];
            hn = true;
        }
        if (!hn) continue;
        std::vector<Id> pc;
        int pdeg = -1;
        if (!polyParamCoeffs(num, 14, pc, pdeg) || pdeg < 1) continue;
        const int ndeg = pdeg + 2;
        if (ndeg > 12 && !structZero(B) && !structZero(C)) continue;
        std::vector<Id> nc(static_cast<std::size_t>(ndeg) + 1, cst(0));
        const Id qc[3] = {C, B, A};
        for (int j = 0; j <= pdeg; ++j) {
            if (structZero(pc[static_cast<std::size_t>(j)])) continue;
            for (int t2 = 0; t2 < 3; ++t2) {
                if (structZero(qc[t2])) continue;
                const Id term = mul(pc[static_cast<std::size_t>(j)],
                                    qc[t2]);
                Id& slot = nc[static_cast<std::size_t>(j + t2)];
                slot = structZero(slot) ? term : add(slot, term);
            }
        }
        return antiderParamPolyOverSqrtQuad(nc, ndeg, A, B, C, base);
    }
    return NIL;
}
// Integer exponent of a PowI/Pow node, when it has one.
inline bool Engine::powIntExp(Id f, int& e) {
    const Node nd = t[f];
    if (nd.op == Op::PowI) { e = nd.n; return true; }
    long double v;
    if (nd.op == Op::Pow && boundVal(nd.b, v) &&
        v == std::floor(v) && std::fabs(v) <= 64.0L) {
        e = static_cast<int>(v);
        return true;
    }
    return false;
}
// Heavy pass, item 1 part 11: polynomial numerator over a
// binomial denominator, P(x) / (x^m * (alpha*x^n + beta)) with
// n >= 3, m >= 0, deg P <= 16 and every coefficient x-free --
// the largest family in the symbolic Timofeev gap re-measured
// this round (1/(a^3+x^3), x/(a^4+x^4), 1/(x^2*(a^5+x^5)), ...
// 25 of the 118 gap cases). Real partial fractions over the
// roots of x^n = s (s = -beta/alpha): with rho = |s|^(1/n) and
// root angles theta (2*pi*j/n when s > 0, (2*j-1)*pi/n when
// s < 0), conjugate pairs give
//   int x^k/(x^n-s) = eps*rho^(k-n+1)/n *
//     [ real-root ln terms
//       + sum_pairs (2*cos((k+1)*theta)*x - 2*rho*cos(k*theta))
//                   / (x^2 - 2*rho*cos(theta)*x + rho^2) ]
// with eps = sign(s); each pair integrates in closed form
// (ln|quad| and atan((x-rho*cos theta)/(rho*sin theta)), since
// the quad discriminant is 4*rho^2*sin^2(theta)). deg P >= n
// divides first; m > 0 reduces by
//   P/(x^m*B) = P/(beta*x^m) - (alpha/beta) * x^(n-m)*P/B
// (recursing on m-n while m > n). Branch: signOf(s) picks the
// real form when provable; otherwise the branch whose rho^n
// looks positive is returned with the explicit condition
// rho^n > 0 registered (both a^3+x^3 and x^3-a^3 get a^3 > 0),
// as in part 2. alpha/beta bound to 0 degenerate to a Laurent
// polynomial, integrated term by term. Domain: denominator
// != 0 on the interval, as in the integrand.
inline Id Engine::antiderParamBinomial(Id num, Id den) {
    std::vector<Id> dc;
    int ddeg = -1;
    if (!polyParamCoeffs(den, 12, dc, ddeg) || ddeg < 3) return NIL;
    int m = -1, hi = -1;
    for (int k = 0; k <= ddeg; ++k) {
        if (structZero(dc[static_cast<std::size_t>(k)])) continue;
        if (m < 0) m = k;
        else if (hi < 0) hi = k;
        else return NIL;  // more than two terms
    }
    if (hi < 0) return NIL;  // monomial denominator: other rules
    const int n = hi - m;
    if (n < 3) return NIL;
    const Id alpha = dc[static_cast<std::size_t>(hi)];
    const Id beta = dc[static_cast<std::size_t>(m)];
    std::vector<Id> pc;
    int pdeg = -1;
    if (!polyParamCoeffs(num, 16, pc, pdeg)) return NIL;
    if (pdeg < 0) return cst(0);
    auto boundZero = [this](Id e) {
        long double v;
        return boundVal(e, v) && v == 0.0L;
    };
    // Laurent termwise integral of sum_k p[k] x^(k-shift) / c.
    auto laurent = [this](const std::vector<Id>& p, int pd, int shift,
                          Id c) {
        Id result = 0;
        bool have = false;
        for (int k = 0; k <= pd; ++k) {
            if (structZero(p[static_cast<std::size_t>(k)])) continue;
            const int e = k - shift;
            Id term;
            if (e == -1)
                term = mul(dv(p[static_cast<std::size_t>(k)], c),
                           mk(Op::Ln, mk(Op::Abs, X)));
            else
                term = dv(mul(dv(p[static_cast<std::size_t>(k)], c),
                              ipw(X, e + 1)),
                          cst(static_cast<long double>(e) + 1.0L));
            result = have ? add(result, term) : term;
            have = true;
        }
        return have ? result : cst(0);
    };
    if (boundZero(alpha)) return laurent(pc, pdeg, m, beta);
    if (boundZero(beta)) return laurent(pc, pdeg, hi, alpha);
    if (hasUnboundParam(alpha)) addCond(0, alpha);  // alpha != 0
    if (m > 0 && hasUnboundParam(beta)) addCond(0, beta);  // beta != 0
    // Core: int Q(x)/(alpha*x^n + beta) dx, Q coeffs q[0..qd].
    auto core = [&](const std::vector<Id>& qin, int qd) {
        std::vector<Id> r(static_cast<std::size_t>(std::max(qd + 1, n)),
                          cst(0));
        for (int k = 0; k <= qd; ++k)
            r[static_cast<std::size_t>(k)] =
                qin[static_cast<std::size_t>(k)];
        Id result = 0;
        bool have = false;
        auto accum = [&](Id term) {
            if (structZero(term)) return;
            result = have ? add(result, term) : term;
            have = true;
        };
        for (int k = qd; k >= n; --k) {
            if (structZero(r[static_cast<std::size_t>(k)])) continue;
            const Id qq = dv(r[static_cast<std::size_t>(k)], alpha);
            accum(dv(mul(qq, ipw(X, k - n + 1)),
                     cst(static_cast<long double>(k - n) + 1.0L)));
            r[static_cast<std::size_t>(k - n)] = sub(
                r[static_cast<std::size_t>(k - n)], mul(qq, beta));
        }
        bool remZero = true;
        for (int k = 0; k < n; ++k)
            if (!structZero(r[static_cast<std::size_t>(k)]))
                remZero = false;
        if (remZero) return have ? result : cst(0);
        const Id s = dv(ng(beta), alpha);  // roots solve x^n = s
        const int sgn = signOf(expandPoly(s));
        bool posBranch;
        if (sgn == 1) {
            posBranch = true;
        } else if (sgn == -1) {
            posBranch = false;
        } else {
            std::function<bool(Id, int)> looksNeg =
                [&](Id e, int d) -> bool {
                if (d > 16) return false;
                long double v;
                if (boundVal(e, v)) return v < 0.0L;
                const Node nd = t[e];
                if (nd.op == Op::Neg) return true;
                if (nd.op == Op::Mul || nd.op == Op::Div)
                    return looksNeg(nd.a, d + 1) != looksNeg(nd.b, d + 1);
                if (nd.op == Op::PowI && nd.n % 2 != 0)
                    return looksNeg(nd.a, d + 1);
                return false;
            };
            posBranch = looksNeg(beta, 0) != looksNeg(alpha, 0);
        }
        const Id u = expandPoly(posBranch ? s : dv(beta, alpha));
        long double uv;
        if (!(boundVal(u, uv) && uv > 0.0L))
            addCond(2, u);  // rho^n = u > 0
        const Id rho = pw(u, cst(1.0L / static_cast<long double>(n)));
        const long double pi = acosl(-1.0L);
        auto snap = [](long double v) {
            return fabsl(v) < 1e-15L ? 0.0L : v;
        };
        for (int k = 0; k < n; ++k) {
            if (structZero(r[static_cast<std::size_t>(k)])) continue;
            Id scale = dv(r[static_cast<std::size_t>(k)],
                          mul(alpha, cst(static_cast<long double>(n))));
            if (!posBranch) scale = ng(scale);
            const int e = k - n + 1;
            if (e > 0) scale = mul(scale, ipw(rho, e));
            else if (e < 0) scale = dv(scale, ipw(rho, -e));
            if (posBranch) {
                accum(mul(scale, mk(Op::Ln, mk(Op::Abs, sub(X, rho)))));
                if (n % 2 == 0) {
                    const Id c = (e % 2 != 0) ? ng(scale) : scale;
                    accum(mul(c, mk(Op::Ln, mk(Op::Abs, add(X, rho)))));
                }
            } else if (n % 2 == 1) {
                const Id c = (e % 2 == 0) ? ng(scale) : scale;
                accum(mul(c, mk(Op::Ln, mk(Op::Abs, add(X, rho)))));
            }
            for (int j = 1;; ++j) {
                const long double theta =
                    posBranch
                        ? 2.0L * pi * j / n
                        : pi * (2 * j - 1) / n;
                if (theta >= pi - 1e-18L) break;
                const long double cth = cosl(theta);
                const long double sth = sinl(theta);
                const long double ck1 = snap(cosl((k + 1) * theta));
                const long double ck = snap(cosl(k * theta));
                const Id quad =
                    add(sub(ipw(X, 2),
                            mul(mul(cst(2.0L * snap(cth)), rho), X)),
                        ipw(rho, 2));
                if (ck1 != 0.0L)
                    accum(mul(mul(scale, cst(ck1)),
                              mk(Op::Ln, mk(Op::Abs, quad))));
                const long double ac = 2.0L * (ck1 * cth - ck) / sth;
                if (fabsl(ac) > 1e-15L) {
                    const Id arg =
                        dv(sub(X, mul(cst(snap(cth)), rho)),
                           mul(cst(sth), rho));
                    accum(mul(mul(scale, cst(ac)), mk(Op::Atan, arg)));
                }
            }
        }
        return have ? result : cst(0);
    };
    if (m == 0) return core(pc, pdeg);
    Id result = 0;
    bool have = false;
    Id factor = cst(1);
    int mm = m;
    while (mm > n) {
        const Id term = mul(factor, laurent(pc, pdeg, mm, beta));
        result = have ? add(result, term) : term;
        have = true;
        factor = mul(factor, ng(dv(alpha, beta)));
        mm -= n;
    }
    const Id term = mul(factor, laurent(pc, pdeg, mm, beta));
    result = have ? add(result, term) : term;
    std::vector<Id> q(static_cast<std::size_t>(n - mm + pdeg) + 1,
                      cst(0));
    for (int k = 0; k <= pdeg; ++k)
        q[static_cast<std::size_t>(n - mm + k)] =
            pc[static_cast<std::size_t>(k)];
    const Id cterm = mul(mul(factor, ng(dv(alpha, beta))),
                         core(q, n - mm + pdeg));
    return add(result, cterm);
}
// Heavy pass, item 1 part 4: square root of the symbolic
// quadratic, Q = A*x^2 + B*x + C with every coefficient x-free:
// (p*x+q)/sqrt(Q) and sqrt(Q) itself, so int(1/sqrt(a+x^2),1),
// int(1/sqrt(a-x^2),1) and int(sqrt(a+x^2),1) close where only
// the numeric versions did. With u = 2*A*x + B, D = 4*A*C - B^2:
//   core = int dx/sqrt(Q)
//     A > 0: ln|2*sqrt(A)*sqrt(Q) + u| / sqrt(A)
//     A < 0: -asin(u/sqrt(-D)) / sqrt(-A)   (then -D > 0 on the
//            real domain Q > 0, since 4*A*Q = u^2 + D)
//   int (p*x+q)/sqrt(Q) = p*sqrt(Q)/A + (q - p*B/(2*A)) * core
//   int sqrt(Q)         = u*sqrt(Q)/(4*A) + D/(8*A) * core
// A fully bound picks the branch by its sign (a bound negative
// gets the real asin form, never NaN from sqrt(A)); A still
// symbolic returns the A > 0 log form with the explicit
// condition A > 0 registered, as in part 2. A bound to 0 makes
// Q really linear (or constant) and that exact form is used
// instead of dividing by A. Domain: Q > 0 on the interval for
// the quotient (Q >= 0 for sqrt(Q) alone), as in the integrand;
// the core condition is registered only when the core term is
// actually used (a pure p*x numerator, or D = 0 for sqrt(Q),
// registers nothing).
inline bool Engine::boundVal(Id e, long double& v) {
    if (hasUnboundParam(e) || hasFreeYZ(e)) return false;
    v = evalL(e);
    return true;
}
inline Id Engine::antiderParamSqrtQuadCore(Id A, Id B, Id C, Id den) {
    const Id u = add(mul(mul(cst(2), A), X), B);
    long double av;
    if (boundVal(A, av)) {
        if (av > 0.0L) {
            const Id s = mk(Op::Sqrt, A);
            return dv(mk(Op::Ln, mk(Op::Abs,
                                    add(mul(mul(cst(2), s), mk(Op::Sqrt, den)), u))),
                      s);
        }
        if (av < 0.0L) {
            const Id D = sub(mul(cst(4), mul(A, C)), ipw(B, 2));
            return dv(ng(mk(Op::Asin, dv(u, mk(Op::Sqrt, ng(D))))),
                      mk(Op::Sqrt, ng(A)));
        }
        return NIL;  // A = 0: callers use the linear form
    }
    // A provably <= 0 (e.g. -a^2 from 1-(a*x+b)^2, part 9):
    // the asin branch is the real one, under -A > 0.
    if (signOf(A) == -1) {
        const Id D = expandPoly(sub(mul(cst(4), mul(A, C)), ipw(B, 2)));
        addCond(2, expandPoly(ng(A)));  // -A > 0
        return dv(ng(mk(Op::Asin, dv(u, mk(Op::Sqrt, expandPoly(ng(D)))))),
                  mk(Op::Sqrt, expandPoly(ng(A))));
    }
    const Id s = mk(Op::Sqrt, A);
    addCond(2, A);  // A > 0
    return dv(mk(Op::Ln, mk(Op::Abs,
                            add(mul(mul(cst(2), s), mk(Op::Sqrt, den)), u))),
              s);
}
// Heavy pass, item 1 part 5: polynomial numerator of degree
// >= 2 over sqrt(Q), P(x)/sqrt(A*x^2+B*x+C), every coefficient
// x-free. Reduction ansatz F = R(x)*sqrt(Q) + k*core with
// core = int dx/sqrt(Q) (part 4) and deg R = deg P - 1:
//   F' = [R'*Q + R*(A*x + B/2) + k] / sqrt(Q),
// so matching coefficients of x^(j+1) gives the triangular
// recurrence, solved from the top down,
//   (j+1)*A*r_j = p_{j+1} - (j+3/2)*B*r_{j+1} - (j+2)*C*r_{j+2},
// and k = p_0 - C*r_1 - (B/2)*r_0 from the constant term.
// A bound to 0 makes Q really linear: then deg R = deg P, k = 0
// and B*(j+1/2)*r_j = p_j - (j+1)*C*r_{j+1}; B bound to 0 too
// divides the integrated polynomial by sqrt(C). An unbound A
// registers A != 0 when k = 0 (no core term), otherwise the
// core's own A > 0 condition covers it; an unbound B in the
// linear case registers B != 0. Domain: Q > 0 on the interval,
// as in the integrand. Degree cap: 16, but only 10 when both B
// and C are nonzero -- there each r_j references r_{j+1} and
// r_{j+2}, so the printed tree grows Fibonacci-style (measured
// 307 KB at degree 16 fully generic, 15 KB at degree 10, vs
// ~1-3 KB at degree 16 when B = 0 or C = 0 collapses the
// recurrence to a single chain). Past the cap, or for a
// non-polynomial numerator, refuses (NIL), never a wrong form.
inline Id Engine::antiderParamPolyOverSqrtQuad(const std::vector<Id>& nc, int ndeg,
                                Id A, Id B, Id C, Id den) {
    auto buildPoly = [this](const std::vector<Id>& r) {
        Id result = 0;
        bool have = false;
        for (std::size_t j = 0; j < r.size(); ++j) {
            if (structZero(r[j])) continue;
            const Id term = j == 0 ? r[j] : mul(r[j], ipw(X, static_cast<int>(j)));
            result = have ? add(result, term) : term;
            have = true;
        }
        return have ? result : cst(0);
    };
    long double av = 0.0L, bv = 0.0L;
    if (boundVal(A, av) && av == 0.0L) {
        if (boundVal(B, bv) && bv == 0.0L) {
            std::vector<Id> q(nc.begin(), nc.begin() + ndeg + 1);
            for (std::size_t k = 0; k < q.size(); ++k)
                q[k] = dv(q[k], mul(cst(static_cast<long double>(k) + 1.0L),
                                    mk(Op::Sqrt, C)));
            // q[k] is now the x^(k+1) coefficient.
            std::vector<Id> r(static_cast<std::size_t>(ndeg) + 2, cst(0));
            for (std::size_t k = 0; k < q.size(); ++k) r[k + 1] = q[k];
            return buildPoly(r);
        }
        if (!boundVal(B, bv)) addCond(0, B);  // B != 0
        std::vector<Id> r(static_cast<std::size_t>(ndeg) + 2, cst(0));
        for (int j = ndeg; j >= 0; --j) {
            Id rhs = nc[static_cast<std::size_t>(j)];
            if (!structZero(C) && !structZero(r[static_cast<std::size_t>(j) + 1]))
                rhs = sub(rhs, mul(mul(cst(static_cast<long double>(j) + 1.0L), C),
                                   r[static_cast<std::size_t>(j) + 1]));
            r[static_cast<std::size_t>(j)] =
                dv(rhs, mul(B, cst(static_cast<long double>(j) + 0.5L)));
        }
        return mul(buildPoly(r), mk(Op::Sqrt, den));
    }
    std::vector<Id> r(static_cast<std::size_t>(ndeg) + 2, cst(0));
    for (int j = ndeg - 1; j >= 0; --j) {
        Id rhs = nc[static_cast<std::size_t>(j) + 1];
        if (!structZero(B) && !structZero(r[static_cast<std::size_t>(j) + 1]))
            rhs = sub(rhs, mul(mul(cst(static_cast<long double>(j) + 1.5L), B),
                               r[static_cast<std::size_t>(j) + 1]));
        if (!structZero(C) && !structZero(r[static_cast<std::size_t>(j) + 2]))
            rhs = sub(rhs, mul(mul(cst(static_cast<long double>(j) + 2.0L), C),
                               r[static_cast<std::size_t>(j) + 2]));
        r[static_cast<std::size_t>(j)] =
            dv(rhs, mul(cst(static_cast<long double>(j) + 1.0L), A));
    }
    Id k = nc[0];
    if (!structZero(C) && !structZero(r[1])) k = sub(k, mul(C, r[1]));
    if (!structZero(B) && !structZero(r[0]))
        k = sub(k, dv(mul(B, r[0]), cst(2)));
    Id result = mul(buildPoly(r), mk(Op::Sqrt, den));
    if (structZero(k)) {
        if (!boundVal(A, av)) addCond(0, A);  // A != 0
        return result;
    }
    const Id core = antiderParamSqrtQuadCore(A, B, C, den);
    if (core == NIL) return NIL;
    return add(result, mul(k, core));
}
// int (p*x+q)/sqrt(Q) dx, num affine with x-free coefficients;
// a polynomial numerator of degree >= 2 goes through the
// part-5 reduction above.
inline Id Engine::antiderParamAffineOverSqrtQuad(Id num, Id den) {
    Id p, q, A, B, C;
    if (!quadParam(den, A, B, C)) return NIL;
    {
        std::vector<Id> nc;
        int ndeg = -1;
        if (polyParamCoeffs(num, 16, nc, ndeg) && ndeg >= 2 &&
            (ndeg <= 10 || structZero(B) || structZero(C)))
            return antiderParamPolyOverSqrtQuad(nc, ndeg, A, B, C, den);
    }
    if (!linParam(num, p, q)) return NIL;
    long double av;
    if (boundVal(A, av) && av == 0.0L) {
        // Q = B*x + C really: (p*x+q) = p/B*(B*x+C) + (q-p*C/B).
        long double bv;
        if (boundVal(B, bv) && bv == 0.0L)
            return dv(add(mul(dv(p, cst(2)), ipw(X, 2)), mul(q, X)),
                      mk(Op::Sqrt, C));
        if (hasUnboundParam(B)) addCond(0, B);  // B != 0
        const Id sq = mk(Op::Sqrt, den);
        Id result = dv(mul(mul(cst(2), sub(q, dv(mul(p, C), B))), sq), B);
        if (!structZero(p))
            result = add(result, dv(mul(mul(cst(2), p), mul(den, sq)),
                                    mul(cst(3), ipw(B, 2))));
        return result;
    }
    const Id rem = structZero(p) ? q : sub(q, dv(mul(p, B), mul(cst(2), A)));
    Id result = 0;
    bool have = false;
    if (!structZero(p)) {
        result = dv(mul(p, mk(Op::Sqrt, den)), A);
        have = true;
    }
    if (!structZero(rem)) {
        const Id core = antiderParamSqrtQuadCore(A, B, C, den);
        if (core == NIL) return NIL;
        const Id term = mul(rem, core);
        result = have ? add(result, term) : term;
        have = true;
    }
    return have ? result : cst(0);
}
// int sqrt(Q) dx.
inline Id Engine::antiderParamSqrtQuad(Id den) {
    Id A, B, C;
    if (!quadParam(den, A, B, C)) return NIL;
    long double av;
    if (boundVal(A, av) && av == 0.0L) {
        long double bv;
        if (boundVal(B, bv) && bv == 0.0L)
            return mul(X, mk(Op::Sqrt, C));
        if (hasUnboundParam(B)) addCond(0, B);  // B != 0
        return dv(mul(mul(cst(2), den), mk(Op::Sqrt, den)),
                  mul(cst(3), B));
    }
    const Id u = add(mul(mul(cst(2), A), X), B);
    const Id D = expandPoly(sub(mul(cst(4), mul(A, C)), ipw(B, 2)));
    Id result = dv(mul(u, mk(Op::Sqrt, den)), mul(cst(4), A));
    if (!structZero(D)) {
        const Id core = antiderParamSqrtQuadCore(A, B, C, den);
        if (core == NIL) return NIL;
        result = add(result, dv(mul(D, core), mul(cst(8), A)));
    }
    return result;
}

// Heavy pass, item 1 part 6: polynomial times exp/trig/hyperbolic
// of an affine argument with symbolic coefficients, and the
// exp x trig/hyperbolic product -- P(x)*exp(L), P(x)*sin(L),
// P(x)*cos(L), P(x)*sinh(L), P(x)*cosh(L), P(x)*exp(L1)*sin(L2)
// (and cos/sinh/cosh), L = A*x+B with A, B x-free, deg P <= 16,
// every coefficient of P x-free. So int(x*exp(a*x),1),
// int(x^2*sin(a*x),1) and int(exp(a*x)*sin(b*x),1) close where
// only the numeric versions did. Undetermined coefficients,
// solved from the top degree down (each level references only
// the level above, so the printed tree is O(deg^2)):
//   exp:        F = Q*exp(L),          A*q_j + (j+1)*q_{j+1} = p_j
//   sin/cos:    F = Q*sin(L)+R*cos(L),
//               Q' - A*R = P_sin, R' + A*Q = P_cos
//   sinh/cosh:  F = Q*sinh(L)+R*cosh(L),
//               Q' + A*R = P_sinh, R' + A*Q = P_cosh
//   exp x trig: F = exp(L1)*(Q*sin(L2)+R*cos(L2)),
//               Q' + A1*Q - A2*R = P_sin, R' + A1*R + A2*Q = P_cos,
//               2x2 system per level, det = A1^2 + A2^2
//   exp x hyp:  same with +A2*R, det = A1^2 - A2^2.
// A bound to 0 makes the factor the constant F(B) and the
// polynomial is integrated times it (exp x trig delegates to
// the single-factor rule when either slope is bound to 0); an
// unbound A registers A != 0, resp. det != 0 for the product.
// A bound det = 0 (exp(x)*sinh(x) with bound parameters, the
// resonant case) refuses: definite integrals fall back to
// quadrature, never a silently wrong form. Domain: all real x,
// no branch -- exp/trig/hyperbolic of an affine argument.
inline Id Engine::polyFromCoeffs(const std::vector<Id>& r) {
    Id result = 0;
    bool have = false;
    for (std::size_t j = 0; j < r.size(); ++j) {
        if (structZero(r[j])) continue;
        const Id term = j == 0 ? r[j] : mul(r[j], ipw(X, static_cast<int>(j)));
        result = have ? add(result, term) : term;
        have = true;
    }
    return have ? result : cst(0);
}
// Integral of P alone (coefficients pc[0..pdeg]) times an x-free
// constant factor: the A-bound-to-0 degenerate case.
inline Id Engine::antiderParamPolyTimesConst(const std::vector<Id>& pc, int pdeg, Id k) {
    std::vector<Id> r(static_cast<std::size_t>(pdeg) + 2, cst(0));
    for (int j = 0; j <= pdeg; ++j)
        r[static_cast<std::size_t>(j) + 1] =
            dv(mul(k, pc[static_cast<std::size_t>(j)]),
               cst(static_cast<long double>(j) + 1.0L));
    return polyFromCoeffs(r);
}
inline Id Engine::antiderParamPolyExpTrig(Id f) {
    std::vector<Id> fs;
    flatten(f, fs);
    struct Special { Op op; Id L, A, B; };
    std::vector<Special> sp;
    Id poly = 0;
    bool hp = false;
    for (Id q : fs) {
        const Node qn = t[q];
        Id A, B;
        if ((qn.op == Op::Exp || qn.op == Op::Sin || qn.op == Op::Cos ||
             qn.op == Op::Sinh || qn.op == Op::Cosh) &&
            linParam(qn.a, A, B) && !isC(A, 0)) {
            sp.push_back({qn.op, qn.a, A, B});
        } else {
            poly = hp ? mul(poly, q) : q;
            hp = true;
        }
    }
    if (sp.empty() || sp.size() > 2) return NIL;
    const Special* ex = nullptr;
    const Special* tr = nullptr;
    for (const Special& s : sp) {
        if (s.op == Op::Exp) { if (ex) return NIL; ex = &s; }
        else { if (tr) return NIL; tr = &s; }
    }
    std::vector<Id> pc;
    int pdeg = -1;
    if (!polyParamCoeffs(hp ? poly : cst(1), 16, pc, pdeg)) return NIL;
    if (pdeg < 0) return cst(0);
    auto boundZero = [this](Id e) {
        long double v;
        return boundVal(e, v) && v == 0.0L;
    };
    // Single factor.
    if (!ex || !tr) {
        const Special& s = ex ? *ex : *tr;
        if (boundZero(s.A))
            return antiderParamPolyTimesConst(pc, pdeg, mk(s.op, s.B));
        long double av;
        if (!boundVal(s.A, av)) addCond(0, s.A);  // A != 0
        if (ex) {
            std::vector<Id> q(static_cast<std::size_t>(pdeg) + 2, cst(0));
            for (int j = pdeg; j >= 0; --j) {
                Id rhs = pc[static_cast<std::size_t>(j)];
                if (!structZero(q[static_cast<std::size_t>(j) + 1]))
                    rhs = sub(rhs, mul(cst(static_cast<long double>(j) + 1.0L),
                                       q[static_cast<std::size_t>(j) + 1]));
                q[static_cast<std::size_t>(j)] = dv(rhs, s.A);
            }
            return mul(polyFromCoeffs(q), mk(Op::Exp, s.L));
        }
        const bool hyp = s.op == Op::Sinh || s.op == Op::Cosh;
        const bool first = s.op == Op::Sin || s.op == Op::Sinh;
        // F = Q*F1 + R*F2 with (F1,F2) = (sin,cos) or (sinh,cosh):
        //   trig: Q' - A*R = Ps, R' + A*Q = Pc
        //   hyp:  Q' + A*R = Ps, R' + A*Q = Pc
        std::vector<Id> q(static_cast<std::size_t>(pdeg) + 2, cst(0));
        std::vector<Id> r(static_cast<std::size_t>(pdeg) + 2, cst(0));
        for (int j = pdeg; j >= 0; --j) {
            const Id ps = first ? pc[static_cast<std::size_t>(j)] : cst(0);
            const Id pcc = first ? cst(0) : pc[static_cast<std::size_t>(j)];
            const Id dq = mul(cst(static_cast<long double>(j) + 1.0L),
                              q[static_cast<std::size_t>(j) + 1]);
            const Id dr = mul(cst(static_cast<long double>(j) + 1.0L),
                              r[static_cast<std::size_t>(j) + 1]);
            // A*q_j = Pc - R'_{j} coefficient; sign of R term:
            q[static_cast<std::size_t>(j)] = dv(sub(pcc, dr), s.A);
            r[static_cast<std::size_t>(j)] =
                hyp ? dv(sub(ps, dq), s.A) : dv(sub(dq, ps), s.A);
        }
        const Op op1 = hyp ? Op::Sinh : Op::Sin;
        const Op op2 = hyp ? Op::Cosh : Op::Cos;
        return add(mul(polyFromCoeffs(q), mk(op1, s.L)),
                   mul(polyFromCoeffs(r), mk(op2, s.L)));
    }
    // exp(L1) x trig/hyp(L2).
    if (boundZero(ex->A))
        return antiderParamPolyExpTrig(
            mul(hp ? poly : cst(1),
                mul(mk(Op::Exp, ex->B), mk(tr->op, tr->L))));
    if (boundZero(tr->A))
        return antiderParamPolyExpTrig(
            mul(hp ? poly : cst(1),
                mul(mk(tr->op, tr->B), mk(Op::Exp, ex->L))));
    const bool hyp = tr->op == Op::Sinh || tr->op == Op::Cosh;
    const bool first = tr->op == Op::Sin || tr->op == Op::Sinh;
    const Id det = hyp ? sub(ipw(ex->A, 2), ipw(tr->A, 2))
                       : add(ipw(ex->A, 2), ipw(tr->A, 2));
    long double dvv;
    if (boundVal(det, dvv) && dvv == 0.0L) return NIL;  // resonant
    if (!boundVal(det, dvv)) addCond(0, det);  // det != 0
    // Per level: [A1, -+A2; A2, A1] [q_j; r_j] = [Ps - (j+1)q_{j+1};
    // Pc - (j+1)r_{j+1}] with -A2 for trig, +A2 for hyp.
    std::vector<Id> q(static_cast<std::size_t>(pdeg) + 2, cst(0));
    std::vector<Id> r(static_cast<std::size_t>(pdeg) + 2, cst(0));
    for (int j = pdeg; j >= 0; --j) {
        const Id ps = first ? pc[static_cast<std::size_t>(j)] : cst(0);
        const Id pcc = first ? cst(0) : pc[static_cast<std::size_t>(j)];
        const Id u = sub(ps, mul(cst(static_cast<long double>(j) + 1.0L),
                                 q[static_cast<std::size_t>(j) + 1]));
        const Id v = sub(pcc, mul(cst(static_cast<long double>(j) + 1.0L),
                                  r[static_cast<std::size_t>(j) + 1]));
        q[static_cast<std::size_t>(j)] = dv(
            hyp ? sub(mul(ex->A, u), mul(tr->A, v))
                : add(mul(ex->A, u), mul(tr->A, v)), det);
        r[static_cast<std::size_t>(j)] =
            dv(sub(mul(ex->A, v), mul(tr->A, u)), det);
    }
    const Op op1 = hyp ? Op::Sinh : Op::Sin;
    const Op op2 = hyp ? Op::Cosh : Op::Cos;
    return mul(mk(Op::Exp, ex->L),
               add(mul(polyFromCoeffs(q), mk(op1, tr->L)),
                   mul(polyFromCoeffs(r), mk(op2, tr->L))));
}
// Heavy pass, item 1 part 7: the rest of scope (b) -- trig x trig
// and hyperbolic x hyperbolic, and polynomial x ln(L)^k, with
// symbolic coefficients.
//
// Trig/hyp product: P(x)*F1(L1)*F2(L2), F1,F2 both trig or both
// hyperbolic, L1/L2 affine with x-free slopes, deg P <= 16.
// Product-to-sum turns it into two P(x)*F(L1+-L2) terms, closed
// by the part-6 rule (which also handles a slope bound to 0,
// e.g. a = b bound in sin(a*x)*cos(b*x), as polynomial times a
// constant; an unbound sum/difference slope registers the
// A1+-A2 != 0 condition that rule needs). Mixed trig x
// hyperbolic and exp x trig x trig refuse (NIL). Domain: all
// real x, no branch.
inline Id Engine::antiderParamPolyTrigTrig(Id f) {
    std::vector<Id> fs;
    flatten(f, fs);
    struct Special { Op op; Id A, B; };
    std::vector<Special> sp;
    Id poly = 0;
    bool hp = false;
    for (Id q : fs) {
        const Node qn = t[q];
        Id A, B;
        if ((qn.op == Op::Sin || qn.op == Op::Cos ||
             qn.op == Op::Sinh || qn.op == Op::Cosh) &&
            linParam(qn.a, A, B) && !isC(A, 0)) {
            sp.push_back({qn.op, A, B});
        } else {
            poly = hp ? mul(poly, q) : q;
            hp = true;
        }
    }
    if (sp.size() != 2) return NIL;
    const bool hyp1 = sp[0].op == Op::Sinh || sp[0].op == Op::Cosh;
    const bool hyp2 = sp[1].op == Op::Sinh || sp[1].op == Op::Cosh;
    if (hyp1 != hyp2) return NIL;  // mixed trig x hyperbolic
    std::vector<Id> pc;
    int pdeg = -1;
    if (!polyParamCoeffs(hp ? poly : cst(1), 16, pc, pdeg)) return NIL;
    if (pdeg < 0) return cst(0);
    Special s1 = sp[0], s2 = sp[1];
    // Normalise the mixed pair to sin x cos / sinh x cosh.
    if ((s1.op == Op::Cos && s2.op == Op::Sin) ||
        (s1.op == Op::Cosh && s2.op == Op::Sinh))
        std::swap(s1, s2);
    // Build L1+-L2 from slopes/intercepts, folding equal or
    // opposite parts (sin(a*x)*cos(a*x) must not register the
    // impossible condition a-a != 0; its difference term is the
    // constant cos(0)).
    auto isNegOf = [this](Id u, Id v) {
        return (t[u].op == Op::Neg && t[u].a == v) ||
               (t[v].op == Op::Neg && t[v].a == u);
    };
    auto sumPart = [&](Id u, Id v) {
        if (u == v) return mul(cst(2), u);
        if (isNegOf(u, v)) return cst(0);
        return add(u, v);
    };
    auto difPart = [&](Id u, Id v) {
        if (u == v) return cst(0);
        if (isNegOf(u, v)) return mul(cst(2), u);
        return sub(u, v);
    };
    auto affine = [this](Id slope, Id intercept) {
        if (isC(slope, 0)) return intercept;
        if (isC(intercept, 0)) return mul(slope, X);
        return add(mul(slope, X), intercept);
    };
    const Id sum = affine(sumPart(s1.A, s2.A), sumPart(s1.B, s2.B));
    const Id dif = affine(difPart(s1.A, s2.A), difPart(s1.B, s2.B));
    // (sign, op, argument) of the two product-to-sum terms.
    struct Term { int sign; Op op; Id arg; };
    std::vector<Term> terms;
    if (!hyp1) {
        if (s1.op == Op::Sin && s2.op == Op::Sin)
            terms = {{1, Op::Cos, dif}, {-1, Op::Cos, sum}};
        else if (s1.op == Op::Cos && s2.op == Op::Cos)
            terms = {{1, Op::Cos, dif}, {1, Op::Cos, sum}};
        else  // sin x cos
            terms = {{1, Op::Sin, sum}, {1, Op::Sin, dif}};
    } else {
        if (s1.op == Op::Sinh && s2.op == Op::Sinh)
            terms = {{1, Op::Cosh, sum}, {-1, Op::Cosh, dif}};
        else if (s1.op == Op::Cosh && s2.op == Op::Cosh)
            terms = {{1, Op::Cosh, sum}, {1, Op::Cosh, dif}};
        else  // sinh x cosh
            terms = {{1, Op::Sinh, sum}, {1, Op::Sinh, dif}};
    }
    Id result = 0;
    bool have = false;
    for (const Term& tm : terms) {
        // A constant argument (equal/opposite slopes folded
        // above) is polynomial times a constant factor.
        const Id r = !t[tm.arg].hasX
            ? antiderParamPolyTimesConst(pc, pdeg, mk(tm.op, tm.arg))
            : antiderParamPolyExpTrig(
                  mul(hp ? poly : cst(1), mk(tm.op, tm.arg)));
        if (r == NIL) return NIL;
        const Id scaled = mul(cst(0.5L), tm.sign < 0 ? ng(r) : r);
        result = have ? add(result, scaled) : scaled;
        have = true;
    }
    return result;
}
// Polynomial x ln(L)^k, 1 <= k <= 4, L = A*x+B affine with A, B
// x-free, deg P <= 16, coefficients x-free. Also ln|L| (same
// derivative A/L). Recursion on k: with Q' = P and the division
// Q = L*S + rem (rem x-free),
//   int P*ln(L)^k = (Q - rem)*ln(L)^k - k*A*int S*ln(L)^(k-1),
// since int rem*ln(L)^(k-1)/L = rem*ln(L)^k/(k*A) cancels the
// rem part. S has degree deg P, so the recursion is on k only.
// A bound to 0 makes ln(L) the constant ln(B) (resp. ln|B|) and
// the polynomial is integrated times it; an unbound A registers
// A != 0. Domain: L > 0 (resp. L != 0 for ln|L|), as in the
// integrand's own domain. Distinct ln arguments, k > 4 and
// deg P > 16 refuse (NIL).
inline Id Engine::antiderParamPolyLnPowRec(const std::vector<Id>& pc, int pdeg,
                            Id A, Id B, Id lnNode, int k) {
    if (k == 0) return antiderParamPolyTimesConst(pc, pdeg, cst(1));
    // Q' = P, Q(0) = 0: q[j+1] = pc[j]/(j+1).
    std::vector<Id> q(static_cast<std::size_t>(pdeg) + 2, cst(0));
    for (int j = 0; j <= pdeg; ++j)
        q[static_cast<std::size_t>(j) + 1] =
            dv(pc[static_cast<std::size_t>(j)],
               cst(static_cast<long double>(j) + 1.0L));
    // Divide Q by L = A*x+B: Q = L*S + rem, deg S = pdeg.
    std::vector<Id> s(static_cast<std::size_t>(pdeg) + 1, cst(0));
    s[static_cast<std::size_t>(pdeg)] =
        dv(q[static_cast<std::size_t>(pdeg) + 1], A);
    for (int j = pdeg; j >= 1; --j)
        s[static_cast<std::size_t>(j) - 1] = dv(
            sub(q[static_cast<std::size_t>(j)],
                mul(B, s[static_cast<std::size_t>(j)])),
            A);
    const Id rem = sub(q[0], mul(B, s[0]));
    q[0] = sub(q[0], rem);  // Q - rem
    const Id head = mul(polyFromCoeffs(q), ipw(lnNode, k));
    const Id tail = antiderParamPolyLnPowRec(s, pdeg, A, B, lnNode, k - 1);
    return sub(head, mul(mul(cst(static_cast<long double>(k)), A), tail));
}
inline Id Engine::antiderParamPolyLn(Id f) {
    std::vector<Id> fs;
    flatten(f, fs);
    Id lnNode = 0, L = 0;
    bool haveLn = false, absLn = false;
    int k = 0;
    Id poly = 0;
    bool hp = false;
    for (Id q : fs) {
        const Node qn = t[q];
        Id base = 0;
        int e = 0;
        if (qn.op == Op::Ln) { base = q; e = 1; }
        else if (qn.op == Op::PowI && t[qn.a].op == Op::Ln &&
                 qn.n >= 1 && qn.n <= 4) { base = qn.a; e = qn.n; }
        else if (qn.op == Op::Pow && t[qn.a].op == Op::Ln &&
                 t[qn.b].op == Op::Const && qn.b != 0) {
            const long double ev = t[qn.b].v;
            if (ev >= 1.0L && ev <= 4.0L &&
                ev == static_cast<long double>(static_cast<int>(ev))) {
                base = qn.a;
                e = static_cast<int>(ev);
            }
        }
        if (base == 0) {
            poly = hp ? mul(poly, q) : q;
            hp = true;
            continue;
        }
        if (haveLn && base != lnNode) return NIL;  // distinct ln args
        if (!haveLn) {
            lnNode = base;
            const Id arg = t[base].a;
            absLn = t[arg].op == Op::Abs;
            L = absLn ? t[arg].a : arg;
            haveLn = true;
        }
        k += e;
        if (k > 4) return NIL;
    }
    if (!haveLn) return NIL;
    Id A, B;
    if (!linParam(L, A, B) || isC(A, 0)) return NIL;
    std::vector<Id> pc;
    int pdeg = -1;
    if (!polyParamCoeffs(hp ? poly : cst(1), 16, pc, pdeg)) return NIL;
    if (pdeg < 0) return cst(0);
    long double av;
    if (boundVal(A, av) && av == 0.0L) {
        const Id c = mk(Op::Ln, absLn ? mk(Op::Abs, B) : B);
        return antiderParamPolyTimesConst(pc, pdeg, ipw(c, k));
    }
    if (!boundVal(A, av)) addCond(0, A);  // A != 0
    return antiderParamPolyLnPowRec(pc, pdeg, A, B, lnNode, k);
}

// Heavy pass, item 1 part 8: symbolic exponent. Families:
//  (i) P(x)*(A*x+B)^c, deg P <= 16, A/B/c x-free (c may be a
//      parameter, a non-integer constant via sqrt(L), or a
//      negative integer via L^-n / P/L^n / P/L). Ansatz
//      F = Q(x)*L^(c+1) with (A*x+B)*Q' + (c+1)*A*Q = P, solved
//      descending: [A*(j+c+1)]*q_j + B*(j+1)*q_{j+1} = p_j.
//      A bound to 0 makes L^c the constant B^c; an unbound A or
//      c registers A != 0 and c+j+1 != 0 (j <= deg P). A bound
//      resonance c = -(j+1) switches to the u = L expansion of
//      P((u-B)/A), where that term integrates to ln|L| instead.
//      (sqrt(L))^c and (L^r)^c (r constant non-integer or odd
//      integer) read as L^(r*c), valid on L >= 0, the domain
//      where the integrand itself is real for symbolic c.
//  (ii) P(x)*x^a*ln(x)^k, 1 <= k <= 4, deg P <= 8, termwise in
//      x^(a+j)*ln(x)^k; a bound a+j = -1 gives ln(x)^(k+1)/(k+1).
//      Domain x > 0, as in the integrand.
//  (iii) ln(L)^c/L, L = A*x+B affine: ln(L)^(c+1)/(A*(c+1)), with
//      ln|ln(L)|/A at the bound resonance c = -1 (so 1/(x*ln(x))
//      with a parameter coefficient closes too). Domain L > 0
//      (and ln(L) != 0 at c = -1), as in the integrand.
//  (iv) Quadratic base Q = A*x^2+B*x+C to a symbolic power c:
//      odd P(x) times (A*x^2+C)^c by u = A*x^2+C (x^2 = (u-C)/A,
//      resonance c = -(j+1) bound gives ln|Q|), and P proportional
//      to Q' times Q^c for general B (k*Q^(c+1)/(c+1), k*ln|Q| at
//      c = -1 bound). Even P over (A*x^2+C)^c is hypergeometric
//      and refuses, as does everything else outside these forms.
inline bool Engine::sameExpr(Id a, Id b, int depth) const {
    if (a == b) return true;
    if (depth > 64) return false;
    const Node na = t[a];
    const Node nb = t[b];
    if (na.op != nb.op || na.n != nb.n) return false;
    if ((na.op == Op::CGammaInc || na.op == Op::SCHyp2F1) && na.v != nb.v) return false;
    if (na.op == Op::Const) return na.v == nb.v;
    if (na.op == Op::Var || na.op == Op::VarY || na.op == Op::VarZ ||
        na.op == Op::VarYp || na.op == Op::Param)
        return true;
    if (!sameExpr(na.a, nb.a, depth + 1)) return false;
    switch (na.op) {
        case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
        case Op::Pow: case Op::Hypot: case Op::Atan2: case Op::Max:
        case Op::Min: case Op::CGammaInc: case Op::SCHyp2F1:
            return sameExpr(na.b, nb.b, depth + 1);
        default: return true;
    }
}
// Coefficients r_j of R((u-shift)/scale), R given by rc[0..rdeg]:
// r_j = sum_{i>=j} rc[i]*C(i,j)*(-shift)^(i-j)/scale^i.
inline std::vector<Id> Engine::shiftCoeffs(const std::vector<Id>& rc, int rdeg,
                            Id shift, Id scale) {
    std::vector<Id> r(static_cast<std::size_t>(rdeg) + 1, cst(0));
    std::vector<char> have(static_cast<std::size_t>(rdeg) + 1, 0);
    for (int i = 0; i <= rdeg; ++i) {
        if (structZero(rc[static_cast<std::size_t>(i)])) continue;
        long double binom = 1.0L;
        for (int j = i; j >= 0; --j) {
            // binom = C(i, j) walking j down from i.
            if (j < i) binom = binom * (j + 1) / (i - j);
            Id term = mul(rc[static_cast<std::size_t>(i)],
                          cst((i - j) % 2 ? -binom : binom));
            if (i - j > 0) term = mul(term, ipw(shift, i - j));
            if (i > 0) term = dv(term, ipw(scale, i));
            r[static_cast<std::size_t>(j)] =
                have[static_cast<std::size_t>(j)]
                    ? add(r[static_cast<std::size_t>(j)], term) : term;
            have[static_cast<std::size_t>(j)] = 1;
        }
    }
    return r;
}
// (1/factor) * sum_j r_j * int u^(c+j) du with u = base: the
// resonant bound term c+j = -1 integrates to ln|base|.
inline Id Engine::powSeriesIntegral(const std::vector<Id>& r, int rdeg, Id base,
                     Id c, Id factor) {
    long double cv;
    const bool cBound = boundVal(c, cv);
    Id result = 0;
    bool have = false;
    for (int j = 0; j <= rdeg; ++j) {
        if (structZero(r[static_cast<std::size_t>(j)])) continue;
        Id term;
        if (cBound && cv + j + 1 == 0.0L) {
            term = mul(r[static_cast<std::size_t>(j)],
                       mk(Op::Ln, mk(Op::Abs, base)));
        } else {
            if (!cBound) addCond(0, simplifyTree(add(c, cst(j + 1))));  // c+j+1 != 0
            term = dv(mul(r[static_cast<std::size_t>(j)],
                          pw(base, add(c, cst(j + 1)))),
                      add(c, cst(j + 1)));
        }
        result = have ? add(result, term) : term;
        have = true;
    }
    if (!have) return cst(0);
    return dv(result, factor);
}
inline Id Engine::antiderParamSymPow(Id f) {
    std::vector<Id> fs;
    flatten(f, fs);
    Id lnNode = 0, lnL = 0, lnExp = 0;
    bool haveLn = false, lnInt = false;
    int lnK = 0;
    Id powBase = 0, powExp = 0;
    bool havePow = false;
    std::vector<Id> restFs;
    for (Id q : fs) {
        const Node qn = t[q];
        Id candLn = 0, candExp = 0;
        int candK = 0;
        bool candInt = false;
        if (qn.op == Op::Ln) {
            candLn = q; candK = 1; candInt = true; candExp = cst(1);
        } else if (qn.op == Op::PowI && t[qn.a].op == Op::Ln &&
                   qn.n >= -1 && qn.n <= 4 && qn.n != 0) {
            candLn = qn.a; candK = qn.n; candInt = true;
            candExp = cst(qn.n);
        } else if (qn.op == Op::Pow && t[qn.a].op == Op::Ln &&
                   !t[qn.b].hasX) {
            candLn = qn.a; candExp = qn.b;
        }
        if (candLn) {
            if (haveLn) return NIL;
            haveLn = true; lnNode = candLn; lnL = t[candLn].a;
            lnExp = candExp; lnK = candK; lnInt = candInt;
            continue;
        }
        // Note: Id 0 is X itself, so presence needs a flag, not
        // the id's truthiness (x^b has base id 0).
        Id candBase = 0, candE = 0;
        bool haveCand = false;
        if (qn.op == Op::Pow && !t[qn.b].hasX) {
            const Node bn = t[qn.a];
            if (bn.op == Op::Sqrt) {
                candBase = bn.a; candE = dv(qn.b, cst(2));
                haveCand = true;
            } else if (bn.op == Op::Pow && t[bn.b].op == Op::Const) {
                const long double rv = t[bn.b].v;
                const bool oddInt =
                    rv == std::floor(rv) &&
                    std::fmod(std::fabs(rv), 2.0L) == 1.0L;
                if (rv != std::floor(rv) || oddInt) {
                    candBase = bn.a; candE = mul(cst(rv), qn.b);
                    haveCand = true;
                }
            }
            if (!haveCand) {
                candBase = qn.a; candE = qn.b; haveCand = true;
            }
        } else if (qn.op == Op::PowI && qn.n < 0) {
            candBase = qn.a; candE = cst(qn.n); haveCand = true;
        } else if (qn.op == Op::Sqrt) {
            candBase = qn.a; candE = cst(0.5L); haveCand = true;
        }
        if (haveCand) {
            if (havePow) return NIL;
            havePow = true; powBase = candBase; powExp = candE;
            continue;
        }
        restFs.push_back(q);
    }
    if (!havePow && !haveLn) return NIL;
    Id rest = cst(1);
    bool hr = false;
    for (Id q : restFs) { rest = hr ? mul(rest, q) : q; hr = true; }
    auto boundZero = [this](Id e) {
        long double v;
        return boundVal(e, v) && v == 0.0L;
    };
    // (iii) ln(L)^c / L (rest x-free coefficient only).
    long double powEv;
    if (haveLn && havePow && !t[rest].hasX &&
        sameExpr(powBase, lnL) &&
        boundVal(powExp, powEv) && powEv == -1.0L) {
        Id A, B;
        if (!linParam(lnL, A, B) || isC(A, 0)) return NIL;
        if (boundZero(A))
            return mul(mul(rest, dv(pw(lnNode, lnExp), B)), X);
        long double av;
        if (!boundVal(A, av)) addCond(0, A);  // A != 0
        long double cv;
        if (boundVal(lnExp, cv) && cv == -1.0L)
            return dv(mul(rest, mk(Op::Ln, mk(Op::Abs, lnNode))), A);
        if (!boundVal(lnExp, cv)) addCond(0, simplifyTree(add(lnExp, cst(1))));
        return dv(mul(rest, pw(lnNode, add(lnExp, cst(1)))),
                  mul(A, add(lnExp, cst(1))));
    }
    if (haveLn) {
        // (ii) P(x)*x^a*ln(x)^k.
        if (!lnInt || lnK < 1 || !havePow || powBase != X)
            return NIL;
        Id A, B;
        if (!linParam(lnL, A, B) || !isC(A, 1) || !isC(B, 0))
            return NIL;
        std::vector<Id> pc;
        int pdeg = -1;
        if (!polyParamCoeffs(rest, 8, pc, pdeg)) return NIL;
        if (pdeg < 0) return cst(0);
        long double av;
        const bool aBound = boundVal(powExp, av);
        Id result = 0;
        bool have = false;
        for (int j = 0; j <= pdeg; ++j) {
            if (structZero(pc[static_cast<std::size_t>(j)])) continue;
            Id term;
            if (aBound && av + j + 1 == 0.0L) {
                term = dv(mul(pc[static_cast<std::size_t>(j)],
                              ipw(lnNode, lnK + 1)),
                          cst(lnK + 1));
            } else {
                if (!aBound) addCond(0, simplifyTree(add(powExp, cst(j + 1))));
                const Id e1 = add(powExp, cst(j + 1));  // a+j+1
                Id sum = 0;
                bool hs = false;
                long double fact = 1.0L;
                for (int i = lnK; i >= 0; --i) {
                    // coeff (-1)^(k-i) * k!/i! / (a+j+1)^(k-i+1)
                    if (i < lnK) fact *= (i + 1);
                    const long double cf =
                        ((lnK - i) % 2 ? -fact : fact);
                    Id piece = dv(cst(cf), ipw(e1, lnK - i + 1));
                    if (i > 0) piece = mul(piece, ipw(lnNode, i));
                    sum = hs ? add(sum, piece) : piece;
                    hs = true;
                }
                term = mul(pc[static_cast<std::size_t>(j)],
                           mul(pw(X, e1), sum));
            }
            result = have ? add(result, term) : term;
            have = true;
        }
        return have ? result : cst(0);
    }
    // No ln factor: P(x) * base^c, base affine or quadratic.
    std::vector<Id> pc;
    int pdeg = -1;
    if (!polyParamCoeffs(rest, 16, pc, pdeg)) return NIL;
    if (pdeg < 0) return cst(0);
    Id A, B;
    if (linParam(powBase, A, B) && !isC(A, 0)) {
        // (i) affine base.
        if (boundZero(A))
            return antiderParamPolyTimesConst(pc, pdeg, pw(B, powExp));
        long double av;
        if (!boundVal(A, av)) addCond(0, A);  // A != 0
        long double cv;
        const bool cBound = boundVal(powExp, cv);
        bool resonant = false;
        if (cBound)
            for (int j = 0; j <= pdeg; ++j)
                if (cv + j + 1 == 0.0L) resonant = true;
        if (resonant) {
            const std::vector<Id> r = shiftCoeffs(pc, pdeg, B, A);
            return powSeriesIntegral(r, pdeg, powBase, powExp, A);
        }
        if (!cBound)
            for (int j = 0; j <= pdeg; ++j)
                addCond(0, simplifyTree(add(powExp, cst(j + 1))));  // c+j+1 != 0
        std::vector<Id> qq(static_cast<std::size_t>(pdeg) + 2, cst(0));
        for (int j = pdeg; j >= 0; --j) {
            Id rhs = pc[static_cast<std::size_t>(j)];
            if (!structZero(qq[static_cast<std::size_t>(j) + 1]))
                rhs = sub(rhs, mul(mul(cst(j + 1), B),
                                   qq[static_cast<std::size_t>(j) + 1]));
            qq[static_cast<std::size_t>(j)] =
                dv(rhs, mul(A, add(powExp, cst(j + 1))));
        }
        std::vector<Id> qv(qq.begin(), qq.begin() + pdeg + 1);
        return mul(polyFromCoeffs(qv), pw(powBase, add(powExp, cst(1))));
    }
    Id QA, QB, QC;
    if (quadParam(powBase, QA, QB, QC)) {
        if (boundZero(QA)) {
            // Really affine: retry with the linear base.
            return antiderParamSymPow(
                mul(rest, pw(add(mul(QB, X), QC), powExp)));
        }
        long double qav;
        if (!boundVal(QA, qav)) addCond(0, QA);  // A != 0
        if (structZero(QB)) {
            // (iv-a) odd P over (A*x^2+C)^c.
            for (int j = 0; j <= pdeg; j += 2)
                if (!structZero(pc[static_cast<std::size_t>(j)]))
                    return NIL;  // even part: hypergeometric
            if (pdeg < 1) return NIL;
            const int rdeg = (pdeg - 1) / 2;
            std::vector<Id> rc(static_cast<std::size_t>(rdeg) + 1, cst(0));
            for (int i = 0; i <= rdeg; ++i)
                rc[static_cast<std::size_t>(i)] =
                    pc[static_cast<std::size_t>(2 * i + 1)];
            const std::vector<Id> r = shiftCoeffs(rc, rdeg, QC, QA);
            return powSeriesIntegral(r, rdeg, powBase, powExp,
                                     mul(cst(2), QA));
        }
        // (iv-b) P proportional to Q' = 2*A*x+B.
        if (pdeg > 1) return NIL;
        const Id p1 = pdeg >= 1 ? pc[1] : cst(0);
        const Id p0 = pc[0];
        if (structZero(p1) && structZero(p0)) return cst(0);
        const Id diff = expandPoly(
            sub(mul(p0, mul(cst(2), QA)), mul(p1, QB)));
        if (!isC(diff, 0)) return NIL;
        const Id k = dv(p1, mul(cst(2), QA));
        long double cv;
        if (boundVal(powExp, cv) && cv == -1.0L)
            return mul(k, mk(Op::Ln, mk(Op::Abs, powBase)));
        if (!boundVal(powExp, cv)) addCond(0, simplifyTree(add(powExp, cst(1))));
        return dv(mul(k, pw(powBase, add(powExp, cst(1)))),
                  add(powExp, cst(1)));
    }
    return NIL;
}
// Heavy pass, item 1 part 10: powers of trig/hyperbolic
// functions of an affine argument with symbolic coefficients.
//   P(x)*sin(L)^m*cos(L)^n and P(x)*sinh(L)^m*cosh(L)^n,
//     L = A*x+B affine x-free, m,n >= 0, 2 <= m+n <= 16 with
//     m >= 2 or n >= 2, deg P <= 16: multiple-angle expansion
//     (exact rational coefficients from the exponential form)
//     into P(x)*F(f*L) terms, f = m+n, m+n-2, ..., closed by
//     the part-6 rule; the constant term (even m+n) is P times
//     a rational. A bound to 0 makes the factor the constant
//     F(B)^m*G(B)^n; an unbound A registers A != 0 through the
//     part-6 terms (f*A normalises to A). Domain: all real x.
//   c*tan(L)^k and c*tanh(L)^k, c x-free, 2 <= |k| <= 12, by
//     the two-step reduction (tan^2 = sec^2-1, tanh^2 =
//     1-sech^2, and the cot/coth mirrors for k < 0):
//       int tan^k  =  tan^(k-1)/((k-1)*A) - int tan^(k-2)
//       int tanh^k = -tanh^(k-1)/((k-1)*A) + int tanh^(k-2)
//       int cot^k  = -cot^(k-1)/((k-1)*A) - int cot^(k-2)
//       int coth^k = -coth^(k-1)/((k-1)*A) + int coth^(k-2)
//     bases int dx = x, int tan = -ln|cos L|/A,
//     int tanh = ln(cosh L)/A, int cot = ln|sin L|/A,
//     int coth = ln|sinh L|/A. A polynomial factor of degree
//     >= 1 with tan/tanh refuses (not elementary in general).
//     Domain: cos L != 0 (tan), sin L != 0 (cot), L != 0
//     (coth), all real x (tanh), as in the integrand.
// Mixed trig x hyperbolic, distinct arguments, negative
// sin/cos/sinh/cosh powers and past-cap powers refuse (NIL),
// registering nothing.
inline Id Engine::antiderParamTrigPow(Id f) {
    std::vector<Id> fs;
    flatten(f, fs);
    struct Special { Op op; Id L, A, B; int k; };
    std::vector<Special> sp;
    Id poly = 0;
    bool hp = false;
    for (Id q : fs) {
        const Node qn = t[q];
        Op op = qn.op;
        Id base = q;
        int k = 1;
        if (qn.op == Op::PowI) {
            base = qn.a;
            k = qn.n;
            op = t[base].op;
        }
        Id A, B;
        if ((op == Op::Sin || op == Op::Cos || op == Op::Sinh ||
             op == Op::Cosh || op == Op::Tan || op == Op::Tanh) &&
            linParam(t[base].a, A, B) && !isC(A, 0)) {
            sp.push_back({op, t[base].a, A, B, k});
        } else {
            poly = hp ? mul(poly, q) : q;
            hp = true;
        }
    }
    if (sp.empty()) return NIL;
    std::vector<Id> pc;
    int pdeg = -1;
    if (!polyParamCoeffs(hp ? poly : cst(1), 16, pc, pdeg)) return NIL;
    if (pdeg < 0) return cst(0);
    auto boundZero = [this](Id e) {
        long double v;
        return boundVal(e, v) && v == 0.0L;
    };
    // tan/tanh power, x-free coefficient only.
    if (sp.size() == 1 &&
        (sp[0].op == Op::Tan || sp[0].op == Op::Tanh)) {
        const Special& s = sp[0];
        const int k = s.k;
        if (pdeg != 0 || k == 0 || k == 1 || k == -1 ||
            k > 12 || k < -12)
            return NIL;
        if (boundZero(s.A))
            return antiderParamPolyTimesConst(
                pc, pdeg, ipw(mk(s.op, s.B), k));
        long double av;
        if (!boundVal(s.A, av)) addCond(0, s.A);  // A != 0
        const bool hyp = s.op == Op::Tanh;
        const Id fn = mk(s.op, s.L);
        // Reduction down to the parity base, iteratively.
        Id result = 0;
        bool have = false;
        auto addTerm = [&](Id term) {
            result = have ? add(result, term) : term;
            have = true;
        };
        const int kk = k > 0 ? k : -k;
        int sign = 1;  // sign of the running remainder integral
        for (int j = kk; j >= 2; j -= 2) {
            // int F^j (F = tan/tanh, or cot/coth for k < 0)
            //   = e1 * F^(j-1)/((j-1)*A) + e2 * int F^(j-2)
            int e1, e2;
            if (k > 0 && !hyp) { e1 = 1; e2 = -1; }
            else if (k > 0) { e1 = -1; e2 = 1; }
            else if (!hyp) { e1 = -1; e2 = -1; }
            else { e1 = -1; e2 = 1; }
            const Id pwNode = ipw(fn, k > 0 ? j - 1 : -(j - 1));
            Id term = dv(pwNode, mul(s.A, cst(static_cast<long double>(j - 1))));
            if (sign * e1 < 0) term = ng(term);
            addTerm(term);
            sign *= e2;
        }
        Id base;
        if (kk % 2 == 0) {
            base = X;
        } else if (k > 0 && !hyp) {
            base = dv(ng(mk(Op::Ln, mk(Op::Abs, mk(Op::Cos, s.L)))), s.A);
        } else if (k > 0) {
            base = dv(mk(Op::Ln, mk(Op::Cosh, s.L)), s.A);
        } else if (!hyp) {
            base = dv(mk(Op::Ln, mk(Op::Abs, mk(Op::Sin, s.L))), s.A);
        } else {
            base = dv(mk(Op::Ln, mk(Op::Abs, mk(Op::Sinh, s.L))), s.A);
        }
        addTerm(sign < 0 ? ng(base) : base);
        return mul(pc[0], result);
    }
    // sin/cos or sinh/cosh powers of one argument.
    bool hyp = false;
    int m = 0, n = 0;  // sin/sinh and cos/cosh exponents
    for (const Special& s : sp) {
        if (s.op == Op::Tan || s.op == Op::Tanh) return NIL;
        if (s.k < 0) return NIL;
        const bool h = s.op == Op::Sinh || s.op == Op::Cosh;
        if (&s == &sp[0]) hyp = h;
        else if (h != hyp) return NIL;  // mixed trig x hyperbolic
        if (!sameExpr(s.L, sp[0].L)) return NIL;
        if (s.op == Op::Sin || s.op == Op::Sinh) m += s.k;
        else n += s.k;
    }
    const int K = m + n;
    if (K < 2 || K > 16 || (m < 2 && n < 2)) return NIL;
    const Special& s0 = sp[0];
    if (boundZero(s0.A)) {
        const Id c = mul(ipw(mk(hyp ? Op::Sinh : Op::Sin, s0.B), m),
                         ipw(mk(hyp ? Op::Cosh : Op::Cos, s0.B), n));
        return antiderParamPolyTimesConst(pc, pdeg, c);
    }
    // Coefficients of e^{i*f*L} (trig) or e^{f*L} (hyperbolic),
    // f = -K..K step 2, exact rationals held as long doubles.
    std::map<int, std::pair<long double, long double>> coef;
    coef[0] = {1.0L, 0.0L};
    auto multiply = [&](long double reP, long double imP,
                        long double reM, long double imM) {
        std::map<int, std::pair<long double, long double>> next;
        for (const auto& [f, c] : coef) {
            auto& p = next[f + 1];
            p.first += c.first * reP - c.second * imP;
            p.second += c.first * imP + c.second * reP;
            auto& q = next[f - 1];
            q.first += c.first * reM - c.second * imM;
            q.second += c.first * imM + c.second * reM;
        }
        coef = next;
    };
    for (int i = 0; i < m; ++i) {
        if (hyp) multiply(0.5L, 0, -0.5L, 0);        // sinh
        else multiply(0, -0.5L, 0, 0.5L);            // sin
    }
    for (int i = 0; i < n; ++i)
        multiply(0.5L, 0, 0.5L, 0);                  // cos/cosh
    const std::size_t condMark = conds.size();
    Id result = 0;
    bool have = false;
    auto addScaled = [&](long double c, Id term) {
        if (c == 0.0L) return true;
        if (term == NIL) return false;
        const Id scaled = mul(cst(c), term);
        result = have ? add(result, scaled) : scaled;
        have = true;
        return true;
    };
    for (int fr = K; fr >= 0; fr -= 2) {
        const auto cp = coef[fr];
        const auto cm = coef[-fr];
        long double cFirst, cSecond;  // cos/cosh, sin/sinh coeffs
        if (fr == 0) {
            if (!addScaled(cp.first,
                           antiderParamPolyTimesConst(pc, pdeg, cst(1)))) {
                conds.resize(condMark);
                return NIL;
            }
            continue;
        }
        if (!hyp) {
            // cp*e^{i fr L} + cm*e^{-i fr L}
            //   = (cp+cm) cos(fr L) + i(cp-cm) sin(fr L),
            // both coefficients real by parity.
            cFirst = cp.first + cm.first;
            cSecond = -(cp.second - cm.second);
        } else {
            cFirst = cp.first + cm.first;   // cosh(fr L)
            cSecond = cp.first - cm.first;  // sinh(fr L)
        }
        const Id arg = fr == 1 ? s0.L : mul(cst(static_cast<long double>(fr)), s0.L);
        const Op opFirst = hyp ? Op::Cosh : Op::Cos;
        const Op opSecond = hyp ? Op::Sinh : Op::Sin;
        if (cFirst != 0.0L &&
            !addScaled(cFirst, antiderParamPolyExpTrig(
                                   mul(hp ? poly : cst(1),
                                       mk(opFirst, arg))))) {
            conds.resize(condMark);
            return NIL;
        }
        if (cSecond != 0.0L &&
            !addScaled(cSecond, antiderParamPolyExpTrig(
                                    mul(hp ? poly : cst(1),
                                        mk(opSecond, arg))))) {
            conds.resize(condMark);
            return NIL;
        }
    }
    return have ? result : cst(0);
}
// Heavy pass, item 1 part 12: exponential-base families with
// symbolic coefficients -- the a^(k*x) block of the symbolic
// gap (part 11 re-measurement: ~25 cases, the elementarily
// closable subset here; symbolic-integer exponents such as
// (1+a^(m*x))^n stay open, no finite elementary form).
//
// An exponential factor is exp(L) or c^L, L = A*x+B affine with
// x-free A, B and x-free base c. c^L = exp(L*ln(c)) for c > 0,
// so a product of such factors is one exp(Lt) and the part-6
// polynomial x exp x trig/hyperbolic rule closes
// P(x)*prod c_i^(L_i)*F(M) (deg P <= 16), with the part-10
// multiple-angle expansion when F is a sin/cos/sinh/cosh power
// (total power 2..16, one argument, one family). A base bound
// to <= 0 refuses; an unbound base registers c > 0 (skipped
// for exp/cosh bases, always positive); a base bound to 1 or a
// slope bound to 0 degenerates through the part-6 rule to
// polynomial x constant. The resonant hyperbolic case
// (exp slope)^2 = (sinh/cosh slope)^2 registers that
// determinant != 0 through part 6 and a bound resonant value
// falls back to quadrature. Domain: all real x under c > 0.
inline bool Engine::parseExpBaseFactor(Id q, Engine::ExpBaseFactor& e) {
    const Node qn = t[q];
    Id A, B;
    if (qn.op == Op::Exp && linParam(qn.a, A, B) && !isC(A, 0)) {
        e = {q, 0, qn.a, A, B, true};
        return true;
    }
    if (qn.op == Op::Pow && !t[qn.a].hasX &&
        linParam(qn.b, A, B) && !isC(A, 0)) {
        e = {q, qn.a, qn.b, A, B, false};
        return true;
    }
    return false;
}
// d/dx of ln(factor): A for exp(L), A*ln(c) for c^L.
inline Id Engine::expBaseLogSlope(const Engine::ExpBaseFactor& e) {
    return e.expFn ? e.A : mul(e.A, mk(Op::Ln, e.base));
}
// Argument whose exp is the factor (for c > 0).
inline Id Engine::expBaseArg(const Engine::ExpBaseFactor& e) {
    return e.expFn ? e.L : mul(e.L, mk(Op::Ln, e.base));
}
inline Id Engine::expBaseScaled(const Engine::ExpBaseFactor& e, int j) {
    if (j == 0) return cst(1);
    if (j == 1) return e.node;
    const Id Lj = mul(cst(static_cast<long double>(j)), e.L);
    return e.expFn ? mk(Op::Exp, Lj) : pw(e.base, Lj);
}
// Base positivity: bound <= 0 refuses, unbound registers c > 0.
inline bool Engine::expBaseCheck(const Engine::ExpBaseFactor& e) {
    if (e.expFn) return true;
    long double v;
    if (boundVal(e.base, v)) return v > 0.0L;
    const Op bo = t[e.base].op;
    if (bo != Op::Exp && bo != Op::Cosh) addCond(2, e.base);
    return true;
}
inline bool Engine::sameExpBaseFactor(const Engine::ExpBaseFactor& u, const Engine::ExpBaseFactor& v) {
    if (u.expFn != v.expFn) return false;
    if (!u.expFn && !sameExpr(u.base, v.base)) return false;
    return sameExpr(u.A, v.A) && sameExpr(u.B, v.B);
}
// coeff * prod exponential factors, coeff x-free (1 allowed).
inline bool Engine::parseExpMonomial(Id f, Id& coeff, std::vector<Engine::ExpBaseFactor>& ex) {
    coeff = cst(1);
    ex.clear();
    std::vector<Id> work;
    flatten(f, work);
    for (std::size_t i = 0; i < work.size(); ++i) {
        const Id q = work[i];
        if (!t[q].hasX) {
            coeff = mul(coeff, q);
            continue;
        }
        if (t[q].op == Op::Neg) {
            coeff = ng(coeff);
            std::vector<Id> inner;
            flatten(t[q].a, inner);
            work.insert(work.end(), inner.begin(), inner.end());
            continue;
        }
        ExpBaseFactor e;
        if (!parseExpBaseFactor(q, e)) return false;
        ex.push_back(e);
    }
    return true;
}
inline Id Engine::antiderParamExpBase(Id f) {
    const std::size_t condMark = conds.size();
    std::vector<Id> fs;
    flatten(f, fs);
    std::vector<ExpBaseFactor> ex;
    struct TrigF { Op op; Id L; int k; };
    std::vector<TrigF> sp;
    Id poly = 0;
    bool hp = false;
    for (Id q : fs) {
        ExpBaseFactor e;
        if (parseExpBaseFactor(q, e)) {
            ex.push_back(e);
            continue;
        }
        const Node qn = t[q];
        Op op = qn.op;
        Id base = q;
        int k = 1;
        if (qn.op == Op::PowI) {
            base = qn.a;
            k = qn.n;
            op = t[base].op;
        }
        Id A, B;
        if ((op == Op::Sin || op == Op::Cos || op == Op::Sinh ||
             op == Op::Cosh) && k >= 1 &&
            linParam(t[base].a, A, B) && !isC(A, 0)) {
            sp.push_back({op, t[base].a, k});
        } else {
            poly = hp ? mul(poly, q) : q;
            hp = true;
        }
    }
    if (ex.empty()) return NIL;
    std::vector<Id> pc;
    int pdeg = -1;
    if (!polyParamCoeffs(hp ? poly : cst(1), 16, pc, pdeg)) return NIL;
    if (pdeg < 0) return cst(0);
    bool hyp = false;
    int m = 0, n = 0;
    for (const TrigF& s : sp) {
        const bool h = s.op == Op::Sinh || s.op == Op::Cosh;
        if (&s == &sp[0]) hyp = h;
        else if (h != hyp) return NIL;
        if (!sameExpr(s.L, sp[0].L)) return NIL;
        if (s.op == Op::Sin || s.op == Op::Sinh) m += s.k;
        else n += s.k;
    }
    const int K = m + n;
    if (K > 16) return NIL;
    for (const ExpBaseFactor& e : ex)
        if (!expBaseCheck(e)) {
            conds.resize(condMark);
            return NIL;
        }
    // Collect Lt by base so cancelling slopes vanish instead of
    // registering an impossible slope != 0 condition (the middle
    // term of (a^x-b^x)^2/(a^x*b^x) has slope
    // -ln(a)-ln(b)+ln(a)+ln(b) = 0 identically).
    struct LtTerm { Id base; bool expFn; Id coeffA, coeffB; };
    std::vector<LtTerm> lt;
    for (const ExpBaseFactor& e : ex) {
        bool merged = false;
        for (LtTerm& u : lt) {
            if (u.expFn == e.expFn &&
                (e.expFn || sameExpr(u.base, e.base))) {
                u.coeffA = add(u.coeffA, e.A);
                u.coeffB = add(u.coeffB, e.B);
                merged = true;
                break;
            }
        }
        if (!merged) lt.push_back({e.base, e.expFn, e.A, e.B});
    }
    auto dropsOut = [this](Id coeff) {
        if (structZero(simplifyTree(coeff))) return true;
        long double cv;
        return boundVal(coeff, cv) && cv == 0.0L;
    };
    Id Lt = cst(0);
    bool haveLt = false, haveSlope = false;
    for (const LtTerm& u : lt) {
        const bool dropA = dropsOut(u.coeffA);
        const bool dropB = dropsOut(u.coeffB);
        if (dropA && dropB) continue;
        Id lin = dropA ? u.coeffB
                 : dropB ? mul(u.coeffA, X)
                         : add(mul(u.coeffA, X), u.coeffB);
        const Id term = u.expFn ? lin : mul(lin, mk(Op::Ln, u.base));
        Lt = haveLt ? add(Lt, term) : term;
        haveLt = true;
        if (!dropA) haveSlope = true;
    }
    if (!haveLt) Lt = cst(0);
    const Id polyNode = hp ? poly : cst(1);
    // Lt constant (cancelling slopes): the integrand is the
    // polynomial times the constant exp(Lt) (times any trig
    // factor) -- the part-6 rule refuses a slope-0 exp factor.
    const bool ltConst = !haveSlope;
    const Id ltFactor = haveLt ? mk(Op::Exp, Lt) : cst(1);
    const Id pe = mul(polyNode, ltFactor);
    if (K == 0) {
        const Id r = ltConst
                         ? antiderParamPolyTimesConst(pc, pdeg, ltFactor)
                         : antiderParamPolyExpTrig(pe);
        if (r == NIL) conds.resize(condMark);
        return r;
    }
    if (K == 1) {
        const Id r = antiderParamPolyExpTrig(mul(pe, mk(sp[0].op, sp[0].L)));
        if (r == NIL) conds.resize(condMark);
        return r;
    }
    // Multiple-angle expansion (part 10 coefficients), each term
    // P(x)*exp(Lt)*F(fr*L) closed by the part-6 rule.
    std::map<int, std::pair<long double, long double>> coef;
    coef[0] = {1.0L, 0.0L};
    auto multiply = [&](long double reP, long double imP,
                        long double reM, long double imM) {
        std::map<int, std::pair<long double, long double>> next;
        for (const auto& [fr, c] : coef) {
            auto& p = next[fr + 1];
            p.first += c.first * reP - c.second * imP;
            p.second += c.first * imP + c.second * reP;
            auto& q = next[fr - 1];
            q.first += c.first * reM - c.second * imM;
            q.second += c.first * imM + c.second * reM;
        }
        coef = next;
    };
    for (int i = 0; i < m; ++i) {
        if (hyp) multiply(0.5L, 0, -0.5L, 0);
        else multiply(0, -0.5L, 0, 0.5L);
    }
    for (int i = 0; i < n; ++i)
        multiply(0.5L, 0, 0.5L, 0);
    Id result = 0;
    bool have = false;
    auto addScaled = [&](long double c, Id term) {
        if (c == 0.0L) return true;
        if (term == NIL) return false;
        const Id scaled = mul(cst(c), term);
        result = have ? add(result, scaled) : scaled;
        have = true;
        return true;
    };
    for (int fr = K; fr >= 0; fr -= 2) {
        const auto cp = coef[fr];
        const auto cm = coef[-fr];
        if (fr == 0) {
            const Id term = ltConst
                                ? antiderParamPolyTimesConst(pc, pdeg,
                                                             ltFactor)
                                : antiderParamPolyExpTrig(pe);
            if (!addScaled(cp.first, term)) {
                conds.resize(condMark);
                return NIL;
            }
            continue;
        }
        long double cFirst, cSecond;
        if (!hyp) {
            cFirst = cp.first + cm.first;
            cSecond = -(cp.second - cm.second);
        } else {
            cFirst = cp.first + cm.first;
            cSecond = cp.first - cm.first;
        }
        const Id arg = fr == 1 ? sp[0].L
                               : mul(cst(static_cast<long double>(fr)), sp[0].L);
        const Op opFirst = hyp ? Op::Cosh : Op::Cos;
        const Op opSecond = hyp ? Op::Sinh : Op::Sin;
        if (cFirst != 0.0L &&
            !addScaled(cFirst, antiderParamPolyExpTrig(
                                   mul(pe, mk(opFirst, arg))))) {
            conds.resize(condMark);
            return NIL;
        }
        if (cSecond != 0.0L &&
            !addScaled(cSecond, antiderParamPolyExpTrig(
                                    mul(pe, mk(opSecond, arg))))) {
            conds.resize(condMark);
            return NIL;
        }
    }
    return have ? result : cst(0);
}
// (u +- v)^k, k = 2..4, u and v exponential monomials (x-free
// coefficient times exponential factors, 1 allowed), optionally
// times a rest product: binomial expansion, each term closed by
// the rules above. Covers (1+a^(m*x))^2..4, (a^(k*x)+a^(l*x))^k,
// (a^(-4*x)-a^(2*x))^3. A symbolic exponent k refuses (no finite
// elementary form in general).
inline Id Engine::antiderParamExpPowSum(Id f, int depth) {
    std::vector<Id> fs;
    flatten(f, fs);
    std::size_t idx = fs.size();
    for (std::size_t i = 0; i < fs.size(); ++i) {
        const Node fn = t[fs[i]];
        if (fn.op == Op::PowI && fn.n >= 2 && fn.n <= 4 &&
            (t[fn.a].op == Op::Add || t[fn.a].op == Op::Sub)) {
            idx = i;
            break;
        }
    }
    if (idx == fs.size()) return NIL;
    const Node pwNode = t[fs[idx]];
    const int k = pwNode.n;
    const Node sum = t[pwNode.a];
    Id cu, cv;
    std::vector<ExpBaseFactor> eu, ev;
    if (!parseExpMonomial(sum.a, cu, eu) ||
        !parseExpMonomial(sum.b, cv, ev))
        return NIL;
    if (eu.empty() && ev.empty()) return NIL;
    Id rest = 0;
    bool hr = false;
    for (std::size_t i = 0; i < fs.size(); ++i) {
        if (i == idx) continue;
        rest = hr ? mul(rest, fs[i]) : fs[i];
        hr = true;
    }
    const std::size_t condMark = conds.size();
    for (const ExpBaseFactor& e : eu)
        if (!expBaseCheck(e)) {
            conds.resize(condMark);
            return NIL;
        }
    for (const ExpBaseFactor& e : ev)
        if (!expBaseCheck(e)) {
            conds.resize(condMark);
            return NIL;
        }
    static const int binom[5][5] = {{1, 0, 0, 0, 0},
                                    {1, 1, 0, 0, 0},
                                    {1, 2, 1, 0, 0},
                                    {1, 3, 3, 1, 0},
                                    {1, 4, 6, 4, 1}};
    Id result = 0;
    bool have = false;
    for (int j = 0; j <= k; ++j) {
        const int jj = k - j;  // power of v
        long double bc = static_cast<long double>(binom[k][j]);
        if (sum.op == Op::Sub && jj % 2 == 1) bc = -bc;
        Id term = mul(cst(bc), mul(ipw(cu, j), ipw(cv, jj)));
        for (const ExpBaseFactor& e : eu)
            term = mul(term, expBaseScaled(e, j));
        for (const ExpBaseFactor& e : ev)
            term = mul(term, expBaseScaled(e, jj));
        if (hr) term = mul(rest, term);
        const Id r = antiderParam(term, depth + 1);
        if (r == NIL) {
            conds.resize(condMark);
            return NIL;
        }
        result = have ? add(result, r) : r;
        have = true;
    }
    return result;
}
// Denominator/base ec*E + ct (squared: ec*E^2 + ct, where the
// written factor may be E^2, c^(2L) or exp(2L) and E is halved
// back), ec and ct x-free, E an exponential factor.
inline bool Engine::parseExpAffineSum(Id den, bool squared, Id& ec, Id& ct,
                       Engine::ExpBaseFactor& E) {
    const Node dn = t[den];
    if (dn.op != Op::Add && dn.op != Op::Sub) return false;
    bool haveE = false, haveC = false;
    ec = cst(0);
    ct = cst(0);
    const Id terms[2] = {dn.a, dn.b};
    for (int i = 0; i < 2; ++i) {
        const int sign = (i == 1 && dn.op == Op::Sub) ? -1 : 1;
        const Id term = terms[i];
        if (!t[term].hasX) {
            ct = add(ct, sign < 0 ? ng(term) : term);
            haveC = true;
            continue;
        }
        // coeff * (exponential factor, squared when asked)
        std::vector<Id> work;
        flatten(term, work);
        Id coeff = cst(1);
        bool got = false;
        ExpBaseFactor e;
        for (std::size_t w = 0; w < work.size(); ++w) {
            const Id q = work[w];
            if (!t[q].hasX) {
                coeff = mul(coeff, q);
                continue;
            }
            if (t[q].op == Op::Neg) {
                coeff = ng(coeff);
                std::vector<Id> inner;
                flatten(t[q].a, inner);
                work.insert(work.end(), inner.begin(), inner.end());
                continue;
            }
            if (got) return false;
            const Node qn = t[q];
            if (squared &&
                ((qn.op == Op::PowI && qn.n == 2) ||
                 (qn.op == Op::Pow && isC(qn.b, 2)))) {
                if (!parseExpBaseFactor(qn.a, e)) return false;
            } else if (parseExpBaseFactor(q, e)) {
                if (squared) {
                    const Id A2 = dv(e.A, cst(2));
                    const Id B2 = dv(e.B, cst(2));
                    const Id L2 = add(mul(A2, X), B2);
                    e.node = e.expFn ? mk(Op::Exp, L2) : pw(e.base, L2);
                    e.L = L2;
                    e.A = A2;
                    e.B = B2;
                }
            } else {
                return false;
            }
            got = true;
        }
        if (!got || haveE) return false;
        E = e;
        ec = sign < 0 ? ng(coeff) : coeff;
        haveE = true;
    }
    return haveE && haveC;
}
// Rational in one exponential factor, numerator coeff or
// coeff*E (same E):
//   c/(ec*E+ct)   = c*x/ct - c*ln|ec*E+ct|/(ct*Aeff)
//   c*E/(ec*E+ct) = c*ln|ec*E+ct|/(ec*Aeff)
//   c*E/sqrt(ec*E^2+ct): u = E substitution, part-4 sqrt core
//     in u (log branch ec > 0, asin branch ec < 0, condition
//     registered by the core when ec is unbound)
//   c/sqrt(ec*E^2+ct): with s = sqrt(ec*E^2+ct),
//     int du/(u*s) = int ds/(s^2-ct), so
//     ct < 0: atan(s/sqrt(-ct))/sqrt(-ct), ct > 0:
//     ln|(s-sqrt(ct))/(s+sqrt(ct))|/(2*sqrt(ct)), ct = 0: -1/s,
//     all over Aeff; an unbound ct of unknown sign takes the
//     log branch under the explicit condition ct > 0.
// Aeff = d ln(E)/dx. Bound degeneracies (ec or ct bound to 0,
// Aeff bound to 0) use the exact reduced form; unbound ec/ct/A
// register the != 0 the formula needs, so a later binding that
// violates one falls back to quadrature. Domain: denominator
// != 0 (and sqrt argument > 0), as in the integrand; E > 0
// under the base condition.
inline Id Engine::antiderParamExpRat(Id num, Id den, int depth) {
    const std::size_t condMark = conds.size();
    auto refuse = [&]() {
        conds.resize(condMark);
        return NIL;
    };
    Id coeff;
    std::vector<ExpBaseFactor> en;
    if (!parseExpMonomial(num, coeff, en) || en.size() > 1)
        return NIL;
    const Node dn = t[den];
    const bool sqrtDen = dn.op == Op::Sqrt ||
                         (dn.op == Op::Pow && isC(dn.b, 0.5L));
    const Id inner = sqrtDen ? dn.a : den;
    Id ec, ct;
    ExpBaseFactor E;
    if (!parseExpAffineSum(inner, sqrtDen, ec, ct, E)) return NIL;
    if (!en.empty() && !sameExpBaseFactor(en[0], E)) return NIL;
    const Id Aeff = expBaseLogSlope(E);
    long double v;
    if (boundVal(Aeff, v) && v == 0.0L)
        return mul(dv(num, den), X);  // integrand is constant
    if (!expBaseCheck(E)) return refuse();
    long double ecv = 0, ctv = 0;
    const bool ecBound = boundVal(ec, ecv);
    const bool ctBound = boundVal(ct, ctv);
    if (ecBound && ecv == 0.0L) {
        // Denominator is the constant ct (or sqrt(ct)).
        const Id r = antiderParam(num, depth + 1);
        if (r == NIL) return refuse();
        return dv(r, den);
    }
    if (!sqrtDen && ctBound && ctv == 0.0L) {
        // c/(ec*E) or c*E/(ec*E) = c/ec.
        const Id term = en.empty()
                            ? mul(dv(coeff, ec), expBaseScaled(E, -1))
                            : dv(coeff, ec);
        const Id r = antiderParam(term, depth + 1);
        if (r == NIL) return refuse();
        return r;
    }
    if (!boundVal(E.A, v)) addCond(0, E.A);  // A != 0
    if (sqrtDen) {
        if (!ecBound) addCond(0, ec);  // ec != 0
        if (!en.empty()) {
            const Id quad = add(mul(ec, ipw(X, 2)), ct);
            const Id core = antiderParamSqrtQuadCore(ec, cst(0), ct, quad);
            if (core == NIL) return refuse();
            std::unordered_map<Id, Id> memo;
            const Id subbed = substX(core, E.node, memo);
            if (subbed == NIL) return refuse();
            return dv(mul(coeff, subbed), Aeff);
        }
        const Id s = mk(Op::Sqrt, inner);
        Id G;
        const int ctSign = ctBound ? (ctv > 0 ? 1 : ctv < 0 ? -1 : 0)
                                   : signOf(ct);
        if (ctBound && ctv == 0.0L) {
            G = ng(dv(cst(1), s));
        } else if (ctSign == -1) {
            const Id nct = expandPoly(ng(ct));
            if (!ctBound) addCond(2, nct);  // -ct > 0
            const Id sq = mk(Op::Sqrt, nct);
            G = dv(mk(Op::Atan, dv(s, sq)), sq);
        } else {
            if (!ctBound && ctSign != 1) addCond(2, ct);  // ct > 0
            if (!ctBound && ctSign == 1) addCond(2, ct);
            const Id sq = mk(Op::Sqrt, ct);
            G = dv(lnAbs(dv(sub(s, sq), add(s, sq))),
                   mul(cst(2), sq));
        }
        return dv(mul(coeff, G), Aeff);
    }
    if (en.empty()) {
        if (!ctBound) addCond(0, ct);  // ct != 0
        return sub(dv(mul(coeff, X), ct),
                   dv(mul(coeff, lnAbs(den)), mul(ct, Aeff)));
    }
    if (!ecBound) addCond(0, ec);  // ec != 0
    return dv(mul(coeff, lnAbs(den)), mul(ec, Aeff));
}
// coeff*E*(ct + ec*E)^c, c x-free: u = ct + ec*E substitution,
// coeff*(ct+ec*E)^(c+1)/(ec*Aeff*(c+1)). Conditions ec != 0,
// A != 0, c+1 != 0 and ct+ec*E > 0 registered when unbound
// (the power's real domain); ec bound to 0 degenerates to
// coeff*ct^c*E. Without the E factor the integral is
// hypergeometric in general and refuses.
inline Id Engine::antiderParamExpShiftPow(Id f, int depth) {
    const std::size_t condMark = conds.size();
    std::vector<Id> fs;
    flatten(f, fs);
    std::size_t idx = fs.size();
    for (std::size_t i = 0; i < fs.size(); ++i) {
        const Node fn = t[fs[i]];
        if (fn.op == Op::Pow && !t[fn.b].hasX &&
            (t[fn.a].op == Op::Add || t[fn.a].op == Op::Sub)) {
            idx = i;
            break;
        }
    }
    if (idx == fs.size()) return NIL;
    const Node pwNode = t[fs[idx]];
    Id ec, ct;
    ExpBaseFactor E;
    if (!parseExpAffineSum(pwNode.a, false, ec, ct, E)) return NIL;
    Id coeff = cst(1);
    bool haveE = false;
    for (std::size_t i = 0; i < fs.size(); ++i) {
        if (i == idx) continue;
        const Id q = fs[i];
        if (!t[q].hasX) {
            coeff = mul(coeff, q);
            continue;
        }
        ExpBaseFactor e;
        if (haveE || !parseExpBaseFactor(q, e) ||
            !sameExpBaseFactor(e, E))
            return NIL;
        haveE = true;
    }
    if (!haveE) return NIL;
    const Id c = pwNode.b;
    long double v;
    if (boundVal(add(c, cst(1)), v) && v == 0.0L) return NIL;
    if (!expBaseCheck(E)) {
        conds.resize(condMark);
        return NIL;
    }
    long double ecv;
    if (boundVal(ec, ecv) && ecv == 0.0L) {
        const Id r = antiderParam(mul(mul(coeff, pw(ct, c)), E.node),
                                  depth + 1);
        if (r == NIL) conds.resize(condMark);
        return r;
    }
    if (!boundVal(ec, v)) addCond(0, ec);
    if (!boundVal(E.A, v)) addCond(0, E.A);
    if (!boundVal(c, v)) addCond(0, simplifyTree(add(c, cst(1))));
    addCond(2, pwNode.a);  // ct + ec*E > 0
    const Id Aeff = expBaseLogSlope(E);
    return dv(mul(coeff, pw(pwNode.a, add(c, cst(1)))),
              mul(mul(ec, Aeff), add(c, cst(1))));
}
// Heavy pass, item 1 part 9: polynomial times an inverse
// trig/hyperbolic function of an affine argument with symbolic
// coefficients -- P(x)*atan(L), asin(L), acos(L), atanh(L),
// asinh(L), acosh(L), L = A*x+B with A, B x-free, deg P <= 15,
// every coefficient of P x-free. Integration by parts with
// Q' = P: F = Q*f(L) - sign*A*int Q*g(L) dx, where g is f'
// w.r.t. L (sign = -1 only for acos):
//   atan: 1/(1+L^2)      atanh: 1/(1-L^2)
//   asin: 1/sqrt(1-L^2)  acos: -1/sqrt(1-L^2)
//   asinh: 1/sqrt(1+L^2) acosh: 1/sqrt(L^2-1)
// The remainder is exactly the part-2/3 quadratic family
// (atan/atanh) or the part-4/5 sqrt-quadratic family
// (asin/acos/asinh/acosh), caps included (deg Q <= 16, resp.
// the sqrt reduction cap); a remainder refusal restores the
// condition list and refuses here too, never a wrong form.
// A bound to 0 makes f(L) the constant f(B). An unbound A
// registers A != 0. Domain/branch: the integrand's own
// (-1 <= L <= 1 for asin/acos, -1 < L < 1 for atanh, L >= 1
// for acosh), inferred in the printed conditions.
inline Id Engine::antiderParamPolyInv(Id f) {
    std::vector<Id> fs;
    flatten(f, fs);
    Id special = 0;
    Op sop = Op::Const;
    Id A = 0, B = 0;
    Id poly = 0;
    bool hp = false;
    for (Id q : fs) {
        const Node qn = t[q];
        Id A1, B1;
        if ((qn.op == Op::Atan || qn.op == Op::Asin ||
             qn.op == Op::Acos || qn.op == Op::Atanh ||
             qn.op == Op::Asinh || qn.op == Op::Acosh) &&
            linParam(qn.a, A1, B1) && !isC(A1, 0)) {
            if (special) return NIL;  // two inverse factors
            special = q;
            sop = qn.op;
            A = A1;
            B = B1;
        } else {
            poly = hp ? mul(poly, q) : q;
            hp = true;
        }
    }
    if (!special) return NIL;
    std::vector<Id> pc;
    int pdeg = -1;
    if (!polyParamCoeffs(hp ? poly : cst(1), 15, pc, pdeg)) return NIL;
    if (pdeg < 0) return cst(0);
    long double av;
    if (boundVal(A, av) && av == 0.0L)
        return antiderParamPolyTimesConst(pc, pdeg, mk(sop, B));
    const Id L = t[special].a;
    std::vector<Id> qc(static_cast<std::size_t>(pdeg) + 2, cst(0));
    for (int j = 0; j <= pdeg; ++j)
        qc[static_cast<std::size_t>(j) + 1] =
            dv(pc[static_cast<std::size_t>(j)],
               cst(static_cast<long double>(j) + 1.0L));
    const Id Q = polyFromCoeffs(qc);
    const Id L2 = ipw(L, 2);
    Id den;
    bool sqrtDen;
    switch (sop) {
        case Op::Atan: den = add(cst(1), L2); sqrtDen = false; break;
        case Op::Atanh: den = sub(cst(1), L2); sqrtDen = false; break;
        case Op::Asinh: den = add(cst(1), L2); sqrtDen = true; break;
        case Op::Acosh: den = sub(L2, cst(1)); sqrtDen = true; break;
        default: den = sub(cst(1), L2); sqrtDen = true; break;
    }
    const std::size_t condMark = conds.size();
    const Id rem = sqrtDen ? antiderParamAffineOverSqrtQuad(Q, den)
                           : antiderParamQuad(Q, den);
    if (rem == NIL) {
        conds.resize(condMark);  // refusal registers nothing
        return NIL;
    }
    if (!boundVal(A, av)) addCond(0, A);  // A != 0
    Id result = mul(Q, special);
    if (!structZero(rem)) {
        const Id term = mul(A, rem);
        result = sop == Op::Acos ? add(result, term)
                                 : sub(result, term);
    }
    return result;
}
// Heavy pass, item 1 part 13: trigonometric/hyperbolic rational
// families with symbolic coefficients -- the trig-rational block
// of the symbolic Timofeev gap (sec(2*a*x), sin(x)/(a-b*cos(x)),
// cos(x)/(a^2+-b^2*sin(x)^2), sin(2*x)/(a^2+-b^2*sin/cos(x)^2),
// tan(x)*tan(x-a)) plus its hyperbolic mirrors
// (1/(a+b*cosh(x)), 1/(a+b*tanh(x)), 1/(a^2+-b^2*cosh(x)^2)).
// Four shapes, all reduced to antiderParam() on a dummy variable
// or to a closed combo, so every earlier family composes:
//  (i) derivative substitution: D(L)*R(u), D in sin/cos/sinh/cosh
//      (odd powers included, sin(2L) read as 2*sin(L)*cos(L)),
//      u the partner function; even powers of the other function
//      rewrite through sin^2+cos^2=1 / cosh^2-sinh^2=1, so
//      sin(L)*R(cos(L)) and cos(L)*R(sin(L)) close for any R the
//      dummy integral closes. sec^2(L)*R(tan(L)) and
//      sech^2(L)*R(tanh(L)) likewise (even negative powers).
//  (ii) coeff/(alpha+beta*T(L)^2), T in sin/cos/sinh/cosh:
//      divide through by cos^2/cosh^2, u = tan(L)/tanh(L),
//      quadratic dummy.
//  (iii) coeff/(alpha+beta*T(L)): T = tan/tanh by the
//      derivative combo (p*ln|D|+q*L); T = sin/cos/sinh/cosh by
//      Weierstrass t = tan(L/2)/tanh(L/2), quadratic dummy.
//  (iv) tan(L)*tan(L+delta) and tanh(L)*tanh(L+delta), delta
//      x-free: ln|cos(L)/(cos(L)-t*sin(L))|/t - L, t = tan(delta)
//      (hyperbolic mirror with +L).
// Branch/domain: L = A*x+B affine, A != 0 registered when
// unbound, A bound to 0 refuses (the integrand is then really
// constant in that factor). Denominators != 0 as in the
// integrand. The tan(L)/tan(L/2) substitutions jump at
// L = pi/2 resp. pi (mod pi/2pi) when the dummy antiderivative
// has an atan term, even where the integrand is smooth there
// (1/(a+b*cos(x)) with |a|>|b|, sec^2/(1+tan^2) = 1): a
// pi*S*floor(...) correction with S the symbolic atan jump
// coefficient cancels it, as in round 430. ln|.| dummy terms
// need none (same limit from both sides, or a genuine pole).
// A dummy result containing Floor/Int refuses rather than
// substituting into a branch correction meant for the dummy.
inline Id Engine::antiderParamTrigRat(Id f, int depth) {
    const long double piL = std::numbers::pi_v<long double>;
    const Id piNode = cstP(std::numbers::pi, piL);
    auto isTrig = [](Op op) {
        return op == Op::Sin || op == Op::Cos || op == Op::Tan ||
               op == Op::Sinh || op == Op::Cosh || op == Op::Tanh;
    };
    auto lnAbs = [this](Id e) { return mk(Op::Ln, mk(Op::Abs, e)); };
    auto eqExpr = [this](Id e1, Id e2) {
        if (sameExpr(e1, e2)) return true;
        long double v1, v2;
        if (boundVal(e1, v1) && boundVal(e2, v2)) return v1 == v2;
        return structZero(expandPoly(sub(e1, e2)));
    };
    auto sameAff = [&](Id A1, Id B1, Id A2, Id B2) {
        return eqExpr(A1, A2) && eqExpr(B1, B2);
    };
    auto signExpr = [this](Id e) {
        long double v;
        if (boundVal(e, v))
            return cst(v > 0.0L ? 1.0L : v < 0.0L ? -1.0L : 0.0L);
        return dv(e, mk(Op::Abs, e));
    };
    auto affineNode = [this](Id A, Id B) {
        if (structZero(B)) return mul(A, X);
        if (structZero(A)) return B;
        return add(mul(A, X), B);
    };
    auto hasBad = [this](Id root) {
        std::vector<Id> st{root};
        std::unordered_map<Id, char> seen;
        while (!st.empty()) {
            const Id i = st.back();
            st.pop_back();
            if (!seen.emplace(i, 1).second) continue;
            const Node nd = t[i];
            if (nd.op == Op::Floor || nd.op == Op::Int) return true;
            if (nd.op == Op::Const || nd.op == Op::Var ||
                nd.op == Op::Param || nd.op == Op::VarY ||
                nd.op == Op::VarYp || nd.op == Op::VarZ ||
                nd.op == Op::VarU)
                continue;
            st.push_back(nd.a);
            if (nd.op == Op::Add || nd.op == Op::Sub ||
                nd.op == Op::Mul || nd.op == Op::Div ||
                nd.op == Op::Pow || nd.op == Op::Hypot ||
                nd.op == Op::Atan2 || nd.op == Op::Max ||
                nd.op == Op::Min)
                st.push_back(nd.b);
        }
        return false;
    };
    auto hasAtan = [this](Id root) {
        std::vector<Id> st{root};
        std::unordered_map<Id, char> seen;
        while (!st.empty()) {
            const Id j = st.back();
            st.pop_back();
            if (!seen.emplace(j, 1).second) continue;
            const Node jd = t[j];
            if (jd.op == Op::Atan) return true;
            if (jd.op == Op::Const || jd.op == Op::Var ||
                jd.op == Op::Param || jd.op == Op::VarY ||
                jd.op == Op::VarYp || jd.op == Op::VarZ ||
                jd.op == Op::VarU)
                continue;
            st.push_back(jd.a);
            if (jd.op == Op::Add || jd.op == Op::Sub ||
                jd.op == Op::Mul || jd.op == Op::Div ||
                jd.op == Op::Pow || jd.op == Op::Hypot ||
                jd.op == Op::Atan2 || jd.op == Op::Max ||
                jd.op == Op::Min)
                st.push_back(jd.b);
            if (jd.op == Op::Pw) {
                st.push_back(jd.b);
                st.push_back(jd.c);
            }
        }
        return false;
    };
    // Sum of coeff*sign(alpha) over atan(alpha*X+beta) terms of
    // the dummy antiderivative G (symbolic round-430 jump
    // coefficient). False when an atan sits in a position whose
    // jump is not of this form. A product/quotient of two
    // x-dependent factors with no atan below (the rational
    // terms of a general tan-rational dummy, round 498) has
    // no jump and passes; with an atan below it refuses.
    std::function<bool(Id, Id, Id&, int)> atanJump =
        [&](Id i, Id coeff, Id& sum, int dep) -> bool {
        if (dep > 64 || !t[i].hasX) return true;
        const Node nd = t[i];
        switch (nd.op) {
            case Op::Add:
                return atanJump(nd.a, coeff, sum, dep + 1) &&
                       atanJump(nd.b, coeff, sum, dep + 1);
            case Op::Sub:
                return atanJump(nd.a, coeff, sum, dep + 1) &&
                       atanJump(nd.b, ng(coeff), sum, dep + 1);
            case Op::Neg:
                return atanJump(nd.a, ng(coeff), sum, dep + 1);
            case Op::Mul:
                if (!t[nd.a].hasX)
                    return atanJump(nd.b, mul(coeff, nd.a), sum, dep + 1);
                if (!t[nd.b].hasX)
                    return atanJump(nd.a, mul(coeff, nd.b), sum, dep + 1);
                return !hasAtan(i);
            case Op::Div:
                if (!t[nd.b].hasX)
                    return atanJump(nd.a, dv(coeff, nd.b), sum, dep + 1);
                return !hasAtan(i);
            case Op::Atan: {
                Id al, be;
                if (!linParam(nd.a, al, be) || isC(al, 0)) return false;
                sum = add(sum, mul(coeff, signExpr(al)));
                return true;
            }
            default: {
                // No atan below: fine. An atan nested inside a
                // non-linear node: refuse (jump not of this form).
                std::vector<Id> st{i};
                std::unordered_map<Id, char> seen;
                while (!st.empty()) {
                    const Id j = st.back();
                    st.pop_back();
                    if (!seen.emplace(j, 1).second) continue;
                    const Node jd = t[j];
                    if (jd.op == Op::Atan) return false;
                    if (jd.op == Op::Const || jd.op == Op::Var ||
                        jd.op == Op::Param)
                        continue;
                    st.push_back(jd.a);
                    if (jd.op == Op::Add || jd.op == Op::Sub ||
                        jd.op == Op::Mul || jd.op == Op::Div ||
                        jd.op == Op::Pow || jd.op == Op::Hypot ||
                        jd.op == Op::Atan2 || jd.op == Op::Max ||
                        jd.op == Op::Min)
                        st.push_back(jd.b);
                }
                return true;
            }
        }
    };
    // Integrate the dummy expression, substitute X -> uOp(L),
    // divide by scale (s*A), optionally add the tan jump
    // correction, register A != 0, and rewrite any condition
    // registered for the dummy through the same substitution.
    auto tryDummy = [&](Id dummy, Op uOp, Id scale, Id A, Id L,
                        bool jump) -> Id {
        // Normalize Mul-with-Div-factor dummies (the sin(2L)
        // retry builds 2*cos(L) * (coeff/den)) to a top Div,
        // which is the shape antiderParam dispatches on.
        if (t[dummy].op == Op::Mul) {
            std::vector<Id> fs;
            flatten(dummy, fs);
            Id dn = cst(1), dd = cst(1);
            bool hasDiv = false;
            for (Id q : fs) {
                const Node qn = t[q];
                if (qn.op == Op::Div) {
                    dn = mul(dn, qn.a);
                    dd = mul(dd, qn.b);
                    hasDiv = true;
                } else if (qn.op == Op::PowI && qn.n == -1) {
                    dd = mul(dd, qn.a);
                    hasDiv = true;
                } else {
                    dn = mul(dn, q);
                }
            }
            if (hasDiv) dummy = dv(dn, dd);
        }
        const std::size_t condMark = conds.size();
        const Id G = antiderParam(dummy, depth + 1);
        if (G == NIL || hasBad(G)) {
            conds.resize(condMark);
            return NIL;
        }
        Id jumpSum = cst(0);
        if (jump && !atanJump(G, cst(1), jumpSum, 0)) {
            conds.resize(condMark);
            return NIL;
        }
        const Id uNode = mk(uOp, L);
        for (std::size_t k = condMark; k < conds.size(); ++k) {
            std::unordered_map<Id, Id> memo;
            conds[k].e = substX(conds[k].e, uNode, memo);
            if (conds[k].lo) {
                std::unordered_map<Id, Id> m2;
                conds[k].lo = substX(conds[k].lo, uNode, m2);
            }
            if (conds[k].hi) {
                std::unordered_map<Id, Id> m3;
                conds[k].hi = substX(conds[k].hi, uNode, m3);
            }
            if (conds[k].e == NIL) {
                conds.resize(condMark);
                return NIL;
            }
        }
        std::unordered_map<Id, Id> memo;
        const Id subst = substX(G, uNode, memo);
        if (subst == NIL) {
            conds.resize(condMark);
            return NIL;
        }
        Id result = dv(subst, scale);
        if (jump && !structZero(jumpSum)) {
            const Id fArg = dv(add(L, dv(piNode, cst(2))), piNode);
            result = add(result,
                         mul(dv(mul(piNode, jumpSum), A),
                             mk(Op::Floor, fArg)));
        }
        if (hasUnboundParam(A)) addCond(0, A);  // A != 0
        return result;
    };
    // Rewrite rest as a dummy expression in u = uOp(L): u itself
    // becomes X, even powers of the partner functions go through
    // the Pythagorean identities, anything else containing x
    // refuses.
    std::function<Id(Id, Op, Id, Id, int)> toDummy =
        [&](Id i, Op uOp, Id A, Id B, int dep) -> Id {
        if (dep > 64) return NIL;
        if (!t[i].hasX) return i;
        const Node nd = t[i];
        auto ident = [this, uOp](Op baseOp) {
            const Id X2 = ipw(X, 2);
            if (uOp == Op::Tan)
                return baseOp == Op::Sin
                           ? dv(X2, add(cst(1), X2))
                           : dv(cst(1), add(cst(1), X2));
            if (uOp == Op::Tanh)
                return baseOp == Op::Sinh
                           ? dv(X2, sub(cst(1), X2))
                           : dv(cst(1), sub(cst(1), X2));
            if (uOp == Op::Cosh) return sub(X2, cst(1));  // sinh^2
            if (uOp == Op::Sinh) return add(cst(1), X2);  // cosh^2
            return sub(cst(1), X2);  // sin^2 / cos^2
        };
        if (isTrig(nd.op)) {
            Id A1, B1;
            if (linParam(nd.a, A1, B1) && sameAff(A1, B1, A, B) &&
                nd.op == uOp)
                return X;
            return NIL;
        }
        if (nd.op == Op::PowI) {
            const Node base = t[nd.a];
            Id A1, B1;
            if (isTrig(base.op) && linParam(base.a, A1, B1) &&
                sameAff(A1, B1, A, B)) {
                if (base.op == uOp) return ipw(X, nd.n);
                if (nd.n % 2 == 0) return ipw(ident(base.op), nd.n / 2);
                return NIL;
            }
            const Id c = toDummy(nd.a, uOp, A, B, dep + 1);
            return c == NIL ? NIL : mk(Op::PowI, c, 0, 0, nd.n);
        }
        if (nd.op == Op::Add || nd.op == Op::Sub ||
            nd.op == Op::Mul || nd.op == Op::Div ||
            nd.op == Op::Pow || nd.op == Op::Hypot ||
            nd.op == Op::Atan2 || nd.op == Op::Max ||
            nd.op == Op::Min) {
            const Id ca = toDummy(nd.a, uOp, A, B, dep + 1);
            if (ca == NIL) return NIL;
            const Id cb = toDummy(nd.b, uOp, A, B, dep + 1);
            if (cb == NIL) return NIL;
            return mk(nd.op, ca, cb);
        }
        if (nd.op == Op::Var || nd.op == Op::Int) return NIL;
        const Id c = toDummy(nd.a, uOp, A, B, dep + 1);
        return c == NIL ? NIL : mk(nd.op, c);
    };
    // ---- split f = coeff * num / den ----
    Id coeff = cst(1), den = 0;
    std::vector<Id> num;
    auto addFactors = [&](Id expr) {
        std::vector<Id> fs;
        flatten(expr, fs);
        for (Id q : fs) {
            const Node qn = t[q];
            if (!qn.hasX) {
                coeff = mul(coeff, q);
            } else if ((qn.op == Op::PowI && qn.n == -1) ||
                       (qn.op == Op::Pow && isC(qn.b, -1))) {
                den = den ? mul(den, qn.a) : qn.a;
            } else {
                num.push_back(q);
            }
        }
    };
    const Node fnd = t[f];
    if (fnd.op == Op::Div) {
        addFactors(fnd.a);
        if (!t[fnd.b].hasX) coeff = dv(coeff, fnd.b);
        else den = den ? mul(den, fnd.b) : fnd.b;
    } else {
        addFactors(f);
    }
    if (structZero(coeff) || num.size() > 8) return NIL;
    auto restOf = [&](std::size_t skip, Id extra) {
        Id e = coeff;
        if (extra) e = mul(e, extra);
        for (std::size_t j = 0; j < num.size(); ++j)
            if (j != skip) e = mul(e, num[j]);
        if (den) e = dv(e, den);
        return e;
    };
    auto boundZero = [this](Id e) {
        long double v;
        return boundVal(e, v) && v == 0.0L;
    };
    // ---- (i) derivative substitution ----
    for (std::size_t i = 0; i < num.size(); ++i) {
        const Node qn = t[num[i]];
        Id Dnode = 0, extra = 0;
        int m = 0;
        bool secPow = false;
        if ((qn.op == Op::Sin || qn.op == Op::Cos ||
             qn.op == Op::Sinh || qn.op == Op::Cosh)) {
            Dnode = num[i];
            m = 1;
        } else if (qn.op == Op::PowI &&
                   (t[qn.a].op == Op::Sin || t[qn.a].op == Op::Cos ||
                    t[qn.a].op == Op::Sinh ||
                    t[qn.a].op == Op::Cosh)) {
            if (qn.n % 2 != 0 && qn.n != 0) {
                Dnode = qn.a;
                m = qn.n;
                if (m != 1) extra = ipw(Dnode, m - 1);
            } else if ((t[qn.a].op == Op::Cos ||
                        t[qn.a].op == Op::Cosh) &&
                       qn.n <= -2) {
                Dnode = qn.a;
                secPow = true;
                if (qn.n != -2) extra = ipw(Dnode, qn.n + 2);
            }
        }
        if (!Dnode) continue;
        const Op dop = t[Dnode].op;
        const Id L = t[Dnode].a;
        Id A, B;
        if (!linParam(L, A, B) || isC(A, 0) || boundZero(A)) continue;
        if (secPow) {
            const Op uOp = dop == Op::Cos ? Op::Tan : Op::Tanh;
            const Id dummy = toDummy(restOf(i, extra), uOp, A, B, 0);
            if (dummy == NIL) continue;
            if (Id r = tryDummy(dummy, uOp, A, A, L, dop == Op::Cos);
                r != NIL)
                return r;
            continue;
        }
        const Op uOp = dop == Op::Sin    ? Op::Cos
                       : dop == Op::Cos  ? Op::Sin
                       : dop == Op::Sinh ? Op::Cosh
                                         : Op::Sinh;
        const Id scale = dop == Op::Sin ? ng(A) : A;
        {
            const Id dummy = toDummy(restOf(i, extra), uOp, A, B, 0);
            if (dummy != NIL)
                if (Id r = tryDummy(dummy, uOp, scale, A, L, false);
                    r != NIL)
                    return r;
        }
        // sin(2L) = 2*sin(L)*cos(L): retry at the half argument
        // (sin(2*x)/(a^2+b^2*sin(x)^2) and kin).
        if (dop == Op::Sin && m == 1) {
            const Id Ah = dv(A, cst(2)), Bh = dv(B, cst(2));
            if (!boundZero(Ah)) {
                const Id Lh = affineNode(Ah, Bh);
                const Id rest0 = restOf(i, 0);
                for (int side = 0; side < 2; ++side) {
                    const Op u2 = side == 0 ? Op::Cos : Op::Sin;
                    const Id rest = mul(
                        mul(cst(2),
                            mk(side == 0 ? Op::Cos : Op::Sin, Lh)),
                        rest0);
                    const Id dummy = toDummy(rest, u2, Ah, Bh, 0);
                    if (dummy == NIL) continue;
                    if (Id r = tryDummy(dummy, u2,
                                        side == 0 ? ng(Ah) : Ah, Ah, Lh,
                                        false);
                        r != NIL)
                        return r;
                }
            }
        }
    }
    // ---- denominator shapes alpha + beta*T / alpha + beta*T^2 ----
    auto parseDen = [&](bool wantSq, Id& alpha, Id& beta, Op& top,
                        Id& A, Id& B, Id& L) {
        alpha = cst(0);
        beta = cst(0);
        top = Op::Const;
        std::vector<std::pair<int, Id>> terms;
        std::function<void(Id, int)> collect = [&](Id e, int sgn) {
            const Node en = t[e];
            if (en.op == Op::Add) {
                collect(en.a, sgn);
                collect(en.b, sgn);
            } else if (en.op == Op::Sub) {
                collect(en.a, sgn);
                collect(en.b, -sgn);
            } else if (en.op == Op::Neg) {
                collect(en.a, -sgn);
            } else {
                terms.push_back({sgn, e});
            }
        };
        collect(den, 1);
        for (auto [sgn, term] : terms) {
            if (!t[term].hasX) {
                alpha = sgn > 0 ? add(alpha, term) : sub(alpha, term);
                continue;
            }
            std::vector<Id> fs;
            flatten(term, fs);
            Id c = cst(1), tnode = 0;
            for (Id q : fs) {
                if (!t[q].hasX) {
                    c = mul(c, q);
                    continue;
                }
                if (tnode) return false;
                const Node qn = t[q];
                if (wantSq && qn.op == Op::PowI && qn.n == 2 &&
                    isTrig(t[qn.a].op)) {
                    tnode = qn.a;
                } else if (wantSq && qn.op == Op::PowI && qn.n == 2 &&
                           t[qn.a].op == Op::Mul) {
                    // (c*T)^2
                    std::vector<Id> bs;
                    flatten(qn.a, bs);
                    for (Id bq : bs) {
                        if (!t[bq].hasX) c = mul(c, ipw(bq, 2));
                        else if (!tnode && isTrig(t[bq].op)) tnode = bq;
                        else return false;
                    }
                } else if (!wantSq && isTrig(qn.op)) {
                    tnode = q;
                } else {
                    return false;
                }
            }
            if (!tnode) return false;
            const Op op = t[tnode].op;
            if (wantSq && (op == Op::Tan || op == Op::Tanh))
                return false;
            Id A1, B1;
            if (!linParam(t[tnode].a, A1, B1)) return false;
            if (top == Op::Const) {
                top = op;
                A = A1;
                B = B1;
                L = t[tnode].a;
            } else if (op != top || !sameAff(A1, B1, A, B)) {
                return false;
            }
            beta = sgn > 0 ? add(beta, c) : sub(beta, c);
        }
        return top != Op::Const;
    };
    if (num.empty() && den) {
        Id alpha, beta, A, B, L;
        Op top;
        // ---- (ii) coeff/(alpha+beta*T^2) ----
        if (parseDen(true, alpha, beta, top, A, B, L) &&
            !isC(A, 0) && !boundZero(A) &&
            !(boundZero(alpha) && boundZero(beta))) {
            Id aq, gq;
            Op uOp;
            bool jump = false;
            switch (top) {
                case Op::Cos:
                    aq = alpha; gq = add(alpha, beta);
                    uOp = Op::Tan; jump = true; break;
                case Op::Sin:
                    aq = add(alpha, beta); gq = alpha;
                    uOp = Op::Tan; jump = true; break;
                case Op::Cosh:
                    aq = ng(alpha); gq = add(alpha, beta);
                    uOp = Op::Tanh; break;
                default:  // Sinh
                    aq = sub(beta, alpha); gq = alpha;
                    uOp = Op::Tanh; break;
            }
            const Id dummy =
                dv(coeff, add(mul(aq, ipw(X, 2)), gq));
            if (Id r = tryDummy(dummy, uOp, A, A, L, jump); r != NIL)
                return r;
        }
        // ---- (iii) coeff/(alpha+beta*T) ----
        if (parseDen(false, alpha, beta, top, A, B, L) &&
            !structZero(beta) && !isC(A, 0) && !boundZero(A)) {
            if (top == Op::Tan) {
                const Id S = add(ipw(alpha, 2), ipw(beta, 2));
                if (!boundZero(S)) {
                    const Id D = add(mul(alpha, mk(Op::Cos, L)),
                                     mul(beta, mk(Op::Sin, L)));
                    Id r = dv(mul(coeff,
                                  add(mul(dv(beta, S), lnAbs(D)),
                                      mul(dv(alpha, S), L))),
                              A);
                    if (hasUnboundParam(A)) addCond(0, A);
                    if (hasUnboundParam(S)) addCond(0, S);
                    return r;
                }
            } else if (top == Op::Tanh) {
                const Id Dm = sub(ipw(alpha, 2), ipw(beta, 2));
                if (boundZero(Dm)) {
                    // alpha = +-beta bound: 1+-tanh(L) =
                    // exp(+-L)/cosh(L), elementary exponential.
                    long double av, bv;
                    if (boundVal(alpha, av) && boundVal(beta, bv) &&
                        av != 0.0L) {
                        const Id inner =
                            av == bv
                                ? sub(dv(L, cst(2)),
                                      dv(mk(Op::Exp,
                                            ng(mul(cst(2), L))),
                                         cst(4)))
                                : add(dv(mk(Op::Exp, mul(cst(2), L)),
                                         cst(4)),
                                      dv(L, cst(2)));
                        Id r = dv(mul(coeff, inner), mul(alpha, A));
                        if (hasUnboundParam(A)) addCond(0, A);
                        return r;
                    }
                } else {
                    const Id D = add(mul(alpha, mk(Op::Cosh, L)),
                                     mul(beta, mk(Op::Sinh, L)));
                    Id r = dv(mul(coeff,
                                  add(mul(dv(ng(beta), Dm), lnAbs(D)),
                                      mul(dv(alpha, Dm), L))),
                              A);
                    if (hasUnboundParam(A)) addCond(0, A);
                    if (hasUnboundParam(Dm)) addCond(0, Dm);
                    return r;
                }
            } else {
                // Weierstrass: t = tan(L/2) / tanh(L/2).
                const bool hyp = top == Op::Sinh || top == Op::Cosh;
                Id aq, bq, gq;
                if (top == Op::Cos) {
                    aq = sub(alpha, beta); bq = cst(0);
                    gq = add(alpha, beta);
                } else if (top == Op::Sin) {
                    aq = alpha; bq = mul(cst(2), beta); gq = alpha;
                } else if (top == Op::Cosh) {
                    aq = sub(beta, alpha); bq = cst(0);
                    gq = add(alpha, beta);
                } else {  // Sinh
                    aq = ng(alpha); bq = mul(cst(2), beta);
                    gq = alpha;
                }
                const Id denQ = add(add(mul(aq, ipw(X, 2)),
                                        mul(bq, X)),
                                    gq);
                const Id dummy = dv(mul(cst(2), coeff), denQ);
                const Id tNode = mk(hyp ? Op::Tanh : Op::Tan,
                                    dv(L, cst(2)));
                // tryDummy substitutes X -> uOp(L); here the
                // dummy variable is t itself, so route through
                // a manual copy with uNode = tNode.
                const std::size_t condMark = conds.size();
                const Id G = antiderParam(dummy, depth + 1);
                if (G != NIL && !hasBad(G)) {
                    for (std::size_t k = condMark; k < conds.size();
                         ++k) {
                        std::unordered_map<Id, Id> memo;
                        conds[k].e = substX(conds[k].e, tNode, memo);
                    }
                    std::unordered_map<Id, Id> memo;
                    const Id subst = substX(G, tNode, memo);
                    if (subst != NIL) {
                        Id r = dv(subst, A);
                        if (!hyp) {
                            const Id D = expandPoly(sub(
                                mul(cst(4), mul(aq, gq)), ipw(bq, 2)));
                            long double dvv;
                            const bool atanBranch =
                                boundVal(D, dvv)
                                    ? dvv > 0.0L
                                    : signOf(D) != 0 && signOf(D) != -1;
                            if (atanBranch) {
                                const Id C = dv(
                                    mul(mul(cst(4), piNode),
                                        mul(coeff, signExpr(aq))),
                                    mul(A, mk(Op::Sqrt, D)));
                                const Id fArg =
                                    dv(add(L, piNode),
                                       mul(cst(2), piNode));
                                r = add(r, mul(C, mk(Op::Floor,
                                                     fArg)));
                            }
                        }
                        if (hasUnboundParam(A)) addCond(0, A);
                        return r;
                    }
                }
                conds.resize(condMark);
            }
        }
    }
    // ---- (iv) tan(L)*tan(L+delta) / tanh mirror ----
    if (num.size() == 2 && !den &&
        t[num[0]].op == t[num[1]].op &&
        (t[num[0]].op == Op::Tan || t[num[0]].op == Op::Tanh)) {
        const Op op = t[num[0]].op;
        Id A1, B1, A2, B2;
        if (linParam(t[num[0]].a, A1, B1) &&
            linParam(t[num[1]].a, A2, B2) && eqExpr(A1, A2) &&
            !isC(A1, 0) && !boundZero(A1)) {
            const Id L = t[num[0]].a;
            const Id delta = sub(B2, B1);
            const Id tt = mk(op, delta);
            if (!boundZero(tt)) {
                Id inner;
                if (op == Op::Tan) {
                    const Id cosL = mk(Op::Cos, L);
                    inner = sub(
                        dv(lnAbs(dv(cosL,
                                    sub(cosL,
                                        mul(tt, mk(Op::Sin, L))))),
                           tt),
                        L);
                } else {
                    const Id coshL = mk(Op::Cosh, L);
                    inner = add(
                        dv(lnAbs(dv(coshL,
                                    add(coshL,
                                        mul(tt, mk(Op::Sinh, L))))),
                           tt),
                        L);
                }
                Id r = dv(mul(coeff, inner), A1);
                if (hasUnboundParam(A1)) addCond(0, A1);
                if (hasUnboundParam(delta)) addCond(0, tt);
                return r;
            }
        }
    }
    // ---- (v) general tan-rational, round 498 (post-705
    // part 2, Timofeev symbolic #363): the whole integrand is
    // rational in t = tan(L) (resp. tanh(L)), L = A*x+B affine,
    // with x-free coefficients. Atoms allowed: tan(L) itself,
    // sin/cos/tan at 2L (sin2L = 2t/(1+t^2), cos2L =
    // (1-t^2)/(1+t^2), tan2L = 2t/(1-t^2); hyperbolic mirrors
    // with 1-t^2), and sin(L)^a*cos(L)^b with a+b even in any
    // product/quotient spelling (sec/csc/cot included), since
    // sin^a*cos^b = t^a/(1+t^2)^((a+b)/2). Odd sin/cos alone,
    // other x-dependence and mixed trig/hyperbolic refuse.
    // dx = dt/(A*(1+t^2)) (resp. dt/(A*(1-t^2))), so the dummy
    // integrand is R(X)/(1+-X^2) for antiderParam(); tryDummy
    // substitutes back, rewrites dummy conditions and adds the
    // atan jump correction across L = pi/2 (mod pi) in the trig
    // case. Runs last inside this family so shapes (i)-(iv)
    // keep their leaner forms. Domain/branch: that of the
    // integrand (cos L != 0, plus whatever poles R(t) has);
    // dummy conditions may exclude removable points of the
    // written form, as elsewhere in this family.
    {
        struct Cand { Id A, B; bool hyp; };
        std::vector<Cand> cands;
        bool mixed = false, seenTrig = false, seenHyp = false;
        int nodeCount = 0;
        std::vector<Id> stack{f};
        std::unordered_map<Id, char> seen;
        while (!stack.empty() && nodeCount <= 200) {
            const Id i = stack.back();
            stack.pop_back();
            if (!seen.emplace(i, 1).second) continue;
            ++nodeCount;
            const Node nd = t[i];
            if (isTrig(nd.op)) {
                const bool hyp = nd.op == Op::Sinh ||
                                 nd.op == Op::Cosh ||
                                 nd.op == Op::Tanh;
                if (hyp) seenHyp = true; else seenTrig = true;
                Id A1, B1;
                if (linParam(nd.a, A1, B1) && !isC(A1, 0) &&
                    !boundZero(A1)) {
                    cands.push_back({A1, B1, hyp});
                    cands.push_back({dv(A1, cst(2)),
                                     dv(B1, cst(2)), hyp});
                }
                continue;  // do not descend into the argument
            }
            if (nd.op == Op::Const || nd.op == Op::Var ||
                nd.op == Op::Param || !nd.hasX)
                continue;
            stack.push_back(nd.a);
            if (nd.op == Op::Add || nd.op == Op::Sub ||
                nd.op == Op::Mul || nd.op == Op::Div ||
                nd.op == Op::Pow)
                stack.push_back(nd.b);
        }
        mixed = seenTrig && seenHyp;
        if (!mixed && nodeCount <= 200) {
            for (std::size_t ci = 0; ci < cands.size(); ++ci) {
                const Id A = cands[ci].A, B = cands[ci].B;
                const bool hyp = cands[ci].hyp;
                bool dup = false;
                for (std::size_t cj = 0; cj < ci; ++cj)
                    if (cands[cj].hyp == hyp &&
                        eqExpr(cands[cj].A, A) &&
                        eqExpr(cands[cj].B, B))
                        dup = true;
                if (dup || boundZero(A)) continue;
                const Op sinOp = hyp ? Op::Sinh : Op::Sin;
                const Op cosOp = hyp ? Op::Cosh : Op::Cos;
                const Op tanOp = hyp ? Op::Tanh : Op::Tan;
                const Id X2 = ipw(X, 2);
                const Id den1 = hyp ? sub(cst(1), X2)
                                    : add(cst(1), X2);
                // 0 = not an atom of this family at L or 2L,
                // 1 = at L, 2 = at 2L.
                auto atomKind = [&](Id i) -> int {
                    const Node nd = t[i];
                    if (nd.op != sinOp && nd.op != cosOp &&
                        nd.op != tanOp)
                        return 0;
                    Id A1, B1;
                    if (!linParam(nd.a, A1, B1)) return 0;
                    if (sameAff(A1, B1, A, B)) return 1;
                    if (eqExpr(A1, mul(cst(2), A)) &&
                        eqExpr(B1, mul(cst(2), B)))
                        return 2;
                    return 0;
                };
                auto atomDummy = [&](Op op, int kind) -> Id {
                    if (kind == 1)
                        return op == tanOp ? X : NIL;
                    if (op == sinOp)
                        return dv(mul(cst(2), X), den1);
                    if (op == cosOp)
                        return hyp ? dv(add(cst(1), X2),
                                        sub(cst(1), X2))
                                   : dv(sub(cst(1), X2),
                                        add(cst(1), X2));
                    return hyp ? dv(mul(cst(2), X),
                                    add(cst(1), X2))
                               : dv(mul(cst(2), X),
                                    sub(cst(1), X2));
                };
                std::function<Id(Id, int)> toTan =
                    [&](Id i, int dep) -> Id {
                    if (dep > 64) return NIL;
                    if (!t[i].hasX) return i;
                    const Node nd = t[i];
                    if (isTrig(nd.op)) {
                        const int kind = atomKind(i);
                        return kind ? atomDummy(nd.op, kind)
                                    : NIL;
                    }
                    if (nd.op == Op::PowI) {
                        if (nd.n > 16 || nd.n < -16) return NIL;
                        const int kind = atomKind(nd.a);
                        if (kind == 1) {
                            const Op bop = t[nd.a].op;
                            if (bop == tanOp) return ipw(X, nd.n);
                            if (nd.n % 2 != 0) return NIL;
                            const Id sq = bop == sinOp
                                ? dv(X2, den1)
                                : dv(cst(1), den1);
                            return ipw(sq, nd.n / 2);
                        }
                        if (kind == 2)
                            return ipw(atomDummy(t[nd.a].op, 2),
                                       nd.n);
                        if (t[nd.a].op == Op::Div) {
                            const Id ca = toTan(
                                ipw(t[nd.a].a, nd.n), dep + 1);
                            if (ca == NIL) return NIL;
                            const Id cb = toTan(
                                ipw(t[nd.a].b, nd.n), dep + 1);
                            return cb == NIL ? NIL : dv(ca, cb);
                        }
                        const Id c = toTan(nd.a, dep + 1);
                        return c == NIL ? NIL : ipw(c, nd.n);
                    }
                    if (nd.op == Op::Mul) {
                        std::vector<Id> fs;
                        flatten(i, fs);
                        int aExp = 0, bExp = 0;
                        Id result = cst(1);
                        for (Id q : fs) {
                            // sin^a / cos^b factor spellings.
                            Op fop = Op::Const;
                            int fexp = 0;
                            Id fcoeff = 0;
                            const Node qn = t[q];
                            if (atomKind(q) == 1 &&
                                qn.op != tanOp) {
                                fop = qn.op;
                                fexp = 1;
                            } else if (qn.op == Op::PowI &&
                                       atomKind(qn.a) == 1 &&
                                       t[qn.a].op != tanOp) {
                                fop = t[qn.a].op;
                                fexp = qn.n;
                            } else if (qn.op == Op::Div &&
                                       !t[qn.a].hasX) {
                                const Node dn = t[qn.b];
                                if (atomKind(qn.b) == 1 &&
                                    dn.op != tanOp) {
                                    fop = dn.op;
                                    fexp = -1;
                                    fcoeff = qn.a;
                                } else if (dn.op == Op::PowI &&
                                           atomKind(dn.a) == 1 &&
                                           t[dn.a].op != tanOp) {
                                    fop = t[dn.a].op;
                                    fexp = -dn.n;
                                    fcoeff = qn.a;
                                }
                            }
                            if (fop != Op::Const) {
                                if (fop == sinOp) aExp += fexp;
                                else bExp += fexp;
                                if (fcoeff)
                                    result = mul(result, fcoeff);
                                continue;
                            }
                            const Id c = toTan(q, dep + 1);
                            if (c == NIL) return NIL;
                            result = mul(result, c);
                        }
                        if (aExp != 0 || bExp != 0) {
                            if ((aExp + bExp) % 2 != 0)
                                return NIL;
                            result = mul(
                                result,
                                dv(ipw(X, aExp),
                                   ipw(den1, (aExp + bExp) / 2)));
                        }
                        return result;
                    }
                    if (nd.op == Op::Div) {
                        const Id ca = toTan(nd.a, dep + 1);
                        const Id cb = ca == NIL
                            ? NIL : toTan(nd.b, dep + 1);
                        if (ca != NIL && cb != NIL)
                            return dv(ca, cb);
                        if (t[nd.b].op == Op::Add ||
                            t[nd.b].op == Op::Sub)
                            return NIL;
                        return toTan(mul(nd.a, ipw(nd.b, -1)),
                                     dep + 1);
                    }
                    if (nd.op == Op::Add || nd.op == Op::Sub) {
                        const Id ca = toTan(nd.a, dep + 1);
                        if (ca == NIL) return NIL;
                        const Id cb = toTan(nd.b, dep + 1);
                        return cb == NIL ? NIL
                                         : mk(nd.op, ca, cb);
                    }
                    if (nd.op == Op::Neg) {
                        const Id c = toTan(nd.a, dep + 1);
                        return c == NIL ? NIL : ng(c);
                    }
                    if (nd.op == Op::Pow && !t[nd.b].hasX) {
                        const Id c = toTan(nd.a, dep + 1);
                        return c == NIL ? NIL
                                        : mk(Op::Pow, c, nd.b);
                    }
                    return NIL;
                };
                const Id dummy = toTan(f, 0);
                if (dummy == NIL || !t[dummy].hasX) continue;
                const Id dd = dv(dummy, den1);
                if (Id r = tryDummy(dd, tanOp, A, A,
                                    affineNode(A, B), !hyp);
                    r != NIL)
                    return r;
                // Retry with nested fractions combined
                // (cos^2/(pb+sin^2) -> pa/(((pb+1)X^2+pb)*
                // (X^2+1))): the nested spelling can refuse in
                // antiderParam where the combined rational
                // closes. Any condition simplifyRat registers
                // is in the dummy variable, so roll it back;
                // tryDummy registers the real ones through
                // substitution.
                const std::size_t cm = conds.size();
                Id sd = simplifyRat(dd);
                conds.resize(cm);
                for (int guard = 0; guard < 8; ++guard) {
                    const Node sn = t[sd];
                    if (sn.op != Op::Div) break;
                    if (t[sn.a].op == Op::Div)
                        sd = dv(t[sn.a].a, mul(t[sn.a].b, sn.b));
                    else if (t[sn.b].op == Op::Div)
                        sd = dv(mul(sn.a, t[sn.b].b), t[sn.b].a);
                    else
                        break;
                }
                if (sd != NIL && sd != dd && t[sd].hasX)
                    if (Id r = tryDummy(sd, tanOp, A, A,
                                        affineNode(A, B), !hyp);
                        r != NIL)
                        return r;
            }
        }
    }
    return NIL;
}
// Heavy pass, item 1 part 14: derivative substitution with
// symbolic coefficients (the log block of the symbolic Timofeev
// gap: 1/(x*(1+ln(x/a))), (a+b*ln x)^n/x, 1/(x*(a+b*ln x)^n),
// 1/(x*sqrt(ln(x)^2+-a^2)), 1/(x*ln x*sqrt(a^2+-ln(x)^2)) --
// plus atan(x)^n/(1+x^2), asin(x/a)^(3/2)/sqrt(a^2-x^2),
// 1/(sqrt(x)*(a*x+b)), x/sqrt(a^4-x^4) and
// (a+b*x^k)^n*x^(k-1)), coeff/(D*sqrt(Q)) with Q = alpha*D^2+beta
// (1/(x*sqrt(x^2+-a^2)), 1/(x*sqrt(a^2-x^2)) -- also the dummy
// the log cases reduce to), and ln(L)/(affine)^k by parts
// (ln(x)/(a+b*x)^2).
//
// Derivative substitution: the integrand, read as a product /
// quotient of factors, must be G(u(x)) times exactly one
// derivative factor, where u is ln(L)/ln|L| (factor 1/D,
// D proportional to the affine L), atan(L)/atanh(L) (factor
// 1/Q, Q proportional to 1+-L^2), asin/acos/asinh/acosh(L)
// (factor 1/sqrt(Q), Q proportional to 1-L^2 / 1+L^2 / L^2-1),
// sqrt(L) (factor 1/sqrt(L)) or x^k / x^m (factor x^(k-1) /
// x^(m-1) in the numerator). Every other factor must mention x
// only inside u; replacing u by the dummy X gives a dummy
// integrand for antiderParam(), so all earlier families
// compose (the dummy of 1/(x*sqrt(ln(x)^2+a^2)) is
// 1/sqrt(X^2+a^2); of 1/(x*ln x*sqrt(a^2+ln(x)^2)) it is
// 1/(X*sqrt(a^2+X^2)), closed by the rule below). Conditions
// registered for the dummy are rewritten through X -> u, as in
// part 13. A (the affine slope) bound to 0 refuses; unbound it
// registers A != 0. The sqrt(Q) forms need the proportionality
// constant k > 0 (Q = k*(1-L^2) etc.), registered when unbound,
// refused when bound <= 0. Domain/branch: that of the integrand
// (L > 0 for ln(L), |L| <= 1 for asin/acos, ...); no branch
// correction is needed -- u itself is continuous where the
// integrand is real, unlike the tan substitutions of part 13.
// A dummy result containing Floor/Int refuses.
//
// coeff/(D*sqrt(Q)), D affine, Q = alpha*D^2+beta with alpha,
// beta x-free: with w = sqrt(Q),
//   beta > 0: -(1/(Ad*sqrt(beta))) *
//             ln((sqrt(beta)+w)/|D|)   (any sign of alpha)
//   beta < 0: -(1/(Ad*sqrt(-beta))) * atan(sqrt(-beta)/w)
//   beta = 0: -1/(Ad*sqrt(alpha)*|D|)  (alpha > 0)
// times coeff; the |D| makes both signs of D work. Unknown
// sign of beta takes the beta > 0 branch with the condition
// registered (a bound value violating it falls back to
// quadrature, never the wrong branch).
//
// coeff*ln(L)/M^k, L and M affine, 2 <= k <= 8, by parts:
// v = -1/((k-1)*B*M^(k-1)) for M = B*x+C, remainder
// coeff*A/((k-1)*B*L*M^(k-1)) -- quadratic denominator when
// k = 2 (part 2), a pure power when L is proportional to M.
// k = 1 (heavy pass item 2, part 1) is dilogarithmic: with
// L = A*x+B, M = C*x+D, beta = (B*C-A*D)/C (so L = (A/C)*M +
// beta), int ln(L)/M dx = (ln|beta|*ln|M| - Li2(-A*M/(B*C-A*D)))/C,
// since d/du Li2(u) = -ln|1-u|/u also for u > 1 in the real
// dilog of common.hpp, and 1-u = L/beta. Proportional L, M
// (beta = 0) gives ln(L)^2/(2*C). Domain/branch: L > 0 (or
// L != 0 for ln|L|), M != 0; no branch correction -- the
// antiderivative is continuous on each interval where the
// integrand is real, the dilog argument crossing 1 exactly
// where L crosses 0.
inline void Engine::splitFactors443(Id e, int pol, std::vector<Id>& num,
                     std::vector<Id>& den) {
    std::vector<Id> fs;
    flatten(e, fs);
    for (Id q : fs) {
        const Node qn = t[q];
        if (qn.op == Op::Div) {
            splitFactors443(qn.a, pol, num, den);
            splitFactors443(qn.b, -pol, num, den);
        } else if (qn.op == Op::PowI && qn.n == -1) {
            // (x*sqrt(Q))^-1: split the composite base too.
            splitFactors443(qn.a, -pol, num, den);
        } else if (qn.op == Op::PowI && qn.n < 0) {
            (pol > 0 ? den : num).push_back(ipw(qn.a, -qn.n));
        } else if (qn.op == Op::Pow && isC(qn.b, -1)) {
            splitFactors443(qn.a, -pol, num, den);
        } else if (qn.op == Op::Pow && isC(qn.b, -0.5L)) {
            (pol > 0 ? den : num).push_back(mk(Op::Sqrt, qn.a));
        } else {
            (pol > 0 ? num : den).push_back(q);
        }
    }
}
inline bool Engine::hasBad443(Id root) {
    std::vector<Id> st{root};
    std::unordered_map<Id, char> seen;
    while (!st.empty()) {
        const Id i = st.back();
        st.pop_back();
        if (!seen.emplace(i, 1).second) continue;
        const Node nd = t[i];
        if (nd.op == Op::Floor || nd.op == Op::Int) return true;
        if (nd.op == Op::Const || nd.op == Op::Var ||
            nd.op == Op::Param || nd.op == Op::VarY ||
            nd.op == Op::VarYp || nd.op == Op::VarZ ||
            nd.op == Op::VarU)
            continue;
        st.push_back(nd.a);
        if (nd.op == Op::Add || nd.op == Op::Sub ||
            nd.op == Op::Mul || nd.op == Op::Div ||
            nd.op == Op::Pow || nd.op == Op::Hypot ||
            nd.op == Op::Atan2 || nd.op == Op::Max ||
            nd.op == Op::Min)
            st.push_back(nd.b);
    }
    return false;
}
// Heavy pass, item 1 part 16: P(x)/(x^s*Q^k), Q = A*x^2+B*x+C
// a symbolic quadratic, 1 <= s,k <= 6, s+k <= 9,
// deg P + s + 2k <= 16 -- the dummy shape the u = x^2
// substitution below reduces 1/(x*(a^4+x^4)^3) and
// 1/(x^3*(a^4+x^4)^3) to (1/(2*X*(a^4+X^2)^3) and
// 1/(2*X^2*(a^4+X^2)^3)), and a family in its own right
// (1/(x*(a+x^2)) did not close before). Reduction by
// Q - C = x*(A*x+B):
//   P/(x^s*Q^k) = P/(C*x^s*Q^(k-1))
//                 - P*(A*x+B)/(C*x^(s-1)*Q^k),
// recursing until k = 0 (Laurent polynomial, term by term,
// ln|x| at exponent -1) or s = 0 (part 15's P/Q^k). Needs
// C != 0, registered when unbound; C bound to 0 refuses
// (Q = x*(A*x+B) is a different denominator shape).
// Domain: x != 0 and Q != 0 on the interval.
inline Id Engine::antiderParamMonoQuadPowRec(std::vector<Id> pc, int pdeg,
                              int s, int k, Id A, Id B, Id C,
                              Id base) {
    while (pdeg > 0 && structZero(pc[static_cast<std::size_t>(pdeg)]))
        --pdeg;
    bool any = false;
    for (int j = 0; j <= pdeg; ++j)
        if (!structZero(pc[static_cast<std::size_t>(j)])) any = true;
    if (!any) return cst(0);
    if (k == 0) {
        Id result = 0;
        bool have = false;
        for (int j = 0; j <= pdeg; ++j) {
            const Id cj = pc[static_cast<std::size_t>(j)];
            if (structZero(cj)) continue;
            const int e = j - s;
            const Id term = e == -1
                ? mul(cj, mk(Op::Ln, mk(Op::Abs, X)))
                : dv(mul(cj, ipw(X, e + 1)),
                     cst(static_cast<long double>(e) + 1.0L));
            result = have ? add(result, term) : term;
            have = true;
        }
        return have ? result : cst(0);
    }
    if (s == 0) {
        Id num = 0;
        bool have = false;
        for (int j = 0; j <= pdeg; ++j) {
            const Id cj = pc[static_cast<std::size_t>(j)];
            if (structZero(cj)) continue;
            const Id term = j == 0 ? cj : mul(cj, ipw(X, j));
            num = have ? add(num, term) : term;
            have = true;
        }
        return antiderParamQuadPow(have ? num : cst(0), base, k);
    }
    const Id t1 = antiderParamMonoQuadPowRec(pc, pdeg, s, k - 1,
                                             A, B, C, base);
    if (t1 == NIL) return NIL;
    std::vector<Id> p2(static_cast<std::size_t>(pdeg) + 2, cst(0));
    for (int j = 0; j <= pdeg; ++j) {
        const Id cj = pc[static_cast<std::size_t>(j)];
        if (structZero(cj)) continue;
        if (!structZero(B)) {
            const Id term = mul(cj, B);
            Id& slot = p2[static_cast<std::size_t>(j)];
            slot = structZero(slot) ? term : add(slot, term);
        }
        if (!structZero(A)) {
            const Id term = mul(cj, A);
            Id& slot = p2[static_cast<std::size_t>(j) + 1];
            slot = structZero(slot) ? term : add(slot, term);
        }
    }
    const Id t2 = antiderParamMonoQuadPowRec(p2, pdeg + 1, s - 1,
                                             k, A, B, C, base);
    if (t2 == NIL) return NIL;
    return dv(sub(t1, t2), C);
}
inline Id Engine::antiderParamMonoQuadPow(Id f) {
    std::vector<Id> num, den;
    splitFactors443(f, 1, num, den);
    if (den.size() != 2) return NIL;
    int s = 0, k = 0;
    Id base = 0;
    for (int i = 0; i < 2; ++i) {
        const Id q = den[static_cast<std::size_t>(i)];
        const Node qn = t[q];
        int e;
        if (qn.op == Op::Var && s == 0) {
            s = 1;
        } else if (powIntExp(q, e) && t[qn.a].op == Op::Var &&
                   e >= 1 && s == 0) {
            s = e;
        } else if (base == 0 && powIntExp(q, e) && e >= 1) {
            base = qn.a;
            k = e;
        } else if (base == 0) {
            base = q;
            k = 1;
        } else {
            return NIL;
        }
    }
    if (s < 1 || s > 6 || k < 1 || k > 6 || s + k > 9) return NIL;
    Id A, B, C;
    if (!quadParam(base, A, B, C)) return NIL;
    long double cv;
    if (boundVal(C, cv) && cv == 0.0L) return NIL;
    Id numNode = cst(1);
    for (Id q : num) numNode = mul(numNode, q);
    std::vector<Id> pc;
    int pdeg = -1;
    if (!polyParamCoeffs(numNode, 8, pc, pdeg)) return NIL;
    if (pdeg < 0) return cst(0);
    if (pdeg + s + 2 * k > 16) return NIL;
    const std::size_t condMark = conds.size();
    if (!boundVal(C, cv)) addCond(0, C);  // C != 0
    const Id r = antiderParamMonoQuadPowRec(pc, pdeg, s, k,
                                            A, B, C, base);
    if (r == NIL) conds.resize(condMark);
    return r;
}
inline Id Engine::antiderParamDerivSubst(Id f, int depth) {
    std::vector<Id> num, den;
    splitFactors443(f, 1, num, den);
    if (num.size() + den.size() > 12) return NIL;
    struct Cand {
        Id u;      // the substitution node u(x)
        Op kind;   // Ln/Atan/Asin/Acos/Atanh/Asinh/Acosh/Sqrt/Pow/PowI
        Id A, B;   // affine L = A*x+B (not for Pow/PowI)
        Id L;      // affine argument node
        Id k;      // exponent for Pow (x^k)
        int m;     // exponent for PowI (x^m)
    };
    std::vector<Cand> cands;
    auto addCand = [&](Cand c) {
        for (const Cand& o : cands)
            if (sameExpr(o.u, c.u)) return;
        cands.push_back(c);
    };
    // Collect candidate u nodes from every factor subtree.
    std::vector<Id> st;
    for (Id q : num) st.push_back(q);
    for (Id q : den) st.push_back(q);
    std::unordered_map<Id, char> seen;
    while (!st.empty()) {
        const Id i = st.back();
        st.pop_back();
        if (!seen.emplace(i, 1).second) continue;
        const Node nd = t[i];
        if (!nd.hasX) continue;
        switch (nd.op) {
            case Op::Ln: case Op::Atan: case Op::Asin:
            case Op::Acos: case Op::Atanh: case Op::Asinh:
            case Op::Acosh: case Op::Sqrt: {
                Id arg = nd.a;
                if (nd.op == Op::Ln && t[arg].op == Op::Abs)
                    arg = t[arg].a;
                Id A, B;
                if (linParam(arg, A, B) && !structZero(A))
                    addCand({i, nd.op, A, B, arg, 0, 0});
                break;
            }
            case Op::Pow:
                if (t[nd.a].op == Op::Var && !t[nd.b].hasX &&
                    t[nd.b].op != Op::Const)
                    addCand({i, Op::Pow, 0, 0, 0, nd.b, 0});
                break;
            case Op::PowI:
                if (t[nd.a].op == Op::Var && nd.n >= 2) {
                    addCand({i, Op::PowI, 0, 0, 0, 0, nd.n});
                    // x/sqrt(a^4-x^4): u = x^2 hides in x^4.
                    for (int m = 2; m < nd.n && nd.n <= 16; ++m)
                        if (nd.n % m == 0)
                            addCand({ipw(X, m), Op::PowI, 0, 0, 0, 0, m});
                }
                break;
            default: break;
        }
        if (nd.op == Op::Const || nd.op == Op::Var ||
            nd.op == Op::Param)
            continue;
        st.push_back(nd.a);
        if (nd.op == Op::Add || nd.op == Op::Sub ||
            nd.op == Op::Mul || nd.op == Op::Div ||
            nd.op == Op::Pow || nd.op == Op::Hypot ||
            nd.op == Op::Atan2 || nd.op == Op::Max ||
            nd.op == Op::Min)
            st.push_back(nd.b);
    }
    auto containsOutside = [&](Id e, const Cand& c, auto&& self, int dep) -> bool {
        if (dep > 64) return true;
        if (sameExpr(e, c.u)) return false;
        if (c.kind == Op::PowI && t[e].op == Op::PowI &&
            t[t[e].a].op == Op::Var && t[e].n % c.m == 0)
            return false;  // x^j = u^(j/m)
        if (!t[e].hasX) return false;
        const Node nd = t[e];
        if (nd.op == Op::Var) return c.kind != Op::Sqrt;
        if (self(nd.a, c, self, dep + 1)) return true;
        if (nd.op == Op::Add || nd.op == Op::Sub ||
            nd.op == Op::Mul || nd.op == Op::Div ||
            nd.op == Op::Pow || nd.op == Op::Hypot ||
            nd.op == Op::Atan2 || nd.op == Op::Max ||
            nd.op == Op::Min)
            return self(nd.b, c, self, dep + 1);
        return false;
    };
    std::function<Id(Id, const Cand&, std::unordered_map<Id, Id>&)> replaceU =
        [&](Id e, const Cand& c, std::unordered_map<Id, Id>& memo) -> Id {
        if (sameExpr(e, c.u)) return X;
        if (c.kind == Op::PowI && t[e].op == Op::PowI &&
            t[t[e].a].op == Op::Var && t[e].n % c.m == 0)
            return ipw(X, t[e].n / c.m);
        if (c.kind == Op::Sqrt && t[e].op == Op::Var)
            return dv(sub(ipw(X, 2), c.B), c.A);  // x = (u^2-B)/A
        if (!t[e].hasX) return e;
        if (auto it = memo.find(e); it != memo.end()) return it->second;
        const Node nd = t[e];
        Id r;
        switch (nd.op) {
            case Op::Add: case Op::Sub: case Op::Mul:
            case Op::Div: case Op::Pow: case Op::Hypot:
            case Op::Atan2: case Op::Max: case Op::Min:
                r = mk(nd.op, replaceU(nd.a, c, memo),
                       replaceU(nd.b, c, memo));
                break;
            case Op::PowI:
                r = mk(Op::PowI, replaceU(nd.a, c, memo), 0, 0, nd.n);
                break;
            case Op::Int: return NIL;
            default:
                r = mk(nd.op, replaceU(nd.a, c, memo));
                break;
        }
        memo[e] = r;
        return r;
    };
    auto zeroExpand = [this](Id e) {
        return structZero(expandPoly(e));
    };
    for (const Cand& c : cands) {
        long double av;
        if (c.kind != Op::Pow && c.kind != Op::PowI &&
            boundVal(c.A, av) && av == 0.0L)
            continue;
        // Derivative-factor matches: (isNum, index, scale,
        // pending conditions). Result = G(u)/scale.
        struct Match {
            bool isNum;
            std::size_t idx;
            Id scale;
            std::vector<std::pair<int, Id>> conds;
            // Part 16: dummy integrand gains a factor
            // X^extraExp (see the PowI matches below).
            int extraExp = 0;
        };
        std::vector<Match> matches;
        auto quadMatch = [&](Id Q, Id T2, Id T1, Id T0, Id& kk) -> bool {
            Id q2, q1, q0;
            if (!quadParam(Q, q2, q1, q0)) return false;
            if (!zeroExpand(sub(mul(q1, T2), mul(q2, T1)))) return false;
            if (!zeroExpand(sub(mul(q0, T2), mul(q2, T0)))) return false;
            kk = dv(q2, T2);
            return true;
        };
        if (c.kind == Op::Pow || c.kind == Op::PowI) {
            for (std::size_t j = 0; j < num.size(); ++j) {
                const Node qn = t[num[j]];
                if (c.kind == Op::Pow) {
                    if (qn.op == Op::Pow && t[qn.a].op == Op::Var &&
                        !t[qn.b].hasX &&
                        zeroExpand(sub(qn.b, sub(c.k, cst(1)))))
                        matches.push_back({true, j, c.k, {}});
                } else if (qn.op == Op::Var ||
                           (qn.op == Op::PowI &&
                            t[qn.a].op == Op::Var)) {
                    // Part 16: u = x^m also absorbs a numerator
                    // x^j with j = m-1 (mod m) -- the surplus
                    // x^(j-m+1) is u^((j-m+1)/m), so the dummy
                    // gains X^((j-m+1)/m) (x^13/(a^4+x^4)^5
                    // with m = 2: dummy X^6/(a^4+X^2)^5) -- and
                    // a denominator x^j with j = 1 (mod m):
                    // dx/x^j = du/(m*u^((j+m-1)/m)), so the
                    // dummy gains X^(-(j+m-1)/m)
                    // (1/(x*(a^4+x^4)^3): dummy
                    // 1/(X*(a^4+X^2)^3), closed by the
                    // P/(x^s*Q^k) family above).
                    const int jj = qn.op == Op::Var ? 1 : qn.n;
                    if (jj >= 1 && jj <= 24 &&
                        jj % c.m == (c.m - 1) % c.m) {
                        Match mt{true, j,
                                 cst(static_cast<long double>(c.m)),
                                 {}};
                        mt.extraExp = (jj - (c.m - 1)) / c.m;
                        if (mt.extraExp <= 8) matches.push_back(mt);
                    }
                }
            }
            if (c.kind == Op::PowI) {
                for (std::size_t j = 0; j < den.size(); ++j) {
                    const Node qn = t[den[j]];
                    if (!(qn.op == Op::Var ||
                          (qn.op == Op::PowI &&
                           t[qn.a].op == Op::Var)))
                        continue;
                    const int jj = qn.op == Op::Var ? 1 : qn.n;
                    if (jj >= 1 && jj <= 24 && jj % c.m == 1 % c.m) {
                        Match mt{false, j,
                                 cst(static_cast<long double>(c.m)),
                                 {}};
                        mt.extraExp = -(jj + c.m - 1) / c.m;
                        if (mt.extraExp >= -8) matches.push_back(mt);
                    }
                }
            }
        } else {
            for (std::size_t j = 0; j < den.size(); ++j) {
                const Id q = den[j];
                const Node qn = t[q];
                if (c.kind == Op::Ln) {
                    Id Ad, Bd;
                    if (linParam(q, Ad, Bd) && !structZero(Ad) &&
                        zeroExpand(sub(mul(Ad, c.B), mul(c.A, Bd))))
                        matches.push_back({false, j, Ad, {}});
                } else if (c.kind == Op::Sqrt) {
                    if (sameExpr(q, c.u) ||
                        (qn.op == Op::Pow && isC(qn.b, 0.5L) &&
                         sameExpr(qn.a, c.L)))
                        matches.push_back(
                            {false, j, dv(c.A, cst(2)), {}});
                } else if (c.kind == Op::Atan || c.kind == Op::Atanh) {
                    const long double s = c.kind == Op::Atan ? 1.0L : -1.0L;
                    Id kk;
                    if (quadMatch(q, mul(cst(s), ipw(c.A, 2)),
                                  mul(mul(cst(2 * s), c.A), c.B),
                                  add(cst(1), mul(cst(s), ipw(c.B, 2))),
                                  kk))
                        matches.push_back(
                            {false, j, mul(kk, c.A), {}});
                } else {  // Asin/Acos/Asinh/Acosh: 1/sqrt(Q)
                    Id Q = 0;
                    if (qn.op == Op::Sqrt) Q = qn.a;
                    else if (qn.op == Op::Pow && isC(qn.b, 0.5L))
                        Q = qn.a;
                    if (!Q) continue;
                    Id T2, T1, T0;
                    if (c.kind == Op::Asin || c.kind == Op::Acos) {
                        T2 = ng(ipw(c.A, 2));
                        T1 = mul(mul(cst(-2), c.A), c.B);
                        T0 = sub(cst(1), ipw(c.B, 2));
                    } else if (c.kind == Op::Asinh) {
                        T2 = ipw(c.A, 2);
                        T1 = mul(mul(cst(2), c.A), c.B);
                        T0 = add(cst(1), ipw(c.B, 2));
                    } else {  // Acosh: L^2-1
                        T2 = ipw(c.A, 2);
                        T1 = mul(mul(cst(2), c.A), c.B);
                        T0 = sub(ipw(c.B, 2), cst(1));
                    }
                    Id kk;
                    if (!quadMatch(Q, T2, T1, T0, kk)) continue;
                    long double kv;
                    if (boundVal(kk, kv) && kv <= 0.0L) continue;
                    Id scale = mul(c.A, mk(Op::Sqrt, kk));
                    if (c.kind == Op::Acos) scale = ng(scale);
                    Match mt{false, j, scale, {}};
                    if (hasUnboundParam(kk)) mt.conds.push_back({2, kk});
                    matches.push_back(mt);
                }
            }
        }
        for (const Match& mt : matches) {
            long double sv;
            if (boundVal(mt.scale, sv) && sv == 0.0L) continue;
            // Every non-derivative factor must mention x only
            // inside u.
            bool clean = true;
            Id dnum = cst(1), dden = cst(1);
            for (std::size_t j = 0; j < num.size() && clean; ++j) {
                if (mt.isNum && j == mt.idx) continue;
                if (containsOutside(num[j], c, containsOutside, 0))
                    clean = false;
                else {
                    std::unordered_map<Id, Id> memo;
                    dnum = mul(dnum, replaceU(num[j], c, memo));
                }
            }
            for (std::size_t j = 0; j < den.size() && clean; ++j) {
                if (!mt.isNum && j == mt.idx) continue;
                if (containsOutside(den[j], c, containsOutside, 0))
                    clean = false;
                else {
                    std::unordered_map<Id, Id> memo;
                    dden = mul(dden, replaceU(den[j], c, memo));
                }
            }
            if (!clean) continue;
            if (mt.extraExp > 0)
                dnum = mul(dnum, ipw(X, mt.extraExp));
            else if (mt.extraExp < 0)
                dden = mul(dden, ipw(X, -mt.extraExp));
            const Id dummy = dv(dnum, dden);
            const std::size_t condMark = conds.size();
            const Id G = antiderParam(dummy, depth + 1);
            if (G == NIL || hasBad443(G)) {
                conds.resize(condMark);
                continue;
            }
            bool ok = true;
            for (std::size_t kk = condMark; kk < conds.size(); ++kk) {
                std::unordered_map<Id, Id> memo;
                conds[kk].e = substX(conds[kk].e, c.u, memo);
                if (conds[kk].lo) {
                    std::unordered_map<Id, Id> m2;
                    conds[kk].lo = substX(conds[kk].lo, c.u, m2);
                }
                if (conds[kk].hi) {
                    std::unordered_map<Id, Id> m3;
                    conds[kk].hi = substX(conds[kk].hi, c.u, m3);
                }
                if (conds[kk].e == NIL) ok = false;
            }
            std::unordered_map<Id, Id> memo;
            const Id subst = ok ? substX(G, c.u, memo) : NIL;
            if (subst == NIL) {
                conds.resize(condMark);
                continue;
            }
            for (const auto& pc : mt.conds) addCond(pc.first, pc.second);
            if (c.kind != Op::Pow && c.kind != Op::PowI &&
                hasUnboundParam(c.A))
                addCond(0, c.A);  // A != 0
            if (c.kind == Op::Pow && hasUnboundParam(c.k))
                addCond(0, c.k);  // k != 0
            return dv(subst, mt.scale);
        }
    }
    return NIL;
}
inline Id Engine::antiderParamInvAffineSqrtQuad(Id f) {
    std::vector<Id> num, den;
    splitFactors443(f, 1, num, den);
    Id coeff = cst(1);
    for (Id q : num) {
        if (t[q].hasX) return NIL;
        coeff = mul(coeff, q);
    }
    if (den.size() != 2) return NIL;
    Id D = 0, Q = 0, Ad = 0, Bd = 0;
    bool haveD = false, haveQ = false;  // Id 0 is x itself
    for (int s = 0; s < 2; ++s) {
        const Id q = den[static_cast<std::size_t>(s)];
        const Node qn = t[q];
        Id A1, B1;
        if ((qn.op == Op::Sqrt ||
             (qn.op == Op::Pow && isC(qn.b, 0.5L))) && !haveQ) {
            Q = qn.a; haveQ = true;
        } else if (linParam(q, A1, B1) && !structZero(A1) && !haveD) {
            D = q; Ad = A1; Bd = B1; haveD = true;
        } else {
            return NIL;
        }
    }
    if (!haveD || !haveQ) return NIL;
    Id q2, q1, q0;
    if (!quadParam(Q, q2, q1, q0)) return NIL;
    const Id alpha = dv(q2, ipw(Ad, 2));
    const Id beta = sub(q0, mul(alpha, ipw(Bd, 2)));
    if (!structZero(expandPoly(
            sub(q1, mul(mul(cst(2), alpha), mul(Ad, Bd))))))
        return NIL;
    long double v;
    if (boundVal(alpha, v) && v == 0.0L) return NIL;
    const Id w = mk(Op::Sqrt, Q);
    const Id pre = dv(coeff, Ad);
    if (structZero(expandPoly(beta))) {
        if (boundVal(alpha, v) && v < 0.0L) return NIL;
        if (hasUnboundParam(alpha)) addCond(2, alpha);  // alpha > 0
        return ng(dv(pre, mul(mk(Op::Sqrt, alpha),
                              mk(Op::Abs, D))));
    }
    const int sgn = signOf(expandPoly(beta));
    long double bv;
    const bool betaBound = boundVal(beta, bv);
    if (betaBound ? bv > 0.0L : sgn != -1) {
        if (hasUnboundParam(beta)) addCond(2, beta);  // beta > 0
        const Id sb = mk(Op::Sqrt, beta);
        return ng(dv(mul(pre, mk(Op::Ln, dv(add(sb, w),
                                            mk(Op::Abs, D)))),
                     sb));
    }
    const Id gamma = ng(beta);
    if (hasUnboundParam(beta)) addCond(2, gamma);  // -beta > 0
    const Id sg = mk(Op::Sqrt, gamma);
    return ng(dv(mul(pre, mk(Op::Atan, dv(sg, w))), sg));
}
inline Id Engine::antiderParamLnOverAffinePow(Id f, int depth) {
    (void)depth;
    std::vector<Id> num, den;
    splitFactors443(f, 1, num, den);
    Id coeff = cst(1), lnNode = 0, L = 0, A = 0, B = 0;
    for (Id q : num) {
        if (!t[q].hasX) { coeff = mul(coeff, q); continue; }
        const Node qn = t[q];
        if (qn.op != Op::Ln || lnNode) return NIL;
        Id arg = qn.a;
        if (t[arg].op == Op::Abs) arg = t[arg].a;
        if (!linParam(arg, A, B) || structZero(A)) return NIL;
        lnNode = q;
        L = arg;
    }
    if (!lnNode) return NIL;
    Id M = 0, Bm = 0, Cm = 0;
    int k = 0;
    if (den.size() == 1 && t[den[0]].op == Op::PowI &&
        t[den[0]].n >= 1 && t[den[0]].n <= 8) {
        M = t[den[0]].a;
        k = t[den[0]].n;
    } else if (den.size() == 1) {
        M = den[0];
        k = 1;
    } else if (den.size() >= 2 && den.size() <= 8) {
        M = den[0];
        k = static_cast<int>(den.size());
        for (Id q : den)
            if (!sameExpr(q, M)) return NIL;
    } else {
        return NIL;
    }
    if (!linParam(M, Bm, Cm) || structZero(Bm)) return NIL;
    long double v;
    if (boundVal(A, v) && v == 0.0L) return NIL;
    if (boundVal(Bm, v) && v == 0.0L) return NIL;
    if (k == 1) {
        // Dilogarithmic case (see the family comment above).
        const Id betaNum = sub(mul(B, Bm), mul(A, Cm));
        if (structZero(expandPoly(betaNum))) {
            // L proportional to M: int ln(L)/M = ln(L)^2/(2*C).
            if (hasUnboundParam(Bm)) addCond(0, Bm);
            return dv(mul(coeff, mul(lnNode, lnNode)),
                      mul(cst(2), Bm));
        }
        if (boundVal(betaNum, v) && v == 0.0L) return NIL;
        const Id u = ng(dv(mul(A, M), betaNum));
        const Id inner = sub(mul(lnAbs(dv(betaNum, Bm)), lnAbs(M)),
                             mk(Op::Dilog, u));
        if (hasUnboundParam(A)) addCond(0, A);
        if (hasUnboundParam(Bm)) addCond(0, Bm);
        if (hasUnboundParam(betaNum)) addCond(0, betaNum);
        return dv(mul(coeff, inner), Bm);
    }
    const Id km1 = cst(static_cast<long double>(k - 1));
    const Id vv = ng(dv(cst(1), mul(mul(km1, Bm), ipw(M, k - 1))));
    Id result = mul(mul(coeff, lnNode), vv);
    const bool proportional =
        structZero(expandPoly(sub(mul(Bm, B), mul(A, Cm))));
    Id rem = NIL;
    const std::size_t condMark = conds.size();
    if (proportional) {
        // 1/(L*M^(k-1)) = 1/(r^(k-1)*L^k), r = Bm/A.
        const Id r = dv(Bm, A);
        rem = ng(dv(coeff,
                    mul(mul(mul(km1, Bm), ipw(r, k - 1)),
                        mul(km1, ipw(L, k - 1)))));
    } else if (k == 2) {
        rem = antiderParamQuad(dv(mul(coeff, A), Bm), mul(L, M));
    }
    if (rem == NIL) {
        conds.resize(condMark);
        return NIL;
    }
    if (hasUnboundParam(A)) addCond(0, A);    // A != 0
    if (hasUnboundParam(Bm)) addCond(0, Bm);  // B != 0
    return add(result, rem);
}
// Heavy pass, item 1 part 17: two remaining elementary shapes
// of the symbolic Timofeev gap -- the odd substitution
// u = sqrt(A*x^2+C) (253 x/(1+x^2+a*sqrt(1+x^2))) and inverse
// trig/hyperbolic of sqrt((L-a)/(L+a)) by parts (695 asin,
// 696 atan). Both dispatch last, after every earlier family.
//
// Odd substitution: the integrand, read as a product/quotient
// of factors, must carry exactly one odd power x^j (j odd,
// 1 <= j <= 9) in the numerator or the denominator, and every
// other factor must mention x only evenly -- inside sqrt(Q),
// Q = A*x^2+C itself, or an even power x^(2m) -- so replacing
// sqrt(Q) -> X, Q -> X^2 and x^(2m) -> ((X^2-C)/A)^m gives a
// dummy integrand for antiderParam(). The odd factor is the
// differential: x^(2m+1) dx = ((X^2-C)/A)^m * (X/A) dX and
// dx/x^(2m+1) = X*A^m/(X^2-C)^(m+1) dX, since x dx = X dX/A.
// A common dummy factor X cancels between numerator and
// denominator (x/(sqrt(Q)*(a+sqrt(Q))) -> 1/(A*(a+X))).
// Conditions registered for the dummy are rewritten through
// X -> sqrt(Q), as in parts 13/14; A != 0 is registered when
// unbound, A bound to 0 refuses. Domain/branch: that of the
// integrand (Q >= 0 where sqrt(Q) appears); u = sqrt(Q) >= 0
// is continuous where the integrand is real, and
// d/dx G(sqrt(Q)) = x*G'(sqrt(Q))*A/sqrt(Q) reproduces the
// integrand for either sign of x, so no branch correction.
// A dummy result containing Floor/Int refuses.
inline Id Engine::antiderParamOddSqrtQuad(Id f, int depth) {
    std::vector<Id> num, den;
    splitFactors443(f, 1, num, den);
    if (num.empty() || num.size() + den.size() > 12) return NIL;
    struct Cand {
        Id Q, A, C, sqrtNode;
    };
    std::vector<Cand> cands;
    std::vector<Id> st;
    for (Id q : num) st.push_back(q);
    for (Id q : den) st.push_back(q);
    std::unordered_map<Id, char> seen;
    while (!st.empty()) {
        const Id i = st.back();
        st.pop_back();
        if (!seen.emplace(i, 1).second) continue;
        const Node nd = t[i];
        if (!nd.hasX) continue;
        if (nd.op == Op::Sqrt ||
            (nd.op == Op::Pow && isC(nd.b, 0.5L))) {
            Id A, B, C;
            if (quadParam(nd.a, A, B, C) && !structZero(A) &&
                structZero(expandPoly(B))) {
                bool dup = false;
                for (const Cand& c : cands)
                    if (sameExpr(c.Q, nd.a)) dup = true;
                if (!dup)
                    cands.push_back(
                        {nd.a, A, C, mk(Op::Sqrt, nd.a)});
            }
        }
        if (nd.op == Op::Const || nd.op == Op::Var ||
            nd.op == Op::Param)
            continue;
        st.push_back(nd.a);
        if (nd.op == Op::Add || nd.op == Op::Sub ||
            nd.op == Op::Mul || nd.op == Op::Div ||
            nd.op == Op::Pow || nd.op == Op::Hypot ||
            nd.op == Op::Atan2 || nd.op == Op::Max ||
            nd.op == Op::Min)
            st.push_back(nd.b);
    }
    for (const Cand& c : cands) {
        long double av;
        if (boundVal(c.A, av) && av == 0.0L) continue;
        // Even replacement: x only inside sqrt(Q), Q, or an
        // even power of x. NIL when x appears any other way.
        std::function<Id(Id, std::unordered_map<Id, Id>&)>
            replace = [&](Id e,
                          std::unordered_map<Id, Id>& memo) -> Id {
            if (sameExpr(e, c.Q)) return ipw(X, 2);
            const Node nd = t[e];
            if (!nd.hasX) return e;
            if (auto it = memo.find(e); it != memo.end())
                return it->second;
            Id r = NIL;
            if (nd.op == Op::Sqrt && sameExpr(nd.a, c.Q)) {
                r = X;
            } else if (nd.op == Op::PowI && sameExpr(nd.a, c.Q) &&
                       nd.n >= -8 && nd.n <= 8) {
                r = ipw(X, 2 * nd.n);
            } else if (nd.op == Op::Pow && sameExpr(nd.a, c.Q) &&
                       t[nd.b].op == Op::Const) {
                const long double v2 = 2.0L * t[nd.b].v;
                if (v2 == std::floor(v2) && std::fabs(v2) <= 16.0L)
                    r = ipw(X, static_cast<int>(v2));
            } else if (nd.op == Op::PowI &&
                       t[nd.a].op == Op::Var) {
                if (nd.n % 2 == 0 && nd.n >= -16 && nd.n <= 16)
                    r = ipw(dv(sub(ipw(X, 2), c.C), c.A),
                            nd.n / 2);
            } else if (nd.op == Op::Add || nd.op == Op::Sub ||
                       nd.op == Op::Mul || nd.op == Op::Div ||
                       nd.op == Op::Pow || nd.op == Op::Hypot ||
                       nd.op == Op::Atan2 || nd.op == Op::Max ||
                       nd.op == Op::Min) {
                const Id ra = replace(nd.a, memo);
                const Id rb =
                    ra == NIL ? NIL : replace(nd.b, memo);
                if (ra != NIL && rb != NIL)
                    r = mk(nd.op, ra, rb);
            } else if (nd.op == Op::PowI) {
                const Id ra = replace(nd.a, memo);
                if (ra != NIL)
                    r = mk(Op::PowI, ra, 0, 0, nd.n);
            } else if (nd.op != Op::Var && nd.op != Op::Int) {
                const Id ra = replace(nd.a, memo);
                if (ra != NIL) r = mk(nd.op, ra);
            }
            memo[e] = r;
            return r;
        };
        // Derivative-factor matches: one odd x^j, numerator
        // or denominator.
        struct Match {
            bool isNum;
            std::size_t idx;
            int j;
        };
        std::vector<Match> matches;
        for (int side = 0; side < 2; ++side) {
            const std::vector<Id>& fs = side == 0 ? num : den;
            for (std::size_t j = 0; j < fs.size(); ++j) {
                const Node qn = t[fs[j]];
                int e = 0;
                if (qn.op == Op::Var) e = 1;
                else if (qn.op == Op::PowI &&
                         t[qn.a].op == Op::Var)
                    e = qn.n;
                if (e >= 1 && e <= 9 && e % 2 == 1)
                    matches.push_back({side == 0, j, e});
            }
        }
        for (const Match& mt : matches) {
            std::vector<Id> dnumF, ddenF;
            bool clean = true;
            for (int side = 0; side < 2 && clean; ++side) {
                const std::vector<Id>& fs =
                    side == 0 ? num : den;
                for (std::size_t j = 0; j < fs.size(); ++j) {
                    if (mt.isNum == (side == 0) && j == mt.idx)
                        continue;
                    std::unordered_map<Id, Id> memo;
                    const Id r = replace(fs[j], memo);
                    if (r == NIL) {
                        clean = false;
                        break;
                    }
                    (side == 0 ? dnumF : ddenF).push_back(r);
                }
            }
            if (!clean) continue;
            const int m = (mt.j - 1) / 2;
            if (mt.isNum) {
                // x^(2m+1) dx = ((X^2-C)/A)^m * (X/A) dX.
                if (m > 0)
                    dnumF.push_back(
                        ipw(dv(sub(ipw(X, 2), c.C), c.A), m));
                dnumF.push_back(X);
                ddenF.push_back(c.A);
            } else {
                // dx/x^(2m+1) = X*A^m/(X^2-C)^(m+1) dX.
                dnumF.push_back(X);
                if (m > 0) dnumF.push_back(ipw(c.A, m));
                ddenF.push_back(
                    ipw(sub(ipw(X, 2), c.C), m + 1));
            }
            // Cancel a common dummy factor X.
            for (std::size_t i = 0; i < dnumF.size(); ++i) {
                if (!sameExpr(dnumF[i], X)) continue;
                bool cancelled = false;
                for (std::size_t j = 0; j < ddenF.size(); ++j) {
                    if (!sameExpr(ddenF[j], X)) continue;
                    dnumF.erase(dnumF.begin() +
                                static_cast<long>(i));
                    ddenF.erase(ddenF.begin() +
                                static_cast<long>(j));
                    cancelled = true;
                    break;
                }
                if (cancelled) break;
            }
            Id dnum = cst(1), dden = cst(1);
            for (Id q : dnumF) dnum = mul(dnum, q);
            for (Id q : ddenF) dden = mul(dden, q);
            const Id dummy = dv(dnum, dden);
            const std::size_t condMark = conds.size();
            const Id G = antiderParam(dummy, depth + 1);
            if (G == NIL || hasBad443(G)) {
                conds.resize(condMark);
                continue;
            }
            bool ok = true;
            for (std::size_t kk = condMark; kk < conds.size();
                 ++kk) {
                std::unordered_map<Id, Id> memo;
                conds[kk].e = substX(conds[kk].e, c.sqrtNode,
                                     memo);
                if (conds[kk].lo) {
                    std::unordered_map<Id, Id> m2;
                    conds[kk].lo =
                        substX(conds[kk].lo, c.sqrtNode, m2);
                }
                if (conds[kk].hi) {
                    std::unordered_map<Id, Id> m3;
                    conds[kk].hi =
                        substX(conds[kk].hi, c.sqrtNode, m3);
                }
                if (conds[kk].e == NIL) ok = false;
            }
            std::unordered_map<Id, Id> memo;
            const Id subst =
                ok ? substX(G, c.sqrtNode, memo) : NIL;
            if (subst == NIL) {
                conds.resize(condMark);
                continue;
            }
            if (hasUnboundParam(c.A)) addCond(0, c.A);  // A != 0
            return subst;
        }
    }
    return NIL;
}
