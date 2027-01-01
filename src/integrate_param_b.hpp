// integrate_param_b.hpp -- inline definitions of struct Engine
// members declared in symbolic.hpp (split phase 2, round 523).
// Integration with symbolic coefficients (second half), ending
// in antiderParam/antiderParamImpl. Included by symbolic.hpp
// after the class definition; not a standalone header.
// coeff * asin/acos/atan/atanh(sqrt((L-a)/(L+a))), L = A*x+mid
// affine, a x-free -- read off a ratio of two affine forms
// with the same slope (numerator L-a, denominator L+a), also
// spelled sqrt(N)/sqrt(D). By parts, with t = sqrt((L-a)/(L+a))
// and s = sqrt(L^2-a^2):
//   atan:  L*atan(t) - (a/2)*ln(|L|+s)
//     (d/dL ln(|L|+s) = sign(L)/s, which is exactly the branch
//     L*t'/(a) needs on both |L| > |a| sides, either sign of
//     a; a = 0 is the constant pi/4 and the formula still
//     holds, so atan registers no condition on a)
//   asin:  L*asin(t) - sqrt(2a)*sqrt(L-a)
//          + a*atan(sqrt((L-a)/(2a)))        (a > 0, L >= a)
//   acos:  (pi/2)*L - asin form               (a > 0, L >= a)
//   atanh: L*atanh(t) - s/2                   (a > 0, L > a)
// all divided by A and times coeff. asin/acos/atanh with a
// bound <= 0 refuse (the real domain then sits on the other
// side, where these branches are wrong); unbound a registers
// a > 0. A bound to 0 refuses; unbound it registers A != 0.
inline Id Engine::antiderParamInvTrigSqrtRatio(Id f) {
    Id coeff = cst(1), node = f;
    auto extract = [&](Id e, Id& cf, Id& nd) -> bool {
        cf = cst(1);
        nd = e;
        if (t[e].op != Op::Mul) return t[e].hasX;
        std::vector<Id> fs;
        flatten(e, fs);
        bool have = false;
        for (Id q : fs) {
            if (!t[q].hasX) {
                cf = mul(cf, q);
            } else if (!have) {
                nd = q;
                have = true;
            } else {
                return false;
            }
        }
        return have;
    };
    if (t[f].op == Op::Div) {
        if (t[t[f].b].hasX) return NIL;
        Id cf;
        if (!extract(t[f].a, cf, node)) return NIL;
        coeff = dv(cf, t[f].b);
    } else if (!extract(f, coeff, node)) {
        return NIL;
    }
    const Node nd = t[node];
    if (nd.op != Op::Asin && nd.op != Op::Acos &&
        nd.op != Op::Atan && nd.op != Op::Atanh)
        return NIL;
    Id N = 0, D = 0;
    const Node an = t[nd.a];
    if (an.op == Op::Sqrt ||
        (an.op == Op::Pow && isC(an.b, 0.5L))) {
        if (t[an.a].op != Op::Div) return NIL;
        N = t[an.a].a;
        D = t[an.a].b;
    } else if (an.op == Op::Div && t[an.a].op == Op::Sqrt &&
               t[an.b].op == Op::Sqrt) {
        N = t[an.a].a;
        D = t[an.b].a;
    } else {
        return NIL;
    }
    Id A1, B1, A2, B2;
    if (!linParam(N, A1, B1) || !linParam(D, A2, B2))
        return NIL;
    if (structZero(A1) ||
        !structZero(expandPoly(sub(A1, A2))))
        return NIL;
    long double v;
    if (boundVal(A1, v) && v == 0.0L) return NIL;
    Id a, mid;
    if (structZero(expandPoly(add(B1, B2)))) {
        mid = cst(0);
        a = B2;  // B2 = -B1, so a = (B2-B1)/2 = B2
    } else {
        mid = dv(add(B1, B2), cst(2));
        a = dv(sub(B2, B1), cst(2));
    }
    const bool aZero = structZero(expandPoly(a));
    if (nd.op == Op::Atanh && aZero) return NIL;
    if (nd.op != Op::Atan && boundVal(a, v) && v <= 0.0L)
        return NIL;
    const Id L = add(mul(A1, X), mid);
    const Id s = mk(Op::Sqrt, sub(ipw(L, 2), ipw(a, 2)));
    Id F;
    if (nd.op == Op::Atan) {
        F = sub(mul(L, node),
                dv(mul(a, mk(Op::Ln, add(mk(Op::Abs, L), s))),
                   cst(2)));
    } else if (nd.op == Op::Atanh) {
        F = sub(mul(L, node), dv(s, cst(2)));
    } else {
        const Id asinF = add(
            sub(mul(L, mk(Op::Asin, nd.a)),
                mul(mk(Op::Sqrt, mul(cst(2), a)),
                    mk(Op::Sqrt, sub(L, a)))),
            mul(a, mk(Op::Atan,
                      mk(Op::Sqrt,
                         dv(sub(L, a), mul(cst(2), a))))));
        if (nd.op == Op::Asin) {
            F = asinF;
        } else {
            const long double pi = std::acos(-1.0L);
            F = sub(mul(dv(cst(pi), cst(2)), L), asinF);
        }
    }
    if (nd.op != Op::Atan && hasUnboundParam(a))
        addCond(2, a);  // a > 0
    if (hasUnboundParam(A1)) addCond(0, A1);  // A != 0
    return dv(mul(coeff, F), A1);
}
// Heavy pass, item 1 part 31: parametric even quartic
// P(x)/(C4*x^4 + C2*x^2 + C0), deg P <= 7, every coefficient
// x-free. This is the dummy the sqrt-ratio substitution
// (part 19) produces for 1/((x+c)*sqrt((x-a)/(b-x))) --
// 2*(b-a)/((1+t^2)*((a+c)+(b+c)*t^2)) expanded -- and it
// also closes the direct forms 1/((a+x^2)*(b+x^2)) and
// x^2/((a+x^2)*(b+x^2)). Division by the quartic leaves a
// remainder of degree <= 3, split as E(u) + x*O(u), u = x^2,
// E = alpha*u+beta, O = gamma*u+delta:
//   even: E(u)/den = p/(u-r1) + q/(u-r2), where r1, r2 are
//     the roots of C4*u^2+C2*u+C0, s = sqrt(disc),
//     disc = C2^2-4*C4*C0, r1-r2 = s/C4, so
//     p = E(r1)/s and q = -E(r2)/s; each int dx/(x^2-r)
//     takes the atan branch (D = -4*r > 0) or the log
//     branch (-D > 0) exactly as in part 2 -- bound r picks
//     by value, provable sign picks without a condition
//     beyond D > 0 / -D > 0, unknown sign registers D > 0.
//   odd: int x*O(u)/den dx = (1/2) int O(u)/den du
//     = gamma/(4*C4) * ln|den|
//       + (delta - gamma*C2/(2*C4))/(2*s)
//         * ln|(2*C4*u+C2-s)/(2*C4*u+C2+s)|
//     (the u-quadratic has discriminant -disc < 0 here).
// disc bound <= 0 refuses (complex u-roots: the numeric
// rules own those bound cases, e.g. x^4+x^2+1); disc
// identically 0 refuses (repeated u-root, a squared
// quadratic). Unbound disc registers disc > 0 and unbound
// C4 registers C4 != 0, so a later binding outside the
// registered domain is a clear condition violation, never
// a silent NaN. Domain: den != 0 on the interval, as in
// the integrand.
inline Id Engine::antiderParamEvenQuartic(Id f) {
    Id num = NIL, den = NIL;
    const Node nd = t[f];
    if (nd.op == Op::Div) {
        num = nd.a;
        den = nd.b;
    } else if ((nd.op == Op::PowI && nd.n == -1) ||
               (nd.op == Op::Pow && isC(nd.b, -1))) {
        num = cst(1);
        den = nd.a;
    } else if (nd.op == Op::Mul) {
        std::vector<Id> fs;
        flatten(f, fs);
        Id nacc = 0, dacc = 0;
        bool hn = false, hd = false;
        for (Id q : fs) {
            const Node qn = t[q];
            if ((qn.op == Op::PowI && qn.n == -1) ||
                (qn.op == Op::Pow && isC(qn.b, -1))) {
                dacc = hd ? mul(dacc, qn.a) : qn.a;
                hd = true;
            } else {
                nacc = hn ? mul(nacc, q) : q;
                hn = true;
            }
        }
        if (!hd) return NIL;
        num = hn ? nacc : cst(1);
        den = dacc;
    } else {
        return NIL;
    }
    std::vector<Id> dc, nc;
    int ddeg = -1, ndeg = -1;
    if (!polyParamCoeffs(den, 4, dc, ddeg) || ddeg != 4)
        return NIL;
    if (!structZero(expandPoly(dc[3])) ||
        !structZero(expandPoly(dc[1])))
        return NIL;
    if (!polyParamCoeffs(num, 7, nc, ndeg)) return NIL;
    const Id C4 = dc[4], C2 = dc[2], C0 = dc[0];
    long double v;
    if (structZero(expandPoly(C4))) return NIL;
    if (boundVal(C4, v) && v == 0.0L) return NIL;
    const Id disc = expandPoly(
        sub(ipw(C2, 2), mul(cst(4), mul(C4, C0))));
    if (structZero(disc)) return NIL;
    if (boundVal(disc, v) && v <= 0.0L) return NIL;
    // Polynomial division by the quartic (deg P <= 7).
    std::vector<Id> r(8, cst(0)), quot(4, cst(0));
    for (int k = 0; k <= ndeg; ++k)
        r[static_cast<std::size_t>(k)] =
            nc[static_cast<std::size_t>(k)];
    for (int k = ndeg; k >= 4; --k) {
        const Id q = dv(r[static_cast<std::size_t>(k)], C4);
        quot[static_cast<std::size_t>(k) - 4] = q;
        r[static_cast<std::size_t>(k) - 2] = sub(
            r[static_cast<std::size_t>(k) - 2], mul(q, C2));
        r[static_cast<std::size_t>(k) - 4] = sub(
            r[static_cast<std::size_t>(k) - 4], mul(q, C0));
    }
    const Id alpha = r[2], beta = r[0];
    const Id gamma = r[3], delta = r[1];
    const bool haveEven =
        !structZero(expandPoly(alpha)) ||
        !structZero(expandPoly(beta));
    const Id oddCoreCoeff = structZero(expandPoly(gamma))
                                ? delta
                                : sub(delta,
                                      dv(mul(gamma, C2),
                                         mul(cst(2), C4)));
    const bool haveOddLog = !structZero(expandPoly(gamma));
    const bool haveOddCore =
        !structZero(expandPoly(oddCoreCoeff));
    const Id s = mk(Op::Sqrt, disc);
    Id result = 0;
    bool have = false;
    auto addTerm = [&](Id term) {
        result = have ? add(result, term) : term;
        have = true;
    };
    for (int k = 0; k < 4; ++k) {
        const Id q = quot[static_cast<std::size_t>(k)];
        if (structZero(expandPoly(q))) continue;
        addTerm(dv(mul(q, ipw(X, k + 1)),
                   cst(static_cast<long double>(k) + 1.0L)));
    }
    if (hasUnboundParam(C4)) addCond(0, C4);  // C4 != 0
    // Heavy pass, item 1 part 32: proven disc < 0 (declared
    // assumption or structure, signOf == -1) with the disc
    // still mentioning an unbound parameter. The u-roots are
    // complex, but the quartic factors over the reals as
    //   C4*(x^2+p*x+q)*(x^2-p*x+q),
    //   q = sqrt(C0/C4) > 0, p = sqrt(2*q-C2/C4) > 0,
    // because disc < 0 gives C4*C0 > 0 and |C2/C4| < 2*q.
    // Remainder gamma*x^3+alpha*x^2+delta*x+beta over den,
    // scaled by 1/C4 to (g,al,de,be), splits as
    // (A*x+B)/(x^2+p*x+q) + (C*x+D)/(x^2-p*x+q) with
    // A+C=g, C-A=(al-be/q)/p, B+D=be/q, D-B=(de-q*g)/p.
    // Each quadratic has discriminant p^2-4*q < 0, so it is
    // positive everywhere: (coef/2)*ln|quad| plus an atan
    // term with h = sqrt(q-p^2/4) = sqrt((2*q+C2/C4)/4) > 0.
    // Fully bound disc < 0 keeps refusing here (the numeric
    // rules own those cases, unchanged). Before this part a
    // declared disc < 0 still got the disc > 0 form with a
    // contradictory registered condition.
    if (signOf(disc) == -1 && hasUnboundParam(disc)) {
        const Id q = mk(Op::Sqrt, dv(C0, C4));
        const Id p = mk(Op::Sqrt,
                        sub(mul(cst(2), q), dv(C2, C4)));
        const Id h = mk(Op::Sqrt,
                        dv(add(mul(cst(2), q), dv(C2, C4)),
                           cst(4)));
        const Id g = dv(gamma, C4), al = dv(alpha, C4);
        const Id de = dv(delta, C4), be = dv(beta, C4);
        const Id beq = dv(be, q);
        const Id e1 = dv(sub(al, beq), p);          // C-A
        const Id e2 = dv(sub(de, mul(q, g)), p);    // D-B
        const Id coefA[2] = {dv(sub(g, e1), cst(2)),
                             dv(add(g, e1), cst(2))};
        const Id coefB[2] = {dv(sub(beq, e2), cst(2)),
                             dv(add(beq, e2), cst(2))};
        for (int i = 0; i < 2; ++i) {
            const Id sp = i == 0 ? p : ng(p);  // s*p, s = +1/-1
            const Id quad = add(add(ipw(X, 2), mul(sp, X)), q);
            if (!structZero(expandPoly(coefA[i])))
                addTerm(dv(mul(coefA[i],
                               mk(Op::Ln, mk(Op::Abs, quad))),
                           cst(2)));
            const Id rem = sub(coefB[i],
                               dv(mul(coefA[i], sp), cst(2)));
            if (!structZero(expandPoly(rem)))
                addTerm(dv(mul(rem,
                               mk(Op::Atan,
                                  dv(add(X, dv(sp, cst(2))),
                                     h))),
                           h));
        }
        return have ? result : cst(0);
    }
    if ((haveEven || haveOddCore) && hasUnboundParam(disc))
        addCond(2, disc);  // disc > 0
    if (haveEven) {
        const Id twoC4 = mul(cst(2), C4);
        const Id roots[2] = {dv(sub(s, C2), twoC4),
                             dv(ng(add(C2, s)), twoC4)};
        for (int i = 0; i < 2; ++i) {
            const Id ri = roots[i];
            Id p = dv(add(mul(alpha, ri), beta), s);
            if (i == 1) p = ng(p);
            if (structZero(expandPoly(p))) continue;
            long double rv;
            Id core;
            if (boundVal(ri, rv) && rv == 0.0L) {
                core = dv(cst(-1), X);
            } else if (signOf(ri) == 1 ||
                       (boundVal(ri, rv) && rv > 0.0L)) {
                const Id nD = expandPoly(mul(cst(4), ri));
                const Id sn = mk(Op::Sqrt, nD);
                const Id u = mul(cst(2), X);
                core = dv(mk(Op::Ln,
                             mk(Op::Abs,
                                dv(sub(u, sn), add(u, sn)))),
                          sn);
                if (hasUnboundParam(nD)) addCond(2, nD);
            } else {
                const Id D = expandPoly(mul(cst(-4), ri));
                const Id sd = mk(Op::Sqrt, D);
                core = dv(mul(cst(2),
                              mk(Op::Atan,
                                 dv(mul(cst(2), X), sd))),
                          sd);
                if (hasUnboundParam(D)) addCond(2, D);
            }
            addTerm(mul(p, core));
        }
    }
    if (haveOddLog)
        addTerm(dv(mul(gamma,
                       mk(Op::Ln, mk(Op::Abs, den))),
                   mul(cst(4), C4)));
    if (haveOddCore) {
        const Id w = add(mul(mul(cst(2), C4), ipw(X, 2)), C2);
        addTerm(dv(mul(oddCoreCoeff,
                       mk(Op::Ln,
                          mk(Op::Abs,
                             dv(sub(w, s), add(w, s))))),
                   mul(cst(2), s)));
    }
    return have ? result : cst(0);
}
// Heavy pass, item 1 part 18: homogeneous rational scaling.
// If f is rational in x and the parameters (Add/Sub/Mul/Div/
// Neg/PowI, or Pow with a constant integer exponent) and is
// homogeneous of integer degree d when x and one parameter p
// both carry weight 1 and every other parameter weight 0,
// then f(x, p, ...) = p^d * g(x/p) with g(X) = f(X, 1, ...)
// (p replaced by 1), so int f dx = p^(d+1) * G(x/p) where
// G = int g dX comes from antiderParam() on the dummy. This
// closes the remaining rational gap cases whose dummy is a
// plain numeric rational integral -- 97 (5x^2-7ax+11a^2)/
// (x^3-6ax^2+11a^2x-6a^3), degree -1, and 174
// 1/(x^2(a^4+x^4)^3), degree -14 -- and kin such as
// 1/(a^3+x^3), x^3/(a^4+x^4) and (b*x+c*a)/(x^2+a^2) (other
// parameters ride along in the dummy at weight 0). Rational
// only, so the identity holds for either sign of p; p bound
// to 0 refuses (the next parameter is tried), unbound p
// registers p != 0. Dummy conditions are rewritten through
// X -> x/p, as in parts 13/14/17; a dummy result containing
// Floor/Int refuses. Degree cap |d| <= 32, PowI exponent
// cap 16, at most 8 parameters / 1024 distinct nodes.
// Domain: that of the integrand (denominators != 0).
inline Id Engine::antiderParamHomogeneous(Id f, int depth) {
    if (!t[f].hasX || !hasParam(f) || hasFreeYZ(f)) return NIL;
    std::vector<Id> params;
    {
        std::vector<Id> st{f};
        std::unordered_map<Id, char> seen;
        while (!st.empty()) {
            const Id i = st.back();
            st.pop_back();
            if (!seen.emplace(i, 1).second) continue;
            if (seen.size() > 1024) return NIL;
            const Node nd = t[i];
            if (nd.op == Op::Param) {
                if (std::find(params.begin(), params.end(), i) ==
                    params.end())
                    params.push_back(i);
                continue;
            }
            if (nd.op == Op::Const || nd.op == Op::Var ||
                nd.op == Op::VarY || nd.op == Op::VarYp ||
                nd.op == Op::VarZ || nd.op == Op::VarU)
                continue;
            st.push_back(nd.a);
            if (nd.op == Op::Add || nd.op == Op::Sub ||
                nd.op == Op::Mul || nd.op == Op::Div ||
                nd.op == Op::Pow || nd.op == Op::Hypot ||
                nd.op == Op::Atan2 || nd.op == Op::Max ||
                nd.op == Op::Min || nd.op == Op::Int)
                st.push_back(nd.b);
            if (nd.op == Op::Int) st.push_back(nd.c);
        }
    }
    if (params.empty() || params.size() > 8) return NIL;
    struct Info {
        bool ok;
        int deg;
        Id dummy;
        bool usesP;
    };
    for (const Id p : params) {
        long double pv;
        if (boundVal(p, pv) && pv == 0.0L) continue;
        std::unordered_map<Id, Info> memo;
        std::function<Info(Id, int)> solve =
            [&](Id e, int dep) -> Info {
            if (dep > 64) return {false, 0, NIL, false};
            if (auto it = memo.find(e); it != memo.end())
                return it->second;
            const Node nd = t[e];
            Info r{false, 0, NIL, false};
            switch (nd.op) {
                case Op::Const: r = {true, 0, e, false}; break;
                case Op::Var: r = {true, 1, e, false}; break;
                case Op::Param:
                    r = e == p ? Info{true, 1, cst(1), true}
                               : Info{true, 0, e, false};
                    break;
                case Op::Neg: {
                    const Info a = solve(nd.a, dep + 1);
                    if (a.ok) r = {true, a.deg, ng(a.dummy), a.usesP};
                    break;
                }
                case Op::Add: case Op::Sub: {
                    const Info a = solve(nd.a, dep + 1);
                    const Info b = solve(nd.b, dep + 1);
                    if (a.ok && b.ok &&
                        (a.deg == b.deg || structZero(nd.a) ||
                         structZero(nd.b)))
                        r = {true,
                             structZero(nd.a) ? b.deg : a.deg,
                             mk(nd.op, a.dummy, b.dummy),
                             a.usesP || b.usesP};
                    break;
                }
                case Op::Mul: case Op::Div: {
                    const Info a = solve(nd.a, dep + 1);
                    const Info b = solve(nd.b, dep + 1);
                    const int d = nd.op == Op::Mul
                                      ? a.deg + b.deg
                                      : a.deg - b.deg;
                    if (a.ok && b.ok && d >= -32 && d <= 32)
                        r = {true, d, mk(nd.op, a.dummy, b.dummy),
                             a.usesP || b.usesP};
                    break;
                }
                case Op::PowI: {
                    if (nd.n < -16 || nd.n > 16) break;
                    const Info a = solve(nd.a, dep + 1);
                    const int d = a.deg * nd.n;
                    if (a.ok && d >= -32 && d <= 32)
                        r = {true, d, ipw(a.dummy, nd.n), a.usesP};
                    break;
                }
                case Op::Pow: {
                    if (t[nd.b].op != Op::Const) break;
                    const long double v = t[nd.b].v;
                    if (v != std::floor(v) || v < -16.0L ||
                        v > 16.0L)
                        break;
                    const int e2 = static_cast<int>(v);
                    const Info a = solve(nd.a, dep + 1);
                    const int d = a.deg * e2;
                    if (a.ok && d >= -32 && d <= 32)
                        r = {true, d, ipw(a.dummy, e2), a.usesP};
                    break;
                }
                default: break;
            }
            memo[e] = r;
            return r;
        };
        const Info info = solve(f, 0);
        if (!info.ok || !info.usesP || structZero(info.dummy))
            continue;
        const std::size_t condMark = conds.size();
        const Id G = antiderParam(info.dummy, depth + 1);
        if (G == NIL || hasBad443(G)) {
            conds.resize(condMark);
            continue;
        }
        const Id ratio = dv(X, p);
        bool ok = true;
        for (std::size_t kk = condMark; kk < conds.size(); ++kk) {
            std::unordered_map<Id, Id> m1, m2, m3;
            conds[kk].e = substX(conds[kk].e, ratio, m1);
            if (conds[kk].lo)
                conds[kk].lo = substX(conds[kk].lo, ratio, m2);
            if (conds[kk].hi)
                conds[kk].hi = substX(conds[kk].hi, ratio, m3);
            if (conds[kk].e == NIL) ok = false;
        }
        std::unordered_map<Id, Id> memo2;
        const Id subst = ok ? substX(G, ratio, memo2) : NIL;
        if (subst == NIL) {
            conds.resize(condMark);
            continue;
        }
        if (hasUnboundParam(p)) addCond(0, p);  // p != 0
        return mul(ipw(p, info.deg + 1), subst);
    }
    return NIL;
}
// Late coefficient extraction for a quotient whose numerator
// is a product with an x-free factor: (b*x^2)/(x^3-6x^2+11x-6)
// and b*(97's integrand) never closed, because the Div branch
// (unlike Mul) had no coefficient extraction and no family
// read a cubic denominator with a non-constant numerator.
// Dispatched last in the Div branch, so every form that
// closed before keeps its exact shape; the extracted rest
// has no x-free numerator factor left, so this cannot loop.
inline Id Engine::antiderParamDivCoeff(Id f, int depth) {
    if (t[f].op != Op::Div || !t[t[f].a].hasX) return NIL;
    std::vector<Id> fs;
    flatten(t[f].a, fs);
    Id coeff = 0, rest = 0;
    bool hc = false, hr = false;
    for (const Id q : fs) {
        if (!t[q].hasX) {
            coeff = hc ? mul(coeff, q) : q;
            hc = true;
        } else {
            rest = hr ? mul(rest, q) : q;
            hr = true;
        }
    }
    if (!hc || !hr) return NIL;
    const std::size_t condMark = conds.size();
    const Id r = antiderParam(dv(rest, t[f].b), depth + 1);
    if (r == NIL) {
        conds.resize(condMark);
        return NIL;
    }
    return mul(coeff, r);
}
// Heavy pass, item 1 part 19: the last three elementary cases
// of the symbolic gap (219, 248, 523) plus the rational family
// their dummies need. Four pieces, all dispatched last so every
// form that closed before keeps its exact shape:
//  (i) antiderParamRatNumDen: P(x)/D(x) read as an exact
//      rational function (coefficient vectors, expandPoly-
//      normalised) whose denominator coefficients are all
//      bound numeric while the numerator coefficients may carry
//      parameters: sum_i p_i * antider(x^i/D) with the numeric
//      engine. This alone closes (a*x+b)/(x^4+2*x^2+3) and
//      (a*x^2+b*x+c)/(x^3-6*x^2+11*x-6), open before.
//  (ii) antiderParamExpSubst: rational in one exponential
//      base^(k*x) (k rational multiples of a common k0 > 0, no
//      bare x outside the exponents): u = base^(k0*x),
//      dx = du/(k0*ln(base)*u); the dummy is rational in u.
//      Closes 523 e^x/(a*e^(3*x)+b) -> int du/(a*u^3+b).
//  (iii) antiderParamSqrtRatio: sqrt((A1*x+B1)/(A2*x+B2)) with
//      affine numerator/denominator: t = that root,
//      x = (B1-B2*t^2)/(A2*t^2-A1),
//      dx/dt = 2*t*(A1*B2-A2*B1)/(A2*t^2-A1)^2; the dummy is
//      rational in t. Closes 219 x*sqrt((x-a)/(b-x)) and kin
//      (condition A1*B2-A2*B1 != 0, i.e. b-a != 0 there).
//  (iv) antiderParamEulerSqrtQuad: one sqrt(Q), Q = A*x^2+B*x+C
//      symbolic quadratic. A > 0 branch (registered when A is
//      unbound, as in part 4): t = sqrt(Q)+sqrt(A)*x,
//      x = (t^2-C)/(B+2*sqrt(A)*t). A bound <= 0 with C > 0:
//      t = (sqrt(Q)-sqrt(C))/x, x = (2*sqrt(C)*t-B)/(A-t^2).
//      The dummy is rational in t; with numeric Q and a
//      parametric numerator it lands in (i). Closes 248
//      (A*x+B)/((5*x^2-18*x+17)*sqrt(10*x^2-22*x+13)).
// Domain/branch: the integrand's own (denominators != 0,
// sqrt arguments >= 0, ratio >= 0 for (iii) with t >= 0);
// dummy conditions are rewritten through u(x) as in parts
// 13/14/17/18, and a dummy result with Floor/Int refuses.
// Degree caps: rational reader 24, exp ratio |m| <= 12.
inline bool Engine::coeffZero448(Id e) {
    if (structZero(e)) return true;
    const Id ex = expandPoly(e);
    if (t[ex].op == Op::Const && t[ex].v == 0.0L) return true;
    if (t[e].hasX) return false;
    std::map<std::string, long double> sums;
    long double scale = 0;
    if (!groupedSums448(e, sums, scale)) return false;
    if (scale == 0) return true;
    for (const auto& [key, s] : sums)
        if (fabsl(s) > 1e-11L * scale) return false;
    return true;
}
// Grouped monomial decomposition of an x-free coefficient:
// bound atoms (sqrt(10), bound parameters) are evaluated,
// symbolic monomials grouped by their parameter part, so
// sqrt(10)^2-10 and (a+b)*sqrt(10)^2-10*a-10*b read as zero.
// scale is the sum of absolute term values.
inline bool Engine::groupedSums448(Id e, std::map<std::string, long double>& sums,
                    long double& scale) {
    PolyMap pm;
    std::unordered_map<std::string, Id> atoms;
    atoms.emplace("x", X);
    if (!polyOf(e, pm, atoms)) return false;
    sums.clear();
    scale = 0;
    for (const auto& [mono, c] : pm) {
        std::string key;
        long double val = c;
        for (const auto& [ak, exp] : mono) {
            auto it = atoms.find(ak);
            if (it == atoms.end()) return false;
            const Id atom = it->second;
            if (hasUnboundParam(atom) || hasFreeYZ(atom)) {
                key += ak + "^" + std::to_string(exp) + ";";
            } else {
                val *= std::pow(evalL(atom),
                                static_cast<long double>(exp));
            }
        }
        sums[key] += val;
        scale += fabsl(val);
    }
    return true;
}
inline long double Engine::coeffAbsScale448(Id e) {
    std::map<std::string, long double> sums;
    long double scale = 0;
    if (groupedSums448(e, sums, scale)) return scale;
    long double v;
    return boundVal(e, v) ? fabsl(v) : 0.0L;
}
// Remainder of an exact division, judged against the scale of
// the dividend polynomial (constant folding is double, so a
// cancelled remainder is ~1e-14 of the coefficient scale, not
// of its own already-cancelled terms).
inline bool Engine::remainderZero448(Id rem, long double refScale) {
    if (coeffZero448(rem)) return true;
    if (refScale <= 0) return false;
    std::map<std::string, long double> sums;
    long double scale = 0;
    if (!groupedSums448(rem, sums, scale)) return false;
    for (const auto& [key, s] : sums)
        if (fabsl(s) > 1e-12L * refScale) return false;
    return true;
}
inline void Engine::trimRat448(std::vector<Id>& v) {
    while (v.size() > 1 && coeffZero448(v.back())) v.pop_back();
    if (v.empty()) v.push_back(cst(0));
}
inline bool Engine::mulPoly448(const std::vector<Id>& a, const std::vector<Id>& b,
                std::vector<Id>& out) {
    if (a.empty() || b.empty()) return false;
    if (a.size() + b.size() - 2 > 24) return false;
    out.assign(a.size() + b.size() - 1, cst(0));
    std::vector<char> have(out.size(), 0);
    for (std::size_t i = 0; i < a.size(); ++i) {
        if (coeffZero448(a[i])) continue;
        for (std::size_t j = 0; j < b.size(); ++j) {
            if (coeffZero448(b[j])) continue;
            const Id term = expandPoly(mul(a[i], b[j]));
            out[i + j] = have[i + j]
                             ? expandPoly(add(out[i + j], term))
                             : term;
            have[i + j] = 1;
        }
    }
    trimRat448(out);
    return true;
}
inline bool Engine::addPoly448(const std::vector<Id>& a, const std::vector<Id>& b,
                int sign, std::vector<Id>& out) {
    out.assign(std::max(a.size(), b.size()), cst(0));
    for (std::size_t i = 0; i < out.size(); ++i) {
        const Id av = i < a.size() ? a[i] : cst(0);
        const Id bv = i < b.size() ? b[i] : cst(0);
        out[i] = expandPoly(sign > 0 ? add(av, bv) : sub(av, bv));
    }
    trimRat448(out);
    return true;
}
inline bool Engine::readRat448(Id f, Engine::Rat448& out, int depth,
                std::unordered_map<Id, Engine::Rat448>& memo) {
    if (depth > 64) return false;
    if (auto it = memo.find(f); it != memo.end()) {
        out = it->second;
        return out.ok;
    }
    Rat448 r;
    const Node nd = t[f];
    if (!nd.hasX) {
        r.n = {f};
        r.d = {cst(1)};
        r.ok = true;
    } else if (nd.op == Op::Var) {
        r.n = {cst(0), cst(1)};
        r.d = {cst(1)};
        r.ok = true;
    } else if (nd.op == Op::Neg) {
        Rat448 a;
        if (readRat448(nd.a, a, depth + 1, memo)) {
            r = a;
            for (Id& c : r.n) c = expandPoly(ng(c));
            trimRat448(r.n);
        }
    } else if (nd.op == Op::Add || nd.op == Op::Sub ||
               nd.op == Op::Mul || nd.op == Op::Div) {
        Rat448 a, b;
        if (readRat448(nd.a, a, depth + 1, memo) &&
            readRat448(nd.b, b, depth + 1, memo)) {
            std::vector<Id> n1, n2;
            bool good = false;
            if (nd.op == Op::Mul) {
                good = mulPoly448(a.n, b.n, r.n) &&
                       mulPoly448(a.d, b.d, r.d);
            } else if (nd.op == Op::Div) {
                good = !(b.n.size() == 1 && coeffZero448(b.n[0])) &&
                       mulPoly448(a.n, b.d, r.n) &&
                       mulPoly448(a.d, b.n, r.d);
            } else {
                good = mulPoly448(a.n, b.d, n1) &&
                       mulPoly448(b.n, a.d, n2) &&
                       addPoly448(n1, n2,
                                  nd.op == Op::Add ? 1 : -1, r.n) &&
                       mulPoly448(a.d, b.d, r.d);
            }
            r.ok = good;
        }
    } else if (nd.op == Op::PowI ||
               (nd.op == Op::Pow && t[nd.b].op == Op::Const &&
                t[nd.b].v == std::floor(t[nd.b].v))) {
        const int e = nd.op == Op::PowI
                          ? nd.n
                          : static_cast<int>(t[nd.b].v);
        Rat448 a;
        if (e >= -12 && e <= 12 &&
            readRat448(nd.a, a, depth + 1, memo)) {
            Rat448 base = a;
            if (e < 0) std::swap(base.n, base.d);
            r.n = {cst(1)};
            r.d = {cst(1)};
            r.ok = true;
            for (int k = 0; k < (e < 0 ? -e : e) && r.ok; ++k) {
                std::vector<Id> nn, dd;
                r.ok = mulPoly448(r.n, base.n, nn) &&
                       mulPoly448(r.d, base.d, dd);
                if (r.ok) {
                    r.n = nn;
                    r.d = dd;
                }
            }
        }
    }
    memo[f] = r;
    out = r;
    return out.ok;
}
inline Id Engine::antiderParamRatNumDen(Id f, int depth) {
    if (!t[f].hasX || hasFreeYZ(f)) return NIL;
    Rat448 r;
    std::unordered_map<Id, Rat448> memo;
    if (!readRat448(f, r, 0, memo)) return NIL;
    if (r.d.size() < 2) return NIL;  // polynomial: earlier rules
    for (const Id c : r.d) {
        long double v;
        if (!boundVal(c, v)) return NIL;
    }
    long double lv;
    if (!boundVal(r.d.back(), lv) || lv == 0.0L) return NIL;
    bool anyNum = false;
    for (const Id c : r.n)
        if (!coeffZero448(c)) anyNum = true;
    if (!anyNum) return cst(0);
    Id dnode = 0;
    bool haveD = false;
    for (std::size_t i = 0; i < r.d.size(); ++i) {
        long double qv;
        if (!boundVal(r.d[i], qv) || qv == 0.0L) continue;
        const Id term = i == 0 ? cst(qv)
                               : mul(cst(qv), ipw(X, static_cast<int>(i)));
        dnode = haveD ? add(dnode, term) : term;
        haveD = true;
    }
    if (!haveD) return NIL;
    Id result = 0;
    bool have = false;
    for (std::size_t i = 0; i < r.n.size(); ++i) {
        if (coeffZero448(r.n[i])) continue;
        const Id termF = antider(dv(ipw(X, static_cast<int>(i)), dnode),
                                 depth + 1);
        if (termF == NIL || hasBad443(termF)) return NIL;
        const Id term = mul(r.n[i], termF);
        result = have ? add(result, term) : term;
        have = true;
    }
    return have ? result : cst(0);
}
inline bool Engine::divLinear448(const std::vector<Id>& p, Id root,
                  std::vector<Id>& q) {
    const int n = static_cast<int>(p.size()) - 1;
    if (n < 1) return false;
    q.assign(static_cast<std::size_t>(n), cst(0));
    q[static_cast<std::size_t>(n - 1)] = p[static_cast<std::size_t>(n)];
    for (int k = n - 1; k >= 1; --k)
        q[static_cast<std::size_t>(k - 1)] = expandPoly(add(
            p[static_cast<std::size_t>(k)],
            mul(root, q[static_cast<std::size_t>(k)])));
    const Id rem = expandPoly(add(p[0], mul(root, q[0])));
    long double refScale = 0;
    const long double rv = fabsl(evalL(root));
    long double pw = 1;
    for (std::size_t i = 0; i < p.size(); ++i) {
        refScale += coeffAbsScale448(p[i]) * pw;
        pw *= rv;
    }
    return remainderZero448(rem, refScale);
}
inline bool Engine::divQuad448(const std::vector<Id>& p, Id pp, Id qq,
                std::vector<Id>& q) {
    const int n = static_cast<int>(p.size()) - 1;
    if (n < 2) return false;
    std::vector<Id> ext(static_cast<std::size_t>(n) + 1, cst(0));
    for (int k = n; k >= 2; --k) {
        Id v = p[static_cast<std::size_t>(k)];
        if (k <= n - 1)
            v = sub(v, mul(pp, ext[static_cast<std::size_t>(k - 1)]));
        if (k <= n - 2)
            v = sub(v, mul(qq, ext[static_cast<std::size_t>(k)]));
        ext[static_cast<std::size_t>(k - 2)] = expandPoly(v);
    }
    const Id rem1 = expandPoly(sub(
        sub(p[1], mul(pp, ext[0])),
        n >= 3 ? mul(qq, ext[1]) : cst(0)));
    const Id rem0 = expandPoly(sub(p[0], mul(qq, ext[0])));
    long double refScale = 0;
    {
        const long double R =
            1.0L + fabsl(evalL(pp)) + sqrtl(fabsl(evalL(qq)));
        long double pw = 1;
        for (std::size_t i = 0; i < p.size(); ++i) {
            refScale += coeffAbsScale448(p[i]) * pw;
            pw *= R;
        }
    }
    if (!remainderZero448(rem1, refScale) ||
        !remainderZero448(rem0, refScale))
        return false;
    q.assign(ext.begin(), ext.begin() + (n - 1));
    trimRat448(q);
    return true;
}
// Rebuild a rational dummy as explicit P(X)/D(X), shifting a
// common X^k factor and cancelling the known common factor of
// the substitution (linear X-root, or quadratic X^2+pp*X+qq)
// as many times as both sides divide exactly. Without this
// the exp dummy keeps an X/X and the Euler dummy keeps a
// (B+2*sqrt(A)*X)^6 factor in both numerator and denominator.
inline Id Engine::simplifyDummy448(Id dummy, Id cancelRoot, Id cancelP,
                    Id cancelQ) {
    Rat448 r;
    std::unordered_map<Id, Rat448> memo;
    if (!readRat448(dummy, r, 0, memo)) return dummy;
    while (r.n.size() > 1 && r.d.size() > 1 &&
           coeffZero448(r.n[0]) && coeffZero448(r.d[0])) {
        r.n.erase(r.n.begin());
        r.d.erase(r.d.begin());
    }
    if (cancelRoot != NIL) {
        for (int iter = 0; iter < 10; ++iter) {
            std::vector<Id> qn, qd;
            if (!divLinear448(r.n, cancelRoot, qn) ||
                !divLinear448(r.d, cancelRoot, qd))
                break;
            r.n = qn;
            r.d = qd;
            trimRat448(r.n);
            trimRat448(r.d);
        }
    }
    if (cancelP != NIL) {
        for (int iter = 0; iter < 10; ++iter) {
            std::vector<Id> qn, qd;
            if (!divQuad448(r.n, cancelP, cancelQ, qn) ||
                !divQuad448(r.d, cancelP, cancelQ, qd))
                break;
            r.n = qn;
            r.d = qd;
        }
    }
    auto build = [this](const std::vector<Id>& v) {
        Id node = 0;
        bool have = false;
        for (std::size_t i = 0; i < v.size(); ++i) {
            if (coeffZero448(v[i])) continue;
            const Id term = i == 0
                                ? v[i]
                                : mul(v[i], ipw(X, static_cast<int>(i)));
            node = have ? add(node, term) : term;
            have = true;
        }
        return have ? node : cst(0);
    };
    const Id num = build(r.n);
    const Id den = build(r.d);
    return isC(den, 1) ? num : dv(num, den);
}
// Close a substitution dummy: G = int dummy dX from
// antiderParam, conditions rewritten X -> u(x), result G(u(x)).
inline Id Engine::antiderParamSubstClose(Id dummy, Id uNode, int depth,
                          Id cancelRoot, Id cancelP,
                          Id cancelQ) {
    dummy = simplifyDummy448(dummy, cancelRoot, cancelP, cancelQ);
    const std::size_t condMark = conds.size();
    const Id G = antiderParam(dummy, depth + 1);
    if (G == NIL || hasBad443(G)) {
        conds.resize(condMark);
        return NIL;
    }
    bool ok = true;
    for (std::size_t kk = condMark; kk < conds.size(); ++kk) {
        std::unordered_map<Id, Id> m1, m2, m3;
        conds[kk].e = substX(conds[kk].e, uNode, m1);
        if (conds[kk].lo) conds[kk].lo = substX(conds[kk].lo, uNode, m2);
        if (conds[kk].hi) conds[kk].hi = substX(conds[kk].hi, uNode, m3);
        if (conds[kk].e == NIL) ok = false;
    }
    std::unordered_map<Id, Id> memo;
    const Id subst = ok ? substX(G, uNode, memo) : NIL;
    if (subst == NIL) {
        conds.resize(condMark);
        return NIL;
    }
    return subst;
}
inline bool Engine::hasSqrtX448(Id root) {
    std::vector<Id> st{root};
    std::unordered_map<Id, char> seen;
    while (!st.empty()) {
        const Id i = st.back();
        st.pop_back();
        if (!seen.emplace(i, 1).second) continue;
        const Node nd = t[i];
        if (!nd.hasX) continue;
        if (nd.op == Op::Sqrt ||
            (nd.op == Op::Pow && isC(nd.b, 0.5L)))
            return true;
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
    return false;
}
// Generic tree rewrite for the substitution rules: `leaf`
// intercepts special nodes (returning NIL to fall through to
// the structural recursion, or a replacement); a bare Var is
// replaced by varNode when varNode != NIL and refuses when
// varNode == NIL. Int refuses.
inline Id Engine::rewrite448(Id f, Id varNode,
              const std::function<Id(Id)>& leaf, int depth,
              std::unordered_map<Id, Id>& memo) {
    if (depth > 64) return NIL;
    if (!t[f].hasX) return f;
    if (const Id hit = leaf(f); hit != NIL) return hit;
    if (auto it = memo.find(f); it != memo.end()) return it->second;
    const Node nd = t[f];
    Id r = NIL;
    if (nd.op == Op::Var) {
        r = varNode;
    } else if (nd.op == Op::Add || nd.op == Op::Sub ||
               nd.op == Op::Mul || nd.op == Op::Div ||
               nd.op == Op::Pow || nd.op == Op::Hypot ||
               nd.op == Op::Atan2 || nd.op == Op::Max ||
               nd.op == Op::Min) {
        const Id ra = rewrite448(nd.a, varNode, leaf, depth + 1, memo);
        const Id rb = ra == NIL
                          ? NIL
                          : rewrite448(nd.b, varNode, leaf, depth + 1, memo);
        if (ra != NIL && rb != NIL) r = mk(nd.op, ra, rb);
    } else if (nd.op == Op::PowI) {
        const Id ra = rewrite448(nd.a, varNode, leaf, depth + 1, memo);
        if (ra != NIL) r = mk(Op::PowI, ra, 0, 0, nd.n);
    } else if (nd.op != Op::Int) {
        const Id ra = rewrite448(nd.a, varNode, leaf, depth + 1, memo);
        if (ra != NIL) r = mk(nd.op, ra);
    }
    memo[f] = r;
    return r;
}
inline Id Engine::antiderParamExpSubst(Id f, int depth) {
    struct ExpNode {
        Id node, base, B;
        long double k;
    };
    std::vector<ExpNode> exps;
    {
        std::vector<Id> st{f};
        std::unordered_map<Id, char> seen;
        while (!st.empty()) {
            const Id i = st.back();
            st.pop_back();
            if (!seen.emplace(i, 1).second) continue;
            if (seen.size() > 1024) return NIL;
            const Node nd = t[i];
            if (!nd.hasX) continue;
            Id base = NIL, arg = NIL;
            if (nd.op == Op::Exp) {
                base = cst(std::exp(1.0L));
                arg = nd.a;
            } else if (nd.op == Op::Pow && !t[nd.a].hasX &&
                       t[nd.b].hasX) {
                base = nd.a;
                arg = nd.b;
            }
            if (base != NIL) {
                Id A, B;
                long double kv;
                if (linParam(arg, A, B) && boundVal(A, kv) &&
                    kv != 0.0L) {
                    bool dup = false;
                    for (const ExpNode& e : exps)
                        if (e.node == i) dup = true;
                    if (!dup) exps.push_back({i, base, B, kv});
                    continue;  // exponent is consumed whole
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
    }
    if (exps.empty()) return NIL;
    const Id base = exps[0].base;
    for (const ExpNode& e : exps)
        if (!sameExpr(e.base, base)) return NIL;
    long double bv;
    const bool baseBound = boundVal(base, bv);
    if (baseBound && (bv <= 0.0L || bv == 1.0L)) return NIL;
    // Common step k0 > 0 with every k/k0 a small integer.
    long double k0 = 0;
    for (int L = 1; L <= 24 && k0 == 0; ++L) {
        long long g = 0;
        bool good = true;
        for (const ExpNode& e : exps) {
            const long double scaled = e.k * L;
            const long long iv = std::llround(scaled);
            if (iv == 0 || fabsl(scaled - iv) > 1e-12L) {
                good = false;
                break;
            }
            long long a = g < 0 ? -g : g, b = iv < 0 ? -iv : iv;
            while (b) {
                const long long tmp = a % b;
                a = b;
                b = tmp;
            }
            g = a;
        }
        if (good && g > 0) k0 = static_cast<long double>(g) / L;
    }
    if (k0 == 0) return NIL;
    std::unordered_map<Id, Id> leafMemo;
    auto leaf = [&](Id i) -> Id {
        if (auto it = leafMemo.find(i); it != leafMemo.end())
            return it->second;
        Id r = NIL;
        for (const ExpNode& e : exps) {
            if (e.node != i) continue;
            const long double ratio = e.k / k0;
            const int m = static_cast<int>(std::llround(ratio));
            if (m == 0 || m < -12 || m > 12 ||
                fabsl(ratio - m) > 1e-12L) {
                r = NIL;
                break;
            }
            r = ipw(X, m);
            if (!structZero(e.B)) r = mul(pw(base, e.B), r);
            break;
        }
        leafMemo[i] = r;
        return r;
    };
    std::unordered_map<Id, Id> memo;
    const Id transformed = rewrite448(f, NIL, leaf, 0, memo);
    if (transformed == NIL) return NIL;
    const bool baseIsE = baseBound &&
                         fabsl(std::log(bv) - 1.0L) < 1e-18L;
    const Id lnBase = baseIsE ? cst(1) : mk(Op::Ln, base);
    const Id dummy = dv(transformed, mul(mul(cst(k0), lnBase), X));
    const Id uNode = k0 == 1.0L ? pw(base, X)
                                : pw(base, mul(cst(k0), X));
    const Id r = antiderParamSubstClose(dummy, uNode, depth);
    if (r == NIL) return NIL;
    if (hasUnboundParam(base)) {
        addCond(2, base);                 // base > 0
        addCond(0, sub(base, cst(1)));    // base != 1
    }
    return r;
}
inline Id Engine::antiderParamSqrtRatio(Id f, int depth) {
    struct Cand {
        Id node, A1, B1, A2, B2;
    };
    std::vector<Cand> cands;
    {
        std::vector<Id> st{f};
        std::unordered_map<Id, char> seen;
        while (!st.empty()) {
            const Id i = st.back();
            st.pop_back();
            if (!seen.emplace(i, 1).second) continue;
            if (seen.size() > 1024) return NIL;
            const Node nd = t[i];
            if (!nd.hasX) continue;
            if ((nd.op == Op::Sqrt ||
                 (nd.op == Op::Pow && isC(nd.b, 0.5L))) &&
                t[nd.a].op == Op::Div) {
                Id A1, B1, A2, B2;
                if (linParam(t[nd.a].a, A1, B1) &&
                    linParam(t[nd.a].b, A2, B2) &&
                    !(structZero(A1) && structZero(A2))) {
                    bool dup = false;
                    for (const Cand& c : cands)
                        if (sameExpr(c.A1, A1) && sameExpr(c.B1, B1) &&
                            sameExpr(c.A2, A2) && sameExpr(c.B2, B2))
                            dup = true;
                    if (!dup)
                        cands.push_back({i, A1, B1, A2, B2});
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
    }
    for (const Cand& c : cands) {
        const Id det = expandPoly(sub(mul(c.A1, c.B2), mul(c.A2, c.B1)));
        long double dvv;
        if (coeffZero448(det)) continue;
        if (boundVal(det, dvv) && dvv == 0.0L) continue;
        const Id t2 = ipw(X, 2);
        const Id denT = sub(mul(c.A2, t2), c.A1);
        const Id xOfT = dv(sub(c.B1, mul(c.B2, t2)), denT);
        const Id dxdt = dv(mul(mul(cst(2), det), X), ipw(denT, 2));
        auto leaf = [&](Id i) -> Id {
            const Node nd = t[i];
            if ((nd.op == Op::Sqrt ||
                 (nd.op == Op::Pow && isC(nd.b, 0.5L))) &&
                t[nd.a].op == Op::Div) {
                Id A1, B1, A2, B2;
                if (linParam(t[nd.a].a, A1, B1) &&
                    linParam(t[nd.a].b, A2, B2) &&
                    sameExpr(A1, c.A1) && sameExpr(B1, c.B1) &&
                    sameExpr(A2, c.A2) && sameExpr(B2, c.B2))
                    return X;
            }
            return NIL;
        };
        std::unordered_map<Id, Id> memo;
        const Id transformed = rewrite448(f, xOfT, leaf, 0, memo);
        if (transformed == NIL) continue;
        const Id dummy = mul(transformed, dxdt);
        if (hasSqrtX448(dummy)) continue;
        const Id uNode = mk(Op::Sqrt, t[c.node].a);
        const Id cancelQ = structZero(c.A2)
                               ? NIL
                               : expandPoly(ng(dv(c.A1, c.A2)));
        const Id r = antiderParamSubstClose(
            dummy, uNode, depth, NIL,
            cancelQ == NIL ? NIL : cst(0), cancelQ);
        if (r == NIL) continue;
        if (hasUnboundParam(det)) addCond(0, det);  // det != 0
        return r;
    }
    return NIL;
}
inline Id Engine::antiderParamEulerSqrtQuad(Id f, int depth) {
    struct Cand {
        Id node, Q, A, B, C;
    };
    std::vector<Cand> cands;
    {
        std::vector<Id> st{f};
        std::unordered_map<Id, char> seen;
        while (!st.empty()) {
            const Id i = st.back();
            st.pop_back();
            if (!seen.emplace(i, 1).second) continue;
            if (seen.size() > 1024) return NIL;
            const Node nd = t[i];
            if (!nd.hasX) continue;
            if (nd.op == Op::Sqrt ||
                (nd.op == Op::Pow && isC(nd.b, 0.5L))) {
                Id A, B, C;
                if (quadParam(nd.a, A, B, C)) {
                    bool dup = false;
                    for (const Cand& c : cands)
                        if (sameExpr(c.Q, nd.a)) dup = true;
                    if (!dup) cands.push_back({i, nd.a, A, B, C});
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
    }
    for (const Cand& c : cands) {
        long double av, cv;
        const bool aBound = boundVal(c.A, av);
        if (aBound && av == 0.0L) continue;
        const int aSign = signOf(c.A);
        Id xOfT, sqrtExpr, dxdt, uNode;
        bool branchA = false, branchC = false;
        if (!aBound || av > 0.0L) {
            if (aSign == -1 && !aBound) {
                // A provably <= 0 symbolic: fall to the C branch.
            } else {
                branchA = true;
            }
        }
        if (!branchA) {
            const bool cBound = boundVal(c.C, cv);
            if (cBound && cv <= 0.0L) continue;
            if (signOf(c.C) == -1 && !cBound) continue;
            branchC = true;
        }
        const Id sqrtNode = mk(Op::Sqrt, c.Q);
        Id cancelRoot = NIL, cancelP = NIL, cancelQ = NIL;
        if (branchA) {
            const Id s = mk(Op::Sqrt, c.A);
            const Id denT = add(c.B, mul(mul(cst(2), s), X));
            xOfT = dv(sub(ipw(X, 2), c.C), denT);
            sqrtExpr = sub(X, mul(s, xOfT));
            dxdt = dv(add(add(mul(mul(cst(2), c.B), X),
                              mul(mul(cst(2), s), ipw(X, 2))),
                          mul(mul(cst(2), s), c.C)),
                      ipw(denT, 2));
            uNode = add(sqrtNode, mul(s, X));
            cancelRoot = expandPoly(ng(dv(c.B, mul(cst(2), s))));
        } else {
            const Id s = mk(Op::Sqrt, c.C);
            const Id denT = sub(c.A, ipw(X, 2));
            xOfT = dv(sub(mul(mul(cst(2), s), X), c.B), denT);
            sqrtExpr = add(mul(X, xOfT), s);
            dxdt = dv(sub(add(mul(mul(cst(2), s), c.A),
                              mul(mul(cst(2), s), ipw(X, 2))),
                          mul(mul(cst(2), c.B), X)),
                      ipw(denT, 2));
            uNode = dv(sub(sqrtNode, s), X);
            cancelP = cst(0);
            cancelQ = expandPoly(ng(c.A));
        }
        auto leaf = [&](Id i) -> Id {
            const Node nd = t[i];
            if ((nd.op == Op::Sqrt ||
                 (nd.op == Op::Pow && isC(nd.b, 0.5L))) &&
                sameExpr(nd.a, c.Q))
                return sqrtExpr;
            return NIL;
        };
        std::unordered_map<Id, Id> memo;
        const Id transformed = rewrite448(f, xOfT, leaf, 0, memo);
        if (transformed == NIL) continue;
        const Id dummy = mul(transformed, dxdt);
        if (hasSqrtX448(dummy)) continue;
        const Id r = antiderParamSubstClose(dummy, uNode, depth,
                                            cancelRoot, cancelP,
                                            cancelQ);
        if (r == NIL) continue;
        if (branchA && hasUnboundParam(c.A) && aSign != 1)
            addCond(2, c.A);  // A > 0
        if (branchC && hasUnboundParam(c.C) && signOf(c.C) != 1)
            addCond(2, c.C);  // C > 0
        return r;
    }
    return NIL;
}

// Round 449 (part 19 fix): affine-in-parameters decomposition.
// When f is affine in its unbound parameters, f = f0(x) +
// sum_i p_i * g_i(x) with every g_i parameter-free, integrate
// the numeric pieces separately: sum_i p_i * antider(g_i).
// This is not just shorter than the RatNumDen basis expansion
// of the Euler dummy for 248 -- that expansion carries
// coefficients ~1e6 against basis values ~1e-7 and loses ~7
// digits to cancellation (rel 8.4e-11), while the two numeric
// basis antiderivatives are each accurate to ~1e-15.
// Affinity is verified numerically at seeded points (params
// and x), never assumed from the shape; any mismatch, NaN-only
// sampling, or a piece that does not close refuses cleanly and
// the other part-19 rules still get their turn.
inline Id Engine::substParams449(Id f, const std::unordered_map<Id, Id>& sub,
                  int depth, std::unordered_map<Id, Id>& memo) {
    if (depth > 64) return NIL;
    if (auto it = sub.find(f); it != sub.end()) return it->second;
    if (auto it = memo.find(f); it != memo.end()) return it->second;
    const Node nd = t[f];
    Id r = NIL;
    if (nd.op == Op::Const || nd.op == Op::Var || nd.op == Op::Param) {
        r = f;
    } else if (nd.op == Op::Add || nd.op == Op::Sub ||
               nd.op == Op::Mul || nd.op == Op::Div ||
               nd.op == Op::Pow || nd.op == Op::Hypot ||
               nd.op == Op::Atan2 || nd.op == Op::Max ||
               nd.op == Op::Min) {
        const Id ra = substParams449(nd.a, sub, depth + 1, memo);
        const Id rb = ra == NIL ? NIL
                                : substParams449(nd.b, sub, depth + 1, memo);
        if (ra != NIL && rb != NIL) r = mk(nd.op, ra, rb);
    } else if (nd.op == Op::PowI) {
        const Id ra = substParams449(nd.a, sub, depth + 1, memo);
        if (ra != NIL) r = mk(Op::PowI, ra, 0, 0, nd.n);
    } else if (nd.op != Op::Int) {
        const Id ra = substParams449(nd.a, sub, depth + 1, memo);
        if (ra != NIL) r = mk(nd.op, ra);
    }
    memo[f] = r;
    return r;
}
inline Id Engine::antiderParamLinearParams(Id f, int depth) {
    // Collect parameters (unbound = affine variables; bound are
    // substituted by value in every piece).
    std::vector<Id> params;
    {
        std::vector<Id> st{f};
        std::unordered_map<Id, char> seen;
        while (!st.empty()) {
            const Id i = st.back();
            st.pop_back();
            if (!seen.emplace(i, 1).second) continue;
            if (seen.size() > 1024) return NIL;
            const Node nd = t[i];
            if (nd.op == Op::Int) return NIL;
            if (nd.op == Op::Param) {
                bool dup = false;
                for (const Id q : params) if (q == i) dup = true;
                if (!dup) params.push_back(i);
                continue;
            }
            if (nd.op == Op::Const || nd.op == Op::Var) continue;
            st.push_back(nd.a);
            if (nd.op == Op::Add || nd.op == Op::Sub ||
                nd.op == Op::Mul || nd.op == Op::Div ||
                nd.op == Op::Pow || nd.op == Op::Hypot ||
                nd.op == Op::Atan2 || nd.op == Op::Max ||
                nd.op == Op::Min)
                st.push_back(nd.b);
        }
    }
    // Bound parameters are affine variables too: with A,B bound
    // the 248 dummy still went through the ill-conditioned
    // RatNumDen expansion, while A*G1+B*G2 with numeric pieces
    // keeps the form and the accuracy.
    std::vector<Id> freeP = params;
    std::unordered_map<Id, Id> baseSub;
    for (const Id q : params) baseSub[q] = cst(0);
    if (freeP.empty() || freeP.size() > 6) return NIL;
    auto substF = [&](const std::unordered_map<Id, Id>& sub) {
        std::unordered_map<Id, Id> memo;
        return substParams449(f, sub, 0, memo);
    };
    const Id f0 = substF(baseSub);
    if (f0 == NIL) return NIL;
    std::vector<Id> gs;
    for (const Id q : freeP) {
        std::unordered_map<Id, Id> subMap = baseSub;
        subMap[q] = cst(1);
        const Id f1 = substF(subMap);
        if (f1 == NIL) return NIL;
        gs.push_back(sub(f1, f0));
    }
    // Numeric affinity check at seeded points: temporarily bind
    // the free parameters, restore afterwards no matter what.
    {
        std::vector<long double> saved;
        for (const Id q : freeP)
            saved.push_back(paramVals[static_cast<std::size_t>(t[q].n)]);
        const long double savedX = xvl;
        int valid = 0;
        bool ok = true;
        const long double xs[] = {0.37L, 1.13L, -0.71L, 2.03L};
        for (int trial = 0; trial < 4 && ok; ++trial) {
            std::vector<long double> vals;
            for (std::size_t i = 0; i < freeP.size(); ++i) {
                const long double v =
                    0.61L + 0.37L * static_cast<long double>(trial + 1) *
                                static_cast<long double>(i + 2) -
                    0.53L * static_cast<long double>(i);
                vals.push_back(v);
                paramVals[static_cast<std::size_t>(t[freeP[i]].n)] = v;
            }
            for (const long double xv_ : xs) {
                xvl = xv_;
                const long double lhs = evalL(f);
                long double rhs = evalL(f0);
                for (std::size_t i = 0; i < gs.size(); ++i)
                    rhs += vals[i] * evalL(gs[i]);
                if (!std::isfinite(static_cast<double>(lhs)) ||
                    !std::isfinite(static_cast<double>(rhs)))
                    continue;
                ++valid;
                if (fabsl(lhs - rhs) >
                    1e-9L * (1.0L + fabsl(lhs) + fabsl(rhs)))
                    ok = false;
            }
        }
        for (std::size_t i = 0; i < freeP.size(); ++i)
            paramVals[static_cast<std::size_t>(t[freeP[i]].n)] = saved[i];
        xvl = savedX;
        if (!ok || valid < 4) return NIL;
    }
    const std::size_t condMark = conds.size();
    Id result = 0;
    bool have = false;
    auto addPiece = [&](Id coeff, Id piece) {
        const Id term = coeff == NIL ? piece : mul(coeff, piece);
        result = have ? add(result, term) : term;
        have = true;
    };
    if (!structZero(f0)) {
        const Id F0 = antiderParam(f0, depth + 1);
        if (F0 == NIL || hasBad443(F0)) {
            conds.resize(condMark);
            return NIL;
        }
        addPiece(NIL, F0);
    }
    for (std::size_t i = 0; i < gs.size(); ++i) {
        if (structZero(gs[i])) continue;
        const Id G = antiderParam(gs[i], depth + 1);
        if (G == NIL || hasBad443(G)) {
            conds.resize(condMark);
            return NIL;
        }
        addPiece(freeP[i], G);
    }
    return have ? result : cst(0);
}
// Part-19 dispatch, last in Mul/Div/bare.
inline Id Engine::antiderParamPart19(Id f, int depth) {
    if (Id r = antiderParamLinearParams(f, depth); r != NIL) return r;
    if (Id r = antiderParamRatNumDen(f, depth); r != NIL) return r;
    if (Id r = antiderParamExpSubst(f, depth); r != NIL) return r;
    if (Id r = antiderParamSqrtRatio(f, depth); r != NIL) return r;
    if (Id r = antiderParamEulerSqrtQuad(f, depth); r != NIL) return r;
    return NIL;
}
// Logarithmic derivative / derivative-over-power (round 497,
// post-705 part 2): num = c*D' with c x-free, integrand num/D^e
// (e x-free; e = 1 is c*D'/D) or num*D^(-e) as a product.
// F = c*ln|D| at e = 1, else c*D^(1-e)/(1-e); a bound resonance
// e = 1 reads as the ln form, an unbound e registers e != 1.
// Proportionality is proved termwise: num and D' split into
// additive terms, each term into an x-free coefficient times an
// x-kernel (exact by construction); aggregated by kernel, every
// coefficient ratio must be the same x-free c, with ratio
// equality by simplifyTree identity or a simplifyRat difference
// folding to 0. Domain/branch: D != 0 on the interval at e = 1
// (ln|D| is real on both signs of D, d/dx ln|D| = D'/D); at
// e != 1 the power D^(1-e) keeps the integrand's own domain
// (D > 0 for non-integer e). D containing Abs/Max/Min/Int/Pw
// refuses (kinks, non-differentiable pieces). Family of
// Timofeev #154: (x^(n-1)-1)/(x^n-n*x) = (1/n)*D'/D, D = x^n-n*x.
inline Id Engine::antiderParamLogDeriv(Id f) {
    const Node nd = t[f];
    Id num = 0, D = 0, e = cst(1);
    if (nd.op == Op::Div) {
        num = nd.a;
        const Node dn = t[nd.b];
        if (dn.op == Op::PowI && dn.n != 0) {
            D = dn.a;
            e = cst(static_cast<long double>(dn.n));
        } else if (dn.op == Op::Pow && !t[dn.b].hasX) {
            D = dn.a;
            e = dn.b;
        } else if (dn.op == Op::Sqrt) {
            D = dn.a;
            e = cst(0.5L);
        } else {
            D = nd.b;
        }
    } else if (nd.op == Op::Mul) {
        std::vector<Id> fs;
        flatten(f, fs);
        for (std::size_t i = 0; i < fs.size() && !D; ++i) {
            const Node fn = t[fs[i]];
            Id base = 0, expo = 0;
            if (fn.op == Op::PowI && fn.n < 0) {
                base = fn.a;
                expo = cst(static_cast<long double>(-fn.n));
            } else if (fn.op == Op::Pow && !t[fn.b].hasX &&
                       t[fn.b].op == Op::Neg) {
                base = fn.a;
                expo = t[fn.b].a;
            }
            if (!base || !t[base].hasX) continue;
            Id rest = 0;
            bool hr = false;
            for (std::size_t j = 0; j < fs.size(); ++j) {
                if (j == i) continue;
                rest = hr ? mul(rest, fs[j]) : fs[j];
                hr = true;
            }
            if (!hr || !t[rest].hasX) continue;
            D = base;
            e = expo;
            num = rest;
        }
        if (!D) return NIL;
    } else {
        return NIL;
    }
    if (!t[D].hasX || !t[num].hasX) return NIL;
    if (scanOp(D, Op::Abs) || scanOp(D, Op::Max) ||
        scanOp(D, Op::Min) || scanOp(D, Op::Int) ||
        scanOp(D, Op::Pw))
        return NIL;
    const Id dD = diff(D);
    if (!t[dD].hasX && structZero(dD)) return NIL;
    // Additive terms of an expression, sign folded in.
    auto terms = [this](Id root, std::vector<Id>& out) {
        std::vector<std::pair<Id, int>> stack{{root, 1}};
        while (!stack.empty()) {
            const auto [cur, sgn] = stack.back();
            stack.pop_back();
            const Node cn = t[cur];
            if (cn.op == Op::Add) {
                stack.push_back({cn.b, sgn});
                stack.push_back({cn.a, sgn});
            } else if (cn.op == Op::Sub) {
                stack.push_back({cn.b, -sgn});
                stack.push_back({cn.a, sgn});
            } else if (cn.op == Op::Neg) {
                stack.push_back({cn.a, -sgn});
            } else {
                out.push_back(sgn < 0 ? ng(cur) : cur);
            }
        }
    };
    // Exact split term = coeff * kernel, coeff x-free.
    std::function<void(Id, Id&, Id&)> splitCoeff =
        [&](Id term, Id& coeff, Id& kernel) {
            if (!t[term].hasX) {
                coeff = term;
                kernel = cst(1);
                return;
            }
            const Node tn = t[term];
            if (tn.op == Op::Neg) {
                splitCoeff(tn.a, coeff, kernel);
                coeff = ng(coeff);
            } else if (tn.op == Op::Mul || tn.op == Op::Div) {
                Id ca, ka, cb, kb;
                splitCoeff(tn.a, ca, ka);
                splitCoeff(tn.b, cb, kb);
                coeff = tn.op == Op::Mul ? mul(ca, cb) : dv(ca, cb);
                kernel = tn.op == Op::Mul ? mul(ka, kb) : dv(ka, kb);
            } else {
                coeff = cst(1);
                kernel = term;
            }
        };
    // Aggregate coefficients by kernel (sameExpr match).
    auto aggregate = [&](Id expr,
                         std::vector<std::pair<Id, Id>>& agg) -> bool {
        std::vector<Id> ts;
        terms(expr, ts);
        if (ts.empty() || ts.size() > 16) return false;
        for (Id term : ts) {
            Id coeff, kernel;
            splitCoeff(term, coeff, kernel);
            if (structZero(coeff)) continue;
            bool merged = false;
            for (auto& [k, c] : agg)
                if (sameExpr(k, kernel)) {
                    c = add(c, coeff);
                    merged = true;
                    break;
                }
            if (!merged) agg.push_back({kernel, coeff});
        }
        std::erase_if(agg, [&](const auto& kc) {
            return structZero(kc.second);
        });
        return !agg.empty();
    };
    std::vector<std::pair<Id, Id>> numAgg, dAgg;
    if (!aggregate(num, numAgg) || !aggregate(dD, dAgg))
        return NIL;
    if (numAgg.size() != dAgg.size()) return NIL;
    Id c = 0;
    for (const auto& [kernel, nCoeff] : numAgg) {
        Id dCoeff = 0;
        for (const auto& [dk, dc] : dAgg)
            if (sameExpr(dk, kernel)) {
                dCoeff = dc;
                break;
            }
        if (!dCoeff) return NIL;
        const Id ratio = simplifyTree(dv(nCoeff, dCoeff));
        if (!c) {
            c = ratio;
        } else if (!sameExpr(c, ratio) &&
                   !isC(simplifyRat(sub(c, ratio)), 0)) {
            return NIL;
        }
    }
    if (!c || t[c].hasX) return NIL;
    // c's own denominators and the e != 1 resonance are explicit
    // conditions; a bound value breaking one falls back through
    // hasZeroBoundDenom in integral().
    if (t[c].op == Op::Div && !t[t[c].b].hasX &&
        t[t[c].b].op != Op::Const)
        addCond(0, t[c].b);
    long double ev;
    const bool eBound = boundVal(e, ev);
    if (eBound && ev == 1.0L) return mul(c, lnAbs(D));
    if (!eBound) addCond(0, simplifyTree(sub(cst(1), e)));
    return dv(mul(c, pw(D, sub(cst(1), e))), sub(cst(1), e));
}
// Post-705 part 2 (round 499): binomial differential with
// symbolic exponents, C*x^p*(A+B*x^q)^r with C, p, A, B, q, r
// all x-free (any product/quotient spelling), through the new
// symbolic-parameter real 2F1 node:
//   F = C*A^r*x^(p+1)/(p+1) *
//       2F1(-r, (p+1)/q; (p+1)/q+1; -(B/A)*x^q).
// Late dispatch (after the logarithmic-derivative family), so
// leaner elementary forms keep winning where they exist; this
// closes the Timofeev symbolic #126 1/(x^m*(a^3+x^3)),
// #133 1/(x^m*(a^4-x^4)) and #145 1/(x^m*(a^5+x^5)), and
// neighbours like 1/(1+x^n), x^m/(1+x^3), sqrt(1+x^n).
// Domain/branch: p+1 != 0 and q != 0 (bound resonances refuse
// and fall back; unbound ones register explicit conditions),
// A != 0, and A > 0 when r is not a bound integer (the A^r
// factor; a bound A <= 0 then refuses instead). The 2F1 is the
// real principal branch: z = -(B/A)*x^q < 1 is the real
// domain, z > 1 evaluates NaN (never a silent real part), and
// c = (p+1)/q+1 a bound non-positive integer refuses unless
// the series terminates. x^(p+1)/x^q keep the integrand's own
// real_pow domain.
inline Id Engine::antiderParamBinomialHyp(Id f) {
    // Exponent of an x-power factor (x, x^n, x^e, sqrt(x)).
    auto xPowExp = [this](Id g, Id& e) -> bool {
        const Node gn = t[g];
        if (gn.op == Op::Var) { e = cst(1); return true; }
        if (gn.op == Op::PowI && t[gn.a].op == Op::Var) {
            e = cst(static_cast<long double>(gn.n));
            return true;
        }
        if (gn.op == Op::Pow && t[gn.a].op == Op::Var &&
            !t[gn.b].hasX) {
            e = gn.b;
            return true;
        }
        if (gn.op == Op::Sqrt && t[gn.a].op == Op::Var) {
            e = cst(0.5L);
            return true;
        }
        return false;
    };
    // Base A + B*x^q (either order, Sub spelling included).
    auto parseBase = [&](Id base, Id& A, Id& B, Id& q) -> bool {
        const Node bn = t[base];
        if (bn.op != Op::Add && bn.op != Op::Sub) return false;
        const Id terms[2] = {bn.a, bn.b};
        const int signs[2] = {1, bn.op == Op::Sub ? -1 : 1};
        bool haveA = false, haveB = false;
        for (int i = 0; i < 2; ++i) {
            Id term = terms[i];
            int sgn = signs[i];
            if (t[term].op == Op::Neg) { term = t[term].a; sgn = -sgn; }
            if (!t[term].hasX) {
                if (haveA) return false;
                A = sgn < 0 ? ng(term) : term;
                haveA = true;
                continue;
            }
            if (haveB) return false;
            // B*x^q: x-free coefficient times one x-power.
            std::vector<std::pair<Id, int>> fs;
            std::function<void(Id, int)> collect =
                [&](Id e, int s) {
                    const Node en = t[e];
                    if (en.op == Op::Mul) {
                        collect(en.a, s); collect(en.b, s);
                    } else if (en.op == Op::Div) {
                        collect(en.a, s); collect(en.b, -s);
                    } else if (en.op == Op::Neg) {
                        fs.push_back({cst(-1), s});
                        collect(en.a, s);
                    } else {
                        fs.push_back({e, s});
                    }
                };
            collect(term, 1);
            Id coeff = cst(1);
            bool haveQ = false;
            for (const auto& [g, s] : fs) {
                Id e;
                if (!t[g].hasX) {
                    coeff = s > 0 ? mul(coeff, g) : dv(coeff, g);
                } else if (xPowExp(g, e) && !haveQ) {
                    q = s > 0 ? e : ng(e);
                    haveQ = true;
                } else {
                    return false;
                }
            }
            if (!haveQ) return false;
            B = sgn < 0 ? ng(coeff) : coeff;
            haveB = true;
        }
        return haveA && haveB;
    };
    std::vector<std::pair<Id, int>> fs;
    std::function<void(Id, int)> collect = [&](Id e, int s) {
        const Node en = t[e];
        if (en.op == Op::Mul) { collect(en.a, s); collect(en.b, s); }
        else if (en.op == Op::Div) { collect(en.a, s); collect(en.b, -s); }
        else if (en.op == Op::Neg) {
            fs.push_back({cst(-1), s});
            collect(en.a, s);
        } else {
            fs.push_back({e, s});
        }
    };
    collect(f, 1);
    Id C = cst(1), p = cst(0), A = 0, B = 0, q = 0, r = 0;
    bool haveBin = false;
    for (const auto& [g, s] : fs) {
        if (!t[g].hasX) {
            C = s > 0 ? mul(C, g) : dv(C, g);
            continue;
        }
        Id e;
        if (xPowExp(g, e)) {
            p = add(p, s > 0 ? e : ng(e));
            continue;
        }
        Id base = g, r0 = cst(1);
        const Node gn = t[g];
        if (gn.op == Op::PowI && gn.n != 0) {
            base = gn.a;
            r0 = cst(static_cast<long double>(gn.n));
        } else if (gn.op == Op::Pow && !t[gn.b].hasX) {
            base = gn.a;
            r0 = gn.b;
        } else if (gn.op == Op::Sqrt) {
            base = gn.a;
            r0 = cst(0.5L);
        } else if (gn.op == Op::Cbrt) {
            base = gn.a;
            r0 = cst(1.0L / 3.0L);
        }
        Id A1, B1, q1;
        if (haveBin || !parseBase(base, A1, B1, q1)) return NIL;
        A = A1; B = B1; q = q1;
        r = s > 0 ? r0 : ng(r0);
        haveBin = true;
    }
    if (!haveBin || structZero(A) || structZero(B)) return NIL;
    long double v;
    if (boundVal(q, v) && v == 0.0L) return NIL;
    const Id p1 = simplifyTree(add(p, cst(1)));
    if (boundVal(p1, v) && v == 0.0L) return NIL;
    if (boundVal(A, v) && v == 0.0L) return NIL;
    if (boundVal(B, v) && v == 0.0L) return NIL;
    if (boundVal(r, v) && v == 0.0L) return NIL;
    const Id ratio = simplifyTree(dv(p1, q));
    const Id cpar = simplifyTree(add(ratio, cst(1)));
    long double cv;
    if (boundVal(cpar, cv) && cv <= 0.0L && cv == floorl(cv)) {
        long double rv;
        const bool term = boundVal(r, rv) && rv >= 0.0L &&
                          rv == floorl(rv) && rv < 1.0L - cv;
        if (!term) return NIL;
    }
    long double rv;
    const bool rInt = boundVal(r, rv) && rv == floorl(rv);
    if (!rInt) {
        long double av;
        if (boundVal(A, av) && av <= 0.0L) return NIL;
        addCond(2, A);  // A > 0 for the A^r factor
    } else if (hasUnboundParam(A)) {
        addCond(0, A);  // A != 0
    }
    if (hasUnboundParam(p1)) addCond(0, p1);  // p+1 != 0
    if (hasUnboundParam(q)) addCond(0, q);    // q != 0
    const Id z = mul(simplifyTree(ng(dv(B, A))), pw(X, q));
    const Id hyp = shypNode(simplifyTree(ng(r)), ratio, cpar, z);
    return dv(mul(mul(C, pw(A, r)), mul(pw(X, p1), hyp)), p1);
}
// Post-705 part 2 (round 500): exponential binomial with
// symbolic exponents, C*base^(p*x)*(A+B*base^(q*x))^r with
// C, p, A, B, q, r all x-free and base = e (exp spelling
// included) or an x-free base, any product/quotient spelling,
// through the symbolic-parameter real 2F1 node of round 499.
// A sum of two exponentials under the power factors first:
// (B1*base^(k*x)+B2*base^(l*x))^r =
// B1^r*base^(k*r*x)*(1+(B2/B1)*base^((l-k)*x))^r.
// With u = base^(q*x) and s = p/q, for p != 0:
//   F = C*A^r*base^(p*x)/(p*ln(base)) *
//       2F1(-r, s; s+1; -(B/A)*u).
// For p = 0 two real forms, chosen by the bound signs so the
// 2F1 argument stays off the [1,inf) cut wherever the
// integrand is real (t = A+B*u):
//   B > 0: F = C*B^r*u^r/(q*ln(base)*r) *
//              2F1(-r, -r; 1-r; -(A/B)/u)
//          (z < 1 iff t > 0 when A < 0; z <= 0 when A >= 0);
//   B < 0, A > 0: F = -C*t^(r+1)/(A*q*ln(base)*(r+1)) *
//              2F1(1, r+1; r+2; t/A)   (z = 1+(B/A)*u < 1).
// Late dispatch (after the algebraic binomial), so leaner
// elementary forms keep winning; this closes the Timofeev
// symbolic #500 (e^x-e^-x)^n, #506/#511 (a^(k*x)+-a^(l*x))^n,
// #516/#521 (1+-a^(m*x))^n and #529 (a+b*e^(n*x))^(r/s).
// Domain/branch: base > 0, base != 1; q != 0; bound
// resonances (q = 0, r = 0, A = 0, B = 0, c a non-positive
// integer without termination) refuse and fall back, unbound
// ones register explicit conditions (p != 0 / r != 0 /
// r+1 != 0 by branch). A^r (resp. B^r, B1^r) needs its base
// > 0 when r is not a bound integer; a bound A < 0 with
// B > 0 swaps to the factored form (A'=1, B'=A/B, q'=-q,
// p'=p+q*r) instead of refusing. The 2F1 is the real
// principal branch: z > 1 evaluates NaN, never a silent
// real part.
inline Id Engine::antiderParamExpBinomialHyp(Id f) {
    // One exponential factor: coeff*base^(k*x), coeff x-free.
    // base == 0 with isE marks e (exp spelling or e^...).
    auto parseExpFactor = [this](Id g, Id& base, bool& isE,
                                 Id& coeff, Id& k) -> bool {
        const Node gn = t[g];
        Id arg;
        if (gn.op == Op::Exp) {
            base = 0; isE = true; arg = gn.a;
        } else if (gn.op == Op::Pow && !t[gn.a].hasX) {
            base = gn.a; arg = gn.b;
            long double bv;
            isE = boundVal(base, bv) &&
                  fabsl(bv - expl(1.0L)) < 1e-18L;
            if (isE) base = 0;
        } else {
            return false;
        }
        Id c0;
        if (!linParam(arg, k, c0) || structZero(k)) return false;
        coeff = structZero(c0) ? cst(1)
                  : isE ? mk(Op::Exp, c0) : pw(base, c0);
        return true;
    };
    std::function<void(Id, int, std::vector<std::pair<Id, int>>&)>
        collect = [&](Id e, int s,
                      std::vector<std::pair<Id, int>>& fs) {
            const Node en = t[e];
            if (en.op == Op::Mul) {
                collect(en.a, s, fs); collect(en.b, s, fs);
            } else if (en.op == Op::Div) {
                collect(en.a, s, fs); collect(en.b, -s, fs);
            } else if (en.op == Op::Neg) {
                fs.push_back({cst(-1), s});
                collect(en.a, s, fs);
            } else {
                fs.push_back({e, s});
            }
        };
    // A term coeff*base^(k*x) (coeff x-free), for the inside
    // of the binomial base.
    auto parseExpTerm = [&](Id term, Id& base, bool& isE,
                            Id& coeff, Id& k) -> bool {
        std::vector<std::pair<Id, int>> fs;
        collect(term, 1, fs);
        coeff = cst(1);
        bool haveK = false;
        for (const auto& [g, s] : fs) {
            if (!t[g].hasX) {
                coeff = s > 0 ? mul(coeff, g) : dv(coeff, g);
                continue;
            }
            Id b1, c1, k1;
            bool e1;
            if (haveK || !parseExpFactor(g, b1, e1, c1, k1))
                return false;
            base = b1; isE = e1;
            k = s > 0 ? k1 : ng(k1);
            coeff = s > 0 ? mul(coeff, c1) : dv(coeff, c1);
            haveK = true;
        }
        return haveK;
    };
    Id base = 0, A = 0, B = 0, q = 0, r = 0;
    Id factorCoeff = 0, factorK = 0;  // B1, k of a two-exp sum
    bool isE = false, haveBase = false, haveBin = false;
    auto noteBase = [&](Id b1, bool e1) -> bool {
        if (!haveBase) {
            base = b1; isE = e1; haveBase = true;
            return true;
        }
        return isE == e1 && (isE || sameExpr(base, b1));
    };
    // Binomial base: A+B*base^(q*x), or a two-exponential sum.
    auto parseBase = [&](Id bn0) -> bool {
        const Node bn = t[bn0];
        if (bn.op != Op::Add && bn.op != Op::Sub) return false;
        const Id terms[2] = {bn.a, bn.b};
        const int signs[2] = {1, bn.op == Op::Sub ? -1 : 1};
        Id aTerm = 0;
        struct ExpTerm { Id coeff, k; };
        std::vector<ExpTerm> exps;
        for (int i = 0; i < 2; ++i) {
            Id term = terms[i];
            int sgn = signs[i];
            if (t[term].op == Op::Neg) {
                term = t[term].a; sgn = -sgn;
            }
            if (!t[term].hasX) {
                if (aTerm) return false;
                aTerm = sgn < 0 ? ng(term) : term;
                continue;
            }
            Id b1, coeff, k;
            bool e1;
            if (!parseExpTerm(term, b1, e1, coeff, k) ||
                !noteBase(b1, e1))
                return false;
            exps.push_back({sgn < 0 ? ng(coeff) : coeff, k});
        }
        if (aTerm && exps.size() == 1) {
            A = aTerm; B = exps[0].coeff; q = exps[0].k;
            return true;
        }
        if (!aTerm && exps.size() == 2) {
            // Factor one term; prefer a bound-positive
            // coefficient for the B1^r factor.
            int i0 = 0;
            long double v0, v1;
            const bool b0 = boundVal(exps[0].coeff, v0);
            const bool b1 = boundVal(exps[1].coeff, v1);
            if (b0 && v0 < 0.0L && b1 && v1 > 0.0L) i0 = 1;
            const ExpTerm& t0 = exps[i0];
            const ExpTerm& t1 = exps[1 - i0];
            factorCoeff = t0.coeff;
            factorK = t0.k;
            A = cst(1);
            B = dv(t1.coeff, t0.coeff);
            q = sub(t1.k, t0.k);
            return true;
        }
        return false;
    };
    std::vector<std::pair<Id, int>> fs;
    collect(f, 1, fs);
    Id C = cst(1), p = cst(0);
    for (const auto& [g, s] : fs) {
        if (!t[g].hasX) {
            C = s > 0 ? mul(C, g) : dv(C, g);
            continue;
        }
        Id b1, coeff, k;
        bool e1;
        if (parseExpFactor(g, b1, e1, coeff, k)) {
            if (!noteBase(b1, e1)) return NIL;
            p = add(p, s > 0 ? k : ng(k));
            C = s > 0 ? mul(C, coeff) : dv(C, coeff);
            continue;
        }
        Id bn0 = g, r0 = cst(1);
        const Node gn = t[g];
        if (gn.op == Op::PowI && gn.n != 0) {
            bn0 = gn.a;
            r0 = cst(static_cast<long double>(gn.n));
        } else if (gn.op == Op::Pow && !t[gn.b].hasX) {
            bn0 = gn.a;
            r0 = gn.b;
        } else if (gn.op == Op::Sqrt) {
            bn0 = gn.a;
            r0 = cst(0.5L);
        } else if (gn.op == Op::Cbrt) {
            bn0 = gn.a;
            r0 = cst(1.0L / 3.0L);
        }
        if (haveBin || !parseBase(bn0)) return NIL;
        r = s > 0 ? r0 : ng(r0);
        haveBin = true;
    }
    if (!haveBin || structZero(A) || structZero(B)) return NIL;
    if (factorCoeff) {
        if (!isC(factorCoeff, 1)) C = mul(C, pw(factorCoeff, r));
        p = add(p, mul(factorK, r));
    }
    p = simplifyTree(p);
    q = simplifyTree(q);
    long double v;
    if (boundVal(q, v) && v == 0.0L) return NIL;
    if (boundVal(A, v) && v == 0.0L) return NIL;
    if (boundVal(B, v) && v == 0.0L) return NIL;
    if (boundVal(r, v) && v == 0.0L) return NIL;
    long double rv;
    const bool rBound = boundVal(r, rv);
    const bool rInt = rBound && rv == floorl(rv);
    long double av, bv;
    bool aBound = boundVal(A, av);
    bool bBound = boundVal(B, bv);
    // Bound A < 0 with B > 0 and non-integer r: factor B*u
    // out instead of forming A^r (see header).
    if (!rInt && aBound && av < 0.0L && bBound && bv > 0.0L) {
        C = mul(C, pw(B, r));
        p = simplifyTree(add(p, mul(q, r)));
        B = dv(A, B);
        A = cst(1);
        q = ng(q);
        aBound = boundVal(A, av);
        bBound = boundVal(B, bv);
    }
    if (!isE) {
        long double basev;
        if (boundVal(base, basev) &&
            (basev <= 0.0L || basev == 1.0L))
            return NIL;
    }
    if (factorCoeff && !rInt && !isC(factorCoeff, 1)) {
        long double fv;
        if (boundVal(factorCoeff, fv) && fv <= 0.0L) return NIL;
    }
    const Id lnBase = isE ? cst(1) : simplifyTree(mk(Op::Ln, base));
    auto basePow = [&](Id k) -> Id {
        const Id e = simplifyTree(mul(k, X));
        return isE ? mk(Op::Exp, e) : pw(base, e);
    };
    // Conditions are registered only once every refusal is
    // behind us, so a refusal never leaks conditions.
    auto baseConds = [&]() {
        long double tmpv;
        if (!isE && !boundVal(base, tmpv)) {
            addCond(2, base);       // base > 0
            addCond(0, lnBase);     // ln(base) != 0
        }
        if (factorCoeff && !rInt && !isC(factorCoeff, 1) &&
            !boundVal(factorCoeff, tmpv))
            addCond(2, factorCoeff);
    };
    long double pv;
    const bool pZero = boundVal(p, pv) && pv == 0.0L;
    if (!pZero) {
        if (!rInt && aBound && av < 0.0L) return NIL;
        const Id s = simplifyTree(dv(p, q));
        const Id cpar = simplifyTree(add(s, cst(1)));
        long double cv;
        if (boundVal(cpar, cv) && cv <= 0.0L && cv == floorl(cv)) {
            const bool term = rBound && rv >= 0.0L && rInt &&
                              rv < 1.0L - cv;
            if (!term) return NIL;
        }
        baseConds();
        if (!rInt && !aBound) addCond(2, A);  // A > 0
        if (hasUnboundParam(p)) addCond(0, p);
        if (hasUnboundParam(q)) addCond(0, q);
        const Id z = mul(simplifyTree(ng(dv(B, A))), basePow(q));
        const Id hyp = shypNode(simplifyTree(ng(r)), s, cpar, z);
        Id num = mul(C, basePow(p));
        if (!isC(A, 1)) num = mul(num, pw(A, r));
        return dv(mul(num, hyp), mul(p, lnBase));
    }
    // p = 0: pick the real form by the bound signs.
    const bool formB = !(bBound && bv < 0.0L);
    if (formB) {
        if (rInt && rv > 0.0L) return NIL;  // c = 1-r pole
        baseConds();
        if (!bBound) addCond(2, B);         // B > 0
        if (!rBound) addCond(0, r);
        if (hasUnboundParam(q)) addCond(0, q);
        const Id z = mul(simplifyTree(ng(dv(A, B))),
                         basePow(ng(q)));
        const Id hyp = shypNode(simplifyTree(ng(r)),
                                simplifyTree(ng(r)),
                                simplifyTree(sub(cst(1), r)), z);
        Id num = mul(C, basePow(simplifyTree(mul(q, r))));
        if (!isC(B, 1)) num = mul(num, pw(B, r));
        return dv(mul(num, hyp), mul(mul(q, lnBase), r));
    }
    if (aBound && av < 0.0L) return NIL;
    if (rBound && rv == -1.0L) return NIL;
    const Id cpar = simplifyTree(add(r, cst(2)));
    long double cv;
    if (boundVal(cpar, cv) && cv <= 0.0L && cv == floorl(cv))
        return NIL;
    baseConds();
    if (!aBound) addCond(2, A);             // A > 0
    if (!rBound) addCond(0, simplifyTree(add(r, cst(1))));
    if (hasUnboundParam(q)) addCond(0, q);
    const Id tArg = add(A, mul(B, basePow(q)));
    const Id hyp = shypNode(cst(1),
                            simplifyTree(add(r, cst(1))), cpar,
                            dv(tArg, A));
    return dv(ng(mul(C, mul(pw(tArg, add(r, cst(1))), hyp))),
              mul(mul(A, q), mul(lnBase, add(r, cst(1)))));
}
// Post-705 part 2 (round 501): polynomial times a symbolic
// power of a quadratic, C*P(x)*Q^r with Q = A*x^2+B*x+C0,
// P a polynomial of degree <= 6 and C, A, B, C0, r all
// x-free, any product/quotient spelling, through the
// symbolic-parameter real 2F1 node of round 499. Completing
// the square, t = x+B/(2*A), Q = A*t^2+D with
// D = C0-B^2/(4*A), and P re-expanded in t: even terms use
// t^(2*j) = ((Q-D)/A)^j, reducing to cores
//   int Q^s dx = t*D^s*2F1(-s, 1/2; 3/2; -A*t^2/D),
// odd terms use w = Q, t^(2*j+1)*Q^r dx =
// (1/(2*A))*((w-D)/A)^j*w^r dw, a finite sum of w^(r+i)
// (ln|Q| at the bound resonance r+i = -1). Late dispatch
// (after the exponential binomial), so leaner elementary
// forms keep winning; this closes the Timofeev symbolic
// #193 (b1+c1*x)*(a+2*b*x+c*x^2)^n and #198, the same over
// (a+2*b*x+c*x^2)^n.
// Domain/branch: D > 0 (registered when unbound; a bound
// D <= 0 refuses and falls back -- there the 2F1 argument
// would cross the [1,inf) cut where Q > 0, and D^s would
// need a sign convention). With D > 0 the argument
// -A*t^2/D stays < 1 wherever Q > 0 (<= 0 for A > 0), so
// the real principal 2F1 is the integrand's own branch;
// Q > 0 is required wherever r is not a bound integer, as
// for the integrand itself. A != 0 and the odd-term
// resonances r+i+1 != 0 register as conditions when
// unbound; bound resonances take the ln|Q| term.
inline Id Engine::antiderParamQuadPowHyp(Id f) {
    std::vector<std::pair<Id, int>> fs;
    std::function<void(Id, int)> collect = [&](Id e, int s) {
        const Node en = t[e];
        if (en.op == Op::Mul) { collect(en.a, s); collect(en.b, s); }
        else if (en.op == Op::Div) { collect(en.a, s); collect(en.b, -s); }
        else if (en.op == Op::Neg) {
            fs.push_back({cst(-1), s});
            collect(en.a, s);
        } else {
            fs.push_back({e, s});
        }
    };
    collect(f, 1);
    Id C = cst(1), A = 0, B = 0, C0 = 0, r = 0, Qnode = 0;
    bool haveQ = false;
    std::vector<Id> polyFs;
    for (const auto& [g, s] : fs) {
        if (!t[g].hasX) {
            C = s > 0 ? mul(C, g) : dv(C, g);
            continue;
        }
        Id base = g, r0 = 0;
        const Node gn = t[g];
        if (gn.op == Op::PowI && gn.n != 0) {
            base = gn.a;
            r0 = cst(static_cast<long double>(gn.n));
        } else if (gn.op == Op::Pow && !t[gn.b].hasX) {
            base = gn.a;
            r0 = gn.b;
        } else if (gn.op == Op::Sqrt) {
            base = gn.a;
            r0 = cst(0.5L);
        } else if (gn.op == Op::Cbrt) {
            base = gn.a;
            r0 = cst(1.0L / 3.0L);
        }
        Id A1, B1, C1;
        if (r0 != 0 && quadParam(base, A1, B1, C1)) {
            if (haveQ) return NIL;
            A = A1; B = B1; C0 = C1; Qnode = base;
            r = s > 0 ? r0 : ng(r0);
            haveQ = true;
            continue;
        }
        if (s < 0) return NIL;
        std::vector<Id> pc;
        int pdeg = -1;
        if (!polyParamCoeffs(g, 6, pc, pdeg) || pdeg < 0)
            return NIL;
        polyFs.push_back(g);
    }
    if (!haveQ) return NIL;
    long double v;
    if (boundVal(A, v) && v == 0.0L) return NIL;
    if (boundVal(r, v) && v == 0.0L) return NIL;
    Id Pnode = cst(1);
    for (Id g : polyFs) Pnode = mul(Pnode, g);
    std::vector<Id> pc;
    int pdeg = -1;
    if (!polyParamCoeffs(Pnode, 6, pc, pdeg) || pdeg < 0)
        return NIL;
    const Id D = simplifyTree(
        sub(C0, dv(ipw(B, 2), mul(cst(4), A))));
    if (structZero(D)) return NIL;
    const bool dBound = boundVal(D, v);
    if (dBound && v <= 0.0L) return NIL;
    const Id h = simplifyTree(dv(B, mul(cst(2), A)));
    const Id tt = simplifyTree(add(X, h));
    // Coefficients of P in t (x = t - h).
    static const long double binom[7][7] = {
        {1, 0, 0, 0, 0, 0, 0}, {1, 1, 0, 0, 0, 0, 0},
        {1, 2, 1, 0, 0, 0, 0}, {1, 3, 3, 1, 0, 0, 0},
        {1, 4, 6, 4, 1, 0, 0}, {1, 5, 10, 10, 5, 1, 0},
        {1, 6, 15, 20, 15, 6, 1}};
    std::vector<Id> pk(static_cast<std::size_t>(pdeg) + 1,
                       cst(0));
    for (int j = 0; j <= pdeg; ++j) {
        if (structZero(pc[static_cast<std::size_t>(j)]))
            continue;
        for (int k = 0; k <= j; ++k) {
            Id term = mul(pc[static_cast<std::size_t>(j)],
                          cst(binom[j][k]));
            if (j > k)
                term = mul(term, pw(ng(h),
                                    cst(static_cast<long double>(
                                        j - k))));
            pk[static_cast<std::size_t>(k)] =
                add(pk[static_cast<std::size_t>(k)], term);
        }
    }
    for (int k = 0; k <= pdeg; ++k)
        pk[static_cast<std::size_t>(k)] =
            simplifyTree(pk[static_cast<std::size_t>(k)]);
    // Every refusal is behind us; conditions may register.
    if (hasUnboundParam(A)) addCond(0, A);  // A != 0
    if (!dBound) addCond(2, D);             // D > 0
    const Id z = mul(simplifyTree(ng(dv(A, D))), ipw(tt, 2));
    Id result = 0;
    bool have = false;
    auto addTerm = [&](Id term) {
        result = have ? add(result, term) : term;
        have = true;
    };
    for (int k = 0; k <= pdeg; ++k) {
        const Id coef = pk[static_cast<std::size_t>(k)];
        if (structZero(coef)) continue;
        const int j = k / 2;
        for (int i = 0; i <= j; ++i) {
            // ((Q-D)/A)^j expansion coefficient of Q^i.
            Id cc = mul(coef, cst(binom[j][i]));
            if (j > i)
                cc = mul(cc, pw(ng(D),
                                cst(static_cast<long double>(
                                    j - i))));
            if (j > 0)
                cc = dv(cc, pw(A, cst(static_cast<long double>(
                                           j))));
            cc = simplifyTree(cc);
            if (structZero(cc)) continue;
            if (k % 2 == 0) {
                const Id s = simplifyTree(
                    add(r, cst(static_cast<long double>(i))));
                const Id hyp = shypNode(
                    simplifyTree(ng(s)), cst(0.5L), cst(1.5L),
                    z);
                addTerm(mul(cc, mul(tt, mul(pw(D, s), hyp))));
            } else {
                cc = dv(cc, mul(cst(2), A));
                const Id e1 = simplifyTree(add(
                    r, cst(static_cast<long double>(i) + 1.0L)));
                long double ev;
                if (boundVal(e1, ev) && ev == 0.0L) {
                    addTerm(mul(cc, mk(Op::Ln,
                                       mk(Op::Abs, Qnode))));
                } else {
                    if (hasUnboundParam(e1)) addCond(0, e1);
                    addTerm(dv(mul(cc, pw(Qnode, e1)), e1));
                }
            }
        }
    }
    if (!have) return cst(0);
    return isC(C, 1) ? result : mul(C, result);
}
// Post-705 part 2 (round 502): symbolic powers of trig /
// hyperbolic atoms of one affine argument,
// C*sin(L)^p*cos(L)^q (tan/cot spellings fold into p, q) and
// the hyperbolic mirror C*sinh(L)^p*cosh(L)^q (tanh folds
// likewise), L = A*x+B, C/p/q/A/B x-free, any product/
// quotient spelling, through the symbolic-parameter real
// 2F1 node of round 499. With u = sin^2(L) (resp. sinh^2(L)),
// du = 2*sin(L)*cos(L)*A dx (resp. 2*sinh(L)*cosh(L)*A dx)
// and cos^2 = 1-u (resp. cosh^2 = 1+u), the integral is the
// incomplete beta core
//   (C/A) * u^((p+1)/2)/(p+1)
//     * 2F1((p+1)/2, (1-q)/2; (p+3)/2; u)     (trig)
//   (C/A) * u^((p+1)/2)/(p+1)
//     * 2F1((p+1)/2, (1-q)/2; (p+3)/2; -u)    (hyperbolic)
// (formula checked against mpmath at 30 digits before
// coding). Late dispatch (after the quadratic power), so
// leaner elementary forms keep winning; this closes the
// Timofeev symbolic #352 sin^(2m)*cos^(2m).
// Domain/branch: the u-form differentiates back to the
// integrand where sin(L) >= 0 and cos(L) >= 0 (resp.
// sinh(L) >= 0; cosh > 0 always) -- for non-integer p, q
// that is also where the integrand itself is real. Those
// conditions register explicitly. When p and q are both
// bound and at least one is an integer (trig; hyperbolic:
// p bound integer with q bound) the integrand is real on a
// larger set where the u-form's derivative has the wrong
// sign, so the rule refuses and the elementary/quadrature
// routes keep answering. A != 0 and p+1 != 0 register when
// unbound; a bound p = -1 or bound 2F1 c-pole p in
// {-3,-5,...} swaps to the cos^2(L) form
//   -(C/A) * (cos^2 L)^((q+1)/2)/(q+1)
//     * 2F1((q+1)/2, (1-p)/2; (q+3)/2; cos^2 L)
// in the trig case (refuses hyperbolic / both-bad), and a
// bound A = 0 refuses.
inline Id Engine::antiderParamTrigPowHyp(Id f) {
    std::vector<std::pair<Id, int>> fs;
    std::function<void(Id, int)> collect = [&](Id e, int s) {
        const Node en = t[e];
        if (en.op == Op::Mul) { collect(en.a, s); collect(en.b, s); }
        else if (en.op == Op::Div) { collect(en.a, s); collect(en.b, -s); }
        else if (en.op == Op::Neg) {
            fs.push_back({cst(-1), s});
            collect(en.a, s);
        } else {
            fs.push_back({e, s});
        }
    };
    collect(f, 1);
    Id C = cst(1), L = 0, p = cst(0), q = cst(0);
    bool haveAtom = false, hyperbolic = false;
    for (const auto& [g, s] : fs) {
        if (!t[g].hasX) {
            C = s > 0 ? mul(C, g) : dv(C, g);
            continue;
        }
        Id base = g, e = cst(1);
        const Node gn = t[g];
        if (gn.op == Op::PowI && gn.n != 0) {
            base = gn.a;
            e = cst(static_cast<long double>(gn.n));
        } else if (gn.op == Op::Pow && !t[gn.b].hasX) {
            base = gn.a;
            e = gn.b;
        } else if (gn.op == Op::Sqrt) {
            base = gn.a;
            e = cst(0.5L);
        } else if (gn.op == Op::Cbrt) {
            base = gn.a;
            e = cst(1.0L / 3.0L);
        }
        const Node bn = t[base];
        const bool isTrig = bn.op == Op::Sin || bn.op == Op::Cos ||
                            bn.op == Op::Tan;
        const bool isHyp = bn.op == Op::Sinh || bn.op == Op::Cosh ||
                           bn.op == Op::Tanh;
        if (!isTrig && !isHyp) return NIL;
        if (!haveAtom) {
            haveAtom = true;
            hyperbolic = isHyp;
            L = bn.a;
        } else if (hyperbolic != isHyp || !sameExpr(L, bn.a)) {
            return NIL;
        }
        const Id se = s > 0 ? e : ng(e);
        if (bn.op == Op::Sin || bn.op == Op::Sinh)
            p = add(p, se);
        else if (bn.op == Op::Cos || bn.op == Op::Cosh)
            q = add(q, se);
        else {  // Tan / Tanh: sin^p * cos^-p shape
            p = add(p, se);
            q = sub(q, se);
        }
    }
    if (!haveAtom) return NIL;
    p = simplifyTree(p);
    q = simplifyTree(q);
    Id A, B;
    if (!linParam(L, A, B)) return NIL;
    long double v;
    if (boundVal(A, v) && v == 0.0L) return NIL;
    // Bound-integer sign guard (see domain note above).
    long double pv = 0, qv = 0;
    const bool pBound = boundVal(p, pv), qBound = boundVal(q, qv);
    auto isInt = [](long double w) {
        return std::isfinite(w) && fabsl(w - roundl(w)) <= 1e-12L;
    };
    if (hyperbolic) {
        if (pBound && qBound && isInt(pv)) return NIL;
    } else if (pBound && qBound && (isInt(pv) || isInt(qv))) {
        return NIL;
    }
    // Primary exponent r (the u = sin^2/sinh^2 side) must
    // avoid the bound resonance r = -1 and bound c-poles
    // r in {-3,-5,...}; trig may swap sides.
    auto badPrimary = [&](bool bound, long double w) {
        return bound && isInt(w) && w <= -1.0L &&
               (static_cast<long long>(roundl(w)) % 2 != 0);
    };
    bool swapped = false;
    if (badPrimary(pBound, pv)) {
        if (hyperbolic || badPrimary(qBound, qv)) return NIL;
        swapped = true;
    }
    const Id r = swapped ? q : p;
    const Id s2 = swapped ? p : q;
    // Every refusal is behind us; conditions may register.
    if (hasUnboundParam(A)) addCond(0, A);  // A != 0
    const Id rp1 = simplifyTree(add(r, cst(1)));
    if (hasUnboundParam(rp1)) addCond(0, rp1);  // r+1 != 0
    // The sin/cos >= 0 (resp. sinh >= 0) domain is documented
    // above but not registered as a condition: conditions are
    // parameter conditions, and an x-dependent sign assertion
    // would poison signClass for the rest of the expression.
    const Id atom1 = mk(hyperbolic ? Op::Sinh : Op::Sin, L);
    const Id atom2 = mk(hyperbolic ? Op::Cosh : Op::Cos, L);
    const Id uBase = swapped ? atom2 : atom1;
    const Id u = ipw(uBase, 2);
    const Id half = cst(0.5L);
    const Id hyp = shypNode(
        simplifyTree(mul(half, rp1)),
        simplifyTree(mul(half, sub(cst(1), s2))),
        simplifyTree(mul(half, add(r, cst(3)))),
        hyperbolic ? ng(u) : u);
    Id result = dv(mul(pw(u, simplifyTree(mul(half, rp1))), hyp),
                   mul(A, rp1));
    if (swapped) result = ng(result);
    return isC(C, 1) ? result : mul(C, result);
}
// Post-705 part 2 (round 503): symbolic-coefficient version of
// the round-491 family, C*atan(L)/M with L = a*x+b and
// M = c*x+d affine with x-free (possibly symbolic) a, b, c, d
// and C, in any product/quotient spelling. With u = M,
// L = p*u+q (p = a/c, q = b-a*d/c),
//   int atan(L)/M dx
//     = (1/c) * (atan(q)*ln|u| - Im Li2(p*u/(i-q))),
// the Li2 argument alpha*u + i*beta*u with
// alpha = -p*q/(1+q^2), beta = -p/(1+q^2) on a ray through
// the origin; for p != 0 it never meets the Li2 cut [1,+inf)
// for u != 0, so no branch correction is needed on either
// side of the pole M = 0 (round 491). The formula also holds
// at q = 0 and p = 0, but a bound q = 0 (L proportional to
// M) refuses so the leaner Ti2/Clausen form keeps winning,
// and a bound c = 0 refuses (M constant: plain atan form).
// c != 0 registers when unbound. Late dispatch, so leaner
// elementary forms keep winning; this closes the Timofeev
// symbolic #698 atan(x-a)/(x+a).
inline Id Engine::antiderParamAtanLinOverLin(Id f) {
    Id C = cst(1), L = 0, M = 0;
    bool haveAtan = false, haveM = false;
    std::function<bool(Id, int, int)> collect =
        [&](Id g, int e, int depth) -> bool {
        if (depth > 40 || e == 0) return false;
        const Node gn = t[g];
        if (!gn.hasX) {
            if (gn.hasY) return false;
            C = mul(C, ipw(g, e));
            return true;
        }
        switch (gn.op) {
            case Op::Neg:
                if (e % 2 != 0) C = ng(C);
                return collect(gn.a, e, depth + 1);
            case Op::Mul:
                return collect(gn.a, e, depth + 1) &&
                       collect(gn.b, e, depth + 1);
            case Op::Div:
                return collect(gn.a, e, depth + 1) &&
                       collect(gn.b, -e, depth + 1);
            case Op::PowI:
                return collect(gn.a, e * gn.n, depth + 1);
            case Op::Pow: {
                long double ev;
                if (!boundVal(gn.b, ev) || ev != roundl(ev) ||
                    fabsl(ev) > 8.0L)
                    return false;
                return collect(gn.a,
                               e * static_cast<int>(roundl(ev)),
                               depth + 1);
            }
            case Op::Atan:
                if (e != 1 || haveAtan) return false;
                L = gn.a;
                haveAtan = true;
                return true;
            default:
                if (e != -1 || haveM) return false;
                M = g;
                haveM = true;
                return true;
        }
    };
    if (!collect(f, 1, 0) || !haveAtan || !haveM) return NIL;
    Id a, b, c, d;
    if (!linParam(L, a, b) || !linParam(M, c, d)) return NIL;
    long double v;
    if (boundVal(c, v) && v == 0.0L) return NIL;
    const Id p = simplifyTree(dv(a, c));
    const Id q = simplifyTree(sub(b, dv(mul(a, d), c)));
    if (isC(q, 0)) return NIL;  // proportional: Ti2 territory
    if (boundVal(q, v) && v == 0.0L) return NIL;
    // Every refusal is behind us; conditions may register.
    if (hasUnboundParam(c)) addCond(0, c);  // c != 0
    const Id den = simplifyTree(add(cst(1), ipw(q, 2)));
    const Id alpha = simplifyTree(dv(ng(mul(p, q)), den));
    const Id beta = simplifyTree(dv(ng(p), den));
    const Id core = sub(mul(mk(Op::Atan, q), lnAbs(M)),
                        cdilogNode(mul(alpha, M), mul(beta, M), 2));
    return dv(mul(C, core), c);
}
// Post-705 part 2 (round 504): tan/cot times a fractional
// power of a trig binomial, C*tan(L)*(A+B*tan(L)^2)^r,
// C*cot(L)*(A+B*cot(L)^2)^r, C*cot(L)*(A+B*csc(L)^2)^r,
// C*tan(L)*(A+B*sec(L)^2)^r, C*tan(L)*(A+B*cos(L)^n)^r and
// C*cot(L)*(A+B*sin(L)^n)^r, L affine and C, A, B, r, n
// x-free, any product/quotient spelling (sin/cos and cos/sin
// fold into tan/cot), through the symbolic-parameter real
// 2F1 node of round 499. The first four reduce with
// w = cos^2(L) or sin^2(L) to K*w^(-1-r)*(alpha+beta*w)^r dw
// (K = -+C/(2*slope); alpha = B, beta = A-B for the tan^2 /
// cot^2 shapes, beta = A for csc^2 / sec^2); the last two
// with s = cos(L)^n or sin(L)^n to -+C/(slope*n) times
// J = int s^-1*(A+B*s)^r ds = -W(B, A, r, 1/s), where
// W(alpha, beta, r, w) = int w^(-1-r)*(alpha+beta*w)^r dw
// has two real forms (both checked against mpmath at 30
// digits before coding):
//   alpha > 0: w^-r*alpha^r/(-r) *
//              2F1(-r, -r; 1-r; -(beta/alpha)*w),
//     argument < 1 exactly where alpha+beta*w > 0;
//   alpha < 0 < beta: (alpha+beta*w)^(r+1) /
//              ((r+1)*beta*w^(r+1)) *
//              2F1(1, r+1; r+2; (alpha+beta*w)/(beta*w)),
//     argument < 1 for all w > 0.
// Late dispatch (after round 503), so leaner elementary
// forms keep winning; this closes the Timofeev symbolic
// #442 tan/(a^3+b^3*tan^2)^(1/3), #444/#445
// cot/(a^4+-b^4*csc^2)^(1/4) and #448
// tan/(a^3-b^3*cos^n)^(4/3).
// Domain/branch: alpha+beta*w > 0 (resp. A+B*s > 0) wherever
// r is not a bound integer, as for the integrand itself;
// w > 0 is sin/cos != 0. Bound integer r (and bound integer
// n in the s shapes, where the integrand is real on a larger
// set than the s-form differentiates back on) refuses and
// falls back; unbound resonances register explicit
// conditions (slope != 0, n != 0, r != 0 resp. r+1 != 0,
// alpha > 0 or alpha/beta != 0 by form). A provably
// non-positive alpha without a provably positive beta
// refuses instead of registering an impossible condition.
inline Id Engine::antiderParamTrigBinomialHyp(Id f) {
    std::vector<std::pair<Id, int>> fs;
    std::function<void(Id, int)> collect = [&](Id e, int s) {
        const Node en = t[e];
        if (en.op == Op::Mul) { collect(en.a, s); collect(en.b, s); }
        else if (en.op == Op::Div) { collect(en.a, s); collect(en.b, -s); }
        else if (en.op == Op::Neg) {
            fs.push_back({cst(-1), s});
            collect(en.a, s);
        } else {
            fs.push_back({e, s});
        }
    };
    collect(f, 1);
    // Power spelling of a factor: base and x-free exponent.
    auto powerOf = [this](Id g, Id& base, Id& e) {
        const Node gn = t[g];
        base = g; e = cst(1);
        if (gn.op == Op::PowI && gn.n != 0) {
            base = gn.a;
            e = cst(static_cast<long double>(gn.n));
        } else if (gn.op == Op::Pow && !t[gn.b].hasX) {
            base = gn.a; e = gn.b;
        } else if (gn.op == Op::Sqrt) {
            base = gn.a; e = cst(0.5L);
        } else if (gn.op == Op::Cbrt) {
            base = gn.a; e = cst(1.0L / 3.0L);
        }
    };
    // A binomial term coeff*atom(L)^e (atom sin/cos/tan),
    // spellings like (1/sin(L))^2 included.
    std::function<bool(Id, Id&, Op&, Id&, Id&)> parseTrigTerm =
        [&](Id term, Id& coeff, Op& atom, Id& L, Id& e) -> bool {
        std::vector<std::pair<Id, int>> tfs;
        std::function<void(Id, int)> tcollect =
            [&](Id g, int s) {
                const Node gn = t[g];
                if (gn.op == Op::Mul) {
                    tcollect(gn.a, s); tcollect(gn.b, s);
                } else if (gn.op == Op::Div) {
                    tcollect(gn.a, s); tcollect(gn.b, -s);
                } else if (gn.op == Op::Neg) {
                    tfs.push_back({cst(-1), s});
                    tcollect(gn.a, s);
                } else {
                    tfs.push_back({g, s});
                }
            };
        tcollect(term, 1);
        coeff = cst(1);
        bool haveAtom = false;
        for (const auto& [g, s] : tfs) {
            if (!t[g].hasX) {
                coeff = s > 0 ? mul(coeff, g) : dv(coeff, g);
                continue;
            }
            Id base, e0;
            powerOf(g, base, e0);
            int flip = 1;
            if (t[base].op == Op::Div) {
                if (t[t[base].a].hasX) return false;
                coeff = mul(coeff, pw(t[base].a, e0));
                base = t[base].b;
                flip = -1;
            }
            const Node bn = t[base];
            if (bn.op != Op::Sin && bn.op != Op::Cos &&
                bn.op != Op::Tan)
                return false;
            if (haveAtom) return false;
            haveAtom = true;
            atom = bn.op;
            L = bn.a;
            e = simplifyTree(mul(cst(static_cast<long double>(
                                     s * flip)), e0));
        }
        return haveAtom;
    };
    Id C = cst(1), L = 0, A = 0, B = 0, r = 0, nExp = 0;
    long double pExp = 0, qExp = 0;  // sin / cos exponents
    bool haveOut = false, haveBin = false;
    int gKind = -1;  // 0 tan^2, 1 cot^2, 2 csc^2, 3 sec^2,
                     // 4 cos^n, 5 sin^n
    for (const auto& [g, s] : fs) {
        if (!t[g].hasX) {
            C = s > 0 ? mul(C, g) : dv(C, g);
            continue;
        }
        Id base, e0;
        powerOf(g, base, e0);
        const Node bn = t[base];
        if (bn.op == Op::Add || bn.op == Op::Sub) {
            if (haveBin) return NIL;
            const Id terms[2] = {bn.a, bn.b};
            const int signs[2] = {1, bn.op == Op::Sub ? -1 : 1};
            bool haveA = false, haveB = false;
            for (int i = 0; i < 2; ++i) {
                Id term = terms[i];
                int sgn = signs[i];
                if (t[term].op == Op::Neg) {
                    term = t[term].a; sgn = -sgn;
                }
                if (!t[term].hasX) {
                    if (haveA) return NIL;
                    A = sgn < 0 ? ng(term) : term;
                    haveA = true;
                    continue;
                }
                if (haveB) return NIL;
                Id coeff, L2, e2;
                Op atom;
                if (!parseTrigTerm(term, coeff, atom, L2, e2))
                    return NIL;
                if (haveOut && !sameExpr(L, L2)) return NIL;
                L = L2;
                B = sgn < 0 ? ng(coeff) : coeff;
                long double ev;
                const bool eBound = boundVal(e2, ev);
                if (atom == Op::Tan && eBound && ev == 2.0L)
                    gKind = 0;
                else if (atom == Op::Tan && eBound && ev == -2.0L)
                    gKind = 1;
                else if (atom == Op::Sin && eBound && ev == -2.0L)
                    gKind = 2;
                else if (atom == Op::Cos && eBound && ev == -2.0L)
                    gKind = 3;
                else if (atom == Op::Cos) {
                    gKind = 4; nExp = e2;
                } else if (atom == Op::Sin) {
                    gKind = 5; nExp = e2;
                } else {
                    return NIL;
                }
                haveB = true;
            }
            if (!haveA || !haveB) return NIL;
            r = s > 0 ? e0 : ng(e0);
            haveBin = true;
            continue;
        }
        // Outside trig atom with a bound exponent.
        if (bn.op != Op::Sin && bn.op != Op::Cos &&
            bn.op != Op::Tan)
            return NIL;
        long double ev;
        if (!boundVal(e0, ev)) return NIL;
        if (haveBin && !sameExpr(L, bn.a)) return NIL;
        if (haveOut && !sameExpr(L, bn.a)) return NIL;
        L = bn.a;
        haveOut = true;
        const long double se = s > 0 ? ev : -ev;
        if (bn.op == Op::Sin) pExp += se;
        else if (bn.op == Op::Cos) qExp += se;
        else { pExp += se; qExp -= se; }
    }
    if (!haveBin || !haveOut) return NIL;
    const bool tanOut = pExp == 1.0L && qExp == -1.0L;
    const bool cotOut = pExp == -1.0L && qExp == 1.0L;
    const bool wForm = (gKind == 0 && tanOut) ||
                       (gKind == 1 && cotOut) ||
                       (gKind == 2 && cotOut) ||
                       (gKind == 3 && tanOut);
    const bool sForm = (gKind == 4 && tanOut) ||
                       (gKind == 5 && cotOut);
    if (!wForm && !sForm) return NIL;
    A = simplifyTree(A);
    B = simplifyTree(B);
    r = simplifyTree(r);
    if (structZero(A) || structZero(B)) return NIL;
    long double v;
    if (boundVal(A, v) && v == 0.0L) return NIL;
    if (boundVal(B, v) && v == 0.0L) return NIL;
    auto isInt = [](long double w) {
        return std::isfinite(w) && fabsl(w - roundl(w)) <= 1e-12L;
    };
    if (boundVal(r, v) && isInt(v)) return NIL;
    Id slope, intercept;
    if (!linParam(L, slope, intercept)) return NIL;
    if (boundVal(slope, v) && v == 0.0L) return NIL;
    if (sForm && boundVal(nExp, v) && isInt(v)) return NIL;
    // Core W(alpha, beta, r, w) as in the header.
    const Id alpha = B;
    const Id beta = wForm && (gKind == 0 || gKind == 1)
                        ? simplifyTree(sub(A, B))
                        : A;
    if (boundVal(beta, v) && v == 0.0L) return NIL;
    const bool formB = signOf(alpha) < 0 && signOf(beta) == 1;
    if (!formB && signOf(alpha) < 0) return NIL;
    // Every refusal is behind us; conditions may register.
    if (hasUnboundParam(slope)) addCond(0, slope);
    if (sForm && hasUnboundParam(nExp)) addCond(0, nExp);
    Id wNode;
    if (wForm) {
        const Op atom = (gKind == 0 || gKind == 3) ? Op::Cos
                                                    : Op::Sin;
        wNode = ipw(mk(atom, L), 2);
    } else {
        const Op atom = gKind == 4 ? Op::Cos : Op::Sin;
        wNode = dv(cst(1), pw(mk(atom, L), nExp));
    }
    Id W;
    if (formB) {
        if (hasUnboundParam(alpha)) addCond(0, alpha);
        if (hasUnboundParam(beta)) addCond(0, beta);
        const Id rp1 = simplifyTree(add(r, cst(1)));
        if (hasUnboundParam(rp1)) addCond(0, rp1);
        const Id lin = add(alpha, mul(beta, wNode));
        const Id hyp = shypNode(
            cst(1), rp1, simplifyTree(add(r, cst(2))),
            dv(lin, mul(beta, wNode)));
        W = dv(mul(pw(lin, rp1), hyp),
               mul(mul(rp1, beta), pw(wNode, rp1)));
    } else {
        if (signOf(alpha) == 1) {  // provably >= 0
            if (hasUnboundParam(alpha)) addCond(0, alpha);
        } else if (hasUnboundParam(alpha)) {
            addCond(2, alpha);  // alpha > 0
        }
        if (hasUnboundParam(r)) addCond(0, r);
        const Id hyp = shypNode(
            simplifyTree(ng(r)), simplifyTree(ng(r)),
            simplifyTree(sub(cst(1), r)),
            mul(simplifyTree(ng(dv(beta, alpha))), wNode));
        W = dv(mul(pw(wNode, simplifyTree(ng(r))),
                   mul(pw(alpha, r), hyp)),
               ng(r));
    }
    if (wForm) {
        const long double kSign =
            (gKind == 0 || gKind == 3) ? -2.0L : 2.0L;
        return dv(mul(C, W), mul(cst(kSign), slope));
    }
    const long double kSign = gKind == 4 ? 1.0L : -1.0L;
    // -+C/(slope*n) * J with J = -W: tan/cos^n takes the
    // upper sign of the header, cot/sin^n the lower.
    return dv(mul(C, W),
              mul(cst(kSign), mul(slope, nExp)));
}
// Post-705 part 2 (round 505): palindromic quartic under a
// square root, with symbolic coefficients,
//   C*(s^2-x^2)/((x^2+2*a*s*x+s^2)*
//     sqrt(x^4+2*a*s*x^3+2*b*s^2*x^2+2*a*s^3*x+s^4)),
// s > 0, a, b, C x-free, in any product/quotient spelling and
// with any x-free leading coefficients on the three polynomial
// factors (the relations between their coefficients are what
// is matched, via polyParamCoeffs). With y = x/s and
// u = ((1-y)/(1+y))^2 the integral is (C/s)*sqrt(2)*J(u),
//   J = int du/((a-1)*u-(a+1))/sqrt(A*u^2+B*u+D),
//   A = 1+b-2*a, B = 6-2*b, D = 1+b+2*a,
// and w = 1/((a-1)*u-(a+1)) turns J into
// -sign((a-1)*w) * int dw/sqrt(4*(b-1)*w^2
//     -4*(a^2-a-b+1)*w+A); the sign is absorbed by the
// conjugate log argument (their product is x-free) resp. by
// atan being odd, giving the three real forms below by the
// sign of b-1 (all checked against mpmath at 40 digits
// before coding). This closes the Timofeev symbolic #327.
// Domain/branch: where the integrand is real (quartic >= 0,
// quadratic factor != 0; u >= 0 and sqrt(A*u^2+B*u+D) is the
// same real root, (1+y)^2*sqrt(quartic)/sqrt(2) up to the
// s scaling). Bound a = 1 (b != 1) refuses and falls back;
// unbound a registers a-1 != 0. The b branch is chosen by a
// bound/provable sign of b-1; unknown sign takes the log
// form under the registered condition b-1 > 0, as in the
// earlier branch families. s^2 > 0 and the quartic leading
// coefficient > 0 likewise register when unbound and refuse
// when bound non-positive. Late dispatch (after round 504).
inline Id Engine::antiderParamPalindromicQuartic(Id f) {
    std::vector<std::pair<Id, int>> fs;
    std::function<void(Id, int)> collect = [&](Id e, int sgn) {
        const Node en = t[e];
        if (en.op == Op::Mul) { collect(en.a, sgn); collect(en.b, sgn); }
        else if (en.op == Op::Div) { collect(en.a, sgn); collect(en.b, -sgn); }
        else if (en.op == Op::Neg) {
            fs.push_back({cst(-1), sgn});
            collect(en.a, sgn);
        } else {
            fs.push_back({e, sgn});
        }
    };
    collect(f, 1);
    Id C = cst(1), P = 0, Dd = 0, Q = 0;
    for (const auto& [g, sgn] : fs) {
        if (!t[g].hasX) {
            C = sgn > 0 ? mul(C, g) : dv(C, g);
            continue;
        }
        const Node gn = t[g];
        // sqrt(Q) in the denominator, any spelling.
        Id qarg = 0;
        if (sgn < 0 && gn.op == Op::Sqrt) qarg = gn.a;
        else if (gn.op == Op::Pow && isC(gn.b, -0.5L) && sgn > 0)
            qarg = gn.a;
        else if (gn.op == Op::Pow && isC(gn.b, 0.5L) && sgn < 0)
            qarg = gn.a;
        if (qarg) {
            if (Q) return NIL;
            Q = qarg;
            continue;
        }
        // Numerator/denominator polynomial factors accumulate
        // as products ((1-x)*(1+x) reads as 1-x^2); a bare
        // inverse power reads as a denominator factor. The
        // degree checks below refuse anything wider.
        if (gn.op == Op::PowI && gn.n == -1 && sgn > 0) {
            Dd = Dd ? mul(Dd, gn.a) : gn.a;
            continue;
        }
        const Id gg = (gn.op == Op::PowI && gn.n == 1) ? gn.a : g;
        if (sgn > 0) { P = P ? mul(P, gg) : gg; continue; }
        Dd = Dd ? mul(Dd, gg) : gg;
    }
    if (!P || !Dd || !Q) return NIL;
    std::vector<Id> pc, dc, qc;
    int pdeg = -1, ddeg = -1, qdeg = -1;
    if (!polyParamCoeffs(P, 2, pc, pdeg) || pdeg != 2) return NIL;
    if (!polyParamCoeffs(Dd, 2, dc, ddeg) || ddeg != 2) return NIL;
    if (!polyParamCoeffs(Q, 4, qc, qdeg) || qdeg != 4) return NIL;
    auto isZeroExpr = [this](Id e) {
        const Id s = simplifyTree(expandPoly(e));
        return isC(s, 0) || structZero(s);
    };
    long double v;
    if (isZeroExpr(pc[2]) || isZeroExpr(dc[2]) || isZeroExpr(qc[4]))
        return NIL;
    if (!isZeroExpr(pc[1])) return NIL;
    const Id s2 = simplifyTree(dv(dc[0], dc[2]));       // s^2
    const Id as = simplifyTree(dv(dc[1], mul(cst(2), dc[2])));  // a*s
    if (!isZeroExpr(add(pc[0], mul(pc[2], s2)))) return NIL;
    if (!isZeroExpr(sub(qc[3], mul(mul(cst(2), as), qc[4]))))
        return NIL;
    if (!isZeroExpr(sub(qc[1],
                        mul(mul(mul(cst(2), as), s2), qc[4]))))
        return NIL;
    if (!isZeroExpr(sub(qc[0], mul(ipw(s2, 2), qc[4])))) return NIL;
    // Sign guards: bound non-positive refuses, unknown
    // registers (conditions only after every refusal).
    const int s2Sign = signOf(s2), q4Sign = signOf(qc[4]);
    if (s2Sign == 0 || s2Sign == -1) return NIL;
    if (q4Sign == 0 || q4Sign == -1) return NIL;
    const Id s = mk(Op::Sqrt, s2);
    const Id a = simplifyTree(dv(as, s));
    const Id b = simplifyTree(
        dv(qc[2], mul(mul(cst(2), s2), qc[4])));
    const Id bm1 = simplifyTree(sub(b, cst(1)));
    const bool bIsOne = isZeroExpr(bm1) ||
                        (boundVal(b, v) && v == 1.0L);
    const int bm1Sign = signOf(bm1);
    if (!bIsOne && boundVal(a, v) && v == 1.0L) return NIL;
    if (bIsOne && boundVal(a, v) && v == 0.0L) return NIL;
    // Every refusal is behind us; conditions may register.
    if (s2Sign == 2 && hasUnboundParam(s2)) addCond(2, s2);
    if (q4Sign == 2 && hasUnboundParam(qc[4])) addCond(2, qc[4]);
    const Id y = dv(X, s);
    const Id u = ipw(dv(sub(cst(1), y), add(cst(1), y)), 2);
    const Id Aq = simplifyTree(sub(add(cst(1), b), mul(cst(2), a)));
    const Id Bq = simplifyTree(sub(cst(6), mul(cst(2), b)));
    const Id Dq = simplifyTree(add(add(cst(1), b), mul(cst(2), a)));
    const Id Qu = add(add(mul(Aq, ipw(u, 2)), mul(Bq, u)), Dq);
    const Id alpha = simplifyTree(sub(a, cst(1)));
    const Id w = dv(cst(1), sub(mul(alpha, u), add(a, cst(1))));
    const Id core = simplifyTree(
        sub(add(ipw(a, 2), cst(1)), add(a, b)));  // a^2-a-b+1
    Id J;
    if (bIsOne) {
        if (hasUnboundParam(a)) addCond(0, a);  // a != 0
        J = dv(mul(w, mk(Op::Sqrt, Qu)), mul(cst(2), a));
    } else if (bm1Sign == -1) {
        if (hasUnboundParam(alpha)) addCond(0, alpha);
        const Id omb = simplifyTree(sub(cst(1), b));
        const Id somb = mk(Op::Sqrt, omb);
        const Id arg = dv(
            sub(ng(mul(mul(cst(2), omb), w)), core),
            mul(mul(somb, alpha), mul(w, mk(Op::Sqrt, Qu))));
        J = dv(mk(Op::Atan, arg), mul(cst(2), somb));
    } else {
        if (hasUnboundParam(alpha)) addCond(0, alpha);
        if (bm1Sign == 2 && hasUnboundParam(bm1)) addCond(2, bm1);
        const Id sbm1 = mk(Op::Sqrt, bm1);
        const Id arg = add(
            sub(mul(mul(cst(2), bm1), w), core),
            mul(mul(sbm1, alpha), mul(w, mk(Op::Sqrt, Qu))));
        J = ng(dv(lnAbs(arg), mul(cst(2), sbm1)));
    }
    const Id overall = dv(mul(C, ng(pc[2])),
                          mul(mul(dc[2], mk(Op::Sqrt, qc[4])), s));
    return mul(overall, mul(mk(Op::Sqrt, cst(2)), J));
}
// Post-705 part 2 (round 506): log power with symbolic exponent
// times a derivative factor, C*(ln U)^n*R with R/U' x-free
// (C, n x-free, any product/quotient spelling), through the
// complex lower incomplete gamma node Op::CGammaInc. With
// u = U the integral is C*(R/U')*int (ln u)^n du and
//   int (ln u)^n du = -e^(-i pi n) gamma(n+1, -ln u),
// the gamma on its principal branch (argument -ln u < 0 from
// above when u > 1); the phase makes the combination real
// where the integrand is real. Written out:
//   F = -C*(R/U')*(cos(pi n) Re gamma(n+1,-ln U)
//                   + sin(pi n) Im gamma(n+1,-ln U)).
// This closes the Timofeev symbolic #632 ln(ln x)^n/x
// (U = ln x, R = U' = 1/x) and ln(x)^n (U = x, R = 1).
// Domain/branch: ln U > 0 (U > 1) for non-integer n, as in the
// integrand itself (documented, no x-dependent condition, as
// in round 502); n+1 > 0 registers when unbound and unknown,
// a bound n <= -1 refuses (gamma pole / outside the branch),
// and a bound integer n >= 0 refuses so the leaner elementary
// polynomial-in-ln forms keep winning. R/U' must simplify to
// an x-free ratio (simplifyRat); anything else refuses.
inline Id Engine::antiderParamLogPowGamma(Id f) {
    std::vector<std::pair<Id, int>> fs;
    std::function<void(Id, int)> collect = [&](Id e, int sgn) {
        const Node en = t[e];
        if (en.op == Op::Mul) { collect(en.a, sgn); collect(en.b, sgn); }
        else if (en.op == Op::Div) { collect(en.a, sgn); collect(en.b, -sgn); }
        else if (en.op == Op::Neg) {
            fs.push_back({cst(-1), sgn});
            collect(en.a, sgn);
        } else {
            fs.push_back({e, sgn});
        }
    };
    collect(f, 1);
    Id C = cst(1), U = 0, n = 0, R = cst(1);
    bool haveR = false, haveLog = false;  // U may be X itself (Id 0)
    for (const auto& [g, sgn] : fs) {
        if (!t[g].hasX) {
            C = sgn > 0 ? mul(C, g) : dv(C, g);
            continue;
        }
        const Node gn = t[g];
        Id u0 = 0, n0 = 0;
        bool isLog = false;
        if (sgn > 0 && gn.op == Op::Pow && t[gn.a].op == Op::Ln &&
            !t[gn.b].hasX) {
            u0 = t[gn.a].a;
            n0 = gn.b;
            isLog = true;
        } else if (sgn > 0 && gn.op == Op::PowI &&
                   t[gn.a].op == Op::Ln) {
            u0 = t[gn.a].a;
            n0 = cst(static_cast<long double>(gn.n));
            isLog = true;
        }
        if (isLog) {
            if (haveLog) return NIL;
            haveLog = true;
            U = u0;
            n = n0;
            continue;
        }
        R = sgn > 0 ? mul(R, g) : dv(R, g);
        haveR = true;
    }
    if (!haveLog || !t[U].hasX) return NIL;
    if (scanOp(U, Op::Abs) || scanOp(U, Op::Max) ||
        scanOp(U, Op::Min) || scanOp(U, Op::Int) ||
        scanOp(U, Op::Pw))
        return NIL;
    long double nv;
    if (boundVal(n, nv)) {
        if (!std::isfinite(nv) || nv <= -1.0L) return NIL;
        if (nv == floorl(nv)) return NIL;  // elementary form wins
    }
    const Id np1 = simplifyTree(add(n, cst(1)));
    const int np1Sign = signOf(np1);
    if (np1Sign == 0 || np1Sign == -1) return NIL;
    const Id dU = diff(U);
    if (!t[dU].hasX && structZero(dU)) return NIL;
    if (containsInt(dU) || (haveR && containsInt(R))) return NIL;
    const Id ratio = simplifyTree(simplifyRat(dv(R, dU)));
    if (t[ratio].hasX || containsInt(ratio) || structZero(ratio))
        return NIL;
    // Every refusal is behind us; conditions may register.
    if (np1Sign == 2 && hasUnboundParam(np1)) addCond(2, np1);
    const Id z = ng(mk(Op::Ln, U));
    const Id gr = cgammaincNode(np1, z, 1);
    const Id gi = cgammaincNode(np1, z, 2);
    const long double pi = std::numbers::pi_v<long double>;
    const Id pin = mul(cst(pi), n);
    const Id core = ng(add(mul(mk(Op::Cos, pin), gr),
                           mul(mk(Op::Sin, pin), gi)));
    return mul(mul(C, ratio), core);
}
// Post-705 part 2 (round 507): the atan binomial-root family
//   C / ((A + B*u^(2n)) * sqrt(H - k*u^2)),
// u = slope*x+intercept affine, A, B, C, k, n x-free, and
// H = beta*(alpha*(A2 + B2*u^(2n)))^(1/n) with (A2, B2)
// proportional to (A, B) (alpha, beta x-free, either may be
// absent), in any product/quotient spelling. With
// w = sqrt(k)*u/sqrt(H - k*u^2) one has 1+w^2 = H/(H-k*u^2)
// and H - u*H'/2 = H*A/(A+B*u^(2n)) (the logarithmic
// derivative of H is (1/n) times that of A+B*u^(2n), whatever
// alpha and beta are), so
//   d/du atan(w) = sqrt(k)*A / ((A+B*u^(2n))*sqrt(H-k*u^2))
// and F = C/(slope*A*sqrt(k)) * atan(w). Formula checked
// against mpmath at 30 digits before coding. This closes
// the Timofeev symbolic #329
// 1/((1+x^(2n))*sqrt((1+x^(2n))^(1/n)-x^2)).
// Domain/branch: where the integrand is real (H-k*u^2 > 0,
// A+B*u^(2n) != 0, and the powers u^(2n), (...)^(1/n) real);
// atan is continuous there, no branch correction. k > 0
// registers when unbound and unknown (k != 0 when provably
// >= 0), a bound k <= 0 refuses; slope, A, n != 0 likewise
// register when unbound and refuse when bound to 0; a bound
// B = 0 refuses (the elementary sqrt-quadratic form wins).
// Late dispatch (after round 506), so leaner forms keep
// winning where they already close.
inline Id Engine::antiderParamAtanBinomialRoot(Id f) {
    std::vector<std::pair<Id, int>> fs;
    std::function<void(Id, int)> collect = [&](Id e, int sgn) {
        const Node en = t[e];
        if (en.op == Op::Mul) { collect(en.a, sgn); collect(en.b, sgn); }
        else if (en.op == Op::Div) { collect(en.a, sgn); collect(en.b, -sgn); }
        else if (en.op == Op::Neg) {
            fs.push_back({cst(-1), sgn});
            collect(en.a, sgn);
        } else {
            fs.push_back({e, sgn});
        }
    };
    collect(f, 1);
    auto powerOf = [this](Id g, Id& base, Id& e) {
        const Node gn = t[g];
        base = g; e = cst(1);
        if (gn.op == Op::PowI && gn.n != 0) {
            base = gn.a;
            e = cst(static_cast<long double>(gn.n));
        } else if (gn.op == Op::Pow && !t[gn.b].hasX) {
            base = gn.a; e = gn.b;
        } else if (gn.op == Op::Sqrt) {
            base = gn.a; e = cst(0.5L);
        } else if (gn.op == Op::Cbrt) {
            base = gn.a; e = cst(1.0L / 3.0L);
        }
    };
    // Factors of a term: x-free coefficient times x-factors.
    auto termFactors = [this](Id term, Id& coeff,
                              std::vector<std::pair<Id, int>>& xf) {
        std::vector<std::pair<Id, int>> tfs;
        std::function<void(Id, int)> tc = [&](Id g, int s) {
            const Node gn = t[g];
            if (gn.op == Op::Mul) { tc(gn.a, s); tc(gn.b, s); }
            else if (gn.op == Op::Div) { tc(gn.a, s); tc(gn.b, -s); }
            else if (gn.op == Op::Neg) {
                tfs.push_back({cst(-1), s});
                tc(gn.a, s);
            } else {
                tfs.push_back({g, s});
            }
        };
        tc(term, 1);
        coeff = cst(1);
        xf.clear();
        for (const auto& [g, s] : tfs) {
            if (!t[g].hasX)
                coeff = s > 0 ? mul(coeff, g) : dv(coeff, g);
            else
                xf.push_back({g, s});
        }
    };
    // Binomial A + B*u^E (E x-free): the two summands in any
    // order/sign spelling.
    std::function<bool(Id, Id&, Id&, Id&, Id&)> parseBinomial =
        [&](Id base, Id& A, Id& B, Id& u, Id& E) -> bool {
        const Node bn = t[base];
        if (bn.op != Op::Add && bn.op != Op::Sub) return false;
        const Id terms[2] = {bn.a, bn.b};
        const int signs[2] = {1, bn.op == Op::Sub ? -1 : 1};
        bool haveA = false, haveB = false;
        for (int i = 0; i < 2; ++i) {
            Id term = terms[i];
            int sgn = signs[i];
            if (t[term].op == Op::Neg) {
                term = t[term].a; sgn = -sgn;
            }
            if (!t[term].hasX) {
                if (haveA) return false;
                A = sgn < 0 ? ng(term) : term;
                haveA = true;
                continue;
            }
            if (haveB) return false;
            Id coeff;
            std::vector<std::pair<Id, int>> xf;
            termFactors(term, coeff, xf);
            if (xf.size() != 1 || xf[0].second != 1) return false;
            Id b0, e0;
            powerOf(xf[0].first, b0, e0);
            if (!t[b0].hasX) return false;
            u = b0;
            E = e0;
            B = sgn < 0 ? ng(coeff) : coeff;
            haveB = true;
        }
        return haveA && haveB;
    };
    // Quadratic term coeff*u^2 (u^2, u*u spellings).
    auto parseQuad = [&](Id term, Id& coeff, Id& u) -> bool {
        std::vector<std::pair<Id, int>> xf;
        termFactors(term, coeff, xf);
        if (xf.empty()) return false;
        long double tot = 0;
        bool haveU = false;
        for (const auto& [g, s] : xf) {
            Id b0, e0;
            powerOf(g, b0, e0);
            long double ev;
            if (!boundVal(e0, ev)) return false;
            if (haveU && !sameExpr(u, b0)) return false;
            u = b0;
            haveU = true;
            tot += s * ev;
        }
        return haveU && tot == 2.0L;
    };
    // H term beta*(alpha*(A2+B2*u^E))^(1/n): returns the
    // inner binomial data and the outer exponent eH.
    auto parseH = [&](Id term, Id& A2, Id& B2, Id& u, Id& E,
                      Id& eH) -> bool {
        Id beta;
        std::vector<std::pair<Id, int>> xf;
        termFactors(term, beta, xf);
        if (xf.size() != 1 || xf[0].second != 1) return false;
        Id inner;
        powerOf(xf[0].first, inner, eH);
        if (sameExpr(inner, xf[0].first)) return false;
        Id alpha;
        std::vector<std::pair<Id, int>> ixf;
        termFactors(inner, alpha, ixf);
        if (ixf.size() != 1 || ixf[0].second != 1) return false;
        return parseBinomial(ixf[0].first, A2, B2, u, E);
    };
    Id C = cst(1), A = 0, B = 0, u = 0, E = 0;
    Id Sbase = 0, k = 0;
    Id hA2 = 0, hB2 = 0, hU = 0, hE = 0, hEH = 0;
    bool haveD = false, haveS = false;
    for (const auto& [g, s] : fs) {
        if (!t[g].hasX) {
            C = s > 0 ? mul(C, g) : dv(C, g);
            continue;
        }
        Id base, e0;
        powerOf(g, base, e0);
        long double ev;
        if (!boundVal(e0, ev)) return NIL;
        const long double tot = s * ev;
        if (tot == -1.0L && !haveD) {
            if (!parseBinomial(base, A, B, u, E)) return NIL;
            haveD = true;
            continue;
        }
        if (tot == -0.5L && !haveS) {
            const Node bn = t[base];
            if (bn.op != Op::Add && bn.op != Op::Sub) return NIL;
            const Id terms[2] = {bn.a, bn.b};
            const int signs[2] = {1, bn.op == Op::Sub ? -1 : 1};
            bool ok = false;
            for (int i = 0; i < 2 && !ok; ++i) {
                const int j = 1 - i;
                Id hTerm = terms[i], qTerm = terms[j];
                int hSgn = signs[i], qSgn = signs[j];
                if (t[hTerm].op == Op::Neg) {
                    hTerm = t[hTerm].a; hSgn = -hSgn;
                }
                if (t[qTerm].op == Op::Neg) {
                    qTerm = t[qTerm].a; qSgn = -qSgn;
                }
                if (hSgn < 0) continue;
                Id A2, B2, uH, EH, eH, qCoeff, uQ;
                if (!parseH(hTerm, A2, B2, uH, EH, eH)) continue;
                if (!parseQuad(qTerm, qCoeff, uQ)) continue;
                if (!sameExpr(uH, uQ)) continue;
                Sbase = base;
                k = qSgn < 0 ? qCoeff : ng(qCoeff);
                hA2 = A2; hB2 = B2; hU = uH; hE = EH; hEH = eH;
                ok = true;
            }
            if (!ok) return NIL;
            haveS = true;
            continue;
        }
        return NIL;
    }
    if (!haveD || !haveS) return NIL;
    if (!sameExpr(u, hU)) return NIL;
    auto exprZero = [this](Id e) {
        if (structZero(simplifyTree(e))) return true;
        long double v;
        return boundVal(simplifyTree(e), v) && v == 0.0L;
    };
    // Same exponent E = 2n inside H, outer exponent 1/n.
    if (!sameExpr(E, hE) && !exprZero(sub(E, hE))) return NIL;
    if (!exprZero(sub(mul(hEH, E), cst(2))) &&
        !structZero(simplifyRat(sub(mul(hEH, E), cst(2)))))
        return NIL;
    // Inner binomial proportional to A + B*u^E.
    if (!exprZero(sub(mul(hA2, B), mul(hB2, A))) &&
        !structZero(simplifyRat(sub(mul(hA2, B), mul(hB2, A)))))
        return NIL;
    A = simplifyTree(A);
    B = simplifyTree(B);
    k = simplifyTree(k);
    const Id n = simplifyTree(dv(E, cst(2)));
    long double v;
    if (structZero(A) || structZero(B) || structZero(k))
        return NIL;
    if (boundVal(A, v) && v == 0.0L) return NIL;
    if (boundVal(B, v) && v == 0.0L) return NIL;
    if (boundVal(k, v) && v <= 0.0L) return NIL;
    if (signOf(k) == 0 || signOf(k) == -1) return NIL;
    if (boundVal(n, v) && v == 0.0L) return NIL;
    Id slope, intercept;
    if (!linParam(u, slope, intercept)) return NIL;
    slope = simplifyTree(slope);
    if (structZero(slope)) return NIL;
    if (boundVal(slope, v) && v == 0.0L) return NIL;
    // Every refusal is behind us; conditions may register.
    if (hasUnboundParam(slope)) addCond(0, slope);
    if (hasUnboundParam(A)) addCond(0, A);
    if (hasUnboundParam(n)) addCond(0, n);
    if (signOf(k) == 1) {
        if (hasUnboundParam(k)) addCond(0, k);
    } else if (hasUnboundParam(k)) {
        addCond(2, k);  // k > 0
    }
    const Id sqrtK = mk(Op::Sqrt, k);
    const Id w = dv(mul(sqrtK, u), mk(Op::Sqrt, Sbase));
    return dv(mul(C, mk(Op::Atan, w)),
              mul(slope, mul(A, sqrtK)));
}
// Round 508 (post-705 part 2): C*exp(m*x+d)*R(sin L, cos L) with
// m/d and L = a*x+b x-free (symbolic ok), R rational in
// sin/cos/tan of the same L with NUMERIC coefficients (Fourier
// degree of numerator and denominator <= 6; the denominator
// may reduce to a constant, e.g. 1/(1+tan^2 L) = cos^2 L --
// dispatch is late, so leaner elementary forms already won)
// -- the symbolic-alpha analogue of the numeric
// e^x*R(trig) wall family of round 486, closing the last three
// Timofeev symbolic cases e^(mx)*tan^2 x, e^(mx)/sin^2 x and
// e^(mx)/cos^3 x. With alpha = m/a, K = C*exp(d-alpha*b)/a and
// z = e^(iL), the integral is K*int z^(-i*alpha) Q(z) dz,
// Q(z) = R(z)/(i*z) rational with numeric coefficients, so the
// partial fractions of Q are the numeric ones of round 486
// (exact factors z-r for r in {1,-1,i,-i,0} first, Durand-Kerner
// + clustering for the rest, coefficients by a complex linear
// system with a reconstruction-residual check). Term by term,
//   int z^(-i*alpha) z^k dz = z^(k+1-i*alpha)/(k+1-i*alpha),
//   int z^(-i*alpha)/(z-r)^m dz
//       = (-r)^(-m) z^(1-i*alpha)/(1-i*alpha)
//         * 2F1(m, 1-i*alpha; 2-i*alpha; z/r)     (|r| >= 1)
//       = z^(1-m-i*alpha)/(1-m-i*alpha)
//         * 2F1(m, m-1+i*alpha; m+i*alpha; r/z)   (|r| < 1),
// z^(s-i*alpha) is written e^(alpha*L) e^(i*s*L) with real trig
// nodes (no Arg(z) jump), the 2F1 is the symbolic-complex node
// Op::SCHyp2F1 (round 508), and the antiderivative is Re of the
// complex sum (its derivative is the real integrand, so Im is
// constant on each interval). The divisions by s-i*alpha and
// 1-i*alpha are written through alpha/(s^2+alpha^2) pairs, real
// for every real alpha. Domain/branch: as round 486, a pole
// term's 2F1 argument z/r meets the cut [1,+inf) only at
// L = arg r; for |r| = 1 that point is a pole of the integrand
// itself and for |r| > 1 the argument stays inside the unit
// disk. For |r| < 1 the z/r form would jump where the
// integrand is finite, so the r/z form above is used instead
// (argument inside the unit disk, no cut; formula checked
// against mpmath at 30 digits before coding). a != 0 registers
// when free; m != 0 registers only when an s = 0 polynomial
// term makes s^2+alpha^2 = alpha^2 (bound m = 0 refuses and
// falls back to the elementary trig-rational form). When every
// parameter is bound, acceptance is also gated by the sampled
// derivative check of round 486.
inline Id Engine::antiderParamExpTrigHyp(Id f) {
    using CL = std::complex<long double>;
    using TP = std::map<int, CL>;  // freq -> coeff of e^(i*freq*L)
    auto trimTP = [](TP& p) {
        long double mx = 0;
        for (auto& kv : p) mx = std::max(mx, std::abs(kv.second));
        for (auto it = p.begin(); it != p.end();) {
            if (std::abs(it->second) <= mx * 1e-13L) it = p.erase(it);
            else ++it;
        }
    };
    auto degTP = [](const TP& p) {
        int d = 0;
        for (auto& kv : p) d = std::max(d, kv.first < 0 ? -kv.first : kv.first);
        return d;
    };
    std::function<TP(const TP&, const TP&)> mulTP =
        [&](const TP& u, const TP& v) {
            TP r;
            for (auto& x : u)
                for (auto& y : v) r[x.first + y.first] += x.second * y.second;
            trimTP(r);
            return r;
        };
    auto addTP = [&](const TP& u, const TP& v, long double s) {
        TP r = u;
        for (auto& y : v) r[y.first] += s * y.second;
        trimTP(r);
        return r;
    };
    struct Rat { TP p, d; };
    Id C = cst(1), mTot = cst(0), dTot = cst(0);
    Id aTrig = 0, bTrig = 0, Lnode = 0;
    bool hasExp = false, hasL = false;
    Rat R{TP{{0, CL(1, 0)}}, TP{{0, CL(1, 0)}}};
    auto setL = [&](Id arg, Id A, Id B) -> bool {
        if (structZero(simplifyTree(A))) return false;
        long double v;
        if (boundVal(simplifyTree(A), v) && v == 0.0L) return false;
        if (!hasL) {
            hasL = true; aTrig = A; bTrig = B; Lnode = arg;
            return true;
        }
        return sameExpr(simplifyTree(A), simplifyTree(aTrig)) &&
               sameExpr(simplifyTree(B), simplifyTree(bTrig));
    };
    std::function<bool(Id, Rat&, int)> toRat =
        [&](Id g, Rat& out, int depth) -> bool {
        if (depth > 40) return false;
        const Node fn = t[g];
        switch (fn.op) {
            case Op::Const: {
                out = Rat{TP{{0, CL(fn.v, 0)}}, TP{{0, CL(1, 0)}}};
                return true;
            }
            case Op::Neg: {
                if (!toRat(fn.a, out, depth + 1)) return false;
                for (auto& kv : out.p) kv.second = -kv.second;
                return true;
            }
            case Op::Add: case Op::Sub: {
                Rat u, v;
                if (!toRat(fn.a, u, depth + 1) || !toRat(fn.b, v, depth + 1))
                    return false;
                out.p = addTP(mulTP(u.p, v.d), mulTP(v.p, u.d),
                              fn.op == Op::Add ? 1.0L : -1.0L);
                out.d = mulTP(u.d, v.d);
                break;
            }
            case Op::Mul: case Op::Div: {
                Rat u, v;
                if (!toRat(fn.a, u, depth + 1) || !toRat(fn.b, v, depth + 1))
                    return false;
                if (fn.op == Op::Mul) {
                    out.p = mulTP(u.p, v.p);
                    out.d = mulTP(u.d, v.d);
                } else {
                    out.p = mulTP(u.p, v.d);
                    out.d = mulTP(u.d, v.p);
                }
                break;
            }
            case Op::PowI: case Op::Pow: {
                int e;
                if (fn.op == Op::PowI) e = fn.n;
                else {
                    long double ev;
                    if (!boundVal(fn.b, ev) || hasUnboundParam(fn.b))
                        return false;
                    e = static_cast<int>(llroundl(ev));
                    if (fabsl(ev - e) > 1e-12L) return false;
                }
                if (e < -6 || e > 6) return false;
                Rat u;
                if (!toRat(fn.a, u, depth + 1)) return false;
                out = Rat{TP{{0, CL(1, 0)}}, TP{{0, CL(1, 0)}}};
                const TP& np = e >= 0 ? u.p : u.d;
                const TP& dp = e >= 0 ? u.d : u.p;
                for (int j = 0; j < (e >= 0 ? e : -e); ++j) {
                    out.p = mulTP(out.p, np);
                    out.d = mulTP(out.d, dp);
                }
                break;
            }
            case Op::Sin: case Op::Cos: case Op::Tan: {
                Id A, B;
                if (!linParam(fn.a, A, B) || !setL(fn.a, A, B))
                    return false;
                const CL half(0.5L, 0);
                TP s{{1, -CL(0, 1) * half}, {-1, CL(0, 1) * half}};
                TP co{{1, half}, {-1, half}};
                if (fn.op == Op::Sin) out = Rat{s, TP{{0, CL(1, 0)}}};
                else if (fn.op == Op::Cos) out = Rat{co, TP{{0, CL(1, 0)}}};
                else out = Rat{s, co};
                return true;
            }
            default: {
                // Numeric x-free coefficient (bound parameter ok,
                // unbound refuses: partial fractions are numeric).
                long double v;
                if (fn.hasX || hasUnboundParam(g) || !boundVal(g, v) ||
                    !std::isfinite(v))
                    return false;
                out = Rat{TP{{0, CL(v, 0)}}, TP{{0, CL(1, 0)}}};
                return true;
            }
        }
        return degTP(out.p) <= 6 && degTP(out.d) <= 6 && !out.d.empty();
    };
    std::function<bool(Id, int)> collect = [&](Id g, int e) -> bool {
        if (e == 0) return true;
        if (e < -6 || e > 6) return false;
        const Node fn = t[g];
        if (!fn.hasX) {
            C = e > 0 ? mul(C, ipw(g, e)) : dv(C, ipw(g, -e));
            return true;
        }
        switch (fn.op) {
            case Op::Neg:
                if (e & 1) C = ng(C);
                return collect(fn.a, e);
            case Op::Mul:
                return collect(fn.a, e) && collect(fn.b, e);
            case Op::Div:
                return collect(fn.a, e) && collect(fn.b, -e);
            case Op::PowI:
                return collect(fn.a, e * fn.n);
            case Op::Pow: {
                long double ev;
                if (boundVal(fn.b, ev) && !hasUnboundParam(fn.b)) {
                    const int ei = static_cast<int>(llroundl(ev));
                    if (fabsl(ev - ei) <= 1e-12L)
                        return collect(fn.a, e * ei);
                    return false;
                }
                // base^(affine) with numeric base > 0 is an
                // exponential factor; symbolic base refuses.
                long double base;
                Id A, B;
                if (!boundVal(fn.a, base) || hasUnboundParam(fn.a) ||
                    base <= 0.0L || !linParam(fn.b, A, B))
                    return false;
                hasExp = true;
                mTot = add(mTot, mul(cst(e * logl(base)), A));
                dTot = add(dTot, mul(cst(e * logl(base)), B));
                return true;
            }
            case Op::Exp: {
                Id A, B;
                if (!linParam(fn.a, A, B)) return false;
                hasExp = true;
                mTot = add(mTot, mul(cst(static_cast<long double>(e)), A));
                dTot = add(dTot, mul(cst(static_cast<long double>(e)), B));
                return true;
            }
            default: {
                Rat u;
                if (!toRat(g, u, 0)) return false;
                const TP& np = e > 0 ? u.p : u.d;
                const TP& dp = e > 0 ? u.d : u.p;
                for (int j = 0; j < (e > 0 ? e : -e); ++j) {
                    R.p = mulTP(R.p, np);
                    R.d = mulTP(R.d, dp);
                    if (degTP(R.p) > 6 || degTP(R.d) > 6) return false;
                }
                return true;
            }
        }
    };
    if (!collect(f, 1) || !hasExp || !hasL) return NIL;
    if (R.p.empty() || R.d.empty()) return NIL;
    const Id m = simplifyTree(mTot);
    const Id a = simplifyTree(aTrig);
    long double v;
    if (structZero(m) || structZero(a)) return NIL;
    if (boundVal(m, v) && v == 0.0L) return NIL;
    if (boundVal(a, v) && v == 0.0L) return NIL;
    const Id alpha = simplifyTree(dv(m, a));
    const Id K = dv(mul(C, mk(Op::Exp, simplifyTree(
                                  sub(dTot, mul(alpha, bTrig))))),
                    a);
    // Laurent numerator/denominator -> polynomials Pp, Dp with
    // R = z^(fp-fd) Pp/Dp; Q(z) = R/(i z) = N/Dn.
    auto toPoly = [](const TP& p, int& f0) {
        f0 = p.begin()->first;
        const int f1 = p.rbegin()->first;
        std::vector<CL> w(static_cast<std::size_t>(f1 - f0 + 1), CL(0, 0));
        for (auto& kv : p) w[static_cast<std::size_t>(kv.first - f0)] = kv.second;
        return w;
    };
    int fp = 0, fd = 0;
    std::vector<CL> Pp = toPoly(R.p, fp), Dp = toPoly(R.d, fd);
    const int eShift = fp - fd - 1;
    std::vector<CL> N, Dn;
    if (eShift >= 0) {
        N.assign(static_cast<std::size_t>(eShift), CL(0, 0));
        N.insert(N.end(), Pp.begin(), Pp.end());
        Dn = Dp;
    } else {
        N = Pp;
        Dn.assign(static_cast<std::size_t>(-eShift), CL(0, 0));
        Dn.insert(Dn.end(), Dp.begin(), Dp.end());
    }
    for (CL& w : N) w /= CL(0, 1);  // the 1/i from dz/(i z)
    auto pdeg = [](const std::vector<CL>& p) {
        int d = static_cast<int>(p.size()) - 1;
        while (d > 0 && p[static_cast<std::size_t>(d)] == CL(0, 0)) --d;
        return d;
    };
    const int degN = pdeg(N), degDn = pdeg(Dn);
    if (degDn > 14) return NIL;
    // Roots of Dn with multiplicities (round 486).
    struct Pole { CL r; int m; };
    std::vector<Pole> poles;
    std::vector<CL> rem(Dn.begin(), Dn.begin() + degDn + 1);
    auto polyEval = [](const std::vector<CL>& p, CL z) {
        CL s(0, 0);
        for (int j = static_cast<int>(p.size()) - 1; j >= 0; --j)
            s = s * z + p[static_cast<std::size_t>(j)];
        return s;
    };
    auto synthDiv = [](const std::vector<CL>& p, CL r) {
        const int d = static_cast<int>(p.size()) - 1;
        std::vector<CL> q(static_cast<std::size_t>(std::max(d, 1)), CL(0, 0));
        CL acc(0, 0);
        for (int j = d; j >= 1; --j) {
            acc = p[static_cast<std::size_t>(j)] + acc * r;
            q[static_cast<std::size_t>(j - 1)] = acc;
        }
        return q;
    };
    for (CL r0 : {CL(1, 0), CL(-1, 0), CL(0, 1), CL(0, -1), CL(0, 0)}) {
        int mm = 0;
        while (static_cast<int>(rem.size()) > 1) {
            long double scale = 0;
            for (CL w : rem) scale += std::abs(w);
            if (std::abs(polyEval(rem, r0)) > 1e-11L * scale) break;
            rem = synthDiv(rem, r0);
            ++mm;
        }
        if (mm > 0) poles.push_back({r0, mm});
    }
    const int degRem = static_cast<int>(rem.size()) - 1;
    if (degRem >= 1) {
        const CL lead = rem.back();
        long double rad = 1;
        for (int j = 0; j < degRem; ++j)
            rad = std::max(rad, 1.0L + std::abs(rem[static_cast<std::size_t>(j)] / lead));
        std::vector<CL> roots;
        for (int j = 0; j < degRem; ++j) {
            const long double th = 2.0L * std::numbers::pi_v<long double> *
                                       j / degRem + 0.3L;
            roots.push_back(rad * CL(std::cos(th), std::sin(th)));
        }
        for (int it = 0; it < 300; ++it) {
            long double worst = 0;
            for (int j = 0; j < degRem; ++j) {
                CL den = lead;
                for (int q = 0; q < degRem; ++q)
                    if (q != j) den *= roots[static_cast<std::size_t>(j)] -
                                       roots[static_cast<std::size_t>(q)];
                if (den == CL(0, 0)) return NIL;
                const CL step = polyEval(rem, roots[static_cast<std::size_t>(j)]) / den;
                roots[static_cast<std::size_t>(j)] -= step;
                worst = std::max(worst, std::abs(step));
            }
            if (worst < 1e-17L) break;
        }
        std::vector<char> used(static_cast<std::size_t>(degRem), 0);
        for (int j = 0; j < degRem; ++j) {
            if (used[static_cast<std::size_t>(j)]) continue;
            CL centre = roots[static_cast<std::size_t>(j)];
            int mm = 1;
            used[static_cast<std::size_t>(j)] = 1;
            for (int q = j + 1; q < degRem; ++q) {
                if (used[static_cast<std::size_t>(q)]) continue;
                if (std::abs(roots[static_cast<std::size_t>(q)] - centre) <=
                    1e-6L * (1.0L + std::abs(centre))) {
                    centre = (centre * static_cast<long double>(mm) +
                              roots[static_cast<std::size_t>(q)]) /
                             static_cast<long double>(mm + 1);
                    ++mm;
                    used[static_cast<std::size_t>(q)] = 1;
                }
            }
            for (int it = 0; it < 50; ++it) {
                CL dp(0, 0);
                for (int q = static_cast<int>(rem.size()) - 1; q >= 1; --q)
                    dp = dp * centre + static_cast<long double>(q) *
                                           rem[static_cast<std::size_t>(q)];
                if (dp == CL(0, 0)) break;
                const CL step = static_cast<long double>(mm) *
                                polyEval(rem, centre) / dp;
                centre -= step;
                if (std::abs(step) < 1e-18L * (1.0L + std::abs(centre))) break;
            }
            poles.push_back({centre, mm});
        }
    }
    int totMult = 0;
    for (auto& p : poles) totMult += p.m;
    if (totMult != degDn) return NIL;
    // Partial fractions by coefficient matching (round 486).
    const int nPoly = degN >= degDn ? degN - degDn + 1 : 0;
    const int nUnk = nPoly + totMult;
    const int nEq = std::max({degN, degDn - 1,
                              nPoly > 0 ? nPoly - 1 + degDn : 0}) + 1;
    if (nUnk == 0 || nEq < nUnk) return NIL;
    std::vector<std::vector<CL>> basis;
    for (int s = 0; s < nPoly; ++s) {
        std::vector<CL> b(static_cast<std::size_t>(nEq), CL(0, 0));
        for (int j = 0; j <= degDn; ++j)
            b[static_cast<std::size_t>(s + j)] = Dn[static_cast<std::size_t>(j)];
        basis.push_back(b);
    }
    for (auto& p : poles) {
        std::vector<CL> q(Dn.begin(), Dn.begin() + degDn + 1);
        for (int mm = 1; mm <= p.m; ++mm) {
            q = synthDiv(q, p.r);
            std::vector<CL> b(static_cast<std::size_t>(nEq), CL(0, 0));
            for (std::size_t j = 0; j < q.size() && static_cast<int>(j) < nEq; ++j)
                b[j] = q[j];
            basis.push_back(b);
        }
    }
    std::vector<std::vector<CL>> mat(static_cast<std::size_t>(nEq),
                                     std::vector<CL>(static_cast<std::size_t>(nUnk + 1), CL(0, 0)));
    for (int row = 0; row < nEq; ++row) {
        for (int u = 0; u < nUnk; ++u)
            mat[static_cast<std::size_t>(row)][static_cast<std::size_t>(u)] =
                basis[static_cast<std::size_t>(u)][static_cast<std::size_t>(row)];
        mat[static_cast<std::size_t>(row)][static_cast<std::size_t>(nUnk)] =
            row <= degN ? N[static_cast<std::size_t>(row)] : CL(0, 0);
    }
    std::vector<CL> sol(static_cast<std::size_t>(nUnk), CL(0, 0));
    {
        int row = 0;
        std::vector<int> where(static_cast<std::size_t>(nUnk), -1);
        for (int col = 0; col < nUnk && row < nEq; ++col) {
            int piv = row;
            for (int r2 = row; r2 < nEq; ++r2)
                if (std::abs(mat[static_cast<std::size_t>(r2)][static_cast<std::size_t>(col)]) >
                    std::abs(mat[static_cast<std::size_t>(piv)][static_cast<std::size_t>(col)]))
                    piv = r2;
            if (std::abs(mat[static_cast<std::size_t>(piv)][static_cast<std::size_t>(col)]) < 1e-15L)
                continue;
            std::swap(mat[static_cast<std::size_t>(piv)], mat[static_cast<std::size_t>(row)]);
            where[static_cast<std::size_t>(col)] = row;
            const CL d = mat[static_cast<std::size_t>(row)][static_cast<std::size_t>(col)];
            for (int j = col; j <= nUnk; ++j)
                mat[static_cast<std::size_t>(row)][static_cast<std::size_t>(j)] /= d;
            for (int r2 = 0; r2 < nEq; ++r2) {
                if (r2 == row) continue;
                const CL fc = mat[static_cast<std::size_t>(r2)][static_cast<std::size_t>(col)];
                if (fc == CL(0, 0)) continue;
                for (int j = col; j <= nUnk; ++j)
                    mat[static_cast<std::size_t>(r2)][static_cast<std::size_t>(j)] -=
                        fc * mat[static_cast<std::size_t>(row)][static_cast<std::size_t>(j)];
            }
            ++row;
        }
        for (int u = 0; u < nUnk; ++u) {
            if (where[static_cast<std::size_t>(u)] < 0) return NIL;
            sol[static_cast<std::size_t>(u)] =
                mat[static_cast<std::size_t>(where[static_cast<std::size_t>(u)])]
                   [static_cast<std::size_t>(nUnk)];
        }
    }
    {
        long double scaleN = 0;
        for (int j = 0; j <= degN; ++j)
            scaleN = std::max(scaleN, std::abs(N[static_cast<std::size_t>(j)]));
        for (int row = 0; row < nEq; ++row) {
            CL s(0, 0);
            for (int u = 0; u < nUnk; ++u)
                s += sol[static_cast<std::size_t>(u)] *
                     basis[static_cast<std::size_t>(u)][static_cast<std::size_t>(row)];
            const CL want = row <= degN ? N[static_cast<std::size_t>(row)] : CL(0, 0);
            if (std::abs(s - want) > 1e-9L * (1.0L + scaleN)) return NIL;
        }
    }
    // Build F = Re sum of terms, each K*e^(alpha*L) times trig/2F1.
    const Id eAL = mk(Op::Exp, simplifyTree(mul(alpha, Lnode)));
    const Id sinL = mk(Op::Sin, Lnode), cosL = mk(Op::Cos, Lnode);
    const Id alpha2 = ipw(alpha, 2);
    Id res = NIL;
    bool needM = false;
    auto addPolyTerm = [&](CL q, int s) {
        // Re[q e^(i s L)/(s - i alpha)] with
        // q/(s-i alpha) = ((qr s - qi alpha)
        //                   + i(qr alpha + qi s))/(s^2+alpha^2).
        if (std::abs(q) < 1e-15L) return;
        if (s == 0) needM = true;
        const Id den = add(cst(static_cast<long double>(s * s)), alpha2);
        const Id Acoef = simplifyTree(dv(
            sub(mul(cst(q.real()), cst(static_cast<long double>(s))),
                mul(cst(q.imag()), alpha)), den));
        const Id Bcoef = simplifyTree(dv(
            add(mul(cst(q.real()), alpha),
                mul(cst(q.imag()), cst(static_cast<long double>(s)))),
            den));
        const Id cs = s == 0 ? cst(1)
                    : s == 1 ? cosL
                    : s == -1 ? cosL
                    : mk(Op::Cos, mul(cst(static_cast<long double>(s)), Lnode));
        const Id sn = s == 0 ? cst(0)
                    : s == 1 ? sinL
                    : s == -1 ? ng(sinL)
                    : mk(Op::Sin, mul(cst(static_cast<long double>(s)), Lnode));
        res = plus(res, mul(mul(K, eAL),
                            sub(mul(Acoef, cs), mul(Bcoef, sn))));
    };
    for (int s = 0; s < nPoly; ++s)
        addPolyTerm(sol[static_cast<std::size_t>(s)], s + 1);
    int uIdx = nPoly;
    for (auto& p : poles) {
        for (int mm = 1; mm <= p.m; ++mm, ++uIdx) {
            const CL c = sol[static_cast<std::size_t>(uIdx)];
            if (std::abs(c) < 1e-13L) continue;
            if (p.r == CL(0, 0)) {
                addPolyTerm(c, 1 - mm);
                continue;
            }
            if (std::abs(p.r) < 1.0L - 1e-9L) {
                // |r| < 1: r/z form (see header), s = 1-mm,
                // G = c/(s-i alpha), P = e^(i s L) 2F1(...; r/z).
                const int sv = 1 - mm;
                if (sv == 0) needM = true;
                const Id den = add(
                    cst(static_cast<long double>(sv * sv)), alpha2);
                const Id Gr = simplifyTree(dv(
                    sub(mul(cst(c.real()),
                            cst(static_cast<long double>(sv))),
                        mul(cst(c.imag()), alpha)), den));
                const Id Gi = simplifyTree(dv(
                    add(mul(cst(c.real()), alpha),
                        mul(cst(c.imag()),
                            cst(static_cast<long double>(sv)))),
                    den));
                const Id zr = add(mul(cst(p.r.real()), cosL),
                                  mul(cst(p.r.imag()), sinL));
                const Id zi = sub(mul(cst(p.r.imag()), cosL),
                                  mul(cst(p.r.real()), sinL));
                const std::array<Id, 6> hp{
                    cst(static_cast<long double>(mm)), cst(0),
                    cst(static_cast<long double>(mm - 1)), alpha,
                    cst(static_cast<long double>(mm)), alpha};
                const Id U = schypNode(hp, zr, zi, 1);
                const Id V = schypNode(hp, zr, zi, 2);
                const Id cs = sv == 0 ? cst(1)
                            : sv == -1 ? cosL
                            : mk(Op::Cos, mul(cst(static_cast<long double>(sv)), Lnode));
                const Id sn = sv == 0 ? cst(0)
                            : sv == -1 ? ng(sinL)
                            : mk(Op::Sin, mul(cst(static_cast<long double>(sv)), Lnode));
                const Id Pr = sub(mul(cs, U), mul(sn, V));
                const Id Pi = add(mul(sn, U), mul(cs, V));
                res = plus(res, mul(mul(K, eAL),
                                    sub(mul(Gr, Pr), mul(Gi, Pi))));
                continue;
            }
            CL rm(1, 0);  // (z-r)^-mm = (-r)^-mm (1-z/r)^-mm
            for (int j = 0; j < mm; ++j) rm *= -p.r;
            const CL W = c / rm;
            // G = W/(1-i alpha) as a pair of trees.
            const Id den = add(cst(1), alpha2);
            const Id Gr = simplifyTree(dv(
                sub(cst(W.real()), mul(cst(W.imag()), alpha)), den));
            const Id Gi = simplifyTree(dv(
                add(mul(cst(W.real()), alpha), cst(W.imag())), den));
            const CL w = CL(1, 0) / p.r;  // z/r = w e^(iL)
            const Id zr = sub(mul(cst(w.real()), cosL),
                              mul(cst(w.imag()), sinL));
            const Id zi = add(mul(cst(w.imag()), cosL),
                              mul(cst(w.real()), sinL));
            const std::array<Id, 6> hp{
                cst(static_cast<long double>(mm)), cst(0),
                cst(1), ng(alpha), cst(2), ng(alpha)};
            const Id U = schypNode(hp, zr, zi, 1);
            const Id V = schypNode(hp, zr, zi, 2);
            const Id Pr = sub(mul(cosL, U), mul(sinL, V));
            const Id Pi = add(mul(sinL, U), mul(cosL, V));
            res = plus(res, mul(mul(K, eAL),
                                sub(mul(Gr, Pr), mul(Gi, Pi))));
        }
    }
    if (res == NIL) return NIL;
    // Sampled derivative gate when every parameter is bound
    // (round 486 pattern); unbound parameters evaluate to NaN
    // and the reconstruction residual above is the gate.
    if (!hasUnboundParam(f)) {
        const Id dF = diff(res);
        std::vector<std::pair<long double, long double>> pts;
        for (long double xt : {0.13L, 0.71L, 1.37L, 2.11L, 2.83L,
                               3.71L, 4.53L, 5.29L, -0.47L, -1.91L}) {
            const long double fv = evalAtL(f, xt);
            const long double dvv = evalAtL(dF, xt);
            if (std::isfinite(fv) && std::isfinite(dvv))
                pts.emplace_back(fv, dvv);
        }
        if (pts.size() < 4) return NIL;
        std::vector<long double> mags;
        for (auto& pt : pts) mags.push_back(fabsl(pt.first));
        std::sort(mags.begin(), mags.end());
        const long double med = mags[mags.size() / 2];
        int ok = 0;
        for (auto& pt : pts) {
            if (fabsl(pt.first) > 100.0L * std::max(1.0L, med)) continue;
            if (fabsl(pt.second - pt.first) >
                1e-7L * (1.0L + fabsl(pt.first)))
                return NIL;
            ++ok;
        }
        if (ok < 4) return NIL;
    }
    // Every refusal is behind us; conditions may register.
    if (hasUnboundParam(a)) addCond(0, a);  // a != 0
    if (needM && hasUnboundParam(m)) addCond(0, m);  // m != 0
    return res;
}
// Round 927 (robustness sweep): exp of a quadratic with
// symbolic coefficients, exp(A x^2 + B x + C) with A, B, C
// x-free -- the debt declared in round 926, whose numeric
// version lives in the dispatch: exp(a*x^2+b*x+c) and
// exp(-a*(x-b)^2) stayed Int nodes because a parameter in
// the integrand routes here, not to antider().  Completing
// the square:
//   A < 0: exp(C - B^2/(4A)) * sqrt(pi)/(2 sqrt(-A))
//          * erf(sqrt(-A) (x + B/(2A)))
//   A > 0: the same with sqrt(A) and erfi.
// sqrt/erf/erfi here are real, so the branch is chosen by
// the bound value of A when it has one, else by a provable
// sign (signOf: -a^2 <= 0, a^2+1 >= 0), else by an explicit
// leading minus (exp(-a*x^2) takes the erf form under
// a > 0); a fully unknown A takes the erfi form under the
// registered condition A > 0, the same convention as the
// symbolic sqrt-quadratic core.  The condition P > 0
// (P = -A or A) is registered whenever A is unbound, so
// A = 0 is excluded too; A bound to 0 refuses here and the
// affine rule (or quadrature) answers instead.  Domain:
// all real x under the stated condition.
inline Id Engine::antiderParamExpQuad(Id f) {
    const Node nd = t[f];
    if (nd.op != Op::Exp) return NIL;
    std::vector<Id> qc;
    int qdeg = -1;
    if (!polyParamCoeffs(nd.a, 2, qc, qdeg) || qdeg != 2 ||
        structZero(qc[2]))
        return NIL;
    const Id A = qc[2], B = qc[1], C = qc[0];
    long double av = 0;
    const bool bound = boundVal(A, av);
    if (bound && av == 0.0L) return NIL;
    bool neg;
    if (bound) neg = av < 0.0L;
    else if (signOf(A) == -1) neg = true;
    else if (signOf(A) == 1) neg = false;
    else if (t[A].op == Op::Neg) neg = true;
    else if (t[A].op == Op::Mul &&
             ((t[t[A].a].op == Op::Const && t[t[A].a].v < 0.0L) ||
              (t[t[A].b].op == Op::Const && t[t[A].b].v < 0.0L)))
        neg = true;
    else neg = false;
    const Id P = neg ? expandPoly(ng(A)) : A;
    if (!bound) addCond(2, P);  // P > 0
    const Id s = mk(Op::Sqrt, P);
    const Id centre = structZero(B) ? X : add(X, dv(B, mul(cst(2), A)));
    const Id coef = dv(cstP(std::sqrt(std::numbers::pi),
                            std::sqrt(std::numbers::pi_v<long double>)),
                       mul(cst(2), s));
    const Id core = mul(coef, mk(neg ? Op::Erf : Op::Erfi, mul(s, centre)));
    if (structZero(B) && structZero(C)) return core;
    const Id rem = structZero(B) ? C : sub(C, dv(ipw(B, 2), mul(cst(4), A)));
    if (structZero(rem)) return core;
    return mul(mk(Op::Exp, rem), core);
}
// Round 928 (robustness sweep): sin/cos of a quadratic with
// symbolic coefficients, sin(A x^2 + B x + C) / cos(...) with
// A, B, C x-free -- the Fresnel analogue of round 927.  The
// numeric dispatch only had the perfect-square case
// (discriminant 0), so sin(a*x^2), cos(a*x^2+b*x+c) and even
// a*sin(2*x^2+3*x+1) stayed Int nodes.  Completing the
// square, q = A u^2 + R with u = x + B/(2A),
// R = C - B^2/(4A), P = |A|, s = sign(A), w = sqrt(2P/pi):
//   int sin(q) dx = sqrt(pi/(2P)) (sin(R) C(w u)
//                                  + s cos(R) S(w u))
//   int cos(q) dx = sqrt(pi/(2P)) (cos(R) C(w u)
//                                  - s sin(R) S(w u))
// with C/S the Fresnel integrals (real for real argument).
// Branch/condition convention as in antiderParamExpQuad:
// bound sign of A, else provable sign, else explicit leading
// minus, else the A > 0 form under the registered condition
// P > 0 whenever A is unbound (excludes A = 0 too).
// Domain: all real x under the stated condition.
inline Id Engine::antiderParamTrigQuad(Id f) {
    const Node nd = t[f];
    if (nd.op != Op::Sin && nd.op != Op::Cos) return NIL;
    std::vector<Id> qc;
    int qdeg = -1;
    if (!polyParamCoeffs(nd.a, 2, qc, qdeg) || qdeg != 2 ||
        structZero(qc[2]))
        return NIL;
    const Id A = qc[2], B = qc[1], C = qc[0];
    long double av = 0;
    const bool bound = boundVal(A, av);
    if (bound && av == 0.0L) return NIL;
    bool neg;
    if (bound) neg = av < 0.0L;
    else if (signOf(A) == -1) neg = true;
    else if (signOf(A) == 1) neg = false;
    else if (t[A].op == Op::Neg) neg = true;
    else if (t[A].op == Op::Mul &&
             ((t[t[A].a].op == Op::Const && t[t[A].a].v < 0.0L) ||
              (t[t[A].b].op == Op::Const && t[t[A].b].v < 0.0L)))
        neg = true;
    else neg = false;
    const Id P = neg ? expandPoly(ng(A)) : A;
    if (!bound) addCond(2, P);  // P > 0
    const Id sP = mk(Op::Sqrt, P);
    const Id centre = structZero(B) ? X : add(X, dv(B, mul(cst(2), A)));
    const Id w = mul(cstP(std::sqrt(2.0 / std::numbers::pi),
                          std::sqrt(2.0L / std::numbers::pi_v<long double>)),
                     sP);
    const Id arg = mul(w, centre);
    const Id coef = dv(cstP(std::sqrt(std::numbers::pi / 2.0),
                            std::sqrt(std::numbers::pi_v<long double> / 2.0L)),
                       sP);
    const Id fc = mk(Op::FresnelC, arg);
    const Id fs = mk(Op::FresnelS, arg);
    const Id R = (structZero(B) && structZero(C)) ? cst(0)
                 : structZero(B) ? C
                                 : sub(C, dv(ipw(B, 2), mul(cst(4), A)));
    if (structZero(R)) {
        if (nd.op == Op::Cos) return mul(coef, fc);
        return neg ? ng(mul(coef, fs)) : mul(coef, fs);
    }
    const Id sR = mk(Op::Sin, R), cR = mk(Op::Cos, R);
    if (nd.op == Op::Sin) {
        const Id t2 = mul(cR, fs);
        return mul(coef, neg ? sub(mul(sR, fc), t2)
                             : add(mul(sR, fc), t2));
    }
    const Id t2 = mul(sR, fs);
    return mul(coef, neg ? add(mul(cR, fc), t2)
                         : sub(mul(cR, fc), t2));
}
inline Id Engine::antiderParam(Id f, int depth) {
    if (depth > 40) return NIL;
    bool top = false;
    AntiderFailKey key{};
    const bool entered = antiderEnter(f, depth, 1, top, key);
    Id r = NIL;
    if (entered) {
        try {
            r = antiderParamImpl(f, depth);
        } catch (const std::exception&) {
            r = NIL;
        }
    }
    antiderLeave(top, entered, key, r);
    return r;
}
inline Id Engine::antiderParamImpl(Id f, int depth) {
    const Node nd = t[f];
    if (!nd.hasX) return mul(f, X);
    // Round 566: delta terms integrate to steps (diracAntider).
    if (nd.op != Op::Pw && scanOp(f, Op::Dirac))
        return diracAntider(f, depth, true);
    if (!hasParam(f) && !nd.hasY && !paramForce)
        return antider(f, depth + 1);
    switch (nd.op) {
        case Op::Add: case Op::Sub: {
            const Id l = antiderParam(nd.a, depth + 1);
            if (l == NIL) return NIL;
            const Id r = antiderParam(nd.b, depth + 1);
            if (r == NIL) return NIL;
            return nd.op == Op::Add ? add(l, r) : sub(l, r);
        }
        case Op::Neg: {
            const Id r = antiderParam(nd.a, depth + 1);
            return r == NIL ? NIL : ng(r);
        }
        default: break;
    }
    if (nd.op == Op::Pw) {
        // Continuous antiderivative with parameters (scope (e)),
        // as in antider(): right branch shifted by F(t) - G(t);
        // branch conditions roll back on refusal.
        const std::size_t condMark = conds.size();
        const Id F = antiderParam(nd.a, depth + 1);
        const Id G = F == NIL ? NIL : antiderParam(nd.c, depth + 1);
        if (F == NIL || G == NIL) { conds.resize(condMark); return NIL; }
        std::unordered_map<Id, Id> m1, m2;
        const Id Ft = substX(F, nd.b, m1), Gt = substX(G, nd.b, m2);
        if (Ft == NIL || Gt == NIL) { conds.resize(condMark); return NIL; }
        const Id C = sub(Ft, Gt);
        std::unordered_map<Id, char> seen;
        if (hasNonFiniteConst(C, seen) || boundNonFinite(C) ||
            hasZeroBoundDenom(C, seen)) {
            conds.resize(condMark);
            return NIL;
        }
        return piecewiseNode(F, nd.b, add(G, C));
    }
    if (Id r = antiderParamPoly(f); r != NIL) return r;
    if (nd.op == Op::Mul) {
        std::vector<Id> fs;
        flatten(f, fs);
        Id coeff = 0, rest = 0;
        bool hc = false, hr = false;
        for (Id q : fs) {
            if (!t[q].hasX) { coeff = hc ? mul(coeff, q) : q; hc = true; }
            else { rest = hr ? mul(rest, q) : q; hr = true; }
        }
        if (hc && hr) {
            const Id r = antiderParam(rest, depth + 1);
            if (r != NIL) return mul(coeff, r);
        }
        // Affine factor times Q^-1 or Q^-1/2, Q a symbolic
        // quadratic (parts 2 and 4).
        for (std::size_t i = 0; i < fs.size(); ++i) {
            const Node fn = t[fs[i]];
            const bool inv = (fn.op == Op::PowI && fn.n == -1) ||
                             (fn.op == Op::Pow && isC(fn.b, -1));
            const bool invSqrt = fn.op == Op::Pow && isC(fn.b, -0.5L);
            if (!inv && !invSqrt) continue;
            Id num = 0;
            bool hn = false;
            for (std::size_t j = 0; j < fs.size(); ++j) {
                if (j == i) continue;
                num = hn ? mul(num, fs[j]) : fs[j];
                hn = true;
            }
            const std::size_t condMark = conds.size();
            Id r = inv ? antiderParamQuad(hn ? num : cst(1), fn.a)
                       : antiderParamAffineOverSqrtQuad(
                             hn ? num : cst(1), fn.a);
            if (r == NIL && inv) {
                conds.resize(condMark);
                r = antiderParamBinomial(hn ? num : cst(1), fn.a);
            }
            if (r == NIL) {
                // Rational in one exponential factor (part 12):
                // c/(ec*E+ct), c*E/sqrt(ec*E^2+ct), as a product
                // with the reciprocal factor.
                conds.resize(condMark);
                r = antiderParamExpRat(hn ? num : cst(1),
                                       inv ? fn.a
                                           : mk(Op::Sqrt, fn.a),
                                       depth + 1);
            }
            if (r != NIL) return r;
            conds.resize(condMark);
        }
        // P(x)/Q^k (k >= 2) and P(x)*sqrt(Q), Q a symbolic
        // quadratic (part 15).
        for (std::size_t i = 0; i < fs.size(); ++i) {
            int e;
            if (!powIntExp(fs[i], e) || e > -2 || e < -8) continue;
            Id num = 0;
            bool hn = false;
            for (std::size_t j = 0; j < fs.size(); ++j) {
                if (j == i) continue;
                num = hn ? mul(num, fs[j]) : fs[j];
                hn = true;
            }
            const std::size_t condMark = conds.size();
            const Id r = antiderParamQuadPow(hn ? num : cst(1),
                                             t[fs[i]].a, -e);
            if (r != NIL) return r;
            conds.resize(condMark);
        }
        // P(x)/(x^s*Q^k) as a product (part 16).
        if (Id r = antiderParamMonoQuadPow(f); r != NIL) return r;
        if (Id r = antiderParamPolyTimesSqrtQuad(f); r != NIL)
            return r;
        // Polynomial x exp/trig/hyperbolic with symbolic
        // coefficients, and exp x trig/hyperbolic (part 6);
        // trig x trig / hyperbolic x hyperbolic and polynomial
        // x ln(L)^k (part 7).
        if (Id r = antiderParamPolyExpTrig(f); r != NIL) return r;
        if (Id r = antiderParamPolyTrigTrig(f); r != NIL) return r;
        if (Id r = antiderParamPolyLn(f); r != NIL) return r;
        // Symbolic exponent families (part 8).
        if (Id r = antiderParamSymPow(f); r != NIL) return r;
        // Polynomial x inverse trig/hyperbolic (part 9).
        if (Id r = antiderParamPolyInv(f); r != NIL) return r;
        // Trig/hyperbolic powers of an affine argument (part 10).
        if (Id r = antiderParamTrigPow(f); r != NIL) return r;
        // Exponential-base families (part 12): P(x)*prod c^L
        // with an optional trig/hyperbolic factor or power,
        // coeff*E*(ct+ec*E)^c, and (u+-v)^k expansions.
        if (Id r = antiderParamExpBase(f); r != NIL) return r;
        if (Id r = antiderParamExpShiftPow(f, depth); r != NIL)
            return r;
        if (Id r = antiderParamExpPowSum(f, depth); r != NIL)
            return r;
        // Trig/hyperbolic rational families (part 13).
        if (Id r = antiderParamTrigRat(f, depth); r != NIL)
            return r;
        // Derivative substitution, coeff/(D*sqrt(Q)) and
        // ln(L)/(affine)^k (part 14).
        if (Id r = antiderParamDerivSubst(f, depth); r != NIL)
            return r;
        if (Id r = antiderParamInvAffineSqrtQuad(f); r != NIL)
            return r;
        if (Id r = antiderParamLnOverAffinePow(f, depth); r != NIL)
            return r;
        // Odd u = sqrt(A*x^2+C) substitution and inverse
        // trig/hyperbolic of sqrt((L-a)/(L+a)) (part 17).
        if (Id r = antiderParamOddSqrtQuad(f, depth); r != NIL)
            return r;
        if (Id r = antiderParamInvTrigSqrtRatio(f); r != NIL)
            return r;
        // Homogeneous rational scaling (part 18).
        if (Id r = antiderParamHomogeneous(f, depth); r != NIL)
            return r;
        // Parametric even quartic (part 31).
        if (Id r = antiderParamEvenQuartic(f); r != NIL)
            return r;
        // Part 19: numeric-denominator rational, exp /
        // sqrt-ratio / Euler substitutions.
        if (Id r = antiderParamPart19(f, depth); r != NIL)
            return r;
        // Logarithmic derivative c*D'/D^e as a product (round 497).
        if (Id r = antiderParamLogDeriv(f); r != NIL) return r;
        // Binomial differential via symbolic 2F1 (round 499),
        // then its exponential analogue (round 500).
        if (Id r = antiderParamBinomialHyp(f); r != NIL) return r;
        if (Id r = antiderParamExpBinomialHyp(f); r != NIL)
            return r;
        // Polynomial x quadratic^symbolic via 2F1 (round 501).
        if (Id r = antiderParamQuadPowHyp(f); r != NIL)
            return r;
        // sin^p*cos^q / sinh^p*cosh^q via 2F1 (round 502).
        if (Id r = antiderParamTrigPowHyp(f); r != NIL)
            return r;
        // C*atan(L)/M, symbolic affine L, M (round 503).
        if (Id r = antiderParamAtanLinOverLin(f); r != NIL)
            return r;
        // tan/cot x trig binomial power via 2F1 (round 504).
        if (Id r = antiderParamTrigBinomialHyp(f); r != NIL)
            return r;
        // Palindromic quartic sqrt, symbolic coeffs (round 505).
        if (Id r = antiderParamPalindromicQuartic(f); r != NIL)
            return r;
        // C*(ln U)^n*R, R/U' x-free, via cgammainc (round 506).
        if (Id r = antiderParamLogPowGamma(f); r != NIL) return r;
        // C/((A+B*u^(2n))*sqrt(H-k*u^2)) via atan (round 507).
        if (Id r = antiderParamAtanBinomialRoot(f); r != NIL)
            return r;
        // C*exp(m*x+d)*R(sin L,cos L), symbolic alpha (round 508).
        if (Id r = antiderParamExpTrigHyp(f); r != NIL) return r;
        return NIL;
    }
    if (nd.op == Op::Div) {
        if (!t[nd.b].hasX) {
            const Id r = antiderParam(nd.a, depth + 1);
            return r == NIL ? NIL : dv(r, nd.b);
        }
        if (!t[nd.a].hasX) {
            const Id num = nd.a, den = nd.b;
            Id A, B;
            if (linParam(den, A, B) && !isC(A, 0))
                return dv(mul(num, mk(Op::Ln, mk(Op::Abs, den))), A);
            const Node dn = t[den];
            if (dn.op == Op::PowI && linParam(dn.a, A, B) && !isC(A, 0)) {
                if (dn.n == 1) return dv(mul(num, mk(Op::Ln, mk(Op::Abs, dn.a))), A);
                return dv(mul(num, ipw(dn.a, 1 - dn.n)),
                          mul(A, cst(static_cast<long double>(1 - dn.n))));
            }
            if (dn.op == Op::Pow && !t[dn.b].hasX && linParam(dn.a, A, B) && !isC(A, 0))
                return dv(mul(num, pw(dn.a, sub(cst(1), dn.b))),
                          mul(A, sub(cst(1), dn.b)));
            if (dn.op == Op::Sqrt && linParam(dn.a, A, B) && !isC(A, 0))
                return dv(mul(mul(cst(2), num), mk(Op::Sqrt, dn.a)), A);
            if (dn.op == Op::Exp && linParam(dn.a, A, B) && !isC(A, 0))
                return dv(ng(mul(num, mk(Op::Exp, ng(dn.a)))), A);
            if (!hasParam(den) && !t[den].hasY) {
                const Id r = antider(dv(cst(1), den), depth + 1);
                if (r != NIL) return mul(num, r);
            }
        }
        // Rational in one exponential factor (part 12):
        // c/(ec*E+ct), c*E/(ec*E+ct), c*E/sqrt(ec*E^2+ct),
        // c/sqrt(ec*E^2+ct). cosh(L)+sinh(L) = exp(L) and
        // cosh(L)-sinh(L) = exp(-L) read the same way.
        {
            const Node dn0 = t[nd.b];
            if ((dn0.op == Op::Add || dn0.op == Op::Sub) &&
                ((t[dn0.a].op == Op::Cosh && t[dn0.b].op == Op::Sinh) ||
                 (t[dn0.a].op == Op::Sinh && t[dn0.b].op == Op::Cosh)) &&
                sameExpr(t[dn0.a].a, t[dn0.b].a)) {
                const bool coshFirst = t[dn0.a].op == Op::Cosh;
                // cosh+sinh = e^L, sinh-cosh = -e^-L,
                // cosh-sinh = e^-L, sinh+cosh = e^L.
                const int sgn = (dn0.op == Op::Add) ? 1
                                : coshFirst        ? 1
                                                   : -1;
                const Id L = t[dn0.a].a;
                const Id conv = mul(nd.a, mk(Op::Exp,
                                             dn0.op == Op::Add
                                                 ? ng(L)
                                                 : L));
                const std::size_t condMark = conds.size();
                const Id r = antiderParam(conv, depth + 1);
                if (r != NIL) return sgn < 0 ? ng(r) : r;
                conds.resize(condMark);
            }
            const std::size_t condMark = conds.size();
            if (Id r = antiderParamExpRat(nd.a, nd.b, depth);
                r != NIL)
                return r;
            conds.resize(condMark);
        }
        // Affine numerator over a symbolic quadratic (part 2),
        // over sqrt(Q) (part 4), or polynomial over a binomial
        // denominator x^m*(alpha*x^n+beta) (part 11).
        {
            const std::size_t condMark = conds.size();
            if (Id r = antiderParamQuad(nd.a, nd.b); r != NIL) return r;
            conds.resize(condMark);
            if (Id r = antiderParamBinomial(nd.a, nd.b); r != NIL)
                return r;
            conds.resize(condMark);
            int e;
            if (powIntExp(nd.b, e) && e >= 2 && e <= 8) {
                if (Id r = antiderParamQuadPow(nd.a, t[nd.b].a, e);
                    r != NIL)
                    return r;
                conds.resize(condMark);
            }
            // P(x)/(x^s*Q^k) (part 16).
            if (Id r = antiderParamMonoQuadPow(f); r != NIL)
                return r;
            conds.resize(condMark);
        }
        const Node dn = t[nd.b];
        if (dn.op == Op::Sqrt ||
            (dn.op == Op::Pow && isC(dn.b, 0.5L))) {
            if (Id r = antiderParamAffineOverSqrtQuad(nd.a, dn.a); r != NIL)
                return r;
        }
        // P(x)/exp(L) = P(x)*exp(-L) (part 6); a trig/hyperbolic
        // factor in the numerator keeps the product form.
        if (dn.op == Op::Exp) {
            if (Id r = antiderParamPolyExpTrig(
                    mul(nd.a, mk(Op::Exp, ng(dn.a)))); r != NIL)
                return r;
        }
        // P/L, P/L^n, P/L^c, P/sqrt(L), ln(L)^c/L (part 8): read
        // as a product with the reciprocal power.
        {
            Id conv = 0;
            Id A, B;
            if (dn.op == Op::Pow && !t[dn.b].hasX)
                conv = mul(nd.a, pw(dn.a, ng(dn.b)));
            else if (dn.op == Op::PowI)
                conv = mul(nd.a, ipw(dn.a, -dn.n));
            else if (dn.op == Op::Sqrt)
                conv = mul(nd.a, pw(dn.a, cst(-0.5L)));
            else if (linParam(nd.b, A, B) && !isC(A, 0))
                conv = mul(nd.a, ipw(nd.b, -1));
            if (conv) {
                if (Id r = antiderParamSymPow(conv); r != NIL)
                    return r;
                // P/tan(L)^k, P/tanh(L)^k read as negative
                // powers (part 10; x-free P only).
                if (Id r = antiderParamTrigPow(conv); r != NIL)
                    return r;
            }
        }
        // Denominator an exponential monomial (part 12):
        // num/(coeff*prod c^L) read as num times the reciprocal
        // factors -- x/a^x, sin(a*x)/b^x, (a^x-b^x)^2/(a^x*b^x).
        if (t[nd.a].op != Op::Div) {
            Id dcoeff;
            std::vector<ExpBaseFactor> dex;
            if (parseExpMonomial(nd.b, dcoeff, dex) && !dex.empty()) {
                Id conv = dv(nd.a, dcoeff);
                for (const ExpBaseFactor& e : dex)
                    conv = mul(conv, expBaseScaled(e, -1));
                const std::size_t condMark = conds.size();
                const Id r = antiderParam(conv, depth + 1);
                if (r != NIL) return r;
                conds.resize(condMark);
            }
        }
        // Trig/hyperbolic rational families (part 13).
        if (Id r = antiderParamTrigRat(f, depth); r != NIL)
            return r;
        // Derivative substitution, coeff/(D*sqrt(Q)) and
        // ln(L)/(affine)^k (part 14).
        if (Id r = antiderParamDerivSubst(f, depth); r != NIL)
            return r;
        if (Id r = antiderParamInvAffineSqrtQuad(f); r != NIL)
            return r;
        if (Id r = antiderParamLnOverAffinePow(f, depth); r != NIL)
            return r;
        // Odd u = sqrt(A*x^2+C) substitution and inverse
        // trig/hyperbolic of sqrt((L-a)/(L+a)) (part 17).
        if (Id r = antiderParamOddSqrtQuad(f, depth); r != NIL)
            return r;
        if (Id r = antiderParamInvTrigSqrtRatio(f); r != NIL)
            return r;
        // Homogeneous rational scaling, then late numerator
        // coefficient extraction (part 18).
        if (Id r = antiderParamHomogeneous(f, depth); r != NIL)
            return r;
        if (Id r = antiderParamDivCoeff(f, depth); r != NIL)
            return r;
        // Parametric even quartic (part 31).
        if (Id r = antiderParamEvenQuartic(f); r != NIL)
            return r;
        // Part 19: numeric-denominator rational, exp /
        // sqrt-ratio / Euler substitutions.
        if (Id r = antiderParamPart19(f, depth); r != NIL)
            return r;
        // Logarithmic derivative c*D'/D^e (round 497).
        if (Id r = antiderParamLogDeriv(f); r != NIL) return r;
        // Binomial differential via symbolic 2F1 (round 499),
        // then its exponential analogue (round 500).
        if (Id r = antiderParamBinomialHyp(f); r != NIL) return r;
        if (Id r = antiderParamExpBinomialHyp(f); r != NIL)
            return r;
        // Polynomial x quadratic^symbolic via 2F1 (round 501).
        if (Id r = antiderParamQuadPowHyp(f); r != NIL)
            return r;
        // sin^p*cos^q / sinh^p*cosh^q via 2F1 (round 502).
        if (Id r = antiderParamTrigPowHyp(f); r != NIL)
            return r;
        // C*atan(L)/M, symbolic affine L, M (round 503).
        if (Id r = antiderParamAtanLinOverLin(f); r != NIL)
            return r;
        // tan/cot x trig binomial power via 2F1 (round 504).
        if (Id r = antiderParamTrigBinomialHyp(f); r != NIL)
            return r;
        // Palindromic quartic sqrt, symbolic coeffs (round 505).
        if (Id r = antiderParamPalindromicQuartic(f); r != NIL)
            return r;
        // C*(ln U)^n*R, R/U' x-free, via cgammainc (round 506).
        if (Id r = antiderParamLogPowGamma(f); r != NIL) return r;
        // C/((A+B*u^(2n))*sqrt(H-k*u^2)) via atan (round 507).
        if (Id r = antiderParamAtanBinomialRoot(f); r != NIL)
            return r;
        // C*exp(m*x+d)*R(sin L,cos L), symbolic alpha (round 508).
        if (Id r = antiderParamExpTrigHyp(f); r != NIL) return r;
        return NIL;
    }
    // (u+-v)^k with u, v exponential monomials (part 12).
    if (nd.op == Op::PowI && nd.n >= 2 && nd.n <= 4) {
        if (Id r = antiderParamExpPowSum(f, depth); r != NIL)
            return r;
        // Bare power of a trig-rational sum, e.g.
        // (a*sec(L)^2-sin(2L))^2 (round 498, shape (v)).
        if (Id r = antiderParamTrigRat(f, depth); r != NIL)
            return r;
    }
    // Q^-1 / Q^-1/2 / sqrt(Q) with Q a symbolic quadratic
    // (parts 2 and 4).
    if ((nd.op == Op::PowI && nd.n == -1) ||
        (nd.op == Op::Pow && isC(nd.b, -1))) {
        const std::size_t condMark = conds.size();
        if (Id r = antiderParamQuad(cst(1), nd.a); r != NIL) return r;
        conds.resize(condMark);
        if (Id r = antiderParamBinomial(cst(1), nd.a); r != NIL)
            return r;
        conds.resize(condMark);
    }
    if (nd.op == Op::Pow && isC(nd.b, -0.5L)) {
        if (Id r = antiderParamAffineOverSqrtQuad(cst(1), nd.a); r != NIL)
            return r;
    }
    // Q^-k alone, k >= 2 (part 15).
    {
        int e;
        if (powIntExp(f, e) && e <= -2 && e >= -8) {
            const std::size_t condMark = conds.size();
            if (Id r = antiderParamQuadPow(cst(1), nd.a, -e);
                r != NIL)
                return r;
            conds.resize(condMark);
        }
    }
    // P(x)/(x^s*Q^k) bare, e.g. (x*(a+x^2))^-1 (part 16).
    if (Id r = antiderParamMonoQuadPow(f); r != NIL) return r;
    if ((nd.op == Op::PowI && nd.n < 0) ||
        (nd.op == Op::Pow && !t[nd.b].hasX && isC(nd.b, -1))) {
        if (Id r = antiderParamTrigRat(f, depth); r != NIL)
            return r;
    }
    if (nd.op == Op::Sqrt || (nd.op == Op::Pow && isC(nd.b, 0.5L))) {
        if (Id r = antiderParamSqrtQuad(nd.a); r != NIL) return r;
    }
    // ln(L)^k alone (part 7; k = 1 also matches below).
    if (Id r = antiderParamPolyLn(f); r != NIL) return r;
    // Trig/hyperbolic power alone (part 10).
    if (Id r = antiderParamTrigPow(f); r != NIL) return r;
    // (sqrt(L))^c / (L^r)^c alone (part 8 nested power).
    if (nd.op == Op::Pow &&
        (t[nd.a].op == Op::Sqrt || t[nd.a].op == Op::Pow)) {
        if (Id r = antiderParamSymPow(f); r != NIL) return r;
    }
    // Inverse trig/hyperbolic of sqrt((L-a)/(L+a)) alone
    // (part 17).
    if (Id r = antiderParamInvTrigSqrtRatio(f); r != NIL)
        return r;
    // Homogeneous rational scaling alone (part 18).
    if (Id r = antiderParamHomogeneous(f, depth); r != NIL)
        return r;
    // Parametric even quartic alone (part 31).
    if (Id r = antiderParamEvenQuartic(f); r != NIL) return r;
    // Part 19 alone (e.g. a bare sqrt(Q) quotient shape).
    if (Id r = antiderParamPart19(f, depth); r != NIL) return r;
    // exp of a symbolic quadratic (round 927).
    if (nd.op == Op::Exp) {
        if (Id r = antiderParamExpQuad(f); r != NIL) return r;
    }
    // sin/cos of a symbolic quadratic (round 928).
    if (nd.op == Op::Sin || nd.op == Op::Cos) {
        if (Id r = antiderParamTrigQuad(f); r != NIL) return r;
    }
    // Elementary function of an affine argument L = A*x+B.
    {
        Id A, B;
        const bool aff = linParam(nd.a, A, B) && !isC(A, 0);
        const Id L = nd.a;
        if (aff) {
            switch (nd.op) {
                case Op::Exp: return dv(f, A);
                case Op::Sin: return dv(ng(mk(Op::Cos, L)), A);
                case Op::Cos: return dv(mk(Op::Sin, L), A);
                case Op::Sinh: return dv(mk(Op::Cosh, L), A);
                case Op::Cosh: return dv(mk(Op::Sinh, L), A);
                case Op::Tan: return dv(ng(mk(Op::Ln, mk(Op::Abs, mk(Op::Cos, L)))), A);
                case Op::Tanh: return dv(mk(Op::Ln, mk(Op::Cosh, L)), A);
                case Op::Ln: return dv(sub(mul(L, f), L), A);
                case Op::Sqrt:
                    return dv(mul(mul(cst(2), L), f), mul(cst(3), A));
                case Op::Cbrt:
                    return dv(mul(mul(cst(3), L), f), mul(cst(4), A));
                case Op::Atan:
                    return dv(sub(mul(L, f),
                                  mul(cst(0.5L), mk(Op::Ln, add(cst(1), ipw(L, 2))))), A);
                case Op::Asin:
                    return dv(add(mul(L, f), mk(Op::Sqrt, sub(cst(1), ipw(L, 2)))), A);
                case Op::Acos:
                    return dv(sub(mul(L, f), mk(Op::Sqrt, sub(cst(1), ipw(L, 2)))), A);
                case Op::Atanh:
                    return dv(add(mul(L, f),
                                  mul(cst(0.5L), mk(Op::Ln, sub(cst(1), ipw(L, 2))))), A);
                case Op::Asinh:
                    return dv(sub(mul(L, f), mk(Op::Sqrt, add(cst(1), ipw(L, 2)))), A);
                case Op::Acosh:
                    return dv(sub(mul(L, f), mk(Op::Sqrt, sub(ipw(L, 2), cst(1)))), A);
                case Op::PowI:
                    if (nd.n == -1) return dv(mk(Op::Ln, mk(Op::Abs, L)), A);
                    return dv(ipw(L, nd.n + 1),
                              mul(A, cst(static_cast<long double>(nd.n + 1))));
                case Op::Pow:
                    if (!t[nd.b].hasX)
                        return dv(pw(L, add(nd.b, cst(1))), mul(A, add(nd.b, cst(1))));
                    break;
                default: break;
            }
        }
        // a^L with x-free base a (a > 0, a != 1): a^L/(A*ln(a)).
        if (nd.op == Op::Pow && !t[nd.a].hasX && linParam(nd.b, A, B) && !isC(A, 0))
            return dv(f, mul(A, mk(Op::Ln, nd.a)));
    }
    // Bare binomial power (A+B*x^q)^r (round 499), then its
    // exponential analogue (round 500).
    if (Id r = antiderParamBinomialHyp(f); r != NIL) return r;
    if (Id r = antiderParamExpBinomialHyp(f); r != NIL) return r;
    // Bare quadratic^symbolic via 2F1 (round 501).
    if (Id r = antiderParamQuadPowHyp(f); r != NIL) return r;
    // Bare sin^p / tan^p / sinh^p via 2F1 (round 502).
    if (Id r = antiderParamTrigPowHyp(f); r != NIL) return r;
    // Bare (ln U)^n via cgammainc (round 506).
    if (Id r = antiderParamLogPowGamma(f); r != NIL) return r;
    return NIL;
}
