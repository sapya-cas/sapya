// integrate_dispatch.hpp -- inline definitions of struct Engine
// members declared in symbolic.hpp (split phase 2, round 522).
// Ordered dispatch of the integration rules. Order is semantic
// (shadowing, grade A): edit serially, one agent at a time.
// Included by symbolic.hpp after the class definition; not a
// standalone header.
inline Id Engine::antider(Id i, int depth) {
    if (depth > 40) return NIL;
    bool top = false;
    AntiderFailKey key{};
    const bool entered = antiderEnter(i, depth, 0, top, key);
    Id r = NIL;
    if (entered) {
        try {
            r = antiderImpl(i, depth);
            // Late atan(sqrt(L+1)-sqrt(L)) angle identity
            // (round 549): only on NIL, first among late rules.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? atanRootDiffAntiderT<long double>(i, depth)
                             : atanRootDiffAntiderT<double>(i, depth);
            // Late asin/acos/atan(u/sqrt(A+B*u^2)), u affine,
            // by parts (round 550): only on NIL.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? invTrigRatioQuadAntiderT<long double>(i, depth)
                             : invTrigRatioQuadAntiderT<double>(i, depth);
            // Late cf*u*ln(p*u+q*w)/w, w = sqrt(A+B*u^2), u affine,
            // by parts (round 551): only on NIL.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? lnRootQuadAntiderT<long double>(i, depth)
                             : lnRootQuadAntiderT<double>(i, depth);
            // Late cf*ln(a+b*u*w), w = sqrt(A+B*u^2), u affine,
            // by parts + two rational quartics (round 552):
            // only on NIL.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? lnProdRootQuadAntiderT<long double>(i, depth)
                             : lnProdRootQuadAntiderT<double>(i, depth);
            // Late cf*(a1*ln(p*u+q*w)+a0)/(C+D*u^2)^(3/2),
            // p^2 = q^2*B, by parts (round 553): only on NIL.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? lnRootQuadHalfPowAntiderT<long double>(i, depth)
                             : lnRootQuadHalfPowAntiderT<double>(i, depth);
            // Late cf*(a1*asin/acos(k*(sqrt(L+c)-sqrt(L)))+a0),
            // L affine, c > 0, by parts in t=(sqrt(L+c)+
            // sqrt(L))/sqrt(c) (round 554): only on NIL.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? asinAcosRootDiffAntiderT<long double>(i, depth)
                             : asinAcosRootDiffAntiderT<double>(i, depth);
            // Late cf*P(x)/(asin/acos(u)) and cf*P(x)/(asin/acos(u)*
            // sqrt(A*(1-u^2))), u affine, P polynomial (round 555):
            // v = asin/acos(u) turns both into a trig polynomial
            // over v (Si/Ci/ln). Only on NIL.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? invTrigPolyOverAntiderT<long double>(i, depth)
                             : invTrigPolyOverAntiderT<double>(i, depth);
            // Late cf*(a1*ln(k*T(L))+a0)/(1+s*T(L)), T = sin/cos,
            // s = +/-1, L affine, k > 0, by half-angle substitution
            // (round 556): only on NIL.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? lnTrigOverOnePlusTrigAntiderT<long double>(i, depth)
                             : lnTrigOverOnePlusTrigAntiderT<double>(i, depth);
            // Late rationalizing substitution u = L^(1/n) for
            // fractional powers of one affine base (round 533):
            // only on NIL, so no lean form is ever shadowed.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? fracPowSubstAntiderT<long double>(i, depth)
                             : fracPowSubstAntiderT<double>(i, depth);
            // Late special-node composition (round 535): partial
            // fractions times exp, trig/x^n reduction, exp*ln
            // parts, x^n*e^(a*x^2) reduction, dilog form for
            // (alpha*x+beta)/(1+s*e^L).  Only on NIL; before the
            // general substitution so direct forms stay lean
            // (no ln(exp(x)) back-substitution nesting), while
            // substituted transforms still reach it recursively.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? specialComposeAntiderT<long double>(i, depth)
                             : specialComposeAntiderT<double>(i, depth);
            // Late Risch exponential exact-derivative step
            // (round 536): f = R*exp(G), solve h' + h*G' + c*G'/G
            // = R for h in a finite basis, F = h*exp(G) + c*Ei(G).
            // Only on NIL; before the general substitution so the
            // direct form stays lean.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? rischExpAntiderT<long double>(i, depth)
                             : rischExpAntiderT<double>(i, depth);
            // Late exact-derivative basis step (round 537):
            // antiderivative in the span of atom/subexpression-
            // derived basis functions, coefficients solved from
            // F' = f sampled.  Only on NIL; before the general
            // substitution so direct forms stay lean.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? exactBasisAntiderT<long double>(i, depth)
                             : exactBasisAntiderT<double>(i, depth);
            // Late monomial x trig/exp of a*x^n+b via incomplete
            // gamma, and x*ln(k*x)/sqrt(A*x^2+c) (round 538):
            // only on NIL; before the general substitution so the
            // direct shallow form wins over a nested back-
            // substitution through ln x layers.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? gammaPowAntiderT<long double>(i, depth)
                             : gammaPowAntiderT<double>(i, depth);
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? lnRootAntiderT<long double>(i, depth)
                             : lnRootAntiderT<double>(i, depth);
            // Late ln(L +- sqrt(L^2+c)) -> asinh/acosh
            // normalisation (round 539): only on NIL.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? lnAsinhNormAntiderT<long double>(i, depth)
                             : lnAsinhNormAntiderT<double>(i, depth);
            // Late (l1*ln(u)+l0)*k/(u^2*sqrt(A+B*u^2)), u the
            // affine log argument (round 546): only on NIL, and
            // before the general substitution so the direct
            // shallow form wins over a nested back-substitution
            // through ln x layers (measured: ~40 exp(ln(...))
            // layers when this ran after lateSubst, cf. round
            // 538).  Distributed pieces still reach it through
            // the recursive antider calls.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? lnQuadInvSqAntiderT<long double>(i, depth)
                             : lnQuadInvSqAntiderT<double>(i, depth);
            // Late general substitution u = g(x) + normalisation /
            // expansion rewrites (round 534): only on NIL, so no
            // lean form is ever shadowed.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? lateSubstAntiderT<long double>(i, depth)
                             : lateSubstAntiderT<double>(i, depth);
            // Late exp(c*atan(u))*P(u)/(1+u^2)^((2m+1)/2),
            // u affine, deg P <= 2m-1 (round 541): only on NIL,
            // after lateSubst; before sqrtSpellDist so pieces
            // distributed by it reach this rule recursively.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? expAtanHalfPowAntiderT<long double>(i, depth)
                             : expAtanHalfPowAntiderT<double>(i, depth);
            // Late asin/acos(u)*ln(alpha*u), u affine (round
            // 542): only on NIL, after the round 541 rule and
            // before sqrtSpellDist so distributed pieces reach
            // it recursively.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? asinAcosLnPropAntiderT<long double>(i, depth)
                             : asinAcosLnPropAntiderT<double>(i, depth);
            // Late P(u)*exp(c*asin/acos(u))/sqrt(1-u^2), u
            // affine, deg P <= 8 (round 544): only on NIL,
            // after the round 542 rule and before sqrtSpellDist
            // so distributed pieces reach it recursively.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? expAsinAcosPolyAntiderT<long double>(i, depth)
                             : expAsinAcosPolyAntiderT<double>(i, depth);
            // Late inverse-trig x polynomial over the matching
            // quadratic half-power (round 545): asin/acos(u) *
            // P(u)/(1+u^2)^(3/2) with P even, atan(u) * P(u)/
            // sqrt(1-u^2) with P odd, u affine.  Only on NIL,
            // after the round 544 rule and before sqrtSpellDist
            // so distributed pieces reach it recursively.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? invTrigHalfQuadAntiderT<long double>(i, depth)
                             : invTrigHalfQuadAntiderT<double>(i, depth);
            // Late (a1*atan(u)+a0)*k/(u^2*sqrt(A+B*u^2)) and
            // (a1*atan(u)+a0)*k*u/sqrt(A+B*u^2), u the affine
            // atan argument (round 547): only on NIL, after
            // the round 545 rule (whose x*atan(u)/sqrt(1-u^2)
            // form is leaner) and before sqrtSpellDist.
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? atanQuadAntiderT<long double>(i, depth)
                             : atanQuadAntiderT<double>(i, depth);
            // Last: half-integer-power sqrt spelling + sum
            // distribution over a common denominator/factor
            // (round 540).  After lateSubst so it never shadows
            // a form the substitution already closes (measured:
            // one Timofeev case got a worse Appell form when this
            // ran before lateSubst).
            if (r == NIL && !antiderBudgetHit)
                r = kPrecise ? sqrtSpellDistAntiderT<long double>(i, depth, top)
                             : sqrtSpellDistAntiderT<double>(i, depth, top);
        } catch (const std::exception&) {
            r = NIL;
        }
    }
    antiderLeave(top, entered, key, r);
    return r;
}
inline Id Engine::antiderImpl(Id i, int depth) {
    const Node nd = t[i];
    if (!nd.hasX) return mul(i, X);
    // Round 566: delta terms integrate to steps (diracAntider);
    // a top piecewise delegates so branch deltas are reached
    // through the branch antiderivative below.
    if (nd.op != Op::Pw && scanOp(i, Op::Dirac))
        return diracAntider(i, depth, false);
    if (auto it = dmap.find(i); it != dmap.end()) {
        auto [g, k] = it->second;
        if (k == 1) return g;
        if (auto jt = dnode.find({g, k - 1}); jt != dnode.end()) return jt->second;
        Id r = g;
        for (int j = 1; j < k; ++j) r = diff(r);
        return r;
    }
    if (nd.op == Op::Pw) {
        // Continuous antiderivative (scope (e)): branchwise F, G
        // with the right branch shifted by F(t) - G(t) so the
        // pieces meet at the threshold. A singular meeting point
        // (non-finite constant) refuses: quadrature / Int node.
        const Id F = antider(nd.a, depth + 1);
        if (F == NIL) return NIL;
        const Id G = antider(nd.c, depth + 1);
        if (G == NIL) return NIL;
        std::unordered_map<Id, Id> m1, m2;
        const Id Ft = substX(F, nd.b, m1), Gt = substX(G, nd.b, m2);
        if (Ft == NIL || Gt == NIL) return NIL;
        const Id C = sub(Ft, Gt);
        std::unordered_map<Id, char> seen;
        if (hasNonFiniteConst(C, seen) || boundNonFinite(C)) return NIL;
        return piecewiseNode(F, nd.b, add(G, C));
    }
    // Round 1172 (robustness sweep): narrow Lorentzian written as
    // (alpha*x+beta)/((p*x+q)^2+d) with |d| tiny against the centre
    // scale. Every expanded-coefficient path loses d against q^2
    // (0.36+1e-24 folds to 0.36 in double and in long double), so
    // the discriminant comes out as rounding noise and the closed
    // form is silently wrong in both modes: int(1e-12/((x-0.6)^2
    // +1e-24),1) at x=1 returned 6.766 std / 0.0396 precise for
    // pi, non-monotone in between (round 1169 probe). Read d off
    // the written tree instead and use the exact form with
    // u = p*x+q, gamma = beta-alpha*q/p:
    //   alpha/(2*s*p) ln|s*u^2+d|
    //     + gamma/(p*sqrt(s*d)) atan(u*sqrt(s/d))      (d > 0)
    //   log-ratio form with sqrt(-s*d)                 (d < 0)
    // Only fires when sqrt(|d|/s) <= 1e-3*max(1,|centre|), where
    // the expanded paths are already unreliable; wider Lorentzians
    // keep their previous form byte-identical. Domain: Q != 0 on
    // the interval, as in the integrand (d > 0: everywhere).
    {
        Id num = NIL, den = NIL;
        if (nd.op == Op::Div) { num = nd.a; den = nd.b; }
        else if (nd.op == Op::Mul && t[nd.a].op == Op::Const &&
                 t[nd.b].op == Op::PowI && t[nd.b].n == -1) {
            num = nd.a; den = t[nd.b].a;
        } else if (nd.op == Op::Mul && t[nd.b].op == Op::Const &&
                   t[nd.a].op == Op::PowI && t[nd.a].n == -1) {
            num = nd.b; den = t[nd.a].a;
        }
        if (num != NIL && den != NIL) {
            auto squareOf = [&](Id id, Id& aff, long double& sc) -> bool {
                sc = 1.0L;
                if (t[id].op == Op::Mul && t[t[id].a].op == Op::Const) {
                    sc = t[t[id].a].v; id = t[id].b;
                } else if (t[id].op == Op::Mul &&
                           t[t[id].b].op == Op::Const) {
                    sc = t[t[id].b].v; id = t[id].a;
                }
                if (t[id].op == Op::PowI && t[id].n == 2) {
                    aff = t[id].a; return true;
                }
                if (t[id].op == Op::Pow && t[t[id].b].op == Op::Const &&
                    t[t[id].b].v == 2.0L) {
                    aff = t[id].a; return true;
                }
                if (t[id].op == Op::Mul && t[id].a == t[id].b) {
                    aff = t[id].a; return true;
                }
                return false;
            };
            Id aff = NIL, rest = NIL;
            long double sc = 1.0L, d = 0.0L;
            bool haveD = false;
            const Node dn = t[den];
            if (dn.op == Op::Add || dn.op == Op::Sub) {
                const long double sgn = dn.op == Op::Add ? 1.0L : -1.0L;
                if (squareOf(dn.a, aff, sc) && !t[dn.b].hasX &&
                    !hasUnboundParam(dn.b)) {
                    try { d = sgn * evalL(dn.b); haveD = true; }
                    catch (const std::exception&) {}
                    rest = dn.b;
                } else if (dn.op == Op::Add && squareOf(dn.b, aff, sc) &&
                           !t[dn.a].hasX && !hasUnboundParam(dn.a)) {
                    try { d = evalL(dn.a); haveD = true; }
                    catch (const std::exception&) {}
                    rest = dn.a;
                }
            }
            long double alpha = 0, beta = 0, pp = 0, qq = 0;
            if (haveD && rest != NIL && d != 0.0L && sc > 0.0L &&
                std::isfinite(d) && std::isfinite(sc) &&
                linL(num, alpha, beta) && linL(aff, pp, qq) &&
                pp != 0.0L && std::isfinite(alpha) &&
                std::isfinite(beta) && std::isfinite(pp) &&
                std::isfinite(qq)) {
                const long double centre = -qq / pp;
                const long double w = std::sqrt(std::fabs(d) / sc);
                if (w <= 1e-3L * std::max(1.0L, std::fabs(centre))) {
                    const long double gamma = beta - alpha * qq / pp;
                    Id res = NIL;
                    if (alpha != 0.0L)
                        res = plus(res, mul(cst(alpha / (2.0L * sc * pp)),
                                            mk(Op::Ln, mk(Op::Abs, den))));
                    if (gamma != 0.0L) {
                        if (d > 0.0L) {
                            const long double sd = std::sqrt(sc * d);
                            res = plus(res, mul(
                                cst(gamma / (pp * sd)),
                                mk(Op::Atan, mul(cst(std::sqrt(sc / d)),
                                                 aff))));
                        } else {
                            const long double e = -d;
                            const long double se = std::sqrt(sc * e);
                            const Id wu = mul(cst(std::sqrt(sc / e)), aff);
                            res = plus(res, mul(
                                cst(gamma / (2.0L * pp * se)),
                                mk(Op::Ln, mk(Op::Abs, dv(
                                    sub(wu, cst(1.0L)),
                                    add(wu, cst(1.0L)))))));
                        }
                    }
                    return res == NIL ? cst(0) : res;
                }
            }
        }
    }
    // Round 352: Pow(c, L) with constant c>0 and linear L becomes
    // Exp(ln(c)*L) and re-dispatches (c^x, e^x, e^x*sin(x), sin(x)/e^x...);
    // if NIL, continues with the original tree (quadrature in the caller).
    if (hasExpBasePow(i, 0)) {
        bool ch = false;
        const Id ni = expBaseNorm(i, 0, ch);
        if (ch) {
            if (Id r = antiderImpl(ni, depth + 1); r != NIL) return r;
        }
    }
    // Round 1017 (pre-debut robustness): c*(a*x+b)^k with integer
    // k > 318. pw() only spells PowI up to |exponent| <= 318, so a
    // larger integer power is Pow(base, k) and mono() below does
    // not recognise it: int(x^40000) fell through the generic
    // families, which pay dense-in-the-degree costs (3.6 s at
    // k = 40000, over 20 s at k = 100000, scaling ~k^2; the Python
    // host waits with it). The monomial rule is exact for every
    // integer k != -1 and an affine base; restricting to k > 318
    // keeps every previously reachable form byte-identical, and
    // the acceptance scan still verifies F' against f. Domain:
    // a polynomial, defined everywhere; no condition. The
    // coefficient keeps the mono() precision split (double by
    // default, long double in precise mode).
    {
        Id core = i;
        long double coef = 1.0L;
        if (nd.op == Op::Neg) { core = nd.a; coef = -1.0L; }
        else if (nd.op == Op::Mul && t[nd.a].op == Op::Const) {
            core = nd.b; coef = t[nd.a].v;
        } else if (nd.op == Op::Mul && t[nd.b].op == Op::Const) {
            core = nd.a; coef = t[nd.b].v;
        } else if (nd.op == Op::Div && t[nd.b].op == Op::Const &&
                   t[nd.b].v != 0.0L) {
            core = nd.a; coef = 1.0L / t[nd.b].v;
        }
        const Node cn = t[core];
        if (cn.op == Op::Pow && t[cn.b].op == Op::Const &&
            std::isfinite(coef)) {
            const long double kv = t[cn.b].v;
            double la, lb;
            if (kv > 318.0L && kv == std::floor(kv) &&
                lin(cn.a, la, lb) && la != 0.0 &&
                std::isfinite(la) && std::isfinite(lb)) {
                const long double cf = kPrecise
                    ? coef / (static_cast<long double>(la) * (kv + 1.0L))
                    : static_cast<long double>(
                          static_cast<double>(coef) /
                          (la * static_cast<double>(kv + 1.0L)));
                if (std::isfinite(cf) && cf != 0.0L)
                    return mul(cst(cf), pw(cn.a, cst(kv + 1.0L)));
            }
        }
    }
    // Round 1021 (pre-debut, grade-A recovery): cf*sqrt(x*(a+b*u)),
    // u = x^(1/3), a,b > 0 numeric -- also spelled
    // cf*sqrt(a*x + b*x^(4/3)), which did not close at all (the
    // Int node came back) while the factored spelling closed in
    // 114 leaves as a sum of t/(t^2-1)^k, t = sqrt((a+b*u)/(b*u))
    // (Timofeev #307, optimal 56).  With S = sqrt(x*(a+b*u)) the
    // closed form factors S times a polynomial in u plus one
    // atanh term (scaling of the a = b = 1 form; derivative
    // checked numerically across a,b before coding):
    //   F = S*(3/5*cf*x + 3a/(40b)*cf*u^2 - 7a^2/(80b^2)*cf*u
    //          + 7a^3/(64b^3)*cf)
    //       - 21a^4/(128b^4)*cf*sqrt(u*(a+b*u))
    //       - 21a^5/(256*b^(9/2))*cf*ln|(w-1)/(w+1)|,
    //         w = sqrt(b*u/(a+b*u))
    // The 1/u term of the factored form is S/u; it is written
    // as sqrt(u*(a+b*u))*(a+b*u)/|a+b*u|: on the second
    // component x < -(a/b)^3 of the integrand domain both u
    // and a+b*u are negative, so S/u is negative while the
    // bare sqrt is positive (the unsigned spelling has the
    // wrong derivative there and the acceptance scan, which
    // samples that component, rejects it), and the sign
    // factor (a+b*u)/|a+b*u| restores it while staying
    // regular at x = 0 (F(0) = 0, no 0*inf / 0/0 there).
    // The atanh term of the a = b = 1 form is written as the
    // log above with w = sqrt(b*u/(a+b*u)) (= sqrt(b)*u^2/S
    // for x > 0), real also where w > 1 on the second
    // component, where a plain atanh(w) would be NaN.
    // a <= 0, b <= 0 or parameter coefficients keep the previous
    // path byte-identical.  The acceptance scan still verifies
    // F' against f.
    {
        Id core = i;
        long double cf = 1.0L;
        if (nd.op == Op::Neg) { core = nd.a; cf = -1.0L; }
        else if (nd.op == Op::Mul && t[nd.a].op == Op::Const) {
            core = nd.b; cf = t[nd.a].v;
        } else if (nd.op == Op::Mul && t[nd.b].op == Op::Const) {
            core = nd.a; cf = t[nd.b].v;
        } else if (nd.op == Op::Div && t[nd.b].op == Op::Const &&
                   t[nd.b].v != 0.0L) {
            core = nd.a; cf = 1.0L / t[nd.b].v;
        }
        // Term classifier: kind 0 const, 1 x, 2 u = x^(1/3),
        // 3 x^(4/3); coefficient folded from Neg/Mul/Div by const.
        auto termOf = [&](Id id, long double& coef) -> int {
            coef = 1.0L;
            for (;;) {
                const Node n = t[id];
                if (n.op == Op::Neg) { coef = -coef; id = n.a; }
                else if (n.op == Op::Mul && t[n.a].op == Op::Const) {
                    coef *= t[n.a].v; id = n.b;
                } else if (n.op == Op::Mul && t[n.b].op == Op::Const) {
                    coef *= t[n.b].v; id = n.a;
                } else if (n.op == Op::Div && t[n.b].op == Op::Const &&
                           t[n.b].v != 0.0L) {
                    coef /= t[n.b].v; id = n.a;
                } else break;
            }
            const Node n = t[id];
            if (n.op == Op::Const) { coef *= n.v; return 0; }
            if (n.op == Op::Var) return 1;
            if (n.op == Op::Cbrt && t[n.a].op == Op::Var) return 2;
            if (n.op == Op::Pow && t[n.a].op == Op::Var &&
                t[n.b].op == Op::Const) {
                if (std::fabs(t[n.b].v - 1.0L / 3.0L) < 1e-12L) return 2;
                if (std::fabs(t[n.b].v - 4.0L / 3.0L) < 1e-12L) return 3;
            }
            return -1;
        };
        // a + b*u (either order, Add/Sub) from an affine node.
        auto affineU = [&](Id id, long double& a, long double& b) -> bool {
            const Node n = t[id];
            if (n.op != Op::Add && n.op != Op::Sub) return false;
            long double c1, c2;
            const int k1 = termOf(n.a, c1);
            int k2 = termOf(n.b, c2);
            if (n.op == Op::Sub) c2 = -c2;
            if (k1 == 0 && k2 == 2) { a = c1; b = c2; return true; }
            if (k1 == 2 && k2 == 0) { a = c2; b = c1; return true; }
            return false;
        };
        long double A = 0.0L, B = 0.0L;
        bool match = false;
        auto parseArg = [&](Id arg) -> bool {
            long double scale = 1.0L;
            for (;;) {
                const Node n = t[arg];
                if (n.op == Op::Neg) { scale = -scale; arg = n.a; }
                else if (n.op == Op::Mul && t[n.a].op == Op::Const) {
                    scale *= t[n.a].v; arg = n.b;
                } else if (n.op == Op::Mul && t[n.b].op == Op::Const) {
                    scale *= t[n.b].v; arg = n.a;
                } else break;
            }
            if (!(scale > 0.0L) || !std::isfinite(scale)) return false;
            const Node n = t[arg];
            if (n.op == Op::Mul) {
                long double cx;
                if (termOf(n.a, cx) == 1 && affineU(n.b, A, B)) {
                    A *= cx * scale; B *= cx * scale; return true;
                }
                if (termOf(n.b, cx) == 1 && affineU(n.a, A, B)) {
                    A *= cx * scale; B *= cx * scale; return true;
                }
                return false;
            }
            if (n.op == Op::Add || n.op == Op::Sub) {
                long double c1, c2;
                const int k1 = termOf(n.a, c1);
                int k2 = termOf(n.b, c2);
                if (n.op == Op::Sub) c2 = -c2;
                if (k1 == 1 && k2 == 3) { A = c1 * scale; B = c2 * scale; return true; }
                if (k1 == 3 && k2 == 1) { A = c2 * scale; B = c1 * scale; return true; }
            }
            return false;
        };
        const Node cn = t[core];
        if (cn.op == Op::Sqrt) match = parseArg(cn.a);
        else if (cn.op == Op::Pow && t[cn.b].op == Op::Const &&
                 t[cn.b].v == 0.5L)
            match = parseArg(cn.a);
        else if (cn.op == Op::Mul) {
            // sqrt(x)*sqrt(a+b*u) spelling, either order.
            auto isSqrtX = [&](Id id) {
                const Node n = t[id];
                return (n.op == Op::Sqrt && t[n.a].op == Op::Var) ||
                       (n.op == Op::Pow && t[n.a].op == Op::Var &&
                        t[n.b].op == Op::Const && t[n.b].v == 0.5L);
            };
            auto sqrtArg = [&](Id id, Id& arg) {
                const Node n = t[id];
                if (n.op == Op::Sqrt) { arg = n.a; return true; }
                if (n.op == Op::Pow && t[n.b].op == Op::Const &&
                    t[n.b].v == 0.5L) { arg = n.a; return true; }
                return false;
            };
            Id arg;
            if (isSqrtX(cn.a) && sqrtArg(cn.b, arg) && affineU(arg, A, B))
                match = true;
            else if (isSqrtX(cn.b) && sqrtArg(cn.a, arg) &&
                     affineU(arg, A, B))
                match = true;
        }
        if (match && std::isfinite(cf) && cf != 0.0L &&
            A > 0.0L && B > 0.0L && std::isfinite(A) && std::isfinite(B)) {
            auto cc = [&](long double v) {
                return cst(kPrecise ? v
                                    : static_cast<long double>(
                                          static_cast<double>(v)));
            };
            const Id u = pw(X, cst(1.0L / 3.0L));
            const Id linU = add(cc(A), mul(cc(B), u));
            const Id S = mk(Op::Sqrt, mul(X, linU));
            const long double a2 = A * A, a3 = a2 * A, a4 = a3 * A;
            const long double b2 = B * B, b3 = b2 * B, b4 = b3 * B;
            Id poly = mul(cc(cf * 3.0L / 5.0L), X);
            poly = add(poly, mul(cc(cf * 3.0L * A / (40.0L * B)),
                                 ipw(u, 2)));
            poly = add(poly, mul(cc(-cf * 7.0L * a2 / (80.0L * b2)), u));
            poly = add(poly, cc(cf * 7.0L * a3 / (64.0L * b3)));
            Id F = mul(S, poly);
            F = add(F, mul(cc(-cf * 21.0L * a4 / (128.0L * b4)),
                           mul(mk(Op::Sqrt, mul(u, linU)),
                               dv(linU, mk(Op::Abs, linU)))));
            const long double kAt = cf * 21.0L * a4 * A /
                                    (128.0L * b4 * std::sqrt(B));
            const Id w = mk(Op::Sqrt, dv(mul(cc(B), u), linU));
            F = add(F, mul(cc(-kAt / 2.0L),
                           mk(Op::Ln, mk(Op::Abs,
                                         dv(sub(w, cst(1.0L)),
                                            add(w, cst(1.0L)))))));
            return F;
        }
    }
    // Precise mode (item 9, part 3): monomials, polynomials and rationals
    // extract coefficients in long double (monoL/polyCoefL/ratCoefL/
    // ratIntegrateL); by default, the double wrappers reproduce the old path.
    // (c/k stay in function scope: reused in the exp(±c x²) branches.)
    double c;
    int k;
    if (kPrecise) {
        long double cL;
        if (monoL(i, cL, k)) return mul(cst(cL / (k + 1)), ipw(X, k + 1));
        std::vector<long double> co;
        if (polyCoefL(i, co)) return fromCoefL(co, 1);
    } else {
        if (mono(i, c, k)) return mul(cst(c / (k + 1)), ipw(X, k + 1));
        std::vector<double> co;
        if (polyCoef(i, co)) return fromCoef(co, 1);
    }
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Neg ||
        nd.op == Op::PowI) {  // polynomial ratio: division + partial fractions
        // Round 1019 (pre-debut, grade-A recovery): a numeric
        // rational of the form x^(n-1)*P(x^n)/Q(x^n), n >= 2,
        // integrates in the reduced variable u = x^n first:
        // int = (1/n) * G(x^n) with G' = P/Q.  Running partial
        // fractions at the full degree instead spelled e.g.
        // int(x^2/(13-6x^3+x^6)) as three numeric atan terms
        // (19 leaves) where (1/6)*atan((x^3-3)/2) is 8 -- one
        // of the two cases that took grade A from 636 to 634.
        // n is the gcd of the denominator exponents and of
        // (numerator exponent + 1), so the reduction is maximal
        // and the reduced rational never re-enters this rule.
        // Q(0) != 0 keeps the origin pole out: with Q(0) == 0
        // the back-substituted ln(x^n) form would shrink the
        // domain for odd n (ln|x| is the honest form there),
        // so those keep the full-degree path.  Numeric
        // coefficients only; parameter rationals keep their
        // later rules and conditions untouched.  On NIL from
        // the reduced integration the full-degree path below
        // runs exactly as before.
        auto powSubstRat = [&](auto N, auto D) -> Id {
            using T = typename decltype(N)::value_type;
            ptrim(N);
            ptrim(D);
            if (D.size() < 2 || D[0] == T(0)) return NIL;
            int n = 0;
            for (std::size_t e = 1; e < D.size(); ++e)
                if (D[e] != T(0)) n = std::gcd(n, static_cast<int>(e));
            bool numAny = false;
            for (std::size_t e = 0; e < N.size(); ++e)
                if (N[e] != T(0)) {
                    numAny = true;
                    n = std::gcd(n, static_cast<int>(e) + 1);
                }
            if (!numAny || n < 2) return NIL;
            std::vector<T> Nu, Du;
            for (std::size_t e = static_cast<std::size_t>(n) - 1;
                 e < N.size(); e += static_cast<std::size_t>(n))
                Nu.push_back(N[e]);
            for (std::size_t e = 0; e < D.size();
                 e += static_cast<std::size_t>(n))
                Du.push_back(D[e]);
            // Reduced degree <= 3 only, through the base
            // integrator (linear/quadratic/cubic denominator):
            // at higher reduced degree the Hermite/partial-
            // fraction path can return a form the acceptance
            // scan then rejects -- measured on
            // int(x^3/(2-5x^2)^7), whose reduced u/(2-5u)^7
            // poisoned the whole integral into quadrature
            // instead of falling back -- and even when it
            // succeeds the back-substituted powers expand
            // ((x^2-0.4)^3 spelled out), fattening the form.
            // Above degree 3 the full-degree path below runs
            // exactly as before.
            if (Du.size() < 2 || Du.size() > 4) return NIL;
            const Id G = ratIntegrateBaseT<T>(Nu, Du);
            if (G == NIL) return NIL;
            std::unordered_map<Id, Id> memo;
            const Id back = substX(G, ipw(X, n), memo);
            if (back == NIL) return NIL;
            return dv(back, cst(static_cast<long double>(n)));
        };
        if (kPrecise) {
            std::vector<long double> N, D;
            if (ratCoefL(i, N, D)) {
                if (Id r = powSubstRat(N, D); r != NIL) return r;
                ptrim(D);
                if (D.size() >= 2)
                    if (Id r = ratIntegrateL(N, D); r != NIL) return r;
            }
        } else {
            std::vector<double> N, D;
            if (ratCoef(i, N, D)) {
                if (Id r = powSubstRat(N, D); r != NIL) return r;
                ptrim(D);
                if (D.size() >= 2)
                    if (Id r = ratIntegrate(N, D); r != NIL) return r;
            }
        }
    }
    // polynomial in sin/cos (or sinh/cosh) of integer multiples of
    // one affine angle: finite Fourier series, lean form (round 529;
    // before Weierstrass, whose t=tan(L/2) forms are bloated here)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Add ||
        nd.op == Op::Sub || nd.op == Op::Neg || nd.op == Op::PowI ||
        nd.op == Op::Pow || nd.op == Op::Sin || nd.op == Op::Cos ||
        nd.op == Op::Sinh || nd.op == Op::Cosh) {
        Id r = kPrecise ? trigPolyFourierAntiderT<long double>(i)
                        : trigPolyFourierAntiderT<double>(i);
        if (r != NIL) return r;
    }
    // sum of sin(L)^p cos(L)^q monomials, integer p/q, one negative:
    // parity reductions, lean form (round 530; before Weierstrass)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Add ||
        nd.op == Op::Sub || nd.op == Op::Neg || nd.op == Op::PowI ||
        nd.op == Op::Pow || nd.op == Op::Sin || nd.op == Op::Cos ||
        nd.op == Op::Tan) {
        Id r = kPrecise ? trigMonomialRatAntiderT<long double>(i)
                        : trigMonomialRatAntiderT<double>(i);
        if (r != NIL) return r;
    }
    // even rational in sin/cos, w = tan(L)^2 quadratic subcase
    // only: leaner than the decomposition below (round 532)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Add ||
        nd.op == Op::Sub || nd.op == Op::Neg || nd.op == Op::PowI ||
        nd.op == Op::Pow || nd.op == Op::Sin || nd.op == Op::Cos ||
        nd.op == Op::Tan) {
        Id r = kPrecise ? trigEvenRatAntiderT<long double>(i, true)
                        : trigEvenRatAntiderT<double>(i, true);
        if (r != NIL) return r;
    }
    // rational in sin/cos of one angle: conjugate decomposition
    // U(u)/D(u) + o*V(u)/D(u), u = cos/sin L (round 531;
    // before Weierstrass, after Fourier/monomial turf)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Add ||
        nd.op == Op::Sub || nd.op == Op::Neg || nd.op == Op::PowI ||
        nd.op == Op::Pow || nd.op == Op::Sin || nd.op == Op::Cos ||
        nd.op == Op::Tan) {
        Id r = kPrecise ? trigRatDecompAntiderT<long double>(i, depth)
                        : trigRatDecompAntiderT<double>(i, depth);
        if (r != NIL) return r;
    }
    // even rational in sin/cos of one angle (invariant under
    // L -> L+pi): rational in t = tan(L) (round 532; before
    // Weierstrass, after Fourier/monomial/decomposition turf)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Add ||
        nd.op == Op::Sub || nd.op == Op::Neg || nd.op == Op::PowI ||
        nd.op == Op::Pow || nd.op == Op::Sin || nd.op == Op::Cos ||
        nd.op == Op::Tan) {
        Id r = kPrecise ? trigEvenRatAntiderT<long double>(i, false)
                        : trigEvenRatAntiderT<double>(i, false);
        if (r != NIL) return r;
    }
    // cf*exp(c*x+d)/L^n (n>=2) and cf/(L^n*ln(L)^m) via Ei (round 466)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow) {
        Id r = kPrecise ? expLnEiAntiderT<long double>(i)
                        : expLnEiAntiderT<double>(i);
        if (r != NIL) return r;
    }
    // cf*(p*x+q)*sin^m/cos^n or cos^m/sin^n, m odd (round 467)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow) {
        Id r = kPrecise ? affineOddTrigPowAntiderT<long double>(i)
                        : affineOddTrigPowAntiderT<double>(i);
        if (r != NIL) return r;
    }
    // cf/((L^n+a)^k*(L^n+b)^(1/n)), n>=3, w=(L^n+b)^(1/n)/L (round 468)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow || nd.op == Op::Cbrt) {
        Id r = kPrecise ? shiftedPowRootAntiderT<long double>(i)
                        : shiftedPowRootAntiderT<double>(i);
        if (r != NIL) return r;
    }
    // cf*atan(L)^m*N(x)/(cD*(1+L^2)^k), m>=2, deg N<=2k-2 (round 469)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow) {
        Id r = kPrecise ? atanPowRatAntiderT<long double>(i)
                        : atanPowRatAntiderT<double>(i);
        if (r != NIL) return r;
    }
    // cf*exp(c*x+d)*R(sin L,cos L), exact derivative S=T/D (round 470)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow) {
        Id r = kPrecise ? expTrigExactDerivT<long double>(i)
                        : expTrigExactDerivT<double>(i);
        if (r != NIL) return r;
    }
    // cf*exp(c*x+d)*R(sin L,cos L) via complex partial fractions
    // in z=e^(iL) and the 2F1 node (round 486, wall part 2);
    // after the exact-derivative rule 470 so elementary forms win
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow) {
        Id r = expTrigHyp2F1Antider(i);
        if (r != NIL) return r;
    }
    // cf*x^m*(a+b*x^n)^p, Chebyshev binomial cases 2/3 (round 471)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow || nd.op == Op::Sqrt ||
        nd.op == Op::Cbrt) {
        Id r = kPrecise ? chebyshevBinomAntiderT<long double>(i)
                        : chebyshevBinomAntiderT<double>(i);
        if (r != NIL) return r;
    }
    // R(tan L) with fractional powers, u=tan(L) dummy (round 472)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow || nd.op == Op::Sqrt ||
        nd.op == Op::Cbrt) {
        Id r = kPrecise ? tanFracPowAntiderT<long double>(i, depth)
                        : tanFracPowAntiderT<double>(i, depth);
        if (r != NIL) return r;
    }
    // cos(L)*B(sin(L)) / sin(L)*B(cos(L)), derivative subst (round 473)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow || nd.op == Op::Sqrt ||
        nd.op == Op::Cbrt) {
        Id r = kPrecise ? trigDerivSubstAntiderT<long double>(i, depth)
                        : trigDerivSubstAntiderT<double>(i, depth);
        if (r != NIL) return r;
    }
    // asin(c/x)/acos(c/x) powers times algebraic in x, sqrt(x^2-c^2)
    // (round 475)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow || nd.op == Op::Sqrt ||
        nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Asin ||
        nd.op == Op::Acos) {
        Id r = kPrecise ? invTrigRecipAntiderT<long double>(i, depth)
                        : invTrigRecipAntiderT<double>(i, depth);
        if (r != NIL) return r;
    }
    // theta^k*B(x) by parts, theta inverse-trig composite (round 476)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow) {
        Id r = invTrigPartsAntider(i, depth);
        if (r != NIL) return r;
    }
    // exact-derivative ansatz: exp(c*x)*N(x)*Q(x)^p (p half-integer)
    // and M(x,sin L,cos L)/h^2, h = p(x) sin L + q(x) cos L + r(x)
    // (round 477)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow || nd.op == Op::Sqrt) {
        Id r = kPrecise ? exactDerivAnsatzAntiderT<long double>(i)
                        : exactDerivAnsatzAntiderT<double>(i);
        if (r != NIL) return r;
    }
    // algebraic rationalization: P(x)*(a+b*x^n)^p expansion,
    // conjugate sqrt denominator, reciprocal x=1/t (round 478)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow || nd.op == Op::Sqrt) {
        Id r = kPrecise ? algRationalizeAntiderT<long double>(i, depth)
                        : algRationalizeAntiderT<double>(i, depth);
        if (r != NIL) return r;
    }
    // algebraic reduction u=tan(L) with sign factors (round 482)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow || nd.op == Op::Sqrt ||
        nd.op == Op::Cbrt) {
        Id r = kPrecise ? tanAlgAntiderT<long double>(i, depth)
                        : tanAlgAntiderT<double>(i, depth);
        if (r != NIL) return r;
    }
    // cf/((A+B*L^(2n))*sqrt((A+B*L^(2n))^(1/n)-C*L^2)), asin/acosh
    // of sqrt(C)*L/(A+B*L^(2n))^(1/(2n)) (round 484)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow || nd.op == Op::Sqrt) {
        Id r = kPrecise ? nestedRootAsinAntiderT<long double>(i)
                        : nestedRootAsinAntiderT<double>(i);
        if (r != NIL) return r;
    }
    // half-integer power of a perfect-square polynomial with
    // one-sign root, rewritten and re-dispatched (round 484)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow || nd.op == Op::Sqrt ||
        nd.op == Op::Add || nd.op == Op::Sub) {
        Id r = kPrecise ? perfectSquarePowAntiderT<long double>(i, depth)
                        : perfectSquarePowAntiderT<double>(i, depth);
        if (r != NIL) return r;
    }
    // x*sin^m(x)*cos^n(x), negative exponent, Clausen/Ti2
    // monomials (round 487); after the elementary rules so
    // leaner forms win, reachable from the reciprocal rule 475
    // dummy fallback as well
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow) {
        Id r = kPrecise ? thetaTrigClausenAntiderT<long double>(i, depth)
                        : thetaTrigClausenAntiderT<double>(i, depth);
        if (r != NIL) return r;
    }
    // asin(x)/acos(x) times algebraic in x, sqrt(1-x^2), direct
    // theta substitution into the monomials above (round 487)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow || nd.op == Op::Sqrt ||
        nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Asin ||
        nd.op == Op::Acos) {
        Id r = kPrecise ? invTrigDirectAntiderT<long double>(i, depth)
                        : invTrigDirectAntiderT<double>(i, depth);
        if (r != NIL) return r;
    }
    // binomial differential cf*exp(m*x)*(a+B*exp(n*x))^p and
    // cf*x^m*(a+b*x^n)^p via the 2F1 node, piecewise phase
    // correction at roots of the base (round 488); late, so the
    // elementary Chebyshev cases (471) keep their forms
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow || nd.op == Op::Sqrt ||
        nd.op == Op::Cbrt) {
        Id r = binomialHyp2F1Antider(i);
        if (r != NIL) return r;
    }
    // rational in sinh/cosh/tanh(L,2L) times sinh(2L)^(n/2) or
    // cosh(2L)^(n/2), n odd, odd-parity reduction to a dummy
    // rational-times-sqrt-quadratic integral (round 493)
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow || nd.op == Op::Sqrt) {
        Id r = hypRatHalfPowAntider(i, depth);
        if (r != NIL) return r;
    }
    // cf*atan(L)/M, L and M affine non-proportional, complex
    // dilog node (round 491); late, after the Ti2/Clausen forms
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI) {
        Id r = atanLinOverLinAntider(i);
        if (r != NIL) return r;
    }
    // formal-complex families: cf*ln(L +/- sqrt(L^2+c)) with
    // i*pi term, cf*asin/acos(sinh(L))/cosh(L)^(2n) (round 492)
    if (nd.op == Op::Ln || nd.op == Op::Div || nd.op == Op::Mul ||
        nd.op == Op::Neg || nd.op == Op::PowI) {
        Id r = formalHypAntider(i);
        if (r != NIL) return r;
    }
    // cf*x^m*(a1+b1*x^n)^p*(a2+b2*x^n)^q, n even, Appell F1
    // node (round 494); late, after the single-binomial 2F1
    if (nd.op == Op::Div || nd.op == Op::Mul || nd.op == Op::Neg ||
        nd.op == Op::PowI || nd.op == Op::Pow || nd.op == Op::Sqrt ||
        nd.op == Op::Cbrt) {
        Id r = appellBinomAntider(i);
        if (r != NIL) return r;
    }
    // cf*(A+B*sin/cos(L))^(k/2), |B|=A, k odd |k|<=5, half-angle (round 386)
    if (nd.op == Op::Sqrt || nd.op == Op::Pow || nd.op == Op::PowI ||
        nd.op == Op::Mul || nd.op == Op::Div || nd.op == Op::Neg) {
        Id r = kPrecise ? halfTrigPowAntiderT<long double>(i)
                        : halfTrigPowAntiderT<double>(i);
        if (r != NIL) return r;
    }
    switch (nd.op) {
        case Op::Add: {
            Id l = antider(nd.a, depth + 1);
            Id r = l == NIL ? NIL : antider(nd.b, depth + 1);
            if (l == NIL || r == NIL) {
                // rational in sin/cos/tan, Weierstrass (round 367);
                // rational in x and (a*x+b)^(p/q) (round 368)
                { Id rf472 = kPrecise ? tanFracPowAntiderT<long double>(i, depth) : tanFracPowAntiderT<double>(i, depth); if (rf472 != NIL) return rf472; } // fractional powers of R(tan L) (round 472)
                { Id rt = kPrecise ? tanRatAntiderT<long double>(i) : tanRatAntiderT<double>(i); if (rt != NIL) return rt; } // rational in tan(L) (round 380)
                { Id r = kPrecise ? trigWeierAntiderT<long double>(i) : trigWeierAntiderT<double>(i); if (r != NIL) return r; }
                { Id r3 = kPrecise ? mobiusFracPowAntiderT<long double>(i) : mobiusFracPowAntiderT<double>(i); if (r3 != NIL) return r3; }
                { Id r4 = kPrecise ? eulerSqrtQuadAntiderT<long double>(i) : eulerSqrtQuadAntiderT<double>(i); if (r4 != NIL) return r4; }
                { Id r5 = kPrecise ? sinCosFracPowAntiderT<long double>(i) : sinCosFracPowAntiderT<double>(i); if (r5 != NIL) return r5; } // cf*sin^A*cos^B, A+B even (round 377)
                return kPrecise ? fracPowRatAntiderT<long double>(i) : fracPowRatAntiderT<double>(i);
            }
            return add(l, r);
        }
        case Op::Sub: {
            Id l = antider(nd.a, depth + 1);
            Id r = l == NIL ? NIL : antider(nd.b, depth + 1);
            if (l == NIL || r == NIL) {
                { Id rf472 = kPrecise ? tanFracPowAntiderT<long double>(i, depth) : tanFracPowAntiderT<double>(i, depth); if (rf472 != NIL) return rf472; } // fractional powers of R(tan L) (round 472)
                { Id r2t = kPrecise ? tanRatAntiderT<long double>(i) : tanRatAntiderT<double>(i); if (r2t != NIL) return r2t; } // rational in tan(L) (round 380)
                { Id r2 = kPrecise ? trigWeierAntiderT<long double>(i) : trigWeierAntiderT<double>(i); if (r2 != NIL) return r2; }
                { Id r3 = kPrecise ? mobiusFracPowAntiderT<long double>(i) : mobiusFracPowAntiderT<double>(i); if (r3 != NIL) return r3; }
                { Id r4 = kPrecise ? eulerSqrtQuadAntiderT<long double>(i) : eulerSqrtQuadAntiderT<double>(i); if (r4 != NIL) return r4; }
                { Id r5 = kPrecise ? sinCosFracPowAntiderT<long double>(i) : sinCosFracPowAntiderT<double>(i); if (r5 != NIL) return r5; } // cf*sin^A*cos^B, A+B even (round 377)
                return kPrecise ? fracPowRatAntiderT<long double>(i) : fracPowRatAntiderT<double>(i);
            }
            return sub(l, r);
        }
        case Op::Neg: {
            Id r = antider(nd.a, depth + 1);
            return r == NIL ? NIL : ng(r);
        }
        case Op::Mul: {
            // normalized trig rational product (round 345):
            // cf·sin^S(L)·cos^C(L) from (1/cos)·tan and kin; fast NIL
            // when there is a non-trig factor.
            if (Id r = kPrecise ? trigRatL(i) : trigRat(i); r != NIL) return r;
            // cf*x^m*sin/cos(ln(w)): substitution U = ln(w) (round 346)
            if (Id r = kPrecise ? lnTrigMulT<long double>(i) : lnTrigMulT<double>(i); r != NIL) return r;
            // P(x)*tan^2/cot^2/tanh^2/coth^2(L), deg P <= 1 (round 347)
            if (Id r = kPrecise ? polySqTrigAntiderT<long double>(i) : polySqTrigAntiderT<double>(i); r != NIL) return r;
            // cf*ln(sin/cos(L))*sec^2/csc^2(L) (round 386)
            if (Id r = kPrecise ? secCscSqLnTrigAntiderT<long double>(i) : secCscSqLnTrigAntiderT<double>(i); r != NIL) return r;
            // cf*ratio(L)*ln(F(L))^k, log-derivative ratio (round 394)
            if (Id r = kPrecise ? lnDerivRatioAntiderT<long double>(i) : lnDerivRatioAntiderT<double>(i); r != NIL) return r;
            // cf*G(L)^(2m+1)*ln(F(L))^k, partner pair (round 395)
            if (Id r = kPrecise ? oddPowLnPartnerAntiderT<long double>(i) : oddPowLnPartnerAntiderT<double>(i); r != NIL) return r;
            // cf*ln(tan/tanh L)^k*sin^p*cos^q, t=tan/tanh L (round 396)
            if (Id r = kPrecise ? lnTanPowAntiderT<long double>(i) : lnTanPowAntiderT<double>(i); r != NIL) return r;
            // cf*F(sqrt(Q))*P/sqrt(Q), P proportional to Q' (round 397)
            if (Id r = kPrecise ? funcSqrtQuadAntiderT<long double>(i) : funcSqrtQuadAntiderT<double>(i); r != NIL) return r;
            // cf*sin^S cos^C (A+B*T^n)^(p/q), Chebyshev case 1 (round 398)
            if (Id r = kPrecise ? trigPowFracPowAntiderT<long double>(i) : trigPowFracPowAntiderT<double>(i); r != NIL) return r;
            // cf*P(x)/(cosh L +/- sinh L) or /(1 +/- cosh/cos L) (round 399)
            if (Id r = kPrecise ? polyHypTrigDenAntiderT<long double>(i) : polyHypTrigDenAntiderT<double>(i); r != NIL) return r;
            // cf*ln(F(H))/(c0*(1 +/- cos/cosh(2H))) (round 400)
            if (Id r = kPrecise ? lnHalfAngleDenAntiderT<long double>(i) : lnHalfAngleDenAntiderT<double>(i); r != NIL) return r;
            // cf*P(x)*sech^2/csch^2(L), deg P <= 1 (round 401)
            if (Id r = kPrecise ? polySechCschSqAntiderT<long double>(i) : polySechCschSqAntiderT<double>(i); r != NIL) return r;
            // cf*(c1*F(L)+c2/F(L))*ratio(L), e^{ln F} spelling (round 402)
            if (Id r = kPrecise ? expLnPartnerAntiderT<long double>(i) : expLnPartnerAntiderT<double>(i); r != NIL) return r;
            // cf*asin/acos(sqrt(1-L^2))/sqrt(k(1-L^2)) (round 403)
            if (Id r = kPrecise ? invTrigSqrtArgAntiderT<long double>(i) : invTrigSqrtArgAntiderT<double>(i); r != NIL) return r;
            // cf*cos(L)ln(sin L)/(1+cos L)^2 + mirror (round 404)
            if (Id r = kPrecise ? cosLnSinHalfAngleAntiderT<long double>(i) : cosLnSinHalfAngleAntiderT<double>(i); r != NIL) return r;
            // cf*(exp sum)*ln(A*exp(p0*x+q0)+B), u=exp(g*x+q0/2) (round 405)
            if (Id r = kPrecise ? expSumLnExpQuadAntiderT<long double>(i) : expSumLnExpQuadAntiderT<double>(i); r != NIL) return r;
            // cf*P(x)*exp(Q(x)), Q quadratic, no erf residue (round 406)
            if (Id r = kPrecise ? polyExpQuadAntiderT<long double>(i) : polyExpQuadAntiderT<double>(i); r != NIL) return r;
            // cf*E(x^2)/sqrt(A*x^4+B*x^2+A), E anti-reciprocal (round 410)
            if (Id r = kPrecise ? antiRecipQuarticSqrtAntiderT<long double>(i, depth) : antiRecipQuarticSqrtAntiderT<double>(i, depth); r != NIL) return r;
            // cf*(A*(x-r)^2*(x-s))^(p/2 or p/3), Chebyshev (round 411)
            if (Id r = kPrecise ? doubleRootCubicPowAntiderT<long double>(i, depth) : doubleRootCubicPowAntiderT<double>(i, depth); r != NIL) return r;
            // cf*F(L)^r / sqrt(k(1-L^2)) or /(k(1+L^2)), F = asin/acos/atan (round 348)
            if (Id r = kPrecise ? invTrigSubstT<long double>(i) : invTrigSubstT<double>(i); r != NIL) return r;
            // cf*P(x)*x^m*F(L) by parts, F = asin/acos/atan (round 349)
            if (Id r = kPrecise ? invTrigPolyAntiderT<long double>(i) : invTrigPolyAntiderT<double>(i); r != NIL) return r;
            // cf*P(x)*x^m*F(L)^2 by double parts (round 350)
            if (Id r = kPrecise ? invTrigSqPolyAntiderT<long double>(i) : invTrigSqPolyAntiderT<double>(i); r != NIL) return r;
            // cf*P(x)*x^m*F(L)*Q^(h/2) by parts, F=asin/acos (round 351)
            if (Id r = kPrecise ? invTrigSqrtPolyAntiderT<long double>(i) : invTrigSqrtPolyAntiderT<double>(i); r != NIL) return r;
            // cf*P(x)*x^m*F(L)^r*Q^(h/2) double parts, r in {2,3} (round 361)
            if (Id r = kPrecise ? invTrigPowSqrtPolyAntiderT<long double>(i) : invTrigPowSqrtPolyAntiderT<double>(i); r != NIL) return r;
            // cf*atan(a*x)*R(x), R = P/(x^k (1+a^2x^2)^j): split into partial fractions (round 354)
            if (Id r = kPrecise ? invTrigAtanRatAntiderT<long double>(i) : invTrigAtanRatAntiderT<double>(i); r != NIL) return r;
            // cf*P(x)*Q^(h/2), Q quadratic, h in {1,3,5} (round 355)
            if (Id r = kPrecise ? polySqrtQuadAntiderT<long double>(i) : polySqrtQuadAntiderT<double>(i); r != NIL) return r;
            // cf*P(x)*Q^(h/2), Q quadratic, h in {-1,-3,-5,-7} (round 358)
            if (Id r = kPrecise ? polyInvSqrtQuadAntiderT<long double>(i) : polyInvSqrtQuadAntiderT<double>(i); r != NIL) return r;
            { Id r = kPrecise ? evenRatSqrtQuadAntiderT<long double>(i) : evenRatSqrtQuadAntiderT<double>(i); if (r != NIL) return r; }
                { Id r = kPrecise ? distinctQuadEulerAntiderT<long double>(i) : distinctQuadEulerAntiderT<double>(i); if (r != NIL) return r; }
            // hyperbolic powers (round 359)
            if (Id r = kPrecise ? hypPowAntiderL(i, depth) : hypPowAntider(i, depth); r != NIL) return r;
            // cf*P(x)*exp(L1)*trig powers of L2 (round 360)
            if (Id r = kPrecise ? polyExpTrigAntiderL(i, depth) : polyExpTrigAntider(i, depth); r != NIL) return r;
            // cf*exp(kx)*(p+qV)/(d+eU), {U,V}={sin,cos} (round 369)
            { Id r = kPrecise ? expTrigRatAntiderT<long double>(i) : expTrigRatAntiderT<double>(i); if (r != NIL) return r; }
            // cf*[exp(kx)]/sqrt(alpha*exp(2kx+d)+C) (round 370)
            { Id r = kPrecise ? expSqrtQuadAntiderT<long double>(i) : expSqrtQuadAntiderT<double>(i); if (r != NIL) return r; }
            // cf*exp(mx)*(A+B*exp(kx))^(p/q), m/k integer (round 372)
            { Id r = kPrecise ? expFracPowAntiderT<long double>(i) : expFracPowAntiderT<double>(i); if (r != NIL) return r; }
            // cf*P_odd(x)*(A+B x^4)^(h/2), u=x^2 (round 371)
            { Id r = kPrecise ? oddPolyQuarticSqrtAntiderT<long double>(i) : oddPolyQuarticSqrtAntiderT<double>(i); if (r != NIL) return r; }
            // cf*P(sin L,cos L)*(alpha+beta sin^2 L+gamma cos^2 L)^(h/2) (round 373)
            { Id r = kPrecise ? trigQuadPowAntiderT<long double>(i) : trigQuadPowAntiderT<double>(i); if (r != NIL) return r; }
            // cf*x^m*(A+B*x^n)^(p/q), (m+1)%n==0, Chebyshev case 1 (round 374)
            { Id r = kPrecise ? binomDiffAntiderT<long double>(i) : binomDiffAntiderT<double>(i); if (r != NIL) return r; }
            // rational in exp(h*x) (round 366)
            { Id r = kPrecise ? expRatAntiderT<long double>(i) : expRatAntiderT<double>(i); if (r != NIL) return r; }
            // rational in sin/cos/tan, Weierstrass (round 367)
            { Id rf472 = kPrecise ? tanFracPowAntiderT<long double>(i, depth) : tanFracPowAntiderT<double>(i, depth); if (rf472 != NIL) return rf472; } // fractional powers of R(tan L) (round 472)
            { Id rt = kPrecise ? tanRatAntiderT<long double>(i) : tanRatAntiderT<double>(i); if (rt != NIL) return rt; } // rational in tan(L) (round 380)
            // cf*P(sinh L,cosh L)*(alpha+beta sinh^2 L+gamma cosh^2 L)^(h/2) (round 381, after tanRat)
            { Id r = kPrecise ? hypQuadPowAntiderT<long double>(i) : hypQuadPowAntiderT<double>(i); if (r != NIL) return r; }
                { Id r = kPrecise ? trigWeierAntiderT<long double>(i) : trigWeierAntiderT<double>(i); if (r != NIL) return r; }
            // rational in x and (a*x+b)^(p/q) (round 368)
            { Id r = kPrecise ? fracPowRatAntiderT<long double>(i) : fracPowRatAntiderT<double>(i); if (r != NIL) return r; }
            // rational in x and ((a1*x+b1)/(a2*x+b2))^(1/q) (round 375)
            { Id r = kPrecise ? mobiusFracPowAntiderT<long double>(i) : mobiusFracPowAntiderT<double>(i); if (r != NIL) return r; }
            // rational in x and sqrt(Q), Euler substitution (round 376)
            { Id r = kPrecise ? eulerSqrtQuadAntiderT<long double>(i) : eulerSqrtQuadAntiderT<double>(i); if (r != NIL) return r; }
            { Id r5 = kPrecise ? sinCosFracPowAntiderT<long double>(i) : sinCosFracPowAntiderT<double>(i); if (r5 != NIL) return r5; } // cf*sin^A*cos^B, A+B even (round 377)
            // cf*ln(L)*P(x)/(x+r)^k, k>=2, by parts (round 383)
            { Id r = kPrecise ? lnLinPowRatAntiderT<long double>(i) : lnLinPowRatAntiderT<double>(i); if (r != NIL) return r; }
            // cf*atan(L)*P(x)/(x+r)^k, k in [1,6], by parts (round 384)
            { Id r = kPrecise ? atanLinPowRatAntiderT<long double>(i) : atanLinPowRatAntiderT<double>(i); if (r != NIL) return r; }
            // cf*tan(L)*(A+B*tan(L)^2)^(p/q), u=cos(L) (round 385)
            { Id r = kPrecise ? tanQuadFracPowAntiderT<long double>(i) : tanQuadFracPowAntiderT<double>(i); if (r != NIL) return r; }
            // cf*sin(L)cos(L)/sin(2L)*(A+B*T(L)^2)^(p/q) (round 387)
            { Id r = kPrecise ? sinCosQuadFracPowAntiderT<long double>(i) : sinCosQuadFracPowAntiderT<double>(i); if (r != NIL) return r; }
            // cf*sin^A*cos^B, one exponent odd int, other frac (round 389)
            { Id r = kPrecise ? sinCosOddFracPowAntiderT<long double>(i) : sinCosOddFracPowAntiderT<double>(i); if (r != NIL) return r; }
            // cf*sinh^A*cosh^B, one exponent odd int, other frac (round 407)
            { Id r = kPrecise ? sinhCoshOddFracPowAntiderT<long double>(i) : sinhCoshOddFracPowAntiderT<double>(i); if (r != NIL) return r; }
            // cf*P(x)*ln((a*x+b)/(c*x+d)) (round 390)
            { Id r = kPrecise ? polyLnRatioAntiderT<long double>(i) : polyLnRatioAntiderT<double>(i); if (r != NIL) return r; }
            // cf*x*sin(L)^m*cos(L)^n by parts (round 391)
            { Id r = kPrecise ? xTrigMonoAntiderT<long double>(i) : xTrigMonoAntiderT<double>(i); if (r != NIL) return r; }
            // cf*asin/acos/atan(sqrt((a*x+b)/(a*x+d))) (rounds 392-393)
            { Id r = kPrecise ? invTrigSqrtRatioAntiderT<long double>(i) : invTrigSqrtRatioAntiderT<double>(i); if (r != NIL) return r; }
            return antiderMul(nd, depth);
        }
        case Op::Div: {
            if (!t[nd.b].hasX) {
                Id r = antider(nd.a, depth + 1);
                return r == NIL ? NIL : dv(r, nd.b);
            }
            // cf / (x * G(ln x)): substitution U = ln(w) (round 342)
            if (!t[nd.a].hasX && t[nd.a].op == Op::Const) {
                if (kPrecise) {
                    Id r = lnDivAntider<long double>(nd.b, static_cast<long double>(t[nd.a].v));
                    if (r != NIL) return r;
                } else {
                    Id r = lnDivAntider<double>(nd.b, static_cast<double>(t[nd.a].v));
                    if (r != NIL) return r;
                }
                // cf/(x*sqrt(Q)) and cf/(x*ln(w)*sqrt(Q)), Q = c0+c1*ln(w)^2 (round 346)
                if (kPrecise) {
                    Id r = lnSqrtDivAntider<long double>(nd.b, static_cast<long double>(t[nd.a].v));
                    if (r != NIL) return r;
                } else {
                    Id r = lnSqrtDivAntider<double>(nd.b, static_cast<double>(t[nd.a].v));
                    if (r != NIL) return r;
                }
            }
            // cf*sin(2L) / (c0 + c1*sin^2(L)|cos^2(L)): u = sin^2/cos^2 L (round 344)
            {
                Id r = NIL;
                if (kPrecise) r = sin2DivAntider<long double>(nd.a, nd.b);
                else r = sin2DivAntider<double>(nd.a, nd.b);
                if (r != NIL) return r;
            }
            // cf*u^q/(A+B*u^p), u=exp(Lb), p in {1,2}, q in {0,1,2} (round 353)
            {
                Id r = NIL;
                if (kPrecise) r = expDivAntiderT<long double>(i);
                else r = expDivAntiderT<double>(i);
                if (r != NIL) return r;
            }
            // cf*F(L)^r / sqrt(k(1-L^2)) or /(k(1+L^2)), F = asin/acos/atan (round 348)
            {
                Id r = NIL;
                if (kPrecise) r = invTrigSubstT<long double>(i);
                else r = invTrigSubstT<double>(i);
                if (r != NIL) return r;
            }
            // cf*P(x)*x^m*F(L) by parts, F = asin/acos/atan (round 349)
            {
                Id r = NIL;
                if (kPrecise) r = invTrigPolyAntiderT<long double>(i);
                else r = invTrigPolyAntiderT<double>(i);
                if (r != NIL) return r;
            }
            // cf*P(x)*x^m*F(L)^2 by double parts (round 350)
            {
                Id r = NIL;
                if (kPrecise) r = invTrigSqPolyAntiderT<long double>(i);
                else r = invTrigSqPolyAntiderT<double>(i);
                if (r != NIL) return r;
            }
            // cf*P(x)*x^m*F(L)*Q^(h/2) by parts, F=asin/acos (round 351)
            {
                Id r = NIL;
                if (kPrecise) r = invTrigSqrtPolyAntiderT<long double>(i);
                else r = invTrigSqrtPolyAntiderT<double>(i);
                if (r != NIL) return r;
            }
            // cf*P(x)*x^m*F(L)^r*Q^(h/2) double parts, r in {2,3} (round 361)
            {
                Id r = NIL;
                if (kPrecise) r = invTrigPowSqrtPolyAntiderT<long double>(i);
                else r = invTrigPowSqrtPolyAntiderT<double>(i);
                if (r != NIL) return r;
            }
            // cf*atan(a*x)*R(x), R = P/(x^k (1+a^2x^2)^j): split into partial fractions (round 354)
            {
                Id r = NIL;
                if (kPrecise) r = invTrigAtanRatAntiderT<long double>(i);
                else r = invTrigAtanRatAntiderT<double>(i);
                if (r != NIL) return r;
            }
            // cf*P(x)*Q^(h/2), Q quadratic (round 355)
            {
                Id r = kPrecise ? polySqrtQuadAntiderT<long double>(i) : polySqrtQuadAntiderT<double>(i);
                if (r != NIL) return r;
            }
            // cf*P(x)*Q^(h/2), Q quadratic, h in {-1,-3,-5,-7} (round 358)
            {
                Id r = kPrecise ? polyInvSqrtQuadAntiderT<long double>(i) : polyInvSqrtQuadAntiderT<double>(i);
                { Id r = kPrecise ? evenRatSqrtQuadAntiderT<long double>(i) : evenRatSqrtQuadAntiderT<double>(i); if (r != NIL) return r; }
                { Id r = kPrecise ? distinctQuadEulerAntiderT<long double>(i) : distinctQuadEulerAntiderT<double>(i); if (r != NIL) return r; }
                if (r != NIL) return r;
            }
            // hyperbolic powers (round 359)
            {
                Id r = kPrecise ? hypPowAntiderL(i, depth) : hypPowAntider(i, depth);
                if (r != NIL) return r;
            }
            // cf*P(x)*exp(L1)*trig powers of L2 (round 360)
            {
                Id r = kPrecise ? polyExpTrigAntiderL(i, depth) : polyExpTrigAntider(i, depth);
                if (r != NIL) return r;
            }
            // cf*exp(kx)*(p+qV)/(d+eU), {U,V}={sin,cos} (round 369)
            { Id r = kPrecise ? expTrigRatAntiderT<long double>(i) : expTrigRatAntiderT<double>(i); if (r != NIL) return r; }
            // cf*[exp(kx)]/sqrt(alpha*exp(2kx+d)+C) (round 370)
            { Id r = kPrecise ? expSqrtQuadAntiderT<long double>(i) : expSqrtQuadAntiderT<double>(i); if (r != NIL) return r; }
            // cf*exp(mx)*(A+B*exp(kx))^(p/q), m/k integer (round 372)
            { Id r = kPrecise ? expFracPowAntiderT<long double>(i) : expFracPowAntiderT<double>(i); if (r != NIL) return r; }
            // cf*P_odd(x)*(A+B x^4)^(h/2), u=x^2 (round 371)
            { Id r = kPrecise ? oddPolyQuarticSqrtAntiderT<long double>(i) : oddPolyQuarticSqrtAntiderT<double>(i); if (r != NIL) return r; }
            // cf*P(sin L,cos L)*(alpha+beta sin^2 L+gamma cos^2 L)^(h/2) (round 373)
            { Id r = kPrecise ? trigQuadPowAntiderT<long double>(i) : trigQuadPowAntiderT<double>(i); if (r != NIL) return r; }
            // cf*x^m*(A+B*x^n)^(p/q), (m+1)%n==0, Chebyshev case 1 (round 374)
            { Id r = kPrecise ? binomDiffAntiderT<long double>(i) : binomDiffAntiderT<double>(i); if (r != NIL) return r; }
            // rational in exp(h*x) (round 366)
            { Id r = kPrecise ? expRatAntiderT<long double>(i) : expRatAntiderT<double>(i); if (r != NIL) return r; }
            // rational in sin/cos/tan, Weierstrass (round 367)
            { Id rf472 = kPrecise ? tanFracPowAntiderT<long double>(i, depth) : tanFracPowAntiderT<double>(i, depth); if (rf472 != NIL) return rf472; } // fractional powers of R(tan L) (round 472)
            { Id rt = kPrecise ? tanRatAntiderT<long double>(i) : tanRatAntiderT<double>(i); if (rt != NIL) return rt; } // rational in tan(L) (round 380)
            // cf*P(sinh L,cosh L)*(alpha+beta sinh^2 L+gamma cosh^2 L)^(h/2) (round 381, after tanRat)
            { Id r = kPrecise ? hypQuadPowAntiderT<long double>(i) : hypQuadPowAntiderT<double>(i); if (r != NIL) return r; }
                { Id r = kPrecise ? trigWeierAntiderT<long double>(i) : trigWeierAntiderT<double>(i); if (r != NIL) return r; }
            // rational in x and (a*x+b)^(p/q) (round 368)
            { Id r = kPrecise ? fracPowRatAntiderT<long double>(i) : fracPowRatAntiderT<double>(i); if (r != NIL) return r; }
            // rational in x and ((a1*x+b1)/(a2*x+b2))^(1/q) (round 375)
            { Id r = kPrecise ? mobiusFracPowAntiderT<long double>(i) : mobiusFracPowAntiderT<double>(i); if (r != NIL) return r; }
            // rational in x and sqrt(Q), Euler substitution (round 376)
            { Id r = kPrecise ? eulerSqrtQuadAntiderT<long double>(i) : eulerSqrtQuadAntiderT<double>(i); if (r != NIL) return r; }
            { Id r5 = kPrecise ? sinCosFracPowAntiderT<long double>(i) : sinCosFracPowAntiderT<double>(i); if (r5 != NIL) return r5; } // cf*sin^A*cos^B, A+B even (round 377)
            // c / (1 + L^2)  ->  c atan(L) / a
            // Precise mode (item 9, part 10b): a in long double
            // (linL); by default, the double path reproduces the old one.
            if (!t[nd.a].hasX && t[nd.b].op == Op::Add) {
                const Node dn = t[nd.b];
                for (int s = 0; s < 2; ++s) {
                    const Id u = s == 0 ? dn.a : dn.b, v = s == 0 ? dn.b : dn.a;
                    if (kPrecise) {
                        long double aL, bL;
                        if (!t[u].hasX && t[u].v == 1 && t[v].op == Op::PowI && t[v].n == 2 &&
                            linL(t[v].a, aL, bL) && aL != 0)
                            return dv(mul(nd.a, mk(Op::Atan, t[v].a)), cst(aL));
                    }
                    double a, b;
                    if (!t[u].hasX && t[u].v == 1 && t[v].op == Op::PowI && t[v].n == 2 &&
                        lin(t[v].a, a, b) && a != 0)
                        return dv(mul(nd.a, mk(Op::Atan, t[v].a)), cst(a));
                }
            }
            // c / sin(L)^n, c / cos(L)^n, c / tan(L)^n (n>=2) and
            // c / tan(L): negative trig powers in division
            // form (integration — overnight 11/12, part 7).
            // c/tan(L) = c*ln|sin L|/al; the rest uses trigPowNeg.
            if (t[nd.a].op == Op::Const) {
                const double cf = static_cast<double>(t[nd.a].v);
                const long double cfL = t[nd.a].v;
                if (t[nd.b].op == Op::PowI && t[nd.b].n >= 2 &&
                    (t[t[nd.b].a].op == Op::Sin || t[t[nd.b].a].op == Op::Cos || t[t[nd.b].a].op == Op::Tan)) {
                    const Id base = t[nd.b].a;
                    const Op bop = t[base].op;
                    const Id Larg = t[base].a;
                    if (kPrecise) { long double aL, bL; if (linL(Larg, aL, bL) && aL != 0) return mul(cst(cfL), trigPowNegL(bop, Larg, aL, t[nd.b].n)); }
                    double a, b;
                    if (lin(Larg, a, b) && a != 0) return mul(cst(cf), trigPowNeg(bop, Larg, a, t[nd.b].n));
                }
                if (t[nd.b].op == Op::Tan) {
                    const Id Larg = t[nd.b].a;
                    if (kPrecise) { long double aL, bL; if (linL(Larg, aL, bL) && aL != 0) return mul(cst(cfL / aL), lnAbs(mk(Op::Sin, Larg))); }
                    double a, b;
                    if (lin(Larg, a, b) && a != 0) return mul(cst(cf / a), lnAbs(mk(Op::Sin, Larg)));
                }
            }
            // sin^m(L)/cos^n(L) and cos^m(L)/sin^n(L), m odd, same linear L
            // (integration — overnight 11/12, part 14):
            // substitution u = cos/sin L via trigMixDiv; cf = optional constant
            // multiplying the numerator.
            {
                auto trigPowOf = [&](Id f, Op& op, Id& L, int& e) -> bool {
                    const Node fn = t[f];
                    if (fn.op == Op::Sin || fn.op == Op::Cos) { op = fn.op; L = fn.a; e = 1; return true; }
                    if (fn.op == Op::PowI && fn.n >= 1 && (t[fn.a].op == Op::Sin || t[fn.a].op == Op::Cos)) {
                        op = t[fn.a].op; L = t[fn.a].a; e = fn.n; return true;
                    }
                    return false;
                };
                Op nOp = Op::Sin, dOp = Op::Cos; Id nL = NIL, dL = NIL; int mE = 0, nE = 0;
                long double cfM = 1; Id numF = nd.a;
                const Node naM = t[nd.a];
                if (naM.op == Op::Mul && t[naM.a].op == Op::Const && !t[naM.a].hasX) { cfM = t[naM.a].v; numF = naM.b; }
                else if (naM.op == Op::Mul && t[naM.b].op == Op::Const && !t[naM.b].hasX) { cfM = t[naM.b].v; numF = naM.a; }
                if (trigPowOf(numF, nOp, nL, mE) && trigPowOf(nd.b, dOp, dL, nE) &&
                    (mE % 2 == 1) && mE <= 31 && nE >= 1 && nE <= 31 && !(mE == 1 && nE == 1) &&
                    ((nOp == Op::Sin && dOp == Op::Cos) || (nOp == Op::Cos && dOp == Op::Sin))) {
                    if (kPrecise) {
                        long double a1, b1, a2, b2;
                        if (linL(nL, a1, b1) && linL(dL, a2, b2) && a1 != 0 && a1 == a2 && b1 == b2)
                            return mul(cst(cfM), trigMixDivL(nOp, nL, a1, mE, nE));
                    } else {
                        double a1, b1, a2, b2;
                        if (lin(nL, a1, b1) && lin(dL, a2, b2) && a1 != 0 && a1 == a2 && b1 == b2)
                            return mul(cst(cfM), trigMixDiv(nOp, nL, a1, mE, nE));
                    }
                }
            }
            // normalized trig rational product (round 345):
            // cf·sin^S(L)·cos^C(L) in quotient form (tan/sin^2,
            // sin/cos^2 via Div, (1/tan)^3·(1/sin) via Mul+Div etc.).
            {
                Id r = kPrecise ? trigRatL(i) : trigRat(i);
                if (r != NIL) return r;
            }
            // cf·tan(L)/sin(2L) (round 345): sin(2L) = 2·sin L·cos L,
            // so tan(L)/sin(2L) = 1/(2·cos^2 L) and the integral is
            // cf·tan(L)/(2a). Only the tan numerator (with optional constant);
            // the denominator is sin of the doubled argument.
            {
                long double cfT = 1; Id tanF = nd.a; bool okT = false;
                const Node naT = t[nd.a];
                if (naT.op == Op::Tan) { okT = true; }
                else if (naT.op == Op::Neg && t[naT.a].op == Op::Tan) { cfT = -1; tanF = naT.a; okT = true; }
                else if (naT.op == Op::Mul && t[naT.a].op == Op::Const && !t[naT.a].hasX && t[naT.b].op == Op::Tan) { cfT = t[naT.a].v; tanF = naT.b; okT = true; }
                else if (naT.op == Op::Mul && t[naT.b].op == Op::Const && !t[naT.b].hasX && t[naT.a].op == Op::Tan) { cfT = t[naT.b].v; tanF = naT.a; okT = true; }
                if (okT && t[nd.b].op == Op::Sin) {
                    const Id L1 = t[tanF].a, L2 = t[nd.b].a;
                    if (kPrecise) {
                        long double a1, b1, a2, b2;
                        if (linL(L1, a1, b1) && linL(L2, a2, b2) && a1 != 0 && a2 == 2 * a1 && b2 == 2 * b1)
                            return mul(cst(cfT / (2 * a1)), mk(Op::Tan, L1));
                    } else {
                        double a1, b1, a2, b2;
                        if (lin(L1, a1, b1) && lin(L2, a2, b2) && a1 != 0 && a2 == 2 * a1 && b2 == 2 * b1)
                            return mul(cst((long double)(cfT / (2 * (long double)a1))), mk(Op::Tan, L1));
                    }
                }
            }
            // c*sin(L)/(a+b*cos(L)^2) and c*cos(L)/(a+b*sin(L)^2)
            // (integration — overnight 11/12, part 11): substitution
            // u = cos/sin L (the other trig, whose derivative is the numerator).
            // Same trig too: c*sin(L)/(a+b*sin(L)^2) -> u = cos L,
            // denominator (a+b)-b*u^2; c*cos(L)/(a+b*cos(L)^2) -> u = sin L.
            // ∫ du/(A+B u^2): AB>0 -> atan; AB<0 -> log. A=0 not handled
            // (pure opposite-trig cases already covered by part 7).
            {
                Op numOp = Op::Sin; Id numL = NIL; long double cfN = 1; bool okN = false;
                const Node na2 = t[nd.a];
                auto trigOf = [&](Id f, Op& op, Id& L) -> bool {
                    const Node fn = t[f];
                    if (fn.op != Op::Sin && fn.op != Op::Cos) return false;
                    op = fn.op; L = fn.a; return true;
                };
                if (trigOf(nd.a, numOp, numL)) { okN = true; }
                else if (na2.op == Op::Mul) {
                    if (t[na2.a].op == Op::Const && trigOf(na2.b, numOp, numL)) { cfN = na2.a == NIL ? 0 : t[na2.a].v; okN = true; }
                    else if (t[na2.b].op == Op::Const && trigOf(na2.a, numOp, numL)) { cfN = t[na2.b].v; okN = true; }
                } else if (na2.op == Op::Neg && trigOf(na2.a, numOp, numL)) { cfN = -1; okN = true; }
                Op denOp = Op::Sin; Id denL = NIL; long double a0 = 0, bcoef = 0; bool okD = false;
                auto denTerm = [&](Id f, long double& cf, Op& op, Id& L) -> bool {
                    const Node fn = t[f];
                    if (fn.op == Op::PowI && fn.n == 2 && (t[fn.a].op == Op::Sin || t[fn.a].op == Op::Cos)) {
                        op = t[fn.a].op; L = t[fn.a].a; cf = 1; return true;
                    }
                    if (fn.op == Op::Mul) {
                        if (t[fn.a].op == Op::Const && t[fn.b].op == Op::PowI && t[fn.b].n == 2 &&
                            (t[t[fn.b].a].op == Op::Sin || t[t[fn.b].a].op == Op::Cos)) {
                            op = t[t[fn.b].a].op; L = t[t[fn.b].a].a; cf = t[fn.a].v; return true;
                        }
                        if (t[fn.b].op == Op::Const && t[fn.a].op == Op::PowI && t[fn.a].n == 2 &&
                            (t[t[fn.a].a].op == Op::Sin || t[t[fn.a].a].op == Op::Cos)) {
                            op = t[t[fn.a].a].op; L = t[t[fn.a].a].a; cf = t[fn.b].v; return true;
                        }
                    }
                    if (fn.op == Op::Neg && t[fn.a].op == Op::PowI && t[fn.a].n == 2 &&
                        (t[t[fn.a].a].op == Op::Sin || t[t[fn.a].a].op == Op::Cos)) {
                        op = t[t[fn.a].a].op; L = t[t[fn.a].a].a; cf = -1; return true;
                    }
                    return false;
                };
                const Node db2 = t[nd.b];
                if (db2.op == Op::Add || db2.op == Op::Sub) {
                    const bool sub = db2.op == Op::Sub;
                    for (int s = 0; s < 2; ++s) {
                        const Id u = s == 0 ? db2.a : db2.b, v = s == 0 ? db2.b : db2.a;
                        if (t[u].op == Op::Const && denTerm(v, bcoef, denOp, denL)) {
                            a0 = t[u].v; if (sub && s == 1) a0 = -a0;
                            if (sub && s == 0) bcoef = -bcoef;
                            okD = true; break;
                        }
                    }
                } else if (denTerm(nd.b, bcoef, denOp, denL)) { a0 = 0; okD = true; }
                if (okN && okD && cfN != 0 && bcoef != 0) {
                    const Op uOp = numOp == denOp ? (numOp == Op::Sin ? Op::Cos : Op::Sin) : denOp;
                    const Id uNode = mk(uOp, numL);
                    const long double sgn = numOp == Op::Sin ? -1.0L : 1.0L;
                    auto build11 = [&](auto AA, auto BB, auto al, auto cf) -> Id {
                        using TT = decltype(AA);
                        if (al == TT(0) || BB == TT(0) || AA == TT(0)) return NIL;
                        const TT outer = cf * TT(sgn) / al;
                        if (AA * BB > TT(0)) {
                            const TT s = std::sqrt(AA * BB);
                            const TT k = std::sqrt(BB / AA);
                            const TT asign = AA < TT(0) ? TT(-1) : TT(1);
                            return mul(cst(asign * outer / s), mk(Op::Atan, mul(cst(k), uNode)));
                        }
                        const TT r = std::sqrt(-AA / BB);
                        const TT coef = outer / (TT(2) * BB * r);
                        return mul(cst(coef), lnAbs(dv(sub(uNode, cst(r)), add(uNode, cst(r)))));
                    };
                    if (kPrecise) {
                        long double al1, be1, al2, be2;
                        if (linL(numL, al1, be1) && linL(denL, al2, be2) && al1 == al2 && be1 == be2 && al1 != 0) {
                            long double AA = a0, BB = bcoef;
                            if (numOp == denOp) { AA = a0 + bcoef; BB = -bcoef; }
                            if (Id r = build11(AA, BB, al1, cfN); r != NIL) return r;
                        }
                    } else {
                        double al1, be1, al2, be2;
                        if (lin(numL, al1, be1) && lin(denL, al2, be2) && al1 == al2 && be1 == be2 && al1 != 0) {
                            double AA = static_cast<double>(a0), BB = static_cast<double>(bcoef);
                            if (numOp == denOp) { AA = static_cast<double>(a0 + bcoef); BB = -static_cast<double>(bcoef); }
                            if (Id r = build11(AA, BB, al1, static_cast<double>(cfN)); r != NIL) return r;
                        }
                    }
                }
            }
            // P(x) / (a x+b)^r, r fractional: same substitution.
            // Precise mode (item 9, part 8): linPowPolyL.
            if (kPrecise) { if (Id r = linPowPolyL(nd.b, nd.a, -1.0L); r != NIL) return r; }
            else if (Id r = linPowPoly(nd.b, nd.a, -1.0); r != NIL) return r;
            // exp(L1)/L2 -> e^{b1-a1*b2/a2}/a2 * Ei((a1/a2)*L2) (L1, L2 linear, a1,a2 != 0);
            // L1 == L2 reduces to Ei(L)/a. Substitution u = L2.
            // Precise mode (item 9, part 10b): m, k and the coefficient
            // in long double (linL); by default, the double path
            // reproduces the old one.
            {
                double a1, b1;
                Id earg = NIL;
                double cf = 1.0;
                long double cfL = 1.0L;
                const Node na = t[nd.a];
                if (na.op == Op::Exp) earg = na.a;
                else if (na.op == Op::Mul) {
                    if (t[na.a].op == Op::Const && t[na.b].op == Op::Exp) { cf = static_cast<double>(t[na.a].v); cfL = t[na.a].v; earg = t[na.b].a; }
                    else if (t[na.b].op == Op::Const && t[na.a].op == Op::Exp) { cf = static_cast<double>(t[na.b].v); cfL = t[na.b].v; earg = t[na.a].a; }
                }
                if (kPrecise && earg != NIL) {
                    long double a1L, b1L, a2L, b2L;
                    if (linL(earg, a1L, b1L) && a1L != 0 && linL(nd.b, a2L, b2L) && a2L != 0) {
                        const long double mL = a1L / a2L;
                        const long double kL = b1L - a1L * b2L / a2L;
                        return mul(cst(cfL * std::exp(kL) / a2L), mk(Op::Ei, mul(cst(mL), nd.b)));
                    }
                }
                if (earg != NIL && lin(earg, a1, b1) && a1 != 0) {
                    double a2, b2;
                    if (lin(nd.b, a2, b2) && a2 != 0) {
                        const double m = a1 / a2;
                        const double k = b1 - a1 * b2 / a2;
                        return mul(cst(cf * std::exp(k) / a2), mk(Op::Ei, mul(cst(m), nd.b)));
                    }
                }
            }
            // sin(L1)/L2 -> Si(L1)/a2, cos(L1)/L2 -> Ci(L1)/a2 (L1 proportional to L2:
            // a1*b2 == a2*b1, a1,a2 != 0; covers numerator c*sin(L1)/c*cos(L1) too).
            // d/dx Si(L1)/a2 = sin(L1)/L1 * a1/a2 = sin(L1)/L2, since L1/a1 = L2/a2.
            // Precise mode (item 9, part 10b): proportionality and
            // the coefficient in long double (linL); by default, the
            // double path reproduces the old one.
            {
                double a1, b1;
                Id trigArg = NIL;
                bool isSin = false;
                double cf = 1.0;
                long double cfL = 1.0L;
                const Node na = t[nd.a];
                auto trigOf = [&](Id e, bool& s) -> Id {
                    if (t[e].op == Op::Sin) { s = true; return t[e].a; }
                    if (t[e].op == Op::Cos) { s = false; return t[e].a; }
                    return NIL;
                };
                if (trigArg = trigOf(nd.a, isSin); trigArg != NIL) { /* direct */ }
                else if (na.op == Op::Mul) {
                    if (t[na.a].op == Op::Const && trigOf(na.b, isSin) != NIL) {
                        cf = static_cast<double>(t[na.a].v); cfL = t[na.a].v; trigArg = trigOf(na.b, isSin);
                    } else if (t[na.b].op == Op::Const && trigOf(na.a, isSin) != NIL) {
                        cf = static_cast<double>(t[na.b].v); cfL = t[na.b].v; trigArg = trigOf(na.a, isSin);
                    }
                }
                if (kPrecise && trigArg != NIL) {
                    long double a1L, b1L, a2L, b2L;
                    if (linL(trigArg, a1L, b1L) && a1L != 0 && linL(nd.b, a2L, b2L) && a2L != 0 && a1L * b2L == a2L * b1L)
                        return mul(cst(cfL / a2L), mk(isSin ? Op::Si : Op::Ci, trigArg));
                }
                if (trigArg != NIL && lin(trigArg, a1, b1) && a1 != 0) {
                    double a2, b2;
                    if (lin(nd.b, a2, b2) && a2 != 0 && a1 * b2 == a2 * b1)
                        return mul(cst(cf / a2), mk(isSin ? Op::Si : Op::Ci, trigArg));
                }
            }
            // c/(a + b*sin(L)) and c/(a + b*cos(L)), L linear: a > |b|
            // (part 3), a = |b| and |a| < |b| (part 4, log form),
            // a = 0 (part 5), c/(a + b*sin(L) + d*cos(L)) (part 6):
            // Weierstrass substitution t = tan(L/2)
            // (integration — overnight 11/12). cos: (2/s)*atan(q*tan(L/2)),
            // q = sqrt((a-b)/(a+b)); sin: (2/s)*atan((a*tan(L/2)+b)/s);
            // s = sqrt(a^2-b^2); all divided by al (dL = al*dx).
            // No polynomial expansion — not the prohibited polynomial
            // by-parts rule (rounds 7/8).
            {
                // matches the denominator: returns L, isSin and the constant
                // nodes a and b (bNIL => b = 1); negB => b = -b.
                Id Larg = NIL, aNode = NIL, bNode = NIL;
                bool isSin = false, negB = false, ok = false;
                auto trigTerm = [&](Id e, bool& s, Id& bN, bool& neg) -> Id {
                    neg = false; bN = NIL;
                    if (t[e].op == Op::Sin) { s = true; return t[e].a; }
                    if (t[e].op == Op::Cos) { s = false; return t[e].a; }
                    if (t[e].op == Op::Neg) {
                        if (t[t[e].a].op == Op::Sin) { s = true; neg = true; return t[t[e].a].a; }
                        if (t[t[e].a].op == Op::Cos) { s = false; neg = true; return t[t[e].a].a; }
                        return NIL;
                    }
                    if (t[e].op == Op::Mul) {
                        for (int k = 0; k < 2; ++k) {
                            const Id cc = k == 0 ? t[e].a : t[e].b, tt = k == 0 ? t[e].b : t[e].a;
                            if (t[cc].op == Op::Const && (t[tt].op == Op::Sin || t[tt].op == Op::Cos)) {
                                s = t[tt].op == Op::Sin; bN = cc; return t[tt].a;
                            }
                        }
                    }
                    return NIL;
                };
                auto trySide = [&](Id u, Id v, bool sub) -> bool {
                    if (t[u].op != Op::Const) return false;
                    bool s; Id bN; bool neg;
                    Id L = trigTerm(v, s, bN, neg);
                    if (L == NIL) return false;
                    aNode = u; bNode = bN; isSin = s; Larg = L;
                    negB = sub ? !neg : neg;
                    return true;
                };
                const Node db = t[nd.b];
                if (db.op == Op::Add) ok = trySide(db.a, db.b, false) || trySide(db.b, db.a, false);
                else if (db.op == Op::Sub) ok = trySide(db.a, db.b, true);
                else {  // pure trig denominator (a = 0, part 5): b*sin(L), sin(L)...
                    bool s2; Id bN2; bool neg2;
                    Id L2 = trigTerm(nd.b, s2, bN2, neg2);
                    if (L2 != NIL) { aNode = NIL; bNode = bN2; isSin = s2; Larg = L2; negB = neg2; ok = true; }
                }
                if (ok && nd.a != NIL && t[nd.a].op == Op::Const) {
                    auto buildW = [&](auto aa, auto bb, auto al, auto cf) -> Id {
                        using TT = decltype(aa);
                        if (bb == TT(0) || al == TT(0)) return NIL;
                        Id t2 = mk(Op::Tan, dv(Larg, cst(2)));
                        // a = 0 (integration — overnight 11/12, part 5):
                        // sin: (c/(al*b))*ln|tan(L/2)|; cos:
                        // (c/(al*b))*ln|tan(L/2+pi/4)|. The log singularities
                        // coincide with the integrand poles
                        // (L = k*pi for sin, L = pi/2+k*pi for cos), without the
                        // branch jump of the part 3 atan form.
                        if (aa == TT(0)) {
                            if (isSin) return mul(cst(cf / al / bb), lnAbs(t2));
                            Id u = add(dv(Larg, cst(2)), cst(std::numbers::pi_v<TT> / TT(4)));
                            return mul(cst(cf / al / bb), lnAbs(mk(Op::Tan, u)));
                        }
                        if (aa > std::fabs(bb)) {
                            const TT s = std::sqrt(aa * aa - bb * bb);
                            Id inner = isSin ? dv(add(mul(cst(aa), t2), cst(bb)), cst(s))
                                             : mul(cst(std::sqrt((aa - bb) / (aa + bb))), t2);
                            return mul(cst(cf / al * TT(2) / s), mk(Op::Atan, inner));
                        }
                        // Boundary a = |b| (integration — overnight 11/12,
                        // part 4): denominator becomes a perfect square in
                        // t. sin: -2c/(al*(a*t+b)); cos, b = a: c*t/(al*a);
                        // cos, b = -a: -c/(al*a*t).
                        if (aa == std::fabs(bb)) {
                            if (isSin) return dv(cst(-TT(2) * cf / al), add(mul(cst(aa), t2), cst(bb)));
                            if (bb == aa) return mul(cst(cf / al / aa), t2);
                            return dv(cst(-cf / al / aa), t2);
                        }
                        // |a| < |b| (part 4): positive discriminant,
                        // log form. sin, s = sqrt(b^2-a^2):
                        // (c/(al*s))*ln|(a*t+b-s)/(a*t+b+s)|; cos,
                        // q = sqrt((a+b)/(b-a)):
                        // (c/(al*(a-b)*q))*ln|(t-q)/(t+q)|.
                        if (aa != TT(0) && std::fabs(aa) < std::fabs(bb)) {
                            if (isSin) {
                                const TT s = std::sqrt(bb * bb - aa * aa);
                                Id atb = add(mul(cst(aa), t2), cst(bb));
                                return mul(cst(cf / al / s), lnAbs(dv(sub(atb, cst(s)), add(atb, cst(s)))));
                            }
                            const TT q = std::sqrt((aa + bb) / (bb - aa));
                            return mul(cst(cf / al / (aa - bb) / q),
                                      lnAbs(dv(sub(t2, cst(q)), add(t2, cst(q)))));
                        }
                        return NIL;
                    };
                    if (kPrecise) {
                        long double aL, bL, alL, beL;
                        const long double av = aNode == NIL ? 0.0L : t[aNode].v;
                        const long double bv = bNode == NIL ? 1.0L : t[bNode].v;
                        if (linL(Larg, alL, beL) && alL != 0)
                            if (Id r = buildW(av, negB ? -bv : bv, alL, t[nd.a].v); r != NIL) return r;
                    } else {
                        double al, be;
                        const double av = aNode == NIL ? 0.0 : static_cast<double>(t[aNode].v);
                        const double bv = bNode == NIL ? 1.0 : static_cast<double>(t[bNode].v);
                        if (lin(Larg, al, be) && al != 0)
                            if (Id r = buildW(av, negB ? -bv : bv, al, static_cast<double>(t[nd.a].v)); r != NIL) return r;
                    }
                }
                // c/(a + b*sin(L) + d*cos(L)), L linear (part 6):
                // Weierstrass t = tan(L/2): the denominator becomes
                // (A t^2 + 2b t + C)/(1+t^2), A = a-d, C = a+d.
                // R^2 = b^2+d^2: R<|a| -> atan; R=|a| -> rational
                // (perfect square); R>|a| -> log; A=0 -> simple log.
                // Generalizes parts 3-5 (d=0 or b=0). No polynomial
                // expansion.
                if (!ok && nd.a != NIL && t[nd.a].op == Op::Const) {
                    long double aC = 0, bC = 0, dC = 0;
                    bool hasS = false, hasC = false, bad = false;
                    Id Ls = NIL, Lc = NIL;
                    auto linEq = [&](Id L1, Id L2) -> bool {
                        double a1, b1, a2, b2;
                        return lin(L1, a1, b1) && lin(L2, a2, b2) && a1 == a2 && b1 == b2;
                    };
                    auto collect = [&](auto&& self, Id e, long double sg) -> void {
                        if (bad) return;
                        const Node n = t[e];
                        if (n.op == Op::Add) { self(self, n.a, sg); self(self, n.b, sg); return; }
                        if (n.op == Op::Sub) { self(self, n.a, sg); self(self, n.b, -sg); return; }
                        if (n.op == Op::Neg) { self(self, n.a, -sg); return; }
                        if (n.op == Op::Const) { aC += sg * n.v; return; }
                        bool s; Id bN; bool neg;
                        Id L = trigTerm(e, s, bN, neg);
                        if (L == NIL) { bad = true; return; }
                        long double coef = (bN == NIL ? 1.0L : t[bN].v) * (neg ? -1.0L : 1.0L) * sg;
                        if (s) {
                            if (hasS && !linEq(Ls, L)) { bad = true; return; }
                            bC += coef; hasS = true; Ls = L;
                        } else {
                            if (hasC && !linEq(Lc, L)) { bad = true; return; }
                            dC += coef; hasC = true; Lc = L;
                        }
                    };
                    collect(collect, nd.b, 1.0L);
                    if (!bad && hasS && hasC) {
                        auto buildWC = [&](auto aa, auto bb, auto dd, auto al, auto cf) -> Id {
                            using TT = decltype(aa);
                            if (al == TT(0)) return NIL;
                            Id t2 = mk(Op::Tan, dv(Ls, cst(2)));
                            const TT A = aa - dd, C = aa + dd;
                            const TT R2 = bb * bb + dd * dd;
                            const TT a2 = aa * aa;
                            if (R2 < a2) {  // atan
                                const TT s = std::sqrt(a2 - R2);
                                return mul(cst(cf / al * TT(2) / s),
                                           mk(Op::Atan, dv(add(mul(cst(A), t2), cst(bb)), cst(s))));
                            }
                            if (R2 == a2) {  // perfect square (A != 0 here)
                                if (A == TT(0)) return NIL;
                                return dv(cst(-TT(2) * cf / al / A), add(t2, cst(bb / A)));
                            }
                            // R > |a|: log. A = 0 (a = d, b != 0): Q linear.
                            const TT s = std::sqrt(R2 - a2);
                            if (A == TT(0)) {
                                if (bb == TT(0)) return NIL;
                                return mul(cst(cf / al / bb),
                                           lnAbs(add(mul(cst(TT(2) * bb), t2), cst(C))));
                            }
                            Id atb = add(mul(cst(A), t2), cst(bb));
                            return mul(cst(cf / al / s), lnAbs(dv(sub(atb, cst(s)), add(atb, cst(s)))));
                        };
                        if (kPrecise) {
                            long double alS, beS, alC, beC;
                            if (linL(Ls, alS, beS) && linL(Lc, alC, beC) && alS == alC && beS == beC && alS != 0)
                                if (Id r = buildWC(aC, bC, dC, alS, t[nd.a].v); r != NIL) return r;
                        } else {
                            double alS, beS, alC, beC;
                            if (lin(Ls, alS, beS) && lin(Lc, alC, beC) && alS == alC && beS == beC && alS != 0)
                                if (Id r = buildWC(static_cast<double>(aC), static_cast<double>(bC), static_cast<double>(dC), alS, static_cast<double>(t[nd.a].v)); r != NIL) return r;
                        }
                    }
                }
                // c/(a + b*sin(L)^2 + d*sin(L)*cos(L) + e*cos(L)^2), L linear
                // (part 11): Weierstrass t = tan(L/2) gives the palindromic
                // quartic Q(t) = A*t^4 - 2d*t^3 + C*t^2 + 2d*t + A,
                // A = a+e, C = 2a+4b-2e, with dx = 2dt/(al*(1+t^2));
                // dividing numerator and denominator by t^2, u = t - 1/t
                // reduces the integral to (c/al)*int 2du/(A*u^2 - 2d*u + 4(a+b)).
                // No polynomial expansion — not the prohibited by-parts
                // rule (rounds 7/8). Constant denominator
                // (b = e, d = 0) is left to the existing paths.
                if (nd.a != NIL && t[nd.a].op == Op::Const) {
                    long double aQ = 0, bQ = 0, dQ = 0, eQ = 0;
                    bool badQ = false, hasQ = false;
                    Id LQ = NIL;
                    auto linEqQ = [&](Id L1, Id L2) -> bool {
                        double a1, b1, a2, b2;
                        return lin(L1, a1, b1) && lin(L2, a2, b2) && a1 == a2 && b1 == b2;
                    };
                    auto collectQ = [&](auto&& self, Id e, long double sg) -> void {
                        if (badQ) return;
                        const Node n = t[e];
                        if (n.op == Op::Add) { self(self, n.a, sg); self(self, n.b, sg); return; }
                        if (n.op == Op::Sub) { self(self, n.a, sg); self(self, n.b, -sg); return; }
                        if (n.op == Op::Neg) { self(self, n.a, -sg); return; }
                        if (n.op == Op::Const) { aQ += sg * n.v; hasQ = true; return; }
                        std::vector<Id> facs;
                        flatten(e, facs);
                        long double coef = sg;
                        int nSin = 0, nCos = 0;
                        for (Id f : facs) {
                            const Node fn = t[f];
                            if (fn.op == Op::Const) { coef *= fn.v; continue; }
                            Op op; Id L;
                            int cnt = 1;
                            if (fn.op == Op::PowI && fn.n == 2 && (t[fn.a].op == Op::Sin || t[fn.a].op == Op::Cos)) {
                                op = t[fn.a].op; L = t[fn.a].a; cnt = 2;
                            } else if (fn.op == Op::Sin || fn.op == Op::Cos) {
                                op = fn.op; L = fn.a;
                            } else { badQ = true; return; }
                            if (LQ == NIL) LQ = L;
                            else if (!linEqQ(LQ, L)) { badQ = true; return; }
                            if (op == Op::Sin) nSin += cnt; else nCos += cnt;
                        }
                        if (nSin + nCos != 2) { badQ = true; return; }
                        hasQ = true;
                        if (nSin == 2) bQ += coef;
                        else if (nCos == 2) eQ += coef;
                        else dQ += coef;
                    };
                    collectQ(collectQ, nd.b, 1.0L);
                    if (!badQ && hasQ && LQ != NIL && !(bQ == eQ && dQ == 0)) {
                        auto buildWQ = [&](auto aa, auto bb, auto dd, auto ee, auto al, auto be, auto cf) -> Id {
                            using TT = decltype(aa);
                            if (al == TT(0)) return NIL;
                            Id t2 = mk(Op::Tan, dv(LQ, cst(2)));
                            Id u = sub(t2, dv(cst(1), t2));
                            const TT A = aa + ee, K = TT(4) * (aa + bb);
                            const TT cf2 = cf / al;
                            if (A == TT(0)) {
                                if (dd != TT(0)) {
                                    if (be == TT(0)) return NIL;  // u -> -inf at t = 0: log would give nan
                                    return mul(cst(-cf2 / dd), lnAbs(sub(mul(cst(TT(-2) * dd), u), cst(-K))));
                                }
                                if (K == TT(0)) return NIL;
                                return mul(cst(TT(2) * cf2 / K), u);
                            }
                            const TT dq = TT(4) * dd * dd - TT(4) * A * K;
                            Id lin = sub(mul(cst(TT(2) * A), u), cst(TT(2) * dd));
                            if (dq < TT(0)) {
                                const TT s = std::sqrt(-dq);
                                return mul(cst(cf2 * TT(4) / s), mk(Op::Atan, dv(lin, cst(s))));
                            }
                            if (dq == TT(0)) return dv(cst(TT(-2) * cf2), sub(mul(cst(A), u), cst(dd)));
                            if (be == TT(0)) return NIL;  // u -> -inf at t = 0: log would give nan
                            const TT s = std::sqrt(dq);
                            return mul(cst(cf2 * TT(2) / s), lnAbs(dv(sub(lin, cst(s)), add(lin, cst(s)))));
                        };
                        if (kPrecise) {
                            long double alQ, beQ;
                            if (linL(LQ, alQ, beQ) && alQ != 0)
                                if (Id r = buildWQ(aQ, bQ, dQ, eQ, alQ, beQ, t[nd.a].v); r != NIL) return r;
                        } else {
                            double alQ, beQ;
                            if (lin(LQ, alQ, beQ) && alQ != 0)
                                if (Id r = buildWQ(static_cast<double>(aQ), static_cast<double>(bQ), static_cast<double>(dQ), static_cast<double>(eQ), alQ, beQ, static_cast<double>(t[nd.a].v)); r != NIL) return r;
                        }
                    }
                }
            }
            // (p*sin L + q*cos L + r)/(a + b*sin L + d*cos L), L linear,
            // (integration — overnight 11/12, part 12): decomposition
            // A*D'/D + B + C/D with D = a+b*sin L+d*cos L,
            // D' = al*(b*cos L - d*sin L): solving
            // -A*al*d + B*b = p, A*al*b + B*d = q, B*a + C = r
            // (det = -al*(b^2+d^2)), the antiderivative is
            // A*ln|D| + B*L/al + C*F_D, where F_D is the antiderivative of 1/D
            // by Weierstrass (parts 3-6, unified form in t=tan(L/2):
            // R^2<b... R=|a| rational with A=0 -> t/(al*a); pure a=0 ->
            // log forms of part 5). Covers sin/(a+b cos),
            // cos/(a+b sin), sin/(a+b sin), cos/(a+b cos) and mixes.
            // No polynomial expansion — not the prohibited by-parts rule.
            {
                long double a12 = 0, b12 = 0, d12 = 0, p12 = 0, q12 = 0, r12 = 0;
                bool bad12 = false;
                Id L12 = NIL;
                auto linEq12 = [&](Id L1, Id L2) -> bool {
                    double a1, b1, a2, b2;
                    return lin(L1, a1, b1) && lin(L2, a2, b2) && a1 == a2 && b1 == b2;
                };
                auto trigTerm12 = [&](Id e, bool& s, Id& bN, bool& neg) -> Id {
                    neg = false; bN = NIL;
                    if (t[e].op == Op::Sin) { s = true; return t[e].a; }
                    if (t[e].op == Op::Cos) { s = false; return t[e].a; }
                    if (t[e].op == Op::Neg) {
                        if (t[t[e].a].op == Op::Sin) { s = true; neg = true; return t[t[e].a].a; }
                        if (t[t[e].a].op == Op::Cos) { s = false; neg = true; return t[t[e].a].a; }
                        return NIL;
                    }
                    if (t[e].op == Op::Mul) {
                        for (int k = 0; k < 2; ++k) {
                            const Id cc = k == 0 ? t[e].a : t[e].b, tt = k == 0 ? t[e].b : t[e].a;
                            if (t[cc].op == Op::Const && (t[tt].op == Op::Sin || t[tt].op == Op::Cos)) {
                                s = t[tt].op == Op::Sin; bN = cc; return t[tt].a;
                            }
                        }
                    }
                    return NIL;
                };
                auto collect12 = [&](auto&& self, Id e, long double sg, bool denom) -> void {
                    if (bad12) return;
                    const Node n = t[e];
                    if (n.op == Op::Add) { self(self, n.a, sg, denom); self(self, n.b, sg, denom); return; }
                    if (n.op == Op::Sub) { self(self, n.a, sg, denom); self(self, n.b, -sg, denom); return; }
                    if (n.op == Op::Neg) { self(self, n.a, -sg, denom); return; }
                    if (n.op == Op::Const) {
                        if (denom) a12 += sg * n.v; else r12 += sg * n.v;
                        return;
                    }
                    bool s; Id bN; bool neg;
                    Id L = trigTerm12(e, s, bN, neg);
                    if (L == NIL) { bad12 = true; return; }
                    if (L12 == NIL) L12 = L;
                    else if (!linEq12(L12, L)) { bad12 = true; return; }
                    long double coef = (bN == NIL ? 1.0L : t[bN].v) * (neg ? -1.0L : 1.0L) * sg;
                    if (denom) { if (s) b12 += coef; else d12 += coef; }
                    else { if (s) p12 += coef; else q12 += coef; }
                };
                collect12(collect12, nd.b, 1.0L, true);
                if (!bad12) collect12(collect12, nd.a, 1.0L, false);
                if (!bad12 && L12 != NIL && (p12 != 0 || q12 != 0)) {
                    auto buildFD = [&](auto aa, auto bs, auto dc, auto al, auto cf, Id LL) -> Id {
                        using TT = decltype(aa);
                        if (al == TT(0) || cf == TT(0)) return NIL;
                        Id t2 = mk(Op::Tan, dv(LL, cst(2)));
                        const TT A = aa - dc, C = aa + dc;
                        const TT R2 = bs * bs + dc * dc;
                        const TT a2 = aa * aa;
                        if (aa == TT(0)) {
                            if (dc == TT(0)) {
                                if (bs == TT(0)) return NIL;
                                return mul(cst(cf / al / bs), lnAbs(t2));
                            }
                            if (bs == TT(0)) {
                                Id u = add(dv(LL, cst(2)), cst(std::numbers::pi_v<TT> / TT(4)));
                                return mul(cst(cf / al / dc), lnAbs(mk(Op::Tan, u)));
                            }
                        }
                        if (R2 < a2) {
                            const TT s = std::sqrt(a2 - R2);
                            return mul(cst(cf / al * TT(2) / s),
                                       mk(Op::Atan, dv(add(mul(cst(A), t2), cst(bs)), cst(s))));
                        }
                        if (R2 == a2) {
                            if (A == TT(0)) return mul(cst(cf / al / aa), t2);
                            return dv(cst(-TT(2) * cf / al / A), add(t2, cst(bs / A)));
                        }
                        const TT s = std::sqrt(R2 - a2);
                        if (A == TT(0)) {
                            if (bs == TT(0)) return NIL;
                            return mul(cst(cf / al / bs),
                                       lnAbs(add(mul(cst(TT(2) * bs), t2), cst(C))));
                        }
                        Id atb = add(mul(cst(A), t2), cst(bs));
                        return mul(cst(cf / al / s), lnAbs(dv(sub(atb, cst(s)), add(atb, cst(s)))));
                    };
                    auto build12 = [&](auto aa, auto bs, auto dc, auto pp, auto qq, auto rr, auto al, Id LL) -> Id {
                        using TT = decltype(aa);
                        if (al == TT(0)) return NIL;
                        const TT R2 = bs * bs + dc * dc;
                        if (R2 == TT(0)) return NIL;
                        const TT det = -al * R2;
                        const TT Acoef = (pp * dc - qq * bs) / det;
                        const TT Bcoef = -al * (dc * qq + bs * pp) / det;
                        const TT Ccoef = rr - Bcoef * aa;
                        Id res = NIL;
                        auto acc = [&](Id term) {
                            if (term == NIL) return;
                            res = res == NIL ? term : add(res, term);
                        };
                        if (Acoef != TT(0)) acc(mul(cst(Acoef), lnAbs(nd.b)));
                        if (Bcoef != TT(0)) acc(mul(cst(Bcoef), dv(LL, cst(al))));
                        if (Ccoef != TT(0)) {
                            Id f = buildFD(aa, bs, dc, al, Ccoef, LL);
                            if (f == NIL) return NIL;
                            acc(f);
                        }
                        return res;
                    };
                    if (kPrecise) {
                        long double al12, be12;
                        if (linL(L12, al12, be12) && al12 != 0)
                            if (Id r = build12(a12, b12, d12, p12, q12, r12, al12, L12); r != NIL) return r;
                    } else {
                        double al12, be12;
                        if (lin(L12, al12, be12) && al12 != 0)
                            if (Id r = build12(static_cast<double>(a12), static_cast<double>(b12), static_cast<double>(d12),
                                               static_cast<double>(p12), static_cast<double>(q12), static_cast<double>(r12), al12, L12); r != NIL) return r;
                    }
                }
            }
            // ∫ c·sin^{2k+1}(L)·cos(L)/(a+b·sin²L) and the cos analog
            // (integration — overnight 11/12, part 17): k>=1, same linear L.
            // u = a+b·S, S = trig^2 of the odd exponent: du/dx =
            // ±2αb·sin·cos and the rest becomes ((u-a)/b)^k/du — division of the
            // polynomial in u by u (terms u^{j-1} + log). Generalizes
            // part 16 (k=0) with no polynomial expansion in x.
            {
                struct Fac17 { Op op; Id L; int e; };
                std::vector<Fac17> facs17;
                long double cf17 = 1;
                bool okF17 = true;
                std::vector<Id> st17{nd.a};
                while (!st17.empty() && okF17) {
                    const Id f = st17.back(); st17.pop_back();
                    const Node fn = t[f];
                    if (fn.op == Op::Neg) { cf17 = -cf17; st17.push_back(fn.a); }
                    else if (fn.op == Op::Mul) { st17.push_back(fn.a); st17.push_back(fn.b); }
                    else if (fn.op == Op::Const && !fn.hasX) { cf17 *= fn.v; }
                    else if (fn.op == Op::Sin || fn.op == Op::Cos) facs17.push_back({fn.op, fn.a, 1});
                    else if (fn.op == Op::PowI && fn.n >= 1 && fn.n <= 13 &&
                             (t[fn.a].op == Op::Sin || t[fn.a].op == Op::Cos))
                        facs17.push_back({t[fn.a].op, t[fn.a].a, fn.n});
                    else okF17 = false;
                }
                Op powOp17 = Op::Sin; Id powL17 = NIL, othL17 = NIL;
                int ePow17 = 0, eOth17 = 0; bool shape17 = false;
                if (okF17 && cf17 != 0 && !facs17.empty()) {
                    for (const Fac17& fc : facs17) {
                        if (fc.op == Op::Sin) { ePow17 += (powOp17 == Op::Sin ? fc.e : 0); if (powOp17 == Op::Sin && powL17 == NIL) powL17 = fc.L; }
                    }
                    // classify by summing exponents per trig type
                    int eS = 0, eC = 0; Id LS = NIL, LC = NIL; bool mixL = false;
                    for (const Fac17& fc : facs17) {
                        if (fc.op == Op::Sin) { eS += fc.e; if (LS == NIL) LS = fc.L; else if (LS != fc.L) mixL = true; }
                        else { eC += fc.e; if (LC == NIL) LC = fc.L; else if (LC != fc.L) mixL = true; }
                    }
                    if (!mixL && eS >= 3 && eS % 2 == 1 && eC == 1) { powOp17 = Op::Sin; powL17 = LS; othL17 = LC; ePow17 = eS; eOth17 = eC; shape17 = true; }
                    else if (!mixL && eC >= 3 && eC % 2 == 1 && eS == 1) { powOp17 = Op::Cos; powL17 = LC; othL17 = LS; ePow17 = eC; eOth17 = eS; shape17 = true; }
                }
                if (shape17) {
                    // denominator a+b·S with S = (odd-exponent trig)^2
                    auto sq17 = [&](Id f, Op& op, Id& L, long double& cf) -> bool {
                        const Node fn = t[f];
                        cf = 1; Id base = f;
                        if (fn.op == Op::Mul) {
                            if (t[fn.a].op == Op::Const && !t[fn.a].hasX) { cf = t[fn.a].v; base = fn.b; }
                            else if (t[fn.b].op == Op::Const && !t[fn.b].hasX) { cf = t[fn.b].v; base = fn.a; }
                            else return false;
                        } else if (fn.op == Op::Neg) { cf = -1; base = fn.a; }
                        const Node bn = t[base];
                        if (bn.op != Op::PowI || bn.n != 2) return false;
                        const Node bb = t[bn.a];
                        if (bb.op != Op::Sin && bb.op != Op::Cos) return false;
                        op = bb.op; L = bb.a; return true;
                    };
                    long double a17 = 0, b17 = 0; Op denOp17 = Op::Sin; Id denL17 = NIL; bool okD17 = false;
                    const Node db17 = t[nd.b];
                    if (db17.op == Op::Add || db17.op == Op::Sub) {
                        const bool sub17 = db17.op == Op::Sub;
                        for (int s = 0; s < 2 && !okD17; ++s) {
                            const Id u = s == 0 ? db17.a : db17.b, v = s == 0 ? db17.b : db17.a;
                            long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                            if (t[u].op == Op::Const && sq17(v, oD, LD, cfD) && cfD != 0) {
                                a17 = t[u].v; b17 = cfD; denOp17 = oD; denL17 = LD;
                                if (sub17 && s == 1) a17 = -a17;
                                if (sub17 && s == 0) b17 = -b17;
                                okD17 = true;
                            }
                        }
                    } else {
                        long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                        if (sq17(nd.b, oD, LD, cfD) && cfD != 0) { a17 = 0; b17 = cfD; denOp17 = oD; denL17 = LD; okD17 = true; }
                    }
                    if (okD17 && b17 != 0 && denOp17 == powOp17) {
                        long double al17 = 0; bool sameL17 = false;
                        if (kPrecise) {
                            long double a1, b1, a2, b2, a3, b3, a4, b4;
                            sameL17 = linL(powL17, a1, b1) && linL(othL17, a2, b2) && linL(denL17, a3, b3) &&
                                      a1 != 0 && a1 == a2 && a1 == a3 && b1 == b2 && b1 == b3;
                            al17 = a1; (void)a4; (void)b4;
                        } else {
                            double a1, b1, a2, b2, a3, b3;
                            sameL17 = lin(powL17, a1, b1) && lin(othL17, a2, b2) && lin(denL17, a3, b3) &&
                                      a1 != 0 && a1 == a2 && a1 == a3 && b1 == b2 && b1 == b3;
                            al17 = a1;
                        }
                        if (sameL17 && al17 != 0) {
                            const int k17 = (ePow17 - 1) / 2;
                            const long double pre17 = cf17 / (2 * al17 * b17) * (powOp17 == Op::Sin ? 1.0L : -1.0L);
                            long double bk17 = 1;
                            for (int i = 0; i < k17; ++i) bk17 *= b17;
                            Id res17 = NIL;
                            auto addT17 = [&](long double coef, Id term) {
                                if (coef == 0) return;
                                Id tm = mul(cst(coef), term);
                                res17 = (res17 == NIL) ? tm : plus(res17, tm);
                            };
                            for (int j = 1; j <= k17; ++j) {
                                long double comb = 1;
                                for (int i = 0; i < j; ++i) comb = comb * (k17 - i) / (i + 1);
                                long double pw = 1;
                                for (int i = 0; i < k17 - j; ++i) pw *= -a17;
                                addT17(pre17 * comb * pw / bk17 / j, mk(Op::PowI, nd.b, 0, 0, j));
                            }
                            {
                                long double pw = 1;
                                for (int i = 0; i < k17; ++i) pw *= -a17;
                                addT17(pre17 * pw / bk17, lnAbs(nd.b));
                            }
                            if (res17 != NIL) return res17;
                        }
                    }
                }
            }
            // ∫ c·sin^{2k+1}(L)·cos(L)/(a+b·cos²L) and the cos analog
            // (integration — overnight 11/12, part 18): k>=1, same linear L.
            // The denominator square is that of the OTHER trig:
            // u = a+b·S', other² = (a+b-u)/b and du/dx = ∓2αb·sin·cos —
            // mirror of part 17 (there the denominator is the same square
            // as the odd power). Rest: (a+b-u)^k/u expanded in u.
            {
                struct Fac18 { Op op; Id L; int e; };
                std::vector<Fac18> facs18;
                long double cf18 = 1;
                bool okF18 = true;
                std::vector<Id> st18{nd.a};
                while (!st18.empty() && okF18) {
                    const Id f = st18.back(); st18.pop_back();
                    const Node fn = t[f];
                    if (fn.op == Op::Neg) { cf18 = -cf18; st18.push_back(fn.a); }
                    else if (fn.op == Op::Mul) { st18.push_back(fn.a); st18.push_back(fn.b); }
                    else if (fn.op == Op::Const && !fn.hasX) { cf18 *= fn.v; }
                    else if (fn.op == Op::Sin || fn.op == Op::Cos) facs18.push_back({fn.op, fn.a, 1});
                    else if (fn.op == Op::PowI && fn.n >= 1 && fn.n <= 13 &&
                             (t[fn.a].op == Op::Sin || t[fn.a].op == Op::Cos))
                        facs18.push_back({t[fn.a].op, t[fn.a].a, fn.n});
                    else okF18 = false;
                }
                Op powOp18 = Op::Sin; Id powL18 = NIL, othL18 = NIL;
                int ePow18 = 0, eOth18 = 0; bool shape18 = false;
                if (okF18 && cf18 != 0 && !facs18.empty()) {
                    int eS = 0, eC = 0; Id LS = NIL, LC = NIL; bool mixL = false;
                    for (const Fac18& fc : facs18) {
                        if (fc.op == Op::Sin) { eS += fc.e; if (LS == NIL) LS = fc.L; else if (LS != fc.L) mixL = true; }
                        else { eC += fc.e; if (LC == NIL) LC = fc.L; else if (LC != fc.L) mixL = true; }
                    }
                    if (!mixL && eS >= 3 && eS % 2 == 1 && eC == 1) { powOp18 = Op::Sin; powL18 = LS; othL18 = LC; ePow18 = eS; eOth18 = eC; shape18 = true; }
                    else if (!mixL && eC >= 3 && eC % 2 == 1 && eS == 1) { powOp18 = Op::Cos; powL18 = LC; othL18 = LS; ePow18 = eC; eOth18 = eS; shape18 = true; }
                }
                if (shape18) {
                    auto sq18 = [&](Id f, Op& op, Id& L, long double& cf) -> bool {
                        const Node fn = t[f];
                        cf = 1; Id base = f;
                        if (fn.op == Op::Mul) {
                            if (t[fn.a].op == Op::Const && !t[fn.a].hasX) { cf = t[fn.a].v; base = fn.b; }
                            else if (t[fn.b].op == Op::Const && !t[fn.b].hasX) { cf = t[fn.b].v; base = fn.a; }
                            else return false;
                        } else if (fn.op == Op::Neg) { cf = -1; base = fn.a; }
                        const Node bn = t[base];
                        if (bn.op != Op::PowI || bn.n != 2) return false;
                        const Node bb = t[bn.a];
                        if (bb.op != Op::Sin && bb.op != Op::Cos) return false;
                        op = bb.op; L = bb.a; return true;
                    };
                    long double a18 = 0, b18 = 0; Op denOp18 = Op::Sin; Id denL18 = NIL; bool okD18 = false;
                    const Node db18 = t[nd.b];
                    if (db18.op == Op::Add || db18.op == Op::Sub) {
                        const bool sub18 = db18.op == Op::Sub;
                        for (int s = 0; s < 2 && !okD18; ++s) {
                            const Id u = s == 0 ? db18.a : db18.b, v = s == 0 ? db18.b : db18.a;
                            long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                            if (t[u].op == Op::Const && sq18(v, oD, LD, cfD) && cfD != 0) {
                                a18 = t[u].v; b18 = cfD; denOp18 = oD; denL18 = LD;
                                if (sub18 && s == 1) a18 = -a18;
                                if (sub18 && s == 0) b18 = -b18;
                                okD18 = true;
                            }
                        }
                    } else {
                        long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                        if (sq18(nd.b, oD, LD, cfD) && cfD != 0) { a18 = 0; b18 = cfD; denOp18 = oD; denL18 = LD; okD18 = true; }
                    }
                    if (okD18 && b18 != 0 && denOp18 != powOp18) {
                        long double al18 = 0; bool sameL18 = false;
                        if (kPrecise) {
                            long double a1, b1, a2, b2, a3, b3;
                            sameL18 = linL(powL18, a1, b1) && linL(othL18, a2, b2) && linL(denL18, a3, b3) &&
                                      a1 != 0 && a1 == a2 && a1 == a3 && b1 == b2 && b1 == b3;
                            al18 = a1;
                        } else {
                            double a1, b1, a2, b2, a3, b3;
                            sameL18 = lin(powL18, a1, b1) && lin(othL18, a2, b2) && lin(denL18, a3, b3) &&
                                      a1 != 0 && a1 == a2 && a1 == a3 && b1 == b2 && b1 == b3;
                            al18 = a1;
                        }
                        if (sameL18 && al18 != 0) {
                            const int k18 = (ePow18 - 1) / 2;
                            const long double A18 = a18 + b18;
                            const long double pre18 = cf18 / (2 * al18) * (powOp18 == Op::Cos ? 1.0L : -1.0L);
                            long double bk18 = 1;
                            for (int i = 0; i < k18 + 1; ++i) bk18 *= b18;
                            Id res18 = NIL;
                            auto addT18 = [&](long double coef, Id term) {
                                if (coef == 0) return;
                                Id tm = mul(cst(coef), term);
                                res18 = (res18 == NIL) ? tm : plus(res18, tm);
                            };
                            for (int j = 1; j <= k18; ++j) {
                                long double comb = 1;
                                for (int i = 0; i < j; ++i) comb = comb * (k18 - i) / (i + 1);
                                long double pw = 1;
                                for (int i = 0; i < k18 - j; ++i) pw *= A18;
                                if (j % 2 == 1) pw = -pw;
                                addT18(pre18 * comb * pw / bk18 / j, mk(Op::PowI, nd.b, 0, 0, j));
                            }
                            {
                                long double pw = 1;
                                for (int i = 0; i < k18; ++i) pw *= A18;
                                addT18(pre18 * pw / bk18, lnAbs(nd.b));
                            }
                            if (res18 != NIL) return res18;
                        }
                    }
                }
            }
            // ∫ c·sin(L)·cos(L)/(a+b·S) dx (integration — overnight
            // 11/12, part 16): S = sin²(L) or cos²(L), same linear L.
            // u = a+b·S: du/dx = +2αb·sin·cos (S=sin²) or −2αb·sin·cos
            // (S=cos²); ∫ = ± cf/(2αb)·ln|a+b·S|.
            {
                auto stripC16 = [&](Id f, long double& cf) -> Id {
                    for (;;) {
                        const Node fn = t[f];
                        if (fn.op == Op::Neg) { cf = -cf; f = fn.a; }
                        else if (fn.op == Op::Mul && t[fn.a].op == Op::Const && !t[fn.a].hasX) { cf *= t[fn.a].v; f = fn.b; }
                        else if (fn.op == Op::Mul && t[fn.b].op == Op::Const && !t[fn.b].hasX) { cf *= t[fn.b].v; f = fn.a; }
                        else return f;
                    }
                };
                auto sq16 = [&](Id f, Op& op, Id& L, long double& cf) -> bool {
                    const Node fn = t[f];
                    cf = 1; Id base = f;
                    if (fn.op == Op::Mul) {
                        if (t[fn.a].op == Op::Const && !t[fn.a].hasX) { cf = t[fn.a].v; base = fn.b; }
                        else if (t[fn.b].op == Op::Const && !t[fn.b].hasX) { cf = t[fn.b].v; base = fn.a; }
                        else return false;
                    } else if (fn.op == Op::Neg) { cf = -1; base = fn.a; }
                    const Node bn = t[base];
                    if (bn.op != Op::PowI || bn.n != 2) return false;
                    const Node bb = t[bn.a];
                    if (bb.op != Op::Sin && bb.op != Op::Cos) return false;
                    op = bb.op; L = bb.a; return true;
                };
                long double cf16 = 1;
                const Id core16 = stripC16(nd.a, cf16);
                Id Ls16 = NIL, Lc16 = NIL; bool okN16 = false;
                if (t[core16].op == Op::Mul) {
                    const Id x1 = stripC16(t[core16].a, cf16), x2 = stripC16(t[core16].b, cf16);
                    if (t[x1].op == Op::Sin && t[x2].op == Op::Cos) { Ls16 = t[x1].a; Lc16 = t[x2].a; okN16 = true; }
                    else if (t[x1].op == Op::Cos && t[x2].op == Op::Sin) { Ls16 = t[x2].a; Lc16 = t[x1].a; okN16 = true; }
                }
                Op denOp16 = Op::Sin; Id denL16 = NIL;
                long double a16 = 0, b16 = 0; bool okD16 = false;
                if (okN16 && cf16 != 0) {
                    const Node db16 = t[nd.b];
                    if (db16.op == Op::Add || db16.op == Op::Sub) {
                        const bool sub16 = db16.op == Op::Sub;
                        for (int s = 0; s < 2 && !okD16; ++s) {
                            const Id u = s == 0 ? db16.a : db16.b, v = s == 0 ? db16.b : db16.a;
                            long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                            if (t[u].op == Op::Const && sq16(v, oD, LD, cfD) && cfD != 0) {
                                a16 = t[u].v; b16 = cfD; denOp16 = oD; denL16 = LD;
                                if (sub16 && s == 1) a16 = -a16;
                                if (sub16 && s == 0) b16 = -b16;
                                okD16 = true;
                            }
                        }
                    } else {
                        long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                        if (sq16(nd.b, oD, LD, cfD) && cfD != 0) { a16 = 0; b16 = cfD; denOp16 = oD; denL16 = LD; okD16 = true; }
                    }
                }
                if (okD16 && b16 != 0) {
                    long double al16 = 0;
                    bool sameL16 = false;
                    if (kPrecise) {
                        long double a1, b1, a2, b2, a3, b3;
                        sameL16 = linL(Ls16, a1, b1) && linL(Lc16, a2, b2) && linL(denL16, a3, b3) &&
                                  a1 != 0 && a1 == a2 && a1 == a3 && b1 == b2 && b1 == b3;
                        al16 = a1;
                    } else {
                        double a1, b1, a2, b2, a3, b3;
                        sameL16 = lin(Ls16, a1, b1) && lin(Lc16, a2, b2) && lin(denL16, a3, b3) &&
                                  a1 != 0 && a1 == a2 && a1 == a3 && b1 == b2 && b1 == b3;
                        al16 = a1;
                    }
                    if (sameL16 && al16 != 0) {
                        const long double coef16 = cf16 / (2 * al16 * b16) * (denOp16 == Op::Sin ? 1.0L : -1.0L);
                        return mul(cst(coef16), lnAbs(nd.b));
                    }
                }
            }
            // ∫ c·trig^{2k}(L)/(a+b·S) (integration — overnight
            // 11/12, part 19): k>=2, S = sin²(L) or cos²(L), same
            // linear L. Polynomial division in S: the numerator becomes a
            // polynomial in S (S^k if the numerator trig is the denominator
            // trig; (1-S)^k if it is the other), divided by
            // (a+b·S): quotient in powers of S (∫S^j dx falls to
            // trigPow) plus remainder r/(a+b·S) (∫dx/(a+b·S) from parts
            // 11/12). k=1 is part 15 just below. No expansion in
            // x — not the prohibited by-parts rule (7/8).
            {
                auto evenTrig19 = [&](Id f, Op& op, Id& L, long double& cf, int& pw) -> bool {
                    const Node fn = t[f];
                    cf = 1; pw = 0;
                    Id base = f;
                    if (fn.op == Op::Mul) {
                        if (t[fn.a].op == Op::Const && !t[fn.a].hasX) { cf = t[fn.a].v; base = fn.b; }
                        else if (t[fn.b].op == Op::Const && !t[fn.b].hasX) { cf = t[fn.b].v; base = fn.a; }
                        else return false;
                    } else if (fn.op == Op::Neg) { cf = -1; base = fn.a; }
                    const Node bn = t[base];
                    if (bn.op != Op::PowI || bn.n < 4 || bn.n % 2 != 0 || bn.n > 12) return false;
                    const Node bb = t[bn.a];
                    if (bb.op != Op::Sin && bb.op != Op::Cos) return false;
                    op = bb.op; L = bb.a; pw = bn.n / 2; return true;
                };
                auto sqTrig19 = [&](Id f, Op& op, Id& L, long double& cf) -> bool {
                    const Node fn = t[f];
                    cf = 1;
                    Id base = f;
                    if (fn.op == Op::Mul) {
                        if (t[fn.a].op == Op::Const && !t[fn.a].hasX) { cf = t[fn.a].v; base = fn.b; }
                        else if (t[fn.b].op == Op::Const && !t[fn.b].hasX) { cf = t[fn.b].v; base = fn.a; }
                        else return false;
                    } else if (fn.op == Op::Neg) { cf = -1; base = fn.a; }
                    const Node bn = t[base];
                    if (bn.op != Op::PowI || bn.n != 2) return false;
                    const Node bb = t[bn.a];
                    if (bb.op != Op::Sin && bb.op != Op::Cos) return false;
                    op = bb.op; L = bb.a; return true;
                };
                Op numOp19 = Op::Sin, denOp19 = Op::Sin; Id numL19 = NIL, denL19 = NIL;
                long double cf19 = 0, b19 = 0, a19 = 0; int k19 = 0; bool okD19 = false;
                if (evenTrig19(nd.a, numOp19, numL19, cf19, k19) && cf19 != 0) {
                    const Node db19 = t[nd.b];
                    if (db19.op == Op::Add || db19.op == Op::Sub) {
                        const bool sub19 = db19.op == Op::Sub;
                        for (int s = 0; s < 2 && !okD19; ++s) {
                            const Id u = s == 0 ? db19.a : db19.b, v = s == 0 ? db19.b : db19.a;
                            long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                            if (t[u].op == Op::Const && sqTrig19(v, oD, LD, cfD) && cfD != 0) {
                                a19 = t[u].v; b19 = cfD; denOp19 = oD; denL19 = LD;
                                if (sub19 && s == 1) a19 = -a19;
                                if (sub19 && s == 0) b19 = -b19;
                                okD19 = true;
                            }
                        }
                    } else {
                        long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                        if (sqTrig19(nd.b, oD, LD, cfD) && cfD != 0) { a19 = 0; b19 = cfD; denOp19 = oD; denL19 = LD; okD19 = true; }
                    }
                }
                if (okD19 && b19 != 0 && k19 >= 2) {
                    bool sameL19 = false;
                    if (kPrecise) {
                        long double a1, b1, a2, b2;
                        sameL19 = linL(numL19, a1, b1) && linL(denL19, a2, b2) && a1 != 0 && a1 == a2 && b1 == b2;
                    } else {
                        double a1, b1, a2, b2;
                        sameL19 = lin(numL19, a1, b1) && lin(denL19, a2, b2) && a1 != 0 && a1 == a2 && b1 == b2;
                    }
                    if (sameL19) {
                        long double p19[7] = {0, 0, 0, 0, 0, 0, 0};
                        if (numOp19 == denOp19) {
                            p19[k19] = 1;
                        } else {
                            long double cbin = 1;
                            for (int j = 0; j <= k19; ++j) {
                                if (j == 0) cbin = 1;
                                else cbin = cbin * (k19 - j + 1) / j;
                                p19[j] = (j % 2 == 0) ? cbin : -cbin;
                            }
                        }
                        long double q19[7] = {0, 0, 0, 0, 0, 0, 0};
                        long double rem19[7];
                        for (int j = 0; j <= k19; ++j) rem19[j] = p19[j];
                        for (int j = k19; j >= 1; --j) {
                            const long double coef = rem19[j] / b19;
                            q19[j - 1] = coef;
                            rem19[j] -= coef * b19;
                            rem19[j - 1] -= coef * a19;
                        }
                        const long double r19 = rem19[0];
                        const Id Iden19 = antider(dv(cst(1.0L), nd.b), depth + 1);
                        if (Iden19 != NIL) {
                            Id acc19 = mul(cst(cf19 * r19), Iden19);
                            bool ok19 = true;
                            const Id trig19 = mk(denOp19, denL19);
                            for (int j = 0; j <= k19 - 1 && ok19; ++j) {
                                if (q19[j] == 0) continue;
                                Id term19;
                                if (j == 0) term19 = mul(cst(q19[j]), X);
                                else {
                                    const Id iS = antider(mk(Op::PowI, trig19, 0, 0, 2 * j), depth + 1);
                                    if (iS == NIL) { ok19 = false; break; }
                                    term19 = mul(cst(q19[j]), iS);
                                }
                                acc19 = add(acc19, mul(cst(cf19), term19));
                            }
                            if (ok19) return acc19;
                        }
                    }
                }
            }
            // ∫ c·trig^{2k}(L)·other(L)/(a+b·S) (integration —
            // overnight 11/12, part 20): k>=1, S = sin²(L) or cos²(L),
            // same linear L. Polynomial division in S of the numerator
            // trig^{2k} (S^k if the power trig is the denominator trig;
            // (1-S)^k if it is the other): quotient in powers of S times
            // the other trig (∫sin^p·cos / cos^p·sin or ∫odd trig, via
            // antider) plus remainder r·other/(a+b·S) (part 11/316).
            // Generalizes parts 16 (k=0) and 17/18 (odd exponent).
            {
                struct Fac20 { Op op; Id L; int e; };
                std::vector<Fac20> facs20;
                long double cf20 = 1;
                bool okF20 = true;
                std::vector<Id> st20{nd.a};
                while (!st20.empty() && okF20) {
                    const Id f = st20.back(); st20.pop_back();
                    const Node fn = t[f];
                    if (fn.op == Op::Neg) { cf20 = -cf20; st20.push_back(fn.a); }
                    else if (fn.op == Op::Mul) { st20.push_back(fn.a); st20.push_back(fn.b); }
                    else if (fn.op == Op::Const && !fn.hasX) { cf20 *= fn.v; }
                    else if (fn.op == Op::Sin || fn.op == Op::Cos) facs20.push_back({fn.op, fn.a, 1});
                    else if (fn.op == Op::PowI && fn.n >= 1 && fn.n <= 12 &&
                             (t[fn.a].op == Op::Sin || t[fn.a].op == Op::Cos))
                        facs20.push_back({t[fn.a].op, t[fn.a].a, fn.n});
                    else okF20 = false;
                }
                Op powOp20 = Op::Sin, othOp20 = Op::Cos;
                Id powL20 = NIL, othL20 = NIL;
                int ePow20 = 0; bool shape20 = false;
                if (okF20 && cf20 != 0 && !facs20.empty()) {
                    int eS = 0, eC = 0; Id LS = NIL, LC = NIL; bool mixL = false;
                    for (const Fac20& fc : facs20) {
                        if (fc.op == Op::Sin) { eS += fc.e; if (LS == NIL) LS = fc.L; else if (LS != fc.L) mixL = true; }
                        else { eC += fc.e; if (LC == NIL) LC = fc.L; else if (LC != fc.L) mixL = true; }
                    }
                    if (!mixL && eS >= 2 && eS % 2 == 0 && eC == 1) { powOp20 = Op::Sin; powL20 = LS; othOp20 = Op::Cos; othL20 = LC; ePow20 = eS; shape20 = true; }
                    else if (!mixL && eC >= 2 && eC % 2 == 0 && eS == 1) { powOp20 = Op::Cos; powL20 = LC; othOp20 = Op::Sin; othL20 = LS; ePow20 = eC; shape20 = true; }
                }
                if (shape20) {
                    auto sq20 = [&](Id f, Op& op, Id& L, long double& cf) -> bool {
                        const Node fn = t[f];
                        cf = 1; Id base = f;
                        if (fn.op == Op::Mul) {
                            if (t[fn.a].op == Op::Const && !t[fn.a].hasX) { cf = t[fn.a].v; base = fn.b; }
                            else if (t[fn.b].op == Op::Const && !t[fn.b].hasX) { cf = t[fn.b].v; base = fn.a; }
                            else return false;
                        } else if (fn.op == Op::Neg) { cf = -1; base = fn.a; }
                        const Node bn = t[base];
                        if (bn.op != Op::PowI || bn.n != 2) return false;
                        const Node bb = t[bn.a];
                        if (bb.op != Op::Sin && bb.op != Op::Cos) return false;
                        op = bb.op; L = bb.a; return true;
                    };
                    long double a20 = 0, b20 = 0; Op denOp20 = Op::Sin; Id denL20 = NIL; bool okD20 = false;
                    const Node db20 = t[nd.b];
                    if (db20.op == Op::Add || db20.op == Op::Sub) {
                        const bool sub20 = db20.op == Op::Sub;
                        for (int s = 0; s < 2 && !okD20; ++s) {
                            const Id u = s == 0 ? db20.a : db20.b, v = s == 0 ? db20.b : db20.a;
                            long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                            if (t[u].op == Op::Const && sq20(v, oD, LD, cfD) && cfD != 0) {
                                a20 = t[u].v; b20 = cfD; denOp20 = oD; denL20 = LD;
                                if (sub20 && s == 1) a20 = -a20;
                                if (sub20 && s == 0) b20 = -b20;
                                okD20 = true;
                            }
                        }
                    } else {
                        long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                        if (sq20(nd.b, oD, LD, cfD) && cfD != 0) { a20 = 0; b20 = cfD; denOp20 = oD; denL20 = LD; okD20 = true; }
                    }
                    if (okD20 && b20 != 0) {
                        bool sameL20 = false;
                        if (kPrecise) {
                            long double a1, b1, a2, b2, a3, b3;
                            sameL20 = linL(powL20, a1, b1) && linL(othL20, a2, b2) && linL(denL20, a3, b3) &&
                                      a1 != 0 && a1 == a2 && a1 == a3 && b1 == b2 && b1 == b3;
                        } else {
                            double a1, b1, a2, b2, a3, b3;
                            sameL20 = lin(powL20, a1, b1) && lin(othL20, a2, b2) && lin(denL20, a3, b3) &&
                                      a1 != 0 && a1 == a2 && a1 == a3 && b1 == b2 && b1 == b3;
                        }
                        if (sameL20) {
                            const int k20 = ePow20 / 2;
                            long double p20[7] = {0, 0, 0, 0, 0, 0, 0};
                            if (powOp20 == denOp20) {
                                p20[k20] = 1;
                            } else {
                                long double cbin = 1;
                                for (int j = 0; j <= k20; ++j) {
                                    if (j == 0) cbin = 1;
                                    else cbin = cbin * (k20 - j + 1) / j;
                                    p20[j] = (j % 2 == 0) ? cbin : -cbin;
                                }
                            }
                            long double q20[7] = {0, 0, 0, 0, 0, 0, 0};
                            long double rem20[7];
                            for (int j = 0; j <= k20; ++j) rem20[j] = p20[j];
                            for (int j = k20; j >= 1; --j) {
                                const long double coef = rem20[j] / b20;
                                q20[j - 1] = coef;
                                rem20[j] -= coef * b20;
                                rem20[j - 1] -= coef * a20;
                            }
                            const long double r20 = rem20[0];
                            const Id oth20 = mk(othOp20, othL20);
                            Id acc20 = NIL; bool ok20 = true;
                            auto addT20 = [&](long double coef, Id term) {
                                if (coef == 0 || term == NIL) { if (coef != 0 && term == NIL) ok20 = false; return; }
                                Id tm = mul(cst(coef), term);
                                acc20 = (acc20 == NIL) ? tm : add(acc20, tm);
                            };
                            if (r20 != 0) {
                                const Id iRem20 = antider(dv(oth20, nd.b), depth + 1);
                                addT20(cf20 * r20, iRem20);
                            }
                            const Id denTrig20 = mk(denOp20, denL20);
                            for (int j = 0; j <= k20 - 1 && ok20; ++j) {
                                if (q20[j] == 0) continue;
                                Id term20;
                                if (j == 0) term20 = oth20;
                                else term20 = mul(mk(Op::PowI, denTrig20, 0, 0, 2 * j), oth20);
                                const Id iT20 = antider(term20, depth + 1);
                                addT20(cf20 * q20[j], iT20);
                            }
                            if (ok20 && acc20 != NIL) return acc20;
                        }
                    }
                }
            }
            // ∫ c·sin^m(L)·cos^n(L)/(a+b·S) (integration —
            // overnight 11/12, part 21): m,n>=2 (any parity),
            // plus lone odd trig (odd exponent >=3) over
            // a+b·S, S = sin²(L) or cos²(L), same linear L. Factor
            // f = sin^(m mod 2)·cos^(n mod 2) times the polynomial in S
            // of the even part (S^k or (1-S)^k per factor): division by
            // (a+b·S) — quotient f·S^j via antider (trigPowMix /
            // substitution of parts 17/18/20) plus remainder
            // r·f/(a+b·S) via recursive antider (parts 11/15/16).
            // Generalizes parts 15/19/20 to mixed exponents;
            // no expansion in x — not the prohibited by-parts rule.
            {
                struct Fac21 { Op op; Id L; int e; };
                std::vector<Fac21> facs21;
                long double cf21 = 1;
                bool okF21 = true;
                std::vector<Id> st21{nd.a};
                while (!st21.empty() && okF21) {
                    const Id f = st21.back(); st21.pop_back();
                    const Node fn = t[f];
                    if (fn.op == Op::Neg) { cf21 = -cf21; st21.push_back(fn.a); }
                    else if (fn.op == Op::Mul) { st21.push_back(fn.a); st21.push_back(fn.b); }
                    else if (fn.op == Op::Const && !fn.hasX) { cf21 *= fn.v; }
                    else if (fn.op == Op::Sin || fn.op == Op::Cos) facs21.push_back({fn.op, fn.a, 1});
                    else if (fn.op == Op::PowI && fn.n >= 1 && fn.n <= 12 &&
                             (t[fn.a].op == Op::Sin || t[fn.a].op == Op::Cos))
                        facs21.push_back({t[fn.a].op, t[fn.a].a, fn.n});
                    else okF21 = false;
                }
                int eS21 = 0, eC21 = 0; Id LS21 = NIL, LC21 = NIL; bool shape21 = false;
                if (okF21 && cf21 != 0 && !facs21.empty()) {
                    bool mixL = false;
                    for (const Fac21& fc : facs21) {
                        if (fc.op == Op::Sin) { eS21 += fc.e; if (LS21 == NIL) LS21 = fc.L; else if (LS21 != fc.L) mixL = true; }
                        else { eC21 += fc.e; if (LC21 == NIL) LC21 = fc.L; else if (LC21 != fc.L) mixL = true; }
                    }
                    if (!mixL && ((eS21 >= 2 && eC21 >= 2) ||
                                  (eC21 == 0 && eS21 >= 3 && eS21 % 2 == 1) ||
                                  (eS21 == 0 && eC21 >= 3 && eC21 % 2 == 1))) shape21 = true;
                }
                if (shape21) {
                    auto sq21 = [&](Id f, Op& op, Id& L, long double& cf) -> bool {
                        const Node fn = t[f];
                        cf = 1; Id base = f;
                        if (fn.op == Op::Mul) {
                            if (t[fn.a].op == Op::Const && !t[fn.a].hasX) { cf = t[fn.a].v; base = fn.b; }
                            else if (t[fn.b].op == Op::Const && !t[fn.b].hasX) { cf = t[fn.b].v; base = fn.a; }
                            else return false;
                        } else if (fn.op == Op::Neg) { cf = -1; base = fn.a; }
                        const Node bn = t[base];
                        if (bn.op != Op::PowI || bn.n != 2) return false;
                        const Node bb = t[bn.a];
                        if (bb.op != Op::Sin && bb.op != Op::Cos) return false;
                        op = bb.op; L = bb.a; return true;
                    };
                    long double a21 = 0, b21 = 0; Op denOp21 = Op::Sin; Id denL21 = NIL; bool okD21 = false;
                    const Node db21 = t[nd.b];
                    if (db21.op == Op::Add || db21.op == Op::Sub) {
                        const bool sub21 = db21.op == Op::Sub;
                        for (int s2 = 0; s2 < 2 && !okD21; ++s2) {
                            const Id u = s2 == 0 ? db21.a : db21.b, v = s2 == 0 ? db21.b : db21.a;
                            long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                            if (t[u].op == Op::Const && sq21(v, oD, LD, cfD) && cfD != 0) {
                                a21 = t[u].v; b21 = cfD; denOp21 = oD; denL21 = LD;
                                if (sub21 && s2 == 1) a21 = -a21;
                                if (sub21 && s2 == 0) b21 = -b21;
                                okD21 = true;
                            }
                        }
                    } else {
                        long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                        if (sq21(nd.b, oD, LD, cfD) && cfD != 0) { a21 = 0; b21 = cfD; denOp21 = oD; denL21 = LD; okD21 = true; }
                    }
                    if (okD21 && b21 != 0) {
                        bool sameL21 = false;
                        {
                            const Id numL21 = (eS21 > 0) ? LS21 : LC21;
                            const Id othL21 = (eS21 > 0 && eC21 > 0) ? LC21 : numL21;
                            if (kPrecise) {
                                long double a1, b1, a2, b2, a3, b3;
                                sameL21 = linL(numL21, a1, b1) && linL(othL21, a2, b2) && linL(denL21, a3, b3) &&
                                          a1 != 0 && a1 == a2 && a1 == a3 && b1 == b2 && b1 == b3;
                            } else {
                                double a1, b1, a2, b2, a3, b3;
                                sameL21 = lin(numL21, a1, b1) && lin(othL21, a2, b2) && lin(denL21, a3, b3) &&
                                          a1 != 0 && a1 == a2 && a1 == a3 && b1 == b2 && b1 == b3;
                            }
                        }
                        if (sameL21) {
                            const int ks21 = eS21 / 2, kc21 = eC21 / 2;
                            const int deg21 = ks21 + kc21;
                            // P(S) = A(S)·B(S): factor sin^2k becomes S^k if
                            // S=sin², else (1-S)^k; likewise cos^2k.
                            long double A21[13] = {0}, B21[13] = {0}, P21[13] = {0};
                            auto fill21 = [&](long double* poly, int k, bool plain) {
                                if (plain) { poly[k] = 1; return; }
                                long double cbin = 1;
                                for (int j = 0; j <= k; ++j) {
                                    if (j == 0) cbin = 1;
                                    else cbin = cbin * (k - j + 1) / j;
                                    poly[j] = (j % 2 == 0) ? cbin : -cbin;
                                }
                            };
                            fill21(A21, ks21, denOp21 == Op::Sin);
                            fill21(B21, kc21, denOp21 == Op::Cos);
                            for (int i = 0; i <= ks21; ++i)
                                for (int j = 0; j <= kc21; ++j) P21[i + j] += A21[i] * B21[j];
                            long double q21[13] = {0}, rem21[13];
                            for (int j = 0; j <= deg21; ++j) rem21[j] = P21[j];
                            for (int j = deg21; j >= 1; --j) {
                                const long double coef = rem21[j] / b21;
                                q21[j - 1] = coef;
                                rem21[j] -= coef * b21;
                                rem21[j - 1] -= coef * a21;
                            }
                            const long double r21 = rem21[0];
                            // f = sin^(m%2)·cos^(n%2) (1 if both even)
                            Id fFac21 = NIL;
                            if (eS21 % 2 == 1) fFac21 = mk(Op::Sin, LS21);
                            if (eC21 % 2 == 1) {
                                const Id c21 = mk(Op::Cos, LC21);
                                fFac21 = (fFac21 == NIL) ? c21 : mul(fFac21, c21);
                            }
                            const Id denTrig21 = mk(denOp21, denL21);
                            Id acc21 = NIL; bool ok21 = true;
                            auto addT21 = [&](long double coef, Id term) {
                                if (coef == 0) return;
                                if (term == NIL) { ok21 = false; return; }
                                Id tm = mul(cst(coef), term);
                                acc21 = (acc21 == NIL) ? tm : add(acc21, tm);
                            };
                            if (r21 != 0) {
                                const Id remInteg21 = (fFac21 == NIL) ? dv(cst(1.0L), nd.b) : dv(fFac21, nd.b);
                                addT21(cf21 * r21, antider(remInteg21, depth + 1));
                            }
                            for (int j = 0; j <= deg21 - 1 && ok21; ++j) {
                                if (q21[j] == 0) continue;
                                // term f·S^j in the parser canonical form
                                // (exponents combined per trig), else
                                // trigPowMix does not collect the nested Mul.
                                const int eSin21 = (denOp21 == Op::Sin ? 2 * j : 0) + (eS21 % 2);
                                const int eCos21 = (denOp21 == Op::Cos ? 2 * j : 0) + (eC21 % 2);
                                Id term21 = NIL;
                                if (eSin21 > 0) term21 = (eSin21 == 1) ? mk(Op::Sin, denL21) : mk(Op::PowI, mk(Op::Sin, denL21), 0, 0, eSin21);
                                if (eCos21 > 0) {
                                    const Id cFac21 = (eCos21 == 1) ? mk(Op::Cos, denL21) : mk(Op::PowI, mk(Op::Cos, denL21), 0, 0, eCos21);
                                    term21 = (term21 == NIL) ? cFac21 : mul(term21, cFac21);
                                }
                                if (term21 == NIL) term21 = cst(1.0L);
                                addT21(cf21 * q21[j], antider(term21, depth + 1));
                            }
                            if (ok21 && acc21 != NIL) return acc21;
                        }
                    }
                }
            }
            // ∫ c·tan²(L)/(a+b·S) (integration — overnight 11/12,
            // part 22): S = sin²(L) or cos²(L), same linear L.
            // Partial fractions in S: if S=sin², tan²=S/(1-S) and
            // S/((1-S)(a+b·S)) = [1/(a+b)]/(1-S) - [a/(a+b)]/(a+b·S);
            // if S=cos², tan²=(1-S)/S and (1-S)/(S(a+b·S)) =
            // [1/a]/S - [(a+b)/a]/(a+b·S). The term in 1/S or 1/(1-S)
            // is sec²(L): integral tan(L)/α. The rest is ∫dx/(a+b·S)
            // from parts 11/12, via recursive antider. No expansion
            // in x — not the prohibited by-parts rule (7/8).
            {
                auto sq22 = [&](Id f, Op& op, Id& L, long double& cf) -> bool {
                    const Node fn = t[f];
                    cf = 1; Id base = f;
                    if (fn.op == Op::Mul) {
                        if (t[fn.a].op == Op::Const && !t[fn.a].hasX) { cf = t[fn.a].v; base = fn.b; }
                        else if (t[fn.b].op == Op::Const && !t[fn.b].hasX) { cf = t[fn.b].v; base = fn.a; }
                        else return false;
                    } else if (fn.op == Op::Neg) { cf = -1; base = fn.a; }
                    const Node bn = t[base];
                    if (bn.op != Op::PowI || bn.n != 2) return false;
                    const Node bb = t[bn.a];
                    if (bb.op != Op::Sin && bb.op != Op::Cos) return false;
                    op = bb.op; L = bb.a; return true;
                };
                long double cf22 = 1; Id Lnum22 = NIL; bool okN22 = false;
                {
                    long double cfT = 1; Id baseT = nd.a;
                    bool okT = true;
                    const Node fnT = t[baseT];
                    if (fnT.op == Op::Neg) { cfT = -1; baseT = fnT.a; }
                    else if (fnT.op == Op::Mul) {
                        if (t[fnT.a].op == Op::Const && !t[fnT.a].hasX) { cfT = t[fnT.a].v; baseT = fnT.b; }
                        else if (t[fnT.b].op == Op::Const && !t[fnT.b].hasX) { cfT = t[fnT.b].v; baseT = fnT.a; }
                        else okT = false;
                    }
                    const Node bnT = t[baseT];
                    if (okT && bnT.op == Op::PowI && bnT.n == 2 && t[bnT.a].op == Op::Tan) {
                        cf22 = cfT; Lnum22 = t[bnT.a].a; okN22 = (cf22 != 0);
                    }
                }
                if (okN22) {
                    long double a22 = 0, b22 = 0; Op denOp22 = Op::Sin; Id denL22 = NIL; bool okD22 = false;
                    const Node db22 = t[nd.b];
                    if (db22.op == Op::Add || db22.op == Op::Sub) {
                        const bool sub22 = db22.op == Op::Sub;
                        for (int s2 = 0; s2 < 2 && !okD22; ++s2) {
                            const Id u = s2 == 0 ? db22.a : db22.b, v = s2 == 0 ? db22.b : db22.a;
                            long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                            if (t[u].op == Op::Const && sq22(v, oD, LD, cfD) && cfD != 0) {
                                a22 = t[u].v; b22 = cfD; denOp22 = oD; denL22 = LD;
                                if (sub22 && s2 == 1) a22 = -a22;
                                if (sub22 && s2 == 0) b22 = -b22;
                                okD22 = true;
                            }
                        }
                    } else {
                        long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                        if (sq22(nd.b, oD, LD, cfD) && cfD != 0) { a22 = 0; b22 = cfD; denOp22 = oD; denL22 = LD; okD22 = true; }
                    }
                    if (okD22 && b22 != 0) {
                        long double alpha22 = 0; bool sameL22 = false;
                        if (kPrecise) {
                            long double a1, b1, a3, b3;
                            sameL22 = linL(Lnum22, a1, b1) && linL(denL22, a3, b3) &&
                                      a1 != 0 && a1 == a3 && b1 == b3;
                            if (sameL22) alpha22 = a1;
                        } else {
                            double a1, b1, a3, b3;
                            sameL22 = lin(Lnum22, a1, b1) && lin(denL22, a3, b3) &&
                                      a1 != 0 && a1 == a3 && b1 == b3;
                            if (sameL22) alpha22 = a1;
                        }
                        long double A22 = 0, B22 = 0; bool okC22 = false;
                        if (sameL22 && alpha22 != 0) {
                            if (denOp22 == Op::Sin && (a22 + b22) != 0) {
                                A22 = cf22 / (a22 + b22); B22 = -cf22 * a22 / (a22 + b22); okC22 = true;
                            } else if (denOp22 == Op::Cos && a22 != 0) {
                                A22 = cf22 / a22; B22 = -cf22 * (a22 + b22) / a22; okC22 = true;
                            }
                        }
                        if (okC22) {
                            const Id Iden22 = antider(dv(cst(1.0L), nd.b), depth + 1);
                            if (Iden22 != NIL) {
                                Id res22 = mul(cst(A22 / alpha22), mk(Op::Tan, Lnum22));
                                if (B22 != 0) res22 = add(res22, mul(cst(B22), Iden22));
                                return res22;
                            }
                        }
                    }
                }
            }
            // ∫ c·tan^{2k}(L)/(a+b·S), k>=2 (integration — overnight
            // 11/12, part 23): S = sin²(L) or cos²(L), same L.
            // Partial fractions in S: if S=sin², tan^{2k}=S^k/(1-S)^k
            // and the poles at S=1 become sec^{2j}(L); if S=cos²,
            // tan^{2k}=(1-S)^k/S^k and the poles at S=0 become
            // csc^{2j}(L). The rest is ∫dx/(a+b·S) from parts 11/12.
            // No expansion in x — not the prohibited by-parts rule.
            {
                auto sq23 = [&](Id f, Op& op, Id& L, long double& cf) -> bool {
                    const Node fn = t[f];
                    cf = 1; Id base = f;
                    if (fn.op == Op::Mul) {
                        if (t[fn.a].op == Op::Const && !t[fn.a].hasX) { cf = t[fn.a].v; base = fn.b; }
                        else if (t[fn.b].op == Op::Const && !t[fn.b].hasX) { cf = t[fn.b].v; base = fn.a; }
                        else return false;
                    } else if (fn.op == Op::Neg) { cf = -1; base = fn.a; }
                    const Node bn = t[base];
                    if (bn.op != Op::PowI || bn.n != 2) return false;
                    const Node bb = t[bn.a];
                    if (bb.op != Op::Sin && bb.op != Op::Cos) return false;
                    op = bb.op; L = bb.a; return true;
                };
                long double cf23 = 1; Id Lnum23 = NIL; int k23 = 0; bool okN23 = false;
                {
                    long double cfT = 1; Id baseT = nd.a;
                    bool okT = true;
                    const Node fnT = t[baseT];
                    if (fnT.op == Op::Neg) { cfT = -1; baseT = fnT.a; }
                    else if (fnT.op == Op::Mul) {
                        if (t[fnT.a].op == Op::Const && !t[fnT.a].hasX) { cfT = t[fnT.a].v; baseT = fnT.b; }
                        else if (t[fnT.b].op == Op::Const && !t[fnT.b].hasX) { cfT = t[fnT.b].v; baseT = fnT.a; }
                        else okT = false;
                    }
                    const Node bnT = t[baseT];
                    if (okT && bnT.op == Op::PowI && bnT.n >= 4 && bnT.n <= 12 && (bnT.n % 2) == 0 && t[bnT.a].op == Op::Tan) {
                        cf23 = cfT; Lnum23 = t[bnT.a].a; k23 = bnT.n / 2; okN23 = (cf23 != 0);
                    }
                }
                if (okN23) {
                    long double a23 = 0, b23 = 0; Op denOp23 = Op::Sin; Id denL23 = NIL; bool okD23 = false;
                    const Node db23 = t[nd.b];
                    if (db23.op == Op::Add || db23.op == Op::Sub) {
                        const bool sub23 = db23.op == Op::Sub;
                        for (int s2 = 0; s2 < 2 && !okD23; ++s2) {
                            const Id u = s2 == 0 ? db23.a : db23.b, v = s2 == 0 ? db23.b : db23.a;
                            long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                            if (t[u].op == Op::Const && sq23(v, oD, LD, cfD) && cfD != 0) {
                                a23 = t[u].v; b23 = cfD; denOp23 = oD; denL23 = LD;
                                if (sub23 && s2 == 1) a23 = -a23;
                                if (sub23 && s2 == 0) b23 = -b23;
                                okD23 = true;
                            }
                        }
                    } else {
                        long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                        if (sq23(nd.b, oD, LD, cfD) && cfD != 0) { a23 = 0; b23 = cfD; denOp23 = oD; denL23 = LD; okD23 = true; }
                    }
                    if (okD23 && b23 != 0) {
                        long double alpha23 = 0; bool sameL23 = false;
                        if (kPrecise) {
                            long double a1, b1, a3, b3;
                            sameL23 = linL(Lnum23, a1, b1) && linL(denL23, a3, b3) &&
                                      a1 != 0 && a1 == a3 && b1 == b3;
                            if (sameL23) alpha23 = a1;
                        } else {
                            double a1, b1, a3, b3;
                            sameL23 = lin(Lnum23, a1, b1) && lin(denL23, a3, b3) &&
                                      a1 != 0 && a1 == a3 && b1 == b3;
                            if (sameL23) alpha23 = a1;
                        }
                        long double Aarr23[7] = {0,0,0,0,0,0,0}; long double B23 = 0; bool okC23 = false;
                        auto Cnk23 = [](int nn, int kk) -> long double {
                            long double r = 1;
                            for (int i = 1; i <= kk; ++i) r = r * (nn - kk + i) / i;
                            return r;
                        };
                        if (sameL23 && alpha23 != 0) {
                            const long double sgnk = (k23 % 2 == 0) ? 1.0L : -1.0L;
                            if (denOp23 == Op::Sin && (a23 + b23) != 0) {
                                const long double ab = a23 + b23;
                                Aarr23[k23] = 1.0L / ab;
                                for (int m = 1; m <= k23 - 1; ++m) {
                                    const long double cm = Cnk23(k23, m) * ((m % 2 == 0) ? 1.0L : -1.0L);
                                    Aarr23[k23 - m] = (cm + b23 * Aarr23[k23 - m + 1]) / ab;
                                }
                                B23 = sgnk + b23 * Aarr23[1];
                                okC23 = true;
                            } else if (denOp23 == Op::Cos && a23 != 0) {
                                Aarr23[k23] = 1.0L / a23;
                                for (int m = 1; m <= k23 - 1; ++m) {
                                    const long double cm = Cnk23(k23, m) * ((m % 2 == 0) ? 1.0L : -1.0L);
                                    Aarr23[k23 - m] = (cm - b23 * Aarr23[k23 - m + 1]) / a23;
                                }
                                B23 = sgnk - b23 * Aarr23[1];
                                okC23 = true;
                            }
                        }
                        if (okC23) {
                            const Id Iden23 = antider(dv(cst(1.0L), nd.b), depth + 1);
                            if (Iden23 != NIL) {
                                Id res23 = NIL; bool okAll23 = true;
                                const Op poleOp23 = Op::Cos;  // 1/S^j (S=cos²) and 1/(1-S)^j (S=sin²) are both sec^{2j}
                                for (int j = 1; j <= k23 && okAll23; ++j) {
                                    if (Aarr23[j] == 0) continue;
                                    const Id tj = antider(dv(cst(cf23 * Aarr23[j]), ipw(mk(poleOp23, Lnum23), 2 * j)), depth + 1);
                                    if (tj == NIL) { okAll23 = false; break; }
                                    res23 = (res23 == NIL) ? tj : add(res23, tj);
                                }
                                if (okAll23) {
                                    if (B23 != 0) {
                                        const Id tb = mul(cst(cf23 * B23), Iden23);
                                        res23 = (res23 == NIL) ? tb : add(res23, tb);
                                    }
                                    if (res23 != NIL) return res23;
                                }
                            }
                        }
                    }
                }
            }
            // ∫ c·tan^{2k+1}(L)/(a+b·S), k>=0 (integration — overnight
            // 11/12, part 24): S = sin²(L) or cos²(L), same linear L.
            // tan^{2k+1} = tan(L)·(sin²/cos²)^k; in variable T=sin²(L)
            // (T=S if S=sin²; T=1-S if S=cos²) the rational factor is
            // T^k/((1-T)^k·(aT+bT·T)) — partial fractions as in part
            // 23 give poles tan·sec^{2j}(L), whose antiderivative is
            // sec^{2j}(L)/(2j·α), plus remainder B·tan(L)/(a+b·S), which
            // via u=cos(L) becomes -B/(α·d)·ln|cos L| + B/(2α·d)·ln|a+b·S|
            // with d=aT+bT. No expansion in x — not the prohibited
            // by-parts rule (7/8).
            {
                auto sq24 = [&](Id f, Op& op, Id& L, long double& cf) -> bool {
                    const Node fn = t[f];
                    cf = 1; Id base = f;
                    if (fn.op == Op::Mul) {
                        if (t[fn.a].op == Op::Const && !t[fn.a].hasX) { cf = t[fn.a].v; base = fn.b; }
                        else if (t[fn.b].op == Op::Const && !t[fn.b].hasX) { cf = t[fn.b].v; base = fn.a; }
                        else return false;
                    } else if (fn.op == Op::Neg) { cf = -1; base = fn.a; }
                    const Node bn = t[base];
                    if (bn.op != Op::PowI || bn.n != 2) return false;
                    const Node bb = t[bn.a];
                    if (bb.op != Op::Sin && bb.op != Op::Cos) return false;
                    op = bb.op; L = bb.a; return true;
                };
                long double cf24 = 1; Id Lnum24 = NIL; int k24 = 0; bool okN24 = false;
                {
                    long double cfT = 1; Id baseT = nd.a;
                    bool okT = true;
                    const Node fnT = t[baseT];
                    if (fnT.op == Op::Neg) { cfT = -1; baseT = fnT.a; }
                    else if (fnT.op == Op::Mul) {
                        if (t[fnT.a].op == Op::Const && !t[fnT.a].hasX) { cfT = t[fnT.a].v; baseT = fnT.b; }
                        else if (t[fnT.b].op == Op::Const && !t[fnT.b].hasX) { cfT = t[fnT.b].v; baseT = fnT.a; }
                        else okT = false;
                    }
                    const Node bnT = t[baseT];
                    if (okT && bnT.op == Op::Tan) {
                        cf24 = cfT; Lnum24 = bnT.a; k24 = 0; okN24 = (cf24 != 0);
                    } else if (okT && bnT.op == Op::PowI && bnT.n >= 3 && bnT.n <= 13 && (bnT.n % 2) == 1 && t[bnT.a].op == Op::Tan) {
                        cf24 = cfT; Lnum24 = t[bnT.a].a; k24 = (bnT.n - 1) / 2; okN24 = (cf24 != 0);
                    }
                }
                if (okN24) {
                    long double a24 = 0, b24 = 0; Op denOp24 = Op::Sin; Id denL24 = NIL; bool okD24 = false;
                    const Node db24 = t[nd.b];
                    if (db24.op == Op::Add || db24.op == Op::Sub) {
                        const bool sub24 = db24.op == Op::Sub;
                        for (int s2 = 0; s2 < 2 && !okD24; ++s2) {
                            const Id u = s2 == 0 ? db24.a : db24.b, v = s2 == 0 ? db24.b : db24.a;
                            long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                            if (t[u].op == Op::Const && sq24(v, oD, LD, cfD) && cfD != 0) {
                                a24 = t[u].v; b24 = cfD; denOp24 = oD; denL24 = LD;
                                if (sub24 && s2 == 1) a24 = -a24;
                                if (sub24 && s2 == 0) b24 = -b24;
                                okD24 = true;
                            }
                        }
                    } else {
                        long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                        if (sq24(nd.b, oD, LD, cfD) && cfD != 0) { a24 = 0; b24 = cfD; denOp24 = oD; denL24 = LD; okD24 = true; }
                    }
                    if (okD24 && b24 != 0) {
                        long double alpha24 = 0; bool sameL24 = false;
                        if (kPrecise) {
                            long double a1, b1, a3, b3;
                            sameL24 = linL(Lnum24, a1, b1) && linL(denL24, a3, b3) &&
                                      a1 != 0 && a1 == a3 && b1 == b3;
                            if (sameL24) alpha24 = a1;
                        } else {
                            double a1, b1, a3, b3;
                            sameL24 = lin(Lnum24, a1, b1) && lin(denL24, a3, b3) &&
                                      a1 != 0 && a1 == a3 && b1 == b3;
                            if (sameL24) alpha24 = a1;
                        }
                        long double Aarr24[7] = {0,0,0,0,0,0,0}; long double B24 = 0, d24 = 0; bool okC24 = false;
                        auto Cnk24 = [](int nn, int kk) -> long double {
                            long double r = 1;
                            for (int i = 1; i <= kk; ++i) r = r * (nn - kk + i) / i;
                            return r;
                        };
                        if (sameL24 && alpha24 != 0) {
                            long double aT24 = a24, bT24 = b24;
                            if (denOp24 == Op::Cos) { aT24 = a24 + b24; bT24 = -b24; }
                            d24 = aT24 + bT24;
                            if (d24 != 0) {
                                if (k24 == 0) { B24 = 1; okC24 = true; }
                                else {
                                    Aarr24[k24] = 1.0L / d24;
                                    for (int m = 1; m <= k24 - 1; ++m) {
                                        const long double cm = Cnk24(k24, m) * ((m % 2 == 0) ? 1.0L : -1.0L);
                                        Aarr24[k24 - m] = (cm + bT24 * Aarr24[k24 - m + 1]) / d24;
                                    }
                                    const long double sgnk = (k24 % 2 == 0) ? 1.0L : -1.0L;
                                    B24 = sgnk + bT24 * Aarr24[1];
                                    okC24 = true;
                                }
                            }
                        }
                        if (okC24) {
                            Id res24 = NIL;
                            for (int j = 1; j <= k24; ++j) {
                                if (Aarr24[j] == 0) continue;
                                const Id secj = dv(cst(1.0L), ipw(mk(Op::Cos, Lnum24), 2 * j));
                                const Id tj = mul(cst(cf24 * Aarr24[j] / (2.0L * j * alpha24)), secj);
                                res24 = (res24 == NIL) ? tj : add(res24, tj);
                            }
                            if (B24 != 0) {
                                const long double cB = cf24 * B24 / alpha24;
                                const Id tr1 = mul(cst(-cB / d24), lnAbs(mk(Op::Cos, Lnum24)));
                                const Id tr2 = mul(cst(cB / (2.0L * d24)), lnAbs(nd.b));
                                res24 = (res24 == NIL) ? tr1 : add(res24, tr1);
                                res24 = add(res24, tr2);
                            }
                            if (res24 != NIL) return res24;
                        }
                    }
                }
            }
            // ∫ c·tan^{2k}(L)·sin(L)/(a+b·S), k>=1 (integration —
            // overnight 11/12, part 25): S = sin²(L) or cos²(L), same
            // linear L. u=cos(L): sin(L)dx=-du/α and the rest is rational
            // in T=u²: (1-T)^k/(T^k(p+qT)) (p=a+b,q=-b if S=sin²;
            // p=a,q=b if S=cos²) — partial fractions give sec^{2j-1}(L)
            // plus B·∫du/(p+q·u²) (atan if pq>0, atanh if pq<0).
            // No expansion in x — not the prohibited by-parts rule (7/8).
            {
                auto sq25 = [&](Id f, Op& op, Id& L, long double& cf) -> bool {
                    const Node fn = t[f];
                    cf = 1; Id base = f;
                    if (fn.op == Op::Mul) {
                        if (t[fn.a].op == Op::Const && !t[fn.a].hasX) { cf = t[fn.a].v; base = fn.b; }
                        else if (t[fn.b].op == Op::Const && !t[fn.b].hasX) { cf = t[fn.b].v; base = fn.a; }
                        else return false;
                    } else if (fn.op == Op::Neg) { cf = -1; base = fn.a; }
                    const Node bn = t[base];
                    if (bn.op != Op::PowI || bn.n != 2) return false;
                    const Node bb = t[bn.a];
                    if (bb.op != Op::Sin && bb.op != Op::Cos) return false;
                    op = bb.op; L = bb.a; return true;
                };
                long double cf25 = 1; Id Lnum25 = NIL; int k25 = 0; bool okN25 = false;
                {
                    long double cfT = 1; Id baseT = nd.a;
                    bool okT = true;
                    const Node fnT = t[baseT];
                    if (fnT.op == Op::Neg) { cfT = -1; baseT = fnT.a; }
                    // flatten nested Mul: collect the constant and the factors
                    Id fac25[3]; int nfac25 = 0;
                    {
                        Id stack25[6]; int ns25 = 0;
                        stack25[ns25++] = baseT;
                        while (ns25 > 0 && okT) {
                            Id cur25 = stack25[--ns25];
                            const Node cn25 = t[cur25];
                            if (cn25.op == Op::Mul) {
                                if (ns25 + 2 > 6) { okT = false; break; }
                                stack25[ns25++] = cn25.a; stack25[ns25++] = cn25.b;
                            } else if (cn25.op == Op::Const && !cn25.hasX) { cfT *= cn25.v; }
                            else if (cn25.op == Op::Neg) {
                                cfT = -cfT;
                                if (ns25 >= 6) { okT = false; break; }
                                stack25[ns25++] = cn25.a;
                            } else {
                                if (nfac25 >= 3) { okT = false; break; }
                                fac25[nfac25++] = cur25;
                            }
                        }
                    }
                    if (okT && nfac25 == 2) {
                        auto isTanPow25 = [&](Id ff) -> bool {
                            const Node nn = t[ff];
                            return (nn.op == Op::PowI && nn.n >= 2 && nn.n <= 12 && (nn.n % 2) == 0 && t[nn.a].op == Op::Tan) ||
                                   (nn.op == Op::Tan);
                        };
                        auto isSin125 = [&](Id ff) -> bool { return t[ff].op == Op::Sin; };
                        Id tanF = NIL, sinF = NIL;
                        if (isTanPow25(fac25[0]) && isSin125(fac25[1])) { tanF = fac25[0]; sinF = fac25[1]; }
                        else if (isTanPow25(fac25[1]) && isSin125(fac25[0])) { tanF = fac25[1]; sinF = fac25[0]; }
                        if (tanF != NIL) {
                            const Node tn = t[tanF];
                            if (tn.op == Op::PowI) { k25 = tn.n / 2; Lnum25 = t[tn.a].a; }
                            else { k25 = 0; Lnum25 = tn.a; }
                            bool sameSinL25 = false;
                            if (kPrecise) {
                                long double a1, b1, a2, b2;
                                sameSinL25 = linL(Lnum25, a1, b1) && linL(t[sinF].a, a2, b2) && a1 == a2 && b1 == b2;
                            } else {
                                double a1, b1, a2, b2;
                                sameSinL25 = lin(Lnum25, a1, b1) && lin(t[sinF].a, a2, b2) && a1 == a2 && b1 == b2;
                            }
                            if (sameSinL25 && k25 >= 1) {
                                cf25 = cfT; okN25 = (cf25 != 0);
                            }
                        }
                    }
                }
                if (okN25) {
                    long double a25 = 0, b25 = 0; Op denOp25 = Op::Sin; Id denL25 = NIL; bool okD25 = false;
                    const Node db25 = t[nd.b];
                    if (db25.op == Op::Add || db25.op == Op::Sub) {
                        const bool sub25 = db25.op == Op::Sub;
                        for (int s2 = 0; s2 < 2 && !okD25; ++s2) {
                            const Id u = s2 == 0 ? db25.a : db25.b, v = s2 == 0 ? db25.b : db25.a;
                            long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                            if (t[u].op == Op::Const && sq25(v, oD, LD, cfD) && cfD != 0) {
                                a25 = t[u].v; b25 = cfD; denOp25 = oD; denL25 = LD;
                                if (sub25 && s2 == 1) a25 = -a25;
                                if (sub25 && s2 == 0) b25 = -b25;
                                okD25 = true;
                            }
                        }
                    } else {
                        long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                        if (sq25(nd.b, oD, LD, cfD) && cfD != 0) { a25 = 0; b25 = cfD; denOp25 = oD; denL25 = LD; okD25 = true; }
                    }
                    if (okD25 && b25 != 0) {
                        long double alpha25 = 0; bool sameL25 = false;
                        if (kPrecise) {
                            long double a1, b1, a3, b3;
                            sameL25 = linL(Lnum25, a1, b1) && linL(denL25, a3, b3) &&
                                      a1 != 0 && a1 == a3 && b1 == b3;
                            if (sameL25) alpha25 = a1;
                        } else {
                            double a1, b1, a3, b3;
                            sameL25 = lin(Lnum25, a1, b1) && lin(denL25, a3, b3) &&
                                      a1 != 0 && a1 == a3 && b1 == b3;
                            if (sameL25) alpha25 = a1;
                        }
                        const long double p25 = (denOp25 == Op::Sin) ? (a25 + b25) : a25;
                        const long double q25 = (denOp25 == Op::Sin) ? -b25 : b25;
                        long double Aarr25[7] = {0,0,0,0,0,0,0}; long double B25 = 0; bool okC25 = false;
                        auto Cnk25 = [](int nn, int kk) -> long double {
                            long double r = 1;
                            for (int i = 1; i <= kk; ++i) r = r * (nn - kk + i) / i;
                            return r;
                        };
                        if (sameL25 && alpha25 != 0 && p25 != 0 && k25 <= 6) {
                            Aarr25[k25] = 1.0L / p25;
                            for (int j = k25 - 1; j >= 1; --j) {
                                const int m = k25 - j;
                                const long double cm = Cnk25(k25, m) * ((m % 2 == 0) ? 1.0L : -1.0L);
                                Aarr25[j] = (cm - q25 * Aarr25[j + 1]) / p25;
                            }
                            const long double sgnk = (k25 % 2 == 0) ? 1.0L : -1.0L;
                            B25 = sgnk - q25 * Aarr25[1];
                            okC25 = true;
                        }
                        if (okC25) {
                            Id res25 = NIL;
                            const Id cosL25 = mk(Op::Cos, Lnum25);
                            for (int j = 1; j <= k25; ++j) {
                                if (Aarr25[j] == 0) continue;
                                const Id secj = dv(cst(1.0L), ipw(cosL25, 2 * j - 1));
                                const Id tj = mul(cst(cf25 * Aarr25[j] / ((2.0L * j - 1.0L) * alpha25)), secj);
                                res25 = (res25 == NIL) ? tj : add(res25, tj);
                            }
                            if (B25 != 0) {
                                const long double cB = cf25 * B25 / alpha25;
                                Id g25 = NIL;
                                if (p25 * q25 > 0) {
                                    const long double sc25 = (p25 > 0 ? 1.0L : -1.0L) / sqrtl(p25 * q25);
                                    g25 = mul(cst(-cB * sc25), mk(Op::Atan, mul(cst(sqrtl(q25 / p25)), cosL25)));
                                } else {
                                    const long double sc25 = (p25 > 0 ? 1.0L : -1.0L) / sqrtl(-p25 * q25);
                                    g25 = mul(cst(-cB * sc25), mk(Op::Atanh, mul(cst(sqrtl(-q25 / p25)), cosL25)));
                                }
                                res25 = (res25 == NIL) ? g25 : add(res25, g25);
                            }
                            if (res25 != NIL) return res25;
                        }
                    }
                }
            }
            // ∫ c·tan^{2k+1}(L)·cos(L)/(a+b·S), k>=0 (integration —
            // overnight 11/12, part 26, mirror of part 25):
            // S = sin²(L) or cos²(L), same linear L. The parser does not
            // simplify tan^{2k+1}·cos = tan^{2k}·sin, so the form
            // written with cos fell to quadrature. u=cos(L):
            // tan^{2k+1}·cos = sin(L)·(1-u²)^k/u^{2k} and sin(L)dx=-du/α,
            // rational rest in T=u²: (1-T)^k/(T^k(p+qT)) (p=a+b,q=-b if
            // S=sin²; p=a,q=b if S=cos²) — same p,q and same partial-fraction
            // recurrence as part 25: sec^{2j-1}(L) plus
            // B·∫du/(p+q·u²) (atan if pq>0, atanh if pq<0).
            // No expansion in x — not the prohibited by-parts rule (7/8).
            {
                auto sq26 = [&](Id f, Op& op, Id& L, long double& cf) -> bool {
                    const Node fn = t[f];
                    cf = 1; Id base = f;
                    if (fn.op == Op::Mul) {
                        if (t[fn.a].op == Op::Const && !t[fn.a].hasX) { cf = t[fn.a].v; base = fn.b; }
                        else if (t[fn.b].op == Op::Const && !t[fn.b].hasX) { cf = t[fn.b].v; base = fn.a; }
                        else return false;
                    } else if (fn.op == Op::Neg) { cf = -1; base = fn.a; }
                    const Node bn = t[base];
                    if (bn.op != Op::PowI || bn.n != 2) return false;
                    const Node bb = t[bn.a];
                    if (bb.op != Op::Sin && bb.op != Op::Cos) return false;
                    op = bb.op; L = bb.a; return true;
                };
                long double cf26 = 1; Id Lnum26 = NIL; int k26 = 0; bool okN26 = false;
                {
                    long double cfT = 1; Id baseT = nd.a;
                    bool okT = true;
                    const Node fnT = t[baseT];
                    if (fnT.op == Op::Neg) { cfT = -1; baseT = fnT.a; }
                    // flatten nested Mul: collect the constant and the factors
                    Id fac26[3]; int nfac26 = 0;
                    {
                        Id stack26[6]; int ns26 = 0;
                        stack26[ns26++] = baseT;
                        while (ns26 > 0 && okT) {
                            Id cur26 = stack26[--ns26];
                            const Node cn26 = t[cur26];
                            if (cn26.op == Op::Mul) {
                                if (ns26 + 2 > 6) { okT = false; break; }
                                stack26[ns26++] = cn26.a; stack26[ns26++] = cn26.b;
                            } else if (cn26.op == Op::Const && !cn26.hasX) { cfT *= cn26.v; }
                            else if (cn26.op == Op::Neg) {
                                cfT = -cfT;
                                if (ns26 >= 6) { okT = false; break; }
                                stack26[ns26++] = cn26.a;
                            } else {
                                if (nfac26 >= 3) { okT = false; break; }
                                fac26[nfac26++] = cur26;
                            }
                        }
                    }
                    if (okT && nfac26 == 2) {
                        auto isTanPow26 = [&](Id ff) -> bool {
                            const Node nn = t[ff];
                            return (nn.op == Op::PowI && nn.n >= 3 && nn.n <= 13 && (nn.n % 2) == 1 && t[nn.a].op == Op::Tan) ||
                                   (nn.op == Op::Tan);
                        };
                        auto isCos126 = [&](Id ff) -> bool { return t[ff].op == Op::Cos; };
                        Id tanF = NIL, cosF = NIL;
                        if (isTanPow26(fac26[0]) && isCos126(fac26[1])) { tanF = fac26[0]; cosF = fac26[1]; }
                        else if (isTanPow26(fac26[1]) && isCos126(fac26[0])) { tanF = fac26[1]; cosF = fac26[0]; }
                        if (tanF != NIL) {
                            const Node tn = t[tanF];
                            if (tn.op == Op::PowI) { k26 = (tn.n - 1) / 2; Lnum26 = t[tn.a].a; }
                            else { k26 = 0; Lnum26 = tn.a; }
                            bool sameSinL26 = false;
                            if (kPrecise) {
                                long double a1, b1, a2, b2;
                                sameSinL26 = linL(Lnum26, a1, b1) && linL(t[cosF].a, a2, b2) && a1 == a2 && b1 == b2;
                            } else {
                                double a1, b1, a2, b2;
                                sameSinL26 = lin(Lnum26, a1, b1) && lin(t[cosF].a, a2, b2) && a1 == a2 && b1 == b2;
                            }
                            if (sameSinL26 ) {
                                cf26 = cfT; okN26 = (cf26 != 0);
                            }
                        }
                    }
                }
                if (okN26) {
                    long double a26 = 0, b26 = 0; Op denOp26 = Op::Sin; Id denL26 = NIL; bool okD26 = false;
                    const Node db26 = t[nd.b];
                    if (db26.op == Op::Add || db26.op == Op::Sub) {
                        const bool sub26 = db26.op == Op::Sub;
                        for (int s2 = 0; s2 < 2 && !okD26; ++s2) {
                            const Id u = s2 == 0 ? db26.a : db26.b, v = s2 == 0 ? db26.b : db26.a;
                            long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                            if (t[u].op == Op::Const && sq26(v, oD, LD, cfD) && cfD != 0) {
                                a26 = t[u].v; b26 = cfD; denOp26 = oD; denL26 = LD;
                                if (sub26 && s2 == 1) a26 = -a26;
                                if (sub26 && s2 == 0) b26 = -b26;
                                okD26 = true;
                            }
                        }
                    } else {
                        long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                        if (sq26(nd.b, oD, LD, cfD) && cfD != 0) { a26 = 0; b26 = cfD; denOp26 = oD; denL26 = LD; okD26 = true; }
                    }
                    if (okD26 && b26 != 0) {
                        long double alpha26 = 0; bool sameL26 = false;
                        if (kPrecise) {
                            long double a1, b1, a3, b3;
                            sameL26 = linL(Lnum26, a1, b1) && linL(denL26, a3, b3) &&
                                      a1 != 0 && a1 == a3 && b1 == b3;
                            if (sameL26) alpha26 = a1;
                        } else {
                            double a1, b1, a3, b3;
                            sameL26 = lin(Lnum26, a1, b1) && lin(denL26, a3, b3) &&
                                      a1 != 0 && a1 == a3 && b1 == b3;
                            if (sameL26) alpha26 = a1;
                        }
                        const long double p26 = (denOp26 == Op::Sin) ? (a26 + b26) : a26;
                        const long double q26 = (denOp26 == Op::Sin) ? -b26 : b26;
                        long double Aarr26[7] = {0,0,0,0,0,0,0}; long double B26 = 0; bool okC26 = false;
                        auto Cnk26 = [](int nn, int kk) -> long double {
                            long double r = 1;
                            for (int i = 1; i <= kk; ++i) r = r * (nn - kk + i) / i;
                            return r;
                        };
                        if (sameL26 && alpha26 != 0 && p26 != 0 && k26 <= 6) {
                            Aarr26[k26] = 1.0L / p26;
                            for (int j = k26 - 1; j >= 1; --j) {
                                const int m = k26 - j;
                                const long double cm = Cnk26(k26, m) * ((m % 2 == 0) ? 1.0L : -1.0L);
                                Aarr26[j] = (cm - q26 * Aarr26[j + 1]) / p26;
                            }
                            const long double sgnk = (k26 % 2 == 0) ? 1.0L : -1.0L;
                            B26 = sgnk - q26 * Aarr26[1];
                            okC26 = true;
                        }
                        if (okC26) {
                            Id res26 = NIL;
                            const Id cosL26 = mk(Op::Cos, Lnum26);
                            for (int j = 1; j <= k26; ++j) {
                                if (Aarr26[j] == 0) continue;
                                const Id secj = dv(cst(1.0L), ipw(cosL26, 2 * j - 1));
                                const Id tj = mul(cst(cf26 * Aarr26[j] / ((2.0L * j - 1.0L) * alpha26)), secj);
                                res26 = (res26 == NIL) ? tj : add(res26, tj);
                            }
                            if (B26 != 0) {
                                const long double cB = cf26 * B26 / alpha26;
                                Id g26 = NIL;
                                if (p26 * q26 > 0) {
                                    const long double sc26 = (p26 > 0 ? 1.0L : -1.0L) / sqrtl(p26 * q26);
                                    g26 = mul(cst(-cB * sc26), mk(Op::Atan, mul(cst(sqrtl(q26 / p26)), cosL26)));
                                } else {
                                    const long double sc26 = (p26 > 0 ? 1.0L : -1.0L) / sqrtl(-p26 * q26);
                                    g26 = mul(cst(-cB * sc26), mk(Op::Atanh, mul(cst(sqrtl(-q26 / p26)), cosL26)));
                                }
                                res26 = (res26 == NIL) ? g26 : add(res26, g26);
                            }
                            if (res26 != NIL) return res26;
                        }
                    }
                }
            }
            // ∫ c·tan^{2k}(L)·cos(L)/(a+b·S), k>=1 (integration —
            // overnight 11/12, part 27, mirror of part 25 with
            // sin<->cos): S = sin²(L) or cos²(L), same linear L.
            // u=sin(L): cos(L)dx=du/α and the rest is rational in
            // T=u²: T^k/((1-T)^k(p+qT)) (p=a,q=b if S=sin²;
            // p=a+b,q=-b if S=cos²) — partial fractions in s=1-T give
            // Σ A_j/(1-T)^j plus B/(p+qT); ∫du/(1-u²)^j comes from the
            // recurrence I_1=atanh(u),
            // I_j = u/(2(j-1)(1-u²)^{j-1}) + (2j-3)/(2(j-1))·I_{j-1},
            // and ∫du/(p+q·u²) is atan/atanh(sin(L)) according to pq.
            // No expansion in x — not the prohibited by-parts rule (7/8).
            {
                auto sq27 = [&](Id f, Op& op, Id& L, long double& cf) -> bool {
                    const Node fn = t[f];
                    cf = 1; Id base = f;
                    if (fn.op == Op::Mul) {
                        if (t[fn.a].op == Op::Const && !t[fn.a].hasX) { cf = t[fn.a].v; base = fn.b; }
                        else if (t[fn.b].op == Op::Const && !t[fn.b].hasX) { cf = t[fn.b].v; base = fn.a; }
                        else return false;
                    } else if (fn.op == Op::Neg) { cf = -1; base = fn.a; }
                    const Node bn = t[base];
                    if (bn.op != Op::PowI || bn.n != 2) return false;
                    const Node bb = t[bn.a];
                    if (bb.op != Op::Sin && bb.op != Op::Cos) return false;
                    op = bb.op; L = bb.a; return true;
                };
                long double cf27 = 1; Id Lnum27 = NIL; int k27 = 0; bool okN27 = false;
                {
                    long double cfT = 1; Id baseT = nd.a;
                    bool okT = true;
                    const Node fnT = t[baseT];
                    if (fnT.op == Op::Neg) { cfT = -1; baseT = fnT.a; }
                    // flatten nested Mul: collect the constant and the factors
                    Id fac27[3]; int nfac27 = 0;
                    {
                        Id stack27[6]; int ns27 = 0;
                        stack27[ns27++] = baseT;
                        while (ns27 > 0 && okT) {
                            Id cur27 = stack27[--ns27];
                            const Node cn27 = t[cur27];
                            if (cn27.op == Op::Mul) {
                                if (ns27 + 2 > 6) { okT = false; break; }
                                stack27[ns27++] = cn27.a; stack27[ns27++] = cn27.b;
                            } else if (cn27.op == Op::Const && !cn27.hasX) { cfT *= cn27.v; }
                            else if (cn27.op == Op::Neg) {
                                cfT = -cfT;
                                if (ns27 >= 6) { okT = false; break; }
                                stack27[ns27++] = cn27.a;
                            } else {
                                if (nfac27 >= 3) { okT = false; break; }
                                fac27[nfac27++] = cur27;
                            }
                        }
                    }
                    if (okT && nfac27 == 2) {
                        auto isTanPow27 = [&](Id ff) -> bool {
                            const Node nn = t[ff];
                            return (nn.op == Op::PowI && nn.n >= 2 && nn.n <= 12 && (nn.n % 2) == 0 && t[nn.a].op == Op::Tan) ||
                                   (nn.op == Op::Tan);
                        };
                        auto isCos127 = [&](Id ff) -> bool { return t[ff].op == Op::Cos; };
                        Id tanF = NIL, cosF = NIL;
                        if (isTanPow27(fac27[0]) && isCos127(fac27[1])) { tanF = fac27[0]; cosF = fac27[1]; }
                        else if (isTanPow27(fac27[1]) && isCos127(fac27[0])) { tanF = fac27[1]; cosF = fac27[0]; }
                        if (tanF != NIL) {
                            const Node tn = t[tanF];
                            if (tn.op == Op::PowI) { k27 = tn.n / 2; Lnum27 = t[tn.a].a; }
                            else { k27 = 0; Lnum27 = tn.a; }
                            bool sameCosL27 = false;
                            if (kPrecise) {
                                long double a1, b1, a2, b2;
                                sameCosL27 = linL(Lnum27, a1, b1) && linL(t[cosF].a, a2, b2) && a1 == a2 && b1 == b2;
                            } else {
                                double a1, b1, a2, b2;
                                sameCosL27 = lin(Lnum27, a1, b1) && lin(t[cosF].a, a2, b2) && a1 == a2 && b1 == b2;
                            }
                            if (sameCosL27 && k27 >= 1) {
                                cf27 = cfT; okN27 = (cf27 != 0);
                            }
                        }
                    }
                }
                if (okN27) {
                    long double a27 = 0, b27 = 0; Op denOp27 = Op::Sin; Id denL27 = NIL; bool okD27 = false;
                    const Node db27 = t[nd.b];
                    if (db27.op == Op::Add || db27.op == Op::Sub) {
                        const bool sub27 = db27.op == Op::Sub;
                        for (int s2 = 0; s2 < 2 && !okD27; ++s2) {
                            const Id u = s2 == 0 ? db27.a : db27.b, v = s2 == 0 ? db27.b : db27.a;
                            long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                            if (t[u].op == Op::Const && sq27(v, oD, LD, cfD) && cfD != 0) {
                                a27 = t[u].v; b27 = cfD; denOp27 = oD; denL27 = LD;
                                if (sub27 && s2 == 1) a27 = -a27;
                                if (sub27 && s2 == 0) b27 = -b27;
                                okD27 = true;
                            }
                        }
                    } else {
                        long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                        if (sq27(nd.b, oD, LD, cfD) && cfD != 0) { a27 = 0; b27 = cfD; denOp27 = oD; denL27 = LD; okD27 = true; }
                    }
                    if (okD27 && b27 != 0) {
                        long double alpha27 = 0; bool sameL27 = false;
                        if (kPrecise) {
                            long double a1, b1, a3, b3;
                            sameL27 = linL(Lnum27, a1, b1) && linL(denL27, a3, b3) &&
                                      a1 != 0 && a1 == a3 && b1 == b3;
                            if (sameL27) alpha27 = a1;
                        } else {
                            double a1, b1, a3, b3;
                            sameL27 = lin(Lnum27, a1, b1) && lin(denL27, a3, b3) &&
                                      a1 != 0 && a1 == a3 && b1 == b3;
                            if (sameL27) alpha27 = a1;
                        }
                        const long double p27 = (denOp27 == Op::Sin) ? a27 : (a27 + b27);
                        const long double q27 = (denOp27 == Op::Sin) ? b27 : -b27;
                        const long double pq27 = p27 + q27;
                        long double Aarr27[7] = {0,0,0,0,0,0,0}; long double B27 = 0; bool okC27 = false;
                        auto Cnk27 = [](int nn, int kk) -> long double {
                            long double r = 1;
                            for (int i = 1; i <= kk; ++i) r = r * (nn - kk + i) / i;
                            return r;
                        };
                        if (sameL27 && alpha27 != 0 && p27 != 0 && pq27 != 0 && k27 <= 6) {
                            long double harr27[7] = {0,0,0,0,0,0,0};
                            for (int m = 0; m <= k27; ++m) {
                                long double hm = 0;
                                const int imx = m < k27 ? m : k27;
                                for (int i = 0; i <= imx; ++i) {
                                    const int e = m - i;
                                    long double pw = 1;
                                    for (int w = 0; w < e; ++w) pw *= q27;
                                    long double pd = 1;
                                    for (int w = 0; w < e + 1; ++w) pd *= pq27;
                                    hm += Cnk27(k27, i) * ((i % 2 == 0) ? 1.0L : -1.0L) * pw / pd;
                                }
                                harr27[m] = hm;
                            }
                            for (int j = 1; j <= k27; ++j) Aarr27[j] = harr27[k27 - j];
                            B27 = pq27 * harr27[k27];
                            okC27 = true;
                        }
                        if (okC27) {
                            Id res27 = NIL;
                            const Id sinL27 = mk(Op::Sin, Lnum27);
                            const Id cosL27 = mk(Op::Cos, Lnum27);
                            Id Icur27 = mk(Op::Atanh, sinL27);
                            for (int r = 1; r <= k27; ++r) {
                                if (r > 1) {
                                    const Id rat27 = dv(sinL27, ipw(cosL27, 2 * r - 2));
                                    const Id t1 = mul(cst(1.0L / (2.0L * (r - 1))), rat27);
                                    const Id t2 = mul(cst((2.0L * r - 3.0L) / (2.0L * (r - 1))), Icur27);
                                    Icur27 = add(t1, t2);
                                }
                                if (Aarr27[r] == 0) continue;
                                const Id tj = mul(cst(cf27 * Aarr27[r] / alpha27), Icur27);
                                res27 = (res27 == NIL) ? tj : add(res27, tj);
                            }
                            if (B27 != 0) {
                                const long double cB = cf27 * B27 / alpha27;
                                const long double sc27 = (p27 > 0 ? 1.0L : -1.0L) / sqrtl(fabsl(p27 * q27));
                                Id g27 = NIL;
                                if (p27 * q27 > 0) {
                                    g27 = mul(cst(cB * sc27), mk(Op::Atan, mul(cst(sqrtl(q27 / p27)), sinL27)));
                                } else {
                                    g27 = mul(cst(cB * sc27), mk(Op::Atanh, mul(cst(sqrtl(-q27 / p27)), sinL27)));
                                }
                                res27 = (res27 == NIL) ? g27 : add(res27, g27);
                            }
                            if (res27 != NIL) return res27;
                        }
                    }
                }
            }
            // ∫ c·tan^{2k+1}(L)·sin(L)/(a+b·S), k>=0 (integration —
            // overnight 11/12, part 28, mirror of part 26 with
            // u=sin(L) and of part 27 with K=k+1): S = sin²(L) or
            // cos²(L), same linear L. The parser does not simplify
            // tan^{2k+1}·sin = tan^{2k}·sin²/cos, so the form
            // written with sin fell to quadrature. u=sin(L):
            // cos(L)dx=du/α and tan^{2k+1}·sin/cos = tan^{2k+2},
            // rational rest in T=u²: T^K/((1-T)^K(p+qT)), K=k+1
            // (p=a,q=b if S=sin²; p=a+b,q=-b if S=cos²) — same
            // partial-fraction recurrence as part 27:
            // Σ A_j/(1-T)^j plus B/(p+qT), I_1=atanh(u) and
            // ∫du/(p+q·u²) = atan/atanh(sin(L)) according to pq.
            // No expansion in x — not the prohibited by-parts rule (7/8).
            {
                auto sq28 = [&](Id f, Op& op, Id& L, long double& cf) -> bool {
                    const Node fn = t[f];
                    cf = 1; Id base = f;
                    if (fn.op == Op::Mul) {
                        if (t[fn.a].op == Op::Const && !t[fn.a].hasX) { cf = t[fn.a].v; base = fn.b; }
                        else if (t[fn.b].op == Op::Const && !t[fn.b].hasX) { cf = t[fn.b].v; base = fn.a; }
                        else return false;
                    } else if (fn.op == Op::Neg) { cf = -1; base = fn.a; }
                    const Node bn = t[base];
                    if (bn.op != Op::PowI || bn.n != 2) return false;
                    const Node bb = t[bn.a];
                    if (bb.op != Op::Sin && bb.op != Op::Cos) return false;
                    op = bb.op; L = bb.a; return true;
                };
                long double cf28 = 1; Id Lnum28 = NIL; int k28 = 0; bool okN28 = false;
                {
                    long double cfT = 1; Id baseT = nd.a;
                    bool okT = true;
                    const Node fnT = t[baseT];
                    if (fnT.op == Op::Neg) { cfT = -1; baseT = fnT.a; }
                    // flatten nested Mul: collect the constant and the factors
                    Id fac28[3]; int nfac28 = 0;
                    {
                        Id stack28[6]; int ns28 = 0;
                        stack28[ns28++] = baseT;
                        while (ns28 > 0 && okT) {
                            Id cur28 = stack28[--ns28];
                            const Node cn28 = t[cur28];
                            if (cn28.op == Op::Mul) {
                                if (ns28 + 2 > 6) { okT = false; break; }
                                stack28[ns28++] = cn28.a; stack28[ns28++] = cn28.b;
                            } else if (cn28.op == Op::Const && !cn28.hasX) { cfT *= cn28.v; }
                            else if (cn28.op == Op::Neg) {
                                cfT = -cfT;
                                if (ns28 >= 6) { okT = false; break; }
                                stack28[ns28++] = cn28.a;
                            } else {
                                if (nfac28 >= 3) { okT = false; break; }
                                fac28[nfac28++] = cur28;
                            }
                        }
                    }
                    if (okT && nfac28 == 2) {
                        auto isTanPow28 = [&](Id ff) -> bool {
                            const Node nn = t[ff];
                            return (nn.op == Op::PowI && nn.n >= 1 && nn.n <= 11 && (nn.n % 2) == 1 && t[nn.a].op == Op::Tan) ||
                                   (nn.op == Op::Tan);
                        };
                        auto isSin128 = [&](Id ff) -> bool { return t[ff].op == Op::Sin; };
                        Id tanF = NIL, sinF = NIL;
                        if (isTanPow28(fac28[0]) && isSin128(fac28[1])) { tanF = fac28[0]; sinF = fac28[1]; }
                        else if (isTanPow28(fac28[1]) && isSin128(fac28[0])) { tanF = fac28[1]; sinF = fac28[0]; }
                        if (tanF != NIL) {
                            const Node tn = t[tanF];
                            if (tn.op == Op::PowI) { k28 = (tn.n - 1) / 2; Lnum28 = t[tn.a].a; }
                            else { k28 = 0; Lnum28 = tn.a; }
                            bool sameSinL28 = false;
                            if (kPrecise) {
                                long double a1, b1, a2, b2;
                                sameSinL28 = linL(Lnum28, a1, b1) && linL(t[sinF].a, a2, b2) && a1 == a2 && b1 == b2;
                            } else {
                                double a1, b1, a2, b2;
                                sameSinL28 = lin(Lnum28, a1, b1) && lin(t[sinF].a, a2, b2) && a1 == a2 && b1 == b2;
                            }
                            if (sameSinL28) {
                                cf28 = cfT; okN28 = (cf28 != 0);
                            }
                        }
                    }
                }
                if (okN28) {
                    long double a28 = 0, b28 = 0; Op denOp28 = Op::Sin; Id denL28 = NIL; bool okD28 = false;
                    const Node db28 = t[nd.b];
                    if (db28.op == Op::Add || db28.op == Op::Sub) {
                        const bool sub28 = db28.op == Op::Sub;
                        for (int s2 = 0; s2 < 2 && !okD28; ++s2) {
                            const Id u = s2 == 0 ? db28.a : db28.b, v = s2 == 0 ? db28.b : db28.a;
                            long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                            if (t[u].op == Op::Const && sq28(v, oD, LD, cfD) && cfD != 0) {
                                a28 = t[u].v; b28 = cfD; denOp28 = oD; denL28 = LD;
                                if (sub28 && s2 == 1) a28 = -a28;
                                if (sub28 && s2 == 0) b28 = -b28;
                                okD28 = true;
                            }
                        }
                    } else {
                        long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                        if (sq28(nd.b, oD, LD, cfD) && cfD != 0) { a28 = 0; b28 = cfD; denOp28 = oD; denL28 = LD; okD28 = true; }
                    }
                    if (okD28 && b28 != 0) {
                        long double alpha28 = 0; bool sameL28 = false;
                        if (kPrecise) {
                            long double a1, b1, a3, b3;
                            sameL28 = linL(Lnum28, a1, b1) && linL(denL28, a3, b3) &&
                                      a1 != 0 && a1 == a3 && b1 == b3;
                            if (sameL28) alpha28 = a1;
                        } else {
                            double a1, b1, a3, b3;
                            sameL28 = lin(Lnum28, a1, b1) && lin(denL28, a3, b3) &&
                                      a1 != 0 && a1 == a3 && b1 == b3;
                            if (sameL28) alpha28 = a1;
                        }
                        const long double p28 = (denOp28 == Op::Sin) ? a28 : (a28 + b28);
                        const long double q28 = (denOp28 == Op::Sin) ? b28 : -b28;
                        const long double pq28 = p28 + q28;
                        long double Aarr28[7] = {0,0,0,0,0,0,0}; long double B28 = 0; bool okC28 = false;
                        auto Cnk28 = [](int nn, int kk) -> long double {
                            long double r = 1;
                            for (int i = 1; i <= kk; ++i) r = r * (nn - kk + i) / i;
                            return r;
                        };
                        const int K28 = k28 + 1;
                        if (sameL28 && alpha28 != 0 && p28 != 0 && pq28 != 0 && K28 <= 6) {
                            long double harr28[7] = {0,0,0,0,0,0,0};
                            for (int m = 0; m <= K28; ++m) {
                                long double hm = 0;
                                const int imx = m < K28 ? m : K28;
                                for (int i = 0; i <= imx; ++i) {
                                    const int e = m - i;
                                    long double pw = 1;
                                    for (int w = 0; w < e; ++w) pw *= q28;
                                    long double pd = 1;
                                    for (int w = 0; w < e + 1; ++w) pd *= pq28;
                                    hm += Cnk28(K28, i) * ((i % 2 == 0) ? 1.0L : -1.0L) * pw / pd;
                                }
                                harr28[m] = hm;
                            }
                            for (int j = 1; j <= K28; ++j) Aarr28[j] = harr28[K28 - j];
                            B28 = pq28 * harr28[K28];
                            okC28 = true;
                        }
                        if (okC28) {
                            Id res28 = NIL;
                            const Id sinL28 = mk(Op::Sin, Lnum28);
                            const Id cosL28 = mk(Op::Cos, Lnum28);
                            Id Icur28 = mk(Op::Atanh, sinL28);
                            for (int r = 1; r <= K28; ++r) {
                                if (r > 1) {
                                    const Id rat28 = dv(sinL28, ipw(cosL28, 2 * r - 2));
                                    const Id t1 = mul(cst(1.0L / (2.0L * (r - 1))), rat28);
                                    const Id t2 = mul(cst((2.0L * r - 3.0L) / (2.0L * (r - 1))), Icur28);
                                    Icur28 = add(t1, t2);
                                }
                                if (Aarr28[r] == 0) continue;
                                const Id tj = mul(cst(cf28 * Aarr28[r] / alpha28), Icur28);
                                res28 = (res28 == NIL) ? tj : add(res28, tj);
                            }
                            if (B28 != 0) {
                                const long double cB = cf28 * B28 / alpha28;
                                const long double sc28 = (p28 > 0 ? 1.0L : -1.0L) / sqrtl(fabsl(p28 * q28));
                                Id g28 = NIL;
                                if (p28 * q28 > 0) {
                                    g28 = mul(cst(cB * sc28), mk(Op::Atan, mul(cst(sqrtl(q28 / p28)), sinL28)));
                                } else {
                                    g28 = mul(cst(cB * sc28), mk(Op::Atanh, mul(cst(sqrtl(-q28 / p28)), sinL28)));
                                }
                                res28 = (res28 == NIL) ? g28 : add(res28, g28);
                            }
                            if (res28 != NIL) return res28;
                        }
                    }
                }
            }
            // ∫ c·sin²(L)/(a+b·S) and c·cos²(L)/(a+b·S) (integration —
            // overnight 11/12, part 15): S = sin²(L) or cos²(L), same
            // linear L. Division in S: numerator equal to S gives remainder
            // -(c·a/b)/(a+b·S) plus c/b; opposite numerator (1-S) gives
            // -c/b plus c(a+b)/(b(a+b·S)). The rest is ∫dx/(a+b·S) from
            // parts 11/12. Also closes (sin²+cos²)/(2+sin²) from part
            // 13, via the sum split just below.
            {
                auto sqTrig15 = [&](Id f, Op& op, Id& L, long double& cf) -> bool {
                    const Node fn = t[f];
                    cf = 1;
                    Id base = f;
                    if (fn.op == Op::Mul) {
                        if (t[fn.a].op == Op::Const && !t[fn.a].hasX) { cf = t[fn.a].v; base = fn.b; }
                        else if (t[fn.b].op == Op::Const && !t[fn.b].hasX) { cf = t[fn.b].v; base = fn.a; }
                        else return false;
                    } else if (fn.op == Op::Neg) { cf = -1; base = fn.a; }
                    const Node bn = t[base];
                    if (bn.op != Op::PowI || bn.n != 2) return false;
                    const Node bb = t[bn.a];
                    if (bb.op != Op::Sin && bb.op != Op::Cos) return false;
                    op = bb.op; L = bb.a; return true;
                };
                Op numOp15 = Op::Sin, denOp15 = Op::Sin; Id numL15 = NIL, denL15 = NIL;
                long double cf15 = 0, b15 = 0, a15 = 0; bool okD15 = false;
                if (sqTrig15(nd.a, numOp15, numL15, cf15) && cf15 != 0) {
                    const Node db15 = t[nd.b];
                    if (db15.op == Op::Add || db15.op == Op::Sub) {
                        const bool sub15 = db15.op == Op::Sub;
                        for (int s = 0; s < 2 && !okD15; ++s) {
                            const Id u = s == 0 ? db15.a : db15.b, v = s == 0 ? db15.b : db15.a;
                            long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                            if (t[u].op == Op::Const && sqTrig15(v, oD, LD, cfD) && cfD != 0) {
                                a15 = t[u].v; b15 = cfD; denOp15 = oD; denL15 = LD;
                                if (sub15 && s == 1) a15 = -a15;
                                if (sub15 && s == 0) b15 = -b15;
                                okD15 = true;
                            }
                        }
                    } else {
                        long double cfD = 0; Op oD = Op::Sin; Id LD = NIL;
                        if (sqTrig15(nd.b, oD, LD, cfD) && cfD != 0) { a15 = 0; b15 = cfD; denOp15 = oD; denL15 = LD; okD15 = true; }
                    }
                }
                if (okD15 && b15 != 0) {
                    bool sameL15 = false;
                    if (kPrecise) {
                        long double a1, b1, a2, b2;
                        sameL15 = linL(numL15, a1, b1) && linL(denL15, a2, b2) && a1 != 0 && a1 == a2 && b1 == b2;
                    } else {
                        double a1, b1, a2, b2;
                        sameL15 = lin(numL15, a1, b1) && lin(denL15, a2, b2) && a1 != 0 && a1 == a2 && b1 == b2;
                    }
                    if (sameL15) {
                        const Id Iden15 = antider(dv(cst(1.0L), nd.b), depth + 1);
                        if (Iden15 != NIL) {
                            if (numOp15 == denOp15)
                                return sub(mul(cst(cf15 / b15), X), mul(cst(cf15 * a15 / b15), Iden15));
                            return sub(mul(cst(cf15 * (a15 + b15) / b15), Iden15), mul(cst(cf15 / b15), X));
                        }
                    }
                }
            }
            // (f1 +- f2)/D -> int f1/D +- int f2/D (integration —
            // overnight 11/12, part 13): last resort of the Div branch,
            // only fires when no rule above matched; each piece
            // P(ln w)/(c·x) and cf·ln(w)^k/x^m (round 343, part 6):
            // end of the Div case, after all the old rules —
            // only catches what fell to quadrature/divSpecial.
            if (kPrecise) { if (Id r = monoLnPowDivT<long double>(nd); r != NIL) return r; }
            else { if (Id r = monoLnPowDivT<double>(nd); r != NIL) return r; }
            // cf*ln(L)*P(x)/(x+r)^k, k>=2, by parts (round 383)
            { Id r = kPrecise ? lnLinPowRatAntiderT<long double>(i) : lnLinPowRatAntiderT<double>(i); if (r != NIL) return r; }
            // cf*atan(L)*P(x)/(x+r)^k, k in [1,6], by parts (round 384)
            { Id r = kPrecise ? atanLinPowRatAntiderT<long double>(i) : atanLinPowRatAntiderT<double>(i); if (r != NIL) return r; }
            // cf*ln(sin/cos(L))*sec^2/csc^2(L) (round 386)
            { Id r = kPrecise ? secCscSqLnTrigAntiderT<long double>(i) : secCscSqLnTrigAntiderT<double>(i); if (r != NIL) return r; }
            // cf*ratio(L)*ln(F(L))^k, log-derivative ratio (round 394)
            { Id r = kPrecise ? lnDerivRatioAntiderT<long double>(i) : lnDerivRatioAntiderT<double>(i); if (r != NIL) return r; }
            // cf*G(L)^(2m+1)*ln(F(L))^k, partner pair (round 395)
            { Id r = kPrecise ? oddPowLnPartnerAntiderT<long double>(i) : oddPowLnPartnerAntiderT<double>(i); if (r != NIL) return r; }
            // cf*ln(tan/tanh L)^k*sin^p*cos^q, t=tan/tanh L (round 396)
            { Id r = kPrecise ? lnTanPowAntiderT<long double>(i) : lnTanPowAntiderT<double>(i); if (r != NIL) return r; }
            // cf*F(sqrt(Q))*P/sqrt(Q), P proportional to Q' (round 397)
            { Id r = kPrecise ? funcSqrtQuadAntiderT<long double>(i) : funcSqrtQuadAntiderT<double>(i); if (r != NIL) return r; }
            { Id r = kPrecise ? trigPowFracPowAntiderT<long double>(i) : trigPowFracPowAntiderT<double>(i); if (r != NIL) return r; }
            { Id r = kPrecise ? polyHypTrigDenAntiderT<long double>(i) : polyHypTrigDenAntiderT<double>(i); if (r != NIL) return r; }
            { Id r = kPrecise ? lnHalfAngleDenAntiderT<long double>(i) : lnHalfAngleDenAntiderT<double>(i); if (r != NIL) return r; }
            { Id r = kPrecise ? polySechCschSqAntiderT<long double>(i) : polySechCschSqAntiderT<double>(i); if (r != NIL) return r; }
            { Id r = kPrecise ? expLnPartnerAntiderT<long double>(i) : expLnPartnerAntiderT<double>(i); if (r != NIL) return r; }
            { Id r = kPrecise ? invTrigSqrtArgAntiderT<long double>(i) : invTrigSqrtArgAntiderT<double>(i); if (r != NIL) return r; }
            { Id r = kPrecise ? cosLnSinHalfAngleAntiderT<long double>(i) : cosLnSinHalfAngleAntiderT<double>(i); if (r != NIL) return r; }
            { Id r = kPrecise ? expSumLnExpQuadAntiderT<long double>(i) : expSumLnExpQuadAntiderT<double>(i); if (r != NIL) return r; }
            { Id r = kPrecise ? polyExpQuadAntiderT<long double>(i) : polyExpQuadAntiderT<double>(i); if (r != NIL) return r; }
            // cf*E(x^2)/sqrt(A*x^4+B*x^2+A), E anti-reciprocal (round 410)
            { Id r = kPrecise ? antiRecipQuarticSqrtAntiderT<long double>(i, depth) : antiRecipQuarticSqrtAntiderT<double>(i, depth); if (r != NIL) return r; }
            // cf*(A*(x-r)^2*(x-s))^(p/2 or p/3), Chebyshev (round 411)
            { Id r = kPrecise ? doubleRootCubicPowAntiderT<long double>(i, depth) : doubleRootCubicPowAntiderT<double>(i, depth); if (r != NIL) return r; }
            // cf*tan(L)*(A+B*tan(L)^2)^(p/q), u=cos(L) (round 385)
            { Id r = kPrecise ? tanQuadFracPowAntiderT<long double>(i) : tanQuadFracPowAntiderT<double>(i); if (r != NIL) return r; }
            // cf*sin(L)cos(L)/sin(2L)*(A+B*T(L)^2)^(p/q) (round 387)
            { Id r = kPrecise ? sinCosQuadFracPowAntiderT<long double>(i) : sinCosQuadFracPowAntiderT<double>(i); if (r != NIL) return r; }
            // cf*sin^A*cos^B, one exponent odd int, other frac (round 389)
            { Id r = kPrecise ? sinCosOddFracPowAntiderT<long double>(i) : sinCosOddFracPowAntiderT<double>(i); if (r != NIL) return r; }
            // cf*sinh^A*cosh^B, one exponent odd int, other frac (round 407)
            { Id r = kPrecise ? sinhCoshOddFracPowAntiderT<long double>(i) : sinhCoshOddFracPowAntiderT<double>(i); if (r != NIL) return r; }
            // cf*P(x)*ln((a*x+b)/(c*x+d)) (round 390)
            { Id r = kPrecise ? polyLnRatioAntiderT<long double>(i) : polyLnRatioAntiderT<double>(i); if (r != NIL) return r; }
            // cf*x*sin(L)^m*cos(L)^n by parts (round 391)
            { Id r = kPrecise ? xTrigMonoAntiderT<long double>(i) : xTrigMonoAntiderT<double>(i); if (r != NIL) return r; }
            // cf*asin/acos/atan(sqrt((a*x+b)/(a*x+d))) (rounds 392-393)
            { Id r = kPrecise ? invTrigSqrtRatioAntiderT<long double>(i) : invTrigSqrtRatioAntiderT<double>(i); if (r != NIL) return r; }
            // falls to the existing rules (parts 11/12 etc.). If a
            // piece fails, returns NIL and the old behaviour
            // (divSpecial/quadrature) stays intact. No polynomial
            // expansion — not the prohibited by-parts rule (7/8).
            if (nd.a != NIL && (t[nd.a].op == Op::Add || t[nd.a].op == Op::Sub)) {
                const bool subN = t[nd.a].op == Op::Sub;
                Id r1 = antider(dv(t[nd.a].a, nd.b), depth + 1);
                if (r1 != NIL) {
                    Id r2 = antider(dv(t[nd.a].b, nd.b), depth + 1);
                    if (r2 != NIL) return subN ? sub(r1, r2) : add(r1, r2);
                }
            }
            return divSpecial(nd);
        }
        case Op::PowI: {
            double a, b;
            const Node bn = t[nd.a];
            // Precise mode (item 9, part 10): trigPow/lnPow and the generic
            // power rule use the slope in long double;
            // by default, the double path reproduces the old one.
            if (nd.n >= 2 && (bn.op == Op::Sin || bn.op == Op::Cos || bn.op == Op::Tan)) {
                if (kPrecise) { long double aL, bL; if (linL(bn.a, aL, bL) && aL != 0) return trigPowL(bn.op, bn.a, aL, nd.n); }
                else if (lin(bn.a, a, b) && a != 0) return trigPow(bn.op, bn.a, a, nd.n);
            }
            // Negative trig powers (integration — overnight
            // 11/12, part 7): sin(L)^-n, cos(L)^-n, tan(L)^-n,
            // n>=1 (csc, sec, cot and the reductions; n=1 uses the log
            // forms of part 5). Mirror of trigPow above.
            if (nd.n <= -1 && (bn.op == Op::Sin || bn.op == Op::Cos || bn.op == Op::Tan)) {
                if (kPrecise) { long double aL, bL; if (linL(bn.a, aL, bL) && aL != 0) return trigPowNegL(bn.op, bn.a, aL, -nd.n); }
                else if (lin(bn.a, a, b) && a != 0) return trigPowNeg(bn.op, bn.a, a, -nd.n);
            }
            if (nd.n >= 2 && bn.op == Op::Ln) {
                if (kPrecise) { long double aL, bL; if (linL(bn.a, aL, bL) && aL != 0) return lnPowL(bn.a, aL, nd.n); }
                else if (lin(bn.a, a, b) && a != 0) return lnPow(bn.a, a, nd.n);
            }
            // (1/sin)^n, (1/tan)^n, (tan/sin)^n etc. (round 345):
            // normalized trig quotient power.
            { Id r = kPrecise ? trigRatL(i) : trigRat(i); if (r != NIL) return r; }
            // cf*P(x)*x^m*F(L)^2 by double parts (round 350)
            { Id r = kPrecise ? invTrigSqPolyAntiderT<long double>(i) : invTrigSqPolyAntiderT<double>(i); if (r != NIL) return r; }
            // cf*P(x)*x^m*F(L)*Q^(h/2) by parts, F=asin/acos (round 351)
            { Id r = kPrecise ? invTrigSqrtPolyAntiderT<long double>(i) : invTrigSqrtPolyAntiderT<double>(i); if (r != NIL) return r; }
            // cf*P(x)*x^m*F(L)^r*Q^(h/2) double parts, r in {2,3} (round 361)
            { Id r = kPrecise ? invTrigPowSqrtPolyAntiderT<long double>(i) : invTrigPowSqrtPolyAntiderT<double>(i); if (r != NIL) return r; }
            // cf*P(x)*Q^(h/2), Q quadratic, h in {-1,-3,-5,-7} (round 358)
            { Id r = kPrecise ? polyInvSqrtQuadAntiderT<long double>(i) : polyInvSqrtQuadAntiderT<double>(i); if (r != NIL) return r; }
            { Id r = kPrecise ? evenRatSqrtQuadAntiderT<long double>(i) : evenRatSqrtQuadAntiderT<double>(i); if (r != NIL) return r; }
                { Id r = kPrecise ? distinctQuadEulerAntiderT<long double>(i) : distinctQuadEulerAntiderT<double>(i); if (r != NIL) return r; }
            // hyperbolic powers (round 359)
            { Id r = kPrecise ? hypPowAntiderL(i, depth) : hypPowAntider(i, depth); if (r != NIL) return r; }
            // cf*P(x)*exp(L1)*trig powers of L2 (round 360)
            { Id r = kPrecise ? polyExpTrigAntiderL(i, depth) : polyExpTrigAntider(i, depth); if (r != NIL) return r; }
            // rational in exp(h*x) (round 366)
            { Id r = kPrecise ? expRatAntiderT<long double>(i) : expRatAntiderT<double>(i); if (r != NIL) return r; }
            // rational in sin/cos/tan, Weierstrass (round 367)
            { Id rf472 = kPrecise ? tanFracPowAntiderT<long double>(i, depth) : tanFracPowAntiderT<double>(i, depth); if (rf472 != NIL) return rf472; } // fractional powers of R(tan L) (round 472)
            { Id rt = kPrecise ? tanRatAntiderT<long double>(i) : tanRatAntiderT<double>(i); if (rt != NIL) return rt; } // rational in tan(L) (round 380)
            // cf*P(sinh L,cosh L)*(alpha+beta sinh^2 L+gamma cosh^2 L)^(h/2) (round 381, after tanRat)
            { Id r = kPrecise ? hypQuadPowAntiderT<long double>(i) : hypQuadPowAntiderT<double>(i); if (r != NIL) return r; }
                { Id r = kPrecise ? trigWeierAntiderT<long double>(i) : trigWeierAntiderT<double>(i); if (r != NIL) return r; }
            // rational in x and (a*x+b)^(p/q) (round 368)
            { Id r = kPrecise ? fracPowRatAntiderT<long double>(i) : fracPowRatAntiderT<double>(i); if (r != NIL) return r; }
            // rational in x and ((a1*x+b1)/(a2*x+b2))^(1/q) (round 375)
            { Id r = kPrecise ? mobiusFracPowAntiderT<long double>(i) : mobiusFracPowAntiderT<double>(i); if (r != NIL) return r; }
            // rational in x and sqrt(Q), Euler substitution (round 376)
            { Id r = kPrecise ? eulerSqrtQuadAntiderT<long double>(i) : eulerSqrtQuadAntiderT<double>(i); if (r != NIL) return r; }
            { Id r5 = kPrecise ? sinCosFracPowAntiderT<long double>(i) : sinCosFracPowAntiderT<double>(i); if (r5 != NIL) return r5; } // cf*sin^A*cos^B, A+B even (round 377)
            // ((A+B*exp(kx))^(p/q))^n bare (round 372)
            { Id r = kPrecise ? expFracPowAntiderT<long double>(i) : expFracPowAntiderT<double>(i); if (r != NIL) return r; }
            if (nd.n != -1 && lin(nd.a, a, b) && a != 0) {
                if (kPrecise) { long double aL, bL; if (linL(nd.a, aL, bL) && aL != 0) return dv(ipw(nd.a, nd.n + 1), cst(aL * (long double)(nd.n + 1))); }
                return dv(ipw(nd.a, nd.n + 1), cst(a * (nd.n + 1)));
            }
            return NIL;
        }
        case Op::Pow: {
            // (A+B*exp(kx))^(p/q) bare (round 372)
            { Id r = kPrecise ? expFracPowAntiderT<long double>(i) : expFracPowAntiderT<double>(i); if (r != NIL) return r; }
            { Id r = kPrecise ? binomDiffAntiderT<long double>(i) : binomDiffAntiderT<double>(i); if (r != NIL) return r; }
            // cf*Q^(h/2) bare, Q quadratic, h in {3,5} (round 355)
            {
                Id r = kPrecise ? polySqrtQuadAntiderT<long double>(i) : polySqrtQuadAntiderT<double>(i);
                if (r != NIL) return r;
            }
            // cf*Q^(h/2) bare, Q quadratic, h in {-1,-3,-5,-7} (round 358)
            {
                Id r = kPrecise ? polyInvSqrtQuadAntiderT<long double>(i) : polyInvSqrtQuadAntiderT<double>(i);
                { Id r = kPrecise ? evenRatSqrtQuadAntiderT<long double>(i) : evenRatSqrtQuadAntiderT<double>(i); if (r != NIL) return r; }
                { Id r = kPrecise ? distinctQuadEulerAntiderT<long double>(i) : distinctQuadEulerAntiderT<double>(i); if (r != NIL) return r; }
                if (r != NIL) return r;
            }
            // cf*P(x)*exp(L1)*trig powers of L2 (round 360)
            {
                Id r = kPrecise ? polyExpTrigAntiderL(i, depth) : polyExpTrigAntider(i, depth);
                if (r != NIL) return r;
            }
            // rational in x and sqrt(Q), Euler substitution (round 376)
            { Id r = kPrecise ? eulerSqrtQuadAntiderT<long double>(i) : eulerSqrtQuadAntiderT<double>(i); if (r != NIL) return r; }
            { Id r5 = kPrecise ? sinCosFracPowAntiderT<long double>(i) : sinCosFracPowAntiderT<double>(i); if (r5 != NIL) return r5; } // cf*sin^A*cos^B, A+B even (round 377)
            double a, b;
            if (!t[nd.b].hasX && lin(nd.a, a, b) && a != 0) {
                const double ex = t[nd.b].v;
                if (ex != -1) {
                    if (kPrecise) { long double aL, bL; const long double exL = t[nd.b].v; if (linL(nd.a, aL, bL) && aL != 0) return dv(mk(Op::Pow, nd.a, cst(exL + 1.0L)), cst(aL * (exL + 1.0L))); }
                    return dv(mk(Op::Pow, nd.a, cst(ex + 1)), cst(a * (ex + 1)));
                }
            }
            return NIL;
        }
        case Op::Sin: case Op::Cos: case Op::Exp: case Op::Sinh: case Op::Cosh: case Op::Tanh:
        case Op::Ln: case Op::Atan: case Op::Sqrt: case Op::Erf: case Op::Erfi: case Op::Ei: case Op::Li:
        case Op::Si: case Op::Ci: case Op::Dilog: case Op::Clausen:
        case Op::FresnelC: case Op::FresnelS:
        case Op::Cbrt:
        case Op::Tan: case Op::Asin: case Op::Acos: case Op::Asinh: case Op::Acosh: case Op::Atanh:
        case Op::Log1p: case Op::Expm1: case Op::Abs: {
            // asin/acos/atan(sqrt((a*x+b)/(a*x+d))) (rounds 392-393)
            if (nd.op == Op::Asin || nd.op == Op::Acos || nd.op == Op::Atan) {
                Id r = kPrecise ? invTrigSqrtRatioAntiderT<long double>(i) : invTrigSqrtRatioAntiderT<double>(i);
                if (r != NIL) return r;
            }
            // sqrt/cbrt of a Moebius ratio (round 375)
            if (nd.op == Op::Sqrt || nd.op == Op::Cbrt) {
                Id r = kPrecise ? mobiusFracPowAntiderT<long double>(i) : mobiusFracPowAntiderT<double>(i);
                if (r != NIL) return r;
            }
            if (nd.op == Op::Sqrt) {
                Id r = kPrecise ? eulerSqrtQuadAntiderT<long double>(i) : eulerSqrtQuadAntiderT<double>(i);
                if (r != NIL) return r;
            }
            if (nd.op == Op::Sqrt || nd.op == Op::Cbrt) {
                Id r = kPrecise ? sinCosFracPowAntiderT<long double>(i) : sinCosFracPowAntiderT<double>(i);
                if (r != NIL) return r;
            }
            // sin/cos(ln(w)): substitution U = ln(w) (round 346)
            if ((nd.op == Op::Sin || nd.op == Op::Cos) && t[nd.a].op == Op::Ln) {
                Id r = kPrecise ? lnTrigAntiderT<long double>(nd.op, nd.a, 1.0L, 0)
                                : lnTrigAntiderT<double>(nd.op, nd.a, 1.0, 0);
                if (r != NIL) return r;
            }
            double a, b;
            if (!lin(nd.a, a, b) || a == 0) {
                if (nd.op == Op::Sqrt) return sqrtOfQuad(i, nd);
                if (nd.op == Op::Exp && mono(nd.a, c, k) && k == 2 && c < 0) {  // exp(-c x^2)
                    const double s = std::sqrt(-c);
                    const long double sL = std::sqrt(-(long double)c);
                    return mul(cstP(std::sqrt(std::numbers::pi) / (2 * s), std::sqrt(std::numbers::pi_v<long double>) / (2.0L * sL)), mk(Op::Erf, mul(cstP(s, sL), X)));
                }
                if (nd.op == Op::Exp && mono(nd.a, c, k) && k == 2 && c > 0) {  // exp(+c x^2)
                    const double s = std::sqrt(c);
                    const long double sL = std::sqrt((long double)c);
                    return mul(cstP(std::sqrt(std::numbers::pi) / (2 * s), std::sqrt(std::numbers::pi_v<long double>) / (2.0L * sL)), mk(Op::Erfi, mul(cstP(s, sL), X)));
                }
                // Round 926: exp of a numeric quadratic with a shift,
                // exp(c2 x^2 + c1 x + c0), c2 != 0, by completing the
                // square: c2 (x + c1/(2 c2))^2 + rem.  The mono cases
                // above are the unshifted subcase; a shifted numeric
                // Gaussian previously fell through to quadrature (and
                // a symbolic coefficient times one stayed an Int node,
                // since the factor split needs this antiderivative).
                // Domain: all real x; erf for c2 < 0, erfi for c2 > 0.
                // Coefficients are read in long double so precise mode
                // keeps its digits; the exp(rem) factor stays a node
                // so a large remainder does not fold to inf early.
                if (nd.op == Op::Exp) {
                    std::vector<long double> pc;
                    if (polyCoefL(nd.a, pc)) {
                        ptrim(pc);
                        if (pc.size() == 3 && pc[2] != 0) {
                            const long double c2 = pc[2], c1 = pc[1], c0 = pc[0];
                            const long double shift = c1 / (2.0L * c2);
                            const long double rem = c0 - c1 * c1 / (4.0L * c2);
                            const long double sL = std::sqrt(std::fabs(c2));
                            const double s = (double)sL;
                            const Id u = mul(cstP(s, sL), add(X, cstP((double)shift, shift)));
                            const Id coef = cstP(std::sqrt(std::numbers::pi) / (2 * s),
                                                 std::sqrt(std::numbers::pi_v<long double>) / (2.0L * sL));
                            const Id core = mul(coef, mk(c2 < 0 ? Op::Erf : Op::Erfi, u));
                            if (rem == 0) return core;
                            return mul(mk(Op::Exp, cstP((double)rem, rem)), core);
                        }
                    }
                }
                if (nd.op == Op::Ln) {  // ln|P|: d/dx ln|P| = P'/P, same formula as ln(P)
                    Id arg = t[nd.a].op == Op::Abs ? t[nd.a].a : nd.a;
                    double la, lb;
                    if (lin(arg, la, lb) && la != 0)  // ∫ln|a x+b| dx = ((a x+b)·ln|a x+b| − (a x+b))/a
                        return dv(sub(mul(arg, i), arg), cst(la));
                    // Precise mode (item 9, part 3): coefficients of P and
                    // rational remainder in long double.
                    if (kPrecise) {
                        std::vector<long double> pc;
                        if (polyCoefL(arg, pc)) {
                            ptrim(pc);
                            if (pc.size() == 3 && pc[2] != 0) {  // ∫ln|P₂| dx = x ln|P₂| − 2x − ∫(−b x−2c)/P₂ dx
                                const std::vector<long double> N{-2.0L * pc[0], -pc[1]}, D{pc[0], pc[1], pc[2]};
                                Id rem = ratIntegrateL(N, D);
                                if (rem != NIL) return sub(sub(mul(X, i), mul(cst(2.0), X)), rem);
                            }
                            if (pc.size() == 4 && pc[3] != 0) {  // ∫ln|P₃| dx = x ln|P₃| − 3x − ∫(−c₂x²−2c₁x−3c₀)/P₃ dx
                                const std::vector<long double> N{-3.0L * pc[0], -2.0L * pc[1], -pc[2]}, D{pc[0], pc[1], pc[2], pc[3]};
                                Id rem = ratIntegrateL(N, D);
                                if (rem != NIL) return sub(sub(mul(X, i), mul(cst(3.0), X)), rem);
                            }
                        }
                        return NIL;
                    }
                    std::vector<double> pc;
                    if (polyCoef(arg, pc)) {
                        ptrim(pc);
                        if (pc.size() == 3 && pc[2] != 0) {  // ∫ln|P₂| dx = x ln|P₂| − 2x − ∫(−b x−2c)/P₂ dx
                            const std::vector<double> N{-2.0 * pc[0], -pc[1]}, D{pc[0], pc[1], pc[2]};
                            Id rem = ratIntegrate(N, D);
                            if (rem != NIL) return sub(sub(mul(X, i), mul(cst(2.0), X)), rem);
                        }
                        if (pc.size() == 4 && pc[3] != 0) {  // ∫ln|P₃| dx = x ln|P₃| − 3x − ∫(−c₂x²−2c₁x−3c₀)/P₃ dx
                            const std::vector<double> N{-3.0 * pc[0], -2.0 * pc[1], -pc[2]}, D{pc[0], pc[1], pc[2], pc[3]};
                            Id rem = ratIntegrate(N, D);
                            if (rem != NIL) return sub(sub(mul(X, i), mul(cst(3.0), X)), rem);
                        }
                    }
                }
                if (nd.op == Op::Sin || nd.op == Op::Cos) {
                    // sin/cos(q), q perfect square of a linear: q = s*L^2,
                    // s = sign of c2, L = sqrt|c2| x + s*c1/(2 sqrt|c2|)
                    // (discriminant 0) -> Fresnel: ∫sin(L^2) dx =
                    // sqrt(pi/2)/a2 * S(sqrt(2/pi) L), ∫cos(L^2) dx likewise with C.
                    // Single term, no polynomial expansion — not the prohibited
                    // polynomial by-parts rule (rounds 7/8).
                    std::vector<double> pc;
                    if (polyCoef(nd.a, pc)) {
                        ptrim(pc);
                        if (pc.size() == 3 && pc[2] != 0) {
                            const double c2 = pc[2], c1 = pc[1], c0 = pc[0];
                            const double disc = c1 * c1 - 4.0 * c2 * c0;
                            const double scale = std::max({1.0, c1 * c1, 4.0 * std::fabs(c2 * c0)});
                            if (std::fabs(disc) <= 1e-12 * scale) {
                                const double sgn = c2 > 0 ? 1.0 : -1.0;
                                const double a2 = std::sqrt(std::fabs(c2));
                                const long double a2L = std::sqrt(std::fabs((long double)c2));
                                const long double sgnL = c2 > 0 ? 1.0L : -1.0L;
                                const Id L = add(mul(cstP(a2, a2L), X), cstP(sgn * c1 / (2.0 * a2), sgnL * (long double)c1 / (2.0L * a2L)));
                                const Id u = mul(cstP(std::sqrt(2.0 / std::numbers::pi), std::sqrt(2.0L / std::numbers::pi_v<long double>)), L);
                                const double cf = std::sqrt(std::numbers::pi / (2.0 * std::fabs(c2)));
                                const long double cfL = std::sqrt(std::numbers::pi_v<long double> / (2.0L * std::fabs((long double)c2)));
                                if (nd.op == Op::Sin)
                                    return mul(cstP(sgn * cf, sgnL * cfL), mk(Op::FresnelS, u));
                                return mul(cstP(cf, cfL), mk(Op::FresnelC, u));
                            }
                            // Round 928: general quadratic (disc != 0),
                            // q = c2 u^2 + R, u = x + c1/(2 c2),
                            // R = c0 - c1^2/(4 c2), P = |c2|, s = sign(c2):
                            // int sin(q) = sqrt(pi/(2P)) (sin R C(w u)
                            //                              + s cos R S(w u))
                            // int cos(q) = sqrt(pi/(2P)) (cos R C(w u)
                            //                              - s sin R S(w u))
                            // w = sqrt(2P/pi).  Without this, a symbolic
                            // prefactor times sin/cos of a numeric
                            // quadratic stayed an Int node.
                            {
                                const long double c2L = c2, c1L = c1, c0L = c0;
                                const long double PL = std::fabs(c2L);
                                const long double sL = c2 > 0 ? 1.0L : -1.0L;
                                const long double RL = c0L - c1L * c1L / (4.0L * c2L);
                                const Id centre = add(X, cstP(c1 / (2.0 * c2), c1L / (2.0L * c2L)));
                                const Id arg = mul(cstP(std::sqrt(2.0 * std::fabs(c2) / std::numbers::pi),
                                                        std::sqrt(2.0L * PL / std::numbers::pi_v<long double>)),
                                                   centre);
                                const Id coef = cstP(std::sqrt(std::numbers::pi / (2.0 * std::fabs(c2))),
                                                     std::sqrt(std::numbers::pi_v<long double> / (2.0L * PL)));
                                const Id fc = mk(Op::FresnelC, arg);
                                const Id fs = mk(Op::FresnelS, arg);
                                const Id sR = cstP((double)std::sin(RL), std::sin(RL));
                                const Id cR = cstP((double)std::cos(RL), std::cos(RL));
                                if (nd.op == Op::Sin) {
                                    const Id t2 = mul(cR, fs);
                                    return mul(coef, sL > 0 ? add(mul(sR, fc), t2)
                                                            : sub(mul(sR, fc), t2));
                                }
                                const Id t2 = mul(sR, fs);
                                return mul(coef, sL > 0 ? sub(mul(cR, fc), t2)
                                                        : add(mul(cR, fc), t2));
                            }
                        }
                    }
                }
                return NIL;
            }
            const Id L = nd.a;
            Id F;
            switch (nd.op) {
                case Op::Sin: F = ng(mk(Op::Cos, L)); break;
                case Op::Cos: F = mk(Op::Sin, L); break;
                case Op::Exp: F = i; break;
                case Op::Sinh: F = mk(Op::Cosh, L); break;
                case Op::Cosh: F = mk(Op::Sinh, L); break;
                case Op::Tanh: F = mk(Op::Ln, mk(Op::Cosh, L)); break;
                case Op::Ln: F = sub(mul(L, i), L); break;
                case Op::Atan:
                    F = sub(mul(L, i), dv(mk(Op::Ln, add(cst(1), ipw(L, 2))), cst(2)));
                    break;
                case Op::Sqrt: F = mul(cst(2.0 / 3.0), mk(Op::Pow, L, cst(1.5))); break;
                case Op::Erf:
                    F = add(mul(L, i), dv(mk(Op::Exp, ng(ipw(L, 2))), cstP(std::sqrt(std::numbers::pi), std::sqrt(std::numbers::pi_v<long double>))));
                    break;
                case Op::Erfi:  // ∫erfi(L) dx = (L*erfi(L) - e^{L^2}/sqrt(pi))/a
                    F = sub(mul(L, i), dv(mk(Op::Exp, ipw(L, 2)), cstP(std::sqrt(std::numbers::pi), std::sqrt(std::numbers::pi_v<long double>))));
                    break;
                case Op::Ei:  // ∫Ei(L) dx = (L*Ei(L) - e^L)/a
                    F = sub(mul(L, i), mk(Op::Exp, L));
                    break;
                case Op::Li:  // ∫li(L) dx = (L*li(L) - li(L^2))/a
                    F = sub(mul(L, i), mk(Op::Li, ipw(L, 2)));
                    break;
                case Op::Si:  // ∫Si(L) dx = (L*Si(L) + cos L)/a
                    F = add(mul(L, i), mk(Op::Cos, L));
                    break;
                case Op::Ci:  // ∫Ci(L) dx = (L*Ci(L) - sin L)/a
                    F = sub(mul(L, i), mk(Op::Sin, L));
                    break;
                case Op::Dilog:  // ∫Li2(L) dx = (L*Li2(L) + (L-1)*ln|1-L| - L)/a
                    F = sub(add(mul(L, i), mul(sub(L, cst(1)), lnAbs(sub(cst(1), L)))), L);
                    break;
                case Op::FresnelC:  // ∫C(L) dx = (L*C(L) - sin(pi L^2/2)/pi)/a
                    F = sub(mul(L, i), dv(mk(Op::Sin, mul(cst(std::numbers::pi / 2), ipw(L, 2))), cst(std::numbers::pi)));
                    break;
                case Op::FresnelS:  // ∫S(L) dx = (L*S(L) + cos(pi L^2/2)/pi)/a
                    F = add(mul(L, i), dv(mk(Op::Cos, mul(cst(std::numbers::pi / 2), ipw(L, 2))), cst(std::numbers::pi)));
                    break;
                // Op::Clausen: ∫Cl2(L) dx = -Cl3(L)/a (Cl3 does not exist) -> NIL (default)
                case Op::Cbrt: F = mul(cst(0.75), mul(L, i)); break;
                case Op::Tan: F = ng(lnAbs(mk(Op::Cos, L))); break;
                case Op::Asin: F = add(mul(L, i), mk(Op::Sqrt, sub(cst(1), ipw(L, 2)))); break;
                case Op::Acos: F = sub(mul(L, i), mk(Op::Sqrt, sub(cst(1), ipw(L, 2)))); break;
                case Op::Asinh: F = sub(mul(L, i), mk(Op::Sqrt, add(cst(1), ipw(L, 2)))); break;
                case Op::Acosh: F = sub(mul(L, i), mk(Op::Sqrt, sub(ipw(L, 2), cst(1)))); break;
                case Op::Atanh: F = add(mul(L, i), dv(mk(Op::Ln, sub(cst(1), ipw(L, 2))), cst(2))); break;
                case Op::Log1p: F = sub(mul(add(cst(1), L), i), L); break;
                case Op::Expm1: F = sub(mk(Op::Exp, L), L); break;
                case Op::Abs: F = mul(cst(0.5), mul(L, i)); break;
                default: return NIL;
            }
            return dv(F, cst(a));
        }
        case Op::Max: case Op::Min: {  // (a+b ± |a-b|)/2
            const Id sm = add(nd.a, nd.b), ab = mk(Op::Abs, sub(nd.a, nd.b));
            return antider(mul(cst(0.5), nd.op == Op::Max ? add(sm, ab) : sub(sm, ab)), depth + 1);
        }
        case Op::Int:
            if (nd.n >= 1 && t[nd.c].op == Op::Var && !t[nd.b].hasX)
                return mk(Op::Int, nd.a, nd.b, nd.c, nd.n + 1);
            return NIL;  // pint node (n < 0): no symbolic antider here
        default: return NIL;
    }
}
