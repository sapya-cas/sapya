// integrate_families_a.hpp -- inline definitions of struct Engine
// members declared in symbolic.hpp (split phase 2, round 525).
// Integration families: logarithms, inverse trig, quadratic roots,
// fractional powers. Included after the class body by symbolic.hpp;
// not a standalone header.

inline Id Engine::antiderMul(Node nd, int depth) {
    {   // nested constants: c1 * (c2 * f) * g ...  ->  (c1 c2) * ∫(f g)
        std::vector<Id> fs;
        flatten(nd.a, fs);
        flatten(nd.b, fs);
        Id kc = NIL, rest = NIL;
        for (Id f : fs) {
            if (noX(f)) kc = kc == NIL ? f : mul(kc, f);
            else rest = rest == NIL ? f : mul(rest, f);
        }
        if (kc != NIL && rest != NIL) {
            const Id r = antider(rest, depth + 1);
            return r == NIL ? NIL : mul(kc, r);
        }
    }
    if (!t[nd.a].hasX) { Id r = antider(nd.b, depth + 1); return r == NIL ? NIL : mul(nd.a, r); }
    if (!t[nd.b].hasX) { Id r = antider(nd.a, depth + 1); return r == NIL ? NIL : mul(r, nd.b); }
    // distributes over sum/subtraction; expands polynomial products (attempt: if it fails, falls through to the other rules)
    for (int side = 0; side < 2; ++side) {
        const Id s = side == 0 ? nd.a : nd.b, o = side == 0 ? nd.b : nd.a;
        const Node sn = t[s];
        if (sn.op == Op::Add || sn.op == Op::Sub) {
            const Id l = antider(side == 0 ? mul(sn.a, o) : mul(o, sn.a), depth + 1);
            if (l != NIL) {
                const Id r = antider(side == 0 ? mul(sn.b, o) : mul(o, sn.b), depth + 1);
                if (r != NIL) return sn.op == Op::Add ? add(l, r) : sub(l, r);
            }
        } else if (sn.op == Op::Mul || sn.op == Op::PowI) {
            // Precise mode (item 9, part 8): the polynomial expansion in
            // long double (monoL/polyCoefL/fromCoefL); by default, the
            // double path reproduces the old one exactly.
            if (kPrecise) {
                std::vector<long double> co;
                long double cc;
                int kk;
                if (!monoL(s, cc, kk) && polyCoefL(s, co)) {
                    const Id ex = fromCoefL(co, 0);
                    if (t[ex].op == Op::Add)
                        if (Id r = antider(side == 0 ? mul(ex, o) : mul(o, ex), depth + 1); r != NIL) return r;
                }
            } else {
                std::vector<double> co;
                double cc;
                int kk;
                if (!mono(s, cc, kk) && polyCoef(s, co)) {
                    const Id ex = fromCoef(co, 0);
                    if (t[ex].op == Op::Add)
                        if (Id r = antider(side == 0 ? mul(ex, o) : mul(o, ex), depth + 1); r != NIL) return r;
                }
            }
        }
    }
    // Precise mode (item 9, part 10): the trigonometric rules
    // use long double coefficients; by default, the double path
    // reproduces the old one exactly (bit-identical).
    if (Id r = kPrecise ? trigProductL(nd, depth) : trigProduct(nd, depth); r != NIL) return r;
    if (Id r = kPrecise ? expTrigProdL(nd, depth) : expTrigProd(nd, depth); r != NIL) return r;
    if (Id r = kPrecise ? expTrigL(nd, depth) : expTrig(nd, depth); r != NIL) return r;
    if (Id r = kPrecise ? trigPowMixL(nd, depth) : trigPowMix(nd, depth); r != NIL) return r;
    // ∫ k·L·atan(L) dx, L = a·x+b linear: compact form
    // k·((L²+1)·atan(L) − L)/(2a). Unlocks the 3rd antiderivative of ln(P₃)
    // (the L·atan(L) term of ∫atan(L) dx, L = (2x−1)/√3): the Div node of L
    // blocked distribution over sums and the by-parts rule only matches
    // P = c·x^k. Numeric guard: the form has O(L²) terms that cancel
    // with the other antiderivative terms; for large |L| (e.g. L = x+9
    // in int(ln(1+(x+9)^2),4)) the relative error reaches ~1e-12 (rounds
    // 7/8/12/14). Only use with |a|,|b| ≤ 2, where cancellation stays at
    // ~1 digit; otherwise keep quadrature, which is more accurate.
    // Not the forbidden polynomial by-parts rule (rounds 7/8): a single
    // term, no polynomial expansion.
    for (int side = 0; side < 2; ++side) {
        const Id f = side == 0 ? nd.a : nd.b, g = side == 0 ? nd.b : nd.a;
        const Node gn = t[g];
        // Precise mode (item 9, part 8): k and a in long double (linL);
        // if the precise attempt fails, fall to the double path below.
        if (kPrecise && gn.op == Op::Atan) {
            long double aL, bL, afL, bfL;
            if (linL(gn.a, aL, bL) && aL != 0 && linL(f, afL, bfL) && afL != 0) {
                if (std::abs(aL) <= 2 && std::abs(bL) <= 2) {
                    const long double kL = afL / aL;
                    if (bfL == kL * bL) {
                        const Id L = gn.a;
                        const Id num = sub(mul(add(ipw(L, 2), cst(1)), g), L);
                        return mul(cst(kL / (2 * aL)), num);
                    }
                }
            }
        }
        double a, b, af, bf;
        if (gn.op == Op::Atan && lin(gn.a, a, b) && a != 0 && lin(f, af, bf) && af != 0) {
            if (std::abs(a) > 2 || std::abs(b) > 2) continue;
            const double k = af / a;
            if (bf == k * b) {
                const Id L = gn.a;
                const Id num = sub(mul(add(ipw(L, 2), cst(1)), g), L);
                return mul(cst(k / (2 * a)), num);
            }
        }
    }
    // ∫ k·L·tan(L) dx and ∫ k·L·tanh(L) dx, L = a·x+b linear, f = k·L:
    // ∫L·tan L dL = -L·ln|cos L| + (1/2)Cl2(pi-2L) - L·ln 2 (unlocks
    // int(x*tan(x),1), table line) and ∫L·tanh L dL = -L²/2 +
    // L·ln(1+e^{2L}) + (1/2)Li2(-e^{2L}) (unlocks int(x*tanh(x),1)).
    // A single term each, no polynomial expansion — not the forbidden
    // polynomial by-parts rule (rounds 7/8).
    for (int side = 0; side < 2; ++side) {
        const Id f = side == 0 ? nd.a : nd.b, g = side == 0 ? nd.b : nd.a;
        const Node gn = t[g];
        // Precise mode (item 9, part 8): k and a in long double (linL);
        // if the precise attempt fails, fall to the double path below.
        if (kPrecise && (gn.op == Op::Tan || gn.op == Op::Tanh)) {
            long double aL, bL, afL, bfL;
            if (linL(gn.a, aL, bL) && aL != 0 && linL(f, afL, bfL) && afL != 0) {
                const long double kL = afL / aL;
                if (bfL == kL * bL) {
                    const Id L = gn.a;
                    if (gn.op == Op::Tan) {
                        const Id num = sub(add(ng(mul(L, lnAbs(mk(Op::Cos, L)))),
                                               mul(cst(0.5), mk(Op::Clausen, sub(cstP(std::numbers::pi, std::numbers::pi_v<long double>), mul(cst(2), L))))),
                                           mul(L, cstP(std::log(2.0), std::log(2.0L))));
                        return mul(cst(kL / aL), num);
                    }
                    const Id e2L = mk(Op::Exp, mul(cst(2), L));
                    const Id num = add(add(ng(mul(cst(0.5), ipw(L, 2))),
                                           mul(L, mk(Op::Ln, add(cst(1), e2L)))),
                                       mul(cst(0.5), mk(Op::Dilog, ng(e2L))));
                    return mul(cst(kL / aL), num);
                }
            }
        }
        double a, b, af, bf;
        if ((gn.op == Op::Tan || gn.op == Op::Tanh) && lin(gn.a, a, b) && a != 0 &&
            lin(f, af, bf) && af != 0) {
            const double k = af / a;
            if (bf == k * b) {
                const Id L = gn.a;
                if (gn.op == Op::Tan) {
                    const Id num = sub(add(ng(mul(L, lnAbs(mk(Op::Cos, L)))),
                                           mul(cst(0.5), mk(Op::Clausen, sub(cstP(std::numbers::pi, std::numbers::pi_v<long double>), mul(cst(2), L))))),
                                       mul(L, cstP(std::log(2.0), std::log(2.0L))));
                    return mul(cst(k / a), num);
                }
                const Id e2L = mk(Op::Exp, mul(cst(2), L));
                const Id num = add(add(ng(mul(cst(0.5), ipw(L, 2))),
                                       mul(L, mk(Op::Ln, add(cst(1), e2L)))),
                                   mul(cst(0.5), mk(Op::Dilog, ng(e2L))));
                return mul(cst(k / a), num);
            }
        }
    }
    // by parts: P = c x^k (k>=1). Precise mode (item 9, part 3):
    // the monomial coefficient comes in long double (monoL); c (double)
    // remains for branches using double coefficients (gaussMono).
    double c;
    long double cL = 0;
    int k;
    Id P = NIL, Q = NIL;
    if (kPrecise) {
        if (monoL(nd.a, cL, k)) { P = nd.a; Q = nd.b; }
        else if (monoL(nd.b, cL, k)) { P = nd.b; Q = nd.a; }
        c = (double)cL;
    } else {
        if (mono(nd.a, c, k)) { P = nd.a; Q = nd.b; }
        else if (mono(nd.b, c, k)) { P = nd.b; Q = nd.a; }
    }
    if (P != NIL) {
        if (isTrig(Q)) {
            const Id G = antider(Q, depth + 1);
            if (G != NIL) {
                const Id rest = antider(mul(diff(P), G), depth + 1);
                if (rest != NIL) return sub(mul(P, G), rest);
            }
        }
        const Node qn = t[Q];
        double a, b;
        if (qn.op == Op::Exp) {  // x^m exp(-s x^2)
            double ce;
            int ke;
            if (mono(qn.a, ce, ke) && ke == 2 && ce < 0) return mul(cst(c), gaussMono(k, -ce, Q));
        }
        // ln|a x+b|: unwrap the Abs (d/dx ln|a x+b| = a/(a x+b));
        // diff() would return (L/|L|·a)/|L|, which the rational integrator does not handle.
        Id linArg = qn.a;
        if (qn.op == Op::Ln && t[qn.a].op == Op::Abs) linArg = t[qn.a].a;
        // Precise mode (item 9, part 8): the monomial coefficient
        // (cL, from part 3) and the linear a (linL) in long double; if the
        // precise attempt fails, fall to the double path below.
        if (kPrecise && (qn.op == Op::Ln || qn.op == Op::Atan || qn.op == Op::Erf)) {
            long double aL, bL;
            if (linL(linArg, aL, bL) && aL != 0) {
                const Id G = mul(cst(cL / (k + 1)), ipw(X, k + 1));
                const Id dQ = (qn.op == Op::Ln && t[qn.a].op == Op::Abs) ? dv(cst(aL), linArg) : diff(Q);
                const Id rest = antider(mul(G, dQ), depth + 1);
                if (rest != NIL) return sub(mul(G, Q), rest);
            }
        }
        if ((qn.op == Op::Ln || qn.op == Op::Atan || qn.op == Op::Erf) && lin(linArg, a, b) && a != 0) {
            const Id G = mul(cst(c / (k + 1)), ipw(X, k + 1));
            const Id dQ = (qn.op == Op::Ln && t[qn.a].op == Op::Abs) ? dv(cst(a), linArg) : diff(Q);
            const Id rest = antider(mul(G, dQ), depth + 1);
            if (rest != NIL) return sub(mul(G, Q), rest);
        }
        // ln|P|, P a degree 2–3 polynomial: d/dx ln|P| = P'/P (rational,
        // denominator of degree ≤ 3, handled by ratIntegrate). Covers
        // ∫x^k·ln|P₃| dx, which the 2nd antiderivative of ln(P₃) requires.
        // Precise mode (item 9, part 3): P' in long double.
        if (qn.op == Op::Ln) {
            Id arg = t[qn.a].op == Op::Abs ? t[qn.a].a : qn.a;
            if (kPrecise) {
                std::vector<long double> pc;
                if (polyCoefL(arg, pc)) {
                    ptrim(pc);
                    if (pc.size() == 3 || pc.size() == 4) {  // degree 2 or 3
                        std::vector<long double> dp(pc.size() - 1);
                        for (std::size_t j = 0; j < dp.size(); ++j) dp[j] = pc[j + 1] * (j + 1);
                        int nz = 0, nzj = -1;
                        for (std::size_t j = 0; j < dp.size(); ++j)
                            if (dp[j] != 0) { ++nz; nzj = static_cast<int>(j); }
                        // P' ∝ x^k: substitution (substRule, below) gives the more
                        // compact form ((P·ln P − P)/a, a single ln); do not shadow it.
                        if (nz != 1 || nzj != k) {
                            const Id dQ = dv(fromCoefL(dp, 0), arg);
                            const Id G = mul(cst(cL / (k + 1)), ipw(X, k + 1));
                            const Id rest = antider(mul(G, dQ), depth + 1);
                            if (rest != NIL) return sub(mul(G, Q), rest);
                        }
                    }
                }
            }
            std::vector<double> pc;
            if (polyCoef(arg, pc)) {
                ptrim(pc);
                if (pc.size() == 3 || pc.size() == 4) {  // degree 2 or 3
                    std::vector<double> dp(pc.size() - 1);
                    for (std::size_t j = 0; j < dp.size(); ++j) dp[j] = pc[j + 1] * (j + 1);
                    int nz = 0, nzj = -1;
                    for (std::size_t j = 0; j < dp.size(); ++j)
                        if (dp[j] != 0) { ++nz; nzj = static_cast<int>(j); }
                    // P' ∝ x^k: substitution (substRule, below) gives the more
                    // compact form ((P·ln P − P)/a, a single ln); do not shadow it.
                    if (nz != 1 || nzj != k) {
                        const Id dQ = dv(fromCoef(dp, 0), arg);
                        const Id G = mul(cst(c / (k + 1)), ipw(X, k + 1));
                        const Id rest = antider(mul(G, dQ), depth + 1);
                        if (rest != NIL) return sub(mul(G, Q), rest);
                    }
                }
            }
        }
    }
    // Precise mode (item 9, part 8): binomial expansion and coefficients
    // in long double (linPowPolyL); by default, the double path.
    if (kPrecise) {
        if (Id r = linPowPolyL(nd.a, nd.b); r != NIL) return r;
        if (Id r = linPowPolyL(nd.b, nd.a); r != NIL) return r;
    } else {
        if (Id r = linPowPoly(nd.a, nd.b); r != NIL) return r;
        if (Id r = linPowPoly(nd.b, nd.a); r != NIL) return r;
    }
    // cf·x^m·ln(w)^k, w = d·x (round 343, part 6): at the end of
    // antiderMul, after all the old rules and before
    // substRule — does not shadow existing parts (k=1 included).
    if (kPrecise) { if (Id r = monoLnPowMulT<long double>(nd); r != NIL) return r; }
    else { if (Id r = monoLnPowMulT<double>(nd); r != NIL) return r; }
    return substRule(nd, depth);
}

// Round 353 (rank 3, general integration, part 16): substitution
// u = exp(Lb), Lb = a1*x+b1 linear, in cf*u^q/(A + B*u^p), p in {1,2},
// q in {0,1,2}: dx = du/(a1*u), so the integral is
// cf/a1 * int u^(q-1)/(A+B*u^p) du. The denominator is matched as
// affine in one Exp node W=exp(Lw) (affineInT); trying p=1,2 sets
// Lb=Lw/p. The numerator is parsed as cf*exp(Ln)^mE; q follows from
// Ln = (q/p)*Lw coefficient-wise. Closed forms (partial fractions):
//   p=1: q=0 -> (cf/(a1*A)) ln|u/(A+B u)|
//        q=1 -> (cf/(a1*B)) ln|A+B u|
//        q=2 -> cf*( u/(a1*B) - A/(a1*B^2) ln|A+B u| )
//   p=2: q=0 -> (cf/(a1*A)) (Lb - (1/2) ln|A+B u^2|)
//        q=1 -> cf/(a1*sign(A)*sqrt(|A*B|)) * atan(u*sqrt(B/A))   (A*B>0)
//               cf/(2*a1*sign(A)*sqrt(-A*B)) * ln|(1+w)/(1-w)|,
//                 w = u*sqrt(-B/A)                                (A*B<0)
//        q=2 -> (cf/(2*a1*B)) ln|A+B u^2|
// Covers 1/(1+exp(x)), exp(x)/(1+exp(x)), exp(x)/(-1+exp(2x))
// (p=2, q=1), 1/(-1+exp(2x)) (p=2, q=0), exp(2x)/(1+exp(x)) (p=1, q=2).
// Domain/branch: real forms as written (lnAbs of the original
// denominator, Lb for ln u since u>0); valid wherever the integrand
// is real and the denominator != 0; at a pole the form returns the
// difference of the antiderivative, as in the other rules. No
// polynomial expansion -- not the forbidden parts rule (rounds 7/8).
template <typename TT> inline Id Engine::expDivAntiderT(Id i) {
    const Node nd = t[i];
    if (nd.op != Op::Div || !t[nd.b].hasX) return NIL;
    // first Exp node W in the denominator
    Id W = NIL;
    std::function<void(Id)> findExp = [&](Id j) {
        if (W != NIL) return;
        const Node n = t[j];
        if (n.op == Op::Exp) { W = j; return; }
        if (n.op == Op::Const || n.op == Op::Var) return;
        findExp(n.a);
        if (W == NIL && n.b != NIL) findExp(n.b);
        if (W == NIL && n.c != NIL) findExp(n.c);
    };
    findExp(nd.b);
    if (W == NIL) return NIL;
    TT B, A;  // den = B*W + A
    if (!affineInT<TT>(nd.b, W, B, A) || B == 0 || A == 0) return NIL;
    TT aW, bW;
    if (!linT<TT>(t[W].a, aW, bW) || aW == 0) return NIL;
    // numerator: cf * E^mE, E an Exp node (or none)
    TT cf = TT(1);
    Id E = NIL;
    int mE = 0;
    std::function<bool(Id)> parseNum = [&](Id j) -> bool {
        const Node n = t[j];
        switch (n.op) {
            case Op::Const: cf *= static_cast<TT>(n.v); return cf != 0;
            case Op::Neg: cf = -cf; return parseNum(n.a);
            case Op::Mul: return parseNum(n.a) && parseNum(n.b);
            case Op::Div:
                if (t[n.b].hasX) return false;
                if (!parseNum(n.a)) return false;
                cf /= static_cast<TT>(t[n.b].v);
                return cf != 0;
            case Op::Exp:
                if (E == NIL) { E = j; mE += 1; return true; }
                if (E == j) { mE += 1; return true; }
                return false;
            case Op::PowI:
                if (n.n < 0 || t[n.a].op != Op::Exp) return false;
                if (E == NIL) { E = n.a; mE += n.n; return true; }
                if (E == n.a) { mE += n.n; return true; }
                return false;
            default: return false;
        }
    };
    if (!parseNum(nd.a) || cf == 0 || mE > 4) return NIL;
    TT an = TT(0), bn = TT(0);
    if (mE > 0 && !linT<TT>(t[E].a, an, bn)) return NIL;
    const Id denLn = lnAbs(nd.b);
    for (int p = 1; p <= 2; ++p) {
        const TT a1 = aW / TT(p), b1 = bW / TT(p);
        int q = 0;
        if (mE > 0) {
            // Ln = s*Lb (s integer >= 0): E^mE = exp(mE*s*Lb) = u^q
            const long double ratio = (long double)an / (long double)a1;
            const int s = (int)std::llround((double)ratio);
            if (s < 0) continue;
            if (fabsl(ratio - (long double)s) > 1e-12L) continue;
            const long double bwant = (long double)s * (long double)b1;
            if (fabsl((long double)bn - bwant) > 1e-12L * (1.0L + fabsl((long double)bn) + fabsl(bwant))) continue;
            q = mE * s;
            if (q > 2) continue;
        }
        if (!std::isfinite((double)(a1 * B)) || a1 == 0) continue;
        const Id Lb = linNodeT<TT>(a1, b1);
        const Id U = mk(Op::Exp, Lb);
        auto cstT = [&](TT v) { return cst((long double)v); };
        if (p == 1 && q == 0)
            return mul(cstT(cf / (a1 * A)), sub(Lb, denLn));
        if (p == 1 && q == 1)
            return mul(cstT(cf / (a1 * B)), denLn);
        if (p == 1 && q == 2)
            return mul(cstT(cf), sub(dv(U, cstT(a1 * B)), mul(cstT(A / (a1 * B * B)), denLn)));
        if (p == 2 && q == 0)
            return mul(cstT(cf / (a1 * A)), sub(Lb, mul(cstT(TT(0.5)), denLn)));
        if (p == 2 && q == 1) {
            // int du/(A+B u^2): atan if A*B>0, atanh (log form, valid
            // for all u) if A*B<0; sign(A) from 1/(A+B u^2) factoring.
            const TT sgnA = A > 0 ? TT(1) : TT(-1);
            auto sqT = [](TT v) { return (TT)std::sqrt((long double)v); };
            if (A * B > 0)
                return mul(cstT(cf / (a1 * sgnA * sqT(A * B))), mk(Op::Atan, mul(U, cstT(sqT(B / A)))));
            const Id w = mul(U, cstT(sqT(-B / A)));
            return mul(cstT(cf / (TT(2) * a1 * sgnA * sqT(-A * B))),
                       lnAbs(dv(add(cst(1), w), sub(cst(1), w))));
        }
        if (p == 2 && q == 2)
            return mul(cstT(cf / (TT(2) * a1 * B)), denLn);
    }
    return NIL;
}
// Round 342 (rank 3, general integration, part 5): substitution
// U = ln(w), w = c*x (c constant != 0), in cf / (x * G):
// dU/dx = 1/x, so the integral becomes cf * integral dU/G(U).
// Molds: G = (a + b*U)^k (k>=1 integer; k=1 -> log, k>=2 -> power)
// and G = a + b*U^2 (atan if b/a > 0, atanh if b/a < 0). Includes
// 1/(x*ln(x)), 1/(x*(1+ln(x)^2)), 1/(x*(2+3*ln(x))^3) from Timofeev.
template <typename TT> inline Id Engine::lnDivAntider(Id den, TT cf) {
    const Node dn = t[den];
    Id G = NIL;
    if (dn.op == Op::Mul) {
        if (t[dn.a].op == Op::Var) G = dn.b;
        else if (t[dn.b].op == Op::Var) G = dn.a;
    }
    if (G == NIL) return NIL;
    // locate the first Ln node (U) inside G
    std::function<Id(Id)> findLn = [&](Id i) -> Id {
        const Node n = t[i];
        if (n.op == Op::Ln) return i;
        if (n.op == Op::Add || n.op == Op::Sub || n.op == Op::Mul || n.op == Op::Div) {
            Id r = findLn(n.a);
            return r != NIL ? r : findLn(n.b);
        }
        if (n.op == Op::Neg || n.op == Op::PowI) return findLn(n.a);
        return NIL;
    };
    const Id U = findLn(G);
    if (U == NIL) return NIL;
    // w = c*x (c constant != 0) ensures dU/dx = 1/x
    {
        const Id w = t[U].a;
        const Node wn = t[w];
        bool ok = wn.op == Op::Var;
        if (!ok && wn.op == Op::Mul)
            ok = (t[wn.a].op == Op::Var && !t[wn.b].hasX && t[wn.b].v != 0) ||
                 (t[wn.b].op == Op::Var && !t[wn.a].hasX && t[wn.a].v != 0);
        if (!ok && wn.op == Op::Div)
            ok = t[wn.a].op == Op::Var && !t[wn.b].hasX && t[wn.b].v != 0;
        if (!ok) return NIL;
    }
    TT c1, c0;  // affineInT: var = c1*var + c0 (c1 = coefficient of U)
    // G = (c0 + c1*U)^k, k >= 2
    if (t[G].op == Op::PowI && t[G].n >= 2) {
        const Id base = t[G].a;
        if (affineInT<TT>(base, U, c1, c0) && c1 != 0) {
            const int k = t[G].n;
            return dv(cst(cf / (c1 * TT(1 - k))), ipw(base, k - 1));
        }
        return NIL;
    }
    // G = c0 + c1*U (includes G = U and G = ln(c*x) pure)
    if (affineInT<TT>(G, U, c1, c0) && c1 != 0)
        return mul(cst(cf / c1), lnAbs(G));
    // G = a + b*U^2, with the U^2 node located in G
    Id U2 = NIL;
    {
        std::function<void(Id)> findU2 = [&](Id i) {
            if (U2 != NIL) return;
            const Node n = t[i];
            if (n.op == Op::PowI && n.n == 2 && n.a == U) { U2 = i; return; }
            if (n.op == Op::Add || n.op == Op::Sub || n.op == Op::Mul || n.op == Op::Div) { findU2(n.a); findU2(n.b); }
            else if (n.op == Op::Neg) findU2(n.a);
        };
        findU2(G);
    }
    // G = c0 + c1*U^2 (affineInT in U2: c1 = coefficient of U^2)
    if (U2 == NIL || !affineInT<TT>(G, U2, c1, c0) || c0 == 0 || c1 == 0) return NIL;
    const TT s2 = c1 / c0;
    if (s2 > 0) {
        const TT s = std::sqrt(s2);
        return mul(cst(cf / (c0 * s)), mk(Op::Atan, mul(cst(s), U)));
    }
    const TT s = std::sqrt(-s2);
    return mul(cst(cf / (c0 * s)), mk(Op::Atanh, mul(cst(s), U)));
}
// Round 346 (rank 3, general integration, part 9): substitution
// U = ln(w), w = c*x, in cf/(x*sqrt(Q)) and cf/(x*U*sqrt(Q)) with
// Q = c0 + c1*U^2 (dx/x = dU). No U factor: cf*int dU/sqrt(Q) ->
// asinh (c0,c1>0), asin (c0>0>c1), acosh (c1>0>c0). With U factor:
// w = sqrt(Q) gives int dw/(w^2-c0) (c0>0) -> lnAbs form, or
// int dw/(w^2+|c0|) (c0<0<c1) -> atan. Covers the 6 Timofeev lines
// 1/(x*sqrt(a+-ln^2 x)) and 1/(x*ln(x)*sqrt(a+-ln^2 x)).
// Domain/branch: real forms as written; valid where Q > 0 (and
// U != 0 with the U factor); at poles the form returns the
// difference of the antiderivative, as in the other rules.
template <typename TT> inline Id Engine::lnSqrtDivAntider(Id den, TT cf) {
    // flatten den = x * (rest), rest = sqrt(Q) or ln(w)*sqrt(Q)
    std::vector<Id> facs;
    std::function<void(Id)> flat = [&](Id i) {
        if (t[i].op == Op::Mul) { flat(t[i].a); flat(t[i].b); }
        else facs.push_back(i);
    };
    flat(den);
    int nVar = 0;
    Id SQ = NIL, lFac = NIL;
    for (Id f : facs) {
        if (t[f].op == Op::Var) ++nVar;
        else if (t[f].op == Op::Sqrt && SQ == NIL) SQ = f;
        else if (t[f].op == Op::Ln && lFac == NIL) lFac = f;
        else return NIL;
    }
    if (nVar != 1 || SQ == NIL) return NIL;
    const Id Q = t[SQ].a;
    // U = Ln node inside Q (as PowI(U,2))
    Id U = NIL, U2 = NIL;
    {
        std::function<void(Id)> findU2 = [&](Id i) {
            if (U2 != NIL) return;
            const Node n = t[i];
            if (n.op == Op::PowI && n.n == 2 && t[n.a].op == Op::Ln) { U2 = i; U = n.a; return; }
            if (n.op == Op::Add || n.op == Op::Sub || n.op == Op::Mul || n.op == Op::Div) { findU2(n.a); findU2(n.b); }
            else if (n.op == Op::Neg) findU2(n.a);
        };
        findU2(Q);
    }
    if (U2 == NIL) return NIL;
    // w = c*x check on U = ln(w)
    {
        const Id w = t[U].a;
        const Node wn = t[w];
        bool ok = wn.op == Op::Var;
        if (!ok && wn.op == Op::Mul)
            ok = (t[wn.a].op == Op::Var && !t[wn.b].hasX && t[wn.b].v != 0) ||
                 (t[wn.b].op == Op::Var && !t[wn.a].hasX && t[wn.a].v != 0);
        if (!ok && wn.op == Op::Div)
            ok = t[wn.a].op == Op::Var && !t[wn.b].hasX && t[wn.b].v != 0;
        if (!ok) return NIL;
    }
    if (lFac != NIL && t[lFac].a != t[U].a) return NIL;
    TT c1, c0;
    if (!affineInT<TT>(Q, U2, c1, c0) || c1 == 0 || c0 == 0) return NIL;
    if (lFac == NIL) {
        if (c1 > 0 && c0 > 0)
            return mul(cst(cf / std::sqrt(c1)), mk(Op::Asinh, mul(cst(std::sqrt(c1 / c0)), U)));
        if (c1 < 0 && c0 > 0)
            return mul(cst(cf / std::sqrt(-c1)), mk(Op::Asin, mul(cst(std::sqrt(-c1 / c0)), U)));
        if (c1 > 0 && c0 < 0)
            // ln|U*sqrt(c1) + sqrt(Q)|: valid on both branches |U|>|c0/c1|^0.5
            // (acosh would NaN on the U<0 branch)
            return mul(cst(cf / std::sqrt(c1)),
                       lnAbs(add(mul(cst(std::sqrt(c1)), U), SQ)));
        return NIL;
    }
    if (c0 > 0) {
        const TT sq = std::sqrt(c0);
        return mul(cst(cf / (TT(2) * sq)),
                   lnAbs(dv(sub(cst(sq), SQ), add(cst(sq), SQ))));
    }
    if (c1 > 0 && c0 < 0) {
        const TT sq = std::sqrt(-c0);
        return mul(cst(cf / sq), mk(Op::Atan, dv(SQ, cst(sq))));
    }
    return NIL;
}
// Round 344 (rank 3, general integration, part 7): substitution
// u = sin^2(L) or cos^2(L) in cf*sin(2L)/(c0 + c1*u), L affine,
// 2L = A (the sine argument in the numerator). du/dx = +/-aL*sin(2L)
// (+ for sin^2, - for cos^2), so the integral is
// +/- cf/(aL*c1) * ln|c0 + c1*u|. Covers the Timofeev lines
// sin(2x)/(4 +/- 9 sin^2 x) and sin(2x)/(4 +/- 9 cos^2 x).
// Domain/branch: lnAbs of the denominator, as in lnDivAntider;
// valid wherever the denominator is nonzero and sin/cos are real.
template <typename TT> inline Id Engine::sin2DivAntider(Id num, Id den) {
    TT cf = TT(1);
    Id sinNode = NIL;
    const Node nn = t[num];
    if (nn.op == Op::Sin) sinNode = num;
    else if (nn.op == Op::Mul) {
        if (t[nn.a].op == Op::Sin && t[nn.b].op == Op::Const && !t[nn.b].hasX) { sinNode = nn.a; cf = static_cast<TT>(t[nn.b].v); }
        else if (t[nn.b].op == Op::Sin && t[nn.a].op == Op::Const && !t[nn.a].hasX) { sinNode = nn.b; cf = static_cast<TT>(t[nn.a].v); }
    }
    if (sinNode == NIL || cf == TT(0)) return NIL;
    TT aA, bA;
    if (!linT<TT>(t[sinNode].a, aA, bA) || aA == 0) return NIL;
    // find S = sin^2(L)/cos^2(L) in den with 2L == A (coefficient-wise)
    Id S = NIL;
    TT aL = TT(0), bL = TT(0);
    int sgn = 0;
    std::function<void(Id)> findS = [&](Id i) {
        if (S != NIL) return;
        const Node n = t[i];
        if (n.op == Op::PowI && n.n == 2 && (t[n.a].op == Op::Sin || t[n.a].op == Op::Cos)) {
            TT x1, x0;
            if (linT<TT>(t[n.a].a, x1, x0) && TT(2) * x1 == aA && TT(2) * x0 == bA) {
                S = i; aL = x1; bL = x0;
                sgn = t[n.a].op == Op::Sin ? 1 : -1;
            }
            return;
        }
        if (n.op == Op::Add || n.op == Op::Sub || n.op == Op::Mul || n.op == Op::Div) { findS(n.a); findS(n.b); }
        else if (n.op == Op::Neg) findS(n.a);
    };
    findS(den);
    if (S == NIL || aL == TT(0)) return NIL;
    TT c1, c0;
    if (!affineInT<TT>(den, S, c1, c0) || c1 == TT(0)) return NIL;
    return mul(cst(cf * TT(sgn) / (aL * c1)), lnAbs(den));
}
// Round 343 (rank 3, general integration, part 6): ∫ cf·x^m·ln(w)^k dx
// and ∫ P(ln w)/(c·x) dx, w = d·x (d constant != 0), U = ln(w).
// With x = w/d: ∫ cf·x^m·U^k dx = cf·d^{-(m+1)}·∫w^m·U^k dw and
// ∫w^m·(ln w)^k dw = w^{m+1}·Σ_{j=0}^k (−1)^j·(k)_j·(ln w)^{k−j}/(m+1)^{j+1}
// (m != −1); m = −1: ∫U^k/x dx = U^{k+1}/(k+1) (dx/x = dU).
// Unlocks x·ln²x, x²·ln²x, ln³x/x, ln²x/x^{5/2}, (2+3lnx)³/x from
// Timofeev and — via substRule with the existing lnPow rule — the
// ln(ln x)^k/x. Domain/branch: uses ln(w) as is (no lnAbs), so
// valid where ln(w) is real and x != 0 (w > 0 for fractional m); at
// poles the form returns the antiderivative difference, as in the other
// rules. Guard |m+1| >= 1/4 against alternating-sum cancellation
// as m approaches −1. Only called at the end of antiderMul and the
// Div case: shadows no existing rule (ln^1 stays in the old
// parts; ∫ln(L)^k dx alone is already lnPow).
template <typename TT> inline bool Engine::cxOfT(Id w, TT& d) const {
    const Node wn = t[w];
    if (wn.op == Op::Var) { d = TT(1); return true; }
    if (wn.op == Op::Neg) { if (cxOfT<TT>(wn.a, d)) { d = -d; return true; } return false; }
    if (wn.op == Op::Mul) {
        if (t[wn.a].op == Op::Var && !t[wn.b].hasX && t[wn.b].v != 0) { d = static_cast<TT>(t[wn.b].v); return true; }
        if (t[wn.b].op == Op::Var && !t[wn.a].hasX && t[wn.a].v != 0) { d = static_cast<TT>(t[wn.a].v); return true; }
    }
    if (wn.op == Op::Div && t[wn.a].op == Op::Var && !t[wn.b].hasX && t[wn.b].v != 0) {
        d = TT(1) / static_cast<TT>(t[wn.b].v); return true;
    }
    return false;
}
// Round 346 (rank 3, general integration, part 9): cf*x^m*sin/cos(U),
// U = ln(w), w = d*x, integer m in [0,12]. With x = w/d, dx = dw/d:
// int cf*x^m*cos(U) dx = cf*d^-(m+1)*w^(m+1)*((m+1)*cos U + sin U)/((m+1)^2+1)
// (sin: ((m+1)*sin U - cos U)/((m+1)^2+1)). Covers int(cos(ln(x)),1)
// and variants. Domain/branch: as written (w > 0 for real ln).
template <typename TT> inline Id Engine::lnTrigAntiderT(Op trigOp, Id U, TT cf, int m) {
    if (m < 0 || m > 12 || cf == 0) return NIL;
    const Id w = t[U].a;
    TT d;
    if (!cxOfT<TT>(w, d) || d == 0) return NIL;
    TT dpow = TT(1);  // d^(m+1)
    for (int j = 0; j < m + 1; ++j) dpow *= d;
    const TT mm = TT(m + 1);
    const TT coef = cf / (dpow * (mm * mm + TT(1)));
    const Id wm = ipw(w, m + 1);
    const Id sN = mk(Op::Sin, U), cN = mk(Op::Cos, U);
    Id inner;
    if (trigOp == Op::Cos)
        inner = add(mul(cst(mm), cN), sN);
    else
        inner = sub(mul(cst(mm), sN), cN);
    return mul(cst(coef), mul(wm, inner));
}
// parse cf*x^m*sin/cos(ln(w)) out of a Mul node (round 346)
template <typename TT> inline Id Engine::lnTrigMulT(Id i) {
    std::vector<Id> facs;
    std::function<void(Id)> flat = [&](Id f) {
        if (t[f].op == Op::Mul) { flat(t[f].a); flat(t[f].b); }
        else facs.push_back(f);
    };
    flat(i);
    TT cf = TT(1);
    int m = 0;
    bool haveM = false;
    Op trigOp = Op::Sin;
    Id U = NIL;
    for (Id f : facs) {
        const Node fn = t[f];
        if (!fn.hasX && fn.op == Op::Const) cf *= static_cast<TT>(fn.v);
        else if (fn.op == Op::Var && !haveM) { m = 1; haveM = true; }
        else if (fn.op == Op::PowI && fn.n >= 0 && t[fn.a].op == Op::Var && !haveM) { m = fn.n; haveM = true; }
        else if ((fn.op == Op::Sin || fn.op == Op::Cos) && t[fn.a].op == Op::Ln && U == NIL) { trigOp = fn.op; U = fn.a; }
        else return NIL;
    }
    if (U == NIL) return NIL;
    return lnTrigAntiderT<TT>(trigOp, U, cf, m);
}
// Round 347 (rank 3, general integration, part 10): P(x)*tan^2(L),
// P(x)*cot^2(L), P(x)*tanh^2(L), P(x)*coth^2(L) with P of degree <= 1
// (P = c0 + c1*x, c1 != 0) and L = a*x + b affine (a != 0). Parts on
// sec^2/csc^2/sech^2/csch^2: e.g. tan^2 = sec^2 - 1 gives
//   F = P*tan(L)/a + c1*ln|cos(L)|/a^2 - int(P) dx
// (cot^2: -P*cot(L)/a + c1*ln|sin(L)|/a^2 - int(P); tanh^2 = 1-sech^2:
// int(P) - P*tanh(L)/a + c1*ln(cosh(L))/a^2; coth^2 = 1+csch^2:
// int(P) - P*coth(L)/a + c1*ln|sinh(L)|/a^2). Degree >= 2 would need
// int(P'*tan(L)) (Clausen/log-sine), so it stays in quadrature.
// Domain/branch: lnAbs forms as written; valid wherever tan/tanh
// (resp. cot/coth) is real and finite. Covers the Timofeev lines
// x*tan(x)^2, x*tanh(x)^2, x*(1/tanh(x))^2.
template <typename TT> inline Id Engine::polySqTrigAntiderT(Id i) {
    std::vector<Id> facs;
    std::function<void(Id)> flat = [&](Id f) {
        if (t[f].op == Op::Mul) { flat(t[f].a); flat(t[f].b); }
        else facs.push_back(f);
    };
    flat(i);
    std::vector<TT> coef{TT(1)};
    Id trigF = NIL;
    int kind = 0;  // 1 tan^2, 2 cot^2, 3 tanh^2, 4 coth^2
    Id L = NIL;
    TT extraCf = TT(1);
    auto classify = [&](Id f) -> bool {
        const Node fn = t[f];
        if (fn.op == Op::PowI && fn.n == 2) {
            const Node bn = t[fn.a];
            if (bn.op == Op::Tan) { trigF = f; kind = 1; L = bn.a; return true; }
            if (bn.op == Op::Tanh) { trigF = f; kind = 3; L = bn.a; return true; }
            if (bn.op == Op::Div && !t[bn.a].hasX && t[bn.b].op == Op::Tan) {
                trigF = f; kind = 2; L = t[bn.b].a; extraCf *= static_cast<TT>(t[bn.a].v); return true;
            }
            if (bn.op == Op::Div && !t[bn.a].hasX && t[bn.b].op == Op::Tanh) {
                trigF = f; kind = 4; L = t[bn.b].a; extraCf *= static_cast<TT>(t[bn.a].v); return true;
            }
            return false;
        }
        if (fn.op == Op::PowI && fn.n == -2 && (t[fn.a].op == Op::Tan || t[fn.a].op == Op::Tanh)) {
            trigF = f; kind = t[fn.a].op == Op::Tan ? 2 : 4; L = t[fn.a].a; return true;
        }
        if (fn.op == Op::Div && !t[fn.a].hasX && t[fn.b].op == Op::PowI && t[fn.b].n == 2 &&
            (t[t[fn.b].a].op == Op::Tan || t[t[fn.b].a].op == Op::Tanh)) {
            trigF = f; kind = t[t[fn.b].a].op == Op::Tan ? 2 : 4; L = t[t[fn.b].a].a;
            extraCf *= static_cast<TT>(t[fn.a].v); return true;
        }
        return false;
    };
    for (Id f : facs) {
        if (f == trigF) continue;
        if (trigF == NIL && classify(f)) continue;
        std::vector<TT> pc;
        if (!polyCoefT<TT>(f, pc)) return NIL;
        std::vector<TT> nc(coef.size() + pc.size() - 1, TT(0));
        for (std::size_t j = 0; j < coef.size(); ++j)
            for (std::size_t k = 0; k < pc.size(); ++k) nc[j + k] += coef[j] * pc[k];
        coef = std::move(nc);
        if (coef.size() > 2) return NIL;
    }
    if (trigF == NIL || L == NIL || extraCf == 0) return NIL;
    const TT c0 = coef.size() > 0 ? coef[0] * extraCf : TT(0);
    const TT c1 = coef.size() > 1 ? coef[1] * extraCf : TT(0);
    if (c1 == 0) return NIL;  // pure tan^2/cot^2 etc.: existing rules
    TT a;
    TT b0;
    if (!linT<TT>(L, a, b0) || a == 0) return NIL;
    const std::vector<TT> cf2{c0, c1};
    const Id P = fromCoefT<TT>(cf2, 0);
    const Id iP = fromCoefT<TT>(cf2, 1);
    const Id aa = cst(static_cast<long double>(a));
    const Id a2 = cst(static_cast<long double>(a * a));
    const Id c1n = cst(static_cast<long double>(c1));
    if (kind == 1) {
        const Id term = dv(mul(P, mk(Op::Tan, L)), aa);
        const Id lg = mul(c1n, lnAbs(mk(Op::Cos, L)));
        return sub(add(term, dv(lg, a2)), iP);
    }
    if (kind == 2) {
        const Id cot = dv(mk(Op::Cos, L), mk(Op::Sin, L));
        const Id term = dv(mul(P, cot), aa);
        const Id lg = mul(c1n, lnAbs(mk(Op::Sin, L)));
        return sub(add(ng(term), dv(lg, a2)), iP);
    }
    if (kind == 3) {
        const Id term = dv(mul(P, mk(Op::Tanh, L)), aa);
        const Id lg = mul(c1n, mk(Op::Ln, mk(Op::Cosh, L)));
        return add(sub(iP, term), dv(lg, a2));
    }
    const Id coth = dv(mk(Op::Cosh, L), mk(Op::Sinh, L));
    const Id term = dv(mul(P, coth), aa);
    const Id lg = mul(c1n, lnAbs(mk(Op::Sinh, L)));
    return add(sub(iP, term), dv(lg, a2));
}
// Round 386 (integration, night 12/12, part 49): cf*ln(sin/cos(L))*
// sec^2(L) or csc^2(L), L = a*x+b affine (a != 0). Parts with
// d(tan L)/dx = a*sec^2(L), d(cot L)/dx = -a*csc^2(L):
//   sec^2*ln(cos L): (cf/a)*(tan L*ln(cos L) + tan L - L)
//   sec^2*ln(sin L): (cf/a)*(tan L*ln(sin L) - L)
//   csc^2*ln(sin L): (cf/a)*(-cot L*ln(sin L) - cot L - L)
//   csc^2*ln(cos L): (cf/a)*(-cot L*ln(cos L) - L)
// (the -tan^2+sec^2-1 / csc^2-cot^2-1 leftovers cancel exactly).
// Domain/branch: ln node kept as written (ln|.| if the input had
// it), valid wherever the integrand is real and finite; at poles
// returns the difference of the antiderivative, as in other rules.
// Covers the Timofeev line (1/cos(x))^2*ln(cos(x)).
template <typename TT> inline Id Engine::secCscSqLnTrigAntiderT(Id i) {
    TT cf = TT(1);
    int expSin = 0, expCos = 0, lnCount = 0;
    Op lnOp = Op::Sin;
    Id L = NIL;
    bool lnAbsIn = false;
    auto setL = [&](Id cand) -> bool {
        if (L == NIL) { L = cand; return true; }
        TT a1, b1, a2, b2;
        return linT<TT>(L, a1, b1) && linT<TT>(cand, a2, b2) && a1 == a2 && b1 == b2;
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        if (sgn == 0 || sgn > 8 || sgn < -8) return false;
        if (!fn.hasX) {
            if (fn.op == Op::Const && fn.v != 0) {
                cf *= static_cast<TT>(powl(fabsl(fn.v), (long double)sgn));
                if (fn.v < 0 && (sgn & 1)) cf = -cf;
                return cf != 0 && std::isfinite(static_cast<double>(cf));
            }
            return false;
        }
        switch (fn.op) {
            case Op::Neg: if (sgn & 1) cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::Ln: {
                if (sgn != 1 || lnCount != 0) return false;
                Id inner = fn.a;
                if (t[inner].op == Op::Abs) { lnAbsIn = true; inner = t[inner].a; }
                if (t[inner].op != Op::Sin && t[inner].op != Op::Cos) return false;
                lnOp = t[inner].op;
                lnCount = 1;
                return setL(t[inner].a);
            }
            case Op::Sin:
                expSin += sgn;
                return setL(fn.a);
            case Op::Cos:
                expCos += sgn;
                return setL(fn.a);
            case Op::PowI:
                // (1/cos(L))^2 and friends: recurse with multiplied
                // exponent (round 389 fix; the Timofeev spelling).
                return collect(fn.a, sgn * fn.n);
            default: return false;
        }
    };
    if (!collect(i, 1) || lnCount != 1 || cf == 0 || L == NIL) return NIL;
    const bool sec = (expCos == -2 && expSin == 0);
    const bool csc = (expSin == -2 && expCos == 0);
    if (!sec && !csc) return NIL;
    TT a, b0;
    if (!linT<TT>(L, a, b0) || a == 0) return NIL;
    const Id lnNode = lnAbsIn ? lnAbs(mk(lnOp, L)) : mk(Op::Ln, mk(lnOp, L));
    Id inner;
    if (sec) {
        const Id tanL = mk(Op::Tan, L);
        inner = sub(mul(tanL, lnNode), L);
        if (lnOp == Op::Cos) inner = add(inner, tanL);
    } else {
        const Id cotL = dv(mk(Op::Cos, L), mk(Op::Sin, L));
        inner = sub(ng(mul(cotL, lnNode)), L);
        if (lnOp == Op::Sin) inner = sub(inner, cotL);
    }
    return mul(cst(static_cast<long double>(cf / a)), inner);
}
// Round 394 (integration, night 12/12, part 57): cf*ratio(L)*ln(F(L))^k,
// L = a*x+b affine (a != 0), integer k, |k| <= 8, k != 0, where ratio
// is the logarithmic derivative of F up to sign: cot(L)*ln(sin L)^k,
// tan(L)*ln(cos L)^k, coth(L)*ln(sinh L)^k, tanh(L)*ln(cosh L)^k
// (tan/tanh nodes or sin/cos, sinh/cosh spellings). With u = ln(F(L)),
// du/dx = s*a*ratio (s = -1 only for tan/ln(cos)), so the integral is
// cf/(s*a*(k+1)) * u^(k+1), resp. cf/(s*a) * ln|u| for k = -1.
// Domain/branch: ln node kept as written (ln|.| if the input had it);
// valid wherever the integrand is real and finite. Covers the
// Timofeev line tanh(x)*ln(cosh(x)).
template <typename TT> inline Id Engine::lnDerivRatioAntiderT(Id i) {
    TT cf = TT(1);
    int eSin = 0, eCos = 0, eSinh = 0, eCosh = 0, lnCount = 0, k = 0;
    Op lnOp = Op::Sin;
    Id L = NIL;
    bool lnAbsIn = false;
    auto setL = [&](Id cand) -> bool {
        if (L == NIL) { L = cand; return true; }
        TT a1, b1, a2, b2;
        return linT<TT>(L, a1, b1) && linT<TT>(cand, a2, b2) && a1 == a2 && b1 == b2;
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        if (sgn == 0 || sgn > 8 || sgn < -8) return false;
        if (!fn.hasX) {
            if (fn.op == Op::Const && fn.v != 0) {
                cf *= static_cast<TT>(powl(fabsl(fn.v), (long double)sgn));
                if (fn.v < 0 && (sgn & 1)) cf = -cf;
                return cf != 0 && std::isfinite(static_cast<double>(cf));
            }
            return false;
        }
        switch (fn.op) {
            case Op::Neg: if (sgn & 1) cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::Ln: {
                if (lnCount != 0) return false;
                Id inner = fn.a;
                if (t[inner].op == Op::Abs) { lnAbsIn = true; inner = t[inner].a; }
                const Op io = t[inner].op;
                if (io != Op::Sin && io != Op::Cos && io != Op::Sinh && io != Op::Cosh) return false;
                lnOp = io; lnCount = 1; k = sgn;
                return setL(t[inner].a);
            }
            case Op::Sin: eSin += sgn; return setL(fn.a);
            case Op::Cos: eCos += sgn; return setL(fn.a);
            case Op::Sinh: eSinh += sgn; return setL(fn.a);
            case Op::Cosh: eCosh += sgn; return setL(fn.a);
            case Op::Tan: eSin += sgn; eCos -= sgn; return setL(fn.a);
            case Op::Tanh: eSinh += sgn; eCosh -= sgn; return setL(fn.a);
            case Op::PowI: return collect(fn.a, sgn * fn.n);
            default: return false;
        }
    };
    if (!collect(i, 1) || lnCount != 1 || k == 0 || cf == 0 || L == NIL) return NIL;
    int s = 0;
    if (lnOp == Op::Sin && eSin == -1 && eCos == 1 && eSinh == 0 && eCosh == 0) s = 1;
    else if (lnOp == Op::Cos && eSin == 1 && eCos == -1 && eSinh == 0 && eCosh == 0) s = -1;
    else if (lnOp == Op::Sinh && eSinh == -1 && eCosh == 1 && eSin == 0 && eCos == 0) s = 1;
    else if (lnOp == Op::Cosh && eSinh == 1 && eCosh == -1 && eSin == 0 && eCos == 0) s = 1;
    else return NIL;
    TT a, b0;
    if (!linT<TT>(L, a, b0) || a == 0) return NIL;
    const Id u = lnAbsIn ? lnAbs(mk(lnOp, L)) : mk(Op::Ln, mk(lnOp, L));
    if (k == -1) return mul(cst(static_cast<long double>(cf / (TT(s) * a))), lnAbs(u));
    const Id pw = (k + 1 == 1) ? u : mk(Op::PowI, u, 0, 0, k + 1);
    return mul(cst(static_cast<long double>(cf / (TT(s) * a * TT(k + 1)))), pw);
}
// Round 395 (integration, night 12/12, part 58): cf*G(L)^(2m+1)*ln(F(L))^k,
// L = a*x+b affine (a != 0), 0 <= m <= 4, 1 <= k <= 4, where (F,G) is a
// partner pair (sin,cos), (cos,sin), (sinh,cosh) or (cosh,sinh).
// With u = F(L): G^2 = c0 + c1*u^2 (1-u^2, 1-u^2, 1+u^2, u^2-1 resp.)
// and dx = s*du/(a*G) (s = -1 only for F=cos), so the integral is
// s*cf/a * int (c0+c1*u^2)^m * (ln u)^k du, a polynomial in u times
// (ln u)^k, integrated termwise by the finite parts formula
// int u^p (ln u)^k du = u^(p+1) * sum_j (-1)^j k!/(k-j)! (ln u)^(k-j)
// /(p+1)^(j+1). Domain/branch: ln node kept as written (ln|.| if the
// input had it); valid wherever the integrand is real and finite.
// Covers the Timofeev line cos(x)^3*ln(sin(x)).
template <typename TT> inline Id Engine::oddPowLnPartnerAntiderT(Id i) {
    TT cf = TT(1);
    int eSin = 0, eCos = 0, eSinh = 0, eCosh = 0, lnCount = 0, k = 0;
    Op lnOp = Op::Sin;
    Id L = NIL;
    bool lnAbsIn = false;
    auto setL = [&](Id cand) -> bool {
        if (L == NIL) { L = cand; return true; }
        TT a1, b1, a2, b2;
        return linT<TT>(L, a1, b1) && linT<TT>(cand, a2, b2) && a1 == a2 && b1 == b2;
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        if (sgn == 0 || sgn > 9 || sgn < -9) return false;
        if (!fn.hasX) {
            if (fn.op == Op::Const && fn.v != 0) {
                cf *= static_cast<TT>(powl(fabsl(fn.v), (long double)sgn));
                if (fn.v < 0 && (sgn & 1)) cf = -cf;
                return cf != 0 && std::isfinite(static_cast<double>(cf));
            }
            return false;
        }
        switch (fn.op) {
            case Op::Neg: if (sgn & 1) cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::Ln: {
                if (lnCount != 0) return false;
                Id inner = fn.a;
                if (t[inner].op == Op::Abs) { lnAbsIn = true; inner = t[inner].a; }
                const Op io = t[inner].op;
                if (io != Op::Sin && io != Op::Cos && io != Op::Sinh && io != Op::Cosh) return false;
                lnOp = io; lnCount = 1; k = sgn;
                return setL(t[inner].a);
            }
            case Op::Sin: eSin += sgn; return setL(fn.a);
            case Op::Cos: eCos += sgn; return setL(fn.a);
            case Op::Sinh: eSinh += sgn; return setL(fn.a);
            case Op::Cosh: eCosh += sgn; return setL(fn.a);
            case Op::PowI: return collect(fn.a, sgn * fn.n);
            default: return false;
        }
    };
    if (!collect(i, 1) || lnCount != 1 || k < 1 || k > 4 || cf == 0 || L == NIL) return NIL;
    int pw = 0, s = 1;
    TT c0 = TT(1), c1 = TT(-1);
    if (lnOp == Op::Sin && eSin == 0 && eSinh == 0 && eCosh == 0) pw = eCos;
    else if (lnOp == Op::Cos && eCos == 0 && eSinh == 0 && eCosh == 0) { pw = eSin; s = -1; }
    else if (lnOp == Op::Sinh && eSin == 0 && eCos == 0 && eSinh == 0) { pw = eCosh; c1 = TT(1); }
    else if (lnOp == Op::Cosh && eSin == 0 && eCos == 0 && eCosh == 0) { pw = eSinh; c0 = TT(-1); c1 = TT(1); }
    else return NIL;
    if (pw < 1 || pw > 9 || (pw & 1) == 0) return NIL;
    const int m = (pw - 1) / 2;
    TT a, b0;
    if (!linT<TT>(L, a, b0) || a == 0) return NIL;
    const Id u = mk(lnOp, L);
    const Id lnU = lnAbsIn ? lnAbs(u) : mk(Op::Ln, u);
    // coefficients of (c0 + c1*u^2)^m at even powers p = 2j
    Id total = NIL;
    TT binom = TT(1);
    for (int j = 0; j <= m; ++j) {
        if (j > 0) binom = binom * TT(m - j + 1) / TT(j);
        TT cj = binom;
        for (int e = 0; e < m - j; ++e) cj *= c0;
        for (int e = 0; e < j; ++e) cj *= c1;
        const int pp = 2 * j;
        TT fact = TT(1);
        for (int e = 2; e <= k; ++e) fact *= TT(e);
        for (int q = 0; q <= k; ++q) {
            // term j2 = k-q in the parts sum: (-1)^j2 k!/q! /(pp+1)^(j2+1)
            TT coef = cj * fact;
            for (int e = 2; e <= q; ++e) coef /= TT(e);
            for (int e = 0; e < k - q + 1; ++e) coef /= TT(pp + 1);
            if ((k - q) & 1) coef = -coef;
            Id term = ipw(u, pp + 1);
            if (q > 0) term = mul(term, ipw(lnU, q));
            term = mul(cst(static_cast<long double>(coef)), term);
            total = (total == NIL) ? term : add(total, term);
        }
    }
    return mul(cst(static_cast<long double>(TT(s) * cf / a)), total);
}
// Round 396 (integration, night 12/12, part 59): cf*ln(tan L)^k *
// sin(L)^p * cos(L)^q (resp. ln(tanh L)^k * sinh(L)^p * cosh(L)^q),
// L = a*x+b affine (a != 0), 1 <= k <= 4, p,q same parity,
// |p|,|q| <= 12, e = -(p+q)/2 - 1 in [0,5] (i.e. p+q <= -2).
// ln(cot L)/ln(coth L) spellings count with a sign (-1)^k.
// With t = tan L: sin^p cos^q = t^p (1+t^2)^(-(p+q)/2) exactly
// (same parity), dx = dt/(a(1+t^2)), so the integral is
// cf/a * int t^p (1+t^2)^e (ln t)^k dt, a Laurent polynomial times
// (ln t)^k, integrated termwise by the finite parts formula
// (monomial t^-1 gives (ln t)^(k+1)/(k+1)). Hyperbolic case:
// t = tanh L, dx = dt/(a(1-t^2)), (1-t^2)^e in place of (1+t^2)^e.
// Domain/branch: valid wherever the integrand is real and finite;
// the ln node is rebuilt as ln(tan L)/ln(tanh L) (ln|.| if the
// input had it), which for cot/coth inputs differs by the sign
// already folded into cf. Covers the Timofeev line
// ln(tan(x))/cos(x)^4.
template <typename TT> inline Id Engine::lnTanPowAntiderT(Id i) {
    TT cf = TT(1);
    int eSin = 0, eCos = 0, eSinh = 0, eCosh = 0, lnCount = 0, k = 0;
    int lnKind = 0; // 1 tan, 2 tanh
    Id L = NIL;
    bool lnAbsIn = false;
    auto setL = [&](Id cand) -> bool {
        if (L == NIL) { L = cand; return true; }
        TT a1, b1, a2, b2;
        return linT<TT>(L, a1, b1) && linT<TT>(cand, a2, b2) && a1 == a2 && b1 == b2;
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        if (sgn == 0 || sgn > 12 || sgn < -12) return false;
        if (!fn.hasX) {
            if (fn.op == Op::Const && fn.v != 0) {
                cf *= static_cast<TT>(powl(fabsl(fn.v), (long double)sgn));
                if (fn.v < 0 && (sgn & 1)) cf = -cf;
                return cf != 0 && std::isfinite(static_cast<double>(cf));
            }
            return false;
        }
        switch (fn.op) {
            case Op::Neg: if (sgn & 1) cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::Ln: {
                if (lnCount != 0 || sgn < 1 || sgn > 4) return false;
                Id inner = fn.a;
                if (t[inner].op == Op::Abs) { lnAbsIn = true; inner = t[inner].a; }
                const Node in = t[inner];
                int kind = 0, flip = 1;
                Id arg = NIL;
                if (in.op == Op::Tan) { kind = 1; arg = in.a; }
                else if (in.op == Op::Tanh) { kind = 2; arg = in.a; }
                else if (in.op == Op::Div && t[in.a].op == Op::Sin && t[in.b].op == Op::Cos) {
                    kind = 1; arg = t[in.a].a;
                    if (!setL(t[in.b].a)) return false;
                } else if (in.op == Op::Div && t[in.a].op == Op::Cos && t[in.b].op == Op::Sin) {
                    kind = 1; flip = -1; arg = t[in.a].a;
                    if (!setL(t[in.b].a)) return false;
                } else if (in.op == Op::Div && t[in.a].op == Op::Sinh && t[in.b].op == Op::Cosh) {
                    kind = 2; arg = t[in.a].a;
                    if (!setL(t[in.b].a)) return false;
                } else if (in.op == Op::Div && t[in.a].op == Op::Cosh && t[in.b].op == Op::Sinh) {
                    kind = 2; flip = -1; arg = t[in.a].a;
                    if (!setL(t[in.b].a)) return false;
                } else return false;
                lnKind = kind; lnCount = 1; k = sgn;
                if (flip < 0 && (k & 1)) cf = -cf;
                return setL(arg);
            }
            case Op::Sin: eSin += sgn; return setL(fn.a);
            case Op::Cos: eCos += sgn; return setL(fn.a);
            case Op::Sinh: eSinh += sgn; return setL(fn.a);
            case Op::Cosh: eCosh += sgn; return setL(fn.a);
            case Op::Tan: eSin += sgn; eCos -= sgn; return setL(fn.a);
            case Op::Tanh: eSinh += sgn; eCosh -= sgn; return setL(fn.a);
            case Op::PowI: return collect(fn.a, sgn * fn.n);
            default: return false;
        }
    };
    if (!collect(i, 1) || lnCount != 1 || cf == 0 || L == NIL) return NIL;
    int p = 0, q = 0;
    if (lnKind == 1 && eSinh == 0 && eCosh == 0) { p = eSin; q = eCos; }
    else if (lnKind == 2 && eSin == 0 && eCos == 0) { p = eSinh; q = eCosh; }
    else return NIL;
    if (p < -12 || p > 12 || q < -12 || q > 12) return NIL;
    if (((p - q) & 1) != 0) return NIL;
    const int e = -(p + q) / 2 - 1;
    if (e < 0 || e > 5) return NIL;
    TT a, b0;
    if (!linT<TT>(L, a, b0) || a == 0) return NIL;
    const Id tv = mk(lnKind == 1 ? Op::Tan : Op::Tanh, L);
    const Id lnT = lnAbsIn ? lnAbs(tv) : mk(Op::Ln, tv);
    TT fact = TT(1);
    for (int j = 2; j <= k; ++j) fact *= TT(j);
    Id total = NIL;
    TT binom = TT(1);
    for (int j = 0; j <= e; ++j) {
        if (j > 0) binom = binom * TT(e - j + 1) / TT(j);
        TT cj = binom;
        if (lnKind == 2 && (j & 1)) cj = -cj;
        const int r = p + 2 * j; // monomial t^r (ln t)^k
        if (r == -1) {
            const TT coef = cj / TT(k + 1);
            Id term = mul(cst(static_cast<long double>(coef)), ipw(lnT, k + 1));
            total = (total == NIL) ? term : add(total, term);
            continue;
        }
        for (int qq = 0; qq <= k; ++qq) {
            TT coef = cj * fact;
            for (int s2 = 2; s2 <= qq; ++s2) coef /= TT(s2);
            for (int s2 = 0; s2 < k - qq + 1; ++s2) coef /= TT(r + 1);
            if ((k - qq) & 1) coef = -coef;
            Id term = ipw(tv, r + 1);
            if (qq > 0) term = mul(term, ipw(lnT, qq));
            term = mul(cst(static_cast<long double>(coef)), term);
            total = (total == NIL) ? term : add(total, term);
        }
    }
    return mul(cst(static_cast<long double>(cf / a)), total);
}
// Round 397 (integration, night 12/12, part 60): cf*F(sqrt(Q))*P(x)/sqrt(Qd),
// Q quadratic or linear, Qd = mu*Q (mu > 0), P affine proportional to
// Q' (P = lambda*Q'; P absent means P = 1, so Q linear), F in
// {atan, asin, acos, atanh, asinh, acosh, ln, sin, cos, tan, sinh,
// cosh, tanh, exp}. With u = sqrt(Q), du = Q'/(2u) dx, the integral
// is 2*cf*lambda/sqrt(mu) * int F(u) du, each F integrated in closed
// form (u*F(u) plus the elementary correction in Q = u^2).
// Domain/branch: valid wherever the integrand is real and finite
// (Q >= 0 for the sqrt, plus F's own domain); ln|.| corrections
// extend each side separately, as in the other rules. Covers the
// Timofeev line atan(sqrt(1+x^2))*x/sqrt(1+x^2).
template <typename TT> inline Id Engine::funcSqrtQuadAntiderT(Id i) {
    TT cf = TT(1);
    Op fop = Op::Var;
    Id qNode = NIL, qdNode = NIL;
    bool lnAbsIn = false;
    std::vector<TT> pAcc = {TT(1)};
    auto isF = [](Op o) {
        return o == Op::Atan || o == Op::Asin || o == Op::Acos ||
               o == Op::Atanh || o == Op::Asinh || o == Op::Acosh ||
               o == Op::Ln || o == Op::Sin || o == Op::Cos ||
               o == Op::Tan || o == Op::Sinh || o == Op::Cosh ||
               o == Op::Tanh || o == Op::Exp;
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        if (sgn == 0 || sgn > 4 || sgn < -4) return false;
        if (!fn.hasX) {
            if (fn.op == Op::Const && fn.v != 0) {
                cf *= static_cast<TT>(powl(fabsl(fn.v), (long double)sgn));
                if (fn.v < 0 && (sgn & 1)) cf = -cf;
                return cf != 0 && std::isfinite(static_cast<double>(cf));
            }
            return false;
        }
        switch (fn.op) {
            case Op::Neg: if (sgn & 1) cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::PowI: return collect(fn.a, sgn * fn.n);
            case Op::Pow: {
                // (Qd)^(1/2) in the denominator only
                if (!t[fn.b].hasX && t[fn.b].op == Op::Const &&
                    fabsl(t[fn.b].v * (long double)sgn + 0.5L) < 1e-15L &&
                    qdNode == NIL) { qdNode = fn.a; return true; }
                return false;
            }
            case Op::Sqrt:
                if (sgn == -1 && qdNode == NIL) { qdNode = fn.a; return true; }
                return false;
            default: break;
        }
        if (isF(fn.op)) {
            if (sgn != 1 || fop != Op::Var) return false;
            Id arg = fn.a;
            if (fn.op == Op::Ln && t[arg].op == Op::Abs) { lnAbsIn = true; arg = t[arg].a; }
            if (t[arg].op == Op::Sqrt) qNode = t[arg].a;
            else if (t[arg].op == Op::Pow && !t[t[arg].b].hasX &&
                     t[t[arg].b].op == Op::Const &&
                     fabsl(t[t[arg].b].v - 0.5L) < 1e-15L) qNode = t[arg].a;
            else return false;
            fop = fn.op;
            return true;
        }
        if (sgn != 1) return false;
        std::vector<TT> pc;
        if (!polyCoefT<TT>(f, pc)) return false;
        ptrim(pc);
        if (pc.size() > 2) return false;
        std::vector<TT> r(pAcc.size() + pc.size() - 1, TT(0));
        for (std::size_t a2 = 0; a2 < pAcc.size(); ++a2)
            for (std::size_t b2 = 0; b2 < pc.size(); ++b2) r[a2 + b2] += pAcc[a2] * pc[b2];
        ptrim(r);
        if (r.size() > 2) return false;
        pAcc = r;
        return true;
    };
    if (!collect(i, 1) || fop == Op::Var || qNode == NIL || qdNode == NIL || cf == 0)
        return NIL;
    std::vector<TT> q, qd;
    if (!polyCoefT<TT>(qNode, q) || !polyCoefT<TT>(qdNode, qd)) return NIL;
    ptrim(q); ptrim(qd);
    if (q.size() < 2 || q.size() > 3 || qd.size() != q.size()) return NIL;
    TT qmax = TT(0);
    for (TT v : q) { if (std::abs(v) > TT(1e4)) return NIL; qmax = std::max(qmax, std::abs(v)); }
    if (qmax == 0) return NIL;
    // Qd = mu*Q, mu > 0
    std::size_t lead = q.size() - 1;
    if (q[lead] == 0) return NIL;
    const TT mu = qd[lead] / q[lead];
    if (mu <= 0 || !std::isfinite(static_cast<double>(mu))) return NIL;
    for (std::size_t k = 0; k < q.size(); ++k)
        if (std::abs(qd[k] - mu * q[k]) > TT(1e-12) * (TT(1) + std::abs(qd[k]))) return NIL;
    // P = lambda*Q', Q' coefficients [q1, 2*q2]
    const TT qp0 = q[1], qp1 = q.size() == 3 ? TT(2) * q[2] : TT(0);
    const TT p0 = pAcc[0], p1 = pAcc.size() == 2 ? pAcc[1] : TT(0);
    TT lambda;
    if (std::abs(qp1) >= std::abs(qp0) && qp1 != 0) lambda = p1 / qp1;
    else if (qp0 != 0) lambda = p0 / qp0;
    else return NIL;
    if (lambda == 0 || !std::isfinite(static_cast<double>(lambda))) return NIL;
    const TT tol = TT(1e-12) * (TT(1) + std::abs(p0) + std::abs(p1));
    if (std::abs(p0 - lambda * qp0) > tol || std::abs(p1 - lambda * qp1) > tol) return NIL;
    const Id u = mk(Op::Sqrt, qNode);
    const Id F = (fop == Op::Ln && lnAbsIn) ? lnAbs(u) : mk(fop, u);
    const Id onePlusQ = add(cst(1), qNode);
    const Id oneMinusQ = sub(cst(1), qNode);
    Id G = NIL;
    switch (fop) {
        case Op::Atan: G = sub(mul(u, F), mul(cst(0.5L), lnAbs(onePlusQ))); break;
        case Op::Asin: G = add(mul(u, F), mk(Op::Sqrt, oneMinusQ)); break;
        case Op::Acos: G = sub(mul(u, F), mk(Op::Sqrt, oneMinusQ)); break;
        case Op::Atanh: G = add(mul(u, F), mul(cst(0.5L), lnAbs(oneMinusQ))); break;
        case Op::Asinh: G = sub(mul(u, F), mk(Op::Sqrt, onePlusQ)); break;
        case Op::Acosh: G = sub(mul(u, F), mk(Op::Sqrt, sub(qNode, cst(1)))); break;
        case Op::Ln: G = sub(mul(u, F), u); break;
        case Op::Sin: G = ng(mk(Op::Cos, u)); break;
        case Op::Cos: G = mk(Op::Sin, u); break;
        case Op::Tan: G = ng(lnAbs(mk(Op::Cos, u))); break;
        case Op::Sinh: G = mk(Op::Cosh, u); break;
        case Op::Cosh: G = mk(Op::Sinh, u); break;
        case Op::Tanh: G = mk(Op::Ln, mk(Op::Cosh, u)); break;
        case Op::Exp: G = mk(Op::Exp, u); break;
        default: return NIL;
    }
    const TT scale = TT(2) * cf * lambda / std::sqrt(mu);
    return mul(cst(static_cast<long double>(scale)), G);
}
// Round 398 (integration, night 12/12, part 61): cf*sin(L)^S*cos(L)^C*
// (A+B*T(L)^n)^(p/q), T = cos (S odd, u = cos L) or T = sin (C odd,
// u = sin L), L = a*x+b affine; hyperbolic mirror with sinh/cosh.
// The odd partner power gives (1-u^2)^r (resp. (u^2-1)^r / (u^2+1)^r),
// leaving sum_j c_j * int u^(M+2j) (A+B*u^n)^(p/q) du with M = C
// (resp. S). Chebyshev case 1 only: (M+2j+1)/n = s_j integer for
// every j, and w = (A+B*u^n)^(1/q) turns each term into
// c_j*(q/(n*B)) * w^(p+q-1) * ((w^q-A)/B)^(s_j-1) dw, rational in w,
// finished by ratIntegrateT and substX. Base cos(2L)/cosh(2L) reads
// as -1+2*cos(L)^2 (resp. cosh). Covers the Timofeev lines
// (1+2cos^9)^(5/6)*tan, sin^9*cot/(2-5sin^3)^(4/3),
// cos^4*cos(2x)^(2/3)*tan, sin^6*tan/cos(2x)^(3/4).
// Domain/branch: valid wherever the integrand is real and finite
// (fractional power of the base as the engine evaluates it); log
// poles at u = 0 are genuine when s_j = 0 (tan/cot factor).
template <typename TT> inline Id Engine::trigPowFracPowAntiderT(Id i) {
    TT cf = TT(1);
    int eSin = 0, eCos = 0, eSinh = 0, eCosh = 0;
    bool haveL = false;
    TT aL = TT(0), bL = TT(0);
    auto setLin = [&](TT a, TT b) -> bool {
        if (!haveL) { haveL = true; aL = a; bL = b; return true; }
        return a == aL && b == bL;
    };
    std::function<bool(Id, long double&)> constEval =
        [&](Id f, long double& out) -> bool {
        const Node fn = t[f];
        if (fn.hasX) return false;
        long double u = 0, v = 0;
        switch (fn.op) {
            case Op::Const: out = fn.v; return true;
            case Op::Neg: if (!constEval(fn.a, u)) return false; out = -u; return true;
            case Op::Add: if (!constEval(fn.a, u) || !constEval(fn.b, v)) return false; out = u + v; return true;
            case Op::Sub: if (!constEval(fn.a, u) || !constEval(fn.b, v)) return false; out = u - v; return true;
            case Op::Mul: if (!constEval(fn.a, u) || !constEval(fn.b, v)) return false; out = u * v; return true;
            case Op::Div: if (!constEval(fn.a, u) || !constEval(fn.b, v) || v == 0) return false; out = u / v; return true;
            case Op::PowI: if (!constEval(fn.a, u)) return false; out = powl(u, (long double)fn.n); return true;
            case Op::Pow: if (!constEval(fn.a, u) || !constEval(fn.b, v)) return false; out = powl(u, v); return true;
            default: return false;
        }
    };
    // fractional-power atom data
    int fracCount = 0, pExp = 0, qExp = 1, nPow = 0;
    TT baseA = TT(0), baseB = TT(0);
    Op baseTrig = Op::Var;
    Id baseNode = NIL;
    std::function<bool(Id, TT&, Op&, int&, TT&, TT&)> parseTrigTerm =
        [&](Id f, TT& coef, Op& trig, int& nn, TT& la, TT& lb) -> bool {
        const Node fn = t[f];
        coef = TT(1);
        if (fn.op == Op::Mul) {
            long double cv;
            if (constEval(fn.a, cv)) { coef = TT(cv); return parseTrigTerm(fn.b, coef, trig, nn, la, lb) && (coef *= TT(cv), true); }
            if (constEval(fn.b, cv)) { TT c2; if (!parseTrigTerm(fn.a, c2, trig, nn, la, lb)) return false; coef = c2 * TT(cv); return true; }
            return false;
        }
        if (fn.op == Op::Div) {
            long double cv;
            if (!constEval(fn.b, cv) || cv == 0) return false;
            TT c2; if (!parseTrigTerm(fn.a, c2, trig, nn, la, lb)) return false;
            coef = c2 / TT(cv); return true;
        }
        if (fn.op == Op::Neg) { TT c2; if (!parseTrigTerm(fn.a, c2, trig, nn, la, lb)) return false; coef = -c2; return true; }
        Id trigNode = f; nn = 1;
        if (fn.op == Op::PowI) { trigNode = fn.a; nn = fn.n; }
        const Node tn = t[trigNode];
        if (tn.op != Op::Sin && tn.op != Op::Cos && tn.op != Op::Sinh && tn.op != Op::Cosh)
            return false;
        if (nn < 1 || nn > 12) return false;
        trig = tn.op;
        return linT<TT>(tn.a, la, lb);
    };
    std::function<bool(Id, TT, TT&, bool&)> parseBase =
        [&](Id f, TT sgnB, TT& Aout, bool& haveTrig) -> bool {
        const Node fn = t[f];
        long double cv;
        if (constEval(f, cv)) { Aout += sgnB * TT(cv); return true; }
        if (fn.op == Op::Add) return parseBase(fn.a, sgnB, Aout, haveTrig) && parseBase(fn.b, sgnB, Aout, haveTrig);
        if (fn.op == Op::Sub) return parseBase(fn.a, sgnB, Aout, haveTrig) && parseBase(fn.b, -sgnB, Aout, haveTrig);
        if (fn.op == Op::Neg) return parseBase(fn.a, -sgnB, Aout, haveTrig);
        if ((fn.op == Op::Cos || fn.op == Op::Cosh)) {
            TT la, lb;
            if (linT<TT>(fn.a, la, lb) && la != 0) {
                // cos(2L) = -1 + 2cos(L)^2, cosh(2L) = -1 + 2cosh(L)^2;
                // only taken when no A+B*T^n reading applies (bare atom)
                if (haveTrig) return false;
                haveTrig = true;
                baseTrig = fn.op; nPow = 2;
                baseB = sgnB * TT(2); Aout += sgnB * TT(-1);
                return setLin(la / TT(2), lb / TT(2));
            }
            return false;
        }
        TT coef; Op trig; int nn; TT la, lb;
        if (!parseTrigTerm(f, coef, trig, nn, la, lb)) return false;
        if (haveTrig) return false;
        haveTrig = true;
        baseTrig = trig; nPow = nn; baseB = sgnB * coef;
        return setLin(la, lb);
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        if (sgn == 0 || sgn > 16 || sgn < -16) return false;
        if (!fn.hasX) {
            long double cv;
            if (!constEval(f, cv) || cv == 0) return false;
            cf *= static_cast<TT>(powl(fabsl(cv), (long double)sgn));
            if (cv < 0 && (sgn & 1)) cf = -cf;
            return cf != 0 && std::isfinite(static_cast<double>(cf));
        }
        switch (fn.op) {
            case Op::Neg: if (sgn & 1) cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::PowI: return collect(fn.a, sgn * fn.n);
            case Op::Sin: case Op::Cos: case Op::Sinh: case Op::Cosh: {
                TT la, lb;
                if (!linT<TT>(fn.a, la, lb) || !setLin(la, lb)) return false;
                if (fn.op == Op::Sin) eSin += sgn;
                else if (fn.op == Op::Cos) eCos += sgn;
                else if (fn.op == Op::Sinh) eSinh += sgn;
                else eCosh += sgn;
                return true;
            }
            case Op::Tan: case Op::Tanh: {
                TT la, lb;
                if (!linT<TT>(fn.a, la, lb) || !setLin(la, lb)) return false;
                if (fn.op == Op::Tan) { eSin += sgn; eCos -= sgn; }
                else { eSinh += sgn; eCosh -= sgn; }
                return true;
            }
            case Op::Pow: case Op::Sqrt: {
                if (fracCount != 0) return false;
                long double ev;
                if (fn.op == Op::Sqrt) ev = 0.5L;
                else if (!t[fn.b].hasX && constEval(fn.b, ev)) { }
                else return false;
                const long double e = ev * (long double)sgn;
                int pp = 0, qq = 0;
                for (int cand = 2; cand <= 8; ++cand) {
                    long double pr = e * (long double)cand;
                    long long pi = llround(pr);
                    if (pi != 0 && fabsl(pr - (long double)pi) < 1e-12L) {
                        pp = (int)pi; qq = cand; break;
                    }
                }
                if (qq == 0 || pp < -16 || pp > 16) return false;
                int g = std::gcd(pp < 0 ? -pp : pp, qq);
                if (g != 1) return false;
                TT A = TT(0); bool haveTrig = false;
                if (!parseBase(fn.a, TT(1), A, haveTrig) || !haveTrig) return false;
                if (A == 0 || baseB == 0) return false;
                if (std::abs(A) > TT(1e4) || std::abs(baseB) > TT(1e4)) return false;
                fracCount = 1; pExp = pp; qExp = qq; baseA = A; baseNode = fn.a;
                return true;
            }
            default: return false;
        }
    };
    if (!collect(i, 1) || fracCount != 1 || cf == 0 || !haveL || aL == 0)
        return NIL;
    const bool hyp = (baseTrig == Op::Sinh || baseTrig == Op::Cosh);
    if (hyp && (eSin != 0 || eCos != 0)) return NIL;
    if (!hyp && (eSinh != 0 || eCosh != 0)) return NIL;
    int S = hyp ? eSinh : eSin, C = hyp ? eCosh : eCos;
    if (S < -16 || S > 16 || C < -16 || C > 16) return NIL;
    // u = cos/cosh when base is cos/cosh (partner S odd), else u = sin/sinh
    const bool uIsCos = (baseTrig == Op::Cos || baseTrig == Op::Cosh);
    const int partner = uIsCos ? S : C;
    const int M = uIsCos ? C : S;
    if ((partner & 1) == 0) return NIL;
    const int r = (partner - 1) / 2;
    if (r < 0 || r > 5) return NIL;
    // expansion of (1-u^2)^r / (u^2-1)^r / (u^2+1)^r in u^2
    std::vector<TT> totN = {TT(0)}, totD = {TT(1)};
    TT binom = TT(1);
    for (int j = 0; j <= r; ++j) {
        if (j > 0) binom = binom * TT(r - j + 1) / TT(j);
        TT cj = binom;
        if (!hyp && (j & 1)) cj = -cj;              // (1-u^2)^r
        if (hyp && uIsCos && ((r - j) & 1)) cj = -cj; // (u^2-1)^r
        const int Mj = M + 2 * j;
        if ((Mj + 1) % nPow != 0) return NIL;
        const int s = (Mj + 1) / nPow;
        if (s < -2 || s > 8) return NIL;
        // term = cj*(q/(n*B)) * w^(p+q-1) * ((w^q-A)/B)^(s-1)
        std::vector<TT> num = {cj * TT(qExp) / (TT(nPow) * baseB)};
        std::vector<TT> den = {TT(1)};
        std::vector<TT> wqA(qExp + 1, TT(0));
        wqA[0] = -baseA; wqA[qExp] = TT(1);
        if (s >= 1) {
            for (int e2 = 0; e2 < s - 1; ++e2) num = pmul(num, wqA);
            TT bpow = TT(1);
            for (int e2 = 0; e2 < s - 1; ++e2) bpow *= baseB;
            for (TT& v : num) v /= bpow;
        } else {
            for (int e2 = 0; e2 < 1 - s; ++e2) den = pmul(den, wqA);
            TT bpow = TT(1);
            for (int e2 = 0; e2 < 1 - s; ++e2) bpow *= baseB;
            for (TT& v : num) v *= bpow;
        }
        const int wshift = pExp + qExp - 1;
        if (wshift >= 0) num.insert(num.begin(), wshift, TT(0));
        else den.insert(den.begin(), -wshift, TT(0));
        if (num.size() > 31 || den.size() > 19) return NIL;
        totN = paddsub(pmul(totN, den), pmul(num, totD), TT(1));
        totD = pmul(totD, den);
        ptrim(totN); ptrim(totD);
        if (totN.size() > 31 || totD.size() > 19) return NIL;
    }
    if (pzero(totN)) return NIL;
    const Id G = ratIntegrateT<TT>(totN, totD);
    if (G == NIL) return NIL;
    const Id wNode = mk(Op::Pow, baseNode, cst(1.0L / (long double)qExp));
    std::unordered_map<Id, Id> memo;
    const Id R = substX(G, wNode, memo);
    if (R == NIL) return NIL;
    const TT scale = cf * ((uIsCos && !hyp) ? TT(-1) : TT(1)) / aL;
    return mul(cst(static_cast<long double>(scale)), R);
}

// Round 399 (integration, night 12/12, part 62): cf*P(x)/D(L),
// L = a*x+b affine (a != 0), deg P >= 1, D one of
//   c*(cosh L +/- sinh L) = c*exp(+/-L)   (deg P <= 6: P*exp, by
//     the finite Q' + k*Q = P coefficient solve),
//   c*(1 +/- cosh L), c*(1 +/- cos L)     (deg P = 1: with u = L,
//     P = alpha*u + beta and tanh/coth/tan/cot(u/2) as the
//     derivative kernel, parts leaves only ln cosh/sinh/cos/sin(u/2)).
// Constant P already closed before; the missing piece was the x
// term, which also unblocks numerator splitting of
// (x+sinh+cosh)/(cosh-sinh) and (x+sinh+cosh)/(1+cosh) (Timofeev).
// Domain/branch: valid wherever the integrand is real and finite;
// ln|.| half-angle terms extend each side separately, as in the
// other rules. x/cosh, x/sinh, x/(1+sinh) stay out (non-elementary
// / dilog), as does deg P >= 2 over 1 +/- cosh/cos.
template <typename TT> inline Id Engine::polyHypTrigDenAntiderT(Id i) {
    TT cf = TT(1);
    std::vector<TT> pAcc = {TT(1)};
    Id denNode = NIL;
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        if (!fn.hasX) {
            if (fn.op != Op::Const || fn.v == 0) return false;
            const TT v = static_cast<TT>(fn.v);
            cf *= (sgn > 0) ? v : TT(1) / v;
            return cf != 0 && std::isfinite(static_cast<double>(cf));
        }
        switch (fn.op) {
            case Op::Neg: cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::PowI:
                if (fn.n == 1) return collect(fn.a, sgn);
                if (fn.n == -1) return collect(fn.a, -sgn);
                break;
            default: break;
        }
        if (sgn < 0) {
            if (denNode != NIL) return false;
            denNode = f;
            return true;
        }
        std::vector<TT> pc;
        if (!polyCoefT<TT>(f, pc)) return false;
        ptrim(pc);
        std::vector<TT> r(pAcc.size() + pc.size() - 1, TT(0));
        for (std::size_t u = 0; u < pAcc.size(); ++u)
            for (std::size_t v = 0; v < pc.size(); ++v) r[u + v] += pAcc[u] * pc[v];
        ptrim(r);
        if (r.size() > 7) return false;
        pAcc = r;
        return true;
    };
    if (!collect(i, 1) || denNode == NIL || cf == 0) return NIL;
    ptrim(pAcc);
    if (pAcc.size() < 2) return NIL; // deg P >= 1 (constant already closed)
    for (TT v : pAcc) if (std::abs(v) > TT(1e4)) return NIL;
    // Parse D as c0 + cSin*sin L + cCos*cos L + cSinh*sinh L + cCosh*cosh L.
    TT c0 = TT(0), cSin = TT(0), cCos = TT(0), cSinh = TT(0), cCosh = TT(0);
    bool haveL = false;
    TT aL = TT(0), bL = TT(0);
    std::function<bool(Id, TT)> parseDen = [&](Id f, TT sgn) -> bool {
        const Node fn = t[f];
        if (!fn.hasX) {
            if (fn.op != Op::Const) return false;
            c0 += sgn * static_cast<TT>(fn.v);
            return true;
        }
        switch (fn.op) {
            case Op::Add: return parseDen(fn.a, sgn) && parseDen(fn.b, sgn);
            case Op::Sub: return parseDen(fn.a, sgn) && parseDen(fn.b, -sgn);
            case Op::Neg: return parseDen(fn.a, -sgn);
            case Op::Mul: {
                if (!t[fn.a].hasX && t[fn.a].op == Op::Const)
                    return parseDen(fn.b, sgn * static_cast<TT>(t[fn.a].v));
                if (!t[fn.b].hasX && t[fn.b].op == Op::Const)
                    return parseDen(fn.a, sgn * static_cast<TT>(t[fn.b].v));
                return false;
            }
            case Op::Div:
                if (!t[fn.b].hasX && t[fn.b].op == Op::Const && t[fn.b].v != 0)
                    return parseDen(fn.a, sgn / static_cast<TT>(t[fn.b].v));
                return false;
            case Op::Sin: case Op::Cos: case Op::Sinh: case Op::Cosh: {
                TT la, lb;
                if (!linT<TT>(fn.a, la, lb) || la == 0) return false;
                if (!haveL) { haveL = true; aL = la; bL = lb; }
                else if (la != aL || lb != bL) return false;
                if (fn.op == Op::Sin) cSin += sgn;
                else if (fn.op == Op::Cos) cCos += sgn;
                else if (fn.op == Op::Sinh) cSinh += sgn;
                else cCosh += sgn;
                return true;
            }
            default: return false;
        }
    };
    if (!parseDen(denNode, TT(1)) || !haveL) return NIL;
    auto near = [](TT u, TT v) {
        return std::abs(u - v) <= TT(1e-12) * (TT(1) + std::abs(u) + std::abs(v));
    };
    const Id Lnode = linNodeT<TT>(aL, bL);
    // Case A: c*(cosh L + eps*sinh L) = c*exp(eps*L), eps = +/-1.
    if (cSin == 0 && cCos == 0 && c0 == 0 && cCosh != 0 && cSinh != 0 &&
        near(std::abs(cSinh), std::abs(cCosh))) {
        const TT eps = (cSinh * cCosh > 0) ? TT(1) : TT(-1);
        const TT k = -eps * aL; // exponent is -eps*L
        const int d = static_cast<int>(pAcc.size()) - 1;
        std::vector<TT> q(pAcc.size(), TT(0));
        for (int j = d; j >= 0; --j) {
            TT rj = cf * pAcc[static_cast<std::size_t>(j)] / cCosh;
            if (j < d) rj -= TT(j + 1) * q[static_cast<std::size_t>(j + 1)];
            q[static_cast<std::size_t>(j)] = rj / k;
        }
        Id poly = NIL;
        for (int j = 0; j <= d; ++j) {
            if (q[static_cast<std::size_t>(j)] == 0) continue;
            Id term = mul(cst(static_cast<long double>(q[static_cast<std::size_t>(j)])),
                          ipw(X, j));
            poly = (poly == NIL) ? term : add(poly, term);
        }
        if (poly == NIL) return NIL;
        return mul(mk(Op::Exp, mul(cst(static_cast<long double>(-eps)), Lnode)), poly);
    }
    // Case B: c*(1 +/- cosh L) or c*(1 +/- cos L), deg P = 1.
    if (pAcc.size() != 2) return NIL;
    const bool hyp = (cCosh != 0 && cSin == 0 && cCos == 0 && cSinh == 0);
    const bool trig = (cCos != 0 && cSin == 0 && cSinh == 0 && cCosh == 0);
    if (!hyp && !trig) return NIL;
    const TT cF = hyp ? cCosh : cCos;
    int pm = 0; // D = c0*(1 + pm*F(L))
    if (near(c0, cF)) pm = 1;
    else if (near(c0, -cF)) pm = -1;
    else return NIL;
    if (c0 == 0) return NIL;
    const TT alpha = pAcc[1] / aL;
    const TT beta = pAcc[0] - pAcc[1] * bL / aL;
    const Id H = dv(Lnode, cst(2));
    Id G = NIL;
    if (hyp && pm > 0) {
        const Id th = mk(Op::Tanh, H);
        G = add(mul(cst(static_cast<long double>(alpha)),
                    sub(mul(Lnode, th),
                        mul(cst(2), mk(Op::Ln, mk(Op::Cosh, H))))),
                mul(cst(static_cast<long double>(beta)), th));
    } else if (hyp) {
        const Id cth = dv(mk(Op::Cosh, H), mk(Op::Sinh, H));
        G = add(mul(cst(static_cast<long double>(alpha)),
                    sub(mul(Lnode, cth),
                        mul(cst(2), lnAbs(mk(Op::Sinh, H))))),
                mul(cst(static_cast<long double>(beta)), cth));
    } else if (pm > 0) {
        const Id tn = mk(Op::Tan, H);
        G = add(mul(cst(static_cast<long double>(alpha)),
                    add(mul(Lnode, tn),
                        mul(cst(2), lnAbs(mk(Op::Cos, H))))),
                mul(cst(static_cast<long double>(beta)), tn));
    } else {
        const Id ct = dv(mk(Op::Cos, H), mk(Op::Sin, H));
        G = add(mul(cst(static_cast<long double>(alpha)),
                    add(ng(mul(Lnode, ct)),
                        mul(cst(2), lnAbs(mk(Op::Sin, H))))),
                mul(cst(static_cast<long double>(-beta)), ct));
    }
    const TT scale = cf / (aL * c0);
    return mul(cst(static_cast<long double>(scale)), G);
}

// Round 400 (integration, night 12/12, part 63): cf*ln(F(H)) /
// (c0*(1 +/- cos(2H))) or /(c0*(1 +/- cosh(2H))), H = a*x+b affine
// (a != 0), F in {sin, cos} resp. {sinh, cosh}. Half-angle:
// 1+cos(2H) = 2cos^2(H), 1-cos(2H) = 2sin^2(H), 1+cosh(2H) =
// 2cosh^2(H), cosh(2H)-1 = 2sinh^2(H), so with u = H the integral
// is cf/(2*a*c0) * int ln(F(u))/G(u)^2 du, G the half-angle factor,
// and parts (d tan = sec^2, d cot = -csc^2, d tanh = sech^2,
// d coth = -csch^2) gives tan/cot/tanh/coth(u)*(ln(F(u)) + [F=G])
// -/+ u (the +u only for G = sinh). Covers the Timofeev line
// ln(cos(x/2))/(1+cos(x)); the ln(sin(x/2))/(1-cos(x)) and
// ln(sinh(x/2))/(cosh(x)-1) mirrors previously fell to quadrature
// from a non-integrable pole at 0 and returned garbage.
// Domain/branch: ln node kept as written (ln|.| if the input had
// it); valid wherever the integrand is real and finite.
template <typename TT> inline Id Engine::lnHalfAngleDenAntiderT(Id i) {
    TT cf = TT(1);
    int lnCount = 0;
    Op lnOp = Op::Sin;
    TT aH = TT(0), bH = TT(0);
    bool lnAbsIn = false;
    Id denNode = NIL;
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        if (!fn.hasX) {
            if (fn.op != Op::Const || fn.v == 0) return false;
            const TT v = static_cast<TT>(fn.v);
            cf *= (sgn > 0) ? v : TT(1) / v;
            return cf != 0 && std::isfinite(static_cast<double>(cf));
        }
        switch (fn.op) {
            case Op::Neg: cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::PowI:
                if (fn.n == 1) return collect(fn.a, sgn);
                if (fn.n == -1) return collect(fn.a, -sgn);
                return false;
            case Op::Ln: {
                if (sgn != 1 || lnCount != 0) return false;
                Id inner = fn.a;
                if (t[inner].op == Op::Abs) { lnAbsIn = true; inner = t[inner].a; }
                const Op io = t[inner].op;
                if (io != Op::Sin && io != Op::Cos &&
                    io != Op::Sinh && io != Op::Cosh) return false;
                if (!linT<TT>(t[inner].a, aH, bH) || aH == 0) return false;
                lnOp = io; lnCount = 1;
                return true;
            }
            default: break;
        }
        if (sgn < 0) {
            if (denNode != NIL) return false;
            denNode = f;
            return true;
        }
        return false;
    };
    if (!collect(i, 1) || lnCount != 1 || denNode == NIL || cf == 0)
        return NIL;
    // Parse D as c0 + cG*G(L), G in {cos, cosh}, L = 2H.
    TT c0 = TT(0), cG = TT(0), aL = TT(0), bL = TT(0);
    Op denOp = Op::Var;
    bool haveL = false;
    std::function<bool(Id, TT)> parseDen = [&](Id f, TT sgn) -> bool {
        const Node fn = t[f];
        if (!fn.hasX) {
            if (fn.op != Op::Const) return false;
            c0 += sgn * static_cast<TT>(fn.v);
            return true;
        }
        switch (fn.op) {
            case Op::Add: return parseDen(fn.a, sgn) && parseDen(fn.b, sgn);
            case Op::Sub: return parseDen(fn.a, sgn) && parseDen(fn.b, -sgn);
            case Op::Neg: return parseDen(fn.a, -sgn);
            case Op::Mul: {
                if (!t[fn.a].hasX && t[fn.a].op == Op::Const)
                    return parseDen(fn.b, sgn * static_cast<TT>(t[fn.a].v));
                if (!t[fn.b].hasX && t[fn.b].op == Op::Const)
                    return parseDen(fn.a, sgn * static_cast<TT>(t[fn.b].v));
                return false;
            }
            case Op::Div:
                if (!t[fn.b].hasX && t[fn.b].op == Op::Const && t[fn.b].v != 0)
                    return parseDen(fn.a, sgn / static_cast<TT>(t[fn.b].v));
                return false;
            case Op::Cos: case Op::Cosh: {
                TT la, lb;
                if (!linT<TT>(fn.a, la, lb) || la == 0) return false;
                if (!haveL) { haveL = true; denOp = fn.op; aL = la; bL = lb; }
                else if (fn.op != denOp || la != aL || lb != bL) return false;
                cG += sgn;
                return true;
            }
            default: return false;
        }
    };
    if (!parseDen(denNode, TT(1)) || !haveL || c0 == 0 || cG == 0)
        return NIL;
    auto near = [](TT u, TT v) {
        return std::abs(u - v) <= TT(1e-12) * (TT(1) + std::abs(u) + std::abs(v));
    };
    if (!near(std::abs(cG), std::abs(c0))) return NIL;
    if (!near(aL, TT(2) * aH) || !near(bL, TT(2) * bH)) return NIL;
    const bool hyp = (denOp == Op::Cosh);
    const bool lnHyp = (lnOp == Op::Sinh || lnOp == Op::Cosh);
    if (hyp != lnHyp) return NIL;
    const int pm = (cG * c0 > 0) ? 1 : -1; // D = c0*(1 + pm*G(2H))
    const Op gOp = hyp ? (pm > 0 ? Op::Cosh : Op::Sinh)
                       : (pm > 0 ? Op::Cos : Op::Sin);
    const Id H = linNodeT<TT>(aH, bH);
    const Id lnNode = lnAbsIn ? lnAbs(mk(lnOp, H)) : mk(Op::Ln, mk(lnOp, H));
    Id ratio = NIL;
    int signR = 1;
    if (gOp == Op::Cos) ratio = mk(Op::Tan, H);
    else if (gOp == Op::Sin) { ratio = dv(mk(Op::Cos, H), mk(Op::Sin, H)); signR = -1; }
    else if (gOp == Op::Cosh) ratio = mk(Op::Tanh, H);
    else { ratio = dv(mk(Op::Cosh, H), mk(Op::Sinh, H)); signR = -1; }
    Id term = mul(ratio, (lnOp == gOp) ? add(lnNode, cst(1)) : lnNode);
    if (signR < 0) term = ng(term);
    const TT coeffU = (gOp == Op::Sinh) ? TT(1) : TT(-1);
    const Id K = add(term, mul(cst(static_cast<long double>(coeffU)), H));
    // 1-cosh(2H) = -2sinh^2(H): extra sign in the hyp pm<0 case.
    const TT scale = cf / (TT(2) * aH * c0 * ((hyp && pm < 0) ? TT(-1) : TT(1)));
    return mul(cst(static_cast<long double>(scale)), K);
}

// Round 402 (integration, night 12/12, part 65): cf*(c1*F(L) +
// c2/F(L))*R(L), L = a*x+b affine (a != 0), F in {sin, cos, sinh,
// cosh}, R the tan/cot (resp. tanh/coth) ratio of the same family,
// in the spellings e^{ln F} +/- e^{-ln F} (Timofeev line
// (e^ln(cos x)+e^-ln(cos x))*tan x), F + 1/F, with coefficients.
// Each product F*R and R/F is elementary: sin/cos terms, sec/csc/
// sech/csch terms, or sec/csc/sech/csch integrals
// (ln|sec+tan|, ln|tan(L/2)|, atan(sinh L), ln|tanh(L/2)|).
// Domain/branch: ln|.| forms extend each side separately; valid
// wherever the integrand is real and finite (F(L) > 0 for the
// e^{ln F} spelling as written).
template <typename TT> inline Id Engine::expLnPartnerAntiderT(Id i) {
    TT cf = TT(1), c1 = TT(0), c2 = TT(0), aL = TT(0), bL = TT(0);
    Op fOp = Op::Var;
    bool haveSum = false;
    int eSin = 0, eCos = 0, eSinh = 0, eCosh = 0;
    auto near = [](TT u, TT v) {
        return std::abs(u - v) <= TT(1e-12) * (TT(1) + std::abs(u) + std::abs(v));
    };
    // One summand: coeff * F(L)^p, p = +/-1, via e^{p*ln F}, F, 1/F.
    std::function<bool(Id, TT)> parseTerm = [&](Id f, TT sgn) -> bool {
        const Node fn = t[f];
        if (fn.op == Op::Neg) return parseTerm(fn.a, -sgn);
        if (fn.op == Op::Mul) {
            if (!t[fn.a].hasX && t[fn.a].op == Op::Const)
                return parseTerm(fn.b, sgn * static_cast<TT>(t[fn.a].v));
            if (!t[fn.b].hasX && t[fn.b].op == Op::Const)
                return parseTerm(fn.a, sgn * static_cast<TT>(t[fn.b].v));
            return false;
        }
        if (fn.op == Op::Div && !t[fn.b].hasX &&
            t[fn.b].op == Op::Const && t[fn.b].v != 0)
            return parseTerm(fn.a, sgn / static_cast<TT>(t[fn.b].v));
        int p = 0;
        Id inner = NIL;
        if (fn.op == Op::Exp ||
            (fn.op == Op::Pow && !t[fn.a].hasX &&
             t[fn.a].op == Op::Const && near(static_cast<TT>(t[fn.a].v), TT(2.71828182845904523536L)))) {
            Id arg = (fn.op == Op::Exp) ? fn.a : fn.b;
            p = 1;
            if (t[arg].op == Op::Neg) { p = -1; arg = t[arg].a; }
            else if (t[arg].op == Op::Mul && !t[t[arg].a].hasX &&
                     t[t[arg].a].op == Op::Const &&
                     near(static_cast<TT>(t[t[arg].a].v), TT(-1))) {
                p = -1; arg = t[arg].b;
            }
            if (t[arg].op != Op::Ln) return false;
            inner = t[arg].a;
        } else if (fn.op == Op::Div && !t[fn.a].hasX &&
                   t[fn.a].op == Op::Const) {
            p = -1; inner = fn.b; sgn *= static_cast<TT>(t[fn.a].v);
        } else if (fn.op == Op::PowI && (fn.n == 1 || fn.n == -1)) {
            p = fn.n; inner = fn.a;
        } else {
            p = 1; inner = f;
        }
        const Op io = t[inner].op;
        if (io != Op::Sin && io != Op::Cos &&
            io != Op::Sinh && io != Op::Cosh) return false;
        TT la, lb;
        if (!linT<TT>(t[inner].a, la, lb) || la == 0) return false;
        if (fOp == Op::Var) { fOp = io; aL = la; bL = lb; }
        else if (io != fOp || !near(la, aL) || !near(lb, bL)) return false;
        if (p > 0) { if (c1 != 0) return false; c1 = sgn; }
        else { if (c2 != 0) return false; c2 = sgn; }
        return sgn != 0;
    };
    std::function<bool(Id)> parseSum = [&](Id f) -> bool {
        std::vector<std::pair<Id, TT>> terms;
        std::function<void(Id, TT)> flat = [&](Id g, TT s) {
            if (t[g].op == Op::Add) { flat(t[g].a, s); flat(t[g].b, s); }
            else if (t[g].op == Op::Sub) { flat(t[g].a, s); flat(t[g].b, -s); }
            else terms.push_back({g, s});
        };
        flat(f, TT(1));
        if (terms.size() != 2) return false;
        return parseTerm(terms[0].first, terms[0].second) &&
               parseTerm(terms[1].first, terms[1].second) &&
               c1 != 0 && c2 != 0;
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        if (!fn.hasX) {
            if (fn.op != Op::Const || fn.v == 0) return false;
            const TT v = static_cast<TT>(fn.v);
            cf *= (sgn > 0) ? v : TT(1) / v;
            return cf != 0 && std::isfinite(static_cast<double>(cf));
        }
        switch (fn.op) {
            case Op::Neg: cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::PowI:
                if (fn.n == 1) return collect(fn.a, sgn);
                if (fn.n == -1) return collect(fn.a, -sgn);
                return false;
            case Op::Add: case Op::Sub:
                if (sgn != 1 || haveSum) return false;
                haveSum = true;
                return parseSum(f);
            case Op::Tan: eSin += sgn; eCos -= sgn; return true;
            case Op::Tanh: eSinh += sgn; eCosh -= sgn; return true;
            case Op::Sin: eSin += sgn; return true;
            case Op::Cos: eCos += sgn; return true;
            case Op::Sinh: eSinh += sgn; return true;
            case Op::Cosh: eCosh += sgn; return true;
            default: return false;
        }
    };
    if (!collect(i, 1) || !haveSum || cf == 0) return NIL;
    const bool hyp = (fOp == Op::Sinh || fOp == Op::Cosh);
    int ratio = 0;  // 1 tan/tanh, -1 cot/coth
    if (!hyp && eSinh == 0 && eCosh == 0) {
        if (eSin == 1 && eCos == -1) ratio = 1;
        else if (eSin == -1 && eCos == 1) ratio = -1;
    } else if (hyp && eSin == 0 && eCos == 0) {
        if (eSinh == 1 && eCosh == -1) ratio = 1;
        else if (eSinh == -1 && eCosh == 1) ratio = -1;
    }
    if (ratio == 0) return NIL;
    const Id L = linNodeT<TT>(aL, bL);
    const Id H = dv(L, cst(2));
    const Id sn = mk(Op::Sin, L), cs = mk(Op::Cos, L);
    const Id sh = mk(Op::Sinh, L), ch = mk(Op::Cosh, L);
    const Id sec = dv(cst(1), cs), csc = dv(cst(1), sn);
    const Id sech = dv(cst(1), ch), csch = dv(cst(1), sh);
    const Id lnSecTan = lnAbs(add(sec, mk(Op::Tan, L)));
    const Id lnTanHalf = lnAbs(mk(Op::Tan, H));
    const Id atanSinh = mk(Op::Atan, sh);
    const Id lnTanhHalf = lnAbs(mk(Op::Tanh, H));
    Id g1 = NIL, g2 = NIL;  // antiderivatives of F*R and R/F in L
    if (fOp == Op::Cos && ratio > 0) { g1 = ng(cs); g2 = sec; }
    else if (fOp == Op::Cos) { g1 = add(cs, lnTanHalf); g2 = lnTanHalf; }
    else if (fOp == Op::Sin && ratio > 0) { g1 = sub(lnSecTan, sn); g2 = lnSecTan; }
    else if (fOp == Op::Sin) { g1 = sn; g2 = ng(csc); }
    else if (fOp == Op::Cosh && ratio > 0) { g1 = ch; g2 = ng(sech); }
    else if (fOp == Op::Cosh) { g1 = add(ch, lnTanhHalf); g2 = lnTanhHalf; }
    else if (fOp == Op::Sinh && ratio > 0) { g1 = sub(sh, atanSinh); g2 = atanSinh; }
    else { g1 = sh; g2 = ng(csch); }
    const Id K = add(mul(cst(static_cast<long double>(c1)), g1),
                     mul(cst(static_cast<long double>(c2)), g2));
    return mul(cst(static_cast<long double>(cf / aL)), K);
}

// Round 401 (integration, night 12/12, part 64): P(x)*sech^2(L) or
// P(x)*csch^2(L), P = c0 + c1*x (c1 != 0; the pure c1 = 0 case is
// already closed), L = a*x+b affine (a != 0), in the spellings
// P/cosh(L)^2, P/sinh(L)^2, P*(1/cosh(L))^2, P/(p*e^L +/- p*e^-L)^2
// and the exp-normalized expansion P/(A*e^(2L) +/- 2A + A*e^(-2L))
// (e^L + e^-L = 2cosh L, e^L - e^-L = 2sinh L). Parts (d tanh =
// a*sech^2, d coth = -a*csch^2):
//   sech^2: F = P*tanh(L)/a - c1*ln(cosh L)/a^2
//   csch^2: F = -P*coth(L)/a + c1*ln|sinh L|/a^2
// Covers the Timofeev line x/(e^x+e^(-x))^2; the sinh spellings
// previously fell to quadrature across the pole at L = 0 and
// returned garbage. Domain/branch: ln|sinh| via lnAbs; valid
// wherever the integrand is real and finite.
template <typename TT> inline Id Engine::polySechCschSqAntiderT(Id i) {
    TT cf = TT(1);
    std::vector<TT> coef{TT(1)};
    int kind = 0;  // 1 sech^2, 2 csch^2
    TT aL = TT(0), bL = TT(0);
    bool haveDen = false;
    auto near = [](TT u, TT v) {
        return std::abs(u - v) <= TT(1e-12) * (TT(1) + std::abs(u) + std::abs(v));
    };
    // coef * exp(a*x+b): Exp node, or Pow(Const base > 0, affine).
    std::function<bool(Id, TT&, TT&, TT&)> expTerm =
        [&](Id f, TT& p, TT& a, TT& b) -> bool {
        const Node fn = t[f];
        if (fn.op == Op::Neg) {
            if (!expTerm(fn.a, p, a, b)) return false;
            p = -p;
            return true;
        }
        if (fn.op == Op::Mul) {
            if (!t[fn.a].hasX && t[fn.a].op == Op::Const &&
                expTerm(fn.b, p, a, b)) {
                p *= static_cast<TT>(t[fn.a].v);
                return p != 0;
            }
            if (!t[fn.b].hasX && t[fn.b].op == Op::Const &&
                expTerm(fn.a, p, a, b)) {
                p *= static_cast<TT>(t[fn.b].v);
                return p != 0;
            }
            return false;
        }
        if (fn.op == Op::Div && !t[fn.b].hasX &&
            t[fn.b].op == Op::Const && t[fn.b].v != 0) {
            if (!expTerm(fn.a, p, a, b)) return false;
            p /= static_cast<TT>(t[fn.b].v);
            return p != 0;
        }
        if (fn.op == Op::Exp) {
            p = TT(1);
            return linT<TT>(fn.a, a, b) && a != 0;
        }
        if (fn.op == Op::Pow && !t[fn.a].hasX &&
            t[fn.a].op == Op::Const && t[fn.a].v > 0) {
            TT la, lb;
            if (!linT<TT>(fn.b, la, lb) || la == 0) return false;
            const TT lnb = static_cast<TT>(logl(t[fn.a].v));
            p = TT(1);
            a = lnb * la;
            b = lnb * lb;
            return a != 0;
        }
        return false;
    };
    auto setDen = [&](int k, TT a, TT b, TT K) -> bool {
        if (haveDen || a == 0 || K == 0) return false;
        haveDen = true;
        kind = k;
        aL = a;
        bL = b;
        cf /= K;
        return cf != 0 && std::isfinite(static_cast<double>(cf));
    };
    // p*e^L + q*e^-L with q = +/-p: 2p*cosh(L) resp. 2p*sinh(L),
    // squared in the denominator, so K = 4p^2.
    auto parsePair = [&](Id f) -> bool {
        const Node fn = t[f];
        TT p1, a1, b1, p2, a2, b2;
        if (!expTerm(fn.a, p1, a1, b1)) return false;
        if (!expTerm(fn.b, p2, a2, b2)) return false;
        if (fn.op == Op::Sub) p2 = -p2;
        if (!near(a2, -a1) || !near(b2, -b1)) return false;
        if (near(p2, p1)) return setDen(1, a1, b1, TT(4) * p1 * p1);
        if (near(p2, -p1)) return setDen(2, a1, b1, TT(4) * p1 * p1);
        return false;
    };
    // A*e^M + B + A*e^-M with B = +/-2A (the binomial expansion of
    // (e^(M/2) +/- e^(-M/2))^2): 4A*cosh(M/2)^2 resp. 4A*sinh(M/2)^2.
    auto parseTrinomial = [&](Id f) -> bool {
        std::vector<std::pair<Id, TT>> terms;
        std::function<void(Id, TT)> flat = [&](Id g, TT s) {
            if (t[g].op == Op::Add) { flat(t[g].a, s); flat(t[g].b, s); }
            else if (t[g].op == Op::Sub) { flat(t[g].a, s); flat(t[g].b, -s); }
            else if (t[g].op == Op::Neg) flat(t[g].a, -s);
            else terms.push_back({g, s});
        };
        flat(f, TT(1));
        if (terms.size() != 3) return false;
        TT B = TT(0);
        bool haveB = false;
        std::vector<std::array<TT, 3>> exps;
        for (auto& [g, s] : terms) {
            if (!t[g].hasX) {
                if (t[g].op != Op::Const || haveB) return false;
                B = s * static_cast<TT>(t[g].v);
                haveB = true;
            } else {
                TT p, a, b;
                if (!expTerm(g, p, a, b)) return false;
                exps.push_back({s * p, a, b});
            }
        }
        if (!haveB || exps.size() != 2) return false;
        const TT A = exps[0][0];
        if (A == 0 || !near(exps[1][0], A)) return false;
        if (!near(exps[1][1], -exps[0][1]) ||
            !near(exps[1][2], -exps[0][2])) return false;
        const TT ha = exps[0][1] / TT(2), hb = exps[0][2] / TT(2);
        if (near(B, TT(2) * A)) return setDen(1, ha, hb, TT(4) * A);
        if (near(B, TT(-2) * A)) return setDen(2, ha, hb, TT(4) * A);
        return false;
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        if (!fn.hasX) {
            if (fn.op != Op::Const || fn.v == 0) return false;
            cf *= static_cast<TT>(powl(fabsl(fn.v), (long double)sgn));
            if (fn.v < 0 && (sgn & 1)) cf = -cf;
            return cf != 0 && std::isfinite(static_cast<double>(cf));
        }
        switch (fn.op) {
            case Op::Neg:
                if (sgn & 1) cf = -cf;
                return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::PowI: {
                const int ns = sgn * fn.n;
                if (ns == 0 || ns > 2 || ns < -2) return false;
                return collect(fn.a, ns);
            }
            case Op::Cosh: case Op::Sinh: {
                if (sgn != -2) return false;
                TT la, lb;
                if (!linT<TT>(fn.a, la, lb)) return false;
                return setDen(fn.op == Op::Cosh ? 1 : 2, la, lb, TT(1));
            }
            case Op::Add: case Op::Sub: {
                if (sgn == -2) return parsePair(f);
                if (sgn == -1) return parseTrinomial(f);
                break;
            }
            default: break;
        }
        if (sgn != 1) return false;
        std::vector<TT> pc;
        if (!polyCoefT<TT>(f, pc)) return false;
        std::vector<TT> nc(coef.size() + pc.size() - 1, TT(0));
        for (std::size_t j = 0; j < coef.size(); ++j)
            for (std::size_t k = 0; k < pc.size(); ++k)
                nc[j + k] += coef[j] * pc[k];
        coef = std::move(nc);
        return coef.size() <= 2;
    };
    if (!collect(i, 1) || !haveDen || cf == 0) return NIL;
    const TT c0 = (coef.size() > 0 ? coef[0] : TT(0)) * cf;
    const TT c1 = (coef.size() > 1 ? coef[1] : TT(0)) * cf;
    if (c1 == 0 || aL == 0) return NIL;
    const std::vector<TT> pc{c0, c1};
    const Id P = fromCoefT<TT>(pc, 0);
    const Id L = linNodeT<TT>(aL, bL);
    const Id aa = cst(static_cast<long double>(aL));
    const Id a2 = cst(static_cast<long double>(aL * aL));
    const Id c1n = cst(static_cast<long double>(c1));
    if (kind == 1) {
        const Id term = dv(mul(P, mk(Op::Tanh, L)), aa);
        const Id lg = dv(mul(c1n, mk(Op::Ln, mk(Op::Cosh, L))), a2);
        return sub(term, lg);
    }
    const Id coth = dv(mk(Op::Cosh, L), mk(Op::Sinh, L));
    const Id term = dv(mul(P, coth), aa);
    const Id lg = dv(mul(c1n, lnAbs(mk(Op::Sinh, L))), a2);
    return add(ng(term), lg);
}


// Round 403 (integration, night 12/12, part 66):
// cf*F(sqrt(1-L^2))/sqrt(k*(1-L^2)), F in {asin, acos}, L = a*x+b
// affine (a != 0), k > 0. With t = asin(L) (so sqrt(1-L^2) = cos t,
// dx = cos t dt / a): asin(cos t) = pi/2 - |t| and acos(cos t) = |t|
// for t in [-pi/2, pi/2], hence
//   asin: cf/(a*sqrt(k)) * (pi*t/2 - t*|t|/2)
//   acos: cf/(a*sqrt(k)) * (t*|t|/2).
// The inner polynomial must be exactly 1-L^2 (recovered from its
// coefficients, a > 0 wlog); the denominator polynomial only has to
// be a positive multiple of it. Spellings: sqrt(Q), Q^(1/2),
// Q^(-1/2), 1/sqrt(Q), constants and negation. Domain/branch: valid
// wherever the integrand is real (|L| <= 1); the |t| term is the
// branch-correct form on both sides of L = 0. Covers the Timofeev
// line asin(sqrt(1-x^2))/sqrt(1-x^2).
template <typename TT> inline Id Engine::invTrigSqrtArgAntiderT(Id i) {
    TT cf = TT(1);
    Op fop = Op::Var;
    Id qIn = NIL, qDen = NIL;
    auto near = [](TT u, TT v) {
        return std::abs(u - v) <= TT(1e-12) * (TT(1) + std::abs(u) + std::abs(v));
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return cf != 0 && std::isfinite(static_cast<double>(cf));
            }
            case Op::Neg: cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::PowI:
                if (fn.n == 1) return collect(fn.a, sgn);
                if (fn.n == -1) return collect(fn.a, -sgn);
                return false;
            case Op::Asin: case Op::Acos: {
                if (sgn != 1 || fop != Op::Var) return false;
                const Node an = t[fn.a];
                if (an.op == Op::Sqrt) qIn = an.a;
                else if (an.op == Op::Pow && !t[an.b].hasX &&
                         near(static_cast<TT>(t[an.b].v), TT(0.5)))
                    qIn = an.a;
                else return false;
                fop = fn.op;
                return true;
            }
            case Op::Sqrt:
                if (sgn != -1 || qDen != NIL) return false;
                qDen = fn.a;
                return true;
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const TT e = TT(sgn) * static_cast<TT>(t[fn.b].v);
                if (near(e, TT(-0.5)) && qDen == NIL) {
                    qDen = fn.a;
                    return true;
                }
                if (near(e, TT(-1)) && t[fn.a].op == Op::Sqrt && qDen == NIL) {
                    qDen = t[fn.a].a;
                    return true;
                }
                if (near(e, TT(1))) return collect(fn.a, 1);
                return false;
            }
            default: return false;
        }
    };
    if (!collect(i, 1) || fop == Op::Var || qIn == NIL || qDen == NIL || cf == 0)
        return NIL;
    std::vector<TT> ci, cd;
    if (!polyCoefT<TT>(qIn, ci) || !polyCoefT<TT>(qDen, cd)) return NIL;
    while (ci.size() < 3) ci.push_back(TT(0));
    while (cd.size() < 3) cd.push_back(TT(0));
    if (ci.size() > 3 || cd.size() > 3 || ci[2] >= 0) return NIL;
    const TT a = std::sqrt(-ci[2]);
    const TT b = -ci[1] / (TT(2) * a);
    if (!near(ci[0], TT(1) - b * b)) return NIL;
    int j = 0;
    for (int m = 1; m < 3; ++m)
        if (std::abs(ci[m]) > std::abs(ci[j])) j = m;
    const TT k = cd[j] / ci[j];
    if (k <= 0) return NIL;
    for (int m = 0; m < 3; ++m)
        if (!near(cd[m], k * ci[m])) return NIL;
    const TT coef = cf / (a * std::sqrt(k));
    if (coef == 0 || !std::isfinite(static_cast<double>(coef))) return NIL;
    const Id T = mk(Op::Asin, linNodeT<TT>(a, b));
    const Id tAbsT = mul(T, mk(Op::Abs, T));
    const Id half = cst(static_cast<long double>(TT(0.5)));
    Id body;
    if (fop == Op::Asin) {
        const TT piHalf = std::numbers::pi_v<TT> / TT(2);
        body = sub(mul(cst(static_cast<long double>(piHalf)), T),
                   mul(half, tAbsT));
    } else {
        body = mul(half, tAbsT);
    }
    return mul(cst(static_cast<long double>(coef)), body);
}


// Round 404 (integration, night 12/12, part 67): cf*cos(L)*ln(sin(L))/
// (c0*(1+cos(L)))^2 and mirror cf*sin(L)*ln(cos(L))/(c0*(1+sin(L)))^2,
// L = a*x+b affine (a != 0). Parts with V' = cos(L)/(1+cos(L))^2,
// V = t/2 - t^3/6, t = tan(L/2): the remaining integral of V*cot(L)
// is rational in t, giving (t/2-t^3/6)*ln(sin L) - t^3/18 + 5t/6
// - 2L/3 (all over a*c0^2). The mirror is -F(pi/2-L) of the same F.
// Domain/branch: valid wherever the integrand is real and finite;
// ln node kept as written (ln|.| if the input had it), t = tan(L/2)
// has its usual pole at L = pi mod 2pi, where 1+cos(L) also vanishes.
template <typename TT> inline Id Engine::cosLnSinHalfAngleAntiderT(Id i) {
    TT cf = TT(1), aL = TT(0), bL = TT(0);
    Op lnOp = Op::Var, numOp = Op::Var;
    bool lnAbsIn = false, haveLn = false, haveNum = false;
    Id denBase = NIL;
    auto near = [](TT u, TT v) {
        return std::abs(u - v) <= TT(1e-12) * (TT(1) + std::abs(u) + std::abs(v));
    };
    auto setL = [&](TT la, TT lb) {
        if (!haveLn && !haveNum) { aL = la; bL = lb; return true; }
        return near(la, aL) && near(lb, bL);
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return cf != 0 && std::isfinite(static_cast<double>(cf));
            }
            case Op::Neg: cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::PowI:
                if (fn.n == 1) return collect(fn.a, sgn);
                if (fn.n == -1) return collect(fn.a, -sgn);
                if (sgn * fn.n == -2 && denBase == NIL) { denBase = fn.a; return true; }
                return false;
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const TT e = TT(sgn) * static_cast<TT>(t[fn.b].v);
                if (near(e, TT(-2)) && denBase == NIL) { denBase = fn.a; return true; }
                if (near(e, TT(1))) return collect(fn.a, 1);
                if (near(e, TT(-1))) return collect(fn.a, -1);
                return false;
            }
            case Op::Ln: {
                if (sgn != 1 || haveLn) return false;
                Id inner = fn.a;
                if (t[inner].op == Op::Abs) { lnAbsIn = true; inner = t[inner].a; }
                if (t[inner].op != Op::Sin && t[inner].op != Op::Cos) return false;
                TT la, lb;
                if (!linT<TT>(t[inner].a, la, lb) || la == 0 || !setL(la, lb))
                    return false;
                lnOp = t[inner].op; haveLn = true;
                return true;
            }
            case Op::Sin: case Op::Cos: {
                if (sgn != 1 || haveNum) return false;
                TT la, lb;
                if (!linT<TT>(fn.a, la, lb) || la == 0 || !setL(la, lb))
                    return false;
                numOp = fn.op; haveNum = true;
                return true;
            }
            default: return false;
        }
    };
    if (!collect(i, 1) || !haveLn || !haveNum || denBase == NIL || cf == 0)
        return NIL;
    const bool cosCase = (lnOp == Op::Sin && numOp == Op::Cos);
    const bool sinCase = (lnOp == Op::Cos && numOp == Op::Sin);
    if (!cosCase && !sinCase) return NIL;
    const Op denOp = cosCase ? Op::Cos : Op::Sin;
    TT c0 = TT(0), cG = TT(0);
    bool haveDen = false;
    std::function<bool(Id, TT)> parseDen = [&](Id f, TT sgn) -> bool {
        const Node fn = t[f];
        if (!fn.hasX) {
            if (fn.op != Op::Const) return false;
            c0 += sgn * static_cast<TT>(fn.v);
            return true;
        }
        switch (fn.op) {
            case Op::Add: return parseDen(fn.a, sgn) && parseDen(fn.b, sgn);
            case Op::Sub: return parseDen(fn.a, sgn) && parseDen(fn.b, -sgn);
            case Op::Neg: return parseDen(fn.a, -sgn);
            case Op::Mul: {
                if (!t[fn.a].hasX && t[fn.a].op == Op::Const)
                    return parseDen(fn.b, sgn * static_cast<TT>(t[fn.a].v));
                if (!t[fn.b].hasX && t[fn.b].op == Op::Const)
                    return parseDen(fn.a, sgn * static_cast<TT>(t[fn.b].v));
                return false;
            }
            case Op::Div:
                if (!t[fn.b].hasX && t[fn.b].op == Op::Const && t[fn.b].v != 0)
                    return parseDen(fn.a, sgn / static_cast<TT>(t[fn.b].v));
                return false;
            case Op::Sin: case Op::Cos: {
                if (fn.op != denOp) return false;
                TT la, lb;
                if (!linT<TT>(fn.a, la, lb) || !near(la, aL) || !near(lb, bL))
                    return false;
                haveDen = true;
                cG += sgn;
                return true;
            }
            default: return false;
        }
    };
    if (!parseDen(denBase, TT(1)) || !haveDen || c0 == 0 || !near(cG, c0))
        return NIL;
    const Id L = linNodeT<TT>(aL, bL);
    const Id lnNode = lnAbsIn ? lnAbs(mk(lnOp, L)) : mk(Op::Ln, mk(lnOp, L));
    const TT piHalf = std::numbers::pi_v<TT> / TT(2);
    const Id Y = cosCase ? L : linNodeT<TT>(-aL, piHalf - bL);
    const Id tt = mk(Op::Tan, mul(cst(0.5L), Y));
    const Id t3 = mk(Op::PowI, tt, 0, 0, 3);
    auto cstT = [this](TT v) { return cst(static_cast<long double>(v)); };
    const Id V = sub(mul(cstT(TT(0.5)), tt), mul(cstT(TT(1) / TT(6)), t3));
    Id body = add(sub(mul(V, lnNode), mul(cstT(TT(1) / TT(18)), t3)),
                  sub(mul(cstT(TT(5) / TT(6)), tt), mul(cstT(TT(2) / TT(3)), Y)));
    const TT scale = (cosCase ? cf : -cf) / (aL * c0 * c0);
    if (scale == 0 || !std::isfinite(static_cast<double>(scale))) return NIL;
    return mul(cstT(scale), body);
}

// Round 405 (integration, night 12/12, part 68): cf*(sum of
// c_j*exp(p_j*x+q_j), sinh/cosh expanded)*ln(A*exp(p0*x+q0)+B),
// A,B != 0. With g = p0/2 and u = exp(g*x+q0/2) the ln argument is
// A*u^2+B; each rate must satisfy r_j = p_j/g in {-1} U [1,8], so
// the integral is cf/g * sum c'_j * int u^(r_j-1) ln(A*u^2+B) du.
// m = r-1 >= 0 by parts, leaving int u^(m+2)/(A*u^2+B) du, reduced
// by S_m = int u^m/(A*u^2+B) du = u^(m-1)/(A*(m-1)) - (B/A)*S_(m-2)
// down to S_1 = ln|A*u^2+B|/(2A) and S_0 (atan or log form by the
// sign of A*B); m = -2 by parts: -ln(W)/u + 2A*S_0.
// Covers (e^x-e^-x)*ln(e^(2x)+1) and e^(3x/2)*ln(e^x-1) (Timofeev).
// Domain/branch: valid wherever the integrand is real and finite
// (ln node kept as written); auxiliary ln|.| terms extend each side
// separately, as in the other rules.
template <typename TT> inline Id Engine::expSumLnExpQuadAntiderT(Id i) {
    TT cf = TT(1);
    Id lnArg = NIL, sumNode = NIL;
    bool lnAbsIn = false;
    auto near = [](TT u, TT v) {
        return std::abs(u - v) <= TT(1e-12) * (TT(1) + std::abs(u) + std::abs(v));
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return cf != 0 && std::isfinite(static_cast<double>(cf));
            }
            case Op::Neg: cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div:
                if (!t[fn.b].hasX && t[fn.b].op == Op::Const)
                    return collect(fn.a, sgn) && collect(fn.b, -sgn);
                return false;
            case Op::PowI:
                if (fn.n == 1) return collect(fn.a, sgn);
                return false;
            case Op::Ln: {
                if (sgn != 1 || lnArg != NIL) return false;
                Id inner = fn.a;
                if (t[inner].op == Op::Abs) { lnAbsIn = true; inner = t[inner].a; }
                lnArg = inner;
                return true;
            }
            case Op::Add: case Op::Sub: case Op::Exp:
            case Op::Sinh: case Op::Cosh:
                if (sgn != 1 || sumNode != NIL) return false;
                sumNode = f;
                return true;
            default: return false;
        }
    };
    if (!collect(i, 1) || lnArg == NIL || sumNode == NIL || cf == 0)
        return NIL;
    // ln argument: A*exp(p0*x+q0) + B
    TT A = TT(0), B = TT(0), p0 = TT(0), q0 = TT(0);
    bool haveExp = false;
    std::function<bool(Id, TT)> parseLn = [&](Id f, TT s) -> bool {
        const Node fn = t[f];
        if (!fn.hasX) {
            if (fn.op != Op::Const) return false;
            B += s * static_cast<TT>(fn.v);
            return true;
        }
        switch (fn.op) {
            case Op::Add: return parseLn(fn.a, s) && parseLn(fn.b, s);
            case Op::Sub: return parseLn(fn.a, s) && parseLn(fn.b, -s);
            case Op::Neg: return parseLn(fn.a, -s);
            case Op::Mul:
                if (!t[fn.a].hasX && t[fn.a].op == Op::Const)
                    return parseLn(fn.b, s * static_cast<TT>(t[fn.a].v));
                if (!t[fn.b].hasX && t[fn.b].op == Op::Const)
                    return parseLn(fn.a, s * static_cast<TT>(t[fn.b].v));
                return false;
            case Op::Div:
                if (!t[fn.b].hasX && t[fn.b].op == Op::Const && t[fn.b].v != 0)
                    return parseLn(fn.a, s / static_cast<TT>(t[fn.b].v));
                return false;
            case Op::Exp: {
                TT la, lb;
                if (haveExp || !linT<TT>(fn.a, la, lb) || la == 0) return false;
                haveExp = true; A = s; p0 = la; q0 = lb;
                return true;
            }
            default: return false;
        }
    };
    if (!parseLn(lnArg, TT(1)) || !haveExp || A == 0 || B == 0)
        return NIL;
    const TT g = p0 / TT(2);
    if (std::abs(g) < TT(0.01) || std::abs(g) > TT(50) ||
        std::abs(A) > TT(1e6) || std::abs(B) > TT(1e6))
        return NIL;
    // exponential sum: terms (coeff, rate, offset)
    struct Term { TT c, p, q; };
    std::vector<Term> terms;
    std::function<bool(Id, TT)> parseSum = [&](Id f, TT s) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Add: return parseSum(fn.a, s) && parseSum(fn.b, s);
            case Op::Sub: return parseSum(fn.a, s) && parseSum(fn.b, -s);
            case Op::Neg: return parseSum(fn.a, -s);
            case Op::Mul:
                if (!t[fn.a].hasX && t[fn.a].op == Op::Const)
                    return parseSum(fn.b, s * static_cast<TT>(t[fn.a].v));
                if (!t[fn.b].hasX && t[fn.b].op == Op::Const)
                    return parseSum(fn.a, s * static_cast<TT>(t[fn.b].v));
                return false;
            case Op::Div:
                if (!t[fn.b].hasX && t[fn.b].op == Op::Const && t[fn.b].v != 0)
                    return parseSum(fn.a, s / static_cast<TT>(t[fn.b].v));
                return false;
            case Op::Exp: case Op::Sinh: case Op::Cosh: {
                TT la, lb;
                if (!linT<TT>(fn.a, la, lb) || la == 0) return false;
                if (fn.op == Op::Exp) terms.push_back({s, la, lb});
                else {
                    terms.push_back({s / TT(2), la, lb});
                    terms.push_back({(fn.op == Op::Sinh ? -s : s) / TT(2), -la, -lb});
                }
                return terms.size() <= 8;
            }
            default: return false;
        }
    };
    if (!parseSum(sumNode, TT(1)) || terms.empty()) return NIL;
    // accumulate antiderivative coefficients in u
    TT poly[12] = {}, powLn[12] = {};
    TT lnWc = TT(0), Lc = TT(0), s0c = TT(0), invLn = TT(0);
    std::function<void(int, TT)> addSm = [&](int m, TT w) {
        // add w * S_m, S_m = int u^m/(A*u^2+B) du
        if (m == 0) { s0c += w; return; }
        if (m == 1) { lnWc += w / (TT(2) * A); return; }
        poly[m - 1] += w / (A * TT(m - 1));
        addSm(m - 2, -w * B / A);
    };
    for (const Term& tm : terms) {
        const TT rr = tm.p / g;
        const long r = std::lround(static_cast<double>(rr));
        if (!near(rr, TT(r)) || !(r == -1 || (r >= 1 && r <= 8)))
            return NIL;
        const TT off = tm.q - TT(r) * q0 / TT(2);
        if (std::abs(off) > TT(50)) return NIL;
        const TT c = tm.c * std::exp(off);
        if (c == 0 || !std::isfinite(static_cast<double>(c))) return NIL;
        const int m = static_cast<int>(r) - 1;
        if (m == -2) {
            // parts: -ln(W)/u + 2A*S_0
            invLn += -c;
            s0c += c * TT(2) * A;
        } else {
            powLn[m + 1] += c / TT(m + 1);
            poly[m + 1] += -c * TT(2) / (TT(m + 1) * TT(m + 1));
            addSm(m, c * TT(2) * B / TT(m + 1));
        }
    }
    const TT scale = cf / g;
    if (scale == 0 || !std::isfinite(static_cast<double>(scale)))
        return NIL;
    auto cstT = [this](TT v) { return cst(static_cast<long double>(v)); };
    const Id L = linNodeT<TT>(g, q0 / TT(2));
    const Id u = mk(Op::Exp, L);
    const Id W = add(mul(cstT(A), ipw(u, 2)), cstT(B));
    const Id lnW = lnAbsIn ? lnAbs(W) : mk(Op::Ln, W);
    const Id lnWabs = lnAbs(W);
    Id body = NIL;
    auto addTerm = [&](TT coef, Id node) {
        if (coef != 0) body = plus(body, mul(cstT(scale * coef), node));
    };
    for (int k = 1; k < 12; ++k) {
        if (poly[k] != 0) addTerm(poly[k], ipw(u, k));
        if (powLn[k] != 0) addTerm(powLn[k], mul(ipw(u, k), lnW));
    }
    addTerm(invLn, mul(ipw(u, -1), lnW));
    addTerm(lnWc, lnWabs);
    addTerm(Lc, L);
    if (s0c != 0) {
        Id s0node;
        if (A * B > 0) {
            const TT coef = (A > 0 ? TT(1) : TT(-1)) / std::sqrt(A * B);
            s0node = mul(cstT(coef),
                         mk(Op::Atan, mul(cstT(std::sqrt(A / B)), u)));
        } else {
            const TT coef = (A > 0 ? TT(1) : TT(-1)) /
                            (TT(2) * std::sqrt(-A * B));
            const TT root = std::sqrt(-B / A);
            s0node = mul(cstT(coef),
                         lnAbs(dv(sub(u, cstT(root)), add(u, cstT(root)))));
        }
        addTerm(s0c, s0node);
    }
    return body;
}

// Round 406 (integration, night 12/12, part 69): cf*P(x)*exp(Q(x)),
// Q quadratic (q2 != 0), deg P in [1,12]. Seek R with
// (R*exp(Q))' = P*exp(Q), i.e. R' + Q'*R = P, deg R = deg P - 1.
// Coefficients come from the descending recurrence
//   r_{k-1} = (p_k - (k+1)*r_{k+1} - q1*r_k) / (2*q2),  k = d..1;
// the rule fires only when the remaining constant equation
// r_1 + q1*r_0 = p_0 holds (residual <= 1e-13 relative), which is
// exactly the condition that no erf/erfi term is needed. Covers
// x*(x^2+1)*e^(x^2) (Timofeev), odd P with Q = a*x^2 + c, and
// shifted variants whose erf coefficient cancels.
// Round 408 (part 71): also accept the e^Q spelling (Pow with
// constant base e), (e^Q)^n and sqrt(e^Q), which the exp(Q)-only
// round 406 missed (Timofeev x*(x^2+1)*e^x^2 stayed quadrature).
// Domain/branch: entire; valid for all real x.
template <typename TT> inline Id Engine::polyExpQuadAntiderT(Id i) {
    TT cf = TT(1);
    Id expArg = NIL;
    TT expScale = TT(1);
    auto ePowArg = [this](Id f) -> Id {
        const Node fn = t[f];
        if (fn.op != Op::Pow || t[fn.a].hasX ||
            t[fn.a].op != Op::Const)
            return NIL;
        const TT v = static_cast<TT>(t[fn.a].v);
        const TT e = TT(2.71828182845904523536L);
        if (std::abs(v - e) > TT(1e-12) * (TT(1) + std::abs(v)))
            return NIL;
        return fn.b;
    };
    std::vector<TT> P = {TT(1)};
    bool havePoly = false;
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return cf != 0 && std::isfinite(static_cast<double>(cf));
            }
            case Op::Neg: cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::PowI: {
                if (fn.n == 1) return collect(fn.a, sgn);
                Id arg = t[fn.a].op == Op::Exp ? t[fn.a].a
                                                 : ePowArg(fn.a);
                if (arg != NIL && fn.n != 0 && fn.n >= -4 && fn.n <= 4) {
                    if (expArg != NIL) return false;
                    expArg = arg;
                    expScale = TT(sgn * fn.n);
                    return true;
                }
                [[fallthrough]];
            }
            case Op::Exp:
            case Op::Pow:
            case Op::Sqrt: {
                Id arg = NIL;
                TT scale = TT(sgn);
                if (fn.op == Op::Exp) arg = fn.a;
                else if (fn.op == Op::Pow) arg = ePowArg(f);
                else {
                    arg = t[fn.a].op == Op::Exp ? t[fn.a].a
                                                 : ePowArg(fn.a);
                    scale = TT(sgn) / TT(2);
                }
                if (arg != NIL) {
                    if (expArg != NIL) return false;
                    expArg = arg;
                    expScale = scale;
                    return true;
                }
                [[fallthrough]];
            }
            default: {
                if (sgn != 1) return false;
                std::vector<TT> pc;
                if (!polyCoefT<TT>(f, pc)) return false;
                if (P.size() + pc.size() > 14) return false;
                std::vector<TT> np(P.size() + pc.size() - 1, TT(0));
                for (std::size_t a2 = 0; a2 < P.size(); ++a2)
                    for (std::size_t b2 = 0; b2 < pc.size(); ++b2)
                        np[a2 + b2] += P[a2] * pc[b2];
                P = std::move(np);
                havePoly = true;
                return true;
            }
        }
    };
    if (!collect(i, 1) || expArg == NIL || !havePoly || cf == 0)
        return NIL;
    while (P.size() > 1 && P.back() == 0) P.pop_back();
    const int d = static_cast<int>(P.size()) - 1;
    if (d < 1 || d > 12) return NIL;
    std::vector<TT> Q;
    if (!polyCoefT<TT>(expArg, Q)) return NIL;
    while (Q.size() > 1 && Q.back() == 0) Q.pop_back();
    if (Q.size() != 3) return NIL;
    const TT q2 = expScale * Q[2], q1 = expScale * Q[1],
             q0 = expScale * Q[0];
    if (std::abs(q2) < TT(1e-9) || std::abs(q2) > TT(1e4) ||
        std::abs(q1) > TT(1e4) || std::abs(q0) > TT(1e4))
        return NIL;
    TT pScale = 0;
    for (TT v : P) {
        if (!std::isfinite(static_cast<double>(v))) return NIL;
        pScale += std::abs(v);
    }
    if (pScale == 0) return NIL;
    std::vector<TT> R(static_cast<std::size_t>(d) + 2, TT(0));
    for (int k = d; k >= 1; --k) {
        R[static_cast<std::size_t>(k - 1)] =
            (P[static_cast<std::size_t>(k)] -
             TT(k + 1) * R[static_cast<std::size_t>(k + 1)] -
             q1 * R[static_cast<std::size_t>(k)]) / (TT(2) * q2);
        if (!std::isfinite(static_cast<double>(
                R[static_cast<std::size_t>(k - 1)])) ||
            std::abs(R[static_cast<std::size_t>(k - 1)]) > TT(1e12))
            return NIL;
    }
    const TT res = R[1] + q1 * R[0] - P[0];
    const TT resScale = pScale + std::abs(R[1]) + std::abs(q1 * R[0]);
    if (std::abs(res) > TT(1e-13) * resScale) return NIL;
    R.resize(static_cast<std::size_t>(d));
    std::vector<TT> Qc = {q0, q1, q2};
    Id body = mul(fromCoefT<TT>(R, 0),
                  mk(Op::Exp, fromCoefT<TT>(Qc, 0)));
    return cf == TT(1) ? body
                       : mul(cst(static_cast<long double>(cf)), body);
}

// Round 410 (integration, night 12/12, part 73): anti-reciprocal
// even rational over a palindromic quartic sqrt,
//   int cf * E(x^2) / sqrt(A*x^4 + B*x^2 + A) dx,  A > 0,
// E = p/q rational with E(1/t) = -E(t).  Writing
// E(t) = ((t-1)/(t+1)) * S((t-1)^2/t) with S = Acoef/Bcoef
// rational (found by a small homogeneous linear system for the
// polynomial identity p(t)(t+1)Bt(t)t^da = q(t)(t-1)At(t)t^db,
// At/Bt the t-cleared forms of Acoef/Bcoef at w = (t-1)^2/t) and
// u = x - 1/x, w = u^2, the integral becomes
//   cf/(2*sqrt(A)) * int S(w)/((w+4)*sqrt(w + B/A + 2)) dw,
// rational over a linear sqrt, closed by antider() recursion and
// w substituted back.  Covers the Timofeev lines
// (1-x^2)/((1+x^2)sqrt(1+x^4)), (1+x^2)/((1-x^2)sqrt(1+x^4)),
// both with sqrt(1+x^2+x^4), and (x^4-1)/(x^2 sqrt(x^4+x^2+1))
// (the elliptic parts of the even rational cancel exactly when
// E is anti-reciprocal).  Domain/branch: valid on each side of
// x = 0 wherever the integrand is real and finite (the u-form
// keeps the same sign for x < 0); at poles it returns the
// antiderivative difference, as in the other rules.
template <typename TT> inline Id Engine::antiRecipQuarticSqrtAntiderT(Id i, int depth) {
    if (depth > 20) return NIL;
    TT cf = TT(1);
    std::vector<TT> P = {TT(1)}, Q = {TT(1)}, R;
    bool haveR = false;
    std::function<bool(Id, int, int)> collect = [&](Id f, int sgn, int dc) -> bool {
        if (dc > 24) return false;
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return cf != 0 && std::isfinite(static_cast<double>(cf));
            }
            case Op::Neg: cf = -cf; return collect(fn.a, sgn, dc + 1);
            case Op::Mul: return collect(fn.a, sgn, dc + 1) && collect(fn.b, sgn, dc + 1);
            case Op::Div: return collect(fn.a, sgn, dc + 1) && collect(fn.b, -sgn, dc + 1);
            case Op::Sqrt:
                if (sgn < 0 && !haveR && polyCoefT<TT>(fn.a, R)) { haveR = true; return true; }
                return false;
            case Op::PowI:
                if (fn.n == 1) return collect(fn.a, sgn, dc + 1);
                if (fn.n == -1 && sgn > 0 && !haveR && t[fn.a].op == Op::Sqrt &&
                    polyCoefT<TT>(t[fn.a].a, R)) { haveR = true; return true; }
                break;
            case Op::Pow:
                if (!t[fn.b].hasX) {
                    const long double e = evalAtL(fn.b, 0.37L);
                    if (fabsl(e * sgn + 0.5L) < 1e-12L && !haveR &&
                        polyCoefT<TT>(fn.a, R)) { haveR = true; return true; }
                }
                break;
            default: break;
        }
        std::vector<TT> pc;
        if (!polyCoefT<TT>(f, pc)) return false;
        std::vector<TT>& dst = sgn > 0 ? P : Q;
        if (dst.size() + pc.size() > 16) return false;
        std::vector<TT> np(dst.size() + pc.size() - 1, TT(0));
        for (std::size_t a2 = 0; a2 < dst.size(); ++a2)
            for (std::size_t b2 = 0; b2 < pc.size(); ++b2)
                np[a2 + b2] += dst[a2] * pc[b2];
        dst = std::move(np);
        return true;
    };
    if (!collect(i, 1, 0) || !haveR || cf == 0) return NIL;
    auto trim = [](std::vector<TT>& v) {
        while (v.size() > 1 && v.back() == 0) v.pop_back();
    };
    trim(P); trim(Q); trim(R);
    if (R.size() != 5) return NIL;
    TT rScale = 0;
    for (TT v : R) rScale = std::max(rScale, std::abs(v));
    if (rScale == 0 || R[4] <= 0) return NIL;
    if (std::abs(R[1]) > TT(1e-12) * rScale ||
        std::abs(R[3]) > TT(1e-12) * rScale ||
        std::abs(R[0] - R[4]) > TT(1e-12) * rScale) return NIL;
    const TT acoef = R[2] / R[4];
    if (std::abs(acoef + TT(2)) < TT(1e-12)) return NIL;
    auto evenPart = [&](const std::vector<TT>& v, std::vector<TT>& e) -> bool {
        TT sc = 0;
        for (TT x : v) sc = std::max(sc, std::abs(x));
        if (sc == 0) return false;
        e.assign(v.size() / 2 + 1, TT(0));
        for (std::size_t k = 0; k < v.size(); ++k) {
            if (k % 2 == 1) {
                if (std::abs(v[k]) > TT(1e-12) * sc) return false;
            } else e[k / 2] = v[k];
        }
        trim(e);
        return e.size() <= 7;
    };
    std::vector<TT> p, q;
    if (!evenPart(P, p) || !evenPart(Q, q)) return NIL;
    auto mulPoly = [](const std::vector<TT>& u, const std::vector<TT>& v) {
        std::vector<TT> r(u.size() + v.size() - 1, TT(0));
        for (std::size_t a2 = 0; a2 < u.size(); ++a2)
            for (std::size_t b2 = 0; b2 < v.size(); ++b2)
                r[a2 + b2] += u[a2] * v[b2];
        return r;
    };
    // basis poly for w^j cleared: (t-1)^(2j) * t^(d-j)
    auto basis = [&](int j, int d) {
        std::vector<TT> r = {TT(1)};
        for (int k = 0; k < 2 * j; ++k) r = mulPoly(r, {TT(-1), TT(1)});
        std::vector<TT> s(static_cast<std::size_t>(d - j) + r.size(), TT(0));
        for (std::size_t k = 0; k < r.size(); ++k)
            s[static_cast<std::size_t>(d - j) + k] = r[k];
        return s;
    };
    for (int total = 0; total <= 8; ++total) {
        for (int da = 0; da <= total; ++da) {
            const int db = total - da;
            if (da > 6 || db > 6) continue;
            // columns: Acoef_0..da (RHS, subtracted), Bcoef_0..db (LHS)
            std::vector<std::vector<TT>> cols;
            const std::vector<TT> qm = mulPoly(q, {TT(-1), TT(1)});  // q(t)(t-1)
            const std::vector<TT> pp = mulPoly(p, {TT(1), TT(1)});   // p(t)(t+1)
            std::size_t rows = 0;
            for (int j = 0; j <= da; ++j) {
                std::vector<TT> c = mulPoly(qm, basis(j, da));
                c.insert(c.begin(), static_cast<std::size_t>(db), TT(0));
                rows = std::max(rows, c.size());
                for (TT& v : c) v = -v;
                cols.push_back(std::move(c));
            }
            for (int j = 0; j <= db; ++j) {
                std::vector<TT> c = mulPoly(pp, basis(j, db));
                c.insert(c.begin(), static_cast<std::size_t>(da), TT(0));
                rows = std::max(rows, c.size());
                cols.push_back(std::move(c));
            }
            const int ncols = da + db + 2;
            std::vector<std::vector<TT>> m(rows, std::vector<TT>(static_cast<std::size_t>(ncols), TT(0)));
            TT mScale = 0;
            for (int c2 = 0; c2 < ncols; ++c2)
                for (std::size_t r2 = 0; r2 < cols[static_cast<std::size_t>(c2)].size(); ++r2) {
                    m[r2][static_cast<std::size_t>(c2)] = cols[static_cast<std::size_t>(c2)][r2];
                    mScale = std::max(mScale, std::abs(m[r2][static_cast<std::size_t>(c2)]));
                }
            if (mScale == 0) continue;
            // Gauss-Jordan to RREF, homogeneous system
            std::vector<int> pivotCol;
            std::size_t row = 0;
            for (int c2 = 0; c2 < ncols && row < rows; ++c2) {
                std::size_t piv = row;
                for (std::size_t r2 = row + 1; r2 < rows; ++r2)
                    if (std::abs(m[r2][static_cast<std::size_t>(c2)]) >
                        std::abs(m[piv][static_cast<std::size_t>(c2)])) piv = r2;
                if (std::abs(m[piv][static_cast<std::size_t>(c2)]) <= TT(1e-11) * mScale)
                    continue;
                std::swap(m[piv], m[row]);
                const TT pv = m[row][static_cast<std::size_t>(c2)];
                for (int k = 0; k < ncols; ++k)
                    m[row][static_cast<std::size_t>(k)] /= pv;
                for (std::size_t r2 = 0; r2 < rows; ++r2) {
                    if (r2 == row) continue;
                    const TT f2 = m[r2][static_cast<std::size_t>(c2)];
                    if (f2 == 0) continue;
                    for (int k = 0; k < ncols; ++k)
                        m[r2][static_cast<std::size_t>(k)] -=
                            f2 * m[row][static_cast<std::size_t>(k)];
                }
                pivotCol.push_back(c2);
                ++row;
            }
            std::vector<bool> isPivot(static_cast<std::size_t>(ncols), false);
            for (int c2 : pivotCol) isPivot[static_cast<std::size_t>(c2)] = true;
            for (int freeCol = 0; freeCol < ncols; ++freeCol) {
                if (isPivot[static_cast<std::size_t>(freeCol)]) continue;
                std::vector<TT> sol(static_cast<std::size_t>(ncols), TT(0));
                sol[static_cast<std::size_t>(freeCol)] = TT(1);
                for (std::size_t r2 = 0; r2 < pivotCol.size(); ++r2)
                    sol[static_cast<std::size_t>(pivotCol[r2])] =
                        -m[r2][static_cast<std::size_t>(freeCol)];
                std::vector<TT> Acoef(sol.begin(), sol.begin() + da + 1);
                std::vector<TT> Bcoef(sol.begin() + da + 1, sol.end());
                TT aSc = 0, bSc = 0;
                for (TT v : Acoef) aSc = std::max(aSc, std::abs(v));
                for (TT v : Bcoef) bSc = std::max(bSc, std::abs(v));
                if (aSc == 0 || bSc == 0) continue;
                // verify the identity with the original columns
                TT res = 0;
                for (std::size_t r2 = 0; r2 < rows; ++r2) {
                    TT s = 0;
                    for (int c2 = 0; c2 < ncols; ++c2)
                        if (r2 < cols[static_cast<std::size_t>(c2)].size())
                            s += cols[static_cast<std::size_t>(c2)][r2] *
                                 sol[static_cast<std::size_t>(c2)];
                    res = std::max(res, std::abs(s));
                }
                if (res > TT(1e-10) * mScale) continue;
                trim(Acoef); trim(Bcoef);
                const TT gain = cf / (TT(2) *
                    static_cast<TT>(sqrtl(static_cast<long double>(R[4]))));
                if (!std::isfinite(static_cast<double>(gain)) || gain == 0)
                    return NIL;
                const Id denom = mul(mul(fromCoefT<TT>(Bcoef, 0),
                                         add(X, cst(4))),
                                     mk(Op::Sqrt, add(X, cst(static_cast<long double>(acoef + TT(2))))));
                const Id H = mul(cst(static_cast<long double>(gain)),
                                 dv(fromCoefT<TT>(Acoef, 0), denom));
                const Id G = antider(H, depth + 1);
                if (G == NIL) return NIL;
                const Id wNode = ipw(sub(X, dv(cst(1), X)), 2);
                std::unordered_map<Id, Id> memo;
                const Id resId = substX(G, wNode, memo);
                if (resId == NIL) return NIL;
                return mul(dv(X, mk(Op::Abs, X)), resId);
            }
        }
    }
    return NIL;
}


// Round 411 (integration, night 12/12, part 74): fractional power of
// a cubic with a double root, int cf * (A*(x-r)^2*(x-s))^e dx,
// r != s, e = p/2 (p odd, A > 0) or e = p/3 (p not a multiple of 3).
// Chebyshev binomial cases: with alpha = e (for x-s) and beta = 2e
// (for x-r), either beta is an integer (e = p/2) or alpha+beta = 3e
// is an integer (e = p/3).
//   e = p/2: u = sqrt(x-s), F = cf*A^e*sign(x-r)*G(u),
//     G' = 2*u^(p+1)*(u^2+d)^p, d = s-r (the sign factor turns
//     (x-r)^p into |x-r|^p, p odd).
//   e = p/3: u = ((x-s)/(x-r))^(1/3) (real cube root),
//     F = cf*A^e*G(u), G' = 3*d*(-d)^p*u^(p+2)/(u^3-1)^(p+2),
//     with A^e read as (real cbrt A)^p.
// G is rational in u and closed by antider() recursion. Covers the
// five Timofeev lines 1/(x^3-5x^2+3x+9)^e, e in
// {1/2, 3/2, 1/3, 2/3, 4/3} (cubic = (x+1)(x-3)^2).
// Domain/branch: e = p/2 needs A > 0 and x >= s (where the
// integrand is real); the sign(x-r) factor keeps each side of r
// correct. e = p/3 uses the real cube root throughout, valid on
// each interval avoiding r and s. At poles it returns the
// antiderivative difference, as in the other rules.
template <typename TT> inline Id Engine::doubleRootCubicPowAntiderT(Id i, int depth) {
    if (depth > 20) return NIL;
    TT cf = TT(1), expo = TT(0);
    std::vector<TT> P;
    bool haveP = false;
    std::function<bool(Id, int, int)> collect = [&](Id f, int sgn, int dc) -> bool {
        if (dc > 24) return false;
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return cf != 0 && std::isfinite(static_cast<double>(cf));
            }
            case Op::Neg: cf = -cf; return collect(fn.a, sgn, dc + 1);
            case Op::Mul: return collect(fn.a, sgn, dc + 1) && collect(fn.b, sgn, dc + 1);
            case Op::Div: return collect(fn.a, sgn, dc + 1) && collect(fn.b, -sgn, dc + 1);
            case Op::Sqrt:
                if (!haveP && polyCoefT<TT>(fn.a, P)) {
                    haveP = true; expo = TT(sgn) / TT(2); return true;
                }
                return false;
            case Op::Pow: {
                if (haveP || t[fn.b].hasX) return false;
                const long double e = evalAtL(fn.b, 0.37L);
                if (!std::isfinite(static_cast<double>(e))) return false;
                if (!polyCoefT<TT>(fn.a, P)) return false;
                haveP = true; expo = TT(sgn) * static_cast<TT>(e);
                return true;
            }
            default: return false;
        }
    };
    if (!collect(i, 1, 0) || !haveP || cf == 0) return NIL;
    while (P.size() > 1 && P.back() == 0) P.pop_back();
    if (P.size() != 4) return NIL;
    const TT A = P[3];
    if (A == 0) return NIL;
    // exponent must be p/2 (p odd) or p/3 (p % 3 != 0), small
    int pnum = 0, qden = 0;
    for (int q : {2, 3}) {
        const TT pq = expo * TT(q);
        const long long pr = llround(static_cast<long double>(pq));
        if (std::abs(pq - TT(pr)) <= TT(1e-12) * (TT(1) + std::abs(pq)) &&
            pr != 0 && pr % q != 0 && pr >= -11 && pr <= 11) {
            pnum = static_cast<int>(pr); qden = q; break;
        }
    }
    if (qden == 0) return NIL;
    if (qden == 2 && A <= 0) return NIL;
    // double root r: common root of P and P' (roots of P' are r and
    // (r+2s)/3); s from the root sum 2r+s = -P[2]/A.
    const TT disc = TT(4) * P[2] * P[2] - TT(12) * A * P[1];
    TT pScale = 0;
    for (TT v : P) pScale = std::max(pScale, std::abs(v));
    if (disc < -TT(1e-12) * pScale * pScale) return NIL;
    const TT sq = disc <= 0 ? TT(0)
        : static_cast<TT>(sqrtl(static_cast<long double>(disc)));
    TT r = 0, sroot = 0;
    bool found = false;
    for (int cand = 0; cand < 2 && !found; ++cand) {
        const TT rc = (-TT(2) * P[2] + (cand ? -sq : sq)) / (TT(6) * A);
        const TT sc = -P[2] / A - TT(2) * rc;
        // reconstruct A*(x-rc)^2*(x-sc) and compare coefficients
        const TT c2 = -A * (TT(2) * rc + sc);
        const TT c1 = A * (rc * rc + TT(2) * rc * sc);
        const TT c0 = -A * rc * rc * sc;
        const TT tol = TT(1e-11) * pScale;
        if (std::abs(c2 - P[2]) <= tol && std::abs(c1 - P[1]) <= tol &&
            std::abs(c0 - P[0]) <= tol) {
            r = rc; sroot = sc; found = true;
        }
    }
    if (!found) return NIL;
    const TT d = sroot - r;
    const TT rsScale = TT(1) + std::abs(r) + std::abs(sroot);
    if (std::abs(d) <= TT(1e-12) * rsScale) return NIL;  // triple root
    auto mulPoly = [](const std::vector<TT>& u, const std::vector<TT>& v) {
        std::vector<TT> out(u.size() + v.size() - 1, TT(0));
        for (std::size_t a2 = 0; a2 < u.size(); ++a2)
            for (std::size_t b2 = 0; b2 < v.size(); ++b2)
                out[a2 + b2] += u[a2] * v[b2];
        return out;
    };
    auto powPoly = [&](const std::vector<TT>& base, int n) {
        std::vector<TT> out = {TT(1)};
        for (int k = 0; k < n; ++k) out = mulPoly(out, base);
        return out;
    };
    auto shiftPoly = [](std::vector<TT> v, int sh) {
        if (sh > 0) v.insert(v.begin(), static_cast<std::size_t>(sh), TT(0));
        return v;
    };
    std::vector<TT> num = {TT(1)}, den = {TT(1)};
    TT gain = cf;
    Id uNode = NIL;
    bool signFactor = false;
    if (qden == 2) {
        gain *= TT(2) * static_cast<TT>(powl(static_cast<long double>(A),
                                             static_cast<long double>(expo)));
        // u^(p+1) * (u^2+d)^p
        if (pnum + 1 >= 0) num = shiftPoly(num, pnum + 1);
        else den = shiftPoly(den, -(pnum + 1));
        if (pnum > 0) num = mulPoly(num, powPoly({d, TT(0), TT(1)}, pnum));
        else den = mulPoly(den, powPoly({d, TT(0), TT(1)}, -pnum));
        uNode = mk(Op::Sqrt, sub(X, cst(static_cast<long double>(sroot))));
        signFactor = true;
    } else {
        TT aPow = static_cast<TT>(powl(fabsl(static_cast<long double>(A)),
                                       static_cast<long double>(expo)));
        if (A < 0 && (pnum % 2 != 0)) aPow = -aPow;
        TT mdPow = TT(1);
        for (int k = 0; k < (pnum > 0 ? pnum : -pnum); ++k) mdPow *= -d;
        if (pnum < 0) mdPow = TT(1) / mdPow;
        gain *= aPow * TT(3) * d * mdPow;
        // u^(p+2) / (u^3-1)^(p+2)
        const int m = pnum + 2;
        if (m >= 0) {
            num = shiftPoly(num, m);
            den = mulPoly(den, powPoly({TT(-1), TT(0), TT(0), TT(1)}, m));
        } else {
            den = shiftPoly(den, -m);
            num = mulPoly(num, powPoly({TT(-1), TT(0), TT(0), TT(1)}, -m));
        }
        const Id ratio = dv(sub(X, cst(static_cast<long double>(sroot))),
                            sub(X, cst(static_cast<long double>(r))));
        uNode = mk(Op::Pow, ratio, cst(1.0L / 3.0L));
    }
    if (gain == 0 || !std::isfinite(static_cast<double>(gain))) return NIL;
    const Id H = mul(cst(static_cast<long double>(gain)),
                     dv(fromCoefT<TT>(num, 0), fromCoefT<TT>(den, 0)));
    const Id G = antider(H, depth + 1);
    if (G == NIL) return NIL;
    std::unordered_map<Id, Id> memo;
    Id res = substX(G, uNode, memo);
    if (res == NIL) return NIL;
    if (signFactor) {
        const Id xr = sub(X, cst(static_cast<long double>(r)));
        res = mul(dv(xr, mk(Op::Abs, xr)), res);
    }
    return res;
}

// Round 348 (rank 3, general integration, part 11): inverse-trig
// substitution u = F(L), F in {asin, acos, atan}, L = a*x+b affine:
//   int cf * F(L)^r / sqrt(k*(1-L^2)) dx   (asin/acos, k > 0)
//   int cf * F(L)^r / (k*(1+L^2)) dx       (atan, k != 0)
// dF/dx = +/-a/sqrt(1-L^2) (asin +, acos -), resp. a/(1+L^2), so the
// integral is cf/(s*a*sqrt(k)) * F^(r+1)/(r+1) (resp. cf/(a*k) * ...),
// and (cf/(s*a*sqrt(k))) * ln|F| when r = -1. The denominator
// polynomial only has to be proportional to 1-L^2 (resp. 1+L^2):
// e.g. sqrt(4-x^2) with L = x/2. r may be any real (integer PowI or
// fractional Pow). Domain/branch: valid wherever the integrand is
// real (for asin/acos the sqrt forces |L| <= 1; fractional powers of
// F keep F's own domain); at poles of F^r the form returns the
// difference of the antiderivative, as in the other rules. Covers
// the Timofeev lines atan(x)^3/(1+x^2), 1/(acos(x)^3*sqrt(1-x^2))
// and asin(x/2)^(3/2)/sqrt(4-x^2).
template <typename TT> inline Id Engine::invTrigSubstT(Id i) {
    TT cf = TT(1), r = TT(0);
    bool haveR = false, haveD = false, dSqrt = false;
    Id F = NIL, L = NIL, Dq = NIL;
    Op fop = Op::Var;
    auto setF = [&](Id f) -> bool {
        if (F == NIL) { F = f; fop = t[f].op; L = t[f].a; return true; }
        return f == F;
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return true;
            }
            case Op::Neg:
                cf = -cf;
                return collect(fn.a, sgn);
            case Op::Mul:
                return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div:
                return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::Asin: case Op::Acos: case Op::Atan:
                if (!setF(f)) return false;
                r += TT(sgn);
                haveR = true;
                return true;
            case Op::PowI: {
                const Node bn = t[fn.a];
                if (bn.op == Op::Asin || bn.op == Op::Acos || bn.op == Op::Atan) {
                    if (!setF(fn.a)) return false;
                    r += TT(sgn * fn.n);
                    haveR = true;
                    return true;
                }
                if (sgn * fn.n == -1 && !haveD) {
                    haveD = true;
                    if (bn.op == Op::Sqrt) { dSqrt = true; Dq = bn.a; }
                    else { dSqrt = false; Dq = fn.a; }
                    return true;
                }
                return false;
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const TT e = static_cast<TT>(t[fn.b].v);
                const Node bn = t[fn.a];
                if (bn.op == Op::Asin || bn.op == Op::Acos || bn.op == Op::Atan) {
                    if (!setF(fn.a)) return false;
                    r += TT(sgn) * e;
                    haveR = true;
                    return true;
                }
                if (!haveD) {
                    const long double el = static_cast<long double>(e) * sgn;
                    if (fabsl(el + 0.5L) <= 1e-12L) { haveD = true; dSqrt = true; Dq = fn.a; return true; }
                    if (fabsl(el + 1.0L) <= 1e-12L) { haveD = true; dSqrt = false; Dq = fn.a; return true; }
                }
                return false;
            }
            case Op::Sqrt:
                if (sgn < 0 && !haveD) { haveD = true; dSqrt = true; Dq = fn.a; return true; }
                return false;
            case Op::Add: case Op::Sub:
                if (sgn < 0 && !haveD) { haveD = true; dSqrt = false; Dq = f; return true; }
                return false;
            default:
                return false;
        }
    };
    if (!collect(i, 1)) return NIL;
    if (!haveR || !haveD || F == NIL || cf == 0 || L == NIL) return NIL;
    if ((fop == Op::Atan) == dSqrt) return NIL;  // atan <-> (1+L^2), asin/acos <-> sqrt
    TT a, b;
    if (!linT<TT>(L, a, b) || a == 0) return NIL;
    std::vector<TT> dc;
    if (!polyCoefT<TT>(Dq, dc)) return NIL;
    while (dc.size() < 3) dc.push_back(TT(0));
    if (dc.size() > 3) return NIL;
    TT tg[3];
    if (dSqrt) { tg[0] = TT(1) - b * b; tg[1] = -TT(2) * a * b; tg[2] = -a * a; }
    else { tg[0] = TT(1) + b * b; tg[1] = TT(2) * a * b; tg[2] = a * a; }
    int j = 0;
    for (int k2 = 1; k2 < 3; ++k2)
        if (fabsl(static_cast<long double>(tg[k2])) > fabsl(static_cast<long double>(tg[j]))) j = k2;
    if (tg[j] == 0) return NIL;
    const TT kk = dc[j] / tg[j];
    if (kk == 0) return NIL;
    if (dSqrt && kk < 0) return NIL;
    for (int k2 = 0; k2 < 3; ++k2) {
        const long double want = static_cast<long double>(kk * tg[k2]);
        const long double got = static_cast<long double>(dc[k2]);
        if (fabsl(got - want) > 1e-12L * (1.0L + fabsl(got) + fabsl(want))) return NIL;
    }
    TT scale = a * (dSqrt ? TT(std::sqrt(static_cast<long double>(kk))) : kk);
    if (fop == Op::Acos) scale = -scale;
    const TT coef = cf / scale;
    if (!std::isfinite(static_cast<double>(coef)) || coef == 0) return NIL;
    if (fabsl(static_cast<long double>(r) + 1.0L) <= 1e-15L)
        return mul(cst(static_cast<long double>(coef)), lnAbs(F));
    const TT e = r + TT(1);
    if (fabsl(static_cast<long double>(e)) > 64.0L) return NIL;
    const TT coefE = coef / e;
    if (!std::isfinite(static_cast<double>(coefE)) || coefE == 0) return NIL;
    const long double er = roundl(static_cast<long double>(e));
    if (fabsl(static_cast<long double>(e) - er) <= 1e-12L && fabsl(er) <= 1000000.0L)
        return mul(cst(static_cast<long double>(coefE)), ipw(F, static_cast<int>(er)));
    return mul(cst(static_cast<long double>(coefE)), mk(Op::Pow, F, cst(static_cast<long double>(e))));
}
// Round 349 (rank 3, general integration, part 12): monomial over
// sqrt(1-L^2), L = a*x+b: int x^n/sqrt(1-L^2) dx for integer n.
// n >= 0: expand x^n = ((L-b)/a)^n in L and reduce J_j =
// int L^j/sqrt(1-L^2) dL via J_0 = asin(L), J_1 = -sqrt(1-L^2),
// J_j = ((j-1)*J_{j-2} - L^{j-1}*sqrt(1-L^2))/j, dx = dL/a.
// n < 0 (only b == 0, L = a*x): seeds I_{-1} = -(1/2)ln((1+S)/(1-S))
// and I_{-2} = -S/x (S = sqrt(1-L^2)), then downward recurrence
// I_k = (x^{k+1}*S + (k+2)*a^2*I_{k+2})/(k+1) from
// d/dx[x^{k+1}*S] = ((k+1)*x^k - (k+2)*a^2*x^{k+2})/S.
// Domain/branch: valid wherever the integrand is real (|L| <= 1);
// the ln form in I_{-1} is positive-argument on that domain.
template <typename TT> inline Id Engine::invSqrtMonoAntiderT(int n, Id L, TT a, TT b) {
    if (a == TT(0) || n < -8 || n > 16) return NIL;
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    const Id S = mk(Op::Sqrt, sub(cst(1), ipw(L, 2)));
    if (n >= 0) {
        std::vector<Id> J(static_cast<std::size_t>(n) + 1, NIL);
        J[0] = mk(Op::Asin, L);
        if (n >= 1) J[1] = ng(S);
        for (int j = 2; j <= n; ++j)
            J[static_cast<std::size_t>(j)] =
                dv(sub(mul(C(TT(j - 1)), J[static_cast<std::size_t>(j - 2)]),
                       mul(ipw(L, j - 1), S)),
                   C(TT(j)));
        TT apow = TT(1);
        for (int j = 0; j < n; ++j) apow *= a;
        Id sum = NIL;
        TT binom = TT(1);
        for (int j = 0; j <= n; ++j) {
            TT nb = TT(1);
            for (int j2 = 0; j2 < n - j; ++j2) nb *= -b;
            const TT coef = binom * nb / apow / a;
            if (coef != TT(0)) {
                const Id term = mul(C(coef), J[static_cast<std::size_t>(j)]);
                sum = sum == NIL ? term : add(sum, term);
            }
            binom = binom * TT(n - j) / TT(j + 1);
        }
        return sum;
    }
    if (b != TT(0)) return NIL;
    const Id ratio = dv(add(cst(1), S), sub(cst(1), S));
    std::vector<Id> I;
    I.push_back(mul(C(TT(-0.5)), mk(Op::Ln, ratio)));  // I_{-1}
    if (n == -1) return I[0];
    I.push_back(ng(dv(S, X)));  // I_{-2}
    if (n == -2) return I[1];
    for (int k = -3; k >= n; --k) {
        const TT kk = TT(k);
        const Id Ik2 = I[static_cast<std::size_t>(-k - 3)];
        const Id term = dv(add(mul(ipw(X, k + 1), S),
                               mul(C((kk + TT(2)) * a * a), Ik2)),
                           C(kk + TT(1)));
        I.push_back(term);
    }
    return I.back();
}
// Round 349 (rank 3, general integration, part 12): integration by
// parts for int cf * P(x) * x^m * F(L) dx, F in {asin, acos, atan},
// L = a*x+b affine (a != 0), P a polynomial of degree <= 3 (built
// from the polynomial factors), m an integer in [-6, 8]. Per term
// e = j+m (e != -1): with A_e = x^{e+1}/(e+1),
//   int cf_j*x^e*F dx = cf_j*A_e*F - int cf_j*A_e*F' dx,
// F' = +/-a/sqrt(1-L^2) (asin/acos; monomials via
// invSqrtMonoAntiderT) resp. a/(1+L^2) (atan; rational via
// ratIntegrateT). e == -1 (int F(L)/x dx) is non-elementary
// (dilog / inverse-tangent integral) and stays in quadrature;
// asin/acos with e+1 < 0 needs b == 0 (see invSqrtMonoAntiderT).
// Domain/branch: valid wherever the integrand is real; at poles
// the form returns the difference of the antiderivative, as in the
// other rules. Called after invTrigSubstT at both sites, so it
// does not shadow the round-348 forms. Covers the Timofeev lines
// asin(x)/x^2 and atan(x)*(1+x^2)/x^2, atan(x)*(1+x^2)/x^5.
template <typename TT> inline Id Engine::invTrigPolyAntiderT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1);
    int mono = 0;
    std::vector<TT> coef{TT(1)};
    Id F = NIL, L = NIL;
    Op fop = Op::Var;
    auto mulPoly = [&](Id f) -> bool {
        std::vector<TT> pc;
        if (!polyCoefT<TT>(f, pc)) return false;
        if (coef.size() + pc.size() - 1 > 4) return false;
        std::vector<TT> nc(coef.size() + pc.size() - 1, TT(0));
        for (std::size_t j = 0; j < coef.size(); ++j)
            for (std::size_t k = 0; k < pc.size(); ++k) nc[j + k] += coef[j] * pc[k];
        coef = std::move(nc);
        return true;
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return true;
            }
            case Op::Neg:
                cf = -cf;
                return collect(fn.a, sgn);
            case Op::Mul:
                return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div:
                return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::Asin: case Op::Acos: case Op::Atan:
                if (sgn > 0 && F == NIL) { F = f; fop = fn.op; L = fn.a; return true; }
                return false;
            case Op::Var:
                mono += sgn;
                return mono >= -6 && mono <= 8;
            case Op::PowI: {
                if (t[fn.a].op == Op::Var) {
                    mono += sgn * fn.n;
                    return mono >= -6 && mono <= 8;
                }
                return sgn > 0 && mulPoly(f);
            }
            case Op::Pow: {
                if (t[fn.a].op == Op::Var && !t[fn.b].hasX) {
                    const long double er = roundl(t[fn.b].v);
                    if (fabsl(t[fn.b].v - er) > 1e-12L) return false;
                    mono += sgn * static_cast<int>(er);
                    return mono >= -6 && mono <= 8;
                }
                return false;
            }
            default:
                return sgn > 0 && mulPoly(f);
        }
    };
    if (!collect(i, 1)) return NIL;
    if (F == NIL || L == NIL || cf == 0) return NIL;
    if (!std::isfinite(static_cast<double>(cf))) return NIL;
    TT a, b;
    if (!linT<TT>(L, a, b) || a == 0) return NIL;
    // b != 0 stays in quadrature: the atan(x+b) terms generated
    // inside higher antiderivatives of ln(quadratic) (e.g.
    // int(ln(1+(x+9)^2),4)) showed catastrophic cancellation
    // through this rule (--rand 500 worst diff 2.44e-14 ->
    // 6.38e-13, the same signature as rounds 7/8). All current
    // targets have L = a*x.
    if (b != TT(0)) return NIL;
    Id sum = NIL;
    for (std::size_t j = 0; j < coef.size(); ++j) {
        if (coef[j] == TT(0)) continue;
        const int e = static_cast<int>(j) + mono;
        if (e == -1) return NIL;
        const TT cfj = cf * coef[j];
        const Id Ae = dv(ipw(X, e + 1), C(TT(e + 1)));
        Id term = mul(mul(C(cfj), Ae), F);
        if (fop == Op::Atan) {
            const TT scale = cfj * a / TT(e + 1);
            const TT dbase[3] = {TT(1) + b * b, TT(2) * a * b, a * a};
            std::vector<TT> N, D;
            if (e + 1 >= 0) {
                N.assign(static_cast<std::size_t>(e + 2), TT(0));
                N[static_cast<std::size_t>(e + 1)] = scale;
                D.assign(dbase, dbase + 3);
            } else {
                const std::size_t sh = static_cast<std::size_t>(-(e + 1));
                N = {scale};
                D.assign(sh + 3, TT(0));
                for (int k = 0; k < 3; ++k) D[sh + static_cast<std::size_t>(k)] = dbase[k];
            }
            const Id r = ratIntegrateT<TT>(N, D);
            if (r == NIL) return NIL;
            term = sub(term, r);
        } else {
            const TT s = fop == Op::Asin ? TT(1) : TT(-1);
            const Id J = invSqrtMonoAntiderT<TT>(e + 1, L, a, b);
            if (J == NIL) return NIL;
            const Id corr = mul(C(cfj * s * a / TT(e + 1)), J);
            term = sub(term, corr);
        }
        sum = sum == NIL ? term : add(sum, term);
    }
    return sum;
}
// Round 350 (rank 3, general integration, part 13): double parts
// for int cf * P(x) * x^m * F(L)^2 dx, F in {asin, acos, atan},
// L = a*x (b == 0, same guard as round 349), P polynomial of
// degree <= 3, m integer in [-6, 8]. Per term e = j+m (!= -1),
// n = e+1:
//   int x^e F^2 dx = a^{-(e+1)} * I_e(L),
//   I_e = L^n/n * F^2 - (2/n) * K_n   (atan, F' = 1/(1+L^2))
//   I_e = L^n/n * F^2 - (2s/n) * K_n  (asin/acos, F' = s/S)
// with K_n = int L^n * F * F' dL by parts again: B_n =
// int L^n/(1+L^2) dL = Qint(L) + beta_n*F (atan; even n only),
// resp. B_n = int L^n/S dL = P_n(L)*S + c_n*asin(L) (asin/acos,
// S = sqrt(1-L^2); J recurrence of invSqrtMonoAntiderT, downward
// even chain for n < 0). Elementary only for: asin/acos with
// e >= 0 or e odd (odd n < 0 carries the ln((1+S)/(1-S)) chain
// into int B_n/S, non-elementary); atan with e odd (n even;
// odd n carries ln(1+L^2)/(1+L^2), Ti2). Other parities stay in
// quadrature. Domain/branch: valid wherever the integrand is
// real; at poles the form returns the difference of the
// antiderivative, as in the other rules.
template <typename TT> inline Id Engine::invTrigSqPolyAntiderT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1);
    int mono = 0, fcnt = 0;
    std::vector<TT> coef{TT(1)};
    Id F = NIL, L = NIL;
    Op fop = Op::Var;
    auto mulPoly = [&](Id f) -> bool {
        std::vector<TT> pc;
        if (!polyCoefT<TT>(f, pc)) return false;
        if (coef.size() + pc.size() - 1 > 4) return false;
        std::vector<TT> nc(coef.size() + pc.size() - 1, TT(0));
        for (std::size_t j = 0; j < coef.size(); ++j)
            for (std::size_t k = 0; k < pc.size(); ++k) nc[j + k] += coef[j] * pc[k];
        coef = std::move(nc);
        return true;
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return true;
            }
            case Op::Neg:
                cf = -cf;
                return collect(fn.a, sgn);
            case Op::Mul:
                return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div:
                return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::Asin: case Op::Acos: case Op::Atan:
                if (sgn <= 0) return false;
                if (F == NIL) { F = f; fop = fn.op; L = fn.a; }
                else if (f != F) return false;
                return ++fcnt <= 2;
            case Op::Var:
                mono += sgn;
                return mono >= -6 && mono <= 8;
            case Op::PowI: {
                const Node bn = t[fn.a];
                if (bn.op == Op::Asin || bn.op == Op::Acos || bn.op == Op::Atan) {
                    if (sgn <= 0 || fn.n != 2) return false;
                    if (F == NIL) { F = fn.a; fop = bn.op; L = bn.a; }
                    else if (fn.a != F) return false;
                    fcnt += 2;
                    return fcnt <= 2;
                }
                if (bn.op == Op::Var) {
                    mono += sgn * fn.n;
                    return mono >= -6 && mono <= 8;
                }
                return sgn > 0 && mulPoly(f);
            }
            case Op::Pow: {
                if (t[fn.a].op == Op::Var && !t[fn.b].hasX) {
                    const long double er = roundl(t[fn.b].v);
                    if (fabsl(t[fn.b].v - er) > 1e-12L) return false;
                    mono += sgn * static_cast<int>(er);
                    return mono >= -6 && mono <= 8;
                }
                return false;
            }
            default:
                return sgn > 0 && mulPoly(f);
        }
    };
    if (!collect(i, 1)) return NIL;
    if (F == NIL || L == NIL || cf == 0 || fcnt != 2) return NIL;
    if (!std::isfinite(static_cast<double>(cf))) return NIL;
    TT a, b;
    if (!linT<TT>(L, a, b) || a == 0) return NIL;
    if (b != TT(0)) return NIL;  // round-349 guard (cancellation)
    const Id F2 = ipw(F, 2);
    const Id S = mk(Op::Sqrt, sub(cst(1), ipw(L, 2)));
    const Id asinL = mk(Op::Asin, L);
    // Laurent poly in L as coeff array, index = pow + 32.
    auto polyNode = [&](const TT* pc) -> Id {
        Id s = NIL;
        for (int p = -32; p < 32; ++p) {
            const TT c = pc[p + 32];
            if (c == TT(0)) continue;
            const Id term = p == 0 ? C(c) : mul(C(c), ipw(L, p));
            s = s == NIL ? term : add(s, term);
        }
        return s;
    };
    auto intPolyNode = [&](const TT* pc) -> Id {
        Id s = NIL;
        for (int p = -32; p < 32; ++p) {
            const TT c = pc[p + 32];
            if (c == TT(0)) continue;
            const Id term = p == -1 ? mul(C(c), lnAbs(L))
                                    : mul(C(c / TT(p + 1)), ipw(L, p + 1));
            s = s == NIL ? term : add(s, term);
        }
        return s;
    };
    Id sum = NIL;
    for (std::size_t j = 0; j < coef.size(); ++j) {
        if (coef[j] == TT(0)) continue;
        const int e = static_cast<int>(j) + mono;
        if (e == -1) return NIL;
        const int n = e + 1;
        const TT cfj = cf * coef[j];
        Id Ie = dv(mul(ipw(L, n), F2), C(TT(n)));
        if (fop == Op::Atan) {
            if (e % 2 == 0) return NIL;  // n odd: ln(1+L^2) chain
            TT Qc[64] = {};
            TT beta = TT(1);
            if (n >= 0) {
                const int k = n / 2;
                beta = (k % 2) ? TT(-1) : TT(1);
                for (int ii = 0; ii < k; ++ii)
                    Qc[n - 2 - 2 * ii + 32] = (ii % 2) ? TT(-1) : TT(1);
            } else {
                const int k = -n / 2;
                beta = (k % 2) ? TT(-1) : TT(1);
                // 1/(L^{2k}(1+L^2)) = sum_j (-1)^j L^{-2k+2j}
                // + (-1)^k/(1+L^2)
                for (int jj = 0; jj < k; ++jj)
                    Qc[-2 * k + 2 * jj + 32] = (jj % 2) ? TT(-1) : TT(1);
            }
            // Qint = int Q dL (coeffs), B_n = Qint + beta*F.
            TT Qic[64] = {};
            for (int p = -32; p < 32; ++p)
                if (Qc[p + 32] != TT(0)) Qic[p + 1 + 32] = Qc[p + 32] / TT(p + 1);
            Id Bnode = intPolyNode(Qc);
            if (beta != TT(0)) {
                const Id bt = mul(C(beta), F);
                Bnode = Bnode == NIL ? bt : add(Bnode, bt);
            }
            if (Bnode == NIL) return NIL;
            // int Qint/(1+L^2) dL via ratIntegrateT in x:
            // dL = a dx, L = a*x, shift by -p0 for Laurent Qint.
            int p0 = 32, p1 = -32;
            for (int p = -32; p < 32; ++p)
                if (Qic[p + 32] != TT(0)) { p0 = std::min(p0, p); p1 = std::max(p1, p); }
            Id Rq = cst(0);
            if (p1 >= p0) {
                const int base = std::min(p0, 0);
                const int sz = std::max(p1 - base + 1, 3 - base);
                std::vector<TT> N(static_cast<std::size_t>(sz), TT(0));
                std::vector<TT> D(static_cast<std::size_t>(sz), TT(0));
                for (int p = p0; p <= p1; ++p)
                    N[static_cast<std::size_t>(p - base)] = Qic[p + 32] * powiT<TT>(a, p + 1);
                D[static_cast<std::size_t>(-base)] = TT(1);
                D[static_cast<std::size_t>(2 - base)] = a * a;
                Rq = ratIntegrateT<TT>(N, D);
                if (Rq == NIL) return NIL;
            }
            const Id Kn = sub(mul(Bnode, F),
                              add(Rq, mul(C(beta / TT(2)), F2)));
            Ie = sub(Ie, dv(mul(C(TT(2)), Kn), C(TT(n))));
        } else {
            if (e < 0 && e % 2 == 0) return NIL;  // ln chain
            const TT s = fop == Op::Asin ? TT(1) : TT(-1);
            TT Pc[64] = {};
            TT cc = TT(0);
            if (n >= 0) {
                TT Jm2[64] = {}, Jm1[64] = {};
                TT cm2 = TT(1), cm1 = TT(0);
                Jm1[32] = TT(-1);  // J_1 = -S
                if (n == 0) {
                    cc = TT(1);
                } else if (n == 1) {
                    for (int p = 0; p < 64; ++p) Pc[p] = Jm1[p];
                } else {
                    TT Jcur[64] = {};
                    TT ccur = TT(0);
                    for (int jj = 2; jj <= n; ++jj) {
                        for (int p = 0; p < 64; ++p)
                            Jcur[p] = (TT(jj - 1) * Jm2[p] - (p - 32 == jj - 1 ? TT(1) : TT(0))) / TT(jj);
                        ccur = TT(jj - 1) * cm2 / TT(jj);
                        for (int p = 0; p < 64; ++p) { Jm2[p] = Jm1[p]; Jm1[p] = Jcur[p]; }
                        cm2 = cm1; cm1 = ccur;
                    }
                    for (int p = 0; p < 64; ++p) Pc[p] = Jm1[p];
                    cc = cm1;
                }
            } else {
                Pc[-1 + 32] = TT(-1);  // B_{-2} = -S/L
                for (int m = -4; m >= n; m -= 2) {
                    TT NP[64] = {};
                    for (int p = 0; p < 64; ++p)
                        NP[p] = ((p - 32 == m + 1 ? TT(1) : TT(0)) + TT(m + 2) * Pc[p]) / TT(m + 1);
                    for (int p = 0; p < 64; ++p) Pc[p] = NP[p];
                }
                cc = TT(0);
            }
            Id Bnode = NIL;
            if (Id pn = polyNode(Pc); pn != NIL) Bnode = mul(pn, S);
            if (cc != TT(0)) {
                const Id ct = mul(C(cc), asinL);
                Bnode = Bnode == NIL ? ct : add(Bnode, ct);
            }
            if (Bnode == NIL) return NIL;
            Id intP = intPolyNode(Pc);
            if (cc != TT(0)) {
                const Id ct = mul(C(cc / TT(2)), ipw(asinL, 2));
                intP = intP == NIL ? ct : add(intP, ct);
            }
            const Id Kn = sub(mul(Bnode, F), mul(C(s), intP == NIL ? cst(0) : intP));
            Ie = sub(Ie, dv(mul(C(TT(2) * s), Kn), C(TT(n))));
        }
        const TT scale = cfj * powiT<TT>(a, -(e + 1));
        if (scale == TT(0) || !std::isfinite(static_cast<double>(scale))) return NIL;
        const Id term = mul(C(scale), Ie);
        sum = sum == NIL ? term : add(sum, term);
    }
    return sum;
}
// Round 351 (rank 3, general integration, part 14): integration
// by parts for int cf * P(x) * x^m * F(L) * Q^{h/2} dx,
// F in {asin, acos} (exponent exactly 1), L = a*x (b == 0, the
// round-349 guard), P polynomial of degree <= 3, m integer in
// [-6, 8], Q proportional (factor kk > 0) to 1-L^2 and
// h in {-5, -3, -1, 1, 3} (i.e. Q^{h/2} = 1/Q^{5/2}, 1/Q^{3/2},
// 1/sqrt(Q), sqrt(Q), Q^{3/2}). Per term e = j+m, in L
// (x = L/a, dx = dL/a, s = +1 asin / -1 acos, S = sqrt(1-L^2)):
//   int L^e F (1-L^2)^{h/2} dL = F*B_e - s * int (B_e/S) dL,
//   B_e = int L^e (1-L^2)^{h/2} dL
//       = P_e(L)*Base + c_e*asin(L),
// Base = S (h >= -1) resp. (1-L^2)^{(h+2)/2} (h = -3, -5).
// B_e by the reduction (from d/dL[L^{e-1}(1-L^2)^{(h+2)/2}])
//   (e-1)B_{e-2} - (e+h+1)B_e = L^{e-1}(1-L^2)^{(h+2)/2},
// seeds B_0/B_1 per h (direct formulas, checked against sympy),
// the singular steps e = -h-1 (h = -3, e = 2: B_2 = L/S - asin;
// h = -5, e = 4: B_4 = (4L^3/3 - L)/(1-L^2)^{3/2} + asin) by
// direct seeds, and for e < 0 (even only) the downward chain
// from B_{-2} (h = -1: -S/L; h = 1: -S/L - asin;
// h = 3: -S/L - (L/2)S - (3/2)asin).
// int B_e/S dL: h >= -1: int P_e dL + c_e asin^2/2 (Laurent int,
// ln|L| for the L^-1 term); h = -3/-5 (e >= 0 only): rational
// int P_e/(1-L^2)^m dL by division (m = 1 resp. 2; remainder
// basis int dL/(1-L^2) = atanh, int L dL/(1-L^2) = -(1/2)ln|1-L^2|,
// int dL/(1-L^2)^2 = L/(2(1-L^2)) + atanh/2,
// int L dL/(1-L^2)^2 = 1/(2(1-L^2))) plus c_e asin^2/2.
// e < 0 odd is excluded for every h: B_e then carries
// -(1/2)ln((1+S)/(1-S)), whose integral against 1/S is
// non-elementary (Clausen). Domain/branch: valid wherever the
// integrand is real (|L| <= 1 for asin/acos; lnAbs forms as
// written); at poles the form returns the difference of the
// antiderivative, as in the other rules. No polynomial expansion
// in x beyond deg P <= 3 -- not the forbidden parts rule (7/8).
template <typename TT> inline Id Engine::invTrigSqrtPolyAntiderT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1);
    int mono = 0, fcnt = 0;
    std::vector<TT> coef{TT(1)};
    Id F = NIL, L = NIL, Qnode = NIL;
    Op fop = Op::Var;
    bool haveQ = false;
    int qExp2 = 0;  // twice the exponent of Q
    auto setQ = [&](int e2, Id q) -> bool {
        if (haveQ) {
            if (q != Qnode) return false;
            qExp2 += e2;
            return true;
        }
        haveQ = true;
        Qnode = q;
        qExp2 = e2;
        return true;
    };
    auto mulPoly = [&](Id f) -> bool {
        std::vector<TT> pc;
        if (!polyCoefT<TT>(f, pc)) return false;
        if (coef.size() + pc.size() - 1 > 4) return false;
        std::vector<TT> nc(coef.size() + pc.size() - 1, TT(0));
        for (std::size_t j = 0; j < coef.size(); ++j)
            for (std::size_t k = 0; k < pc.size(); ++k) nc[j + k] += coef[j] * pc[k];
        coef = std::move(nc);
        return true;
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return true;
            }
            case Op::Neg:
                cf = -cf;
                return collect(fn.a, sgn);
            case Op::Mul:
                return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div:
                return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::Asin: case Op::Acos:
                if (sgn <= 0) return false;
                if (F == NIL) { F = f; fop = fn.op; L = fn.a; }
                else if (f != F) return false;
                return ++fcnt <= 1;
            case Op::Var:
                mono += sgn;
                return mono >= -6 && mono <= 8;
            case Op::Sqrt:
                return setQ(sgn, fn.a);
            case Op::PowI: {
                const Node bn = t[fn.a];
                if (bn.op == Op::Asin || bn.op == Op::Acos) return false;
                if (bn.op == Op::Var) {
                    mono += sgn * fn.n;
                    return mono >= -6 && mono <= 8;
                }
                if (bn.op == Op::Sqrt) return setQ(sgn * fn.n, bn.a);
                return sgn > 0 && mulPoly(f);
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                const Node bn = t[fn.a];
                if (bn.op == Op::Var) {
                    const long double er = roundl(ev);
                    if (fabsl(ev - er) > 1e-12L) return false;
                    mono += sgn * static_cast<int>(er);
                    return mono >= -6 && mono <= 8;
                }
                const long double e2d = (bn.op == Op::Sqrt ? TT(1) : TT(2)) * ev * sgn;
                const long double e2r = roundl(e2d);
                if (fabsl(e2d - e2r) > 1e-12L || fabsl(e2r) > 1000.0L) return false;
                const int e2 = static_cast<int>(e2r);
                if (e2 % 2 == 0) return sgn > 0 && mulPoly(f);
                return setQ(e2, bn.op == Op::Sqrt ? bn.a : fn.a);
            }
            default:
                return sgn > 0 && mulPoly(f);
        }
    };
    if (!collect(i, 1)) return NIL;
    if (F == NIL || L == NIL || cf == 0 || fcnt != 1 || !haveQ) return NIL;
    if (fop != Op::Asin && fop != Op::Acos) return NIL;
    if (!std::isfinite(static_cast<double>(cf))) return NIL;
    const int h = qExp2;
    if (h != -5 && h != -3 && h != -1 && h != 1 && h != 3) return NIL;
    TT a, b;
    if (!linT<TT>(L, a, b) || a == 0) return NIL;
    if (b != TT(0)) return NIL;  // round-349 guard (cancellation)
    std::vector<TT> dc;
    if (!polyCoefT<TT>(Qnode, dc)) return NIL;
    while (dc.size() < 3) dc.push_back(TT(0));
    if (dc.size() > 3) return NIL;
    const TT tg[3] = {TT(1), TT(0), -a * a};
    int jj = 0;
    for (int k = 1; k < 3; ++k)
        if (fabsl(static_cast<long double>(tg[k])) > fabsl(static_cast<long double>(tg[jj]))) jj = k;
    if (tg[jj] == 0) return NIL;
    const TT kk = dc[jj] / tg[jj];
    if (kk <= 0) return NIL;
    for (int k = 0; k < 3; ++k) {
        const long double want = static_cast<long double>(kk * tg[k]);
        const long double got = static_cast<long double>(dc[k]);
        if (fabsl(got - want) > 1e-12L * (1.0L + fabsl(got) + fabsl(want))) return NIL;
    }
    const TT s = fop == Op::Asin ? TT(1) : TT(-1);
    const Id oneMinus = sub(cst(1), ipw(L, 2));
    const Id S = mk(Op::Sqrt, oneMinus);
    const Id asinL = mk(Op::Asin, L);
    const Id baseNode = h >= -1 ? S
                        : h == -3 ? mk(Op::Pow, oneMinus, cst(-0.5L))
                                  : mk(Op::Pow, oneMinus, cst(-1.5L));
    auto addT = [&](Id acc, Id term) -> Id {
        if (term == NIL) return acc;
        return acc == NIL ? term : add(acc, term);
    };
    // Laurent poly in L as coeff array, index = pow + 32.
    auto polyNode = [&](const TT* pc) -> Id {
        Id sm = NIL;
        for (int p = -32; p < 32; ++p) {
            const TT c = pc[p + 32];
            if (c == TT(0)) continue;
            const Id term = p == 0 ? C(c) : mul(C(c), ipw(L, p));
            sm = addT(sm, term);
        }
        return sm;
    };
    auto intPolyNode = [&](const TT* pc) -> Id {
        Id sm = NIL;
        for (int p = -32; p < 32; ++p) {
            const TT c = pc[p + 32];
            if (c == TT(0)) continue;
            const Id term = p == -1 ? mul(C(c), lnAbs(L))
                                    : mul(C(c / TT(p + 1)), ipw(L, p + 1));
            sm = addT(sm, term);
        }
        return sm;
    };
    // Boundary polynomial L^{ep} * (1-L^2)^p in the Base
    // representation (ep = e-1 upward resp. e+1 downward).
    auto boundaryPc = [&](int ep, TT* Bc) -> void {
        for (int p = 0; p < 64; ++p) Bc[p] = TT(0);
        if (h < 1) {
            Bc[ep + 32] = TT(1);
            return;
        }
        const int m = (h + 1) / 2;  // 1 (h=1) resp. 2 (h=3)
        TT bin = TT(1);
        for (int ii = 0; ii <= m; ++ii) {
            Bc[ep + 2 * ii + 32] += bin * ((ii % 2) ? TT(-1) : TT(1));
            bin = bin * TT(m - ii) / TT(ii + 1);
        }
    };
    auto setSeed = [&](int e, TT* Pc, TT& cc) -> bool {
        for (int p = 0; p < 64; ++p) Pc[p] = TT(0);
        cc = TT(0);
        if (e == 0) {
            if (h == -5) { Pc[1 + 32] = TT(1); Pc[3 + 32] = TT(-2) / TT(3); }
            else if (h == -3) { Pc[1 + 32] = TT(1); }
            else if (h == -1) { cc = TT(1); }
            else if (h == 1) { Pc[1 + 32] = TT(0.5); cc = TT(0.5); }
            else { Pc[1 + 32] = TT(5) / TT(8); Pc[3 + 32] = TT(-1) / TT(4); cc = TT(3) / TT(8); }
            return true;
        }
        if (e == 1) {
            if (h == -5) Pc[0 + 32] = TT(1) / TT(3);
            else if (h == -3) Pc[0 + 32] = TT(1);
            else if (h == -1) Pc[0 + 32] = TT(-1);
            else if (h == 1) { Pc[0 + 32] = TT(-1) / TT(3); Pc[2 + 32] = TT(1) / TT(3); }
            else { Pc[0 + 32] = TT(-1) / TT(5); Pc[2 + 32] = TT(2) / TT(5); Pc[4 + 32] = TT(-1) / TT(5); }
            return true;
        }
        if (e == -2) {
            if (h == -1) { Pc[-1 + 32] = TT(-1); }
            else if (h == 1) { Pc[-1 + 32] = TT(-1); cc = TT(-1); }
            else if (h == 3) { Pc[-1 + 32] = TT(-1); Pc[1 + 32] = TT(-0.5); cc = TT(-1.5); }
            else return false;
            return true;
        }
        if (h == -3 && e == 2) { Pc[1 + 32] = TT(1); cc = TT(-1); return true; }
        if (h == -5 && e == 4) { Pc[1 + 32] = TT(-1); Pc[3 + 32] = TT(4) / TT(3); cc = TT(1); return true; }
        return false;
    };
    // B_e coefficients (Pc, cc) for the given e; false on failure.
    auto computeB = [&](int e, TT* Pc, TT& cc) -> bool {
        if (e >= 0) {
            TT Pprev[64] = {}, Pcur[64] = {};
            TT cprev = TT(0), ccur = TT(0);
            if (!setSeed(0, Pprev, cprev)) return false;
            if (e == 0) { for (int p = 0; p < 64; ++p) Pc[p] = Pprev[p]; cc = cprev; return true; }
            if (!setSeed(1, Pcur, ccur)) return false;
            if (e == 1) { for (int p = 0; p < 64; ++p) Pc[p] = Pcur[p]; cc = ccur; return true; }
            for (int step = 2; step <= e; ++step) {
                TT Pn[64] = {};
                TT cn = TT(0);
                if ((h == -3 && step == 2) || (h == -5 && step == 4)) {
                    if (!setSeed(step, Pn, cn)) return false;
                } else {
                    const int den = step + h + 1;
                    if (den == 0) return false;
                    TT Bc[64];
                    boundaryPc(step - 1, Bc);
                    for (int p = 0; p < 64; ++p)
                        Pn[p] = (TT(step - 1) * Pprev[p] - Bc[p]) / TT(den);
                    cn = TT(step - 1) * cprev / TT(den);
                }
                for (int p = 0; p < 64; ++p) { Pprev[p] = Pcur[p]; Pcur[p] = Pn[p]; }
                cprev = ccur;
                ccur = cn;
            }
            for (int p = 0; p < 64; ++p) Pc[p] = Pcur[p];
            cc = ccur;
            return true;
        }
        // e < 0 (even only, h >= -1 only; checked by caller)
        TT Pcur[64] = {};
        TT ccur = TT(0);
        if (!setSeed(-2, Pcur, ccur)) return false;
        if (e == -2) { for (int p = 0; p < 64; ++p) Pc[p] = Pcur[p]; cc = ccur; return true; }
        for (int step = -4; step >= e; step -= 2) {
            TT Bc[64];
            boundaryPc(step + 1, Bc);
            const TT coef2 = TT(step + h + 3);
            TT Pn[64] = {};
            for (int p = 0; p < 64; ++p)
                Pn[p] = (Bc[p] + coef2 * Pcur[p]) / TT(step + 1);
            const TT cn = coef2 * ccur / TT(step + 1);
            for (int p = 0; p < 64; ++p) Pcur[p] = Pn[p];
            ccur = cn;
        }
        for (int p = 0; p < 64; ++p) Pc[p] = Pcur[p];
        cc = ccur;
        return true;
    };
    const long double kpow = powl(static_cast<long double>(kk), static_cast<long double>(h) / 2.0L);
    if (!(kpow > 0) || !std::isfinite(static_cast<double>(kpow))) return NIL;
    Id sum = NIL;
    for (std::size_t j = 0; j < coef.size(); ++j) {
        if (coef[j] == TT(0)) continue;
        const int e = static_cast<int>(j) + mono;
        if (e < 0 && e % 2 != 0) return NIL;   // ln chain, non-elementary
        if (e < 0 && h < -1) return NIL;
        TT Pc[64] = {};
        TT cc = TT(0);
        if (!computeB(e, Pc, cc)) return NIL;
        Id Bnode = NIL;
        if (Id pn = polyNode(Pc); pn != NIL) Bnode = mul(pn, baseNode);
        if (cc != TT(0)) Bnode = addT(Bnode, mul(C(cc), asinL));
        if (Bnode == NIL) return NIL;
        Id Cnode = NIL;
        if (h >= -1) {
            Cnode = intPolyNode(Pc);
        } else {
            // int Pc(L)/(1-L^2)^m dL, m = 1 (h=-3) resp. 2 (h=-5);
            // Pc is a plain polynomial here (e >= 0).
            const int m = h == -3 ? 1 : 2;
            std::vector<TT> Pv(64, TT(0));
            int degP = -1;
            for (int p = 0; p < 32; ++p)
                if (Pc[p] != TT(0)) return NIL;  // negative powers: e >= 0 here
            for (int pp = 0; pp < 32; ++pp) {
                Pv[static_cast<std::size_t>(pp)] = Pc[pp + 32];
                if (Pc[pp + 32] != TT(0)) degP = pp;
            }
            std::vector<TT> Dv(static_cast<std::size_t>(2 * m + 1), TT(0));
            Dv[0] = TT(1);
            Dv[2] = TT(-m);
            if (m == 2) Dv[4] = TT(1);
            const TT lead = Dv[static_cast<std::size_t>(2 * m)];
            std::vector<TT> rem = Pv;
            std::vector<TT> quo;
            if (degP >= 2 * m) {
                quo.assign(static_cast<std::size_t>(degP - 2 * m + 1), TT(0));
                for (int k = degP - 2 * m; k >= 0; --k) {
                    const TT cfq = rem[static_cast<std::size_t>(k + 2 * m)] / lead;
                    quo[static_cast<std::size_t>(k)] = cfq;
                    if (cfq != TT(0))
                        for (int ii = 0; ii <= 2 * m; ++ii)
                            rem[static_cast<std::size_t>(k + ii)] -= cfq * Dv[static_cast<std::size_t>(ii)];
                }
            }
            Id Crat = NIL;
            for (std::size_t p = 0; p < quo.size(); ++p) {
                if (quo[p] == TT(0)) continue;
                Crat = addT(Crat, mul(C(quo[p] / TT(static_cast<int>(p) + 1)), ipw(L, static_cast<int>(p) + 1)));
            }
            auto rc = [&](int p) -> TT { return p <= degP ? rem[static_cast<std::size_t>(p)] : TT(0); };
            const Id I0 = mul(C(TT(0.5)), sub(lnAbs(add(cst(1), L)), lnAbs(sub(cst(1), L))));
            const Id J0 = mul(C(TT(-0.5)), lnAbs(oneMinus));
            if (m == 1) {
                if (rc(0) != TT(0)) Crat = addT(Crat, mul(C(rc(0)), I0));
                if (rc(1) != TT(0)) Crat = addT(Crat, mul(C(rc(1)), J0));
            } else {
                const Id I1 = add(dv(L, mul(C(TT(2)), oneMinus)), mul(C(TT(0.5)), I0));
                const Id J1 = dv(cst(1), mul(C(TT(2)), oneMinus));
                if (rc(3) != TT(0)) Crat = addT(Crat, mul(C(rc(3)), sub(J1, J0)));
                if (rc(2) != TT(0)) Crat = addT(Crat, mul(C(rc(2)), sub(I1, I0)));
                if (rc(1) != TT(0)) Crat = addT(Crat, mul(C(rc(1)), J1));
                if (rc(0) != TT(0)) Crat = addT(Crat, mul(C(rc(0)), I1));
            }
            Cnode = Crat;
        }
        if (cc != TT(0)) Cnode = addT(Cnode, mul(C(cc / TT(2)), ipw(asinL, 2)));
        const Id termL = sub(mul(F, Bnode), mul(C(s), Cnode == NIL ? cst(0) : Cnode));
        const TT scale = cf * coef[j] * TT(kpow) * powiT<TT>(a, -(e + 1));
        if (scale == TT(0) || !std::isfinite(static_cast<double>(scale))) return NIL;
        sum = addT(sum, mul(C(scale), termL));
    }
    return sum;
}
// cf*P(x)*x^m*F(L)^r*Q^(h/2) by double parts, F=asin/acos, r in {2,3},
// h in {-1,1,3}, e >= 0 only (round 361). Mixes rounds 350 (F^2 parts)
// and 351 (F*Q^(h/2) parts): u=F^r, dv=L^e(1-L^2)^(h/2)dL=B_e; the
// remainder r*s*int F^(r-1) B_e/S dL splits into int F^(r-1) Pc(L) dL
// (parts again, with int L^n/S dL = B_n(h=-1)) and cc*int F^(r-1)
// asin(L)/S dL (closed form per branch, no pi needed). Formulas
// verified against mpmath derivatives before coding (proto_r361.py).
template <typename TT> inline Id Engine::invTrigPowSqrtPolyAntiderT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1);
    int mono = 0, fcnt = 0;
    std::vector<TT> coef{TT(1)};
    Id F = NIL, L = NIL, Qnode = NIL;
    Op fop = Op::Var;
    bool haveQ = false;
    int qExp2 = 0;  // twice the exponent of Q
    auto setQ = [&](int e2, Id q) -> bool {
        if (haveQ) {
            if (q != Qnode) return false;
            qExp2 += e2;
            return true;
        }
        haveQ = true;
        Qnode = q;
        qExp2 = e2;
        return true;
    };
    auto mulPoly = [&](Id f) -> bool {
        std::vector<TT> pc;
        if (!polyCoefT<TT>(f, pc)) return false;
        if (coef.size() + pc.size() - 1 > 4) return false;
        std::vector<TT> nc(coef.size() + pc.size() - 1, TT(0));
        for (std::size_t j = 0; j < coef.size(); ++j)
            for (std::size_t k = 0; k < pc.size(); ++k) nc[j + k] += coef[j] * pc[k];
        coef = std::move(nc);
        return true;
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return true;
            }
            case Op::Neg:
                cf = -cf;
                return collect(fn.a, sgn);
            case Op::Mul:
                return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div:
                return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::Asin: case Op::Acos:
                if (sgn <= 0) return false;
                if (F == NIL) { F = f; fop = fn.op; L = fn.a; }
                else if (f != F) return false;
                return ++fcnt <= 3;
            case Op::Var:
                mono += sgn;
                return mono >= -6 && mono <= 8;
            case Op::Sqrt:
                return setQ(sgn, fn.a);
            case Op::PowI: {
                const Node bn = t[fn.a];
                if (bn.op == Op::Asin || bn.op == Op::Acos) {
                    if (sgn <= 0 || fn.n < 1) return false;
                    if (F == NIL) { F = fn.a; fop = bn.op; L = bn.a; }
                    else if (fn.a != F) return false;
                    fcnt += fn.n;
                    return fcnt <= 3;
                }
                if (bn.op == Op::Var) {
                    mono += sgn * fn.n;
                    return mono >= -6 && mono <= 8;
                }
                if (bn.op == Op::Sqrt) return setQ(sgn * fn.n, bn.a);
                return sgn > 0 && mulPoly(f);
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                const Node bn = t[fn.a];
                if (bn.op == Op::Asin || bn.op == Op::Acos) {
                    const long double er = roundl(ev);
                    if (sgn <= 0 || fabsl(ev - er) > 1e-12L || er < 1 || er > 3) return false;
                    if (F == NIL) { F = fn.a; fop = bn.op; L = bn.a; }
                    else if (fn.a != F) return false;
                    fcnt += static_cast<int>(er);
                    return fcnt <= 3;
                }
                if (bn.op == Op::Var) {
                    const long double er = roundl(ev);
                    if (fabsl(ev - er) > 1e-12L) return false;
                    mono += sgn * static_cast<int>(er);
                    return mono >= -6 && mono <= 8;
                }
                const long double e2d = (bn.op == Op::Sqrt ? TT(1) : TT(2)) * ev * sgn;
                const long double e2r = roundl(e2d);
                if (fabsl(e2d - e2r) > 1e-12L || fabsl(e2r) > 1000.0L) return false;
                const int e2 = static_cast<int>(e2r);
                if (e2 % 2 == 0) return sgn > 0 && mulPoly(f);
                return setQ(e2, bn.op == Op::Sqrt ? bn.a : fn.a);
            }
            default:
                return sgn > 0 && mulPoly(f);
        }
    };
    if (!collect(i, 1)) return NIL;
    if (F == NIL || L == NIL || cf == 0 || (fcnt != 2 && fcnt != 3) || !haveQ) return NIL;
    if (fop != Op::Asin && fop != Op::Acos) return NIL;
    if (!std::isfinite(static_cast<double>(cf))) return NIL;
    const int h = qExp2;
    if (h != -1 && h != 1 && h != 3) return NIL;
    const int r = fcnt;
    TT a, b;
    if (!linT<TT>(L, a, b) || a == 0) return NIL;
    if (b != TT(0)) return NIL;  // round-349 guard (cancellation)
    std::vector<TT> dc;
    if (!polyCoefT<TT>(Qnode, dc)) return NIL;
    while (dc.size() < 3) dc.push_back(TT(0));
    if (dc.size() > 3) return NIL;
    const TT tg[3] = {TT(1), TT(0), -a * a};
    int jj = 0;
    for (int k = 1; k < 3; ++k)
        if (fabsl(static_cast<long double>(tg[k])) > fabsl(static_cast<long double>(tg[jj]))) jj = k;
    if (tg[jj] == 0) return NIL;
    const TT kk = dc[jj] / tg[jj];
    if (kk <= 0) return NIL;
    for (int k = 0; k < 3; ++k) {
        const long double want = static_cast<long double>(kk * tg[k]);
        const long double got = static_cast<long double>(dc[k]);
        if (fabsl(got - want) > 1e-12L * (1.0L + fabsl(got) + fabsl(want))) return NIL;
    }
    const TT s = fop == Op::Asin ? TT(1) : TT(-1);
    const Id oneMinus = sub(cst(1), ipw(L, 2));
    const Id S = mk(Op::Sqrt, oneMinus);
    const Id asinL = mk(Op::Asin, L);
    auto addT = [&](Id acc, Id term) -> Id {
        if (term == NIL) return acc;
        return acc == NIL ? term : add(acc, term);
    };
    auto polyNode = [&](const TT* pc) -> Id {
        Id sm = NIL;
        for (int p = 0; p < 32; ++p) {
            const TT c = pc[p + 32];
            if (c == TT(0)) continue;
            const Id term = p == 0 ? C(c) : mul(C(c), ipw(L, p));
            sm = addT(sm, term);
        }
        return sm;
    };
    // B_e coefficients (Pc, cc) for e >= 0, hh in {-1,1,3}:
    // B_e = Pc(L)*sqrt(1-L^2) + cc*asin(L), B_e' = L^e (1-L^2)^(hh/2).
    auto computeBgen = [&](int hh, int e, TT* Pc, TT& cc) -> bool {
        for (int p = 0; p < 64; ++p) Pc[p] = TT(0);
        cc = TT(0);
        auto seed = [&](int ee, TT* P0, TT& c0) -> bool {
            for (int p = 0; p < 64; ++p) P0[p] = TT(0);
            c0 = TT(0);
            if (ee == 0) {
                if (hh == -1) c0 = TT(1);
                else if (hh == 1) { P0[1 + 32] = TT(0.5); c0 = TT(0.5); }
                else { P0[1 + 32] = TT(5) / TT(8); P0[3 + 32] = TT(-1) / TT(4); c0 = TT(3) / TT(8); }
                return true;
            }
            if (ee == 1) {
                if (hh == -1) P0[0 + 32] = TT(-1);
                else if (hh == 1) { P0[0 + 32] = TT(-1) / TT(3); P0[2 + 32] = TT(1) / TT(3); }
                else { P0[0 + 32] = TT(-1) / TT(5); P0[2 + 32] = TT(2) / TT(5); P0[4 + 32] = TT(-1) / TT(5); }
                return true;
            }
            return false;
        };
        if (e == 0 || e == 1) return seed(e, Pc, cc);
        TT Pprev[64] = {}, Pcur[64] = {};
        TT cprev = TT(0), ccur = TT(0);
        if (!seed(0, Pprev, cprev) || !seed(1, Pcur, ccur)) return false;
        for (int step = 2; step <= e; ++step) {
            const int den = step + hh + 1;
            if (den == 0) return false;
            TT Bc[64] = {};
            if (hh < 1) {
                Bc[step - 1 + 32] = TT(1);
            } else {
                const int m = (hh + 1) / 2;
                TT bin = TT(1);
                for (int ii = 0; ii <= m; ++ii) {
                    Bc[step - 1 + 2 * ii + 32] += bin * ((ii % 2) ? TT(-1) : TT(1));
                    bin = bin * TT(m - ii) / TT(ii + 1);
                }
            }
            TT Pn[64] = {};
            for (int p = 0; p < 64; ++p)
                Pn[p] = (TT(step - 1) * Pprev[p] - Bc[p]) / TT(den);
            const TT cn = TT(step - 1) * cprev / TT(den);
            for (int p = 0; p < 64; ++p) { Pprev[p] = Pcur[p]; Pcur[p] = Pn[p]; }
            cprev = ccur;
            ccur = cn;
        }
        for (int p = 0; p < 64; ++p) Pc[p] = Pcur[p];
        cc = ccur;
        return true;
    };
    // Ck(k) = int F^k * asin(L)/S dL.
    auto Cnode = [&](int k) -> Id {
        if (fop == Op::Asin) return dv(ipw(asinL, k + 2), C(TT(k + 2)));
        // acos: [-acos^(k+2)/(k+2) - asin*acos^(k+1)]/(k+1)
        const Id num = sub(dv(ipw(F, k + 2), C(TT(-(k + 2)))), mul(asinL, ipw(F, k + 1)));
        return dv(num, C(TT(k + 1)));
    };
    std::function<Id(int, int)> antiB, antiA;
    // antiB(k,n) = int F^k L^n/S dL; antiA(k,p) = int F^k L^p dL.
    antiB = [&](int k, int n) -> Id {
        TT Pn[64] = {};
        TT cn = TT(0);
        if (!computeBgen(-1, n, Pn, cn)) return NIL;
        for (int p = 0; p < 32; ++p)
            if (Pn[p] != TT(0)) return NIL;  // negative powers: n >= 0 here
        Id Bnode = NIL;
        if (Id pn = polyNode(Pn); pn != NIL) Bnode = mul(pn, S);
        if (cn != TT(0)) Bnode = addT(Bnode, mul(C(cn), asinL));
        if (Bnode == NIL) return NIL;
        if (k == 0) return Bnode;
        Id tA = NIL;
        for (int p = 0; p < 32; ++p) {
            if (Pn[p + 32] == TT(0)) continue;
            const Id sub1 = antiA(k - 1, p);
            if (sub1 == NIL) return NIL;
            tA = addT(tA, mul(C(Pn[p + 32]), sub1));
        }
        Id inner = tA;
        if (cn != TT(0)) inner = addT(inner, mul(C(cn), Cnode(k - 1)));
        if (inner == NIL) return NIL;
        return sub(mul(ipw(F, k), Bnode), mul(C(TT(k) * s), inner));
    };
    antiA = [&](int k, int p) -> Id {
        const Id t1 = mul(dv(ipw(L, p + 1), C(TT(p + 1))), ipw(F, k));
        if (k == 0) return t1;
        const Id sub1 = antiB(k - 1, p + 1);
        if (sub1 == NIL) return NIL;
        return sub(t1, mul(C(TT(k) * s / TT(p + 1)), sub1));
    };
    const long double kpow = powl(static_cast<long double>(kk), static_cast<long double>(h) / 2.0L);
    if (!(kpow > 0) || !std::isfinite(static_cast<double>(kpow))) return NIL;
    Id sum = NIL;
    for (std::size_t j = 0; j < coef.size(); ++j) {
        if (coef[j] == TT(0)) continue;
        const int e = static_cast<int>(j) + mono;
        if (e < 0) return NIL;  // negative e: non-elementary chain (see 351)
        TT Pc[64] = {};
        TT cc = TT(0);
        if (!computeBgen(h, e, Pc, cc)) return NIL;
        for (int p = 0; p < 32; ++p)
            if (Pc[p] != TT(0)) return NIL;
        Id Bnode = NIL;
        if (Id pn = polyNode(Pc); pn != NIL) Bnode = mul(pn, S);
        if (cc != TT(0)) Bnode = addT(Bnode, mul(C(cc), asinL));
        if (Bnode == NIL) return NIL;
        Id J = NIL;
        for (int p = 0; p < 32; ++p) {
            if (Pc[p + 32] == TT(0)) continue;
            const Id sub1 = antiA(r - 1, p);
            if (sub1 == NIL) return NIL;
            J = addT(J, mul(C(Pc[p + 32]), sub1));
        }
        if (cc != TT(0)) J = addT(J, mul(C(cc), Cnode(r - 1)));
        if (J == NIL) return NIL;
        const Id termL = sub(mul(ipw(F, r), Bnode), mul(C(TT(r) * s), J));
        const TT scale = cf * coef[j] * TT(kpow) * powiT<TT>(a, -(e + 1));
        if (scale == TT(0) || !std::isfinite(static_cast<double>(scale))) return NIL;
        sum = addT(sum, mul(C(scale), termL));
    }
    return sum;
}
inline bool Engine::lnPowOf(Id f, Id& U, Id& w, int& k) const {
    const Node fn = t[f];
    if (fn.op == Op::Ln) { U = f; w = fn.a; k = 1; return true; }
    if (fn.op == Op::PowI && fn.n >= 2 && t[fn.a].op == Op::Ln) { U = fn.a; w = t[fn.a].a; k = fn.n; return true; }
    return false;
}
inline Id Engine::findLnNode(Id i) const {
    const Node n = t[i];
    if (n.op == Op::Ln) return i;
    if (n.op == Op::Add || n.op == Op::Sub || n.op == Op::Mul || n.op == Op::Div || n.op == Op::Pow) {
        Id r = findLnNode(n.a);
        return r != NIL ? r : findLnNode(n.b);
    }
    if (n.op == Op::Neg || n.op == Op::PowI) return findLnNode(n.a);
    return NIL;
}

// Round 355 (rank 3, general integration, part 18): int cf * P(x) *
// Q^(h/2) dx with Q = a x^2 + b x + c quadratic (a != 0), P
// polynomial (deg <= 6), h in {1, 3, 5} (sqrt(Q), Q^(3/2),
// Q^(5/2), as Sqrt / PowI-of-Sqrt / Pow nodes). Write
// P_eff = P * Q^((h-1)/2) (polynomial), so the integrand is
// P_eff * sqrt(Q). Reduction via d/dx[R * Q^(3/2)] =
// (R' Q + (3/2) R Q') * sqrt(Q): matching P_eff coefficient by
// coefficient from the top (triangular system in R, deg R =
// deg P_eff - 1) leaves a constant remainder rem, and
// int P_eff*sqrt(Q) = R*Q*sqrt(Q) + rem * int sqrt(Q) dx, the
// last term from the existing sqrtOfQuad (invSqrtQuadT).
// Coefficient of x^k in R'Q + (3/2) R Q' is
// a(k+2) r_{k-1} + b(k+3/2) r_k + (k+1) c r_{k+1}.
// Domain/branch: valid wherever Q > 0 (real sqrt); int sqrt(Q)
// uses the existing asinh/log (a > 0) resp. asin (a < 0, disc>0)
// forms. No expansion beyond deg P_eff <= 8 -- not the forbidden
// by-parts rule (7/8): a fixed triangular reduction against
// sqrt(Q) itself. Called in Mul/Div/Pow after rounds 348-354.
template <typename TT> inline Id Engine::polySqrtQuadAntiderT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1);
    std::vector<TT> P{TT(1)};
    Id Qnode = NIL;
    int qExp2 = 0;
    bool haveQ = false;
    auto setQ = [&](int e2, Id q) -> bool {
        if (haveQ) {
            if (q != Qnode) return false;
            qExp2 += e2;
            return true;
        }
        haveQ = true; Qnode = q; qExp2 = e2; return true;
    };
    auto mulPoly = [&](Id f) -> bool {
        std::vector<TT> pc;
        if (!polyCoefT<TT>(f, pc)) return false;
        if (P.size() + pc.size() - 1 > 7) return false;
        std::vector<TT> nc(P.size() + pc.size() - 1, TT(0));
        for (std::size_t j = 0; j < P.size(); ++j)
            for (std::size_t k = 0; k < pc.size(); ++k) nc[j + k] += P[j] * pc[k];
        P = std::move(nc);
        return true;
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return true;
            }
            case Op::Neg:
                cf = -cf;
                return collect(fn.a, sgn);
            case Op::Mul:
                return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div:
                return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::Sqrt:
                return sgn > 0 && setQ(1, fn.a);
            case Op::PowI: {
                const Node bn = t[fn.a];
                if (bn.op == Op::Sqrt) return sgn > 0 && setQ(fn.n, bn.a);
                return sgn > 0 && mulPoly(f);
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                const Node bn = t[fn.a];
                if (bn.op == Op::Sqrt) {
                    const long double e2d = ev * sgn;
                    const long double e2r = roundl(e2d);
                    if (fabsl(e2d - e2r) > 1e-12L) return false;
                    return setQ(static_cast<int>(e2r), bn.a);
                }
                const long double e2d = 2.0L * ev * sgn;
                const long double e2r = roundl(e2d);
                if (fabsl(e2d - e2r) > 1e-12L || fabsl(e2r) > 1000.0L) return false;
                const int e2 = static_cast<int>(e2r);
                if (e2 % 2 == 0) return sgn > 0 && mulPoly(f);
                return sgn > 0 && setQ(e2, fn.a);
            }
            default:
                return sgn > 0 && mulPoly(f);
        }
    };
    if (!collect(i, 1)) return NIL;
    if (!haveQ || cf == TT(0)) return NIL;
    if (qExp2 != 1 && qExp2 != 3 && qExp2 != 5) return NIL;
    if (!std::isfinite(static_cast<double>(cf))) return NIL;
    std::vector<TT> qc;
    if (!polyCoefT<TT>(Qnode, qc)) return NIL;
    while (qc.size() < 3) qc.push_back(TT(0));
    if (qc.size() != 3) return NIL;
    const TT c0 = qc[0], b = qc[1], a = qc[2];
    if (a == TT(0)) return NIL;
    // P_eff = P * Q^((h-1)/2)
    std::vector<TT> Pe = P;
    for (int e = 0; e < (qExp2 - 1) / 2; ++e) {
        std::vector<TT> nc(Pe.size() + 2, TT(0));
        for (std::size_t j = 0; j < Pe.size(); ++j)
            for (std::size_t k = 0; k < 3; ++k) nc[j + k] += Pe[j] * qc[k];
        Pe = std::move(nc);
    }
    while (Pe.size() > 1 && Pe.back() == TT(0)) Pe.pop_back();
    if (Pe.size() > 9) return NIL;
    const int n = static_cast<int>(Pe.size()) - 1;
    std::vector<TT> R;
    if (n >= 1) {
        R.assign(static_cast<std::size_t>(n), TT(0));  // r_0..r_{n-1}
        auto rat = [&](int j) -> TT { return (j >= 0 && j < n) ? R[static_cast<std::size_t>(j)] : TT(0); };
        for (int k = n; k >= 1; --k) {
            const TT val = (Pe[static_cast<std::size_t>(k)]
                          - b * (TT(k) + TT(1.5)) * rat(k)
                          - TT(k + 1) * c0 * rat(k + 1)) / (a * TT(k + 2));
            R[static_cast<std::size_t>(k - 1)] = val;
        }
    }
    // L(R) = R' Q + (3/2) R Q' coefficients; remainder must be const.
    std::vector<TT> Lc(Pe.size() + 2, TT(0));  // slack: R'*Q reaches deg n
    if (!R.empty()) {
        std::vector<TT> Rp(R.size(), TT(0));
        for (std::size_t j = 1; j < R.size(); ++j) Rp[j - 1] = TT(j) * R[j];
        for (std::size_t j = 0; j < Rp.size(); ++j)
            for (std::size_t k = 0; k < 3; ++k) Lc[j + k] += Rp[j] * qc[k];
        for (std::size_t j = 0; j < R.size(); ++j) {
            Lc[j] += TT(1.5) * R[j] * b;
            Lc[j + 1] += TT(3) * R[j] * a;
        }
    }
    TT rem = Pe[0] - Lc[0];
    // Cancellation guard (rounds 7/8 lesson): rem*int(sqrt(Q)) can
    // dwarf the result when Q is centred far from 0 (e.g.
    // x^3*sqrt(10x-x^2): rem = 218.75 vs Pe coeffs <= 1, terms
    // ~267 cancelling to 0.137 -- double error ~1e-12). Bail to
    // quadrature when |rem| dwarfs the integrand coefficients.
    {
        long double mx = 0;
        for (const TT& v : Pe) mx = std::max(mx, fabsl(static_cast<long double>(v)));
        if (fabsl(static_cast<long double>(rem)) > 20.0L * (1.0L + mx)) return NIL;
    }
    for (std::size_t k = 1; k < Pe.size(); ++k) {
        const long double want = static_cast<long double>(Pe[k]);
        const long double got = static_cast<long double>(Lc[k]);
        if (fabsl(want - got) > 1e-9L * (1.0L + fabsl(want) + fabsl(got))) return NIL;
    }
    const Id Snode = mk(Op::Sqrt, Qnode);
    Node qnd; qnd.a = Qnode;
    const Id IS = sqrtOfQuad(Snode, qnd);
    if (IS == NIL) return NIL;
    Id res = NIL;
    if (!R.empty()) {
        const Id Rn = fromCoefT<TT>(R, 0);
        if (Rn == NIL) return NIL;
        res = mul(mul(Rn, Qnode), Snode);
    }
    if (rem != TT(0)) {
        const Id term = mul(C(rem), IS);
        res = res == NIL ? term : add(res, term);
    }
    if (res == NIL) return NIL;
    return cf == TT(1) ? res : mul(C(cf), res);
}

// Round 358 (rank 3, general integration, part 21): negative-power
// mirror of round 355: int cf * P(x) * Q^(h/2) dx, Q = a x^2+b x+c
// (a != 0), deg P <= 6, h in {-1,-3,-5,-7} (p = (-h-1)/2 in 0..3,
// integrand P / Q^(p+1/2)). Reduction: divide P by Q,
// P = Q*P1 + L (deg L <= 1); int P1/Q^(p-1/2) recurses to p-1;
// int L/Q^(p+1/2) = r0 * Q^(-p+1/2) + rem * Jp with
// r0 = -alpha/(2a(p-1/2)) (alpha = coeff of x in L) and
// rem = beta + (p-1/2) r0 b. At p = 0 the ansatz R*sqrt(Q) gives
// (R'Q + (1/2) R Q')/sqrt(Q), triangular in R from the top
// (coeff of x^k: (k+1)c r_{k+1} + b(k+1/2) r_k + a k r_{k-1}),
// remainder rem * J0. Jp = int dx/Q^(p+1/2) from
// d/dx[(2ax+b) Q^(-p+1/2)] = 4a(1-p) Q^(-(p-1)-1/2)
// + Delta(p-1/2) Q^(-p-1/2), Delta = 4ac-b^2 (checked with SymPy
// for p = 1,2,3), with J0 from invSqrtQuadT. Cancellation guard
// (rounds 7/8/355 lesson): at each level |rem| > 20*(1+max|P|)
// bails to quadrature (e.g. x^3/(10x-x^2)^(3/2): rem = 500).
// Domain/branch: valid wherever Q > 0 (real sqrt in J0 forms);
// at poles returns the antiderivative difference, as elsewhere.
// Called after round 355 at the Mul/Div/Pow/PowI sites.
template <typename TT> inline Id Engine::polyInvSqrtQuadAntiderT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1);
    std::vector<TT> P{TT(1)};
    Id Qnode = NIL;
    int qExp2 = 0;
    bool haveQ = false;
    auto setQ = [&](int e2, Id q) -> bool {
        if (haveQ) {
            if (q != Qnode) return false;
            qExp2 += e2;
            return true;
        }
        haveQ = true; Qnode = q; qExp2 = e2; return true;
    };
    auto mulPoly = [&](Id f) -> bool {
        std::vector<TT> pc;
        if (!polyCoefT<TT>(f, pc)) return false;
        if (P.size() + pc.size() - 1 > 7) return false;
        std::vector<TT> nc(P.size() + pc.size() - 1, TT(0));
        for (std::size_t j = 0; j < P.size(); ++j)
            for (std::size_t k = 0; k < pc.size(); ++k) nc[j + k] += P[j] * pc[k];
        P = std::move(nc);
        return true;
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return true;
            }
            case Op::Neg:
                cf = -cf;
                return collect(fn.a, sgn);
            case Op::Mul:
                return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div:
                return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::Sqrt:
                return setQ(sgn > 0 ? 1 : -1, fn.a);
            case Op::PowI: {
                const Node bn = t[fn.a];
                if (bn.op == Op::Sqrt) return setQ(sgn > 0 ? fn.n : -fn.n, bn.a);
                return sgn > 0 && mulPoly(f);
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                const Node bn = t[fn.a];
                if (bn.op == Op::Sqrt) {
                    const long double e2d = ev * sgn;
                    const long double e2r = roundl(e2d);
                    if (fabsl(e2d - e2r) > 1e-12L) return false;
                    return setQ(static_cast<int>(e2r), bn.a);
                }
                const long double e2d = 2.0L * ev * sgn;
                const long double e2r = roundl(e2d);
                if (fabsl(e2d - e2r) > 1e-12L || fabsl(e2r) > 1000.0L) return false;
                const int e2 = static_cast<int>(e2r);
                if (e2 % 2 == 0) return sgn > 0 && mulPoly(f);
                return setQ(e2, fn.a);
            }
            default:
                return sgn > 0 && mulPoly(f);
        }
    };
    if (!collect(i, 1)) return NIL;
    if (!haveQ || cf == TT(0)) return NIL;
    if (qExp2 != -1 && qExp2 != -3 && qExp2 != -5 && qExp2 != -7) return NIL;
    if (!std::isfinite(static_cast<double>(cf))) return NIL;
    const int pTop = (-qExp2 - 1) / 2;
    std::vector<TT> qc;
    if (!polyCoefT<TT>(Qnode, qc)) return NIL;
    while (qc.size() < 3) qc.push_back(TT(0));
    if (qc.size() != 3) return NIL;
    const TT c0 = qc[0], b = qc[1], a = qc[2];
    if (a == TT(0)) return NIL;
    const TT Delta = TT(4) * a * c0 - b * b;
    if (Delta == TT(0)) return NIL;
    {
        const long double scale = fabsl(4.0L * static_cast<long double>(a) * static_cast<long double>(c0))
                                + static_cast<long double>(b) * static_cast<long double>(b) + 1.0L;
        if (fabsl(static_cast<long double>(Delta)) < 1e-12L * scale) return NIL;
    }
    const Id Snode = mk(Op::Sqrt, Qnode);
    std::vector<Id> Jnode(static_cast<std::size_t>(pTop) + 1, NIL);
    Jnode[0] = invSqrtQuadT<TT>(a, b, c0, Qnode);
    if (Jnode[0] == NIL) return NIL;
    const Id lin2 = linNodeT<TT>(TT(2) * a, b);
    for (int pp = 1; pp <= pTop; ++pp) {
        const Id Dd = dv(lin2, mul(ipw(Qnode, pp - 1), Snode));
        const Id term = sub(Dd, mul(C(TT(4) * a * TT(1 - pp)), Jnode[pp - 1]));
        Jnode[pp] = dv(term, C(Delta * (TT(pp) - TT(0.5))));
        if (Jnode[pp] == NIL) return NIL;
    }
    std::function<Id(int, std::vector<TT>)> build;
    build = [&](int pp, std::vector<TT> Pv) -> Id {
        while (Pv.size() > 1 && Pv.back() == TT(0)) Pv.pop_back();
        if (Pv.empty() || (Pv.size() == 1 && Pv[0] == TT(0))) return cst(0);
        long double mx = 0;
        for (const TT& v : Pv) mx = std::max(mx, fabsl(static_cast<long double>(v)));
        if (pp == 0) {
            const int d = static_cast<int>(Pv.size()) - 1;
            if (d == 0) return mul(C(Pv[0]), Jnode[0]);
            std::vector<TT> R(static_cast<std::size_t>(d), TT(0));
            auto rat = [&](int j) -> TT { return (j >= 0 && j < d) ? R[static_cast<std::size_t>(j)] : TT(0); };
            for (int k = d; k >= 1; --k) {
                R[static_cast<std::size_t>(k - 1)] = (Pv[static_cast<std::size_t>(k)]
                    - b * (TT(k) + TT(0.5)) * rat(k)
                    - TT(k + 1) * c0 * rat(k + 1)) / (a * TT(k));
            }
            const TT rem = Pv[0] - (b * TT(0.5) * rat(0) + c0 * rat(1));
            if (fabsl(static_cast<long double>(rem)) > 20.0L * (1.0L + mx)) return NIL;
            for (int k = 1; k <= d; ++k) {
                const TT got = TT(k + 1) * c0 * rat(k + 1) + b * (TT(k) + TT(0.5)) * rat(k) + a * TT(k) * rat(k - 1);
                const long double want = static_cast<long double>(Pv[static_cast<std::size_t>(k)]);
                const long double gotd = static_cast<long double>(got);
                if (fabsl(want - gotd) > 1e-9L * (1.0L + fabsl(want) + fabsl(gotd))) return NIL;
            }
            Id res = mul(fromCoefT<TT>(R, 0), Snode);
            if (rem != TT(0)) res = plus(res, mul(C(rem), Jnode[0]));
            return res;
        }
        const int deg = static_cast<int>(Pv.size()) - 1;
        std::vector<TT> W = Pv;
        while (W.size() < 3) W.push_back(TT(0));
        std::vector<TT> quot(1, TT(0));
        if (deg >= 2) {
            quot.assign(static_cast<std::size_t>(deg - 1), TT(0));
            for (int k = deg; k >= 2; --k) {
                const TT coeff = W[static_cast<std::size_t>(k)] / a;
                quot[static_cast<std::size_t>(k - 2)] = coeff;
                W[static_cast<std::size_t>(k)] -= coeff * a;
                W[static_cast<std::size_t>(k - 1)] -= coeff * b;
                W[static_cast<std::size_t>(k - 2)] -= coeff * c0;
            }
        }
        const TT alpha = W.size() > 1 ? W[1] : TT(0);
        const TT beta = W[0];
        TT r0 = TT(0);
        if (alpha != TT(0)) r0 = -alpha / (TT(2) * a * (TT(pp) - TT(0.5)));
        const TT rem = beta + (TT(pp) - TT(0.5)) * r0 * b;
        if (fabsl(static_cast<long double>(rem)) > 20.0L * (1.0L + mx)) return NIL;
        Id res = NIL;
        bool quotZero = true;
        for (const TT& v : quot) if (v != TT(0)) quotZero = false;
        if (!quotZero) {
            const Id subr = build(pp - 1, quot);
            if (subr == NIL) return NIL;
            res = plus(res, subr);
        }
        if (r0 != TT(0)) {
            res = plus(res, mul(C(r0), dv(cst(1), mul(ipw(Qnode, pp - 1), Snode))));
        }
        if (rem != TT(0)) res = plus(res, mul(C(rem), Jnode[pp]));
        return res == NIL ? cst(0) : res;
    };
    const Id res = build(pTop, P);
    if (res == NIL) return NIL;
    return cf == TT(1) ? res : mul(C(cf), res);
}

// Round 362 (rank 3, general integration, part 25):
// cf * x^j * P(x^2) / ((a*x^2+b)^s * (c*x^2+d)^(e/2)), j odd,
// e in {1,3}, s in [0,3], P polynomial in u = x^2. Substitution
// u = x^2 (x^j dx = u^((j-1)/2) du/2), then t = sqrt(c*u+d)
// rationalizes the sqrt: the integral becomes rational in t,
// ratIntegrateT gives G(t), substX restores t = sqrt(c*x^2+d).
// Domain/branch: real wherever the integrand is real (x != 0 when
// j < 0, poles excluded as usual); at poles returns the
// antiderivative difference, as elsewhere.
template <typename TT> inline Id Engine::evenRatSqrtQuadAntiderT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1);
    std::vector<TT> P{TT(1)};                 // numerator polynomial in u = x^2
    int M = 0;                                 // u^-M denominator power
    int xPow = 0;                              // total x exponent (must end odd)
    bool haveLin = false; TT la = TT(0), lb = TT(0); int sPow = 0;
    Id Qnode = NIL; int qe = 0; bool haveQ = false;   // (c*x^2+d)^(qe/2)
    auto mulP = [&](const std::vector<TT>& q) -> bool {
        if (q.empty()) return false;
        if (P.size() + q.size() - 1 > 6) return false;
        std::vector<TT> nc(P.size() + q.size() - 1, TT(0));
        for (std::size_t j = 0; j < P.size(); ++j)
            for (std::size_t k = 0; k < q.size(); ++k) nc[j + k] += P[j] * q[k];
        P = std::move(nc); return true;
    };
    auto setQ = [&](int e2, Id q) -> bool {
        if (haveQ) { if (q != Qnode) return false; qe += e2; return true; }
        haveQ = true; Qnode = q; qe = e2; return true;
    };
    // U = polynomial in u (deg >= 1 after trim handling); factor U^p
    std::function<bool(const std::vector<TT>&, int)> mulUPow =
        [&](const std::vector<TT>& Uin, int p) -> bool {
        std::vector<TT> U = Uin;
        while (U.size() > 1 && U.back() == TT(0)) U.pop_back();
        if (U.empty() || (U.size() == 1 && U[0] == TT(0))) return false;
        if (U.size() == 1) {  // constant power
            if (p == 0) return true;
            TT pw = TT(1);
            for (int k = 0; k < (p > 0 ? p : -p); ++k) pw *= U[0];
            cf *= (p > 0 ? pw : TT(1) / pw);
            return cf != TT(0) && std::isfinite(static_cast<double>(cf));
        }
        if (p > 0) {
            for (int k = 0; k < p; ++k) if (!mulP(U)) return false;
            return true;
        }
        if (p == 0) return true;
        if (U.size() == 2 && U[0] == TT(0) && U[1] == TT(1)) { M += -p; return M <= 6; }
        if (U.size() == 2) {  // (la*u + lb)^-s
            if (!haveLin) { haveLin = true; la = U[1]; lb = U[0]; }
            else {
                const TT cross = la * U[0] - lb * U[1];
                const long double tol = 1e-12L * (fabsl((long double)(la * U[0])) + fabsl((long double)(lb * U[1])) + 1.0L);
                if (fabsl((long double)cross) > tol) return false;
                const TT kk = U[1] / la;
                TT pw = TT(1);
                for (int k2 = 0; k2 < -p; ++k2) pw *= kk;
                cf /= pw;
            }
            sPow += -p;
            return sPow <= 3 && std::isfinite(static_cast<double>(cf)) && cf != TT(0);
        }
        return false;
    };
    // even polynomial in x -> coefficients in u = x^2 (odd coeffs must vanish)
    auto evenU = [&](Id f, std::vector<TT>& U) -> bool {
        std::vector<TT> pc;
        if (!polyCoefT<TT>(f, pc)) return false;
        for (std::size_t k = 1; k < pc.size(); k += 2) if (pc[k] != TT(0)) return false;
        U.clear();
        for (std::size_t k = 0; k < pc.size(); k += 2) U.push_back(pc[k]);
        return true;
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return std::isfinite(static_cast<double>(cf));
            }
            case Op::Neg: cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::Var: xPow += sgn; return true;
            case Op::Sqrt: {
                std::vector<TT> U;
                if (sgn > 0) {  // sqrt in numerator: only constant case
                    if (!evenU(fn.a, U)) return false;
                    std::vector<TT> trim = U;
                    while (trim.size() > 1 && trim.back() == TT(0)) trim.pop_back();
                    if (trim.size() != 1 || trim[0] <= TT(0)) return false;
                    cf *= sqrtl((long double)trim[0]);
                    return std::isfinite(static_cast<double>(cf));
                }
                return setQ(-1, fn.a);
            }
            case Op::PowI: {
                const Node bn = t[fn.a];
                if (bn.op == Op::Sqrt) return setQ(sgn * fn.n, bn.a);
                const int e = sgn * fn.n;
                if (bn.op == Op::Var) { xPow += e; return true; }
                std::vector<TT> U;
                if (!evenU(fn.a, U)) return false;
                return mulUPow(U, e);
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                const Node bn = t[fn.a];
                if (bn.op == Op::Sqrt) {
                    const long double e2d = ev * sgn;
                    const long double e2r = roundl(e2d);
                    if (fabsl(e2d - e2r) > 1e-12L) return false;
                    return setQ(static_cast<int>(e2r), bn.a);
                }
                const long double e2d = 2.0L * ev * sgn;
                const long double e2r = roundl(e2d);
                if (fabsl(e2d - e2r) > 1e-12L || fabsl(e2r) > 24.0L) return false;
                const int e2 = static_cast<int>(e2r);
                if (bn.op == Op::Var) { xPow += e2; return true; }
                std::vector<TT> U;
                if (!evenU(fn.a, U)) return false;
                if (e2 % 2 == 0) return mulUPow(U, e2 / 2);
                return setQ(e2, fn.a);
            }
            default: {
                std::vector<TT> U;
                if (!evenU(f, U)) return false;
                return mulUPow(U, sgn > 0 ? 1 : -1);
            }
        }
    };
    if (!collect(i, 1)) return NIL;
    if (!haveQ || (qe != -1 && qe != -3)) return NIL;
    if ((xPow % 2) == 0) return NIL;
    if (cf == TT(0) || !std::isfinite(static_cast<double>(cf))) return NIL;
    const int e = -qe;  // 1 or 3
    std::vector<TT> qc;
    if (!evenU(Qnode, qc)) return NIL;
    while (qc.size() < 2) qc.push_back(TT(0));
    if (qc.size() != 2) return NIL;
    const TT d = qc[0], c = qc[1];
    if (c == TT(0)) return NIL;
    {  // fold xPow into P (uShift >= 0) or M (uShift < 0)
        const int uShift = (xPow - 1) / 2;
        if (uShift < 0) { M += -uShift; if (M > 6) return NIL; }
        else if (uShift > 0) {
            std::vector<TT> sh(static_cast<std::size_t>(uShift) + 1, TT(0));
            sh.back() = TT(1);
            if (!mulP(sh)) return NIL;
        }
    }
    auto mulVec = [&](const std::vector<TT>& A, const std::vector<TT>& B) {
        if (A.empty() || B.empty()) return std::vector<TT>{TT(0)};
        std::vector<TT> r(A.size() + B.size() - 1, TT(0));
        for (std::size_t j = 0; j < A.size(); ++j)
            for (std::size_t k = 0; k < B.size(); ++k) r[j + k] += A[j] * B[k];
        return r;
    };
    auto powVec = [&](std::vector<TT> base, int p) {
        std::vector<TT> r{TT(1)};
        for (int k = 0; k < p; ++k) r = mulVec(r, base);
        return r;
    };
    // u(t) = (t^2 - d)/c as polynomial in t
    const std::vector<TT> Ut{ -d / c, TT(0), TT(1) / c };
    std::vector<TT> N{TT(0)};
    {   // P(Ut) by Horner in Ut
        const int degP = static_cast<int>(P.size()) - 1;
        N = {P[static_cast<std::size_t>(degP)]};
        for (int k = degP - 1; k >= 0; --k) {
            N = mulVec(N, Ut);
            if (N.size() <= static_cast<std::size_t>(k)) N.resize(static_cast<std::size_t>(k) + 1, TT(0));
            N[static_cast<std::size_t>(k)] += P[static_cast<std::size_t>(k)];
        }
    }
    std::vector<TT> D{TT(1)};
    if (M > 0) D = mulVec(D, powVec(std::vector<TT>{-d, TT(0), TT(1)}, M));
    if (sPow > 0) D = mulVec(D, powVec(std::vector<TT>{lb * c - la * d, TT(0), la}, sPow));
    if (e == 3) D = mulVec(D, std::vector<TT>{TT(0), TT(0), TT(1)});
    for (const TT& v : N) if (!std::isfinite(static_cast<double>(v))) return NIL;
    for (const TT& v : D) if (!std::isfinite(static_cast<double>(v)) || v != v) return NIL;
    TT scale = cf;
    for (int k = 0; k < M + sPow - 1; ++k) scale *= c;
    if (M + sPow == 0) scale = cf / c;
    if (scale == TT(0) || !std::isfinite(static_cast<double>(scale))) return NIL;
    const Id G = ratIntegrateT<TT>(N, D);
    if (G == NIL) return NIL;
    const Id Snode = mk(Op::Sqrt, Qnode);
    std::unordered_map<Id, Id> memo;
    const Id R = substX(G, Snode, memo);
    if (R == NIL) return NIL;
    return scale == TT(1) ? R : mul(C(scale), R);
}


// Rounds 363/364 (rank 3, general integration, parts 26/27):
// cf * P(x) * Q1(x)^(-s) * Q2(x)^(qe/2), distinct quadratics,
// s in {1,2,3}, qe in {-3,-1,1,3}, deg P <= 4, Q2(0) > 0.
// Round 365 (part 28) extends: qe in {-5,5} as well; Q1 ~ x^s
// (s <= 6, incl. odd s; the old PowI-Var exponent -e/2 was a
// bug -- it integrated x^(-e/2) instead of x^e -- now -e);
// and Euler through another point x0 when Q2(0) <= 0
// (shift u = x - x0, re-expand P/Q1 in u, t back-substituted
// in x). Guards (harness-caught): Q1 ~ x^s with non-even Q2
// and (s >= 2 or |qe| = 5) bails to quadrature (numeric PF
// path garbage by cancellation); |qe| = 5 or s >= 2 requires
// integer y0 (conditioning).
// (Round 363 covered even quadratics with s <= 2, |qe| = 1;
// round 364 generalizes to arbitrary quadratics and |qe| = 3,
// s = 3.) Euler substitution for y^2 = Q2(x) through (0, y0),
// y0 = sqrt(Q2(0)): y = t*x + y0 gives, with Q2 = c*x^2+d1*x+e,
// x = (2*y0*t-d1)/(c-t^2), y = Ynum/(c-t^2) with
// Ynum = y0*c - d1*t + y0*t^2, dx = 2*Ynum/(c-t^2)^2 dt (all
// three identities verified with sympy); the integrand becomes
// rational in t (N_t/D_t built by polynomial products; the
// Ynum factors of dx/dt against Q2^(qe/2) cancel per the table
// in the code), ratIntegrateT gives G(t), and
// t = (c*x+d1)/(sqrt(Q2)+y0) (well-defined at x = 0, unlike
// (y-y0)/x) restores x via substX. The odd-x-power cases were
// already taken by round 362 (called first); proportional
// Q1 ~ Q2 is left to polyInvSqrtQuadAntiderT (round 358).
// Domain/branch: real wherever the integrand is real (Q2 > 0
// for qe < 0, Q2 >= 0 for qe > 0; Q2(0) > 0 so y0 is real); at
// poles returns the antiderivative difference, as elsewhere.
template <typename TT> inline Id Engine::distinctQuadEulerAntiderT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1);
    std::vector<TT> P{TT(1)};                 // numerator polynomial in x
    bool haveQ1 = false; TT qa = TT(0), qb = TT(0), q0c = TT(0); int sPow = 0;
    Id Qnode = NIL; int qe = 0; bool haveQ = false;   // (c*x^2+d)^(qe/2)
    auto setQ = [&](int e2, Id q) -> bool {
        if (haveQ) { if (q != Qnode) return false; qe += e2; return true; }
        haveQ = true; Qnode = q; qe = e2; return true;
    };
    auto setQ1 = [&](TT a, TT b, TT c0, int pw) -> bool {
        if (pw <= 0 || (a == TT(0) && b == TT(0) && c0 == TT(0))) return false;
        if (!haveQ1) { haveQ1 = true; qa = a; qb = b; q0c = c0; sPow = pw; return sPow <= ((a == TT(0) && c0 == TT(0)) ? 6 : 3); }
        const TT crs[3] = {qa * b - qb * a, qa * c0 - q0c * a, qb * c0 - q0c * b};
        const TT ref[3] = {qa * b, qa * c0, qb * c0};
        for (int k2 = 0; k2 < 3; ++k2) {
            const long double tol = 1e-12L * (fabsl((long double)ref[k2]) + fabsl((long double)(crs[k2])) + 1.0L);
            if (fabsl((long double)crs[k2]) > tol) return false;
        }
        TT kk = TT(0);
        if (qa != TT(0)) kk = a / qa;
        else if (qb != TT(0)) kk = b / qb;
        else kk = c0 / q0c;
        if (kk == TT(0)) return false;
        TT pwv = TT(1);
        for (int k2 = 0; k2 < pw; ++k2) pwv *= kk;
        cf /= pwv;
        sPow += pw;
        return sPow <= ((qa == TT(0) && q0c == TT(0)) ? 6 : 3) && cf != TT(0) && std::isfinite(static_cast<double>(cf));
    };
    // general quadratic a*x^2+b*x+c0 from a node
    auto genQuad = [&](Id f, TT& a, TT& b, TT& c0) -> bool {
        std::vector<TT> pc;
        if (!polyCoefT<TT>(f, pc)) return false;
        while (pc.size() > 1 && pc.back() == TT(0)) pc.pop_back();
        if (pc.empty() || pc.size() > 3) return false;
        a = pc.size() > 2 ? pc[2] : TT(0);
        b = pc.size() > 1 ? pc[1] : TT(0);
        c0 = pc[0];
        return a != TT(0) || b != TT(0);
    };
    auto mulPoly = [&](Id f) -> bool {
        std::vector<TT> pc;
        if (!polyCoefT<TT>(f, pc)) return false;
        if (P.size() + pc.size() - 1 > 5) return false;
        std::vector<TT> nc(P.size() + pc.size() - 1, TT(0));
        for (std::size_t j = 0; j < P.size(); ++j)
            for (std::size_t k = 0; k < pc.size(); ++k) nc[j + k] += P[j] * pc[k];
        P = std::move(nc);
        return true;
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return std::isfinite(static_cast<double>(cf));
            }
            case Op::Neg: cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::Var:
                return sgn > 0 ? mulPoly(f) : setQ1(TT(0), TT(1), TT(0), 1);
            case Op::Sqrt:
                return setQ(sgn > 0 ? 1 : -1, fn.a);
            case Op::PowI: {
                const Node bn = t[fn.a];
                if (bn.op == Op::Sqrt) return setQ(sgn * fn.n, bn.a);
                const int e = sgn * fn.n;
                if (bn.op == Op::Var) {
                    if (e > 0) return mulPoly(f);
                    // Round 365: Q1 = x with sPow = -e for any
                    // e < 0 (odd included; even-Q2 odd-j cases
                    // are already taken by round 362, called
                    // first). Fixes a latent bug: the old
                    // -e/2 gave x^(-e/2) instead of x^e (e.g.
                    // 1/(x^2*sqrt(x^2+4)) had a wrong
                    // antiderivative; caught by the round-365
                    // harness vs mpmath on a safe interval).
                    return setQ1(TT(0), TT(1), TT(0), -e);
                }
                if (e < 0) {
                    TT a, b, c0;
                    if (!genQuad(fn.a, a, b, c0)) return false;
                    return setQ1(a, b, c0, -e);
                }
                return mulPoly(f);
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                const Node bn = t[fn.a];
                if (bn.op == Op::Sqrt) {
                    const long double e2d = ev * sgn;
                    const long double e2r = roundl(e2d);
                    if (fabsl(e2d - e2r) > 1e-12L) return false;
                    return setQ(static_cast<int>(e2r), bn.a);
                }
                const long double e2d = 2.0L * ev * sgn;
                const long double e2r = roundl(e2d);
                if (fabsl(e2d - e2r) > 1e-12L || fabsl(e2r) > 24.0L) return false;
                const int e2 = static_cast<int>(e2r);
                if (e2 % 2 != 0) return setQ(e2, fn.a);
                if (bn.op == Op::Var) {
                    if (e2 > 0) return mulPoly(f);
                    return setQ1(TT(0), TT(1), TT(0), -e2 / 2);
                }
                if (e2 < 0) {
                    TT a, b, c0;
                    if (!genQuad(fn.a, a, b, c0)) return false;
                    return setQ1(a, b, c0, -e2 / 2);
                }
                return mulPoly(f);
            }
            default: {
                if (sgn > 0) return mulPoly(f);
                TT a, b, c0;
                if (!genQuad(f, a, b, c0)) return false;
                return setQ1(a, b, c0, 1);
            }
        }
    };
    if (!collect(i, 1)) return NIL;
    if (!haveQ || !haveQ1) return NIL;
    if (qe != -5 && qe != -3 && qe != -1 && qe != 1 && qe != 3 && qe != 5) return NIL;
    if (sPow < 1 || sPow > ((qa == TT(0) && q0c == TT(0)) ? 6 : 3)) return NIL;
    if (cf == TT(0) || !std::isfinite(static_cast<double>(cf))) return NIL;
    while (P.size() > 1 && P.back() == TT(0)) P.pop_back();
    if (P.empty() || (P.size() == 1 && P[0] == TT(0))) return NIL;
    std::vector<TT> qc;
    if (!polyCoefT<TT>(Qnode, qc)) return NIL;
    while (qc.size() > 1 && qc.back() == TT(0)) qc.pop_back();
    if (qc.empty() || qc.size() > 3) return NIL;
    TT d = qc[0];
    TT d1 = qc.size() > 1 ? qc[1] : TT(0);
    const TT c = qc.size() > 2 ? qc[2] : TT(0);
    if (c == TT(0)) return NIL;
    // Round 365: Euler through another point when Q2(0) <= 0.
    // With u = x - x0, Q2 in u is c*u^2 + D1*u + E with
    // D1 = 2*c*x0 + d1 and E = Q2(x0) = y0^2 > 0; P and Q1 are
    // re-expanded in u (binomial shift), the round-364 algebra
    // runs in u, and t = (c*u + D1)/(sqrt(Q2) + y0) becomes
    // (c*x + (D1 - c*x0))/(sqrt(Q2) + y0) in x. x0 = 0 whenever
    // Q2(0) > 0 (bit-identical to rounds 363/364); otherwise
    // integer points are tried in order 1,-1,2,-2,...,20,-20,
    // preferring a perfect-square E (conditioning, cf. the
    // sPow >= 2 guard on y0 below). Shift identities verified
    // with sympy before coding.
    const bool q1isXpow = (qa == TT(0) && q0c == TT(0));  // Q1 ~ x^sPow
    long double x0l = 0.0L;
    long double El = static_cast<long double>(d);
    if (!(El > 0.0L)) {
        bool found = false;
        long double fx = 0.0L, fe = 0.0L;
        for (int cand = 1; cand <= 20 && !found; ++cand) {
            for (int sgn2 = 1; sgn2 >= -1; sgn2 -= 2) {
                const long double xv = static_cast<long double>(sgn2 * cand);
                const long double ev = static_cast<long double>(c) * xv * xv +
                                       static_cast<long double>(d1) * xv +
                                       static_cast<long double>(d);
                if (!(ev > 0.0L)) continue;
                if (!found) { found = true; fx = xv; fe = ev; }
                const long double yr = sqrtl(ev);
                const long double yi = roundl(yr);
                if (yi > 0.0L && fabsl(yr - yi) <= 1e-9L * (1.0L + fabsl(yr))) {
                    fx = xv; fe = ev; found = true;
                    cand = 21;  // break out of both loops
                    break;
                }
            }
        }
        if (!found) return NIL;
        x0l = fx; El = fe;
    }
    TT tNumConst = d1;  // D1 - c*x0 in x; equals d1 when x0 = 0
    if (x0l != 0.0L) {
        const TT x0 = static_cast<TT>(x0l);
        const TT D1u = TT(2) * c * x0 + d1;
        tNumConst = D1u - c * x0;
        // P(x) re-expanded in u = x - x0: Pu[j] =
        // sum_{k>=j} P[k] * C(k,j) * x0^(k-j).
        std::vector<TT> Pu(P.size(), TT(0));
        for (std::size_t k = 0; k < P.size(); ++k) {
            TT comb = TT(1);
            TT xp = TT(1);
            for (std::size_t j = k + 1; j-- > 0;) {
                // j runs k, k-1, ..., 0 in this loop body
                Pu[j] += P[k] * comb * xp;
                if (j > 0) {
                    comb *= static_cast<TT>(static_cast<long double>(j));
                    comb /= static_cast<TT>(static_cast<long double>(k - j + 1));
                    xp *= x0;
                }
            }
        }
        P = std::move(Pu);
        const TT qb2 = TT(2) * qa * x0 + qb;
        const TT q0c2 = qa * x0 * x0 + qb * x0 + q0c;
        qb = qb2; q0c = q0c2;
        d1 = D1u;
        d = static_cast<TT>(El);
    }
    // Round 365 guard (harness-caught): Q1 ~ x^s with a
    // non-even Q2 (d1 != 0 in the working coordinates) sends
    // ratIntegrateT down its numeric partial-fraction path
    // with repeated roots (Nx^s * Dx^s) and returns garbage
    // by cancellation (e.g. 1/(x^3*sqrt(1+x+x^2)) came back
    // constant ~-3.3e15; 1/(x^2*(1+x+x^2)^(3/2)) was off by
    // ~3e-2..3). Bail to quadrature for that subcase only;
    // even Q2 (d1 == 0, e.g. 1/(x^2*sqrt(x^2+4))) is fine.
    if (q1isXpow && d1 != TT(0) && (sPow >= 2 || qe == 5 || qe == -5)) return NIL;
    {  // Q1 proportional to Q2: round 358 territory, bail out
        const TT crs[3] = {qa * d1 - qb * c, qa * d - q0c * c, qb * d - q0c * d1};
        const TT ref[3] = {qa * d1, qa * d, qb * d};
        bool prop = true;
        for (int k2 = 0; k2 < 3; ++k2) {
            const long double tol = 1e-12L * (fabsl((long double)ref[k2]) + fabsl((long double)(crs[k2])) + 1.0L);
            if (fabsl((long double)crs[k2]) > tol) { prop = false; break; }
        }
        if (prop) return NIL;
    }
    auto mulVec = [&](const std::vector<TT>& A, const std::vector<TT>& B) {
        if (A.empty() || B.empty()) return std::vector<TT>{TT(0)};
        std::vector<TT> r(A.size() + B.size() - 1, TT(0));
        for (std::size_t j = 0; j < A.size(); ++j)
            for (std::size_t k = 0; k < B.size(); ++k) r[j + k] += A[j] * B[k];
        return r;
    };
    auto powVec = [&](const std::vector<TT>& base, int pw) {
        std::vector<TT> r{TT(1)};
        for (int k = 0; k < pw; ++k) r = mulVec(r, base);
        return r;
    };
    const TT y0 = static_cast<TT>(sqrtl(static_cast<long double>(d)));
    if (!(y0 > TT(0))) return NIL;
    if (sPow >= 2 || qe == 5 || qe == -5) {  // conditioning guard (measured): s = 2 with
        // Round 365: |qe| = 5 joins the guard -- the shifted
        // (x^2-10)^(5/2)/x case (y0 = sqrt(6)) degraded to
        // 1.4e-6 absolute in double mode (harness), while
        // y0-integer |qe| = 5 cases stay at ~1e-15.
        // irrational sqrt(d) degraded to ~2e-13 in double mode
        // (2/(x^2+1)^2/sqrt(3-x^2)) vs ~1e-15 from quadrature.
        const long double yr = roundl(static_cast<long double>(y0));
        if (fabsl(static_cast<long double>(y0) - yr) > 1e-9L * (1.0L + fabsl(static_cast<long double>(y0)))) return NIL;
    }
    const std::vector<TT> Nx{-d1, TT(2) * y0};
    const std::vector<TT> Dx{c, TT(0), -TT(1)};
    const std::vector<TT> Ynum{y0 * c, -d1, y0};
    std::vector<TT> Q1num = mulVec(powVec(Nx, 2), std::vector<TT>{qa});
    {
        const std::vector<TT> termB = mulVec(mulVec(Nx, Dx), std::vector<TT>{qb});
        const std::vector<TT> termC = mulVec(powVec(Dx, 2), std::vector<TT>{q0c});
        for (const std::vector<TT>* term : {&termB, &termC}) {
            if (Q1num.size() < term->size()) Q1num.resize(term->size(), TT(0));
            for (std::size_t k = 0; k < term->size(); ++k) Q1num[k] += (*term)[k];
        }
    }
    const int degP = static_cast<int>(P.size()) - 1;
    std::vector<TT> Pnum{TT(0)};
    {
        std::vector<TT> pNx{TT(1)}, pDx{TT(1)};
        for (int k = 0; k <= degP; ++k) {
            if (k > 0) { pNx = mulVec(pNx, Nx); pDx = mulVec(pDx, Dx); }
            std::vector<TT> term = (k == degP) ? pNx : mulVec(pNx, powVec(Dx, degP - k));
            for (auto& v : term) v *= P[static_cast<std::size_t>(k)];
            if (Pnum.size() < term.size()) Pnum.resize(term.size(), TT(0));
            for (std::size_t j = 0; j < term.size(); ++j) Pnum[j] += term[j];
        }
    }
    // Cancel common factors before ratIntegrateT (conditioning).
    // With Ynum as above, y = Ynum/Dx and dx/dt = 2*Ynum/Dx^2, so
    // Q2^(qe/2) * dx/dt is: qe=-1: 2/Dx; qe=1: 2*Ynum^2/Dx^3;
    // qe=3: 2*Ynum^4/Dx^5; qe=-3: 2*Dx/Ynum^2. Dx powers shared
    // by Nt (Dx^(2s) from Q1^-s, plus Dx for qe<0) and Dt
    // (Dx^(degP+2) from P(x)*dx/dt, plus Dx^(-qe) for qe>0)
    // cancel. (Even case: Ynum = y0*(c+t^2), recovering round
    // 363's 2d*(c+t^2)^2 for qe = 1.)
    std::vector<TT> Nt = Pnum;
    std::vector<TT> extraDenom{TT(1)};
    int ntDx, dtDx;
    if (qe == -1) {
        for (auto& v : Nt) v *= TT(2);
        ntDx = 2 * sPow + 1; dtDx = degP + 2;
    } else if (qe == 1) {
        Nt = mulVec(Nt, powVec(Ynum, 2));
        for (auto& v : Nt) v *= TT(2);
        ntDx = 2 * sPow; dtDx = degP + 3;
    } else if (qe == 3) {
        Nt = mulVec(Nt, powVec(Ynum, 4));
        for (auto& v : Nt) v *= TT(2);
        ntDx = 2 * sPow; dtDx = degP + 5;
    } else if (qe == 5) {  // Q2^(5/2)*dx/dt = 2*Ynum^6/Dx^7
        Nt = mulVec(Nt, powVec(Ynum, 6));
        for (auto& v : Nt) v *= TT(2);
        ntDx = 2 * sPow; dtDx = degP + 7;
    } else if (qe == -5) {  // Q2^(-5/2)*dx/dt = 2*Dx^3/Ynum^4
        for (auto& v : Nt) v *= TT(2);
        ntDx = 2 * sPow + 3; dtDx = degP;
        extraDenom = powVec(Ynum, 4);
    } else {  // qe == -3: Q2^(-3/2)*dx/dt = 2*Dx/Ynum^2 (no Dx denom)
        for (auto& v : Nt) v *= TT(2);
        ntDx = 2 * sPow + 1; dtDx = degP;
        extraDenom = powVec(Ynum, 2);
    }
    const int cancelDx = ntDx < dtDx ? ntDx : dtDx;
    Nt = mulVec(Nt, powVec(Dx, ntDx - cancelDx));  // Q1(x)^-s = Dx^(2s)/Q1num^s
    for (auto& v : Nt) v *= cf;
    std::vector<TT> Dt = powVec(Dx, dtDx - cancelDx);
    Dt = mulVec(Dt, powVec(Q1num, sPow));
    Dt = mulVec(Dt, extraDenom);
    if (Dt.size() > 25 || Nt.size() > 25) return NIL;
    for (const TT& v : Nt) if (!std::isfinite(static_cast<double>(v))) return NIL;
    for (const TT& v : Dt) if (!std::isfinite(static_cast<double>(v)) || v != v) return NIL;
    const Id G = ratIntegrateT<TT>(Nt, Dt);
    if (G == NIL) return NIL;
    const Id Snode = mk(Op::Sqrt, Qnode);
    Id tNum = mul(C(c), X);
    if (tNumConst != TT(0)) tNum = plus(tNum, C(tNumConst));
    const Id tNode = dv(tNum, plus(Snode, C(y0)));
    std::unordered_map<Id, Id> memo;
    const Id R = substX(G, tNode, memo);
    if (R == NIL) return NIL;
    return R;
}

// Round 366 (rank 3, general integration, part 29): rational
// functions of exp(h*x). Any integrand built from constants and
// Exp/Sinh/Cosh/Tanh of linear arguments a*x+b (a/h integer for a
// common step h > 0, the rational gcd of the a's) by +,-,*,/ and
// integer powers is a rational function R(u), u = exp(h*x):
// sinh/cosh/tanh expand via u^k and u^-k. Then dx = du/(h*u), so
// the integral is (1/h) * ratIntegrate(R(u)/u) with u substituted
// back. Domain/branch: u > 0 always; the antiderivative is valid
// on any interval where the integrand is defined (poles of R on
// u > 0 are poles of the integrand); ln|u-r| terms from
// ratIntegrate keep the absolute value. Guards: |a/h| <= 12,
// numerator/denominator degrees <= 20 after cancelling common
// powers of u, integer powers |n| <= 12; any bare x, trig, log or
// non-integer power rejects the rule (quadrature fallback).
template <typename TT> inline Id Engine::expRatAntiderT(Id i) {
    std::vector<TT> slopes;
    std::function<bool(Id, int)> walk = [&](Id f, int depth) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) return true;
        switch (fn.op) {
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                return walk(fn.a, depth + 1) && walk(fn.b, depth + 1);
            case Op::Neg: return walk(fn.a, depth + 1);
            case Op::PowI:
                return fn.n >= -12 && fn.n <= 12 && walk(fn.a, depth + 1);
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                if (fabsl(ev - roundl(ev)) > 1e-12L || fabsl(ev) > 12.0L) return false;
                return walk(fn.a, depth + 1);
            }
            case Op::Exp: case Op::Sinh: case Op::Cosh: case Op::Tanh: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                slopes.push_back(a);
                return true;
            }
            default: return false;
        }
    };
    if (!walk(i, 0) || slopes.empty()) return NIL;
    // step h = rational gcd of the slopes (each a = p/q, q <= 24)
    long long L = 1;
    std::vector<std::pair<long long, long long>> pq;
    for (TT a : slopes) {
        bool found = false;
        for (long long q = 1; q <= 24 && !found; ++q) {
            const long double p = roundl(static_cast<long double>(a) * (long double)q);
            if (p != 0.0L && fabsl(static_cast<long double>(a) - p / (long double)q) <=
                                 1e-12L * std::max(1.0L, fabsl(static_cast<long double>(a)))) {
                pq.emplace_back(static_cast<long long>(p), q);
                L = L / std::gcd(L, q) * q;
                if (L > 27720) return NIL;
                found = true;
            }
        }
        if (!found) return NIL;
    }
    long long g = 0;
    for (auto [p, q] : pq) g = std::gcd(g, p * (L / q) < 0 ? -(p * (L / q)) : p * (L / q));
    if (g == 0) return NIL;
    const TT h = TT(g) / TT(L);
    auto slopeK = [&](TT a, int& k) -> bool {
        const long double kd = static_cast<long double>(a / h);
        const long double kr = roundl(kd);
        if (fabsl(kd - kr) > 1e-9L || fabsl(kr) > 12.0L || kr == 0.0L) return false;
        k = static_cast<int>(kr);
        return true;
    };
    for (TT a : slopes) { int k; if (!slopeK(a, k)) return NIL; }
    using Poly = std::vector<TT>;
    struct Rat { Poly N, D; };
    auto trim = [](Poly& p) { while (p.size() > 1 && p.back() == TT(0)) p.pop_back(); };
    std::function<bool(Rat&)> norm = [&](Rat& r) -> bool {
        trim(r.N); trim(r.D);
        if (r.N.empty() || r.D.empty()) return false;
        if (r.D.size() == 1 && r.D[0] == TT(0)) return false;
        std::size_t sN = 0, sD = 0;
        while (sN < r.N.size() && r.N[sN] == TT(0)) ++sN;
        while (sD < r.D.size() && r.D[sD] == TT(0)) ++sD;
        if (sN == r.N.size()) return false;  // zero numerator
        const std::size_t s = std::min(sN, sD);
        if (s > 0) {
            r.N.erase(r.N.begin(), r.N.begin() + static_cast<long>(s));
            r.D.erase(r.D.begin(), r.D.begin() + static_cast<long>(s));
        }
        if (r.N.size() > 21 || r.D.size() > 21) return false;
        for (TT v : r.N) if (!std::isfinite(static_cast<double>(v))) return false;
        for (TT v : r.D) if (!std::isfinite(static_cast<double>(v))) return false;
        return true;
    };
    auto mulP = [&](const Poly& p, const Poly& q) {
        Poly r(p.size() + q.size() - 1, TT(0));
        for (std::size_t a2 = 0; a2 < p.size(); ++a2)
            for (std::size_t b2 = 0; b2 < q.size(); ++b2) r[a2 + b2] += p[a2] * q[b2];
        return r;
    };
    auto addP = [&](const Poly& p, const Poly& q, TT sgn) {
        Poly r(std::max(p.size(), q.size()), TT(0));
        for (std::size_t a2 = 0; a2 < p.size(); ++a2) r[a2] += p[a2];
        for (std::size_t a2 = 0; a2 < q.size(); ++a2) r[a2] += sgn * q[a2];
        return r;
    };
    std::function<bool(Id, int, Rat&)> conv = [&](Id f, int depth, Rat& out) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v1 = evalAtL(f, 0.37L), v2 = evalAtL(f, 1.91L);
            if (!std::isfinite(static_cast<double>(v1)) || v1 != v2) return false;
            out = Rat{{static_cast<TT>(v1)}, {TT(1)}};
            return v1 != 0.0L;
        }
        Rat A, B;
        switch (fn.op) {
            case Op::Neg:
                if (!conv(fn.a, depth + 1, out)) return false;
                for (TT& v : out.N) v = -v;
                return true;
            case Op::Add: case Op::Sub:
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                out.N = addP(mulP(A.N, B.D), mulP(B.N, A.D), fn.op == Op::Add ? TT(1) : TT(-1));
                out.D = mulP(A.D, B.D);
                return norm(out);
            case Op::Mul:
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                out.N = mulP(A.N, B.N);
                out.D = mulP(A.D, B.D);
                return norm(out);
            case Op::Div:
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                out.N = mulP(A.N, B.D);
                out.D = mulP(A.D, B.N);
                return norm(out);
            case Op::PowI: case Op::Pow: {
                int n;
                if (fn.op == Op::PowI) n = fn.n;
                else n = static_cast<int>(roundl(static_cast<long double>(t[fn.b].v)));
                if (!conv(fn.a, depth + 1, A)) return false;
                if (n == 0) { out = Rat{{TT(1)}, {TT(1)}}; return true; }
                Rat base = n > 0 ? A : Rat{A.D, A.N};
                out = Rat{{TT(1)}, {TT(1)}};
                for (int e = 0; e < (n > 0 ? n : -n); ++e) {
                    out.N = mulP(out.N, base.N);
                    out.D = mulP(out.D, base.D);
                    if (!norm(out)) return false;
                }
                return true;
            }
            case Op::Exp: case Op::Sinh: case Op::Cosh: case Op::Tanh: {
                TT a, b;
                int k;
                if (!linT<TT>(fn.a, a, b) || !slopeK(a, k)) return false;
                const int s = k > 0 ? k : -k;
                if (fn.op == Op::Exp) {
                    const TT cf = std::exp(b);
                    out.N.assign(static_cast<std::size_t>(s) + 1, TT(0));
                    out.D.assign(static_cast<std::size_t>(s) + 1, TT(0));
                    if (k > 0) { out.N[static_cast<std::size_t>(s)] = cf; out.D[0] = TT(1); }
                    else { out.N[0] = cf; out.D[static_cast<std::size_t>(s)] = TT(1); }
                    return norm(out);
                }
                auto hyp = [&](bool coshLike) {
                    Rat r;
                    r.N.assign(static_cast<std::size_t>(2 * s) + 1, TT(0));
                    r.D.assign(static_cast<std::size_t>(s) + 1, TT(0));
                    r.N[static_cast<std::size_t>(k + s)] += std::exp(b) / TT(2);
                    r.N[static_cast<std::size_t>(-k + s)] +=
                        (coshLike ? TT(1) : TT(-1)) * std::exp(-b) / TT(2);
                    r.D[static_cast<std::size_t>(s)] = TT(1);
                    return r;
                };
                if (fn.op == Op::Tanh) {
                    Rat sh = hyp(false), ch = hyp(true);
                    out.N = mulP(sh.N, ch.D);
                    out.D = mulP(sh.D, ch.N);
                    return norm(out);
                }
                out = hyp(fn.op == Op::Cosh);
                return norm(out);
            }
            default: return false;
        }
    };
    Rat R;
    if (!conv(i, 0, R)) return NIL;
    Poly Du(R.D.size() + 1, TT(0));  // R(u)/u: denominator gains a factor u
    for (std::size_t a2 = 0; a2 < R.D.size(); ++a2) Du[a2 + 1] = R.D[a2];
    {   // cancel a common power of u between numerator and Du
        std::size_t sN = 0, sD = 0;
        while (sN < R.N.size() && R.N[sN] == TT(0)) ++sN;
        while (sD < Du.size() && Du[sD] == TT(0)) ++sD;
        const std::size_t s = std::min(sN, sD);
        if (s > 0) {
            R.N.erase(R.N.begin(), R.N.begin() + static_cast<long>(s));
            Du.erase(Du.begin(), Du.begin() + static_cast<long>(s));
        }
    }
    trim(R.N); trim(Du);
    Id G;
    if (Du.size() == 1) {  // polynomial in u (e.g. e^x/(cosh x - sinh x) = u^2)
        Poly Nc = R.N;
        for (TT& v : Nc) v /= Du[0];
        G = fromCoefT<TT>(Nc, 1);
    } else {
        G = ratIntegrateT<TT>(R.N, Du);
    }
    if (G == NIL) return NIL;
    const Id uNode = mk(Op::Exp, linNodeT<TT>(h, TT(0)));
    std::unordered_map<Id, Id> memo;
    const Id res = substX(G, uNode, memo);
    if (res == NIL) return NIL;
    return mul(cst(static_cast<long double>(TT(1) / h)), res);
}


// Round 368 (rank 3, general integration, part 31): rational
// functions of x and (a*x+b)^(p/q). With u = (a0*x+b0)^(1/L),
// L = lcm of the reduced denominators q (<= 30), every atom
// (c*(a0*x+b0))^(p/q) with c > 0 is c^(p/q)*u^(p*L/q), x itself
// is (u^L-b0)/a0, and dx = L*u^(L-1)/a0 du, so the integral is
// ratIntegrate(R(u)*L*u^(L-1)/a0) with u substituted back
// (Sqrt/Cbrt/Pow(.,1/L)). Covers sqrt(x)/(2x+3) shapes,
// 1/(1+sqrt(1+x)), (3x-1)^(4/3)/x^2, fractional-power
// polynomials. Domain/branch: valid where the integrand is
// defined (for even q the linear base must be >= 0 for u to be
// real; odd-q atoms use the real-root extension via Cbrt/Pow).
// Guards: |p| <= 36, q <= 12, integer powers |n| <= 12,
// intermediate degrees <= 220, rational final degrees <= 20
// (partial-fraction conditioning, as in rounds 366/367); any
// other function or a second, non-proportional linear base
// rejects the rule (quadrature fallback).
// Round 375 (integration, overnight 12/12, part 38): rational in
// x and fractional powers of two linear forms L1=a1*x+b1,
// L2=a2*x+b2 (non-proportional), i.e. rational in x and
// ((a1*x+b1)/(a2*x+b2))^(1/q) up to a leftover L2^beta class.
// Generalizes round 368 (one linear form) to the Moebius case:
// t^q = L1/L2 gives x = (b1-b2*t^q)/(a2*t^q-a1),
// L2 = Delta/(a2*t^q-a1), L1 = Delta*t^q/(a2*t^q-a1) with
// Delta = a2*b1-a1*b2, dx = -Delta*q*t^(q-1)/(a2*t^q-a1)^2 dt,
// so the integrand becomes rational in t whenever the total
// leftover exponent class beta (mod 1) vanishes. Intermediate
// sums keep one rational per beta class (beta = m/q), so e.g.
// sqrt(x-5)*sqrt(x+3)/((x-1)*(x^2-25)) works although neither
// sqrt alone is rational in t. Closes e.g. sqrt((1-x)/(1+x)),
// x*sqrt((x-2)/(3-x)), 1/((x+1)^2*(x-1)^4)^(1/3),
// 1/((x-1)^3*(x+2)^5)^(1/4), ((x-1)^2*(x+1))^(1/3)/x^2,
// 1/(x^2*(1-3/x)^(4/3)). Domain/branch: wherever the integrand
// is real (even q needs L1/L2 >= 0 for the substituted root;
// odd q uses the real root); at poles returns the antiderivative
// difference, as elsewhere. Guards: q <= 12, |exponents| <= 12,
// final degrees <= 25, positive proportionality only when
// identifying linear forms (a negative ratio would introduce a
// complex constant factor).
template <typename TT> inline Id Engine::mobiusFracPowAntiderT(Id i) {
    struct Form { TT a, b; };
    std::vector<Form> forms;
    auto ratExp = [](long double ev, int& p, int& q) -> bool {
        for (int qq = 1; qq <= 12; ++qq) {
            const long double pp = roundl(ev * qq);
            if (fabsl(ev - pp / qq) <= 1e-12L * std::max(1.0L, fabsl(ev))) {
                if (fabsl(pp) > 36.0L) return false;
                p = static_cast<int>(pp); q = qq;
                const int g = std::gcd(p < 0 ? -p : p, q);
                if (g > 1) { p /= g; q /= g; }
                return true;
            }
        }
        return false;
    };
    // Factor f^s (s = +-1, or s*n under PowI) as cf * prod L_i^k_i.
    // Identify one linear factor a*x+b (positive proportionality
    // only) among the at most two forms.
    auto addForm = [&](TT a, TT b, int s, TT& cf,
                       std::vector<std::pair<int, int>>& fac) -> bool {
        for (std::size_t j = 0; j < forms.size(); ++j) {
            const TT c = a / forms[j].a;
            if (c > TT(0) && fabsl(static_cast<long double>(b - c * forms[j].b)) <=
                    1e-12L * std::max(1.0L, fabsl(static_cast<long double>(b)))) {
                cf *= static_cast<TT>(powl(static_cast<long double>(c), (long double)s));
                fac.push_back({static_cast<int>(j), s});
                return true;
            }
        }
        if (forms.size() >= 2) return false;
        forms.push_back({a, b});
        fac.push_back({static_cast<int>(forms.size()) - 1, s});
        return true;
    };
    bool sawLinearAtom = false;  // round 489: see guard below
    std::function<bool(Id, int, TT&, std::vector<std::pair<int, int>>&, int)> parseFact =
        [&](Id f, int s, TT& cf, std::vector<std::pair<int, int>>& fac, int depth) -> bool {
        if (depth > 40 || s == 0 || s < -24 || s > 24) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L) return false;
            cf *= static_cast<TT>(powl(v, (long double)s));
            return std::isfinite(static_cast<double>(cf));
        }
        TT a, b;
        if (linT<TT>(f, a, b) && a != TT(0)) {
            sawLinearAtom = true;
            return addForm(a, b, s, cf, fac);
        }
        // Round 489: quadratic base with real roots factors into
        // the two linear forms, e.g. (1-x^2)^(1/4) = ((1+x)(1-x))^(1/4).
        // Signs are chosen so the leftover constant cf0 > 0 (the
        // atom check needs cf^(p/q) real); the canonical choice
        // (x-rlo)(rhi-x) for a concave quadratic, (x-rlo)(x-rhi)
        // for convex, is tried first, then the both-flipped /
        // other-flipped assignment, so factors already seen as
        // separate atoms still match by positive proportionality.
        {
            std::vector<TT> pc;
            if (polyCoefT<TT>(f, pc)) {
                while (pc.size() > 1 && pc.back() == TT(0)) pc.pop_back();
                if (pc.size() == 3 && pc[2] != TT(0)) {
                    const TT disc = pc[1] * pc[1] - TT(4) * pc[2] * pc[0];
                    const TT sc = pc[1] * pc[1] +
                                  std::abs(TT(4) * pc[2] * pc[0]);
                    if (disc < -TT(1e-12) * std::max(TT(1), sc))
                        return false;  // complex roots: not two real forms
                    const TT sq = std::sqrt(std::max(TT(0), disc));
                    const TT r1 = (-pc[1] - sq) / (TT(2) * pc[2]);
                    const TT r2 = (-pc[1] + sq) / (TT(2) * pc[2]);
                    const TT rlo = std::min(r1, r2), rhi = std::max(r1, r2);
                    const TT sgn[2][2] = {
                        {TT(1), pc[2] > TT(0) ? TT(1) : TT(-1)},
                        {TT(-1), pc[2] > TT(0) ? TT(-1) : TT(1)}};
                    for (int trial = 0; trial < 2; ++trial) {
                        const TT sa = sgn[trial][0], sb = sgn[trial][1];
                        const TT cf0 = pc[2] / (sa * sb);  // > 0
                        const std::size_t nf = forms.size(), nfac = fac.size();
                        const TT cfSave = cf;
                        cf *= static_cast<TT>(powl(
                            static_cast<long double>(cf0), (long double)s));
                        if (addForm(sa, -sa * rlo, s, cf, fac) &&
                            addForm(sb, -sb * rhi, s, cf, fac))
                            return std::isfinite(static_cast<double>(cf));
                        forms.resize(nf);
                        fac.resize(nfac);
                        cf = cfSave;
                    }
                    return false;
                }
            }
        }
        switch (fn.op) {
            case Op::Neg:
                cf *= TT(-1);  // (-1)^s = -1 for s = +-1; PowI path
                               // only reaches here with s = +-n and
                               // (-1)^n is handled by parity below
                if (s % 2 == 0) cf *= TT(-1);
                return parseFact(fn.a, s, cf, fac, depth + 1);
            case Op::Mul:
                return parseFact(fn.a, s, cf, fac, depth + 1) &&
                       parseFact(fn.b, s, cf, fac, depth + 1);
            case Op::Div:
                return parseFact(fn.a, s, cf, fac, depth + 1) &&
                       parseFact(fn.b, -s, cf, fac, depth + 1);
            case Op::PowI:
                if (fn.n < -12 || fn.n > 12 || fn.n == 0) return false;
                return parseFact(fn.a, s * fn.n, cf, fac, depth + 1);
            default: return false;
        }
    };
    struct Atom { TT cf; long long n1, d1, n2, d2; };  // cf*L1^(n1/d1)*L2^(n2/d2)
    std::unordered_map<Id, Atom> atoms;
    std::function<bool(Id, int)> walk = [&](Id f, int depth) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX || fn.op == Op::Var) return true;
        switch (fn.op) {
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                return walk(fn.a, depth + 1) && walk(fn.b, depth + 1);
            case Op::Neg: return walk(fn.a, depth + 1);
            case Op::PowI:
                return fn.n >= -12 && fn.n <= 12 && walk(fn.a, depth + 1);
            case Op::Sqrt: case Op::Cbrt: case Op::Pow: {
                int p, q;
                Id base;
                if (fn.op == Op::Pow) {
                    if (t[fn.b].hasX) return false;
                    if (!ratExp(static_cast<long double>(t[fn.b].v), p, q)) return false;
                    if (q == 1) return p >= -12 && p <= 12 && walk(fn.a, depth + 1);
                    base = fn.a;
                } else {
                    p = 1; q = fn.op == Op::Sqrt ? 2 : 3; base = fn.a;
                }
                TT cf = TT(1);
                std::vector<std::pair<int, int>> fac;
                if (!parseFact(base, 1, cf, fac, 0) || fac.empty()) return false;
                if (!(cf > TT(0))) return false;  // cf^(p/q) must be real
                long long nn[2] = {0, 0};
                for (auto& pr : fac) nn[pr.first] += (long long)p * pr.second;
                Atom at;
                at.cf = static_cast<TT>(powl(static_cast<long double>(cf),
                                             (long double)p / q));
                long long g1 = std::gcd(nn[0] < 0 ? -nn[0] : nn[0], (long long)q);
                long long g2 = std::gcd(nn[1] < 0 ? -nn[1] : nn[1], (long long)q);
                at.n1 = nn[0] / g1; at.d1 = q / g1;
                at.n2 = nn[1] / g2; at.d2 = q / g2;
                atoms[f] = at;
                return true;
            }
            default: return false;
        }
    };
    if (!walk(i, 0) || atoms.empty() || forms.size() != 2) return NIL;
    // Round 489 guard: quadratic factoring is only for mixed
    // integrands that also carry a linear-form atom (the two
    // Timofeev cases). A lone quadratic atom (e.g. sqrt(1-x^2)
    // surfacing from asin(x)*sqrt(1-x^2) transforms) made this
    // rule produce forms whose downstream simplification blew
    // up (>280 s on the Timofeev table vs 31 s before); those
    // cases belong to eulerSqrtQuad / fracPowRat / invTrigDirect
    // as before round 489.
    if (!sawLinearAtom) return NIL;
    long long Q = 1;
    for (auto& kv : atoms) {
        Q = Q / std::gcd(Q, kv.second.d1) * kv.second.d1;
        Q = Q / std::gcd(Q, kv.second.d2) * kv.second.d2;
        if (Q > 12) return NIL;
    }
    if (Q < 2) return NIL;
    const TT a1 = forms[0].a, b1 = forms[0].b, a2 = forms[1].a, b2 = forms[1].b;
    const TT Delta = a2 * b1 - a1 * b2;
    if (Delta == TT(0)) return NIL;
    using Poly = std::vector<TT>;
    struct Rat { Poly N, D; };
    auto trim = [](Poly& p) { while (p.size() > 1 && p.back() == TT(0)) p.pop_back(); };
    int gcdAttempts = 0;  // round 489 rescue: bound GCD work per call
    std::function<bool(Rat&)> norm = [&](Rat& r) -> bool {
        trim(r.N); trim(r.D);
        if (r.N.empty() || r.D.empty()) return false;
        if (r.D.size() == 1 && r.D[0] == TT(0)) return false;
        std::size_t sN = 0, sD = 0;
        while (sN < r.N.size() && r.N[sN] == TT(0)) ++sN;
        while (sD < r.D.size() && r.D[sD] == TT(0)) ++sD;
        if (sN == r.N.size()) { r.N = {TT(0)}; r.D = {TT(1)}; return true; }
        const std::size_t s = std::min(sN, sD);
        if (s > 0) {
            r.N.erase(r.N.begin(), r.N.begin() + static_cast<long>(s));
            r.D.erase(r.D.begin(), r.D.begin() + static_cast<long>(s));
        }
        // Round 489: cancel a common polynomial factor once the
        // degrees pass 12 (intermediate blow-up otherwise
        // exceeds the caps before the final reduction). Without it, cases like
        // x*(1+x)^(2/3)*sqrt(1-x)/(sqrt(1+x)*(1-x)^(2/3)-
        // (1+x)^(1/3)*(1-x)^(5/6)) reach degree 27/33 in t with a
        // degree-14 common factor ((1+t^6) powers) and were
        // refused although the reduced form is 13/19.
        // polyGCDT validates the division against both originals
        // (remainder <= 1e-12 of scale) before returning a
        // non-trivial gcd, so a spurious near-factor is not
        // cancelled; the quotients are re-checked here.
        if (std::max(r.N.size(), r.D.size()) > 12 && std::max(r.N.size(), r.D.size()) <= 48 && ++gcdAttempts <= 64 &&
            r.N.size() > 1 && r.D.size() > 1) {
            // Scale each side to unit norm first: the Euclidean
            // remainder tolerance inside polyGCDT is relative to
            // the input scale, and unscaled coefficients (Delta
            // and dx/dt factors) otherwise swamp it at degree
            // ~26 (the (9-x^2)^(1/6) variant).
            Poly Ns = r.N, Ds = r.D;
            const TT nN = polyNormT<TT>(Ns), nD = polyNormT<TT>(Ds);
            if (nN > TT(0)) for (TT& v : Ns) v /= nN;
            if (nD > TT(0)) for (TT& v : Ds) v /= nD;
            const Poly g = polyGCDT<TT>(Ns, Ds);
            if (g.size() > 1) {
                auto qn = polyDivModT<TT>(r.N, g);
                auto qd = polyDivModT<TT>(r.D, g);
                const TT sc = std::max(polyNormT<TT>(r.N),
                                       polyNormT<TT>(r.D));
                if (polyNormT<TT>(qn.second) <= TT(1e-9) * sc &&
                    polyNormT<TT>(qd.second) <= TT(1e-9) * sc) {
                    r.N = qn.first;
                    r.D = qd.first;
                    trim(r.N); trim(r.D);
                }
            }
        }
        if (r.N.size() > 61 || r.D.size() > 61) return false;
        for (TT v : r.N) if (!std::isfinite(static_cast<double>(v))) return false;
        for (TT v : r.D) if (!std::isfinite(static_cast<double>(v))) return false;
        return true;
    };
    auto mulP = [&](const Poly& p, const Poly& q) {
        if (p.empty() || q.empty() || p.size() + q.size() > 62) return Poly{};
        Poly r(p.size() + q.size() - 1, TT(0));
        for (std::size_t x = 0; x < p.size(); ++x)
            for (std::size_t y = 0; y < q.size(); ++y) r[x + y] += p[x] * q[y];
        return r;
    };
    auto addP = [&](const Poly& p, const Poly& q, TT sgn) {
        Poly r(std::max(p.size(), q.size()), TT(0));
        for (std::size_t x = 0; x < p.size(); ++x) r[x] += p[x];
        for (std::size_t x = 0; x < q.size(); ++x) r[x] += sgn * q[x];
        return r;
    };
    auto mulRat = [&](const Rat& A, const Rat& B, Rat& out) -> bool {
        out.N = mulP(A.N, B.N); out.D = mulP(A.D, B.D);
        return norm(out);
    };
    auto addRat = [&](const Rat& A, const Rat& B, TT sgn, Rat& out) -> bool {
        out.N = addP(mulP(A.N, B.D), mulP(B.N, A.D), sgn);
        out.D = mulP(A.D, B.D);
        return norm(out);
    };
    // Expr = sum over beta classes m (beta = m/Q) of Rat(t) * L2^beta.
    using Expr = std::map<int, Rat>;
    auto addExpr = [&](const Expr& A, const Expr& B, TT sgn, Expr& out) -> bool {
        out = A;
        for (auto& kv : B) {
            auto it = out.find(kv.first);
            if (it == out.end()) {
                Rat r = kv.second;
                if (sgn < TT(0)) for (TT& v : r.N) v = -v;
                out[kv.first] = r;
            } else if (!addRat(it->second, kv.second, sgn, it->second)) return false;
        }
        for (auto it = out.begin(); it != out.end();) {
            if (it->second.N.size() == 1 && it->second.N[0] == TT(0)) it = out.erase(it);
            else ++it;
        }
        return true;
    };
    auto mulExpr = [&](const Expr& A, const Expr& B, Expr& out) -> bool {
        out.clear();
        for (auto& x : A) for (auto& y : B) {
            Rat r;
            if (!mulRat(x.second, y.second, r)) return false;
            const int m = (x.first + y.first) % static_cast<int>(Q);
            if (x.first + y.first >= Q) {
                // L2^((x+y)/Q) = L2 * L2^(m/Q), L2 = Delta/(a2*t^Q-a1)
                Poly denP(static_cast<std::size_t>(Q) + 1, TT(0));
                denP[0] = -a1; denP[static_cast<std::size_t>(Q)] = a2;
                for (TT& v : r.N) v *= Delta;
                r.D = mulP(r.D, denP);
                if (r.D.empty() || !norm(r)) return false;
            }
            Expr one{{m, r}};
            Expr sum;
            if (!addExpr(out, one, TT(1), sum)) return false;
            out = sum;
        }
        return true;
    };
    std::function<bool(Id, int, Expr&)> conv = [&](Id f, int depth, Expr& out) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v1 = evalAtL(f, 0.37L), v2 = evalAtL(f, 1.91L);
            if (!std::isfinite(static_cast<double>(v1)) || v1 != v2) return false;
            out = Expr{{0, Rat{{static_cast<TT>(v1)}, {TT(1)}}}};
            return true;
        }
        if (fn.op == Op::Var) {  // x = (b1 - b2 t^Q)/(a2 t^Q - a1)
            Rat r;
            r.N.assign(static_cast<std::size_t>(Q) + 1, TT(0));
            r.D.assign(static_cast<std::size_t>(Q) + 1, TT(0));
            r.N[0] = b1; r.N[static_cast<std::size_t>(Q)] = -b2;
            r.D[0] = -a1; r.D[static_cast<std::size_t>(Q)] = a2;
            if (!norm(r)) return false;
            out = Expr{{0, r}};
            return true;
        }
        auto ait = atoms.find(f);
        if (ait != atoms.end()) {
            const Atom& at = ait->second;
            const long long qe1 = Q * at.n1 / at.d1;      // Q*e1, integer
            long long k = ((qe1 % Q) + Q) % Q;            // t^k part
            const long long i1 = (qe1 - k) / Q;           // integer part of e1 - k/Q
            // leftover L2 exponent: e2 + k/Q = i2 + m/Q
            const long long num2 = Q * at.n2 / at.d2 + k; // Q*(e2 + k/Q)
            long long m = ((num2 % Q) + Q) % Q;
            const long long i2 = (num2 - m) / Q;
            // value = cf * Delta^i1 * t^(Q*i1+k) * den^(-i1) * L2^(i2+m/Q)
            // and L2^i2 = Delta^i2 * den^(-i2), den = a2*t^Q - a1
            Rat r;
            const long long eT = Q * i1 + k;
            const long long eDen = -(i1 + i2);
            Poly denP(static_cast<std::size_t>(Q) + 1, TT(0));
            denP[0] = -a1; denP[static_cast<std::size_t>(Q)] = a2;
            Poly num{TT(1)}, den{TT(1)};
            if (eT > 0) { num.assign(static_cast<std::size_t>(eT) + 1, TT(0)); num[static_cast<std::size_t>(eT)] = TT(1); }
            if (eT < 0) { den.assign(static_cast<std::size_t>(-eT) + 1, TT(0)); den[static_cast<std::size_t>(-eT)] = TT(1); }
            for (long long j = 0; j < eDen; ++j) num = mulP(num, denP);
            for (long long j = 0; j < -eDen; ++j) den = mulP(den, denP);
            if (num.empty() || den.empty()) return false;
            TT gain = at.cf;
            for (long long j = 0; j < i1 + i2; ++j) gain *= Delta;
            for (long long j = 0; j < -(i1 + i2); ++j) gain /= Delta;
            for (TT& v : num) v *= gain;
            r.N = num; r.D = den;
            if (!norm(r)) return false;
            out = Expr{{static_cast<int>(m), r}};
            return true;
        }
        Expr A, B;
        switch (fn.op) {
            case Op::Neg:
                if (!conv(fn.a, depth + 1, out)) return false;
                for (auto& kv : out) for (TT& v : kv.second.N) v = -v;
                return true;
            case Op::Add: case Op::Sub:
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                return addExpr(A, B, fn.op == Op::Add ? TT(1) : TT(-1), out);
            case Op::Mul:
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                return mulExpr(A, B, out);
            case Op::Div: {
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                if (B.size() != 1) return false;
                auto& bkv = *B.begin();
                if (bkv.second.N.size() == 1 && bkv.second.N[0] == TT(0)) return false;
                Expr inv{{static_cast<int>((Q - bkv.first) % Q),
                          Rat{bkv.second.D, bkv.second.N}}};
                if (bkv.first != 0) {
                    Poly denP(static_cast<std::size_t>(Q) + 1, TT(0));
                    denP[0] = -a1; denP[static_cast<std::size_t>(Q)] = a2;
                    Rat& ir = inv.begin()->second;
                    ir.N = mulP(ir.N, denP);
                    for (TT& v : ir.D) v *= Delta;
                    if (ir.N.empty()) return false;
                }
                if (!norm(inv.begin()->second)) return false;
                return mulExpr(A, inv, out);
            }
            case Op::PowI: case Op::Pow: {
                int p, qq;
                if (fn.op == Op::PowI) { p = fn.n; qq = 1; }
                else {
                    if (!ratExp(static_cast<long double>(t[fn.b].v), p, qq)) return false;
                    if (qq != 1) return false;  // atoms handled above
                }
                if (p < -12 || p > 12) return false;
                if (!conv(fn.a, depth + 1, A)) return false;
                if (p == 0) { out = Expr{{0, Rat{{TT(1)}, {TT(1)}}}}; return true; }
                if (p < 0) {
                    if (A.size() != 1) return false;
                    auto& akv = *A.begin();
                    Expr inv{{static_cast<int>((Q - akv.first) % Q),
                              Rat{akv.second.D, akv.second.N}}};
                    if (akv.first != 0) {
                        Poly denP(static_cast<std::size_t>(Q) + 1, TT(0));
                        denP[0] = -a1; denP[static_cast<std::size_t>(Q)] = a2;
                        Rat& ir = inv.begin()->second;
                        ir.N = mulP(ir.N, denP);
                        for (TT& v : ir.D) v *= Delta;
                        if (ir.N.empty()) return false;
                    }
                    if (!norm(inv.begin()->second)) return false;
                    A = inv; p = -p;
                }
                out = Expr{{0, Rat{{TT(1)}, {TT(1)}}}};
                for (int e = 0; e < p; ++e) {
                    Expr tmp;
                    if (!mulExpr(out, A, tmp)) return false;
                    out = tmp;
                }
                return true;
            }
            default: return false;
        }
    };
    Expr E;
    if (!conv(i, 0, E) || E.size() != 1 || E.begin()->first != 0) return NIL;
    Rat R = E.begin()->second;
    // multiply by dx/dt = -Delta*Q*t^(Q-1)/(a2*t^Q-a1)^2
    {
        Poly denP(static_cast<std::size_t>(Q) + 1, TT(0));
        denP[0] = -a1; denP[static_cast<std::size_t>(Q)] = a2;
        Poly num(static_cast<std::size_t>(Q), TT(0));
        num[static_cast<std::size_t>(Q) - 1] = -Delta * TT(Q);
        Rat dx{num, mulP(denP, denP)};
        if (dx.D.empty() || !mulRat(R, dx, R)) return NIL;
    }
    if (R.N.size() > 26 || R.D.size() > 26) return NIL;
    Id G;
    if (R.D.size() == 1) {
        Poly Nc = R.N;
        for (TT& v : Nc) v /= R.D[0];
        G = fromCoefT<TT>(Nc, 1);
    } else {
        G = ratIntegrateT<TT>(R.N, R.D);
    }
    if (G == NIL) return NIL;
    const Id ratio = dv(linNodeT<TT>(a1, b1), linNodeT<TT>(a2, b2));
    const Id tNode = Q == 2 ? mk(Op::Sqrt, ratio)
                   : Q == 3 ? mk(Op::Cbrt, ratio)
                            : mk(Op::Pow, ratio, cst(1.0L / (long double)Q));
    std::unordered_map<Id, Id> memo;
    std::function<Id(Id)> subst = [&](Id f) -> Id {
        if (!t[f].hasX) return f;
        if (t[f].op == Op::Var) return tNode;
        if (auto it = memo.find(f); it != memo.end()) return it->second;
        const Node nd = t[f];
        Id res;
        if (nd.op == Op::PowI && t[nd.a].op == Op::Var && nd.n >= Q) {
            res = ipw(ratio, nd.n / static_cast<int>(Q));
            const int rem = nd.n % static_cast<int>(Q);
            if (rem) res = mul(res, ipw(tNode, rem));
        } else if (nd.op == Op::PowI) {
            res = mk(Op::PowI, subst(nd.a), 0, 0, nd.n);
        } else if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
                   nd.op == Op::Div || nd.op == Op::Pow) {
            res = mk(nd.op, subst(nd.a), subst(nd.b));
        } else if (nd.op == Op::Int) {
            return NIL;
        } else {
            res = mk(nd.op, subst(nd.a));
        }
        memo[f] = res;
        return res;
    };
    return subst(G);
}


// Round 376 (integration, overnight 12/12, part 39): rational in
// x and sqrt(Q), Q = a*x^2+b*x+c with a > 0 (all sqrt atoms must
// be positive multiples of the same Q; Q^(h/2), h odd, counts as
// sqrt(Q)^h). Euler substitution t = sqrt(Q) + sqrt(a)*x:
// x = (t^2-c)/(2*sqrt(a)*t+b),
// sqrt(Q) = (sqrt(a)*t^2+b*t+sqrt(a)*c)/(2*sqrt(a)*t+b),
// dx/dt = 2*sqrt(Q)/(2*sqrt(a)*t+b), so the integrand becomes
// rational in t and ratIntegrateT finishes; substX restores
// t = sqrt(Q)+sqrt(a)*x. Closes e.g. 1/(x^2*sqrt(1+x+x^2)),
// 1/(x^6*sqrt(x^2+2)), 1/((x^4-1)*sqrt(x^2+2)),
// (x^2-x+1)/((1+x^2)*sqrt(1+x^2)), 1/(1+sqrt(x^2+2*x+2)),
// x^2/(2*x+1+2*sqrt(1+x+x^2)). Domain/branch: wherever Q > 0
// and the integrand is real; t may cross 0 only where the
// rational form has its log pole, as elsewhere at poles.
// Guards: |exponents| <= 12, intermediate degrees <= 45, final
// denominator degree <= 16 (ratIntegrateT reach).
template <typename TT> inline Id Engine::eulerSqrtQuadAntiderT(Id i) {
    TT qa = TT(0), qb = TT(0), qc = TT(0);
    Id Qnode = NIL;
    int atoms = 0;
    auto regQuad = [&](Id q, TT& kOut) -> bool {
        std::vector<TT> pc;
        if (!polyCoefT<TT>(q, pc)) return false;
        while (pc.size() > 1 && pc.back() == TT(0)) pc.pop_back();
        if (pc.size() != 3 || !(pc[2] > TT(0))) return false;
        if (Qnode == NIL) {
            qc = pc[0]; qb = pc[1]; qa = pc[2]; Qnode = q; kOut = TT(1);
            return true;
        }
        const TT k = pc[2] / qa;
        if (!(k > TT(0))) return false;
        const long double sc = 1.0L + fabsl(static_cast<long double>(pc[0]))
                             + fabsl(static_cast<long double>(pc[1]));
        if (fabsl(static_cast<long double>(pc[0] - k * qc)) > 1e-12L * sc) return false;
        if (fabsl(static_cast<long double>(pc[1] - k * qb)) > 1e-12L * sc) return false;
        kOut = k;
        return true;
    };
    std::function<bool(Id, int)> walk = [&](Id f, int depth) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX || fn.op == Op::Var) return true;
        switch (fn.op) {
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                return walk(fn.a, depth + 1) && walk(fn.b, depth + 1);
            case Op::Neg: return walk(fn.a, depth + 1);
            case Op::PowI:
                return fn.n >= -12 && fn.n <= 12 && walk(fn.a, depth + 1);
            case Op::Sqrt: {
                TT k;
                if (!regQuad(fn.a, k)) return false;
                ++atoms;
                return true;
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                const long double h2 = 2.0L * ev;
                const long double hr = roundl(h2);
                if (fabsl(h2 - hr) > 1e-12L || fabsl(hr) > 24.0L) return false;
                const int h = static_cast<int>(hr);
                if (h % 2 == 0) return walk(fn.a, depth + 1);
                TT k;
                if (!regQuad(fn.a, k)) return false;
                ++atoms;
                return true;
            }
            default: return false;
        }
    };
    if (!walk(i, 0) || atoms == 0 || Qnode == NIL) return NIL;
    const TT s = static_cast<TT>(sqrtl(static_cast<long double>(qa)));
    using Poly = std::vector<TT>;
    struct Rat { Poly N, D; };
    auto trim = [](Poly& p) { while (p.size() > 1 && p.back() == TT(0)) p.pop_back(); };
    std::function<bool(Rat&)> norm = [&](Rat& r) -> bool {
        trim(r.N); trim(r.D);
        if (r.N.empty() || r.D.empty()) return false;
        if (r.D.size() == 1 && r.D[0] == TT(0)) return false;
        std::size_t sN = 0, sD = 0;
        while (sN < r.N.size() && r.N[sN] == TT(0)) ++sN;
        while (sD < r.D.size() && r.D[sD] == TT(0)) ++sD;
        if (sN == r.N.size()) { r.N = {TT(0)}; r.D = {TT(1)}; return true; }
        const std::size_t sh = std::min(sN, sD);
        if (sh > 0) {
            r.N.erase(r.N.begin(), r.N.begin() + static_cast<long>(sh));
            r.D.erase(r.D.begin(), r.D.begin() + static_cast<long>(sh));
        }
        if (r.N.size() > 46 || r.D.size() > 46) return false;
        for (TT v : r.N) if (!std::isfinite(static_cast<double>(v))) return false;
        for (TT v : r.D) if (!std::isfinite(static_cast<double>(v))) return false;
        return true;
    };
    auto mulP = [&](const Poly& p, const Poly& q) {
        if (p.empty() || q.empty() || p.size() + q.size() > 47) return Poly{};
        Poly r(p.size() + q.size() - 1, TT(0));
        for (std::size_t x = 0; x < p.size(); ++x)
            for (std::size_t y = 0; y < q.size(); ++y) r[x + y] += p[x] * q[y];
        return r;
    };
    auto addP = [&](const Poly& p, const Poly& q, TT sgn) {
        Poly r(std::max(p.size(), q.size()), TT(0));
        for (std::size_t x = 0; x < p.size(); ++x) r[x] += p[x];
        for (std::size_t x = 0; x < q.size(); ++x) r[x] += sgn * q[x];
        return r;
    };
    auto mulRat = [&](const Rat& A, const Rat& B, Rat& out) -> bool {
        out.N = mulP(A.N, B.N); out.D = mulP(A.D, B.D);
        return norm(out);
    };
    auto powRat = [&](Rat base, int p, Rat& out) -> bool {
        if (p < -12 || p > 12) return false;
        if (p < 0) {
            if (base.N.size() == 1 && base.N[0] == TT(0)) return false;
            std::swap(base.N, base.D);
            if (!norm(base)) return false;
            p = -p;
        }
        out = Rat{{TT(1)}, {TT(1)}};
        for (int e = 0; e < p; ++e) {
            Rat tmp;
            if (!mulRat(out, base, tmp)) return false;
            out = tmp;
        }
        return true;
    };
    // sqrt(Q) in t, and x in t.
    const Rat sqrtQ{{s * qc, qb, s}, {qb, TT(2) * s}};
    const Rat xRat{{-qc, TT(0), TT(1)}, {qb, TT(2) * s}};
    std::function<bool(Id, int, Rat&)> conv = [&](Id f, int depth, Rat& out) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v1 = evalAtL(f, 0.37L), v2 = evalAtL(f, 1.91L);
            if (!std::isfinite(static_cast<double>(v1)) || v1 != v2) return false;
            out = Rat{{static_cast<TT>(v1)}, {TT(1)}};
            return true;
        }
        if (fn.op == Op::Var) { out = xRat; return norm(out); }
        Rat A, B;
        switch (fn.op) {
            case Op::Neg:
                if (!conv(fn.a, depth + 1, out)) return false;
                for (TT& v : out.N) v = -v;
                return true;
            case Op::Add: case Op::Sub:
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                out.N = addP(mulP(A.N, B.D), mulP(B.N, A.D), fn.op == Op::Add ? TT(1) : TT(-1));
                out.D = mulP(A.D, B.D);
                return norm(out);
            case Op::Mul:
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                return mulRat(A, B, out);
            case Op::Div:
                if (!conv(fn.a, depth + 1, A) || !conv(fn.b, depth + 1, B)) return false;
                if (B.N.size() == 1 && B.N[0] == TT(0)) return false;
                out.N = mulP(A.N, B.D);
                out.D = mulP(A.D, B.N);
                return norm(out);
            case Op::Sqrt: {
                TT k;
                if (!regQuad(fn.a, k)) return false;
                out = sqrtQ;
                const TT g = static_cast<TT>(sqrtl(static_cast<long double>(k)));
                for (TT& v : out.N) v *= g;
                return norm(out);
            }
            case Op::PowI:
                if (!conv(fn.a, depth + 1, A)) return false;
                return powRat(A, fn.n, out);
            case Op::Pow: {
                const long double ev = static_cast<long double>(t[fn.b].v);
                const int h = static_cast<int>(roundl(2.0L * ev));
                if (h % 2 == 0) {
                    if (!conv(fn.a, depth + 1, A)) return false;
                    return powRat(A, h / 2, out);
                }
                TT k;
                if (!regQuad(fn.a, k)) return false;
                Rat base = sqrtQ;
                const TT g = static_cast<TT>(sqrtl(static_cast<long double>(k)));
                for (TT& v : base.N) v *= g;
                if (!norm(base)) return false;
                return powRat(base, h, out);
            }
            default: return false;
        }
    };
    Rat R;
    if (!conv(i, 0, R)) return NIL;
    // multiply by dx/dt = 2*(s*t^2+b*t+s*c)/(2*s*t+b)^2
    {
        Rat dx{{TT(2) * s * qc, TT(2) * qb, TT(2) * s},
               mulP(Poly{qb, TT(2) * s}, Poly{qb, TT(2) * s})};
        if (dx.D.empty() || !mulRat(R, dx, R)) return NIL;
    }
    if (R.D.size() > 17 || R.N.size() > 41) return NIL;
    Id G;
    bool cancelled490 = false;
    if (R.D.size() == 1) {
        Poly Nc = R.N;
        for (TT& v : Nc) v /= R.D[0];
        G = fromCoefT<TT>(Nc, 1);
    } else {
        // Round 490: the Euler form can carry a common
        // polynomial factor in t (e.g. (t+1)^2 (t^2+1) for
        // (2-sqrt(x^2+1)) x^2/(sqrt(x^2+1) ((x^2+1)^(3/2)
        // -x^3+1))). ratIntegrateT refuses that unreduced form
        // although the reduced one (degree 4/3 there) integrates
        // fine. So cancel the GCD first, validated as in the
        // Mobius rule (round 489): unit-norm scaling,
        // polyGCDT's own division check, quotient remainders
        // re-checked here; if the reduced form still refuses,
        // fall back to the original. The quotient coefficients
        // carry GCD round-off, which can split a multiple root
        // of the reduced denominator (x^4 numerator variant:
        // triple root t=0 splits at ~1e-4, coefficients ~1e6,
        // definite error 3.8e-10), so a cancelled form is only
        // accepted after a derivative check below; on failure
        // the unreduced form is tried, then quadrature.
        // Domain/branch: cancelling extends F continuously
        // across the removable points where the common factor
        // vanishes; dF/dx is unchanged wherever the integrand
        // is defined.
        G = NIL;
        cancelled490 = false;
        if (R.N.size() > 1) {
            Poly Ns = R.N, Ds = R.D;
            const TT nN = polyNormT<TT>(Ns), nD = polyNormT<TT>(Ds);
            if (nN > TT(0)) for (TT& v : Ns) v /= nN;
            if (nD > TT(0)) for (TT& v : Ds) v /= nD;
            const Poly g = polyGCDT<TT>(Ns, Ds);
            if (g.size() > 1) {
                auto qn = polyDivModT<TT>(R.N, g);
                auto qd = polyDivModT<TT>(R.D, g);
                const TT sc = std::max(polyNormT<TT>(R.N),
                                       polyNormT<TT>(R.D));
                if (polyNormT<TT>(qn.second) <= TT(1e-9) * sc &&
                    polyNormT<TT>(qd.second) <= TT(1e-9) * sc) {
                    trim(qn.first); trim(qd.first);
                    if (qd.first.size() == 1) {
                        Poly Nc = qn.first;
                        for (TT& v : Nc) v /= qd.first[0];
                        G = fromCoefT<TT>(Nc, 1);
                    } else if (!qd.first.empty()) {
                        G = ratIntegrateT<TT>(qn.first, qd.first);
                        cancelled490 = G != NIL;
                    }
                }
            }
        }
        if (G == NIL) G = ratIntegrateT<TT>(R.N, R.D);
    }
    if (G == NIL) return NIL;
    const Id tNode = add(mk(Op::Sqrt, Qnode), mul(cst(static_cast<long double>(s)), X));
    auto buildRes = [&](Id g) {
        std::unordered_map<Id, Id> memo;
        return substX(g, tNode, memo);
    };
    Id res = buildRes(G);
    if (res == NIL) return NIL;
    if (cancelled490) {
        // Derivative check for the GCD-cancelled form (round
        // 490, see above): reject a form whose coefficients
        // blew up from a split multiple root, trying the
        // unreduced form before giving up to quadrature.
        auto derivOk = [&](Id f) {
            const Id df = diff(f);
            const long double tol = kPrecise ? 1e-13L : 1e-11L;
            int checked = 0;
            for (long double xt : {0.37L, 1.91L, -0.83L, 2.63L}) {
                const long double iv = evalAtL(i, xt);
                const long double dv = evalAtL(df, xt);
                if (!std::isfinite(static_cast<double>(iv)) ||
                    !std::isfinite(static_cast<double>(dv)))
                    continue;
                ++checked;
                if (fabsl(dv - iv) >
                    tol * std::max(1.0L, fabsl(iv)))
                    return false;
            }
            return checked >= 2;
        };
        if (!derivOk(res)) {
            const Id G2 = ratIntegrateT<TT>(R.N, R.D);
            Id res2 = G2 == NIL ? NIL : buildRes(G2);
            if (res2 == NIL || !derivOk(res2)) return NIL;
            res = res2;
        }
    }
    // Pole at x = 0 with Q(0) != 0: sqrt(Q) is analytic there, so
    // the pole has integer order (or log) and F(0) is truly
    // singular; but the partial-fraction form can evaluate to a
    // huge finite value at t = sqrt(c) (root 1 ulp off the pole),
    // and integral() would subtract it, cancelling the result
    // (1/(x^2*sqrt(1+x+x^2)): F(0) ~ 4.8e13). The explicit 0/x
    // term (0 for x != 0, NaN at 0) makes F(0) non-finite, so
    // the default-lower-limit path keeps the raw antiderivative.
    if (qc != TT(0) && !std::isfinite(static_cast<double>(evalAtL(i, 0.0L))))
        res = add(res, mk(Op::Div, cst(0), X));
    return res;
}

// cf*sin(L)^A*cos(L)^B with rational A,B and A+B = 2k an even
// integer (round 377): sin^A*cos^B = tan(L)^A*(1+tan(L)^2)^(-k),
// and u = tan(L)^(1/q) (q = denominator of A) turns the integral
// into the rational (cf*q/a)*u^(p+q-1)*(1+u^(2q))^(-k-1) du,
// p = numerator of A. Factors may be sin/cos/tan(L) (sin(2L) is
// split as 2*sin(L)*cos(L)) under products, quotients and rational
// powers, e.g. sqrt(tan x), sin(x)/sqrt(sin(2x)),
// (sin(x)^2/cos(x)^14)^(1/3), 1/(sin(x)^6*cos(x)^6).
// Domain/branch: real where tan(L) > 0 when q is even (the
// integrand's own domain up to the sign split of fractional
// powers); q = 3 uses the real cbrt. Poles of tan(L) are branch
// jumps of the antiderivative, as elsewhere.
template <typename TT> inline Id Engine::sinCosFracPowAntiderT(Id i) {
    struct Frac { long long n, d; };
    auto normF = [](Frac f) {
        if (f.d < 0) { f.n = -f.n; f.d = -f.d; }
        const long long g = std::gcd(f.n < 0 ? -f.n : f.n, f.d);
        if (g > 1) { f.n /= g; f.d /= g; }
        return f;
    };
    auto addF = [&](Frac x, Frac y) { return normF({x.n * y.d + y.n * x.d, x.d * y.d}); };
    auto mulF = [&](Frac x, Frac y) { return normF({x.n * y.n, x.d * y.d}); };
    struct Atom { Op op; TT a, b; Frac e; };
    std::vector<Atom> atoms;
    TT cf = TT(1);
    std::function<bool(Id, Frac, int)> walk = [&](Id f, Frac mult, int depth) -> bool {
        if (depth > 40 || mult.d > 144 || mult.n > 288 || mult.n < -288) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L) return false;
            if (v < 0.0L && mult.d != 1) return false;
            const long double pw = powl(fabsl(v), (long double)mult.n / (long double)mult.d);
            if (!std::isfinite(static_cast<double>(pw)) || pw == 0.0L) return false;
            cf *= static_cast<TT>((v < 0.0L && (mult.n & 1LL)) ? -pw : pw);
            return std::isfinite(static_cast<double>(cf)) && cf != TT(0);
        }
        switch (fn.op) {
            case Op::Neg:
                if (mult.d != 1) return false;
                if (mult.n & 1LL) cf = -cf;
                return walk(fn.a, mult, depth + 1);
            case Op::Mul:
                return walk(fn.a, mult, depth + 1) && walk(fn.b, mult, depth + 1);
            case Op::Div:
                return walk(fn.a, mult, depth + 1) &&
                       walk(fn.b, normF({-mult.n, mult.d}), depth + 1);
            case Op::PowI:
                if (fn.n < -24 || fn.n > 24) return false;
                return walk(fn.a, mulF(mult, {fn.n, 1}), depth + 1);
            case Op::Sqrt: return walk(fn.a, mulF(mult, {1, 2}), depth + 1);
            case Op::Cbrt: return walk(fn.a, mulF(mult, {1, 3}), depth + 1);
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                for (int qq = 1; qq <= 12; ++qq) {
                    const long double pp = roundl(ev * qq);
                    if (fabsl(ev - pp / qq) <= 1e-12L * std::max(1.0L, fabsl(ev))) {
                        if (fabsl(pp) > 48.0L) return false;
                        return walk(fn.a, mulF(mult, normF({(long long)pp, qq})), depth + 1);
                    }
                }
                return false;
            }
            case Op::Sin: case Op::Cos: case Op::Tan: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                atoms.push_back({fn.op, a, b, mult});
                return true;
            }
            default: return false;
        }
    };
    if (!walk(i, {1, 1}, 0) || atoms.empty()) return NIL;
    std::size_t base = 0;
    for (std::size_t j = 1; j < atoms.size(); ++j)
        if (fabsl(static_cast<long double>(atoms[j].a)) <
            fabsl(static_cast<long double>(atoms[base].a))) base = j;
    const TT a0 = atoms[base].a, b0 = atoms[base].b;
    auto close = [](TT x, TT y) {
        return fabsl(static_cast<long double>(x - y)) <=
               1e-12L * (1.0L + fabsl(static_cast<long double>(y)));
    };
    Frac A{0, 1}, B{0, 1};
    for (const Atom& at : atoms) {
        if (close(at.a, a0) && close(at.b, b0)) {
            if (at.op == Op::Sin) A = addF(A, at.e);
            else if (at.op == Op::Cos) B = addF(B, at.e);
            else { A = addF(A, at.e); B = addF(B, normF({-at.e.n, at.e.d})); }
        } else if (at.op == Op::Sin && close(at.a, TT(2) * a0) && close(at.b, TT(2) * b0)) {
            A = addF(A, at.e);
            B = addF(B, at.e);
            cf *= static_cast<TT>(powl(2.0L, (long double)at.e.n / (long double)at.e.d));
        } else return NIL;
    }
    const Frac S = addF(A, B);
    if (S.d != 1 || (S.n & 1LL) || S.n > 16 || S.n < -16) return NIL;
    const long long k = S.n / 2;
    const long long q = A.d, p = A.n;
    if (q > 12 || p > 48 || p < -48) return NIL;
    const long long eMon = p + q - 1;
    using Poly = std::vector<TT>;
    Poly N{cf * static_cast<TT>(q) / a0}, D{TT(1)};
    auto mulPoly = [](Poly& dst, const Poly& src) {
        Poly r(dst.size() + src.size() - 1, TT(0));
        for (std::size_t x = 0; x < dst.size(); ++x)
            for (std::size_t y = 0; y < src.size(); ++y) r[x + y] += dst[x] * src[y];
        dst = std::move(r);
    };
    Poly onePlus(static_cast<std::size_t>(2 * q) + 1, TT(0));
    onePlus[0] = TT(1);
    onePlus[static_cast<std::size_t>(2 * q)] = TT(1);
    const long long pw = -(k + 1);
    for (long long e = 0; e < (pw > 0 ? pw : -pw); ++e)
        mulPoly(pw > 0 ? N : D, onePlus);
    if (eMon > 0) N.insert(N.begin(), static_cast<std::size_t>(eMon), TT(0));
    else if (eMon < 0) D.insert(D.begin(), static_cast<std::size_t>(-eMon), TT(0));
    if (N.size() > 41 || D.size() > 25) return NIL;
    Id G;
    if (D.size() == 1) {
        Poly Nc = N;
        for (TT& v : Nc) v /= D[0];
        G = fromCoefT<TT>(Nc, 1);
    } else {
        G = ratIntegrateT<TT>(N, D);
    }
    if (G == NIL) return NIL;
    const Id tanNode = mk(Op::Tan, linNodeT<TT>(a0, b0));
    Id uNode = tanNode;
    if (q == 2) uNode = mk(Op::Sqrt, tanNode);
    else if (q == 3) uNode = mk(Op::Cbrt, tanNode);
    else if (q > 1) uNode = mk(Op::Pow, tanNode, cst(1.0L / (long double)q));
    std::unordered_map<Id, Id> memo;
    return substX(G, uNode, memo);
}

// cf*sin(L)^A*cos(L)^B, one exponent a positive odd integer and
// the other a non-integer rational (round 389): with u = cos(L)
// (A = 2k+1) resp. u = sin(L) (B = 2k+1), sin^(2k+1) =
// sin(L)*(1-u^2)^k turns the integral into -+cf/a * int
// (1-u^2)^k * u^R du, expanded termwise (ln|u| when R+2j = -1).
// Factors may be sin/cos/tan(L) under products, quotients and
// rational powers, e.g. tan(x)^5*(1/cos(x))^(3/2) =
// sin^5*cos^(-13/2), sin(x)^3*cos(x)^(1/3), cos(x)^3/sin(x)^(5/2).
// Domain/branch: u^R as written (real where the integrand is,
// up to the sign split of fractional powers of a negative u);
// at poles returns the difference of the antiderivative.
template <typename TT> inline Id Engine::sinCosOddFracPowAntiderT(Id i) {
    struct Frac { long long n, d; };
    auto normF = [](Frac f) {
        if (f.d < 0) { f.n = -f.n; f.d = -f.d; }
        const long long g = std::gcd(f.n < 0 ? -f.n : f.n, f.d);
        if (g > 1) { f.n /= g; f.d /= g; }
        return f;
    };
    auto addF = [&](Frac x, Frac y) { return normF({x.n * y.d + y.n * x.d, x.d * y.d}); };
    auto mulF = [&](Frac x, Frac y) { return normF({x.n * y.n, x.d * y.d}); };
    struct Atom { Op op; TT a, b; Frac e; };
    std::vector<Atom> atoms;
    TT cf = TT(1);
    std::function<bool(Id, Frac, int)> walk = [&](Id f, Frac mult, int depth) -> bool {
        if (depth > 40 || mult.d > 144 || mult.n > 288 || mult.n < -288) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L) return false;
            if (v < 0.0L && mult.d != 1) return false;
            const long double pw = powl(fabsl(v), (long double)mult.n / (long double)mult.d);
            if (!std::isfinite(static_cast<double>(pw)) || pw == 0.0L) return false;
            cf *= static_cast<TT>((v < 0.0L && (mult.n & 1LL)) ? -pw : pw);
            return std::isfinite(static_cast<double>(cf)) && cf != TT(0);
        }
        switch (fn.op) {
            case Op::Neg:
                if (mult.d != 1) return false;
                if (mult.n & 1LL) cf = -cf;
                return walk(fn.a, mult, depth + 1);
            case Op::Mul:
                return walk(fn.a, mult, depth + 1) && walk(fn.b, mult, depth + 1);
            case Op::Div:
                return walk(fn.a, mult, depth + 1) &&
                       walk(fn.b, normF({-mult.n, mult.d}), depth + 1);
            case Op::PowI:
                if (fn.n < -24 || fn.n > 24) return false;
                return walk(fn.a, mulF(mult, {fn.n, 1}), depth + 1);
            case Op::Sqrt: return walk(fn.a, mulF(mult, {1, 2}), depth + 1);
            case Op::Cbrt: return walk(fn.a, mulF(mult, {1, 3}), depth + 1);
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                for (int qq = 1; qq <= 12; ++qq) {
                    const long double pp = roundl(ev * qq);
                    if (fabsl(ev - pp / qq) <= 1e-12L * std::max(1.0L, fabsl(ev))) {
                        if (fabsl(pp) > 48.0L) return false;
                        return walk(fn.a, mulF(mult, normF({(long long)pp, qq})), depth + 1);
                    }
                }
                return false;
            }
            case Op::Sin: case Op::Cos: case Op::Tan: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                atoms.push_back({fn.op, a, b, mult});
                return true;
            }
            default: return false;
        }
    };
    if (!walk(i, {1, 1}, 0) || atoms.empty()) return NIL;
    const TT a0 = atoms[0].a, b0 = atoms[0].b;
    auto close = [](TT x, TT y) {
        return fabsl(static_cast<long double>(x - y)) <=
               1e-12L * (1.0L + fabsl(static_cast<long double>(y)));
    };
    Frac A{0, 1}, B{0, 1};
    for (const Atom& at : atoms) {
        if (!close(at.a, a0) || !close(at.b, b0)) return NIL;
        if (at.op == Op::Sin) A = addF(A, at.e);
        else if (at.op == Op::Cos) B = addF(B, at.e);
        else { A = addF(A, at.e); B = addF(B, normF({-at.e.n, at.e.d})); }
    }
    // odd positive integer exponent on one side, fractional other
    Frac R; long long k; bool uIsCos; TT sign;
    if (A.d == 1 && A.n >= 1 && A.n <= 13 && (A.n & 1LL) && B.d > 1) {
        k = (A.n - 1) / 2; R = B; uIsCos = true; sign = TT(-1);
    } else if (B.d == 1 && B.n >= 1 && B.n <= 13 && (B.n & 1LL) && A.d > 1) {
        k = (B.n - 1) / 2; R = A; uIsCos = false; sign = TT(1);
    } else return NIL;
    if (R.n > 96 || R.n < -96 || R.d > 12) return NIL;
    const Id uNode = mk(uIsCos ? Op::Cos : Op::Sin, linNodeT<TT>(a0, b0));
    Id res = NIL;
    long double binom = 1.0L;
    for (long long j = 0; j <= k; ++j) {
        if (j > 0) binom = binom * (long double)(k - j + 1) / (long double)j;
        const long double cj = ((j & 1LL) ? -binom : binom);
        const Frac e = addF(R, {2 * j, 1});  // exponent of u
        Id term;
        if (e.n == -e.d) {
            term = mul(cst(cj), lnAbs(uNode));
        } else {
            const long double ep1 = (long double)(e.n + e.d) / (long double)e.d;
            term = mul(cst(cj / ep1), mk(Op::Pow, uNode, cst(ep1)));
        }
        res = res == NIL ? term : add(res, term);
    }
    return mul(cst(static_cast<long double>(sign * cf / a0)), res);
}


// Round 407: cf*sinh(L)^A*cosh(L)^B, L=a*x+b (a!=0), one exponent an odd
// positive integer <=13 and the other fractional non-integer. Hyperbolic
// mirror of round 389: u=cosh(L) (A=2k+1) gives (u^2-1)^k*u^B, u=sinh(L)
// (B=2k+1) gives (1+u^2)^k*u^A; expanded term by term (ln|u| if R+2j=-1).
// tanh(L) contributes +A/-B. Domain/branch: u^R as written (real where
// the integrand is, up to the fractional-power sign split for u<0).
template <typename TT> inline Id Engine::sinhCoshOddFracPowAntiderT(Id i) {
    struct Frac { long long n, d; };
    auto normF = [](Frac f) {
        if (f.d < 0) { f.n = -f.n; f.d = -f.d; }
        const long long g = std::gcd(f.n < 0 ? -f.n : f.n, f.d);
        if (g > 1) { f.n /= g; f.d /= g; }
        return f;
    };
    auto addF = [&](Frac x, Frac y) { return normF({x.n * y.d + y.n * x.d, x.d * y.d}); };
    auto mulF = [&](Frac x, Frac y) { return normF({x.n * y.n, x.d * y.d}); };
    struct Atom { Op op; TT a, b; Frac e; };
    std::vector<Atom> atoms;
    TT cf = TT(1);
    std::function<bool(Id, Frac, int)> walk = [&](Id f, Frac mult, int depth) -> bool {
        if (depth > 40 || mult.d > 144 || mult.n > 288 || mult.n < -288) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L) return false;
            if (v < 0.0L && mult.d != 1) return false;
            const long double pw = powl(fabsl(v), (long double)mult.n / (long double)mult.d);
            if (!std::isfinite(static_cast<double>(pw)) || pw == 0.0L) return false;
            cf *= static_cast<TT>((v < 0.0L && (mult.n & 1LL)) ? -pw : pw);
            return std::isfinite(static_cast<double>(cf)) && cf != TT(0);
        }
        switch (fn.op) {
            case Op::Neg:
                if (mult.d != 1) return false;
                if (mult.n & 1LL) cf = -cf;
                return walk(fn.a, mult, depth + 1);
            case Op::Mul:
                return walk(fn.a, mult, depth + 1) && walk(fn.b, mult, depth + 1);
            case Op::Div:
                return walk(fn.a, mult, depth + 1) &&
                       walk(fn.b, normF({-mult.n, mult.d}), depth + 1);
            case Op::PowI:
                if (fn.n < -24 || fn.n > 24) return false;
                return walk(fn.a, mulF(mult, {fn.n, 1}), depth + 1);
            case Op::Sqrt: return walk(fn.a, mulF(mult, {1, 2}), depth + 1);
            case Op::Cbrt: return walk(fn.a, mulF(mult, {1, 3}), depth + 1);
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                for (int qq = 1; qq <= 12; ++qq) {
                    const long double pp = roundl(ev * qq);
                    if (fabsl(ev - pp / qq) <= 1e-12L * std::max(1.0L, fabsl(ev))) {
                        if (fabsl(pp) > 48.0L) return false;
                        return walk(fn.a, mulF(mult, normF({(long long)pp, qq})), depth + 1);
                    }
                }
                return false;
            }
            case Op::Sinh: case Op::Cosh: case Op::Tanh: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                atoms.push_back({fn.op, a, b, mult});
                return true;
            }
            default: return false;
        }
    };
    if (!walk(i, {1, 1}, 0) || atoms.empty()) return NIL;
    const TT a0 = atoms[0].a, b0 = atoms[0].b;
    auto close = [](TT x, TT y) {
        return fabsl(static_cast<long double>(x - y)) <=
               1e-12L * (1.0L + fabsl(static_cast<long double>(y)));
    };
    Frac A{0, 1}, B{0, 1};
    for (const Atom& at : atoms) {
        if (!close(at.a, a0) || !close(at.b, b0)) return NIL;
        if (at.op == Op::Sinh) A = addF(A, at.e);
        else if (at.op == Op::Cosh) B = addF(B, at.e);
        else { A = addF(A, at.e); B = addF(B, normF({-at.e.n, at.e.d})); }
    }
    // odd positive integer exponent on one side, fractional other
    Frac R; long long k; bool uIsCosh; TT sign;
    if (A.d == 1 && A.n >= 1 && A.n <= 13 && (A.n & 1LL) && B.d > 1) {
        k = (A.n - 1) / 2; R = B; uIsCosh = true; sign = TT(1);
    } else if (B.d == 1 && B.n >= 1 && B.n <= 13 && (B.n & 1LL) && A.d > 1) {
        k = (B.n - 1) / 2; R = A; uIsCosh = false; sign = TT(1);
    } else return NIL;
    if (R.n > 96 || R.n < -96 || R.d > 12) return NIL;
    const Id uNode = mk(uIsCosh ? Op::Cosh : Op::Sinh, linNodeT<TT>(a0, b0));
    Id res = NIL;
    long double binom = 1.0L;
    for (long long j = 0; j <= k; ++j) {
        if (j > 0) binom = binom * (long double)(k - j + 1) / (long double)j;
        const long double cj = (uIsCosh && ((k - j) & 1LL)) ? -binom : binom; // (u^2-1)^k vs (1+u^2)^k
        const Frac e = addF(R, {2 * j, 1});  // exponent of u
        Id term;
        if (e.n == -e.d) {
            term = mul(cst(cj), lnAbs(uNode));
        } else {
            const long double ep1 = (long double)(e.n + e.d) / (long double)e.d;
            term = mul(cst(cj / ep1), mk(Op::Pow, uNode, cst(ep1)));
        }
        res = res == NIL ? term : add(res, term);
    }
    return mul(cst(static_cast<long double>(sign * cf / a0)), res);
}
