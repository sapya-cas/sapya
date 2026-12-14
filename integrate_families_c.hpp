// integrate_families_c.hpp -- inline definitions of struct Engine
// members declared in symbolic.hpp (split phase 2, round 527).
// Later integration families (second half). Included after the
// class body by symbolic.hpp; not a standalone header.
// Round 359 (rank 3, general integration, part 22): hyperbolic
// powers. (a) cf * prod sinh/cosh(L_i)^{n_i} (n_i >= 1) by binomial
// exp expansion (sinh/cosh powers become sums of Exp(k*L), the
// product convolves, each term integrates as Exp alone); tanh
// factors convert via tanh = sinh/cosh first. (b) single-factor
// reductions for tanh^n / coth^n / sech^n / csch^n (integer n >= 1,
// L = a*x+b): tanh/coth via f^n = f^{n-2} -/+ f^{n-2}*sech^2 resp.
// csch^2 (u = f), sech/csch via I_n = sech^{n-2}*tanh/((n-1)a) +
// ((n-2)/(n-1)) I_{n-2} resp. the csch analogue with a minus sign
// (formulas verified against mpmath derivatives before coding);
// bases I_1: ln(cosh L)/a, ln|sinh L|/a, atan(sinh L)/a,
// ln|tanh(L/2)|/a. (c) same-L mixed sinh^S*cosh^C, S odd >= 1,
// C < 0 (e.g. tanh^5*cosh^4 = sinh^5/cosh): sinh^S =
// sinh*(cosh^2-1)^{(S-1)/2} expanded, int sinh*cosh^m dx =
// cosh^{m+1}/((m+1)a) (m = -1 -> ln(cosh L)/a); and the mirror
// cosh^C*sinh^S, C odd >= 1, S < 0. Domain/branch: real wherever
// the integrand is real (ln|sinh| and ln|tanh(L/2)| via lnAbs;
// ln(cosh) plain since cosh > 0); at poles returns the
// antiderivative difference, as elsewhere. Not the forbidden
// parts rule (7/8): only exp binomials and fixed reductions in L,
// no polynomial-by-parts expansion in x.
template <typename TT> inline Id Engine::hypPowAntiderT(Id i, int depth) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1);
    struct Fac { Op op; Id L; int e; };
    std::vector<Fac> fac;
    std::function<bool(Id, int)> collect = [&](Id f, int mult) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                if (mult == 1) cf *= v;
                else if (mult == -1) cf /= v;
                else {
                    TT p = TT(1);
                    for (int m = mult > 0 ? mult : -mult; m > 0; --m) p *= v;
                    cf *= mult > 0 ? p : TT(1) / p;
                }
                return true;
            }
            case Op::Neg:
                cf = -cf;
                return collect(fn.a, mult);
            case Op::Mul:
                return collect(fn.a, mult) && collect(fn.b, mult);
            case Op::Div:
                return collect(fn.a, mult) && collect(fn.b, -mult);
            case Op::Sinh: case Op::Cosh: case Op::Tanh:
                fac.push_back({fn.op, fn.a, mult});
                return true;
            case Op::PowI:
                if (fn.n == 0) return false;
                return collect(fn.a, mult * fn.n);
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double er = roundl(t[fn.b].v);
                if (fabsl(t[fn.b].v - er) > 1e-12L) return false;
                const int r = static_cast<int>(er);
                if (r == 0) return false;
                return collect(fn.a, mult * r);
            }
            default:
                return false;
        }
    };
    if (!collect(i, 1)) return NIL;
    if (fac.empty() || cf == 0 || !std::isfinite(static_cast<double>(cf))) return NIL;
    // merge same (op, L) exponents, drop zeros
    {
        std::vector<Fac> mg;
        for (const Fac& f : fac) {
            bool found = false;
            for (Fac& g : mg) if (g.op == f.op && g.L == f.L) { g.e += f.e; found = true; break; }
            if (!found) mg.push_back(f);
        }
        fac.clear();
        for (const Fac& f : mg) {
            if (f.e == 0) continue;
            if (f.e > 12 || f.e < -12) return NIL;
            fac.push_back(f);
        }
    }
    if (fac.empty()) return NIL;
    auto linOf = [&](Id L, TT& a, TT& b) -> bool { return linT<TT>(L, a, b) && a != 0; };
    auto powB = [&](Id base, int k) -> Id {
        if (k == 0) return cst(1);
        if (k == 1) return base;
        if (k > 1) return ipw(base, k);
        return dv(cst(1), ipw(base, -k));
    };
    auto wrapCf = [&](Id r) { return (r == NIL || cf == TT(1)) ? r : mul(C(cf), r); };
    // (b) single-factor reductions
    if (fac.size() == 1) {
        const Fac f0 = fac[0];
        TT a, b;
        if (!linOf(f0.L, a, b)) return NIL;
        const Id L = f0.L;
        const Id sinhL = mk(Op::Sinh, L), coshL = mk(Op::Cosh, L), tanhL = mk(Op::Tanh, L);
        const Id cothL = dv(coshL, sinhL);
        auto sechPw = [&](int k) { return k == 0 ? cst(1) : dv(cst(1), powB(coshL, k)); };
        auto cschPw = [&](int k) { return k == 0 ? cst(1) : dv(cst(1), powB(sinhL, k)); };
        auto cothPw = [&](int k) { return k == 0 ? cst(1) : dv(powB(coshL, k), powB(sinhL, k)); };
        std::function<Id(int)> tanhI = [&](int n) -> Id {
            if (n == 0) return X;
            if (n == 1) return dv(mk(Op::Ln, coshL), C(a));
            return sub(tanhI(n - 2), dv(powB(tanhL, n - 1), C(TT(n - 1) * a)));
        };
        std::function<Id(int)> cothI = [&](int n) -> Id {
            if (n == 0) return X;
            if (n == 1) return dv(lnAbs(sinhL), C(a));
            return sub(cothI(n - 2), dv(cothPw(n - 1), C(TT(n - 1) * a)));
        };
        std::function<Id(int)> sechI = [&](int n) -> Id {
            if (n == 0) return X;
            if (n == 1) return dv(mk(Op::Atan, sinhL), C(a));
            return add(dv(mul(sechPw(n - 2), tanhL), C(TT(n - 1) * a)),
                       mul(C(TT(n - 2) / TT(n - 1)), sechI(n - 2)));
        };
        std::function<Id(int)> cschI = [&](int n) -> Id {
            if (n == 0) return X;
            if (n == 1) return dv(lnAbs(mk(Op::Tanh, linNodeT<TT>(a / 2, b / 2))), C(a));
            return sub(ng(dv(mul(cschPw(n - 2), cothL), C(TT(n - 1) * a))),
                       mul(C(TT(n - 2) / TT(n - 1)), cschI(n - 2)));
        };
        Id r = NIL;
        if (f0.op == Op::Tanh && f0.e > 0) r = tanhI(f0.e);
        else if (f0.op == Op::Tanh && f0.e < 0) r = cothI(-f0.e);
        else if (f0.op == Op::Cosh && f0.e < 0) r = sechI(-f0.e);
        else if (f0.op == Op::Sinh && f0.e < 0) r = cschI(-f0.e);
        if (r != NIL) return wrapCf(r);
        // sinh/cosh positive single powers fall through to (a)
    }
    // convert tanh factors: tanh(L)^e = sinh(L)^e * cosh(L)^{-e}
    {
        std::vector<Fac> cv;
        for (const Fac& f : fac) {
            if (f.op == Op::Tanh) {
                cv.push_back({Op::Sinh, f.L, f.e});
                cv.push_back({Op::Cosh, f.L, -f.e});
            } else cv.push_back(f);
        }
        std::vector<Fac> mg;
        for (const Fac& f : cv) {
            bool found = false;
            for (Fac& g : mg) if (g.op == f.op && g.L == f.L) { g.e += f.e; found = true; break; }
            if (!found) mg.push_back(f);
        }
        fac.clear();
        for (const Fac& f : mg) if (f.e != 0) fac.push_back(f);
    }
    if (fac.empty()) return NIL;
    for (const Fac& f : fac) if (f.op != Op::Sinh && f.op != Op::Cosh) return NIL;
    bool allPos = true;
    int totPow = 0;
    for (const Fac& f : fac) { if (f.e < 0) allPos = false; totPow += f.e > 0 ? f.e : -f.e; }
    // (a) exp expansion, all exponents >= 0
    if (allPos && totPow <= 10 && fac.size() <= 6) {
        struct Term { TT c, A, B; };
        std::vector<Term> terms{{TT(1), TT(0), TT(0)}};
        for (const Fac& f : fac) {
            TT a, b;
            if (!linOf(f.L, a, b)) return NIL;
            const int e = f.e;
            std::vector<Term> sub;
            TT binom = TT(1);
            const TT scale = powiT<TT>(TT(2), -e);
            for (int k = 0; k <= e; ++k) {
                if (k > 0) binom = binom * TT(e - k + 1) / TT(k);
                TT cc = binom * scale;
                if (f.op == Op::Sinh && ((e - k) % 2 != 0)) cc = -cc;
                const TT m = TT(2 * k - e);
                sub.push_back({cc, m * a, m * b});
            }
            std::vector<Term> nt;
            for (const Term& t1 : terms) for (const Term& t2 : sub) {
                nt.push_back({t1.c * t2.c, t1.A + t2.A, t1.B + t2.B});
                if (nt.size() > 256) return NIL;
            }
            terms = std::move(nt);
        }
        Id res = NIL;
        for (const Term& tm : terms) {
            if (tm.c == TT(0)) continue;
            Id at;
            if (tm.A == TT(0)) at = mul(C(tm.c * std::exp(tm.B)), X);
            else {
                const Id e1 = antider(mk(Op::Exp, linNodeT<TT>(tm.A, tm.B)), depth + 1);
                if (e1 == NIL) return NIL;
                at = mul(C(tm.c), e1);
            }
            res = res == NIL ? at : add(res, at);
        }
        if (res != NIL) return wrapCf(res);
    }
    // (c) same-L mixed sinh^S cosh^C / cosh^C sinh^S
    if (fac.size() == 2 && fac[0].L == fac[1].L) {
        const Fac* fs = fac[0].op == Op::Sinh ? &fac[0] : &fac[1];
        const Fac* fc = fac[0].op == Op::Cosh ? &fac[0] : &fac[1];
        if (fs->op == Op::Sinh && fc->op == Op::Cosh) {
            TT a, b;
            if (!linOf(fs->L, a, b)) return NIL;
            const Id L = fs->L;
            const Id sinhL = mk(Op::Sinh, L), coshL = mk(Op::Cosh, L);
            const int S = fs->e, Cc = fc->e;
            Id res = NIL;
            auto addT = [&](TT cf2, Id term) {
                const Id t2 = mul(C(cf2), term);
                res = res == NIL ? t2 : add(res, t2);
            };
            if (S >= 1 && S % 2 == 1 && Cc < 0) {
                const int m = (S - 1) / 2;
                TT binom = TT(1);
                for (int j = 0; j <= m; ++j) {
                    if (j > 0) binom = binom * TT(m - j + 1) / TT(j);
                    const TT cc = binom * (((m - j) % 2 != 0) ? TT(-1) : TT(1));
                    const int mm = 2 * j + Cc;
                    if (mm == -1) addT(cc, dv(mk(Op::Ln, coshL), C(a)));
                    else addT(cc, dv(powB(coshL, mm + 1), C(TT(mm + 1) * a)));
                }
                if (res != NIL) return wrapCf(res);
            }
            if (Cc >= 1 && Cc % 2 == 1 && S < 0) {
                const int m = (Cc - 1) / 2;
                TT binom = TT(1);
                for (int j = 0; j <= m; ++j) {
                    if (j > 0) binom = binom * TT(m - j + 1) / TT(j);
                    const int mm = 2 * j + S;
                    if (mm == -1) addT(binom, dv(lnAbs(sinhL), C(a)));
                    else addT(binom, dv(powB(sinhL, mm + 1), C(TT(mm + 1) * a)));
                }
                if (res != NIL) return wrapCf(res);
            }
        }
    }
    return NIL;
}
inline Id Engine::hypPowAntider(Id i, int depth) { return hypPowAntiderT<double>(i, depth); }
inline Id Engine::hypPowAntiderL(Id i, int depth) { return hypPowAntiderT<long double>(i, depth); }

// Round 360 (rank 3, general integration, part 23): int cf * P(x) *
// exp(Ax+B) * [trig factor(s)] dx, deg P <= 4. The trig part (one or
// more sin/cos powers, total exponent <= 6, <= 3 distinct factors)
// is expanded into a sum of single sin/cos of linear arguments via
// the multiple-angle formulas of expTrig plus product-to-sum; each
// sin/cos term is integrated by the polynomial ansatz
// F = e^(Ax+B) * (U(x) cos(bx+c) + V(x) sin(bx+c)) with deg U,V = deg P,
// whose coefficients follow descendingly from
//   aU + bV + U' = P (cos target) resp. 0 (sin target),
//   -bU + aV + V' = 0 resp. P,
// a 2x2 system per coefficient with determinant a^2+b^2 (checked
// against mpmath derivatives before coding). Constant terms of the
// expansion delegate to antider(P * exp). This is NOT the forbidden
// by-parts rule of rounds 7/8: no expansion of the integrand in x
// beyond the guarded ansatz, and the cancellation guard
// (|U|,|V| <= 1000*(1+max|P|), a^2+b^2 >= 1e-14) bails to quadrature
// whenever the ansatz coefficients blow up. Domain/branch: real
// wherever the integrand is real (sin/cos of linear arguments are
// global); at poles returns the antiderivative difference.
template <typename TT> inline Id Engine::polyExpTrigAntiderT(Id i, int depth) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1);
    std::vector<TT> P{TT(1)};
    TT eA = TT(0), eB = TT(0);
    bool haveE = false;
    struct TrigFac { Op op; Id L; int e; };
    std::vector<TrigFac> tfac;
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
    auto addExp = [&](Id L, TT mult) -> bool {
        if (!std::isfinite(static_cast<double>(mult)) ||
            std::abs(mult) > TT(64))
            return false;
        TT a, b;
        if (!linT<TT>(L, a, b)) return false;
        eA += mult * a;
        eB += mult * b;
        if (!std::isfinite(static_cast<double>(eA)) ||
            !std::isfinite(static_cast<double>(eB)) ||
            std::abs(eA) > TT(1e4) || std::abs(eB) > TT(1e4))
            return false;
        haveE = true;
        return true;
    };
    // Round 409 (integration, night 12/12, part 72): c^L spelling
    // (constant base c > 0, c != 1; c ~ e gives multiplier 1) is
    // exp(ln(c)*L). Returns ln(c) via mult and the exponent L, or
    // false. This plus sqrt(...) below closes cos(x/3)^3/sqrt(e^x)
    // (Timofeev), which the exp(L)-only round 360 missed.
    auto cPowArg = [&](Id f, Id& L, TT& mult) -> bool {
        const Node fn = t[f];
        if (fn.op != Op::Pow || t[fn.a].hasX ||
            t[fn.a].op != Op::Const)
            return false;
        const TT v = static_cast<TT>(t[fn.a].v);
        if (!(v > TT(0)) || v == TT(1)) return false;
        const TT e = TT(2.71828182845904523536L);
        mult = std::abs(v - e) <= TT(1e-12) * (TT(1) + std::abs(v))
                   ? TT(1)
                   : TT(logl(static_cast<long double>(v)));
        L = fn.b;
        return true;
    };
    auto addTrig = [&](Op op, Id L, int e) -> bool {
        if (e < 0) return false;
        if (e == 0) return true;
        TT a, b;
        if (!linT<TT>(L, a, b) || a == TT(0)) return false;
        tfac.push_back({op, L, e});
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
            case Op::Exp:
                return addExp(fn.a, TT(sgn));
            case Op::Sqrt: {
                // sqrt(exp(L)) / sqrt(c^L): multiplier halved.
                const Node bn = t[fn.a];
                if (bn.op == Op::Exp)
                    return addExp(bn.a, TT(sgn) / TT(2));
                Id L; TT mult;
                if (cPowArg(fn.a, L, mult))
                    return addExp(L, TT(sgn) * mult / TT(2));
                return false;
            }
            case Op::Sin: case Op::Cos:
                return sgn > 0 && addTrig(fn.op, fn.a, 1);
            case Op::PowI: {
                const Node bn = t[fn.a];
                if (bn.op == Op::Exp) return addExp(bn.a, TT(sgn * fn.n));
                Id L; TT mult;
                if (cPowArg(fn.a, L, mult))
                    return addExp(L, TT(sgn * fn.n) * mult);
                if (bn.op == Op::Sin || bn.op == Op::Cos) return addTrig(bn.op, bn.a, sgn * fn.n);
                return sgn > 0 && mulPoly(f);
            }
            case Op::Pow: {
                Id L; TT mult;
                if (cPowArg(f, L, mult))
                    return addExp(L, TT(sgn) * mult);
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                const Node bn = t[fn.a];
                if (bn.op == Op::Exp)
                    return addExp(bn.a, TT(sgn) * TT(ev));
                if (cPowArg(fn.a, L, mult))
                    return addExp(L, TT(sgn) * TT(ev) * mult);
                const long double er = roundl(ev);
                if (fabsl(ev - er) > 1e-12L || fabsl(er) > 1000.0L) return false;
                const int r = static_cast<int>(er);
                if (bn.op == Op::Sin || bn.op == Op::Cos) return addTrig(bn.op, bn.a, sgn * r);
                return sgn > 0 && mulPoly(f);
            }
            default:
                return sgn > 0 && mulPoly(f);
        }
    };
    if (!collect(i, 1)) return NIL;
    if (tfac.empty() || cf == TT(0) || !std::isfinite(static_cast<double>(cf))) return NIL;
    while (P.size() > 1 && P.back() == TT(0)) P.pop_back();
    if (P.size() > 5) return NIL;
    {
        std::vector<TrigFac> mg;
        for (const TrigFac& f : tfac) {
            bool found = false;
            for (TrigFac& g : mg) if (g.op == f.op && g.L == f.L) { g.e += f.e; found = true; break; }
            if (!found) mg.push_back(f);
        }
        tfac.clear();
        int tot = 0;
        for (const TrigFac& f : mg) {
            if (f.e == 0) continue;
            if (f.e < 0 || f.e > 6) return NIL;
            tot += f.e;
            tfac.push_back(f);
        }
        if (tfac.empty() || tfac.size() > 3 || tot > 6) return NIL;
    }
    struct Term { TT c; int kind; TT A, B; };  // 0 const, 1 sin, 2 cos
    std::vector<Term> terms{{TT(1), 0, TT(0), TT(0)}};
    for (const TrigFac& f : tfac) {
        TT aa, bb;
        if (!linT<TT>(f.L, aa, bb)) return NIL;
        const int n = f.e;
        std::vector<Term> sub;
        TT binom[7] = {TT(1)};
        for (int k = 1; k <= n; ++k) binom[k] = binom[k - 1] * TT(n - k + 1) / TT(k);
        const TT sc = powiT<TT>(TT(2), 1 - n);
        if (n % 2 == 0) {
            sub.push_back({binom[n / 2] * powiT<TT>(TT(2), -n), 0, TT(0), TT(0)});
            for (int k = 0; k < n / 2; ++k) {
                const int m = n - 2 * k;
                const TT sgn = (f.op == Op::Sin && ((n / 2 - k) % 2 != 0)) ? TT(-1) : TT(1);
                sub.push_back({sgn * sc * binom[k], 2, TT(m) * aa, TT(m) * bb});
            }
        } else {
            const TT base = (((n - 1) / 2) % 2 != 0) ? TT(-1) : TT(1);
            for (int k = 0; k <= (n - 1) / 2; ++k) {
                const int m = n - 2 * k;
                const TT sgn = f.op == Op::Sin ? (k % 2 != 0 ? -base : base) : TT(1);
                sub.push_back({sgn * sc * binom[k], f.op == Op::Sin ? 1 : 2, TT(m) * aa, TT(m) * bb});
            }
        }
        std::vector<Term> nt;
        for (const Term& t1 : terms) {
            for (const Term& t2 : sub) {
                const TT cc = t1.c * t2.c;
                auto push = [&](int kind, TT A, TT B) {
                    nt.push_back({cc, kind, A, B});
                    if (nt.size() > 32) return;
                };
                if (t1.kind == 0) push(t2.kind, t2.A, t2.B);
                else if (t2.kind == 0) push(t1.kind, t1.A, t1.B);
                else if (t1.kind == 1 && t2.kind == 1) {
                    nt.push_back({cc / 2, 2, t1.A - t2.A, t1.B - t2.B});
                    nt.push_back({-cc / 2, 2, t1.A + t2.A, t1.B + t2.B});
                } else if (t1.kind == 2 && t2.kind == 2) {
                    nt.push_back({cc / 2, 2, t1.A - t2.A, t1.B - t2.B});
                    nt.push_back({cc / 2, 2, t1.A + t2.A, t1.B + t2.B});
                } else if (t1.kind == 1) {  // sin(A) cos(B)
                    nt.push_back({cc / 2, 1, t1.A + t2.A, t1.B + t2.B});
                    nt.push_back({cc / 2, 1, t1.A - t2.A, t1.B - t2.B});
                } else {  // cos(A) sin(B)
                    nt.push_back({cc / 2, 1, t1.A + t2.A, t1.B + t2.B});
                    nt.push_back({-cc / 2, 1, t1.A - t2.A, t1.B - t2.B});
                }
                if (nt.size() > 32) return NIL;
            }
        }
        terms = std::move(nt);
    }
    const bool haveExpTerm = haveE && (eA != TT(0) || eB != TT(0));
    const Id ENode = haveExpTerm ? mk(Op::Exp, linNodeT<TT>(eA, eB)) : NIL;
    const Id Pnode = fromCoefT<TT>(P, 0);
    if (Pnode == NIL) return NIL;
    long double maxP = 0;
    for (const TT& v : P) maxP = std::max(maxP, fabsl(static_cast<long double>(v)));
    Id res = NIL;
    for (const Term& tm : terms) {
        if (tm.c == TT(0)) continue;
        Id at;
        if (tm.kind == 0) {
            const Id integrand = ENode == NIL ? Pnode : mul(Pnode, ENode);
            const Id ai = antider(integrand, depth + 1);
            if (ai == NIL) return NIL;
            at = mul(C(tm.c), ai);
        } else {
            const TT a = eA, b = tm.A;
            const TT den = a * a + b * b;
            if (fabsl(static_cast<long double>(den)) < 1e-14L) return NIL;
            const int nn = static_cast<int>(P.size()) - 1;
            std::vector<TT> U(P.size(), TT(0)), V(P.size(), TT(0));
            const bool isSin = tm.kind == 1;
            for (int k = nn; k >= 0; --k) {
                const TT Uk1 = k + 1 <= nn ? U[static_cast<std::size_t>(k + 1)] : TT(0);
                const TT Vk1 = k + 1 <= nn ? V[static_cast<std::size_t>(k + 1)] : TT(0);
                const TT Pk = P[static_cast<std::size_t>(k)];
                const TT r1 = isSin ? -TT(k + 1) * Uk1 : Pk - TT(k + 1) * Uk1;
                const TT r2 = isSin ? Pk - TT(k + 1) * Vk1 : -TT(k + 1) * Vk1;
                U[static_cast<std::size_t>(k)] = (a * r1 - b * r2) / den;
                V[static_cast<std::size_t>(k)] = (b * r1 + a * r2) / den;
            }
            long double maxUV = 0;
            for (const TT& v : U) maxUV = std::max(maxUV, fabsl(static_cast<long double>(v)));
            for (const TT& v : V) maxUV = std::max(maxUV, fabsl(static_cast<long double>(v)));
            if (maxUV > 1000.0L * (1.0L + maxP)) return NIL;
            const Id arg = linNodeT<TT>(tm.A, tm.B);
            Id inner = NIL;
            bool anyU = false, anyV = false;
            for (const TT& v : U) anyU = anyU || v != TT(0);
            for (const TT& v : V) anyV = anyV || v != TT(0);
            if (anyU) inner = mul(fromCoefT<TT>(U, 0), mk(Op::Cos, arg));
            if (anyV) {
                const Id vt = mul(fromCoefT<TT>(V, 0), mk(Op::Sin, arg));
                inner = inner == NIL ? vt : add(inner, vt);
            }
            if (inner == NIL) continue;
            const Id F = ENode == NIL ? inner : mul(ENode, inner);
            at = mul(C(tm.c), F);
        }
        res = res == NIL ? at : add(res, at);
    }
    if (res == NIL) return NIL;
    return cf == TT(1) ? res : mul(C(cf), res);
}
inline Id Engine::polyExpTrigAntider(Id i, int depth) { return polyExpTrigAntiderT<double>(i, depth); }
inline Id Engine::polyExpTrigAntiderL(Id i, int depth) { return polyExpTrigAntiderT<long double>(i, depth); }

// Round 466 (heavy pass, item 2 part 4): Ei recurrences for
// cf*exp(c*x+d)/L^n (n >= 2) and cf/(L^n*ln(L)^m), L = a*x+b
// affine (a != 0), integer n, m in range. The n == 1 exp case
// (Ei directly), 1/ln(L) (li) and 1/(L*ln(L)) (ln|ln L|) already
// close elsewhere and are left to those forms.
// exp family: I_1 = exp(d-c*b/a)/a * Ei(c*L/a) and, from
// d/dx[exp(c*x+d)*L^{-(k-1)}] = c*exp(c*x+d)*L^{-(k-1)}
// - (k-1)*a*exp(c*x+d)*L^{-k},
// I_k = (c*I_{k-1} - exp(c*x+d)*L^{-(k-1)})/((k-1)*a).
// ln family: u = ln(L) gives (1/a)*int exp(-(n-1)*u)*u^{-m} du
// (n = 0 included: exp(u)); J_1 = Ei(-(n-1)*u),
// J_k = (-(n-1)*J_{k-1} - L^{-(n-1)}*u^{-(k-1)})/(k-1);
// n == 1 is elementary: ln(L)^{1-m}/(a*(1-m)), m >= 2.
// Domain/branch: exp family valid for L != 0 on each side (Ei
// real branch, derivative exp(z)/z); ln family needs L > 0 and
// ln(L) != 0 (L != 1) wherever the integrand is real; no branch
// correction, the antiderivative is continuous on each such
// interval. Covers the Timofeev lines 1/(x^3*e^(x/2)) and
// 1/(x^3*ln(x)^4).
template <typename TT> inline Id Engine::expLnEiAntiderT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1), cExp = TT(0), dExp = TT(0), aL = TT(0), bL = TT(0);
    bool hasExp = false, hasLn = false, hasL = false;
    int nPow = 0, mPow = 0;
    Id Lnode = NIL;
    std::function<bool(Id, TT, TT)> setL = [&](Id node, TT a, TT b) -> bool {
        if (a == TT(0)) return false;
        if (!hasL) { hasL = true; Lnode = node; aL = a; bL = b; return true; }
        const long double tol = 1e-12L;
        return fabsl(static_cast<long double>(a - aL)) <= tol * (1.0L + fabsl(static_cast<long double>(aL))) &&
               fabsl(static_cast<long double>(b - bL)) <= tol * (1.0L + fabsl(static_cast<long double>(bL)));
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == TT(0)) return false;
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
            case Op::Exp: {
                TT c1, d1;
                if (!linT<TT>(fn.a, c1, d1)) return false;
                hasExp = true;
                cExp += TT(sgn) * c1;
                dExp += TT(sgn) * d1;
                return true;
            }
            case Op::Ln: {
                if (sgn > 0) return false;
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || !setL(fn.a, a, b)) return false;
                hasLn = true;
                mPow += 1;
                return true;
            }
            case Op::PowI:
            case Op::Pow: {
                int e;
                if (fn.op == Op::PowI) e = fn.n;
                else {
                    if (t[fn.b].op != Op::Const) return false;
                    const long double ev = t[fn.b].v;
                    e = static_cast<int>(ev);
                    if (fabsl(ev - e) > 1e-12L) return false;
                }
                const int p = sgn * e;
                if (p == 0) return true;
                const Node bn = t[fn.a];
                if (bn.op == Op::Const) {
                    const TT v = static_cast<TT>(bn.v);
                    if (v == TT(0)) return false;
                    cf *= std::pow(v, TT(p));
                    return true;
                }
                if (bn.op == Op::Exp) {
                    TT c1, d1;
                    if (!linT<TT>(bn.a, c1, d1)) return false;
                    hasExp = true;
                    cExp += TT(p) * c1;
                    dExp += TT(p) * d1;
                    return true;
                }
                if (bn.op == Op::Ln) {
                    if (p > 0) return false;
                    TT a, b;
                    if (!linT<TT>(bn.a, a, b) || !setL(bn.a, a, b)) return false;
                    hasLn = true;
                    mPow += -p;
                    return true;
                }
                if (p > 0) return false;  // polynomial numerator: other rules
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || !setL(fn.a, a, b)) return false;
                nPow += -p;
                return true;
            }
            default: {
                if (sgn > 0) return false;
                TT a, b;
                if (!linT<TT>(f, a, b) || !setL(f, a, b)) return false;
                nPow += 1;
                return true;
            }
        }
    };
    if (!collect(i, 1)) return NIL;
    if (!hasL || cf == TT(0) || !std::isfinite(static_cast<double>(cf))) return NIL;
    if (hasLn) {
        if (hasExp || mPow < 1 || mPow > 8 || nPow < 0 || nPow > 8) return NIL;
        if (nPow == 0 && mPow == 1) return NIL;  // li(L), existing form
        if (nPow == 1 && mPow == 1) return NIL;  // ln|ln L|, existing form
        const Id U = mk(Op::Ln, Lnode);
        if (nPow == 1)
            return mul(C(cf / (aL * TT(1 - mPow))), ipw(U, 1 - mPow));
        const TT c = TT(1 - nPow);  // -(n-1); n == 0 gives exp(u)
        Id J = mk(Op::Ei, mul(C(c), U));
        for (int k = 2; k <= mPow; ++k)
            J = dv(sub(mul(C(c), J),
                       mul(ipw(Lnode, 1 - nPow), ipw(U, -(k - 1)))),
                   C(TT(k - 1)));
        return mul(C(cf / aL), J);
    }
    if (!hasExp || cExp == TT(0) || nPow < 2 || nPow > 8) return NIL;
    const Id E = mk(Op::Exp, add(mul(C(cExp), X), C(dExp)));
    Id I = mul(C(std::exp(dExp - cExp * bL / aL) / aL),
               mk(Op::Ei, mul(C(cExp / aL), Lnode)));
    for (int k = 2; k <= nPow; ++k)
        I = dv(sub(mul(C(cExp), I), mul(E, ipw(Lnode, -(k - 1)))),
               C(TT(k - 1) * aL));
    return mul(C(cf), I);
}

// Round 467 (heavy pass, item 2 part 5): cf*(p*x+q)*sin(L)^m/cos(L)^n
// and the mirror cf*(p*x+q)*cos(L)^m/sin(L)^n, L = a*x+b affine
// (a != 0, p != 0), m odd in 1..9, n in -9..9 (tan(L)^m / cot(L)^m
// spellings included via the exponent bookkeeping). With m = 2r+1,
// sin(L)^m/cos(L)^n = sum_j binom(r,j)(-1)^j sin(L) cos(L)^(2j-n),
// so everything reduces to T_e = int L sin(L) cos(L)^e dL (mirror:
// U_e = int L cos(L) sin(L)^e dL) plus the unweighted S_e, because
// p*x+q = (p/a)*L + (q-p*b/a). T_e by parts: e >= 0 uses
// v = -cos^(e+1)/(e+1) and the cos-power recurrence; e = -1 is
// int L tan(L) dL = -L ln|cos L| + (1/2)Cl2(pi-2L) - L ln 2 (the
// existing x*tan(x) form); e = -j <= -2 uses v = sec^(j-1)/(j-1)
// and the sec-power recurrence (S_1 = ln|(1+sin L)/cos L|).
// Mirror: e >= 0 v = sin^(e+1)/(e+1); e = -1 is int L cot(L) dL
// = L ln|sin L| + (1/2)Cl2(2L) + L ln 2; e = -j uses
// v = -csc^(j-1)/(j-1) and the csc-power recurrence
// (C_1 = ln|(1-cos L)/sin L|). Formulas checked against mpmath
// at 30 digits before coding. Domain/branch: valid on each
// interval where the integrand is real (cos L != 0 resp.
// sin L != 0 when n > 0); ln|.| and the periodic Clausen node
// need no branch correction. Covers the Timofeev lines
// x*sin(x)^3/cos(x) and x*sin(x)^3/cos(x)^3.
template <typename TT> inline Id Engine::affineOddTrigPowAntiderT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1), p = TT(0), q = TT(0), aL = TT(0), bL = TT(0);
    bool hasAffine = false, hasL = false;
    int sinExp = 0, cosExp = 0;
    Id Lnode = NIL;
    std::function<bool(Id, TT, TT)> setL = [&](Id node, TT a, TT b) -> bool {
        if (a == TT(0)) return false;
        if (!hasL) { hasL = true; Lnode = node; aL = a; bL = b; return true; }
        const long double tol = 1e-12L;
        return fabsl(static_cast<long double>(a - aL)) <= tol * (1.0L + fabsl(static_cast<long double>(aL))) &&
               fabsl(static_cast<long double>(b - bL)) <= tol * (1.0L + fabsl(static_cast<long double>(bL)));
    };
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == TT(0)) return false;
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
            case Op::Sin: case Op::Cos: case Op::Tan: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || !setL(fn.a, a, b)) return false;
                if (fn.op == Op::Sin) sinExp += sgn;
                else if (fn.op == Op::Cos) cosExp += sgn;
                else { sinExp += sgn; cosExp -= sgn; }
                return true;
            }
            case Op::PowI:
            case Op::Pow: {
                int e;
                if (fn.op == Op::PowI) e = fn.n;
                else {
                    if (t[fn.b].op != Op::Const) return false;
                    const long double ev = t[fn.b].v;
                    e = static_cast<int>(ev);
                    if (fabsl(ev - e) > 1e-12L) return false;
                }
                const int pw = sgn * e;
                if (pw == 0) return true;
                const Node bn = t[fn.a];
                if (bn.op == Op::Const) {
                    const TT v = static_cast<TT>(bn.v);
                    if (v == TT(0)) return false;
                    cf *= std::pow(v, TT(pw));
                    return true;
                }
                if (bn.op == Op::Sin || bn.op == Op::Cos || bn.op == Op::Tan) {
                    TT a, b;
                    if (!linT<TT>(bn.a, a, b) || !setL(bn.a, a, b)) return false;
                    if (bn.op == Op::Sin) sinExp += pw;
                    else if (bn.op == Op::Cos) cosExp += pw;
                    else { sinExp += pw; cosExp -= pw; }
                    return true;
                }
                if (pw != 1) return false;
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0) || hasAffine) return false;
                hasAffine = true; p = a; q = b;
                return true;
            }
            default: {
                if (sgn < 0) return false;
                TT a, b;
                if (!linT<TT>(f, a, b) || a == TT(0) || hasAffine) return false;
                hasAffine = true; p = a; q = b;
                return true;
            }
        }
    };
    if (!collect(i, 1)) return NIL;
    if (!hasAffine || !hasL || cf == TT(0) ||
        !std::isfinite(static_cast<double>(cf))) return NIL;
    bool sinFamily;
    int m, n;
    if (sinExp > 0 && sinExp % 2 == 1) { sinFamily = true; m = sinExp; n = -cosExp; }
    else if (cosExp > 0 && cosExp % 2 == 1) { sinFamily = false; m = cosExp; n = -sinExp; }
    else return NIL;
    if (m > 9 || n < -9 || n > 9) return NIL;
    const Id L = Lnode;
    const Id S = mk(Op::Sin, L), Co = mk(Op::Cos, L);
    const Id sec = dv(cst(1), Co), csc = dv(cst(1), S);
    const Id tanN = dv(S, Co), cotN = dv(Co, S);
    const Id ln2 = cstP(std::log(2.0), std::log(2.0L));
    std::function<Id(int)> cosPow = [&](int k) -> Id {  // int cos(L)^k dL
        if (k == 0) return L;
        if (k == 1) return S;
        return add(mul(C(TT(1) / TT(k)), mul(S, ipw(Co, k - 1))),
                   mul(C(TT(k - 1) / TT(k)), cosPow(k - 2)));
    };
    std::function<Id(int)> sinPow = [&](int k) -> Id {  // int sin(L)^k dL
        if (k == 0) return L;
        if (k == 1) return ng(Co);
        return add(mul(C(TT(-1) / TT(k)), mul(Co, ipw(S, k - 1))),
                   mul(C(TT(k - 1) / TT(k)), sinPow(k - 2)));
    };
    std::function<Id(int)> secPow = [&](int k) -> Id {  // int sec(L)^k dL
        if (k == 0) return L;
        if (k == 1) return lnAbs(dv(add(cst(1), S), Co));
        return add(mul(C(TT(1) / TT(k - 1)), mul(ipw(sec, k - 2), tanN)),
                   mul(C(TT(k - 2) / TT(k - 1)), secPow(k - 2)));
    };
    std::function<Id(int)> cscPow = [&](int k) -> Id {  // int csc(L)^k dL
        if (k == 0) return L;
        if (k == 1) return lnAbs(dv(sub(cst(1), Co), S));
        return add(mul(C(TT(-1) / TT(k - 1)), mul(ipw(csc, k - 2), cotN)),
                   mul(C(TT(k - 2) / TT(k - 1)), cscPow(k - 2)));
    };
    auto weighted = [&](int e) -> Id {  // T_e or U_e
        if (sinFamily) {
            if (e >= 0)
                return add(mul(C(TT(-1) / TT(e + 1)), mul(L, ipw(Co, e + 1))),
                           mul(C(TT(1) / TT(e + 1)), cosPow(e + 1)));
            if (e == -1)
                return sub(add(ng(mul(L, lnAbs(Co))),
                               mul(cst(0.5), mk(Op::Clausen,
                                   sub(cstP(std::numbers::pi, std::numbers::pi_v<long double>),
                                       mul(cst(2), L))))),
                           mul(L, ln2));
            const int j = -e;
            return sub(mul(C(TT(1) / TT(j - 1)), mul(L, ipw(sec, j - 1))),
                       mul(C(TT(1) / TT(j - 1)), secPow(j - 1)));
        }
        if (e >= 0)
            return sub(mul(C(TT(1) / TT(e + 1)), mul(L, ipw(S, e + 1))),
                       mul(C(TT(1) / TT(e + 1)), sinPow(e + 1)));
        if (e == -1)
            return add(add(mul(L, lnAbs(S)),
                           mul(cst(0.5), mk(Op::Clausen, mul(cst(2), L)))),
                       mul(L, ln2));
        const int j = -e;
        return add(mul(C(TT(-1) / TT(j - 1)), mul(L, ipw(csc, j - 1))),
                   mul(C(TT(1) / TT(j - 1)), cscPow(j - 1)));
    };
    auto plain = [&](int e) -> Id {  // S_e: int sin cos^e / int cos sin^e
        if (e == -1) return sinFamily ? ng(lnAbs(Co)) : lnAbs(S);
        return mul(C((sinFamily ? TT(-1) : TT(1)) / TT(e + 1)),
                   ipw(sinFamily ? Co : S, e + 1));
    };
    const int r = (m - 1) / 2;
    const TT alpha = p / aL, beta = q - p * bL / aL;
    Id sum = NIL;
    TT binom = TT(1);
    for (int j = 0; j <= r; ++j) {
        if (j > 0) binom = binom * TT(r - j + 1) / TT(j);
        const TT cj = (j % 2 ? -binom : binom);
        const int e = 2 * j - n;
        Id term = mul(C(cj * alpha), weighted(e));
        if (beta != TT(0)) term = add(term, mul(C(cj * beta), plain(e)));
        sum = plus(sum, term);
    }
    return mul(C(cf / aL), sum);
}

// Round 468 (heavy pass, item 2 part 6): cf/((L^n+a)^k*(L^n+b)^(1/n)),
// L = p*x+q affine (p != 0), n in 3..6, k in 1..3, b != 0. Both
// polynomial factors must be a shifted pure power plus a constant
// (expanded spellings included: x^3+3*x^2+3*x = (x+1)^3-1), recognised
// from their coefficients. With w = (L^n+b)^(1/n)/L one has
// w^n = 1 + b/L^n, dL/L = -w^(n-1)/(w^n-1) dw and
// L^n+a = (a*w^n+b-a)/(w^n-1), so the integral is the rational
// -(cf/p) * int w^(n-2)*(w^n-1)^(k-1)/(a*w^n+b-a)^k dw, finished by
// ratIntegrateT and substX with w restored. n >= 3 keeps the
// quadratic Euler/asinh forms (round 376) unshadowed; k >= 1 keeps
// the plain 1/(L^n+b)^(1/n) forms already closing elsewhere.
// Domain/branch: L != 0 and L^n+a != 0; for even n the real root
// needs L^n+b > 0, for n = 3 the cbrt node keeps the real branch
// for L^n+b < 0 too (odd n > 3 uses the Pow node, so L^n+b > 0).
// The identity (L^n+b)^(1/n) = L*w holds by construction of w, and
// the antiderivative is continuous on each interval where the
// integrand is real. Covers the Timofeev lines
// 1/((x^3-1)*(x^3+2)^(1/3)) and its (x+1)-shifted spelling
// 1/((x^3+3*x^2+3*x)*(x^3+3*x^2+3*x+3)^(1/3)).
template <typename TT> inline Id Engine::shiftedPowRootAntiderT(Id i) {
    struct Atom { Id node; long long en, ed; };
    std::vector<Atom> atoms;
    TT cf = TT(1);
    auto normE = [](long long& en, long long& ed) {
        if (ed < 0) { en = -en; ed = -ed; }
        const long long g = std::gcd(en < 0 ? -en : en, ed);
        if (g > 1) { en /= g; ed /= g; }
    };
    std::function<bool(Id, long long, long long, int)> collect =
        [&](Id f, long long en, long long ed, int depth) -> bool {
        if (depth > 40 || ed > 36 || en > 36 || en < -36) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L) return false;
            if (v < 0.0L && ed != 1) return false;
            const long double pw = powl(fabsl(v),
                static_cast<long double>(en) / static_cast<long double>(ed));
            if (!std::isfinite(static_cast<double>(pw)) || pw == 0.0L) return false;
            cf *= static_cast<TT>((v < 0.0L && (en & 1LL)) ? -pw : pw);
            return std::isfinite(static_cast<double>(cf)) && cf != TT(0);
        }
        switch (fn.op) {
            case Op::Neg:
                if (ed != 1) return false;
                if (en & 1LL) cf = -cf;
                return collect(fn.a, en, ed, depth + 1);
            case Op::Mul:
                return collect(fn.a, en, ed, depth + 1) &&
                       collect(fn.b, en, ed, depth + 1);
            case Op::Div:
                return collect(fn.a, en, ed, depth + 1) &&
                       collect(fn.b, -en, ed, depth + 1);
            case Op::PowI: {
                long long e2 = en * fn.n, d2 = ed;
                normE(e2, d2);
                return collect(fn.a, e2, d2, depth + 1);
            }
            case Op::Sqrt: {
                long long e2 = en, d2 = ed * 2;
                normE(e2, d2);
                return collect(fn.a, e2, d2, depth + 1);
            }
            case Op::Cbrt: {
                long long e2 = en, d2 = ed * 3;
                normE(e2, d2);
                return collect(fn.a, e2, d2, depth + 1);
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                for (int qq = 1; qq <= 12; ++qq) {
                    const long double pp = roundl(ev * qq);
                    if (fabsl(ev - pp / qq) <=
                        1e-12L * std::max(1.0L, fabsl(ev))) {
                        long long e2 = en * static_cast<long long>(pp);
                        long long d2 = ed * qq;
                        normE(e2, d2);
                        return collect(fn.a, e2, d2, depth + 1);
                    }
                }
                return false;
            }
            default:
                atoms.push_back({f, en, ed});
                return atoms.size() <= 2;
        }
    };
    if (!collect(i, 1, 1, 0) || atoms.size() != 2) return NIL;
    const Atom* aAtom = nullptr;
    const Atom* bAtom = nullptr;
    int k = 0, n = 0;
    for (const Atom& at : atoms) {
        if (at.en == -1 && at.ed >= 3 && at.ed <= 6 && !bAtom) {
            bAtom = &at; n = static_cast<int>(at.ed);
        } else if (at.ed == 1 && at.en >= -3 && at.en <= -1 && !aAtom) {
            aAtom = &at; k = static_cast<int>(-at.en);
        } else return NIL;
    }
    if (!aAtom || !bAtom) return NIL;
    // Parse poly = (p*x+q)^n + off from its coefficients.
    auto parseShifted = [&](Id node, TT& p, TT& q, TT& off) -> bool {
        std::vector<TT> c;
        if (!polyCoefT<TT>(node, c)) return false;
        while (c.size() > 1 && c.back() == TT(0)) c.pop_back();
        if (static_cast<int>(c.size()) != n + 1) return false;
        const TT cn = c[static_cast<std::size_t>(n)];
        if (cn == TT(0) || (n % 2 == 0 && cn < TT(0))) return false;
        const long double pc = powl(fabsl(static_cast<long double>(cn)),
                                    1.0L / n);
        p = static_cast<TT>(cn < TT(0) ? -pc : pc);
        if (p == TT(0)) return false;
        TT pn1 = TT(1);
        for (int j = 0; j < n - 1; ++j) pn1 *= p;
        q = c[static_cast<std::size_t>(n - 1)] / (TT(n) * pn1);
        TT binom = TT(1);
        for (int j = n; j >= 1; --j) {
            if (j < n) binom = binom * TT(j + 1) / TT(n - j);
            TT pj = TT(1), qnj = TT(1);
            for (int e = 0; e < j; ++e) pj *= p;
            for (int e = 0; e < n - j; ++e) qnj *= q;
            const TT want = binom * pj * qnj;
            const TT got = c[static_cast<std::size_t>(j)];
            const long double sc = 1.0L + fabsl(static_cast<long double>(got)) +
                                   fabsl(static_cast<long double>(want));
            if (fabsl(static_cast<long double>(got - want)) > 1e-10L * sc)
                return false;
        }
        TT qn = TT(1);
        for (int e = 0; e < n; ++e) qn *= q;
        off = c[0] - qn;
        return std::isfinite(static_cast<double>(off));
    };
    TT pA, qA, aOff, p, q, bOff;
    if (!parseShifted(bAtom->node, p, q, bOff)) return NIL;
    if (!parseShifted(aAtom->node, pA, qA, aOff)) return NIL;
    auto close = [](TT x, TT y) {
        return fabsl(static_cast<long double>(x - y)) <=
               1e-10L * (1.0L + fabsl(static_cast<long double>(y)));
    };
    if (!close(pA, p) || !close(qA, q)) return NIL;
    if (bOff == TT(0)) return NIL;  // w constant: root is L itself
    using Poly = std::vector<TT>;
    auto mulP = [](const Poly& u, const Poly& v) {
        Poly r(u.size() + v.size() - 1, TT(0));
        for (std::size_t x = 0; x < u.size(); ++x)
            for (std::size_t y = 0; y < v.size(); ++y) r[x + y] += u[x] * v[y];
        return r;
    };
    auto powP = [&](Poly base, int e) {
        Poly r{TT(1)};
        for (int j = 0; j < e; ++j) r = mulP(r, base);
        return r;
    };
    Poly wnm1(static_cast<std::size_t>(n) + 1, TT(0));
    wnm1[0] = TT(-1); wnm1[static_cast<std::size_t>(n)] = TT(1);
    Poly denBase(static_cast<std::size_t>(n) + 1, TT(0));
    denBase[0] = bOff - aOff; denBase[static_cast<std::size_t>(n)] = aOff;
    Poly N = powP(wnm1, k - 1);
    N.insert(N.begin(), static_cast<std::size_t>(n - 2), TT(0));
    for (TT& v : N) v *= -cf / p;
    Poly D = powP(denBase, k);
    while (D.size() > 1 && D.back() == TT(0)) D.pop_back();
    Id G;
    if (D.size() == 1) {
        if (D[0] == TT(0)) return NIL;
        for (TT& v : N) v /= D[0];
        G = fromCoefT<TT>(N, 1);
    } else {
        if (D.size() > 17) return NIL;
        G = ratIntegrateT<TT>(N, D);
    }
    if (G == NIL) return NIL;
    const Id root = n == 3 ? mk(Op::Cbrt, bAtom->node)
                           : mk(Op::Pow, bAtom->node,
                                cstP(1.0 / n, 1.0L / n));
    const Id w = dv(root, linNodeT<TT>(p, q));
    std::unordered_map<Id, Id> memo;
    Id res = substX(G, w, memo);
    if (res == NIL) return NIL;
    // Pole at x = 0 (q == 0): w blows up there and the rational
    // form can evaluate to a huge finite value at the pole,
    // cancelling a definite integral from 0 (same guard as the
    // Euler rule, round 376). The 0/x term is 0 for x != 0 and
    // NaN at 0, keeping the default-lower-limit path honest.
    if (q == TT(0) && !std::isfinite(static_cast<double>(evalAtL(i, 0.0L))))
        res = add(res, mk(Op::Div, cst(0), X));
    return res;
}

// Round 471 (heavy pass, item 2 part 9): Chebyshev binomial
// differential cf*x^m*(a+b*x^n)^p with rational m, n, p
// (a, b != 0, n != 0,1, p non-integer with denominator
// s in 2..18; spellings distributed over products/quotients/
// powers, so (x*(1-x^2))^(1/3), sqrt(x*(1+x^(1/3))) and
// ((2+x^2)/x^2)^(7/9)/(2+x^2)^(3/2) all collect to the same
// shape, merging repeated binomial factors). Chebyshev's
// theorem: elementary iff p integer (refused here, older rules
// own it), (m+1)/n integer, or (m+1)/n+p integer.
// Case 2, q = (m+1)/n integer, t = (a+b*x^n)^(1/s):
//   integrand dx = cf*(s/n)*b^-q*(t^s-a)^(q-1)*t^(s-1+p*s) dt.
// Case 3, r = (m+1)/n+p integer, t = ((a+b*x^n)/x^n)^(1/s):
//   integrand dx = -cf*(s/n)*a^r*t^(s-1+p*s)*(t^s-b)^(-r-1) dt.
// Both are rational in t, finished by ratIntegrateT + substX.
// |q|, |r| <= 12 and rational degrees capped. The classic
// s = 2 with integer m, n (sqrt of a quadratic) is refused so
// the Euler/asinh forms keep their shapes, as is n = 1
// (fractional-power rational rule, round 368).
// Domain/branch: t is the principal real root (cbrt node for
// s = 3, signed |.|^(1/s) for odd s > 3, Pow for even s, so
// t^s is the radicand by construction); the antiderivative is
// continuous on each interval where the integrand is real and
// x != 0 in case 3. A 0/x guard keeps the default-lower-limit
// definite path honest when the integrand is non-finite at 0
// (same guard as rounds 376/468). Covers the Timofeev lines
// (x*(1-x^2))^(1/3), sqrt(x*(1+x^(1/3))) and
// ((2+x^2)/x^2)^(7/9)/(2+x^2)^(3/2) (the last collapses to
// -(9/2)*t^4 with s = 18, r = -1).
template <typename TT> inline Id Engine::chebyshevBinomAntiderT(Id i) {
    struct Frac { long long n = 0, d = 1; };
    auto normF = [](Frac& f) {
        if (f.d < 0) { f.n = -f.n; f.d = -f.d; }
        const long long g = std::gcd(f.n < 0 ? -f.n : f.n, f.d);
        if (g > 1) { f.n /= g; f.d /= g; }
    };
    auto addF = [&](Frac u, Frac v) {
        Frac r{u.n * v.d + v.n * u.d, u.d * v.d};
        normF(r);
        return r;
    };
    auto fracOf = [&](long double v, Frac& f) -> bool {
        for (int qq = 1; qq <= 36; ++qq) {
            const long double pp = roundl(v * qq);
            if (fabsl(v - pp / qq) <=
                1e-12L * std::max(1.0L, fabsl(v))) {
                f = {static_cast<long long>(pp), qq};
                normF(f);
                return true;
            }
        }
        return false;
    };
    TT cf = TT(1), ba = TT(0), bb = TT(0);
    Frac m{0, 1}, p{0, 1}, bn{0, 1};
    bool haveBinom = false;
    // Monomial coeff*x^n (n rational) for the binomial base.
    std::function<bool(Id, TT&, Frac&, int)> monoTerm =
        [&](Id f, TT& coeff, Frac& n, int depth) -> bool {
        if (depth > 20) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L)
                return false;
            coeff *= static_cast<TT>(v);
            return true;
        }
        switch (fn.op) {
            case Op::Var: n = addF(n, Frac{1, 1}); return true;
            case Op::Neg: coeff = -coeff; return monoTerm(fn.a, coeff, n, depth + 1);
            case Op::Mul:
                return monoTerm(fn.a, coeff, n, depth + 1) &&
                       monoTerm(fn.b, coeff, n, depth + 1);
            case Op::Div: {
                TT c2 = TT(1);
                Frac n2{0, 1};
                if (!monoTerm(fn.a, coeff, n, depth + 1) ||
                    !monoTerm(fn.b, c2, n2, depth + 1) || c2 == TT(0))
                    return false;
                coeff /= c2;
                n = addF(n, Frac{-n2.n, n2.d});
                return true;
            }
            case Op::PowI: {
                if (t[fn.a].op != Op::Var) return false;
                n = addF(n, Frac{fn.n, 1});
                return true;
            }
            case Op::Pow: {
                if (t[fn.a].op != Op::Var || t[fn.b].hasX) return false;
                Frac e;
                if (!fracOf(static_cast<long double>(t[fn.b].v), e))
                    return false;
                n = addF(n, e);
                return true;
            }
            case Op::Sqrt:
                if (t[fn.a].op != Op::Var) return false;
                n = addF(n, Frac{1, 2});
                return true;
            case Op::Cbrt:
                if (t[fn.a].op != Op::Var) return false;
                n = addF(n, Frac{1, 3});
                return true;
            default: return false;
        }
    };
    auto parseBinom = [&](Id node, TT& a, TT& b, Frac& n) -> bool {
        const Node nd = t[node];
        if (nd.op != Op::Add && nd.op != Op::Sub) return false;
        a = TT(0); b = TT(0); n = Frac{0, 1};
        bool haveA = false, haveB = false;
        const Id sides[2] = {nd.a, nd.b};
        for (int sgn = 0; sgn < 2; ++sgn) {
            const TT sign = (sgn == 1 && nd.op == Op::Sub) ? TT(-1) : TT(1);
            const Id side = sides[sgn];
            if (!t[side].hasX) {
                if (haveA) return false;
                const long double v = evalAtL(side, 0.37L);
                if (!std::isfinite(static_cast<double>(v))) return false;
                a = sign * static_cast<TT>(v);
                haveA = true;
            } else {
                if (haveB) return false;
                TT coeff = sign;
                Frac nn{0, 1};
                if (!monoTerm(side, coeff, nn, 0)) return false;
                b = coeff;
                n = nn;
                haveB = true;
            }
        }
        return haveA && haveB && a != TT(0) && b != TT(0) && n.n != 0;
    };
    std::function<bool(Id, Frac, int)> collect =
        [&](Id f, Frac e, int depth) -> bool {
        if (depth > 40 || e.d > 72 || e.n > 72 || e.n < -72)
            return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L)
                return false;
            if (v < 0.0L && e.d != 1) return false;
            const long double pw = powl(fabsl(v),
                static_cast<long double>(e.n) /
                    static_cast<long double>(e.d));
            if (!std::isfinite(static_cast<double>(pw)) || pw == 0.0L)
                return false;
            cf *= static_cast<TT>((v < 0.0L && (e.n & 1LL)) ? -pw : pw);
            return std::isfinite(static_cast<double>(cf)) && cf != TT(0);
        }
        switch (fn.op) {
            case Op::Neg:
                if (e.d != 1) return false;
                if (e.n & 1LL) cf = -cf;
                return collect(fn.a, e, depth + 1);
            case Op::Mul:
                return collect(fn.a, e, depth + 1) &&
                       collect(fn.b, e, depth + 1);
            case Op::Div:
                return collect(fn.a, e, depth + 1) &&
                       collect(fn.b, Frac{-e.n, e.d}, depth + 1);
            case Op::PowI: {
                Frac e2{e.n * fn.n, e.d};
                normF(e2);
                return collect(fn.a, e2, depth + 1);
            }
            case Op::Sqrt: {
                Frac e2{e.n, e.d * 2};
                normF(e2);
                return collect(fn.a, e2, depth + 1);
            }
            case Op::Cbrt: {
                Frac e2{e.n, e.d * 3};
                normF(e2);
                return collect(fn.a, e2, depth + 1);
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                Frac pe;
                if (!fracOf(static_cast<long double>(t[fn.b].v), pe))
                    return false;
                Frac e2{e.n * pe.n, e.d * pe.d};
                normF(e2);
                return collect(fn.a, e2, depth + 1);
            }
            case Op::Var:
                m = addF(m, e);
                return true;
            case Op::Add:
            case Op::Sub: {
                TT a, b;
                Frac n;
                if (!parseBinom(f, a, b, n)) return false;
                if (!haveBinom) {
                    haveBinom = true;
                    ba = a; bb = b; bn = n;
                } else {
                    auto close = [](TT u, TT v) {
                        return fabsl(static_cast<long double>(u - v)) <=
                               1e-10L * (1.0L +
                                   fabsl(static_cast<long double>(v)));
                    };
                    if (n.n != bn.n || n.d != bn.d ||
                        !close(a, ba) || !close(b, bb))
                        return false;
                }
                p = addF(p, e);
                return true;
            }
            default: return false;
        }
    };
    if (!collect(i, Frac{1, 1}, 0) || !haveBinom) return NIL;
    if (p.d < 2 || p.d > 18) return NIL;  // p integer: older rules
    if (bn.n == bn.d) return NIL;         // n = 1: round 368
    if (p.d == 2 && m.d == 1 && bn.d == 1) return NIL;  // sqrt-quad
    const long long s = p.d;
    // q = (m+1)/n
    Frac q{(m.n + m.d) * bn.d, m.d * bn.n};
    normF(q);
    const bool case2 = q.d == 1 && q.n >= -12 && q.n <= 12;
    Frac r = addF(q, p);
    const bool case3 = !case2 && r.d == 1 && r.n >= -12 && r.n <= 12;
    if (!case2 && !case3) return NIL;
    const TT nVal = static_cast<TT>(bn.n) / static_cast<TT>(bn.d);
    auto powInt = [](TT base, long long e) {
        TT v = TT(1);
        const long long ae = e < 0 ? -e : e;
        for (long long j = 0; j < ae; ++j) v *= base;
        return e < 0 ? TT(1) / v : v;
    };
    using Poly = std::vector<TT>;
    auto mulP = [](const Poly& u, const Poly& v) {
        Poly rr(u.size() + v.size() - 1, TT(0));
        for (std::size_t x = 0; x < u.size(); ++x)
            for (std::size_t y = 0; y < v.size(); ++y)
                rr[x + y] += u[x] * v[y];
        return rr;
    };
    auto powP = [&](Poly base, long long e) {
        Poly rr{TT(1)};
        for (long long j = 0; j < e; ++j) rr = mulP(rr, base);
        return rr;
    };
    const long long et = s - 1 + p.n * (s / p.d);  // t exponent
    Poly N{TT(1)}, D{TT(1)};
    TT scale;
    Poly base(static_cast<std::size_t>(s) + 1, TT(0));
    base[static_cast<std::size_t>(s)] = TT(1);
    if (case2) {
        scale = cf * static_cast<TT>(s) / nVal * powInt(bb, -q.n);
        base[0] = -ba;
        const long long e = q.n - 1;
        if (e >= 0) N = mulP(N, powP(base, e));
        else D = mulP(D, powP(base, -e));
    } else {
        scale = -cf * static_cast<TT>(s) / nVal * powInt(ba, r.n);
        base[0] = -bb;
        const long long e = -r.n - 1;
        if (e >= 0) N = mulP(N, powP(base, e));
        else D = mulP(D, powP(base, -e));
    }
    if (et >= 0) N.insert(N.begin(), static_cast<std::size_t>(et), TT(0));
    else D.insert(D.begin(), static_cast<std::size_t>(-et), TT(0));
    for (TT& v : N) v *= scale;
    while (D.size() > 1 && D.back() == TT(0)) D.pop_back();
    while (N.size() > 1 && N.back() == TT(0)) N.pop_back();
    if (N.size() > 45 || D.size() > 45) return NIL;
    Id G;
    if (D.size() == 1) {
        if (D[0] == TT(0)) return NIL;
        for (TT& v : N) v /= D[0];
        G = fromCoefT<TT>(N, 1);
    } else {
        G = ratIntegrateT<TT>(N, D);
    }
    if (G == NIL) return NIL;
    // t node: radicand (a+b*x^n) in case 2,
    // ((a+b*x^n)/x^n) in case 3, rebuilt from a, b, n.
    const Id xn = bn.d == 1 && bn.n > 0
        ? ipw(X, static_cast<int>(bn.n))
        : mk(Op::Pow, X, cst(static_cast<long double>(bn.n) /
                                 static_cast<long double>(bn.d)));
    const Id binomNode = add(cst(static_cast<long double>(ba)),
                             mul(cst(static_cast<long double>(bb)), xn));
    const Id rad = case2 ? binomNode : dv(binomNode, xn);
    Id tNode;
    if (s == 3) tNode = mk(Op::Cbrt, rad);
    else if (s % 2 == 1)
        tNode = mul(dv(rad, mk(Op::Abs, rad)),
                    mk(Op::Pow, mk(Op::Abs, rad),
                       cst(1.0L / static_cast<long double>(s))));
    else
        tNode = mk(Op::Pow, rad,
                   cst(1.0L / static_cast<long double>(s)));
    std::unordered_map<Id, Id> memo;
    Id res = substX(G, tNode, memo);
    if (res == NIL) return NIL;
    if (!std::isfinite(static_cast<double>(evalAtL(i, 0.0L))))
        res = add(res, mk(Op::Div, cst(0), X));
    return res;
}

// Round 469 (heavy pass, item 2 part 7): cf*atan(L)^m*N(x)/D(x),
// L = a*x+b (a != 0), m = 2..6, D = cD*(1+L^2)^k (k = 1..6,
// recognized from the coefficients, expanded spellings included),
// deg N <= 2k-2. With u = atan(L): x = (tan u - b)/a,
// dx = sec^2(u)/a du, so the integral is
// (1/(a*cD)) * int u^m * T(u) du where
// T(u) = N((sin u - b*cos u)/(a*cos u)) * cos(u)^(2k-2) is a
// trigonometric polynomial of degree 2k-2 (each monomial
// p_j*x^j contributes p_j*a^-j*(sin u - b*cos u)^j*cos(u)^(2k-2-j)).
// T is expanded in Fourier modes c_n*e^(i*n*u) and each mode
// integrates elementarily:
// int u^m e^(i n u) du = e^(i n u) * sum_{j=0}^m
//   (-1)^j * m!/(m-j)! * u^(m-j) / (i n)^(j+1),  n != 0,
// paired +-n into 2*u^s*(Re w*cos(n u) - Im w*sin(n u)).
// m = 1 stays with the round 348/354/465 split (Ti2 leftovers);
// deg N = 0 with k = 1 already closes by round 348 and is refused
// here so this rule does not shadow it. deg N > 2k-2 would leave
// tan powers in T (non-elementary in general) and is refused.
// Domain/branch: valid for all real x (1+L^2 > 0, u in
// (-pi/2, pi/2)); no branch correction. Covers the Timofeev line
// atan(x)^2*x^3/(1+x^2)^3.
template <typename TT> inline Id Engine::atanPowRatAntiderT(Id i) {
    using Poly = std::vector<TT>;
    Poly Nacc{TT(1)}, Dacc{TT(1)};
    TT cf = TT(1), la = TT(0), lb = TT(0);
    int m = 0;
    bool haveAtan = false;
    auto mulP = [](const Poly& u, const Poly& v) {
        Poly r(u.size() + v.size() - 1, TT(0));
        for (std::size_t x = 0; x < u.size(); ++x)
            for (std::size_t y = 0; y < v.size(); ++y) r[x + y] += u[x] * v[y];
        return r;
    };
    std::function<bool(Id, int, int)> collect =
        [&](Id f, int e, int depth) -> bool {
        if (depth > 40 || e == 0 || e > 8 || e < -8) return false;
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Neg:
                if (e & 1) cf = -cf;
                return collect(fn.a, e, depth + 1);
            case Op::Mul:
                return collect(fn.a, e, depth + 1) &&
                       collect(fn.b, e, depth + 1);
            case Op::Div:
                return collect(fn.a, e, depth + 1) &&
                       collect(fn.b, -e, depth + 1);
            case Op::PowI:
                return collect(fn.a, e * fn.n, depth + 1);
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                const long long ei = llroundl(ev);
                if (fabsl(ev - static_cast<long double>(ei)) > 1e-12L)
                    return false;
                return collect(fn.a, e * static_cast<int>(ei), depth + 1);
            }
            case Op::Atan: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                if (!haveAtan) { haveAtan = true; la = a; lb = b; }
                else if (fabsl(static_cast<long double>(a - la)) >
                             1e-10L * (1.0L + fabsl(static_cast<long double>(la))) ||
                         fabsl(static_cast<long double>(b - lb)) >
                             1e-10L * (1.0L + fabsl(static_cast<long double>(lb))))
                    return false;
                m += e;
                return true;
            }
            default: {
                Poly Nf, Df;
                if (!ratCoefT<TT>(f, Nf, Df)) return false;
                const Poly& num = e > 0 ? Nf : Df;
                const Poly& den = e > 0 ? Df : Nf;
                for (int j = 0; j < (e > 0 ? e : -e); ++j) {
                    Nacc = mulP(Nacc, num);
                    Dacc = mulP(Dacc, den);
                    if (Nacc.size() > 20 || Dacc.size() > 20) return false;
                }
                return true;
            }
        }
    };
    if (!collect(i, 1, 0) || !haveAtan || m < 2 || m > 6) return NIL;
    auto trim = [](Poly& p) {
        while (p.size() > 1 && p.back() == TT(0)) p.pop_back();
    };
    trim(Nacc); trim(Dacc);
    const int degN = static_cast<int>(Nacc.size()) - 1;
    const int degD = static_cast<int>(Dacc.size()) - 1;
    if (degD < 2 || degD % 2 != 0) return NIL;
    const int k = degD / 2;
    if (k > 6 || degN > 2 * k - 2) return NIL;
    if (degN == 0 && k == 1) return NIL;  // round 348 already closes
    bool nZero = true;
    for (TT v : Nacc) if (v != TT(0)) nZero = false;
    if (nZero) return NIL;
    // D must be cD*(1+L^2)^k coefficient-wise.
    Poly Q{TT(1) + lb * lb, TT(2) * la * lb, la * la};
    Poly Qk{TT(1)};
    for (int j = 0; j < k; ++j) Qk = mulP(Qk, Q);
    const TT cD = Dacc.back() / Qk.back();
    if (cD == TT(0) || !std::isfinite(static_cast<double>(cD))) return NIL;
    for (std::size_t j = 0; j < Dacc.size(); ++j) {
        const TT want = cD * Qk[j];
        const long double sc = 1.0L + fabsl(static_cast<long double>(Dacc[j])) +
                               fabsl(static_cast<long double>(want));
        if (fabsl(static_cast<long double>(Dacc[j] - want)) > 1e-10L * sc)
            return NIL;
    }
    // Fourier coefficients of T(u), degree dg = 2k-2.
    const int dg = 2 * k - 2;
    using Cx = std::complex<TT>;
    std::vector<Cx> C(static_cast<std::size_t>(2 * dg + 1), Cx(0, 0));
    auto binom = [](int n, int r) {
        TT v = TT(1);
        for (int j = 1; j <= r; ++j) v = v * TT(n - r + j) / TT(j);
        return v;
    };
    TT aPow = TT(1);  // a^-j
    for (int j = 0; j <= degN; ++j, aPow /= la) {
        const TT pj = Nacc[static_cast<std::size_t>(j)];
        if (pj == TT(0)) continue;
        // (sin u - b*cos u)^j * cos(u)^(dg-j)
        for (int tt = 0; tt <= j; ++tt) {
            const int p = j - tt;            // sin power
            const int q = dg - j + tt;       // cos power
            TT w = pj * aPow * binom(j, tt);
            for (int s = 0; s < tt; ++s) w *= -lb;
            // sin^p = (2i)^-p sum_r binom(p,r)(-1)^(p-r) z^(2r-p)
            // cos^q = 2^-q   sum_s binom(q,s) z^(2s-q), z = e^(i u)
            Cx sinF = Cx(1, 0);
            for (int s = 0; s < p; ++s) sinF /= Cx(0, 2);
            TT cosF = TT(1);
            for (int s = 0; s < q; ++s) cosF /= TT(2);
            for (int r = 0; r <= p; ++r)
                for (int s = 0; s <= q; ++s) {
                    const int n = (2 * r - p) + (2 * s - q);
                    Cx add = w * cosF * sinF * binom(p, r) * binom(q, s);
                    if ((p - r) & 1) add = -add;
                    C[static_cast<std::size_t>(n + dg)] += add;
                }
        }
    }
    TT maxC = TT(0);
    for (const Cx& v : C) maxC = std::max(maxC, std::abs(v));
    if (maxC == TT(0)) return NIL;
    const TT eps = maxC * TT(1e-14);
    const Id U = mk(Op::Atan, linNodeT<TT>(la, lb));
    const TT scale = cf / (la * cD);
    Id res = NIL;
    const Cx c0 = C[static_cast<std::size_t>(dg)];
    if (std::abs(c0) > eps)
        res = plus(res, mul(cst(scale * c0.real() / TT(m + 1)),
                            ipw(U, m + 1)));
    for (int n = 1; n <= dg; ++n) {
        const Cx cn = C[static_cast<std::size_t>(n + dg)];
        if (std::abs(cn) <= eps) continue;
        const Id sinN = mk(Op::Sin, mul(cst(n), U));
        const Id cosN = mk(Op::Cos, mul(cst(n), U));
        TT factRatio = TT(1);  // m!/(m-j)!
        Cx inPow(1, 0);        // (i n)^(j+1)
        for (int j = 0; j <= m; ++j) {
            if (j > 0) factRatio *= TT(m - j + 1);
            inPow *= Cx(0, TT(n));
            Cx w = cn * factRatio / inPow;
            if (j & 1) w = -w;
            w *= TT(2) * scale;
            const int s = m - j;
            if (fabsl(static_cast<long double>(w.real())) >
                static_cast<long double>(eps))
                res = plus(res, mul(cst(w.real()),
                                    mul(ipw(U, s), cosN)));
            if (fabsl(static_cast<long double>(w.imag())) >
                static_cast<long double>(eps))
                res = plus(res, mul(cst(-w.imag()),
                                    mul(ipw(U, s), sinN)));
        }
    }
    return res == NIL ? cst(0) : res;
}

// Round 470 (heavy pass, item 2 part 8): exact-derivative
// cf*exp(c*x+d)*R(sin L, cos L), L = a*x+b affine (a != 0,
// c != 0), R = P/D a rational trigonometric function (sums,
// products, quotients and integer powers of sin/cos/tan of the
// same L, Fourier degree of P and D <= 6, D non-constant).
// Seek S = T/D with T a real trigonometric polynomial such that
// c*S + a*dS/dL = R, i.e. c*T*D + a*(T'*D - T*D') = P*D as
// trigonometric polynomials; then d/dx[exp(c*x+d)*S] is the
// integrand. T's Fourier coefficients (degree M tried from 0 up
// to deg P + deg D + 2, capped at 8) come from a real linear
// system (Gauss-Jordan, free variables 0) and the solution is
// accepted only if every coefficient of the residual is tiny
// against the scale of P*D, so non-exact cases (e^x/(1+cos x),
// e^(2x)*tan(x)^2, ...) refuse and keep the quadrature path.
// This is the classic e^x*(f+f') family in general form:
// S = sin L/(1-cos L) gives (c*sin L-a)/(1-cos L), S =
// sin L/(1+cos L) gives (c*sin L+a)/(1+cos L), S =
// cos L/(1+sin L) gives (c*cos L-a)/(1+sin L), S =
// cos L/(1-sin L) gives (c*cos L+a)/(1-sin L), S = tan L gives
// (c*sin L*cos L+a)/cos^2 L, etc. Domain/branch: valid on each
// interval where D(L) != 0 (the same zeros as the integrand's
// denominator); no branch correction. Note the sign-flipped
// Timofeev lines e^x*(1+sin x)/(1-cos x) etc. are NOT exact
// (no rational-trig S; the linear-system residual stays
// nonzero at every degree) and correctly refuse.
template <typename TT> inline Id Engine::expTrigExactDerivT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    using Cx = std::complex<TT>;
    using TP = std::map<int, Cx>;  // freq -> coeff of e^(i*freq*L)
    auto trimTP = [](TP& p) {
        TT mx = TT(0);
        for (auto& kv : p) mx = std::max(mx, std::abs(kv.second));
        for (auto it = p.begin(); it != p.end();) {
            if (std::abs(it->second) <= mx * TT(1e-13)) it = p.erase(it);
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
    auto addTP = [&](const TP& u, const TP& v, TT s) {
        TP r = u;
        for (auto& y : v) r[y.first] += s * y.second;
        trimTP(r);
        return r;
    };
    struct Rat { TP p, d; };
    TT cf = TT(1), cExp = TT(0), dExp = TT(0), aL = TT(0), bL = TT(0);
    bool hasExp = false, hasL = false;
    Rat R{TP{{0, Cx(1, 0)}}, TP{{0, Cx(1, 0)}}};
    auto setL = [&](TT a, TT b) -> bool {
        if (a == TT(0)) return false;
        if (!hasL) { hasL = true; aL = a; bL = b; return true; }
        return fabsl(static_cast<long double>(a - aL)) <=
                   1e-12L * (1.0L + fabsl(static_cast<long double>(aL))) &&
               fabsl(static_cast<long double>(b - bL)) <=
                   1e-12L * (1.0L + fabsl(static_cast<long double>(bL)));
    };
    std::function<bool(Id, Rat&, int)> toRat =
        [&](Id f, Rat& out, int depth) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                out = Rat{TP{{0, Cx(v, 0)}}, TP{{0, Cx(1, 0)}}};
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
                              fn.op == Op::Add ? TT(1) : TT(-1));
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
                    if (t[fn.b].op != Op::Const) return false;
                    const long double ev = t[fn.b].v;
                    e = static_cast<int>(llroundl(ev));
                    if (fabsl(ev - e) > 1e-12L) return false;
                }
                if (e < -6 || e > 6) return false;
                Rat u;
                if (!toRat(fn.a, u, depth + 1)) return false;
                out = Rat{TP{{0, Cx(1, 0)}}, TP{{0, Cx(1, 0)}}};
                const TP& np = e >= 0 ? u.p : u.d;
                const TP& dp = e >= 0 ? u.d : u.p;
                for (int j = 0; j < (e >= 0 ? e : -e); ++j) {
                    out.p = mulTP(out.p, np);
                    out.d = mulTP(out.d, dp);
                }
                break;
            }
            case Op::Sin: case Op::Cos: case Op::Tan: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || !setL(a, b)) return false;
                const Cx half(TT(1) / TT(2), 0);
                TP s{{1, -Cx(0, 1) * half}, {-1, Cx(0, 1) * half}};
                TP co{{1, half}, {-1, half}};
                if (fn.op == Op::Sin) out = Rat{s, TP{{0, Cx(1, 0)}}};
                else if (fn.op == Op::Cos) out = Rat{co, TP{{0, Cx(1, 0)}}};
                else out = Rat{s, co};
                return true;
            }
            default: return false;
        }
        return degTP(out.p) <= 6 && degTP(out.d) <= 6 && !out.d.empty();
    };
    std::function<bool(Id, int)> collect = [&](Id f, int e) -> bool {
        if (e == 0) return true;
        if (e < -6 || e > 6) return false;
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == TT(0)) return false;
                cf *= std::pow(v, TT(e));
                return true;
            }
            case Op::Neg:
                if (e & 1) cf = -cf;
                return collect(fn.a, e);
            case Op::Mul:
                return collect(fn.a, e) && collect(fn.b, e);
            case Op::Div:
                return collect(fn.a, e) && collect(fn.b, -e);
            case Op::PowI:
                return collect(fn.a, e * fn.n);
            case Op::Pow: {
                if (t[fn.b].op == Op::Const) {
                    const long double ev = t[fn.b].v;
                    const int ei = static_cast<int>(llroundl(ev));
                    if (fabsl(ev - ei) <= 1e-12L)
                        return collect(fn.a, e * ei);
                    return false;
                }
                // base^(affine): exp(ln(base)*affine), base > 0 const
                if (t[fn.a].op != Op::Const) return false;
                const TT base = static_cast<TT>(t[fn.a].v);
                TT c1, d1;
                if (base <= TT(0) || !linT<TT>(fn.b, c1, d1)) return false;
                hasExp = true;
                cExp += TT(e) * std::log(base) * c1;
                dExp += TT(e) * std::log(base) * d1;
                return true;
            }
            case Op::Exp: {
                TT c1, d1;
                if (!linT<TT>(fn.a, c1, d1)) return false;
                hasExp = true;
                cExp += TT(e) * c1;
                dExp += TT(e) * d1;
                return true;
            }
            default: {
                Rat u;
                if (!toRat(f, u, 0)) return false;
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
    if (!collect(i, 1) || !hasExp || !hasL || cExp == TT(0) ||
        cf == TT(0) || !std::isfinite(static_cast<double>(cf)))
        return NIL;
    const int degP = degTP(R.p), degD = degTP(R.d);
    if (degD < 1 || R.p.empty()) return NIL;  // trig poly: existing forms
    const TP PD = mulTP(R.p, R.d);
    TT scalePD = TT(0);
    for (auto& kv : PD) scalePD = std::max(scalePD, std::abs(kv.second));
    if (scalePD == TT(0)) return NIL;
    // Basis trig polys for T unknowns: 1, cos(kL), sin(kL).
    auto basisTP = [](int idx) {
        TP p;
        if (idx == 0) { p[0] = Cx(1, 0); return p; }
        const int k = (idx + 1) / 2;
        const Cx half(TT(1) / TT(2), 0);
        if (idx & 1) { p[k] = half; p[-k] = half; }              // cos(kL)
        else { p[k] = -Cx(0, 1) * half; p[-k] = Cx(0, 1) * half; }  // sin(kL)
        return p;
    };
    auto derivTP = [](const TP& p) {
        TP r;
        for (auto& kv : p)
            if (kv.first != 0) r[kv.first] = Cx(0, TT(kv.first)) * kv.second;
        return r;
    };
    const TP Dp = derivTP(R.d);
    const int mMax = std::min(8, degP + degD + 2);
    std::vector<TT> sol;
    int solM = -1;
    for (int M = 0; M <= mMax && solM < 0; ++M) {
        const int nU = 2 * M + 1;
        const int fMax = std::max(M, degP) + degD;
        // Rows: real/imag parts of each freq coefficient.
        std::vector<std::vector<TT>> rows;
        std::vector<std::vector<Cx>> cols(static_cast<std::size_t>(nU));
        for (int u = 0; u < nU; ++u) {
            const TP B = basisTP(u);
            TP col;
            for (auto& kv : mulTP(B, R.d)) col[kv.first] = cExp * kv.second;
            col = addTP(col, addTP(mulTP(derivTP(B), R.d),
                                   mulTP(B, Dp), TT(-1)), aL);
            cols[static_cast<std::size_t>(u)].assign(
                static_cast<std::size_t>(2 * fMax + 1), Cx(0, 0));
            for (auto& kv : col)
                if (kv.first >= -fMax && kv.first <= fMax)
                    cols[static_cast<std::size_t>(u)]
                        [static_cast<std::size_t>(kv.first + fMax)] = kv.second;
        }
        for (int fr = -fMax; fr <= fMax; ++fr) {
            Cx rhs(0, 0);
            auto it = PD.find(fr);
            if (it != PD.end()) rhs = it->second;
            for (int part = 0; part < 2; ++part) {
                std::vector<TT> row(static_cast<std::size_t>(nU) + 1, TT(0));
                TT mx = TT(0);
                for (int u = 0; u < nU; ++u) {
                    const Cx v = cols[static_cast<std::size_t>(u)]
                                     [static_cast<std::size_t>(fr + fMax)];
                    row[static_cast<std::size_t>(u)] =
                        part == 0 ? v.real() : v.imag();
                    mx = std::max(mx, std::abs(row[static_cast<std::size_t>(u)]));
                }
                row[static_cast<std::size_t>(nU)] =
                    part == 0 ? rhs.real() : rhs.imag();
                if (mx > TT(0) || std::abs(row[static_cast<std::size_t>(nU)]) > TT(0))
                    rows.push_back(std::move(row));
            }
        }
        // Gauss-Jordan with partial pivoting; free variables = 0.
        const int nR = static_cast<int>(rows.size());
        std::vector<int> where(static_cast<std::size_t>(nU), -1);
        int r0 = 0;
        for (int colI = 0; colI < nU && r0 < nR; ++colI) {
            int piv = -1;
            TT best = TT(0);
            for (int rr = r0; rr < nR; ++rr) {
                const TT v = std::abs(rows[static_cast<std::size_t>(rr)]
                                          [static_cast<std::size_t>(colI)]);
                if (v > best) { best = v; piv = rr; }
            }
            if (piv < 0 || best <= scalePD * TT(1e-13)) continue;
            std::swap(rows[static_cast<std::size_t>(piv)],
                      rows[static_cast<std::size_t>(r0)]);
            where[static_cast<std::size_t>(colI)] = r0;
            const TT pv = rows[static_cast<std::size_t>(r0)]
                              [static_cast<std::size_t>(colI)];
            for (int j = colI; j <= nU; ++j)
                rows[static_cast<std::size_t>(r0)][static_cast<std::size_t>(j)] /= pv;
            for (int rr = 0; rr < nR; ++rr) {
                if (rr == r0) continue;
                const TT f = rows[static_cast<std::size_t>(rr)]
                                 [static_cast<std::size_t>(colI)];
                if (f == TT(0)) continue;
                for (int j = colI; j <= nU; ++j)
                    rows[static_cast<std::size_t>(rr)][static_cast<std::size_t>(j)] -=
                        f * rows[static_cast<std::size_t>(r0)]
                                [static_cast<std::size_t>(j)];
            }
            ++r0;
        }
        std::vector<TT> cand(static_cast<std::size_t>(nU), TT(0));
        for (int u = 0; u < nU; ++u)
            if (where[static_cast<std::size_t>(u)] >= 0)
                cand[static_cast<std::size_t>(u)] =
                    rows[static_cast<std::size_t>(where[static_cast<std::size_t>(u)])]
                        [static_cast<std::size_t>(nU)];
        // Residual of c*T*D + a*(T'*D - T*D') - P*D.
        TP T;
        for (int u = 0; u < nU; ++u) {
            if (cand[static_cast<std::size_t>(u)] == TT(0)) continue;
            T = addTP(T, basisTP(u), cand[static_cast<std::size_t>(u)]);
        }
        TP resid;
        for (auto& kv : mulTP(T, R.d)) resid[kv.first] = cExp * kv.second;
        resid = addTP(resid, addTP(mulTP(derivTP(T), R.d),
                                   mulTP(T, Dp), TT(-1)), aL);
        resid = addTP(resid, PD, TT(-1));
        TT worst = TT(0), maxSol = TT(0);
        for (auto& kv : resid) worst = std::max(worst, std::abs(kv.second));
        for (TT v : cand) maxSol = std::max(maxSol, std::abs(v));
        if (worst <= scalePD * TT(1e-10) && maxSol <= TT(1e6) * (TT(1) + scalePD)) {
            sol = cand;
            solM = M;
        }
    }
    if (solM < 0) return NIL;
    const Id L = linNodeT<TT>(aL, bL);
    auto astTP = [&](const TP& p) {
        Id res = NIL;
        auto it0 = p.find(0);
        if (it0 != p.end() && std::abs(it0->second) > TT(0))
            res = plus(res, C(it0->second.real()));
        for (auto& kv : p) {
            if (kv.first <= 0) continue;
            const TT alpha = TT(2) * kv.second.real();   // cos coeff
            const TT beta = TT(-2) * kv.second.imag();   // sin coeff
            const Id kL = kv.first == 1 ? L : mul(C(TT(kv.first)), L);
            if (alpha != TT(0))
                res = plus(res, mul(C(alpha), mk(Op::Cos, kL)));
            if (beta != TT(0))
                res = plus(res, mul(C(beta), mk(Op::Sin, kL)));
        }
        return res == NIL ? cst(0) : res;
    };
    TP T;
    for (int u = 0; u < static_cast<int>(sol.size()); ++u)
        if (sol[static_cast<std::size_t>(u)] != TT(0))
            T = addTP(T, basisTP(u), sol[static_cast<std::size_t>(u)]);
    trimTP(T);
    const Id S = dv(astTP(T), astTP(R.d));
    const Id E = mk(Op::Exp, add(mul(C(cExp), X), C(dExp)));
    return mul(C(cf), mul(E, S));
}

// Round 486 (heavy pass, item 2, e^x*R(trig) wall part 2): the
// general wall family cf*exp(c*x+d)*R(sin L, cos L), L = a*x+b
// affine (a != 0, c != 0), R rational in sin/cos/tan of the same
// L (Fourier degree of numerator and denominator <= 6,
// denominator non-constant; the exact-derivative subfamily was
// already tried by round 470, whose extraction this mirrors).
// With z = e^(iL), alpha = c/a and K = cf*exp(d-c*b/a)/a the
// integral is K * int z^(-i*alpha) Q(z) dz where Q(z) =
// R(z)/(i*z) is rational in z.  Partial fractions of Q over the
// complex numbers (exact factors z-r for r in {1,-1,i,-i} first,
// Durand-Kerner + clustering for the rest, coefficients by a
// complex linear system with a reconstruction-residual check)
// give, term by term,
//   int z^(-i*alpha) z^k dz = z^(k+1-i*alpha)/(k+1-i*alpha),
//   int z^(-i*alpha)/(z-r)^m dz
//       = (-r)^(-m) z^(1-i*alpha)/(1-i*alpha)
//         * 2F1(m, 1-i*alpha; 2-i*alpha; z/r),
// and z^(s-i*alpha) is written as e^(alpha*L) e^(i*s*L) with
// real trig nodes, so no Arg(z) branch jump appears.  The real
// antiderivative is Re of the complex sum (its derivative is
// the real integrand, so Im is constant on each interval).
// Domain/branch: a pole term's 2F1 argument z/r traverses the
// circle of radius 1/|r| and meets the cut [1,+inf) only at
// L = arg r; for |r| = 1 that point is a pole of the integrand
// itself, for |r| > 1 the argument stays inside the unit disk,
// and for |r| < 1 the antiderivative would jump where the
// integrand is finite, so those cases refuse (branch
// correction is a later part).  r = 0 terms are elementary
// (z^(1-m-i*alpha)/(1-m-i*alpha)).  Acceptance is gated by a
// sampled derivative check dF/dx = integrand (long double,
// points where both are finite), so a root/coefficient error
// refuses instead of landing a wrong closed form.
inline Id Engine::expTrigHyp2F1Antider(Id i) {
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
    long double cf = 1, cExp = 0, dExp = 0, aL = 0, bL = 0;
    bool hasExp = false, hasL = false;
    Rat R{TP{{0, CL(1, 0)}}, TP{{0, CL(1, 0)}}};
    auto setL = [&](long double a, long double b) -> bool {
        if (a == 0) return false;
        if (!hasL) { hasL = true; aL = a; bL = b; return true; }
        return fabsl(a - aL) <= 1e-12L * (1.0L + fabsl(aL)) &&
               fabsl(b - bL) <= 1e-12L * (1.0L + fabsl(bL));
    };
    std::function<bool(Id, Rat&, int)> toRat =
        [&](Id f, Rat& out, int depth) -> bool {
        if (depth > 40) return false;
        const Node fn = t[f];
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
                    if (t[fn.b].op != Op::Const) return false;
                    const long double ev = t[fn.b].v;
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
                long double a, b;
                if (!linT<long double>(fn.a, a, b) || !setL(a, b)) return false;
                const CL half(0.5L, 0);
                TP s{{1, -CL(0, 1) * half}, {-1, CL(0, 1) * half}};
                TP co{{1, half}, {-1, half}};
                if (fn.op == Op::Sin) out = Rat{s, TP{{0, CL(1, 0)}}};
                else if (fn.op == Op::Cos) out = Rat{co, TP{{0, CL(1, 0)}}};
                else out = Rat{s, co};
                return true;
            }
            default: return false;
        }
        return degTP(out.p) <= 6 && degTP(out.d) <= 6 && !out.d.empty();
    };
    std::function<bool(Id, int)> collect = [&](Id f, int e) -> bool {
        if (e == 0) return true;
        if (e < -6 || e > 6) return false;
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                if (fn.v == 0) return false;
                cf *= std::pow(fn.v, static_cast<long double>(e));
                return true;
            }
            case Op::Neg:
                if (e & 1) cf = -cf;
                return collect(fn.a, e);
            case Op::Mul:
                return collect(fn.a, e) && collect(fn.b, e);
            case Op::Div:
                return collect(fn.a, e) && collect(fn.b, -e);
            case Op::PowI:
                return collect(fn.a, e * fn.n);
            case Op::Pow: {
                if (t[fn.b].op == Op::Const) {
                    const long double ev = t[fn.b].v;
                    const int ei = static_cast<int>(llroundl(ev));
                    if (fabsl(ev - ei) <= 1e-12L)
                        return collect(fn.a, e * ei);
                    return false;
                }
                if (t[fn.a].op != Op::Const) return false;
                const long double base = t[fn.a].v;
                long double c1, d1;
                if (base <= 0 || !linT<long double>(fn.b, c1, d1)) return false;
                hasExp = true;
                cExp += e * std::log(base) * c1;
                dExp += e * std::log(base) * d1;
                return true;
            }
            case Op::Exp: {
                long double c1, d1;
                if (!linT<long double>(fn.a, c1, d1)) return false;
                hasExp = true;
                cExp += e * c1;
                dExp += e * d1;
                return true;
            }
            default: {
                Rat u;
                if (!toRat(f, u, 0)) return false;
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
    if (!collect(i, 1) || !hasExp || !hasL || cExp == 0 || cf == 0 ||
        !std::isfinite(cf))
        return NIL;
    if (degTP(R.d) < 1 || R.p.empty()) return NIL;
    const long double alpha = cExp / aL;
    const long double K = cf * std::exp(dExp - cExp * bL / aL) / aL;
    if (!std::isfinite(K) || K == 0) return NIL;
    // Laurent numerator/denominator -> polynomials Pp, Dp with
    // R = z^(fp-fd) Pp/Dp; Q(z) = R/(i z) = N/Dn.
    auto toPoly = [](const TP& p, int& f0) {
        f0 = p.begin()->first;
        const int f1 = p.rbegin()->first;
        std::vector<CL> v(static_cast<std::size_t>(f1 - f0 + 1), CL(0, 0));
        for (auto& kv : p) v[static_cast<std::size_t>(kv.first - f0)] = kv.second;
        return v;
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
    for (CL& v : N) v /= CL(0, 1);  // the 1/i from dz/(i z)
    auto pdeg = [](const std::vector<CL>& p) {
        int d = static_cast<int>(p.size()) - 1;
        while (d > 0 && p[static_cast<std::size_t>(d)] == CL(0, 0)) --d;
        return d;
    };
    const int degN = pdeg(N), degDn = pdeg(Dn);
    if (degDn > 14) return NIL;
    // Roots of Dn with multiplicities.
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
        // quotient of p/(z-r), degree drops by one (remainder dropped)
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
        int m = 0;
        while (static_cast<int>(rem.size()) > 1) {
            long double scale = 0;
            for (CL v : rem) scale += std::abs(v);
            if (std::abs(polyEval(rem, r0)) > 1e-11L * scale) break;
            rem = synthDiv(rem, r0);
            ++m;
        }
        if (m > 0) poles.push_back({r0, m});
    }
    const int degRem = static_cast<int>(rem.size()) - 1;
    if (degRem >= 1) {
        // Durand-Kerner on the remaining factor, then cluster
        // near-equal roots into multiplicities and polish each
        // cluster centre by multiplicity-aware Newton.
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
            int m = 1;
            used[static_cast<std::size_t>(j)] = 1;
            for (int q = j + 1; q < degRem; ++q) {
                if (used[static_cast<std::size_t>(q)]) continue;
                if (std::abs(roots[static_cast<std::size_t>(q)] - centre) <=
                    1e-6L * (1.0L + std::abs(centre))) {
                    centre = (centre * static_cast<long double>(m) +
                              roots[static_cast<std::size_t>(q)]) /
                             static_cast<long double>(m + 1);
                    ++m;
                    used[static_cast<std::size_t>(q)] = 1;
                }
            }
            for (int it = 0; it < 50; ++it) {
                CL dp(0, 0);
                for (int q = static_cast<int>(rem.size()) - 1; q >= 1; --q)
                    dp = dp * centre + static_cast<long double>(q) *
                                           rem[static_cast<std::size_t>(q)];
                if (dp == CL(0, 0)) break;
                const CL step = static_cast<long double>(m) *
                                polyEval(rem, centre) / dp;
                centre -= step;
                if (std::abs(step) < 1e-18L * (1.0L + std::abs(centre))) break;
            }
            poles.push_back({centre, m});
        }
    }
    int totMult = 0;
    for (auto& p : poles) totMult += p.m;
    if (totMult != degDn) return NIL;
    // Partial fractions by coefficient matching:
    // N = Poly*Dn + sum_{j,m} c_{j,m} Dn/(z-r_j)^m.
    const int nPoly = degN >= degDn ? degN - degDn + 1 : 0;
    const int nUnk = nPoly + totMult;
    const int nEq = std::max({degN, degDn - 1,
                              nPoly > 0 ? nPoly - 1 + degDn : 0}) + 1;
    if (nUnk == 0 || nEq < nUnk) return NIL;
    std::vector<std::vector<CL>> basis;  // basis[u] = coeff vector
    for (int s = 0; s < nPoly; ++s) {
        std::vector<CL> b(static_cast<std::size_t>(nEq), CL(0, 0));
        for (int j = 0; j <= degDn; ++j)
            b[static_cast<std::size_t>(s + j)] = Dn[static_cast<std::size_t>(j)];
        basis.push_back(b);
    }
    for (auto& p : poles) {
        std::vector<CL> q(Dn.begin(), Dn.begin() + degDn + 1);
        for (int m = 1; m <= p.m; ++m) {
            q = synthDiv(q, p.r);
            std::vector<CL> b(static_cast<std::size_t>(nEq), CL(0, 0));
            for (std::size_t j = 0; j < q.size() && static_cast<int>(j) < nEq; ++j)
                b[j] = q[j];
            basis.push_back(b);
        }
    }
    // Solve sum_u x_u basis[u] = N (complex Gauss-Jordan).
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
                const CL f = mat[static_cast<std::size_t>(r2)][static_cast<std::size_t>(col)];
                if (f == CL(0, 0)) continue;
                for (int j = col; j <= nUnk; ++j)
                    mat[static_cast<std::size_t>(r2)][static_cast<std::size_t>(j)] -=
                        f * mat[static_cast<std::size_t>(row)][static_cast<std::size_t>(j)];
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
    // Reconstruction residual.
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
    // Build F = Re sum of terms, each e^(alpha*L) times trig/2F1.
    const Id L = linNodeT<long double>(aL, bL);
    const Id eAL = mk(Op::Exp, mul(cst(alpha), L));
    const Id sinL = mk(Op::Sin, L), cosL = mk(Op::Cos, L);
    Id res = NIL;
    auto addTerm = [&](CL C, int s, Id gr, Id gi) {
        // Re[C e^(alpha L) e^(i s L) (gr + i gi)]; gr/gi may be
        // NIL meaning the factor 1 + 0i.
        if (std::abs(C) < 1e-15L) return;
        const Id cs = s == 0 ? cst(1)
                    : s == 1 ? cosL
                    : mk(Op::Cos, mul(cst(s), L));
        const Id sn = s == 0 ? cst(0)
                    : s == 1 ? sinL
                    : mk(Op::Sin, mul(cst(s), L));
        const Id ur = sub(mul(cst(C.real()), cs), mul(cst(C.imag()), sn));
        const Id ui = add(mul(cst(C.real()), sn), mul(cst(C.imag()), cs));
        Id term = gr == NIL ? ur : sub(mul(ur, gr), mul(ui, gi));
        res = plus(res, mul(eAL, term));
    };
    for (int s = 0; s < nPoly; ++s) {
        const CL q = sol[static_cast<std::size_t>(s)];
        addTerm(K * q / CL(s + 1, -alpha), s + 1, NIL, NIL);
    }
    int uIdx = nPoly;
    for (auto& p : poles) {
        for (int m = 1; m <= p.m; ++m, ++uIdx) {
            const CL c = sol[static_cast<std::size_t>(uIdx)];
            if (std::abs(c) < 1e-13L) continue;
            if (p.r == CL(0, 0)) {
                addTerm(K * c / CL(1 - m, -alpha), 1 - m, NIL, NIL);
                continue;
            }
            if (std::abs(p.r) < 1.0L - 1e-9L) return NIL;  // branch jump
            CL rm(1, 0);  // (z-r)^-m = (-r)^-m (1-z/r)^-m
            for (int j = 0; j < m; ++j) rm *= -p.r;
            const CL C = K * c / rm / CL(1, -alpha);
            const CL w = CL(1, 0) / p.r;  // z/r = w e^(iL)
            const Id zr = sub(mul(cst(w.real()), cosL),
                              mul(cst(w.imag()), sinL));
            const Id zi = add(mul(cst(w.imag()), cosL),
                              mul(cst(w.real()), sinL));
            const std::array<long double, 6> hp{
                static_cast<long double>(m), 0, 1, -alpha, 2, -alpha};
            addTerm(C, 1, hypNode(hp, zr, zi, 1), hypNode(hp, zr, zi, 2));
        }
    }
    if (res == NIL) return NIL;
    // Sampled derivative gate: dF/dx must equal the integrand
    // wherever both are finite (at least 4 usable points).
    const Id dF = diff(res);
    std::vector<std::pair<long double, long double>> pts;
    for (long double xt : {0.13L, 0.71L, 1.37L, 2.11L, 2.83L, 3.71L,
                           4.53L, 5.29L, -0.47L, -1.91L}) {
        const long double fv = evalAtL(i, xt);
        const long double dv = evalAtL(dF, xt);
        if (std::isfinite(fv) && std::isfinite(dv)) pts.emplace_back(fv, dv);
    }
    if (pts.size() < 4) return NIL;
    // Near a pole both sides blow up and the Re combination in
    // dF cancels; those points carry no usable signal, so check
    // only points with |f| within 100x the median scale.
    std::vector<long double> mags;
    for (auto& p : pts) mags.push_back(fabsl(p.first));
    std::sort(mags.begin(), mags.end());
    const long double med = mags[mags.size() / 2];
    int ok = 0;
    for (auto& p : pts) {
        if (fabsl(p.first) > 100.0L * std::max(1.0L, med)) continue;
        if (fabsl(p.second - p.first) > 1e-7L * (1.0L + fabsl(p.first)))
            return NIL;
        ++ok;
    }
    if (ok < 4) return NIL;
    return res;
}

// Round 491 (heavy pass, item 2 part 25): complex dilog node
// (Op::CDilog, kernel cdilog_cld in common.hpp) and the family
// cf*atan(L)/M with L = a*x+b, M = c*x+d affine, a*c != 0,
// L not proportional to M. With u = M, L = p*u+q (p = a/c,
// q = b-a*d/c != 0; q = 0 is the Ti2/Clausen form of round
// 465, refused here so the leaner form keeps winning),
//   int atan(p*u+q)/u du
//     = atan(q)*ln|u| - Im Li2(p*u/(i-q)),
// from atan(t) = Im Log(1+i*t), 1+i*(p*u+q) = i*p*(u-u0) with
// u0 = (i-q)/p, and int Log(u-u0)/u du = Log(-u0)*ln|u|
// - Li2(u/u0); the constant logs combine to Log(1+i*q). The
// Li2 argument p*u/(i-q) = alpha*u + i*beta*u with
// alpha = -p*q/(1+q^2), beta = -p/(1+q^2) runs on a ray
// through the origin with beta != 0, so it never meets the
// Li2 cut [1,+inf) for u != 0 and no branch correction is
// needed on either side of the pole u = 0. Domain/branch:
// valid on each side of M = 0; ln|M| as in the other rules.
// Acceptance is gated by a sampled derivative check.
inline Id Engine::atanLinOverLinAntider(Id i) {
    long double cf = 1, aL = 0, bL = 0, cM = 0, dM = 0;
    bool haveAtan = false, haveM = false;
    std::function<bool(Id, long double, int)> collect =
        [&](Id f, long double e, int depth) -> bool {
        if (depth > 40 || e == 0.0L) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(v) || v == 0.0L) return false;
            if (v > 0.0L) cf *= powl(v, e);
            else if (e == roundl(e)) cf *= powl(v, roundl(e));
            else return false;
            return std::isfinite(cf) && cf != 0.0L;
        }
        switch (fn.op) {
            case Op::Neg:
                if (e != roundl(e)) return false;
                if (static_cast<long long>(roundl(e)) & 1LL) cf = -cf;
                return collect(fn.a, e, depth + 1);
            case Op::Mul:
                return collect(fn.a, e, depth + 1) &&
                       collect(fn.b, e, depth + 1);
            case Op::Div:
                return collect(fn.a, e, depth + 1) &&
                       collect(fn.b, -e, depth + 1);
            case Op::PowI:
                return collect(fn.a, e * fn.n, depth + 1);
            case Op::Atan: {
                if (e != 1.0L || haveAtan) return false;
                long double a1, b1;
                if (!linT<long double>(fn.a, a1, b1) || a1 == 0.0L)
                    return false;
                aL = a1; bL = b1; haveAtan = true;
                return true;
            }
            default: {
                if (e != -1.0L || haveM) return false;
                long double c1, d1;
                if (!linT<long double>(f, c1, d1) || c1 == 0.0L)
                    return false;
                cM = c1; dM = d1; haveM = true;
                return true;
            }
        }
    };
    if (!collect(i, 1.0L, 0) || !haveAtan || !haveM) return NIL;
    const long double p = aL / cM;
    const long double q = bL - aL * dM / cM;
    if (!std::isfinite(p) || !std::isfinite(q) || p == 0.0L)
        return NIL;
    // q = 0: proportional L, M -- Ti2/Clausen territory (465).
    if (fabsl(q) <= 1e-12L * (1.0L + fabsl(bL) + fabsl(aL * dM / cM)))
        return NIL;
    const long double den = 1.0L + q * q;
    const long double alpha = -p * q / den;
    const long double beta = -p / den;
    const Id u = linNodeT<long double>(cM, dM);
    const Id zr = mul(cst(alpha), u);
    const Id zi = mul(cst(beta), u);
    Id res = sub(mul(cst(atanl(q)), lnAbs(u)), cdilogNode(zr, zi, 2));
    res = mul(cst(cf / cM), res);
    // Sampled derivative gate (pattern of rounds 486/488).
    const Id dF = diff(res);
    int usable = 0;
    const long double xp = -dM / cM;
    for (long double xt : {xp + 0.37L, xp + 1.13L, xp + 2.71L,
                           xp - 0.53L, xp - 1.91L, 0.31L, 1.7L}) {
        const long double fv = evalAtL(i, xt);
        const long double dv = evalAtL(dF, xt);
        if (!std::isfinite(fv) || !std::isfinite(dv)) continue;
        ++usable;
        if (fabsl(dv - fv) > 1e-9L * (1.0L + fabsl(fv))) return NIL;
    }
    if (usable < 4) return NIL;
    return res;
}

// Round 492 (heavy pass, item 2 part 26): the two formal-complex
// Timofeev cases Cat accepted on 13/12/2026 (real part + i*pi
// term, documented branch), as two general families.
//
// (a) cf*ln(arg), arg = (a*x+b) + q*sqrt(A*x^2+B*x+C) with
// A > 0, |q|*sqrt(A) = |a|, B = 2*A*b/a and
// c = C/A - (b/a)^2 > 0. With L0 = x+b/a the argument is
// a*(L0 + s2*sqrt(L0^2+c)), s2 = sign(q/a), whose sign is
// definite (sign(arg) = sign(q); L0+sqrt > 0 > L0-sqrt), so
// on the principal branch
//   ln(arg) = ln|a| + (1/2)*ln(c) + s2*asinh(L0/sqrt(c))
//             + i*pi   (only when q < 0),
// and the antiderivative is cf*[x*(ln|a|+(1/2)ln(c))
// + s2*(L0*asinh(L0/sqrt(c)) - sqrt(L0^2+c)) + i*pi*x]. The i*pi*x term is carried as pi*x*sqrt(-1),
// the formal factor of round 482: it folds to a NaN constant,
// so the real evaluation of the formal form is NaN (as the
// integrand itself is, ln of a negative), while the documented
// complex form is the real part above plus i*pi*x. When q > 0
// the argument is positive and the form is plain real; this
// also closes ln(x+sqrt(1+x^2)) = asinh(x) and its mirror,
// which were quadrature before.
//
// (b) cf*asin(sinh(L))/cosh(L)^(2n), L = a*x+b, a != 0,
// 1 <= n <= 6 (acos likewise, via acos = pi/2 - asin and
// int sech^(2n) = polynomial in tanh). With u = asin(sinh(L))
// (formal: sin(u) = sinh(L), cos(u) du = cosh(L) dL),
//   int u*sech^(2n)(L) dL = int u*cos(u)/(1+sin(u)^2)^(n+1/2) du
//     = u*G(sin(u)) - int G(sin(u)) du,
// G(s) = int (1+s^2)^(-n-1/2) ds = sum_k g_k*s/(1+s^2)^(k+1/2)
// (recurrence I_1 = s/sqrt(1+s^2), I_m = s/((2m-1)(1+s^2)^(m-1/2))
// + (2m-2)/(2m-1) I_{m-1}), and with w = cos(u) =
// sqrt(1-sinh(L)^2) the remaining integral is
// -sum_k g_k*J_k(w), J_k(w) = int (2-w^2)^(-k-1/2) dw
// = sum_j h_j*w/cosh(L)^(2j+1) + hA*asin(w/sqrt(2))
// (J_0 = asin(w/sqrt(2)), J_k = w/((2k-1)*2*(2-w^2)^(k-1/2))
// + (2k-2)/((2k-1)*2) J_{k-1}; 2-w^2 = cosh(L)^2).
// Domain/branch: real and elementary where |sinh(L)| < 1;
// beyond that asin(sinh(L)) and w continue on the principal
// complex branch (asin(y) = pi/2 - i*acosh(y) for y > 1), so
// the form is the formal complex antiderivative there and its
// real evaluation is NaN, like the integrand. Acceptance is
// gated by a sampled derivative check (real region for (b),
// real-part form for (a)).
inline Id Engine::formalHypAntider(Id i) {
    const long double PI = std::numbers::pi_v<long double>;
    struct Fac { Id id; long double e; };
    std::vector<Fac> facs;
    long double cf = 1;
    std::function<bool(Id, long double, int)> collect =
        [&](Id f, long double e, int depth) -> bool {
        if (depth > 40 || e == 0.0L) return false;
        const Node fn = t[f];
        if (fn.hasY) return false;
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(v) || v == 0.0L) return false;
            if (v > 0.0L) cf *= powl(v, e);
            else if (e == roundl(e)) cf *= powl(v, roundl(e));
            else return false;
            return std::isfinite(cf) && cf != 0.0L;
        }
        switch (fn.op) {
            case Op::Neg:
                if (e != roundl(e)) return false;
                if (static_cast<long long>(roundl(e)) & 1LL) cf = -cf;
                return collect(fn.a, e, depth + 1);
            case Op::Mul:
                return collect(fn.a, e, depth + 1) &&
                       collect(fn.b, e, depth + 1);
            case Op::Div:
                return collect(fn.a, e, depth + 1) &&
                       collect(fn.b, -e, depth + 1);
            case Op::PowI:
                return collect(fn.a, e * fn.n, depth + 1);
            case Op::Pow: {
                if (t[fn.b].hasX || t[fn.b].hasY) return false;
                const long double ev = evalAtL(fn.b, 0.37L);
                if (!std::isfinite(ev)) return false;
                return collect(fn.a, e * ev, depth + 1);
            }
            default:
                facs.push_back({f, e});
                return true;
        }
    };
    if (!collect(i, 1.0L, 0) || facs.empty() || facs.size() > 2)
        return NIL;
    // (a) cf*ln((a*x+b) + q*sqrt(quadratic))
    if (facs.size() == 1 && t[facs[0].id].op == Op::Ln &&
        facs[0].e == 1.0L) {
        long double la = 0, lb = 0, qcoef = 0;
        Id sqrtArg = NIL;
        bool haveLin = false, haveSqrt = false;
        std::function<bool(Id, long double, int)> terms =
            [&](Id f, long double s, int depth) -> bool {
            if (depth > 40) return false;
            const Node fn = t[f];
            if (fn.hasY) return false;
            switch (fn.op) {
                case Op::Add:
                    return terms(fn.a, s, depth + 1) &&
                           terms(fn.b, s, depth + 1);
                case Op::Sub:
                    return terms(fn.a, s, depth + 1) &&
                           terms(fn.b, -s, depth + 1);
                case Op::Neg:
                    return terms(fn.a, -s, depth + 1);
                case Op::Mul:
                    if (!t[fn.a].hasX && !t[fn.a].hasY)
                        return terms(fn.b, s * evalAtL(fn.a, 0.37L),
                                     depth + 1);
                    if (!t[fn.b].hasX && !t[fn.b].hasY)
                        return terms(fn.a, s * evalAtL(fn.b, 0.37L),
                                     depth + 1);
                    break;
                case Op::Div:
                    if (!t[fn.b].hasX && !t[fn.b].hasY) {
                        const long double v = evalAtL(fn.b, 0.37L);
                        if (v == 0.0L || !std::isfinite(v))
                            return false;
                        return terms(fn.a, s / v, depth + 1);
                    }
                    break;
                case Op::Sqrt:
                    if (haveSqrt) return false;
                    haveSqrt = true; qcoef = s; sqrtArg = fn.a;
                    return true;
                case Op::Pow: {
                    if (t[fn.b].hasX || t[fn.b].hasY) return false;
                    if (fabsl(evalAtL(fn.b, 0.37L) - 0.5L) > 1e-12L)
                        break;
                    if (haveSqrt) return false;
                    haveSqrt = true; qcoef = s; sqrtArg = fn.a;
                    return true;
                }
                default:
                    break;
            }
            long double a1, b1;
            if (!linT<long double>(f, a1, b1)) return false;
            la += s * a1; lb += s * b1; haveLin = true;
            return true;
        };
        if (!terms(t[facs[0].id].a, 1.0L, 0) || !haveLin ||
            !haveSqrt || la == 0.0L || qcoef == 0.0L)
            return NIL;
        std::vector<long double> co;
        if (!polyCoefT<long double>(sqrtArg, co)) return NIL;
        while (co.size() < 3) co.push_back(0.0L);
        if (co.size() > 3) return NIL;
        const long double A = co[2], B = co[1], C = co[0];
        if (!(A > 0.0L) || !std::isfinite(A)) return NIL;
        const long double alpha = sqrtl(A);
        // |q|*sqrt(A) = |a|: arg = a*(L0 + s2*sqrt(L0^2+c)),
        // L0 = x + b/a, s2 = sign(q/a), c = C/A - (b/a)^2.
        if (fabsl(fabsl(qcoef) * alpha - fabsl(la)) >
            1e-9L * fabsl(la))
            return NIL;
        const long double wantB = 2.0L * A * lb / la;
        if (fabsl(B - wantB) >
            1e-9L * (1.0L + fabsl(B) + fabsl(wantB)))
            return NIL;
        const long double c = C / A - (lb / la) * (lb / la);
        if (!(c > 0.0L) || !std::isfinite(c)) return NIL;
        const long double s2 = (qcoef / la) > 0.0L ? 1.0L : -1.0L;
        const Id L0 = linNodeT<long double>(1.0L, lb / la);
        const Id asinhNode =
            mk(Op::Asinh, dv(L0, cst(sqrtl(c))));
        const Id sqrtNode =
            mk(Op::Sqrt, add(ipw(L0, 2), cst(c)));
        const long double realConst =
            logl(fabsl(la)) + 0.5L * logl(c);
        Id res = plus(mul(cst(cf * realConst), X),
                      mul(cst(cf * s2),
                          sub(mul(L0, asinhNode), sqrtNode)));
        // Gate: d(res)/dx against the real-part form of the
        // integrand (the original is NaN in reals when q < 0).
        const Id realF = mul(cst(cf),
                             add(cst(realConst),
                                 mul(cst(s2), asinhNode)));
        const Id dF = diff(res);
        int usable = 0;
        for (long double xt : {-1.31L, -0.37L, 0.53L, 1.73L}) {
            const long double fv = evalAtL(realF, xt);
            const long double dvv = evalAtL(dF, xt);
            if (!std::isfinite(fv) || !std::isfinite(dvv)) continue;
            ++usable;
            if (fabsl(dvv - fv) > 1e-9L * (1.0L + fabsl(fv)))
                return NIL;
        }
        if (usable < 3) return NIL;
        if (qcoef < 0.0L)  // formal i*pi*x term (round 482 style)
            res = add(res, mul(mul(cst(cf * PI), X),
                               mk(Op::Sqrt, cst(-1.0L))));
        return res;
    }
    // (b) cf*asin/acos(sinh(L))/cosh(L)^(2n)
    if (facs.size() != 2) return NIL;
    Id uNode = NIL;
    bool isAcos = false, haveCosh = false;
    long double aL = 0, bL = 0;
    int n = 0;
    for (const Fac& fc : facs) {
        const Node fn = t[fc.id];
        if ((fn.op == Op::Asin || fn.op == Op::Acos) &&
            fc.e == 1.0L && uNode == NIL) {
            if (t[fn.a].op != Op::Sinh) return NIL;
            if (!linT<long double>(t[fn.a].a, aL, bL) ||
                aL == 0.0L)
                return NIL;
            uNode = fc.id;
            isAcos = fn.op == Op::Acos;
        }
    }
    if (uNode == NIL) return NIL;
    for (const Fac& fc : facs) {
        if (fc.id == uNode) continue;
        const Node fn = t[fc.id];
        if (fn.op != Op::Cosh || haveCosh) return NIL;
        if (fc.e != roundl(fc.e)) return NIL;
        const long long e = static_cast<long long>(roundl(fc.e));
        if (e >= 0 || (e & 1LL)) return NIL;
        n = static_cast<int>(-e / 2);
        if (n < 1 || n > 6) return NIL;
        long double a2, b2;
        if (!linT<long double>(fn.a, a2, b2)) return NIL;
        if (fabsl(a2 - aL) > 1e-9L * (1.0L + fabsl(aL)) ||
            fabsl(b2 - bL) > 1e-9L * (1.0L + fabsl(bL)))
            return NIL;
        haveCosh = true;
    }
    if (!haveCosh) return NIL;
    const Id Lnode = linNodeT<long double>(aL, bL);
    const Id sinhNode = mk(Op::Sinh, Lnode);
    const Id coshNode = mk(Op::Cosh, Lnode);
    const Id asinNode = mk(Op::Asin, sinhNode);
    const Id wNode = mk(Op::Sqrt, sub(cst(1.0L), ipw(sinhNode, 2)));
    const Id asinW = mk(Op::Asin, dv(wNode, cst(sqrtl(2.0L))));
    // g_k for G(s) = sum_k g_k*s/(1+s^2)^(k+1/2), k = 0..n-1
    std::vector<long double> g{1.0L};
    for (int m = 2; m <= n; ++m) {
        const long double r =
            (2.0L * m - 2.0L) / (2.0L * m - 1.0L);
        for (long double& v : g) v *= r;
        g.push_back(1.0L / (2.0L * m - 1.0L));
    }
    Id gSum = NIL;   // G(sinh(L))
    for (int k = 0; k < n; ++k)
        gSum = plus(gSum, mul(cst(g[static_cast<std::size_t>(k)]),
                              dv(sinhNode, ipw(coshNode, 2 * k + 1))));
    Id jSum = NIL;   // sum_k g_k*J_k(w)
    for (int k = 0; k < n; ++k) {
        // J_k coefficients by the recurrence in the header.
        std::vector<long double> h;
        long double hA = 1.0L;
        for (int m = 1; m <= k; ++m) {
            const long double r =
                (2.0L * m - 2.0L) / ((2.0L * m - 1.0L) * 2.0L);
            for (long double& v : h) v *= r;
            hA *= r;
            while (static_cast<int>(h.size()) < m) h.push_back(0.0L);
            h[static_cast<std::size_t>(m - 1)] +=
                1.0L / ((2.0L * m - 1.0L) * 2.0L);
        }
        Id jk = mul(cst(hA), asinW);
        for (std::size_t j = 0; j < h.size(); ++j)
            jk = plus(jk, mul(cst(h[j]),
                              dv(wNode, ipw(coshNode,
                                            2 * static_cast<int>(j) + 1))));
        jSum = plus(jSum,
                    mul(cst(g[static_cast<std::size_t>(k)]), jk));
    }
    Id inner = plus(mul(asinNode, gSum), jSum);
    if (isAcos) {
        // (pi/2)*int sech^(2n)(L) dL, t = tanh(L) polynomial
        const Id tanhNode = mk(Op::Tanh, Lnode);
        Id poly = NIL;
        long double binom = 1.0L;
        for (int j = 0; j < n; ++j) {
            if (j > 0)
                binom = binom * (n - j) / j;
            const long double coef =
                binom * ((j & 1) ? -1.0L : 1.0L) / (2.0L * j + 1.0L);
            poly = plus(poly, mul(cst(coef), ipw(tanhNode, 2 * j + 1)));
        }
        inner = sub(mul(cst(PI / 2.0L), poly), inner);
    }
    Id res = mul(cst(cf / aL), inner);
    // Gate in the real region |sinh(L)| < 1.
    const Id dF = diff(res);
    int usable = 0;
    for (long double lt : {-0.71L, -0.33L, 0.19L, 0.57L}) {
        const long double xt = (lt - bL) / aL;
        const long double fv = evalAtL(i, xt);
        const long double dvv = evalAtL(dF, xt);
        if (!std::isfinite(fv) || !std::isfinite(dvv)) continue;
        ++usable;
        if (fabsl(dvv - fv) > 1e-9L * (1.0L + fabsl(fv)))
            return NIL;
    }
    if (usable < 3) return NIL;
    return res;
}

// Round 488 (heavy pass, item 2, part 22): binomial differential
// in hypergeometric form, the non-elementary remainder of the
// Chebyshev family (round 471 owns the elementary cases):
//   (a) cf*exp(m*x+d)*(a+B*exp(n*x))^p, m != 0,
//   (b) cf*x^m*(a+b*x^n)^p, m integer != -1, n >= 1 integer,
// p non-integer, |p| <= 10, a*b*n != 0.  With mu = m/n in (a)
// and mu = (m+1)/n in (b),
//   F = Re[C * g(x) * 2F1(-p, mu; mu+1; z(x))],
// g = exp(m*x), z = -B*exp(n*x)/a, C = cf*exp(d)*|a|^p*e^(i*phi)/m
// in (a); g = x^(m+1), z = -b*x^n/a, C = cf*|a|^p*e^(i*phi)/(m+1)
// in (b).  The phase phi is chosen per region of sign(w),
// w = a+B*exp(n*x) resp. a+b*x^n, so that Re[C*(w/a)^p] equals
// the engine's real w^p (signed odd-denominator root): where
// w/a > 0 the factor (1-z)^p is real and phi is 0 or pi; where
// w/a < 0, z > 1 sits on the 2F1 cut, (1-z)^p continues with
// arg +pi (kernel convention: limit from below), and phi drops
// by pi*p.  When w changes sign and p = r/s with s odd (real
// root on both sides), the two phases are joined by a piecewise
// node with a continuity shift at each root of w (Gauss sum
// at z = 1, which the kernel itself refuses); for
// s even or irrational p the real domain is w >= 0 only and the
// single w > 0 phase is used.  Acceptance is gated by a sampled
// derivative check like round 486.  Domain/branch: as above;
// F itself is not evaluated exactly at a root of w (z = 1).
inline Id Engine::binomialHyp2F1Antider(Id i) {
    const long double PI = std::numbers::pi_v<long double>;
    long double cf = 1, mExp = 0, dExp = 0, mAlg = 0;
    long double ba = 0, bb = 0, bn = 0, bp = 0;
    bool haveBinom = false, binomExp = false, hasExp = false;
    auto isInt = [](long double v) {
        return fabsl(v - roundl(v)) <= 1e-12L * (1.0L + fabsl(v));
    };
    std::function<bool(Id, long double&, long double&, long double&, int)>
        expTerm = [&](Id f, long double& coeff, long double& n,
                      long double& e0, int depth) -> bool {
        if (depth > 20) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(v) || v == 0.0L) return false;
            coeff *= v;
            return true;
        }
        switch (fn.op) {
            case Op::Neg:
                coeff = -coeff;
                return expTerm(fn.a, coeff, n, e0, depth + 1);
            case Op::Mul:
                return expTerm(fn.a, coeff, n, e0, depth + 1) &&
                       expTerm(fn.b, coeff, n, e0, depth + 1);
            case Op::Div: {
                long double c2 = 1, n2 = 0, e2 = 0;
                if (!expTerm(fn.a, coeff, n, e0, depth + 1) ||
                    !expTerm(fn.b, c2, n2, e2, depth + 1) || c2 == 0.0L)
                    return false;
                coeff /= c2; n -= n2; e0 -= e2;
                return true;
            }
            case Op::Exp: {
                long double a1, b1;
                if (!linT<long double>(fn.a, a1, b1)) return false;
                n += a1; e0 += b1;
                return true;
            }
            case Op::Pow: {
                if (t[fn.a].hasX || t[fn.a].op != Op::Const ||
                    t[fn.a].v <= 0.0L) return false;
                long double a1, b1;
                if (!linT<long double>(fn.b, a1, b1)) return false;
                const long double lc = logl(t[fn.a].v);
                n += lc * a1; e0 += lc * b1;
                return true;
            }
            default: return false;
        }
    };
    std::function<bool(Id, int)> hasExpNode = [&](Id f, int depth) -> bool {
        if (depth > 30 || !t[f].hasX) return false;
        const Node fn = t[f];
        if (fn.op == Op::Exp) return true;
        if (fn.op == Op::Pow && !t[fn.a].hasX &&
            t[fn.a].op == Op::Const) return true;
        if (hasExpNode(fn.a, depth + 1)) return true;
        return (fn.op == Op::Add || fn.op == Op::Sub ||
                fn.op == Op::Mul || fn.op == Op::Div ||
                fn.op == Op::Pow) && hasExpNode(fn.b, depth + 1);
    };
    auto parseBase = [&](Id node) -> bool {
        const Node nd = t[node];
        if (nd.op != Op::Add && nd.op != Op::Sub) return false;
        if (hasExpNode(node, 0)) {
            long double a = 0, B = 0, n = 0;
            bool haveA = false, haveB = false;
            const Id sides[2] = {nd.a, nd.b};
            for (int s = 0; s < 2; ++s) {
                const long double sign =
                    (s == 1 && nd.op == Op::Sub) ? -1.0L : 1.0L;
                if (!t[sides[s]].hasX) {
                    if (haveA) return false;
                    const long double v = evalAtL(sides[s], 0.37L);
                    if (!std::isfinite(v)) return false;
                    a = sign * v; haveA = true;
                } else {
                    if (haveB) return false;
                    long double coeff = sign, nn = 0, e0 = 0;
                    if (!expTerm(sides[s], coeff, nn, e0, 0) ||
                        nn == 0.0L) return false;
                    B = coeff * expl(e0); n = nn; haveB = true;
                }
            }
            if (!haveA || !haveB || a == 0.0L || B == 0.0L ||
                !std::isfinite(B)) return false;
            ba = a; bb = B; bn = n; binomExp = true;
            return true;
        }
        std::vector<long double> co;
        if (!polyCoefT<long double>(node, co)) return false;
        while (co.size() > 1 && co.back() == 0.0L) co.pop_back();
        if (co.size() < 2 || co[0] == 0.0L) return false;
        int nz = 0, deg = -1;
        for (int k = 1; k < static_cast<int>(co.size()); ++k)
            if (co[static_cast<std::size_t>(k)] != 0.0L) { ++nz; deg = k; }
        if (nz != 1 || deg < 1 || deg > 12) return false;
        ba = co[0];
        bb = co[static_cast<std::size_t>(deg)];
        bn = static_cast<long double>(deg);
        binomExp = false;
        return true;
    };
    std::function<bool(Id, long double, int)> collect =
        [&](Id f, long double e, int depth) -> bool {
        if (depth > 40 || fabsl(e) > 40.0L) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(v) || v == 0.0L) return false;
            if (v > 0.0L) cf *= powl(v, e);
            else if (isInt(e)) cf *= powl(v, roundl(e));
            else return false;
            return std::isfinite(cf) && cf != 0.0L;
        }
        switch (fn.op) {
            case Op::Neg:
                if (!isInt(e)) return false;
                if (static_cast<long long>(roundl(e)) & 1LL) cf = -cf;
                return collect(fn.a, e, depth + 1);
            case Op::Mul:
                return collect(fn.a, e, depth + 1) &&
                       collect(fn.b, e, depth + 1);
            case Op::Div:
                return collect(fn.a, e, depth + 1) &&
                       collect(fn.b, -e, depth + 1);
            case Op::PowI:
                return collect(fn.a, e * fn.n, depth + 1);
            case Op::Sqrt: return collect(fn.a, e / 2.0L, depth + 1);
            case Op::Cbrt: return collect(fn.a, e / 3.0L, depth + 1);
            case Op::Var: mAlg += e; return true;
            case Op::Exp: {
                long double a1, b1;
                if (!linT<long double>(fn.a, a1, b1)) return false;
                hasExp = true;
                mExp += e * a1; dExp += e * b1;
                return true;
            }
            case Op::Pow: {
                if (!t[fn.b].hasX && t[fn.b].op == Op::Const)
                    return collect(fn.a, e * t[fn.b].v, depth + 1);
                if (!t[fn.a].hasX && t[fn.a].op == Op::Const &&
                    t[fn.a].v > 0.0L) {
                    long double a1, b1;
                    if (!linT<long double>(fn.b, a1, b1)) return false;
                    const long double lc = logl(t[fn.a].v);
                    hasExp = true;
                    mExp += e * lc * a1; dExp += e * lc * b1;
                    return true;
                }
                return false;
            }
            case Op::Add: case Op::Sub: {
                if (haveBinom || isInt(e) || fabsl(e) > 10.0L)
                    return false;
                if (!parseBase(f)) return false;
                haveBinom = true; bp = e;
                return true;
            }
            case Op::Sinh: case Op::Cosh: {
                // Round 493 (heavy pass, item 2, part 27):
                // sinh(L)^p resp. cosh(L)^p, L = a*x+b affine,
                // p non-integer, rewritten as the exp binomial
                //   2^-p * exp(-p*L) * (exp(2L) -/+ 1)^p
                // (minus for sinh, plus for cosh), i.e. case (a)
                // with ba = -/+1, bb = exp(2b), bn = 2a and the
                // exp factor mExp -= p*a, dExp -= p*b.  Here
                // mu = -p/2 (plus any extra exp factor), so for
                // the pure family no Chebyshev case applies when
                // p is non-integer: the 2F1 form is the genuine
                // (elliptic) answer, e.g. sqrt(sinh(2x)).  Branch
                // phases / piecewise joining at the root of
                // exp(2L)-1 (sinh with odd-denominator p, real
                // root on both sides) are exactly case (a)'s.
                if (haveBinom || isInt(e) || fabsl(e) > 10.0L)
                    return false;
                long double a1, b1;
                if (!linT<long double>(fn.a, a1, b1) ||
                    a1 == 0.0L || fabsl(b1) > 300.0L)
                    return false;
                const long double bbv = expl(2.0L * b1);
                if (!std::isfinite(bbv) || bbv == 0.0L) return false;
                cf *= powl(2.0L, -e);
                hasExp = true;
                mExp -= e * a1; dExp -= e * b1;
                ba = fn.op == Op::Sinh ? -1.0L : 1.0L;
                bb = bbv; bn = 2.0L * a1; bp = e;
                haveBinom = true; binomExp = true;
                return std::isfinite(cf) && cf != 0.0L;
            }
            default: return false;
        }
    };
    if (!collect(i, 1.0L, 0) || !haveBinom || cf == 0.0L ||
        !std::isfinite(cf)) return NIL;
    long double mu;
    if (binomExp) {
        if (mAlg != 0.0L || mExp == 0.0L) return NIL;
        mu = mExp / bn;
    } else {
        if (hasExp || !isInt(mAlg)) return NIL;
        const long long m = static_cast<long long>(roundl(mAlg));
        if (m == -1 || m < -12 || m > 12) return NIL;
        mu = (mAlg + 1.0L) / bn;
    }
    if (fabsl(mu) > 50.0L) return NIL;
    const long double cpar = mu + 1.0L;
    if (isInt(cpar) && cpar <= 0.0L) return NIL;
    // p = r/s in lowest terms (s odd: real root both sides)
    long long pr = 0, ps = 0;
    for (int q = 1; q <= 36 && ps == 0; ++q) {
        const long double pp = roundl(bp * q);
        if (fabsl(bp - pp / q) <= 1e-12L * (1.0L + fabsl(bp))) {
            pr = static_cast<long long>(pp); ps = q;
            const long long g = std::gcd(pr < 0 ? -pr : pr, ps);
            if (g > 1) { pr /= g; ps /= g; }
        }
    }
    const bool sOdd = ps > 0 && (ps & 1LL);
    // Anti-shadowing: elementary subfamilies keep their leaner
    // forms from the switch rules below (sqrt of linear/quadratic
    // or odd*quartic, u = a+b*x for n = 1, u = exp(x) rational
    // when m/n is an integer).
    if (!binomExp && (bn == 1.0L || (ps == 2 && bn <= 2.0L) ||
                      (ps == 2 && bn == 4.0L &&
                       (static_cast<long long>(roundl(mAlg)) & 1LL))))
        return NIL;
    if (binomExp && isInt(mu)) return NIL;
    const long double sgnNeg = (sOdd && (pr & 1LL)) ? -1.0L : 1.0L;
    const long double phiPos = ba > 0.0L ? 0.0L : -PI * bp;
    const long double phiNeg = ba < 0.0L
        ? (sgnNeg < 0.0L ? PI : 0.0L)
        : (sgnNeg < 0.0L ? PI : 0.0L) - PI * bp;
    auto wAt = [&](long double x) {
        return binomExp ? ba + bb * expl(bn * x)
                        : ba + bb * powl(x, bn);
    };
    const std::array<long double, 6> hp{-bp, 0, mu, 0, cpar, 0};
    auto buildPiece = [&](long double phi) -> Id {
        const long double C = binomExp
            ? cf * expl(dExp) * powl(fabsl(ba), bp) / mExp
            : cf * powl(fabsl(ba), bp) / (mAlg + 1.0L);
        const Id zr = binomExp
            ? mul(cst(-bb / ba), mk(Op::Exp, mul(cst(bn), X)))
            : mul(cst(-bb / ba), ipw(X, static_cast<int>(bn)));
        const Id hre = hypNode(hp, zr, cst(0), 1);
        const Id him = hypNode(hp, zr, cst(0), 2);
        const Id combo = sub(mul(cst(C * cosl(phi)), hre),
                             mul(cst(C * sinl(phi)), him));
        if (binomExp)
            return mul(mk(Op::Exp, mul(cst(mExp), X)), combo);
        const int mp1 = static_cast<int>(roundl(mAlg)) + 1;
        const Id g = mp1 >= 0 ? ipw(X, mp1)
                              : dv(cst(1), ipw(X, -mp1));
        return mul(g, combo);
    };
    std::vector<long double> roots;
    if (binomExp) {
        if (-ba / bb > 0.0L) roots.push_back(logl(-ba / bb) / bn);
    } else {
        const long double ratio = -ba / bb;
        const int n = static_cast<int>(bn);
        if (n & 1) {
            roots.push_back((ratio < 0.0L ? -1.0L : 1.0L) *
                            powl(fabsl(ratio), 1.0L / bn));
        } else if (ratio > 0.0L) {
            const long double r = powl(ratio, 1.0L / bn);
            roots.push_back(-r); roots.push_back(r);
        }
    }
    Id res;
    if (roots.empty()) {
        res = buildPiece(wAt(0.37L) > 0.0L ? phiPos : phiNeg);
    } else if (!sOdd) {
        res = buildPiece(phiPos);  // real domain w >= 0 only
    } else {
        if (bp <= -1.0L) return NIL;  // non-integrable root
        const std::size_t np = roots.size() + 1;
        std::vector<Id> pieces;
        std::vector<long double> piecesPhi;
        for (std::size_t k = 0; k < np; ++k) {
            const long double sample = k == 0 ? roots[0] - 0.37L
                : k == np - 1 ? roots.back() + 0.37L
                : 0.5L * (roots[k - 1] + roots[k]);
            const long double piecePhi =
                wAt(sample) > 0.0L ? phiPos : phiNeg;
            Id piece = buildPiece(piecePhi);
            if (k > 0) {
                // continuity shift at roots[k-1] from the Gauss
                // sum 2F1(-p,mu;mu+1;1) =
                // Gamma(mu+1)Gamma(p+1)/Gamma(mu+p+1) (p > -1),
                // the same real limit from both sides; the
                // kernel itself refuses z = 1.
                const long double root = roots[k - 1];
                const long double h1 =
                    tgammal(mu + 1.0L) * tgammal(bp + 1.0L) /
                    tgammal(mu + bp + 1.0L);
                const long double gRoot = binomExp
                    ? expl(mExp * root)
                    : powl(root, mAlg + 1.0L);
                const long double cBase = binomExp
                    ? cf * expl(dExp) * powl(fabsl(ba), bp) / mExp
                    : cf * powl(fabsl(ba), bp) / (mAlg + 1.0L);
                const long double shift =
                    cBase * gRoot * h1 *
                    (cosl(piecesPhi.back()) - cosl(piecePhi));
                if (!std::isfinite(shift)) return NIL;
                piece = add(piece, cst(shift));
            }
            pieces.push_back(piece);
            piecesPhi.push_back(piecePhi);
        }
        res = pieces.back();
        for (std::size_t k = np - 1; k-- > 0;)
            res = piecewiseNode(pieces[k], cst(roots[k]), res);
    }
    // Sampled derivative gate (round 486 pattern).
    const Id dF = diff(res);
    std::vector<long double> ptsX = {-2.83L, -1.91L, -1.37L, -0.71L,
                                     -0.37L, -0.13L, 0.13L, 0.37L,
                                     0.71L, 1.37L, 2.11L, 2.83L};
    for (long double r : roots) {
        ptsX.push_back(r - 0.23L); ptsX.push_back(r + 0.23L);
        ptsX.push_back(r - 0.61L); ptsX.push_back(r + 0.61L);
    }
    std::vector<std::pair<long double, long double>> pts;
    for (long double xt : ptsX) {
        const long double fv = evalAtL(i, xt);
        const long double dv = evalAtL(dF, xt);
        if (std::isfinite(fv) && std::isfinite(dv))
            pts.emplace_back(fv, dv);
    }
    if (pts.size() < 4) return NIL;
    std::vector<long double> mags;
    for (auto& p : pts) mags.push_back(fabsl(p.first));
    std::sort(mags.begin(), mags.end());
    const long double med = mags[mags.size() / 2];
    int ok = 0;
    for (auto& p : pts) {
        if (fabsl(p.first) > 100.0L * std::max(1.0L, med)) continue;
        if (fabsl(p.second - p.first) > 1e-7L * (1.0L + fabsl(p.first)))
            return NIL;
        ++ok;
    }
    if (ok < 4) return NIL;
    return res;
}



// Round 494 (heavy pass, item 2, part 28): two-binomial family
//   cf * x^m * (a1 + b1*x^n)^p * (a2 + b2*x^n)^q,
// n even, 2 <= n <= 12, a1, a2 > 0, b1, b2 != 0 with distinct
// ratios b1/a1 != b2/a2 (proportional bases merge into the
// single-binomial 2F1 family of round 488), |p|, |q| <= 10 with
// at least one non-integer (both integer is rational, handled
// earlier), m > -1, |m| <= 12.  Appell F1 form:
//   F = cf * a1^p * a2^q * x^(m+1)/(m+1)
//       * F1((m+1)/n; -p, -q; (m+1)/n + 1;
//            -b1*x^n/a1, -b2*x^n/a2),
// the c = a+1 slice of the Op::AppellF1 node.  This is the shape
// of the last Timofeev line, (x^4+1)^(3/4)/(x^4+2)^2 (m = 0,
// n = 4, p = 3/4, q = -2); no Chebyshev/elementary case covers
// two distinct binomials in general.  Domain/branch: n even
// keeps x^n >= 0, so with a1, a2 > 0 each base has the sign of
// b_i at large |x|; b_i < 0 is accepted only when p_i is
// non-integer with even-denominator (or irrational) exponent,
// where the integrand itself is non-real past the base root
// and the F1 arguments reach 1 exactly there (NaN beyond,
// matching).  Integer / odd-denominator exponents with b_i < 0
// (real integrand past the root) and odd n stay open.
// Sampled derivative gate, incl. a domain check: a finite
// integrand value with a non-finite derivative rejects.
inline Id Engine::appellBinomAntider(Id i) {
    long double cf = 1, mAlg = 0;
    struct Bin { long double a, b, p; int n; };
    std::vector<Bin> bins;
    auto isInt = [](long double v) {
        return fabsl(v - roundl(v)) <= 1e-12L * (1.0L + fabsl(v));
    };
    // p = r/s in lowest terms (s <= 36); s = 0 if not rational
    auto ratDen = [](long double p) {
        for (int q = 1; q <= 36; ++q) {
            const long double pp = roundl(p * q);
            if (fabsl(p - pp / q) <= 1e-12L * (1.0L + fabsl(p))) {
                const long long r = static_cast<long long>(pp);
                const long long g = std::gcd(r < 0 ? -r : r,
                                             static_cast<long long>(q));
                return static_cast<int>(q / g);
            }
        }
        return 0;
    };
    std::function<bool(Id, long double, int)> collect =
        [&](Id f, long double e, int depth) -> bool {
        if (depth > 40 || fabsl(e) > 40.0L) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(v) || v == 0.0L) return false;
            if (v > 0.0L) cf *= powl(v, e);
            else if (isInt(e)) cf *= powl(v, roundl(e));
            else return false;
            return std::isfinite(cf) && cf != 0.0L;
        }
        switch (fn.op) {
            case Op::Neg:
                if (!isInt(e)) return false;
                if (static_cast<long long>(roundl(e)) & 1LL) cf = -cf;
                return collect(fn.a, e, depth + 1);
            case Op::Mul:
                return collect(fn.a, e, depth + 1) &&
                       collect(fn.b, e, depth + 1);
            case Op::Div:
                return collect(fn.a, e, depth + 1) &&
                       collect(fn.b, -e, depth + 1);
            case Op::PowI:
                return collect(fn.a, e * fn.n, depth + 1);
            case Op::Sqrt: return collect(fn.a, e / 2.0L, depth + 1);
            case Op::Cbrt: return collect(fn.a, e / 3.0L, depth + 1);
            case Op::Var: mAlg += e; return true;
            case Op::Pow: {
                if (!t[fn.b].hasX && t[fn.b].op == Op::Const)
                    return collect(fn.a, e * t[fn.b].v, depth + 1);
                return false;
            }
            case Op::Add: case Op::Sub: {
                if (bins.size() >= 2 || e == 0.0L ||
                    fabsl(e) > 10.0L) return false;
                std::vector<long double> co;
                if (!polyCoefT<long double>(f, co)) return false;
                while (co.size() > 1 && co.back() == 0.0L) co.pop_back();
                if (co.size() < 2 || co[0] <= 0.0L) return false;
                int nz = 0, deg = -1;
                for (int k = 1; k < static_cast<int>(co.size()); ++k)
                    if (co[static_cast<std::size_t>(k)] != 0.0L) {
                        ++nz; deg = k;
                    }
                if (nz != 1 || deg < 2 || deg > 12 || (deg & 1))
                    return false;
                bins.push_back({co[0],
                                co[static_cast<std::size_t>(deg)],
                                e, deg});
                return true;
            }
            default: return false;
        }
    };
    if (!collect(i, 1.0L, 0) || bins.size() != 2 ||
        cf == 0.0L || !std::isfinite(cf)) return NIL;
    if (bins[0].n != bins[1].n) return NIL;
    const int n = bins[0].n;
    // Proportional bases merge: (a2+b2 x^n) = k (a1+b1 x^n),
    // k > 0 since a1, a2 > 0 -- single binomial, not this rule.
    if (fabsl(bins[0].b / bins[0].a - bins[1].b / bins[1].a) <=
        1e-12L * (1.0L + fabsl(bins[0].b / bins[0].a)))
        return NIL;
    if (isInt(bins[0].p) && isInt(bins[1].p)) return NIL;
    for (const Bin& bn : bins) {
        if (bn.b < 0.0L) {
            const int s = ratDen(bn.p);
            if (isInt(bn.p) || (s > 0 && (s & 1))) return NIL;
        }
    }
    if (mAlg <= -1.0L || fabsl(mAlg) > 12.0L) return NIL;
    const long double apar = (mAlg + 1.0L) / n;
    const long double C = cf * powl(bins[0].a, bins[0].p) *
                          powl(bins[1].a, bins[1].p) / (mAlg + 1.0L);
    if (!std::isfinite(C) || C == 0.0L) return NIL;
    const Id xn = ipw(X, n);
    const Id u = mul(cst(-bins[0].b / bins[0].a), xn);
    const Id v = mul(cst(-bins[1].b / bins[1].a), xn);
    const std::array<long double, 4> ap{apar, -bins[0].p,
                                        -bins[1].p, apar + 1.0L};
    const Id g = isInt(mAlg)
        ? ipw(X, static_cast<int>(roundl(mAlg)) + 1)
        : mk(Op::Pow, X, cst(mAlg + 1.0L));
    const Id res = mul(cst(C), mul(g, appellNode(ap, u, v)));
    // Sampled derivative gate (round 488 pattern) + domain check.
    const Id dF = diff(res);
    const std::vector<long double> ptsX = {
        -2.83L, -1.91L, -1.37L, -0.71L, -0.37L, -0.13L,
        0.13L, 0.37L, 0.71L, 1.37L, 2.11L, 2.83L};
    std::vector<std::pair<long double, long double>> pts;
    std::vector<long double> mags;
    for (long double xt : ptsX) {
        const long double fv = evalAtL(i, xt);
        if (!std::isfinite(fv)) continue;
        mags.push_back(fabsl(fv));
        pts.emplace_back(fv, evalAtL(dF, xt));
    }
    if (pts.size() < 4) return NIL;
    std::sort(mags.begin(), mags.end());
    const long double med = mags[mags.size() / 2];
    int ok = 0;
    for (auto& p : pts) {
        if (fabsl(p.first) > 100.0L * std::max(1.0L, med)) continue;
        if (!std::isfinite(p.second)) return NIL;
        if (fabsl(p.second - p.first) >
            1e-9L * (1.0L + fabsl(p.first))) return NIL;
        ++ok;
    }
    if (ok < 4) return NIL;
    return res;
}

// Round 493 (heavy pass, item 2, part 27), second family:
//   R(sinh L, cosh L, tanh L, sinh 2L, cosh 2L, tanh 2L, exp(kL))
//     * sinh(2L)^(n/2)   resp. cosh(2L)^(n/2),
// L = a*x+b affine, n odd, |n| <= 7, R rational.  With w = e^L
// the rest is a rational function R(w); the integral reduces
// elementarily exactly when R is odd in w: writing R(w) = w*S(w^2)
// and u = w^2 = e^(2L),
//   int = 2^(-n/2)/(2a) * int S(u) (u^2 -/+ 1)^(n/2)
//                          u^(-(n+1)/2) du
// (minus for sinh, plus for cosh), a rational-times-sqrt-quadratic
// dummy integral.  This is the shape of the Timofeev line
// (tanh x - cosh 2x)*cosh x/((sinh 2x + sinh^2 x)*sqrt(sinh 2x))
// (L = x, n = -1); the pure sqrt(sinh(2x)) has R = 1 (even) and
// stays with the 2F1 family above -- genuinely elliptic there,
// elementary here only through the odd rational factor.
// Domain/branch: where the integrand is real (sinh(2L) > 0 for
// the sinh form; cosh needs none) and R's denominator nonzero;
// dummy result substituted back u = e^(2L) > 0, so the dummy
// sqrt(u^2-1) branch is the real one.  Sampled derivative gate.
inline Id Engine::hypRatHalfPowAntider(Id i, int depth) {
    using Poly = std::vector<long double>;
    struct Rat { Poly n, d; };
    auto trim = [](Poly& q) {
        long double mx = 0;
        for (long double v : q) mx = std::max(mx, fabsl(v));
        while (q.size() > 1 &&
               fabsl(q.back()) <= 1e-13L * (1.0L + mx))
            q.pop_back();
    };
    std::function<Poly(const Poly&, const Poly&, long double)> padd =
        [&](const Poly& u, const Poly& v, long double sg) {
            Poly r(std::max(u.size(), v.size()), 0.0L);
            for (std::size_t k = 0; k < u.size(); ++k) r[k] += u[k];
            for (std::size_t k = 0; k < v.size(); ++k) r[k] += sg * v[k];
            trim(r);
            return r;
        };
    std::function<Poly(const Poly&, const Poly&)> pmul =
        [&](const Poly& u, const Poly& v) {
            Poly r(u.size() + v.size() - 1, 0.0L);
            for (std::size_t a = 0; a < u.size(); ++a)
                for (std::size_t b = 0; b < v.size(); ++b)
                    r[a + b] += u[a] * v[b];
            trim(r);
            return r;
        };
    auto ratOk = [](const Rat& r) {
        return r.n.size() <= 40 && r.d.size() <= 40 &&
               !(r.d.size() == 1 && r.d[0] == 0.0L);
    };
    // tree -> rational function in w = e^L, L = aL*x+bL
    std::function<std::optional<Rat>(Id, long double, long double, int)>
        toRat = [&](Id f, long double aL, long double bL,
                    int dep) -> std::optional<Rat> {
        if (dep > 40) return std::nullopt;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(v)) return std::nullopt;
            return Rat{{v}, {1.0L}};
        }
        switch (fn.op) {
            case Op::Neg: {
                auto r = toRat(fn.a, aL, bL, dep + 1);
                if (!r) return std::nullopt;
                for (long double& v : r->n) v = -v;
                return r;
            }
            case Op::Add: case Op::Sub: {
                auto u = toRat(fn.a, aL, bL, dep + 1);
                auto v = toRat(fn.b, aL, bL, dep + 1);
                if (!u || !v) return std::nullopt;
                Rat r{padd(pmul(u->n, v->d), pmul(v->n, u->d),
                           fn.op == Op::Add ? 1.0L : -1.0L),
                      pmul(u->d, v->d)};
                if (!ratOk(r)) return std::nullopt;
                return r;
            }
            case Op::Mul: case Op::Div: {
                auto u = toRat(fn.a, aL, bL, dep + 1);
                auto v = toRat(fn.b, aL, bL, dep + 1);
                if (!u || !v) return std::nullopt;
                Rat r = fn.op == Op::Mul
                    ? Rat{pmul(u->n, v->n), pmul(u->d, v->d)}
                    : Rat{pmul(u->n, v->d), pmul(u->d, v->n)};
                if (!ratOk(r)) return std::nullopt;
                return r;
            }
            case Op::PowI: case Op::Pow: {
                long double ev;
                if (fn.op == Op::PowI) ev = fn.n;
                else if (!t[fn.b].hasX && t[fn.b].op == Op::Const)
                    ev = t[fn.b].v;
                else return std::nullopt;
                if (fabsl(ev - roundl(ev)) > 1e-12L ||
                    fabsl(ev) > 12.0L) return std::nullopt;
                auto u = toRat(fn.a, aL, bL, dep + 1);
                if (!u) return std::nullopt;
                Rat r{{1.0L}, {1.0L}};
                const int m = static_cast<int>(roundl(fabsl(ev)));
                for (int k = 0; k < m; ++k) {
                    r.n = pmul(r.n, u->n);
                    r.d = pmul(r.d, u->d);
                    if (!ratOk(r)) return std::nullopt;
                }
                if (ev < 0) std::swap(r.n, r.d);
                return r;
            }
            case Op::Sinh: case Op::Cosh: case Op::Tanh: {
                long double a2, b2;
                if (!linT<long double>(fn.a, a2, b2) || aL == 0.0L)
                    return std::nullopt;
                const long double sc = a2 / aL;
                if (fabsl(b2 - sc * bL) >
                    1e-12L * (1.0L + fabsl(b2))) return std::nullopt;
                const int sgn = sc < 0 ? -1 : 1;
                const long double asc = fabsl(sc);
                Rat r;
                if (asc == 1.0L) {
                    if (fn.op == Op::Sinh) r = {{-1, 0, 1}, {0, 2}};
                    else if (fn.op == Op::Cosh) r = {{1, 0, 1}, {0, 2}};
                    else r = {{-1, 0, 1}, {1, 0, 1}};
                } else if (asc == 2.0L) {
                    if (fn.op == Op::Sinh) r = {{-1, 0, 0, 0, 1}, {0, 0, 2}};
                    else if (fn.op == Op::Cosh) r = {{1, 0, 0, 0, 1}, {0, 0, 2}};
                    else r = {{-1, 0, 0, 0, 1}, {1, 0, 0, 0, 1}};
                } else return std::nullopt;
                if (sgn < 0 && fn.op != Op::Cosh)
                    for (long double& v : r.n) v = -v;
                return r;
            }
            case Op::Exp: {
                long double a2, b2;
                if (!linT<long double>(fn.a, a2, b2) || aL == 0.0L)
                    return std::nullopt;
                const long double sc = a2 / aL;
                if (fabsl(sc - roundl(sc)) > 1e-12L ||
                    fabsl(sc) > 12.0L ||
                    fabsl(b2 - sc * bL) > 1e-12L * (1.0L + fabsl(b2)))
                    return std::nullopt;
                const int k = static_cast<int>(roundl(sc));
                Poly num(1, 1.0L), den(1, 1.0L);
                if (k > 0) { num.assign(static_cast<std::size_t>(k) + 1, 0.0L); num.back() = 1.0L; }
                if (k < 0) { den.assign(static_cast<std::size_t>(-k) + 1, 0.0L); den.back() = 1.0L; }
                return Rat{num, den};
            }
            default: return std::nullopt;
        }
    };
    // multiplicative factors with exponents
    std::vector<std::pair<Id, long double>> fac;
    long double sign = 1.0L;
    bool facOk = true;
    std::function<void(Id, long double, int)> coll =
        [&](Id f, long double e, int dep) {
            if (dep > 40 || fabsl(e) > 40.0L) { facOk = false; return; }
            const Node fn = t[f];
            if (!fn.hasX) { fac.push_back({f, e}); return; }
            switch (fn.op) {
                case Op::Mul:
                    coll(fn.a, e, dep + 1); coll(fn.b, e, dep + 1);
                    return;
                case Op::Div:
                    coll(fn.a, e, dep + 1); coll(fn.b, -e, dep + 1);
                    return;
                case Op::Neg:
                    if (fabsl(e - roundl(e)) > 1e-12L) { facOk = false; return; }
                    if (static_cast<long long>(roundl(e)) & 1LL) sign = -sign;
                    coll(fn.a, e, dep + 1);
                    return;
                case Op::PowI: coll(fn.a, e * fn.n, dep + 1); return;
                case Op::Sqrt: coll(fn.a, e / 2.0L, dep + 1); return;
                case Op::Pow:
                    if (!t[fn.b].hasX && t[fn.b].op == Op::Const) {
                        coll(fn.a, e * t[fn.b].v, dep + 1);
                        return;
                    }
                    fac.push_back({f, e});
                    return;
                default: fac.push_back({f, e}); return;
            }
        };
    coll(i, 1.0L, 0);
    if (!facOk || fac.size() > 24) return NIL;
    auto polyTree = [&](const Poly& q) {
        Id r = cst(0);
        for (std::size_t k = 0; k < q.size(); ++k) {
            if (q[k] == 0.0L) continue;
            r = add(r, mul(cst(q[k]), ipw(X, static_cast<int>(k))));
        }
        return r;
    };
    for (std::size_t ci = 0; ci < fac.size(); ++ci) {
        const Id cf0 = fac[ci].first;
        const long double e = fac[ci].second;
        const Node cn = t[cf0];
        if (cn.op != Op::Sinh && cn.op != Op::Cosh) continue;
        const long double n2 = 2.0L * e;
        if (fabsl(n2 - roundl(n2)) > 1e-12L) continue;
        const int nn = static_cast<int>(roundl(n2));
        if ((nn & 1) == 0 || nn < -7 || nn > 7) continue;
        long double aM, bM;
        if (!linT<long double>(cn.a, aM, bM) || aM == 0.0L) continue;
        const long double aL = aM / 2.0L, bL = bM / 2.0L;
        // rest as rational function in w = e^L
        Rat R{{sign}, {1.0L}};
        bool ok = true;
        for (std::size_t k = 0; k < fac.size() && ok; ++k) {
            if (k == ci) continue;
            const long double ek = fac[k].second;
            if (fabsl(ek - roundl(ek)) > 1e-12L ||
                fabsl(ek) > 12.0L) { ok = false; break; }
            auto u = toRat(fac[k].first, aL, bL, 0);
            if (!u) { ok = false; break; }
            const int m = static_cast<int>(roundl(fabsl(ek)));
            for (int j = 0; j < m; ++j) {
                if (ek > 0) { R.n = pmul(R.n, u->n); R.d = pmul(R.d, u->d); }
                else { R.n = pmul(R.n, u->d); R.d = pmul(R.d, u->n); }
                if (!ratOk(R)) { ok = false; break; }
            }
        }
        if (!ok) continue;
        trim(R.n); trim(R.d);
        auto parity = [](const Poly& q) {
            long double mx = 0;
            for (long double v : q) mx = std::max(mx, fabsl(v));
            if (mx == 0.0L) return 0;  // zero poly
            bool even = true, odd = true;
            for (std::size_t k = 0; k < q.size(); ++k) {
                if (fabsl(q[k]) <= 1e-12L * mx) continue;
                if (k & 1) even = false; else odd = false;
            }
            return even ? 2 : odd ? 1 : 0;
        };
        const int pn = parity(R.n), pd = parity(R.d);
        if (pn == 0 || pd == 0 || pn == pd) continue;  // R not odd
        Poly sN, sD;
        if (pn == 1) {  // P odd, Q even: S = P1/Q1
            for (std::size_t k = 1; k < R.n.size(); k += 2) sN.push_back(R.n[k]);
            for (std::size_t k = 0; k < R.d.size(); k += 2) sD.push_back(R.d[k]);
        } else {        // P even, Q odd: S = P1/(u*Q1)
            for (std::size_t k = 0; k < R.n.size(); k += 2) sN.push_back(R.n[k]);
            sD.push_back(0.0L);
            for (std::size_t k = 1; k < R.d.size(); k += 2) sD.push_back(R.d[k]);
        }
        if (sN.empty()) sN = {0.0L};
        if (sD.empty()) continue;
        const Id base = add(ipw(X, 2),
                            cst(cn.op == Op::Sinh ? -1.0L : 1.0L));
        Id rootF;
        if (nn > 0)
            rootF = mul(ipw(base, (nn - 1) / 2), mk(Op::Sqrt, base));
        else
            rootF = dv(cst(1),
                       mul(ipw(base, (-nn - 1) / 2), mk(Op::Sqrt, base)));
        Id dummy = dv(polyTree(sN), polyTree(sD));
        dummy = mul(dummy, rootF);
        const int uk = -(nn + 1) / 2;
        if (uk > 0) dummy = mul(dummy, ipw(X, uk));
        else if (uk < 0) dummy = dv(dummy, ipw(X, -uk));
        const long double scale = powl(2.0L, -e) / (2.0L * aL);
        dummy = mul(cst(scale), dummy);
        const Id G = antider(dummy, depth + 1);
        if (G == NIL) continue;
        const Id uNode = mk(Op::Exp, add(mul(cst(aM), X), cst(bM)));
        std::unordered_map<Id, Id> memo;
        const Id res = substX(G, uNode, memo);
        if (res == NIL) continue;
        // sampled derivative gate
        const Id dF = diff(res);
        int usable = 0;
        bool good = true;
        for (long double xt : {-2.83L, -1.91L, -1.37L, -0.71L,
                               -0.37L, -0.13L, 0.13L, 0.37L,
                               0.71L, 1.37L, 2.11L, 2.83L}) {
            const long double fv = evalAtL(i, xt);
            const long double dvv = evalAtL(dF, xt);
            if (!std::isfinite(fv) || !std::isfinite(dvv)) continue;
            ++usable;
            if (fabsl(dvv - fv) > 1e-7L * (1.0L + fabsl(fv))) {
                good = false; break;
            }
        }
        if (good && usable >= 3) return res;
    }
    return NIL;
}

// Round 477 (heavy pass, item 2 part 15): exact-derivative ansatz
// with polynomial coefficients, solved by linear system and
// accepted only on an exact coefficient residual.
// (a) cf*exp(c*x+d)*N(x)*Q(x)^p, Q quadratic, p half-integer
//     non-integer (|p| <= 7/2), N polynomial: F = cf*exp(c*x+d)*
//     A(x)*Q^(p+1) with N = Q*(c*A + A') + (p+1)*Q'*A. Covers
//     e^x*(1-x-x^2)/sqrt(1-x^2) = d/dx[e^x*sqrt(1-x^2)].
// (b) M(x,sin L,cos L)/h^2 (or /h), h = p(x)*sin L + q(x)*cos L
//     + r(x) with p or q non-constant, M a trig polynomial of
//     frequency <= 2 with polynomial coefficients: F = (A(x)*sin L
//     + B(x)*cos L + C(x))/h, numerator of F' matched in the
//     Fourier basis e^(ikL), k = -2..2. Covers
//     (2x+sin 2x)/(x*sin x+cos x)^2 and (x/(x*cos x-sin x))^2.
// Domain/branch: (a) where Q > 0 (the integrand's real domain);
// (b) where h != 0. No branch correction either way.
template <typename TT> inline Id Engine::exactDerivAnsatzAntiderT(Id i) {
    using Poly = std::vector<TT>;
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    auto ptrim2 = [](Poly& p) {
        while (p.size() > 1 && p.back() == TT(0)) p.pop_back();
    };
    auto pdeg = [&](const Poly& p) {
        int d = static_cast<int>(p.size()) - 1;
        while (d > 0 && p[static_cast<std::size_t>(d)] == TT(0)) --d;
        return d;
    };
    auto padd = [](const Poly& u, const Poly& v, TT s) {
        Poly r(std::max(u.size(), v.size()), TT(0));
        for (std::size_t k = 0; k < u.size(); ++k) r[k] += u[k];
        for (std::size_t k = 0; k < v.size(); ++k) r[k] += s * v[k];
        return r;
    };
    auto pmul = [](const Poly& u, const Poly& v) {
        if (u.empty() || v.empty()) return Poly{TT(0)};
        Poly r(u.size() + v.size() - 1, TT(0));
        for (std::size_t a = 0; a < u.size(); ++a)
            for (std::size_t b = 0; b < v.size(); ++b) r[a + b] += u[a] * v[b];
        return r;
    };
    auto pscale = [](Poly p, TT s) {
        for (TT& v : p) v *= s;
        return p;
    };
    auto pderiv = [](const Poly& p) {
        if (p.size() <= 1) return Poly{TT(0)};
        Poly r(p.size() - 1, TT(0));
        for (std::size_t k = 1; k < p.size(); ++k) r[k - 1] = TT(k) * p[k];
        return r;
    };
    // Gauss-Jordan, free variables = 0; returns solution only if
    // the residual against the original rows is ~0 vs scale.
    auto solveLin = [](std::vector<std::vector<TT>> rows, int nU,
                       TT scale, std::vector<TT>& sol) {
        const std::vector<std::vector<TT>> orig = rows;
        const int nR = static_cast<int>(rows.size());
        std::vector<int> where(static_cast<std::size_t>(nU), -1);
        int r0 = 0;
        for (int colI = 0; colI < nU && r0 < nR; ++colI) {
            int piv = -1;
            TT best = TT(0);
            for (int rr = r0; rr < nR; ++rr) {
                const TT v = std::abs(rows[static_cast<std::size_t>(rr)]
                                          [static_cast<std::size_t>(colI)]);
                if (v > best) { best = v; piv = rr; }
            }
            if (piv < 0 || best <= scale * TT(1e-13)) continue;
            std::swap(rows[static_cast<std::size_t>(piv)],
                      rows[static_cast<std::size_t>(r0)]);
            where[static_cast<std::size_t>(colI)] = r0;
            const TT pv = rows[static_cast<std::size_t>(r0)]
                              [static_cast<std::size_t>(colI)];
            for (int j = colI; j <= nU; ++j)
                rows[static_cast<std::size_t>(r0)][static_cast<std::size_t>(j)] /= pv;
            for (int rr = 0; rr < nR; ++rr) {
                if (rr == r0) continue;
                const TT f = rows[static_cast<std::size_t>(rr)]
                                 [static_cast<std::size_t>(colI)];
                if (f == TT(0)) continue;
                for (int j = colI; j <= nU; ++j)
                    rows[static_cast<std::size_t>(rr)][static_cast<std::size_t>(j)] -=
                        f * rows[static_cast<std::size_t>(r0)]
                                [static_cast<std::size_t>(j)];
            }
            ++r0;
        }
        sol.assign(static_cast<std::size_t>(nU), TT(0));
        for (int u = 0; u < nU; ++u)
            if (where[static_cast<std::size_t>(u)] >= 0)
                sol[static_cast<std::size_t>(u)] =
                    rows[static_cast<std::size_t>(where[static_cast<std::size_t>(u)])]
                        [static_cast<std::size_t>(nU)];
        TT worst = TT(0), maxSol = TT(0);
        for (const auto& row : orig) {
            TT acc = -row[static_cast<std::size_t>(nU)];
            for (int u = 0; u < nU; ++u)
                acc += row[static_cast<std::size_t>(u)] *
                       sol[static_cast<std::size_t>(u)];
            worst = std::max(worst, std::abs(acc));
        }
        for (TT v : sol) maxSol = std::max(maxSol, std::abs(v));
        return worst <= scale * TT(1e-10) &&
               maxSol <= TT(1e6) * (TT(1) + scale);
    };

    // ---- (a) exp(c*x+d) * N(x) * Q(x)^p, p half-integer ----
    {
        TT cf = TT(1), cExp = TT(0), dExp = TT(0), pExp = TT(0);
        bool hasExp = false, hasQ = false, ok = true;
        Poly N{TT(1)}, Q;
        std::function<bool(const Poly&, TT)> setQ =
            [&](const Poly& cand0, TT expo) -> bool {
            Poly cand = cand0;
            ptrim2(cand);
            if (cand.size() != 3 || cand[2] == TT(0)) return false;
            if (!hasQ) {
                const TT s0 = std::abs(cand[2]);
                Q = pscale(cand, TT(1) / s0);
                hasQ = true;
                cf *= std::pow(s0, expo);
                return true;
            }
            const TT s = cand[2] / Q[2];
            for (int k = 0; k < 3; ++k)
                if (std::abs(cand[static_cast<std::size_t>(k)] -
                             s * Q[static_cast<std::size_t>(k)]) >
                    TT(1e-12) * (TT(1) + std::abs(cand[static_cast<std::size_t>(k)])))
                    return false;
            const long double e2 = 2.0L * static_cast<long double>(expo);
            const bool half = fabsl(e2 - llroundl(e2)) <= 1e-12L &&
                              (llroundl(e2) & 1LL);
            if (half && s < TT(0)) return false;
            cf *= std::pow(s, expo);
            return true;
        };
        std::function<bool(Id, int)> collect =
            [&](Id f, int e) -> bool {
            if (e == 0) return true;
            if (e < -8 || e > 8) return false;
            const Node fn = t[f];
            switch (fn.op) {
                case Op::Const: {
                    const TT v = static_cast<TT>(fn.v);
                    if (v == TT(0)) return false;
                    cf *= std::pow(v, TT(e));
                    return true;
                }
                case Op::Neg:
                    if (e & 1) cf = -cf;
                    return collect(fn.a, e);
                case Op::Mul:
                    return collect(fn.a, e) && collect(fn.b, e);
                case Op::Div:
                    return collect(fn.a, e) && collect(fn.b, -e);
                case Op::PowI:
                    return collect(fn.a, e * fn.n);
                case Op::Exp: {
                    TT c1, d1;
                    if (!linT<TT>(fn.a, c1, d1)) return false;
                    hasExp = true;
                    cExp += TT(e) * c1;
                    dExp += TT(e) * d1;
                    return true;
                }
                case Op::Sqrt: {
                    Poly cand;
                    if (!polyCoefT<TT>(fn.a, cand)) return false;
                    if (!setQ(cand, TT(e) / TT(2))) return false;
                    pExp += TT(e) / TT(2);
                    return true;
                }
                case Op::Pow: {
                    if (t[fn.b].op == Op::Const) {
                        const TT r = static_cast<TT>(t[fn.b].v);
                        Poly cand;
                        if (!polyCoefT<TT>(fn.a, cand)) return false;
                        const long double r2 = 2.0L * static_cast<long double>(r);
                        const long long r2i = llroundl(r2);
                        if (fabsl(r2 - static_cast<long double>(r2i)) > 1e-12L)
                            return false;
                        if (r2i & 1LL) {  // half-integer power of Q
                            if (!setQ(cand, TT(e) * r)) return false;
                            pExp += TT(e) * r;
                            return true;
                        }
                        const int ei = e * static_cast<int>(r2i / 2);
                        if (ei < 0) return setQ(cand, TT(ei)) &&
                                            (pExp += TT(ei), true);
                        for (int j = 0; j < ei; ++j) N = pmul(N, cand);
                        return pdeg(N) <= 10;
                    }
                    if (t[fn.a].op != Op::Const) return false;
                    const TT base = static_cast<TT>(t[fn.a].v);
                    TT c1, d1;
                    if (base <= TT(0) || !linT<TT>(fn.b, c1, d1)) return false;
                    hasExp = true;
                    cExp += TT(e) * std::log(base) * c1;
                    dExp += TT(e) * std::log(base) * d1;
                    return true;
                }
                default: {
                    Poly P;
                    if (!polyCoefT<TT>(f, P)) return false;
                    ptrim2(P);
                    if (P.size() == 1) {
                        if (P[0] == TT(0)) return false;
                        cf *= std::pow(P[0], TT(e));
                        return true;
                    }
                    if (e > 0) {
                        if (e > 4) return false;
                        for (int j = 0; j < e; ++j) N = pmul(N, P);
                        return pdeg(N) <= 10;
                    }
                    // negative polynomial power: only as Q^e
                    if (!setQ(P, TT(e))) return false;
                    pExp += TT(e);
                    return true;
                }
            }
        };
        ok = collect(i, 1);
        const long double p2 = 2.0L * static_cast<long double>(pExp);
        const long long p2i = llroundl(p2);
        if (ok && hasExp && hasQ && cExp != TT(0) && cf != TT(0) &&
            std::isfinite(static_cast<double>(cf)) &&
            fabsl(p2 - static_cast<long double>(p2i)) <= 1e-12L &&
            (p2i & 1LL) && p2i >= -7 && p2i <= 7) {
            ptrim2(N);
            const int dn = pdeg(N);
            TT scale = TT(0);
            for (TT v : N) scale = std::max(scale, std::abs(v));
            if (scale > TT(0) && dn <= 10) {
                const int da = std::max(0, dn - 2);
                const int nU = da + 1;
                const Poly Qp = pderiv(Q);
                std::vector<Poly> cols(static_cast<std::size_t>(nU));
                int dmax = dn;
                for (int j = 0; j < nU; ++j) {
                    Poly Aj(static_cast<std::size_t>(j) + 1, TT(0));
                    Aj[static_cast<std::size_t>(j)] = TT(1);
                    Poly inner = padd(pscale(Aj, cExp), pderiv(Aj), TT(1));
                    cols[static_cast<std::size_t>(j)] =
                        padd(pmul(Q, inner),
                             pscale(pmul(Qp, Aj), pExp + TT(1)), TT(1));
                    dmax = std::max(dmax, pdeg(cols[static_cast<std::size_t>(j)]));
                }
                std::vector<std::vector<TT>> rows;
                for (int k = 0; k <= dmax; ++k) {
                    std::vector<TT> row(static_cast<std::size_t>(nU) + 1, TT(0));
                    for (int j = 0; j < nU; ++j) {
                        const Poly& cj = cols[static_cast<std::size_t>(j)];
                        if (k < static_cast<int>(cj.size()))
                            row[static_cast<std::size_t>(j)] =
                                cj[static_cast<std::size_t>(k)];
                    }
                    if (k < static_cast<int>(N.size()))
                        row[static_cast<std::size_t>(nU)] =
                            N[static_cast<std::size_t>(k)];
                    rows.push_back(std::move(row));
                }
                std::vector<TT> sol;
                if (solveLin(rows, nU, scale, sol)) {
                    const Id A = fromCoefT<TT>(sol, 0);
                    const Id Qn = fromCoefT<TT>(Q, 0);
                    const Id E = mk(Op::Exp,
                                    add(mul(C(cExp), X), C(dExp)));
                    const Id Qpow = mk(Op::Pow, Qn, C(pExp + TT(1)));
                    return mul(C(cf), mul(E, mul(A, Qpow)));
                }
            }
        }
    }

    // ---- (b) M(x,sin L,cos L) / h^2, h = p sin L + q cos L + r ----
    {
        // Fourier form: freq -> (re, im) polynomial coefficients.
        using Four = std::map<int, std::pair<Poly, Poly>>;
        auto fadd = [&](const Four& u, const Four& v, TT s) {
            Four r = u;
            for (auto& kv : v) {
                auto& dst = r[kv.first];
                if (dst.first.empty()) dst = {Poly{TT(0)}, Poly{TT(0)}};
                dst.first = padd(dst.first, kv.second.first, s);
                dst.second = padd(dst.second, kv.second.second, s);
            }
            return r;
        };
        std::function<Four(const Four&, const Four&, bool&)> fmul =
            [&](const Four& u, const Four& v, bool& good) {
                Four r;
                for (auto& x : u)
                    for (auto& y : v) {
                        const int fr = x.first + y.first;
                        if (fr < -3 || fr > 3) { good = false; continue; }
                        auto& dst = r[fr];
                        if (dst.first.empty())
                            dst = {Poly{TT(0)}, Poly{TT(0)}};
                        dst.first = padd(dst.first,
                            padd(pmul(x.second.first, y.second.first),
                                 pmul(x.second.second, y.second.second),
                                 TT(-1)), TT(1));
                        dst.second = padd(dst.second,
                            padd(pmul(x.second.first, y.second.second),
                                 pmul(x.second.second, y.second.first),
                                 TT(1)), TT(1));
                    }
                return r;
            };
        TT aL = TT(0), bL = TT(0);
        bool hasL = false;
        std::function<bool(Id, Four&, int)> parseFour =
            [&](Id f, Four& out, int depth) -> bool {
            if (depth > 40) return false;
            Poly P;
            if (polyCoefT<TT>(f, P)) {
                out = Four{{0, {P, Poly{TT(0)}}}};
                return true;
            }
            const Node fn = t[f];
            switch (fn.op) {
                case Op::Neg: {
                    if (!parseFour(fn.a, out, depth + 1)) return false;
                    out = fadd(Four{}, out, TT(-1));
                    return true;
                }
                case Op::Add: case Op::Sub: {
                    Four u, v;
                    if (!parseFour(fn.a, u, depth + 1) ||
                        !parseFour(fn.b, v, depth + 1)) return false;
                    out = fadd(u, v, fn.op == Op::Add ? TT(1) : TT(-1));
                    return true;
                }
                case Op::Mul: {
                    Four u, v;
                    if (!parseFour(fn.a, u, depth + 1) ||
                        !parseFour(fn.b, v, depth + 1)) return false;
                    bool good = true;
                    out = fmul(u, v, good);
                    return good;
                }
                case Op::Div: {
                    Four u;
                    Poly D;
                    if (!parseFour(fn.a, u, depth + 1) ||
                        !polyCoefT<TT>(fn.b, D)) return false;
                    ptrim2(D);
                    if (D.size() != 1 || D[0] == TT(0)) return false;
                    out = u;
                    for (auto& kv : out) {
                        kv.second.first = pscale(kv.second.first, TT(1) / D[0]);
                        kv.second.second = pscale(kv.second.second, TT(1) / D[0]);
                    }
                    return true;
                }
                case Op::PowI: case Op::Pow: {
                    int e;
                    if (fn.op == Op::PowI) e = fn.n;
                    else {
                        if (t[fn.b].op != Op::Const) return false;
                        const long double ev = t[fn.b].v;
                        e = static_cast<int>(llroundl(ev));
                        if (fabsl(ev - e) > 1e-12L) return false;
                    }
                    if (e < 0 || e > 4) return false;
                    Four u;
                    if (!parseFour(fn.a, u, depth + 1)) return false;
                    out = Four{{0, {Poly{TT(1)}, Poly{TT(0)}}}};
                    for (int j = 0; j < e; ++j) {
                        bool good = true;
                        out = fmul(out, u, good);
                        if (!good) return false;
                    }
                    return true;
                }
                case Op::Sin: case Op::Cos: {
                    TT aa, bb;
                    if (!linT<TT>(fn.a, aa, bb)) return false;
                    int k = 0;
                    if (!hasL) {
                        if (aa == TT(0)) return false;
                        hasL = true; aL = aa; bL = bb; k = 1;
                    } else {
                        for (int cand : {1, -1, 2, -2}) {
                            if (std::abs(aa - TT(cand) * aL) <=
                                    TT(1e-12) * (TT(1) + std::abs(aa)) &&
                                std::abs(bb - TT(cand) * bL) <=
                                    TT(1e-12) * (TT(1) + std::abs(bb))) {
                                k = cand;
                                break;
                            }
                        }
                        if (k == 0) return false;
                    }
                    const TT half = TT(1) / TT(2);
                    if (fn.op == Op::Cos) {
                        out = Four{{k, {Poly{half}, Poly{TT(0)}}},
                                   {-k, {Poly{half}, Poly{TT(0)}}}};
                    } else {
                        out = Four{{k, {Poly{TT(0)}, Poly{-half}}},
                                   {-k, {Poly{TT(0)}, Poly{half}}}};
                    }
                    return true;
                }
                default: return false;
            }
        };
        Id hNode = NIL;
        int hPow = 0;
        std::vector<std::pair<Id, int>> numFactors;
        TT cfB = TT(1);
        std::function<bool(Id, int)> collectB =
            [&](Id f, int e) -> bool {
            if (e == 0) return true;
            if (e < -4 || e > 4) return false;
            const Node fn = t[f];
            switch (fn.op) {
                case Op::Const: {
                    const TT v = static_cast<TT>(fn.v);
                    if (v == TT(0)) return false;
                    cfB *= std::pow(v, TT(e));
                    return true;
                }
                case Op::Neg:
                    if (e & 1) cfB = -cfB;
                    return collectB(fn.a, e);
                case Op::Mul:
                    return collectB(fn.a, e) && collectB(fn.b, e);
                case Op::Div:
                    return collectB(fn.a, e) && collectB(fn.b, -e);
                case Op::PowI:
                    return collectB(fn.a, e * fn.n);
                case Op::Pow: {
                    if (t[fn.b].op != Op::Const) return false;
                    const long double ev = t[fn.b].v;
                    const int ei = static_cast<int>(llroundl(ev));
                    if (fabsl(ev - ei) > 1e-12L) return false;
                    return collectB(fn.a, e * ei);
                }
                default:
                    if (e == -1 || e == -2) {
                        if (hNode != NIL) return false;
                        hNode = f;
                        hPow = -e;
                        return true;
                    }
                    if (e < 0) return false;
                    numFactors.push_back({f, e});
                    return true;
            }
        };
        if (!collectB(i, 1) || hNode == NIL || cfB == TT(0))
            return NIL;
        Four hF;
        if (!parseFour(hNode, hF, 0) || !hasL) return NIL;
        // h = r + p*sin L + q*cos L: freq 1 coeff = q/2 - i*p/2.
        Poly pP{TT(0)}, qP{TT(0)}, rP{TT(0)};
        for (auto& kv : hF) {
            if (kv.first < -1 || kv.first > 1) return NIL;
        }
        if (auto it = hF.find(0); it != hF.end()) {
            if (pdeg(it->second.second) > 0 ||
                (it->second.second.size() == 1 &&
                 std::abs(it->second.second[0]) > TT(1e-13)))
                return NIL;
            rP = it->second.first;
        }
        if (auto it = hF.find(1); it != hF.end()) {
            qP = pscale(it->second.first, TT(2));
            pP = pscale(it->second.second, TT(-2));
        }
        ptrim2(pP); ptrim2(qP); ptrim2(rP);
        const bool pZero = pP.size() == 1 && pP[0] == TT(0);
        const bool qZero = qP.size() == 1 && qP[0] == TT(0);
        if (pZero && qZero) return NIL;
        // New territory only: p or q genuinely x-dependent
        // (constant p,q is rational trig, already covered).
        if (pdeg(pP) < 1 && pdeg(qP) < 1) return NIL;
        if (pdeg(pP) > 4 || pdeg(qP) > 4 || pdeg(rP) > 4) return NIL;
        Four MF{{0, {Poly{cfB}, Poly{TT(0)}}}};
        for (auto& nf : numFactors) {
            Four u;
            if (!parseFour(nf.first, u, 0)) return NIL;
            for (int j = 0; j < nf.second; ++j) {
                bool good = true;
                MF = fmul(MF, u, good);
                if (!good) return NIL;
            }
        }
        if (hPow == 1) {
            bool good = true;
            MF = fmul(MF, hF, good);
            if (!good) return NIL;
        }
        int dm = 0;
        TT scale = TT(0);
        for (auto& kv : MF) {
            if (kv.first < -2 || kv.first > 2) return NIL;
            dm = std::max({dm, pdeg(kv.second.first),
                           pdeg(kv.second.second)});
            for (TT v : kv.second.first)
                scale = std::max(scale, std::abs(v));
            for (TT v : kv.second.second)
                scale = std::max(scale, std::abs(v));
        }
        if (scale == TT(0)) return NIL;
        auto fderiv = [&](const Four& u) {
            Four r;
            for (auto& kv : u) {
                const TT ka = TT(kv.first) * aL;
                Poly re = padd(pderiv(kv.second.first),
                               pscale(kv.second.second, ka), TT(-1));
                Poly im = padd(pderiv(kv.second.second),
                               pscale(kv.second.first, ka), TT(1));
                r[kv.first] = {re, im};
            }
            return r;
        };
        const Four hFp = fderiv(hF);
        const int dh = std::max({pdeg(pP), pdeg(qP), pdeg(rP)});
        const int daLo = std::max(0, dm - dh - 1);
        const int daHi = std::min(7, dm - dh + 2);
        for (int da = daLo; da <= daHi; ++da) {
            const int nU = 3 * (da + 1);
            // Columns: unit A/B/C monomials -> g'*h - g*h'.
            std::vector<Four> cols(static_cast<std::size_t>(nU));
            int dmax = dm;
            for (int which = 0; which < 3; ++which) {
                for (int j = 0; j <= da; ++j) {
                    Poly mono(static_cast<std::size_t>(j) + 1, TT(0));
                    mono[static_cast<std::size_t>(j)] = TT(1);
                    Four g;
                    const TT half = TT(1) / TT(2);
                    if (which == 0) {        // A(x)*sin L
                        g[1] = {Poly{TT(0)}, pscale(mono, -half)};
                        g[-1] = {Poly{TT(0)}, pscale(mono, half)};
                    } else if (which == 1) { // B(x)*cos L
                        g[1] = {pscale(mono, half), Poly{TT(0)}};
                        g[-1] = {pscale(mono, half), Poly{TT(0)}};
                    } else {                 // C(x)
                        g[0] = {mono, Poly{TT(0)}};
                    }
                    bool good = true;
                    Four num = fadd(fmul(fderiv(g), hF, good),
                                    fmul(g, hFp, good), TT(-1));
                    if (!good) return NIL;
                    for (auto& kv : num)
                        dmax = std::max({dmax, pdeg(kv.second.first),
                                         pdeg(kv.second.second)});
                    cols[static_cast<std::size_t>(which * (da + 1) + j)] =
                        std::move(num);
                }
            }
            std::vector<std::vector<TT>> rows;
            for (int fr = -2; fr <= 2; ++fr) {
                for (int part = 0; part < 2; ++part) {
                    for (int k = 0; k <= dmax; ++k) {
                        std::vector<TT> row(
                            static_cast<std::size_t>(nU) + 1, TT(0));
                        TT mx = TT(0);
                        for (int u = 0; u < nU; ++u) {
                            auto it = cols[static_cast<std::size_t>(u)]
                                          .find(fr);
                            if (it == cols[static_cast<std::size_t>(u)].end())
                                continue;
                            const Poly& pp = part == 0
                                                 ? it->second.first
                                                 : it->second.second;
                            if (k < static_cast<int>(pp.size()))
                                row[static_cast<std::size_t>(u)] =
                                    pp[static_cast<std::size_t>(k)];
                            mx = std::max(mx, std::abs(
                                row[static_cast<std::size_t>(u)]));
                        }
                        if (auto it = MF.find(fr); it != MF.end()) {
                            const Poly& pp = part == 0
                                                 ? it->second.first
                                                 : it->second.second;
                            if (k < static_cast<int>(pp.size()))
                                row[static_cast<std::size_t>(nU)] =
                                    pp[static_cast<std::size_t>(k)];
                        }
                        if (mx > TT(0) ||
                            row[static_cast<std::size_t>(nU)] != TT(0))
                            rows.push_back(std::move(row));
                    }
                }
            }
            std::vector<TT> sol;
            if (!solveLin(rows, nU, scale, sol)) continue;
            Poly A(sol.begin(), sol.begin() + da + 1);
            Poly B(sol.begin() + da + 1, sol.begin() + 2 * (da + 1));
            Poly Cc(sol.begin() + 2 * (da + 1), sol.end());
            const Id L = linNodeT<TT>(aL, bL);
            Id gNode = NIL;
            auto addTerm = [&](const Poly& P, Id atom) {
                Poly Pt = P;
                ptrim2(Pt);
                if (Pt.size() == 1 && Pt[0] == TT(0)) return;
                Id term = fromCoefT<TT>(Pt, 0);
                if (atom != NIL) term = mul(term, atom);
                gNode = plus(gNode, term);
            };
            addTerm(A, mk(Op::Sin, L));
            addTerm(B, mk(Op::Cos, L));
            addTerm(Cc, NIL);
            if (gNode == NIL) continue;
            Id hOut = NIL;
            auto addHTerm = [&](const Poly& P, Id atom) {
                Poly Pt = P;
                ptrim2(Pt);
                if (Pt.size() == 1 && Pt[0] == TT(0)) return;
                Id term = fromCoefT<TT>(Pt, 0);
                if (atom != NIL) term = mul(term, atom);
                hOut = plus(hOut, term);
            };
            addHTerm(pP, mk(Op::Sin, L));
            addHTerm(qP, mk(Op::Cos, L));
            addHTerm(rP, NIL);
            if (hOut == NIL) return NIL;
            return dv(gNode, hOut);
        }
        return NIL;
    }
}


// Round 354 (rank 3, general integration, part 17): partial-fraction
// split for int cf * atan(L) * R(x) dx, L = a*x (b == 0, same guard
// as round 349), R = P(x) / (x^k * (1+a^2 x^2)^j) with deg P <= 8,
// k <= 6, 1 <= j <= 3. R splits into polynomial part + monomials
// x^m (m != -1 -> round 349) + terms (alpha*x+beta)/(1+L^2)^t,
// t = 1..j: beta/(1+L^2) goes to round 348 (invTrigSubstT);
// alpha*x/(1+L^2) with alpha != 0 is NON-elementary (Ti2; via
// u = atan x it becomes int u*tan(u) du) and bails the whole rule
// to quadrature; alpha*x/(1+L^2)^t (t >= 2) and beta/(1+L^2)^t
// (t >= 2) go by parts with S_t = int x/(1+L^2)^t dx (rational)
// resp. S_t = Rat_t + gamma_t*atan(L)/a, Rat_t from the reduction
// I_t = x/(2(t-1)(1+L^2)^(t-1)) + ((2t-3)/(2(t-1))) I_{t-1};
// int S_t/(1+L^2) dx is rational (ratIntegrateT) plus
// (gamma_t/a) * int atan(L)/(1+L^2) dx (round 348).
// Domain/branch: valid wherever the integrand is real
// (denominator != 0); at poles returns the antiderivative
// difference, as in the other rules. Called after rounds
// 348-351 at both sites, so it does not shadow their forms.
// Covers the Timofeev lines atan(x)*x^2/(1+x^2),
// (atan(x)*x)/(1+x^2)^2, (atan(x)*x)/(1+x^2)^3,
// (atan(x)*x^2)/(1+x^2)^2 and atan(x)/(x^2*(1+x^2)).
// Round 465 (heavy pass, item 2 part 3): the two Ti2 leftovers of
// this split now close through the Clausen node instead of
// bailing. (a) alpha_1*x/(1+L^2): with y = L, F = atan(y),
// int F*y/(1+y^2) dy = (F/2)*ln(1+y^2) - F*ln 2
// + (1/2)*Cl2(pi - 2F) (u = atan y turns it into int u*tan(u) du
// = -u*ln|cos u| + (1/2)*Cl2(pi-2u) - u*ln 2, as in the x*tan(x)
// form), scaled by 1/a^2. (b) the m = -1 monomial atan(L)/x is
// Ti2(L) with Ti2(y) = atan(y)*ln|y| + Cl2(2*atan(y))
// - (1/4)*Cl2(4*atan(y)) (odd in y, derivative atan(y)/y for
// y != 0; the ln|y| term is 0*inf at y = 0, so a definite
// integral from 0 keeps the quadrature path in integral(), as
// with ln(x)). (c) j = 0 is now allowed (denominator a constant
// multiple of x^k alone), so atan(L)*P(x)/x^k splits the same
// way and its 1/x coefficient lands in (b). Domain/branch: as
// above; Ti2 form valid for x != 0 on each side. Covers the
// Timofeev lines atan(x)*x^3/(1+x^2), atan(x)*x^3/(1+x^2)^2,
// atan(x)*x^5/(1+x^2)^2 and atan(x)*(1+x^2)^2/x^5.

// Round 478 (heavy pass, item 2 part 16): algebraic
// rationalization, three spellings that reduce to rules that
// already close, each accepted only if every reduced piece
// closes (all-or-nothing recursion, depth-capped):
// (a) cf*P(x)*(a+b*x^n)^p, n >= 3 odd integer (even n: the
//     Chebyshev monomial terms are branch-broken for x < 0),
//     p rational
//     non-integer (repeated binomial factors merged, so
//     (x^5-2)^2/((x^5+3)^3*(x^5+3)^(1/5)) collects to
//     P = x^10-4x^5+4, p = -16/5): expand P into monomials and
//     integrate termwise (Chebyshev owns each monomial).
//     P needs >= 2 terms (a monomial is Chebyshev's own) and
//     deg <= 24. Domain/branch: as the monomial terms (real
//     principal power of the binomial base).
// (b) conjugate denominator: a denominator factor
//     sqrt(Q1) +/- sqrt(Q2) (Q1, Q2 polynomials of degree
//     2..4) or sqrt(Q) +/- P(x) (deg Q 2..4, P non-constant
//     polynomial) is rationalized by multiplying numerator
//     and denominator by the conjugate, leaving the
//     polynomial Q1-Q2 (resp. Q-P^2) in the denominator.
//     Domain: where both radicands are >= 0 and the original
//     denominator is != 0; no branch correction.
// (c) reciprocal substitution cf*x^m*Q(x)^p, Q of even degree
//     d in 2..6 with >= 3 terms and Q(0) != 0, p half-integer
//     |p| <= 7/2, m <= -2: x = 1/t gives
//     -cf*t^(-m-2-d*p)*Qrev(t)^p (Qrev = reversed
//     coefficients; d even makes t^-d > 0 and
//     (t^-d)^p = |t|^(-d*p), off by sgn(x) when d*p is odd),
//     required exponent in 0..12 so
//     the transformed form cannot re-fire this branch.
//     Domain: x != 0 and Q(x) > 0, each side separately.
template <typename TT> inline Id Engine::algRationalizeAntiderT(Id i, int depth) {
    if (depth > 30) return NIL;
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    using Poly = std::vector<TT>;
    auto ptrim2 = [](Poly& q) {
        while (q.size() > 1 && q.back() == TT(0)) q.pop_back();
    };
    auto hasInt = [this](Id root) {
        std::vector<Id> stack{root};
        std::unordered_map<Id, char> seen;
        while (!stack.empty()) {
            const Id f = stack.back();
            stack.pop_back();
            if (!seen.emplace(f, 1).second) continue;
            const Node fn = t[f];
            if (fn.op == Op::Int) return true;
            if (fn.a != NIL) stack.push_back(fn.a);
            if (fn.b != NIL) stack.push_back(fn.b);
            if (fn.c != NIL) stack.push_back(fn.c);
        }
        return false;
    };
    // ---- (a) cf*P(x)*(a+b*x^n)^p, expand P termwise ----
    {
        TT cf = TT(1);
        Poly P{TT(1)};
        bool haveBase = false, ok = true;
        TT ba = TT(0), bb = TT(0);
        int bn = 0;
        long long pn = 0, pd = 1;
        auto addExp = [&](long long en, long long ed) {
            pn = pn * ed + en * pd;
            pd = pd * ed;
            const long long g = std::gcd(pn < 0 ? -pn : pn, pd);
            if (g > 1) { pn /= g; pd /= g; }
        };
        std::function<bool(Id, long long, long long, int)> collect =
            [&](Id f, long long en, long long ed, int dep) -> bool {
            if (dep > 40 || ed > 72 || en > 288 || en < -288)
                return false;
            if (en == 0) return true;
            const Node fn = t[f];
            if (!fn.hasX) {
                const long double v = evalAtL(f, 0.37L);
                if (!std::isfinite(static_cast<double>(v)) || v == 0.0L)
                    return false;
                if (v < 0.0L && ed != 1) return false;
                const long double pw = powl(fabsl(v),
                    static_cast<long double>(en) /
                        static_cast<long double>(ed));
                if (!std::isfinite(static_cast<double>(pw)) || pw == 0.0L)
                    return false;
                cf *= static_cast<TT>((v < 0.0L && (en & 1LL)) ? -pw : pw);
                return std::isfinite(static_cast<double>(cf)) && cf != TT(0);
            }
            switch (fn.op) {
                case Op::Neg:
                    if (ed != 1) return false;
                    if (en & 1LL) cf = -cf;
                    return collect(fn.a, en, ed, dep + 1);
                case Op::Mul:
                    return collect(fn.a, en, ed, dep + 1) &&
                           collect(fn.b, en, ed, dep + 1);
                case Op::Div:
                    return collect(fn.a, en, ed, dep + 1) &&
                           collect(fn.b, -en, ed, dep + 1);
                case Op::PowI: {
                    long long e2 = en * fn.n;
                    const long long g = std::gcd(e2 < 0 ? -e2 : e2, ed);
                    return collect(fn.a, e2 / g, ed / g, dep + 1);
                }
                case Op::Sqrt:
                    return collect(fn.a, en, ed * 2, dep + 1);
                case Op::Cbrt:
                    return collect(fn.a, en, ed * 3, dep + 1);
                case Op::Pow: {
                    if (t[fn.b].hasX) return false;
                    const long double ev =
                        static_cast<long double>(t[fn.b].v);
                    for (long long qq = 1; qq <= 36; ++qq) {
                        const long double pp = roundl(ev * qq);
                        if (fabsl(ev - pp / qq) <=
                            1e-12L * std::max(1.0L, fabsl(ev))) {
                            long long e2 = en * static_cast<long long>(pp);
                            long long d2 = ed * qq;
                            const long long g =
                                std::gcd(e2 < 0 ? -e2 : e2, d2);
                            return collect(fn.a, e2 / g, d2 / g, dep + 1);
                        }
                    }
                    return false;
                }
                default: break;
            }
            Poly q;
            if (!polyCoefT<TT>(f, q)) return false;
            ptrim2(q);
            // binomial base a + b*x^n, n >= 3?
            int nz = 0, lastNz = -1;
            for (int k = 0; k < static_cast<int>(q.size()); ++k)
                if (q[static_cast<std::size_t>(k)] != TT(0)) {
                    ++nz;
                    lastNz = k;
                }
            const bool isBinom = nz == 2 && lastNz >= 3 &&
                                 q[0] != TT(0);
            if (ed == 1 && en > 0) {
                if (en > 8) return false;
                for (long long j = 0; j < en; ++j) {
                    Poly r(P.size() + q.size() - 1, TT(0));
                    for (std::size_t u = 0; u < P.size(); ++u)
                        for (std::size_t v = 0; v < q.size(); ++v)
                            r[u + v] += P[u] * q[v];
                    P = std::move(r);
                    if (P.size() > 25) return false;
                }
                return true;
            }
            if (!isBinom) return false;
            if (!haveBase) {
                haveBase = true;
                ba = q[0];
                bb = q[static_cast<std::size_t>(lastNz)];
                bn = lastNz;
            } else if (bn != lastNz ||
                       std::abs(ba - q[0]) >
                           TT(1e-12) * (TT(1) + std::abs(ba)) ||
                       std::abs(bb - q[static_cast<std::size_t>(lastNz)]) >
                           TT(1e-12) * (TT(1) + std::abs(bb))) {
                return false;
            }
            addExp(en, ed);
            return true;
        };
        ok = collect(i, 1, 1, 0);
        ptrim2(P);
        int terms = 0;
        for (TT v : P) if (v != TT(0)) ++terms;
        if (ok && haveBase && (bn % 2 == 1) && pd >= 2 &&
            terms >= 2 && terms <= 12 &&
            P.size() <= 25 && cf != TT(0)) {
            Poly baseCoef(static_cast<std::size_t>(bn) + 1, TT(0));
            baseCoef[0] = ba;
            baseCoef[static_cast<std::size_t>(bn)] = bb;
            const Id baseNode = fromCoefT<TT>(baseCoef, 0);
            const Id basePow = pw(baseNode,
                C(TT(pn) / TT(pd)));
            Id sum = NIL;
            bool all = true;
            for (int k = 0; k < static_cast<int>(P.size()); ++k) {
                const TT c = P[static_cast<std::size_t>(k)];
                if (c == TT(0)) continue;
                const Id term = mul(C(cf * c),
                                    mul(ipw(X, k), basePow));
                const Id g = antider(term, depth + 1);
                if (g == NIL || hasInt(g)) { all = false; break; }
                sum = sum == NIL ? g : add(sum, g);
            }
            if (all && sum != NIL) return sum;
        }
    }
    // ---- (b) conjugate denominator factor ----
    {
        TT cf = TT(1);
        std::vector<Id> numF, denF;
        std::function<bool(Id, bool, int)> split =
            [&](Id f, bool den, int dep) -> bool {
            if (dep > 40) return false;
            const Node fn = t[f];
            if (!fn.hasX) {
                const long double v = evalAtL(f, 0.37L);
                if (!std::isfinite(static_cast<double>(v)) || v == 0.0L)
                    return false;
                cf *= den ? TT(1) / static_cast<TT>(v)
                          : static_cast<TT>(v);
                return true;
            }
            switch (fn.op) {
                case Op::Neg:
                    cf = -cf;
                    return split(fn.a, den, dep + 1);
                case Op::Mul:
                    return split(fn.a, den, dep + 1) &&
                           split(fn.b, den, dep + 1);
                case Op::Div:
                    return split(fn.a, den, dep + 1) &&
                           split(fn.b, !den, dep + 1);
                case Op::PowI:
                    if (fn.n == 1) return split(fn.a, den, dep + 1);
                    if (fn.n == -1) return split(fn.a, !den, dep + 1);
                    (den ? denF : numF).push_back(f);
                    return true;
                default:
                    (den ? denF : numF).push_back(f);
                    return true;
            }
        };
        auto sqrtPoly = [&](Id f, Poly& q) -> bool {
            Id inner = NIL;
            if (t[f].op == Op::Sqrt) inner = t[f].a;
            else if (t[f].op == Op::Pow && !t[t[f].b].hasX &&
                     fabsl(static_cast<long double>(t[t[f].b].v) -
                           0.5L) <= 1e-12L)
                inner = t[f].a;
            else return false;
            if (!polyCoefT<TT>(inner, q)) return false;
            ptrim2(q);
            return q.size() >= 3 && q.size() <= 5;
        };
        if (split(i, false, 0)) {
            for (std::size_t j = 0; j < denF.size(); ++j) {
                const Node fn = t[denF[j]];
                if (fn.op != Op::Add && fn.op != Op::Sub) continue;
                Poly q1, q2;
                const bool s1 = sqrtPoly(fn.a, q1);
                const bool s2 = sqrtPoly(fn.b, q2);
                Poly dpoly;
                if (s1 && s2) {
                    dpoly.assign(std::max(q1.size(), q2.size()), TT(0));
                    for (std::size_t k = 0; k < q1.size(); ++k)
                        dpoly[k] += q1[k];
                    for (std::size_t k = 0; k < q2.size(); ++k)
                        dpoly[k] -= q2[k];
                } else if (s1 || s2) {
                    Poly pp;
                    if (!polyCoefT<TT>(s1 ? fn.b : fn.a, pp)) continue;
                    ptrim2(pp);
                    if (pp.size() < 2 || pp.size() > 4) continue;
                    const Poly& qq = s1 ? q1 : q2;
                    Poly sq(2 * pp.size() - 1, TT(0));
                    for (std::size_t u = 0; u < pp.size(); ++u)
                        for (std::size_t v = 0; v < pp.size(); ++v)
                            sq[u + v] += pp[u] * pp[v];
                    dpoly.assign(std::max(qq.size(), sq.size()), TT(0));
                    for (std::size_t k = 0; k < qq.size(); ++k)
                        dpoly[k] += qq[k];
                    for (std::size_t k = 0; k < sq.size(); ++k)
                        dpoly[k] -= sq[k];
                    if (!s1)  // P +/- sqrt(Q): (P^2-Q) with sign
                        for (TT& v : dpoly) v = -v;
                } else continue;
                ptrim2(dpoly);
                bool dZero = true;
                for (TT v : dpoly) if (v != TT(0)) dZero = false;
                if (dZero || dpoly.size() > 9) continue;
                // Distribute the conjugate sum: each piece
                // num*side/den must close on its own (the
                // undistributed sum does not split under Div).
                Id numBase = C(cf);
                for (Id f : numF) numBase = mul(numBase, f);
                Id den = fromCoefT<TT>(dpoly, 0);
                for (std::size_t k = 0; k < denF.size(); ++k)
                    if (k != j) den = mul(den, denF[k]);
                const Id g1 = antider(
                    dv(mul(numBase, fn.a), den), depth + 1);
                if (g1 == NIL || hasInt(g1)) continue;
                Id piece2 = dv(mul(numBase, fn.b), den);
                if (fn.op == Op::Add) piece2 = ng(piece2);
                const Id g2 = antider(piece2, depth + 1);
                if (g2 != NIL && !hasInt(g2)) return add(g1, g2);
            }
        }
    }
    // ---- (c) reciprocal substitution cf*x^m*Q(x)^p ----
    {
        TT cf = TT(1), pExp = TT(0);
        long long mExp = 0;
        Poly Q;
        bool haveQ = false;
        std::function<bool(Id, long long, long long, int)> collect =
            [&](Id f, long long en, long long ed, int dep) -> bool {
            if (dep > 40 || ed > 8 || en > 64 || en < -64)
                return false;
            if (en == 0) return true;
            const Node fn = t[f];
            if (!fn.hasX) {
                const long double v = evalAtL(f, 0.37L);
                if (!std::isfinite(static_cast<double>(v)) || v == 0.0L)
                    return false;
                if (v < 0.0L && ed != 1) return false;
                const long double pw = powl(fabsl(v),
                    static_cast<long double>(en) /
                        static_cast<long double>(ed));
                if (!std::isfinite(static_cast<double>(pw)) || pw == 0.0L)
                    return false;
                cf *= static_cast<TT>((v < 0.0L && (en & 1LL)) ? -pw : pw);
                return std::isfinite(static_cast<double>(cf)) && cf != TT(0);
            }
            switch (fn.op) {
                case Op::Neg:
                    if (ed != 1) return false;
                    if (en & 1LL) cf = -cf;
                    return collect(fn.a, en, ed, dep + 1);
                case Op::Mul:
                    return collect(fn.a, en, ed, dep + 1) &&
                           collect(fn.b, en, ed, dep + 1);
                case Op::Div:
                    return collect(fn.a, en, ed, dep + 1) &&
                           collect(fn.b, -en, ed, dep + 1);
                case Op::PowI: {
                    long long e2 = en * fn.n;
                    const long long g = std::gcd(e2 < 0 ? -e2 : e2, ed);
                    return collect(fn.a, e2 / g, ed / g, dep + 1);
                }
                case Op::Sqrt:
                    return collect(fn.a, en, ed * 2, dep + 1);
                case Op::Pow: {
                    if (t[fn.b].hasX) return false;
                    const long double ev =
                        static_cast<long double>(t[fn.b].v);
                    const long double e2v = 2.0L * ev;
                    const long long e2i = llroundl(e2v);
                    if (fabsl(e2v - static_cast<long double>(e2i)) >
                        1e-12L)
                        return false;
                    long long e2 = en * e2i;
                    long long d2 = ed * 2;
                    const long long g = std::gcd(e2 < 0 ? -e2 : e2, d2);
                    return collect(fn.a, e2 / g, d2 / g, dep + 1);
                }
                case Op::Var:
                    if (ed != 1) return false;
                    mExp += en;
                    return true;
                default: break;
            }
            if (ed != 2) return false;  // Q only at half-integer power
            Poly q;
            if (!polyCoefT<TT>(f, q)) return false;
            ptrim2(q);
            if (!haveQ) {
                Q = q;
                haveQ = true;
            } else {
                if (q.size() != Q.size()) return false;
                for (std::size_t k = 0; k < q.size(); ++k)
                    if (std::abs(q[k] - Q[k]) >
                        TT(1e-12) * (TT(1) + std::abs(Q[k])))
                        return false;
            }
            pExp += TT(en) / TT(2);
            return true;
        };
        if (collect(i, 1, 1, 0) && haveQ && cf != TT(0)) {
            const int d = static_cast<int>(Q.size()) - 1;
            int nz = 0;
            for (TT v : Q) if (v != TT(0)) ++nz;
            const long double p2 = 2.0L * static_cast<long double>(pExp);
            const long long p2i = llroundl(p2);
            const long long mp =
                -mExp - 2 - static_cast<long long>(d) * p2i / 2;
            if (d >= 2 && d <= 6 && (d % 2 == 0) && nz >= 3 &&
                Q[0] != TT(0) && (p2i & 1LL) && p2i >= -7 && p2i <= 7 &&
                mExp <= -2 && mp >= 0 && mp <= 12) {
                Poly qrev(Q.rbegin(), Q.rend());
                const Id trans = mul(C(-cf),
                    mul(ipw(X, static_cast<int>(mp)),
                        pw(fromCoefT<TT>(qrev, 0), C(pExp))));
                const Id g = antider(trans, depth + 1);
                if (g != NIL && !hasInt(g)) {
                    std::unordered_map<Id, Id> memo;
                    Id r = substX(g, dv(cst(1), X), memo);
                    // (t^-d)^p = |t|^(-d*p): when d*p is odd the
                    // t-power above is off by sgn(t) = sgn(x).
                    if (r != NIL &&
                        ((static_cast<long long>(d) * p2i / 2) & 1LL))
                        r = mul(r, dv(X, mk(Op::Abs, X)));
                    if (r != NIL && !hasInt(r)) return r;
                }
            }
        }
    }
    return NIL;
}

template <typename TT> inline Id Engine::invTrigAtanRatAntiderT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1);
    std::vector<TT> P{TT(1)}, D{TT(1)};
    Id F = NIL, L = NIL;
    auto mulInto = [](std::vector<TT>& dst, const std::vector<TT>& src) -> bool {
        if (dst.size() + src.size() - 1 > 9) return false;
        std::vector<TT> nd(dst.size() + src.size() - 1, TT(0));
        for (std::size_t a1 = 0; a1 < dst.size(); ++a1)
            for (std::size_t b1 = 0; b1 < src.size(); ++b1) nd[a1 + b1] += dst[a1] * src[b1];
        dst = std::move(nd);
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
            case Op::Atan:
                if (sgn > 0 && F == NIL) { F = f; L = fn.a; return true; }
                return false;
            default: {
                std::vector<TT> pc;
                if (!polyCoefT<TT>(f, pc)) return false;
                return mulInto(sgn > 0 ? P : D, pc);
            }
        }
    };
    if (!collect(i, 1)) return NIL;
    if (F == NIL || L == NIL || cf == 0) return NIL;
    if (!std::isfinite(static_cast<double>(cf))) return NIL;
    TT a, b;
    if (!linT<TT>(L, a, b) || a == 0 || b != TT(0)) return NIL;
    auto trimV = [](std::vector<TT>& v) {
        while (v.size() > 1 && v.back() == TT(0)) v.pop_back();
    };
    trimV(P);
    trimV(D);
    int k = 0;
    while (k < static_cast<int>(D.size()) && D[static_cast<std::size_t>(k)] == TT(0)) ++k;
    if (k >= static_cast<int>(D.size())) return NIL;
    if (k > 6) return NIL;
    std::vector<TT> Dq(D.begin() + k, D.end());
    trimV(Dq);
    const std::vector<TT> q0{TT(1), TT(0), a * a};
    auto powVec = [&](const std::vector<TT>& base, int e) {
        std::vector<TT> r{TT(1)};
        for (int s = 0; s < e; ++s) {
            std::vector<TT> nr(r.size() + base.size() - 1, TT(0));
            for (std::size_t u = 0; u < r.size(); ++u)
                for (std::size_t v = 0; v < base.size(); ++v) nr[u + v] += r[u] * base[v];
            r = std::move(nr);
        }
        trimV(r);
        return r;
    };
    int j = -1;
    TT dc = TT(0);
    if (Dq.size() == 1 && Dq[0] != TT(0)) { j = 0; dc = Dq[0]; }  // round 465 (c)
    for (int cand = 1; cand <= 3 && j < 0; ++cand) {
        const std::vector<TT> pw = powVec(q0, cand);
        if (pw.size() != Dq.size()) continue;
        const TT cc = Dq[0];
        if (cc == TT(0)) continue;
        bool ok = true;
        for (std::size_t u = 0; u < pw.size(); ++u) {
            const long double want = static_cast<long double>(cc * pw[u]);
            const long double got = static_cast<long double>(Dq[u]);
            if (fabsl(got - want) > 1e-9L * (1.0L + fabsl(got) + fabsl(want))) { ok = false; break; }
        }
        if (ok) { j = cand; dc = cc; break; }
    }
    if (j < 0 || dc == TT(0)) return NIL;
    cf /= dc;
    const std::vector<TT> qj = powVec(q0, j);
    // Dstd = x^k * (1+a^2 x^2)^j
    std::vector<TT> Dstd(static_cast<std::size_t>(k) + qj.size(), TT(0));
    for (std::size_t u = 0; u < qj.size(); ++u) Dstd[static_cast<std::size_t>(k) + u] = qj[u];
    // Polynomial division P = S*Dstd + Rem
    std::vector<TT> Rem = P;
    trimV(Rem);
    std::vector<TT> S;
    {
        const int dd = static_cast<int>(Dstd.size()) - 1;
        if (static_cast<int>(Rem.size()) - 1 >= dd) {
            S.assign(static_cast<std::size_t>(static_cast<int>(Rem.size()) - dd), TT(0));
            const TT lead = Dstd.back();
            while (static_cast<int>(Rem.size()) - 1 >= dd && !(Rem.size() == 1 && Rem[0] == TT(0))) {
                const int sh = static_cast<int>(Rem.size()) - 1 - dd;
                const TT coef = Rem.back() / lead;
                S[static_cast<std::size_t>(sh)] = coef;
                for (int u = 0; u <= dd; ++u)
                    Rem[static_cast<std::size_t>(sh + u)] -= coef * Dstd[static_cast<std::size_t>(u)];
                trimV(Rem);
            }
        }
    }
    trimV(S);
    if (S.size() == 1 && S[0] == TT(0)) S.clear();
    // Gaussian solver for the (small) partial-fraction systems.
    auto solveLin = [&](std::vector<std::vector<TT>> M, std::vector<TT> rhs,
                        std::vector<TT>& x) -> bool {
        const int n = static_cast<int>(rhs.size());
        x.assign(static_cast<std::size_t>(n), TT(0));
        for (int col = 0; col < n; ++col) {
            int piv = col;
            long double best = fabsl(static_cast<long double>(M[static_cast<std::size_t>(col)][static_cast<std::size_t>(col)]));
            for (int r2 = col + 1; r2 < n; ++r2) {
                const long double v = fabsl(static_cast<long double>(M[static_cast<std::size_t>(r2)][static_cast<std::size_t>(col)]));
                if (v > best) { best = v; piv = r2; }
            }
            if (best <= 1e-300L) return false;
            if (piv != col) {
                std::swap(M[static_cast<std::size_t>(piv)], M[static_cast<std::size_t>(col)]);
                std::swap(rhs[static_cast<std::size_t>(piv)], rhs[static_cast<std::size_t>(col)]);
            }
            const TT d = M[static_cast<std::size_t>(col)][static_cast<std::size_t>(col)];
            for (int r2 = col + 1; r2 < n; ++r2) {
                const TT fct = M[static_cast<std::size_t>(r2)][static_cast<std::size_t>(col)] / d;
                if (fct == TT(0)) continue;
                for (int c2 = col; c2 < n; ++c2)
                    M[static_cast<std::size_t>(r2)][static_cast<std::size_t>(c2)] -=
                        fct * M[static_cast<std::size_t>(col)][static_cast<std::size_t>(c2)];
                rhs[static_cast<std::size_t>(r2)] -= fct * rhs[static_cast<std::size_t>(col)];
            }
        }
        for (int r2 = n - 1; r2 >= 0; --r2) {
            TT sum = rhs[static_cast<std::size_t>(r2)];
            for (int c2 = r2 + 1; c2 < n; ++c2)
                sum -= M[static_cast<std::size_t>(r2)][static_cast<std::size_t>(c2)] *
                       x[static_cast<std::size_t>(c2)];
            const TT d = M[static_cast<std::size_t>(r2)][static_cast<std::size_t>(r2)];
            if (d == TT(0)) return false;
            x[static_cast<std::size_t>(r2)] = sum / d;
        }
        return true;
    };
    // Rem = A*(1+a^2x^2)^j + B*x^k, deg A < k, deg B < 2j
    const int nSys = k + 2 * j;
    std::vector<TT> Acoef(static_cast<std::size_t>(k), TT(0));
    std::vector<TT> Bcoef(static_cast<std::size_t>(2 * j), TT(0));
    {
        std::vector<std::vector<TT>> M(static_cast<std::size_t>(nSys),
                                       std::vector<TT>(static_cast<std::size_t>(nSys), TT(0)));
        std::vector<TT> rhs(static_cast<std::size_t>(nSys), TT(0));
        for (int e = 0; e < nSys; ++e) {
            if (e < static_cast<int>(Rem.size())) rhs[static_cast<std::size_t>(e)] = Rem[static_cast<std::size_t>(e)];
            for (int u = 0; u < k; ++u) {
                const int w = e - u;
                if (w >= 0 && w < static_cast<int>(qj.size()))
                    M[static_cast<std::size_t>(e)][static_cast<std::size_t>(u)] = qj[static_cast<std::size_t>(w)];
            }
            for (int u = 0; u < 2 * j; ++u)
                if (e == u + k) M[static_cast<std::size_t>(e)][static_cast<std::size_t>(k + u)] = TT(1);
        }
        std::vector<TT> sol;
        if (!solveLin(M, rhs, sol)) return NIL;
        for (int u = 0; u < k; ++u) Acoef[static_cast<std::size_t>(u)] = sol[static_cast<std::size_t>(u)];
        for (int u = 0; u < 2 * j; ++u) Bcoef[static_cast<std::size_t>(u)] = sol[static_cast<std::size_t>(k + u)];
    }
    // B = sum_t (alpha_t x + beta_t) (1+a^2x^2)^(j-t)
    std::vector<TT> alpha(static_cast<std::size_t>(j + 1), TT(0));
    std::vector<TT> beta(static_cast<std::size_t>(j + 1), TT(0));
    {
        const int n2 = 2 * j;
        std::vector<std::vector<TT>> M(static_cast<std::size_t>(n2),
                                       std::vector<TT>(static_cast<std::size_t>(n2), TT(0)));
        std::vector<TT> rhs(static_cast<std::size_t>(n2), TT(0));
        for (int e = 0; e < n2; ++e) {
            if (e < static_cast<int>(Bcoef.size())) rhs[static_cast<std::size_t>(e)] = Bcoef[static_cast<std::size_t>(e)];
            for (int tt = 1; tt <= j; ++tt) {
                const std::vector<TT> pw = powVec(q0, j - tt);
                const int ca = 2 * (tt - 1), cb = ca + 1;
                const int wa = e - 1;
                if (wa >= 0 && wa < static_cast<int>(pw.size()))
                    M[static_cast<std::size_t>(e)][static_cast<std::size_t>(ca)] = pw[static_cast<std::size_t>(wa)];
                if (e < static_cast<int>(pw.size()))
                    M[static_cast<std::size_t>(e)][static_cast<std::size_t>(cb)] = pw[static_cast<std::size_t>(e)];
            }
        }
        std::vector<TT> sol;
        if (!solveLin(M, rhs, sol)) return NIL;
        for (int tt = 1; tt <= j; ++tt) {
            alpha[static_cast<std::size_t>(tt)] = sol[static_cast<std::size_t>(2 * (tt - 1))];
            beta[static_cast<std::size_t>(tt)] = sol[static_cast<std::size_t>(2 * (tt - 1) + 1)];
        }
    }
    const Id Q0node = add(cst(1), ipw(L, 2));
    auto polyNode = [&](const std::vector<TT>& pc) -> Id {
        Id s = NIL;
        for (std::size_t u = 0; u < pc.size(); ++u) {
            if (pc[u] == TT(0)) continue;
            const Id term = u == 0 ? C(pc[u]) : mul(C(pc[u]), ipw(X, static_cast<int>(u)));
            s = s == NIL ? term : add(s, term);
        }
        return s == NIL ? cst(0) : s;
    };
    auto monoTerm = [&](TT coef, int m) -> Id {
        if (coef == TT(0)) return cst(0);
        if (m == -1) {  // round 465 (b): coef*Ti2(L) via Clausen
            const Id ti2 = sub(add(mul(F, lnAbs(L)),
                                   mk(Op::Clausen, mul(cst(2), F))),
                               mul(cst(0.25), mk(Op::Clausen, mul(cst(4), F))));
            return mul(C(coef), ti2);
        }
        const Id node = m == 0 ? mul(C(coef), F) : mul(mul(C(coef), ipw(X, m)), F);
        return invTrigPolyAntiderT<TT>(node);
    };
    Id sum = NIL;
    auto addTerm = [&](Id term) -> bool {
        if (term == NIL) return false;
        sum = sum == NIL ? term : add(sum, term);
        return true;
    };
    for (std::size_t u = 0; u < S.size(); ++u)
        if (!addTerm(monoTerm(cf * S[u], static_cast<int>(u)))) return NIL;
    for (int u = 0; u < k; ++u)
        if (!addTerm(monoTerm(cf * Acoef[static_cast<std::size_t>(u)], u - k))) return NIL;
    for (int tt = 1; tt <= j; ++tt) {
        const TT cfB = cf * beta[static_cast<std::size_t>(tt)];
        const TT cfA = cf * alpha[static_cast<std::size_t>(tt)];
        if (cfA != TT(0) && tt == 1) {  // round 465 (a): Ti2 via Clausen
            const Id fa = add(sub(mul(mul(cst(0.5), F), mk(Op::Ln, Q0node)),
                                  mul(F, cstP(std::log(2.0), std::log(2.0L)))),
                              mul(cst(0.5), mk(Op::Clausen,
                                  sub(cstP(std::numbers::pi, std::numbers::pi_v<long double>),
                                      mul(cst(2), F)))));
            if (!addTerm(mul(C(cfA / (a * a)), fa))) return NIL;
        }
        if (cfB != TT(0)) {
            if (tt == 1) {
                const Id node = mul(C(cfB), dv(F, Q0node));
                if (!addTerm(invTrigSubstT<TT>(node))) return NIL;
            } else {
                // Rat_t numerator Pj over (1+a^2x^2)^(t-1), and gamma_t
                std::vector<TT> Pj{TT(0)};
                TT gam = TT(1);
                for (int s = 2; s <= tt; ++s) {
                    const TT fct = TT(2 * s - 3) / TT(2 * (s - 1));
                    gam *= fct;
                    std::vector<TT> np(std::max<std::size_t>(2, Pj.size() + 2), TT(0));
                    np[1] += TT(1) / TT(2 * (s - 1));
                    for (std::size_t u = 0; u < Pj.size(); ++u) {
                        if (Pj[u] == TT(0)) continue;
                        np[u] += fct * Pj[u] * q0[0];
                        if (q0.size() > 2) np[u + 2] += fct * Pj[u] * q0[2];
                    }
                    Pj = std::move(np);
                    trimV(Pj);
                }
                const Id ratNode = dv(polyNode(Pj), ipw(Q0node, tt - 1));
                const Id rInt = ratIntegrateT<TT>(Pj, powVec(q0, tt));
                if (rInt == NIL) return NIL;
                const Id a1 = invTrigSubstT<TT>(dv(F, Q0node));
                if (a1 == NIL) return NIL;
                const TT ga = gam / a;
                Id term = mul(mul(C(cfB), F), ratNode);
                term = add(term, mul(C(cfB * ga), ipw(F, 2)));
                term = sub(term, mul(C(cfB), rInt));
                term = sub(term, mul(C(cfB * ga), a1));
                if (!addTerm(term)) return NIL;
            }
        }
        if (cfA != TT(0) && tt >= 2) {
            const TT sc = TT(1) / (TT(2) * a * a * TT(1 - tt));
            const Id sNode = mul(C(sc), dv(cst(1), ipw(Q0node, tt - 1)));
            const Id rInt = ratIntegrateT<TT>(std::vector<TT>{TT(1)}, powVec(q0, tt));
            if (rInt == NIL) return NIL;
            Id term = mul(mul(C(cfA), F), sNode);
            term = sub(term, mul(C(cfA * sc), rInt));
            if (!addTerm(term)) return NIL;
        }
    }
    return sum;
}
// Round 383 (integration, part 46): cf*ln(L)*P(x)/(x+r)^k, L = p*x+q
// affine (p != 0), k in [2,6], deg P <= 8, denominator any constant
// multiple of (x+r)^k. Expand P in M = x+r: P = sum_j p_j M^j. The
// p_{k-1} coefficient must vanish (else V below gains a ln M term and
// the remainder is dilog in general). Then V = int P/M^k is rational,
// V = sum_{j != k-1} v_j M^{j-k+1}, v_j = p_j/(j-k+1), and parts give
// cf*(ln(L)*V - int V*p/L dx). With d0 = r - q/p, p/L = 1/(M-d0), so
// the remainder is a sum of int M^e/(M-d0) dM, done in closed form
// (polynomial division for e >= 0, partial fractions for e < 0,
// M^e/e when d0 == 0). Covers ln(x)/(2+3x)^2, ln(x)/(1+x)^2,
// (x^2+1)*ln(2x+1)/(x-1)^3 etc. (previously quadrature, ~24 us/eval).
// Domain/branch: ln(L) as written (ln|L| also accepted, same
// derivative); remainder logs are lnAbs; valid where L and M are
// nonzero, poles return the antiderivative difference as elsewhere.
// Cancellation guards (rounds 7/8 lesson): expansion coefficients,
// V coefficients and remainder coefficients bounded by
// 1e4*(1+max|P|); a small nonzero |d0| < 0.05 is rejected (the
// 1/d0 partial-fraction terms cancel against ln|M-d0| as d0 -> 0,
// while d0 == 0 exactly is the clean repeated-root form).
template <typename TT> inline Id Engine::lnLinPowRatAntiderT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1);
    std::vector<TT> P{TT(1)}, D{TT(1)};
    Id F = NIL, L = NIL;
    auto mulInto = [](std::vector<TT>& dst, const std::vector<TT>& src) -> bool {
        if (dst.size() + src.size() - 1 > 10) return false;
        std::vector<TT> nd(dst.size() + src.size() - 1, TT(0));
        for (std::size_t a1 = 0; a1 < dst.size(); ++a1)
            for (std::size_t b1 = 0; b1 < src.size(); ++b1) nd[a1 + b1] += dst[a1] * src[b1];
        dst = std::move(nd);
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
            case Op::Ln:
                if (sgn > 0 && F == NIL) { F = f; L = fn.a; return true; }
                return false;
            case Op::PowI: {
                if (t[fn.a].op == Op::Ln) return false;
                std::vector<TT> pc;
                if (!polyCoefT<TT>(f, pc)) {
                    // negative power of a polynomial: into D (or P)
                    if (fn.n >= 0 || fn.n < -6) return false;
                    if (!polyCoefT<TT>(fn.a, pc)) return false;
                    for (int e = 0; e < -fn.n; ++e)
                        if (!mulInto(sgn > 0 ? D : P, pc)) return false;
                    return true;
                }
                return mulInto(sgn > 0 ? P : D, pc);
            }
            default: {
                std::vector<TT> pc;
                if (!polyCoefT<TT>(f, pc)) return false;
                return mulInto(sgn > 0 ? P : D, pc);
            }
        }
    };
    if (!collect(i, 1)) return NIL;
    if (F == NIL || L == NIL || cf == 0) return NIL;
    if (!std::isfinite(static_cast<double>(cf))) return NIL;
    if (t[L].op == Op::Abs) L = t[L].a;
    TT pL, qL;
    if (!linT<TT>(L, pL, qL) || pL == 0) return NIL;
    auto trimV = [](std::vector<TT>& v) {
        while (v.size() > 1 && v.back() == TT(0)) v.pop_back();
    };
    trimV(P); trimV(D);
    const int k = static_cast<int>(D.size()) - 1;
    if (k < 2 || k > 6) return NIL;
    if (static_cast<int>(P.size()) - 1 > 8) return NIL;
    TT maxP = 0;
    for (TT v : P) maxP = std::max(maxP, std::abs(v));
    if (maxP == 0) return NIL;
    const TT dc = D.back();
    if (dc == 0) return NIL;
    const TT r = D[static_cast<std::size_t>(k - 1)] / (TT(k) * dc);
    // verify D == dc*(x+r)^k
    {
        TT binom = 1;  // C(k,0)
        for (int idx = 0; idx <= k; ++idx) {
            // coefficient of x^idx: dc*C(k,idx)*r^(k-idx)
            TT ckk = 1;
            for (int u = 1; u <= idx; ++u) ckk = ckk * TT(k - idx + u) / TT(u);
            TT rp = 1;
            for (int u = 0; u < k - idx; ++u) rp *= r;
            const TT want = dc * ckk * rp;
            const TT got = D[static_cast<std::size_t>(idx)];
            if (std::abs(got - want) > TT(1e-9) * (TT(1) + std::abs(got) + std::abs(want)))
                return NIL;
            (void)binom;
        }
    }
    cf /= dc;
    // expand P in M = x + r (x = M - r): p_j = sum_{i>=j} P_i C(i,j)(-r)^(i-j)
    const int degP = static_cast<int>(P.size()) - 1;
    std::vector<TT> pj(static_cast<std::size_t>(degP + 1), TT(0));
    for (int j = 0; j <= degP; ++j) {
        TT sum = 0;
        for (int ii = j; ii <= degP; ++ii) {
            TT ckk = 1;
            for (int u = 1; u <= j; ++u) ckk = ckk * TT(ii - j + u) / TT(u);
            TT rp = 1;
            for (int u = 0; u < ii - j; ++u) rp *= -r;
            sum += P[static_cast<std::size_t>(ii)] * ckk * rp;
        }
        pj[static_cast<std::size_t>(j)] = sum;
    }
    TT maxPj = 0;
    for (TT v : pj) maxPj = std::max(maxPj, std::abs(v));
    const TT guard = TT(1e4) * (TT(1) + maxP);
    if (maxPj > guard) return NIL;
    if (k - 1 <= degP && std::abs(pj[static_cast<std::size_t>(k - 1)]) >
                             TT(1e-9) * (TT(1) + maxPj))
        return NIL;
    const TT d0 = r - qL / pL;
    const bool d0zero = std::abs(d0) <= TT(1e-14) * (TT(1) + std::abs(r) + std::abs(qL / pL));
    if (!d0zero && std::abs(d0) < TT(0.05)) return NIL;
    const Id M = r == 0 ? X : add(X, C(r));
    auto powM = [&](int e) -> Id {
        if (e == 0) return cst(1);
        if (e > 0) return ipw(M, e);
        return dv(cst(1), ipw(M, -e));
    };
    Id V = NIL, rem = NIL;
    auto addTo = [this](Id& acc, Id term) {
        if (term == NIL) return false;
        acc = acc == NIL ? term : add(acc, term);
        return true;
    };
    const Id lnMd0 = d0zero ? lnAbs(M) : lnAbs(sub(M, C(d0)));
    const Id lnM = lnAbs(M);
    for (int j = 0; j <= degP; ++j) {
        if (j == k - 1) continue;
        const TT vj = pj[static_cast<std::size_t>(j)] / TT(j - k + 1);
        if (vj == 0) continue;
        if (std::abs(vj) > guard) return NIL;
        const int e = j - k + 1;
        if (!addTo(V, mul(C(vj), powM(e)))) return NIL;
        // I_e = int M^e/(M-d0) dM, term is vj*I_e
        if (d0zero) {
            const TT coef = vj / TT(e);
            if (std::abs(coef) > guard) return NIL;
            if (!addTo(rem, mul(C(coef), powM(e)))) return NIL;
        } else if (e >= 0) {
            for (int sIdx = 0; sIdx < e; ++sIdx) {
                TT dp = 1;
                for (int u = 0; u < e - 1 - sIdx; ++u) dp *= d0;
                const TT coef = vj * dp / TT(sIdx + 1);
                if (std::abs(coef) > guard) return NIL;
                if (!addTo(rem, mul(C(coef), powM(sIdx + 1)))) return NIL;
            }
            TT dp = 1;
            for (int u = 0; u < e; ++u) dp *= d0;
            const TT coef = vj * dp;
            if (std::abs(coef) > guard) return NIL;
            if (!addTo(rem, mul(C(coef), lnMd0))) return NIL;
        } else {
            const int m = -e;
            // 1/(M^m(M-d0)) = -(1/d0) sum_{s=1..m} d0^{-(m-s)} M^{-s}
            //                  + d0^{-m}/(M-d0)
            TT d0inv = TT(1) / d0;
            for (int sIdx = 1; sIdx <= m; ++sIdx) {
                TT dp = d0inv;
                for (int u = 0; u < m - sIdx; ++u) dp *= d0inv;
                if (sIdx == 1) {
                    const TT coef = -vj * dp;
                    if (std::abs(coef) > guard) return NIL;
                    if (!addTo(rem, mul(C(coef), lnM))) return NIL;
                } else {
                    const TT coef = -vj * dp / TT(1 - sIdx);
                    if (std::abs(coef) > guard) return NIL;
                    if (!addTo(rem, mul(C(coef), powM(1 - sIdx)))) return NIL;
                }
            }
            TT dp = 1;
            for (int u = 0; u < m; ++u) dp *= d0inv;
            const TT coef = vj * dp;
            if (std::abs(coef) > guard) return NIL;
            if (!addTo(rem, mul(C(coef), lnMd0))) return NIL;
        }
    }
    if (V == NIL) return NIL;
    Id res = mul(F, V);
    if (rem != NIL) res = sub(res, rem);
    return mul(C(cf), res);
}

// cf*P(x)*ln((a*x+b)/(c*x+d)), deg P<=8, a,c!=0, ratio nonconstant
// (round 390): split ln|num|-ln|den|; each side expands P in the
// basis u=p*x+q (x=(u-q)/p) and integrates u^j*ln|u| termwise in
// compact form u^(j+1)*(ln|u|/(j+1)-1/(j+1)^2)/p -- no expanded
// polynomial-by-parts cancellation (rounds 7/8 lesson). Guards:
// expansion coefficients <= 1e4*(1+max|P|), |a|,|c| in [0.02,50].
// Domain: real where the ratio is positive (ln|.| extends it to
// each side separately); at the poles the difference of the
// primitive is returned, as in the other rules.
template <typename TT> inline Id Engine::polyLnRatioAntiderT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1);
    std::vector<TT> P{TT(1)};
    Id arg = NIL;
    auto mulInto = [](std::vector<TT>& dst, const std::vector<TT>& src) -> bool {
        if (dst.size() + src.size() - 1 > 9) return false;
        std::vector<TT> nd(dst.size() + src.size() - 1, TT(0));
        for (std::size_t a1 = 0; a1 < dst.size(); ++a1)
            for (std::size_t b1 = 0; b1 < src.size(); ++b1) nd[a1 + b1] += dst[a1] * src[b1];
        dst = std::move(nd);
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
            case Op::Ln:
                if (sgn > 0 && arg == NIL) { arg = fn.a; return true; }
                return false;
            default: {
                if (sgn < 0) return false;
                std::vector<TT> pc;
                if (!polyCoefT<TT>(f, pc)) return false;
                return mulInto(P, pc);
            }
        }
    };
    if (!collect(i, 1)) return NIL;
    if (arg == NIL || cf == 0 || !std::isfinite(static_cast<double>(cf))) return NIL;
    if (t[arg].op == Op::Abs) arg = t[arg].a;
    if (t[arg].op != Op::Div) return NIL;
    TT a, b, c, d;
    if (!linT<TT>(t[arg].a, a, b) || !linT<TT>(t[arg].b, c, d)) return NIL;
    if (a == 0 || c == 0) return NIL;
    if (std::abs(a) < TT(0.02) || std::abs(a) > TT(50) ||
        std::abs(c) < TT(0.02) || std::abs(c) > TT(50)) return NIL;
    const TT det = a * d - b * c;
    if (std::abs(det) <= TT(1e-12) * (TT(1) + std::abs(a * d) + std::abs(b * c)))
        return NIL;
    while (P.size() > 1 && P.back() == TT(0)) P.pop_back();
    const int degP = static_cast<int>(P.size()) - 1;
    if (degP > 8) return NIL;
    TT maxP = 0;
    for (TT v : P) maxP = std::max(maxP, std::abs(v));
    if (maxP == 0) return NIL;
    const TT guard = TT(1e4) * (TT(1) + maxP);
    Id res = NIL;
    const TT ps[2] = {a, c}, qs[2] = {b, d}, sgs[2] = {TT(1), TT(-1)};
    for (int side = 0; side < 2; ++side) {
        const TT pp = ps[side], qq = qs[side];
        // pj: P(x) = sum_j pj*u^j, u = pp*x+qq
        std::vector<TT> pj(static_cast<std::size_t>(degP + 1), TT(0));
        for (int j = 0; j <= degP; ++j) {
            TT sum = 0;
            for (int ii = j; ii <= degP; ++ii) {
                TT ckk = 1;
                for (int u = 1; u <= j; ++u) ckk = ckk * TT(ii - j + u) / TT(u);
                TT rp = 1;
                for (int u = 0; u < ii - j; ++u) rp *= -qq;
                TT pinv = 1;
                for (int u = 0; u < ii; ++u) pinv /= pp;
                sum += P[static_cast<std::size_t>(ii)] * ckk * rp * pinv;
            }
            if (std::abs(sum) > guard) return NIL;
            pj[static_cast<std::size_t>(j)] = sum;
        }
        const Id U = linNodeT<TT>(pp, qq);
        const Id lnU = lnAbs(U);
        for (int j = 0; j <= degP; ++j) {
            const TT vj = pj[static_cast<std::size_t>(j)];
            if (vj == 0) continue;
            const TT base = sgs[side] * cf * vj / pp;
            const TT coefLn = base / TT(j + 1);
            const TT coefC = -base / TT((j + 1) * (j + 1));
            if (std::abs(coefLn) > guard || std::abs(coefC) > guard) return NIL;
            const Id up = ipw(U, j + 1);
            const Id term = add(mul(C(coefLn), mul(up, lnU)), mul(C(coefC), up));
            res = res == NIL ? term : add(res, term);
        }
    }
    return res;
}

// cf*x*sin(L)^m*cos(L)^n, L=p*x+q, |m|,|n|<=6 (round 391): by parts
// in the L variable, F = cf/p^2*((L-q)*V0-W0), V0'=sin^m cos^n,
// W0'=V0 (derivatives in L). V0/W0 by exact recurrences for
// int sin^k / cos^k and their integrals (k in [-7,12]):
//  - m odd >=1: u=cos(L), V0 Laurent in cos; a u^-1 term would put
//    ln|cos| in V0 and a Clausen term in W0 -> NIL (quadrature).
//  - n odd >=1: symmetric in sin.
//  - m,n even: expand the nonnegative even power via 1-sin^2 or
//    1-cos^2; V0 = a*L + trig*Laurent, W0 elementary (ln|sin| or
//    ln|cos| at most). Both negative even -> NIL.
// Domain: where sin/cos(L) != 0 for negative exponents; ln|.| forms
// extend each side separately, as in the other rules. No expanded
// polynomial-by-parts (rounds 7/8 lesson): fixed trig recurrences.
template <typename TT> inline Id Engine::xTrigMonoAntiderT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1);
    int xPow = 0, m = 0, n = 0;
    bool haveL = false;
    TT pL = 0, qL = 0;
    Id Larg = NIL;
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return true;
            }
            case Op::Neg: cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::Var:
                if (sgn < 0) return false;
                ++xPow;
                return true;
            case Op::PowI: {
                if (fn.n == 0 || fn.n > 6 || fn.n < -6) return false;
                const int reps = fn.n > 0 ? fn.n : -fn.n;
                const int s2 = sgn * (fn.n > 0 ? 1 : -1);
                for (int e = 0; e < reps; ++e)
                    if (!collect(fn.a, s2)) return false;
                return true;
            }
            case Op::Sin: case Op::Cos: case Op::Tan: {
                TT pp, qq;
                if (!linT<TT>(fn.a, pp, qq) || pp == 0) return false;
                if (!haveL) { haveL = true; pL = pp; qL = qq; Larg = fn.a; }
                else if (pp != pL || qq != qL) return false;
                if (fn.op == Op::Sin) m += sgn;
                else if (fn.op == Op::Cos) n += sgn;
                else { m += sgn; n -= sgn; }
                return true;
            }
            default: return false;
        }
    };
    if (!collect(i, 1)) return NIL;
    if (xPow != 1 || !haveL || (m == 0 && n == 0)) return NIL;
    if (m > 6 || m < -6 || n > 6 || n < -6) return NIL;
    if (cf == 0 || !std::isfinite(static_cast<double>(cf))) return NIL;
    if (std::abs(pL) < TT(0.02) || std::abs(pL) > TT(50) ||
        std::abs(qL) > TT(50)) return NIL;
    const Id L = linNodeT<TT>(pL, qL);
    const Id sinN = mk(Op::Sin, L), cosN = mk(Op::Cos, L);
    auto powNode = [&](Id base, int k) -> Id {
        if (k == 0) return cst(1);
        if (k > 0) return ipw(base, k);
        return dv(cst(1), ipw(base, -k));
    };
    auto term = [&](TT coef, Id node) -> Id {
        if (coef == TT(1)) return node;
        if (coef == TT(-1)) return ng(node);
        return mul(C(coef), node);
    };
    auto addTo = [this](Id& acc, Id node) {
        acc = acc == NIL ? node : add(acc, node);
    };
    std::function<Id(int)> Icos = [&](int k) -> Id {
        if (k == 0) return L;
        if (k == 1) return sinN;
        if (k >= 2)
            return add(term(TT(1) / TT(k), mul(sinN, powNode(cosN, k - 1))),
                       term(TT(k - 1) / TT(k), Icos(k - 2)));
        if (k == -1) return lnAbs(dv(add(cst(1), sinN), cosN));
        const int j = -k;
        Id head = term(TT(1) / TT(j - 1), dv(sinN, powNode(cosN, j - 1)));
        if (j == 2) return head;
        return add(head, term(TT(j - 2) / TT(j - 1), Icos(k + 2)));
    };
    std::function<Id(int)> Isin = [&](int k) -> Id {
        if (k == 0) return L;
        if (k == 1) return ng(cosN);
        if (k >= 2)
            return add(term(TT(-1) / TT(k), mul(cosN, powNode(sinN, k - 1))),
                       term(TT(k - 1) / TT(k), Isin(k - 2)));
        if (k == -1) return lnAbs(dv(sub(cst(1), cosN), sinN));
        const int j = -k;
        Id head = term(TT(-1) / TT(j - 1), dv(cosN, powNode(sinN, j - 1)));
        if (j == 2) return head;
        return add(head, term(TT(j - 2) / TT(j - 1), Isin(k + 2)));
    };
    std::function<Id(int)> Jcos = [&](int k) -> Id {
        if (k == 0) return term(TT(0.5), ipw(L, 2));
        if (k == 1) return ng(cosN);
        if (k >= 2)
            return add(term(TT(-1) / TT(k * k), powNode(cosN, k)),
                       term(TT(k - 1) / TT(k), Jcos(k - 2)));
        const int j = -k;  // k<=-2 here (even cases only)
        Id head = j == 2 ? ng(lnAbs(cosN))
                         : term(TT(1) / TT((j - 1) * (j - 2)),
                                powNode(cosN, -(j - 2)));
        if (j == 2) return head;
        return add(head, term(TT(j - 2) / TT(j - 1), Jcos(k + 2)));
    };
    std::function<Id(int)> Jsin = [&](int k) -> Id {
        if (k == 0) return term(TT(0.5), ipw(L, 2));
        if (k == 1) return ng(sinN);
        if (k >= 2)
            return add(term(TT(-1) / TT(k * k), powNode(sinN, k)),
                       term(TT(k - 1) / TT(k), Jsin(k - 2)));
        const int j = -k;  // k<=-2 here (even cases only)
        Id head = j == 2 ? ng(lnAbs(sinN))
                         : term(TT(1) / TT((j - 1) * (j - 2)),
                                powNode(sinN, -(j - 2)));
        if (j == 2) return head;
        return add(head, term(TT(j - 2) / TT(j - 1), Jsin(k + 2)));
    };
    auto binom = [](int r, int j) -> TT {
        TT c = 1;
        for (int u = 1; u <= j; ++u) c = c * TT(r - j + u) / TT(u);
        return (j % 2) ? -c : c;  // (-1)^j * C(r,j)
    };
    Id V0 = NIL, W0 = NIL;
    if (m >= 1 && (m % 2)) {
        const int r = (m - 1) / 2;
        for (int j = 0; j <= r; ++j) {
            const int k = n + 2 * j;
            if (k == -1) return NIL;  // ln|cos| in V0: Clausen in W0
            const TT coef = -binom(r, j) / TT(k + 1);
            addTo(V0, term(coef, powNode(cosN, k + 1)));
            addTo(W0, term(coef, Icos(k + 1)));
        }
    } else if (n >= 1 && (n % 2)) {
        const int r = (n - 1) / 2;
        for (int j = 0; j <= r; ++j) {
            const int k = m + 2 * j;
            if (k == -1) return NIL;  // ln|sin| in V0: Clausen in W0
            const TT coef = binom(r, j) / TT(k + 1);
            addTo(V0, term(coef, powNode(sinN, k + 1)));
            addTo(W0, term(coef, Isin(k + 1)));
        }
    } else if ((m % 2) == 0 && (n % 2) == 0 && n >= 0) {
        const int r = n / 2;
        for (int j = 0; j <= r; ++j) {
            const int k = m + 2 * j;
            const TT coef = binom(r, j);
            addTo(V0, term(coef, Isin(k)));
            addTo(W0, term(coef, Jsin(k)));
        }
    } else if ((m % 2) == 0 && (n % 2) == 0 && m >= 0) {
        const int r = m / 2;
        for (int j = 0; j <= r; ++j) {
            const int k = n + 2 * j;
            const TT coef = binom(r, j);
            addTo(V0, term(coef, Icos(k)));
            addTo(W0, term(coef, Jcos(k)));
        }
    } else return NIL;
    if (V0 == NIL || W0 == NIL) return NIL;
    const Id Lmq = qL == 0 ? L : sub(L, C(qL));
    return term(cf / (pL * pL), sub(mul(Lmq, V0), W0));
}

// cf*asin/acos/atan(sqrt((a*x+b)/(a*x+d))), a != 0, k = d-b > 0
// (rounds 392-393): on the real domain (a*x+b >= 0, a*x+d > 0) the
// angle has tan = sqrt(a*x+b)/sqrt(k), so asin(...) =
// atan(sqrt(a*x+b)/sqrt(k)) and acos(...) = pi/2 - that. With
// t = sqrt(a*x+b): int atan(t/sqrt(k)) dx =
// ((a*x+d)*atan(t/sqrt(k)) - sqrt(k)*t)/a (compact, no expanded
// by-parts -- rounds 7/8 lesson). For atan, with u = a*x+b and
// t = sqrt(u/(u+k)): int atan(t) dx =
// ((u+k/2)*atan(t) - (k/2)*atanh(t))/a (parts once, then
// int t/(2u+k) du = -atan(t)+atanh(t) via s=t). Guards: |a| in [0.02, 50],
// |b|,|d| <= 50, k >= 1e-4 (tiny k would cancel the pi/2 term
// against the atan term in the acos form).
template <typename TT> inline Id Engine::invTrigSqrtRatioAntiderT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1);
    Id arg = NIL;
    int kind = 0;  // 0 asin, 1 acos, 2 atan
    std::function<bool(Id, int)> collect = [&](Id f, int sgn) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Const: {
                const TT v = static_cast<TT>(fn.v);
                if (v == 0) return false;
                cf *= sgn > 0 ? v : TT(1) / v;
                return true;
            }
            case Op::Neg: cf = -cf; return collect(fn.a, sgn);
            case Op::Mul: return collect(fn.a, sgn) && collect(fn.b, sgn);
            case Op::Div: return collect(fn.a, sgn) && collect(fn.b, -sgn);
            case Op::Asin: case Op::Acos: case Op::Atan:
                if (sgn < 0 || arg != NIL) return false;
                arg = fn.a;
                kind = fn.op == Op::Acos ? 1 : (fn.op == Op::Atan ? 2 : 0);
                return true;
            default: return false;
        }
    };
    if (!collect(i, 1) || arg == NIL) return NIL;
    if (cf == 0 || !std::isfinite(static_cast<double>(cf))) return NIL;
    Id ratio = NIL;
    if (t[arg].op == Op::Sqrt) ratio = t[arg].a;
    else if (t[arg].op == Op::Pow && !t[t[arg].b].hasX &&
             std::abs(static_cast<TT>(t[t[arg].b].v) - TT(0.5)) <= TT(1e-12))
        ratio = t[arg].a;
    else return NIL;
    if (t[ratio].op != Op::Div) return NIL;
    TT a, b, c, d;
    if (!linT<TT>(t[ratio].a, a, b) || !linT<TT>(t[ratio].b, c, d))
        return NIL;
    if (a == 0) return NIL;
    if (std::abs(a - c) > TT(1e-12) * (TT(1) + std::abs(a) + std::abs(c)))
        return NIL;
    const TT k = d - b;
    if (std::abs(a) < TT(0.02) || std::abs(a) > TT(50) ||
        std::abs(b) > TT(50) || std::abs(d) > TT(50) || k < TT(1e-4))
        return NIL;
    Id res;
    if (kind == 2) {
        const Id tNode = mk(Op::Sqrt, dv(linNodeT<TT>(a, b), linNodeT<TT>(a, d)));
        res = dv(sub(mul(linNodeT<TT>(a, (b + d) / TT(2)), mk(Op::Atan, tNode)),
                     mul(C(k / TT(2)), mk(Op::Atanh, tNode))), C(a));
    } else {
        const TT sk = std::sqrt(k);
        const Id tNode = mk(Op::Sqrt, linNodeT<TT>(a, b));
        const Id atanNode = mk(Op::Atan, dv(tNode, C(sk)));
        const Id base = dv(sub(mul(linNodeT<TT>(a, d), atanNode),
                               mul(C(sk), tNode)), C(a));
        res = base;
        if (kind == 1)
            res = sub(mul(C(std::numbers::pi_v<TT> / TT(2)), X), base);
    }
    return cf == TT(1) ? res : mul(C(cf), res);
}

// cf*atan(L)*P(x)/(x+r)^k, k in [1,6], L affine, by parts (round 384):
// V = int P/(x+r)^k (rational, no log term: the M^(k-1) coefficient of
// P expanded in M=x+r must vanish, else V has ln|M| and the remainder
// is dilog-like). Remainder int V*pL/(1+L^2) is done analytically in
// the M=x+r basis (partial fractions against u^2+a^2, u=L/pL).
// Domain: all
// real x except the pole x=-r, where the difference of the primitive
// is returned as in the other rules. Guards: expansion coefficients
// <= 1e4*(1+max|P|) (cancellation, rounds 7/8 lesson) and |pL| in
// [0.05, 50] so the complex roots of 1+L^2 stay off the real axis.
template <typename TT> inline Id Engine::atanLinPowRatAntiderT(Id i) {
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    TT cf = TT(1);
    std::vector<TT> P{TT(1)}, D{TT(1)};
    Id F = NIL, L = NIL;
    auto mulInto = [](std::vector<TT>& dst, const std::vector<TT>& src) -> bool {
        if (dst.size() + src.size() - 1 > 10) return false;
        std::vector<TT> nd(dst.size() + src.size() - 1, TT(0));
        for (std::size_t a1 = 0; a1 < dst.size(); ++a1)
            for (std::size_t b1 = 0; b1 < src.size(); ++b1) nd[a1 + b1] += dst[a1] * src[b1];
        dst = std::move(nd);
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
            case Op::Atan:
                if (sgn > 0 && F == NIL) { F = f; L = fn.a; return true; }
                return false;
            case Op::PowI: {
                if (t[fn.a].op == Op::Atan) return false;
                std::vector<TT> pc;
                if (!polyCoefT<TT>(f, pc)) {
                    if (fn.n >= 0 || fn.n < -6) return false;
                    if (!polyCoefT<TT>(fn.a, pc)) return false;
                    for (int e = 0; e < -fn.n; ++e)
                        if (!mulInto(sgn > 0 ? D : P, pc)) return false;
                    return true;
                }
                return mulInto(sgn > 0 ? P : D, pc);
            }
            default: {
                std::vector<TT> pc;
                if (!polyCoefT<TT>(f, pc)) return false;
                return mulInto(sgn > 0 ? P : D, pc);
            }
        }
    };
    if (!collect(i, 1)) return NIL;
    if (F == NIL || L == NIL || cf == 0) return NIL;
    if (!std::isfinite(static_cast<double>(cf))) return NIL;
    TT pL, qL;
    if (!linT<TT>(L, pL, qL) || pL == 0) return NIL;
    if (std::abs(pL) < TT(0.05) || std::abs(pL) > TT(50)) return NIL;
    auto trimV = [](std::vector<TT>& v) {
        while (v.size() > 1 && v.back() == TT(0)) v.pop_back();
    };
    trimV(P); trimV(D);
    const int k = static_cast<int>(D.size()) - 1;
    if (k < 1 || k > 6) return NIL;
    if (static_cast<int>(P.size()) - 1 > 8) return NIL;
    TT maxP = 0;
    for (TT v : P) maxP = std::max(maxP, std::abs(v));
    if (maxP == 0) return NIL;
    const TT dc = D.back();
    if (dc == 0) return NIL;
    const TT r = D[static_cast<std::size_t>(k - 1)] / (TT(k) * dc);
    for (int idx = 0; idx <= k; ++idx) {
        TT ckk = 1;
        for (int u = 1; u <= idx; ++u) ckk = ckk * TT(k - idx + u) / TT(u);
        TT rp = 1;
        for (int u = 0; u < k - idx; ++u) rp *= r;
        const TT want = dc * ckk * rp;
        const TT got = D[static_cast<std::size_t>(idx)];
        if (std::abs(got - want) > TT(1e-9) * (TT(1) + std::abs(got) + std::abs(want)))
            return NIL;
    }
    cf /= dc;
    const int degP = static_cast<int>(P.size()) - 1;
    std::vector<TT> pj(static_cast<std::size_t>(degP + 1), TT(0));
    for (int j = 0; j <= degP; ++j) {
        TT sum = 0;
        for (int ii = j; ii <= degP; ++ii) {
            TT ckk = 1;
            for (int u = 1; u <= j; ++u) ckk = ckk * TT(ii - j + u) / TT(u);
            TT rp = 1;
            for (int u = 0; u < ii - j; ++u) rp *= -r;
            sum += P[static_cast<std::size_t>(ii)] * ckk * rp;
        }
        pj[static_cast<std::size_t>(j)] = sum;
    }
    TT maxPj = 0;
    for (TT v : pj) maxPj = std::max(maxPj, std::abs(v));
    const TT guard = TT(1e4) * (TT(1) + maxP);
    if (maxPj > guard) return NIL;
    if (k - 1 <= degP && std::abs(pj[static_cast<std::size_t>(k - 1)]) >
                             TT(1e-9) * (TT(1) + maxPj))
        return NIL;
    const Id M = r == 0 ? X : add(X, C(r));
    auto powM = [&](int e) -> Id {
        if (e == 0) return cst(1);
        if (e > 0) return ipw(M, e);
        return dv(cst(1), ipw(M, -e));
    };
    Id V = NIL;
    for (int j = 0; j <= degP; ++j) {
        if (j == k - 1) continue;
        const TT vj = pj[static_cast<std::size_t>(j)] / TT(j - k + 1);
        if (vj == 0) continue;
        if (std::abs(vj) > guard) return NIL;
        Id term = mul(C(vj), powM(j - k + 1));
        V = V == NIL ? term : add(V, term);
    }
    if (V == NIL) return NIL;
    // Remainder in the M basis (not via expanded ratIntegrate, whose
    // Hermite system lost ~1e-12 on (x+2)*atan(x)/(2-x)^4):
    // pL/(1+L^2) = (1/pL)/(u^2+a^2), u = M-d0 = L/pL, a = 1/|pL|.
    const TT d0 = r - qL / pL;
    const TT a2 = TT(1) / (pL * pL);
    const TT av = TT(1) / std::abs(pL);
    const Id U = d0 == 0 ? M : sub(M, C(d0));
    const Id Qn = add(ipw(U, 2), C(a2));
    const Id atanUa = mk(Op::Atan, dv(U, C(av)));
    const Id lnQ = lnAbs(Qn);
    const Id lnM = lnAbs(M);
    const TT coefGuard = TT(1e5) * (TT(1) + maxP);
    Id rem = NIL;
    auto addRem = [&](TT coef, Id node) -> bool {
        if (coef == 0) return true;
        if (std::abs(coef) > coefGuard) return false;
        Id term = mul(C(coef / pL), node);
        rem = rem == NIL ? term : add(rem, term);
        return true;
    };
    // J_n = int u^n/(u^2+a^2) du, built by the two-step recurrence
    std::function<Id(int)> Jn = [&](int n) -> Id {
        if (n == 0) return mul(C(TT(1) / av), atanUa);
        if (n == 1) return mul(cst(0.5L), lnQ);
        return sub(dv(ipw(U, n - 1), C(TT(n - 1))), mul(C(a2), Jn(n - 2)));
    };
    for (int j = 0; j <= degP; ++j) {
        if (j == k - 1) continue;
        const TT vj = pj[static_cast<std::size_t>(j)] / TT(j - k + 1);
        if (vj == 0) continue;
        const int e = j - k + 1;
        if (e >= 0) {
            for (int n = 0; n <= e; ++n) {
                TT ckk = 1;
                for (int u2 = 1; u2 <= n; ++u2) ckk = ckk * TT(e - n + u2) / TT(u2);
                TT dp = 1;
                for (int u2 = 0; u2 < e - n; ++u2) dp *= d0;
                if (!addRem(vj * ckk * dp, Jn(n))) return NIL;
            }
        } else {
            const int m = -e;
            // 1/(M^m Q) = sum_s c_s/M^s + (alpha*M+beta)/Q,
            // Q = M^2 - 2 d0 M + (d0^2+a^2); solve the (m+2) system
            const int N = m + 2;
            std::vector<std::vector<TT>> A(static_cast<std::size_t>(N),
                                           std::vector<TT>(static_cast<std::size_t>(N + 1), TT(0)));
            const TT q0 = d0 * d0 + a2, q1 = TT(-2) * d0;
            for (int si = 0; si < m; ++si) {  // c_{si+1} * M^{m-1-si} * Q
                const int base = m - 1 - si;
                A[static_cast<std::size_t>(base)][static_cast<std::size_t>(si)] += q0;
                A[static_cast<std::size_t>(base + 1)][static_cast<std::size_t>(si)] += q1;
                A[static_cast<std::size_t>(base + 2)][static_cast<std::size_t>(si)] += TT(1);
            }
            A[static_cast<std::size_t>(m)][static_cast<std::size_t>(m + 1)] += TT(1);      // beta*M^m
            A[static_cast<std::size_t>(m + 1)][static_cast<std::size_t>(m)] += TT(1);      // alpha*M^{m+1}
            A[0][static_cast<std::size_t>(N)] = TT(1);
            for (int col = 0; col < N; ++col) {
                int piv = col;
                for (int row = col + 1; row < N; ++row)
                    if (std::abs(A[static_cast<std::size_t>(row)][static_cast<std::size_t>(col)]) >
                        std::abs(A[static_cast<std::size_t>(piv)][static_cast<std::size_t>(col)])) piv = row;
                if (std::abs(A[static_cast<std::size_t>(piv)][static_cast<std::size_t>(col)]) < TT(1e-300)) return NIL;
                std::swap(A[static_cast<std::size_t>(piv)], A[static_cast<std::size_t>(col)]);
                for (int row = col + 1; row < N; ++row) {
                    const TT fct = A[static_cast<std::size_t>(row)][static_cast<std::size_t>(col)] /
                                   A[static_cast<std::size_t>(col)][static_cast<std::size_t>(col)];
                    for (int cc = col; cc <= N; ++cc)
                        A[static_cast<std::size_t>(row)][static_cast<std::size_t>(cc)] -=
                            fct * A[static_cast<std::size_t>(col)][static_cast<std::size_t>(cc)];
                }
            }
            std::vector<TT> sol(static_cast<std::size_t>(N), TT(0));
            for (int row = N - 1; row >= 0; --row) {
                TT sum = A[static_cast<std::size_t>(row)][static_cast<std::size_t>(N)];
                for (int cc = row + 1; cc < N; ++cc)
                    sum -= A[static_cast<std::size_t>(row)][static_cast<std::size_t>(cc)] * sol[static_cast<std::size_t>(cc)];
                sol[static_cast<std::size_t>(row)] = sum / A[static_cast<std::size_t>(row)][static_cast<std::size_t>(row)];
            }
            for (int si = 0; si < m; ++si) {
                const int sIdx = si + 1;
                const TT cs = vj * sol[static_cast<std::size_t>(si)];
                if (sIdx == 1) { if (!addRem(cs, lnM)) return NIL; }
                else if (!addRem(cs / TT(1 - sIdx), powM(1 - sIdx))) return NIL;
            }
            const TT alpha = vj * sol[static_cast<std::size_t>(m)];
            const TT beta = vj * sol[static_cast<std::size_t>(m + 1)];
            if (!addRem(alpha / TT(2), lnQ)) return NIL;
            if (!addRem((alpha * d0 + beta) / av, atanUa)) return NIL;
        }
    }
    if (rem == NIL) return NIL;
    return mul(C(cf), sub(mul(F, V), rem));
}
// expoente de x num fator: Var/PowI(X,n)/Pow(X,r)/Sqrt(X) -> m; -1 via Div tratada fora
template <typename TT> inline bool Engine::xPowExpT(Id f, TT& m) const {
    const Node fn = t[f];
    if (fn.op == Op::Var) { m = TT(1); return true; }
    if (fn.op == Op::PowI && t[fn.a].op == Op::Var) { m = static_cast<TT>(fn.n); return true; }
    if (fn.op == Op::Pow && t[fn.a].op == Op::Var && !t[fn.b].hasX) { m = static_cast<TT>(t[fn.b].v); return true; }
    if (fn.op == Op::Sqrt && t[fn.a].op == Op::Var) { m = TT(0.5); return true; }
    return false;
}
template <typename TT> inline Id Engine::monoLnPowAntider(TT cf, TT m, Id w, TT d, Id U, int k) {
    if (k < 1 || k > 16 || cf == TT(0)) return NIL;
    if (m == TT(-1)) return mul(cst(cf / TT(k + 1)), ipw(U, k + 1));
    const TT s = m + TT(1);
    if (std::abs(s) < TT(0.25)) return NIL;
    Id sum = NIL;
    TT fall = TT(1), spow = s;
    for (int j = 0; j <= k; ++j) {
        TT coef = fall / spow;
        if (j % 2) coef = -coef;
        sum = plus(sum, (k - j == 0) ? cst(coef) : mul(cst(coef), ipw(U, k - j)));
        fall *= TT(k - j);
        spow *= s;
    }
    const TT sr = std::round(s);
    const bool sInt = (s == sr) && std::abs(sr) <= TT(64);
    const Id wp = sInt ? ipw(w, static_cast<int>(sr)) : mk(Op::Pow, w, cst(s));
    const TT ds = sInt ? powiT<TT>(d, static_cast<int>(sr)) : std::pow(d, s);
    if (ds == TT(0) || !std::isfinite(static_cast<double>(ds))) return NIL;
    return mul(cst(cf / ds), mul(wp, sum));
}
// polinomio em `var` (coeficientes em TT, menor grau primeiro), grau <= 16
template <typename TT> inline bool Engine::polyInNodeT(Id i, Id var, std::vector<TT>& c, int depth) const {
    if (depth > 40) return false;
    if (i == var) { c = {TT(0), TT(1)}; return true; }
    const Node nd = t[i];
    std::vector<TT> p, q;
    switch (nd.op) {
        case Op::Const: c = {static_cast<TT>(nd.v)}; return true;
        case Op::Neg:
            if (!polyInNodeT<TT>(nd.a, var, c, depth + 1)) return false;
            for (TT& v : c) v = -v;
            return true;
        case Op::Add: case Op::Sub:
            if (!polyInNodeT<TT>(nd.a, var, p, depth + 1) || !polyInNodeT<TT>(nd.b, var, q, depth + 1)) return false;
            c.assign(std::max(p.size(), q.size()), TT(0));
            for (std::size_t j = 0; j < p.size(); ++j) c[j] += p[j];
            for (std::size_t j = 0; j < q.size(); ++j) c[j] += nd.op == Op::Add ? q[j] : -q[j];
            return true;
        case Op::Mul:
            if (!polyInNodeT<TT>(nd.a, var, p, depth + 1) || !polyInNodeT<TT>(nd.b, var, q, depth + 1)) return false;
            if (p.size() + q.size() > 17) return false;
            c.assign(p.size() + q.size() - 1, TT(0));
            for (std::size_t a = 0; a < p.size(); ++a)
                for (std::size_t b = 0; b < q.size(); ++b) c[a + b] += p[a] * q[b];
            return true;
        case Op::Div:
            if (!polyInNodeT<TT>(nd.a, var, p, depth + 1) || t[nd.b].hasX || t[nd.b].v == 0) return false;
            c = p;
            for (TT& v : c) v /= static_cast<TT>(t[nd.b].v);
            return true;
        case Op::PowI: {
            if (nd.n < 0 || nd.n > 16) return false;
            if (!polyInNodeT<TT>(nd.a, var, p, depth + 1)) return false;
            c = {TT(1)};
            for (int e = 0; e < nd.n; ++e) {
                if (c.size() + p.size() > 17) return false;
                std::vector<TT> r(c.size() + p.size() - 1, TT(0));
                for (std::size_t a = 0; a < c.size(); ++a)
                    for (std::size_t b = 0; b < p.size(); ++b) r[a + b] += c[a] * p[b];
                c = r;
            }
            return true;
        }
        default: return false;
    }
}
// cf·x^m·ln(w)^k no antiderMul (k >= 2; k = 1 fica nas partes antigas)
template <typename TT> inline Id Engine::monoLnPowMulT(Node nd) {
    for (int side = 0; side < 2; ++side) {
        const Id f = side == 0 ? nd.a : nd.b, g = side == 0 ? nd.b : nd.a;
        Id U, w; int k;
        if (!lnPowOf(g, U, w, k) || k < 2) continue;
        TT d;
        if (!cxOfT<TT>(w, d)) continue;
        TT cf = TT(0), m = TT(0);
        bool ok = false;
        if (!t[f].hasX && t[f].op == Op::Const) { cf = static_cast<TT>(t[f].v); m = TT(0); ok = true; }
        else {
            int kk;
            if (monoT<TT>(f, cf, kk)) { m = static_cast<TT>(kk); ok = true; }
            else if (xPowExpT<TT>(f, m)) { cf = TT(1); ok = true; }
            else if (t[f].op == Op::Div && !t[t[f].a].hasX) {
                TT me;
                if (xPowExpT<TT>(t[f].b, me)) { cf = static_cast<TT>(t[t[f].a].v); m = -me; ok = true; }
            }
        }
        if (ok) if (Id r = monoLnPowAntider<TT>(cf, m, w, d, U, k); r != NIL) return r;
    }
    return NIL;
}
// no caso Div (fim, antes de divSpecial): P(ln w)/(c·x) e
// cf·ln(w)^k/x^m (k >= 2, m != 1; m = 1 cai no P(ln w) acima)
template <typename TT> inline Id Engine::monoLnPowDivT(Node nd) {
    // denominador c·x: escala tal que o integrando vira escala·P(U)/x
    TT scale = TT(0);
    bool isCx = false;
    const Node dn = t[nd.b];
    if (dn.op == Op::Var) { scale = TT(1); isCx = true; }
    else if (dn.op == Op::Mul) {
        if (t[dn.a].op == Op::Var && !t[dn.b].hasX && t[dn.b].v != 0) { scale = TT(1) / static_cast<TT>(t[dn.b].v); isCx = true; }
        else if (t[dn.b].op == Op::Var && !t[dn.a].hasX && t[dn.a].v != 0) { scale = TT(1) / static_cast<TT>(t[dn.a].v); isCx = true; }
    } else if (dn.op == Op::Div && dn.a != NIL && t[dn.a].op == Op::Var && !t[dn.b].hasX && t[dn.b].v != 0) {
        scale = static_cast<TT>(t[dn.b].v); isCx = true;
    }
    if (isCx) {
        const Id U = findLnNode(nd.a);
        if (U != NIL) {
            TT d;
            // aninhado (rodada 343): U = ln(V), V = ln(w), w = d·x:
            // ∫P(U)/x dx com t = V (dt = dx/x) vira ∫P(ln t) dt, a
            // forma monoLnPow com m = 0 na variavel t — fecha
            // ln(ln x)^k/x do Timofeev (antes: quadratura errada
            // atravessando a singularidade em x = 1).
            if (!cxOfT<TT>(t[U].a, d) && t[t[U].a].op == Op::Ln) {
                const Id V = t[U].a;
                TT d2;
                if (cxOfT<TT>(t[V].a, d2)) {
                    std::vector<TT> co;
                    if (polyInNodeT<TT>(nd.a, U, co) && co.size() >= 2 && co.size() <= 17) {
                        Id sum = NIL;
                        if (co[0] != TT(0)) sum = plus(sum, mul(cst(co[0]), V));
                        for (std::size_t j = 1; j < co.size(); ++j) {
                            if (co[j] == TT(0)) continue;
                            Id term = monoLnPowAntider<TT>(co[j], TT(0), V, TT(1), U, static_cast<int>(j));
                            if (term == NIL) return NIL;
                            sum = plus(sum, term);
                        }
                        if (sum != NIL) return mul(cst(scale), sum);
                    }
                }
            }
            if (cxOfT<TT>(t[U].a, d)) {
                std::vector<TT> co;
                if (polyInNodeT<TT>(nd.a, U, co) && co.size() >= 2 && co.size() <= 17) {
                    Id sum = NIL;
                    for (std::size_t j = 1; j < co.size(); ++j) {
                        if (co[j] == TT(0)) continue;
                        sum = plus(sum, mul(cst(co[j] / TT(static_cast<int>(j) + 1)), ipw(U, static_cast<int>(j) + 1)));
                    }
                    // termo constante j=0: ∫co[0]/x dx = co[0]·ln|x|
                    if (co[0] != TT(0)) sum = plus(sum, mul(cst(co[0]), lnAbs(X)));
                    if (sum != NIL) return mul(cst(scale), sum);
                }
            }
        }
    }
    // cf·ln(w)^k / x^m
    {
        Id U, w; int k;
        Id numF = nd.a;
        TT cf = TT(1);
        const Node na = t[nd.a];
        if (na.op == Op::Mul) {
            if (t[na.a].op == Op::Const && lnPowOf(na.b, U, w, k)) { cf = static_cast<TT>(t[na.a].v); numF = na.b; }
            else if (t[na.b].op == Op::Const && lnPowOf(na.a, U, w, k)) { cf = static_cast<TT>(t[na.b].v); numF = na.a; }
            else return NIL;
        } else if (!lnPowOf(nd.a, U, w, k)) return NIL;
        if (k < 1) return NIL;
        TT d;
        if (!cxOfT<TT>(w, d)) return NIL;
        TT m = TT(0);
        bool ok = false;
        if (xPowExpT<TT>(nd.b, m)) { ok = true; }
        else if (dn.op == Op::Mul) {
            if (t[dn.a].op == Op::Var && !t[dn.b].hasX && t[dn.b].v != 0) { cf /= static_cast<TT>(t[dn.b].v); m = TT(1); ok = true; }
            else if (t[dn.b].op == Op::Var && !t[dn.a].hasX && t[dn.a].v != 0) { cf /= static_cast<TT>(t[dn.a].v); m = TT(1); ok = true; }
        }
        if (ok && m != TT(1)) return monoLnPowAntider<TT>(cf, -m, w, d, U, k);
        if (ok && m == TT(1)) return monoLnPowAntider<TT>(cf, TT(-1), w, d, U, k);
    }
    return NIL;
}
// base constante positiva em Pow(c, L), L linear em x com a != 0 ?
// (c^x, e^x: o integrador so conhece Exp(L); sem normalizar, tudo cai
// em quadratura — rodada 352.)
inline bool Engine::hasExpNode(Id i, int depth) const {
    if (depth > 40) return false;
    const Node nd = t[i];
    if (nd.op == Op::Exp) return true;
    switch (nd.op) {
        case Op::Const: case Op::Var: case Op::VarY: case Op::VarYp:
        case Op::VarZ: case Op::VarU: return false;
        case Op::Add: case Op::Sub: case Op::Mul: case Op::Div: case Op::Pow:
        case Op::Hypot: case Op::Atan2: case Op::Max: case Op::Min:
            return hasExpNode(nd.a, depth + 1) || hasExpNode(nd.b, depth + 1);
        case Op::Int:
            return hasExpNode(nd.a, depth + 1) || hasExpNode(nd.b, depth + 1) ||
                   hasExpNode(nd.c, depth + 1);
        default:
            return hasExpNode(nd.a, depth + 1);
    }
}
inline bool Engine::hasExpBasePow(Id i, int depth) const {
    if (depth > 40) return false;
    const Node nd = t[i];
    if (nd.op == Op::Pow && t[nd.a].op == Op::Const && t[nd.b].hasX) {
        const long double cv = t[nd.a].v;
        double a, b;
        if (cv > 0 && cv != 1.0L && lin(nd.b, a, b) && a != 0) return true;
    }
    // Rodada 357: os mesmos padroes com Exp() escrito por extenso
    // (sem Pow(c, L) a normalizacao da 352/356 nem disparava):
    // PowI(Exp, n), Pow(Exp, r const), (Exp +- Exp/const)^n n em
    // [2,4], Exp*Exp / Exp/Exp e (soma com Exp)*Exp.
    if (nd.op == Op::PowI && nd.n != 0 && t[nd.a].op == Op::Exp) return true;
    if (nd.op == Op::Pow && t[nd.a].op == Op::Exp && t[nd.b].op == Op::Const) return true;
    if (nd.op == Op::PowI && nd.n >= 2 && nd.n <= 4 &&
        (t[nd.a].op == Op::Add || t[nd.a].op == Op::Sub) &&
        (t[t[nd.a].a].op == Op::Exp || t[t[nd.a].b].op == Op::Exp)) return true;
    if (nd.op == Op::Mul && hasExpNode(nd.a, depth + 1) && hasExpNode(nd.b, depth + 1)) return true;
    if (nd.op == Op::Div && (t[nd.b].op == Op::Exp ||
        (hasExpNode(nd.a, depth + 1) && hasExpNode(nd.b, depth + 1)))) return true;
    switch (nd.op) {
        case Op::Const: case Op::Var: case Op::VarY: case Op::VarYp:
        case Op::VarZ: case Op::VarU: return false;
        case Op::Add: case Op::Sub: case Op::Mul: case Op::Div: case Op::Pow:
        case Op::Hypot: case Op::Atan2: case Op::Max: case Op::Min:
            return hasExpBasePow(nd.a, depth + 1) || hasExpBasePow(nd.b, depth + 1);
        case Op::Int:
            return hasExpBasePow(nd.a, depth + 1) || hasExpBasePow(nd.b, depth + 1) ||
                   hasExpBasePow(nd.c, depth + 1);
        default:
            return hasExpBasePow(nd.a, depth + 1);
    }
}
// Funde produtos/quocientes/potencias de Exp num so Exp (rodada 356):
// PowI(Exp(L),n) -> Exp(n*L); Exp(a)*Exp(b) -> Exp(a+b);
// Exp(a)/Exp(b) -> Exp(a-b). So mexe no que casa; o resto volta igual.
// Exp de argumento linear nulo (cancelamento exato na fusao, ex.:
// 2^(-4x)*2^(4x)) vira cst(1) — a regra de Exp exige inclinacao != 0
// e devolveria NIL (rodada 356).
inline Id Engine::mkExpM(Id arg) {
    double a, b;
    if (lin(arg, a, b) && a == 0 && b == 0) return cst(1);
    return mk(Op::Exp, arg);
}
inline void Engine::collectMul(Id i, std::vector<Id>& fac, int depth, bool& neg) {
    if (depth > 40) { fac.push_back(i); return; }
    if (t[i].op == Op::Mul) {
        collectMul(t[i].a, fac, depth + 1, neg);
        collectMul(t[i].b, fac, depth + 1, neg);
    } else if (t[i].op == Op::Neg) {
        neg = !neg;
        collectMul(t[i].a, fac, depth + 1, neg);
    } else fac.push_back(i);
}
inline Id Engine::expMerge(Id i, bool& changed, int depth) {
    if (depth > 40) return i;
    const Node nd = t[i];
    if (nd.op == Op::PowI && nd.n != 0 && t[nd.a].op == Op::Exp) {
        changed = true;
        return mkExpM( mul(cst((long double)nd.n), t[nd.a].a));
    }
    if (nd.op == Op::Mul) {
        // Achata a arvore de Mul (aninhada a esquerda: 2*E1*E2 chega
        // como Mul(Mul(2,E1),E2)), processa cada fator e funde todos
        // os Exp num so (rodada 356, correcao da 1a versao).
        std::vector<Id> fac;
        bool neg = false;
        collectMul(i, fac, 0, neg);
        std::vector<Id> rest;
        Id expArg = NIL;
        int nExp = 0;
        bool anyCh = false;
        for (Id f : fac) {
            bool cf = false;
            Id pf = expMerge(f, cf, depth + 1);
            if (cf) anyCh = true;
            if (t[pf].op == Op::Exp) {
                expArg = nExp ? add(expArg, t[pf].a) : t[pf].a;
                ++nExp;
            } else rest.push_back(pf);
        }
        if (!nExp) {
            if (!anyCh && !neg) return i;
            changed = true;
            Id r = rest[0];
            for (size_t k = 1; k < rest.size(); ++k) r = mul(r, rest[k]);
            return neg ? ng(r) : r;
        }
        const Id E = mkExpM( expArg);
        // Exp fundido * (soma) -> soma de produtos (cada um funde de
        // novo): (E1+E2)*E3 vira Exp(L1+L3)+Exp(L2+L3) (rodada 356).
        for (size_t k = 0; k < rest.size(); ++k) {
            if (t[rest[k]].op == Op::Add || t[rest[k]].op == Op::Sub) {
                Id P = E;
                for (size_t m = 0; m < rest.size(); ++m)
                    if (m != k) P = mul(P, rest[m]);
                bool c3 = false, c4 = false;
                Id p1 = expMerge(mul(P, t[rest[k]].a), c3, depth + 1);
                Id p2 = expMerge(mul(P, t[rest[k]].b), c4, depth + 1);
                changed = true;
                Id rr = t[rest[k]].op == Op::Add ? add(p1, p2) : sub(p1, p2);
                return neg ? ng(rr) : rr;
            }
        }
        if (nExp == 1 && !anyCh && !neg) return i;
        changed = true;
        Id r = E;
        for (Id f : rest) r = mul(f, r);
        return neg ? ng(r) : r;
    }
    if (nd.op == Op::Div) {
        bool c1 = false, c2 = false;
        Id a = expMerge(nd.a, c1, depth + 1), b = expMerge(nd.b, c2, depth + 1);
        if (c1 || c2) changed = true;
        if (t[a].op == Op::Exp && t[b].op == Op::Exp) {
            changed = true;
            return mkExpM( sub(t[a].a, t[b].a));
        }
        return (c1 || c2) ? dv(a, b) : i;
    }
    if (nd.op == Op::Neg) {
        bool c1 = false;
        Id a = expMerge(nd.a, c1, depth + 1);
        if (c1) { changed = true; return ng(a); }
        return i;
    }
    return i;
}
// Pow(c, L) -> Exp(ln(c) * L) recursivo; subarvores sem conversao
// devolvem o Id original (changed=false).
inline Id Engine::expBaseNorm(Id i, int depth, bool& changed) {
    if (depth > 40) return i;
    const Node nd = t[i];
    if (nd.op == Op::Pow && t[nd.a].op == Op::Const && t[nd.b].hasX) {
        const long double cv = t[nd.a].v;
        double a, b;
        if (cv > 0 && cv != 1.0L && lin(nd.b, a, b) && a != 0) {
            bool ch2 = false;
            const Id e2 = expBaseNorm(nd.b, depth + 1, ch2);
            changed = true;
            const long double lc = kPrecise ? logl(cv) : (long double)std::log((double)cv);
            return mkExpM( mul(cst(lc), e2));
        }
    }
    auto rec = [&](Id ch) { bool c2 = false; Id r = expBaseNorm(ch, depth + 1, c2); if (c2) changed = true; return r; };
    switch (nd.op) {
        case Op::Const: case Op::Var: case Op::VarY: case Op::VarYp:
        case Op::VarZ: case Op::VarU: return i;
        case Op::Add: { Id a2 = rec(nd.a), b2 = rec(nd.b); return changed ? add(a2, b2) : i; }
        case Op::Sub: { Id a2 = rec(nd.a), b2 = rec(nd.b); return changed ? sub(a2, b2) : i; }
        case Op::Mul: {
            Id a2 = rec(nd.a), b2 = rec(nd.b);
            const bool chRec = changed;
            // Rodada 357: fundir mesmo sem conversao nos filhos
            // (exp(x)*exp(2x) escritos por extenso); expMerge so
            // marca changed quando funde/distribui de fato.
            bool cm = false;
            Id r = expMerge(mul(a2, b2), cm);
            if (cm) changed = true;
            return (chRec || cm) ? r : i;
        }
        case Op::Div: {
            Id a2 = rec(nd.a), b2 = rec(nd.b);
            const bool chRec = changed;
            // a/Exp(L) -> a*Exp(-L): as regras de Mul (expTrig etc.)
            // so casam com o fator no numerador (sin(x)/e^x, rodada 352;
            // sin(x)/exp(x) por extenso, rodada 357).
            Id r;
            bool conv = false;
            if (t[b2].op == Op::Exp) { r = mul(a2, mkExpM( ng(t[b2].a))); conv = true; }
            else r = dv(a2, b2);
            bool cm = false;
            Id r2 = expMerge(r, cm);
            if (cm || conv) changed = true;
            return (chRec || cm || conv) ? r2 : i;
        }
        case Op::Pow: {
            Id a2 = rec(nd.a), b2 = rec(nd.b);
            // Pow(Exp(L), r) com r constante -> Exp(r*L) (rodada 356).
            if (t[a2].op == Op::Exp && t[b2].op == Op::Const) {
                changed = true;
                return mkExpM( mul(cst(t[b2].v), t[a2].a));
            }
            return changed ? mk(Op::Pow, a2, b2) : i;
        }
        case Op::Hypot: { Id a2 = rec(nd.a), b2 = rec(nd.b); return changed ? mk(Op::Hypot, a2, b2) : i; }
        case Op::Atan2: { Id a2 = rec(nd.a), b2 = rec(nd.b); return changed ? mk(Op::Atan2, a2, b2) : i; }
        case Op::Max: { Id a2 = rec(nd.a), b2 = rec(nd.b); return changed ? mk(Op::Max, a2, b2) : i; }
        case Op::Min: { Id a2 = rec(nd.a), b2 = rec(nd.b); return changed ? mk(Op::Min, a2, b2) : i; }
        case Op::PowI: {
            Id a2 = rec(nd.a);
            const Node ab = t[a2];
            // PowI(Exp(L), n) -> Exp(n*L) (rodada 356: (2^x)^2, (e^x)^3...)
            if (nd.n != 0 && ab.op == Op::Exp) {
                changed = true;
                return mkExpM( mul(cst((long double)nd.n), ab.a));
            }
            // (Exp +- Exp/const)^n, n em [2,4]: expansao binomial com
            // cada termo fundido num so Exp (rodada 356:
            // (2^(23x)+2^(41x))^2, (2^x-3^x)^2/(2^x*3^x)...). Exata —
            // se nao integrar, o chamador volta a arvore original.
            if (nd.n >= 2 && nd.n <= 4 && (ab.op == Op::Add || ab.op == Op::Sub)) {
                auto okSide = [&](Id s) { return t[s].op == Op::Exp || !t[s].hasX; };
                if (okSide(ab.a) && okSide(ab.b)) {
                    const bool isSub = ab.op == Op::Sub;
                    const int n = nd.n;
                    static const long double C[5][5] = {{1}, {1, 1}, {1, 2, 1}, {1, 3, 3, 1}, {1, 4, 6, 4, 1}};
                    Id sum = ab.a;
                    bool first = true;
                    for (int j = 0; j <= n; ++j) {
                        Id term = cst(C[n][j]);
                        if (j > 0) term = mul(term, ipw(ab.a, j));
                        if (n - j > 0) term = mul(term, ipw(ab.b, n - j));
                        if (isSub && ((n - j) % 2 == 1)) term = ng(term);
                        bool cm = false;
                        term = expMerge(term, cm);
                        if (first) { sum = term; first = false; }
                        else sum = add(sum, term);
                    }
                    changed = true;
                    return sum;
                }
            }
            if (!changed) return i;
            Id r = mk(Op::PowI, a2, 0, 0, nd.n);
            bool cm = false;
            Id r2 = expMerge(r, cm);
            if (cm) changed = true;
            return r2;
        }
        case Op::Int: { Id a2 = rec(nd.a), b2 = rec(nd.b), c2 = rec(nd.c); return changed ? mk(Op::Int, a2, b2, c2, nd.n) : i; }
        // Binary special-function nodes: rebuild with both
        // children (round 503; unary default would corrupt).
        case Op::CDilog: { Id a2 = rec(nd.a), b2 = rec(nd.b); return changed ? cdilogNode(a2, b2, nd.v == 2.0L ? 2 : 1) : i; }
        case Op::CGammaInc: { Id a2 = rec(nd.a), b2 = rec(nd.b); return changed ? cgammaincNode(a2, b2, nd.v == 2.0L ? 2 : 1) : i; }
        case Op::Hyp2F1: { Id a2 = rec(nd.a), b2 = rec(nd.b); return changed ? hypNode(hypParams[static_cast<std::size_t>(nd.n)], a2, b2, nd.v == 2.0L ? 2 : 1) : i; }
        case Op::AppellF1: { Id a2 = rec(nd.a), b2 = rec(nd.b); return changed ? appellNode(appellParams[static_cast<std::size_t>(nd.n)], a2, b2) : i; }
        case Op::SHyp2F1: { const auto p = symHypParams[static_cast<std::size_t>(nd.n)]; Id a2 = rec(nd.a); return changed ? shypNode(p[0], p[1], p[2], a2) : i; }
        case Op::SCHyp2F1: { const auto p = symCHypParams[static_cast<std::size_t>(nd.n)]; Id a2 = rec(nd.a), b2 = rec(nd.b); return changed ? schypNode(p, a2, b2, nd.v == 2.0L ? 2 : 1) : i; }
        default: { Id a2 = rec(nd.a); return changed ? mk(nd.op, a2) : i; }
    }
}
// Round 484 (heavy pass, item 2 part 20): nested-root asin family
//   cf / ((A + B*L^(2n)) * sqrt((A + B*L^(2n))^(1/n) - C*L^2)),
// L = p*x+q affine (p > 0 wlog, B = sign of the leading
// coefficient), n in 2..6, A != 0, C > 0, both polynomial factors
// recognised from coefficients (expanded spellings included).
// With y = sqrt(C)*L/(A+B*L^(2n))^(1/(2n)) one has
// y' = sqrt(C)*p*A/(A+B*L^(2n))^((2n+1)/(2n)) (B cancels) and
// 1-y^2 = ((A+B*L^(2n))^(1/n) - C*L^2)/(A+B*L^(2n))^(1/n), so
// d asin(y)/dx is exactly the integrand times sqrt(C)*p*A.
// The mirror radicand sqrt(C*L^2 - (A+B*L^(2n))^(1/n)) gives
// acosh(y) the same way. Domain/branch: P = A+B*L^(2n) > 0 and
// the radicand > 0 (asin form, |y| < 1 there); acosh form needs
// y > 1, i.e. L > 0 on top of the radicand being positive.
// Covers the Timofeev lines 1/((1+x^4)*sqrt(sqrt(1+x^4)-x^2))
// (n = 2) and 1/((1+x^6)*((1+x^6)^(1/3)-x^2)^(1/2)) (n = 3).
template <typename TT> inline Id Engine::nestedRootAsinAntiderT(Id i) {
    struct Atom { Id node; long long en, ed; };
    std::vector<Atom> atoms;
    TT cf = TT(1);
    auto normE = [](long long& en, long long& ed) {
        if (ed < 0) { en = -en; ed = -ed; }
        const long long g = std::gcd(en < 0 ? -en : en, ed);
        if (g > 1) { en /= g; ed /= g; }
    };
    std::function<bool(Id, long long, long long, int)> collect =
        [&](Id f, long long en, long long ed, int depth) -> bool {
        if (depth > 40 || ed > 36 || en > 36 || en < -36) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L)
                return false;
            if (v < 0.0L && ed != 1) return false;
            const long double pw = powl(fabsl(v),
                static_cast<long double>(en) / static_cast<long double>(ed));
            if (!std::isfinite(static_cast<double>(pw)) || pw == 0.0L)
                return false;
            cf *= static_cast<TT>((v < 0.0L && (en & 1LL)) ? -pw : pw);
            return std::isfinite(static_cast<double>(cf)) && cf != TT(0);
        }
        switch (fn.op) {
            case Op::Neg:
                if (ed != 1) return false;
                if (en & 1LL) cf = -cf;
                return collect(fn.a, en, ed, depth + 1);
            case Op::Mul:
                return collect(fn.a, en, ed, depth + 1) &&
                       collect(fn.b, en, ed, depth + 1);
            case Op::Div:
                return collect(fn.a, en, ed, depth + 1) &&
                       collect(fn.b, -en, ed, depth + 1);
            case Op::PowI: {
                long long e2 = en * fn.n, d2 = ed;
                normE(e2, d2);
                return collect(fn.a, e2, d2, depth + 1);
            }
            case Op::Sqrt: {
                long long e2 = en, d2 = ed * 2;
                normE(e2, d2);
                return collect(fn.a, e2, d2, depth + 1);
            }
            case Op::Cbrt: {
                long long e2 = en, d2 = ed * 3;
                normE(e2, d2);
                return collect(fn.a, e2, d2, depth + 1);
            }
            case Op::Pow: {
                if (t[fn.b].hasX) return false;
                const long double ev = static_cast<long double>(t[fn.b].v);
                for (int qq = 1; qq <= 12; ++qq) {
                    const long double pp = roundl(ev * qq);
                    if (fabsl(ev - pp / qq) <=
                        1e-12L * std::max(1.0L, fabsl(ev))) {
                        long long e2 = en * static_cast<long long>(pp);
                        long long d2 = ed * qq;
                        normE(e2, d2);
                        return collect(fn.a, e2, d2, depth + 1);
                    }
                }
                return false;
            }
            default:
                atoms.push_back({f, en, ed});
                return atoms.size() <= 2;
        }
    };
    if (!collect(i, 1, 1, 0) || atoms.size() != 2) return NIL;
    const Atom* pAtom = nullptr;
    const Atom* rAtom = nullptr;
    for (const Atom& at : atoms) {
        if (at.en == -1 && at.ed == 1 && !pAtom) pAtom = &at;
        else if (at.en == -1 && at.ed == 2 && !rAtom) rAtom = &at;
        else return NIL;
    }
    if (!pAtom || !rAtom) return NIL;
    auto close = [](TT x, TT y) {
        return fabsl(static_cast<long double>(x - y)) <=
               1e-9L * (1.0L + fabsl(static_cast<long double>(y)));
    };
    // Parse P = A + B*(p*x+q)^(2n) from its coefficients.
    std::vector<TT> pc;
    if (!polyCoefT<TT>(pAtom->node, pc)) return NIL;
    while (pc.size() > 1 && pc.back() == TT(0)) pc.pop_back();
    const int d = static_cast<int>(pc.size()) - 1;
    if (d < 4 || d > 12 || (d & 1)) return NIL;
    const int n = d / 2;
    const TT cn = pc[static_cast<std::size_t>(d)];
    if (cn == TT(0)) return NIL;
    const TT B = cn > TT(0) ? TT(1) : TT(-1);
    const TT p = static_cast<TT>(powl(fabsl(static_cast<long double>(cn)),
                                      1.0L / d));
    if (p == TT(0)) return NIL;
    TT pd1 = TT(1);
    for (int j = 0; j < d - 1; ++j) pd1 *= p;
    const TT q = pc[static_cast<std::size_t>(d - 1)] / (B * TT(d) * pd1);
    TT binom = TT(1);
    for (int j = d; j >= 1; --j) {
        if (j < d) binom = binom * TT(j + 1) / TT(d - j);
        TT pj = TT(1), qdj = TT(1);
        for (int e = 0; e < j; ++e) pj *= p;
        for (int e = 0; e < d - j; ++e) qdj *= q;
        if (!close(pc[static_cast<std::size_t>(j)], B * binom * pj * qdj))
            return NIL;
    }
    TT qd = TT(1);
    for (int e = 0; e < d; ++e) qd *= q;
    const TT A = pc[0] - B * qd;
    if (A == TT(0)) return NIL;
    // Parse the radicand R = +/-(S - C*L^2), S = P^(1/n).
    const Node rn = t[rAtom->node];
    if (rn.op != Op::Add && rn.op != Op::Sub) return NIL;
    auto parseS = [&](Id s) -> bool {
        const Node sn = t[s];
        Id arg = NIL;
        if (sn.op == Op::Sqrt && n == 2) arg = sn.a;
        else if (sn.op == Op::Cbrt && n == 3) arg = sn.a;
        else if (sn.op == Op::Sqrt && n == 4 &&
                 t[sn.a].op == Op::Sqrt) arg = t[sn.a].a;
        else if (sn.op == Op::Pow && !t[sn.b].hasX &&
                 fabsl(static_cast<long double>(t[sn.b].v) -
                       1.0L / n) <= 1e-12L) arg = sn.a;
        if (arg == NIL) return false;
        std::vector<TT> ac;
        if (!polyCoefT<TT>(arg, ac)) return false;
        while (ac.size() > 1 && ac.back() == TT(0)) ac.pop_back();
        if (ac.size() != pc.size()) return false;
        for (std::size_t j = 0; j < pc.size(); ++j)
            if (!close(ac[j], pc[j])) return false;
        return true;
    };
    auto parseCL2 = [&](Id s, TT& cpoly) -> bool {
        std::vector<TT> ac;
        if (!polyCoefT<TT>(s, ac)) return false;
        while (ac.size() < 3) ac.push_back(TT(0));
        if (ac.size() != 3) return false;
        cpoly = ac[2] / (p * p);
        return close(ac[1], TT(2) * cpoly * p * q) &&
               close(ac[0], cpoly * q * q);
    };
    // R = sSign*S + polySign*(cpoly*L^2); asin needs sSign = +1
    // and polySign*cpoly < 0, acosh sSign = -1, polySign*cpoly > 0.
    bool acoshForm = false;
    TT C = TT(0);
    bool ok = false;
    for (int side = 0; side < 2 && !ok; ++side) {
        const Id sNode = side == 0 ? rn.a : rn.b;
        const Id polyNode = side == 0 ? rn.b : rn.a;
        const int sSign = (side == 0 || rn.op == Op::Add) ? 1 : -1;
        const int polySign = (side == 1 || rn.op == Op::Add) ? 1 : -1;
        TT cpoly;
        if (!parseS(sNode) || !parseCL2(polyNode, cpoly)) continue;
        const TT cc = TT(polySign) * cpoly;
        if (sSign > 0 && cc < TT(0)) { C = -cc; acoshForm = false; ok = true; }
        if (sSign < 0 && cc > TT(0)) { C = cc; acoshForm = true; ok = true; }
    }
    if (!ok || C == TT(0)) return NIL;
    const TT k = static_cast<TT>(sqrtl(static_cast<long double>(C)));
    const Id L = linNodeT<TT>(p, q);
    const Id y = dv(mul(cst(static_cast<long double>(k)), L),
                    mk(Op::Pow, fromCoefT<TT>(pc, 0),
                       cst(1.0L / (2.0L * n))));
    return mul(cst(static_cast<long double>(cf / (p * k * A))),
               mk(acoshForm ? Op::Acosh : Op::Asin, y));
}

// Round 484 (heavy pass, item 2 part 20): perfect-square
// polynomial under a half-integer power. If P = Q^2 as
// polynomials (recognised from coefficients, expanded spellings
// included) and Q keeps one sign on the whole real line
// (Q itself a square, a quadratic with non-positive
// discriminant, or an even polynomial with non-negative
// coefficients; or the negated versions), then
// P^((2m+1)/2) = S^(2m+1) with S = |Q| as a polynomial, and the
// rewritten integrand is re-dispatched. Sign-changing Q is
// refused (that would need |Q|, a different integrand).
// Covers the Timofeev line
// (1-x^2)/((1+x)^2*sqrt(1+4x+6x^2+4x^3+x^4)) since the quartic
// is (1+x)^4. Domain/branch: identity holds for every real x
// (S >= 0 everywhere by the sign check).
template <typename TT> inline Id Engine::perfectSquarePowAntiderT(Id i, int depth) {
    if (hasUnboundParam(i) || hasFreeYZ(i)) return NIL;
    auto polySqrt = [](std::vector<TT> pc, std::vector<TT>& qc) -> bool {
        while (pc.size() > 1 && pc.back() == TT(0)) pc.pop_back();
        const int d = static_cast<int>(pc.size()) - 1;
        if (d < 2 || d > 24 || (d & 1)) return false;
        if (pc[static_cast<std::size_t>(d)] <= TT(0)) return false;
        const int h = d / 2;
        qc.assign(static_cast<std::size_t>(h) + 1, TT(0));
        qc[static_cast<std::size_t>(h)] = static_cast<TT>(
            sqrtl(static_cast<long double>(pc[static_cast<std::size_t>(d)])));
        for (int j = h - 1; j >= 0; --j) {
            TT s = pc[static_cast<std::size_t>(j + h)];
            for (int a = j + 1; a < h; ++a)
                s -= qc[static_cast<std::size_t>(a)] *
                     qc[static_cast<std::size_t>(j + h - a)];
            qc[static_cast<std::size_t>(j)] =
                s / (TT(2) * qc[static_cast<std::size_t>(h)]);
        }
        for (int e = 0; e <= d; ++e) {
            TT s = TT(0);
            for (int a = 0; a <= h; ++a) {
                const int b = e - a;
                if (b >= 0 && b <= h)
                    s += qc[static_cast<std::size_t>(a)] *
                         qc[static_cast<std::size_t>(b)];
            }
            const TT want = pc[static_cast<std::size_t>(e)];
            if (fabsl(static_cast<long double>(s - want)) >
                1e-9L * (1.0L + fabsl(static_cast<long double>(want))))
                return false;
        }
        return true;
    };
    std::function<bool(const std::vector<TT>&)> nonneg =
        [&](const std::vector<TT>& qc0) -> bool {
        std::vector<TT> qc = qc0;
        while (qc.size() > 1 && qc.back() == TT(0)) qc.pop_back();
        const int d = static_cast<int>(qc.size()) - 1;
        if (d <= 0) return qc[0] >= TT(0);
        if (d == 1) return false;
        if (d == 2) {
            const TT a = qc[2], b = qc[1], c = qc[0];
            return a > TT(0) &&
                   b * b - TT(4) * a * c <=
                       TT(1e-9L) * (TT(1) + b * b +
                                    fabsl(static_cast<long double>(a * c)));
        }
        std::vector<TT> rc;
        if (polySqrt(qc, rc)) return true;
        bool even = true, allNonneg = true;
        for (int e = 0; e <= d; ++e) {
            if ((e & 1) && qc[static_cast<std::size_t>(e)] != TT(0))
                even = false;
            if (qc[static_cast<std::size_t>(e)] < TT(0)) allNonneg = false;
        }
        return even && allNonneg;
    };
    bool changed = false;
    int budget = 5000;
    std::function<Id(Id, int)> rw = [&](Id f, int dd) -> Id {
        if (dd > 60 || --budget < 0 || !t[f].hasX) return f;
        const Node fn = t[f];
        int m2 = 0;
        bool cand = false;
        if (fn.op == Op::Sqrt) { cand = true; m2 = 1; }
        else if (fn.op == Op::Pow && !t[fn.b].hasX) {
            const long double ev2 = 2.0L * static_cast<long double>(t[fn.b].v);
            const long double r = roundl(ev2);
            if (fabsl(ev2 - r) <= 1e-9L && (static_cast<long long>(r) & 1LL) &&
                fabsl(r) <= 9.0L) {
                cand = true;
                m2 = static_cast<int>(r);
            }
        }
        if (cand) {
            std::vector<TT> pc, qc;
            if (polyCoefT<TT>(fn.a, pc) && polySqrt(pc, qc)) {
                std::vector<TT> sc;
                if (nonneg(qc)) sc = qc;
                else {
                    std::vector<TT> nq = qc;
                    for (TT& v : nq) v = -v;
                    if (nonneg(nq)) sc = nq;
                }
                if (!sc.empty()) {
                    changed = true;
                    const Id sNode = fromCoefT<TT>(sc, 0);
                    return m2 > 0 ? ipw(sNode, m2)
                                  : dv(cst(1), ipw(sNode, -m2));
                }
            }
        }
        switch (fn.op) {
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
            case Op::Pow: case Op::Hypot: case Op::Atan2:
            case Op::Max: case Op::Min:
                return mk(fn.op, rw(fn.a, dd + 1), rw(fn.b, dd + 1));
            case Op::PowI:
                return mk(Op::PowI, rw(fn.a, dd + 1), 0, 0, fn.n);
            case Op::Pw:
                return piecewiseNode(rw(fn.a, dd + 1), fn.b,
                                     rw(fn.c, dd + 1));
            case Op::Int:
                return f;
            default:
                return mk(fn.op, rw(fn.a, dd + 1));
        }
    };
    const Id ni = rw(i, 0);
    if (!changed) return NIL;
    return antider(ni, depth + 1);
}
