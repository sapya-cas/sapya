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
// exponent of x in a factor: Var/PowI(X,n)/Pow(X,r)/Sqrt(X) -> m; -1 via Div handled outside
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
// polynomial in `var` (coefficients in TT, lowest degree first), degree <= 16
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
// cf·x^m·ln(w)^k in antiderMul (k >= 2; k = 1 stays in the old parts)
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
// in the Div case (end, before divSpecial): P(ln w)/(c·x) and
// cf·ln(w)^k/x^m (k >= 2, m != 1; m = 1 falls into the P(ln w) above)
template <typename TT> inline Id Engine::monoLnPowDivT(Node nd) {
    // denominator c·x: scale such that the integrand becomes scale·P(U)/x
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
            // nested (round 343): U = ln(V), V = ln(w), w = d·x:
            // ∫P(U)/x dx with t = V (dt = dx/x) becomes ∫P(ln t) dt, the
            // monoLnPow form with m = 0 in variable t — closes
            // Timofeev's ln(ln x)^k/x (before: wrong quadrature
            // crossing the singularity at x = 1).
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
                    // constant term j=0: ∫co[0]/x dx = co[0]·ln|x|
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
// positive constant base in Pow(c, L), L linear in x with a != 0?
// (c^x, e^x: the integrator only knows Exp(L); without normalizing, everything falls
// into quadrature — round 352.)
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
    // Round 357: the same patterns with Exp() spelled out
    // (without Pow(c, L) the 352/356 normalization never even fired):
    // PowI(Exp, n), Pow(Exp, r const), (Exp +- Exp/const)^n n in
    // [2,4], Exp*Exp / Exp/Exp and (sum with Exp)*Exp.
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
// Merges products/quotients/powers of Exp into a single Exp (round 356):
// PowI(Exp(L),n) -> Exp(n*L); Exp(a)*Exp(b) -> Exp(a+b);
// Exp(a)/Exp(b) -> Exp(a-b). Only touches what matches; the rest returns unchanged.
// Exp of a null linear argument (exact cancellation in the merge, e.g.:
// 2^(-4x)*2^(4x)) becomes cst(1) — the Exp rule requires slope != 0
// and would return NIL (round 356).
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
        // Flattens the Mul tree (left-nested: 2*E1*E2 arrives
        // as Mul(Mul(2,E1),E2)), processes each factor and merges all
        // the Exps into one (round 356, fix of the 1st version).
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
        // Merged Exp * (sum) -> sum of products (each merges
        // again): (E1+E2)*E3 becomes Exp(L1+L3)+Exp(L2+L3) (round 356).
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
// Pow(c, L) -> Exp(ln(c) * L) recursive; subtrees without conversion
// return the original Id (changed=false).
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
            // Round 357: merge even without conversion in the children
            // (exp(x)*exp(2x) spelled out); expMerge only
            // marks changed when it actually merges/distributes.
            bool cm = false;
            Id r = expMerge(mul(a2, b2), cm);
            if (cm) changed = true;
            return (chRec || cm) ? r : i;
        }
        case Op::Div: {
            Id a2 = rec(nd.a), b2 = rec(nd.b);
            const bool chRec = changed;
            // a/Exp(L) -> a*Exp(-L): the Mul rules (expTrig etc.)
            // only match with the factor in the numerator (sin(x)/e^x, round 352;
            // sin(x)/exp(x) spelled out, round 357).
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
            // Pow(Exp(L), r) with r constant -> Exp(r*L) (round 356).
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
            // PowI(Exp(L), n) -> Exp(n*L) (round 356: (2^x)^2, (e^x)^3...)
            if (nd.n != 0 && ab.op == Op::Exp) {
                changed = true;
                return mkExpM( mul(cst((long double)nd.n), ab.a));
            }
            // (Exp +- Exp/const)^n, n in [2,4]: binomial expansion with
            // each term merged into a single Exp (round 356:
            // (2^(23x)+2^(41x))^2, (2^x-3^x)^2/(2^x*3^x)...). Exact —
            // if it does not integrate, the caller returns to the original tree.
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
        case Op::CGammaInc: { Id a2 = rec(nd.a), b2 = rec(nd.b); return changed ? cgammaincNode(a2, b2, static_cast<int>(nd.v)) : i; }
        case Op::Hyp2F1: { Id a2 = rec(nd.a), b2 = rec(nd.b); return changed ? hypNode(hypParams[static_cast<std::size_t>(nd.n)], a2, b2, nd.v == 2.0L ? 2 : 1) : i; }
        case Op::AppellF1: { Id a2 = rec(nd.a), b2 = rec(nd.b); return changed ? appellNode(appellParams[static_cast<std::size_t>(nd.n)], a2, b2) : i; }
        case Op::SHyp2F1: { const auto p = symHypParams[static_cast<std::size_t>(nd.n)]; Id a2 = rec(nd.a); return changed ? shypNode(p[0], p[1], p[2], a2) : i; }
        case Op::SBessel: { Id a2 = rec(nd.a); return changed ? sbesselNode(static_cast<int>(nd.v), symBesselParams[static_cast<std::size_t>(nd.n)], a2) : i; }
        case Op::SHyp1F1: { const auto p = symHyp1Params[static_cast<std::size_t>(nd.n)]; Id a2 = rec(nd.a); return changed ? shyp1Node(p[0], p[1], a2) : i; }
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

// Round 529 (heavy pass, grade-A hunt): polynomial in sin/cos (or
// sinh/cosh) of integer multiples of one affine angle L = a*x+b,
// integrated as a finite Fourier series. The integrand is read as
// a Laurent polynomial in z = e^(iL) (trig) or z = e^L
// (hyperbolic): cos(mL) = (z^m+z^-m)/2, sin(mL) = (z^m-z^-m)/(2i),
// cosh/sinh likewise without the i. Products are Laurent
// convolutions (degree capped at 32), then each harmonic is
// integrated in closed form and paired back into real
// A*cos(kL)+B*sin(kL) (resp. cosh/sinh) terms. This replaces the
// Weierstrass t=tan(L/2) forms for pure trig polynomials, which
// were correct but bloated (sin(x)*cos(x)^3 printed 58 leaves vs
// the 4-leaf optimum; sin(x)^8*cos(x)^8 printed 648 vs 60):
// the Fourier form is the textbook lean form and is smooth on
// the whole line, so no branch/jump correction is ever needed.
// Domain/branch: entire in x for both families; no conditions.
// Refuses: mixed trig+hyperbolic, tan/tanh, non-integer or
// incommensurate multiples, division by a non-constant,
// fractional/negative powers, symbolic parameters, degree > 32.
template <typename TT> inline Id Engine::trigPolyFourierAntiderT(Id i) {
    using Cx = std::complex<TT>;
    using Series = std::map<int, Cx>;
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    // Pass 1: collect atoms, fix family and base angle L.
    bool hyp = false, trig = false;
    TT a0 = TT(0), b0 = TT(0);
    bool haveBase = false;
    std::function<bool(Id, int)> collect = [&](Id f, int depth) -> bool {
        if (depth > 64) return false;
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Sin: case Op::Cos: case Op::Sinh: case Op::Cosh: {
                const bool h = fn.op == Op::Sinh || fn.op == Op::Cosh;
                if (h) hyp = true; else trig = true;
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                if (!haveBase || fabsl(static_cast<long double>(a)) <
                                     fabsl(static_cast<long double>(a0))) {
                    haveBase = true; a0 = a; b0 = b;
                }
                return true;
            }
            case Op::Const: return true;
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                return collect(fn.a, depth + 1) && collect(fn.b, depth + 1);
            case Op::Neg: case Op::PowI:
                return collect(fn.a, depth + 1);
            case Op::Pow:
                return collect(fn.a, depth + 1) && t[fn.b].op == Op::Const;
            default: return !fn.hasX && !fn.hasY;
        }
    };
    if (!collect(i, 0) || !haveBase || (hyp && trig)) return NIL;
    // Multiple of L for an atom argument, or 0 when not an integer
    // multiple (argument must equal m*L exactly, phase included).
    auto multiple = [&](Id arg) -> int {
        TT a, b;
        if (!linT<TT>(arg, a, b)) return 0;
        const long double r = static_cast<long double>(a / a0);
        const long m = std::lround(r);
        if (m == 0 || m < -16 || m > 16) return 0;
        const long double tol = 1e-12L;
        if (fabsl(r - static_cast<long double>(m)) > tol) return 0;
        if (fabsl(static_cast<long double>(b) -
                  static_cast<long double>(m) * static_cast<long double>(b0)) >
            tol * (1.0L + fabsl(static_cast<long double>(b)))) return 0;
        return static_cast<int>(m);
    };
    // Pass 2: evaluate the Laurent series.
    std::function<bool(Id, Series&, int)> eval =
        [&](Id f, Series& out, int depth) -> bool {
        if (depth > 64) return false;
        const Node fn = t[f];
        if (!fn.hasX && !fn.hasY) {
            // x-free subtree: only plain constants (parameters refuse
            // via hasX/hasY flags on Param nodes reaching here only
            // when truly constant-folded by the parser).
            if (fn.op != Op::Const) {
                // Constant arithmetic the parser left unfolded:
                // evaluate through the series algebra below only for
                // the arithmetic ops; anything else refuses.
                if (fn.op != Op::Add && fn.op != Op::Sub && fn.op != Op::Mul &&
                    fn.op != Op::Div && fn.op != Op::Neg && fn.op != Op::PowI &&
                    fn.op != Op::Pow) return false;
            } else {
                out = {{0, Cx(static_cast<TT>(fn.v), TT(0))}};
                return true;
            }
        }
        switch (fn.op) {
            case Op::Const:
                out = {{0, Cx(static_cast<TT>(fn.v), TT(0))}};
                return true;
            case Op::Sin: case Op::Cos: case Op::Sinh: case Op::Cosh: {
                const int m = multiple(fn.a);
                if (m == 0) return false;
                const bool isSin = fn.op == Op::Sin || fn.op == Op::Sinh;
                if (!isSin) {
                    out = {{m, Cx(TT(0.5), TT(0))}, {-m, Cx(TT(0.5), TT(0))}};
                } else if (hyp) {
                    out = {{m, Cx(TT(0.5), TT(0))}, {-m, Cx(TT(-0.5), TT(0))}};
                } else {
                    out = {{m, Cx(TT(0), TT(-0.5))}, {-m, Cx(TT(0), TT(0.5))}};
                }
                return true;
            }
            case Op::Neg: {
                if (!eval(fn.a, out, depth + 1)) return false;
                for (auto& [k, v] : out) v = -v;
                return true;
            }
            case Op::Add: case Op::Sub: {
                Series A, B;
                if (!eval(fn.a, A, depth + 1) || !eval(fn.b, B, depth + 1))
                    return false;
                out = A;
                const TT s = fn.op == Op::Add ? TT(1) : TT(-1);
                for (auto& [k, v] : B) out[k] += s * v;
                return true;
            }
            case Op::Mul: case Op::Div: {
                Series A, B;
                if (!eval(fn.a, A, depth + 1) || !eval(fn.b, B, depth + 1))
                    return false;
                if (fn.op == Op::Div) {
                    if (B.size() != 1 || !B.count(0) || B[0] == Cx(0, 0))
                        return false;
                    out = A;
                    for (auto& [k, v] : out) v /= B[0];
                    return true;
                }
                out.clear();
                for (auto& [ka, va] : A)
                    for (auto& [kb, vb] : B) {
                        const int k = ka + kb;
                        if (k < -32 || k > 32) return false;
                        out[k] += va * vb;
                    }
                return true;
            }
            case Op::PowI: case Op::Pow: {
                long e;
                if (fn.op == Op::PowI) e = fn.n;
                else {
                    if (t[fn.b].op != Op::Const) return false;
                    const long double ev = t[fn.b].v;
                    e = std::lround(ev);
                    if (fabsl(ev - static_cast<long double>(e)) > 1e-12L)
                        return false;
                }
                if (e < 0 || e > 32) return false;
                Series A;
                if (!eval(fn.a, A, depth + 1)) return false;
                out = {{0, Cx(TT(1), TT(0))}};
                for (long j = 0; j < e; ++j) {
                    Series P;
                    for (auto& [ka, va] : out)
                        for (auto& [kb, vb] : A) {
                            const int k = ka + kb;
                            if (k < -32 || k > 32) return false;
                            P[k] += va * vb;
                        }
                    out = P;
                }
                return true;
            }
            default: return false;
        }
    };
    Series S;
    if (!eval(i, S, 0)) return NIL;
    TT scale = TT(0);
    for (auto& [k, v] : S) scale = std::max(scale, std::abs(v));
    if (!(scale > TT(0)) || !std::isfinite(static_cast<double>(scale)))
        return NIL;
    const TT drop = scale * (sizeof(TT) > 8 ? TT(1e-17L) : TT(1e-14));
    // Base angle node L = a0*x + b0, rebuilt canonically.
    Id L = mul(C(a0), X);
    if (b0 != TT(0)) L = add(L, C(b0));
    Id res = NIL;
    auto term = [&](TT coef, Id node) {
        if (fabsl(static_cast<long double>(coef)) <=
            static_cast<long double>(drop)) return;
        const Id tnode = mul(C(coef), node);
        res = res == NIL ? tnode : add(res, tnode);
    };
    if (S.count(0)) term(S[0].real(), X);
    for (auto& [k, v] : S) {
        if (k <= 0) continue;
        const Cx vm = S.count(-k) ? S[-k] : Cx(0, 0);
        TT A, B;  // integrand harmonic A*cos(kL)+B*sin(kL) (or hyp)
        if (hyp) {
            A = v.real() + vm.real();
            B = v.real() - vm.real();
        } else {
            A = TT(2) * v.real();
            B = TT(-2) * v.imag();
        }
        const Id kL = k == 1 ? L : mul(C(TT(k)), L);
        const TT d = TT(k) * a0;
        if (hyp) {
            term(A / d, mk(Op::Sinh, kL));
            term(B / d, mk(Op::Cosh, kL));
        } else {
            term(A / d, mk(Op::Sin, kL));
            term(-B / d, mk(Op::Cos, kL));
        }
    }
    if (res == NIL) return cst(0);
    return res;
}

// Rational trig monomials (round 530, grade-A hunt): a sum of terms
// coef*sin(L)^p*cos(L)^q with integer p, q (at least one negative),
// L = a*x+b one affine angle, atoms sin/cos/tan of integer multiples
// of L expanded as polynomials in sin L, cos L (Chebyshev).  The
// Weierstrass t=tan(L/2) route is correct but bloated here
// (cos(4x)/cos(x)^5: 245 leaves vs optimum 18).  Each monomial is
// integrated by parity, collecting like basis terms so cancellations
// stay lean:
//   p>0 odd: u=cos L, -(1-u^2)^((p-1)/2)*u^q du (poly/rational in u)
//   q>0 odd: u=sin L,  (1-u^2)^((q-1)/2)*u^p du
//   p<0 odd, q even: expand cos^q=(1-sin^2)^(q/2) into csc^(odd)
//     powers; csc^(2k+1) reduction down to ln|tan(L/2)|
//   q<0 odd, p even: expand sin^p=(1-cos^2)^(p/2) into sec^(odd)
//     powers; sec^(2k+1) reduction down to ln|(1+sin L)/cos L|
//   p,q even: sec^(even)/csc^(even) as polynomials in tan L / cot L,
//     sin^(even) by the usual reduction; both negative via the
//     (sin^2+cos^2)^(k+j-1) numerator trick; both odd negative via
//     (sin^2+cos^2)^(k+j) down to ln|tan L|.
// Domain/branch: valid on any interval where sin L and cos L keep the
// integrand defined (the printed form is singular exactly there);
// log terms use ln|.|, no jump corrections needed.
template <typename TT> inline Id Engine::trigMonomialRatAntiderT(Id i) {
    using Mono = std::map<std::pair<int, int>, TT>;  // (p,q) -> coef
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    // Pass 1: collect atoms, fix base angle L (smallest |a|).
    TT a0 = TT(0), b0 = TT(0);
    bool haveBase = false;
    std::function<bool(Id, int)> collect = [&](Id f, int depth) -> bool {
        if (depth > 64) return false;
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Sin: case Op::Cos: case Op::Tan: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                if (!haveBase || fabsl(static_cast<long double>(a)) <
                                     fabsl(static_cast<long double>(a0))) {
                    haveBase = true; a0 = a; b0 = b;
                }
                return true;
            }
            case Op::Const: return true;
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                return collect(fn.a, depth + 1) && collect(fn.b, depth + 1);
            case Op::Neg: case Op::PowI:
                return collect(fn.a, depth + 1);
            case Op::Pow:
                return collect(fn.a, depth + 1) && t[fn.b].op == Op::Const;
            default: return !fn.hasX && !fn.hasY;
        }
    };
    if (!collect(i, 0) || !haveBase) return NIL;
    auto multiple = [&](Id arg) -> int {
        TT a, b;
        if (!linT<TT>(arg, a, b)) return 0;
        const long double r = static_cast<long double>(a / a0);
        const long m = std::lround(r);
        if (m == 0 || m < -12 || m > 12) return 0;
        const long double tol = 1e-12L;
        if (fabsl(r - static_cast<long double>(m)) > tol) return 0;
        if (fabsl(static_cast<long double>(b) -
                  static_cast<long double>(m) * static_cast<long double>(b0)) >
            tol * (1.0L + fabsl(static_cast<long double>(b)))) return 0;
        return static_cast<int>(m);
    };
    auto binom = [](int n, int k) -> TT {
        TT r = TT(1);
        for (int j = 1; j <= k; ++j) r = r * TT(n - k + j) / TT(j);
        return r;
    };
    auto prune = [](Mono& m) {
        for (auto it = m.begin(); it != m.end();)
            if (it->second == TT(0)) it = m.erase(it); else ++it;
    };
    // Pass 2: evaluate as a monomial sum in s=sin L, c=cos L.
    std::function<bool(Id, Mono&, int)> eval =
        [&](Id f, Mono& out, int depth) -> bool {
        if (depth > 64) return false;
        const Node fn = t[f];
        if (!fn.hasX && !fn.hasY && fn.op != Op::Const &&
            fn.op != Op::Add && fn.op != Op::Sub && fn.op != Op::Mul &&
            fn.op != Op::Div && fn.op != Op::Neg && fn.op != Op::PowI &&
            fn.op != Op::Pow)
            return false;  // parameters / x-free specials refuse
        switch (fn.op) {
            case Op::Const:
                out = {{{0, 0}, static_cast<TT>(fn.v)}};
                return true;
            case Op::Sin: case Op::Cos: {
                const int m = multiple(fn.a);
                if (m == 0) return false;
                const int am = m < 0 ? -m : m;
                out.clear();
                // (c + i s)^am = cos(am L) + i sin(am L)
                for (int j = 0; j <= am; ++j) {
                    const TT coef = binom(am, j) *
                        ((j % 4 == 2 || j % 4 == 3) ? TT(-1) : TT(1));
                    if (fn.op == Op::Cos) {
                        if (j % 2 == 0) out[{j, am - j}] += coef;
                    } else {
                        if (j % 2 == 1)
                            out[{j, am - j}] += coef * TT(m < 0 ? -1 : 1);
                    }
                }
                prune(out);
                return true;
            }
            case Op::Tan: {
                const int m = multiple(fn.a);
                if (m != 1 && m != -1) return false;
                out = {{{1, -1}, TT(m)}};
                return true;
            }
            case Op::Neg: {
                if (!eval(fn.a, out, depth + 1)) return false;
                for (auto& [k, v] : out) v = -v;
                return true;
            }
            case Op::Add: case Op::Sub: {
                Mono A, B;
                if (!eval(fn.a, A, depth + 1) || !eval(fn.b, B, depth + 1))
                    return false;
                out = A;
                const TT s = fn.op == Op::Add ? TT(1) : TT(-1);
                for (auto& [k, v] : B) out[k] += s * v;
                prune(out);
                return out.size() <= 64;
            }
            case Op::Mul: case Op::Div: {
                Mono A, B;
                if (!eval(fn.a, A, depth + 1) || !eval(fn.b, B, depth + 1))
                    return false;
                if (fn.op == Op::Div) {
                    if (B.size() != 1) return false;  // monomial denom only
                    const auto [bk, bv] = *B.begin();
                    if (bv == TT(0)) return false;
                    out.clear();
                    for (auto& [k, v] : A) {
                        const int p = k.first - bk.first;
                        const int q = k.second - bk.second;
                        if (p < -20 || p > 20 || q < -20 || q > 20)
                            return false;
                        out[{p, q}] += v / bv;
                    }
                    prune(out);
                    return true;
                }
                out.clear();
                for (auto& [ka, va] : A)
                    for (auto& [kb, vb] : B) {
                        const int p = ka.first + kb.first;
                        const int q = ka.second + kb.second;
                        if (p < -20 || p > 20 || q < -20 || q > 20)
                            return false;
                        out[{p, q}] += va * vb;
                    }
                prune(out);
                return out.size() <= 64;
            }
            case Op::PowI: case Op::Pow: {
                long e;
                if (fn.op == Op::PowI) e = fn.n;
                else {
                    if (t[fn.b].op != Op::Const) return false;
                    const long double ev = t[fn.b].v;
                    e = std::lround(ev);
                    if (fabsl(ev - static_cast<long double>(e)) > 1e-12L)
                        return false;
                }
                if (e < -20 || e > 20) return false;
                Mono A;
                if (!eval(fn.a, A, depth + 1)) return false;
                if (e < 0) {
                    if (A.size() != 1) return false;
                    const auto [ak, av] = *A.begin();
                    if (av == TT(0)) return false;
                    const int p = static_cast<int>(e) * ak.first;
                    const int q = static_cast<int>(e) * ak.second;
                    if (p < -20 || p > 20 || q < -20 || q > 20) return false;
                    TT coef = TT(1);
                    for (long j = 0; j < -e; ++j) coef /= av;
                    out = {{{p, q}, coef}};
                    return true;
                }
                out = {{{0, 0}, TT(1)}};
                for (long j = 0; j < e; ++j) {
                    Mono P;
                    for (auto& [ka, va] : out)
                        for (auto& [kb, vb] : A) {
                            const int p = ka.first + kb.first;
                            const int q = ka.second + kb.second;
                            if (p < -20 || p > 20 || q < -20 || q > 20)
                                return false;
                            P[{p, q}] += va * vb;
                        }
                    out = P;
                    prune(out);
                    if (out.size() > 64) return false;
                }
                return true;
            }
            default: return false;
        }
    };
    Mono M;
    if (!eval(i, M, 0) || M.empty()) return NIL;
    bool anyNeg = false;
    for (auto& [k, v] : M)
        if (k.first < 0 || k.second < 0) anyNeg = true;
    if (!anyNeg) return NIL;  // pure polynomial: Fourier rule's turf
    // Basis-term accumulator: coef * num / denBase^denPow.
    struct BTerm { TT coef; Id num; Id denBase; int denPow; };
    std::map<std::string, BTerm> acc;
    Id L = mul(C(a0), X);
    if (b0 != TT(0)) L = add(L, C(b0));
    const Id sN = mk(Op::Sin, L), cN = mk(Op::Cos, L);
    const Id tanN = mk(Op::Tan, L), cotN = dv(cN, sN);
    auto addB = [&](const std::string& key, TT coef, Id num,
                    Id denBase, int denPow) {
        if (coef == TT(0)) return;
        auto it = acc.find(key);
        if (it == acc.end()) acc[key] = {coef, num, denBase, denPow};
        else it->second.coef += coef;
    };
    const TT ia = TT(1) / a0;  // 1/a; the x term is NOT divided
    std::function<void(int, int, TT)> integMono = [&](int p, int q, TT coef) {
        if (coef == TT(0)) return;
        if (p == 0 && q == 0) { addB("x", coef, X, NIL, 0); return; }
        if (p > 0 && p % 2 == 1) {  // u = cos L
            const int h = (p - 1) / 2;
            for (int j = 0; j <= h; ++j) {
                const TT cc = -coef * ia * binom(h, j) *
                              (j % 2 ? TT(-1) : TT(1));
                const int e = q + 2 * j;  // integrand u^e du
                if (e == -1) addB("lnc", cc, lnAbs(cN), NIL, 0);
                else if (e >= 0)
                    addB("c" + std::to_string(e + 1), cc / TT(e + 1),
                         ipw(cN, e + 1), NIL, 0);
                else
                    addB("c" + std::to_string(e + 1), cc / TT(e + 1),
                         cst(1), cN, -(e + 1));
            }
            return;
        }
        if (q > 0 && q % 2 == 1) {  // u = sin L
            const int h = (q - 1) / 2;
            for (int j = 0; j <= h; ++j) {
                const TT cc = coef * ia * binom(h, j) *
                              (j % 2 ? TT(-1) : TT(1));
                const int e = p + 2 * j;
                if (e == -1) addB("lns", cc, lnAbs(sN), NIL, 0);
                else if (e >= 0)
                    addB("s" + std::to_string(e + 1), cc / TT(e + 1),
                         ipw(sN, e + 1), NIL, 0);
                else
                    addB("s" + std::to_string(e + 1), cc / TT(e + 1),
                         cst(1), sN, -(e + 1));
            }
            return;
        }
        if (p < 0 && p % 2 != 0 && q < 0 && q % 2 != 0) {
            if (p == -1 && q == -1) {
                addB("lntan", coef * ia, lnAbs(tanN), NIL, 0);
                return;
            }
            const int k = (-p - 1) / 2, jj = (-q - 1) / 2;
            for (int t2 = 0; t2 <= k + jj; ++t2)
                integMono(2 * (t2 - k) - 1, 2 * (k - t2) - 1,
                          coef * binom(k + jj, t2));
            return;
        }
        if (p < 0 && p % 2 != 0 && q < 0) {  // q even < 0: (s^2+c^2) trick
            const int k = (-p - 1) / 2, jj = -q / 2;
            for (int t2 = 0; t2 <= k + jj; ++t2)
                integMono(2 * (t2 - k) - 1, 2 * (k - t2),
                          coef * binom(k + jj, t2));
            return;
        }
        if (q < 0 && q % 2 != 0 && p < 0) {  // p even < 0: (s^2+c^2) trick
            const int k = -p / 2, jj = (-q - 1) / 2;
            for (int t2 = 0; t2 <= k + jj; ++t2)
                integMono(2 * (t2 - k), 2 * (k - t2) - 1,
                          coef * binom(k + jj, t2));
            return;
        }
        if (p < 0 && p % 2 != 0) {  // q even >= 0: csc^(odd) sum
            const int h = q / 2;
            for (int j = 0; j <= h; ++j) {
                const TT cc = coef * binom(h, j) * (j % 2 ? TT(-1) : TT(1));
                const int pp = p + 2 * j;  // sin^pp, pp odd
                if (pp > 0) { integMono(pp, 0, cc); continue; }
                // csc^(2k+1), k = (-pp-1)/2: reduction to ln|tan(L/2)|
                TT w = cc;
                for (int k = (-pp - 1) / 2; k >= 1; --k) {
                    addB("cs" + std::to_string(2 * k),
                         -w * ia / TT(2 * k), cN, sN, 2 * k);
                    w = w * TT(2 * k - 1) / TT(2 * k);
                }
                Id half = mul(cst(0.5L), L);
                addB("lntanhalf", w * ia, lnAbs(mk(Op::Tan, half)), NIL, 0);
            }
            return;
        }
        if (q < 0 && q % 2 != 0) {  // p even >= 0: sec^(odd) sum
            const int h = p / 2;
            for (int j = 0; j <= h; ++j) {
                const TT cc = coef * binom(h, j) * (j % 2 ? TT(-1) : TT(1));
                const int qq = q + 2 * j;  // cos^qq, qq odd
                if (qq > 0) { integMono(0, qq, cc); continue; }
                TT w = cc;
                for (int k = (-qq - 1) / 2; k >= 1; --k) {
                    addB("sc" + std::to_string(2 * k),
                         w * ia / TT(2 * k), sN, cN, 2 * k);
                    w = w * TT(2 * k - 1) / TT(2 * k);
                }
                addB("lnsec", w * ia,
                     lnAbs(dv(add(cst(1), sN), cN)), NIL, 0);
            }
            return;
        }
        // p, q both even from here.
        if (p < 0 && q < 0) {
            const int k = -p / 2, jj = -q / 2;
            for (int t2 = 0; t2 <= k + jj - 1; ++t2)
                integMono(2 * (t2 - k), 2 * (k - t2 - 1),
                          coef * binom(k + jj - 1, t2));
            return;
        }
        if (p < 0) {  // q >= 0 even: csc^(even) -> poly in cot L
            const int h = q / 2;
            for (int j = 0; j <= h; ++j) {
                const TT cc = coef * binom(h, j) * (j % 2 ? TT(-1) : TT(1));
                const int pp = p + 2 * j;  // sin^pp, pp even
                if (pp >= 0) { integMono(pp, 0, cc); continue; }
                const int k = -pp / 2;  // csc^(2k) = (1+cot^2)^(k-1) csc^2
                for (int t2 = 0; t2 <= k - 1; ++t2)
                    addB("cot" + std::to_string(2 * t2 + 1),
                         -cc * ia * binom(k - 1, t2) / TT(2 * t2 + 1),
                         ipw(cotN, 2 * t2 + 1), NIL, 0);
            }
            return;
        }
        if (q < 0) {  // p >= 0 even: sec^(even) -> poly in tan L
            const int h = p / 2;
            for (int j = 0; j <= h; ++j) {
                const TT cc = coef * binom(h, j) * (j % 2 ? TT(-1) : TT(1));
                const int qq = q + 2 * j;  // cos^qq, qq even
                if (qq >= 0) { integMono(0, qq, cc); continue; }
                const int k = -qq / 2;  // sec^(2k) = (1+tan^2)^(k-1) sec^2
                for (int t2 = 0; t2 <= k - 1; ++t2)
                    addB("tan" + std::to_string(2 * t2 + 1),
                         cc * ia * binom(k - 1, t2) / TT(2 * t2 + 1),
                         ipw(tanN, 2 * t2 + 1), NIL, 0);
            }
            return;
        }
        // p, q >= 0 even: expand cos^q, sin^(even) reduction.
        const int h = q / 2;
        for (int j = 0; j <= h; ++j) {
            const TT cc = coef * binom(h, j) * (j % 2 ? TT(-1) : TT(1));
            const int m = (p + 2 * j) / 2;  // sin^(2m)
            TT w = cc;
            for (int t2 = m; t2 >= 1; --t2) {
                addB("soddc" + std::to_string(2 * t2 - 1),
                     -w * ia / TT(2 * t2), mul(ipw(sN, 2 * t2 - 1), cN),
                     NIL, 0);
                w = w * TT(2 * t2 - 1) / TT(2 * t2);
            }
            addB("x", w, X, NIL, 0);
        }
    };
    for (auto& [k, v] : M) integMono(k.first, k.second, v);
    TT scale = TT(0);
    for (auto& [k, v] : acc) scale = std::max(scale, std::abs(v.coef));
    if (!(scale > TT(0)) || !std::isfinite(static_cast<double>(scale)))
        return NIL;
    const TT drop = scale * (sizeof(TT) > 8 ? TT(1e-17L) : TT(1e-14));
    Id res = NIL;
    for (auto& [k, v] : acc) {
        if (std::abs(v.coef) <= drop) continue;
        Id term = mul(C(v.coef), v.num);
        if (v.denPow > 0) term = dv(term, ipw(v.denBase, v.denPow));
        res = res == NIL ? term : add(res, term);
    }
    if (res == NIL) return cst(0);
    return res;
}

// Rational functions of sin/cos of one angle, derivative
// substitution decomposition (round 531, grade-A hunt).  The
// integrand is read as P(s,c)/Q(s,c), s = sin L, c = cos L,
// L = a*x+b (atoms sin/cos/tan of integer multiples of L expanded
// as in round 530; tan only at multiple +-1).  Writing, for
// u = cos L (resp. sin L) and o = sin L (resp. cos L),
//   P = A1(u) + o*B1(u),  Q = A2(u) + o*B2(u)   (o^2 = 1-u^2),
// the conjugate trick gives
//   P/Q = U(u)/D(u) + o*V(u)/D(u),
//   D = A2^2-(1-u^2)B2^2, U = A1*A2-(1-u^2)B1*B2, V = B1*A2-A1*B2,
// after cancelling gcd(U,V,D).  The o*V/D part is a plain rational
// integral under u = cos L (du = -a*o dx) or u = sin L
// (du = a*o dx); the U/D part is accepted only when it is a
// Laurent polynomial in u (D a monomial after cancellation),
// whose terms are monomials in sin/cos handled by rounds 529/530;
// a Laurent part with negative powers is accepted only when
// u = 0 is a genuine pole of the integrand at both o = +-1
// points, else the printed form would carry a spurious
// singularity where the parts cancel (sec-tan at L = pi/2).
// This covers sin(L)/(2-3cos L), cos(L)/(4+-9sin^2 L),
// cos^2(L)/cos(3L) = cos(L)/(1-4sin^2 L) after cancellation,
// sin(L)/sin(4L), cos(L)/sin(3L) etc., which previously fell to
// the bloated Weierstrass t=tan(L/2) form.  Both orientations are
// scored (pure o*R(u) first, then smaller denominator degree) and
// only the winner is built, so no spurious conditions register.
// Domain/branch: valid on any interval where the integrand is
// defined; the rational part's log/atan terms are in u = sin/cos
// L (no tan(L/2) jump), the Laurent part is singular exactly
// where its monomials are.  Refuses: monomial denominator
// (round 530 turf), pure polynomial (round 529), U/D not Laurent
// in either orientation (e.g. 1/(2+3cos^2 L), 1/(2+sin L) stay
// with the older rules), fractional powers, hyperbolic,
// parameters, x/exp factors, incommensurate angles, large degrees.
template <typename TT> inline Id Engine::trigRatDecompAntiderT(Id i, int depth) {
    using Mono = std::map<std::pair<int, int>, TT>;  // (p,q) -> coef
    using Poly = std::vector<TT>;
    struct RatM { Mono N, D; };
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    // Pass 1: collect atoms, fix base angle L (smallest |a|).
    TT a0 = TT(0), b0 = TT(0);
    bool haveBase = false;
    std::function<bool(Id, int)> collect = [&](Id f, int depth2) -> bool {
        if (depth2 > 64) return false;
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Sin: case Op::Cos: case Op::Tan: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                if (!haveBase || fabsl(static_cast<long double>(a)) <
                                     fabsl(static_cast<long double>(a0))) {
                    haveBase = true; a0 = a; b0 = b;
                }
                return true;
            }
            case Op::Const: return true;
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                return collect(fn.a, depth2 + 1) && collect(fn.b, depth2 + 1);
            case Op::Neg: case Op::PowI:
                return collect(fn.a, depth2 + 1);
            case Op::Pow:
                return collect(fn.a, depth2 + 1) && t[fn.b].op == Op::Const;
            default: return !fn.hasX && !fn.hasY;
        }
    };
    if (!collect(i, 0) || !haveBase) return NIL;
    auto multiple = [&](Id arg) -> int {
        TT a, b;
        if (!linT<TT>(arg, a, b)) return 0;
        const long double r = static_cast<long double>(a / a0);
        const long m = std::lround(r);
        if (m == 0 || m < -12 || m > 12) return 0;
        const long double tol = 1e-12L;
        if (fabsl(r - static_cast<long double>(m)) > tol) return 0;
        if (fabsl(static_cast<long double>(b) -
                  static_cast<long double>(m) * static_cast<long double>(b0)) >
            tol * (1.0L + fabsl(static_cast<long double>(b)))) return 0;
        return static_cast<int>(m);
    };
    auto binom = [](int n, int k) -> TT {
        TT r = TT(1);
        for (int j = 1; j <= k; ++j) r = r * TT(n - k + j) / TT(j);
        return r;
    };
    auto prune = [](Mono& m) {
        for (auto it = m.begin(); it != m.end();)
            if (it->second == TT(0)) it = m.erase(it); else ++it;
    };
    auto mulMono = [&](const Mono& A, const Mono& B, Mono& out) -> bool {
        out.clear();
        for (auto& [ka, va] : A)
            for (auto& [kb, vb] : B) {
                const int p = ka.first + kb.first;
                const int q = ka.second + kb.second;
                if (p < -16 || p > 16 || q < -16 || q > 16) return false;
                out[{p, q}] += va * vb;
            }
        prune(out);
        return out.size() <= 96;
    };
    auto addMono = [&](const Mono& A, const Mono& B, TT sgn, Mono& out) -> bool {
        out = A;
        for (auto& [k, v] : B) out[k] += sgn * v;
        prune(out);
        return out.size() <= 96;
    };
    // Pass 2: evaluate as a rational function in s = sin L, c = cos L.
    std::function<bool(Id, RatM&, int)> eval =
        [&](Id f, RatM& out, int depth2) -> bool {
        if (depth2 > 64) return false;
        const Node fn = t[f];
        if (!fn.hasX && !fn.hasY && fn.op != Op::Const &&
            fn.op != Op::Add && fn.op != Op::Sub && fn.op != Op::Mul &&
            fn.op != Op::Div && fn.op != Op::Neg && fn.op != Op::PowI &&
            fn.op != Op::Pow)
            return false;  // parameters / x-free specials refuse
        switch (fn.op) {
            case Op::Const:
                if (fn.v == 0.0L) return false;
                out = RatM{{{{0, 0}, static_cast<TT>(fn.v)}},
                           {{{0, 0}, TT(1)}}};
                return true;
            case Op::Sin: case Op::Cos: {
                const int m = multiple(fn.a);
                if (m == 0) return false;
                const int am = m < 0 ? -m : m;
                Mono num;
                for (int j = 0; j <= am; ++j) {
                    const TT coef = binom(am, j) *
                        ((j % 4 == 2 || j % 4 == 3) ? TT(-1) : TT(1));
                    if (fn.op == Op::Cos) {
                        if (j % 2 == 0) num[{j, am - j}] += coef;
                    } else {
                        if (j % 2 == 1)
                            num[{j, am - j}] += coef * TT(m < 0 ? -1 : 1);
                    }
                }
                prune(num);
                out = RatM{num, {{{0, 0}, TT(1)}}};
                return !num.empty();
            }
            case Op::Tan: {
                const int m = multiple(fn.a);
                if (m != 1 && m != -1) return false;
                out = RatM{{{{1, 0}, TT(m)}}, {{{0, 1}, TT(1)}}};
                return true;
            }
            case Op::Neg: {
                if (!eval(fn.a, out, depth2 + 1)) return false;
                for (auto& [k, v] : out.N) v = -v;
                return true;
            }
            case Op::Add: case Op::Sub: {
                RatM A, B;
                if (!eval(fn.a, A, depth2 + 1) || !eval(fn.b, B, depth2 + 1))
                    return false;
                Mono t1, t2;
                if (!mulMono(A.N, B.D, t1) || !mulMono(B.N, A.D, t2) ||
                    !addMono(t1, t2, fn.op == Op::Add ? TT(1) : TT(-1),
                             out.N) ||
                    !mulMono(A.D, B.D, out.D))
                    return false;
                return !out.N.empty() && !out.D.empty();
            }
            case Op::Mul: case Op::Div: {
                RatM A, B;
                if (!eval(fn.a, A, depth2 + 1) || !eval(fn.b, B, depth2 + 1))
                    return false;
                if (fn.op == Op::Div) std::swap(B.N, B.D);
                return mulMono(A.N, B.N, out.N) && mulMono(A.D, B.D, out.D) &&
                       !out.N.empty() && !out.D.empty();
            }
            case Op::PowI: case Op::Pow: {
                long e;
                if (fn.op == Op::PowI) e = fn.n;
                else {
                    if (t[fn.b].op != Op::Const) return false;
                    const long double ev = t[fn.b].v;
                    e = std::lround(ev);
                    if (fabsl(ev - static_cast<long double>(e)) > 1e-12L)
                        return false;
                }
                if (e < -12 || e > 12) return false;
                RatM A;
                if (!eval(fn.a, A, depth2 + 1)) return false;
                if (e < 0) { std::swap(A.N, A.D); e = -e; }
                out = RatM{{{{0, 0}, TT(1)}}, {{{0, 0}, TT(1)}}};
                for (long j = 0; j < e; ++j) {
                    Mono nN, nD;
                    if (!mulMono(out.N, A.N, nN) || !mulMono(out.D, A.D, nD))
                        return false;
                    out.N = nN; out.D = nD;
                }
                return !out.N.empty() && !out.D.empty();
            }
            default: return false;
        }
    };
    RatM R;
    if (!eval(i, R, 0)) return NIL;
    // Clear negative exponents: P, Q polynomials in s, c.
    int shP = 0, shQ = 0;
    for (auto& [k, v] : R.N) {
        shP = std::max(shP, -k.first);
        shQ = std::max(shQ, -k.second);
    }
    for (auto& [k, v] : R.D) {
        shP = std::max(shP, -k.first);
        shQ = std::max(shQ, -k.second);
    }
    Mono P, Q;
    for (auto& [k, v] : R.N) P[{k.first + shP, k.second + shQ}] = v;
    for (auto& [k, v] : R.D) Q[{k.first + shP, k.second + shQ}] = v;
    if (Q.size() <= 1) return NIL;  // monomial denom: rounds 529/530
    int degP = 0, degQ = 0;
    for (auto& [k, v] : P) degP = std::max(degP, k.first + k.second);
    for (auto& [k, v] : Q) degQ = std::max(degQ, k.first + k.second);
    if (degP > 16 || degQ > 16) return NIL;
    // Polynomial helpers in u.
    auto norm = [](Poly& p) {
        ptrim<TT>(p);
        if (p.empty()) p = {TT(0)};
    };
    auto clean = [&](Poly& p) {
        TT mx = TT(0);
        for (TT v : p) mx = std::max(mx, std::abs(v));
        if (mx > TT(0))
            for (TT& v : p)
                if (std::abs(v) <= mx * TT(1e-13L)) v = TT(0);
        norm(p);
    };
    // F(s,c) = A(u) + o*B(u); orient 0: u = cos, o = sin;
    // orient 1: u = sin, o = cos.
    auto split = [&](const Mono& F, int orient, Poly& A, Poly& B) {
        A = {TT(0)};
        B = {TT(0)};
        for (auto& [k, v] : F) {
            const int po = orient == 0 ? k.first : k.second;   // o exponent
            const int pu = orient == 0 ? k.second : k.first;   // u exponent
            const int h = po / 2;
            Poly term(pu + 2 * h + 1, TT(0));
            for (int j = 0; j <= h; ++j)
                term[static_cast<std::size_t>(pu + 2 * j)] +=
                    v * binom(h, j) * (j % 2 ? TT(-1) : TT(1));
            Poly& dst = (po % 2 == 0) ? A : B;
            dst = paddsub<TT>(dst, term, TT(1));
        }
        clean(A);
        clean(B);
    };
    struct Cand {
        int orient;
        Poly U, V, D;
        int score;
    };
    std::vector<Cand> cands;
    for (int orient = 0; orient < 2; ++orient) {
        Poly A1, B1, A2, B2;
        split(P, orient, A1, B1);
        split(Q, orient, A2, B2);
        const Poly oneMinusU2{TT(1), TT(0), TT(-1)};
        Poly D = paddsub<TT>(pmul<TT>(A2, A2),
                             pmul<TT>(oneMinusU2, pmul<TT>(B2, B2)), TT(-1));
        Poly U = paddsub<TT>(pmul<TT>(A1, A2),
                             pmul<TT>(oneMinusU2, pmul<TT>(B1, B2)), TT(-1));
        Poly V = paddsub<TT>(pmul<TT>(B1, A2), pmul<TT>(A1, B2), TT(-1));
        clean(D); clean(U); clean(V);
        if (pzero<TT>(D)) continue;
        // Cancel gcd(U, V, D) (skipping zero entries).
        Poly g;
        bool haveG = false;
        for (const Poly* pp : {&U, &V, &D}) {
            if (pzero<TT>(*pp)) continue;
            if (!haveG) { g = *pp; haveG = true; }
            else {
                Poly ng = polyGCDT<TT>(g, *pp);
                if (ng.empty()) { haveG = false; break; }
                g = ng;
            }
        }
        if (!haveG) continue;
        if (g.size() > 1) {
            bool ok = true;
            for (Poly* pp : {&U, &V, &D}) {
                if (pzero<TT>(*pp)) continue;
                auto qr = polyDivModT<TT>(*pp, g);
                const TT sc = std::max(polyNormT<TT>(*pp), TT(1));
                if (!pzero<TT>(qr.second) &&
                    polyNormT<TT>(qr.second) > TT(1e-9L) * sc)
                    ok = false;
                *pp = qr.first;
                clean(*pp);
            }
            if (!ok || pzero<TT>(D)) continue;
        }
        const bool uZero = pzero<TT>(U);
        const bool vZero = pzero<TT>(V);
        if (uZero && vZero) continue;
        if (D.size() > 10 || V.size() > 12 || U.size() > 14) continue;
        if (!uZero) {
            // U/D must be Laurent in u: D a single monomial.
            int nz = 0;
            for (TT v : D) if (v != TT(0)) ++nz;
            if (nz != 1) continue;
        }
        // Spurious-pole guard: a Laurent part with negative powers
        // (or a V/D pole at u = 0) makes the printed F singular at
        // u = 0, where the two parts may cancel (csc-cot for
        // 1/(1+cos L), sec-tan for sin L/(1+sin L)): definite
        // integrals ending exactly there (L = pi/2) then break.
        // Accept only when u = 0 is a genuine pole of the integrand
        // at both o = +-1 points (Q = 0 at both); the pure o*V/D
        // part needs no guard (oddness forces genuine poles).
        bool laurentNeg = false;
        if (!uZero) {
            int k = 0;
            for (std::size_t j = 0; j < D.size(); ++j)
                if (D[j] != TT(0)) k = static_cast<int>(j);
            for (std::size_t j = 0; j < U.size(); ++j)
                if (U[j] != TT(0) && static_cast<int>(j) < k)
                    laurentNeg = true;
        }
        if (laurentNeg || (!vZero && D[0] == TT(0))) {
            TT qscale = TT(0);
            for (auto& [kk, v] : Q) qscale += std::abs(v);
            bool genuine = true;
            for (TT oSign : {TT(1), TT(-1)}) {
                TT val = TT(0);
                for (auto& [kk, v] : Q) {
                    const int po = orient == 0 ? kk.first : kk.second;
                    const int pu = orient == 0 ? kk.second : kk.first;
                    if (pu > 0) continue;  // u = 0 factor
                    val += v * (po % 2 == 0 ? TT(1) : oSign);
                }
                if (std::abs(val) > qscale * TT(1e-12L)) genuine = false;
            }
            if (!genuine) continue;
        }
        // A Laurent part with many terms tends to print fatter
        // than the Weierstrass form it replaces (measured:
        // (2+3sin L)/(sin L (1-cos L)) 16 -> 23 leaves); cap it.
        if (!uZero) {
            int terms = 0;
            for (TT v : U) if (v != TT(0)) ++terms;
            if (terms > 1) continue;
        }
        int score = (uZero ? 0 : 100) +
                    static_cast<int>(D.size()) * 4 +
                    static_cast<int>(V.size()) +
                    static_cast<int>(U.size());
        // V proportional to D' integrates to a single ln|D| term:
        // prefer that orientation (sin(2L)/(4+9sin^2 L) via
        // u = sin L, not the two-log u = cos L form).
        if (!vZero && D.size() > 1) {
            Poly Dp(D.size() - 1, TT(0));
            for (std::size_t j = 1; j < D.size(); ++j)
                Dp[j - 1] = D[j] * TT(static_cast<long>(j));
            clean(Dp);
            const TT sc = std::max(polyNormT<TT>(V), polyNormT<TT>(Dp));
            bool prop = sc > TT(0);
            TT r = TT(0);
            bool haveR = false;
            for (std::size_t j = 0; prop && j < std::max(V.size(), Dp.size()); ++j) {
                const TT vv = j < V.size() ? V[j] : TT(0);
                const TT dd = j < Dp.size() ? Dp[j] : TT(0);
                if (!haveR && dd != TT(0)) { r = vv / dd; haveR = true; }
                if (std::abs(vv - r * dd) > sc * TT(1e-12L)) prop = false;
            }
            if (!haveR) prop = false;
            if (prop && r != TT(0)) score -= 50;
        }
        cands.push_back(Cand{orient, U, V, D, score});
    }
    if (cands.empty()) return NIL;
    std::sort(cands.begin(), cands.end(),
              [](const Cand& x, const Cand& y) { return x.score < y.score; });
    const Cand& cd = cands[0];
    Id L = mul(C(a0), X);
    if (b0 != TT(0)) L = add(L, C(b0));
    const Id uNode = mk(cd.orient == 0 ? Op::Cos : Op::Sin, L);
    Id res = NIL;
    if (!pzero<TT>(cd.U)) {
        // Laurent part: sum coef * u^m, integrated by rounds 529/530
        // (antider already accounts for L = a0*x+b0).
        int k = 0;
        TT dc = TT(0);
        for (std::size_t j = 0; j < cd.D.size(); ++j)
            if (cd.D[j] != TT(0)) { k = static_cast<int>(j); dc = cd.D[j]; }
        if (dc == TT(0) || k > 12) return NIL;
        Id node = NIL;
        for (std::size_t j = 0; j < cd.U.size(); ++j) {
            if (cd.U[j] == TT(0)) continue;
            const int m = static_cast<int>(j) - k;
            Id term = mul(C(cd.U[j] / dc),
                          m >= 0 ? ipw(uNode, m)
                                 : dv(cst(1), ipw(uNode, -m)));
            node = node == NIL ? term : add(node, term);
        }
        if (node == NIL) return NIL;
        const Id F = antider(node, depth + 1);
        if (F == NIL) return NIL;
        res = F;
    }
    if (!pzero<TT>(cd.V)) {
        // o*V(u)/D(u): du = (orient 0 ? -a0 : a0) * o dx.
        Poly N = cd.V;
        const TT scale = (cd.orient == 0 ? TT(-1) : TT(1)) / a0;
        for (TT& v : N) v *= scale;
        Id G;
        // V = r*D' exactly: single ln|D(u)| term, leaner than the
        // partial-fraction split ratIntegrate would print for real
        // roots of D (sin(2L)/(4+9sin^2 L) -> (1/9)ln|4+9sin^2 L|).
        bool propDone = false;
        if (cd.D.size() > 1) {
            Poly Dp(cd.D.size() - 1, TT(0));
            for (std::size_t j = 1; j < cd.D.size(); ++j)
                Dp[j - 1] = cd.D[j] * TT(static_cast<long>(j));
            const TT sc = std::max(polyNormT<TT>(cd.V), polyNormT<TT>(Dp));
            bool prop = sc > TT(0);
            TT r = TT(0);
            bool haveR = false;
            for (std::size_t j = 0; prop && j < std::max(cd.V.size(), Dp.size()); ++j) {
                const TT vv = j < cd.V.size() ? cd.V[j] : TT(0);
                const TT dd = j < Dp.size() ? Dp[j] : TT(0);
                if (!haveR && dd != TT(0)) { r = vv / dd; haveR = true; }
                if (std::abs(vv - r * dd) > sc * TT(1e-12L)) prop = false;
            }
            if (!haveR) prop = false;
            if (prop && r != TT(0)) {
                Id dNode = NIL;
                for (std::size_t j = 0; j < cd.D.size(); ++j) {
                    if (cd.D[j] == TT(0)) continue;
                    Id term = mul(C(cd.D[j]), ipw(uNode, static_cast<int>(j)));
                    dNode = dNode == NIL ? term : add(dNode, term);
                }
                G = mul(C(scale * r), lnAbs(dNode));
                propDone = true;
            }
        }
        if (propDone) {
            res = res == NIL ? G : add(res, G);
            return res;
        }
        if (cd.D.size() == 1) {
            Poly Nc = N;
            for (TT& v : Nc) v /= cd.D[0];
            G = fromCoefT<TT>(Nc, 1);
        } else {
            G = ratIntegrateT<TT>(N, cd.D);
        }
        if (G == NIL) return NIL;
        std::unordered_map<Id, Id> memo;
        const Id F = substX(G, uNode, memo);
        if (F == NIL) return NIL;
        res = res == NIL ? F : add(res, F);
    }
    return res;
}

// Even rational functions of sin/cos of one angle via t = tan(L)
// (round 532, grade-A hunt).  The integrand is read as P(s,c)/Q(s,c),
// s = sin L, c = cos L, L = a*x+b (atoms sin/cos/tan of integer
// multiples of L expanded as in rounds 530/531; tan only at
// multiple +-1).  When every monomial of P has the same total-degree
// parity and every monomial of Q has that same parity, the ratio is
// invariant under L -> L+pi, hence a rational function of t = tan L:
// s^p*c^q = t^p*c^(p+q) and c^2 = 1/(1+t^2), so with H_F the max of
// (deg-parity)/2 over the monomials of F,
//   P/Q = [P1(t)/(1+t^2)^H_P] / [Q1(t)/(1+t^2)^H_Q]
// (the common c^parity factor cancels), and dx = dt/(a*(1+t^2)).
// This covers 1/(2+3cos^2 L), 1/(4-3cos^2 L+5sin^2 L),
// sin^2 L/cos(2L) and sin(2L)/(cos^4 L+sin^4 L), which fell to the
// bloated Weierstrass t=tan(L/2) form (45/40/42/33 leaves) or to the
// round-531 decomposition.  Lean integration of the t-rational:
// N odd / D even substitutes w = t^2 (sin(2L)/(cos^4+sin^4) becomes
// (1/2)*atan(tan^2 L), continuous across L = pi/2, no jump term);
// a quadratic denominator gets the textbook ln/atan/log form with
// no tiny partial-fraction residues; anything else goes through
// ratIntegrateT.  The atan(tan L) jump at L = pi/2 mod pi is
// cancelled by the floor correction of round 430, so definite
// integrals across pi/2 are correct where the integrand is smooth;
// log/polynomial singularities in t occur only where the integrand
// itself has a pole (t -> infinity with a non-vanishing log or
// polynomial part forces the integrand to blow up at cos L = 0).
// Domain/branch: valid on any interval where the integrand is
// defined; logs use ln|.|.  Refuses: monomial or constant Q
// (rounds 529/530 turf), mixed parity (round 531 / Weierstrass
// turf), fractional powers, hyperbolic, parameters, x/exp factors,
// incommensurate angles, a repeated (1+t^2) denominator factor
// (repeated +-i root, as in round 380), large degrees.
template <typename TT> inline Id Engine::trigEvenRatAntiderT(Id i, bool wOnly) {
    using Mono = std::map<std::pair<int, int>, TT>;  // (p,q) -> coef
    using Poly = std::vector<TT>;
    struct RatM { Mono N, D; };
    auto C = [this](TT v) { return cst(static_cast<long double>(v)); };
    // Pass 1: collect atoms, fix base angle L (smallest |a|).
    TT a0 = TT(0), b0 = TT(0);
    bool haveBase = false;
    std::function<bool(Id, int)> collect = [&](Id f, int depth2) -> bool {
        if (depth2 > 64) return false;
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Sin: case Op::Cos: case Op::Tan: {
                TT a, b;
                if (!linT<TT>(fn.a, a, b) || a == TT(0)) return false;
                if (!haveBase || fabsl(static_cast<long double>(a)) <
                                     fabsl(static_cast<long double>(a0))) {
                    haveBase = true; a0 = a; b0 = b;
                }
                return true;
            }
            case Op::Const: return true;
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                return collect(fn.a, depth2 + 1) && collect(fn.b, depth2 + 1);
            case Op::Neg: case Op::PowI:
                return collect(fn.a, depth2 + 1);
            case Op::Pow:
                return collect(fn.a, depth2 + 1) && t[fn.b].op == Op::Const;
            default: return !fn.hasX && !fn.hasY;
        }
    };
    if (!collect(i, 0) || !haveBase) return NIL;
    auto multiple = [&](Id arg) -> int {
        TT a, b;
        if (!linT<TT>(arg, a, b)) return 0;
        const long double r = static_cast<long double>(a / a0);
        const long m = std::lround(r);
        if (m == 0 || m < -12 || m > 12) return 0;
        const long double tol = 1e-12L;
        if (fabsl(r - static_cast<long double>(m)) > tol) return 0;
        if (fabsl(static_cast<long double>(b) -
                  static_cast<long double>(m) * static_cast<long double>(b0)) >
            tol * (1.0L + fabsl(static_cast<long double>(b)))) return 0;
        return static_cast<int>(m);
    };
    auto binom = [](int n, int k) -> TT {
        TT r = TT(1);
        for (int j = 1; j <= k; ++j) r = r * TT(n - k + j) / TT(j);
        return r;
    };
    auto prune = [](Mono& m) {
        for (auto it = m.begin(); it != m.end();)
            if (it->second == TT(0)) it = m.erase(it); else ++it;
    };
    auto mulMono = [&](const Mono& A, const Mono& B, Mono& out) -> bool {
        out.clear();
        for (auto& [ka, va] : A)
            for (auto& [kb, vb] : B) {
                const int p = ka.first + kb.first;
                const int q = ka.second + kb.second;
                if (p < -16 || p > 16 || q < -16 || q > 16) return false;
                out[{p, q}] += va * vb;
            }
        prune(out);
        return out.size() <= 96;
    };
    auto addMono = [&](const Mono& A, const Mono& B, TT sgn, Mono& out) -> bool {
        out = A;
        for (auto& [k, v] : B) out[k] += sgn * v;
        prune(out);
        return out.size() <= 96;
    };
    // Pass 2: evaluate as a rational function in s = sin L, c = cos L.
    std::function<bool(Id, RatM&, int)> eval =
        [&](Id f, RatM& out, int depth2) -> bool {
        if (depth2 > 64) return false;
        const Node fn = t[f];
        if (!fn.hasX && !fn.hasY && fn.op != Op::Const &&
            fn.op != Op::Add && fn.op != Op::Sub && fn.op != Op::Mul &&
            fn.op != Op::Div && fn.op != Op::Neg && fn.op != Op::PowI &&
            fn.op != Op::Pow)
            return false;  // parameters / x-free specials refuse
        switch (fn.op) {
            case Op::Const:
                if (fn.v == 0.0L) return false;
                out = RatM{{{{0, 0}, static_cast<TT>(fn.v)}},
                           {{{0, 0}, TT(1)}}};
                return true;
            case Op::Sin: case Op::Cos: {
                const int m = multiple(fn.a);
                if (m == 0) return false;
                const int am = m < 0 ? -m : m;
                Mono num;
                for (int j = 0; j <= am; ++j) {
                    const TT coef = binom(am, j) *
                        ((j % 4 == 2 || j % 4 == 3) ? TT(-1) : TT(1));
                    if (fn.op == Op::Cos) {
                        if (j % 2 == 0) num[{j, am - j}] += coef;
                    } else {
                        if (j % 2 == 1)
                            num[{j, am - j}] += coef * TT(m < 0 ? -1 : 1);
                    }
                }
                prune(num);
                out = RatM{num, {{{0, 0}, TT(1)}}};
                return !num.empty();
            }
            case Op::Tan: {
                const int m = multiple(fn.a);
                if (m != 1 && m != -1) return false;
                out = RatM{{{{1, 0}, TT(m)}}, {{{0, 1}, TT(1)}}};
                return true;
            }
            case Op::Neg: {
                if (!eval(fn.a, out, depth2 + 1)) return false;
                for (auto& [k, v] : out.N) v = -v;
                return true;
            }
            case Op::Add: case Op::Sub: {
                RatM A, B;
                if (!eval(fn.a, A, depth2 + 1) || !eval(fn.b, B, depth2 + 1))
                    return false;
                Mono t1, t2;
                if (!mulMono(A.N, B.D, t1) || !mulMono(B.N, A.D, t2) ||
                    !addMono(t1, t2, fn.op == Op::Add ? TT(1) : TT(-1),
                             out.N) ||
                    !mulMono(A.D, B.D, out.D))
                    return false;
                return !out.N.empty() && !out.D.empty();
            }
            case Op::Mul: case Op::Div: {
                RatM A, B;
                if (!eval(fn.a, A, depth2 + 1) || !eval(fn.b, B, depth2 + 1))
                    return false;
                if (fn.op == Op::Div) std::swap(B.N, B.D);
                return mulMono(A.N, B.N, out.N) && mulMono(A.D, B.D, out.D) &&
                       !out.N.empty() && !out.D.empty();
            }
            case Op::PowI: case Op::Pow: {
                long e;
                if (fn.op == Op::PowI) e = fn.n;
                else {
                    if (t[fn.b].op != Op::Const) return false;
                    const long double ev = t[fn.b].v;
                    e = std::lround(ev);
                    if (fabsl(ev - static_cast<long double>(e)) > 1e-12L)
                        return false;
                }
                if (e < -12 || e > 12) return false;
                RatM A;
                if (!eval(fn.a, A, depth2 + 1)) return false;
                if (e < 0) { std::swap(A.N, A.D); e = -e; }
                out = RatM{{{{0, 0}, TT(1)}}, {{{0, 0}, TT(1)}}};
                for (long j = 0; j < e; ++j) {
                    Mono nN, nD;
                    if (!mulMono(out.N, A.N, nN) || !mulMono(out.D, A.D, nD))
                        return false;
                    out.N = nN; out.D = nD;
                }
                return !out.N.empty() && !out.D.empty();
            }
            default: return false;
        }
    };
    RatM R;
    if (!eval(i, R, 0)) return NIL;
    // Clear negative exponents: P, Q polynomials in s, c.
    int shP = 0, shQ = 0;
    for (auto& [k, v] : R.N) {
        shP = std::max(shP, -k.first);
        shQ = std::max(shQ, -k.second);
    }
    for (auto& [k, v] : R.D) {
        shP = std::max(shP, -k.first);
        shQ = std::max(shQ, -k.second);
    }
    Mono P, Q;
    for (auto& [k, v] : R.N) P[{k.first + shP, k.second + shQ}] = v;
    for (auto& [k, v] : R.D) Q[{k.first + shP, k.second + shQ}] = v;
    if (Q.size() <= 1) return NIL;  // monomial denom: rounds 529/530
    // Uniform total-degree parity, equal in P and Q.
    auto parityOf = [](const Mono& F, int& par, int& H) -> bool {
        par = -1; H = 0;
        for (auto& [k, v] : F) {
            const int d = k.first + k.second;
            if (d > 16) return false;
            if (par < 0) par = d % 2;
            else if (d % 2 != par) return false;
            H = std::max(H, (d - par) / 2);
        }
        return par >= 0;
    };
    int parP, parQ, HP, HQ;
    if (!parityOf(P, parP, HP) || !parityOf(Q, parQ, HQ) || parP != parQ)
        return NIL;
    // F1(t): sum coef * t^p * (1+t^2)^(H - (d-par)/2).
    auto toT = [&](const Mono& F, int par, int H) {
        Poly out{TT(0)};
        const Poly onePlusT2{TT(1), TT(0), TT(1)};
        for (auto& [k, v] : F) {
            const int d = k.first + k.second;
            Poly term(static_cast<std::size_t>(k.first) + 1, TT(0));
            term[static_cast<std::size_t>(k.first)] = v;
            for (int j = 0; j < H - (d - par) / 2; ++j)
                term = pmul<TT>(term, onePlusT2);
            out = paddsub<TT>(out, term, TT(1));
        }
        return out;
    };
    Poly P1 = toT(P, parP, HP), Q1 = toT(Q, parQ, HQ);
    // Integral in t: P1/Q1 * (1+t^2)^(HQ-HP-1) dt, divided by a0.
    Poly N = P1, D = Q1;
    const Poly onePlusT2{TT(1), TT(0), TT(1)};
    const int e = HQ - HP - 1;
    for (int j = 0; j < e; ++j) N = pmul<TT>(N, onePlusT2);
    for (int j = 0; j < -e; ++j) D = pmul<TT>(D, onePlusT2);
    auto clean = [](Poly& p) {
        TT mx = TT(0);
        for (TT v : p) mx = std::max(mx, std::abs(v));
        if (mx > TT(0))
            for (TT& v : p)
                if (std::abs(v) <= mx * TT(1e-13L)) v = TT(0);
        ptrim<TT>(p);
        if (p.empty()) p = {TT(0)};
    };
    clean(N); clean(D);
    if (pzero<TT>(N) || pzero<TT>(D)) return NIL;
    // Cancel gcd(N, D), quotients reconfirmed.
    {
        Poly g = polyGCDT<TT>(N, D);
        if (!g.empty() && g.size() > 1) {
            auto qn = polyDivModT<TT>(N, g);
            auto qd = polyDivModT<TT>(D, g);
            const TT sc = std::max(polyNormT<TT>(N), polyNormT<TT>(D));
            if ((!pzero<TT>(qn.second) &&
                 polyNormT<TT>(qn.second) > TT(1e-9L) * sc) ||
                (!pzero<TT>(qd.second) &&
                 polyNormT<TT>(qd.second) > TT(1e-9L) * sc))
                return NIL;
            N = qn.first; D = qd.first;
            clean(N); clean(D);
            if (pzero<TT>(N) || pzero<TT>(D)) return NIL;
        }
    }
    if (N.size() > 9 || D.size() > 9) return NIL;  // degrees <= 8
    // Repeated (1+t^2) factor in D: repeated +-i root (round 380).
    {
        auto divBy1pt2 = [](Poly p, Poly& q) -> bool {
            if (p.size() < 3) return false;
            q.assign(p.size() - 2, TT(0));
            for (long x = static_cast<long>(p.size()) - 1; x >= 2; --x) {
                const TT c = p[static_cast<std::size_t>(x)];
                q[static_cast<std::size_t>(x - 2)] = c;
                p[static_cast<std::size_t>(x)] = TT(0);
                p[static_cast<std::size_t>(x - 2)] -= c;
            }
            long double mx = 0;
            for (TT v : q) mx = std::max(mx, fabsl((long double)v));
            return fabsl((long double)p[0]) <= 1e-12L * (1.0L + mx) &&
                   fabsl((long double)p[1]) <= 1e-12L * (1.0L + mx);
        };
        Poly q1, q2;
        if (divBy1pt2(D, q1) && divBy1pt2(q1, q2)) return NIL;
    }
    // Lean rational integral in the placeholder variable X:
    // quadratic denominator in textbook form, else ratIntegrateT.
    std::function<Id(Poly, Poly)> ratIntLean = [&](Poly n, Poly d) -> Id {
        clean(n); clean(d);
        if (pzero<TT>(d)) return NIL;
        if (d.size() == 1) {
            Poly nc = n;
            for (TT& v : nc) v /= d[0];
            return fromCoefT<TT>(nc, 1);
        }
        if (d.size() == 3 && n.size() <= 2) {
            const TT d0 = d[0], d1 = d[1], d2 = d[2];
            const TT n0 = n.size() > 0 ? n[0] : TT(0);
            const TT n1 = n.size() > 1 ? n[1] : TT(0);
            const TT scale = std::max({std::abs(n0), std::abs(n1),
                                       std::abs(d0), std::abs(d1),
                                       std::abs(d2), TT(1)});
            Id res = NIL;
            auto addTerm = [&](TT coef, Id node) {
                if (std::abs(coef) <= scale * TT(1e-14L)) return;
                const Id term = mul(C(coef), node);
                res = res == NIL ? term : add(res, term);
            };
            // (n1/(2 d2)) * ln|D|
            if (n1 != TT(0)) {
                Id dNode = NIL;
                for (std::size_t j = 0; j < 3; ++j) {
                    if (d[j] == TT(0)) continue;
                    const Id term = mul(C(d[j]), ipw(X, static_cast<int>(j)));
                    dNode = dNode == NIL ? term : add(dNode, term);
                }
                addTerm(n1 / (TT(2) * d2), lnAbs(dNode));
            }
            const TT K = n0 - n1 * d1 / (TT(2) * d2);
            if (std::abs(K) > scale * TT(1e-14L)) {
                const TT disc = d1 * d1 - TT(4) * d2 * d0;
                const TT dscale = std::max(d1 * d1,
                                           std::abs(TT(4) * d2 * d0));
                if (disc < -dscale * TT(1e-13L)) {
                    const TT sq = std::sqrt(-disc);
                    const Id arg = dv(add(mul(C(TT(2) * d2), X), C(d1)),
                                      C(sq));
                    addTerm(K * TT(2) / sq, mk(Op::Atan, arg));
                } else if (disc > dscale * TT(1e-13L)) {
                    const TT sq = std::sqrt(disc);
                    const TT r1 = (-d1 + sq) / (TT(2) * d2);
                    const TT r2 = (-d1 - sq) / (TT(2) * d2);
                    const TT cf = K / (d2 * (r1 - r2));
                    addTerm(cf, lnAbs(sub(X, C(r1))));
                    addTerm(-cf, lnAbs(sub(X, C(r2))));
                } else {
                    const Id den = add(mul(C(TT(2) * d2), X), C(d1));
                    addTerm(-K * TT(2), dv(cst(1), den));
                }
            }
            return res == NIL ? cst(0) : res;
        }
        return ratIntegrateT<TT>(n, d);
    };
    if (wOnly) {
        // Pre-decomposition call: only the lean w = t^2 quadratic
        // case may jump the round-531 queue (its ln|D(sin/cos L)|
        // forms are leaner elsewhere, e.g. sin(2L)/(4+9sin^2 L)).
        bool nOddW = true, dEvenW = true;
        for (std::size_t j = 0; j < N.size(); ++j)
            if (j % 2 == 0 && N[j] != TT(0)) nOddW = false;
        for (std::size_t j = 0; j < D.size(); ++j)
            if (j % 2 == 1 && D[j] != TT(0)) dEvenW = false;
        // Only N = c*t over an irreducible quadratic in w = t^2
        // (pure atan(tan^2 L) form): the log forms lose to the
        // decomposition's ln|D(sin/cos L)| (measured A->B on
        // sin^3 L/cos(3L), leaf 9->16 on sin(2L)/(4+9sin^2 L)).
        if (!nOddW || !dEvenW || N.size() != 2 || D.size() != 5 ||
            D[2] * D[2] - TT(4) * D[4] * D[0] >= TT(0))
            return NIL;
    }
    const Id Lnode = linNodeT<TT>(a0, b0);
    const Id tanL = mk(Op::Tan, Lnode);
    Id res;
    // N odd / D even: w = t^2, integral (1/2) * G(w), w = tan^2 L.
    bool nOdd = true, dEven = true;
    for (std::size_t j = 0; j < N.size(); ++j)
        if (j % 2 == 0 && N[j] != TT(0)) nOdd = false;
    for (std::size_t j = 0; j < D.size(); ++j)
        if (j % 2 == 1 && D[j] != TT(0)) dEven = false;
    if (nOdd && dEven && N.size() >= 2) {
        Poly Nw, Dw;
        for (std::size_t j = 1; j < N.size(); j += 2) Nw.push_back(N[j]);
        for (std::size_t j = 0; j < D.size(); j += 2) Dw.push_back(D[j]);
        const Id G = ratIntLean(Nw, Dw);
        if (G == NIL) return NIL;
        std::unordered_map<Id, Id> memo;
        res = substX(G, ipw(tanL, 2), memo);
        if (res == NIL) return NIL;
        res = mul(C(TT(0.5L) / a0), res);
        return res;
    }
    const Id G = ratIntLean(N, D);
    if (G == NIL) return NIL;
    {
        std::unordered_map<Id, Id> memo;
        res = substX(G, tanL, memo);
    }
    if (res == NIL) return NIL;
    {   // branch correction (round 430): floor((L+pi/2)/pi)
        const long double pi = std::numbers::pi_v<long double>;
        const Id fArg = dv(add(Lnode, cst(pi / 2.0L)), cst(pi));
        res = atanBranchCorr(res, G, fArg);
    }
    return mul(cst(static_cast<long double>(TT(1) / a0)), res);
}

// Rationalizing substitution for fractional powers of one affine
// base (round 533, cheap step of the 12 independent suites): if
// every fractional-power atom of the integrand is (c*L)^(p/q) with
// the same affine L = a0*x+b0 up to a positive scale c (sqrt/cbrt
// included), substitute u = L^(1/n), n = lcm of the denominators
// (n <= 12), x = (u^n-b0)/a0, dx = n*u^(n-1)/a0 du, integrate the
// rewritten integrand recursively with the existing engine (the
// dummy variable reuses X) and substitute u = L^(1/n) back.  This
// closes the textbook family exp/sin/cos/atan/ln(sqrt(x)),
// sin(x^(1/3)), exp(x^(2/3)), ln(x)/sqrt(2x+3) and variants, which
// used to fall to quadrature.  Dispatch is LATE: antider() calls
// this only after antiderImpl returned NIL, so no existing lean
// form is shadowed (grade-A guard); it also fires on NIL pieces
// of sums and on nested radicals (sqrt(sqrt(x)) strips one layer
// per recursion level, bounded by the antider depth cap).
// Domain/branch: principal real root.  For even n, u >= 0 and the
// form is valid where L > 0 (continuity at L = 0 when it extends);
// (c*L)^(p/q) = c^(p/q)*u^(p*n/q) there.  For odd n every q is odd,
// u is the real n-th root (cbrt node when n = 3) and the same
// identity holds for L of either sign.  Domain conditions are
// inferred from the printed tree (sqrt arg >= 0, ln arg > 0, ...)
// as with the other rules.  Refuses: two incompatible affine bases
// (sqrt(x)+sqrt(1+x)), parameters, free y/z/u variables, Int/Pw/
// Floor/special-function nodes in the integrand, n > 12, large
// exponents or trees.  A transformed integral that still fails,
// or a back-substitution through an Int/Pw node, refuses cleanly
// and quadrature keeps the case.
template <typename TT> inline Id Engine::fracPowSubstAntiderT(Id i, int depth) {
    if (depth > 36 || hasParam(i) || hasFreeYZ(i)) return NIL;
    struct Atom { TT a, b; int p, q; };
    auto ratExp = [](long double ev, int& p, int& q) -> bool {
        for (int qq = 1; qq <= 12; ++qq) {
            const long double pp = roundl(ev * qq);
            if (fabsl(ev - pp / qq) <= 1e-12L * std::max(1.0L, fabsl(ev))) {
                if (fabsl(pp) > 24.0L) return false;
                p = static_cast<int>(pp); q = qq;
                const int g = std::gcd(p < 0 ? -p : p, q);
                if (g > 1) { p /= g; q /= g; }
                return true;
            }
        }
        return false;
    };
    // Atom test: Sqrt/Cbrt/Pow(.,p/q), q >= 2, of an affine base.
    auto atomOf = [&](Id f, Atom& at) -> bool {
        const Node fn = t[f];
        int p, q;
        Id base;
        if (fn.op == Op::Sqrt) { p = 1; q = 2; base = fn.a; }
        else if (fn.op == Op::Cbrt) { p = 1; q = 3; base = fn.a; }
        else if (fn.op == Op::Pow && !t[fn.b].hasX &&
                 ratExp(static_cast<long double>(t[fn.b].v), p, q) && q >= 2) {
            base = fn.a;
        } else return false;
        TT a, b;
        if (!linT<TT>(base, a, b) || a == TT(0)) return false;
        at = {a, b, p, q};
        return true;
    };
    auto binary = [](Op op) {
        return op == Op::Add || op == Op::Sub || op == Op::Mul ||
               op == Op::Div || op == Op::Pow || op == Op::Hypot ||
               op == Op::Atan2 || op == Op::Max || op == Op::Min;
    };
    std::vector<Atom> atoms;
    std::unordered_set<Id> seen;
    std::function<bool(Id, int)> collect = [&](Id f, int d) -> bool {
        if (d > 64) return false;
        const Node fn = t[f];
        if (!fn.hasX && !fn.hasY) return true;
        if (!seen.insert(f).second) return true;
        if (seen.size() > 400) return false;
        switch (fn.op) {
            case Op::Param: case Op::VarY: case Op::VarYp: case Op::VarZ:
            case Op::VarU: case Op::Int: case Op::Pw: case Op::Floor:
            case Op::Hyp2F1: case Op::CDilog: case Op::AppellF1:
            case Op::SHyp2F1: case Op::CGammaInc: case Op::SCHyp2F1: case Op::SBessel:
            case Op::SHyp1F1:
                return false;
            case Op::Var: return true;
            default: break;
        }
        Atom at;
        if (atomOf(f, at)) { atoms.push_back(at); return true; }
        if (binary(fn.op))
            return collect(fn.a, d + 1) && collect(fn.b, d + 1);
        return collect(fn.a, d + 1);
    };
    if (!collect(i, 0) || atoms.empty()) return NIL;
    // Base L: smallest |a| (then |b|) keeps u and x(u) lean.
    Atom base = atoms[0];
    for (const Atom& at : atoms)
        if (fabsl(static_cast<long double>(at.a)) <
                fabsl(static_cast<long double>(base.a)) ||
            (at.a == base.a &&
             fabsl(static_cast<long double>(at.b)) <
                 fabsl(static_cast<long double>(base.b))))
            base = at;
    const TT a0 = base.a, b0 = base.b;
    long long n = 1;
    for (const Atom& at : atoms) {
        const TT c = at.a / a0;
        if (!(c > TT(0)) ||
            fabsl(static_cast<long double>(at.b - c * b0)) >
                1e-12L * std::max(1.0L, fabsl(static_cast<long double>(at.b))))
            return NIL;  // incompatible affine bases
        n = n / std::gcd(n, (long long)at.q) * at.q;
        if (n > 12) return NIL;
    }
    const int nn = static_cast<int>(n);
    for (const Atom& at : atoms)
        if (std::abs(at.p * (nn / at.q)) > 48) return NIL;
    const Id xRepl = add(mul(cst(static_cast<long double>(TT(1) / a0)),
                             ipw(X, nn)),
                         cst(static_cast<long double>(-b0 / a0)));
    std::unordered_map<Id, Id> memo;
    std::function<Id(Id, int)> rewrite = [&](Id f, int d) -> Id {
        if (d > 64) return NIL;
        const Node fn = t[f];
        if (!fn.hasX) return f;
        if (fn.op == Op::Var) return xRepl;
        if (auto it = memo.find(f); it != memo.end()) return it->second;
        Id r;
        Atom at;
        if (atomOf(f, at)) {
            const long double c = static_cast<long double>(at.a / a0);
            const long double cf = powl(c, (long double)at.p / at.q);
            if (!std::isfinite(static_cast<double>(cf))) return NIL;
            r = mul(cst(cf), ipw(X, at.p * (nn / at.q)));
        } else if (fn.op == Op::Pow && !t[fn.a].hasX && !t[fn.a].hasY &&
                   evalAtL(fn.a, 0.37L) > 0.0L &&
                   std::isfinite(static_cast<double>(evalAtL(fn.a, 0.37L)))) {
            // c^g(u) = exp(ln(c)*g(u)): the engine's exp families
            // key on the Exp node (e^sqrt(x) parses as Pow(e,.),
            // with e itself an Exp(1) node, not a Const).
            const Id rb = rewrite(fn.b, d + 1);
            if (rb == NIL) return NIL;
            r = mk(Op::Exp, mul(cst(logl(evalAtL(fn.a, 0.37L))), rb));
        } else if (binary(fn.op)) {
            const Id ra = rewrite(fn.a, d + 1);
            if (ra == NIL) return NIL;
            const Id rb = rewrite(fn.b, d + 1);
            if (rb == NIL) return NIL;
            // Smart constructors: raw mk trees (x^2*exp(u))*(2u)
            // miss the parts rules that the parsed form hits.
            r = fn.op == Op::Add ? add(ra, rb)
                : fn.op == Op::Sub ? sub(ra, rb)
                : fn.op == Op::Mul ? mul(ra, rb)
                : fn.op == Op::Div ? dv(ra, rb)
                                   : mk(fn.op, ra, rb);
        } else if (fn.op == Op::PowI) {
            const Id ra = rewrite(fn.a, d + 1);
            if (ra == NIL) return NIL;
            r = ipw(ra, fn.n);
        } else {
            const Id ra = rewrite(fn.a, d + 1);
            if (ra == NIL) return NIL;
            r = mk(fn.op, ra);
        }
        memo[f] = r;
        return r;
    };
    Id g0 = rewrite(i, 0);
    if (g0 == NIL) return NIL;
    // Cancel u powers in a lone denominator against the dx factor
    // u^(nn-1): ln(x)/sqrt(2x+3) becomes ln((u^2-3)/2), not
    // ln((u^2-3)/2)/u*u, which no rule simplifies.
    int dxPow = nn - 1;
    {
        std::function<Id(Id, int&)> stripU = [&](Id f, int& k) -> Id {
            if (k <= 0) return f;
            const Node fn = t[f];
            if (fn.op == Op::Var) { --k; return cst(1); }
            if (fn.op == Op::PowI && t[fn.a].op == Op::Var && fn.n > 0) {
                const int r = std::min(k, fn.n);
                k -= r;
                return ipw(X, fn.n - r);
            }
            if (fn.op == Op::Mul) {
                const Id ra = stripU(fn.a, k);
                const Id rb = stripU(fn.b, k);
                return mul(ra, rb);
            }
            return f;
        };
        std::vector<Id> fac;
        flatten(g0, fac);
        int divAt = -1, divs = 0;
        for (std::size_t j = 0; j < fac.size(); ++j)
            if (t[fac[j]].op == Op::Div) { ++divs; divAt = (int)j; }
        if (divs == 1 && dxPow > 0) {
            const Node dn = t[fac[divAt]];
            int k = dxPow;
            const Id den = stripU(dn.b, k);
            if (k < dxPow) {
                fac[divAt] = dv(dn.a, den);
                dxPow = k;
                g0 = fac[0];
                for (std::size_t j = 1; j < fac.size(); ++j)
                    g0 = mul(g0, fac[j]);
            }
        }
    }
    Id g = mul(g0, mul(cst(static_cast<long double>(TT(nn) / a0)),
                             ipw(X, dxPow)));
    // Canonicalise like the parser does: raw (x^2*exp(u))*(2u)
    // misses the monomial-parts rule that 2*u^3*exp(u) hits
    // (x*exp(sqrt(x)), sqrt(2x+3)*exp(sqrt(2x+3))).
    {
        std::unordered_map<Id, Id> sm;
        g = simplifyTree(g, sm);
        // Merge constant and x-power factors into one monomial:
        // (x^2*exp(u))*(2u) -> 2*u^3*exp(u), the spelling the
        // monomial-parts rule matches (x*exp(sqrt(x)) and the
        // nested-radical recursion exp(sqrt(sqrt(x)))).
        if (t[g].op == Op::Mul) {
            std::vector<Id> fac;
            flatten(g, fac);
            long double cf = 1.0L;
            int kPow = 0;
            std::vector<Id> rest;
            bool ok = true;
            for (Id f : fac) {
                const Node fn = t[f];
                if (fn.op == Op::Const) cf *= fn.v;
                else if (fn.op == Op::Var) kPow += 1;
                else if (fn.op == Op::PowI && t[fn.a].op == Op::Var)
                    kPow += fn.n;
                else rest.push_back(f);
            }
            if (ok && cf != 0.0L && std::isfinite((double)cf) &&
                (kPow != 0 || cf != 1.0L)) {
                Id r = rest.empty() ? cst(1.0L) : rest[0];
                for (std::size_t j = 1; j < rest.size(); ++j)
                    r = mul(r, rest[j]);
                if (kPow != 0) r = mul(ipw(X, kPow), r);
                g = cf == 1.0L ? r : mul(cst(cf), r);
            }
        }
    }
    const Id F = antider(g, depth + 1);
    if (F == NIL) return NIL;
    const Id Lnode = linNodeT<TT>(a0, b0);
    const Id uExpr = nn == 2 ? mk(Op::Sqrt, Lnode)
                     : nn == 3 ? mk(Op::Cbrt, Lnode)
                               : mk(Op::Pow, Lnode, cst(1.0L / nn));
    std::unordered_map<Id, Id> smemo;
    const Id back = substX(F, uExpr, smemo);
    return back;
}

// General substitution u = g(x) plus normalisation / expansion
// rewrites (round 534, cheap step of the 12 independent suites,
// block 1 remainder after the fractional-power substitution of
// round 533).  Dispatch is LATE: antider() calls this only after
// antiderImpl and fracPowSubstAntiderT returned NIL, so no existing
// lean form is shadowed (grade-A guard).  Three identity rewrites
// are tried first, in the original variable:
//   * normalisation: ln(exp(g)) = g, ln(c^g) = g*ln(c),
//     ln(h^m) = m*ln|h| (integer m), ln(sqrt/cbrt(h)) = ln(h)/2
//     resp. /3 (the integrand is only defined for h > 0 there),
//     exp(ln(h)) = h, exp(p+q) = exp(p)*exp(q) when a summand
//     carries an exp/ln atom (e^(e^x+x) = e^x*exp(e^x)),
//     c^g = exp(ln(c)*g) for constant c > 0, sqrt(h^2) = |h|,
//     cbrt(h^3) = h, and conjugate rationalisation
//     num/(sqrt(A) +- sqrt(B)) = num*(sqrt(A) -+ sqrt(B))/(A-B)
//     (also sqrt(A) +- affine/constant), an identity wherever the
//     integrand is defined (the conjugate denominator vanishes
//     exactly where the original one does);
//   * expansion as a polynomial in its atoms (expandPoly) when a
//     power/product of sums is present: (x+sin(x))^2, (x+e^x)^2,
//     (x+1/x)*ln(x), x*(e^x*sin(x)+1)^2.
// Then general substitutions u = g(x) extracted from the integrand
// atoms, with x(u) and dx/du substituted through the whole tree
// (affine subexpressions are rewritten in closed form, the atom
// itself becomes u), the transformed integrand integrated
// recursively in the dummy variable X and u = g(x) substituted
// back:
//   * u = 1/L, L = a*x+b affine (sin(1/x)/x^2, (x+1)*e^(1/x)/x^4);
//   * u = c^L, constant c > 0 (sin(e^x) -> Si, e^x/cosh(e^x));
//   * u = ln(L) (sqrt(1+ln(x))/(x*ln(x)));
//   * u = L^n, n >= 2, when L^n sits inside a transcendental
//     (sin(x^2)/x -> Si(x^2)/2, exp(x^2)/x -> Ei(x^2)/2).  For even
//     n the back-substituted form is only accepted when the
//     transformed integrand has no fractional power of u left, so
//     the derivative identity extends to x < 0 (sqrt(u) = |x|
//     would flip the sign there); odd n uses the real root and is
//     global.
// A monomial merge cancels identical factors and collects powers
// of u in the transformed integrand (sqrt(1+u)/(u*e^u)*e^u becomes
// sqrt(1+u)/u).  Recursion safety: a stack of integrand ids
// currently being rewritten (u = 1/x ping-pong refuses) plus an
// attempt budget per chain; the global antider budget also caps
// the whole session.  Refuses: parameters, free y/z/u variables,
// Int/Pw/Floor/special-function nodes, trees over 400 nodes.  A
// transformed integral that still fails refuses cleanly and
// quadrature keeps the case.
template <typename TT> inline Id Engine::lateSubstAntiderT(Id i, int depth) {
    if (depth > 36 || hasParam(i) || hasFreeYZ(i)) return NIL;
    auto binary = [](Op op) {
        return op == Op::Add || op == Op::Sub || op == Op::Mul ||
               op == Op::Div || op == Op::Pow || op == Op::Hypot ||
               op == Op::Atan2 || op == Op::Max || op == Op::Min;
    };
    std::vector<Id> nodes;
    bool largeConst = false;
    {
        std::unordered_set<Id> seen;
        std::function<bool(Id, int)> collect = [&](Id f, int d) -> bool {
            if (d > 64) return false;
            const Node fn = t[f];
            if (!fn.hasX && !fn.hasY) {
                if (fn.op == Op::Const && std::fabs(fn.v) > 20.0L)
                    largeConst = true;
                return true;
            }
            if (!seen.insert(f).second) return true;
            if (seen.size() > 400) return false;
            // Fractional powers are fracPowSubstAntiderT turf
            // (round 533): rewriting them here fattened three
            // Timofeev forms, one A -> B (sin^6(x)*tan(x)/
            // cos(2x)^(3/4), 63 -> 115 leaves).  Sqrt/Cbrt atoms
            // stay eligible (conjugate rationalisation needs them).
            if (fn.op == Op::Pow && !t[fn.b].hasX && !t[fn.b].hasY) {
                const long double e = evalAtL(fn.b, 0.37L);
                if (std::isfinite(static_cast<double>(e)) &&
                    e != std::floor(e))
                    return false;
            }
            switch (fn.op) {
                case Op::Param: case Op::VarY: case Op::VarYp:
                case Op::VarZ: case Op::VarU: case Op::Int:
                case Op::Pw: case Op::Floor: case Op::Hyp2F1:
                case Op::CDilog: case Op::AppellF1: case Op::SHyp2F1:
                case Op::CGammaInc: case Op::SCHyp2F1: case Op::SBessel:
                case Op::SHyp1F1:
                    return false;
                case Op::Var: nodes.push_back(f); return true;
                default: break;
            }
            nodes.push_back(f);
            if (binary(fn.op))
                return collect(fn.a, d + 1) && collect(fn.b, d + 1);
            return collect(fn.a, d + 1);
        };
        if (!collect(i, 0)) return NIL;
    }
    // Large constants in the integrand (e.g. a repeated
    // antiderivative carrying a big offset/coefficients) close
    // here only with heavy cancellation: --rand worst diff went
    // 2.46e-15 -> 6.38e-13 on int(ln(1+(x+9)^2),4).  Refuse the
    // whole rewrite; quadrature keeps those cases accurately.
    if (largeConst) return NIL;
    if (std::find(lateSubstStack.begin(), lateSubstStack.end(), i) !=
        lateSubstStack.end())
        return NIL;
    if (lateSubstStack.empty()) lateSubstAttempts = 0;
    if (lateSubstAttempts >= 48) return NIL;
    lateSubstStack.push_back(i);
    struct Guard {
        Engine* e;
        ~Guard() { e->lateSubstStack.pop_back(); }
    } guard{this};
    auto inStack = [&](Id g) {
        return std::find(lateSubstStack.begin(), lateSubstStack.end(), g) !=
               lateSubstStack.end();
    };
    std::function<Id(Id)> tryAntider = [&](Id g) -> Id {
        if (g == NIL || inStack(g) || lateSubstAttempts >= 48) return NIL;
        ++lateSubstAttempts;
        return antider(g, depth + 1);
    };
    auto constVal = [&](Id f, long double& v) -> bool {
        if (t[f].hasX || t[f].hasY) return false;
        v = evalAtL(f, 0.37L);
        return std::isfinite(static_cast<double>(v));
    };
    auto affine = [&](Id f, TT& a, TT& b) -> bool {
        return linT<TT>(f, a, b);
    };
    // Bounded subtree scan with a predicate on node ids.
    std::function<bool(Id, const std::function<bool(Id)>&)> scanAny =
        [&](Id root, const std::function<bool(Id)>& pred) -> bool {
        std::unordered_set<Id> seen;
        std::function<bool(Id, int)> go = [&](Id f, int d) -> bool {
            if (d > 64 || !t[f].hasX) return false;
            if (!seen.insert(f).second) return false;
            if (seen.size() > 600) return false;
            if (pred(f)) return true;
            const Node fn = t[f];
            if (binary(fn.op)) return go(fn.a, d + 1) || go(fn.b, d + 1);
            if (fn.op == Op::Var) return false;
            return go(fn.a, d + 1);
        };
        return go(root, 0);
    };
    auto hasExpLnAtom = [&](Id f) -> bool {
        return scanAny(f, [&](Id g) {
            const Node gn = t[g];
            if (gn.op == Op::Exp || gn.op == Op::Ln) return true;
            long double c;
            return gn.op == Op::Pow && constVal(gn.a, c) && c > 0.0L;
        });
    };
    auto expandable = [&](Id f) -> bool {
        return scanAny(f, [&](Id g) {
            const Node gn = t[g];
            auto isSum = [&](Id h) {
                return t[h].op == Op::Add || t[h].op == Op::Sub;
            };
            if (gn.op == Op::PowI && gn.n >= 2 && isSum(gn.a)) return true;
            if (gn.op == Op::Mul && (isSum(gn.a) || isSum(gn.b))) return true;
            long double r;
            return gn.op == Op::Pow && isSum(gn.a) && constVal(gn.b, r) &&
                   r == std::floor(r) && r >= 2.0L && r <= 8.0L;
        });
    };
    // exp(arg), splitting exp(p+q) when a summand carries an
    // exp/ln atom (also scaled: exp(k*(p+q))).
    std::function<Id(Id)> expOf = [&](Id arg) -> Id {
        const Node an = t[arg];
        if ((an.op == Op::Add || an.op == Op::Sub) && hasExpLnAtom(arg)) {
            const Id q = an.op == Op::Add ? an.b : ng(an.b);
            return mul(expOf(an.a), expOf(q));
        }
        long double k;
        if (an.op == Op::Mul && constVal(an.a, k) && k != 0.0L &&
            (t[an.b].op == Op::Add || t[an.b].op == Op::Sub) &&
            hasExpLnAtom(an.b)) {
            const Node bn = t[an.b];
            const Id q = bn.op == Op::Add ? bn.b : ng(bn.b);
            return mul(expOf(mul(cst(k), bn.a)), expOf(mul(cst(k), q)));
        }
        if (an.op == Op::Ln) return an.a;  // exp(ln(h)) = h
        return mk(Op::Exp, arg);
    };
    // Normalisation rewrite (identities above); returns the tree
    // and whether anything changed.
    std::unordered_map<Id, std::pair<Id, bool>> nmemo;
    std::function<std::pair<Id, bool>(Id, int)> norm =
        [&](Id f, int d) -> std::pair<Id, bool> {
        if (d > 64 || !t[f].hasX) return {f, false};
        if (auto it = nmemo.find(f); it != nmemo.end()) return it->second;
        const Node fn = t[f];
        Id a = fn.a, b = fn.b;
        bool ch = false;
        if (binary(fn.op)) {
            auto ra = norm(fn.a, d + 1), rb = norm(fn.b, d + 1);
            a = ra.first; b = rb.first; ch = ra.second || rb.second;
        } else if (fn.op != Op::Var) {
            auto ra = norm(fn.a, d + 1);
            a = ra.first; ch = ra.second;
        }
        Id r = NIL;
        bool fired = false;
        long double c;
        if (fn.op == Op::Ln) {
            const Node an = t[a];
            if (an.op == Op::Exp) { r = an.a; fired = true; }
            else if (an.op == Op::Pow && constVal(an.a, c) && c > 0.0L) {
                r = mul(cst(logl(c)), an.b); fired = true;
            } else if (an.op == Op::PowI && an.n != 0 &&
                       std::abs(an.n) <= 12) {
                r = mul(cst(static_cast<long double>(an.n)),
                        mk(Op::Ln, mk(Op::Abs, an.a)));
                fired = true;
            } else if (an.op == Op::Sqrt) {
                r = mul(cst(0.5L), mk(Op::Ln, an.a)); fired = true;
            } else if (an.op == Op::Cbrt) {
                r = mul(cst(1.0L / 3.0L), mk(Op::Ln, an.a)); fired = true;
            }
        } else if (fn.op == Op::Exp) {
            if (t[a].op == Op::Ln) { r = t[a].a; fired = true; }
            else if ((t[a].op == Op::Add || t[a].op == Op::Sub) &&
                     hasExpLnAtom(a)) {
                r = expOf(a); fired = true;
            }
        } else if (fn.op == Op::Pow && constVal(a, c) && c > 0.0L &&
                   c != 1.0L && t[b].hasX) {
            r = expOf(mul(cst(logl(c)), b)); fired = true;
        } else if (fn.op == Op::Sqrt && t[a].op == Op::PowI &&
                   t[a].n == 2) {
            r = mk(Op::Abs, t[a].a); fired = true;
        } else if (fn.op == Op::Cbrt && t[a].op == Op::PowI &&
                   t[a].n == 3) {
            r = t[a].a; fired = true;
        } else if (fn.op == Op::PowI && fn.n == 2 &&
                   t[a].op == Op::Sqrt) {
            r = t[a].a; fired = true;
        } else if (fn.op == Op::PowI && fn.n == 3 &&
                   t[a].op == Op::Cbrt) {
            r = t[a].a; fired = true;
        } else if (fn.op == Op::Div &&
                   (t[b].op == Op::Add || t[b].op == Op::Sub)) {
            const Id p = t[b].a, q = t[b].b;
            auto eligible = [&](Id h) {
                TT ha, hb;
                return t[h].op == Op::Sqrt || !t[h].hasX ||
                       (affine(h, ha, hb) && ha != TT(0));
            };
            if ((t[p].op == Op::Sqrt || t[q].op == Op::Sqrt) &&
                eligible(p) && eligible(q)) {
                auto sq = [&](Id h) {
                    return t[h].op == Op::Sqrt ? t[h].a : ipw(h, 2);
                };
                const Id D = sub(sq(p), sq(q));
                long double dvv;
                if (!(constVal(D, dvv) && dvv == 0.0L)) {
                    const Id conj = t[b].op == Op::Add ? sub(p, q)
                                                       : add(p, q);
                    r = dv(mul(a, conj), D);
                    fired = true;
                }
            }
        }
        if (!fired) {
            switch (fn.op) {
                case Op::Add: r = add(a, b); break;
                case Op::Sub: r = sub(a, b); break;
                case Op::Mul: r = mul(a, b); break;
                case Op::Div: r = dv(a, b); break;
                case Op::Pow: r = mk(Op::Pow, a, b); break;
                case Op::PowI: r = ipw(a, fn.n); break;
                case Op::Var: r = f; break;
                default:
                    r = binary(fn.op) ? mk(fn.op, a, b) : mk(fn.op, a);
                    break;
            }
        }
        auto out = std::pair<Id, bool>{r, ch || fired};
        nmemo[f] = out;
        return out;
    };
    // Cancel identical numerator/denominator factors and collect
    // powers of X in a top-level product/quotient.
    auto mergeXPowers = [&](Id g) -> Id {
        std::vector<Id> num, den;
        std::function<void(Id, bool)> split = [&](Id f, bool inv) {
            const Node fn = t[f];
            if (fn.op == Op::Mul) { split(fn.a, inv); split(fn.b, inv); }
            else if (fn.op == Op::Div) {
                split(fn.a, inv); split(fn.b, !inv);
            } else (inv ? den : num).push_back(f);
        };
        split(g, false);
        if (num.size() + den.size() < 2) return g;
        long double coeff = 1.0L, xpow = 0.0L;
        std::vector<Id> rn, rd;
        auto classify = [&](Id f, long double s, std::vector<Id>& rest) {
            const Node fn = t[f];
            long double v;
            if (constVal(f, v)) {
                if (v == 0.0L) { coeff = 0.0L; return; }
                coeff *= s > 0 ? v : 1.0L / v;
            } else if (fn.op == Op::Var) xpow += s;
            else if (fn.op == Op::PowI && t[fn.a].op == Op::Var)
                xpow += s * fn.n;
            else if (fn.op == Op::Pow && t[fn.a].op == Op::Var &&
                     constVal(fn.b, v))
                xpow += s * v;
            else if (fn.op == Op::Sqrt && t[fn.a].op == Op::Var)
                xpow += s * 0.5L;
            else if (fn.op == Op::Cbrt && t[fn.a].op == Op::Var)
                xpow += s / 3.0L;
            else rest.push_back(f);
        };
        for (Id f : num) classify(f, 1.0L, rn);
        for (Id f : den) classify(f, -1.0L, rd);
        if (coeff == 0.0L || !std::isfinite(static_cast<double>(coeff)))
            return g;
        for (std::size_t j = 0; j < rn.size(); ++j) {
            auto it = std::find_if(rd.begin(), rd.end(), [&](Id h) {
                return sameTree(h, rn[j]);
            });
            if (it != rd.end()) {
                rd.erase(it);
                rn.erase(rn.begin() + static_cast<long>(j));
                --j;
            }
        }
        std::vector<Id> fac;
        if (coeff != 1.0L) fac.push_back(cst(coeff));
        if (xpow > 0.0L) {
            if (xpow == std::floor(xpow) && xpow <= 64.0L)
                fac.push_back(ipw(X, static_cast<int>(xpow)));
            else
                fac.push_back(mk(Op::Pow, X, cst(xpow)));
        } else if (xpow < 0.0L) {
            // Denominator spelling: sin(x)/x hits the Si rule,
            // sin(x)*x^-1 does not.
            if (xpow == std::floor(xpow) && xpow >= -64.0L)
                rd.push_back(ipw(X, static_cast<int>(-xpow)));
            else
                rd.push_back(mk(Op::Pow, X, cst(-xpow)));
        }
        for (Id f : rn) fac.push_back(f);
        Id r = fac.empty() ? cst(1.0L) : fac[0];
        for (std::size_t j = 1; j < fac.size(); ++j) r = mul(r, fac[j]);
        if (!rd.empty()) {
            Id dd = rd[0];
            for (std::size_t j = 1; j < rd.size(); ++j) dd = mul(dd, rd[j]);
            r = dv(r, dd);
        }
        return r;
    };
    // Respell every product/quotient in the tree through
    // mergeXPowers (expandPoly writes ln(x)*x^-1, whose piece no
    // rule closes; ln(x)/x closes).
    std::function<Id(Id)> respell = [&](Id g) -> Id {
        std::unordered_map<Id, Id> memo;
        std::function<Id(Id, int)> go = [&](Id f, int d) -> Id {
            if (d > 64 || !t[f].hasX) return f;
            if (auto it = memo.find(f); it != memo.end()) return it->second;
            const Node fn = t[f];
            Id r;
            if (binary(fn.op)) {
                const Id ra = go(fn.a, d + 1), rb = go(fn.b, d + 1);
                r = fn.op == Op::Add ? add(ra, rb)
                    : fn.op == Op::Sub ? sub(ra, rb)
                    : fn.op == Op::Mul ? mul(ra, rb)
                    : fn.op == Op::Div ? dv(ra, rb)
                                       : mk(fn.op, ra, rb);
            } else if (fn.op == Op::PowI) {
                r = ipw(go(fn.a, d + 1), fn.n);
            } else if (fn.op == Op::Var) {
                r = f;
            } else {
                r = mk(fn.op, go(fn.a, d + 1));
            }
            if (fn.op == Op::Mul || fn.op == Op::Div) r = mergeXPowers(r);
            memo[f] = r;
            return r;
        };
        return go(g, 0);
    };
    std::function<Id(Id)> tryForm = [&](Id g) -> Id {
        Id F = tryAntider(respell(g));
        if (F != NIL) return F;
        if (expandable(g)) {
            const Id e = expandPoly(g);
            if (!sameTree(e, g)) return tryAntider(respell(e));
        }
        return NIL;
    };
    // 1) normalisation in the original variable
    {
        auto [gn, changed] = norm(i, 0);
        if (changed) {
            if (Id F = tryForm(gn); F != NIL) return F;
        }
    }
    // 2) expansion as a polynomial in its atoms
    if (expandable(i)) {
        const Id e = expandPoly(i);
        if (!sameTree(e, i)) {
            if (Id F = tryAntider(respell(e)); F != NIL) return F;
            auto [en, ech] = norm(e, 0);
            if (ech) {
                if (Id F = tryForm(en); F != NIL) return F;
            }
        }
    }
    // 3) general substitutions u = g(x) from the integrand atoms
    struct Cand { int kind; TT a, b; long double cbase; int n; };
    // kind: 0 reciprocal 1/L, 1 exp c^L, 2 ln(L), 3 power L^n
    std::vector<Cand> cands;
    auto addCand = [&](Cand c) {
        for (const Cand& o : cands)
            if (o.kind == c.kind && o.a == c.a && o.b == c.b &&
                o.cbase == c.cbase && o.n == c.n)
                return;
        if (cands.size() < 8) cands.push_back(c);
    };
    const long double eul = expl(1.0L);
    for (Id f : nodes) {
        const Node fn = t[f];
        TT a, b;
        long double c;
        if (fn.op == Op::Div && !t[fn.a].hasX && affine(fn.b, a, b) &&
            a != TT(0))
            addCand({0, a, b, 0.0L, 0});
        else if (fn.op == Op::PowI && fn.n < 0 && affine(fn.a, a, b) &&
                 a != TT(0))
            addCand({0, a, b, 0.0L, 0});
        else if (fn.op == Op::Pow && affine(fn.a, a, b) && a != TT(0) &&
                 constVal(fn.b, c) && c < 0.0L)
            addCand({0, a, b, 0.0L, 0});
        else if (fn.op == Op::Exp && affine(fn.a, a, b) && a != TT(0))
            addCand({1, a, b, eul, 0});
        else if (fn.op == Op::Pow && constVal(fn.a, c) && c > 0.0L &&
                 c != 1.0L && affine(fn.b, a, b) && a != TT(0))
            addCand({1, a, b, c, 0});
        else if (fn.op == Op::Ln && affine(fn.a, a, b) && a != TT(0))
            addCand({2, a, b, 0.0L, 0});
        // L^n inside a transcendental: u = L^n
        Id inner = NIL;
        if (fn.op == Op::Sin || fn.op == Op::Cos || fn.op == Op::Tan ||
            fn.op == Op::Exp || fn.op == Op::Ln || fn.op == Op::Atan ||
            fn.op == Op::Sinh || fn.op == Op::Cosh || fn.op == Op::Tanh ||
            fn.op == Op::Asin || fn.op == Op::Acos)
            inner = fn.a;
        else if (fn.op == Op::Pow && constVal(fn.a, c) && c > 0.0L)
            inner = fn.b;
        if (inner != NIL && t[inner].op == Op::PowI && t[inner].n >= 2 &&
            t[inner].n <= 8 && affine(t[inner].a, a, b) && a != TT(0))
            addCand({3, a, b, 0.0L, t[inner].n});
    }
    std::stable_sort(cands.begin(), cands.end(),
                     [](const Cand& u, const Cand& v) {
                         return u.kind < v.kind;
                     });
    for (const Cand& cand : cands) {
        if (lateSubstAttempts >= 48) break;
        auto matchL = [&](Id f) -> bool {
            TT a, b;
            return affine(f, a, b) && a == cand.a && b == cand.b;
        };
        std::unordered_map<Id, Id> tmemo;
        std::function<Id(Id, int)> tr = [&](Id f, int d) -> Id {
            if (d > 64) return NIL;
            if (!t[f].hasX) return f;
            if (auto it = tmemo.find(f); it != tmemo.end())
                return it->second;
            const Node fn = t[f];
            Id r = NIL;
            long double c;
            // the candidate atom itself becomes u
            if (cand.kind == 0 && fn.op == Op::Div && !t[fn.a].hasX &&
                matchL(fn.b))
                r = mul(fn.a, X);
            else if (cand.kind == 0 && fn.op == Op::PowI && matchL(fn.a))
                r = ipw(X, -fn.n);
            else if (cand.kind == 0 && fn.op == Op::Pow && matchL(fn.a) &&
                     constVal(fn.b, c))
                r = mk(Op::Pow, X, cst(-c));
            else if (cand.kind == 1 && fn.op == Op::Exp && matchL(fn.a))
                r = cand.cbase == eul
                        ? X
                        : mk(Op::Pow, X, cst(1.0L / logl(cand.cbase)));
            else if (cand.kind == 1 && fn.op == Op::Pow &&
                     constVal(fn.a, c) && c > 0.0L && matchL(fn.b)) {
                const long double ratio = logl(c) / logl(cand.cbase);
                r = ratio == 1.0L ? X : mk(Op::Pow, X, cst(ratio));
            } else if (cand.kind == 2 && fn.op == Op::Ln && matchL(fn.a))
                r = X;
            else if (cand.kind == 3 && fn.op == Op::PowI &&
                     fn.n == cand.n && matchL(fn.a))
                r = X;
            if (r == NIL) {
                TT aa, bb;
                if (affine(f, aa, bb) && aa != TT(0)) {
                    // affine L' = aa*x+bb in terms of u, closed form
                    const long double sh =
                        static_cast<long double>(bb - aa * cand.b / cand.a);
                    if (cand.kind == 0)
                        r = add(mul(cst(static_cast<long double>(aa / cand.a)),
                                    dv(cst(1.0L), X)),
                                cst(sh));
                    else if (cand.kind == 1)
                        r = add(mul(cst(static_cast<long double>(aa / cand.a) /
                                        logl(cand.cbase)),
                                    mk(Op::Ln, X)),
                                cst(sh));
                    else if (cand.kind == 2)
                        r = add(mul(cst(static_cast<long double>(aa / cand.a)),
                                    mk(Op::Exp, X)),
                                cst(sh));
                    else {
                        const Id root = cand.n == 2 ? mk(Op::Sqrt, X)
                                        : cand.n == 3 ? mk(Op::Cbrt, X)
                                                      : mk(Op::Pow, X,
                                                           cst(1.0L / cand.n));
                        r = add(mul(cst(static_cast<long double>(aa / cand.a)),
                                    root),
                                cst(sh));
                    }
                } else if (binary(fn.op)) {
                    const Id ra = tr(fn.a, d + 1), rb = tr(fn.b, d + 1);
                    if (ra == NIL || rb == NIL) return NIL;
                    r = fn.op == Op::Add ? add(ra, rb)
                        : fn.op == Op::Sub ? sub(ra, rb)
                        : fn.op == Op::Mul ? mul(ra, rb)
                        : fn.op == Op::Div ? dv(ra, rb)
                                           : mk(fn.op, ra, rb);
                } else if (fn.op == Op::PowI) {
                    const Id ra = tr(fn.a, d + 1);
                    if (ra == NIL) return NIL;
                    r = ipw(ra, fn.n);
                } else {
                    const Id ra = tr(fn.a, d + 1);
                    if (ra == NIL) return NIL;
                    r = mk(fn.op, ra);
                }
            }
            tmemo[f] = r;
            return r;
        };
        const Id tf = tr(i, 0);
        if (tf == NIL) continue;
        Id dxf;
        if (cand.kind == 0)
            dxf = dv(cst(static_cast<long double>(TT(-1) / cand.a)),
                     ipw(X, 2));
        else if (cand.kind == 1)
            dxf = dv(cst(static_cast<long double>(TT(1) / cand.a) /
                         logl(cand.cbase)),
                     X);
        else if (cand.kind == 2)
            dxf = mul(cst(static_cast<long double>(TT(1) / cand.a)),
                      mk(Op::Exp, X));
        else
            dxf = mul(cst(static_cast<long double>(TT(1) / cand.a) /
                          cand.n),
                      mk(Op::Pow, X, cst(1.0L / cand.n - 1.0L)));
        Id g = mul(tf, dxf);
        g = norm(g, 0).first;
        {
            std::unordered_map<Id, Id> sm;
            g = simplifyTree(g, sm);
        }
        g = respell(g);
        if (cand.kind == 3 && cand.n % 2 == 0) {
            // even n: no fractional power of u may remain (sign)
            const bool frac = scanAny(g, [&](Id h) {
                const Node hn = t[h];
                long double v;
                if ((hn.op == Op::Sqrt || hn.op == Op::Cbrt) &&
                    t[hn.a].op == Op::Var)
                    return true;
                return hn.op == Op::Pow && t[hn.a].op == Op::Var &&
                       constVal(hn.b, v) && v != std::floor(v);
            });
            if (frac) continue;
        }
        const Id F = tryForm(g);
        if (F == NIL) continue;
        const Id Lnode = linNodeT<TT>(cand.a, cand.b);
        Id uExpr;
        if (cand.kind == 0) uExpr = dv(cst(1.0L), Lnode);
        else if (cand.kind == 1)
            uExpr = cand.cbase == eul ? mk(Op::Exp, Lnode)
                                      : mk(Op::Pow, cst(cand.cbase), Lnode);
        else if (cand.kind == 2) uExpr = mk(Op::Ln, Lnode);
        else uExpr = ipw(Lnode, cand.n);
        std::unordered_map<Id, Id> smemo;
        const Id back = substX(F, uExpr, smemo);
        if (back != NIL) return back;
    }
    return NIL;
}

// Composition of the special-function nodes (round 535, cheap step
// of the 12 independent suites, block 2: Ei/Si/Ci/erfi/dilog in
// composition).  Dispatch is LATE: antider() calls this only after
// antiderImpl, fracPowSubstAntiderT and lateSubstAntiderT returned
// NIL, so no existing lean form is shadowed (grade-A guard); the
// substitutions of rounds 533/534 also feed it (1/(1+e^sqrt(x))
// becomes 2u/(1+e^u), sqrt(x)*e^(x^(1/3)) becomes 6u^8*e^(u^2),
// 1/(x*ln(x))^2 becomes e^-u/u^2, ln(x)/(ln(x)+1)^2 becomes
// u*e^u/(u+1)^2).  Families, all with a sampled derivative gate
// against the original integrand before accepting:
//   * (alpha*x+beta)/(1+s*e^(a*x+b)), s = +-1: dilog form
//     alpha*(x^2/2 - x*ln(1+s*e^L)/a - Li2(-s*e^L)/a^2) plus the
//     constant-numerator piece from the existing dispatch;
//   * c*x^n*e^(a*x^2+b), n <= 12: two-step reduction down to
//     e^(a*x^2+b) (erf/erfi node) or e^(a*x^2+b)/(2a);
//   * sin/cos(a*x+b)/(x-r)^n, n <= 6, and sin^2/cos^2(a*x+b)/x:
//     parts reduction down to Si/Ci of a*(x-r) (phase split
//     sin(a*t+phi) = cos(phi) sin(a*t) + sin(phi) cos(a*t));
//   * P(x)*e^(a*x+b)*ln(c*x+d): parts with V = e^(a*x+b)*Q(x),
//     Q' + a*Q = P solved coefficientwise; the remainder
//     c*e^(a*x+b)*Q(x)/(c*x+d) is exp-times-rational (below);
//   * e^(a*x+b)*R(x) and plain R(x), R rational with denominator
//     degree 1..8: partial fractions over the real linear factors
//     (factorPolyT, multiplicities included) plus, for plain R,
//     irreducible quadratic factors (basis 1/Q^j, x/Q^j); each
//     piece e^L/(x-r)^k resp. basis/Q^j is closed by the existing
//     dispatch (Ei node resp. rational rule) and summed.  This
//     also closes high-multiplicity rationals the rational rule
//     refuses (1/((x+1)(x+2)^2(x+3)^3)).
// Domain/branch: every formula is a derivative identity wherever
// the integrand is defined (ln of the dilog denominator is the
// plain ln, defined exactly where 1+s*e^L > 0; for s = -1 the
// integrand itself is the same expression, and Li2(e^L) for
// e^L > 1 follows the kernel branch, checked by the gate on both
// sides of the pole).  Refuses: parameters, free y/z/u, trivial
// one-piece decompositions (recursion guard), exp times an
// irreducible quadratic denominator (would need complex Ei).
template <typename TT> inline Id Engine::specialComposeAntiderT(Id i, int depth) {
    if (depth > 36 || hasParam(i) || hasFreeYZ(i)) return NIL;
    // Flatten into coeff * prod atom^pw.
    struct Fac { Id node; int pw; };
    std::vector<Fac> facs;
    long double coeff = 1.0L;
    std::function<bool(Id, int, int)> collect = [&](Id f, int pw, int d) -> bool {
        if (d > 64 || pw == 0) return pw == 0;
        const Node fn = t[f];
        if (fn.op == Op::Neg) {
            if (pw % 2 != 0) coeff = -coeff;
            return collect(fn.a, pw, d + 1);
        }
        if (fn.op == Op::Mul)
            return collect(fn.a, pw, d + 1) && collect(fn.b, pw, d + 1);
        if (fn.op == Op::Div)
            return collect(fn.a, pw, d + 1) && collect(fn.b, -pw, d + 1);
        if (fn.op == Op::PowI) {
            const Op bo = t[fn.a].op;
            if (bo == Op::Mul || bo == Op::Div || bo == Op::Neg ||
                bo == Op::PowI)
                return collect(fn.a, pw * fn.n, d + 1);
            return collect(fn.a, pw * fn.n, d + 1) && fn.n != 0;
        }
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v))) return false;
            coeff *= powl(v, static_cast<long double>(pw));
            return std::isfinite(static_cast<double>(coeff));
        }
        if (pw < -8 || pw > 8) return false;
        facs.push_back({f, pw});
        return facs.size() <= 12;
    };
    if (!collect(i, 1, 0) || coeff == 0.0L ||
        std::fabs(coeff) > 1.0e6L)
        return NIL;
    auto constVal = [&](Id f, long double& v) -> bool {
        if (t[f].hasX || t[f].hasY) return false;
        v = evalAtL(f, 0.37L);
        return std::isfinite(static_cast<double>(v));
    };
    // Classify atoms.
    bool hasExp = false, hasExpQuad = false, hasLn = false,
         hasTrig = false, hasDilogDen = false;
    TT expA(0), expB(0), quadA(0), quadB(0), lnA(0), lnB(0),
       trigA(0), trigB(0), dilA(0), dilB(0);
    long double dilS = 1.0L;
    Op trigOp = Op::Sin;
    int trigPw = 0;
    Id lnArg = NIL;
    std::vector<Fac> rest;
    for (const Fac& fc : facs) {
        const Node fn = t[fc.node];
        TT a, b;
        long double c;
        // exp(affine) / c^(affine), pw = +-1
        Id expArg = NIL;
        long double expScale = 1.0L;
        if (fn.op == Op::Exp) expArg = fn.a;
        else if (fn.op == Op::Pow && constVal(fn.a, c) && c > 0.0L &&
                 c != 1.0L) {
            expArg = fn.b;
            expScale = logl(c);
        }
        if (expArg != NIL) {
            if (linT<TT>(expArg, a, b)) {
                const long double s = expScale * fc.pw;
                expA += static_cast<TT>(s) * a;
                expB += static_cast<TT>(s) * b;
                hasExp = true;
                continue;
            }
            std::vector<TT> pc;
            if (fc.pw == 1 && !hasExpQuad && polyCoefT<TT>(expArg, pc) &&
                pc.size() == 3 && pc[1] == TT(0) && pc[2] != TT(0)) {
                quadA = pc[2];
                quadB = pc[0];
                hasExpQuad = true;
                continue;
            }
            return NIL;
        }
        if (fn.op == Op::Ln && fc.pw == 1 && !hasLn &&
            linT<TT>(fn.a, a, b) && a != TT(0)) {
            hasLn = true;
            lnA = a; lnB = b; lnArg = fn.a;
            continue;
        }
        if ((fn.op == Op::Sin || fn.op == Op::Cos) &&
            (fc.pw == 1 || fc.pw == 2) && !hasTrig &&
            linT<TT>(fn.a, a, b) && a != TT(0)) {
            hasTrig = true;
            trigOp = fn.op; trigPw = fc.pw; trigA = a; trigB = b;
            continue;
        }
        if ((fn.op == Op::Add || fn.op == Op::Sub) && fc.pw == -1 &&
            !hasDilogDen) {
            // 1 + s*e^(a*x+b)  (either order / spelling)
            auto termExp = [&](Id g, long double& s, TT& aa, TT& bb) -> bool {
                long double k = 1.0L;
                Id h = g;
                if (t[h].op == Op::Neg) { k = -1.0L; h = t[h].a; }
                if (t[h].op == Op::Mul) {
                    long double m;
                    if (constVal(t[h].a, m)) { k *= m; h = t[h].b; }
                    else if (constVal(t[h].b, m)) { k *= m; h = t[h].a; }
                }
                Id arg = NIL;
                long double sc = 1.0L;
                long double cc;
                if (t[h].op == Op::Exp) arg = t[h].a;
                else if (t[h].op == Op::Pow && constVal(t[h].a, cc) &&
                         cc > 0.0L && cc != 1.0L) {
                    arg = t[h].b;
                    sc = logl(cc);
                }
                if (arg == NIL || !linT<TT>(arg, aa, bb)) return false;
                aa = static_cast<TT>(sc) * aa;
                bb = static_cast<TT>(sc) * bb;
                s = k;
                return aa != TT(0);
            };
            const Id p = fn.a, q = fn.b;
            const long double qSign = fn.op == Op::Add ? 1.0L : -1.0L;
            long double s1, s2, v;
            TT a1, b1, a2, b2;
            bool ok = false;
            if (constVal(p, v) && v == 1.0L &&
                termExp(q, s2, a2, b2) &&
                (qSign * s2 == 1.0L || qSign * s2 == -1.0L)) {
                dilS = qSign * s2; dilA = a2; dilB = b2; ok = true;
            } else if (constVal(q, v) && qSign * v == 1.0L &&
                       termExp(p, s1, a1, b1) &&
                       (s1 == 1.0L || s1 == -1.0L)) {
                dilS = s1; dilA = a1; dilB = b1; ok = true;
            }
            if (ok) { hasDilogDen = true; continue; }
        }
        rest.push_back(fc);
    }
    Id restNode = cst(1.0L);
    for (const Fac& fc : rest)
        restNode = mul(restNode, ipw(fc.node, fc.pw));
    auto finish = [&](Id F) -> Id {
        if (F == NIL) return NIL;
        if (coeff != 1.0L) F = mul(cst(coeff), F);
        // Sampled derivative gate against the original integrand.
        const Id dF = diff(F);
        int good = 0;
        for (long double x : {0.37L, 1.13L, 2.71L, -0.63L, -1.87L, 3.41L}) {
            const long double fv = evalAtL(i, x);
            if (!std::isfinite(static_cast<double>(fv))) continue;
            const long double dvv = evalAtL(dF, x);
            if (!std::isfinite(static_cast<double>(dvv))) return NIL;
            if (fabsl(fv - dvv) > 1.0e-8L * std::max(1.0L, fabsl(fv)))
                return NIL;
            ++good;
        }
        return good >= 2 ? F : NIL;
    };
    const Id expNode = hasExp
        ? mk(Op::Exp, linNodeT<TT>(expA, expB)) : cst(1.0L);
    // (alpha*x+beta)/(1+s*e^L): dilog form.
    if (hasDilogDen && !hasExp && !hasExpQuad && !hasLn && !hasTrig) {
        TT alpha, beta;
        if (!linT<TT>(restNode, alpha, beta)) return NIL;
        const Id Lnode = linNodeT<TT>(dilA, dilB);
        const Id eL = mk(Op::Exp, Lnode);
        const Id den = add(cst(1.0L), mul(cst(dilS), eL));
        Id F = cst(0.0L);
        if (alpha != TT(0)) {
            Id g = sub(mul(cst(0.5L), ipw(X, 2)),
                       dv(mul(X, mk(Op::Ln, den)),
                          cst(static_cast<long double>(dilA))));
            g = sub(g, dv(mk(Op::Dilog, ng(mul(cst(dilS), eL))),
                          cst(static_cast<long double>(dilA * dilA))));
            F = add(F, mul(cst(static_cast<long double>(alpha)), g));
        }
        if (beta != TT(0)) {
            const Id piece = antider(dv(cst(1.0L), den), depth + 1);
            if (piece == NIL) return NIL;
            F = add(F, mul(cst(static_cast<long double>(beta)), piece));
        }
        return finish(F);
    }
    if (hasDilogDen) return NIL;
    // c*x^n*e^(a*x^2+b): two-step reduction.
    if (hasExpQuad && !hasExp && !hasLn && !hasTrig) {
        std::vector<TT> pc;
        if (!polyCoefT<TT>(restNode, pc) || pc.empty() || pc.size() > 13)
            return NIL;
        int n = -1;
        for (std::size_t k = 0; k < pc.size(); ++k)
            if (pc[k] != TT(0)) {
                if (n >= 0) return NIL;
                n = static_cast<int>(k);
            }
        if (n < 0) return NIL;
        const Id eQ = mk(Op::Exp, add(mul(cst(static_cast<long double>(quadA)),
                                          ipw(X, 2)),
                                      cst(static_cast<long double>(quadB))));
        std::function<Id(int)> build = [&](int m) -> Id {
            if (m == 0) return antider(eQ, depth + 1);
            if (m == 1)
                return dv(eQ, cst(static_cast<long double>(2 * quadA)));
            const Id sub2 = build(m - 2);
            if (sub2 == NIL) return NIL;
            return sub(dv(mul(ipw(X, m - 1), eQ),
                          cst(static_cast<long double>(2 * quadA))),
                       mul(cst(static_cast<long double>(
                               TT(m - 1) / (2 * quadA))),
                           sub2));
        };
        const Id F = build(n);
        if (F == NIL) return NIL;
        return finish(mul(cst(static_cast<long double>(pc[n])), F));
    }
    if (hasExpQuad) return NIL;
    // Trig over (x-r)^n, and trig^2/x.
    if (hasTrig && !hasExp && !hasLn) {
        std::vector<TT> N, D;
        if (!ratCoefT<TT>(restNode, N, D)) return NIL;
        ptrim(N); ptrim(D);
        if (N.size() != 1 || D.empty()) return NIL;
        const long double cN = static_cast<long double>(N[0]);
        if (trigPw == 2) {
            // rest = c/x exactly
            if (D.size() != 2 || D[0] != TT(0)) return NIL;
            const long double c = cN / static_cast<long double>(D[1]);
            const Id aX = mul(cst(static_cast<long double>(2 * trigA)), X);
            const long double ph = static_cast<long double>(2 * trigB);
            Id ciSi = sub(mul(cst(cosl(ph)), mk(Op::Ci, aX)),
                          mul(cst(sinl(ph)), mk(Op::Si, aX)));
            Id g = trigOp == Op::Sin ? sub(lnAbs(X), ciSi)
                                     : add(lnAbs(X), ciSi);
            return finish(mul(cst(0.5L * c), g));
        }
        // D = lc*(x-r)^n, n = 1..6
        const int n = static_cast<int>(D.size()) - 1;
        if (n < 1 || n > 6 || D.back() == TT(0)) return NIL;
        const TT r = -D[n - 1] / (TT(n) * D.back());
        {
            std::vector<TT> pw{TT(1)};
            const std::vector<TT> lin{-r, TT(1)};
            for (int k = 0; k < n; ++k) pw = pmul<TT>(pw, lin);
            for (int k = 0; k <= n; ++k)
                if (fabsl(static_cast<long double>(pw[k] * D.back() - D[k])) >
                    1.0e-9L * std::max(1.0L, fabsl(static_cast<long double>(D[k]))))
                    return NIL;
        }
        const long double c = cN / static_cast<long double>(D.back());
        const Id Tnode = r == TT(0) ? X
                                    : sub(X, cst(static_cast<long double>(r)));
        const long double phi =
            static_cast<long double>(trigA * r + trigB);
        const long double av = static_cast<long double>(trigA);
        std::function<Id(Op, long double, int)> build =
            [&](Op op, long double sgn, int m) -> Id {
            if (m == 1) {
                const Id aT = mul(cst(av), Tnode);
                Id g = op == Op::Sin
                    ? add(mul(cst(cosl(phi)), mk(Op::Si, aT)),
                          mul(cst(sinl(phi)), mk(Op::Ci, aT)))
                    : sub(mul(cst(cosl(phi)), mk(Op::Ci, aT)),
                          mul(cst(sinl(phi)), mk(Op::Si, aT)));
                return mul(cst(sgn), g);
            }
            const Id Lnode = linNodeT<TT>(trigA, trigB);
            const Id tNode = mk(op, Lnode);
            const Op dop = op == Op::Sin ? Op::Cos : Op::Sin;
            const long double dsgn = op == Op::Sin ? sgn : -sgn;
            return add(mul(cst(-sgn / (m - 1)),
                           dv(tNode, ipw(Tnode, m - 1))),
                       mul(cst(av / (m - 1)), build(dop, dsgn, m - 1)));
        };
        return finish(mul(cst(c), build(trigOp, 1.0L, n)));
    }
    if (hasTrig) return NIL;
    // P(x)*e^(a*x+b)*ln(c*x+d): parts, remainder exp-times-rational.
    if (hasLn) {
        if (!hasExp || expA == TT(0)) return NIL;
        std::vector<TT> P;
        if (!polyCoefT<TT>(restNode, P) || P.empty() || P.size() > 7)
            return NIL;
        ptrim(P);
        const int deg = static_cast<int>(P.size()) - 1;
        std::vector<TT> Q(P.size(), TT(0));
        for (int k = deg; k >= 0; --k) {
            TT v = P[k];
            if (k + 1 <= deg) v -= TT(k + 1) * Q[k + 1];
            Q[k] = v / expA;
        }
        const Id V = mul(expNode, fromCoefT<TT>(Q, 0));
        const Id rem = dv(mul(mul(cst(static_cast<long double>(lnA)), expNode),
                              fromCoefT<TT>(Q, 0)),
                          lnArg);
        const Id R = antider(rem, depth + 1);
        if (R == NIL) return NIL;
        return finish(sub(mul(V, mk(Op::Ln, lnArg)), R));
    }
    // e^(a*x+b)*R(x) / plain R(x): partial fractions.
    {
        std::vector<TT> N, D;
        if (!ratCoefT<TT>(restNode, N, D)) return NIL;
        ptrim(N); ptrim(D);
        const int degD = static_cast<int>(D.size()) - 1;
        if (degD < 1 || degD > 8 ||
            static_cast<int>(N.size()) - 1 > 12)
            return NIL;
        struct Group { std::vector<TT> f; int mult; };
        std::vector<Group> groups;
        // Exact rational-root extraction first when D has (near-)
        // integer coefficients: factorPolyT's Durand-Kerner fails
        // validation on some degree-6 multiple-root denominators
        // ((x+1)(x+2)^2(x+3)^3), and exact roots keep the Ei/rational
        // pieces accurate.  Remainder degree <= 2 becomes one
        // linear/quadratic group; anything else falls back.
        bool exactDone = false;
        {
            std::vector<long long> Di;
            bool intCoef = true;
            for (TT v : D) {
                const long double w = static_cast<long double>(v);
                if (fabsl(w - roundl(w)) > 1.0e-9L * std::max(1.0L, fabsl(w)) ||
                    fabsl(w) > 1.0e6L)
                    intCoef = false;
                Di.push_back(static_cast<long long>(roundl(w)));
            }
            if (intCoef) {
                std::vector<TT> remD = D;
                auto divisors = [](long long v) {
                    std::vector<long long> ds;
                    if (v == 0) return ds;
                    v = v < 0 ? -v : v;
                    for (long long d = 1; d * d <= v; ++d)
                        if (v % d == 0) {
                            ds.push_back(d);
                            if (d * d != v) ds.push_back(v / d);
                        }
                    return ds;
                };
                std::vector<TT> cands;
                if (Di[0] == 0) cands.push_back(TT(0));
                for (long long pp : divisors(Di[0]))
                    for (long long qq : divisors(Di.back())) {
                        cands.push_back(static_cast<TT>(
                            static_cast<long double>(pp) / qq));
                        cands.push_back(static_cast<TT>(
                            -static_cast<long double>(pp) / qq));
                    }
                for (TT r : cands) {
                    int mult = 0;
                    while (remD.size() > 1) {
                        auto div = polyDivModT<TT>(remD, {-r, TT(1)});
                        std::vector<TT> rr = div.second;
                        ptrim(rr);
                        const long double sc = std::max(
                            1.0L, fabsl(static_cast<long double>(
                                      polyNormT<TT>(remD))));
                        if (rr.size() != 1 ||
                            fabsl(static_cast<long double>(rr[0])) >
                                1.0e-9L * sc)
                            break;
                        remD = div.first;
                        ptrim(remD);
                        ++mult;
                    }
                    if (mult > 0) {
                        bool merged = false;
                        for (auto& g : groups)
                            if (g.f.size() == 2 && g.f[0] == -r) {
                                g.mult += mult;
                                merged = true;
                            }
                        if (!merged) groups.push_back({{-r, TT(1)}, mult});
                    }
                }
                const int rd = static_cast<int>(remD.size()) - 1;
                if (rd == 0) exactDone = true;
                else if (rd == 1) {
                    const TT r = -remD[0] / remD[1];
                    groups.push_back({{-r, TT(1)}, 1});
                    exactDone = true;
                } else if (rd == 2) {
                    std::vector<TT> q = remD;
                    for (TT& v : q) v /= remD[2];
                    groups.push_back({q, 1});
                    exactDone = true;
                } else groups.clear();
            }
        }
        std::vector<std::vector<TT>> fac;
        if (!exactDone) {
            TT lc;
            if (!factorPolyT<TT>(D, lc, fac)) return NIL;
        }
        for (const auto& f : fac) {
            bool found = false;
            for (auto& g : groups) {
                if (g.f.size() != f.size()) continue;
                bool same = true;
                for (std::size_t k = 0; k < f.size(); ++k)
                    if (fabsl(static_cast<long double>(g.f[k] - f[k])) >
                        1.0e-9L)
                        same = false;
                if (same) { ++g.mult; found = true; break; }
            }
            if (!found) groups.push_back({f, 1});
        }
        struct Basis {
            std::vector<TT> num;   // 1 or x
            std::vector<TT> den;   // factor^j
            Id denNode;            // factored spelling (x-r)^j / Q^j
        };
        std::vector<Basis> basis;
        for (const Group& g : groups) {
            if (g.f.size() == 2) {
                // Snap the root to a simple rational when close
                // (multiple roots from Durand-Kerner carry ~1e-8
                // error; -1/3 must be exact for the Ei pieces).
                TT r = -g.f[0];
                for (int q = 1; q <= 20; ++q) {
                    const long double cand =
                        roundl(static_cast<long double>(r) * q) / q;
                    if (fabsl(cand - static_cast<long double>(r)) < 1.0e-11L) {
                        r = static_cast<TT>(cand);
                        break;
                    }
                }
                const std::vector<TT> lin{-r, TT(1)};
                const Id linNode = r == TT(0)
                    ? X : sub(X, cst(static_cast<long double>(r)));
                std::vector<TT> den{TT(1)};
                for (int k = 1; k <= g.mult; ++k) {
                    den = pmul<TT>(den, lin);
                    basis.push_back({{TT(1)}, den, ipw(linNode, k)});
                }
            } else if (g.f.size() == 3) {
                if (hasExp) return NIL;  // complex Ei territory
                std::vector<TT> den{TT(1)};
                for (int k = 1; k <= g.mult; ++k) {
                    den = pmul<TT>(den, g.f);
                    const Id dn = ipw(fromCoefT<TT>(g.f, 0), k);
                    basis.push_back({{TT(1)}, den, dn});
                    basis.push_back({{TT(0), TT(1)}, den, dn});
                }
            } else return NIL;
        }
        if (static_cast<int>(basis.size()) != degD) return NIL;
        auto qr = polyDivModT<TT>(N, D);
        std::vector<TT> quot = qr.first, rem = qr.second;
        ptrim(quot); ptrim(rem);
        const bool remZero = rem.size() == 1 && rem[0] == TT(0);
        if (basis.size() == 1 && (quot.size() == 1 && quot[0] == TT(0)))
            return NIL;  // trivial decomposition: recursion guard
        std::vector<TT> coef(basis.size(), TT(0));
        if (!remZero) {
            // rem = sum coef_j * num_j * (D / den_j); solve degD x degD.
            const int m = degD;
            std::vector<std::vector<TT>> A(m, std::vector<TT>(m, TT(0)));
            std::vector<TT> rhs(m, TT(0));
            for (int k = 0; k < m && k < static_cast<int>(rem.size()); ++k)
                rhs[k] = rem[k];
            for (int j = 0; j < m; ++j) {
                auto div = polyDivModT<TT>(D, basis[j].den);
                std::vector<TT> col = pmul<TT>(basis[j].num, div.first);
                for (int k = 0; k < m && k < static_cast<int>(col.size()); ++k)
                    A[k][j] = col[k];
            }
            for (int colI = 0; colI < m; ++colI) {
                int piv = colI;
                for (int rr = colI + 1; rr < m; ++rr)
                    if (fabsl(static_cast<long double>(A[rr][colI])) >
                        fabsl(static_cast<long double>(A[piv][colI])))
                        piv = rr;
                if (fabsl(static_cast<long double>(A[piv][colI])) < 1.0e-14L)
                    return NIL;
                std::swap(A[piv], A[colI]);
                std::swap(rhs[piv], rhs[colI]);
                for (int rr = colI + 1; rr < m; ++rr) {
                    const TT f = A[rr][colI] / A[colI][colI];
                    if (f == TT(0)) continue;
                    for (int cc = colI; cc < m; ++cc) A[rr][cc] -= f * A[colI][cc];
                    rhs[rr] -= f * rhs[colI];
                }
            }
            for (int rr = m - 1; rr >= 0; --rr) {
                TT v = rhs[rr];
                for (int cc = rr + 1; cc < m; ++cc) v -= A[rr][cc] * coef[cc];
                coef[rr] = v / A[rr][rr];
            }
        }
        Id F = cst(0.0L);
        bool any = false;
        for (std::size_t k = 0; k < quot.size(); ++k) {
            if (quot[k] == TT(0)) continue;
            Id piece = mul(cst(static_cast<long double>(quot[k])),
                           mul(expNode, ipw(X, static_cast<int>(k))));
            const Id Fp = antider(piece, depth + 1);
            if (Fp == NIL) return NIL;
            F = add(F, Fp);
            any = true;
        }
        for (std::size_t j = 0; j < basis.size(); ++j) {
            if (fabsl(static_cast<long double>(coef[j])) < 1.0e-15L)
                continue;
            Id piece = dv(mul(cst(static_cast<long double>(coef[j])),
                              mul(expNode, fromCoefT<TT>(basis[j].num, 0))),
                          basis[j].denNode);
            const Id Fp = antider(piece, depth + 1);
            if (Fp == NIL) return NIL;
            F = add(F, Fp);
            any = true;
        }
        if (!any) return NIL;
        return finish(F);
    }
}

// Risch exponential exact-derivative step (round 536, cheap step of
// the 12 independent suites, block 3: Hebisch + Bronstein).  Late
// dispatch: antider() calls this only after antiderImpl,
// fracPowSubstAntiderT and specialComposeAntiderT returned NIL, so
// no existing lean form is shadowed (grade-A guard); the general
// substitution of round 534 still runs after it and its transforms
// reach this rule recursively.
//
// Family: f = R(x) * exp(G(x)) with R, G arbitrary x-expressions
// (R may itself contain ln/exp/sqrt atoms, e.g. (e^x+1)/(e^x+x)).
// The Risch equation for the exponential extension is
//     h' + h*G' + c*G'/G = R,
// whose solution gives F = h*exp(G) + c*Ei(G) (the c term is the
// Ei reduction: d/dx Ei(G) = exp(G)*G'/G).  h is sought in a
// finite basis -- tier 1: polynomials of degree <= 4; tier 2 adds
// degree 5-6, 1/x, 1/x^2, ln x, (ln x)^2, x*ln x, sqrt(x),
// 1/sqrt(x), G, 1/G and x^k/D (k = 0,1) for each denominator
// factor D of R -- by solving the linear system obtained by
// sampling the equation at 28 points.  Coefficients are snapped
// to rationals with denominator <= 12 when within 1e-9, and the
// candidate is accepted only if the sampled equation residual is
// ~0 at every usable point AND the derivative of the assembled F
// matches the original integrand at a fresh set of points
// (relative 1e-9).  This closes the Hebisch family
// (2-x^2)*exp(x/(x^2+2))/(x^3+2*x) = d/dx Ei(x/(x^2+2)) (c = 1,
// h = 0), its polynomial-h sibling (h = x^2+2, c = 1),
// (e^x+1)*exp(e^x+x)/(e^x+x) = d/dx Ei(e^x+x), the
// exp(1/(x^2-1)) case (h = x+1) and the exp(a + 1/ln x) cases
// (h = x).  Domain/branch: derivative identity wherever the
// integrand and Ei(G) are defined; Ei follows the kernel branch
// (checked by the gate on both sides where samples land).
// Refuses: parameters, free y/z/u, no top-level exp factor,
// constant G, Int/Pw/Floor nodes, oversized trees, and any
// candidate failing the residual or derivative gates.
template <typename TT> inline Id Engine::rischExpAntiderT(Id i, int depth) {
    (void)sizeof(TT);
    if (depth > 36 || hasParam(i) || hasFreeYZ(i)) return NIL;
    // Tree scan: size cap + refuse Int/Pw/Floor.  Children of
    // leaves default to 0, so walk by op arity with a seen set.
    {
        std::unordered_map<Id, char> seen;
        std::vector<Id> stack{i};
        std::size_t cnt = 0;
        bool bad = false;
        while (!stack.empty() && !bad) {
            const Id g = stack.back();
            stack.pop_back();
            if (!seen.emplace(g, 1).second) continue;
            if (++cnt > 600) { bad = true; break; }
            const Node gn = t[g];
            if (gn.op == Op::Int || gn.op == Op::Pw ||
                gn.op == Op::Floor) { bad = true; break; }
            if (gn.op == Op::Const || gn.op == Op::Var ||
                gn.op == Op::Param)
                continue;
            stack.push_back(gn.a);
            switch (gn.op) {
                case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                case Op::Pow: case Op::Hypot: case Op::Atan2:
                case Op::Max: case Op::Min: case Op::Hyp2F1:
                case Op::CDilog: case Op::AppellF1: case Op::CGammaInc:
                case Op::SCHyp2F1:
                    stack.push_back(gn.b);
                    break;
                default: break;
            }
        }
        if (bad) return NIL;
    }
    // Flatten into coeff * prod atom^pw; collect exp factors into G.
    struct Fac { Id node; int pw; };
    std::vector<Fac> facs;
    long double coeff = 1.0L;
    std::function<bool(Id, int, int)> collect = [&](Id f, int pw, int d) -> bool {
        if (d > 64 || pw == 0) return pw == 0;
        const Node fn = t[f];
        if (fn.op == Op::Neg) {
            if (pw % 2 != 0) coeff = -coeff;
            return collect(fn.a, pw, d + 1);
        }
        if (fn.op == Op::Mul)
            return collect(fn.a, pw, d + 1) && collect(fn.b, pw, d + 1);
        if (fn.op == Op::Div)
            return collect(fn.a, pw, d + 1) && collect(fn.b, -pw, d + 1);
        if (fn.op == Op::PowI)
            return fn.n != 0 && collect(fn.a, pw * fn.n, d + 1);
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v)) || v == 0.0L)
                return false;
            coeff *= powl(v, static_cast<long double>(pw));
            return std::isfinite(static_cast<double>(coeff));
        }
        if (pw < -8 || pw > 8) return false;
        facs.push_back({f, pw});
        return facs.size() <= 16;
    };
    if (!collect(i, 1, 0) || coeff == 0.0L ||
        std::fabs(coeff) > 1.0e6L)
        return NIL;
    Id G = NIL;
    std::vector<Fac> rest;
    for (const Fac& fc : facs) {
        const Node fn = t[fc.node];
        Id arg = NIL;
        long double scale = 1.0L;
        if (fn.op == Op::Exp) arg = fn.a;
        else if (fn.op == Op::Pow && !t[fn.a].hasX) {
            const long double c = evalAtL(fn.a, 0.37L);
            if (c > 0.0L && c != 1.0L) {
                arg = fn.b;
                scale = logl(c);
            }
        }
        if (arg != NIL) {
            const long double s = scale * fc.pw;
            const Id term = (s == 1.0L) ? arg : mul(cst(s), arg);
            G = (G == NIL) ? term : add(G, term);
            continue;
        }
        rest.push_back(fc);
    }
    if (G == NIL || !t[G].hasX) return NIL;
    Id R = cst(coeff);
    for (const Fac& fc : rest) R = mul(R, ipw(fc.node, fc.pw));
    const Id Gp = diff(G);
    const Id expG = mk(Op::Exp, G);
    // Basis tiers for h; last unknown is always the Ei coefficient.
    const Id lnX = mk(Op::Ln, X);
    std::vector<Id> tier1, tier2rat, tier2;
    for (int k = 0; k <= 4; ++k) tier1.push_back(ipw(X, k));
    // Rational tier (round 543): tier2 without the ln/sqrt terms.
    // Those terms are non-finite at every negative sample point,
    // which used to poison 10 of the 28 rows and starve the
    // system (rows < unknowns + 6) exactly for rational h with a
    // denominator factor, e.g. the Moses case
    // ((2x^6+5x^4+x^3+4x^2+1)/(x^2+1)^2)*e^(x^2), h = x +
    // 1/(2(x^2+1)).  Denominator terms go to x^2/D so h with a
    // cubic-or-higher denominator factor is spanned too.
    tier2rat = tier1;
    tier2rat.push_back(ipw(X, 5));
    tier2rat.push_back(ipw(X, 6));
    tier2rat.push_back(dv(cst(1.0L), X));
    tier2rat.push_back(dv(cst(1.0L), ipw(X, 2)));
    tier2rat.push_back(G);
    tier2rat.push_back(dv(cst(1.0L), G));
    for (const Fac& fc : rest) {
        if (fc.pw >= 0) continue;
        tier2rat.push_back(dv(cst(1.0L), fc.node));
        tier2rat.push_back(dv(X, fc.node));
        tier2rat.push_back(dv(ipw(X, 2), fc.node));
        if (tier2rat.size() > 26) break;
    }
    tier2 = tier2rat;
    tier2.push_back(lnX);
    tier2.push_back(ipw(lnX, 2));
    tier2.push_back(mul(X, lnX));
    tier2.push_back(mk(Op::Sqrt, X));
    tier2.push_back(dv(cst(1.0L), mk(Op::Sqrt, X)));
    static const long double kPts[] = {
        0.31L, 0.73L, 1.19L, 1.71L, 2.33L, 3.07L, 4.13L, -0.43L,
        -0.91L, -1.57L, -2.29L, -3.71L, 0.53L, 1.37L, 2.71L, -1.13L,
        5.03L, -4.37L, 0.97L, 1.93L, 2.83L, -2.71L, 0.41L, 1.61L,
        3.71L, -0.67L, -1.93L, 4.61L};
    auto tryBasis = [&](const std::vector<Id>& basis) -> Id {
        const int nH = static_cast<int>(basis.size());
        const int nU = nH + 1;  // + Ei coefficient c
        std::vector<Id> phi;
        for (Id h : basis) phi.push_back(add(diff(h), mul(h, Gp)));
        phi.push_back(dv(Gp, G));
        // Sampled rows, each normalised by its largest entry.
        std::vector<std::vector<long double>> rows;
        std::vector<std::vector<long double>> raw;
        for (long double x : kPts) {
            const long double rv = evalAtL(R, x);
            if (!std::isfinite(static_cast<double>(rv))) continue;
            std::vector<long double> row(static_cast<std::size_t>(nU) + 1);
            long double mx = fabsl(rv);
            bool ok = true;
            for (int j = 0; j < nU; ++j) {
                const long double v =
                    evalAtL(phi[static_cast<std::size_t>(j)], x);
                if (!std::isfinite(static_cast<double>(v))) {
                    ok = false; break;
                }
                row[static_cast<std::size_t>(j)] = v;
                mx = std::max(mx, fabsl(v));
            }
            if (!ok || mx == 0.0L) continue;
            row[static_cast<std::size_t>(nU)] = rv;
            raw.push_back(row);
            for (long double& v : row) v /= mx;
            rows.push_back(row);
        }
        if (static_cast<int>(rows.size()) < nU + 6) return NIL;
        // Gauss-Jordan with partial pivoting, free variables = 0.
        std::vector<int> where(static_cast<std::size_t>(nU), -1);
        int r0 = 0;
        const int nR = static_cast<int>(rows.size());
        for (int col = 0; col < nU && r0 < nR; ++col) {
            int piv = -1;
            long double best = 0.0L;
            for (int rr = r0; rr < nR; ++rr) {
                const long double v = fabsl(
                    rows[static_cast<std::size_t>(rr)]
                        [static_cast<std::size_t>(col)]);
                if (v > best) { best = v; piv = rr; }
            }
            if (piv < 0 || best <= 1.0e-12L) continue;
            std::swap(rows[static_cast<std::size_t>(piv)],
                      rows[static_cast<std::size_t>(r0)]);
            where[static_cast<std::size_t>(col)] = r0;
            const long double pv = rows[static_cast<std::size_t>(r0)]
                                       [static_cast<std::size_t>(col)];
            for (int j = col; j <= nU; ++j)
                rows[static_cast<std::size_t>(r0)]
                    [static_cast<std::size_t>(j)] /= pv;
            for (int rr = 0; rr < nR; ++rr) {
                if (rr == r0) continue;
                const long double f = rows[static_cast<std::size_t>(rr)]
                                          [static_cast<std::size_t>(col)];
                if (f == 0.0L) continue;
                for (int j = col; j <= nU; ++j)
                    rows[static_cast<std::size_t>(rr)]
                        [static_cast<std::size_t>(j)] -=
                        f * rows[static_cast<std::size_t>(r0)]
                                [static_cast<std::size_t>(j)];
            }
            ++r0;
        }
        std::vector<long double> sol(static_cast<std::size_t>(nU), 0.0L);
        for (int u = 0; u < nU; ++u)
            if (where[static_cast<std::size_t>(u)] >= 0)
                sol[static_cast<std::size_t>(u)] =
                    rows[static_cast<std::size_t>(
                             where[static_cast<std::size_t>(u)])]
                        [static_cast<std::size_t>(nU)];
        // Snap to simple rationals / zero.
        for (long double& v : sol) {
            if (fabsl(v) < 1.0e-11L) { v = 0.0L; continue; }
            if (fabsl(v) > 1.0e6L) return NIL;
            for (int den = 1; den <= 12; ++den) {
                const long double num = roundl(v * den);
                if (fabsl(v - num / den) <= 1.0e-9L) {
                    v = num / den;
                    break;
                }
            }
        }
        bool any = false;
        for (long double v : sol) any = any || v != 0.0L;
        if (!any) return NIL;
        // Residual of the sampled equation, original scaling.
        // Round 925: no absolute 1.0 floor in the scale -- a
        // narrow peak (10*exp(-(x-0.3713)^2/1e-6)) is ~0 at
        // every sample point, so a floored scale accepted a
        // spurious fit whose derivative matched only where the
        // integrand had already underflowed.  The scale is the
        // sampled magnitudes themselves (|f| + sum |terms|),
        // which still covers cancellation between terms.
        for (const auto& row : raw) {
            long double acc = -row[static_cast<std::size_t>(nU)];
            long double scale = fabsl(row[static_cast<std::size_t>(nU)]);
            for (int u = 0; u < nU; ++u) {
                const long double term =
                    row[static_cast<std::size_t>(u)] *
                    sol[static_cast<std::size_t>(u)];
                acc += term;
                scale += fabsl(term);
            }
            if (fabsl(acc) > 1.0e-9L * scale) return NIL;
        }
        // Assemble F = h*exp(G) + c*Ei(G).
        Id h = cst(0.0L);
        for (int j = 0; j < nH; ++j) {
            const long double v = sol[static_cast<std::size_t>(j)];
            if (v == 0.0L) continue;
            h = add(h, mul(cst(v), basis[static_cast<std::size_t>(j)]));
        }
        Id F = mul(h, expG);
        const long double cEi = sol[static_cast<std::size_t>(nH)];
        if (cEi != 0.0L)
            F = add(F, mul(cst(cEi), mk(Op::Ei, G)));
        // Fresh-point derivative gate against the original
        // integrand (round 925: relative scale, as above; the
        // 1e-6*fmax term only absorbs a zero crossing of f
        // among the gate points, it cannot hide a peak the
        // samples missed because fmax is itself sampled).
        const Id dF = diff(F);
        std::vector<std::pair<long double, long double>> gatePts;
        long double fmax = 0.0L;
        for (long double x : {0.37L, 1.13L, 2.71L, -0.63L, -1.87L,
                              3.41L, 0.83L, 1.97L, -2.53L, 4.37L,
                              0.59L, -1.31L}) {
            const long double fv = evalAtL(i, x);
            if (!std::isfinite(static_cast<double>(fv))) continue;
            const long double dvv = evalAtL(dF, x);
            if (!std::isfinite(static_cast<double>(dvv))) return NIL;
            gatePts.emplace_back(fv, dvv);
            fmax = std::max(fmax, fabsl(fv));
        }
        for (const auto& [fv, dvv] : gatePts)
            if (fabsl(fv - dvv) >
                1.0e-9L * std::max({fabsl(fv), fabsl(dvv),
                                    1.0e-6L * fmax}))
                return NIL;
        return gatePts.size() >= 3 ? F : NIL;
    };
    if (Id F = tryBasis(tier1); F != NIL) return F;
    if (Id F = tryBasis(tier2rat); F != NIL) return F;
    return tryBasis(tier2);
}

// Exact-derivative basis step (round 537, cheap step of the 12
// independent suites, block 3 remainder: Bronstein non-exponential
// + block 1 remainder).  Late dispatch: antider() calls this only
// after antiderImpl, fracPowSubstAntiderT, specialComposeAntiderT
// and rischExpAntiderT returned NIL, so no existing lean form is
// shadowed (grade-A guard); the general substitution of round 534
// still runs after it and its transforms reach this rule
// recursively.  Generalises the round-536 Risch idea from
// f = R*exp(G) to any integrand whose antiderivative lies in the
// span of a finite basis derived from the atoms/subexpressions
// already present: x^k, 1/x, ln|x|, atan x, li x; a, x*a, x^2*a,
// 1/a, x/a, a/x for atoms a (ln/exp/sqrt/cbrt/trig/inverse/special
// nodes and fractional powers), plus a^2, x*a^2, ln|a-1|, ln|a+1|
// for root atoms; ln|a+b| / ln|a-b| over atom pairs (x included)
// and atom ratios; ln|s| and 1/s for subexpressions s; finally s,
// x*s, x/s, s/x, atan s, sqrt s, 1/sqrt s.  Coefficients are
// solved from F' = f sampled at 180 deterministic points (columns
// pruned greedily when non-finite on part of the domain, column/row
// scaling, Gauss-Jordan with free variables = 0, coefficients
// snapped to rationals with denominator <= 24 when close), then
// backward elimination drops support columns whose removal keeps
// the sampled residual ~0, and a candidate is accepted only with
// sparsity (<= 14 terms) plus a fresh-point derivative gate
// against the original integrand.  This closes the Bronstein
// remainder: (2x^8+1)*sqrt(x^8+1)/(x^17+2x^9+x), the (x+e^x)^(1/3)
// case F = 3*ln x + 3*x*(x+e^x)^(2/3), the sqrt(x+ln x) case
// F = ln x - 2/sqrt(x+ln x), and the ln-rational case
// F = li(x) + (1/2)*ln((x+ln x)/(x-ln x)); likewise exact forms
// hiding in Hearn/Bondarenko/Charlwood (sqrt sums, conjugate
// denominators, x*ln(x+sqrt(x^2+1))).  Domain/branch: derivative
// identity wherever the integrand and the assembled F are defined;
// ln|.| and li follow the kernel branches, checked by the gate at
// the sampled points on both sides where they land.  Refuses:
// parameters, free y/z/u, Int/Pw/Floor/special-parameter nodes,
// oversized trees, and any candidate failing the residual,
// sparsity or derivative gates.  Attempt budget per top-level
// integral keeps NIL-heavy searches bounded.
template <typename TT> inline Id Engine::exactBasisAntiderT(Id i,
                                                           int depth) {
    (void)sizeof(TT);
    if (depth > 36 || hasParam(i) || hasFreeYZ(i)) return NIL;
    if (depth <= 1) exactBasisAttempts = 0;
    if (exactBasisAttempts >= 24) return NIL;
    ++exactBasisAttempts;
    auto binary = [](Op op) {
        return op == Op::Add || op == Op::Sub || op == Op::Mul ||
               op == Op::Div || op == Op::Pow || op == Op::Hypot ||
               op == Op::Atan2 || op == Op::Max || op == Op::Min ||
               op == Op::Hyp2F1 || op == Op::CDilog ||
               op == Op::AppellF1 || op == Op::CGammaInc ||
               op == Op::SCHyp2F1;
    };
    std::vector<Id> subs;
    {
        std::unordered_set<Id> seen;
        std::vector<Id> stack{i};
        std::size_t cnt = 0;
        while (!stack.empty()) {
            const Id g = stack.back();
            stack.pop_back();
            if (!seen.insert(g).second) continue;
            if (++cnt > 260) return NIL;
            const Node gn = t[g];
            switch (gn.op) {
                case Op::Int: case Op::Pw: case Op::Floor:
                case Op::Hyp2F1: case Op::CDilog: case Op::AppellF1:
                case Op::SHyp2F1: case Op::CGammaInc:
                case Op::SCHyp2F1: case Op::SBessel: case Op::SHyp1F1: case Op::Param: case Op::VarY:
                case Op::VarYp: case Op::VarZ: case Op::VarU:
                    return NIL;
                case Op::Const:
                    continue;
                default:
                    break;
            }
            if (gn.hasX) subs.push_back(g);
            if (gn.op == Op::Var) continue;
            stack.push_back(gn.a);
            if (binary(gn.op)) stack.push_back(gn.b);
        }
    }
    if (subs.size() < 2) return NIL;
    std::unordered_map<Id, int> sz;
    std::function<int(Id, int)> sizeOf = [&](Id g, int d) -> int {
        if (d > 80) return 1000;
        auto it = sz.find(g);
        if (it != sz.end()) return it->second;
        const Node gn = t[g];
        int s = 1;
        if (gn.op != Op::Const && gn.op != Op::Var) {
            s += sizeOf(gn.a, d + 1);
            if (binary(gn.op)) s += sizeOf(gn.b, d + 1);
        }
        sz[g] = s;
        return s;
    };
    std::sort(subs.begin(), subs.end(),
              [&](Id a, Id b) { return sizeOf(a, 0) < sizeOf(b, 0); });
    auto isAtom = [&](Id g) {
        switch (t[g].op) {
            case Op::Sin: case Op::Cos: case Op::Tan: case Op::Exp:
            case Op::Ln: case Op::Sqrt: case Op::Atan: case Op::Sinh:
            case Op::Cosh: case Op::Tanh: case Op::Asin:
            case Op::Acos: case Op::Erf: case Op::Cbrt:
            case Op::Erfi: case Op::Ei: case Op::Li: case Op::Si:
            case Op::Ci: case Op::Dilog: case Op::Clausen:
            case Op::FresnelC: case Op::FresnelS: case Op::Asinh:
            case Op::Acosh: case Op::Atanh:
                return true;
            case Op::Pow: {
                if (t[t[g].b].hasX) return false;
                const long double e = evalAtL(t[g].b, 0.37L);
                return std::isfinite(static_cast<double>(e)) &&
                       e != std::floor(e);
            }
            default:
                return false;
        }
    };
    std::vector<Id> atoms;
    for (Id g : subs)
        if (g != i && isAtom(g) && atoms.size() < 12) atoms.push_back(g);
    std::vector<Id> small;
    for (Id g : subs) {
        if (g == i || t[g].op == Op::Var) continue;
        small.push_back(g);
        if (small.size() >= 20) break;
    }
    std::vector<Id> basis;
    std::unordered_set<Id> inBasis;
    auto addBasis = [&](Id g) {
        if (g == NIL || !t[g].hasX) return;
        if (basis.size() >= 80) return;
        if (inBasis.insert(g).second) basis.push_back(g);
    };
    auto lnAbs = [&](Id g) { return mk(Op::Ln, mk(Op::Abs, g)); };
    const Id one = cst(1.0L);
    addBasis(X);
    addBasis(ipw(X, 2));
    addBasis(ipw(X, 3));
    addBasis(dv(one, X));
    addBasis(lnAbs(X));
    addBasis(mk(Op::Atan, X));
    addBasis(mk(Op::Li, X));
    for (Id a : atoms) {
        addBasis(a);
        addBasis(mul(X, a));
        addBasis(mul(ipw(X, 2), a));
        addBasis(dv(one, a));
        addBasis(dv(X, a));
        addBasis(dv(a, X));
        const Op op = t[a].op;
        if (op == Op::Sqrt || op == Op::Cbrt || op == Op::Pow) {
            addBasis(ipw(a, 2));
            addBasis(mul(X, ipw(a, 2)));
            addBasis(lnAbs(sub(a, one)));
            addBasis(lnAbs(add(a, one)));
        }
    }
    {
        std::vector<Id> pool{X};
        for (Id a : atoms) {
            pool.push_back(a);
            if (pool.size() >= 9) break;
        }
        for (std::size_t p = 0; p < pool.size(); ++p)
            for (std::size_t q = p + 1; q < pool.size(); ++q) {
                addBasis(lnAbs(add(pool[p], pool[q])));
                addBasis(lnAbs(sub(pool[p], pool[q])));
            }
        if (atoms.size() <= 6)
            for (Id a : atoms)
                for (Id b : atoms)
                    if (a != b) addBasis(dv(a, b));
    }
    for (Id s : small) {
        addBasis(lnAbs(s));
        addBasis(dv(one, s));
    }
    for (Id s : small) {
        addBasis(s);
        addBasis(mul(X, s));
        addBasis(dv(X, s));
        addBasis(dv(s, X));
        addBasis(mk(Op::Atan, s));
        addBasis(mk(Op::Sqrt, s));
        addBasis(dv(one, mk(Op::Sqrt, s)));
    }
    const int nB = static_cast<int>(basis.size());
    if (nB < 2) return NIL;
    std::vector<Id> dBasis;
    for (Id g : basis) dBasis.push_back(diff(g));
    auto points = [](int n, unsigned long long seed) {
        std::vector<long double> pts;
        unsigned long long st = seed;
        for (int k = 0; k < n; ++k) {
            st = st * 6364136223846793005ULL + 1442695040888963407ULL;
            const long double u =
                static_cast<long double>(st >> 11) /
                static_cast<long double>(1ULL << 53);
            long double x;
            if (k % 3 == 0)
                x = -(0.09L + 5.9L * u);
            else
                x = 0.09L + 7.9L * powl(u, 1.5L);
            pts.push_back(x + 0.037L);
        }
        return pts;
    };
    const long double nan = std::numeric_limits<long double>::quiet_NaN();
    std::vector<std::vector<long double>> vals;
    for (long double x : points(180, 88172645463325252ULL)) {
        const long double fv = evalAtL(i, x);
        if (!std::isfinite(static_cast<double>(fv))) continue;
        std::vector<long double> row(static_cast<std::size_t>(nB) + 1, nan);
        row[static_cast<std::size_t>(nB)] = fv;
        for (int j = 0; j < nB; ++j) {
            const long double v =
                evalAtL(dBasis[static_cast<std::size_t>(j)], x);
            if (std::isfinite(static_cast<double>(v)))
                row[static_cast<std::size_t>(j)] = v;
        }
        vals.push_back(std::move(row));
    }
    if (vals.size() < 40) return NIL;
    // Prune columns mostly non-finite or identically ~0, then
    // greedily drop the column with the most non-finite entries
    // until enough complete rows remain.
    std::vector<int> cols;
    for (int j = 0; j < nB; ++j) {
        int fin = 0;
        long double mx = 0.0L;
        for (const auto& row : vals) {
            const long double v = row[static_cast<std::size_t>(j)];
            if (v == v) {
                ++fin;
                mx = std::max(mx, fabsl(v));
            }
        }
        if (fin >= static_cast<int>(vals.size()) / 3 && mx > 0.0L)
            cols.push_back(j);
    }
    auto completeRows = [&]() {
        int n = 0;
        for (const auto& row : vals) {
            bool ok = true;
            for (int j : cols)
                if (row[static_cast<std::size_t>(j)] !=
                    row[static_cast<std::size_t>(j)]) {
                    ok = false;
                    break;
                }
            n += ok;
        }
        return n;
    };
    while (!cols.empty() &&
           completeRows() < static_cast<int>(cols.size()) + 24) {
        int worst = -1, worstNan = 0;
        for (int j : cols) {
            int nn = 0;
            for (const auto& row : vals)
                nn += row[static_cast<std::size_t>(j)] !=
                      row[static_cast<std::size_t>(j)];
            if (nn > worstNan) { worstNan = nn; worst = j; }
        }
        if (worst < 0 || worstNan == 0) break;
        cols.erase(std::remove(cols.begin(), cols.end(), worst),
                   cols.end());
    }
    if (cols.empty()) return NIL;
    // Solve F' = f over a support subset of the basis columns.
    auto solveCols = [&](const std::vector<int>& sup,
                         std::vector<long double>& solOut) -> bool {
        const int nU = static_cast<int>(sup.size());
        if (nU < 1) return false;
        std::vector<std::vector<long double>> raw;
        for (const auto& row : vals) {
            std::vector<long double> r(static_cast<std::size_t>(nU) + 1);
            bool ok = true;
            for (int j = 0; j < nU; ++j) {
                const long double v = row[static_cast<std::size_t>(
                    sup[static_cast<std::size_t>(j)])];
                if (v != v) { ok = false; break; }
                r[static_cast<std::size_t>(j)] = v;
            }
            if (!ok) continue;
            r[static_cast<std::size_t>(nU)] =
                row[static_cast<std::size_t>(nB)];
            raw.push_back(std::move(r));
        }
        if (static_cast<int>(raw.size()) < nU + 8) return false;
        std::vector<long double> cscale(static_cast<std::size_t>(nU), 0.0L);
        for (const auto& row : raw)
            for (int j = 0; j < nU; ++j) {
                const long double v = row[static_cast<std::size_t>(j)];
                cscale[static_cast<std::size_t>(j)] += v * v;
            }
        for (long double& sc : cscale) {
            sc = sqrtl(sc / static_cast<long double>(raw.size()));
            if (sc == 0.0L) sc = 1.0L;
        }
        std::vector<std::vector<long double>> rows = raw;
        for (auto& row : rows) {
            long double mx = fabsl(row[static_cast<std::size_t>(nU)]);
            for (int j = 0; j < nU; ++j) {
                row[static_cast<std::size_t>(j)] /=
                    cscale[static_cast<std::size_t>(j)];
                mx = std::max(mx, fabsl(row[static_cast<std::size_t>(j)]));
            }
            if (mx == 0.0L) continue;
            for (long double& v : row) v /= mx;
        }
        std::vector<int> where(static_cast<std::size_t>(nU), -1);
        int r0 = 0;
        const int nR = static_cast<int>(rows.size());
        for (int col = 0; col < nU && r0 < nR; ++col) {
            int piv = -1;
            long double best = 0.0L;
            for (int rr = r0; rr < nR; ++rr) {
                const long double v = fabsl(
                    rows[static_cast<std::size_t>(rr)]
                        [static_cast<std::size_t>(col)]);
                if (v > best) { best = v; piv = rr; }
            }
            if (piv < 0 || best <= 1.0e-11L) continue;
            std::swap(rows[static_cast<std::size_t>(piv)],
                      rows[static_cast<std::size_t>(r0)]);
            where[static_cast<std::size_t>(col)] = r0;
            const long double pv = rows[static_cast<std::size_t>(r0)]
                                       [static_cast<std::size_t>(col)];
            for (int j = col; j <= nU; ++j)
                rows[static_cast<std::size_t>(r0)]
                    [static_cast<std::size_t>(j)] /= pv;
            for (int rr = 0; rr < nR; ++rr) {
                if (rr == r0) continue;
                const long double f = rows[static_cast<std::size_t>(rr)]
                                          [static_cast<std::size_t>(col)];
                if (f == 0.0L) continue;
                for (int j = col; j <= nU; ++j)
                    rows[static_cast<std::size_t>(rr)]
                        [static_cast<std::size_t>(j)] -=
                        f * rows[static_cast<std::size_t>(r0)]
                                [static_cast<std::size_t>(j)];
            }
            ++r0;
        }
        solOut.assign(static_cast<std::size_t>(nU), 0.0L);
        for (int u = 0; u < nU; ++u)
            if (where[static_cast<std::size_t>(u)] >= 0)
                solOut[static_cast<std::size_t>(u)] =
                    rows[static_cast<std::size_t>(
                             where[static_cast<std::size_t>(u)])]
                        [static_cast<std::size_t>(nU)] /
                    cscale[static_cast<std::size_t>(u)];
        bool allSnapped = true;
        for (long double& v : solOut) {
            if (fabsl(v) < 1.0e-7L) { v = 0.0L; continue; }
            if (fabsl(v) > 1.0e6L) return false;
            bool snapped = false;
            for (int den = 1; den <= 24; ++den) {
                const long double num = roundl(v * den);
                if (fabsl(v - num / den) <=
                    1.0e-7L * (1.0L + fabsl(v))) {
                    v = num / den;
                    snapped = true;
                    break;
                }
            }
            if (!snapped) allSnapped = false;
        }
        for (const auto& row : raw) {
            long double acc = -row[static_cast<std::size_t>(nU)];
            // Round 925: relative scale, no absolute floor
            // (see the rischExp residual above).
            long double scale =
                fabsl(row[static_cast<std::size_t>(nU)]);
            for (int u = 0; u < nU; ++u) {
                const long double term =
                    row[static_cast<std::size_t>(u)] *
                    solOut[static_cast<std::size_t>(u)];
                acc += term;
                scale += fabsl(term);
            }
            // Conditioning guard (round 538): unsnapped
            // coefficients must meet the tight residual (spurious
            // fits were wrong at ~5e-9); fully snapped rational
            // coefficients keep the old tolerance (exact forms
            // with heavy cancellation, e.g. Bronstein
            // (x+e^x)^(1/3) case, sit between the two).
            if (fabsl(acc) > (allSnapped ? 1.0e-8L : 1.0e-11L) * scale)
                return false;
        }
        return true;
    };
    std::vector<long double> sol;
    if (!solveCols(cols, sol)) return NIL;
    // Backward elimination to a sparse exact form.
    std::vector<int> support;
    std::vector<long double> supSol;
    for (std::size_t j = 0; j < cols.size(); ++j)
        if (sol[j] != 0.0L) {
            support.push_back(cols[j]);
            supSol.push_back(sol[j]);
        }
    for (int iter = 0; iter < 48 && support.size() > 1; ++iter) {
        std::vector<std::size_t> order(support.size());
        for (std::size_t j = 0; j < order.size(); ++j) order[j] = j;
        // Order by contribution |coeff| * RMS(F'_basis), not raw
        // coefficient magnitude (basis scales differ widely).
        std::vector<long double> contrib(support.size(), 0.0L);
        for (std::size_t j = 0; j < support.size(); ++j) {
            long double acc = 0.0L;
            int nn = 0;
            for (const auto& row : vals) {
                const long double v =
                    row[static_cast<std::size_t>(support[j])];
                if (v == v) { acc += v * v; ++nn; }
            }
            contrib[j] = fabsl(supSol[j]) *
                         (nn ? sqrtl(acc / nn) : 0.0L);
        }
        std::sort(order.begin(), order.end(),
                  [&](std::size_t a, std::size_t b) {
                      return contrib[a] < contrib[b];
                  });
        bool dropped = false;
        const std::size_t tries = order.size();
        for (std::size_t tI = 0; tI < tries && !dropped; ++tI) {
            std::vector<int> cand;
            for (std::size_t j = 0; j < support.size(); ++j)
                if (j != order[tI]) cand.push_back(support[j]);
            std::vector<long double> candSol;
            if (!solveCols(cand, candSol)) continue;
            support.clear();
            supSol.clear();
            for (std::size_t j = 0; j < cand.size(); ++j)
                if (candSol[j] != 0.0L) {
                    support.push_back(cand[j]);
                    supSol.push_back(candSol[j]);
                }
            dropped = true;
        }
        if (!dropped) break;
    }
    if (support.empty() || support.size() > 14) return NIL;
    Id F = cst(0.0L);
    for (std::size_t u = 0; u < support.size(); ++u)
        F = add(F, mul(cst(supSol[u]),
                       basis[static_cast<std::size_t>(support[u])]));
    const Id dF = diff(F);
    bool allSnapped = true;
    for (long double v : supSol) {
        bool snapped = false;
        for (int den = 1; den <= 24 && !snapped; ++den)
            snapped = fabsl(v * den - roundl(v * den)) <=
                      1.0e-9L * (1.0L + fabsl(v * den));
        if (!snapped) allSnapped = false;
    }
    const long double gateTol = allSnapped ? 1.0e-8L : 1.0e-11L;
    // Round 925: relative gate scale (see rischExp above).
    std::vector<std::pair<long double, long double>> gatePts;
    long double fmax = 0.0L;
    for (long double x : points(36, 144269504088896340ULL)) {
        const long double fv = evalAtL(i, x);
        if (!std::isfinite(static_cast<double>(fv))) continue;
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(dvv))) return NIL;
        gatePts.emplace_back(fv, dvv);
        fmax = std::max(fmax, fabsl(fv));
    }
    for (const auto& [fv, dvv] : gatePts)
        if (fabsl(fv - dvv) >
            gateTol * std::max({fabsl(fv), fabsl(dvv),
                                1.0e-6L * fmax}))
            return NIL;
    return gatePts.size() >= 6 ? F : NIL;
}

// Monomial times sin/cos/sinh/cosh/exp of a*x^n+b via the lower
// incomplete gamma (round 538, cheap step of the 12 independent
// suites, block 1 remainder: x^6*sin(x^4) of Moses).  Late dispatch:
// antider() calls this only after every earlier rule (including the
// general substitution of round 534) returned NIL, so no existing
// lean form is shadowed (grade-A guard).  For s = (m+1)/n,
//   int x^m e^(lam*x^n+b) dx
//     = e^b/(n*|lam|^s) * e^(i*phi) * gamma(s, -lam*x^n),
// lam = i*a (sin/cos, gamma at imaginary argument, node k=3/4,
// round 538) or lam = a real (exp; sinh/cosh as the half
// difference/sum of the +-a exponentials, node k=1/2), with
// phi = b + s*sign(a)*pi/2 (trig) resp. -s*pi for a > 0, 0 for
// a < 0 (exp).  m >= 0, n >= 2 integers, a != 0, b and the overall
// coefficient numeric constants (c^(a*x^n+b) spelling included).
// Domain/branch: the gamma form differentiates to the integrand
// for x > 0; for x < 0 the principal branch contributes the sign
// (-1)^(n-1-m), absorbed by an abs(x)/x factor when n-1-m is odd
// (the product is continuous at 0, F ~ x^(m+1)); both sign variants
// are tried and a sampled derivative gate on both sides of 0
// decides.  Refuses: parameters, free y/z/u, non-monomial
// polynomial factor, middle terms in the argument, |a| or |b|
// huge, candidate failing the gate.
template <typename TT> inline Id Engine::gammaPowAntiderT(Id i, int depth) {
    (void)depth;
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    // Depth guard: a substituted transform (lateSubst recursion)
    // can match this family with a deeply nested tree and shadow
    // the leaner form a later substitution candidate would give
    // (x^5*sin(x^3) via u=x^3, round 538); direct spellings of
    // the family are shallow.
    {
        std::function<int(Id, int)> dep = [&](Id f, int d) -> int {
            if (d > 12) return d;
            const Node fn = t[f];
            int r = d;
            if (fn.op != Op::Const && fn.op != Op::Var &&
                fn.op != Op::Param)
                r = std::max(r, dep(fn.a, d + 1));
            if (fn.op == Op::Add || fn.op == Op::Sub ||
                fn.op == Op::Mul || fn.op == Op::Div ||
                fn.op == Op::Pow || fn.op == Op::Atan2 ||
                fn.op == Op::Hypot || fn.op == Op::Max ||
                fn.op == Op::Min || fn.op == Op::Hyp2F1 ||
                fn.op == Op::CDilog || fn.op == Op::CGammaInc ||
                fn.op == Op::AppellF1 || fn.op == Op::SCHyp2F1)
                r = std::max(r, dep(fn.b, d + 1));
            return r;
        };
        if (dep(i, 0) > 12) return NIL;
    }
    struct Fac { Id node; int pw; };
    std::vector<Fac> facs;
    long double coeff = 1.0L;
    std::function<bool(Id, int, int)> collect = [&](Id f, int pw, int d) -> bool {
        if (d > 64 || pw == 0) return pw == 0;
        const Node fn = t[f];
        if (fn.op == Op::Neg) {
            if (pw % 2 != 0) coeff = -coeff;
            return collect(fn.a, pw, d + 1);
        }
        if (fn.op == Op::Mul)
            return collect(fn.a, pw, d + 1) && collect(fn.b, pw, d + 1);
        if (fn.op == Op::Div)
            return collect(fn.a, pw, d + 1) && collect(fn.b, -pw, d + 1);
        if (fn.op == Op::PowI) return collect(fn.a, pw * fn.n, d + 1);
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v))) return false;
            coeff *= powl(v, static_cast<long double>(pw));
            return std::isfinite(static_cast<double>(coeff));
        }
        if (pw < -8 || pw > 32) return false;
        facs.push_back({f, pw});
        return facs.size() <= 8;
    };
    if (!collect(i, 1, 0) || coeff == 0.0L ||
        std::fabs(coeff) > 1.0e6L)
        return NIL;
    int m = 0;
    Op atomOp = Op::Sin;
    Id arg = NIL;
    long double argScale = 1.0L;
    bool haveAtom = false;
    for (const Fac& fc : facs) {
        const Node fn = t[fc.node];
        if (fn.op == Op::Var) { m += fc.pw; continue; }
        if (haveAtom || fc.pw != 1) return NIL;
        if (fn.op == Op::Sin || fn.op == Op::Cos ||
            fn.op == Op::Sinh || fn.op == Op::Cosh) {
            atomOp = fn.op; arg = fn.a;
        } else if (fn.op == Op::Exp) {
            atomOp = Op::Exp; arg = fn.a;
        } else if (fn.op == Op::Pow && !t[fn.a].hasX) {
            const long double base = evalAtL(fn.a, 0.37L);
            if (!(base > 0.0L) || base == 1.0L) return NIL;
            atomOp = Op::Exp; arg = fn.b; argScale = logl(base);
        } else return NIL;
        haveAtom = true;
    }
    if (!haveAtom || m < 0 || m > 24) return NIL;
    // s = (m+1)/n integer: u = x^n makes it elementary and the
    // existing dispatch owns the lean form; never shadow it.
    // (Checked after n is known, below.)
    std::vector<long double> pc;
    if (!polyCoefT<long double>(arg, pc)) return NIL;
    while (pc.size() > 1 && pc.back() == 0.0L) pc.pop_back();
    const int n = static_cast<int>(pc.size()) - 1;
    if (n < 2 || n > 12) return NIL;
    if ((m + 1) % n == 0) return NIL;  // elementary, see above
    const long double a = argScale * pc[static_cast<std::size_t>(n)];
    const long double b = argScale * pc[0];
    if (a == 0.0L || std::fabs(a) > 1.0e6L || std::fabs(b) > 700.0L)
        return NIL;
    const long double tol = 1.0e-11L * std::max({1.0L, std::fabs(a),
                                                 std::fabs(b)});
    for (int j = 1; j < n; ++j)
        if (std::fabs(pc[static_cast<std::size_t>(j)]) > tol) return NIL;
    const long double s = static_cast<long double>(m + 1) / n;
    const long double pi = std::numbers::pi_v<long double>;
    // Re/Im of int x^m e^(lam*x^n+bb) dx, lam = i*aa (trig) or
    // lam = aa real (exp), without the parity sign factor.
    auto core = [&](long double aa, long double bb, bool trig,
                    bool wantIm) -> Id {
        const long double mag = (trig ? 1.0L : expl(bb)) /
                                (n * powl(std::fabs(aa), s));
        if (!std::isfinite(static_cast<double>(mag))) return NIL;
        const long double phi = trig
            ? bb + s * (aa > 0.0L ? 1.0L : -1.0L) * pi / 2.0L
            : (aa > 0.0L ? -s * pi : 0.0L);
        const Id z = mul(cst(-aa), ipw(X, n));
        const Id gr = cgammaincNode(cst(s), z, trig ? 3 : 1);
        const Id gi = cgammaincNode(cst(s), z, trig ? 4 : 2);
        const long double cr = wantIm ? sinl(phi) : cosl(phi);
        const long double ci = wantIm ? cosl(phi) : -sinl(phi);
        return mul(cst(mag), add(mul(cst(cr), gr), mul(cst(ci), gi)));
    };
    Id base = NIL;
    if (atomOp == Op::Sin) base = core(a, b, true, true);
    else if (atomOp == Op::Cos) base = core(a, b, true, false);
    else if (atomOp == Op::Exp) base = core(a, b, false, false);
    else {
        const Id ep = core(a, b, false, false);
        const Id em = core(-a, -b, false, false);
        if (ep == NIL || em == NIL) return NIL;
        base = mul(cst(0.5L),
                   atomOp == Op::Sinh ? sub(ep, em) : add(ep, em));
    }
    if (base == NIL) return NIL;
    auto gate = [&](Id F) -> bool {
        if (coeff != 1.0L) F = mul(cst(coeff), F);
        const Id dF = diff(F);
        int good = 0;
        for (long double x : {0.37L, 1.13L, 1.97L, -0.63L, -1.87L,
                              0.83L, -1.31L, 2.71L}) {
            const long double fv = evalAtL(i, x);
            if (!std::isfinite(static_cast<double>(fv))) continue;
            const long double dvv = evalAtL(dF, x);
            if (!std::isfinite(static_cast<double>(dvv))) return false;
            if (fabsl(fv - dvv) > 1.0e-8L * std::max(1.0L, fabsl(fv)))
                return false;
            ++good;
        }
        return good >= 3;
    };
    const bool oddParity = ((n - 1 - m) & 1) != 0;
    const Id signedBase = mul(dv(mk(Op::Abs, X), X), base);
    const Id first = oddParity ? signedBase : base;
    const Id second = oddParity ? base : signedBase;
    auto finish = [&](Id F) -> Id {
        return coeff != 1.0L ? mul(cst(coeff), F) : F;
    };
    if (gate(first)) return finish(first);
    if (gate(second)) return finish(second);
    return NIL;
}

// C*x*ln(k*x)/sqrt(A*x^2+c), A > 0, c != 0, k > 0 numeric
// constants (round 538, cheap step block 1 remainder:
// x*ln(x)/sqrt(x^2-1), the last Stewart case).  Late dispatch on
// NIL only, as gammaPowAntiderT.  With u = sqrt(A*x^2+c),
// x*dx = u*du/A and ln(k*x) = (1/2)*ln(k^2*(u^2-c)/A), so
//   F = C/A * ( G(u) + u*ln(k/sqrt(A)) ),
//   G(u) = (1/2)*(u*ln|u^2-c| - 2u) + H(u),
//   H = (sqrt(c)/2)*ln|(u+sqrt(c))/(u-sqrt(c))|  (c > 0),
//   H = sqrt(-c)*atan(u/sqrt(-c))               (c < 0),
// and ln|u^2-c| is written ln|A*x^2|.  Domain x > 0 (ln(k*x));
// sampled derivative gate.  Refuses parameters, free y/z/u and
// any other factor shape.
template <typename TT> inline Id Engine::lnRootAntiderT(Id i, int depth) {
    (void)depth;
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    // Depth guard as in gammaPowAntiderT: substituted transforms
    // match with nested exp(ln(...)) trees and produce unreadable
    // back-substitutions; direct spellings are shallow.
    {
        std::function<int(Id, int)> dep = [&](Id f, int d) -> int {
            if (d > 12) return d;
            const Node fn = t[f];
            int r = d;
            if (fn.op != Op::Const && fn.op != Op::Var &&
                fn.op != Op::Param)
                r = std::max(r, dep(fn.a, d + 1));
            if (fn.op == Op::Add || fn.op == Op::Sub ||
                fn.op == Op::Mul || fn.op == Op::Div ||
                fn.op == Op::Pow || fn.op == Op::Atan2 ||
                fn.op == Op::Hypot || fn.op == Op::Max ||
                fn.op == Op::Min || fn.op == Op::Hyp2F1 ||
                fn.op == Op::CDilog || fn.op == Op::CGammaInc ||
                fn.op == Op::AppellF1 || fn.op == Op::SCHyp2F1)
                r = std::max(r, dep(fn.b, d + 1));
            return r;
        };
        if (dep(i, 0) > 12) return NIL;
    }
    struct Fac { Id node; int pw; };
    std::vector<Fac> facs;
    long double coeff = 1.0L;
    std::function<bool(Id, int, int)> collect = [&](Id f, int pw, int d) -> bool {
        if (d > 64 || pw == 0) return pw == 0;
        const Node fn = t[f];
        if (fn.op == Op::Neg) {
            if (pw % 2 != 0) coeff = -coeff;
            return collect(fn.a, pw, d + 1);
        }
        if (fn.op == Op::Mul)
            return collect(fn.a, pw, d + 1) && collect(fn.b, pw, d + 1);
        if (fn.op == Op::Div)
            return collect(fn.a, pw, d + 1) && collect(fn.b, -pw, d + 1);
        if (fn.op == Op::PowI) return collect(fn.a, pw * fn.n, d + 1);
        if (!fn.hasX) {
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v))) return false;
            coeff *= powl(v, static_cast<long double>(pw));
            return std::isfinite(static_cast<double>(coeff));
        }
        if (pw < -8 || pw > 8) return false;
        facs.push_back({f, pw});
        return facs.size() <= 8;
    };
    if (!collect(i, 1, 0) || coeff == 0.0L ||
        std::fabs(coeff) > 1.0e6L)
        return NIL;
    int xpw = 0;
    long double k = 0.0L, A = 0.0L, c = 0.0L;
    bool haveLn = false, haveRoot = false;
    for (const Fac& fc : facs) {
        const Node fn = t[fc.node];
        if (fn.op == Op::Var) { xpw += fc.pw; continue; }
        if (fn.op == Op::Ln && fc.pw == 1 && !haveLn) {
            long double kk, bb;
            if (!linT<long double>(fn.a, kk, bb) || kk <= 0.0L ||
                std::fabs(bb) > 1.0e-12L * std::max(1.0L, kk))
                return NIL;
            k = kk; haveLn = true; continue;
        }
        Id quad = NIL;
        if (fn.op == Op::Sqrt && fc.pw == -1) quad = fn.a;
        else if (fn.op == Op::Pow && !t[fn.b].hasX) {
            const long double e = evalAtL(fn.b, 0.37L);
            if ((fc.pw == 1 && e == -0.5L) ||
                (fc.pw == -1 && e == 0.5L))
                quad = fn.a;
        }
        if (quad != NIL && !haveRoot) {
            std::vector<long double> pc;
            if (!polyCoefT<long double>(quad, pc) || pc.size() != 3 ||
                pc[2] <= 0.0L || pc[0] == 0.0L ||
                std::fabs(pc[1]) > 1.0e-11L *
                    std::max({1.0L, std::fabs(pc[0]), std::fabs(pc[2])}))
                return NIL;
            A = pc[2]; c = pc[0]; haveRoot = true; continue;
        }
        return NIL;
    }
    if (xpw != 1 || !haveLn || !haveRoot) return NIL;
    const Id u = mk(Op::Sqrt, add(mul(cst(A), ipw(X, 2)), cst(c)));
    const Id lnAx2 = mk(Op::Ln, mk(Op::Abs, mul(cst(A), ipw(X, 2))));
    Id H;
    if (c > 0.0L) {
        const long double sc = sqrtl(c);
        H = mul(cst(sc / 2.0L),
                mk(Op::Ln, mk(Op::Abs, dv(add(u, cst(sc)),
                                          sub(u, cst(sc))))));
    } else {
        const long double sc = sqrtl(-c);
        H = mul(cst(sc), mk(Op::Atan, dv(u, cst(sc))));
    }
    const Id G = add(mul(cst(0.5L), sub(mul(u, lnAx2), mul(cst(2.0L), u))),
                     H);
    Id F = mul(cst(coeff / A),
               add(G, mul(u, cst(logl(k / sqrtl(A))))));
    const Id dF = diff(F);
    int good = 0;
    for (long double x : {0.37L, 1.13L, 1.97L, 2.71L, 0.83L}) {
        const long double fv = evalAtL(i, x);
        if (!std::isfinite(static_cast<double>(fv))) continue;
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(dvv))) return NIL;
        if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
            return NIL;
        ++good;
    }
    return good >= 3 ? F : NIL;
}

// Round 539 (cheap step, exact-basis leftovers): normalise
// ln(L +- sqrt(L^2+c)) with L = a*x+b affine (a != 0) and c != 0
// numeric, anywhere in the integrand, to asinh/acosh plus a
// constant, then re-dispatch the whole transformed integrand:
//   c > 0: ln(L+s) = asinh(L/sqrt(c)) + (1/2)ln c,
//          ln(s-L) = -asinh(L/sqrt(c)) + (1/2)ln c   (s = sqrt(L^2+c))
//   c < 0: ln(L+s) = acosh(L/sqrt(-c)) + (1/2)ln(-c),
//          ln(s-L) = acosh(-L/sqrt(-c)) + (1/2)ln(-c),
//          ln(L-s) = -acosh(L/sqrt(-c)) + (1/2)ln(-c)
// (ln(L-s) is undefined for c > 0, where s > |L|).  An Abs around
// the argument is accepted only for c > 0, where it is redundant
// or flips to the s-L spelling.  This closes x^m*ln(x+sqrt(x^2+c))
// (m >= 1; m = 0 already closed leaner) and kin through the
// existing asinh/acosh rules.  Late dispatch on NIL only, so no
// lean form is shadowed; the transformed tree contains no such
// ln node, so the recursive antider call cannot loop back here.
// Domain/branch: exactly where the original ln is defined (for
// c < 0 that forces the sign of L matching the spelling, which
// is the acosh domain).  Sampled derivative gate against the
// original integrand; refuses parameters and free y/z/u.
template <typename TT> inline Id Engine::lnAsinhNormAntiderT(Id i, int depth) {
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    // Depth guard as in gammaPowAntiderT (round 538): direct
    // spellings are shallow; substituted transforms nest deep.
    {
        std::function<int(Id, int)> dep = [&](Id f, int d) -> int {
            if (d > 14) return d;
            const Node fn = t[f];
            int r = d;
            if (fn.op != Op::Const && fn.op != Op::Var &&
                fn.op != Op::Param)
                r = std::max(r, dep(fn.a, d + 1));
            if (fn.op == Op::Add || fn.op == Op::Sub ||
                fn.op == Op::Mul || fn.op == Op::Div ||
                fn.op == Op::Pow || fn.op == Op::Atan2 ||
                fn.op == Op::Hypot || fn.op == Op::Max ||
                fn.op == Op::Min || fn.op == Op::Hyp2F1 ||
                fn.op == Op::CDilog || fn.op == Op::CGammaInc ||
                fn.op == Op::AppellF1 || fn.op == Op::SCHyp2F1 ||
                fn.op == Op::Pw || fn.op == Op::Int)
                r = std::max(r, dep(fn.b, d + 1));
            if (fn.op == Op::Pw || fn.op == Op::Int)
                r = std::max(r, dep(fn.c, d + 1));
            return r;
        };
        if (dep(i, 0) > 14) return NIL;
    }
    // Match one ln node; on success return the asinh/acosh form.
    auto matchLn = [&](Id f) -> Id {
        const Node fn = t[f];
        if (fn.op != Op::Ln) return NIL;
        Id arg = fn.a;
        bool hasAbs = false;
        if (t[arg].op == Op::Abs) { hasAbs = true; arg = t[arg].a; }
        const Node an = t[arg];
        if (an.op != Op::Add && an.op != Op::Sub) return NIL;
        // Identify (L, root, sign): arg = L + s, s - L or L - s.
        for (int side = 0; side < 2; ++side) {
            const Id rootSide = side == 0 ? an.b : an.a;
            const Id linSide = side == 0 ? an.a : an.b;
            const Node rn = t[rootSide];
            Id quad = NIL;
            if (rn.op == Op::Sqrt) quad = rn.a;
            else if (rn.op == Op::Pow && !t[rn.b].hasX &&
                     evalAtL(rn.b, 0.37L) == 0.5L)
                quad = rn.a;
            if (quad == NIL) continue;
            long double a, b;
            if (!linT<long double>(linSide, a, b) || a == 0.0L)
                continue;
            std::vector<long double> pc;
            if (!polyCoefT<long double>(quad, pc) || pc.size() != 3)
                continue;
            const long double scale =
                std::max({1.0L, fabsl(pc[2]), fabsl(pc[1]),
                          fabsl(pc[0]), a * a});
            if (fabsl(pc[2] - a * a) > 1.0e-11L * scale ||
                fabsl(pc[1] - 2.0L * a * b) > 1.0e-11L * scale)
                continue;
            const long double c = pc[0] - b * b;
            if (fabsl(c) <= 1.0e-12L * scale) continue;
            // spelling: +1 = L+s, -1 = s-L, -2 = L-s
            int spell;
            if (an.op == Op::Add) spell = 1;
            else spell = (side == 0) ? -2 : -1;  // a-b: L-s if root=b
            if (hasAbs && c < 0.0L) continue;
            if (hasAbs && spell == -2) spell = -1;  // |L-s| = s-L, c>0
            const Id L = add(mul(cst(a), X), cst(b));
            if (c > 0.0L) {
                if (spell == -2) continue;  // undefined
                const long double sc = sqrtl(c);
                Id h = mk(Op::Asinh, dv(L, cst(sc)));
                if (spell == -1) h = ng(h);
                return add(h, cst(0.5L * logl(c)));
            }
            const long double sc = sqrtl(-c);
            Id h;
            if (spell == 1) h = mk(Op::Acosh, dv(L, cst(sc)));
            else if (spell == -1) h = mk(Op::Acosh, dv(ng(L), cst(sc)));
            else h = ng(mk(Op::Acosh, dv(L, cst(sc))));
            return add(h, cst(0.5L * logl(-c)));
        }
        return NIL;
    };
    bool changed = false;
    std::function<Id(Id, int)> rw = [&](Id f, int d) -> Id {
        if (d > 40) return f;
        if (Id m = matchLn(f); m != NIL) { changed = true; return m; }
        const Node fn = t[f];
        auto rec = [&](Id ch) { return rw(ch, d + 1); };
        switch (fn.op) {
            case Op::Const: case Op::Var: case Op::VarY:
            case Op::VarYp: case Op::VarZ: case Op::VarU:
            case Op::Param:
                return f;
            case Op::Add: { Id x = rec(fn.a), y = rec(fn.b);
                            return changed ? add(x, y) : f; }
            case Op::Sub: { Id x = rec(fn.a), y = rec(fn.b);
                            return changed ? sub(x, y) : f; }
            case Op::Mul: { Id x = rec(fn.a), y = rec(fn.b);
                            return changed ? mul(x, y) : f; }
            case Op::Div: { Id x = rec(fn.a), y = rec(fn.b);
                            return changed ? dv(x, y) : f; }
            case Op::Pow: { Id x = rec(fn.a), y = rec(fn.b);
                            return changed ? mk(Op::Pow, x, y) : f; }
            case Op::Hypot: { Id x = rec(fn.a), y = rec(fn.b);
                              return changed ? mk(Op::Hypot, x, y) : f; }
            case Op::Atan2: { Id x = rec(fn.a), y = rec(fn.b);
                              return changed ? mk(Op::Atan2, x, y) : f; }
            case Op::Max: { Id x = rec(fn.a), y = rec(fn.b);
                            return changed ? mk(Op::Max, x, y) : f; }
            case Op::Min: { Id x = rec(fn.a), y = rec(fn.b);
                            return changed ? mk(Op::Min, x, y) : f; }
            case Op::PowI: { Id x = rec(fn.a);
                             return changed ? ipw(x, fn.n) : f; }
            case Op::Pw: { Id x = rec(fn.a), y = rec(fn.b),
                               z = rec(fn.c);
                           return changed ? piecewiseNode(x, y, z) : f; }
            case Op::Int: { Id x = rec(fn.a), y = rec(fn.b),
                                z = rec(fn.c);
                            return changed ? mk(Op::Int, x, y, z, fn.n) : f; }
            case Op::CDilog: { Id x = rec(fn.a), y = rec(fn.b);
                               return changed ? cdilogNode(x, y, fn.v == 2.0L ? 2 : 1) : f; }
            case Op::CGammaInc: { Id x = rec(fn.a), y = rec(fn.b);
                                  return changed ? cgammaincNode(x, y, static_cast<int>(fn.v)) : f; }
            case Op::Hyp2F1: { Id x = rec(fn.a), y = rec(fn.b);
                               return changed ? hypNode(hypParams[static_cast<std::size_t>(fn.n)], x, y, fn.v == 2.0L ? 2 : 1) : f; }
            case Op::AppellF1: { Id x = rec(fn.a), y = rec(fn.b);
                                 return changed ? appellNode(appellParams[static_cast<std::size_t>(fn.n)], x, y) : f; }
            case Op::SHyp2F1: { const auto p = symHypParams[static_cast<std::size_t>(fn.n)];
                                Id x = rec(fn.a);
                                return changed ? shypNode(p[0], p[1], p[2], x) : f; }
            case Op::SBessel: { Id x = rec(fn.a);
                                return changed ? sbesselNode(static_cast<int>(fn.v), symBesselParams[static_cast<std::size_t>(fn.n)], x) : f; }
            case Op::SHyp1F1: { const auto p = symHyp1Params[static_cast<std::size_t>(fn.n)];
                                Id x = rec(fn.a);
                                return changed ? shyp1Node(p[0], p[1], x) : f; }
            case Op::SCHyp2F1: { const auto p = symCHypParams[static_cast<std::size_t>(fn.n)];
                                 Id x = rec(fn.a), y = rec(fn.b);
                                 return changed ? schypNode(p, x, y, fn.v == 2.0L ? 2 : 1) : f; }
            default: { Id x = rec(fn.a);
                       return changed ? mk(fn.op, x) : f; }
        }
    };
    const Id tr = rw(i, 0);
    if (!changed) return NIL;
    // x^m*asinh/acosh closes on the parametric side
    // (antiderParamFallback, as in integral()), not in antider()
    // itself, so try both on the transformed integrand.  The
    // +const in the normalisation leaves products like
    // x*(-asinh(x/2)+ln 2) undistributed, which neither side
    // splits, so expand the transformed tree into a sum of
    // product terms (capped) and integrate term by term.
    std::function<bool(Id, std::vector<Id>&, int)> split =
        [&](Id f, std::vector<Id>& out, int d) -> bool {
        if (d > 24 || out.size() > 16) return false;
        const Node fn = t[f];
        if (fn.op == Op::Add)
            return split(fn.a, out, d + 1) && split(fn.b, out, d + 1);
        if (fn.op == Op::Sub) {
            if (!split(fn.a, out, d + 1)) return false;
            std::vector<Id> rhs;
            if (!split(fn.b, rhs, d + 1)) return false;
            for (Id r : rhs) out.push_back(ng(r));
            return out.size() <= 16;
        }
        if (fn.op == Op::Neg) {
            std::vector<Id> sub2;
            if (!split(fn.a, sub2, d + 1)) return false;
            for (Id r : sub2) out.push_back(ng(r));
            return out.size() <= 16;
        }
        if (fn.op == Op::Mul) {
            std::vector<Id> left, right;
            if (!split(fn.a, left, d + 1) ||
                !split(fn.b, right, d + 1))
                return false;
            if (left.size() * right.size() > 16) return false;
            for (Id l : left)
                for (Id r : right) out.push_back(mul(l, r));
            return true;
        }
        out.push_back(f);
        return true;
    };
    std::vector<Id> terms;
    if (!split(tr, terms, 0) || terms.empty()) return NIL;
    Id F = NIL;
    for (Id term : terms) {
        // Peel an overall sign (possibly buried in a product
        // factor): x*(-asinh(x/2)) matches no rule, -x*asinh(x/2)
        // does.
        bool neg = false;
        std::function<Id(Id)> peel = [&](Id f) -> Id {
            const Node fn = t[f];
            if (fn.op == Op::Neg) { neg = !neg; return peel(fn.a); }
            if (fn.op == Op::Mul) {
                const Id l = peel(fn.a), r = peel(fn.b);
                return mul(l, r);
            }
            return f;
        };
        term = peel(term);
        Id g = antider(term, depth + 1);
        if (g == NIL && !antiderBudgetHit)
            g = antiderParamFallback(term);
        if (g == NIL) return NIL;
        if (neg) g = ng(g);
        F = (F == NIL) ? g : add(F, g);
    }
    if (F == NIL) return NIL;
    const Id dF = diff(F);
    int good = 0;
    for (long double x : {0.37L, 1.13L, 1.97L, 2.71L, -0.83L,
                          -1.61L, 3.43L}) {
        const long double fv = evalAtL(i, x);
        if (!std::isfinite(static_cast<double>(fv))) continue;
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(dvv))) return NIL;
        if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
            return NIL;
        ++good;
    }
    return good >= 3 ? F : NIL;
}

// Round 540 (cheap step, block 1 leftovers): two late rewrites on
// NIL only, so no lean form is shadowed.
// (a) Half-integer powers u^(k/2), k odd, |k| <= 41, u depending
//     on x, normalised to sqrt spelling: u^m*sqrt(u) (k = 2m+1 > 0)
//     or 1/(u^m*sqrt(u)) (k < 0).  Several rules recognise sqrt(u)
//     but not u^0.5 (e.g. the conjugate denominator
//     1/(sqrt(x)-sqrt(x-1)) closes, 1/(x^(1/2)-(x-1)^(1/2)) did
//     not).  Same real domain: both spellings need u >= 0 (u > 0
//     when k < 0).  The transformed tree has no half-integer Pow,
//     so the recursive antider call cannot loop back here.
// (b) Distribution of a sum over a common denominator/factor:
//     (t1+...+tn)/D or (t1+...+tn)*D, 2 <= n <= 8, integrated
//     term by term; every term must close.  This is the textbook
//     split behind e.g. (sqrt(x)sqrt(1+x)+sqrt(x)sqrt(2+x)+
//     sqrt(1+x)sqrt(2+x))/(2 sqrt(x)sqrt(1+x)sqrt(2+x))
//     = (1/2)(1/sqrt(2+x)+1/sqrt(1+x)+1/sqrt(x)) and
//     ((x-1)^(3/2)+(x+1)^(3/2))/((x+1)^(3/2)(x-1)^(3/2)).
// Sampled derivative gate against the original integrand for (b);
// (a) re-dispatches and its result is gated the same way.
// Refuses parameters and free y/z/u; depth guard as in round 539.
template <typename TT> inline Id Engine::sqrtSpellDistAntiderT(Id i, int depth, bool top) {
    // Top-level only: inside another rule's recursion this fired
    // on transformed pieces and shadowed leaner forms (Timofeev
    // #259 B->C, #664 A->B measured without the gate).
    if (!top || hasParam(i) || hasFreeYZ(i)) return NIL;
    {
        std::function<int(Id, int)> dep = [&](Id f, int d) -> int {
            if (d > 16) return d;
            const Node fn = t[f];
            int r = d;
            if (fn.op != Op::Const && fn.op != Op::Var &&
                fn.op != Op::Param)
                r = std::max(r, dep(fn.a, d + 1));
            if (fn.op == Op::Add || fn.op == Op::Sub ||
                fn.op == Op::Mul || fn.op == Op::Div ||
                fn.op == Op::Pow || fn.op == Op::Atan2 ||
                fn.op == Op::Hypot || fn.op == Op::Max ||
                fn.op == Op::Min || fn.op == Op::Hyp2F1 ||
                fn.op == Op::CDilog || fn.op == Op::CGammaInc ||
                fn.op == Op::AppellF1 || fn.op == Op::SCHyp2F1 ||
                fn.op == Op::Pw || fn.op == Op::Int)
                r = std::max(r, dep(fn.b, d + 1));
            if (fn.op == Op::Pw || fn.op == Op::Int)
                r = std::max(r, dep(fn.c, d + 1));
            return r;
        };
        if (dep(i, 0) > 16) return NIL;
    }
    auto gate = [&](Id F) -> Id {
        if (F == NIL) return NIL;
        const Id dF = diff(F);
        int good = 0;
        for (long double x : {0.37L, 1.13L, 1.97L, 2.71L, -0.83L,
                              -1.61L, 3.43L, 0.11L}) {
            const long double fv = evalAtL(i, x);
            if (!std::isfinite(static_cast<double>(fv))) continue;
            const long double dvv = evalAtL(dF, x);
            if (!std::isfinite(static_cast<double>(dvv))) return NIL;
            if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
                return NIL;
            ++good;
        }
        return good >= 3 ? F : NIL;
    };
    // (a) half-integer Pow -> sqrt spelling, anywhere.
    bool changed = false;
    std::function<Id(Id, int)> rw = [&](Id f, int d) -> Id {
        if (d > 40) return f;
        const Node fn = t[f];
        if (fn.op == Op::Pow && t[fn.a].hasX && !t[fn.b].hasX &&
            !hasParam(fn.b)) {
            const long double c = evalAtL(fn.b, 0.37L);
            const long double k2 = 2.0L * c;
            const long long k = llround(k2);
            if (fabsl(k2 - static_cast<long double>(k)) < 1.0e-12L &&
                (k % 2 != 0) && k >= -41 && k <= 41) {
                changed = true;
                const Id u = rw(fn.a, d + 1);
                const Id sq = mk(Op::Sqrt, u);
                const long long m = (k > 0 ? k - 1 : -k - 1) / 2;
                Id core = (m == 0) ? sq : mul(ipw(u, static_cast<int>(m)), sq);
                return k > 0 ? core : dv(cst(1.0L), core);
            }
        }
        auto rec = [&](Id ch) { return rw(ch, d + 1); };
        switch (fn.op) {
            case Op::Const: case Op::Var: case Op::VarY:
            case Op::VarYp: case Op::VarZ: case Op::VarU:
            case Op::Param:
                return f;
            case Op::Add: { Id x = rec(fn.a), y = rec(fn.b);
                            return changed ? add(x, y) : f; }
            case Op::Sub: { Id x = rec(fn.a), y = rec(fn.b);
                            return changed ? sub(x, y) : f; }
            case Op::Mul: { Id x = rec(fn.a), y = rec(fn.b);
                            return changed ? mul(x, y) : f; }
            case Op::Div: { Id x = rec(fn.a), y = rec(fn.b);
                            return changed ? dv(x, y) : f; }
            case Op::Pow: { Id x = rec(fn.a), y = rec(fn.b);
                            return changed ? mk(Op::Pow, x, y) : f; }
            case Op::Hypot: { Id x = rec(fn.a), y = rec(fn.b);
                              return changed ? mk(Op::Hypot, x, y) : f; }
            case Op::Atan2: { Id x = rec(fn.a), y = rec(fn.b);
                              return changed ? mk(Op::Atan2, x, y) : f; }
            case Op::Max: { Id x = rec(fn.a), y = rec(fn.b);
                            return changed ? mk(Op::Max, x, y) : f; }
            case Op::Min: { Id x = rec(fn.a), y = rec(fn.b);
                            return changed ? mk(Op::Min, x, y) : f; }
            case Op::PowI: { Id x = rec(fn.a);
                             return changed ? ipw(x, fn.n) : f; }
            case Op::Pw: { Id x = rec(fn.a), y = rec(fn.b),
                               z = rec(fn.c);
                           return changed ? piecewiseNode(x, y, z) : f; }
            case Op::Int: { Id x = rec(fn.a), y = rec(fn.b),
                                z = rec(fn.c);
                            return changed ? mk(Op::Int, x, y, z, fn.n) : f; }
            case Op::CDilog: { Id x = rec(fn.a), y = rec(fn.b);
                               return changed ? cdilogNode(x, y, fn.v == 2.0L ? 2 : 1) : f; }
            case Op::CGammaInc: { Id x = rec(fn.a), y = rec(fn.b);
                                  return changed ? cgammaincNode(x, y, static_cast<int>(fn.v)) : f; }
            case Op::Hyp2F1: { Id x = rec(fn.a), y = rec(fn.b);
                               return changed ? hypNode(hypParams[static_cast<std::size_t>(fn.n)], x, y, fn.v == 2.0L ? 2 : 1) : f; }
            case Op::AppellF1: { Id x = rec(fn.a), y = rec(fn.b);
                                 return changed ? appellNode(appellParams[static_cast<std::size_t>(fn.n)], x, y) : f; }
            case Op::SHyp2F1: { const auto p = symHypParams[static_cast<std::size_t>(fn.n)];
                                Id x = rec(fn.a);
                                return changed ? shypNode(p[0], p[1], p[2], x) : f; }
            case Op::SBessel: { Id x = rec(fn.a);
                                return changed ? sbesselNode(static_cast<int>(fn.v), symBesselParams[static_cast<std::size_t>(fn.n)], x) : f; }
            case Op::SHyp1F1: { const auto p = symHyp1Params[static_cast<std::size_t>(fn.n)];
                                Id x = rec(fn.a);
                                return changed ? shyp1Node(p[0], p[1], x) : f; }
            case Op::SCHyp2F1: { const auto p = symCHypParams[static_cast<std::size_t>(fn.n)];
                                 Id x = rec(fn.a), y = rec(fn.b);
                                 return changed ? schypNode(p, x, y, fn.v == 2.0L ? 2 : 1) : f; }
            default: { Id x = rec(fn.a);
                       return changed ? mk(fn.op, x) : f; }
        }
    };
    Id tr = rw(i, 0);
    if (changed && tr != i) {
        if (Id F = antider(tr, depth + 1); F != NIL)
            if (Id g = gate(F); g != NIL) return g;
        if (antiderBudgetHit) return NIL;
    } else {
        tr = i;
    }
    // (b) distribute a sum over a common denominator/factor.
    const Node tn = t[tr];
    Id sumSide = NIL, other = NIL;
    bool isDiv = false;
    if (tn.op == Op::Div) { sumSide = tn.a; other = tn.b; isDiv = true; }
    else if (tn.op == Op::Mul) {
        auto isSum = [&](Id f) {
            return t[f].op == Op::Add || t[f].op == Op::Sub;
        };
        if (isSum(tn.a) && !isSum(tn.b)) { sumSide = tn.a; other = tn.b; }
        else if (isSum(tn.b) && !isSum(tn.a)) { sumSide = tn.b; other = tn.a; }
    }
    if (sumSide == NIL) return NIL;
    std::vector<Id> terms;
    std::function<bool(Id, bool)> split = [&](Id f, bool neg) -> bool {
        const Node fn = t[f];
        if (fn.op == Op::Add)
            return split(fn.a, neg) && split(fn.b, neg);
        if (fn.op == Op::Sub)
            return split(fn.a, neg) && split(fn.b, !neg);
        if (fn.op == Op::Neg) return split(fn.a, !neg);
        terms.push_back(neg ? ng(f) : f);
        return terms.size() <= 8;
    };
    if (!split(sumSide, false) || terms.size() < 2) return NIL;
    Id F = NIL;
    for (Id term : terms) {
        if (antiderBudgetHit) return NIL;
        const Id piece = isDiv ? dv(term, other) : mul(term, other);
        Id g = antider(piece, depth + 1);
        if (g == NIL && !antiderBudgetHit)
            g = antiderParamFallback(piece);
        if (g == NIL) return NIL;
        F = (F == NIL) ? g : add(F, g);
    }
    return gate(F);
}

// Round 541 (cheap step): exp(c*atan(u)) times a polynomial over a
// half-integer power of 1+u^2, u = p*x+q affine (p != 0), c numeric:
//   f = P(u) * exp(c*atan(u)) / (1+u^2)^((2m+1)/2),
//   m in [1,4], deg P <= 2m-1.
// With u = tan(t) this is exp(c*t) times a trig polynomial
// (sin^k cos^(2m-1-k) terms), hence elementary; back-substituted
// ansatz F = exp(c*atan(u)) * S(u) / (1+u^2)^((2m-1)/2) with
// deg S <= 2m-1, where S solves the exact-derivative equation
//   (1+u^2) S' + (c - (2m-1) u) S = P(u)/p
// (the u^(2m) coefficient cancels identically).  Closes the Apostol
// pair exp(atan(x))/(1+x^2)^(3/2) and x*exp(atan(x))/(1+x^2)^(3/2)
// plus the 5/2, 7/2, 9/2 kin.  Spellings accepted: exp of an affine
// function of atan(u) (also const-base powers b^(affine atan(u)),
// b > 0, and integer/constant powers of the exp factor), the
// quadratic factor as any s*(1+u^2), s > 0, split across factors
// (e.g. (1+u^2)*sqrt(1+u^2) in the denominator), numerator any
// polynomial in x of degree <= 2m-1.  Late dispatch on NIL only
// (after lateSubst, before sqrtSpellDist so distributed pieces
// reach it), direct formula, no re-dispatch, so no loop and no
// lean form shadowed.  Domain/branch: all real x (1+u^2 > 0,
// atan principal), exactly the integrand's domain.  Sampled
// derivative gate against the original integrand; refuses
// parameters and free y/z/u; depth guard as in round 539.
template <typename TT> inline Id Engine::expAtanHalfPowAntiderT(Id i, int depth) {
    (void)depth;
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    {
        std::function<int(Id, int)> dep = [&](Id f, int d) -> int {
            if (d > 16) return d;
            const Node fn = t[f];
            int r = d;
            if (fn.op != Op::Const && fn.op != Op::Var &&
                fn.op != Op::Param)
                r = std::max(r, dep(fn.a, d + 1));
            if (fn.op == Op::Add || fn.op == Op::Sub ||
                fn.op == Op::Mul || fn.op == Op::Div ||
                fn.op == Op::Pow || fn.op == Op::Atan2 ||
                fn.op == Op::Hypot || fn.op == Op::Max ||
                fn.op == Op::Min || fn.op == Op::Hyp2F1 ||
                fn.op == Op::CDilog || fn.op == Op::CGammaInc ||
                fn.op == Op::AppellF1 || fn.op == Op::SCHyp2F1 ||
                fn.op == Op::Pw || fn.op == Op::Int)
                r = std::max(r, dep(fn.b, d + 1));
            if (fn.op == Op::Pw || fn.op == Op::Int)
                r = std::max(r, dep(fn.c, d + 1));
            return r;
        };
        if (dep(i, 0) > 16) return NIL;
    }
    // Flatten the product/quotient into signed factors.
    struct Fac { Id f; int sign; };
    std::vector<Fac> facs;
    std::function<bool(Id, int, int)> flat = [&](Id f, int sign, int d) -> bool {
        if (d > 24 || facs.size() > 12) return false;
        const Node fn = t[f];
        if (fn.op == Op::Mul)
            return flat(fn.a, sign, d + 1) && flat(fn.b, sign, d + 1);
        if (fn.op == Op::Div)
            return flat(fn.a, sign, d + 1) && flat(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) return flat(fn.a, -sign, d + 1);
        facs.push_back({f, sign});
        return facs.size() <= 12;
    };
    if (!flat(i, 1, 0) || facs.empty()) return NIL;
    // Parse an affine function of atan(u): coef*atan(p*x+q) + konst.
    struct AtanAffine {
        long double coef = 0, p = 0, q = 0, konst = 0;
        bool hasAtan = false;
    };
    std::function<bool(Id, AtanAffine&, int)> parseAA =
        [&](Id f, AtanAffine& out, int d) -> bool {
        if (d > 12) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            out.konst = evalAtL(f, 0.37L);
            return std::isfinite(static_cast<double>(out.konst));
        }
        if (fn.op == Op::Atan) {
            long double p, q;
            if (!linT<long double>(fn.a, p, q) || p == 0.0L)
                return false;
            out.coef = 1.0L; out.p = p; out.q = q; out.hasAtan = true;
            return true;
        }
        if (fn.op == Op::Neg) {
            if (!parseAA(fn.a, out, d + 1)) return false;
            out.coef = -out.coef; out.konst = -out.konst;
            return true;
        }
        if (fn.op == Op::Add || fn.op == Op::Sub) {
            AtanAffine A, B;
            if (!parseAA(fn.a, A, d + 1) || !parseAA(fn.b, B, d + 1))
                return false;
            const long double sgn = fn.op == Op::Add ? 1.0L : -1.0L;
            if (A.hasAtan && B.hasAtan &&
                (fabsl(A.p - B.p) > 1.0e-12L * std::max(1.0L, fabsl(A.p)) ||
                 fabsl(A.q - B.q) > 1.0e-12L * std::max(1.0L, fabsl(A.q))))
                return false;
            out.hasAtan = A.hasAtan || B.hasAtan;
            out.p = A.hasAtan ? A.p : B.p;
            out.q = A.hasAtan ? A.q : B.q;
            out.coef = A.coef + sgn * B.coef;
            out.konst = A.konst + sgn * B.konst;
            return true;
        }
        if (fn.op == Op::Mul || fn.op == Op::Div) {
            const Id num = fn.a, den = fn.b;
            if (!t[den].hasX && !hasParam(den)) {
                const long double k = evalAtL(den, 0.37L);
                if (k == 0.0L || !std::isfinite(static_cast<double>(k)))
                    return false;
                if (!parseAA(num, out, d + 1)) return false;
                const long double s = fn.op == Op::Mul ? k : 1.0L / k;
                out.coef *= s; out.konst *= s;
                return true;
            }
            if (fn.op == Op::Mul && !t[num].hasX && !hasParam(num)) {
                const long double k = evalAtL(num, 0.37L);
                if (!std::isfinite(static_cast<double>(k))) return false;
                if (!parseAA(den, out, d + 1)) return false;
                out.coef *= k; out.konst *= k;
                return true;
            }
            return false;
        }
        return false;
    };
    // First pass: the exp(c*atan(u)) factor(s).
    long double cf = 1.0L, C = 0.0L, slope = 0.0L, shift = 0.0L;
    bool haveExp = false;
    std::vector<Fac> rest;
    for (const Fac& fac : facs) {
        const Node fn = t[fac.f];
        long double mult = 0.0L;
        Id arg = NIL;
        bool isExp = false;
        if (fn.op == Op::Exp) {
            mult = static_cast<long double>(fac.sign);
            arg = fn.a; isExp = true;
        } else if (fn.op == Op::PowI && t[fn.a].op == Op::Exp) {
            mult = static_cast<long double>(fac.sign * fn.n);
            arg = t[fn.a].a; isExp = true;
        } else if (fn.op == Op::Pow && t[fn.a].op == Op::Exp &&
                   !t[fn.b].hasX && !hasParam(fn.b)) {
            mult = static_cast<long double>(fac.sign) *
                   evalAtL(fn.b, 0.37L);
            arg = t[fn.a].a; isExp = true;
        } else if (fn.op == Op::Pow && !t[fn.a].hasX &&
                   !hasParam(fn.a)) {
            const long double base = evalAtL(fn.a, 0.37L);
            if (base > 0.0L && std::isfinite(static_cast<double>(base))) {
                mult = static_cast<long double>(fac.sign) * logl(base);
                arg = fn.b; isExp = true;
            }
        }
        if (!isExp) { rest.push_back(fac); continue; }
        AtanAffine aa;
        if (!parseAA(arg, aa, 0) || !aa.hasAtan || aa.coef == 0.0L)
            return NIL;
        if (haveExp &&
            (fabsl(aa.p - slope) > 1.0e-12L * std::max(1.0L, fabsl(slope)) ||
             fabsl(aa.q - shift) > 1.0e-12L * std::max(1.0L, fabsl(shift))))
            return NIL;
        haveExp = true; slope = aa.p; shift = aa.q;
        C += mult * aa.coef;
        cf *= expl(mult * aa.konst);
        if (cf == 0.0L || !std::isfinite(static_cast<double>(cf)) ||
            !std::isfinite(static_cast<double>(C)))
            return NIL;
    }
    if (!haveExp) return NIL;
    // Second pass: quadratic (1+u^2) exponent + polynomial rest.
    long double qExp = 0.0L;
    Id rem = NIL;
    for (const Fac& fac : rest) {
        const Node fn = t[fac.f];
        if (!fn.hasX) {
            if (hasParam(fac.f)) return NIL;
            const long double v = evalAtL(fac.f, 0.37L);
            if (v == 0.0L || !std::isfinite(static_cast<double>(v)))
                return NIL;
            cf = fac.sign > 0 ? cf * v : cf / v;
            continue;
        }
        Id quad = fac.f;
        long double e = 1.0L;
        if (fn.op == Op::Sqrt) { quad = fn.a; e = 0.5L; }
        else if (fn.op == Op::Pow && !t[fn.b].hasX && !hasParam(fn.b)) {
            e = evalAtL(fn.b, 0.37L);
            if (t[fn.a].op == Op::Sqrt) { quad = t[fn.a].a; e *= 0.5L; }
            else quad = fn.a;
        } else if (fn.op == Op::PowI) {
            if (t[fn.a].op == Op::Sqrt) {
                quad = t[fn.a].a; e = 0.5L * fn.n;
            } else { quad = fn.a; e = static_cast<long double>(fn.n); }
        }
        std::vector<long double> pc;
        bool quadIsQ = false;
        long double s = 0.0L;
        if (polyCoefT<long double>(quad, pc)) {
            while (pc.size() > 1 && pc.back() == 0.0L) pc.pop_back();
            if (pc.size() == 3) {
                s = pc[2] / (slope * slope);
                const long double scale =
                    std::max({1.0L, fabsl(pc[2]), fabsl(pc[1]),
                              fabsl(pc[0])});
                if (s > 0.0L &&
                    fabsl(pc[1] - s * 2.0L * slope * shift) <=
                        1.0e-11L * scale &&
                    fabsl(pc[0] - s * (1.0L + shift * shift)) <=
                        1.0e-11L * scale)
                    quadIsQ = true;
            }
        }
        if (quadIsQ) {
            qExp += static_cast<long double>(fac.sign) * e;
            cf *= powl(s, static_cast<long double>(fac.sign) * e);
            if (cf == 0.0L || !std::isfinite(static_cast<double>(cf)))
                return NIL;
            continue;
        }
        if (fn.op == Op::Sqrt || fn.op == Op::Pow) return NIL;
        if (fac.sign < 0) return NIL;
        rem = (rem == NIL) ? fac.f : mul(rem, fac.f);
    }
    int m = -1;
    for (int mm = 1; mm <= 4; ++mm)
        if (fabsl(-qExp - (2.0L * mm + 1.0L) / 2.0L) < 1.0e-12L)
            m = mm;
    if (m < 0) return NIL;
    // Numerator polynomial in x, then converted to u = slope*x+shift.
    std::vector<long double> px{cf};
    if (rem != NIL) {
        std::vector<long double> rc;
        if (!polyCoefT<long double>(rem, rc) || rc.empty())
            return NIL;
        px.assign(rc.size(), 0.0L);
        for (std::size_t k = 0; k < rc.size(); ++k) px[k] = cf * rc[k];
    }
    while (px.size() > 1 && px.back() == 0.0L) px.pop_back();
    const int D = 2 * m - 1;
    if (static_cast<int>(px.size()) - 1 > D) return NIL;
    std::vector<long double> Pu(static_cast<std::size_t>(D) + 1, 0.0L);
    for (std::size_t k = 0; k < px.size(); ++k) {
        // px[k] * ((u-shift)/slope)^k
        long double comb = 1.0L;
        long double spow = 1.0L;
        for (int j = 0; j < static_cast<int>(k); ++j) spow *= slope;
        for (std::size_t j = 0; j <= k; ++j) {
            long double qpow = 1.0L;
            for (std::size_t r = 0; r < k - j; ++r) qpow *= -shift;
            Pu[j] += px[k] * comb * qpow / spow;
            comb = comb * static_cast<long double>(k - j) /
                   static_cast<long double>(j + 1);
        }
    }
    // Solve (1+u^2) S' + (C - D u) S = Pu/slope for S_0..S_D.
    const int N = D + 1;
    std::vector<std::vector<long double>> A(
        static_cast<std::size_t>(N),
        std::vector<long double>(static_cast<std::size_t>(N) + 1, 0.0L));
    for (int j = 0; j < N; ++j) {
        if (j + 1 < N) A[j][j + 1] += static_cast<long double>(j + 1);
        if (j >= 1) A[j][j - 1] += static_cast<long double>(j - 1 - D);
        A[j][j] += C;
        A[j][N] = Pu[static_cast<std::size_t>(j)] / slope;
    }
    for (int col = 0; col < N; ++col) {
        int piv = col;
        for (int r = col + 1; r < N; ++r)
            if (fabsl(A[r][col]) > fabsl(A[piv][col])) piv = r;
        if (fabsl(A[piv][col]) < 1.0e-300L) return NIL;
        if (piv != col) std::swap(A[piv], A[col]);
        for (int r = 0; r < N; ++r) {
            if (r == col) continue;
            const long double f = A[r][col] / A[col][col];
            if (f == 0.0L) continue;
            for (int cc = col; cc <= N; ++cc) A[r][cc] -= f * A[col][cc];
        }
    }
    std::vector<long double> S(static_cast<std::size_t>(N), 0.0L);
    for (int j = 0; j < N; ++j) {
        S[static_cast<std::size_t>(j)] = A[j][N] / A[j][j];
        if (!std::isfinite(static_cast<double>(S[static_cast<std::size_t>(j)])))
            return NIL;
    }
    const Id uId = add(mul(cst(slope), X), cst(shift));
    Id Spoly = cst(S[0]);
    for (int k = 1; k < N; ++k)
        if (S[static_cast<std::size_t>(k)] != 0.0L)
            Spoly = add(Spoly, mul(cst(S[static_cast<std::size_t>(k)]),
                                   ipw(uId, k)));
    const Id base = add(cst(1.0L), ipw(uId, 2));
    const Id denom = (m == 1)
        ? mk(Op::Sqrt, base)
        : mul(ipw(base, m - 1), mk(Op::Sqrt, base));
    const Id F = dv(mul(mk(Op::Exp, mul(cst(C), mk(Op::Atan, uId))),
                        Spoly),
                    denom);
    const Id dF = diff(F);
    int good = 0;
    for (long double x : {0.37L, 1.13L, 1.97L, 2.71L, -0.83L,
                          -1.61L, 3.43L, 0.11L}) {
        const long double fv = evalAtL(i, x);
        if (!std::isfinite(static_cast<double>(fv))) continue;
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(dvv))) return NIL;
        if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
            return NIL;
        ++good;
    }
    return good >= 3 ? F : NIL;
}

// Round 542 (cheap step): asin/acos of an affine u times ln of a
// proportional affine v = alpha*u (alpha != 0), with affine
// combinations on both sides:
//   f = C * (a1*T(u) + a0) * (l1*ln(v) + l0),
//   T = asin or acos, u = p*x+q (p != 0), v = r*x+s = alpha*u.
// Parts twice is elementary exactly in the proportional case: with
// w = sqrt(1-u^2), eps = +1 (asin) / -1 (acos),
//   int T(u)*ln(v) dx = [ T(u)*(u*ln(v)-u)
//       + eps*( w*ln|alpha| - (u^2/(1+w))*ln|u|
//               + ln(1+w) - 2*w ) ] / p,
// where the bracketed eps term is w*ln(v) - 2*w + atanh(w)
// rewritten via atanh(w) = ln(1+w) - ln|u| and
// w - 1 = -u^2/(1+w), so every term stays finite and well
// conditioned as u -> 0 (the atanh/log singularity cancels
// analytically instead of numerically).  The a0/l0 cross terms use
// int T(u) dx = (u*T(u) + eps*w)/p and
// int ln(v) dx = (v*ln(v) - v)/r.  Closes the Charlwood
// asin(x)*ln(x) plus affine/proportional kin (asin(2x)*ln(3x),
// asin(2x+1)*ln(4x+2), acos variants, (ln(v)+k) spellings).
// Non-proportional v (asin(x)*ln(x+1)) is refused: it needs a
// dilog/Clausen term.  Late dispatch on NIL only (after the round
// 541 rule, before sqrtSpellDist), direct formula, no re-dispatch,
// so no lean form is shadowed.  Domain/branch: |u| <= 1 and v > 0,
// exactly the integrand's domain (principal asin/acos).
// Sampled derivative gate at u-points inside the domain against
// the original integrand; refuses parameters, free y/z/u and deep
// trees, as in round 541.
template <typename TT> inline Id Engine::asinAcosLnPropAntiderT(Id i, int depth) {
    (void)depth;
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    {
        std::function<int(Id, int)> dep = [&](Id f, int d) -> int {
            if (d > 16) return d;
            const Node fn = t[f];
            int r = d;
            if (fn.op != Op::Const && fn.op != Op::Var &&
                fn.op != Op::Param)
                r = std::max(r, dep(fn.a, d + 1));
            if (fn.op == Op::Add || fn.op == Op::Sub ||
                fn.op == Op::Mul || fn.op == Op::Div ||
                fn.op == Op::Pow || fn.op == Op::Atan2 ||
                fn.op == Op::Hypot || fn.op == Op::Max ||
                fn.op == Op::Min || fn.op == Op::Hyp2F1 ||
                fn.op == Op::CDilog || fn.op == Op::CGammaInc ||
                fn.op == Op::AppellF1 || fn.op == Op::SCHyp2F1 ||
                fn.op == Op::Pw || fn.op == Op::Int)
                r = std::max(r, dep(fn.b, d + 1));
            if (fn.op == Op::Pw || fn.op == Op::Int)
                r = std::max(r, dep(fn.c, d + 1));
            return r;
        };
        if (dep(i, 0) > 16) return NIL;
    }
    // Flatten the product/quotient into signed factors.
    struct Fac { Id f; int sign; };
    std::vector<Fac> facs;
    std::function<bool(Id, int, int)> flat = [&](Id f, int sign, int d) -> bool {
        if (d > 24 || facs.size() > 12) return false;
        const Node fn = t[f];
        if (fn.op == Op::Mul)
            return flat(fn.a, sign, d + 1) && flat(fn.b, sign, d + 1);
        if (fn.op == Op::Div)
            return flat(fn.a, sign, d + 1) && flat(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) return flat(fn.a, -sign, d + 1);
        facs.push_back({f, sign});
        return facs.size() <= 12;
    };
    if (!flat(i, 1, 0) || facs.empty()) return NIL;
    // Parse an affine combination of one atom: coef*atom + konst,
    // atom = asin/acos(p*x+q) (kind 1/2) or ln(p*x+q) (kind 3);
    // kind 0 is a plain constant.
    struct Aff {
        int kind = 0;
        long double coef = 0, konst = 0, p = 0, q = 0;
    };
    std::function<bool(Id, Aff&, int)> parseAff =
        [&](Id f, Aff& out, int d) -> bool {
        if (d > 12) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            out.kind = 0;
            out.konst = evalAtL(f, 0.37L);
            return std::isfinite(static_cast<double>(out.konst));
        }
        if (fn.op == Op::Asin || fn.op == Op::Acos ||
            fn.op == Op::Ln) {
            long double p, q;
            if (!linT<long double>(fn.a, p, q)) return false;
            out.kind = fn.op == Op::Asin ? 1
                       : fn.op == Op::Acos ? 2 : 3;
            out.coef = 1.0L; out.p = p; out.q = q;
            return true;
        }
        if (fn.op == Op::Neg) {
            if (!parseAff(fn.a, out, d + 1)) return false;
            out.coef = -out.coef; out.konst = -out.konst;
            return true;
        }
        if (fn.op == Op::PowI && fn.n == 1)
            return parseAff(fn.a, out, d + 1);
        if (fn.op == Op::Add || fn.op == Op::Sub) {
            Aff A, B;
            if (!parseAff(fn.a, A, d + 1) ||
                !parseAff(fn.b, B, d + 1))
                return false;
            const long double sgn = fn.op == Op::Add ? 1.0L : -1.0L;
            if (A.kind != 0 && B.kind != 0 &&
                (A.kind != B.kind ||
                 fabsl(A.p - B.p) > 1.0e-12L * std::max(1.0L, fabsl(A.p)) ||
                 fabsl(A.q - B.q) > 1.0e-12L * std::max(1.0L, fabsl(A.q))))
                return false;
            out.kind = A.kind != 0 ? A.kind : B.kind;
            out.p = A.kind != 0 ? A.p : B.p;
            out.q = A.kind != 0 ? A.q : B.q;
            out.coef = A.coef + sgn * B.coef;
            out.konst = A.konst + sgn * B.konst;
            return true;
        }
        if (fn.op == Op::Mul || fn.op == Op::Div) {
            const Id num = fn.a, den = fn.b;
            if (!t[den].hasX && !hasParam(den)) {
                const long double k = evalAtL(den, 0.37L);
                if (k == 0.0L || !std::isfinite(static_cast<double>(k)))
                    return false;
                if (!parseAff(num, out, d + 1)) return false;
                const long double s = fn.op == Op::Mul ? k : 1.0L / k;
                out.coef *= s; out.konst *= s;
                return true;
            }
            if (fn.op == Op::Mul && !t[num].hasX && !hasParam(num)) {
                const long double k = evalAtL(num, 0.37L);
                if (!std::isfinite(static_cast<double>(k))) return false;
                if (!parseAff(den, out, d + 1)) return false;
                out.coef *= k; out.konst *= k;
                return true;
            }
            return false;
        }
        return false;
    };
    long double C = 1.0L;
    Aff trig, logf;
    bool haveTrig = false, haveLog = false;
    for (const Fac& fac : facs) {
        Aff a;
        if (!parseAff(fac.f, a, 0)) return NIL;
        if (a.kind == 0) {
            if (a.konst == 0.0L) return NIL;
            C = fac.sign > 0 ? C * a.konst : C / a.konst;
            if (C == 0.0L || !std::isfinite(static_cast<double>(C)))
                return NIL;
            continue;
        }
        if (fac.sign < 0) return NIL;  // 1/asin(u), 1/ln(v): refuse
        if (a.kind == 3) {
            if (haveLog) return NIL;
            haveLog = true; logf = a;
        } else {
            if (haveTrig) return NIL;
            haveTrig = true; trig = a;
        }
    }
    if (!haveTrig || !haveLog) return NIL;
    const long double p = trig.p, q = trig.q;
    const long double r = logf.p, s = logf.q;
    if (p == 0.0L || r == 0.0L || trig.coef == 0.0L ||
        logf.coef == 0.0L)
        return NIL;
    // Proportionality v = alpha*u, alpha = r/p.
    const long double alpha = r / p;
    const long double scale =
        std::max({1.0L, fabsl(p), fabsl(q), fabsl(r), fabsl(s)});
    if (fabsl(s - alpha * q) > 1.0e-11L * scale) return NIL;
    const long double eps = trig.kind == 1 ? 1.0L : -1.0L;
    const Id uId = add(mul(cst(p), X), cst(q));
    const Id vId = add(mul(cst(r), X), cst(s));
    const Id T = mk(trig.kind == 1 ? Op::Asin : Op::Acos, uId);
    const Id L = mk(Op::Ln, vId);
    const Id w = mk(Op::Sqrt, sub(cst(1.0L), mul(uId, uId)));
    const Id onePw = add(cst(1.0L), w);
    // eps*(w*ln|alpha| - (u^2/(1+w))*ln|u| + ln(1+w) - 2*w)
    const Id corr = mul(cst(eps),
        sub(add(sub(mul(w, cst(logl(fabsl(alpha)))),
                    mul(dv(mul(uId, uId), onePw),
                        mk(Op::Ln, mk(Op::Abs, uId)))),
                mk(Op::Ln, onePw)),
            mul(cst(2.0L), w)));
    const Id FTL = dv(add(mul(T, sub(mul(uId, L), uId)), corr),
                      cst(p));
    const Id FT = dv(add(mul(uId, T), mul(cst(eps), w)), cst(p));
    const Id FL = dv(sub(mul(vId, L), vId), cst(r));
    Id F = NIL;
    auto addTerm = [&](long double coef, Id term) {
        if (coef == 0.0L) return;
        const Id piece = mul(cst(coef), term);
        F = (F == NIL) ? piece : add(F, piece);
    };
    addTerm(C * trig.coef * logf.coef, FTL);
    addTerm(C * trig.coef * logf.konst, FT);
    addTerm(C * trig.konst * logf.coef, FL);
    addTerm(C * trig.konst * logf.konst, X);
    if (F == NIL) return NIL;
    const Id dF = diff(F);
    int good = 0;
    for (long double u : {-0.83L, -0.61L, -0.37L, -0.13L,
                          0.11L, 0.43L, 0.67L, 0.79L}) {
        if (alpha * u <= 0.0L) continue;  // outside v > 0
        const long double x = (u - q) / p;
        const long double fv = evalAtL(i, x);
        if (!std::isfinite(static_cast<double>(fv))) continue;
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(dvv))) return NIL;
        if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
            return NIL;
        ++good;
    }
    return good >= 3 ? F : NIL;
}

// Round 544 (cheap step): polynomial times exp(c*asin/acos(u))
// over sqrt(1-u^2), u = p*x+q affine (p != 0), c numeric != 0:
//   f = P(u) * exp(c*T(u)) / sqrt(1-u^2),  T = asin or acos,
//   deg P <= 8.
// With u = sin(t) (resp. cos(t)) this is exp(c*t) times a trig
// polynomial, hence elementary; back-substituted ansatz
//   F = exp(c*T(u)) * (A(u)*sqrt(1-u^2) + B(u)) / p,
// deg A <= deg P - 1, deg B <= deg P, where (eps = +1 asin,
// -1 acos) A and B solve the exact-derivative system
//   B' + eps*c*A = 0,
//   eps*c*B - u*A + (1-u^2)*A' = P(u)
// (the p from du/dx cancels the 1/p).  Closes the Charlwood
// x^3*exp(asin(x))/sqrt(1-x^2) plus affine-u, acos, constant-
// base and denominator-exp kin.  Spellings accepted: exp of an
// affine function of T(u) (also const-base powers b^(affine
// T(u)), b > 0, and integer/constant powers of the exp factor,
// exp factor in the denominator), the quadratic factor as any
// s*(1-u^2), s > 0, with total exponent -1/2 split across
// factors (sqrt in the denominator, (1-u^2)^(-1/2), ...),
// numerator any polynomial in x of degree <= 8.  Late dispatch
// on NIL only (after the round 542 rule, before sqrtSpellDist
// so distributed pieces reach it), direct formula, no
// re-dispatch, so no lean form is shadowed.  Domain/branch:
// |u| <= 1 with principal asin/acos, exactly the integrand's
// domain.  Sampled derivative gate at u-points inside the
// domain against the original integrand; refuses parameters,
// free y/z/u and deep trees, as in rounds 541/542.
template <typename TT> inline Id Engine::expAsinAcosPolyAntiderT(Id i, int depth) {
    (void)depth;
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    {
        std::function<int(Id, int)> dep = [&](Id f, int d) -> int {
            if (d > 16) return d;
            const Node fn = t[f];
            int r = d;
            if (fn.op != Op::Const && fn.op != Op::Var &&
                fn.op != Op::Param)
                r = std::max(r, dep(fn.a, d + 1));
            if (fn.op == Op::Add || fn.op == Op::Sub ||
                fn.op == Op::Mul || fn.op == Op::Div ||
                fn.op == Op::Pow || fn.op == Op::Atan2 ||
                fn.op == Op::Hypot || fn.op == Op::Max ||
                fn.op == Op::Min || fn.op == Op::Hyp2F1 ||
                fn.op == Op::CDilog || fn.op == Op::CGammaInc ||
                fn.op == Op::AppellF1 || fn.op == Op::SCHyp2F1 ||
                fn.op == Op::Pw || fn.op == Op::Int)
                r = std::max(r, dep(fn.b, d + 1));
            if (fn.op == Op::Pw || fn.op == Op::Int)
                r = std::max(r, dep(fn.c, d + 1));
            return r;
        };
        if (dep(i, 0) > 16) return NIL;
    }
    // Flatten the product/quotient into signed factors.
    struct Fac { Id f; int sign; };
    std::vector<Fac> facs;
    std::function<bool(Id, int, int)> flat = [&](Id f, int sign, int d) -> bool {
        if (d > 24 || facs.size() > 12) return false;
        const Node fn = t[f];
        if (fn.op == Op::Mul)
            return flat(fn.a, sign, d + 1) && flat(fn.b, sign, d + 1);
        if (fn.op == Op::Div)
            return flat(fn.a, sign, d + 1) && flat(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) return flat(fn.a, -sign, d + 1);
        facs.push_back({f, sign});
        return facs.size() <= 12;
    };
    if (!flat(i, 1, 0) || facs.empty()) return NIL;
    // Parse an affine function of asin/acos(u):
    // coef*T(p*x+q) + konst, kind 1 = asin, 2 = acos.
    struct TrigAffine {
        long double coef = 0, p = 0, q = 0, konst = 0;
        int kind = 0;
    };
    std::function<bool(Id, TrigAffine&, int)> parseTA =
        [&](Id f, TrigAffine& out, int d) -> bool {
        if (d > 12) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            out.konst = evalAtL(f, 0.37L);
            return std::isfinite(static_cast<double>(out.konst));
        }
        if (fn.op == Op::Asin || fn.op == Op::Acos) {
            long double p, q;
            if (!linT<long double>(fn.a, p, q) || p == 0.0L)
                return false;
            out.coef = 1.0L; out.p = p; out.q = q;
            out.kind = fn.op == Op::Asin ? 1 : 2;
            return true;
        }
        if (fn.op == Op::Neg) {
            if (!parseTA(fn.a, out, d + 1)) return false;
            out.coef = -out.coef; out.konst = -out.konst;
            return true;
        }
        if (fn.op == Op::Add || fn.op == Op::Sub) {
            TrigAffine A, B;
            if (!parseTA(fn.a, A, d + 1) || !parseTA(fn.b, B, d + 1))
                return false;
            const long double sgn = fn.op == Op::Add ? 1.0L : -1.0L;
            if (A.kind && B.kind &&
                (A.kind != B.kind ||
                 fabsl(A.p - B.p) > 1.0e-12L * std::max(1.0L, fabsl(A.p)) ||
                 fabsl(A.q - B.q) > 1.0e-12L * std::max(1.0L, fabsl(A.q))))
                return false;
            out.kind = A.kind ? A.kind : B.kind;
            out.p = A.kind ? A.p : B.p;
            out.q = A.kind ? A.q : B.q;
            out.coef = A.coef + sgn * B.coef;
            out.konst = A.konst + sgn * B.konst;
            return true;
        }
        if (fn.op == Op::Mul || fn.op == Op::Div) {
            const Id num = fn.a, den = fn.b;
            if (!t[den].hasX && !hasParam(den)) {
                const long double k = evalAtL(den, 0.37L);
                if (k == 0.0L || !std::isfinite(static_cast<double>(k)))
                    return false;
                if (!parseTA(num, out, d + 1)) return false;
                const long double s = fn.op == Op::Mul ? k : 1.0L / k;
                out.coef *= s; out.konst *= s;
                return true;
            }
            if (fn.op == Op::Mul && !t[num].hasX && !hasParam(num)) {
                const long double k = evalAtL(num, 0.37L);
                if (!std::isfinite(static_cast<double>(k))) return false;
                if (!parseTA(den, out, d + 1)) return false;
                out.coef *= k; out.konst *= k;
                return true;
            }
            return false;
        }
        return false;
    };
    // First pass: the exp(c*T(u)) factor(s).
    long double cf = 1.0L, C = 0.0L, slope = 0.0L, shift = 0.0L;
    int kind = 0;
    bool haveExp = false;
    std::vector<Fac> rest;
    for (const Fac& fac : facs) {
        const Node fn = t[fac.f];
        long double mult = 0.0L;
        Id arg = NIL;
        bool isExp = false;
        if (fn.op == Op::Exp) {
            mult = static_cast<long double>(fac.sign);
            arg = fn.a; isExp = true;
        } else if (fn.op == Op::PowI && t[fn.a].op == Op::Exp) {
            mult = static_cast<long double>(fac.sign * fn.n);
            arg = t[fn.a].a; isExp = true;
        } else if (fn.op == Op::Pow && t[fn.a].op == Op::Exp &&
                   !t[fn.b].hasX && !hasParam(fn.b)) {
            mult = static_cast<long double>(fac.sign) *
                   evalAtL(fn.b, 0.37L);
            arg = t[fn.a].a; isExp = true;
        } else if (fn.op == Op::Pow && !t[fn.a].hasX &&
                   !hasParam(fn.a)) {
            const long double base = evalAtL(fn.a, 0.37L);
            if (base > 0.0L && std::isfinite(static_cast<double>(base))) {
                mult = static_cast<long double>(fac.sign) * logl(base);
                arg = fn.b; isExp = true;
            }
        }
        if (!isExp) { rest.push_back(fac); continue; }
        TrigAffine ta;
        if (!parseTA(arg, ta, 0) || !ta.kind || ta.coef == 0.0L)
            return NIL;
        if (haveExp &&
            (ta.kind != kind ||
             fabsl(ta.p - slope) > 1.0e-12L * std::max(1.0L, fabsl(slope)) ||
             fabsl(ta.q - shift) > 1.0e-12L * std::max(1.0L, fabsl(shift))))
            return NIL;
        haveExp = true; kind = ta.kind; slope = ta.p; shift = ta.q;
        C += mult * ta.coef;
        cf *= expl(mult * ta.konst);
        if (cf == 0.0L || !std::isfinite(static_cast<double>(cf)) ||
            !std::isfinite(static_cast<double>(C)))
            return NIL;
    }
    if (!haveExp || C == 0.0L) return NIL;
    const long double eps = kind == 1 ? 1.0L : -1.0L;
    // Second pass: quadratic s*(1-u^2) exponent + polynomial rest.
    long double qExp = 0.0L;
    Id rem = NIL;
    for (const Fac& fac : rest) {
        const Node fn = t[fac.f];
        if (!fn.hasX) {
            if (hasParam(fac.f)) return NIL;
            const long double v = evalAtL(fac.f, 0.37L);
            if (v == 0.0L || !std::isfinite(static_cast<double>(v)))
                return NIL;
            cf = fac.sign > 0 ? cf * v : cf / v;
            continue;
        }
        Id quad = fac.f;
        long double e = 1.0L;
        if (fn.op == Op::Sqrt) { quad = fn.a; e = 0.5L; }
        else if (fn.op == Op::Pow && !t[fn.b].hasX && !hasParam(fn.b)) {
            e = evalAtL(fn.b, 0.37L);
            if (t[fn.a].op == Op::Sqrt) { quad = t[fn.a].a; e *= 0.5L; }
            else quad = fn.a;
        } else if (fn.op == Op::PowI) {
            if (t[fn.a].op == Op::Sqrt) {
                quad = t[fn.a].a; e = 0.5L * fn.n;
            } else { quad = fn.a; e = static_cast<long double>(fn.n); }
        }
        std::vector<long double> pc;
        bool quadIsQ = false;
        long double s = 0.0L;
        if (polyCoefT<long double>(quad, pc)) {
            while (pc.size() > 1 && pc.back() == 0.0L) pc.pop_back();
            if (pc.size() == 3) {
                // s*(1-(slope*x+shift)^2): pc[2] = -s*slope^2,
                // pc[1] = -2*s*slope*shift, pc[0] = s*(1-shift^2).
                s = -pc[2] / (slope * slope);
                const long double scale =
                    std::max({1.0L, fabsl(pc[2]), fabsl(pc[1]),
                              fabsl(pc[0])});
                if (s > 0.0L &&
                    fabsl(pc[1] + s * 2.0L * slope * shift) <=
                        1.0e-11L * scale &&
                    fabsl(pc[0] - s * (1.0L - shift * shift)) <=
                        1.0e-11L * scale)
                    quadIsQ = true;
            }
        }
        if (quadIsQ) {
            qExp += static_cast<long double>(fac.sign) * e;
            cf *= powl(s, static_cast<long double>(fac.sign) * e);
            if (cf == 0.0L || !std::isfinite(static_cast<double>(cf)))
                return NIL;
            continue;
        }
        if (fn.op == Op::Sqrt || fn.op == Op::Pow) return NIL;
        if (fac.sign < 0) return NIL;
        rem = (rem == NIL) ? fac.f : mul(rem, fac.f);
    }
    if (fabsl(qExp + 0.5L) > 1.0e-12L) return NIL;
    // Numerator polynomial in x, then converted to u.
    std::vector<long double> px{cf};
    if (rem != NIL) {
        std::vector<long double> rc;
        if (!polyCoefT<long double>(rem, rc) || rc.empty())
            return NIL;
        px.assign(rc.size(), 0.0L);
        for (std::size_t k = 0; k < rc.size(); ++k) px[k] = cf * rc[k];
    }
    while (px.size() > 1 && px.back() == 0.0L) px.pop_back();
    const int n = static_cast<int>(px.size()) - 1;
    if (n > 8) return NIL;
    std::vector<long double> Pu(static_cast<std::size_t>(n) + 1, 0.0L);
    for (std::size_t k = 0; k < px.size(); ++k) {
        // px[k] * ((u-shift)/slope)^k
        long double comb = 1.0L;
        long double spow = 1.0L;
        for (int j = 0; j < static_cast<int>(k); ++j) spow *= slope;
        for (std::size_t j = 0; j <= k; ++j) {
            long double qpow = 1.0L;
            for (std::size_t r = 0; r < k - j; ++r) qpow *= -shift;
            Pu[j] += px[k] * comb * qpow / spow;
            comb = comb * static_cast<long double>(k - j) /
                   static_cast<long double>(j + 1);
        }
    }
    // Solve for a_0..a_{n-1}, b_0..b_n (unknown index: a_k = k,
    // b_k = n + k).  Rows 0..n-1: (k+1) b_{k+1} + eps*C a_k = 0.
    // Rows n..2n: eps*C b_k + (k+1) a_{k+1} - k a_{k-1} = Pu[k]
    // (a_j read as 0 outside 0..n-1).
    const int N = 2 * n + 1;
    std::vector<std::vector<long double>> A(
        static_cast<std::size_t>(N),
        std::vector<long double>(static_cast<std::size_t>(N) + 1, 0.0L));
    for (int k = 0; k < n; ++k) {
        A[k][k] += eps * C;
        A[k][n + k + 1] += static_cast<long double>(k + 1);
    }
    for (int k = 0; k <= n; ++k) {
        std::vector<long double>& row = A[static_cast<std::size_t>(n + k)];
        row[static_cast<std::size_t>(n + k)] += eps * C;
        if (k + 1 < n) row[static_cast<std::size_t>(k + 1)] +=
            static_cast<long double>(k + 1);
        if (k >= 1) row[static_cast<std::size_t>(k - 1)] -=
            static_cast<long double>(k);
        row[static_cast<std::size_t>(N)] = Pu[static_cast<std::size_t>(k)];
    }
    for (int col = 0; col < N; ++col) {
        int piv = col;
        for (int r = col + 1; r < N; ++r)
            if (fabsl(A[r][col]) > fabsl(A[piv][col])) piv = r;
        if (fabsl(A[piv][col]) < 1.0e-300L) return NIL;
        if (piv != col) std::swap(A[piv], A[col]);
        for (int r = 0; r < N; ++r) {
            if (r == col) continue;
            const long double f = A[r][col] / A[col][col];
            if (f == 0.0L) continue;
            for (int cc = col; cc <= N; ++cc) A[r][cc] -= f * A[col][cc];
        }
    }
    std::vector<long double> sol(static_cast<std::size_t>(N), 0.0L);
    for (int j = 0; j < N; ++j) {
        sol[static_cast<std::size_t>(j)] = A[j][N] / A[j][j];
        if (!std::isfinite(static_cast<double>(sol[static_cast<std::size_t>(j)])))
            return NIL;
    }
    const Id uId = add(mul(cst(slope), X), cst(shift));
    const Id w = mk(Op::Sqrt, sub(cst(1.0L), mul(uId, uId)));
    Id inner = cst(sol[static_cast<std::size_t>(n)]);  // b_0
    for (int k = 1; k <= n; ++k)
        if (sol[static_cast<std::size_t>(n + k)] != 0.0L)
            inner = add(inner, mul(cst(sol[static_cast<std::size_t>(n + k)]),
                                   ipw(uId, k)));
    Id Apoly = NIL;
    for (int k = 0; k < n; ++k) {
        if (sol[static_cast<std::size_t>(k)] == 0.0L) continue;
        const Id term = (k == 0)
            ? cst(sol[0])
            : mul(cst(sol[static_cast<std::size_t>(k)]), ipw(uId, k));
        Apoly = (Apoly == NIL) ? term : add(Apoly, term);
    }
    if (Apoly != NIL) inner = add(inner, mul(Apoly, w));
    const Id F = mul(cst(1.0L / slope),
                     mul(mk(Op::Exp, mul(cst(C),
                                         mk(kind == 1 ? Op::Asin : Op::Acos,
                                            uId))),
                         inner));
    const Id dF = diff(F);
    int good = 0;
    for (long double u : {-0.83L, -0.61L, -0.37L, -0.13L,
                          0.11L, 0.43L, 0.67L, 0.79L}) {
        const long double x = (u - shift) / slope;
        const long double fv = evalAtL(i, x);
        if (!std::isfinite(static_cast<double>(fv))) continue;
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(dvv))) return NIL;
        if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
            return NIL;
        ++good;
    }
    return good >= 3 ? F : NIL;
}

// Round 545 (cheap step): inverse-trig factor times a polynomial
// over a half-integer power of the matching quadratic, u = p*x+q
// affine (p != 0), deg P <= 8, in the two elementary parity
// classes left open by Charlwood:
//   A: f = (a1*T(u)+a0) * P(u) / (1+u^2)^(3/2), T = asin/acos,
//      P even (target asin(x)/(1+x^2)^(3/2));
//   B: f = (a1*atan(u)+a0) * P(u) / sqrt(1-u^2), P odd
//      (target x*atan(x)/sqrt(1-x^2)).
// Parts once: A with v = Q(u)/sqrt(1+u^2), Q'(1+u^2)-u*Q = P,
// leaves -eps*a1*Q/sqrt(1-u^4) (eps = +1 asin, -1 acos), which
// for Q odd is W(u^2)*sqrt(1-u^4) + c*asin(u^2) differentiated;
// B with v = S(u)*sqrt(1-u^2), S'(1-u^2)-u*S = P, leaves
// -a1*S*sqrt(1-u^2)/(1+u^2), absorbed by R(u)*sqrt(1-u^2) +
// c*asin(u) + d*atan(sqrt(2)*u/sqrt(1-u^2)) +
// e*atanh(sqrt(1-u^2)/sqrt(2)).  All coefficients come from one
// exact polynomial-identity linear system per family (free
// variables set to 0, inconsistency refuses), so the parity
// classes are enforced by the algebra, not hard-coded: odd P in
// A (elliptic remainder) and even P in B refuse.  Spellings:
// affine function of T(u) as one factor, quadratic factor any
// s*(1+-u^2), s > 0, with total exponent -3/2 (A) resp. -1/2
// (B) split across factors, numerator any polynomial in x of
// degree <= 8.  Late dispatch on NIL only (after the round 544
// rule, before sqrtSpellDist so distributed pieces reach it),
// direct formula, no re-dispatch, so no lean form is shadowed.
// Domain/branch: |u| <= 1 with principal asin/acos (A) resp.
// |u| < 1 (B, sqrt denominator), exactly the integrand's
// domain; asin(u^2) and atanh(sqrt(1-u^2)/sqrt(2)) are finite
// and principal there.  Sampled derivative gate at u-points
// inside the domain against the original integrand; refuses
// parameters, free y/z/u and deep trees, as in rounds 541-544.
template <typename TT> inline Id Engine::invTrigHalfQuadAntiderT(Id i, int depth) {
    (void)depth;
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    {
        std::function<int(Id, int)> dep = [&](Id f, int d) -> int {
            if (d > 16) return d;
            const Node fn = t[f];
            int r = d;
            if (fn.op != Op::Const && fn.op != Op::Var &&
                fn.op != Op::Param)
                r = std::max(r, dep(fn.a, d + 1));
            if (fn.op == Op::Add || fn.op == Op::Sub ||
                fn.op == Op::Mul || fn.op == Op::Div ||
                fn.op == Op::Pow || fn.op == Op::Atan2 ||
                fn.op == Op::Hypot || fn.op == Op::Max ||
                fn.op == Op::Min || fn.op == Op::Hyp2F1 ||
                fn.op == Op::CDilog || fn.op == Op::CGammaInc ||
                fn.op == Op::AppellF1 || fn.op == Op::SCHyp2F1 ||
                fn.op == Op::Pw || fn.op == Op::Int)
                r = std::max(r, dep(fn.b, d + 1));
            if (fn.op == Op::Pw || fn.op == Op::Int)
                r = std::max(r, dep(fn.c, d + 1));
            return r;
        };
        if (dep(i, 0) > 16) return NIL;
    }
    struct Fac { Id f; int sign; };
    std::vector<Fac> facs;
    std::function<bool(Id, int, int)> flat = [&](Id f, int sign, int d) -> bool {
        if (d > 24 || facs.size() > 12) return false;
        const Node fn = t[f];
        if (fn.op == Op::Mul)
            return flat(fn.a, sign, d + 1) && flat(fn.b, sign, d + 1);
        if (fn.op == Op::Div)
            return flat(fn.a, sign, d + 1) && flat(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) return flat(fn.a, -sign, d + 1);
        facs.push_back({f, sign});
        return facs.size() <= 12;
    };
    if (!flat(i, 1, 0) || facs.empty()) return NIL;
    // Affine function of T(u): coef*T(p*x+q) + konst,
    // kind 1 = asin, 2 = acos, 3 = atan.
    struct TrigAffine {
        long double coef = 0, p = 0, q = 0, konst = 0;
        int kind = 0;
    };
    std::function<bool(Id, TrigAffine&, int)> parseTA =
        [&](Id f, TrigAffine& out, int d) -> bool {
        if (d > 12) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            out.konst = evalAtL(f, 0.37L);
            return std::isfinite(static_cast<double>(out.konst));
        }
        if (fn.op == Op::Asin || fn.op == Op::Acos ||
            fn.op == Op::Atan) {
            long double p, q;
            if (!linT<long double>(fn.a, p, q) || p == 0.0L)
                return false;
            out.coef = 1.0L; out.p = p; out.q = q;
            out.kind = fn.op == Op::Asin ? 1
                       : fn.op == Op::Acos ? 2 : 3;
            return true;
        }
        if (fn.op == Op::Neg) {
            if (!parseTA(fn.a, out, d + 1)) return false;
            out.coef = -out.coef; out.konst = -out.konst;
            return true;
        }
        if (fn.op == Op::Add || fn.op == Op::Sub) {
            TrigAffine A, B;
            if (!parseTA(fn.a, A, d + 1) || !parseTA(fn.b, B, d + 1))
                return false;
            const long double sgn = fn.op == Op::Add ? 1.0L : -1.0L;
            if (A.kind && B.kind &&
                (A.kind != B.kind ||
                 fabsl(A.p - B.p) > 1.0e-12L * std::max(1.0L, fabsl(A.p)) ||
                 fabsl(A.q - B.q) > 1.0e-12L * std::max(1.0L, fabsl(A.q))))
                return false;
            out.kind = A.kind ? A.kind : B.kind;
            out.p = A.kind ? A.p : B.p;
            out.q = A.kind ? A.q : B.q;
            out.coef = A.coef + sgn * B.coef;
            out.konst = A.konst + sgn * B.konst;
            return true;
        }
        if (fn.op == Op::Mul || fn.op == Op::Div) {
            const Id num = fn.a, den = fn.b;
            if (!t[den].hasX && !hasParam(den)) {
                const long double k = evalAtL(den, 0.37L);
                if (k == 0.0L || !std::isfinite(static_cast<double>(k)))
                    return false;
                if (!parseTA(num, out, d + 1)) return false;
                const long double s = fn.op == Op::Mul ? k : 1.0L / k;
                out.coef *= s; out.konst *= s;
                return true;
            }
            if (fn.op == Op::Mul && !t[num].hasX && !hasParam(num)) {
                const long double k = evalAtL(num, 0.37L);
                if (!std::isfinite(static_cast<double>(k))) return false;
                if (!parseTA(den, out, d + 1)) return false;
                out.coef *= k; out.konst *= k;
                return true;
            }
            return false;
        }
        return false;
    };
    // First pass: exactly one inverse-trig factor.
    TrigAffine trig;
    bool haveTrig = false;
    std::vector<Fac> rest;
    for (const Fac& fac : facs) {
        TrigAffine ta;
        if (t[fac.f].hasX && parseTA(fac.f, ta, 0) && ta.kind) {
            if (haveTrig || fac.sign < 0 || ta.coef == 0.0L)
                return NIL;
            haveTrig = true; trig = ta;
            continue;
        }
        rest.push_back(fac);
    }
    if (!haveTrig) return NIL;
    const long double slope = trig.p, shift = trig.q;
    const bool famA = trig.kind != 3;
    const long double eps = trig.kind == 2 ? -1.0L : 1.0L;
    // Second pass: quadratic exponent + polynomial rest.
    long double cf = 1.0L, qExp = 0.0L;
    Id rem = NIL;
    for (const Fac& fac : rest) {
        const Node fn = t[fac.f];
        if (!fn.hasX) {
            if (hasParam(fac.f)) return NIL;
            const long double v = evalAtL(fac.f, 0.37L);
            if (v == 0.0L || !std::isfinite(static_cast<double>(v)))
                return NIL;
            cf = fac.sign > 0 ? cf * v : cf / v;
            continue;
        }
        Id quad = fac.f;
        long double e = 1.0L;
        if (fn.op == Op::Sqrt) { quad = fn.a; e = 0.5L; }
        else if (fn.op == Op::Pow && !t[fn.b].hasX && !hasParam(fn.b)) {
            e = evalAtL(fn.b, 0.37L);
            if (t[fn.a].op == Op::Sqrt) { quad = t[fn.a].a; e *= 0.5L; }
            else quad = fn.a;
        } else if (fn.op == Op::PowI) {
            if (t[fn.a].op == Op::Sqrt) {
                quad = t[fn.a].a; e = 0.5L * fn.n;
            } else { quad = fn.a; e = static_cast<long double>(fn.n); }
        }
        std::vector<long double> pc;
        bool quadIsQ = false;
        long double s = 0.0L;
        if (polyCoefT<long double>(quad, pc)) {
            while (pc.size() > 1 && pc.back() == 0.0L) pc.pop_back();
            if (pc.size() == 3) {
                // A: s*(1+(slope*x+shift)^2); B: s*(1-(...)^2).
                s = (famA ? pc[2] : -pc[2]) / (slope * slope);
                const long double sg = famA ? 1.0L : -1.0L;
                const long double scale =
                    std::max({1.0L, fabsl(pc[2]), fabsl(pc[1]),
                              fabsl(pc[0])});
                if (s > 0.0L &&
                    fabsl(pc[1] - sg * s * 2.0L * slope * shift) <=
                        1.0e-11L * scale &&
                    fabsl(pc[0] - s * (1.0L + sg * shift * shift)) <=
                        1.0e-11L * scale)
                    quadIsQ = true;
            }
        }
        if (quadIsQ) {
            qExp += static_cast<long double>(fac.sign) * e;
            cf *= powl(s, static_cast<long double>(fac.sign) * e);
            if (cf == 0.0L || !std::isfinite(static_cast<double>(cf)))
                return NIL;
            continue;
        }
        if (fac.sign < 0) return NIL;
        rem = (rem == NIL) ? fac.f : mul(rem, fac.f);
    }
    if (fabsl(qExp - (famA ? -1.5L : -0.5L)) > 1.0e-12L) return NIL;
    // Numerator polynomial in x, converted to u (cf folded in).
    std::vector<long double> px{cf};
    if (rem != NIL) {
        std::vector<long double> rc;
        if (!polyCoefT<long double>(rem, rc) || rc.empty())
            return NIL;
        px.assign(rc.size(), 0.0L);
        for (std::size_t k = 0; k < rc.size(); ++k) px[k] = cf * rc[k];
    }
    while (px.size() > 1 && px.back() == 0.0L) px.pop_back();
    const int n = static_cast<int>(px.size()) - 1;
    if (n > 8) return NIL;
    std::vector<long double> Pu(static_cast<std::size_t>(n) + 1, 0.0L);
    for (std::size_t k = 0; k < px.size(); ++k) {
        long double comb = 1.0L, spow = 1.0L;
        for (int j = 0; j < static_cast<int>(k); ++j) spow *= slope;
        for (std::size_t j = 0; j <= k; ++j) {
            long double qpow = 1.0L;
            for (std::size_t r = 0; r < k - j; ++r) qpow *= -shift;
            Pu[j] += px[k] * comb * qpow / spow;
            comb = comb * static_cast<long double>(k - j) /
                   static_cast<long double>(j + 1);
        }
    }
    auto pcoef = [&](int k) -> long double {
        return (k >= 0 && k <= n) ? Pu[static_cast<std::size_t>(k)] : 0.0L;
    };
    // Unknown layout and polynomial-identity rows (augmented).
    // A: Q[0..n+1], W[0..m], c.  B: S[0..n], R[0..n], c, d, e.
    const int m = n / 2 + 1;
    const int nMain = famA ? n + 2 : n + 1;
    const int nRest = famA ? m + 1 : n + 1;
    const int nExtra = famA ? 1 : 3;
    const int N = nMain + nRest + nExtra;
    std::vector<std::vector<long double>> rows;
    auto newRow = [&]() -> std::vector<long double>& {
        rows.emplace_back(static_cast<std::size_t>(N) + 1, 0.0L);
        return rows.back();
    };
    if (famA) {
        // (k+1) q_{k+1} + (k-2) q_{k-1} = Pu[k]
        for (int k = 0; k <= n + 2; ++k) {
            std::vector<long double>& row = newRow();
            if (k + 1 <= n + 1) row[static_cast<std::size_t>(k + 1)] +=
                static_cast<long double>(k + 1);
            if (k - 1 >= 0) row[static_cast<std::size_t>(k - 1)] +=
                static_cast<long double>(k - 2);
            row[static_cast<std::size_t>(N)] = pcoef(k);
        }
        // sum_j w_j (2j u^{2j-1} - (2j+2) u^{2j+3}) + 2c u
        //   = -eps * a1 * Q(u)
        const int kmax = std::max(2 * m + 3, n + 1);
        for (int k = 0; k <= kmax; ++k) {
            std::vector<long double>& row = newRow();
            for (int j = 0; j <= m; ++j) {
                if (k == 2 * j - 1)
                    row[static_cast<std::size_t>(nMain + j)] +=
                        2.0L * static_cast<long double>(j);
                if (k == 2 * j + 3)
                    row[static_cast<std::size_t>(nMain + j)] -=
                        2.0L * static_cast<long double>(j + 1);
            }
            if (k == 1) row[static_cast<std::size_t>(N - 1)] += 2.0L;
            if (k <= n + 1) row[static_cast<std::size_t>(k)] +=
                eps * trig.coef;
        }
    } else {
        // (k+1) s_{k+1} - k s_{k-1} = Pu[k]
        for (int k = 0; k <= n + 1; ++k) {
            std::vector<long double>& row = newRow();
            if (k + 1 <= n) row[static_cast<std::size_t>(k + 1)] +=
                static_cast<long double>(k + 1);
            if (k - 1 >= 0) row[static_cast<std::size_t>(k - 1)] -=
                static_cast<long double>(k);
            row[static_cast<std::size_t>(N)] = pcoef(k);
        }
        // H_K + H_{K-2} + c*(delta_K0 + delta_K2)
        //   + sqrt(2) d delta_K0 - sqrt(2) e delta_K1
        //   = -a1 (s_K - s_{K-2}),  H_k = (k+1) r_{k+1} - k r_{k-1}
        const long double sq2 = sqrtl(2.0L);
        for (int K = 0; K <= n + 3; ++K) {
            std::vector<long double>& row = newRow();
            for (int kk : {K, K - 2}) {
                if (kk < 0) continue;
                if (kk + 1 <= n)
                    row[static_cast<std::size_t>(nMain + kk + 1)] +=
                        static_cast<long double>(kk + 1);
                if (kk - 1 >= 0 && kk - 1 <= n)
                    row[static_cast<std::size_t>(nMain + kk - 1)] -=
                        static_cast<long double>(kk);
            }
            if (K == 0 || K == 2)
                row[static_cast<std::size_t>(N - 3)] += 1.0L;
            if (K == 0) row[static_cast<std::size_t>(N - 2)] += sq2;
            if (K == 1) row[static_cast<std::size_t>(N - 1)] -= sq2;
            if (K <= n) row[static_cast<std::size_t>(K)] += trig.coef;
            if (K - 2 >= 0 && K - 2 <= n)
                row[static_cast<std::size_t>(K - 2)] -= trig.coef;
        }
    }
    // Gauss-Jordan with partial pivoting; free variables = 0.
    std::vector<int> where(static_cast<std::size_t>(N), -1);
    int r0 = 0;
    for (int col = 0; col < N && r0 < static_cast<int>(rows.size());
         ++col) {
        int piv = -1;
        for (int r = r0; r < static_cast<int>(rows.size()); ++r)
            if (piv < 0 || fabsl(rows[r][col]) > fabsl(rows[piv][col]))
                piv = r;
        if (piv < 0 || fabsl(rows[piv][col]) < 1.0e-12L) continue;
        std::swap(rows[piv], rows[r0]);
        where[static_cast<std::size_t>(col)] = r0;
        const long double d0 = rows[r0][col];
        for (int cc = col; cc <= N; ++cc) rows[r0][cc] /= d0;
        for (int r = 0; r < static_cast<int>(rows.size()); ++r) {
            if (r == r0) continue;
            const long double f = rows[r][col];
            if (f == 0.0L) continue;
            for (int cc = col; cc <= N; ++cc)
                rows[r][cc] -= f * rows[r0][cc];
        }
        ++r0;
    }
    long double pscale = 1.0L;
    for (long double v : Pu) pscale = std::max(pscale, fabsl(v));
    pscale *= std::max(1.0L, fabsl(trig.coef));
    for (const auto& row : rows) {
        bool allZero = true;
        for (int col = 0; col < N; ++col)
            if (fabsl(row[static_cast<std::size_t>(col)]) > 1.0e-10L)
                allZero = false;
        if (allZero &&
            fabsl(row[static_cast<std::size_t>(N)]) > 1.0e-8L * pscale)
            return NIL;
    }
    std::vector<long double> sol(static_cast<std::size_t>(N), 0.0L);
    long double sscale = 1.0L;
    for (int col = 0; col < N; ++col) {
        const int wr = where[static_cast<std::size_t>(col)];
        if (wr >= 0)
            sol[static_cast<std::size_t>(col)] =
                rows[static_cast<std::size_t>(wr)]
                    [static_cast<std::size_t>(N)];
        if (!std::isfinite(static_cast<double>(
                sol[static_cast<std::size_t>(col)])))
            return NIL;
        sscale = std::max(sscale, fabsl(sol[static_cast<std::size_t>(col)]));
    }
    for (long double& v : sol)
        if (fabsl(v) < 1.0e-13L * sscale) v = 0.0L;
    // Build F.
    const Id uId = add(mul(cst(slope), X), cst(shift));
    const Id u2 = mul(uId, uId);
    const Id T = mk(trig.kind == 1 ? Op::Asin
                    : trig.kind == 2 ? Op::Acos : Op::Atan, uId);
    Id affineT = mul(cst(trig.coef), T);
    if (trig.konst != 0.0L) affineT = add(affineT, cst(trig.konst));
    auto buildPoly = [&](int base, int cnt, Id var) -> Id {
        Id out = NIL;
        for (int k = 0; k < cnt; ++k) {
            const long double c = sol[static_cast<std::size_t>(base + k)];
            if (c == 0.0L) continue;
            const Id term = k == 0 ? cst(c)
                                   : mul(cst(c), ipw(var, k));
            out = (out == NIL) ? term : add(out, term);
        }
        return out == NIL ? cst(0.0L) : out;
    };
    Id inner = NIL;
    auto addPiece = [&](Id piece) {
        inner = (inner == NIL) ? piece : add(inner, piece);
    };
    auto addScaled = [&](long double c, Id term) {
        if (c != 0.0L) addPiece(mul(cst(c), term));
    };
    if (famA) {
        const Id Q = buildPoly(0, nMain, uId);
        addPiece(dv(mul(affineT, Q),
                    mk(Op::Sqrt, add(cst(1.0L), u2))));
        const Id W = buildPoly(nMain, nRest, u2);
        addPiece(mul(W, mk(Op::Sqrt, sub(cst(1.0L), ipw(uId, 4)))));
        addScaled(sol[static_cast<std::size_t>(N - 1)],
                  mk(Op::Asin, u2));
    } else {
        const Id S = buildPoly(0, nMain, uId);
        const Id w = mk(Op::Sqrt, sub(cst(1.0L), u2));
        addPiece(mul(mul(affineT, S), w));
        addPiece(mul(buildPoly(nMain, nRest, uId), w));
        addScaled(sol[static_cast<std::size_t>(N - 3)],
                  mk(Op::Asin, uId));
        addScaled(sol[static_cast<std::size_t>(N - 2)],
                  mk(Op::Atan, dv(mul(cst(sqrtl(2.0L)), uId), w)));
        addScaled(sol[static_cast<std::size_t>(N - 1)],
                  mk(Op::Atanh, dv(w, cst(sqrtl(2.0L)))));
    }
    if (inner == NIL) return NIL;
    const Id F = dv(inner, cst(slope));
    const Id dF = diff(F);
    int good = 0;
    for (long double u : {-0.83L, -0.61L, -0.37L, -0.13L,
                          0.11L, 0.43L, 0.67L, 0.79L}) {
        const long double x = (u - shift) / slope;
        const long double fv = evalAtL(i, x);
        if (!std::isfinite(static_cast<double>(fv))) continue;
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(dvv))) return NIL;
        if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
            return NIL;
        ++good;
    }
    return good >= 3 ? F : NIL;
}

// Round 546 (cheap step): affine log over u^2 times the square
// root of a matched quadratic, u = p*x+q the log argument:
//   f = (l1*ln(u) + l0) * k / (u^2 * sqrt(A + B*u^2)),
// A, B numeric nonzero, not both negative, l1 != 0, k constant.
// Parts with v = -sqrt(A+B*u^2)/(A*u) (v' = 1/(u^2*sqrt(...)))
// leaves an elementary remainder:
//   F = (k/p) * [ -(l1*ln(u) + l1 + l0)*sqrt(A+B*u^2)/(A*u)
//                 + l1*(B/A)*K(u) ],
// K' = 1/sqrt(A+B*u^2): asinh(u*sqrt(B/A))/sqrt(B) for A,B > 0,
// acosh(u*sqrt(B/|A|))/sqrt(B) for A < 0 < B (u > 0 on the log
// domain), asin(u*sqrt(|B|/A))/sqrt(|B|) for B < 0 < A.  A
// nonconstant polynomial numerator is refused: u^m*ln(u) /
// sqrt(A+B*u^2) for m >= 1 needs dilog/Clausen terms in general.
// Spellings accepted: affine combination l1*ln(u)+l0 in one
// factor, the quadratic as any s*(A+B*u^2), s > 0, with total
// exponent -1/2 split across factors (sqrt in the denominator,
// (A+B*u^2)^(-1/2), ...), and any rational rest equal to k/u^2
// (x^2, (x+1)^2, split x*x, scaled denominators, ...).  Late
// dispatch on NIL only (before the general substitution, so
// the direct shallow form wins over nested exp(ln(...))
// back-substitution through ln x layers; distributed pieces
// still reach it recursively), direct formula,
// no re-dispatch, so no lean form is shadowed.  Domain/branch:
// u > 0 and A+B*u^2 > 0, exactly the integrand's domain, with
// principal ln/asinh/acosh/asin.  Sampled derivative gate at
// u-points inside the domain against the original integrand;
// refuses parameters, free y/z/u and deep trees, as in rounds
// 541-545.  Closes the three Charlwood ln(x)/(x^2*sqrt(1+-x^2))
// and ln(x)/(x^2*sqrt(x^2-1)) instances.
template <typename TT> inline Id Engine::lnQuadInvSqAntiderT(Id i, int depth) {
    (void)depth;
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    {
        std::function<int(Id, int)> dep = [&](Id f, int d) -> int {
            if (d > 16) return d;
            const Node fn = t[f];
            int r = d;
            if (fn.op != Op::Const && fn.op != Op::Var &&
                fn.op != Op::Param)
                r = std::max(r, dep(fn.a, d + 1));
            if (fn.op == Op::Add || fn.op == Op::Sub ||
                fn.op == Op::Mul || fn.op == Op::Div ||
                fn.op == Op::Pow || fn.op == Op::Atan2 ||
                fn.op == Op::Hypot || fn.op == Op::Max ||
                fn.op == Op::Min || fn.op == Op::Hyp2F1 ||
                fn.op == Op::CDilog || fn.op == Op::CGammaInc ||
                fn.op == Op::AppellF1 || fn.op == Op::SCHyp2F1 ||
                fn.op == Op::Pw || fn.op == Op::Int)
                r = std::max(r, dep(fn.b, d + 1));
            if (fn.op == Op::Pw || fn.op == Op::Int)
                r = std::max(r, dep(fn.c, d + 1));
            return r;
        };
        if (dep(i, 0) > 16) return NIL;
    }
    struct Fac { Id f; int sign; };
    std::vector<Fac> facs;
    std::function<bool(Id, int, int)> flat = [&](Id f, int sign, int d) -> bool {
        if (d > 24 || facs.size() > 12) return false;
        const Node fn = t[f];
        if (fn.op == Op::Mul)
            return flat(fn.a, sign, d + 1) && flat(fn.b, sign, d + 1);
        if (fn.op == Op::Div)
            return flat(fn.a, sign, d + 1) && flat(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) return flat(fn.a, -sign, d + 1);
        facs.push_back({f, sign});
        return facs.size() <= 12;
    };
    if (!flat(i, 1, 0) || facs.empty()) return NIL;
    // Affine combination of one log: coef*ln(p*x+q) + konst.
    struct LnAff {
        long double coef = 0, konst = 0, p = 0, q = 0;
        bool has = false;
    };
    std::function<bool(Id, LnAff&, int)> parseLn =
        [&](Id f, LnAff& out, int d) -> bool {
        if (d > 12) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            out.konst = evalAtL(f, 0.37L);
            return std::isfinite(static_cast<double>(out.konst));
        }
        if (fn.op == Op::Ln) {
            long double p, q;
            if (!linT<long double>(fn.a, p, q) || p == 0.0L)
                return false;
            out.has = true; out.coef = 1.0L; out.p = p; out.q = q;
            return true;
        }
        if (fn.op == Op::Neg) {
            if (!parseLn(fn.a, out, d + 1)) return false;
            out.coef = -out.coef; out.konst = -out.konst;
            return true;
        }
        if (fn.op == Op::PowI && fn.n == 1)
            return parseLn(fn.a, out, d + 1);
        if (fn.op == Op::Add || fn.op == Op::Sub) {
            LnAff A, B;
            if (!parseLn(fn.a, A, d + 1) || !parseLn(fn.b, B, d + 1))
                return false;
            const long double sgn = fn.op == Op::Add ? 1.0L : -1.0L;
            if (A.has && B.has &&
                (fabsl(A.p - B.p) > 1.0e-12L * std::max(1.0L, fabsl(A.p)) ||
                 fabsl(A.q - B.q) > 1.0e-12L * std::max(1.0L, fabsl(A.q))))
                return false;
            out.has = A.has || B.has;
            out.p = A.has ? A.p : B.p;
            out.q = A.has ? A.q : B.q;
            out.coef = A.coef + sgn * B.coef;
            out.konst = A.konst + sgn * B.konst;
            return true;
        }
        if (fn.op == Op::Mul || fn.op == Op::Div) {
            const Id num = fn.a, den = fn.b;
            if (!t[den].hasX && !hasParam(den)) {
                const long double k = evalAtL(den, 0.37L);
                if (k == 0.0L || !std::isfinite(static_cast<double>(k)))
                    return false;
                if (!parseLn(num, out, d + 1)) return false;
                const long double s = fn.op == Op::Mul ? k : 1.0L / k;
                out.coef *= s; out.konst *= s;
                return true;
            }
            if (fn.op == Op::Mul && !t[num].hasX && !hasParam(num)) {
                const long double k = evalAtL(num, 0.37L);
                if (!std::isfinite(static_cast<double>(k))) return false;
                if (!parseLn(den, out, d + 1)) return false;
                out.coef *= k; out.konst *= k;
                return true;
            }
            return false;
        }
        return false;
    };
    LnAff lg;
    bool haveLn = false;
    std::vector<Fac> rest;
    for (const Fac& fac : facs) {
        LnAff a;
        if (t[fac.f].hasX && parseLn(fac.f, a, 0) && a.has) {
            if (haveLn || fac.sign < 0 || a.coef == 0.0L)
                return NIL;
            haveLn = true; lg = a;
            continue;
        }
        rest.push_back(fac);
    }
    if (!haveLn) return NIL;
    const long double slope = lg.p, shift = lg.q;
    // Second pass: quadratic half-power + rational rest.
    long double cf = 1.0L, qExp = 0.0L, A = 0.0L, B = 0.0L;
    bool haveQuad = false;
    Id remNum = NIL, remDen = NIL;
    for (const Fac& fac : rest) {
        const Node fn = t[fac.f];
        if (!fn.hasX) {
            if (hasParam(fac.f)) return NIL;
            const long double v = evalAtL(fac.f, 0.37L);
            if (v == 0.0L || !std::isfinite(static_cast<double>(v)))
                return NIL;
            cf = fac.sign > 0 ? cf * v : cf / v;
            continue;
        }
        Id base = fac.f;
        long double e = 1.0L;
        if (fn.op == Op::Sqrt) { base = fn.a; e = 0.5L; }
        else if (fn.op == Op::Pow && !t[fn.b].hasX && !hasParam(fn.b)) {
            e = evalAtL(fn.b, 0.37L);
            if (t[fn.a].op == Op::Sqrt) { base = t[fn.a].a; e *= 0.5L; }
            else base = fn.a;
        } else if (fn.op == Op::PowI) {
            if (t[fn.a].op == Op::Sqrt) {
                base = t[fn.a].a; e = 0.5L * fn.n;
            } else { base = fn.a; e = static_cast<long double>(fn.n); }
        }
        const long double twoE = 2.0L * e;
        const bool halfInt =
            fabsl(twoE - roundl(twoE)) < 1.0e-12L &&
            fabsl(fmodl(roundl(twoE), 2.0L)) > 0.5L;
        bool quadIsQ = false;
        long double Ai = 0.0L, Bi = 0.0L;
        if (halfInt) {
            std::vector<long double> pc;
            if (polyCoefT<long double>(base, pc)) {
                while (pc.size() > 1 && pc.back() == 0.0L) pc.pop_back();
                if (pc.size() == 3) {
                    // pc in x -> A_i + B_i*u^2, u = slope*x+shift:
                    // the u coefficient must vanish.
                    Bi = pc[2] / (slope * slope);
                    const long double lin =
                        pc[1] / slope -
                        2.0L * pc[2] * shift / (slope * slope);
                    Ai = pc[0] - pc[1] * shift / slope +
                         pc[2] * shift * shift / (slope * slope);
                    const long double scale =
                        std::max({1.0L, fabsl(pc[2]), fabsl(pc[1]),
                                  fabsl(pc[0]), fabsl(Ai), fabsl(Bi)});
                    if (Ai != 0.0L && Bi != 0.0L &&
                        fabsl(lin) <= 1.0e-11L * scale)
                        quadIsQ = true;
                }
            }
        }
        if (quadIsQ) {
            const long double se =
                static_cast<long double>(fac.sign) * e;
            if (!haveQuad) {
                haveQuad = true; A = Ai; B = Bi;
            } else {
                // Proportional with a positive ratio, folded in.
                const long double s = Ai / A;
                const long double scale =
                    std::max({1.0L, fabsl(Ai), fabsl(Bi)});
                if (s <= 0.0L ||
                    fabsl(Bi - s * B) > 1.0e-11L * scale)
                    return NIL;
                cf *= powl(s, se);
            }
            qExp += se;
            if (cf == 0.0L || !std::isfinite(static_cast<double>(cf)))
                return NIL;
            continue;
        }
        // Rational rest factor; negative integer powers flip side.
        Id piece = fac.f;
        int sign = fac.sign;
        if (fn.op == Op::PowI && fn.n < 0) {
            piece = ipw(fn.a, -fn.n);
            sign = -sign;
        } else if (fn.op == Op::Pow && !t[fn.b].hasX &&
                   !hasParam(fn.b)) {
            const long double ev = evalAtL(fn.b, 0.37L);
            if (ev < 0.0L && fabsl(ev - roundl(ev)) < 1.0e-12L &&
                ev >= -16.0L) {
                piece = ipw(fn.a, static_cast<int>(-roundl(ev)));
                sign = -sign;
            }
        }
        if (sign > 0)
            remNum = (remNum == NIL) ? piece : mul(remNum, piece);
        else
            remDen = (remDen == NIL) ? piece : mul(remDen, piece);
    }
    if (!haveQuad || fabsl(qExp + 0.5L) > 1.0e-12L) return NIL;
    if (A == 0.0L || B == 0.0L || (A < 0.0L && B < 0.0L)) return NIL;
    // Rational rest in u must equal k/u^2: u^2*num_u = k*den_u.
    auto polyInU = [&](Id f, std::vector<long double>& out) -> bool {
        std::vector<long double> px{1.0L};
        if (f != NIL && !polyCoefT<long double>(f, px)) return false;
        while (px.size() > 1 && px.back() == 0.0L) px.pop_back();
        if (px.size() > 9) return false;
        out.assign(px.size(), 0.0L);
        for (std::size_t k = 0; k < px.size(); ++k) {
            long double comb = 1.0L, spow = 1.0L;
            for (int j = 0; j < static_cast<int>(k); ++j) spow *= slope;
            for (std::size_t j = 0; j <= k; ++j) {
                long double qpow = 1.0L;
                for (std::size_t r = 0; r < k - j; ++r) qpow *= -shift;
                out[j] += px[k] * comb * qpow / spow;
                comb = comb * static_cast<long double>(k - j) /
                       static_cast<long double>(j + 1);
            }
        }
        while (out.size() > 1 && out.back() == 0.0L) out.pop_back();
        return true;
    };
    std::vector<long double> numU, denU;
    if (!polyInU(remNum, numU) || !polyInU(remDen, denU)) return NIL;
    const std::size_t lhsSize = numU.size() + 2;
    if (denU.size() != lhsSize) return NIL;
    long double k = 0.0L, kscale = 1.0L;
    for (std::size_t j = 0; j < lhsSize; ++j) {
        const long double lhs =
            j >= 2 ? numU[j - 2] : 0.0L;
        kscale = std::max(kscale, fabsl(lhs));
        if (fabsl(denU[j]) > 1.0e-12L) {
            const long double kj = lhs / denU[j];
            if (k == 0.0L) k = kj;
            else if (fabsl(kj - k) >
                     1.0e-11L * std::max(1.0L, fabsl(k)))
                return NIL;
        } else if (fabsl(lhs) > 1.0e-11L * kscale) {
            return NIL;
        }
    }
    if (k == 0.0L || !std::isfinite(static_cast<double>(k)))
        return NIL;
    const long double kk = cf * k;
    // Build F.
    const Id uId = add(mul(cst(slope), X), cst(shift));
    const Id S = mk(Op::Sqrt,
                    add(cst(A), mul(cst(B), mul(uId, uId))));
    const Id L = mk(Op::Ln, uId);
    Id Kterm;
    if (B > 0.0L && A > 0.0L)
        Kterm = dv(mk(Op::Asinh,
                      mul(cst(sqrtl(B / A)), uId)),
                   cst(sqrtl(B)));
    else if (B > 0.0L)
        Kterm = dv(mk(Op::Acosh,
                      mul(cst(sqrtl(B / -A)), uId)),
                   cst(sqrtl(B)));
    else
        Kterm = dv(mk(Op::Asin,
                      mul(cst(sqrtl(-B / A)), uId)),
                   cst(sqrtl(-B)));
    const Id inner = add(
        mul(cst(-1.0L / A),
            dv(mul(add(mul(cst(lg.coef), L),
                       cst(lg.coef + lg.konst)), S), uId)),
        mul(cst(lg.coef * B / A), Kterm));
    const Id F = mul(cst(kk / slope), inner);
    const Id dF = diff(F);
    const long double uscale = sqrtl(fabsl(A / B));
    int good = 0;
    for (long double tt : {0.13L, 0.37L, 0.61L, 0.83L,
                           1.21L, 1.73L, 2.39L, 3.1L}) {
        const long double u = tt * uscale;
        if (A + B * u * u <= 0.0L) continue;
        const long double x = (u - shift) / slope;
        const long double fv = evalAtL(i, x);
        if (!std::isfinite(static_cast<double>(fv))) continue;
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(dvv))) return NIL;
        if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
            return NIL;
        ++good;
    }
    return good >= 3 ? F : NIL;
}

// Round 547 (cheap step): (a1*atan(u)+a0)*k/(u^2*sqrt(A+B*u^2))
// and (a1*atan(u)+a0)*k*u/sqrt(A+B*u^2), u = p*x+q affine (the
// atan argument), A, B numeric nonzero, not both negative,
// a1 != 0; family 2 also needs A > 0.  Charlwood atan analogues
// of round 546.  One parts step leaves an elementary remainder
// (see build below).  Spellings mirror round 546: affine
// combination of atan(u) as one factor, quadratic any
// s*(A+B*u^2), s > 0, total exponent -1/2 split across factors,
// rational rest exactly k/u^2 resp. k*u.  Direct formula, no
// re-dispatch; sampled derivative gate at u-points of both
// signs inside the domain; refuses parameters, free y/z/u and
// deep trees.  Domain A+B*u^2 > 0 (and u != 0 in family 1),
// exactly the integrand's; atan/atanh/asinh/asin principal,
// atanh arguments < 1 in absolute value on the domain.
template <typename TT> inline Id Engine::atanQuadAntiderT(Id i, int depth) {
    (void)depth;
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    {
        std::function<int(Id, int)> dep = [&](Id f, int d) -> int {
            if (d > 16) return d;
            const Node fn = t[f];
            int r = d;
            if (fn.op != Op::Const && fn.op != Op::Var &&
                fn.op != Op::Param)
                r = std::max(r, dep(fn.a, d + 1));
            if (fn.op == Op::Add || fn.op == Op::Sub ||
                fn.op == Op::Mul || fn.op == Op::Div ||
                fn.op == Op::Pow || fn.op == Op::Atan2 ||
                fn.op == Op::Hypot || fn.op == Op::Max ||
                fn.op == Op::Min || fn.op == Op::Hyp2F1 ||
                fn.op == Op::CDilog || fn.op == Op::CGammaInc ||
                fn.op == Op::AppellF1 || fn.op == Op::SCHyp2F1 ||
                fn.op == Op::Pw || fn.op == Op::Int)
                r = std::max(r, dep(fn.b, d + 1));
            if (fn.op == Op::Pw || fn.op == Op::Int)
                r = std::max(r, dep(fn.c, d + 1));
            return r;
        };
        if (dep(i, 0) > 16) return NIL;
    }
    struct Fac { Id f; int sign; };
    std::vector<Fac> facs;
    std::function<bool(Id, int, int)> flat = [&](Id f, int sign, int d) -> bool {
        if (d > 24 || facs.size() > 12) return false;
        const Node fn = t[f];
        if (fn.op == Op::Mul)
            return flat(fn.a, sign, d + 1) && flat(fn.b, sign, d + 1);
        if (fn.op == Op::Div)
            return flat(fn.a, sign, d + 1) && flat(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) return flat(fn.a, -sign, d + 1);
        facs.push_back({f, sign});
        return facs.size() <= 12;
    };
    if (!flat(i, 1, 0) || facs.empty()) return NIL;
    // Affine combination of one atan: coef*atan(p*x+q) + konst.
    struct AtAff {
        long double coef = 0, konst = 0, p = 0, q = 0;
        bool has = false;
    };
    std::function<bool(Id, AtAff&, int)> parseAt =
        [&](Id f, AtAff& out, int d) -> bool {
        if (d > 12) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            out.konst = evalAtL(f, 0.37L);
            return std::isfinite(static_cast<double>(out.konst));
        }
        if (fn.op == Op::Atan) {
            long double p, q;
            if (!linT<long double>(fn.a, p, q) || p == 0.0L)
                return false;
            out.has = true; out.coef = 1.0L; out.p = p; out.q = q;
            return true;
        }
        if (fn.op == Op::Neg) {
            if (!parseAt(fn.a, out, d + 1)) return false;
            out.coef = -out.coef; out.konst = -out.konst;
            return true;
        }
        if (fn.op == Op::PowI && fn.n == 1)
            return parseAt(fn.a, out, d + 1);
        if (fn.op == Op::Add || fn.op == Op::Sub) {
            AtAff A, B;
            if (!parseAt(fn.a, A, d + 1) || !parseAt(fn.b, B, d + 1))
                return false;
            const long double sgn = fn.op == Op::Add ? 1.0L : -1.0L;
            if (A.has && B.has &&
                (fabsl(A.p - B.p) > 1.0e-12L * std::max(1.0L, fabsl(A.p)) ||
                 fabsl(A.q - B.q) > 1.0e-12L * std::max(1.0L, fabsl(A.q))))
                return false;
            out.has = A.has || B.has;
            out.p = A.has ? A.p : B.p;
            out.q = A.has ? A.q : B.q;
            out.coef = A.coef + sgn * B.coef;
            out.konst = A.konst + sgn * B.konst;
            return true;
        }
        if (fn.op == Op::Mul || fn.op == Op::Div) {
            const Id num = fn.a, den = fn.b;
            if (!t[den].hasX && !hasParam(den)) {
                const long double k = evalAtL(den, 0.37L);
                if (k == 0.0L || !std::isfinite(static_cast<double>(k)))
                    return false;
                if (!parseAt(num, out, d + 1)) return false;
                const long double s = fn.op == Op::Mul ? k : 1.0L / k;
                out.coef *= s; out.konst *= s;
                return true;
            }
            if (fn.op == Op::Mul && !t[num].hasX && !hasParam(num)) {
                const long double k = evalAtL(num, 0.37L);
                if (!std::isfinite(static_cast<double>(k))) return false;
                if (!parseAt(den, out, d + 1)) return false;
                out.coef *= k; out.konst *= k;
                return true;
            }
            return false;
        }
        return false;
    };
    AtAff ag;
    bool haveAt = false;
    std::vector<Fac> rest;
    for (const Fac& fac : facs) {
        AtAff a;
        if (t[fac.f].hasX && parseAt(fac.f, a, 0) && a.has) {
            if (haveAt || fac.sign < 0 || a.coef == 0.0L)
                return NIL;
            haveAt = true; ag = a;
            continue;
        }
        rest.push_back(fac);
    }
    if (!haveAt) return NIL;
    const long double slope = ag.p, shift = ag.q;
    // Second pass: quadratic half-power + rational rest.
    long double cf = 1.0L, qExp = 0.0L, A = 0.0L, B = 0.0L;
    bool haveQuad = false;
    Id remNum = NIL, remDen = NIL;
    for (const Fac& fac : rest) {
        const Node fn = t[fac.f];
        if (!fn.hasX) {
            if (hasParam(fac.f)) return NIL;
            const long double v = evalAtL(fac.f, 0.37L);
            if (v == 0.0L || !std::isfinite(static_cast<double>(v)))
                return NIL;
            cf = fac.sign > 0 ? cf * v : cf / v;
            continue;
        }
        Id base = fac.f;
        long double e = 1.0L;
        if (fn.op == Op::Sqrt) { base = fn.a; e = 0.5L; }
        else if (fn.op == Op::Pow && !t[fn.b].hasX && !hasParam(fn.b)) {
            e = evalAtL(fn.b, 0.37L);
            if (t[fn.a].op == Op::Sqrt) { base = t[fn.a].a; e *= 0.5L; }
            else base = fn.a;
        } else if (fn.op == Op::PowI) {
            if (t[fn.a].op == Op::Sqrt) {
                base = t[fn.a].a; e = 0.5L * fn.n;
            } else { base = fn.a; e = static_cast<long double>(fn.n); }
        }
        const long double twoE = 2.0L * e;
        const bool halfInt =
            fabsl(twoE - roundl(twoE)) < 1.0e-12L &&
            fabsl(fmodl(roundl(twoE), 2.0L)) > 0.5L;
        bool quadIsQ = false;
        long double Ai = 0.0L, Bi = 0.0L;
        if (halfInt) {
            std::vector<long double> pc;
            if (polyCoefT<long double>(base, pc)) {
                while (pc.size() > 1 && pc.back() == 0.0L) pc.pop_back();
                if (pc.size() == 3) {
                    // pc in x -> A_i + B_i*u^2, u = slope*x+shift:
                    // the u coefficient must vanish.
                    Bi = pc[2] / (slope * slope);
                    const long double lin =
                        pc[1] / slope -
                        2.0L * pc[2] * shift / (slope * slope);
                    Ai = pc[0] - pc[1] * shift / slope +
                         pc[2] * shift * shift / (slope * slope);
                    const long double scale =
                        std::max({1.0L, fabsl(pc[2]), fabsl(pc[1]),
                                  fabsl(pc[0]), fabsl(Ai), fabsl(Bi)});
                    if (Ai != 0.0L && Bi != 0.0L &&
                        fabsl(lin) <= 1.0e-11L * scale)
                        quadIsQ = true;
                }
            }
        }
        if (quadIsQ) {
            const long double se =
                static_cast<long double>(fac.sign) * e;
            if (!haveQuad) {
                haveQuad = true; A = Ai; B = Bi;
            } else {
                // Proportional with a positive ratio, folded in.
                const long double s = Ai / A;
                const long double scale =
                    std::max({1.0L, fabsl(Ai), fabsl(Bi)});
                if (s <= 0.0L ||
                    fabsl(Bi - s * B) > 1.0e-11L * scale)
                    return NIL;
                cf *= powl(s, se);
            }
            qExp += se;
            if (cf == 0.0L || !std::isfinite(static_cast<double>(cf)))
                return NIL;
            continue;
        }
        // Rational rest factor; negative integer powers flip side.
        Id piece = fac.f;
        int sign = fac.sign;
        if (fn.op == Op::PowI && fn.n < 0) {
            piece = ipw(fn.a, -fn.n);
            sign = -sign;
        } else if (fn.op == Op::Pow && !t[fn.b].hasX &&
                   !hasParam(fn.b)) {
            const long double ev = evalAtL(fn.b, 0.37L);
            if (ev < 0.0L && fabsl(ev - roundl(ev)) < 1.0e-12L &&
                ev >= -16.0L) {
                piece = ipw(fn.a, static_cast<int>(-roundl(ev)));
                sign = -sign;
            }
        }
        if (sign > 0)
            remNum = (remNum == NIL) ? piece : mul(remNum, piece);
        else
            remDen = (remDen == NIL) ? piece : mul(remDen, piece);
    }
    if (!haveQuad || fabsl(qExp + 0.5L) > 1.0e-12L) return NIL;
    if (A == 0.0L || B == 0.0L || (A < 0.0L && B < 0.0L)) return NIL;
    // Rational rest in u: k/u^2 (family 1) or k*u (family 2).
    auto polyInU = [&](Id f, std::vector<long double>& out) -> bool {
        std::vector<long double> px{1.0L};
        if (f != NIL && !polyCoefT<long double>(f, px)) return false;
        while (px.size() > 1 && px.back() == 0.0L) px.pop_back();
        if (px.size() > 9) return false;
        out.assign(px.size(), 0.0L);
        for (std::size_t k = 0; k < px.size(); ++k) {
            long double comb = 1.0L, spow = 1.0L;
            for (int j = 0; j < static_cast<int>(k); ++j) spow *= slope;
            for (std::size_t j = 0; j <= k; ++j) {
                long double qpow = 1.0L;
                for (std::size_t r = 0; r < k - j; ++r) qpow *= -shift;
                out[j] += px[k] * comb * qpow / spow;
                comb = comb * static_cast<long double>(k - j) /
                       static_cast<long double>(j + 1);
            }
        }
        while (out.size() > 1 && out.back() == 0.0L) out.pop_back();
        return true;
    };
    std::vector<long double> numU, denU;
    if (!polyInU(remNum, numU) || !polyInU(remDen, denU)) return NIL;
    // Try numU/denU = k*u^e with e = -2 (family 1) or e = +1
    // (family 2): cross-multiplied coefficient identity.
    int family = 0;
    long double k = 0.0L;
    for (int e : {-2, 1}) {
        std::vector<long double> lhs, rhs;
        if (e == -2) {  // u^2*numU = k*denU
            lhs.assign(numU.size() + 2, 0.0L);
            for (std::size_t j = 0; j < numU.size(); ++j) lhs[j + 2] = numU[j];
            rhs = denU;
        } else {        // numU = k*u*denU
            lhs = numU;
            rhs.assign(denU.size() + 1, 0.0L);
            for (std::size_t j = 0; j < denU.size(); ++j) rhs[j + 1] = denU[j];
        }
        const std::size_t n = std::max(lhs.size(), rhs.size());
        lhs.resize(n, 0.0L); rhs.resize(n, 0.0L);
        long double kk2 = 0.0L;
        bool ok = true;
        for (std::size_t j = 0; j < n; ++j) {
            if (fabsl(rhs[j]) > 1.0e-12L) {
                const long double kj = lhs[j] / rhs[j];
                if (kk2 == 0.0L) kk2 = kj;
                else if (fabsl(kj - kk2) >
                         1.0e-11L * std::max(1.0L, fabsl(kk2)))
                    ok = false;
            } else if (fabsl(lhs[j]) > 1.0e-11L) ok = false;
        }
        if (ok && kk2 != 0.0L && std::isfinite(static_cast<double>(kk2))) {
            family = (e == -2) ? 1 : 2;
            k = kk2;
            break;
        }
    }
    if (family == 0) return NIL;
    // Family 2 needs A > 0: for A < 0 < B the atanh argument
    // sqrt(B-A)*u/S exceeds 1 (acoth form not built).
    if (family == 2 && A < 0.0L) return NIL;
    const long double kk = cf * k;
    // Build F.  u affine, S = sqrt(A+B*u^2), W = atan(u),
    // aff = a1*W + a0.  Parts once; the remainder is elementary:
    // family 1: v = -S/(A*u), F = aff*v + (a1/A)*J with
    //   J' = S/(u*(1+u^2)), J = I1 - S + (B-A)*L2,
    //   I1' = S/u, L2 = int dS/(S^2+B-A) (atanh/atan by signs);
    // family 2: v = S/B, F = aff*S/B - (a1/B)*M with
    //   M' = S/(1+u^2) = B*K + (A-B)*N, K' = 1/S,
    //   N' = 1/((1+u^2)*S) (atan/atanh of c*u/S, c^2 = |A-B|).
    const Id uId = add(mul(cst(slope), X), cst(shift));
    const Id uu = mul(uId, uId);
    const Id S = mk(Op::Sqrt, add(cst(A), mul(cst(B), uu)));
    const Id W = mk(Op::Atan, uId);
    const Id aff = add(mul(cst(ag.coef), W), cst(ag.konst));
    Id inner;
    if (family == 1) {
        // J = (I1 - S) + (B-A)*L2, I1' = S/u, L2' (in S) =
        // 1/(S^2+B-A): int u*S/(1+u^2) du = S - (B-A)*L2 by
        // t = S, and I1 - S is the atanh/atan term below.
        Id J;
        if (A > 0.0L && B > 0.0L)
            J = mul(cst(-sqrtl(A)),
                    mk(Op::Atanh, dv(cst(sqrtl(A)), S)));
        else if (A > 0.0L)
            J = mul(cst(-sqrtl(A)),
                    mk(Op::Atanh, dv(S, cst(sqrtl(A)))));
        else
            J = mul(cst(-sqrtl(-A)),
                    mk(Op::Atan, dv(S, cst(sqrtl(-A)))));
        const long double dBA = B - A;
        const long double sc1 = std::max(fabsl(A), fabsl(B));
        if (fabsl(dBA) > 1.0e-15L * sc1) {
            if (dBA > 0.0L)
                J = add(J, mul(cst(sqrtl(dBA)),
                               mk(Op::Atan, dv(S, cst(sqrtl(dBA))))));
            else {
                const long double c = sqrtl(-dBA);
                J = add(J, mul(cst(c),
                               mk(Op::Atanh,
                                  B > 0.0L ? dv(cst(c), S)
                                           : dv(S, cst(c)))));
            }
        }
        inner = add(mul(aff, dv(mul(cst(-1.0L), S),
                                mul(cst(A), uId))),
                    mul(cst(ag.coef / A), J));
    } else {
        Id Kterm;
        if (B > 0.0L)
            Kterm = dv(mk(Op::Asinh,
                          mul(cst(sqrtl(B / A)), uId)),
                       cst(sqrtl(B)));
        else
            Kterm = dv(mk(Op::Asin,
                          mul(cst(sqrtl(-B / A)), uId)),
                       cst(sqrtl(-B)));
        Id Nterm;
        const long double dAB = A - B;
        const long double sc = std::max(fabsl(A), fabsl(B));
        if (fabsl(dAB) <= 1.0e-15L * sc)
            Nterm = dv(uId, S);
        else if (dAB > 0.0L)
            Nterm = dv(mk(Op::Atan, dv(mul(cst(sqrtl(dAB)), uId), S)),
                       cst(sqrtl(dAB)));
        else
            Nterm = dv(mk(Op::Atanh, dv(mul(cst(sqrtl(-dAB)), uId), S)),
                       cst(sqrtl(-dAB)));
        const Id M = add(mul(cst(B), Kterm), mul(cst(dAB), Nterm));
        inner = sub(dv(mul(aff, S), cst(B)),
                    mul(cst(ag.coef / B), M));
    }
    const Id F = mul(cst(kk / slope), inner);
    const Id dF = diff(F);
    const long double uscale = sqrtl(fabsl(A / B));
    int good = 0;
    for (long double tt : {0.13L, 0.37L, 0.61L, 0.83L,
                           1.21L, 1.73L, 2.39L, 3.1L,
                           -0.37L, -0.83L, -1.73L, -3.1L}) {
        const long double u = tt * uscale;
        if (A + B * u * u <= 0.0L) continue;
        const long double x = (u - shift) / slope;
        const long double fv = evalAtL(i, x);
        if (!std::isfinite(static_cast<double>(fv))) continue;
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(dvv))) return NIL;
        if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
            return NIL;
        ++good;
    }
    return good >= 3 ? F : NIL;
}

// Round 549 (cheap step; round 548 parts attempt archived after
// three unlanded sprints, sources restored to 547): cf*(a1*
// atan(G)+a0), G = sqrt(L+1)-sqrt(L) or its negative, L = p*x+q
// affine, p != 0 (Charlwood atan(sqrt(x+1)-sqrt(x))).  Angle
// identity: with sqrt(L) = tan(phi), sqrt(L+1)-sqrt(L) =
// sec(phi)-tan(phi) = tan(pi/4-phi/2), so atan(G) = s*(pi/4 -
// atan(sqrt(L))/2), s = +-1, and int atan(sqrt(L)) dx =
// ((L+1)*atan(sqrt(L))-sqrt(L))/p.  Direct formula, no
// re-dispatch; only on NIL from antiderImpl, first among the
// late rules.  Sampled derivative gate at L-points > 0; refuses
// parameters, free y/z/u, radicands not affine with equal slope
// and intercepts differing by exactly 1, and any coefficient
// other than +-1 on the roots (the identity breaks otherwise).
// Domain/branch: L >= 0, exactly the integrand's; principal
// atan/sqrt, identity holds on the whole domain (phi in
// [0,pi/2), pi/4-phi/2 in (-pi/4,pi/4]).
template <typename TT> inline Id Engine::atanRootDiffAntiderT(Id i, int depth) {
    (void)depth;
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    long double cf = 1.0L;
    Id core = NIL;
    std::function<bool(Id, int, int)> flat = [&](Id f, int sign, int d) -> bool {
        if (d > 16) return false;
        const Node fn = t[f];
        if (fn.op == Op::Mul)
            return flat(fn.a, sign, d + 1) && flat(fn.b, sign, d + 1);
        if (fn.op == Op::Div && !t[fn.b].hasX)
            return flat(fn.a, sign, d + 1) && flat(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) return flat(fn.a, -sign, d + 1);
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            const long double v = evalAtL(f, 0.37L);
            if (v == 0.0L || !std::isfinite(static_cast<double>(v)))
                return false;
            cf = sign > 0 ? cf * v : cf / v;
            return std::isfinite(static_cast<double>(cf)) && cf != 0.0L;
        }
        if (sign < 0 || core != NIL) return false;
        core = f;
        return true;
    };
    if (!flat(i, 1, 0) || core == NIL) return NIL;
    struct AAff { long double coef = 0, konst = 0; Id g = NIL; bool has = false; };
    std::function<bool(Id, AAff&, int)> parseA =
        [&](Id f, AAff& out, int d) -> bool {
        if (d > 12) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            out.konst = evalAtL(f, 0.37L);
            return std::isfinite(static_cast<double>(out.konst));
        }
        if (fn.op == Op::Atan) {
            out.has = true; out.coef = 1.0L; out.g = fn.a;
            return true;
        }
        if (fn.op == Op::Neg) {
            if (!parseA(fn.a, out, d + 1)) return false;
            out.coef = -out.coef; out.konst = -out.konst;
            return true;
        }
        if (fn.op == Op::Add || fn.op == Op::Sub) {
            AAff A, B;
            if (!parseA(fn.a, A, d + 1) || !parseA(fn.b, B, d + 1))
                return false;
            if (A.has && B.has) return false;
            const long double sgn = fn.op == Op::Add ? 1.0L : -1.0L;
            out.has = A.has || B.has;
            out.g = A.has ? A.g : B.g;
            out.coef = A.coef + sgn * B.coef;
            out.konst = A.konst + sgn * B.konst;
            return true;
        }
        if (fn.op == Op::Mul || fn.op == Op::Div) {
            const Id num = fn.a, den = fn.b;
            if (!t[den].hasX && !hasParam(den)) {
                const long double k = evalAtL(den, 0.37L);
                if (k == 0.0L || !std::isfinite(static_cast<double>(k)))
                    return false;
                if (!parseA(num, out, d + 1)) return false;
                const long double s = fn.op == Op::Mul ? k : 1.0L / k;
                out.coef *= s; out.konst *= s;
                return true;
            }
            if (fn.op == Op::Mul && !t[num].hasX && !hasParam(num)) {
                const long double k = evalAtL(num, 0.37L);
                if (!std::isfinite(static_cast<double>(k))) return false;
                if (!parseA(den, out, d + 1)) return false;
                out.coef *= k; out.konst *= k;
                return true;
            }
            return false;
        }
        return false;
    };
    AAff ag;
    if (!parseA(core, ag, 0) || !ag.has || ag.coef == 0.0L) return NIL;
    // G: exactly two signed roots of affine radicands.
    struct Root { long double sign, p, q; };
    std::vector<Root> roots;
    std::function<bool(Id, long double, int)> parseG =
        [&](Id f, long double sign, int d) -> bool {
        if (d > 8 || roots.size() > 2) return false;
        const Node fn = t[f];
        if (fn.op == Op::Add)
            return parseG(fn.a, sign, d + 1) && parseG(fn.b, sign, d + 1);
        if (fn.op == Op::Sub)
            return parseG(fn.a, sign, d + 1) && parseG(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) return parseG(fn.a, -sign, d + 1);
        Id rad = NIL;
        if (fn.op == Op::Sqrt) rad = fn.a;
        else if (fn.op == Op::Pow && !t[fn.b].hasX && !hasParam(fn.b) &&
                 fabsl(evalAtL(fn.b, 0.37L) - 0.5L) < 1.0e-12L)
            rad = fn.a;
        else return false;
        long double p, q;
        if (!linT<long double>(rad, p, q) || p == 0.0L) return false;
        roots.push_back({sign, p, q});
        return roots.size() <= 2;
    };
    if (!parseG(ag.g, 1.0L, 0) || roots.size() != 2) return NIL;
    const Root *pos = nullptr, *neg = nullptr;
    for (const Root& r : roots) (r.sign > 0 ? pos : neg) = &r;
    if (!pos || !neg) return NIL;
    const long double p = pos->p;
    if (fabsl(neg->p - p) > 1.0e-12L * std::max(1.0L, fabsl(p)))
        return NIL;
    const long double dq = pos->q - neg->q;
    long double s, q;
    if (fabsl(dq - 1.0L) < 1.0e-12L) { s = 1.0L; q = neg->q; }
    else if (fabsl(dq + 1.0L) < 1.0e-12L) { s = -1.0L; q = pos->q; }
    else return NIL;
    const Id L = add(mul(cst(p), X), cst(q));
    const Id sq = mk(Op::Sqrt, L);
    const long double pi = acosl(-1.0L);
    const Id thetaInt = sub(
        mul(cst(pi / 4.0L), X),
        dv(sub(mul(add(L, cst(1.0L)), mk(Op::Atan, sq)), sq),
           cst(2.0L * p)));
    const Id F = mul(cst(cf),
                     add(mul(cst(ag.coef * s), thetaInt),
                         mul(cst(ag.konst), X)));
    const Id dF = diff(F);
    int good = 0;
    for (long double Lv : {0.13L, 0.37L, 0.83L, 1.73L, 3.1L, 6.7L}) {
        const long double x = (Lv - q) / p;
        const long double fv = evalAtL(i, x);
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(fv)) ||
            !std::isfinite(static_cast<double>(dvv)))
            return NIL;
        if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
            return NIL;
        ++good;
    }
    return good >= 3 ? F : NIL;
}

// Round 550 (cheap step): cf*(a1*T(G)+a0), T = asin/acos/atan,
// G = u/sqrt(A+B*u^2), u = alpha*x+beta affine (alpha != 0),
// A != 0 (Charlwood asin(x/sqrt(1-x^2))).  Parts once:
// G' = A/(A+B*u^2)^(3/2); with D = B-1, R = sqrt(A+D*u^2),
// d/du asin(G) = A/((A+B*u^2)*R) on the real domain |G| <= 1
// (acos negated), and d/du atan(G) = A/(sqrt(A+B*u^2)*(A+(B+1)
// *u^2)).  Either way the parts remainder is (A/2)*J with
// J' = 2/(C*w^2-A), w = R, C = B (asin/acos) or w =
// sqrt(A+B*u^2), C = B+1 (atan): J = -2w/A (C = 0),
// ln|(w-c)/(w+c)|/(C*c), c = sqrt(A/C) (A/C > 0), or
// 2*atan(w/c)/(C*c), c = sqrt(-A/C) (A/C < 0).  Degenerate
// w-constant cases B = 1 (asin/acos) and B = 0 (atan) take
// J = ln|A+u^2|/sqrt(A), A > 0.  Direct formula, no
// re-dispatch; only on NIL from antiderImpl, after round 549.
// Sampled derivative gate on the real domain; refuses
// parameters, free y/z/u, A = 0, A,B both negative, and any
// G not affine over the root of a quadratic A+B*u^2.
// Domain/branch: exactly the integrand's (A+B*u^2 > 0, plus
// |G| <= 1 for asin/acos); principal branches throughout.
template <typename TT> inline Id Engine::invTrigRatioQuadAntiderT(Id i, int depth) {
    (void)depth;
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    long double cf = 1.0L;
    Id core = NIL;
    std::function<bool(Id, int, int)> flat = [&](Id f, int sign, int d) -> bool {
        if (d > 16) return false;
        const Node fn = t[f];
        if (fn.op == Op::Mul)
            return flat(fn.a, sign, d + 1) && flat(fn.b, sign, d + 1);
        if (fn.op == Op::Div && !t[fn.b].hasX)
            return flat(fn.a, sign, d + 1) && flat(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) return flat(fn.a, -sign, d + 1);
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            const long double v = evalAtL(f, 0.37L);
            if (v == 0.0L || !std::isfinite(static_cast<double>(v)))
                return false;
            cf = sign > 0 ? cf * v : cf / v;
            return std::isfinite(static_cast<double>(cf)) && cf != 0.0L;
        }
        if (sign < 0 || core != NIL) return false;
        core = f;
        return true;
    };
    if (!flat(i, 1, 0) || core == NIL) return NIL;
    struct AAff { long double coef = 0, konst = 0; Id g = NIL; Op op = Op::Asin; bool has = false; };
    std::function<bool(Id, AAff&, int)> parseA =
        [&](Id f, AAff& out, int d) -> bool {
        if (d > 12) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            out.konst = evalAtL(f, 0.37L);
            return std::isfinite(static_cast<double>(out.konst));
        }
        if (fn.op == Op::Asin || fn.op == Op::Acos || fn.op == Op::Atan) {
            out.has = true; out.coef = 1.0L; out.g = fn.a; out.op = fn.op;
            return true;
        }
        if (fn.op == Op::Neg) {
            if (!parseA(fn.a, out, d + 1)) return false;
            out.coef = -out.coef; out.konst = -out.konst;
            return true;
        }
        if (fn.op == Op::Add || fn.op == Op::Sub) {
            AAff A, B;
            if (!parseA(fn.a, A, d + 1) || !parseA(fn.b, B, d + 1))
                return false;
            if (A.has && B.has) return false;
            const long double sgn = fn.op == Op::Add ? 1.0L : -1.0L;
            out.has = A.has || B.has;
            out.g = A.has ? A.g : B.g;
            out.op = A.has ? A.op : B.op;
            out.coef = A.coef + sgn * B.coef;
            out.konst = A.konst + sgn * B.konst;
            return true;
        }
        if (fn.op == Op::Mul || fn.op == Op::Div) {
            const Id num = fn.a, den = fn.b;
            if (!t[den].hasX && !hasParam(den)) {
                const long double k = evalAtL(den, 0.37L);
                if (k == 0.0L || !std::isfinite(static_cast<double>(k)))
                    return false;
                if (!parseA(num, out, d + 1)) return false;
                const long double s = fn.op == Op::Mul ? k : 1.0L / k;
                out.coef *= s; out.konst *= s;
                return true;
            }
            if (fn.op == Op::Mul && !t[num].hasX && !hasParam(num)) {
                const long double k = evalAtL(num, 0.37L);
                if (!std::isfinite(static_cast<double>(k))) return false;
                if (!parseA(den, out, d + 1)) return false;
                out.coef *= k; out.konst *= k;
                return true;
            }
            return false;
        }
        return false;
    };
    AAff ag;
    if (!parseA(core, ag, 0) || !ag.has || ag.coef == 0.0L) return NIL;
    // G = cfG * (alpha*x+beta) / sqrt(Q(x)), Q quadratic/constant.
    long double cfG = 1.0L, alpha = 0.0L, beta = 0.0L;
    bool haveNum = false, haveQuad = false;
    Id quad = NIL;
    std::function<bool(Id, int, int)> parseG =
        [&](Id f, int sign, int d) -> bool {
        if (d > 12) return false;
        const Node fn = t[f];
        if (fn.op == Op::Mul)
            return parseG(fn.a, sign, d + 1) && parseG(fn.b, sign, d + 1);
        if (fn.op == Op::Div)
            return parseG(fn.a, sign, d + 1) && parseG(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) return parseG(fn.a, -sign, d + 1);
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            const long double v = evalAtL(f, 0.37L);
            if (v == 0.0L || !std::isfinite(static_cast<double>(v)))
                return false;
            cfG = sign > 0 ? cfG * v : cfG / v;
            return std::isfinite(static_cast<double>(cfG)) && cfG != 0.0L;
        }
        Id rad = NIL;
        long double e = 0.0L;
        if (fn.op == Op::Sqrt) { rad = fn.a; e = 0.5L; }
        else if (fn.op == Op::Pow && !t[fn.b].hasX && !hasParam(fn.b)) {
            rad = fn.a; e = evalAtL(fn.b, 0.37L);
        } else if (fn.op == Op::PowI && t[fn.a].op == Op::Sqrt) {
            rad = t[fn.a].a; e = 0.5L * fn.n;
        }
        if (rad != NIL && fabsl(fabsl(e) - 0.5L) < 1.0e-12L) {
            if (sign * e > 0.0L || haveQuad) return false;
            haveQuad = true; quad = rad;
            return true;
        }
        if (sign < 0 || haveNum) return false;
        long double a, b;
        if (!linT<long double>(f, a, b) || a == 0.0L) return false;
        haveNum = true; alpha = a; beta = b;
        return true;
    };
    if (!parseG(ag.g, 1, 0) || !haveNum || !haveQuad) return NIL;
    alpha *= cfG; beta *= cfG;
    std::vector<long double> pc;
    if (!polyCoefT<long double>(quad, pc)) return NIL;
    while (pc.size() > 1 && pc.back() == 0.0L) pc.pop_back();
    long double A, B;
    if (pc.size() == 1) { A = pc[0]; B = 0.0L; }
    else if (pc.size() == 3) {
        B = pc[2] / (alpha * alpha);
        const long double lin = pc[1] / alpha -
            2.0L * pc[2] * beta / (alpha * alpha);
        A = pc[0] - pc[1] * beta / alpha +
            pc[2] * beta * beta / (alpha * alpha);
        const long double scale = std::max(
            {1.0L, fabsl(pc[2]), fabsl(pc[1]), fabsl(pc[0]),
             fabsl(A), fabsl(B)});
        if (fabsl(lin) > 1.0e-11L * scale) return NIL;
    } else return NIL;
    if (A == 0.0L || (A < 0.0L && B < 0.0L)) return NIL;
    const Id uId = add(mul(cst(alpha), X), cst(beta));
    const long double scAB = std::max({1.0L, fabsl(A), fabsl(B)});
    const bool isAtan = ag.op == Op::Atan;
    const long double Cq = isAtan ? B + 1.0L : B;
    const bool degen = isAtan ? fabsl(B) <= 1.0e-12L * scAB
                              : fabsl(B - 1.0L) <= 1.0e-12L * scAB;
    Id J;
    if (degen) {
        if (A <= 0.0L) return NIL;
        J = dv(mk(Op::Ln, mk(Op::Abs, add(cst(A), mul(uId, uId)))),
               cst(sqrtl(A)));
    } else {
        const long double Dw = isAtan ? B : B - 1.0L;
        const Id w = mk(Op::Sqrt,
                        add(cst(A), mul(cst(Dw), mul(uId, uId))));
        if (fabsl(Cq) <= 1.0e-12L * scAB) {
            J = dv(mul(cst(-2.0L), w), cst(A));
        } else if (A / Cq > 0.0L) {
            const long double c = sqrtl(A / Cq);
            J = dv(mk(Op::Ln, mk(Op::Abs,
                                 dv(sub(w, cst(c)), add(w, cst(c))))),
                   cst(Cq * c));
        } else {
            const long double c = sqrtl(-A / Cq);
            J = dv(mul(cst(2.0L), mk(Op::Atan, dv(w, cst(c)))),
                   cst(Cq * c));
        }
    }
    const long double sgn = ag.op == Op::Acos ? -1.0L : 1.0L;
    const Id inner = dv(sub(mul(uId, mk(ag.op, ag.g)),
                            mul(cst(sgn * A / 2.0L), J)),
                        cst(alpha));
    const Id F = mul(cst(cf),
                     add(mul(cst(ag.coef), inner),
                         mul(cst(ag.konst), X)));
    const Id dF = diff(F);
    const long double uscale = B != 0.0L ? sqrtl(fabsl(A / B))
                                         : sqrtl(fabsl(A));
    int good = 0;
    for (long double tt : {0.13L, 0.37L, 0.61L, 0.83L,
                           1.21L, 1.73L, 2.39L, 3.1L,
                           -0.37L, -0.83L, -1.73L, -3.1L}) {
        const long double u = tt * uscale;
        if (A + B * u * u <= 0.0L) continue;
        if (!isAtan && fabsl(u) > 0.999L * sqrtl(A + B * u * u))
            continue;
        const long double x = (u - beta) / alpha;
        const long double fv = evalAtL(i, x);
        if (!std::isfinite(static_cast<double>(fv))) continue;
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(dvv))) return NIL;
        if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
            return NIL;
        ++good;
    }
    return good >= 3 ? F : NIL;
}

// Round 551 (cheap step): cf*u*ln(p*u+q*w)/w, u = alpha*x+beta
// affine (alpha != 0), w = sqrt(A+B*u^2), A,B != 0, p,q != 0
// (Charlwood x*ln(x+sqrt(1-x^2))/sqrt(1-x^2)).  Parts once with
// int u/w du = w/B: L' = (p+q*B*u/w)/(p*u+q*w), and rationalizing
// (w/B)*L' = (p*q*A + D*u*w)/(B*(q^2*A + D*u^2)) with
// D = q^2*B - p^2.  The u*w part substitutes w (u du = w dw/B)
// into w - A*p^2*J2(w), so with J1' = 1/(q^2*A + D*t^2) and
// J2' = 1/(p^2*A + D*t^2) (atan / log|.| / linear by the sign of
// P*D, P = q^2*A resp. p^2*A):
//   F = cf/alpha * ((w/B)*L - w/B - (p*q*A/B)*J1(u)
//                   + (A*p^2/B)*J2(w)).
// B = 1, p = q = 1 (D = 0) reduces to w*L - u, the asinh form.
// Direct formula, no re-dispatch; only on NIL from antiderImpl,
// after round 550.  Sampled derivative gate on the real domain;
// refuses parameters, free y/z/u, A = 0, B = 0, A,B both
// negative, and any factor shape outside cf*u*ln(p*u+q*w)/w
// (root spellings sqrt(Q)/(Q)^(1/2)/(Q)^(-1/2), ln root radicand
// a positive multiple of Q).  Domain/branch: exactly the
// integrand's (A+B*u^2 > 0 and p*u+q*w > 0); principal sqrt/ln,
// log|.| pieces of J are antiderivatives on each interval of
// that domain (their poles sit on or outside its boundary).
template <typename TT> inline Id Engine::lnRootQuadAntiderT(Id i, int depth) {
    (void)depth;
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    long double cf = 1.0L;
    struct Fac { Id id; int sign; };
    std::vector<Fac> facs;
    std::function<bool(Id, int, int)> flat = [&](Id f, int sign, int d) -> bool {
        if (d > 16) return false;
        const Node fn = t[f];
        if (fn.op == Op::Mul)
            return flat(fn.a, sign, d + 1) && flat(fn.b, sign, d + 1);
        if (fn.op == Op::Div)
            return flat(fn.a, sign, d + 1) && flat(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) {
            cf = -cf;
            return flat(fn.a, sign, d + 1);
        }
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            const long double v = evalAtL(f, 0.37L);
            if (v == 0.0L || !std::isfinite(static_cast<double>(v)))
                return false;
            cf = sign > 0 ? cf * v : cf / v;
            return std::isfinite(static_cast<double>(cf)) && cf != 0.0L;
        }
        facs.push_back({f, sign});
        return facs.size() <= 3;
    };
    if (!flat(i, 1, 0) || facs.size() != 3) return NIL;
    Id lnId = NIL, quad = NIL;
    long double alpha = 0.0L, beta = 0.0L;
    bool haveLin = false;
    for (const Fac& fc : facs) {
        const Node fn = t[fc.id];
        if (fn.op == Op::Ln && fc.sign > 0 && lnId == NIL) {
            lnId = fn.a;
            continue;
        }
        Id rad = NIL;
        long double e = 0.0L;
        if (fn.op == Op::Sqrt) { rad = fn.a; e = 0.5L; }
        else if (fn.op == Op::Pow && !t[fn.b].hasX && !hasParam(fn.b)) {
            rad = fn.a; e = evalAtL(fn.b, 0.37L);
        } else if (fn.op == Op::PowI && t[fn.a].op == Op::Sqrt) {
            rad = t[fn.a].a; e = 0.5L * fn.n;
        }
        if (rad != NIL && fabsl(fc.sign * e + 0.5L) < 1.0e-12L) {
            if (quad != NIL) return NIL;
            quad = rad;
            continue;
        }
        if (fc.sign < 0 || haveLin) return NIL;
        if (!linT<long double>(fc.id, alpha, beta) || alpha == 0.0L)
            return NIL;
        haveLin = true;
    }
    if (lnId == NIL || quad == NIL || !haveLin) return NIL;
    std::vector<long double> pc;
    if (!polyCoefT<long double>(quad, pc)) return NIL;
    while (pc.size() > 1 && pc.back() == 0.0L) pc.pop_back();
    if (pc.size() != 3) return NIL;
    const long double B = pc[2] / (alpha * alpha);
    const long double lin = pc[1] / alpha -
        2.0L * pc[2] * beta / (alpha * alpha);
    const long double A = pc[0] - pc[1] * beta / alpha +
        pc[2] * beta * beta / (alpha * alpha);
    const long double scale = std::max(
        {1.0L, fabsl(pc[2]), fabsl(pc[1]), fabsl(pc[0]),
         fabsl(A), fabsl(B)});
    if (fabsl(lin) > 1.0e-11L * scale) return NIL;
    if (fabsl(A) <= 1.0e-12L * scale || fabsl(B) <= 1.0e-12L * scale)
        return NIL;
    if (A < 0.0L && B < 0.0L) return NIL;
    // ln argument: p*u + q*w, w = sqrt(Q); root radicand may be
    // a positive multiple k*Q (q absorbs sqrt(k)).
    long double linA = 0.0L, linB = 0.0L, qRaw = 0.0L;
    bool haveLinT = false, haveRootT = false;
    std::vector<long double> pc2;
    std::function<bool(Id, long double, int)> parseArg =
        [&](Id f, long double coef, int d) -> bool {
        if (d > 12) return false;
        const Node fn = t[f];
        if (fn.op == Op::Add)
            return parseArg(fn.a, coef, d + 1) &&
                   parseArg(fn.b, coef, d + 1);
        if (fn.op == Op::Sub)
            return parseArg(fn.a, coef, d + 1) &&
                   parseArg(fn.b, -coef, d + 1);
        if (fn.op == Op::Neg) return parseArg(fn.a, -coef, d + 1);
        if (fn.op == Op::Mul || fn.op == Op::Div) {
            const Id num = fn.a, den = fn.b;
            if (!t[den].hasX && !hasParam(den)) {
                const long double k = evalAtL(den, 0.37L);
                if (k == 0.0L || !std::isfinite(static_cast<double>(k)))
                    return false;
                return parseArg(num, coef * (fn.op == Op::Mul ? k : 1.0L / k),
                                d + 1);
            }
            if (fn.op == Op::Mul && !t[num].hasX && !hasParam(num)) {
                const long double k = evalAtL(num, 0.37L);
                if (!std::isfinite(static_cast<double>(k))) return false;
                return parseArg(den, coef * k, d + 1);
            }
            return false;
        }
        Id rad = NIL;
        long double e = 0.0L;
        if (fn.op == Op::Sqrt) { rad = fn.a; e = 0.5L; }
        else if (fn.op == Op::Pow && !t[fn.b].hasX && !hasParam(fn.b)) {
            rad = fn.a; e = evalAtL(fn.b, 0.37L);
        } else if (fn.op == Op::PowI && t[fn.a].op == Op::Sqrt) {
            rad = t[fn.a].a; e = 0.5L * fn.n;
        }
        if (rad != NIL && fabsl(e - 0.5L) < 1.0e-12L) {
            if (haveRootT) return false;
            if (!polyCoefT<long double>(rad, pc2)) return false;
            while (pc2.size() > 1 && pc2.back() == 0.0L) pc2.pop_back();
            haveRootT = true;
            qRaw = coef;
            return true;
        }
        long double a, b;
        if (!linT<long double>(f, a, b)) return false;
        haveLinT = true;
        linA += coef * a;
        linB += coef * b;
        return true;
    };
    if (!parseArg(lnId, 1.0L, 0) || !haveLinT || !haveRootT) return NIL;
    const long double p = linA / alpha;
    if (p == 0.0L || !std::isfinite(static_cast<double>(p))) return NIL;
    if (fabsl(linB - p * beta) >
        1.0e-11L * std::max({1.0L, fabsl(linB), fabsl(p * beta)}))
        return NIL;
    // pc2 = k * pc with k > 0.
    long double kMul = 0.0L;
    {
        std::size_t imax = 0;
        for (std::size_t j = 1; j < pc.size(); ++j)
            if (fabsl(pc[j]) > fabsl(pc[imax])) imax = j;
        if (imax >= pc2.size() || pc[imax] == 0.0L) return NIL;
        kMul = pc2[imax] / pc[imax];
        if (!(kMul > 0.0L) || !std::isfinite(static_cast<double>(kMul)))
            return NIL;
        const std::size_t n = std::max(pc.size(), pc2.size());
        for (std::size_t j = 0; j < n; ++j) {
            const long double v1 = j < pc.size() ? pc[j] : 0.0L;
            const long double v2 = j < pc2.size() ? pc2[j] : 0.0L;
            if (fabsl(v2 - kMul * v1) >
                1.0e-11L * std::max({1.0L, fabsl(v2), fabsl(kMul * v1)}))
                return NIL;
        }
    }
    const long double q = qRaw * sqrtl(kMul);
    if (q == 0.0L || !std::isfinite(static_cast<double>(q))) return NIL;
    const long double D = q * q * B - p * p;
    const Id uId = add(mul(cst(alpha), X), cst(beta));
    const Id wId = mk(Op::Sqrt,
                      add(cst(A), mul(cst(B), mul(uId, uId))));
    const Id LId = mk(Op::Ln, add(mul(cst(p), uId), mul(cst(q), wId)));
    auto Jof = [&](Id tId, long double P) -> Id {
        const long double sc = std::max({1.0L, fabsl(P), fabsl(D)});
        if (fabsl(D) <= 1.0e-12L * sc) return dv(tId, cst(P));
        if (P * D > 0.0L)
            return dv(mk(Op::Atan,
                         mul(cst(sqrtl(D / P)), tId)),
                      cst(sqrtl(P * D)));
        const long double kk = sqrtl(-D / P);
        const long double sgn = P > 0.0L ? 1.0L : -1.0L;
        return dv(mk(Op::Ln, mk(Op::Abs,
                                dv(add(cst(1.0L), mul(cst(kk), tId)),
                                   sub(cst(1.0L), mul(cst(kk), tId))))),
                  cst(sgn * 2.0L * sqrtl(-P * D)));
    };
    const Id inner = sub(
        sub(dv(mul(wId, LId), cst(B)), dv(wId, cst(B))),
        sub(dv(mul(cst(p * q * A / B), Jof(uId, q * q * A)), cst(1.0L)),
            dv(mul(cst(A * p * p / B), Jof(wId, p * p * A)), cst(1.0L))));
    const Id F = mul(cst(cf / alpha), inner);
    const Id dF = diff(F);
    const long double uscale = sqrtl(fabsl(A / B));
    int good = 0;
    for (long double tt : {0.13L, 0.37L, 0.61L, 0.83L,
                           1.21L, 1.73L, 2.39L, 3.1L,
                           -0.13L, -0.37L, -0.61L, -0.83L,
                           -1.21L, -1.73L, -2.39L, -3.1L}) {
        const long double u = tt * uscale;
        if (A + B * u * u <= 0.0L) continue;
        const long double w = sqrtl(A + B * u * u);
        if (p * u + q * w <= 0.0L) continue;
        const long double x = (u - beta) / alpha;
        const long double fv = evalAtL(i, x);
        if (!std::isfinite(static_cast<double>(fv))) continue;
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(dvv))) return NIL;
        if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
            return NIL;
        ++good;
    }
    return good >= 3 ? F : NIL;
}

// Round 552 (cheap step): cf * ln(a + b*u*w), u = alpha*x + beta
// affine, w = sqrt(A + B*u^2), a,b,A,B all nonzero (Charlwood
// ln(1 + x*sqrt(1+x^2))). Parts once: int ln(a+b*u*w) du =
// u*L - int u*L' du, and rationalising u*L' =
// b*u*(A+2*B*u^2)/(w*(a+b*u*w)) splits it into a rational piece
// in u, P1 = b^2*u^2*(A+2*B*u^2)/(B*b^2*u^4 + A*b^2*u^2 - a^2),
// minus a*u*(A+2*B*u^2)/(den4*w) with the same den4; the latter
// under s = w (u^2 = (s^2-A)/B) is rational in s,
// a*b*(2*s^2-A)/(b^2*s^4 - A*b^2*s^2 - a^2*B). Both quartics go
// through ratIntegrateT + substX, so F = cf/alpha *
// (u*L - G1(u) + G2(w)). The pieces have ln|.| poles where den4
// vanishes inside the domain; they cancel in F (ln|.| is even
// about each pole, no constant jump), as in round 551.
// Domain/branch: exactly the integrand's (A+B*u^2 > 0 and
// a+b*u*w > 0), principal branches; sampled-derivative gate on
// the real domain, refusing parameters and free y/z/u.
template <typename TT> inline Id Engine::lnProdRootQuadAntiderT(Id i,
                                                               int depth) {
    (void)depth;
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    long double cf = 1.0L;
    Id lnArg = NIL;
    std::function<bool(Id, int, int)> flat = [&](Id f, int sign,
                                                 int d) -> bool {
        if (d > 16) return false;
        const Node fn = t[f];
        if (fn.op == Op::Mul)
            return flat(fn.a, sign, d + 1) && flat(fn.b, sign, d + 1);
        if (fn.op == Op::Div)
            return flat(fn.a, sign, d + 1) && flat(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) {
            cf = -cf;
            return flat(fn.a, sign, d + 1);
        }
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            const long double v = evalAtL(f, 0.37L);
            if (v == 0.0L || !std::isfinite(static_cast<double>(v)))
                return false;
            cf = sign > 0 ? cf * v : cf / v;
            return std::isfinite(static_cast<double>(cf)) && cf != 0.0L;
        }
        if (fn.op == Op::Ln && sign > 0 && lnArg == NIL) {
            lnArg = fn.a;
            return true;
        }
        return false;
    };
    if (!flat(i, 1, 0) || lnArg == NIL) return NIL;
    // ln argument: a + b*u*sqrt(Q), Q quadratic with Q = A + B*u^2.
    long double a = 0.0L, b = 0.0L, alpha = 0.0L, beta = 0.0L;
    std::vector<long double> pc;
    bool haveTerm = false;
    std::function<bool(Id, long double, int)> parseTerm =
        [&](Id f, long double coef, int d) -> bool {
        // One product term: coef * (affine) * sqrt(Q), any order,
        // constants folded into the coefficient.
        if (haveTerm) return false;
        long double k = coef, al = 0.0L, be = 0.0L;
        Id rad = NIL;
        bool haveLin = false;
        std::function<bool(Id, int, int)> fac = [&](Id g, int sign,
                                                    int dd) -> bool {
            if (dd > 16) return false;
            const Node gn = t[g];
            if (gn.op == Op::Mul)
                return fac(gn.a, sign, dd + 1) && fac(gn.b, sign, dd + 1);
            if (gn.op == Op::Div)
                return fac(gn.a, sign, dd + 1) && fac(gn.b, -sign, dd + 1);
            if (gn.op == Op::Neg) {
                k = -k;
                return fac(gn.a, sign, dd + 1);
            }
            if (!gn.hasX) {
                if (hasParam(g)) return false;
                const long double v = evalAtL(g, 0.37L);
                if (v == 0.0L || !std::isfinite(static_cast<double>(v)))
                    return false;
                k = sign > 0 ? k * v : k / v;
                return std::isfinite(static_cast<double>(k)) && k != 0.0L;
            }
            Id r = NIL;
            long double e = 0.0L;
            if (gn.op == Op::Sqrt) { r = gn.a; e = 0.5L; }
            else if (gn.op == Op::Pow && !t[gn.b].hasX &&
                     !hasParam(gn.b)) {
                r = gn.a; e = evalAtL(gn.b, 0.37L);
            } else if (gn.op == Op::PowI && t[gn.a].op == Op::Sqrt) {
                r = t[gn.a].a; e = 0.5L * gn.n;
            }
            if (r != NIL && fabsl(sign * e - 0.5L) < 1.0e-12L) {
                if (rad != NIL) return false;
                rad = r;
                return true;
            }
            if (sign < 0 || haveLin) return false;
            if (!linT<long double>(g, al, be) || al == 0.0L) return false;
            haveLin = true;
            return true;
        };
        if (!fac(f, 1, d) || !haveLin || rad == NIL) return false;
        if (!polyCoefT<long double>(rad, pc)) return false;
        while (pc.size() > 1 && pc.back() == 0.0L) pc.pop_back();
        if (pc.size() != 3) return false;
        alpha = al;
        beta = be;
        b = k;
        haveTerm = true;
        return true;
    };
    std::function<bool(Id, long double, int)> parseArg =
        [&](Id f, long double coef, int d) -> bool {
        if (d > 12) return false;
        const Node fn = t[f];
        if (fn.op == Op::Add)
            return parseArg(fn.a, coef, d + 1) &&
                   parseArg(fn.b, coef, d + 1);
        if (fn.op == Op::Sub)
            return parseArg(fn.a, coef, d + 1) &&
                   parseArg(fn.b, -coef, d + 1);
        if (fn.op == Op::Neg) return parseArg(fn.a, -coef, d + 1);
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v))) return false;
            a += coef * v;
            return true;
        }
        return parseTerm(f, coef, d);
    };
    if (!parseArg(lnArg, 1.0L, 0) || !haveTerm) return NIL;
    if (a == 0.0L || b == 0.0L ||
        !std::isfinite(static_cast<double>(a)) ||
        !std::isfinite(static_cast<double>(b)))
        return NIL;
    const long double B = pc[2] / (alpha * alpha);
    const long double lin = pc[1] / alpha -
        2.0L * pc[2] * beta / (alpha * alpha);
    const long double A = pc[0] - pc[1] * beta / alpha +
        pc[2] * beta * beta / (alpha * alpha);
    const long double scale = std::max(
        {1.0L, fabsl(pc[2]), fabsl(pc[1]), fabsl(pc[0]),
         fabsl(A), fabsl(B)});
    if (fabsl(lin) > 1.0e-11L * scale) return NIL;
    if (fabsl(A) <= 1.0e-12L * scale || fabsl(B) <= 1.0e-12L * scale)
        return NIL;
    if (A < 0.0L && B < 0.0L) return NIL;
    auto C = [](long double v) { return static_cast<TT>(v); };
    const std::vector<TT> N1{C(0.0L), C(0.0L), C(b * b * A), C(0.0L),
                             C(2.0L * B * b * b)};
    const std::vector<TT> D1{C(-a * a), C(0.0L), C(A * b * b), C(0.0L),
                             C(B * b * b)};
    const std::vector<TT> N2{C(-a * b * A), C(0.0L), C(2.0L * a * b)};
    const std::vector<TT> D2{C(-a * a * B), C(0.0L), C(-A * b * b),
                             C(0.0L), C(b * b)};
    const Id G1 = ratIntegrateT<TT>(N1, D1);
    if (G1 == NIL) return NIL;
    const Id G2 = ratIntegrateT<TT>(N2, D2);
    if (G2 == NIL) return NIL;
    const Id uId = add(mul(cst(alpha), X), cst(beta));
    const Id wId = mk(Op::Sqrt,
                      add(cst(A), mul(cst(B), mul(uId, uId))));
    const Id LId = mk(Op::Ln,
                      add(cst(a), mul(cst(b), mul(uId, wId))));
    std::unordered_map<Id, Id> m1, m2;
    const Id g1 = substX(G1, uId, m1);
    const Id g2 = substX(G2, wId, m2);
    if (g1 == NIL || g2 == NIL) return NIL;
    const Id inner = add(sub(mul(uId, LId), g1), g2);
    const Id F = mul(cst(cf / alpha), inner);
    const Id dF = diff(F);
    const long double uscale = sqrtl(fabsl(A / B));
    int good = 0;
    for (long double tt : {0.13L, 0.37L, 0.61L, 0.83L,
                           1.21L, 1.73L, 2.39L, 3.1L,
                           -0.13L, -0.37L, -0.61L, -0.83L,
                           -1.21L, -1.73L, -2.39L, -3.1L}) {
        const long double u = tt * uscale;
        if (A + B * u * u <= 0.0L) continue;
        const long double w = sqrtl(A + B * u * u);
        if (a + b * u * w <= 0.0L) continue;
        // Skip samples near the pieces' cancelling ln|.| poles.
        const long double den4 =
            B * b * b * u * u * u * u + A * b * b * u * u - a * a;
        const long double dscale = std::max(
            {1.0L, fabsl(B * b * b * u * u * u * u),
             fabsl(A * b * b * u * u), a * a});
        if (fabsl(den4) <= 1.0e-6L * dscale) continue;
        const long double x = (u - beta) / alpha;
        const long double fv = evalAtL(i, x);
        if (!std::isfinite(static_cast<double>(fv))) continue;
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(dvv))) return NIL;
        if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
            return NIL;
        ++good;
    }
    return good >= 3 ? F : NIL;
}

// Round 553 (cheap step): cf*(a1*L + a0)/(C + D*u^2)^(3/2), where
// u = x - h, L = ln(p*u + q*w), w = sqrt(A + B*u^2), p^2 = q^2*B
// (so L' = p/(q*w); Charlwood ln(x+sqrt(1+x^2))/(1-x^2)^(3/2),
// i.e. asinh(x)/(1-x^2)^(3/2); asinh/acosh spellings included).
// Parts once with int du/(C+D*u^2)^(3/2) = u/(C*sqrt(C+D*u^2))
// leaves K' = u/(s*w), s = sqrt(C+D*u^2), elementary:
// K = ln(sqrt(B)*s + sqrt(D)*w)/sqrt(B*D) for D > 0 and
// K = atan(sqrt(-D)*w/(sqrt(B)*s))/sqrt(-B*D) for D < 0.
// Domain/branch: exactly the integrand's (A+B*u^2 > 0,
// C+D*u^2 > 0, p*u+q*w > 0), principal branches; sampled-
// derivative gate on the real domain, refusing parameters and
// free y/z/u.
template <typename TT> inline Id Engine::lnRootQuadHalfPowAntiderT(Id i,
                                                                   int depth) {
    (void)depth;
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    long double cf = 1.0L;
    struct Fac { Id id; int sign; };
    std::vector<Fac> facs;
    std::function<bool(Id, int, int)> flat = [&](Id f, int sign, int d) -> bool {
        if (d > 16) return false;
        const Node fn = t[f];
        if (fn.op == Op::Mul)
            return flat(fn.a, sign, d + 1) && flat(fn.b, sign, d + 1);
        if (fn.op == Op::Div)
            return flat(fn.a, sign, d + 1) && flat(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) {
            cf = -cf;
            return flat(fn.a, sign, d + 1);
        }
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            const long double v = evalAtL(f, 0.37L);
            if (v == 0.0L || !std::isfinite(static_cast<double>(v)))
                return false;
            cf = sign > 0 ? cf * v : cf / v;
            return std::isfinite(static_cast<double>(cf)) && cf != 0.0L;
        }
        facs.push_back({f, sign});
        return facs.size() <= 4;
    };
    if (!flat(i, 1, 0) || facs.empty()) return NIL;
    // One factor affine in L, the rest powers of one quadratic
    // (positive multiples of each other) totalling exponent -3/2.
    long double a1 = 0.0L, a0 = 0.0L;
    Id lArg = NIL;
    Op lOp = Op::Ln;
    bool haveL = false;
    std::function<bool(Id, long double, int)> parseAffL =
        [&](Id f, long double coef, int d) -> bool {
        if (d > 12) return false;
        const Node fn = t[f];
        if (fn.op == Op::Add)
            return parseAffL(fn.a, coef, d + 1) &&
                   parseAffL(fn.b, coef, d + 1);
        if (fn.op == Op::Sub)
            return parseAffL(fn.a, coef, d + 1) &&
                   parseAffL(fn.b, -coef, d + 1);
        if (fn.op == Op::Neg) return parseAffL(fn.a, -coef, d + 1);
        if (fn.op == Op::Mul || fn.op == Op::Div) {
            if (!t[fn.b].hasX && !hasParam(fn.b)) {
                const long double k = evalAtL(fn.b, 0.37L);
                if (k == 0.0L || !std::isfinite(static_cast<double>(k)))
                    return false;
                return parseAffL(fn.a,
                                 coef * (fn.op == Op::Mul ? k : 1.0L / k),
                                 d + 1);
            }
            if (fn.op == Op::Mul && !t[fn.a].hasX && !hasParam(fn.a)) {
                const long double k = evalAtL(fn.a, 0.37L);
                if (!std::isfinite(static_cast<double>(k))) return false;
                return parseAffL(fn.b, coef * k, d + 1);
            }
            return false;
        }
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            const long double v = evalAtL(f, 0.37L);
            if (!std::isfinite(static_cast<double>(v))) return false;
            a0 += coef * v;
            return true;
        }
        if (fn.op == Op::Ln || fn.op == Op::Asinh || fn.op == Op::Acosh) {
            if (haveL && (lOp != fn.op || lArg != fn.a)) return false;
            haveL = true;
            lOp = fn.op;
            lArg = fn.a;
            a1 += coef;
            return true;
        }
        return false;
    };
    std::vector<long double> pcD;
    long double expTot = 0.0L;
    bool haveQuad = false;
    for (const Fac& fc : facs) {
        const Node fn = t[fc.id];
        Id rad = NIL;
        long double e = 0.0L;
        if (fn.op == Op::Sqrt) { rad = fn.a; e = 0.5L; }
        else if (fn.op == Op::Pow && !t[fn.b].hasX && !hasParam(fn.b)) {
            rad = fn.a; e = evalAtL(fn.b, 0.37L);
        } else if (fn.op == Op::PowI && t[fn.a].op == Op::Sqrt) {
            rad = t[fn.a].a; e = 0.5L * fn.n;
        }
        if (rad != NIL) {
            std::vector<long double> pc;
            if (!polyCoefT<long double>(rad, pc)) return NIL;
            while (pc.size() > 1 && pc.back() == 0.0L) pc.pop_back();
            if (pc.size() != 3) return NIL;
            const long double ee = fc.sign * e;
            if (!haveQuad) {
                pcD = pc;
                haveQuad = true;
            } else {
                // pc = k*pcD with k > 0; k^ee folds into cf.
                std::size_t imax = 0;
                for (std::size_t j = 1; j < pcD.size(); ++j)
                    if (fabsl(pcD[j]) > fabsl(pcD[imax])) imax = j;
                if (pcD[imax] == 0.0L) return NIL;
                const long double k = pc[imax] / pcD[imax];
                if (!(k > 0.0L) ||
                    !std::isfinite(static_cast<double>(k)))
                    return NIL;
                for (std::size_t j = 0; j < 3; ++j)
                    if (fabsl(pc[j] - k * pcD[j]) >
                        1.0e-11L * std::max({1.0L, fabsl(pc[j]),
                                             fabsl(k * pcD[j])}))
                        return NIL;
                cf *= powl(k, ee);
            }
            expTot += ee;
            continue;
        }
        if (fc.sign < 0) return NIL;
        if (!parseAffL(fc.id, 1.0L, 0)) return NIL;
    }
    if (!haveL || !haveQuad || a1 == 0.0L) return NIL;
    if (fabsl(expTot + 1.5L) > 1.0e-12L) return NIL;
    if (cf == 0.0L || !std::isfinite(static_cast<double>(cf)))
        return NIL;
    // Denominator quadratic C + D*u^2 about u = x - h.
    const long double D = pcD[2];
    if (D == 0.0L) return NIL;
    const long double h = -pcD[1] / (2.0L * D);
    const long double C = pcD[0] + pcD[1] * h + D * h * h;
    const long double dscale = std::max(
        {1.0L, fabsl(pcD[0]), fabsl(pcD[1]), fabsl(D), fabsl(C)});
    if (fabsl(C) <= 1.0e-12L * dscale) return NIL;
    // L: extract p, q, A, B with L' = p/(q*w), w = sqrt(A+B*u^2).
    long double p = 0.0L, q = 1.0L, A = 0.0L, B = 0.0L;
    if (lOp == Op::Asinh || lOp == Op::Acosh) {
        long double gam, del;
        if (!linT<long double>(lArg, gam, del) || gam == 0.0L)
            return NIL;
        if (fabsl(del + gam * h) >
            1.0e-11L * std::max({1.0L, fabsl(del), fabsl(gam * h)}))
            return NIL;
        p = gam;
        A = (lOp == Op::Asinh) ? 1.0L : -1.0L;
        B = gam * gam;
    } else {
        long double linA = 0.0L, linB = 0.0L, qRaw = 0.0L;
        bool haveLinT = false, haveRootT = false;
        std::vector<long double> pc2;
        std::function<bool(Id, long double, int)> parseArg =
            [&](Id f, long double coef, int d) -> bool {
            if (d > 12) return false;
            const Node fn = t[f];
            if (fn.op == Op::Add)
                return parseArg(fn.a, coef, d + 1) &&
                       parseArg(fn.b, coef, d + 1);
            if (fn.op == Op::Sub)
                return parseArg(fn.a, coef, d + 1) &&
                       parseArg(fn.b, -coef, d + 1);
            if (fn.op == Op::Neg) return parseArg(fn.a, -coef, d + 1);
            if (fn.op == Op::Mul || fn.op == Op::Div) {
                if (!t[fn.b].hasX && !hasParam(fn.b)) {
                    const long double k = evalAtL(fn.b, 0.37L);
                    if (k == 0.0L ||
                        !std::isfinite(static_cast<double>(k)))
                        return false;
                    return parseArg(
                        fn.a, coef * (fn.op == Op::Mul ? k : 1.0L / k),
                        d + 1);
                }
                if (fn.op == Op::Mul && !t[fn.a].hasX &&
                    !hasParam(fn.a)) {
                    const long double k = evalAtL(fn.a, 0.37L);
                    if (!std::isfinite(static_cast<double>(k)))
                        return false;
                    return parseArg(fn.b, coef * k, d + 1);
                }
                return false;
            }
            Id rad = NIL;
            long double e = 0.0L;
            if (fn.op == Op::Sqrt) { rad = fn.a; e = 0.5L; }
            else if (fn.op == Op::Pow && !t[fn.b].hasX &&
                     !hasParam(fn.b)) {
                rad = fn.a; e = evalAtL(fn.b, 0.37L);
            } else if (fn.op == Op::PowI && t[fn.a].op == Op::Sqrt) {
                rad = t[fn.a].a; e = 0.5L * fn.n;
            }
            if (rad != NIL && fabsl(e - 0.5L) < 1.0e-12L) {
                if (haveRootT) return false;
                if (!polyCoefT<long double>(rad, pc2)) return false;
                while (pc2.size() > 1 && pc2.back() == 0.0L)
                    pc2.pop_back();
                if (pc2.size() != 3) return false;
                haveRootT = true;
                qRaw = coef;
                return true;
            }
            long double aa, bb;
            if (!linT<long double>(f, aa, bb)) return false;
            haveLinT = true;
            linA += coef * aa;
            linB += coef * bb;
            return true;
        };
        if (!parseArg(lArg, 1.0L, 0) || !haveLinT || !haveRootT)
            return NIL;
        p = linA;
        q = qRaw;
        if (p == 0.0L || q == 0.0L) return NIL;
        if (fabsl(linB + p * h) >
            1.0e-11L * std::max({1.0L, fabsl(linB), fabsl(p * h)}))
            return NIL;
        B = pc2[2];
        A = pc2[0] + pc2[1] * h + B * h * h;
        const long double wscale = std::max(
            {1.0L, fabsl(pc2[0]), fabsl(pc2[1]), fabsl(B), fabsl(A)});
        if (fabsl(pc2[1] + 2.0L * B * h) > 1.0e-11L * wscale)
            return NIL;
        if (fabsl(A) <= 1.0e-12L * wscale ||
            fabsl(B) <= 1.0e-12L * wscale)
            return NIL;
    }
    if (!(B > 0.0L)) return NIL;
    if (fabsl(p * p - q * q * B) >
        1.0e-11L * std::max({1.0L, p * p, q * q * B}))
        return NIL;
    const Id uId = add(X, cst(-h));
    const Id sId = mk(Op::Sqrt,
                      add(cst(C), mul(cst(D), mul(uId, uId))));
    const Id wId = mk(Op::Sqrt,
                      add(cst(A), mul(cst(B), mul(uId, uId))));
    const Id LId = (lOp == Op::Ln)
        ? mk(Op::Ln, add(mul(cst(p), uId), mul(cst(q), wId)))
        : mk(lOp, mul(cst(p), uId));
    const Id KId = (D > 0.0L)
        ? dv(mk(Op::Ln, add(mul(cst(sqrtl(B)), sId),
                            mul(cst(sqrtl(D)), wId))),
             cst(sqrtl(B * D)))
        : dv(mk(Op::Atan, dv(mul(cst(sqrtl(-D)), wId),
                             mul(cst(sqrtl(B)), sId))),
             cst(sqrtl(-B * D)));
    const Id inner = sub(
        dv(mul(add(mul(cst(a1), LId), cst(a0)), uId),
           mul(cst(C), sId)),
        mul(cst(a1 * p / (q * C)), KId));
    const Id F = mul(cst(cf), inner);
    const Id dF = diff(F);
    const long double uscale =
        std::min(sqrtl(fabsl(C / D)), sqrtl(fabsl(A / B)));
    int good = 0;
    for (long double tt : {0.13L, 0.37L, 0.61L, 0.83L,
                           1.21L, 1.73L, 2.39L, 3.1L,
                           -0.13L, -0.37L, -0.61L, -0.83L,
                           -1.21L, -1.73L, -2.39L, -3.1L}) {
        const long double u = tt * uscale;
        if (A + B * u * u <= 0.0L || C + D * u * u <= 0.0L) continue;
        const long double w = sqrtl(A + B * u * u);
        if (lOp == Op::Ln && p * u + q * w <= 0.0L) continue;
        if (lOp == Op::Acosh && p * u < 1.0L) continue;
        const long double x = u + h;
        const long double fv = evalAtL(i, x);
        if (!std::isfinite(static_cast<double>(fv))) continue;
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(dvv))) return NIL;
        if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
            return NIL;
        ++good;
    }
    return good >= 3 ? F : NIL;
}

// Round 554 (cheap step): cf*(a1*T(G)+a0), T = asin/acos,
// G = k*(sqrt(L+c)-sqrt(L)), L = p*x+q affine (p != 0), c > 0,
// k != 0 (Charlwood asin(sqrt(x+1)-sqrt(x)); the atan sibling
// is round 549, the negative root order folds into k < 0).
// With t = (sqrt(L+c)+sqrt(L))/sqrt(c) >= 1, G = K/t for
// K = k*sqrt(c), and V = L+c/2 satisfies dV/dt = c*(t^4-1)/
// (2*t^3) = dL/dt, so parts in t gives int T(G) dL = V*T(G)
// +- R, + for asin and - for acos, where
//   R = K*c/4 * (w + (acos(|K|/t)/2 + |K|*w/(2*t^2))/|K|^3),
//   w = sqrt(t^2-K^2),
// from int (t^4+1)/(t^3*sqrt(t^2-K^2)) dt split as t/sqrt(.)
// plus 1/(t^3*sqrt(.)) (secant substitution).  Direct formula,
// no re-dispatch; only on NIL from antiderImpl, after round
// 553.  Sampled derivative gate on the real domain; refuses
// parameters, free y/z/u, radicands not affine with equal
// slope, unequal root coefficient magnitudes, and c = 0.
// Domain/branch: exactly the integrand's (L >= 0 and |G| <= 1,
// i.e. t >= max(1,|K|)); principal asin/acos/sqrt, and w is
// NaN exactly where |G| > 1, matching the integrand.
template <typename TT> inline Id Engine::asinAcosRootDiffAntiderT(Id i, int depth) {
    (void)depth;
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    long double cf = 1.0L;
    Id core = NIL;
    std::function<bool(Id, int, int)> flat = [&](Id f, int sign, int d) -> bool {
        if (d > 16) return false;
        const Node fn = t[f];
        if (fn.op == Op::Mul)
            return flat(fn.a, sign, d + 1) && flat(fn.b, sign, d + 1);
        if (fn.op == Op::Div && !t[fn.b].hasX)
            return flat(fn.a, sign, d + 1) && flat(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) return flat(fn.a, -sign, d + 1);
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            const long double v = evalAtL(f, 0.37L);
            if (v == 0.0L || !std::isfinite(static_cast<double>(v)))
                return false;
            cf = sign > 0 ? cf * v : cf / v;
            return std::isfinite(static_cast<double>(cf)) && cf != 0.0L;
        }
        if (sign < 0 || core != NIL) return false;
        core = f;
        return true;
    };
    if (!flat(i, 1, 0) || core == NIL) return NIL;
    struct AAff { long double coef = 0, konst = 0; Id g = NIL; Op op = Op::Asin; bool has = false; };
    std::function<bool(Id, AAff&, int)> parseA =
        [&](Id f, AAff& out, int d) -> bool {
        if (d > 12) return false;
        const Node fn = t[f];
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            out.konst = evalAtL(f, 0.37L);
            return std::isfinite(static_cast<double>(out.konst));
        }
        if (fn.op == Op::Asin || fn.op == Op::Acos) {
            out.has = true; out.coef = 1.0L; out.g = fn.a; out.op = fn.op;
            return true;
        }
        if (fn.op == Op::Neg) {
            if (!parseA(fn.a, out, d + 1)) return false;
            out.coef = -out.coef; out.konst = -out.konst;
            return true;
        }
        if (fn.op == Op::Add || fn.op == Op::Sub) {
            AAff A, B;
            if (!parseA(fn.a, A, d + 1) || !parseA(fn.b, B, d + 1))
                return false;
            if (A.has && B.has) return false;
            const long double sgn = fn.op == Op::Add ? 1.0L : -1.0L;
            out.has = A.has || B.has;
            out.g = A.has ? A.g : B.g;
            out.op = A.has ? A.op : B.op;
            out.coef = A.coef + sgn * B.coef;
            out.konst = A.konst + sgn * B.konst;
            return true;
        }
        if (fn.op == Op::Mul || fn.op == Op::Div) {
            const Id num = fn.a, den = fn.b;
            if (!t[den].hasX && !hasParam(den)) {
                const long double k = evalAtL(den, 0.37L);
                if (k == 0.0L || !std::isfinite(static_cast<double>(k)))
                    return false;
                if (!parseA(num, out, d + 1)) return false;
                const long double s = fn.op == Op::Mul ? k : 1.0L / k;
                out.coef *= s; out.konst *= s;
                return true;
            }
            if (fn.op == Op::Mul && !t[num].hasX && !hasParam(num)) {
                const long double k = evalAtL(num, 0.37L);
                if (!std::isfinite(static_cast<double>(k))) return false;
                if (!parseA(den, out, d + 1)) return false;
                out.coef *= k; out.konst *= k;
                return true;
            }
            return false;
        }
        return false;
    };
    AAff ag;
    if (!parseA(core, ag, 0) || !ag.has || ag.coef == 0.0L) return NIL;
    // G: exactly two signed roots of affine radicands, equal
    // coefficient magnitudes (the magnitude folds into k).
    struct Root { long double mult, p, q; };
    std::vector<Root> roots;
    std::function<bool(Id, long double, int)> parseG =
        [&](Id f, long double mult, int d) -> bool {
        if (d > 12 || roots.size() > 2) return false;
        const Node fn = t[f];
        if (fn.op == Op::Add)
            return parseG(fn.a, mult, d + 1) && parseG(fn.b, mult, d + 1);
        if (fn.op == Op::Sub)
            return parseG(fn.a, mult, d + 1) && parseG(fn.b, -mult, d + 1);
        if (fn.op == Op::Neg) return parseG(fn.a, -mult, d + 1);
        if (fn.op == Op::Mul || fn.op == Op::Div) {
            const Id num = fn.a, den = fn.b;
            if (!t[den].hasX && !hasParam(den)) {
                const long double k = evalAtL(den, 0.37L);
                if (k == 0.0L || !std::isfinite(static_cast<double>(k)))
                    return false;
                const long double s = fn.op == Op::Mul ? k : 1.0L / k;
                return parseG(num, mult * s, d + 1);
            }
            if (fn.op == Op::Mul && !t[num].hasX && !hasParam(num)) {
                const long double k = evalAtL(num, 0.37L);
                if (k == 0.0L || !std::isfinite(static_cast<double>(k)))
                    return false;
                return parseG(den, mult * k, d + 1);
            }
            return false;
        }
        Id rad = NIL;
        if (fn.op == Op::Sqrt) rad = fn.a;
        else if (fn.op == Op::Pow && !t[fn.b].hasX && !hasParam(fn.b) &&
                 fabsl(evalAtL(fn.b, 0.37L) - 0.5L) < 1.0e-12L)
            rad = fn.a;
        else return false;
        long double p, q;
        if (!linT<long double>(rad, p, q) || p == 0.0L) return false;
        roots.push_back({mult, p, q});
        return roots.size() <= 2;
    };
    if (!parseG(ag.g, 1.0L, 0) || roots.size() != 2) return NIL;
    const Root *pos = nullptr, *neg = nullptr;
    for (const Root& r : roots) (r.mult > 0 ? pos : neg) = &r;
    if (!pos || !neg) return NIL;
    const long double p = pos->p;
    if (fabsl(neg->p - p) > 1.0e-12L * std::max(1.0L, fabsl(p)))
        return NIL;
    const long double m = pos->mult;
    if (fabsl(neg->mult + m) > 1.0e-12L * std::max(1.0L, fabsl(m)))
        return NIL;
    const long double dq = pos->q - neg->q;
    if (dq == 0.0L || !std::isfinite(static_cast<double>(dq))) return NIL;
    const long double c = fabsl(dq);
    const long double k = dq > 0.0L ? m : -m;
    const long double q = dq > 0.0L ? neg->q : pos->q;
    const long double K = k * sqrtl(c);
    if (K == 0.0L || !std::isfinite(static_cast<double>(K))) return NIL;
    const Id L = add(mul(cst(p), X), cst(q));
    const Id tId = dv(add(mk(Op::Sqrt, add(L, cst(c))),
                          mk(Op::Sqrt, L)),
                      cst(sqrtl(c)));
    const Id w = mk(Op::Sqrt,
                    sub(mul(tId, tId), cst(K * K)));
    const long double aK = fabsl(K);
    const Id R = mul(cst(K * c / 4.0L),
                     add(w, dv(add(dv(mk(Op::Acos, dv(cst(aK), tId)),
                                      cst(2.0L)),
                                   dv(mul(cst(aK), w),
                                      mul(cst(2.0L), mul(tId, tId)))),
                               cst(aK * aK * aK))));
    const Id V = add(L, cst(c / 2.0L));
    const Id inner = dv(ag.op == Op::Asin
                            ? add(mul(V, mk(ag.op, ag.g)), R)
                            : sub(mul(V, mk(ag.op, ag.g)), R),
                        cst(p));
    const Id F = mul(cst(cf),
                     add(mul(cst(ag.coef), inner),
                         mul(cst(ag.konst), X)));
    const Id dF = diff(F);
    const long double t0 = std::max(1.0L, aK);
    const long double Lmin = c * (t0 - 1.0L / t0) * (t0 - 1.0L / t0) / 4.0L;
    const long double scale = std::max(1.0L, c);
    int good = 0;
    for (long double off : {0.13L, 0.37L, 0.83L, 1.73L, 3.1L, 6.7L}) {
        const long double Lv = Lmin + off * scale;
        const long double x = (Lv - q) / p;
        const long double fv = evalAtL(i, x);
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(fv)) ||
            !std::isfinite(static_cast<double>(dvv)))
            return NIL;
        if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
            return NIL;
        ++good;
    }
    return good >= 3 ? F : NIL;
}

// Round 555 (cheap step, 12 independent suites): cf*P(x)/T(u) and
// cf*P(x)/(T(u)*sqrt(A*(1-u^2))), T = asin/acos, u = alpha*x+beta
// affine (alpha != 0), P a numeric polynomial of degree <= 6,
// A > 0. Targets: Apostol 1/asin(x), 1/acos(x); the sqrt spelling
// covers x/(asin(x)*sqrt(1-x^2)) and kin. With Q(u) = P((u-beta)/
// alpha) and v = T(u): asin gives (cf/alpha)*int Q(sin v)*cos v/v
// dv (no sqrt) resp. (cf/(alpha*sqrt(A)))*int Q(sin v)/v dv;
// acos gives the negatives with Q(cos v)*sin v resp. Q(cos v).
// The trig polynomial over v expands in Fourier modes: constant
// term -> ln|v|, cos(kv)/v -> Ci(kv), sin(kv)/v -> Si(kv), k >= 1.
// Domain/branch: real on u in (-1,1) (asin v in (-pi/2,pi/2),
// acos v in (0,pi)); sqrt(A*(1-u^2)) = sqrt(A)*|cos v| resp.
// sqrt(A)*sin v there, no sign ambiguity. A < 0 (e.g. Charlwood
// x/(acos(x)*sqrt(x^2-1)), purely imaginary on the real line) is
// refused: the real engine has no imaginary unit to print.
// Sampled derivative gate on the real domain before returning.
template <typename TT> inline Id Engine::invTrigPolyOverAntiderT(Id i, int depth) {
    (void)depth;
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    long double cf = 1.0L;
    Id tNode = NIL;      // asin/acos node (denominator)
    Id radNode = NIL;    // sqrt radicand (denominator), if any
    std::vector<Id> polyFactors;
    std::function<bool(Id, int, int)> flat = [&](Id f, int sign, int d) -> bool {
        if (d > 16) return false;
        const Node fn = t[f];
        if (fn.op == Op::Mul)
            return flat(fn.a, sign, d + 1) && flat(fn.b, sign, d + 1);
        if (fn.op == Op::Div)
            return flat(fn.a, sign, d + 1) && flat(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) {
            cf = -cf;
            return flat(fn.a, sign, d + 1);
        }
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            const long double v = evalAtL(f, 0.37L);
            if (v == 0.0L || !std::isfinite(static_cast<double>(v)))
                return false;
            cf = sign > 0 ? cf * v : cf / v;
            return std::isfinite(static_cast<double>(cf)) && cf != 0.0L;
        }
        if (fn.op == Op::Pow && !t[fn.b].hasX && !hasParam(fn.b)) {
            const long double e = evalAtL(fn.b, 0.37L);
            if (fabsl(e - 1.0L) < 1.0e-12L) return flat(fn.a, sign, d + 1);
            if (fabsl(e + 1.0L) < 1.0e-12L) return flat(fn.a, -sign, d + 1);
            if (fabsl(fabsl(e) - 0.5L) < 1.0e-12L) {
                if (sign * (e > 0.0L ? 1 : -1) > 0 || radNode != NIL)
                    return false;
                radNode = fn.a;
                return true;
            }
            // other powers fall through to the polynomial factor test
        }
        if (fn.op == Op::Asin || fn.op == Op::Acos) {
            if (sign > 0 || tNode != NIL) return false;
            tNode = f;
            return true;
        }
        if (fn.op == Op::Sqrt) {
            if (sign > 0 || radNode != NIL) return false;
            radNode = fn.a;
            return true;
        }
        if (sign < 0) return false;
        polyFactors.push_back(f);
        return true;
    };
    if (!flat(i, 1, 0) || tNode == NIL) return NIL;
    const Op top = t[tNode].op;
    long double alpha, beta;
    if (!linT<long double>(t[tNode].a, alpha, beta) || alpha == 0.0L)
        return NIL;
    // P(x), degree <= 6.
    std::vector<long double> P{1.0L};
    for (Id f : polyFactors) {
        std::vector<long double> pc;
        if (!polyCoefT<long double>(f, pc) || pc.empty()) return NIL;
        std::vector<long double> r(P.size() + pc.size() - 1, 0.0L);
        for (std::size_t a = 0; a < P.size(); ++a)
            for (std::size_t b = 0; b < pc.size(); ++b) r[a + b] += P[a] * pc[b];
        P = std::move(r);
        if (P.size() > 7) return NIL;
    }
    while (P.size() > 1 && P.back() == 0.0L) P.pop_back();
    bool pZero = true;
    for (long double v : P) {
        if (!std::isfinite(static_cast<double>(v))) return NIL;
        if (v != 0.0L) pZero = false;
    }
    if (pZero) return NIL;
    // Optional sqrt: radicand must be A*(1-u^2), A > 0.
    long double sqrtA = 1.0L;
    if (radNode != NIL) {
        std::vector<long double> rc;
        if (!polyCoefT<long double>(radNode, rc) || rc.size() > 3)
            return NIL;
        rc.resize(3, 0.0L);
        // A*(1-(alpha x+beta)^2) = A*(1-beta^2) - 2A alpha beta x
        //                          - A alpha^2 x^2
        if (rc[2] == 0.0L) return NIL;
        const long double A = -rc[2] / (alpha * alpha);
        if (!(A > 0.0L) || !std::isfinite(static_cast<double>(A)))
            return NIL;
        const long double tol = 1.0e-9L * std::max(1.0L, fabsl(A));
        if (fabsl(rc[1] + 2.0L * A * alpha * beta) > tol ||
            fabsl(rc[0] - A * (1.0L - beta * beta)) > tol)
            return NIL;
        sqrtA = sqrtl(A);
    }
    // Q(u) = P((u-beta)/alpha): coefficients in u.
    const int deg = static_cast<int>(P.size()) - 1;
    std::vector<long double> Q(deg + 1, 0.0L);
    {
        // Horner in the affine argument: Q = sum P[k]*((u-beta)/alpha)^k
        std::vector<long double> acc{0.0L};
        for (int k = deg; k >= 0; --k) {
            std::vector<long double> r(acc.size() + 1, 0.0L);
            for (std::size_t j = 0; j < acc.size(); ++j) {
                r[j] += acc[j] * (-beta / alpha);
                r[j + 1] += acc[j] / alpha;
            }
            acc = std::move(r);
            acc[0] += P[k];
        }
        Q = acc;
        Q.resize(deg + 1);
    }
    // Trig polynomial R(v) as Fourier modes c[k] e^{i k v}.
    using CL = std::complex<long double>;
    std::map<int, CL> R{{0, CL(0.0L, 0.0L)}};
    {
        // base(v): sin v (asin) or cos v (acos)
        std::map<int, CL> base;
        if (top == Op::Asin) {
            base[1] = CL(0.0L, -0.5L);
            base[-1] = CL(0.0L, 0.5L);
        } else {
            base[1] = CL(0.5L, 0.0L);
            base[-1] = CL(0.5L, 0.0L);
        }
        std::map<int, CL> power{{0, CL(1.0L, 0.0L)}};
        for (int k = 0; k <= deg; ++k) {
            if (Q[k] != 0.0L)
                for (const auto& [m, c] : power) R[m] += Q[k] * c;
            std::map<int, CL> next;
            for (const auto& [m, c] : power)
                for (const auto& [n, d] : base) next[m + n] += c * d;
            power = std::move(next);
        }
        if (radNode == NIL) {
            // multiply by cos v (asin) resp. sin v (acos)
            std::map<int, CL> mult;
            if (top == Op::Asin) {
                mult[1] = CL(0.5L, 0.0L);
                mult[-1] = CL(0.5L, 0.0L);
            } else {
                mult[1] = CL(0.0L, -0.5L);
                mult[-1] = CL(0.0L, 0.5L);
            }
            std::map<int, CL> next;
            for (const auto& [m, c] : R)
                for (const auto& [n, d] : mult) next[m + n] += c * d;
            R = std::move(next);
        }
    }
    const Id vId = tNode;
    Id F = NIL;
    auto addTerm = [&](long double coef, Id term) {
        if (fabsl(coef) < 1.0e-15L) return;
        Id piece = mul(cst(coef), term);
        F = F == NIL ? piece : add(F, piece);
    };
    const long double c0 = R[0].real();
    if (fabsl(R[0].imag()) > 1.0e-12L) return NIL;
    addTerm(c0, mk(Op::Ln, mk(Op::Abs, vId)));
    for (const auto& [k, ck] : R) {
        if (k <= 0) continue;
        const CL cm = R.count(-k) ? R[-k] : CL(0.0L, 0.0L);
        const CL Acoef = ck + cm;                    // cos(kv)
        const CL Bcoef = CL(0.0L, 1.0L) * (ck - cm); // sin(kv)
        if (fabsl(Acoef.imag()) > 1.0e-12L ||
            fabsl(Bcoef.imag()) > 1.0e-12L)
            return NIL;
        const Id kv = k == 1 ? vId : mul(cst(static_cast<long double>(k)), vId);
        addTerm(Acoef.real(), mk(Op::Ci, kv));
        addTerm(Bcoef.real(), mk(Op::Si, kv));
    }
    if (F == NIL) return NIL;
    const long double pref = cf * (top == Op::Asin ? 1.0L : -1.0L) /
                             (alpha * sqrtA);
    if (!std::isfinite(static_cast<double>(pref)) || pref == 0.0L)
        return NIL;
    F = mul(cst(pref), F);
    // Sampled derivative gate on u in (-1,1), v != 0.
    const Id dF = diff(F);
    int good = 0;
    for (long double u : {-0.71L, -0.37L, 0.19L, 0.53L, 0.83L}) {
        const long double x = (u - beta) / alpha;
        const long double fv = evalAtL(i, x);
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(fv)) ||
            !std::isfinite(static_cast<double>(dvv)))
            return NIL;
        if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
            return NIL;
        ++good;
    }
    return good >= 3 ? F : NIL;
}

// Round 556 (cheap step): cf*(a1*ln(k*T(L))+a0)/(1+s*T(L)),
// T = sin or cos, s = +/-1, L = p*x+q affine (p != 0), k > 0.
// Half-angle substitution: for sin, t = tan(pi/4 - L/2) gives
// sin L = (1-t^2)/(1+t^2), 1+sin L = 2/(1+t^2),
// 1-sin L = 2*t^2/(1+t^2), dL = -2*dt/(1+t^2); for cos,
// t = tan(L/2) gives the same T and 1+/-T formulas with
// dL = +2*dt/(1+t^2).  So the integrand collapses to
// sign*cf/p*(a1*f+a0) dt (s=+1) or -sign*cf/p*(a1*f+a0)/t^2 dt
// (s=-1), sign=-1 for sin, +1 for cos, f = ln(k*T(L)).
// With H' = f: H = t*f + ln|(1+t)/(1-t)| - 2*atan(t), since
// f = ln k + ln(1-t^2) - ln(1+t^2) on the domain T(L) > 0
// (|t| < 1 there, so t has no pole inside a domain component;
// k > 0 is required for exactly that).  And
// int f/t^2 dt = -(f/t + ln|(1+t)/(1-t)| + 2*atan(t)) by parts
// (f' = -4*t/(1-t^4)).  Domain/branch: exactly the integrand's
// (k*T(L) > 0, 1+s*T(L) != 0), principal ln/atan/tan; the
// s=-1, k=1 pole at t=0 is removable in F (f/t -> 0), for
// k != 1 it is the integrand's own non-integrable pole.
// Sampled derivative gate; parameters/free y/z/u refused.
template <typename TT> inline Id Engine::lnTrigOverOnePlusTrigAntiderT(Id i, int depth) {
    (void)depth;
    if (hasParam(i) || hasFreeYZ(i)) return NIL;
    long double cf = 1.0L;
    Id numNode = NIL, denNode = NIL;
    std::function<bool(Id, int, int)> flat = [&](Id f, int sign, int d) -> bool {
        if (d > 16) return false;
        const Node fn = t[f];
        if (fn.op == Op::Mul)
            return flat(fn.a, sign, d + 1) && flat(fn.b, sign, d + 1);
        if (fn.op == Op::Div)
            return flat(fn.a, sign, d + 1) && flat(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) {
            cf = -cf;
            return flat(fn.a, sign, d + 1);
        }
        if (!fn.hasX) {
            if (hasParam(f)) return false;
            const long double v = evalAtL(f, 0.37L);
            if (v == 0.0L || !std::isfinite(static_cast<double>(v)))
                return false;
            cf = sign > 0 ? cf * v : cf / v;
            return std::isfinite(static_cast<double>(cf)) && cf != 0.0L;
        }
        if (fn.op == Op::Pow && !t[fn.b].hasX && !hasParam(fn.b)) {
            const long double e = evalAtL(fn.b, 0.37L);
            if (fabsl(e - 1.0L) < 1.0e-12L) return flat(fn.a, sign, d + 1);
            if (fabsl(e + 1.0L) < 1.0e-12L) return flat(fn.a, -sign, d + 1);
            return false;
        }
        if (sign > 0) {
            if (numNode != NIL) return false;
            numNode = f;
        } else {
            if (denNode != NIL) return false;
            denNode = f;
        }
        return true;
    };
    if (!flat(i, 1, 0) || numNode == NIL || denNode == NIL) return NIL;
    auto constVal = [&](Id f, long double& v) -> bool {
        if (t[f].hasX || hasParam(f)) return false;
        v = evalAtL(f, 0.37L);
        return std::isfinite(static_cast<double>(v));
    };
    // Numerator: a1*ln(...) + a0, one ln node.
    long double a1 = 0.0L, a0 = 0.0L;
    Id lnNode = NIL;
    std::function<bool(Id, long double, int)> parseNum =
        [&](Id f, long double scale, int d) -> bool {
        if (d > 16 || scale == 0.0L) return false;
        const Node fn = t[f];
        long double v;
        if (constVal(f, v)) { a0 += scale * v; return true; }
        if (fn.op == Op::Add)
            return parseNum(fn.a, scale, d + 1) && parseNum(fn.b, scale, d + 1);
        if (fn.op == Op::Sub)
            return parseNum(fn.a, scale, d + 1) && parseNum(fn.b, -scale, d + 1);
        if (fn.op == Op::Neg) return parseNum(fn.a, -scale, d + 1);
        if (fn.op == Op::Mul) {
            if (constVal(fn.a, v)) return parseNum(fn.b, scale * v, d + 1);
            if (constVal(fn.b, v)) return parseNum(fn.a, scale * v, d + 1);
            return false;
        }
        if (fn.op == Op::Div && constVal(fn.b, v) && v != 0.0L)
            return parseNum(fn.a, scale / v, d + 1);
        if (fn.op == Op::Ln) {
            if (lnNode != NIL && lnNode != f) return false;
            lnNode = f;
            a1 += scale;
            return true;
        }
        return false;
    };
    if (!parseNum(numNode, 1.0L, 0) || lnNode == NIL || a1 == 0.0L)
        return NIL;
    // Denominator: d0 + e0*T(L), |d0| = |e0| != 0.
    long double d0 = 0.0L, e0 = 0.0L;
    Id denTrig = NIL;
    std::function<bool(Id, long double, int)> parseDen =
        [&](Id f, long double scale, int d) -> bool {
        if (d > 16 || scale == 0.0L) return false;
        const Node fn = t[f];
        long double v;
        if (constVal(f, v)) { d0 += scale * v; return true; }
        if (fn.op == Op::Add)
            return parseDen(fn.a, scale, d + 1) && parseDen(fn.b, scale, d + 1);
        if (fn.op == Op::Sub)
            return parseDen(fn.a, scale, d + 1) && parseDen(fn.b, -scale, d + 1);
        if (fn.op == Op::Neg) return parseDen(fn.a, -scale, d + 1);
        if (fn.op == Op::Mul) {
            if (constVal(fn.a, v)) return parseDen(fn.b, scale * v, d + 1);
            if (constVal(fn.b, v)) return parseDen(fn.a, scale * v, d + 1);
            return false;
        }
        if (fn.op == Op::Div && constVal(fn.b, v) && v != 0.0L)
            return parseDen(fn.a, scale / v, d + 1);
        if (fn.op == Op::Sin || fn.op == Op::Cos) {
            if (denTrig != NIL && denTrig != f) return false;
            denTrig = f;
            e0 += scale;
            return true;
        }
        return false;
    };
    if (!parseDen(denNode, 1.0L, 0) || denTrig == NIL || d0 == 0.0L ||
        e0 == 0.0L)
        return NIL;
    if (fabsl(fabsl(e0) - fabsl(d0)) >
        1.0e-9L * std::max(fabsl(d0), fabsl(e0)))
        return NIL;
    const int s = (e0 > 0.0L) == (d0 > 0.0L) ? 1 : -1;
    // Ln argument: k*T(L), k > 0, same T and affine L as denominator.
    long double k = 1.0L;
    Id lnTrig = NIL;
    std::function<bool(Id, int, int)> parseArg =
        [&](Id f, int sign, int d) -> bool {
        if (d > 16) return false;
        const Node fn = t[f];
        long double v;
        if (constVal(f, v)) {
            if (v == 0.0L) return false;
            k = sign > 0 ? k * v : k / v;
            return std::isfinite(static_cast<double>(k)) && k != 0.0L;
        }
        if (fn.op == Op::Mul)
            return parseArg(fn.a, sign, d + 1) && parseArg(fn.b, sign, d + 1);
        if (fn.op == Op::Div)
            return parseArg(fn.a, sign, d + 1) && parseArg(fn.b, -sign, d + 1);
        if (fn.op == Op::Neg) {
            k = -k;
            return parseArg(fn.a, sign, d + 1);
        }
        if (fn.op == Op::Sin || fn.op == Op::Cos) {
            if (sign < 0 || lnTrig != NIL) return false;
            lnTrig = f;
            return true;
        }
        return false;
    };
    if (!parseArg(t[lnNode].a, 1, 0) || lnTrig == NIL || !(k > 0.0L))
        return NIL;
    if (t[lnTrig].op != t[denTrig].op) return NIL;
    const bool isSin = t[lnTrig].op == Op::Sin;
    long double p, q, p2, q2;
    if (!linT<long double>(t[lnTrig].a, p, q) || p == 0.0L) return NIL;
    if (!linT<long double>(t[denTrig].a, p2, q2)) return NIL;
    const long double tol =
        1.0e-9L * std::max({1.0L, fabsl(p), fabsl(q)});
    if (fabsl(p2 - p) > tol || fabsl(q2 - q) > tol) return NIL;
    const Id Lnode = t[lnTrig].a;
    const Id tNode = isSin
        ? mk(Op::Tan, sub(cst(std::numbers::pi_v<long double> / 4.0L),
                          dv(Lnode, cst(2.0L))))
        : mk(Op::Tan, dv(Lnode, cst(2.0L)));
    const Id ratio = lnAbs(dv(add(cst(1.0L), tNode), sub(cst(1.0L), tNode)));
    const Id atanT = mk(Op::Atan, tNode);
    Id inner = NIL;
    auto addTerm = [&](long double coef, Id term) {
        if (coef == 0.0L) return;
        Id piece = mul(cst(coef), term);
        inner = inner == NIL ? piece : add(inner, piece);
    };
    long double pref;
    if (s > 0) {
        const Id H = sub(add(mul(tNode, lnNode), ratio),
                         mul(cst(2.0L), atanT));
        addTerm(a1, H);
        addTerm(a0, tNode);
        pref = (isSin ? -1.0L : 1.0L) * (cf / d0) / p;
    } else {
        const Id G = add(add(dv(lnNode, tNode), ratio),
                         mul(cst(2.0L), atanT));
        addTerm(a1, G);
        addTerm(a0, dv(cst(1.0L), tNode));
        pref = (isSin ? 1.0L : -1.0L) * (cf / d0) / p;
    }
    if (inner == NIL || !std::isfinite(static_cast<double>(pref)) ||
        pref == 0.0L)
        return NIL;
    const Id F = mul(cst(pref), inner);
    // Sampled derivative gate inside T(L) > 0, away from 1+s*T = 0.
    const Id dF = diff(F);
    int good = 0;
    const long double sinSamples[3] = {0.4L, 1.1L, 2.2L};
    const long double cosSamples[3] = {-0.9L, -0.3L, 0.6L};
    const long double* samples = isSin ? sinSamples : cosSamples;
    for (int si = 0; si < 3; ++si) {
        const long double L0 = samples[si];
        const long double x = (L0 - q) / p;
        const long double fv = evalAtL(i, x);
        const long double dvv = evalAtL(dF, x);
        if (!std::isfinite(static_cast<double>(fv)) ||
            !std::isfinite(static_cast<double>(dvv)))
            return NIL;
        if (fabsl(fv - dvv) > 1.0e-9L * std::max(1.0L, fabsl(fv)))
            return NIL;
        ++good;
    }
    return good >= 3 ? F : NIL;
}
