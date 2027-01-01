// transforms_pde.hpp -- inline definitions of struct Engine members
// declared in symbolic.hpp (split phase 2, round 519).
// Laplace/Fourier/Z transforms and PDEs.
// Included by symbolic.hpp after the class definition; not a standalone header.
// ======== front 5, part 2: lean transforms ========
// laplace(f) / ilaplace(F) / fourier(f[,p]) / ifourier(F[,p]) /
// ztrans(f) / iztrans(F). The single variable x plays every role:
// laplace reads f as a function of t >= 0 and returns F(s) as an
// expression in x (= s); ilaplace is the reverse. fourier uses
// F(w) = int f(t) e^{-i w t} dt (x = w) and returns the real part
// (p = 1, default) or imaginary part (p = 2); ifourier uses
// f(t) = (1/2pi) int F(w) e^{i w t} dw. ztrans reads f as a
// sequence in x (= n >= 0 integer) and returns sum f[n] z^{-n} as
// an expression in x (= z); iztrans is the reverse (delta[n-m]
// is max(1-|x-m|, 0), exact on integer n >= 0).
// Scope (lean first pass, numeric coefficients; parameters must be
// bound with --set): sums of terms cf * x^n (or x^p, p > -1) *
// exp(a x) * {1, cos/sin/cosh/sinh(b x + phi)} and cf * ln(x) for
// Laplace; proper rational F (degree <= 12) by complex partial
// fractions (Yun square-free + Durand-Kerner roots, coefficient
// matching, conjugate pairs recombined into real form, residual
// verified) plus cf / x^q (q > 0) for inverse Laplace; classic
// Fourier pairs exp(-a|x|) and exp(-a x^2) (a > 0), optionally
// modulated by cos/sin(b x + phi), x^n exp(-a x^2) (n <= 4), and
// 1/(x^2+a^2), x/(x^2+a^2); Z: cf * n^k * r^n * cos/sin(b n + phi)
// (k <= 4, r from a^n or exp(c n)), cosh/sinh likewise, and
// rational F(z) with deg N <= deg D by partial fractions of F(z)/z.
// Outside that scope the methods return NIL and the parser raises
// a clear error (no silent distribution terms: delta and friends
// are not representable, except the discrete delta above).
inline long double Engine::trFact(int n) {
    long double f = 1;
    for (int k = 2; k <= n; ++k) f *= k;
    return f;
}
inline bool Engine::trConst(Id f, long double& v) {
    if (t[f].hasX || hasVarY(f) || hasVarZ(f) || hasUnboundParam(f))
        return false;
    v = evalL(f);
    return std::isfinite(v);
}
// coef * |x| ? (for exp(-a|x|))
inline bool Engine::trAbsCoef(Id f, long double& coef) {
    const Node nd = t[f];
    if (nd.op == Op::Abs && t[nd.a].op == Op::Var) { coef = 1; return true; }
    if (nd.op == Op::Neg) {
        if (!trAbsCoef(nd.a, coef)) return false;
        coef = -coef;
        return true;
    }
    if (nd.op == Op::Mul) {
        long double c;
        if (trConst(nd.a, c) && trAbsCoef(nd.b, coef)) { coef *= c; return true; }
        if (trConst(nd.b, c) && trAbsCoef(nd.a, coef)) { coef *= c; return true; }
    }
    if (nd.op == Op::Div) {
        long double c;
        if (trConst(nd.b, c) && c != 0 && trAbsCoef(nd.a, coef)) { coef /= c; return true; }
    }
    return false;
}
inline bool Engine::trFactor(Id f, std::vector<Engine::TrKern>& cur, int depth) {
    if (depth > 40 || cur.empty() || cur.size() > 64) return false;
    const Node nd = t[f];
    long double v;
    if (trConst(f, v)) {
        for (auto& k : cur) k.cf *= v;
        return true;
    }
    switch (nd.op) {
        case Op::Var:
            for (auto& k : cur) { if (k.hasP) k.p += 1; else k.n += 1; }
            return true;
        case Op::Neg:
            for (auto& k : cur) k.cf = -k.cf;
            return trFactor(nd.a, cur, depth + 1);
        case Op::Mul:
            return trFactor(nd.a, cur, depth + 1) &&
                   trFactor(nd.b, cur, depth + 1);
        case Op::Div: {
            if (!trFactor(nd.a, cur, depth + 1)) return false;
            const Node dn = t[nd.b];
            if (trConst(nd.b, v)) {
                if (v == 0) return false;
                for (auto& k : cur) k.cf /= v;
                return true;
            }
            if (dn.op == Op::Var) {
                for (auto& k : cur) { if (k.hasP) k.p -= 1; else k.n -= 1; }
                return true;
            }
            if (dn.op == Op::PowI && t[dn.a].op == Op::Var) {
                for (auto& k : cur) { if (k.hasP) k.p -= dn.n; else k.n -= dn.n; }
                return true;
            }
            if (dn.op == Op::Sqrt && t[dn.a].op == Op::Var) {
                for (auto& k : cur) {
                    if (!k.hasP) { k.p = k.n; k.n = 0; k.hasP = true; }
                    k.p -= 0.5L;
                }
                return true;
            }
            if (dn.op == Op::Pow && t[dn.a].op == Op::Var &&
                trConst(dn.b, v)) {
                for (auto& k : cur) {
                    if (!k.hasP) { k.p = k.n; k.n = 0; k.hasP = true; }
                    k.p -= v;
                }
                return true;
            }
            std::vector<long double> pc;
            if (polyCoefL(nd.b, pc) && pc.size() == 3 && pc[1] == 0 &&
                pc[2] > 0 && pc[0] > 0) {
                for (auto& k : cur) {
                    if (k.base != 0) return false;
                    k.base = 8;
                    k.ratA = std::sqrt(pc[0] / pc[2]);
                    k.cf /= pc[2];
                }
                return true;
            }
            return false;
        }
        case Op::PowI: {
            if (t[nd.a].op == Op::Var) {
                for (auto& k : cur) { if (k.hasP) k.p += nd.n; else k.n += nd.n; }
                return true;
            }
            std::vector<long double> pc;
            if (polyCoefL(f, pc)) return trPolyDist(pc, cur);
            return false;
        }
        case Op::Pow: {
            long double e1;
            if (t[nd.a].op == Op::Var && trConst(nd.b, e1)) {
                if (e1 == std::floor(e1) && std::fabs(e1) <= 64) {
                    for (auto& k : cur) {
                        if (k.hasP) k.p += e1; else k.n += static_cast<int>(e1);
                    }
                } else {
                    for (auto& k : cur) {
                        if (!k.hasP) { k.p = k.n; k.n = 0; k.hasP = true; }
                        k.p += e1;
                    }
                }
                return true;
            }
            long double base, s, ic;
            if (trConst(nd.a, base) && base != 0 && linL(nd.b, s, ic) &&
                std::isfinite(s) && std::isfinite(ic)) {
                if (base < 0 && s != std::floor(s)) return false;
                for (auto& k : cur) {
                    k.cf *= std::pow(std::fabs(base), ic) *
                            (base < 0 && ic == std::floor(ic) &&
                                     static_cast<long long>(ic) % 2 != 0
                                 ? -1.0L : 1.0L);
                    if (base < 0 && ic != std::floor(ic)) return false;
                    k.r *= std::pow(base, s);
                    k.hasR = true;
                    if (base < 0) k.negBase = true;
                    else k.a += s * std::log(base);
                }
                return true;
            }
            return false;
        }
        case Op::Exp: {
            long double s, ic, coef;
            if (linL(nd.a, s, ic) && std::isfinite(s) && std::isfinite(ic)) {
                for (auto& k : cur) {
                    k.cf *= std::exp(ic);
                    k.a += s;
                    k.r *= std::exp(s);
                    k.hasR = true;
                }
                return true;
            }
            if (trAbsCoef(nd.a, coef) && coef < 0) {
                for (auto& k : cur) {
                    if (k.base != 0) return false;
                    k.base = 6;
                    k.decay = -coef;
                }
                return true;
            }
            std::vector<long double> pc;
            if (polyCoefL(nd.a, pc) && pc.size() == 3 && pc[1] == 0 &&
                pc[2] < 0) {
                for (auto& k : cur) {
                    if (k.base != 0) return false;
                    k.base = 7;
                    k.decay = -pc[2];
                    k.cf *= std::exp(pc[0]);
                }
                return true;
            }
            return false;
        }
        case Op::Sin: case Op::Cos: case Op::Sinh: case Op::Cosh: {
            long double s, ic;
            if (!linL(nd.a, s, ic) || !std::isfinite(s) || !std::isfinite(ic))
                return false;
            const int kind = nd.op == Op::Cos ? 1 : nd.op == Op::Sin ? 2
                             : nd.op == Op::Cosh ? 3 : 4;
            for (auto& k : cur) {
                if (s == 0) {
                    k.cf *= kind == 1 ? std::cos(ic) : kind == 2 ? std::sin(ic)
                            : kind == 3 ? std::cosh(ic) : std::sinh(ic);
                    continue;
                }
                if (k.trig != 0) return false;
                k.trig = kind;
                k.b = s;
                k.phi = ic;
                if (k.b < 0) {  // normalize b >= 0
                    k.b = -k.b;
                    k.phi = -k.phi;
                    if (kind == 2 || kind == 4) k.cf = -k.cf;
                }
            }
            return true;
        }
        case Op::Ln: {
            long double s, ic;
            if (!linL(nd.a, s, ic) || s != 1 || ic != 0) return false;
            for (auto& k : cur) {
                if (k.base != 0) return false;
                k.base = 5;
            }
            return true;
        }
        case Op::Sqrt:
            if (t[nd.a].op == Op::Var) {
                for (auto& k : cur) {
                    if (!k.hasP) { k.p = k.n; k.n = 0; k.hasP = true; }
                    k.p += 0.5L;
                }
                return true;
            }
            return false;
        case Op::Abs:
            if (t[nd.a].op == Op::Var) {
                for (auto& k : cur) {
                    k.absN += 1;
                    if (k.hasP) k.p += 1; else k.n += 1;
                }
                return true;
            }
            return false;
        case Op::Add: case Op::Sub: {
            std::vector<long double> pc;
            if (polyCoefL(f, pc)) return trPolyDist(pc, cur);
            return false;
        }
        default:
            return false;
    }
}
inline bool Engine::trPolyDist(const std::vector<long double>& pc,
                std::vector<Engine::TrKern>& cur) {
    std::vector<TrKern> next;
    for (const auto& k : cur)
        for (std::size_t j = 0; j < pc.size(); ++j) {
            if (pc[j] == 0) continue;
            TrKern m = k;
            m.cf *= pc[j];
            if (m.hasP) m.p += static_cast<long double>(j);
            else m.n += static_cast<int>(j);
            next.push_back(m);
            if (next.size() > 64) return false;
        }
    cur = std::move(next);
    return true;
}
inline bool Engine::trTerms(Id f, long double sign, std::vector<Engine::TrKern>& out,
             int depth) {
    if (depth > 40 || out.size() > 64) return false;
    const Node nd = t[f];
    if (nd.op == Op::Add)
        return trTerms(nd.a, sign, out, depth + 1) &&
               trTerms(nd.b, sign, out, depth + 1);
    if (nd.op == Op::Sub)
        return trTerms(nd.a, sign, out, depth + 1) &&
               trTerms(nd.b, -sign, out, depth + 1);
    if (nd.op == Op::Neg) return trTerms(nd.a, -sign, out, depth + 1);
    if (nd.op == Op::Mul &&
        (t[nd.a].op == Op::Add || t[nd.a].op == Op::Sub ||
         t[nd.b].op == Op::Add || t[nd.b].op == Op::Sub)) {
        const bool leftSum = t[nd.a].op == Op::Add || t[nd.a].op == Op::Sub;
        const Id sum = leftSum ? nd.a : nd.b;
        const Id other = leftSum ? nd.b : nd.a;
        const Node sn = t[sum];
        return trTerms(mul(other, sn.a), sign, out, depth + 1) &&
               trTerms(mul(other, sn.b),
                       sn.op == Op::Sub ? -sign : sign, out, depth + 1);
    }
    if (nd.op == Op::Div &&
        (t[nd.a].op == Op::Add || t[nd.a].op == Op::Sub)) {
        const Node sn = t[nd.a];
        return trTerms(dv(sn.a, nd.b), sign, out, depth + 1) &&
               trTerms(dv(sn.b, nd.b),
                       sn.op == Op::Sub ? -sign : sign, out, depth + 1);
    }
    std::vector<TrKern> cur(1);
    cur[0].cf = sign;
    if (!trFactor(f, cur, 0)) return false;
    for (auto& k : cur)
        if (k.cf != 0 && std::isfinite(k.cf)) out.push_back(k);
    return true;
}
// sum_k c[k] (x - shift)^k as an expression
inline Id Engine::trPolyShift(const std::vector<long double>& c, long double shift) {
    Id r = NIL;
    const Id u = shift == 0 ? X : sub(X, cst(shift));
    for (std::size_t k = 0; k < c.size(); ++k) {
        if (c[k] == 0) continue;
        Id term = k == 0 ? cst(c[k])
                         : mul(cst(c[k]), ipw(u, static_cast<int>(k)));
        r = r == NIL ? term : add(r, term);
    }
    return r == NIL ? cst(0) : r;
}
inline Id Engine::trSum(std::vector<Id>& terms) {
    Id r = cst(0);
    for (Id id : terms) r = add(r, id);
    return simplifyTree(r);
}
// cf * x^n * exp(a x), trivial factors omitted
inline Id Engine::trExpTerm(long double cf, int n, long double a) {
    Id r = cst(cf);
    if (n > 0) r = mul(r, ipw(X, n));
    if (a != 0)
        r = mul(r, mk(Op::Exp, a == 1 ? X : mul(cst(a), X)));
    return r;
}
inline Id Engine::laplaceT(Id f) {
    std::vector<TrKern> terms;
    if (!trTerms(f, 1, terms)) return NIL;
    const long double gamma = 0.577215664901532860606512090082402431L;
    std::vector<Id> out;
    for (TrKern k : terms) {
        if (k.negBase) return NIL;
        if (k.base == 6) {  // e^{-decay|t|} = e^{-decay t} for t >= 0
            k.a -= k.decay;
            k.base = 0;
        }
        if (k.base == 5) {  // ln(t)
            if (k.trig != 0 || k.n != 0 || k.hasP || k.a != 0) return NIL;
            out.push_back(dv(mul(cst(-k.cf),
                                 add(mk(Op::Ln, X), cst(gamma))), X));
            continue;
        }
        if (k.base != 0) return NIL;
        if (k.hasP) {
            if (k.trig != 0 || !(k.p > -1) || k.p > 20) return NIL;
            const long double g = std::tgamma(k.p + 1);
            out.push_back(mul(cst(k.cf * g),
                              pw(sub(X, cst(k.a)), cst(-k.p - 1))));
            continue;
        }
        if (k.n < 0 || k.n > 20) return NIL;
        const long double fact = trFact(k.n);
        if (k.trig == 0 || k.b == 0) {
            long double cf = k.cf;
            if (k.trig == 1) cf *= std::cos(k.phi);
            if (k.trig == 2) cf *= std::sin(k.phi);
            if (k.trig == 3) cf *= std::cosh(k.phi);
            if (k.trig == 4) cf *= std::sinh(k.phi);
            out.push_back(dv(cst(cf * fact),
                             ipw(sub(X, cst(k.a)), k.n + 1)));
        } else if (k.trig == 3 || k.trig == 4) {
            const long double sgn = k.trig == 3 ? 1 : -1;
            out.push_back(dv(cst(k.cf * 0.5L * std::exp(k.phi) * fact),
                             ipw(sub(X, cst(k.a + k.b)), k.n + 1)));
            out.push_back(dv(cst(sgn * k.cf * 0.5L * std::exp(-k.phi) * fact),
                             ipw(sub(X, cst(k.a - k.b)), k.n + 1)));
        } else {
            // Re/Im[ e^{i phi} (u + i b)^{n+1} ] / (u^2 + b^2)^{n+1},
            // u = x - a, times cf * n!
            using CL = std::complex<long double>;
            std::vector<CL> poly{CL(1, 0)};
            for (int j = 0; j < k.n + 1; ++j) {
                std::vector<CL> q(poly.size() + 1, CL(0, 0));
                for (std::size_t m = 0; m < poly.size(); ++m) {
                    q[m] += poly[m] * CL(0, k.b);
                    q[m + 1] += poly[m];
                }
                poly = q;
            }
            const CL rot = std::polar(1.0L, k.phi);
            std::vector<long double> num(poly.size());
            for (std::size_t m = 0; m < poly.size(); ++m) {
                const CL w = rot * poly[m] * (k.cf * fact);
                num[m] = k.trig == 1 ? w.real() : w.imag();
            }
            const Id den = ipw(add(ipw(sub(X, cst(k.a)), 2),
                                   cst(k.b * k.b)), k.n + 1);
            out.push_back(dv(trPolyShift(num, k.a), den));
        }
    }
    return trSum(out);
}
inline bool Engine::trPartialFrac(std::vector<long double> N, std::vector<long double> D,
                   std::vector<Engine::TrPF>& out) {
    using CL = std::complex<long double>;
    ptrim(N);
    ptrim(D);
    const int d = static_cast<int>(D.size()) - 1;
    if (d < 1 || d > 13 || static_cast<int>(N.size()) - 1 >= d)
        return false;
    const long double lc = D.back();
    if (lc == 0 || !std::isfinite(lc)) return false;
    for (auto& v : N) v /= lc;
    for (auto& v : D) v /= lc;
    std::vector<std::pair<std::vector<long double>, int>> sqf;
    if (d == 1) sqf.push_back({D, 1});  // polySqfreeT needs degree >= 2
    else if (!polySqfreeT<long double>(D, sqf)) return false;
    out.clear();
    int total = 0;
    for (auto& [fac, mult] : sqf) {
        ptrim(fac);
        const int fd = static_cast<int>(fac.size()) - 1;
        if (fd < 1) continue;
        std::vector<CL> roots;
        if (fd == 1) {
            roots.push_back(CL(-fac[0] / fac[1], 0));
        } else {
            std::vector<long double> mon = fac;
            for (auto& v : mon) v /= mon.back();
            if (!polyRootsDKT<long double>(mon, roots)) return false;
        }
        for (CL r : roots) {
            TrPF pf;
            pf.r = r;
            pf.c.assign(static_cast<std::size_t>(mult), CL(0, 0));
            out.push_back(pf);
            total += mult;
        }
    }
    if (total != d) return false;
    // Basis polys B_{j,k}(x) = D(x)/(x-r_j)^k (complex coeffs),
    // coefficient matching against N: d equations, d unknowns.
    struct Col { std::size_t j; int k; std::vector<CL> poly; };
    std::vector<Col> cols;
    std::vector<CL> dpoly(D.size());
    for (std::size_t i = 0; i < D.size(); ++i) dpoly[i] = CL(D[i], 0);
    for (std::size_t j = 0; j < out.size(); ++j) {
        std::vector<CL> q = dpoly;
        for (int k = 1; k <= static_cast<int>(out[j].c.size()); ++k) {
            // synthetic division of q by (x - r)
            std::vector<CL> nq(q.size() - 1);
            CL carry = q.back();
            nq.back() = carry;
            for (int i = static_cast<int>(q.size()) - 2; i >= 1; --i) {
                carry = q[static_cast<std::size_t>(i)] + out[j].r * carry;
                nq[static_cast<std::size_t>(i - 1)] = carry;
            }
            q = nq;
            cols.push_back({j, k, q});
        }
    }
    const int m = d;
    std::vector<std::vector<CL>> A(static_cast<std::size_t>(m),
                                   std::vector<CL>(static_cast<std::size_t>(m) + 1, CL(0, 0)));
    long double scale = 1;
    for (int row = 0; row < m; ++row) {
        for (int col = 0; col < m; ++col) {
            const auto& bp = cols[static_cast<std::size_t>(col)].poly;
            A[static_cast<std::size_t>(row)][static_cast<std::size_t>(col)] =
                row < static_cast<int>(bp.size())
                    ? bp[static_cast<std::size_t>(row)] : CL(0, 0);
        }
        A[static_cast<std::size_t>(row)][static_cast<std::size_t>(m)] =
            row < static_cast<int>(N.size()) ? CL(N[static_cast<std::size_t>(row)], 0) : CL(0, 0);
        scale = std::max(scale, std::abs(A[static_cast<std::size_t>(row)][static_cast<std::size_t>(m)]));
    }
    for (int col = 0, row = 0; col < m && row < m; ++col, ++row) {
        int piv = row;
        for (int i = row + 1; i < m; ++i)
            if (std::abs(A[static_cast<std::size_t>(i)][static_cast<std::size_t>(col)]) >
                std::abs(A[static_cast<std::size_t>(piv)][static_cast<std::size_t>(col)]))
                piv = i;
        if (std::abs(A[static_cast<std::size_t>(piv)][static_cast<std::size_t>(col)]) == 0)
            return false;
        std::swap(A[static_cast<std::size_t>(piv)], A[static_cast<std::size_t>(row)]);
        for (int i = 0; i < m; ++i) {
            if (i == row) continue;
            const CL f = A[static_cast<std::size_t>(i)][static_cast<std::size_t>(col)] /
                         A[static_cast<std::size_t>(row)][static_cast<std::size_t>(col)];
            if (f == CL(0, 0)) continue;
            for (int j2 = col; j2 <= m; ++j2)
                A[static_cast<std::size_t>(i)][static_cast<std::size_t>(j2)] -=
                    f * A[static_cast<std::size_t>(row)][static_cast<std::size_t>(j2)];
        }
    }
    std::vector<CL> sol(static_cast<std::size_t>(m));
    for (int i = 0; i < m; ++i)
        sol[static_cast<std::size_t>(i)] =
            A[static_cast<std::size_t>(i)][static_cast<std::size_t>(m)] /
            A[static_cast<std::size_t>(i)][static_cast<std::size_t>(i)];
    // residual check on the coefficient identity
    long double worst = 0;
    for (int row = 0; row < m; ++row) {
        CL acc(0, 0);
        for (int col = 0; col < m; ++col) {
            const auto& bp = cols[static_cast<std::size_t>(col)].poly;
            if (row < static_cast<int>(bp.size()))
                acc += sol[static_cast<std::size_t>(col)] * bp[static_cast<std::size_t>(row)];
        }
        const CL want = row < static_cast<int>(N.size())
                            ? CL(N[static_cast<std::size_t>(row)], 0) : CL(0, 0);
        worst = std::max(worst, std::abs(acc - want));
    }
    if (!(worst <= 1e-9L * scale)) return false;
    for (int col = 0; col < m; ++col)
        out[cols[static_cast<std::size_t>(col)].j]
            .c[static_cast<std::size_t>(cols[static_cast<std::size_t>(col)].k - 1)] =
            sol[static_cast<std::size_t>(col)];
    return true;
}
inline bool Engine::trIsRealRoot(std::complex<long double> r) {
    return std::fabs(r.imag()) <= 1e-11L * (1 + std::abs(r));
}
inline Id Engine::ilaplaceT(Id f) {
    // cf / x^q (q > 0, non-integer or integer via rational path)
    std::vector<long double> N, D;
    if (!ratCoefL(f, N, D)) {
        std::vector<TrKern> terms;
        if (!trTerms(f, 1, terms)) return NIL;
        std::vector<Id> out;
        for (const auto& k : terms) {
            if (k.base != 0 || k.trig != 0 || k.a != 0 || k.negBase)
                return NIL;
            const long double q = k.hasP ? -k.p : -static_cast<long double>(k.n);
            if (!(q > 0) || q > 21) return NIL;
            out.push_back(mul(cst(k.cf / std::tgamma(q)),
                              pw(X, cst(q - 1))));
        }
        return trSum(out);
    }
    ptrim(N);
    ptrim(D);
    if (pzero(N)) return cst(0);
    if (static_cast<int>(N.size()) >= static_cast<int>(D.size()))
        return NIL;  // improper: delta terms, not representable
    std::vector<TrPF> pf;
    if (!trPartialFrac(N, D, pf)) return NIL;
    long double cmax = 0;
    for (const auto& e : pf)
        for (auto c : e.c) cmax = std::max(cmax, std::abs(c));
    std::vector<Id> out;
    std::vector<char> used(pf.size(), 0);
    for (std::size_t j = 0; j < pf.size(); ++j) {
        if (used[j]) continue;
        used[j] = 1;
        const auto r = pf[j].r;
        if (trIsRealRoot(r)) {
            for (std::size_t k = 0; k < pf[j].c.size(); ++k) {
                const long double cf = pf[j].c[k].real() / trFact(static_cast<int>(k));
                if (std::fabs(cf) <= 1e-15L * cmax) continue;
                out.push_back(trExpTerm(cf, static_cast<int>(k), r.real()));
            }
            continue;
        }
        if (r.imag() < 0) continue;  // handled with its conjugate
        // pair r = a+ib with a-ib: 2 Re[c t^k e^{r t}]/k!
        for (std::size_t k = 0; k < pf[j].c.size(); ++k) {
            const auto c = pf[j].c[k] / trFact(static_cast<int>(k));
            const long double A = 2 * c.real(), B = -2 * c.imag();
            if (std::max(std::fabs(A), std::fabs(B)) <= 1e-15L * cmax)
                continue;
            Id inner = add(mul(cst(A), mk(Op::Cos, mul(cst(r.imag()), X))),
                           mul(cst(B), mk(Op::Sin, mul(cst(r.imag()), X))));
            Id term = inner;
            if (k > 0) term = mul(ipw(X, static_cast<int>(k)), term);
            if (r.real() != 0)
                term = mul(mk(Op::Exp, mul(cst(r.real()), X)), term);
            out.push_back(term);
        }
    }
    return trSum(out);
}
// Fourier pair builders; returns {real, imag} or {NIL, NIL}.
inline std::pair<Id, Id> Engine::fourierT(Id f, bool inverse) {
    std::vector<TrKern> terms;
    if (!trTerms(f, 1, terms)) return {NIL, NIL};
    const long double pi = std::acos(-1.0L);
    std::vector<Id> re, im;
    auto shifted = [&](long double cf, long double phi, Id gMinus,
                       Id gPlus, bool sinKind) {
        // (e^{i phi} G(x-b) + e^{-i phi} G(x+b))/2 for cos;
        // sin(bx+phi) = cos(bx+phi-pi/2)
        const long double ph = sinKind ? phi - pi / 2 : phi;
        re.push_back(mul(cst(cf * 0.5L * std::cos(ph)), add(gMinus, gPlus)));
        im.push_back(mul(cst(cf * 0.5L * std::sin(ph)), sub(gMinus, gPlus)));
    };
    for (const auto& k : terms) {
        if (k.negBase || k.hasP || k.a != 0 || k.absN > 0) return {NIL, NIL};
        if (k.trig == 3 || k.trig == 4) return {NIL, NIL};
        if (k.base == 6 || k.base == 7) {  // exp(-a|x|) / exp(-a x^2)
            if (!(k.decay > 0)) return {NIL, NIL};
            if (!inverse && k.base == 7 && k.n > 0 && k.trig == 0) {
                if (k.n > 4) return {NIL, NIL};
                // F_n = P_n(x) G(x), P_0 = 1,
                // P_n = i (P'_{n-1} - x/(2a) P_{n-1})
                using CL = std::complex<long double>;
                std::vector<CL> P{CL(1, 0)};
                for (int step = 0; step < k.n; ++step) {
                    std::vector<CL> q(P.size() + 1, CL(0, 0));
                    for (std::size_t m = 0; m < P.size(); ++m) {
                        if (m > 0) q[m - 1] += CL(0, 1) * P[m] * static_cast<long double>(m);
                        q[m + 1] -= CL(0, 1) * P[m] / (2 * k.decay);
                    }
                    P = q;
                }
                const Id g = mul(cst(k.cf * std::sqrt(pi / k.decay)),
                                 mk(Op::Exp, dv(ng(ipw(X, 2)),
                                               cst(4 * k.decay))));
                std::vector<long double> pr(P.size()), pim(P.size());
                for (std::size_t m = 0; m < P.size(); ++m) {
                    pr[m] = P[m].real();
                    pim[m] = P[m].imag();
                }
                re.push_back(mul(trPolyShift(pr, 0), g));
                im.push_back(mul(trPolyShift(pim, 0), g));
                continue;
            }
            if (k.n != 0) return {NIL, NIL};
            auto kernel = [&](long double shift) -> Id {
                const Id u = shift == 0 ? X : sub(X, cst(shift));
                if (!inverse && k.base == 6)
                    return dv(cst(2 * k.decay),
                              add(cst(k.decay * k.decay), ipw(u, 2)));
                if (!inverse && k.base == 7)
                    return mul(cst(std::sqrt(pi / k.decay)),
                               mk(Op::Exp, dv(ng(ipw(u, 2)),
                                              cst(4 * k.decay))));
                if (inverse && k.base == 6)
                    return dv(cst(k.decay / pi),
                              add(cst(k.decay * k.decay), ipw(u, 2)));
                return mul(cst(1 / std::sqrt(4 * pi * k.decay)),
                           mk(Op::Exp, dv(ng(ipw(u, 2)),
                                          cst(4 * k.decay))));
            };
            if (k.trig == 0) {
                re.push_back(mul(cst(k.cf), kernel(0)));
            } else if (!inverse) {
                shifted(k.cf, k.phi, kernel(k.b), kernel(-k.b),
                        k.trig == 2);
            } else {
                // ifourier: e^{i phi} g(x+b) + e^{-i phi} g(x-b)
                shifted(k.cf, k.phi, kernel(-k.b), kernel(k.b),
                        k.trig == 2);
            }
            continue;
        }
        if (k.base == 8) {  // 1/(x^2+a^2) or x/(x^2+a^2)
            if (k.trig != 0 || k.n < 0 || k.n > 1) return {NIL, NIL};
            const Id env = mk(Op::Exp, mul(cst(-k.ratA),
                                           mk(Op::Abs, X)));
            if (!inverse) {
                if (k.n == 0) {
                    re.push_back(mul(cst(k.cf * pi / k.ratA), env));
                } else {
                    // -i pi sign(w) e^{-a|w|}; sign = x/|x|
                    // (undefined at x = 0, where the limit is 0)
                    im.push_back(mul(cst(-k.cf * pi),
                                     mul(dv(X, mk(Op::Abs, X)), env)));
                }
            } else {
                if (k.n == 0) {
                    re.push_back(mul(cst(k.cf / (2 * k.ratA)), env));
                } else {
                    // (i/2) sign(t) e^{-a|t|}
                    im.push_back(mul(cst(k.cf * 0.5L),
                                     mul(dv(X, mk(Op::Abs, X)), env)));
                }
            }
            continue;
        }
        return {NIL, NIL};
    }
    return {trSum(re), trSum(im)};
}
inline Id Engine::ztransT(Id f) {
    std::vector<TrKern> terms;
    if (!trTerms(f, 1, terms)) return NIL;
    std::vector<Id> out;
    for (TrKern k : terms) {
        if (k.base == 6) {  // e^{-decay|n|} = (e^{-decay})^n, n >= 0
            k.r *= std::exp(-k.decay);
            k.hasR = true;
            k.base = 0;
        }
        if (k.base != 0 || k.hasP || k.n < 0 || k.n > 4) return NIL;
        if (k.r == 0) {  // 0^n: delta[n] (k = 0) or 0 (k >= 1)
            if (k.n == 0 && k.trig == 0) out.push_back(cst(k.cf));
            else if (k.n > 0) continue;
            else return NIL;
            continue;
        }
        // Numerator polynomials N_k(z) with Z{n^k q^n} =
        // N_k(z)/(z-q)^{k+1} (Eulerian triangle).
        auto numer = [&](std::complex<long double> q) {
            using CL = std::complex<long double>;
            std::vector<CL> c;
            switch (k.n) {
                case 0: c = {CL(0, 0), CL(1, 0)}; break;
                case 1: c = {CL(0, 0), q}; break;
                case 2: c = {CL(0, 0), q * q, q}; break;
                case 3: c = {CL(0, 0), q * q * q, 4.0L * q * q, q}; break;
                default: c = {CL(0, 0), q * q * q * q,
                              11.0L * q * q * q, 11.0L * q * q, q}; break;
            }
            return c;
        };
        if (k.trig == 0) {
            const auto nc = numer(std::complex<long double>(k.r, 0));
            std::vector<long double> num(nc.size());
            for (std::size_t m = 0; m < nc.size(); ++m)
                num[m] = k.cf * nc[m].real();
            out.push_back(dv(trPolyShift(num, 0),
                             ipw(sub(X, cst(k.r)), k.n + 1)));
        } else if (k.trig == 3 || k.trig == 4) {
            const long double sgn = k.trig == 3 ? 1 : -1;
            for (int s2 = 0; s2 < 2; ++s2) {
                const long double rr = k.r * std::exp(s2 == 0 ? k.b : -k.b);
                const auto nc = numer(std::complex<long double>(rr, 0));
                std::vector<long double> num(nc.size());
                const long double cf = k.cf * 0.5L *
                    std::exp(s2 == 0 ? k.phi : -k.phi) *
                    (s2 == 0 ? 1.0L : sgn);
                for (std::size_t m = 0; m < nc.size(); ++m)
                    num[m] = cf * nc[m].real();
                out.push_back(dv(trPolyShift(num, 0),
                                 ipw(sub(X, cst(rr)), k.n + 1)));
            }
        } else {
            // Re/Im[ e^{i phi} N(z) conj((z-q)^{k+1}) ] /
            // ((z - r cos b)^2 + (r sin b)^2)^{k+1}, q = r e^{i b}
            using CL = std::complex<long double>;
            const CL q = std::polar(k.r, k.b);
            const auto nc = numer(q);
            std::vector<CL> conjDen{CL(1, 0)};
            for (int j = 0; j < k.n + 1; ++j) {
                std::vector<CL> qd(conjDen.size() + 1, CL(0, 0));
                for (std::size_t m = 0; m < conjDen.size(); ++m) {
                    qd[m] += conjDen[m] * (-std::conj(q));
                    qd[m + 1] += conjDen[m];
                }
                conjDen = qd;
            }
            std::vector<CL> prod(nc.size() + conjDen.size() - 1, CL(0, 0));
            for (std::size_t i2 = 0; i2 < nc.size(); ++i2)
                for (std::size_t j2 = 0; j2 < conjDen.size(); ++j2)
                    prod[i2 + j2] += nc[i2] * conjDen[j2];
            const CL rot = std::polar(1.0L, k.phi);
            std::vector<long double> num(prod.size());
            for (std::size_t m = 0; m < prod.size(); ++m) {
                const CL w = rot * prod[m] * k.cf;
                num[m] = k.trig == 1 ? w.real() : w.imag();
            }
            const long double rc = k.r * std::cos(k.b);
            const long double rs = k.r * std::sin(k.b);
            const Id den = ipw(add(ipw(sub(X, cst(rc)), 2),
                                   cst(rs * rs)), k.n + 1);
            out.push_back(dv(trPolyShift(num, 0), den));
        }
    }
    return trSum(out);
}
inline Id Engine::iztransT(Id f) {
    std::vector<long double> N, D;
    if (!ratCoefL(f, N, D)) return NIL;
    ptrim(N);
    ptrim(D);
    if (pzero(N)) return cst(0);
    if (static_cast<int>(N.size()) > static_cast<int>(D.size()))
        return NIL;  // deg N > deg D: advance terms
    if (D.size() == 1) {  // constant F: cf * delta[n]
        return mul(cst(N[0] / D[0]),
                   mk(Op::Max, sub(cst(1), X), cst(0)));
    }
    // Partial fractions of F(z)/z: terms c z/(z-r)^k.
    std::vector<long double> Dg(D.size() + 1, 0);
    for (std::size_t i = 0; i < D.size(); ++i) Dg[i + 1] = D[i];
    std::vector<TrPF> pf;
    if (!trPartialFrac(N, Dg, pf)) return NIL;
    long double cmax = 0;
    for (const auto& e : pf)
        for (auto c : e.c) cmax = std::max(cmax, std::abs(c));
    std::vector<Id> out;
    for (const auto& e : pf) {
        const auto r = e.r;
        if (std::abs(r) <= 1e-12L) {  // c z^{1-k}: delta[n-(k-1)]
            for (std::size_t k = 0; k < e.c.size(); ++k) {
                const long double cf = e.c[k].real();
                if (std::fabs(cf) <= 1e-15L * cmax) continue;
                out.push_back(mul(
                    cst(cf),
                    mk(Op::Max,
                       sub(cst(1),
                           mk(Op::Abs, sub(X, cst(static_cast<long double>(k))))),
                       cst(0))));
            }
            continue;
        }
        if (trIsRealRoot(r)) {
            for (std::size_t k = 0; k < e.c.size(); ++k) {
                // c * C(n,k) r^{n-k}, k = power-1 here (0-based)
                const long double cf = e.c[k].real() /
                    (trFact(static_cast<int>(k)) *
                     std::pow(r.real(), static_cast<int>(k)));
                if (std::fabs(cf) <= 1e-15L * cmax) continue;
                Id term = cst(cf);
                for (std::size_t j = 0; j < k; ++j)
                    term = mul(term, sub(X, cst(static_cast<long double>(j))));
                term = mul(term, pw(cst(r.real()), X));
                out.push_back(term);
            }
            continue;
        }
        if (r.imag() < 0) continue;  // conjugate handled together
        const long double rho = std::abs(r), beta = std::arg(r);
        for (std::size_t k = 0; k < e.c.size(); ++k) {
            using CL = std::complex<long double>;
            const CL w = 2.0L * e.c[k] /
                         (trFact(static_cast<int>(k)) *
                          std::pow(rho, static_cast<int>(k))) *
                         std::polar(1.0L, -beta * static_cast<long double>(k));
            const long double A = w.real(), B = -w.imag();
            if (std::max(std::fabs(A), std::fabs(B)) <= 1e-15L * cmax)
                continue;
            Id inner = add(mul(cst(A), mk(Op::Cos, mul(cst(beta), X))),
                           mul(cst(B), mk(Op::Sin, mul(cst(beta), X))));
            Id term = inner;
            for (std::size_t j = 0; j < k; ++j)
                term = mul(term, sub(X, cst(static_cast<long double>(j))));
            term = mul(term, pw(cst(rho), X));
            out.push_back(term);
        }
    }
    return trSum(out);
}
// ======== front 5, part 3: lean PDEs (separation of variables) ========
// heat(f,L,alpha[,N|x0,t0]): u_t = alpha u_xx on 0<x<L, u=0 at both
// ends, u(x,0)=f(x). heatn: insulated ends u_x=0 (cosine series).
// heatb(f,L,alpha,u0,u1[,N|x0,t0]): Dirichlet u(0,t)=u0, u(L,t)=u1
// (steady linear profile plus series for f minus profile).
// wave(f,g,L,c[,N|x0,t0]): u_tt = c^2 u_xx, u=0 at both ends,
// u(x,0)=f(x), u_t(x,0)=g(x).
// laprect(f,L,H[,N|x0,y0]): u_xx+u_yy=0 on [0,L]x[0,H], u=0 on
// x=0, x=L, y=0 and u(x,H)=f(x).
// Without the point arguments the result is the series as an
// expression in x and y (y = t for heat/wave, y = y for laprect),
// truncated after N terms (default 50, 1..500; negligible terms
// dropped) and composing with pd/lap/mtaylor. With (x0,t0) it is
// the numeric value, summing adaptively until the tail is below
// ~1e-16 of scale (cap 2000 terms heat/laprect; the wave point
// value uses d'Alembert's formula with the odd 2L-periodic
// extension of f and g -- the exact sum of the series, whose
// algebraic convergence would need thousands of terms; at
// t0=0 resp. y0=H the value is f(x0) in the interior, the boundary
// value at the ends). Fourier coefficients (2/L) int f sin/cos
// (n pi x/L) are computed by adaptive Gauss-Kronrod 7/15 in
// long double (initial panels max(32,n) so narrow features and
// the oscillation are sampled, bisection isolates kinks; f must
// be finite on [0,L] -- a singularity or a non-finite value is
// a clear error, not a silent NaN).
// Coefficients are numeric (parameters must be bound with --set).
inline long double Engine::pdeEval(Id f, long double x) {
    const double sx = xv;
    const long double sxl = xvl;
    xv = static_cast<double>(x);
    xvl = x;
    const long double r = evalL(f);
    xv = sx;
    xvl = sxl;
    return r;
}
inline long double Engine::pdeIntegrand(Engine::PdeQuad& q, long double x) {
    if (--q.budget < 0) { q.bad = true; return 0; }
    const long double fv = pdeEval(q.f, x);
    if (!std::isfinite(fv)) { q.bad = true; return 0; }
    if (q.trig == 0) return std::fabs(fv);
    if (q.trig == 3) return fv;
    return fv * (q.trig == 1 ? std::sin(q.k * x) : std::cos(q.k * x));
}
// Adaptive Gauss-Kronrod 7/15 panel (QUADPACK constants XGK/WGK/
// WG widened to long double): high order handles the oscillation
// sin/cos(n pi x/L) in O(n) panels, bisection isolates kinks.
inline long double Engine::pdeGK(Engine::PdeQuad& q, long double a, long double b,
                  long double tol, int depth) {
    const long double m = 0.5L * (a + b), h = 0.5L * (b - a);
    const long double fc = pdeIntegrand(q, m);
    long double resg = fc * WG[3], resk = fc * WGK[7];
    for (int j = 0; j < 3; ++j) {
        const int qq = 2 * j + 1;
        const long double d = h * XGK[qq];
        const long double s = pdeIntegrand(q, m - d) +
                              pdeIntegrand(q, m + d);
        resg += WG[j] * s;
        resk += WGK[qq] * s;
    }
    for (int j = 0; j < 4; ++j) {
        const int qq = 2 * j;
        const long double d = h * XGK[qq];
        resk += WGK[qq] * (pdeIntegrand(q, m - d) +
                           pdeIntegrand(q, m + d));
    }
    const long double K = resk * h;
    const long double err = std::fabs(resk - resg) * std::fabs(h);
    if (depth <= 0 || q.bad || err <= tol) return K;
    return pdeGK(q, a, m, 0.5L * tol, depth - 1) +
           pdeGK(q, m, b, 0.5L * tol, depth - 1);
}
// int_0^L f(x) trig(n pi x/L) dx; false if f is non-finite
// somewhere sampled or the budget is exhausted.
inline bool Engine::pdeIntegral(Id f, long double L, int n, int trig,
                 long double tolInt, long double& out) {
    const long double pi = std::acos(-1.0L);
    PdeQuad q;
    q.f = f;
    q.k = n * pi / L;
    q.trig = trig;
    const int panels = std::max(32, std::min(n, 4096));
    long double sum = 0;
    for (int i = 0; i < panels; ++i) {
        const long double a = L * i / panels, b = L * (i + 1) / panels;
        sum += pdeGK(q, a, b, tolInt / panels, 40);
        if (q.bad) return false;
    }
    out = sum;
    return std::isfinite(out);
}
// Plain int_a^b f(x) dx (d'Alembert integral of the velocity).
inline bool Engine::pdeIntegralAB(Id f, long double a, long double b,
                   long double tolInt, long double& out) {
    if (a == b) { out = 0; return true; }
    PdeQuad q;
    q.f = f;
    q.trig = 3;
    const int panels = 32;
    long double sum = 0;
    for (int i = 0; i < panels; ++i) {
        const long double u = a + (b - a) * i / panels;
        const long double v = a + (b - a) * (i + 1) / panels;
        sum += pdeGK(q, u, v, tolInt / panels, 40);
        if (q.bad) return false;
    }
    out = sum;
    return std::isfinite(out);
}
// Scale S = (2/L) int |f| (bounds every Fourier coefficient).
inline bool Engine::pdeScale(Id f, long double L, long double& S) {
    long double M = 0;
    for (int i = 0; i <= 256; ++i) {
        const long double v = pdeEval(f, L * i / 256.0L);
        if (!std::isfinite(v)) return false;
        M = std::max(M, std::fabs(v));
    }
    if (M == 0) { S = 0; return true; }
    long double I;
    if (!pdeIntegral(f, L, 0, 0, 1e-14L * L * M, I)) return false;
    S = 2.0L / L * I;
    return true;
}
// Fourier coefficient (2/L) int f trig(n pi x/L), absolute
// tolerance tolCoef (the caller loosens it when a decay factor
// will multiply the coefficient).
inline bool Engine::pdeCoef(Id f, long double L, int n, int trig, long double tolCoef,
             long double& coef) {
    long double I;
    if (!pdeIntegral(f, L, n, trig, tolCoef * L / 2.0L, I)) return false;
    coef = 2.0L / L * I;
    return true;
}
inline Id Engine::pdeLin(long double a, Id v, long double b) {  // a*v + b
    Id r = a == 1 ? v : mul(cst(a), v);
    if (b != 0) r = add(r, cst(b));
    return r;
}
// Symbolic series. kind: 0 heat Dirichlet (u0/u1 boundary values),
// 1 heat Neumann, 2 wave (g = initial velocity), 3 laprect
// (par = H; heat/wave par = alpha resp. c). NIL on failure.
inline Id Engine::pdeSeries(int kind, Id f, Id g, long double L, long double par,
             long double u0, long double u1, int N) {
    const long double pi = std::acos(-1.0L);
    long double Sf, Sg = 0;
    if (!pdeScale(f, L, Sf)) return NIL;
    if (kind == 2 && !pdeScale(g, L, Sg)) return NIL;
    const long double scale = Sf + Sg + std::fabs(u0) + std::fabs(u1);
    const long double drop = 1e-14L * std::max(scale, 1e-300L);
    Id sum = cst(0);
    if (kind == 0 && (u0 != 0 || u1 != 0))
        sum = add(sum, pdeLin((u1 - u0) / L, X, u0));
    if (kind == 1) {  // a0/2
        long double a0;
        if (!pdeCoef(f, L, 0, 2, 5e-16L * std::max(Sf, 1e-300L), a0))
            return NIL;
        if (std::fabs(a0 / 2) > drop) sum = add(sum, cst(a0 / 2));
    }
    for (int n = 1; n <= N; ++n) {
        const long double k = n * pi / L;
        long double cf;
        if (!pdeCoef(f, L, n, kind == 1 ? 2 : 1,
                     5e-16L * std::max(Sf, 1e-300L), cf))
            return NIL;
        if (kind == 0)
            cf -= 2.0L / (n * pi) * (u0 - (n % 2 ? -u1 : u1));
        if (kind == 0 || kind == 1) {
            if (std::fabs(cf) <= drop) continue;
            Id term = mul(cst(cf),
                          mk(kind == 1 ? Op::Cos : Op::Sin,
                             pdeLin(k, X, 0)));
            term = mul(term, mk(Op::Exp, pdeLin(-par * k * k, Y, 0)));
            sum = add(sum, term);
        } else if (kind == 2) {
            long double dg;
            if (!pdeCoef(g, L, n, 1, 5e-16L * std::max(Sg, 1e-300L), dg))
                return NIL;
            const long double vel = dg / (par * k);
            if (std::fabs(cf) <= drop && std::fabs(vel) <= drop) continue;
            Id time = cst(0);
            if (std::fabs(cf) > drop)
                time = add(time, mul(cst(cf),
                                     mk(Op::Cos, pdeLin(par * k, Y, 0))));
            if (std::fabs(vel) > drop)
                time = add(time, mul(cst(vel),
                                     mk(Op::Sin, pdeLin(par * k, Y, 0))));
            sum = add(sum, mul(mk(Op::Sin, pdeLin(k, X, 0)), time));
        } else {  // laprect: sinh(k y)/sinh(k H), stable form
            if (std::fabs(cf) <= drop) continue;
            const long double den = -std::expm1(-2.0L * k * par);
            Id term = mul(cst(cf / den), mk(Op::Sin, pdeLin(k, X, 0)));
            term = mul(term, mk(Op::Exp, pdeLin(k, Y, -k * par)));
            term = mul(term, sub(cst(1),
                                 mk(Op::Exp, pdeLin(-2.0L * k, Y, 0))));
            sum = add(sum, term);
        }
    }
    return sum;
}
// Numeric value at (x0, y0); ok=false on failure (non-finite f).
inline long double Engine::pdePoint(int kind, Id f, Id g, long double L, long double par,
                     long double u0, long double u1, long double x0,
                     long double y0, bool& ok) {
    ok = true;
    const long double pi = std::acos(-1.0L);
    // Initial/top data exactly, boundary value at the ends.
    if ((kind != 3 && y0 == 0) || (kind == 3 && y0 == par)) {
        if (x0 == 0) return kind == 0 ? u0 : kind == 1 ? pdeEval(f, 0) : 0;
        if (x0 == L) return kind == 0 ? u1 : kind == 1 ? pdeEval(f, L) : 0;
        const long double r = pdeEval(f, x0);
        if (!std::isfinite(r)) ok = false;
        return r;
    }
    if (kind == 2) {
        // d'Alembert: u = (F(x-ct)+F(x+ct))/2 + (H(x+ct)-H(x-ct))/(2c)
        // with F, G the odd 2L-periodic extensions of f, g and
        // H(z) = int_0^z G (periodic, since int over a period is 0).
        long double Sf0, Sg0;
        if (!pdeScale(f, L, Sf0) || !pdeScale(g, L, Sg0)) {
            ok = false;
            return 0;
        }
        auto oddExt = [&](Id fn, long double z) -> long double {
            long double r = std::fmod(z, 2.0L * L);
            if (r < 0) r += 2.0L * L;
            return r <= L ? pdeEval(fn, r) : -pdeEval(fn, 2.0L * L - r);
        };
        long double IL;
        if (!pdeIntegralAB(g, 0, L,
                           1e-15L * L * std::max(Sg0, 1e-300L), IL)) {
            ok = false;
            return 0;
        }
        auto H = [&](long double z, bool& hok) -> long double {
            long double r = std::fmod(z, 2.0L * L);
            if (r < 0) r += 2.0L * L;
            long double I;
            if (r <= L) {
                hok = pdeIntegralAB(
                    g, 0, r, 1e-15L * L * std::max(Sg0, 1e-300L), I);
                return I;
            }
            hok = pdeIntegralAB(g, 2.0L * L - r, L,
                                1e-15L * L * std::max(Sg0, 1e-300L), I);
            return IL - I;
        };
        bool hok1, hok2;
        const long double hp = H(x0 + par * y0, hok1);
        const long double hm = H(x0 - par * y0, hok2);
        const long double r =
            0.5L * (oddExt(f, x0 - par * y0) + oddExt(f, x0 + par * y0)) +
            (hp - hm) / (2.0L * par);
        if (!hok1 || !hok2 || !std::isfinite(r)) ok = false;
        return r;
    }
    if (kind == 3 && y0 == 0) return 0;
    if ((kind == 0 || kind == 2 || kind == 3) && (x0 == 0 || x0 == L))
        return kind == 0 ? (x0 == 0 ? u0 : u1) : 0;
    // Kernel route (round 1220): when the eigenfunction decay per
    // mode is slow -- alpha*t << L^2 for heat, H << L or y close to
    // H for laprect -- the coefficient-by-coefficient sum above
    // costs O(N^2) quadrature panels (hangs measured in probe
    // r1204: heat alpha=1e-6 and laprect H=0.01 past 15 s) and a
    // narrow initial/top datum exhausts a coefficient budget
    // (false "f non-finite" refusal).  The same solution is the
    // integral of f against the heat kernel resp. the strip
    // Poisson kernel, summed over the odd/even 2L-periodic images
    // that enforce the side walls; that integral is one adaptive
    // Gauss-Kronrod pass over panels seeded geometrically around
    // x0, the walls and sampled peaks of f, so the narrow kernel
    // peak and narrow data are resolved instead of missed.
    const bool kernelRoute =
        (kind == 0 || kind == 1) ? (par * y0 < 5e-2L * L * L)
        : kind == 3 ? (par < 0.05L * L || par - y0 < 0.05L * L)
                    : false;
    if (kernelRoute) {
        // Sample f for scale and peak seeds (also the finiteness
        // check: a non-finite sample is a clean refusal).
        const int NS = 8192;
        std::vector<long double> fv(NS + 1);
        long double M = 0;
        for (int i = 0; i <= NS; ++i) {
            fv[i] = pdeEval(f, L * i / NS);
            if (!std::isfinite(fv[i])) { ok = false; return 0; }
            M = std::max(M, std::fabs(fv[i]));
        }
        // Written centres join the scale: a datum narrower than
        // the sample grid still sets M (else tolU collapses and
        // every panel bisects to the budget).
        const std::vector<long double> ctrs = quadCentres(f, 0, 0, L);
        for (long double c : ctrs) {
            if (c <= 0 || c >= L) continue;
            const long double v = pdeEval(f, c);
            if (!std::isfinite(v)) { ok = false; return 0; }
            M = std::max(M, std::fabs(v));
        }
        const long double scale =
            std::max({M, std::fabs(u0), std::fabs(u1), 1e-300L});
        const long double tolU = 5e-14L * scale;
        bool bad = false;
        long long budget = 2000000;
        // Kernel K(xi): heat (kind 0 Dirichlet / 1 Neumann) or
        // laprect strip Poisson kernel with Dirichlet side walls.
        const long double a2 = par * y0;               // alpha*t
        const long double g0 = kind == 3 ? 0
            : 1.0L / std::sqrt(4.0L * pi * a2);
        const long double sqA2 = kind == 3 ? 0 : std::sqrt(a2);
        const long double theta = kind == 3 ? pi * y0 / par : 0;
        const long double sinT = kind == 3 ? std::sin(theta) : 0;
        const long double cosT = kind == 3 ? std::cos(theta) : 0;
        const long double imgR =
            kind == 3 ? std::exp(-2.0L * pi * L / par) : 0;
        auto stripImages = [&](long double s0) -> long double {
            // sum_m P(s0 + 2 m L), P(s) = (sinT/par) e^{-u} /
            // (1 + 2 cosT e^{-u} + e^{-2u}), u = pi|s|/par
            // (stable form of (1/(2H)) sinT/(cosh u + cosT)).
            // Only used for par <= 8L, where the image ratio
            // exp(-2 pi L/par) <= e^{-pi/4} and direct iteration
            // converges in ~60 steps.
            long double base = std::fmod(s0, 2.0L * L);
            if (base < 0) base += 2.0L * L;
            long double sum = 0;
            const long double C = sinT / par;
            for (int side = 0; side < 2; ++side) {
                const long double dist0 = side ? 2.0L * L - base : base;
                long double q = std::exp(-pi * dist0 / par);
                for (int it = 0; q > 1e-21L && it < 100; ++it) {
                    sum += C * q / (1.0L + 2.0L * cosT * q + q * q);
                    q *= imgR;
                }
            }
            return sum;
        };
        auto kernel = [&](long double xi) -> long double {
            if (kind == 3) {
                if (par > 8.0L * L) {
                    // Semi-infinite strip Poisson kernel (top data
                    // at distance d = par-y0 < 0.05L, bottom wall
                    // correction ~exp(-2 pi y0/L), negligible here):
                    // (1/(2L)) sinh(a)/(cosh a - cos b),
                    // a = pi d/L, b = pi s/L, written stably.
                    const long double a = pi * (par - y0) / L;
                    const long double sh = std::sinh(a);
                    const long double sh2 = std::sinh(0.5L * a);
                    auto term = [&](long double ss) -> long double {
                        const long double sn =
                            std::sin(0.5L * pi * ss / L);
                        return sh / (4.0L * L * (sh2 * sh2 + sn * sn));
                    };
                    return term(x0 - xi) - term(x0 + xi);
                }
                return stripImages(x0 - xi) - stripImages(x0 + xi);
            }
            auto gauss = [&](long double s) -> long double {
                const long double z = s / (2.0L * sqA2);
                return std::fabs(z) > 30 ? 0 : g0 * std::exp(-z * z);
            };
            const long double sgn = kind == 1 ? 1.0L : -1.0L;
            long double sum = 0;
            for (int m = -2; m <= 2; ++m)
                sum += gauss(x0 - xi + 2.0L * m * L) +
                       sgn * gauss(x0 + xi + 2.0L * m * L);
            return sum;
        };
        auto integrand = [&](long double xi) -> long double {
            if (--budget < 0) { bad = true; return 0; }
            long double v = pdeEval(f, xi);
            if (!std::isfinite(v)) { bad = true; return 0; }
            if (kind == 0) v -= u0 + (u1 - u0) * xi / L;
            return v * kernel(xi);
        };
        // Seeded breakpoints: uniform coarse mesh, geometric
        // ladders around x0 and both walls at the kernel width,
        // and around sampled peaks of f.
        const long double s0 = kind == 3
            ? std::min(par, par - y0)
            : std::sqrt(2.0L * a2);
        std::vector<long double> bp{0, L};
        for (int i = 1; i < 64; ++i) bp.push_back(L * i / 64.0L);
        auto ladder = [&](long double c, long double w,
                          int kMin = -4, int kMax = 40) {
            for (int k = kMin; k < kMax; ++k) {
                const long double d = w * std::ldexp(1.0L, k);
                if (d > 2.0L * L) break;
                if (c - d > 0 && c - d < L) bp.push_back(c - d);
                if (c + d > 0 && c + d < L) bp.push_back(c + d);
            }
        };
        ladder(x0, s0);
        ladder(0, s0);
        ladder(L, s0);
        int peaks = 0;
        for (int i = 1; i < NS && peaks < 32; ++i) {
            if (std::fabs(fv[i]) > 1e-3L * M &&
                std::fabs(fv[i]) >= std::fabs(fv[i - 1]) &&
                std::fabs(fv[i]) >= std::fabs(fv[i + 1])) {
                ladder(L * i / NS, L / NS, -10, 14);
                ++peaks;
            }
        }
        // Written centres of f (a narrow datum between samples
        // still gets a geometric ladder down to ~1e-19 L).
        int nCtr = 0;
        for (long double c : ctrs) {
            if (c > 0 && c < L && ++nCtr <= 16) ladder(c, s0, -64, 40);
        }
        std::sort(bp.begin(), bp.end());
        bp.erase(std::unique(bp.begin(), bp.end()), bp.end());
        struct Panel { long double a, b, tol; int depth; };
        std::vector<Panel> stack;
        const long double nPan = static_cast<long double>(bp.size() - 1);
        for (std::size_t i = 0; i + 1 < bp.size(); ++i)
            stack.push_back({bp[i], bp[i + 1],
                             tolU * (0.5L * (bp[i + 1] - bp[i]) / L +
                                     0.5L / nPan),
                             50});
        long double sum = 0;
        while (!stack.empty() && !bad) {
            const Panel p = stack.back();
            stack.pop_back();
            const long double m = 0.5L * (p.a + p.b);
            const long double h = 0.5L * (p.b - p.a);
            const long double fc = integrand(m);
            long double resg = fc * WG[3], resk = fc * WGK[7];
            for (int j = 0; j < 3; ++j) {
                const int qq = 2 * j + 1;
                const long double d = h * XGK[qq];
                const long double s = integrand(m - d) +
                                      integrand(m + d);
                resg += WG[j] * s;
                resk += WGK[qq] * s;
            }
            for (int j = 0; j < 4; ++j) {
                const int qq = 2 * j;
                const long double d = h * XGK[qq];
                resk += WGK[qq] * (integrand(m - d) +
                                   integrand(m + d));
            }
            const long double err =
                std::fabs(resk - resg) * std::fabs(h);
            // Accept at the rounding floor too: err/tol stays
            // constant under bisection when the integrand peak is
            // tall (err ~ eps*|panel integral|), so tol alone
            // would bisect to the depth cap and exhaust the budget.
            const long double floorErr =
                200.0L * std::numeric_limits<long double>::epsilon() *
                std::fabs(resk * h);
            if (bad || p.depth <= 0 || err <= std::max(p.tol, floorErr)) {
                sum += resk * h;
            } else {
                stack.push_back({p.a, m, 0.5L * p.tol, p.depth - 1});
                stack.push_back({m, p.b, 0.5L * p.tol, p.depth - 1});
            }
        }
        if (bad || !std::isfinite(sum)) { ok = false; return 0; }
        if (kind == 0) sum += u0 + (u1 - u0) * x0 / L;
        return sum;
    }
    long double Sf, Sg = 0;
    if (!pdeScale(f, L, Sf)) { ok = false; return 0; }
    if (kind == 2 && !pdeScale(g, L, Sg)) { ok = false; return 0; }
    const long double scale =
        Sf + (kind == 2 ? Sg * L / (par * pi) : 0) +
        std::fabs(u0) + std::fabs(u1);
    if (scale == 0) return 0;
    long double sum = 0;
    if (kind == 0) sum = u0 + (u1 - u0) * x0 / L;
    if (kind == 1) {
        long double a0;
        if (!pdeCoef(f, L, 0, 2, 5e-16L * std::max(Sf, 1e-300L), a0)) {
            ok = false;
            return 0;
        }
        sum = a0 / 2;
    }
    const long double bound =  // |coefficient| bound incl. BC part
        Sf + 2.0L / pi * (std::fabs(u0) + std::fabs(u1));
    const int nmax = 2000;  // wave returned via d'Alembert above
    int smallRun = 0;
    for (int n = 1; n <= nmax; ++n) {
        const long double k = n * pi / L;
        long double decay = 1;  // factor multiplying the coefficient
        if (kind == 0 || kind == 1) {
            decay = std::exp(-par * k * k * y0);
            // Tail bound: geometric with ratio exp(-par pi^2 y0
            // (2n+1)/L^2) from here on.
            const long double ratio =
                std::exp(-par * pi * pi * y0 * (2.0L * n + 1) / (L * L));
            if (bound * decay / std::max(1.0L - ratio, 1e-300L) <=
                1e-17L * scale)
                break;
        } else if (kind == 3) {
            decay = std::exp(-k * (par - y0)) *
                    (-std::expm1(-2.0L * k * y0)) /
                    (-std::expm1(-2.0L * k * par));
            const long double ratio = std::exp(-pi * (par - y0) / L);
            if (Sf * decay / std::max(1.0L - ratio, 1e-300L) <=
                1e-17L * scale)
                break;
        }
        // Loosen the coefficient tolerance when the decay factor
        // will shrink its error anyway (never below the strict
        // 5e-16*Sf, never above Sf itself).
        const long double tolCoef = std::min(
            std::max(5e-16L * std::max(Sf, 1e-300L),
                     1e-17L * scale / std::max(decay, 1e-300L)),
            std::max(Sf, 1e-300L));
        long double cf;
        if (!pdeCoef(f, L, n, kind == 1 ? 2 : 1, tolCoef, cf)) {
            ok = false;
            return 0;
        }
        if (kind == 0)
            cf -= 2.0L / (n * pi) * (u0 - (n % 2 ? -u1 : u1));
        long double term;
        if (kind == 1)
            term = cf * std::cos(k * x0) * decay;
        else if (kind == 2) {
            long double dg;
            if (!pdeCoef(g, L, n, 1, 5e-16L * std::max(Sg, 1e-300L),
                         dg)) {
                ok = false;
                return 0;
            }
            term = (cf * std::cos(par * k * y0) +
                    dg / (par * k) * std::sin(par * k * y0)) *
                   std::sin(k * x0);
        } else
            term = cf * std::sin(k * x0) * decay;
        sum += term;
        if (kind == 2) {  // no decay: stop on a run of tiny terms
            if (std::fabs(term) <= 1e-16L * scale) {
                if (++smallRun >= 40 && n >= 80) break;
            } else
                smallRun = 0;
        }
    }
    return sum;
}
