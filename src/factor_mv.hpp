// factor_mv.hpp -- inline definitions of struct Engine members declared
// in symbolic.hpp (split phase 2, round 528; last module, split complete).
// Multivariate factorisation in 2D/3D.
// Included by symbolic.hpp after the class definition; not a standalone header.

// ======== item 11 (algebraic core), part 15: factor/simplify in 3 variables (separable) ========
// Polynomials/rationals in x, y, z that are separable — f = s * X(x) * Y(y) * Z(z),
// product of a univariate polynomial per variable (times a scalar) — factor and
// simplify per variable, with the univariate machinery of parts 1-6
// (polyGCDT / factorPolyT). Genuinely multivariate polynomials in
// x, y factor in part 17 (homogeneous and monomial-substitution cases);
// the rest (e.g.: x^2-y^2+x-y) require general multivariate factorisation,
// which is left for the next part; here they return f unchanged
// (without k) / a clear error (with k), never a wrong value.
// It is not the forbidden polynomial integration-by-parts rule (rounds 7/8) — it is polynomial
// algebra, without expansion that cancels. Guards: degree <= 20 per variable
// (polyCoef3T) and <= 20 per univariate factor (factorPolyT).
// Tests whether the 3D grid c is an outer product: returns the scalar s and the
// three monic univariate parts (or {1} when the variable does not appear),
// with s * ax * ay * az == c. false when it is not separable.
template <typename T> inline bool Engine::separable3T(const std::vector<std::vector<std::vector<T>>>& cin,
                                              T& s, std::vector<T>& ax, std::vector<T>& ay, std::vector<T>& az) {
    std::vector<std::vector<std::vector<T>>> c = cin;
    ptrim3T<T>(c);
    const T sc = pnorm3T<T>(c);
    if (c.empty() || !(sc > T(0)) || !std::isfinite(sc)) return false;
    // Pivot: the entry of largest modulus (minimises the relative error).
    std::size_t i0 = 0, j0 = 0, k0 = 0;
    T piv = T(0);
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k)
                if (std::abs(c[i][j][k]) > std::abs(piv)) { piv = c[i][j][k]; i0 = i; j0 = j; k0 = k; }
    if (piv == T(0)) return false;
    const std::size_t nx = c.size();
    std::size_t ny = 0, nz = 0;
    for (const auto& pl : c) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
    ax.assign(nx, T(0));
    ay.assign(ny, T(0));
    az.assign(nz, T(0));
    for (std::size_t i = 0; i < nx; ++i) ax[i] = c[i][j0][k0];
    for (std::size_t j = 0; j < ny; ++j) ay[j] = c[i0][j][k0] / piv;
    for (std::size_t k = 0; k < nz; ++k) az[k] = c[i0][j0][k] / piv;
    // (part 57) Tolerance PER ENTRY, not by the global scale sc:
    // the model ax*ay*az is built from the pivot row/column, so
    // it matches the pivot cross by construction; the only thing the
    // test checks is the cross terms (e.g.: x^9*y^9). With
    // tol = 1e-9*sc, a SUM polynomial x^9+y^9+C passed as
    // separable when C >= ~31623: the cross term that the model
    // invents is worth 1/C, and 1/C <= 1e-9*C; the 8-point validation of
    // factorSep3T also passed for C >= ~1,97e7 (at the point (3,3,3)
    // the error x^9*y^9/C = 3,87e8/C stays below 1e-6*C), and the
    // factor returned 10 spurious factors (x^9+C)(y^9+C)/C instead of
    // 1 — and 20 in the decic x nonic product with C = 7e7. The per-entry
    // tolerance (relative to its own coefficient, with a 1e-9 absolute
    // floor) rejects the invented term (1/C >> 1e-9) and still
    // accepts genuine separable ones: in them the model is exact up to
    // rounding ~1e-16 relative, and zero entries of the model
    // are exactly zero (one of the factors is 0).
    // (part 60) Tolerance relative to max(|c|, |model|), WITHOUT an absolute
    // floor: with the 1e-9 floor of part 57, the invented cross
    // term 1/C passed when C > 1e9 — x^10+y^10+1e12 became
    // "separable" with 10 spurious factors (the 5 quadratics of
    // x^10+C plus the 5 of y^10+C), and the same for nonic (10) and
    // undecic (12); the 8-point validation of factorSep3T also did
    // not catch it (error x^10*y^10/C ~ 3,5e-3 at (3,3,3) against
    // 1e-6*C = 1e6). Without a floor, 1/C is rejected for any C:
    // the genuine model is exact up to ~1e-16 relative, and a
    // zero entry of the model is only nonzero when the three factors
    // are nonzero — i.e. a truly invented term, not noise.
    for (std::size_t i = 0; i < nx; ++i)
        for (std::size_t j = 0; j < ny; ++j)
            for (std::size_t k = 0; k < nz; ++k) {
                const T model = ax[i] * ay[j] * az[k];
                if (std::abs(c[i][j][k] - model) > T(1e-9) * std::max(std::abs(c[i][j][k]), std::abs(model))) return false;
            }
    // Normalises the parts to monic, accumulating the scalar in s.
    s = T(1);
    std::vector<T>* parts[3] = {&ax, &ay, &az};
    for (auto* pp : parts) {
        ptrim(*pp);
        if (pp->empty()) return false;
        const T lc = pp->back();
        if (lc == T(0) || !std::isfinite(lc)) return false;
        s *= lc;
        for (T& v : *pp) v /= lc;
    }
    return true;
}
// 3D grid of the outer product s * ax(x) * ay(y) * az(z).
template <typename T> inline std::vector<std::vector<std::vector<T>>> Engine::outer3T(T s, const std::vector<T>& ax,
                                                                               const std::vector<T>& ay, const std::vector<T>& az) {
    std::vector<std::vector<std::vector<T>>> c(ax.size(), std::vector<std::vector<T>>(ay.size(), std::vector<T>(az.size(), T(0))));
    for (std::size_t i = 0; i < ax.size(); ++i)
        for (std::size_t j = 0; j < ay.size(); ++j)
            for (std::size_t k = 0; k < az.size(); ++k) c[i][j][k] = s * ax[i] * ay[j] * az[k];
    ptrim3T<T>(c);
    return c;
}
// Product of two 3D grids (convolution). false when some
// dimension exceeds 21 (same cap as the Mul of polyCoef3T: degree <= 20);
// an empty grid on input (zero polynomial) gives a zero product.
template <typename T> inline bool Engine::pmulGrid3T(
        const std::vector<std::vector<std::vector<T>>>& a, const std::vector<std::vector<std::vector<T>>>& b,
        std::vector<std::vector<std::vector<T>>>& c, int maxDeg) {
    if (a.empty() || b.empty()) { c.clear(); return true; }
    std::size_t ay = 0, az = 0, by = 0, bz = 0;
    for (const auto& pl : a) { ay = std::max(ay, pl.size()); for (const auto& row : pl) az = std::max(az, row.size()); }
    for (const auto& pl : b) { by = std::max(by, pl.size()); for (const auto& row : pl) bz = std::max(bz, row.size()); }
    if (a.size() + b.size() > static_cast<std::size_t>(maxDeg) + 2 || ay + by > static_cast<std::size_t>(maxDeg) + 2 || az + bz > static_cast<std::size_t>(maxDeg) + 2) return false;
    c.assign(a.size() + b.size() - 1,
        std::vector<std::vector<T>>(ay + by - 1, std::vector<T>(az + bz - 1, T(0))));
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < a[i].size(); ++j)
            for (std::size_t k = 0; k < a[i][j].size(); ++k) {
                if (a[i][j][k] == T(0)) continue;
                for (std::size_t d = 0; d < b.size(); ++d)
                    for (std::size_t e = 0; e < b[d].size(); ++e)
                        for (std::size_t g = 0; g < b[d][e].size(); ++g)
                            c[i + d][j + e][k + g] += a[i][j][k] * b[d][e][g];
            }
    ptrim3T<T>(c);
    return true;
}
// i as a ratio of polynomials N/D in x, y, z (3D grids). Mirror of
// ratCoefT with polyCoef3T / padd3T / psub3T / pmulGrid3T; Div by a
// constant already comes from polyCoef3T. Guards: depth <= 30,
// grid dimension <= 19, exponent |n| <= 16.
template <typename T> inline bool Engine::ratCoef3T(Id i, std::vector<std::vector<std::vector<T>>>& N,
                                     std::vector<std::vector<std::vector<T>>>& D, int depth,
                                     int maxDeg) const {
    if (depth > 30) return false;
    std::vector<std::vector<std::vector<T>>> c;
    if (polyCoef3T<T>(i, c, 0, maxDeg)) { N = c; D = {{{T(1)}}}; return true; }
    const Node nd = t[i];
    std::vector<std::vector<std::vector<T>>> n1, d1, n2, d2;
    switch (nd.op) {
        case Op::Neg:
            if (!ratCoef3T<T>(nd.a, N, D, depth + 1, maxDeg)) return false;
            for (auto& pl : N) for (auto& row : pl) for (T& v : row) v = -v;
            return true;
        case Op::Add: {
            if (!ratCoef3T<T>(nd.a, n1, d1, depth + 1, maxDeg) || !ratCoef3T<T>(nd.b, n2, d2, depth + 1, maxDeg)) return false;
            std::vector<std::vector<std::vector<T>>> p1, p2;
            if (!pmulGrid3T<T>(n1, d2, p1, maxDeg) || !pmulGrid3T<T>(n2, d1, p2, maxDeg) || !pmulGrid3T<T>(d1, d2, D, maxDeg)) return false;
            N = padd3T<T>(p1, p2);
            break;
        }
        case Op::Sub: {
            if (!ratCoef3T<T>(nd.a, n1, d1, depth + 1, maxDeg) || !ratCoef3T<T>(nd.b, n2, d2, depth + 1, maxDeg)) return false;
            std::vector<std::vector<std::vector<T>>> p1, p2;
            if (!pmulGrid3T<T>(n1, d2, p1, maxDeg) || !pmulGrid3T<T>(n2, d1, p2, maxDeg) || !pmulGrid3T<T>(d1, d2, D, maxDeg)) return false;
            N = psub3T<T>(p1, p2);
            break;
        }
        case Op::Mul:
            if (!ratCoef3T<T>(nd.a, n1, d1, depth + 1, maxDeg) || !ratCoef3T<T>(nd.b, n2, d2, depth + 1, maxDeg)) return false;
            if (!pmulGrid3T<T>(n1, n2, N, maxDeg) || !pmulGrid3T<T>(d1, d2, D, maxDeg)) return false;
            break;
        case Op::Div: {
            if (!ratCoef3T<T>(nd.a, n1, d1, depth + 1, maxDeg) || !ratCoef3T<T>(nd.b, n2, d2, depth + 1, maxDeg)) return false;
            if (pnorm3T<T>(n2) == T(0)) return false;
            if (!pmulGrid3T<T>(n1, d2, N, maxDeg) || !pmulGrid3T<T>(d1, n2, D, maxDeg)) return false;
            break;
        }
        case Op::PowI: {
            if (nd.n == 0 || std::abs(nd.n) > std::max(16, maxDeg)) return false;  // r697
            if (!ratCoef3T<T>(nd.a, n1, d1, depth + 1, maxDeg)) return false;
            if (nd.n < 0) std::swap(n1, d1);
            if (pnorm3T<T>(n1) == T(0) && nd.n < 0) return false;
            N = {{{T(1)}}};
            D = {{{T(1)}}};
            for (int k = 0; k < std::abs(nd.n); ++k) {
                std::vector<std::vector<std::vector<T>>> tN, tD;
                if (!pmulGrid3T<T>(N, n1, tN, maxDeg) || !pmulGrid3T<T>(D, d1, tD, maxDeg)) return false;
                N = std::move(tN);
                D = std::move(tD);
            }
            break;
        }
        default: return false;
    }
    // Round 760 (multivariable part 28): an exactly zero numerator
    // is a valid reading (empty grid), not a refusal. Before this,
    // simplify(1/(x+y)-1/(x+y)) and lap(ln(x^2+y^2)) came back
    // uncancelled while the univariate/parameter forms gave 0,
    // because the exact cancellation left N empty and this check
    // rejected the whole reading. Only a zero/empty denominator
    // refuses; callers turn a zero numerator into cst(0).
    if (D.empty() || pnorm3T<T>(D) == T(0)) return false;
    return true;
}
// Node of a univariate factor in variable var (0 = x, 1 = y, 2 = z).
template <typename T> inline Id Engine::fromCoefVar3T(int var, const std::vector<T>& coef) {
    std::vector<std::vector<std::vector<T>>> c;
    if (var == 0) { c.assign(coef.size(), std::vector<std::vector<T>>(1, std::vector<T>(1, T(0)))); for (std::size_t i = 0; i < coef.size(); ++i) c[i][0][0] = coef[i]; }
    else if (var == 1) { c.assign(1, std::vector<std::vector<T>>(coef.size(), std::vector<T>(1, T(0)))); for (std::size_t j = 0; j < coef.size(); ++j) c[0][j][0] = coef[j]; }
    else { c.assign(1, std::vector<std::vector<T>>(1, std::vector<T>(coef.size(), T(0)))); for (std::size_t k = 0; k < coef.size(); ++k) c[0][0][k] = coef[k]; }
    return fromCoef3T<T>(c);
}
// Factors a separable polynomial in x, y, z (3D grid): returns the
// total scalar lc and the list of factors (variable, univariate
// coefficients), in the order x, then y, then z (in each variable, the
// deterministic order of factorPolyT). Validation: lc * product of the
// factors == original grid at 8 points (eval3T, tolerance 1e-6 of the
// scale). false when it is not separable, constant or not factorable.
template <typename T> inline bool Engine::factorSep3T(const std::vector<std::vector<std::vector<T>>>& c,
                                              T& lc, std::vector<std::pair<int, std::vector<T>>>& fac) {
    T s;
    std::vector<T> ax, ay, az;
    if (!separable3T<T>(c, s, ax, ay, az)) return false;
    lc = s;
    fac.clear();
    const std::vector<T>* parts[3] = {&ax, &ay, &az};
    for (int v = 0; v < 3; ++v) {
        const std::vector<T>& p = *parts[static_cast<std::size_t>(v)];
        if (p.size() <= 1) continue;  // absent variable: scalar only
        T lcp;
        std::vector<std::vector<T>> fp;
        if (!factorPolyT<T>(p, lcp, fp, 64)) return false;  // part 37: separable parts up to degree 64
        if (lcp != T(1)) return false;  // monic part: should not happen
        for (const auto& fv : fp) fac.emplace_back(v, fv);
    }
    if (fac.empty()) return false;  // constant: not factorable
    // Numerical validation at 8 points (x, y, z).
    static const T pts[8][3] = {{T(0.3), T(1.7), T(-0.9)}, {T(1), T(2), T(3)}, {T(2), T(-1), T(0.5)},
                                {T(-1.5), T(0.25), T(2)}, {T(0), T(1), T(1)}, {T(3), T(3), T(3)},
                                {T(0.5), T(0.5), T(0.5)}, {T(2), T(2), T(-2)}};
    for (const auto& pt : pts) {
        T sc0 = T(0), sc1 = T(0);
        const T v0 = eval3T<T>(c, pt[0], pt[1], pt[2], sc0);
        T vp = lc;
        for (const auto& fv : fac) {
            const T& vv = fv.first == 0 ? pt[0] : fv.first == 1 ? pt[1] : pt[2];
            T acc = T(0);
            for (std::size_t q = fv.second.size(); q-- > 0;) acc = acc * vv + fv.second[q];
            vp *= acc;
        }
        sc1 = std::abs(vp);
        if (std::abs(v0 - vp) > T(1e-6) * std::max(T(1), std::max(sc0, sc1))) return false;
    }
    return true;
}
// Number of irreducible factors of a separable polynomial in x, y, z
// (counting multiplicity); -1 when it is not separable/factorable.
template <typename T> inline int Engine::factorCountSep3T(Id f) const {
    std::vector<std::vector<std::vector<T>>> c;
    if (!polyCoef3T<T>(f, c, 0, 64)) return -1;
    T lc;
    std::vector<std::pair<int, std::vector<T>>> fac;
    if (!factorSep3T<T>(c, lc, fac)) return -1;
    return static_cast<int>(fac.size());
}
// factor(f[,k]) for a separable polynomial in x, y, z (same semantics
// as factorRatT: without k, the product lc * factors; k=0, the count;
// k>=1, the k-th factor). k < 0 returns f unchanged when it is not
// separable/factorable; k >= 0 returns NIL (clear error in the parser).
template <typename T> inline Id Engine::factorRatSep3T(Id f, int k) {
    std::vector<std::vector<std::vector<T>>> c;
    if (!polyCoef3T<T>(f, c, 0, 64)) return k < 0 ? f : NIL;
    T lc;
    std::vector<std::pair<int, std::vector<T>>> fac;
    if (!factorSep3T<T>(c, lc, fac)) return k < 0 ? f : NIL;
    if (k == 0) return cst(T(fac.size()));
    if (k >= 1) {
        if (k > static_cast<int>(fac.size())) return NIL;
        return fromCoefVar3T<T>(fac[static_cast<std::size_t>(k) - 1].first, fac[static_cast<std::size_t>(k) - 1].second);
    }
    Id r = cst(lc);
    for (const auto& fv : fac) r = mul(r, fromCoefVar3T<T>(fv.first, fv.second));
    return r;
}
// ======== item 11 (algebraic core), part 17: multivariate factorisation in 2 variables ========
// factor(f[,k]) for genuinely multivariate polynomials in x and y,
// in two cases that reduce to univariate factorisation (factorPolyT):
// (a) homogeneous of total degree n: P(x,y) = y^n * Q(x/y), Q(t) = P(t,1);
// each factor of Q becomes a factor of P — linear (t-r) -> (x-r*y),
// quadratic (t^2+p*t+q) -> (x^2+p*x*y+q*y^2) — and what remains of
// y^n when deg Q < n becomes (n - deg Q) copies of the factor y;
// (b) monomial substitution: P = x^i0 * y^j0 * Q(x^a*y^b), with (a,b)
// primitive and all terms on the ray (i0,j0) + k*(a,b); each
// factor of Q becomes a factor in m = x^a*y^b, plus i0 copies of x and j0 of
// y. Case (a) covers x^2-y^2, x^3-y^3, x^4-y^4, x^2+xy+y^2
// (irreducible: 1 factor) and monomials; case (b) covers x^2*y^2-1 =
// (xy-1)(xy+1), x^2*y^2-x^4*y^4, etc. Polynomials outside the two cases
// (e.g.: x^2-y^2+x-y = (x-y)(x+y+1)) remain unfactored — they require
// general multivariate factorisation (next part). Validation: lc *
// product of the factors == original grid, coefficient by coefficient
// (tolerance 1e-6 of the scale). It is not the forbidden polynomial
// integration-by-parts rule (rounds 7/8) — it is polynomial algebra, without expansion that
// cancels. Guards: degree <= 20 per variable (polyCoef3T), total degree
// <= 20 (factorPolyT), without z.
// Factors a homogeneous polynomial in x, y (2D grid c[i][j]): returns
// the scalar lc and the factors as 2D grids. false when it is not
// homogeneous, constant or Q does not factor.
template <typename T> inline bool Engine::factorHom2T(const std::vector<std::vector<T>>& c,
                                              T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    int n = -1;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            if (c[i][j] != T(0)) n = std::max(n, static_cast<int>(i + j));
    if (n < 1) return false;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            if (c[i][j] != T(0) && static_cast<int>(i + j) != n) return false;
    std::vector<T> Q(static_cast<std::size_t>(n) + 1, T(0));
    for (int k = 0; k <= n; ++k) {
        const int j = n - k;
        if (k < static_cast<int>(c.size()) && j >= 0 && j < static_cast<int>(c[static_cast<std::size_t>(k)].size()))
            Q[static_cast<std::size_t>(k)] = c[static_cast<std::size_t>(k)][static_cast<std::size_t>(j)];
    }
    ptrim(Q);
    if (Q.empty()) return false;
    fac.clear();
    if (Q.size() <= 1) {  // Q constante: P = lc * y^n
        lc = Q[0];
        for (int t = 0; t < n; ++t) fac.push_back(std::vector<std::vector<T>>{std::vector<T>{T(0), T(1)}});
        return true;
    }
    T lcQ;
    std::vector<std::vector<T>> qfac;
    if (!factorPolyT<T>(Q, lcQ, qfac, 64)) return false;  // part 37: homogeneous/monomial quotient up to degree 64
    lc = lcQ;
    int m = 0;
    for (const auto& qf : qfac) {
        if (qf.size() == 2) {  // (t + c0) -> (x + c0*y)
            std::vector<std::vector<T>> g(2, std::vector<T>(2, T(0)));
            g[1][0] = T(1);
            g[0][1] = qf[0];
            fac.push_back(g);
            m += 1;
        } else if (qf.size() == 3) {  // (t^2 + p*t + q0) -> (x^2 + p*x*y + q0*y^2)
            std::vector<std::vector<T>> g(3, std::vector<T>(3, T(0)));
            g[2][0] = T(1);
            g[1][1] = qf[1];
            g[0][2] = qf[0];
            fac.push_back(g);
            m += 2;
        } else return false;
    }
    for (int t = 0; t < n - m; ++t) fac.push_back(std::vector<std::vector<T>>{std::vector<T>{T(0), T(1)}});  // y factor
    return true;
}
// Factors P = x^i0 * y^j0 * Q(x^a*y^b) (2D grid): returns the scalar
// lc and the factors as 2D grids. false when the terms are not
// on a single ray, (a,b) is axial (univariate case, which the
// separable one already covers) or Q does not factor. When the ray descends in y
// (b < 0), P = x^i0 * y^jmin * S(x^a, y^|b|), with S homogeneous of
// degree K in (u,v) = (x^a, y^|b|) and S(t,1) = Q(t): each factor of Q
// becomes a factor in (u,v) — linear (t-r) -> (x^a - r*y^|b|), quadratic
// (t^2+p*t+q) -> (x^2a + p*x^a*y^|b| + q*y^2|b|) — and the monomial
// prefactor is x^i0 * y^jmin (jmin = j0 + b*K). Before this part, the
// b < 0 branch built grids with b+1 columns and threw
// std::length_error (e.g.: factor(x^4-y^2,0) and factor(y^2+x^2*y+x^4,0)
// aborted the factor); now it factors: x^4-y^2 = (x^2-y)(x^2+y) and
// y^2+x^2*y+x^4 is irreducible (1 factor).
template <typename T> inline bool Engine::factorMono2T(const std::vector<std::vector<T>>& c,
                                               T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    int i0 = -1, j0 = -1, tot0 = -1;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            if (c[i][j] != T(0) && (tot0 < 0 || static_cast<int>(i + j) < tot0 ||
                                    (static_cast<int>(i + j) == tot0 && static_cast<int>(i) < i0))) {
                i0 = static_cast<int>(i);
                j0 = static_cast<int>(j);
                tot0 = static_cast<int>(i + j);
            }
    if (i0 < 0) return false;
    // Direction: term of smallest total degree above (i0,j0).
    int i1 = -1, j1 = -1, tot1 = -1;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            if (c[i][j] != T(0) && static_cast<int>(i + j) > tot0 &&
                (tot1 < 0 || static_cast<int>(i + j) < tot1 ||
                 (static_cast<int>(i + j) == tot1 && static_cast<int>(i) < i1))) {
                i1 = static_cast<int>(i);
                j1 = static_cast<int>(j);
                tot1 = static_cast<int>(i + j);
            }
    if (i1 < 0) return false;  // monomial: homogeneous already covers it
    int a = i1 - i0, b = j1 - j0;
    int g = a < 0 ? -a : a, h = b < 0 ? -b : b;
    while (h != 0) { const int r = g % h; g = h; h = r; }
    if (g == 0) return false;
    a /= g;
    b /= g;
    if (a < 0 || (a == 0 && b < 0)) { a = -a; b = -b; }  // a > 0, or a == 0 and b > 0
    if (a == 0 || b == 0) return false;  // axial: univariate
    int K = -1;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j) {
            if (c[i][j] == T(0)) continue;
            const int ti = static_cast<int>(i) - i0, tj = static_cast<int>(j) - j0;
            if (ti * b != tj * a || ti % a != 0 || ti / a < 0) return false;
            K = std::max(K, ti / a);
        }
    if (K < 0) return false;
    std::vector<T> Q(static_cast<std::size_t>(K) + 1, T(0));
    for (int k = 0; k <= K; ++k)
        Q[static_cast<std::size_t>(k)] = c[static_cast<std::size_t>(i0 + a * k)][static_cast<std::size_t>(j0 + b * k)];
    ptrim(Q);
    if (Q.empty()) return false;
    fac.clear();
    // b >= 0: factors in m = x^a*y^b, as before — linear (m + c0),
    // quadratic (m^2 + p*m + q0). b < 0: factors in (u,v) =
    // (x^a, y^|b|) — linear (u + c0*v), quadratic
    // (u^2 + p*u*v + q0*v^2). jmon is the smallest power of y in P
    // (j0 when b >= 0, j0 + b*K when b < 0).
    const int bb = b < 0 ? -b : b;
    const int jmon = b < 0 ? j0 + b * K : j0;
    if (Q.size() <= 1) {  // Q constante: P = lc * x^i0 * y^jmon
        lc = Q[0];
    } else {
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(Q, lcQ, qfac, 64)) return false;  // part 37: homogeneous/monomial quotient up to degree 64
        lc = lcQ;
        for (const auto& qf : qfac) {
            if (qf.size() == 2) {
                if (b >= 0) {  // (m + c0), m = x^a*y^b
                    std::vector<std::vector<T>> gr(static_cast<std::size_t>(a) + 1, std::vector<T>(static_cast<std::size_t>(b) + 1, T(0)));
                    gr[static_cast<std::size_t>(a)][static_cast<std::size_t>(b)] = T(1);
                    gr[0][0] = qf[0];
                    fac.push_back(gr);
                } else {  // (u + c0*v), u = x^a, v = y^bb
                    std::vector<std::vector<T>> gr(static_cast<std::size_t>(a) + 1, std::vector<T>(static_cast<std::size_t>(bb) + 1, T(0)));
                    gr[static_cast<std::size_t>(a)][0] = T(1);
                    gr[0][static_cast<std::size_t>(bb)] = qf[0];
                    fac.push_back(gr);
                }
            } else if (qf.size() == 3) {
                if (b >= 0) {  // (m^2 + p*m + q0)
                    std::vector<std::vector<T>> gr(static_cast<std::size_t>(2 * a) + 1, std::vector<T>(static_cast<std::size_t>(2 * b) + 1, T(0)));
                    gr[static_cast<std::size_t>(2 * a)][static_cast<std::size_t>(2 * b)] = T(1);
                    gr[static_cast<std::size_t>(a)][static_cast<std::size_t>(b)] = qf[1];
                    gr[0][0] = qf[0];
                    fac.push_back(gr);
                } else {  // (u^2 + p*u*v + q0*v^2)
                    std::vector<std::vector<T>> gr(static_cast<std::size_t>(2 * a) + 1, std::vector<T>(static_cast<std::size_t>(2 * bb) + 1, T(0)));
                    gr[static_cast<std::size_t>(2 * a)][0] = T(1);
                    gr[static_cast<std::size_t>(a)][static_cast<std::size_t>(bb)] = qf[1];
                    gr[0][static_cast<std::size_t>(2 * bb)] = qf[0];
                    fac.push_back(gr);
                }
            } else return false;
        }
    }
    for (int t = 0; t < i0; ++t) fac.push_back(std::vector<std::vector<T>>{std::vector<T>{T(0)}, std::vector<T>{T(1)}});  // x factor
    for (int t = 0; t < jmon; ++t) fac.push_back(std::vector<std::vector<T>>{std::vector<T>{T(0), T(1)}});  // y factor
    return true;
}
// ======== item 11 (algebraic core), part 18: general multivariate factorisation in 2 variables — linear factors ========
// factor(f[,k]) for genuinely multivariate polynomials in x and y
// with linear factors: (x + a*y + b) divides P iff P(-a*y-b, y) == 0
// in y, i.e., all coefficients r_m(a,b) of y^m vanish; the
// (a,b) are the real solutions of the system {r_m} (2D Groebner +
// polyRealRootsT, mirroring gsolveSolT, with residual verification
// on all r_m) — and the factors (x + b) and (y + b) also come out via the
// GCD of the coefficients (polyGCDT). Each candidate is confirmed by
// exact division (divLinX2T/divLinY2T, repeated for multiplicity);
// the search repeats on the remainder until it finds nothing more (the Groebner of P
// may miss a factor that that of the remainder, smaller, finds). The remainder R is
// factored again (univariate / homogeneous / monomial) and, if it has
// total degree <= 3 and does not factor by those paths, counts as a
// single irreducible factor — any factorisation of it would include a
// linear factor, which the search would already have found. If R has degree >= 4 and
// does not factor, returns false (do not assert an incomplete factorisation: R
// could be a product of two quadratics — next part). Guards:
// total degree <= 12. It is not the forbidden polynomial
// integration-by-parts rule (rounds 7/8) — it is polynomial algebra, without expansion that cancels.
// (a*y + b) * p(y) (1D polynomial in y).
template <typename T> inline std::vector<T> Engine::pmulLinYT(const std::vector<T>& p, T a, T b) {
    std::vector<T> r(p.size() + 1, T(0));
    for (std::size_t j = 0; j < p.size(); ++j) {
        r[j] += b * p[j];
        r[j + 1] += a * p[j];
    }
    ptrim(r);
    return r;
}
// p - q (1D polynomials in y).
template <typename T> inline std::vector<T> Engine::psubYT(const std::vector<T>& a, const std::vector<T>& b) {
    std::vector<T> r(std::max(a.size(), b.size()), T(0));
    for (std::size_t j = 0; j < a.size(); ++j) r[j] += a[j];
    for (std::size_t j = 0; j < b.size(); ++j) r[j] -= b[j];
    ptrim(r);
    return r;
}
// Divides the 2D grid c by (x + a*y + b) (synthetic division in x, with
// polynomial coefficients in y); false when the remainder is not ~0
// (tol, absolute) or the degree in x is < 1.
template <typename T> inline bool Engine::divLinX2T(const std::vector<std::vector<T>>& c, T a, T b,
                                            std::vector<std::vector<T>>& q, T tol) {
    std::vector<std::vector<T>> cc = c;
    ptrim2T<T>(cc);
    if (cc.size() < 2) return false;
    const int nx = static_cast<int>(cc.size());
    q.assign(static_cast<std::size_t>(nx) - 1, {});
    q[static_cast<std::size_t>(nx) - 2] = cc[static_cast<std::size_t>(nx) - 1];
    for (int i = nx - 3; i >= 0; --i)
        q[static_cast<std::size_t>(i)] = psubYT<T>(cc[static_cast<std::size_t>(i) + 1],
                                                   pmulLinYT<T>(q[static_cast<std::size_t>(i) + 1], a, b));
    const std::vector<T> rem = psubYT<T>(cc[0], pmulLinYT<T>(q[0], a, b));
    T mx = T(0);
    for (const T& v : rem) mx = std::max(mx, std::abs(v));
    if (mx > tol) return false;
    ptrim2T<T>(q);
    return true;
}
// Divides the 2D grid c by (y + b) (synthetic division in y); false
// when the remainder is not ~0 (tol, absolute) or the degree in y is < 1.
template <typename T> inline bool Engine::divLinY2T(const std::vector<std::vector<T>>& c, T b,
                                            std::vector<std::vector<T>>& q, T tol) {
    std::vector<std::vector<T>> cc = c;
    ptrim2T<T>(cc);
    std::size_t ny = 0;
    for (const auto& row : cc) ny = std::max(ny, row.size());
    if (ny < 2) return false;
    q.assign(cc.size(), std::vector<T>(ny - 1, T(0)));
    T mx = T(0);
    for (std::size_t i = 0; i < cc.size(); ++i) {
        auto at = [&](std::size_t j) { return j < cc[i].size() ? cc[i][j] : T(0); };
        q[i][ny - 2] = at(ny - 1);
        for (int j = static_cast<int>(ny) - 3; j >= 0; --j)
            q[i][static_cast<std::size_t>(j)] = at(static_cast<std::size_t>(j) + 1) - b * q[i][static_cast<std::size_t>(j) + 1];
        mx = std::max(mx, std::abs(at(0) - b * q[i][0]));
    }
    if (mx > tol) return false;
    ptrim2T<T>(q);
    return true;
}
// Candidate linear factors of P (2D grid): (x + a*y + b) in linX
// and (y + b) in linY, sorted and without duplicates. (x + b) comes out both
// via the (a,b) system (a = 0) and via the GCD — the duplicate is removed.
template <typename T> inline void Engine::linFactors2T(const std::vector<std::vector<T>>& c,
                                               std::vector<std::pair<T, T>>& linX, std::vector<T>& linY) {
    linX.clear();
    linY.clear();
    int n = 0;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            if (c[i][j] != T(0)) n = std::max(n, static_cast<int>(i + j));
    if (n < 1 || n > 12) return;
    // (a) system r_m(a,b): coeff. of y^m in P(-a*y-b, y).
    auto Cnk = [](int nn, int kk) {
        long long r = 1;
        for (int t = 0; t < kk; ++t) r = r * (nn - t) / (t + 1);
        return static_cast<T>(r);
    };
    std::vector<std::vector<std::vector<T>>> gens;
    for (int m = 0; m <= n; ++m) {
        std::vector<std::vector<T>> r(static_cast<std::size_t>(n) + 1, std::vector<T>(static_cast<std::size_t>(n) + 1, T(0)));
        for (std::size_t i = 0; i < c.size(); ++i)
            for (std::size_t j = 0; j < c[i].size(); ++j) {
                if (c[i][j] == T(0)) continue;
                const int ii = static_cast<int>(i), jj = static_cast<int>(j);
                for (int p = 0; p <= ii; ++p) {
                    if (jj + p != m) continue;
                    const T sgn = (ii % 2 == 0) ? T(1) : T(-1);
                    r[static_cast<std::size_t>(p)][static_cast<std::size_t>(ii - p)] += c[i][j] * Cnk(ii, p) * sgn;
                }
            }
        ptrim2T<T>(r);
        if (!r.empty()) gens.push_back(std::move(r));
    }
    if (gens.size() >= 2) {
        std::vector<std::vector<std::vector<T>>> G;
        if (groebnerBasisT<T>(gens, G)) {
            const std::vector<std::vector<T>>& h2 = G.back();
            if (h2.size() == 1 && h2[0].size() > 1) {
                std::vector<T> broots;
                if (polyRealRootsT<T>(h2[0], broots)) {
                    auto eval2 = [&](const std::vector<std::vector<T>>& g, T a, T b, T& s) {
                        T v = T(0); s = T(0);
                        for (std::size_t i = 0; i < g.size(); ++i)
                            for (std::size_t j = 0; j < g[i].size(); ++j) {
                                T ap = T(1), bp = T(1);
                                for (std::size_t k = 0; k < i; ++k) ap *= a;
                                for (std::size_t k = 0; k < j; ++k) bp *= b;
                                const T term = g[i][j] * ap * bp;
                                v += term; s += std::abs(term);
                            }
                        return v;
                    };
                    for (const T& b0 : broots) {
                        std::vector<T> best;
                        for (std::size_t gi = 0; gi + 1 < G.size(); ++gi) {
                            const auto& g = G[gi];
                            std::vector<T> ga(g.size(), T(0));
                            for (std::size_t i = 0; i < g.size(); ++i) {
                                T s = T(0);
                                for (std::size_t j = 0; j < g[i].size(); ++j) {
                                    T bp = T(1);
                                    for (std::size_t k = 0; k < j; ++k) bp *= b0;
                                    s += g[i][j] * bp;
                                }
                                ga[i] = s;
                            }
                            ptrim(ga);
                            if (ga.size() <= 1) continue;
                            if (best.empty() || ga.size() < best.size()) best = std::move(ga);
                        }
                        if (best.empty()) continue;
                        std::vector<T> aroots;
                        if (!polyRealRootsT<T>(best, aroots)) continue;
                        for (const T& a0 : aroots) {
                            bool ok = true;
                            for (const auto& g : gens) {
                                T s;
                                if (std::abs(eval2(g, a0, b0, s)) > T(1e-9) * std::max(T(1), s)) { ok = false; break; }
                            }
                            if (ok) linX.emplace_back(a0, b0);
                        }
                    }
                }
            }
        }
    }
    // (b) factors (x + b): (x + b) | P iff P(-b, y) == 0 in y, i.e.
    // d_j(-b) = 0 for every j — b = -t0, with t0 a common root of the
    // d_j(t) = sum_i c[i][j] t^i.
    {
        std::vector<T> G;
        bool have = false;
        std::size_t ny = 0;
        for (const auto& row : c) ny = std::max(ny, row.size());
        for (std::size_t j = 0; j < ny; ++j) {
            std::vector<T> d;
            for (std::size_t i = 0; i < c.size(); ++i) d.push_back(j < c[i].size() ? c[i][j] : T(0));
            ptrim(d);
            if (pzero(d)) continue;  // ptrim leaves [0], not empty
            if (!have) { G = d; have = true; continue; }
            G = polyGCDT<T>(G, d);
            if (G.empty() || G.size() <= 1) break;
        }
        if (have && !G.empty() && G.size() > 1) {
            std::vector<T> roots;
            if (polyRealRootsT<T>(G, roots))
                for (const T& t0 : roots) linX.emplace_back(T(0), -t0);
        }
    }
    // (c) factors (y + b): (y + b) | P iff P(x, -b) == 0 in x, i.e.
    // c_i(-b) = 0 for every i — b = -t0, with t0 a common root of the
    // c_i(t) = sum_j c[i][j] t^j.
    {
        std::vector<T> G;
        bool have = false;
        for (std::size_t i = 0; i < c.size(); ++i) {
            std::vector<T> d = c[i];
            ptrim(d);
            if (pzero(d)) continue;  // ptrim leaves [0], not empty
            if (!have) { G = d; have = true; continue; }
            G = polyGCDT<T>(G, d);
            if (G.empty() || G.size() <= 1) break;
        }
        if (have && !G.empty() && G.size() > 1) {
            std::vector<T> roots;
            if (polyRealRootsT<T>(G, roots))
                for (const T& t0 : roots) linY.push_back(-t0);
        }
    }
    // sorts and removes duplicates (1e-9 of the scale).
    std::sort(linX.begin(), linX.end(), [](const std::pair<T, T>& u, const std::pair<T, T>& v) {
        if (u.first != v.first) return u.first < v.first;
        return u.second < v.second;
    });
    std::vector<std::pair<T, T>> ux;
    for (const auto& ab : linX) {
        if (!ux.empty()) {
            const auto& p = ux.back();
            if (std::abs(ab.first - p.first) <= T(1e-9) * std::max(T(1), std::abs(ab.first)) &&
                std::abs(ab.second - p.second) <= T(1e-9) * std::max(T(1), std::abs(ab.second))) continue;
        }
        ux.push_back(ab);
    }
    linX = std::move(ux);
    std::sort(linY.begin(), linY.end());
    std::vector<T> uy;
    for (const T& b : linY) {
        if (!uy.empty() && std::abs(b - uy.back()) <= T(1e-9) * std::max(T(1), std::abs(b))) continue;
        uy.push_back(b);
    }
    linY = std::move(uy);
}
// Factors a polynomial in x, y (2D grid) by extracting the linear
// factors (linFactors2T) and factoring the remainder (univariate /
// homogeneous / monomial); a remainder of total degree <= 3 with no known
// factorisation counts as a single irreducible factor; a remainder of degree
// >= 4 with no factorisation returns false. Returns the scalar lc and the
// factors as 2D grids.
template <typename T> inline bool Engine::factorLin2T(const std::vector<std::vector<T>>& c,
                                              T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    const T tolDiv = T(1e-9);
    auto addLinX = [&](T a, T b) {
        std::vector<std::vector<T>> g(2, std::vector<T>(2, T(0)));
        g[1][0] = T(1);
        g[0][1] = a;
        g[0][0] = b;
        fac.push_back(std::move(g));
    };
    auto addLinY = [&](T b) {
        std::vector<std::vector<T>> g(1, std::vector<T>(2, T(0)));
        g[0][1] = T(1);
        g[0][0] = b;
        fac.push_back(std::move(g));
    };
    while (true) {
        std::vector<std::pair<T, T>> linX;
        std::vector<T> linY;
        linFactors2T<T>(R, linX, linY);
        bool divided = false;
        for (const auto& ab : linX) {
            while (true) {
                std::vector<std::vector<T>> Q;
                if (!divLinX2T<T>(R, ab.first, ab.second, Q, tolDiv * std::max(T(1), pnorm2T<T>(R)))) break;
                addLinX(ab.first, ab.second);
                R = std::move(Q);
                divided = true;
            }
        }
        for (const T& b : linY) {
            while (true) {
                std::vector<std::vector<T>> Q;
                if (!divLinY2T<T>(R, b, Q, tolDiv * std::max(T(1), pnorm2T<T>(R)))) break;
                addLinY(b);
                R = std::move(Q);
                divided = true;
            }
        }
        if (!divided) break;
    }
    if (fac.empty()) return false;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    // Cleans the division noise (~1e-16) from the remainder: the (a,b) from
    // linFactors2T come from Groebner and carry ~1 ulp, and synthetic
    // division leaves ~1e-16 in the remainder — a noise column/row
    // inflates the grid, and the validation of factorMul2T (which compares
    // exact sizes) rejected the factorisation: (x^2+y+1)(x+y+1)
    // failed because the remainder x^2+y+1 came out 3x3 with [0][2] ~ 4e-16
    // and the 4x4 product did not fit in the original 4x3 (same case in
    // (x^2+1)(x+y+1); (x^2+y^2+1)(x+y+1) passed because the noise
    // column coincided with a true column, and (x^2+y+1)x
    // (x+1) because the exact (a,b) = (0,1) from the GCD has no noise).
    // The cleanup also covers the onlyX/onlyY/homogeneous/
    // monomial branches and the irreducible remainder below. Same 1e-12 pattern
    // as the cleanup of the nonic path (part 29). (part 33)
    ptrimTol2T<T>(R, T(1e-12) * std::max(T(1), pnorm2T<T>(R)));
    if (R.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    // univariate remainder in x or in y?
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (factorPolyT<T>(px, lcQ, qfac)) {
            lc = lcQ;
            for (const auto& qf : qfac) {
                std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
                for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
                fac.push_back(std::move(g));
            }
            return true;
        }
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (factorPolyT<T>(py, lcQ, qfac)) {
            lc = lcQ;
            for (const auto& qf : qfac) {
                std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
                for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
                fac.push_back(std::move(g));
            }
            return true;
        }
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorHom2T<T>(R, lcQ, fac2) || factorMono2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    // remainder of total degree <= 3: irreducible (any factorisation
    // would include a linear one, already extracted); normalises by the lex
    // leading monomial. Degree >= 4 may be a product of quadratics: false.
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// ---- multivariate factorisation in 2 variables: bilinear factors ----
// (part 25) A bilinear factor Q = (a*y+b)*x + (c*y+d), with a != 0
// (the a = 0 case is a linear factor x + (c/b)*y + (d/b), already covered
// by linFactors2T), has total degree 2, degree 1 in x and degree 1 in y.
// At y = y0, Q(x, y0) is a linear factor of P(x, y0), with root
// r(y0) = -(c*y0+d)/(a*y0+b) — a Moebius function in y0. With
// 3 probes one solves r(y) = (al*y+be)/(y+de) (gamma = 1) via a
// 3x3 system, checks it on a 4th probe and the candidate is confirmed
// by exact division (polyDivMod2XT, remainder 1e-9 of the scale); the search
// repeats on the quotient (multiplicity) and also tries the monic
// orientation in y (transposed grid). It is not the forbidden polynomial
// integration-by-parts rule (rounds 7/8) — it is polynomial algebra, without
// expansion that cancels. Outside this part: factors with z.
template <typename T> inline bool Engine::bilinCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                 std::vector<T>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    for (const auto& f : fac) {
        if (f.size() != 2 || f[1] == T(0)) continue;
        out.push_back(-f[0] / f[1]);  // root of (x + c0)
    }
    std::sort(out.begin(), out.end());
    std::vector<T> u;
    const T tol = T(1e-7);
    for (const T& r : out) {
        if (!u.empty() && std::abs(r - u.back()) <= tol * std::max(T(1), std::abs(u.back()))) continue;
        u.push_back(r);
    }
    out = std::move(u);
    return !out.empty();
}
// A bilinear factor of R, monic in x in the sense (y+de)*x - (al*y+be),
// or false. Uses the first 4 good probes: the Moebius root r(y)
// from 3 points (checks on the 4th); the candidate is confirmed by
// exact division of R.
template <typename T> inline bool Engine::bilinFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                     std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 2 || tot > 12 || degX < 1) return false;
    const T yv[14] = {T(0), T(1), T(-1), T(2), T(-2), T(3), T(-3), T(0.5),
                      T(-0.5), T(1.5), T(2.5), T(4), T(-4), T(0.25)};
    std::vector<T> ys;
    std::vector<std::vector<T>> cands;
    for (T y0 : yv) {
        std::vector<T> cc;
        if (!bilinCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 4) break;
    }
    if (ys.size() < 4) return false;
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    for (const T& r0 : cands[0])
        for (const T& r1 : cands[1])
            for (const T& r2 : cands[2]) {
                // r_i*(de) - y_i*al - be = -r_i*y_i  (gamma = 1).
                T m[3][4] = {{r0, -y0, T(-1), -r0 * y0},
                             {r1, -y1, T(-1), -r1 * y1},
                             {r2, -y2, T(-1), -r2 * y2}};
                bool ok = true;
                for (int col = 0; col < 3; ++col) {
                    int piv = col;
                    for (int r = col + 1; r < 3; ++r)
                        if (std::abs(m[r][col]) > std::abs(m[piv][col])) piv = r;
                    if (std::abs(m[piv][col]) < T(1e-12)) { ok = false; break; }
                    if (piv != col) for (int k = col; k < 4; ++k) std::swap(m[piv][k], m[col][k]);
                    for (int r = col + 1; r < 3; ++r) {
                        const T f = m[r][col] / m[col][col];
                        for (int k = col; k < 4; ++k) m[r][k] -= f * m[col][k];
                    }
                }
                if (!ok) continue;
                T u[3];
                for (int r = 2; r >= 0; --r) {
                    T s = m[r][3];
                    for (int k = r + 1; k < 3; ++k) s -= m[r][k] * u[k];
                    u[r] = s / m[r][r];
                }
                const T de = u[0], al = u[1], be = u[2];
                const T mx = std::max(T(1), std::max(std::abs(de), std::max(std::abs(al), std::abs(be))));
                if (mx > T(1e8)) continue;
                const T den3 = y3 + de;
                if (std::abs(den3) <= T(1e-9) * std::max(T(1), std::abs(y3))) continue;
                const T r3 = (al * y3 + be) / den3;
                bool match = false;
                for (const T& r : cands[3]) {
                    if (std::abs(r - r3) <= T(1e-6) * std::max(T(1), std::abs(r))) { match = true; break; }
                }
                if (!match) continue;
                std::vector<std::vector<T>> q(2, std::vector<T>(2, T(0)));
                q[1][1] = T(1);
                q[1][0] = de;
                q[0][1] = -al;
                q[0][0] = -be;
                {   // zero out the interpolation noise (~1e-16).
                    T mxq = T(0);
                    for (const auto& row : q) for (const T& v : row) mxq = std::max(mxq, std::abs(v));
                    const T tol = std::min(T(1e-12) * std::max(T(1), mxq), T(0.5));  // (part 66) cap 0,5: see decic
                    for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                }
                ptrim2T<T>(q);
                std::vector<std::vector<T>> Qq, Rr;
                if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;  // (part 67) scaled cap: see septic (part 65)
                if (Qq.empty()) continue;
                Q = std::move(q);
                return true;
            }
    return false;
}
// A bilinear factor of R, monic in x or in y (via transposition).
template <typename T> inline bool Engine::bilinFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                    std::vector<std::vector<T>>& Q) {
    if (bilinFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!bilinFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Factors a polynomial in x, y with bilinear factors (part 25):
// extracts the bilinears one by one (with multiplicity), splitting
// a reducible bilinear into its two linears (so as not to count
// L1*L2 as a single factor); the remainder gets the same treatment as
// factorLin2T (univariate / linear / homogeneous / monomial /
// degree <= 3 as a single irreducible factor; degree >= 4 without
// factorization returns false). Returns the scalar lc and the factors.
template <typename T> inline bool Engine::factorBilinear2T(const std::vector<std::vector<T>>& c,
                                                   T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (part 62) Absolute cap at the split gate: with large C the
        // relative gate tolRel*pnorm(A) accepts a structural remainder O(1)
        // (the y^n term, which the y=0 slice does not see) — spurious remainder 1,0
        // versus genuine <= 0,052 (part 61). In the lower-degree functions
        // the cap also applies in the no-split case: the decic/undecic tail
        // calls factorQuad2T(R) and the no-split divExact accepts the same
        // structural remainder (decic C=1e10 stayed 5). In the nonic/decic/
        // undecic the no-split case keeps 1e-9*pnorm (part 44: remainder 1,007).
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        // (part 64) Scaled cap, not absolute: the genuine divExact
        // no-split remainder is DK/interpolation noise ~2e-16*pnorm(A) (measured: 2 at C=1e8,
        // 128 at C=1e9, 16384 at C=1e10 in the 7x6 product, pnorm(A)=C^2) — the 0,5
        // absolute cap rejected the right factor when 1e-16*C^2 > 0,5. The 0,5 floor
        // still applies while 1e-13*pnorm(A) < 0,5, i.e. pnorm(A) < 5e12:
        // the structural spurious remainder (y^n term, pnorm 1,0, part 61/62) is still
        // rejected in sums up to C=5e12 — far beyond where the chains reach
        // (C=1e12 already errs) — and in a product the spurious remainder is O(C), accepted only if
        // C > 1e13. Coefficient 1e-13: ~500x above the measured genuine noise.
        tolDiv = std::min(tolDiv, std::max(T(0.5), T(1e-13) * std::max(T(1), pnorm2T<T>(A))));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!bilinFactorOnce2T<T>(R, Q)) break;
        // Q reducible into two linears? Split it (otherwise the count
        // comes out wrong: L1*L2 would count as a single factor).
        std::vector<std::vector<std::vector<T>>> qfac;
        T qlc;
        bool split = false;
        if (factorLin2T<T>(Q, qlc, qfac) && qfac.size() >= 2) {
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, T(5e-10))) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// ---- multivariate factorization in 2 variables: quadratic factors ----
// (part 19) A quadratic factor Q of total degree 2, monic in x, has
// the form Q = x^2 + b(y)*x + c(y), with b linear and c quadratic in y
// (the coefficient of x^2 is constant because the total degree is 2). At
// y = y0, Q(x, y0) = x^2 + b(y0)*x + c(y0) is a quadratic
// monic factor of P(x, y0) — either irreducible, or a product of two linears
// — and factorPolyT returns it. Interpolating (b, c) from 3 probes and
// checking at a 4th, the candidate is reconstructed and confirmed by
// exact division (polyDivMod2XT, remainder 1e-9 of the scale); the search
// repeats on the quotient (multiplicity) and also tries the orientation
// monic in y (transposed grid). It is not the prohibited polynomial
// by-parts rule (rounds 7/8) — it is polynomial algebra, with no expansion that
// cancels. Outside this part: quadratic factors with degree 1 in x and
// in y (e.g.: x*y+1) and factors of total degree >= 3.
template <typename T> inline std::vector<std::vector<T>> Engine::transpose2T(const std::vector<std::vector<T>>& c) {
    std::size_t ny = 0;
    for (const auto& row : c) ny = std::max(ny, row.size());
    std::vector<std::vector<T>> t(ny, std::vector<T>(c.size(), T(0)));
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j) t[j][i] = c[i][j];
    ptrim2T<T>(t);
    return t;
}
// Monic-in-x quadratic candidates of P(x, y0): (p, r) with
// x^2 + p*x + r — irreducible quadratics from factorPolyT and products
// of pairs of linear factors (i <= j, covers the double root).
// Returns false when the probe is bad (degree in x drops, P(x, y0)
// constant, or factorPolyT fails).
template <typename T> inline bool Engine::quadCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                std::vector<std::pair<T, T>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<T> lin;  // c0 of each linear (x + c0)
    for (const auto& f : fac) {
        if (f.size() == 3) out.emplace_back(f[1], f[0]);  // x^2 + p x + r
        else if (f.size() == 2) lin.push_back(f[0]);
    }
    for (std::size_t i = 0; i < lin.size(); ++i)
        for (std::size_t j = i + 1; j < lin.size(); ++j)  // i < j:
            // distinct entries — factorPolyT already repeats a linear
            // according to multiplicity, so the double root comes from
            // two equal entries; pairing i with itself
            // would invent (x - r)^2 where there is only one linear factor.
            out.emplace_back(lin[i] + lin[j], lin[i] * lin[j]);
    std::sort(out.begin(), out.end());
    std::vector<std::pair<T, T>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            const T sc = std::max(T(1), std::max(std::abs(u.back().first), std::abs(u.back().second)));
            if (std::abs(pr.first - u.back().first) <= tol * sc &&
                std::abs(pr.second - u.back().second) <= tol * sc) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
// A monic-in-x quadratic factor of R, or false. Uses the first 4
// good probes: b(y) linear from 2 points (checks at the 3rd),
// c(y) quadratic from 3 points (checks at the 4th); the candidate is
// confirmed by exact division of R.
template <typename T> inline bool Engine::quadFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                    std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 2 || tot > 12 || degX < 2) return false;
    const T yv[14] = {T(0), T(1), T(-1), T(2), T(-2), T(3), T(-3), T(0.5),
                      T(-0.5), T(1.5), T(2.5), T(4), T(-4), T(0.25)};
    std::vector<T> ys;
    std::vector<std::vector<std::pair<T, T>>> cands;
    for (T y0 : yv) {
        std::vector<std::pair<T, T>> cc;
        if (!quadCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 4) break;
    }
    if (ys.size() < 4) return false;
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1.first - c0.first) / (y1 - y0);
                const T b2 = c0.first + slope * (y2 - y0);
                const T tolB = T(1e-6) * std::max(T(1), std::max(std::abs(c0.first), std::abs(c2.first)));
                if (std::abs(b2 - c2.first) > tolB) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0.second, c1.second, c2.second});
                if (cc.size() > 3) continue;
                const T b3 = c0.first + slope * (y3 - y0);
                const T r3 = (cc.size() > 0 ? cc[0] : T(0)) + (cc.size() > 1 ? cc[1] * y3 : T(0)) +
                             (cc.size() > 2 ? cc[2] * y3 * y3 : T(0));
                bool match = false;
                for (const auto& c3 : cands[3]) {
                    const T tol = T(1e-6) * std::max(T(1), std::max(std::abs(c3.first), std::abs(c3.second)));
                    if (std::abs(c3.first - b3) <= tol && std::abs(c3.second - r3) <= tol) { match = true; break; }
                }
                if (!match) continue;
                std::vector<std::vector<T>> q(3, std::vector<T>(3, T(0)));
                q[2][0] = T(1);
                q[1][0] = c0.first - slope * y0;  // b(0)
                q[1][1] = slope;                  // b(y) = b0 + slope*y
                if (!cc.empty()) q[0][0] = cc[0];
                if (cc.size() > 1) q[0][1] = cc[1];
                if (cc.size() > 2) q[0][2] = cc[2];
                {   // zero out the interpolation noise (~1e-16): a
                    // spurious coefficient of 1e-16 in x^2 would change the
                    // degree of Q and break the exact division.
                    T mx = T(0);
                    for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                    const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (part 66) cap 0,5: without it, mx >= 1e12 => tol >= 1 and the monic 1 (and any genuine coef. <= tol) was zeroed
                    for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                }
                ptrim2T<T>(q);
                std::vector<std::vector<T>> Qq, Rr;
                if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;  // (part 67) scaled cap: see septic (part 65)
                if (Qq.empty()) continue;
                Q = std::move(q);
                return true;
            }
    return false;
}
// A quadratic factor of R, monic in x or in y (via transposition).
template <typename T> inline bool Engine::quadFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                   std::vector<std::vector<T>>& Q) {
    if (quadFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!quadFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Factors a polynomial in x, y with quadratic factors (part 19):
// extracts the quadratics one by one (with multiplicity), splitting
// a reducible quadratic into its two linears (so as not to count
// L1*L2 as a single factor); the remainder gets the same treatment as
// factorLin2T (univariate / linear / homogeneous / monomial /
// degree <= 3 as a single irreducible factor; degree >= 4 without
// factorization returns false). Returns the scalar lc and the factors.
template <typename T> inline bool Engine::factorQuad2T(const std::vector<std::vector<T>>& c,
                                               T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (part 62) Absolute cap at the split gate: with large C the
        // relative gate tolRel*pnorm(A) accepts a structural remainder O(1)
        // (the y^n term, which the y=0 slice does not see) — spurious remainder 1,0
        // versus genuine <= 0,052 (part 61). In the lower-degree functions
        // the cap also applies in the no-split case: the decic/undecic tail
        // calls factorQuad2T(R) and the no-split divExact accepts the same
        // structural remainder (decic C=1e10 stayed 5). In the nonic/decic/
        // undecic the no-split case keeps 1e-9*pnorm (part 44: remainder 1,007).
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        // (part 64) Scaled cap, not absolute: the genuine divExact
        // no-split remainder is DK/interpolation noise ~2e-16*pnorm(A) (measured: 2 at C=1e8,
        // 128 at C=1e9, 16384 at C=1e10 in the 7x6 product, pnorm(A)=C^2) — the 0,5
        // absolute cap rejected the right factor when 1e-16*C^2 > 0,5. The 0,5 floor
        // still applies while 1e-13*pnorm(A) < 0,5, i.e. pnorm(A) < 5e12:
        // the structural spurious remainder (y^n term, pnorm 1,0, part 61/62) is still
        // rejected in sums up to C=5e12 — far beyond where the chains reach
        // (C=1e12 already errs) — and in a product the spurious remainder is O(C), accepted only if
        // C > 1e13. Coefficient 1e-13: ~500x above the measured genuine noise.
        tolDiv = std::min(tolDiv, std::max(T(0.5), T(1e-13) * std::max(T(1), pnorm2T<T>(A))));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!quadFactorOnce2T<T>(R, Q)) break;
        // Q reducible into two linears? Split it (otherwise the count
        // comes out wrong: L1*L2 would count as a single factor).
        std::vector<std::vector<std::vector<T>>> qfac;
        T qlc;
        bool split = false;
        if (factorLin2T<T>(Q, qlc, qfac) && qfac.size() >= 2) {
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, T(5e-10))) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// ---- multivariate factorization in 2 variables: cubic factors ----
// (part 20) A cubic factor Q of total degree 3, monic in x, has the
// form Q = x^3 + b(y)*x^2 + c(y)*x + d(y), with b linear, c
// quadratic and d cubic in y (the coefficient of x^3 is constant
// because the total degree is 3). At y = y0, Q(x, y0) is a cubic
// monic factor of P(x, y0) — irreducible, linear x quadratic, or three
// linears — and factorPolyT returns it. Interpolating (b, c, d) from
// 5 probes (b from 2 points, c from 3, d from 4, checking at the 5th), the
// candidate is reconstructed and confirmed by exact division
// (polyDivMod2XT, remainder 1e-9 of the scale); the search repeats on the
// quotient (multiplicity) and also tries the orientation monic in
// y (transposed grid). It is not the prohibited polynomial by-parts rule
// (rounds 7/8) — it is polynomial algebra, with no expansion that
// cancels. Outside this part: cubic factors with degree < 3 in x and
// in y (e.g.: x^2*y + y^3 + 1, monic in y with b quadratic in x) and
// factors of total degree >= 4.
// Monic-in-x cubic candidates of P(x, y0): (b, c, d) with
// x^3 + b*x^2 + c*x + d — irreducible cubics from factorPolyT,
// linear x quadratic products, and products of three linears
// (distinct indices; factorPolyT already repeats a linear according to
// multiplicity, so the double/triple root comes from equal entries).
// Returns false when the probe is bad (degree in x drops, P(x, y0)
// constant, or factorPolyT fails).
template <typename T> inline bool Engine::cubicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                 std::vector<std::array<T, 3>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<T> lin;               // c0 of each linear (x + c0)
    std::vector<std::pair<T, T>> qu;  // (p, q) of each quadratic x^2 + p*x + q
    for (const auto& f : fac) {
        if (f.size() == 4) { const T s = f[3]; out.push_back({f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 3) { const T s = f[2]; qu.emplace_back(f[1] / s, f[0] / s); }
        else if (f.size() == 2) lin.push_back(f[0] / f[1]);
    }
    for (const T& l : lin)
        for (const auto& pq : qu)
            out.push_back({l + pq.first, l * pq.first + pq.second, l * pq.second});
    for (std::size_t i = 0; i < lin.size(); ++i)
        for (std::size_t j = i + 1; j < lin.size(); ++j)
            for (std::size_t k = j + 1; k < lin.size(); ++k) {
                const T l1 = lin[i], l2 = lin[j], l3 = lin[k];
                out.push_back({l1 + l2 + l3, l1 * l2 + l1 * l3 + l2 * l3, l1 * l2 * l3});
            }
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 3>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            const T sc = std::max(T(1), std::max(std::abs(u.back()[0]),
                                 std::max(std::abs(u.back()[1]), std::abs(u.back()[2]))));
            if (std::abs(pr[0] - u.back()[0]) <= tol * sc &&
                std::abs(pr[1] - u.back()[1]) <= tol * sc &&
                std::abs(pr[2] - u.back()[2]) <= tol * sc) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
// A monic-in-x cubic factor of R, or false. Uses the first 5
// good probes: b(y) linear from 2 points (checks at the 3rd, 4th and 5th),
// c(y) quadratic from 3 points (checks at the 4th and 5th), d(y) cubic
// from 4 points (checks at the 5th); the candidate is confirmed by
// exact division of R.
template <typename T> inline bool Engine::cubicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                     std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 3 || tot > 15 || degX < 3) return false;
    const T yv[14] = {T(0), T(1), T(-1), T(2), T(-2), T(3), T(-3), T(0.5),
                      T(-0.5), T(1.5), T(2.5), T(4), T(-4), T(0.25)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 3>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 3>> cc;
        if (!cubicCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 5) break;
    }
    if (ys.size() < 5) return false;
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3], y4 = ys[4];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (part 40) Tolerance relative to the scale of R: the
    // small coefficients of the candidate (b..g ~ 0 of x^n+y^n+c) carry noise
    // ~1e-11 * scale coming from the DK roots at the probe of nearly
    // coincident roots (y0=-1, gap ~2e-7), amplified ~15-200x by the
    // interpolation — above the old absolute 1e-6, which pruned the
    // true chain. 1e-9 * scR covers the noise with margin and stays
    // far below the gap (>= 1) between distinct candidates; the
    // exact division (1e-9 * scR in the remainder) remains the gate.
    // (part 63) Cap 5 on the 1e-9*scR term: in a product scR ~ C^2
    // (1e16 for C=1e8) and the term became 1e7, above the scale of the
    // candidates (~3e6) — the chain gates passed everything and the
    // nested search exploded (quintic 15^7 in the 7x6 product, hang
    // >40 s). The 5e-2 cap of part 59 does not work here: the DK noise
    // at the nearly coincident root probes shifts the
    // true chain by ~0,5 (C=1e8) and the 5e-2 pruned it (sextic/septic
    // false); with 5 the case closes and the pruning stays strong (gaps between
    // distinct candidates >> 5).
    auto tolOf = [&](T a, T b) { return std::max(T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), std::min(T(1e-9) * scR, T(5))); };
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1[0] - c0[0]) / (y1 - y0);
                const T b2 = c0[0] + slope * (y2 - y0);
                if (std::abs(b2 - c2[0]) > tolOf(c0[0], c2[0])) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0[1], c1[1], c2[1]});
                if (cc.size() > 3) continue;
                const T b3 = c0[0] + slope * (y3 - y0);
                const T c3v = (cc.size() > 0 ? cc[0] : T(0)) + (cc.size() > 1 ? cc[1] * y3 : T(0)) +
                              (cc.size() > 2 ? cc[2] * y3 * y3 : T(0));
                for (const auto& c3 : cands[3]) {
                    if (std::abs(c3[0] - b3) > tolOf(c3[0], b3)) continue;
                    if (std::abs(c3[1] - c3v) > tolOf(c3[1], c3v)) continue;
                    const std::vector<T> dc = interpNewtonT<T>({y0, y1, y2, y3}, {c0[2], c1[2], c2[2], c3[2]});
                    if (dc.size() > 4) continue;
                    const T b4 = c0[0] + slope * (y4 - y0);
                    const T c4v = (cc.size() > 0 ? cc[0] : T(0)) + (cc.size() > 1 ? cc[1] * y4 : T(0)) +
                                  (cc.size() > 2 ? cc[2] * y4 * y4 : T(0));
                    const T d4v = (dc.size() > 0 ? dc[0] : T(0)) + (dc.size() > 1 ? dc[1] * y4 : T(0)) +
                                  (dc.size() > 2 ? dc[2] * y4 * y4 : T(0)) +
                                  (dc.size() > 3 ? dc[3] * y4 * y4 * y4 : T(0));
                    bool match = false;
                    for (const auto& c4 : cands[4]) {
                        if (std::abs(c4[0] - b4) > tolOf(c4[0], b4)) continue;
                        if (std::abs(c4[1] - c4v) > tolOf(c4[1], c4v)) continue;
                        if (std::abs(c4[2] - d4v) > tolOf(c4[2], d4v)) continue;
                        match = true; break;
                    }
                    if (!match) continue;
                    std::vector<std::vector<T>> q(4, std::vector<T>(4, T(0)));
                    q[3][0] = T(1);
                    q[2][0] = c0[0] - slope * y0;  // b(0)
                    q[2][1] = slope;               // b(y) = b0 + slope*y
                    if (!cc.empty()) q[1][0] = cc[0];
                    if (cc.size() > 1) q[1][1] = cc[1];
                    if (cc.size() > 2) q[1][2] = cc[2];
                    if (!dc.empty()) q[0][0] = dc[0];
                    if (dc.size() > 1) q[0][1] = dc[1];
                    if (dc.size() > 2) q[0][2] = dc[2];
                    if (dc.size() > 3) q[0][3] = dc[3];
                    {   // zero out the interpolation noise (~1e-16): a
                        // spurious coefficient of 1e-16 in x^3 would change the
                        // degree of Q and break the exact division.
                        T mx = T(0);
                        for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                        const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (part 66) cap 0,5: without it, mx >= 1e12 => tol >= 1 and the monic 1 (and any genuine coef. <= tol) was zeroed
                        for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                    }
                    ptrim2T<T>(q);
                    std::vector<std::vector<T>> Qq, Rr;
                    if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                    if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;  // (part 67) scaled cap: see septic (part 65)
                    if (Qq.empty()) continue;
                    Q = std::move(q);
                    return true;
                }
            }
    return false;
}
// A cubic factor of R, monic in x or in y (via transposition).
template <typename T> inline bool Engine::cubicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                    std::vector<std::vector<T>>& Q) {
    if (cubicFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!cubicFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Factors a polynomial in x, y with cubic factors (part 20):
// extracts the cubics one by one (with multiplicity), splitting a
// reducible cubic into its factors (linear x quadratic, or three
// linears) so as not to count L*Q as a single factor; the remainder gets the
// same treatment as factorLin2T (univariate / linear / homogeneous
// / monomial / quadratic / degree <= 3 as a single irreducible
// factor; degree >= 4 without factorization returns false). Returns the
// scalar lc and the factors.
template <typename T> inline bool Engine::factorCubic2T(const std::vector<std::vector<T>>& c,
                                                T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (part 62) Absolute cap at the split gate: with large C the
        // relative gate tolRel*pnorm(A) accepts a structural remainder O(1)
        // (the y^n term, which the y=0 slice does not see) — spurious remainder 1,0
        // versus genuine <= 0,052 (part 61). In the lower-degree functions
        // the cap also applies in the no-split case: the decic/undecic tail
        // calls factorQuad2T(R) and the no-split divExact accepts the same
        // structural remainder (decic C=1e10 stayed 5). In the nonic/decic/
        // undecic the no-split case keeps 1e-9*pnorm (part 44: remainder 1,007).
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        // (part 64) Scaled cap, not absolute: the genuine divExact
        // no-split remainder is DK/interpolation noise ~2e-16*pnorm(A) (measured: 2 at C=1e8,
        // 128 at C=1e9, 16384 at C=1e10 in the 7x6 product, pnorm(A)=C^2) — the 0,5
        // absolute cap rejected the right factor when 1e-16*C^2 > 0,5. The 0,5 floor
        // still applies while 1e-13*pnorm(A) < 0,5, i.e. pnorm(A) < 5e12:
        // the structural spurious remainder (y^n term, pnorm 1,0, part 61/62) is still
        // rejected in sums up to C=5e12 — far beyond where the chains reach
        // (C=1e12 already errs) — and in a product the spurious remainder is O(C), accepted only if
        // C > 1e13. Coefficient 1e-13: ~500x above the measured genuine noise.
        tolDiv = std::min(tolDiv, std::max(T(0.5), T(1e-13) * std::max(T(1), pnorm2T<T>(A))));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!cubicFactorOnce2T<T>(R, Q)) break;
        // Q reducible? Split it into its factors (otherwise the count
        // comes out wrong: L*Q would count as a single factor).
        std::vector<std::vector<std::vector<T>>> qfac;
        T qlc;
        bool split = false;
        if (factorLin2T<T>(Q, qlc, qfac) && qfac.size() >= 2) {
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, T(5e-10))) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// Monic-in-x quartic candidates of P(x, y0): (b, c, d, e) with
// x^4 + b*x^3 + c*x^2 + d*x + e — irreducible quartics from
// factorPolyT and products of lower-degree factors (cubic x linear,
// quadratic x quadratic, quadratic x linear x linear, four
// linears with distinct indices). Returns false when the probe is
// bad (degree in x drops, P(x, y0) constant, or factorPolyT fails).
template <typename T> inline bool Engine::quarticCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                   std::vector<std::array<T, 4>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<T> lin;               // c0 of each linear (x + c0)
    std::vector<std::pair<T, T>> qu;  // (p, q) of each quadratic x^2 + p*x + q
    std::vector<std::array<T, 3>> cu; // (c2, c1, c0) of each cubic x^3 + c2*x^2 + c1*x + c0
    for (const auto& f : fac) {
        if (f.size() == 5) { const T s = f[4]; out.push_back({f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 4) { const T s = f[3]; cu.push_back({f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 3) { const T s = f[2]; qu.emplace_back(f[1] / s, f[0] / s); }
        else if (f.size() == 2) lin.push_back(f[0] / f[1]);
    }
    for (const auto& c : cu)
        for (const T& l : lin)
            out.push_back({l + c[0], l * c[0] + c[1], l * c[1] + c[2], l * c[2]});
    for (std::size_t i = 0; i < qu.size(); ++i)
        for (std::size_t j = i + 1; j < qu.size(); ++j) {
            const T p1 = qu[i].first, q1 = qu[i].second, p2 = qu[j].first, q2 = qu[j].second;
            out.push_back({p1 + p2, q1 + q2 + p1 * p2, p1 * q2 + p2 * q1, q1 * q2});
        }
    for (const auto& pq : qu)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j) {
                const T p2 = lin[i] + lin[j], q2 = lin[i] * lin[j];
                const T p1 = pq.first, q1 = pq.second;
                out.push_back({p1 + p2, q1 + q2 + p1 * p2, p1 * q2 + p2 * q1, q1 * q2});
            }
    for (std::size_t i = 0; i < lin.size(); ++i)
        for (std::size_t j = i + 1; j < lin.size(); ++j)
            for (std::size_t k = j + 1; k < lin.size(); ++k)
                for (std::size_t m = k + 1; m < lin.size(); ++m) {
                    const T l1 = lin[i], l2 = lin[j], l3 = lin[k], l4 = lin[m];
                    out.push_back({l1 + l2 + l3 + l4,
                                   l1 * l2 + l1 * l3 + l1 * l4 + l2 * l3 + l2 * l4 + l3 * l4,
                                   l1 * l2 * l3 + l1 * l2 * l4 + l1 * l3 * l4 + l2 * l3 * l4,
                                   l1 * l2 * l3 * l4});
                }
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 4>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            const T sc = std::max(T(1), std::max(std::abs(u.back()[0]),
                                 std::max(std::abs(u.back()[1]),
                                 std::max(std::abs(u.back()[2]), std::abs(u.back()[3])))));
            if (std::abs(pr[0] - u.back()[0]) <= tol * sc &&
                std::abs(pr[1] - u.back()[1]) <= tol * sc &&
                std::abs(pr[2] - u.back()[2]) <= tol * sc &&
                std::abs(pr[3] - u.back()[3]) <= tol * sc) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
// A monic-in-x quartic factor of R, or false. Uses the first 6
// good probes: b(y) linear from 2 points (checks at the 3rd, 4th, 5th and
// 6th), c(y) quadratic from 3 points (checks at the 4th, 5th and 6th),
// d(y) cubic from 4 points (checks at the 5th and 6th), e(y) quartic
// from 5 points (checks at the 6th); the candidate is confirmed by
// exact division of R.
template <typename T> inline bool Engine::quarticFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                       std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 4 || tot > 15 || degX < 4) return false;
    const T yv[14] = {T(0), T(1), T(-1), T(2), T(-2), T(3), T(-3), T(0.5),
                      T(-0.5), T(1.5), T(2.5), T(4), T(-4), T(0.25)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 4>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 4>> cc;
        if (!quarticCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 6) break;
    }
    if (ys.size() < 6) return false;
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3], y4 = ys[4], y5 = ys[5];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (part 40) Tolerance relative to the scale of R: the
    // small coefficients of the candidate (b..g ~ 0 of x^n+y^n+c) carry noise
    // ~1e-11 * scale coming from the DK roots at the probe of nearly
    // coincident roots (y0=-1, gap ~2e-7), amplified ~15-200x by the
    // interpolation — above the old absolute 1e-6, which pruned the
    // true chain. 1e-9 * scR covers the noise with margin and stays
    // far below the gap (>= 1) between distinct candidates; the
    // exact division (1e-9 * scR in the remainder) remains the gate.
    // (part 63) Cap 5 on the 1e-9*scR term: in a product scR ~ C^2
    // (1e16 for C=1e8) and the term became 1e7, above the scale of the
    // candidates (~3e6) — the chain gates passed everything and the
    // nested search exploded (quintic 15^7 in the 7x6 product, hang
    // >40 s). The 5e-2 cap of part 59 does not work here: the DK noise
    // at the nearly coincident root probes shifts the
    // true chain by ~0,5 (C=1e8) and the 5e-2 pruned it (sextic/septic
    // false); with 5 the case closes and the pruning stays strong (gaps between
    // distinct candidates >> 5).
    auto tolOf = [&](T a, T b) { return std::max(T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), std::min(T(1e-9) * scR, T(5))); };
    auto evalPoly = [](const std::vector<T>& cf, T y) {
        T v = T(0);
        for (std::size_t i = cf.size(); i-- > 0;) v = v * y + cf[i];
        return v;
    };
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1[0] - c0[0]) / (y1 - y0);
                const T b2 = c0[0] + slope * (y2 - y0);
                if (std::abs(b2 - c2[0]) > tolOf(c0[0], c2[0])) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0[1], c1[1], c2[1]});
                if (cc.size() > 3) continue;
                const T b3 = c0[0] + slope * (y3 - y0);
                const T c3v = evalPoly(cc, y3);
                for (const auto& c3 : cands[3]) {
                    if (std::abs(c3[0] - b3) > tolOf(c3[0], b3)) continue;
                    if (std::abs(c3[1] - c3v) > tolOf(c3[1], c3v)) continue;
                    const std::vector<T> dc = interpNewtonT<T>({y0, y1, y2, y3}, {c0[2], c1[2], c2[2], c3[2]});
                    if (dc.size() > 4) continue;
                    const T b4 = c0[0] + slope * (y4 - y0);
                    const T c4v = evalPoly(cc, y4);
                    const T d4v = evalPoly(dc, y4);
                    for (const auto& c4 : cands[4]) {
                        if (std::abs(c4[0] - b4) > tolOf(c4[0], b4)) continue;
                        if (std::abs(c4[1] - c4v) > tolOf(c4[1], c4v)) continue;
                        if (std::abs(c4[2] - d4v) > tolOf(c4[2], d4v)) continue;
                        const std::vector<T> ec = interpNewtonT<T>({y0, y1, y2, y3, y4},
                                                                    {c0[3], c1[3], c2[3], c3[3], c4[3]});
                        if (ec.size() > 5) continue;
                        const T b5 = c0[0] + slope * (y5 - y0);
                        const T c5v = evalPoly(cc, y5);
                        const T d5v = evalPoly(dc, y5);
                        const T e5v = evalPoly(ec, y5);
                        bool match = false;
                        for (const auto& c5 : cands[5]) {
                            if (std::abs(c5[0] - b5) > tolOf(c5[0], b5)) continue;
                            if (std::abs(c5[1] - c5v) > tolOf(c5[1], c5v)) continue;
                            if (std::abs(c5[2] - d5v) > tolOf(c5[2], d5v)) continue;
                            if (std::abs(c5[3] - e5v) > tolOf(c5[3], e5v)) continue;
                            match = true; break;
                        }
                        if (!match) continue;
                        std::vector<std::vector<T>> q(5, std::vector<T>(5, T(0)));
                        q[4][0] = T(1);
                        q[3][0] = c0[0] - slope * y0;  // b(0)
                        q[3][1] = slope;               // b(y) = b0 + slope*y
                        if (!cc.empty()) q[2][0] = cc[0];
                        if (cc.size() > 1) q[2][1] = cc[1];
                        if (cc.size() > 2) q[2][2] = cc[2];
                        if (!dc.empty()) q[1][0] = dc[0];
                        if (dc.size() > 1) q[1][1] = dc[1];
                        if (dc.size() > 2) q[1][2] = dc[2];
                        if (dc.size() > 3) q[1][3] = dc[3];
                        if (!ec.empty()) q[0][0] = ec[0];
                        if (ec.size() > 1) q[0][1] = ec[1];
                        if (ec.size() > 2) q[0][2] = ec[2];
                        if (ec.size() > 3) q[0][3] = ec[3];
                        if (ec.size() > 4) q[0][4] = ec[4];
                        {   // zero out interpolation noise (~1e-16): a
                            // spurious coefficient of 1e-16 in x^4 would change the
                            // degree of Q and break exact division.
                            T mx = T(0);
                            for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                            const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (part 66) cap 0,5: without it, mx >= 1e12 => tol >= 1 and the monic 1 (and any genuine coef. <= tol) was zeroed
                            for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                        }
                        ptrim2T<T>(q);
                        std::vector<std::vector<T>> Qq, Rr;
                        if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                        if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;  // (part 67) scaled cap: see septic (part 65)
                        if (Qq.empty()) continue;
                        Q = std::move(q);
                        return true;
                    }
                }
            }
    return false;
}
// A quartic factor of R, monic in x or in y (via transposition).
template <typename T> inline bool Engine::quarticFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                      std::vector<std::vector<T>>& Q) {
    if (quarticFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!quarticFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Factors a polynomial in x, y with quartic factors (part 21):
// extracts the quartics one by one (with multiplicity), splitting a
// reducible quartic into its factors (linear x cubic, two
// quadratics, or linears) so as not to count L*Q or Q1*Q2 as a
// single factor; the remainder follows the same treatment as factorCubic2T
// (univariate / linear / quadratic / cubic / degree <= 3 as a
// single irreducible factor; degree >= 4 without factorization returns false).
// Returns the scalar lc and the factors.
template <typename T> inline bool Engine::factorQuartic2T(const std::vector<std::vector<T>>& c,
                                                  T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (part 62) Absolute cap at the split gate: with large C the
        // relative gate tolRel*pnorm(A) accepts structural remainder O(1)
        // (the y^n term, which the y=0 slice does not see) — spurious remainder 1,0
        // versus genuine <= 0,052 (part 61). In lower-degree functions
        // the cap also applies in the no-split case: the tail of decic/undecic
        // calls factorQuad2T(R) and the no-split divExact accepts the same
        // structural remainder (decic C=1e10 still gave 5). In nonic/decic/
        // undecic the no-split case still uses 1e-9*pnorm (part 44: remainder 1,007).
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        // (part 64) Scaled cap, not absolute: the genuine remainder of the no-split divExact
        // is DK/interpolation noise ~2e-16*pnorm(A) (measured: 2 at C=1e8,
        // 128 at C=1e9, 16384 at C=1e10 in the 7x6 product, pnorm(A)=C^2) — the absolute cap 0,5
        // rejected the right factor when 1e-16*C^2 > 0,5. The floor 0,5
        // still applies while 1e-13*pnorm(A) < 0,5, i.e. pnorm(A) < 5e12:
        // the structural spurious remainder (y^n term, pnorm 1,0, part 61/62) is still
        // rejected in sums up to C=5e12 — far beyond where the chains reach
        // (C=1e12 already errs) — and in a product the spurious remainder is O(C), accepted only if
        // C > 1e13. Coefficient 1e-13: ~500x above the measured genuine noise.
        tolDiv = std::min(tolDiv, std::max(T(0.5), T(1e-13) * std::max(T(1), pnorm2T<T>(A))));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!quarticFactorOnce2T<T>(R, Q)) break;
        // Reducible Q? Split it into its factors (otherwise the count
        // comes out wrong: L*C or Q1*Q2 would count as a single factor).
        using SplitFn = bool (*)(const std::vector<std::vector<T>>&, T&,
                                std::vector<std::vector<std::vector<T>>>&);
        const SplitFn splits[3] = {&factorLin2T<T>, &factorQuad2T<T>, &factorCubic2T<T>};
        bool split = false;
        for (SplitFn sf : splits) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (!sf(Q, qlc, qfac) || qfac.size() < 2) continue;
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, T(5e-10))) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
                break;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorCubic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// ---- multivariate factorization in 2 variables: quintic factors ----
// (part 22) A quintic factor Q of total degree 5, monic in x, has the
// form Q = x^5 + b(y)*x^4 + c(y)*x^3 + d(y)*x^2 + e(y)*x + f(y),
// with b linear, c quadratic, d cubic, e quartic and f quintic in
// y. At y = y0, Q(x, y0) is a monic quintic factor of P(x, y0) —
// factorPolyT only returns linear and quadratic factors, so
// the partitions are 5 linears, 3 linears x 1 quadratic and 1 linear
// x 2 quadratics (the code also accepts the dead cases irreducible quintic,
// quartic x linear and cubic x quadratic, as in the
// quartic path). Interpolating (b, c, d, e, f) from 7 probes (b
// from 2 points, c from 3, d from 4, e from 5, f from 6, checking at the
// 7th), the candidate is reconstructed and confirmed by exact division
// (polyDivMod2XT, remainder 1e-9 of the scale); the search repeats on the
// quotient (multiplicity) and also tries the monic-in-y orientation
// (transposed grid). It is not the forbidden polynomial parts rule
// (rounds 7/8) — it is polynomial algebra, with no cancelling expansion.
// Monic-in-x quintic candidates of P(x, y0): (b, c, d, e, f)
// with x^5 + b*x^4 + c*x^3 + d*x^2 + e*x + f — products of
// lower-degree factors (factorPolyT only returns linears and quadratics;
// the partitions of 5 into 1s and 2s are 1+1+1+1+1, 1+1+1+2 and 1+2+2).
// Returns false when the probe is bad (degree in x drops, P(x, y0)
// constant, or factorPolyT fails).
template <typename T> inline bool Engine::quinticCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                   std::vector<std::array<T, 5>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<T> lin;                // c0 of each linear (x + c0)
    std::vector<std::pair<T, T>> qu;   // (p, q) of each quadratic x^2 + p*x + q
    std::vector<std::array<T, 3>> cu;  // (c2, c1, c0) of each cubic x^3 + c2*x^2 + c1*x + c0
    std::vector<std::array<T, 4>> qa;  // (c3, c2, c1, c0) of each quartic
    for (const auto& f : fac) {
        if (f.size() == 6) { const T s = f[5]; out.push_back({f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 5) { const T s = f[4]; qa.push_back({f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 4) { const T s = f[3]; cu.push_back({f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 3) { const T s = f[2]; qu.emplace_back(f[1] / s, f[0] / s); }
        else if (f.size() == 2) lin.push_back(f[0] / f[1]);
    }
    auto emit = [&](const std::vector<std::vector<T>>& fs) {
        std::vector<T> p{T(1)};
        for (const auto& f : fs) p = pmul(p, f);
        if (p.size() != 6) return;
        out.push_back({p[4], p[3], p[2], p[1], p[0]});
    };
    auto linF = [&](T l) { return std::vector<T>{l, T(1)}; };
    auto quF = [&](const std::pair<T, T>& pq) { return std::vector<T>{pq.second, pq.first, T(1)}; };
    auto cuF = [&](const std::array<T, 3>& c) { return std::vector<T>{c[2], c[1], c[0], T(1)}; };
    auto qaF = [&](const std::array<T, 4>& q) { return std::vector<T>{q[3], q[2], q[1], q[0], T(1)}; };
    for (const auto& q : qa)
        for (const T& l : lin) emit({qaF(q), linF(l)});
    for (const auto& c : cu)
        for (const auto& pq : qu) emit({cuF(c), quF(pq)});
    for (const auto& c : cu)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                emit({cuF(c), linF(lin[i]), linF(lin[j])});
    for (std::size_t i = 0; i < qu.size(); ++i)
        for (std::size_t j = i + 1; j < qu.size(); ++j)
            for (const T& l : lin) emit({quF(qu[i]), quF(qu[j]), linF(l)});
    for (const auto& pq : qu)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    emit({quF(pq), linF(lin[i]), linF(lin[j]), linF(lin[k])});
    for (std::size_t i = 0; i < lin.size(); ++i)
        for (std::size_t j = i + 1; j < lin.size(); ++j)
            for (std::size_t k = j + 1; k < lin.size(); ++k)
                for (std::size_t m = k + 1; m < lin.size(); ++m)
                    for (std::size_t n = m + 1; n < lin.size(); ++n)
                        emit({linF(lin[i]), linF(lin[j]), linF(lin[k]), linF(lin[m]), linF(lin[n])});
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 5>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            const T sc = std::max(T(1), std::max(std::abs(u.back()[0]),
                                 std::max(std::abs(u.back()[1]),
                                 std::max(std::abs(u.back()[2]),
                                 std::max(std::abs(u.back()[3]), std::abs(u.back()[4]))))));
            if (std::abs(pr[0] - u.back()[0]) <= tol * sc &&
                std::abs(pr[1] - u.back()[1]) <= tol * sc &&
                std::abs(pr[2] - u.back()[2]) <= tol * sc &&
                std::abs(pr[3] - u.back()[3]) <= tol * sc &&
                std::abs(pr[4] - u.back()[4]) <= tol * sc) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
// A monic-in-x quintic factor of R, or false. Uses the first 7
// good probes: b(y) linear from 2 points (checks at the 3rd, 4th, 5th, 6th
// and 7th), c(y) quadratic from 3 points (checks at the 4th, 5th, 6th and 7th),
// d(y) cubic from 4 points (checks at the 5th, 6th and 7th), e(y) quartic
// from 5 points (checks at the 6th and 7th), f(y) quintic from 6 points
// (checks at the 7th); the candidate is confirmed by exact division of R.
template <typename T> inline bool Engine::quinticFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                       std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 5 || tot > 15 || degX < 5) return false;
    const T yv[14] = {T(0), T(1), T(-1), T(2), T(-2), T(3), T(-3), T(0.5),
                      T(-0.5), T(1.5), T(2.5), T(4), T(-4), T(0.25)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 5>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 5>> cc;
        if (!quinticCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 7) break;
    }
    if (ys.size() < 7) return false;
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3], y4 = ys[4], y5 = ys[5], y6 = ys[6];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (part 40) Tolerance relative to the scale of R: the small
    // coefficients of the candidate (b..g ~ 0 of x^n+y^n+c) carry noise
    // ~1e-11 * scale from the DK roots in the near-coincident-root probe
    // (y0=-1, gap ~2e-7), amplified ~15-200x by
    // interpolation — above the old absolute 1e-6, which pruned the
    // true chain. 1e-9 * scR covers the noise with margin and stays
    // far below the gap (>= 1) between distinct candidates; exact
    // division (1e-9 * scR on the remainder) remains the gate.
    // (part 63) Cap 5 on the 1e-9*scR term: in a product scR ~ C^2
    // (1e16 for C=1e8) and the term became 1e7, above the scale of the
    // candidates (~3e6) — the chain gates passed everything and the
    // nested search exploded (quintic 15^7 in the 7x6 product, hang
    // >40 s). The 5e-2 cap of part 59 does not work here: DK noise
    // in the near-coincident-root probes deviates the true
    // chain by ~0,5 (C=1e8) and 5e-2 pruned it (sextic/septic
    // false); with 5 the case closes and pruning stays strong (gaps between
    // distinct candidates >> 5).
    auto tolOf = [&](T a, T b) { return std::max(T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), std::min(T(1e-9) * scR, T(5))); };
    auto evalPoly = [](const std::vector<T>& cf, T y) {
        T v = T(0);
        for (std::size_t i = cf.size(); i-- > 0;) v = v * y + cf[i];
        return v;
    };
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1[0] - c0[0]) / (y1 - y0);
                const T b2 = c0[0] + slope * (y2 - y0);
                if (std::abs(b2 - c2[0]) > tolOf(c0[0], c2[0])) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0[1], c1[1], c2[1]});
                if (cc.size() > 3) continue;
                const T b3 = c0[0] + slope * (y3 - y0);
                const T c3v = evalPoly(cc, y3);
                for (const auto& c3 : cands[3]) {
                    if (std::abs(c3[0] - b3) > tolOf(c3[0], b3)) continue;
                    if (std::abs(c3[1] - c3v) > tolOf(c3[1], c3v)) continue;
                    const std::vector<T> dc = interpNewtonT<T>({y0, y1, y2, y3}, {c0[2], c1[2], c2[2], c3[2]});
                    if (dc.size() > 4) continue;
                    const T b4 = c0[0] + slope * (y4 - y0);
                    const T c4v = evalPoly(cc, y4);
                    const T d4v = evalPoly(dc, y4);
                    for (const auto& c4 : cands[4]) {
                        if (std::abs(c4[0] - b4) > tolOf(c4[0], b4)) continue;
                        if (std::abs(c4[1] - c4v) > tolOf(c4[1], c4v)) continue;
                        if (std::abs(c4[2] - d4v) > tolOf(c4[2], d4v)) continue;
                        const std::vector<T> ec = interpNewtonT<T>({y0, y1, y2, y3, y4},
                                                                    {c0[3], c1[3], c2[3], c3[3], c4[3]});
                        if (ec.size() > 5) continue;
                        const T b5 = c0[0] + slope * (y5 - y0);
                        const T c5v = evalPoly(cc, y5);
                        const T d5v = evalPoly(dc, y5);
                        const T e5v = evalPoly(ec, y5);
                        for (const auto& c5 : cands[5]) {
                            if (std::abs(c5[0] - b5) > tolOf(c5[0], b5)) continue;
                            if (std::abs(c5[1] - c5v) > tolOf(c5[1], c5v)) continue;
                            if (std::abs(c5[2] - d5v) > tolOf(c5[2], d5v)) continue;
                            if (std::abs(c5[3] - e5v) > tolOf(c5[3], e5v)) continue;
                            const std::vector<T> fc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5},
                                                                        {c0[4], c1[4], c2[4], c3[4], c4[4], c5[4]});
                            if (fc.size() > 6) continue;
                            const T b6 = c0[0] + slope * (y6 - y0);
                            const T c6v = evalPoly(cc, y6);
                            const T d6v = evalPoly(dc, y6);
                            const T e6v = evalPoly(ec, y6);
                            const T f6v = evalPoly(fc, y6);
                            bool match = false;
                            for (const auto& c6 : cands[6]) {
                                if (std::abs(c6[0] - b6) > tolOf(c6[0], b6)) continue;
                                if (std::abs(c6[1] - c6v) > tolOf(c6[1], c6v)) continue;
                                if (std::abs(c6[2] - d6v) > tolOf(c6[2], d6v)) continue;
                                if (std::abs(c6[3] - e6v) > tolOf(c6[3], e6v)) continue;
                                if (std::abs(c6[4] - f6v) > tolOf(c6[4], f6v)) continue;
                                match = true; break;
                            }
                            if (!match) continue;
                            std::vector<std::vector<T>> q(6, std::vector<T>(6, T(0)));
                            q[5][0] = T(1);
                            q[4][0] = c0[0] - slope * y0;  // b(0)
                            q[4][1] = slope;               // b(y) = b0 + slope*y
                            if (!cc.empty()) q[3][0] = cc[0];
                            if (cc.size() > 1) q[3][1] = cc[1];
                            if (cc.size() > 2) q[3][2] = cc[2];
                            if (!dc.empty()) q[2][0] = dc[0];
                            if (dc.size() > 1) q[2][1] = dc[1];
                            if (dc.size() > 2) q[2][2] = dc[2];
                            if (dc.size() > 3) q[2][3] = dc[3];
                            if (!ec.empty()) q[1][0] = ec[0];
                            if (ec.size() > 1) q[1][1] = ec[1];
                            if (ec.size() > 2) q[1][2] = ec[2];
                            if (ec.size() > 3) q[1][3] = ec[3];
                            if (ec.size() > 4) q[1][4] = ec[4];
                            if (!fc.empty()) q[0][0] = fc[0];
                            if (fc.size() > 1) q[0][1] = fc[1];
                            if (fc.size() > 2) q[0][2] = fc[2];
                            if (fc.size() > 3) q[0][3] = fc[3];
                            if (fc.size() > 4) q[0][4] = fc[4];
                            if (fc.size() > 5) q[0][5] = fc[5];
                            {   // zero out interpolation noise (~1e-16): a
                                // spurious coefficient of 1e-16 in x^5 would change the
                                // degree of Q and break exact division.
                                T mx = T(0);
                                for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                                const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (part 66) cap 0,5: without it, mx >= 1e12 => tol >= 1 and the monic 1 (and any genuine coef. <= tol) was zeroed
                                for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                            }
                            ptrim2T<T>(q);
                            std::vector<std::vector<T>> Qq, Rr;
                            if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                            if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;  // (part 67) scaled cap: see septic (part 65)
                            if (Qq.empty()) continue;
                            Q = std::move(q);
                            return true;
                        }
                    }
                }
            }
    return false;
}
// A quintic factor of R, monic in x or in y (via transposition).
template <typename T> inline bool Engine::quinticFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                      std::vector<std::vector<T>>& Q) {
    if (quinticFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!quinticFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Factors a polynomial in x, y with quintic factors (part 22):
// extracts the quintics one by one (with multiplicity), splitting a
// reducible quintic into its factors (linear x quartic, cubic x
// quadratic, or linears/quadratics) so as not to count L*C or
// Q1*Q2 as a single factor; the remainder follows the same treatment as
// factorQuartic2T (univariate / linear / quadratic / cubic /
// quartic / degree <= 3 as a single irreducible factor; degree >= 4
// without factorization returns false). Returns the scalar lc and the factors.
template <typename T> inline bool Engine::factorQuintic2T(const std::vector<std::vector<T>>& c,
                                                  T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (part 62) Absolute cap at the split gate: with large C the
        // relative gate tolRel*pnorm(A) accepts structural remainder O(1)
        // (the y^n term, which the y=0 slice does not see) — spurious remainder 1,0
        // versus genuine <= 0,052 (part 61). In lower-degree functions
        // the cap also applies in the no-split case: the tail of decic/undecic
        // calls factorQuad2T(R) and the no-split divExact accepts the same
        // structural remainder (decic C=1e10 still gave 5). In nonic/decic/
        // undecic the no-split case still uses 1e-9*pnorm (part 44: remainder 1,007).
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        // (part 64) Scaled cap, not absolute: the genuine remainder of the no-split divExact
        // is DK/interpolation noise ~2e-16*pnorm(A) (measured: 2 at C=1e8,
        // 128 at C=1e9, 16384 at C=1e10 in the 7x6 product, pnorm(A)=C^2) — the absolute cap 0,5
        // rejected the right factor when 1e-16*C^2 > 0,5. The floor 0,5
        // still applies while 1e-13*pnorm(A) < 0,5, i.e. pnorm(A) < 5e12:
        // the structural spurious remainder (y^n term, pnorm 1,0, part 61/62) is still
        // rejected in sums up to C=5e12 — far beyond where the chains reach
        // (C=1e12 already errs) — and in a product the spurious remainder is O(C), accepted only if
        // C > 1e13. Coefficient 1e-13: ~500x above the measured genuine noise.
        tolDiv = std::min(tolDiv, std::max(T(0.5), T(1e-13) * std::max(T(1), pnorm2T<T>(A))));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!quinticFactorOnce2T<T>(R, Q)) break;
        // Reducible Q? Split it into its factors (otherwise the count
        // comes out wrong: L*C or Q1*Q2 would count as a single factor).
        using SplitFn = bool (*)(const std::vector<std::vector<T>>&, T&,
                                std::vector<std::vector<std::vector<T>>>&);
        const SplitFn splits[4] = {&factorLin2T<T>, &factorQuad2T<T>, &factorCubic2T<T>, &factorQuartic2T<T>};
        bool split = false;
        for (SplitFn sf : splits) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (!sf(Q, qlc, qfac) || qfac.size() < 2) continue;
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, T(5e-10))) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
                break;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorCubic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuartic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// ---- multivariate factorization in 2 variables: sextic factors ----
// (part 23) A sextic factor Q of total degree 6, monic in x, has the
// form Q = x^6 + b(y)*x^5 + c(y)*x^4 + d(y)*x^3 + e(y)*x^2 + f(y)*x + g(y),
// with b linear, c quadratic, d cubic, e quartic, f quintic and g
// sextic in y. At y = y0, Q(x, y0) is a monic sextic factor of
// P(x, y0) — factorPolyT only returns linear and quadratic factors,
// so the partitions are 6 linears, 4 linears x 1 quadratic,
// 2 linears x 2 quadratics and 3 quadratics (the code also accepts
// the dead cases irreducible sextic, quintic x linear, quartic x
// quadratic, quartic x 2 linears, cubic x cubic, cubic x
// quadratic x linear and cubic x 3 linears, as in the
// quintic path). Interpolating (b, c, d, e, f, g) from 8 probes (b from 2
// points, c from 3, d from 4, e from 5, f from 6, g from 7, checking at the
// 8th), the candidate is reconstructed and confirmed by exact division
// (polyDivMod2XT, remainder 1e-9 of the scale); the search repeats on the
// quotient (multiplicity) and also tries the monic-in-y orientation
// (transposed grid). It is not the forbidden polynomial parts rule
// (rounds 7/8) — it is polynomial algebra, with no cancelling expansion.
// Monic-in-x sextic candidates of P(x, y0): (b, c, d, e, f, g)
// with x^6 + b*x^5 + c*x^4 + d*x^3 + e*x^2 + f*x + g — products of
// lower-degree factors (factorPolyT only returns linears and
// quadratics; the partitions of 6 into 1s and 2s are 1+1+1+1+1+1,
// 1+1+1+1+2, 1+1+2+2 and 2+2+2).
// Returns false when the probe is bad (degree in x drops, P(x, y0)
// constant, or factorPolyT fails).
template <typename T> inline bool Engine::sexticCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                  std::vector<std::array<T, 6>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<T> lin;                // c0 of each linear (x + c0)
    std::vector<std::pair<T, T>> qu;   // (p, q) of each quadratic x^2 + p*x + q
    std::vector<std::array<T, 3>> cu;  // (c2, c1, c0) of each cubic x^3 + c2*x^2 + c1*x + c0
    std::vector<std::array<T, 4>> qa;  // (c3, c2, c1, c0) of each quartic
    std::vector<std::array<T, 5>> qi;  // (c4, c3, c2, c1, c0) of each quintic
    for (const auto& f : fac) {
        if (f.size() == 7) { const T s = f[6]; out.push_back({f[5] / s, f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 6) { const T s = f[5]; qi.push_back({f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 5) { const T s = f[4]; qa.push_back({f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 4) { const T s = f[3]; cu.push_back({f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 3) { const T s = f[2]; qu.emplace_back(f[1] / s, f[0] / s); }
        else if (f.size() == 2) lin.push_back(f[0] / f[1]);
    }
    auto emit = [&](const std::vector<std::vector<T>>& fs) {
        std::vector<T> p{T(1)};
        for (const auto& f : fs) p = pmul(p, f);
        if (p.size() != 7) return;
        out.push_back({p[5], p[4], p[3], p[2], p[1], p[0]});
    };
    auto linF = [&](T l) { return std::vector<T>{l, T(1)}; };
    auto quF = [&](const std::pair<T, T>& pq) { return std::vector<T>{pq.second, pq.first, T(1)}; };
    auto cuF = [&](const std::array<T, 3>& c) { return std::vector<T>{c[2], c[1], c[0], T(1)}; };
    auto qaF = [&](const std::array<T, 4>& q) { return std::vector<T>{q[3], q[2], q[1], q[0], T(1)}; };
    auto qiF = [&](const std::array<T, 5>& q) { return std::vector<T>{q[4], q[3], q[2], q[1], q[0], T(1)}; };
    for (const auto& q : qi)
        for (const T& l : lin) emit({qiF(q), linF(l)});
    for (const auto& q : qa)
        for (const auto& pq : qu) emit({qaF(q), quF(pq)});
    for (const auto& q : qa)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                emit({qaF(q), linF(lin[i]), linF(lin[j])});
    for (std::size_t i = 0; i < cu.size(); ++i)
        for (std::size_t j = i + 1; j < cu.size(); ++j)
            emit({cuF(cu[i]), cuF(cu[j])});
    for (const auto& c : cu)
        for (const auto& pq : qu)
            for (const T& l : lin) emit({cuF(c), quF(pq), linF(l)});
    for (const auto& c : cu)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    emit({cuF(c), linF(lin[i]), linF(lin[j]), linF(lin[k])});
    for (std::size_t i = 0; i < qu.size(); ++i)
        for (std::size_t j = i + 1; j < qu.size(); ++j)
            for (std::size_t k = j + 1; k < qu.size(); ++k)
                emit({quF(qu[i]), quF(qu[j]), quF(qu[k])});
    for (std::size_t i = 0; i < qu.size(); ++i)
        for (std::size_t j = i + 1; j < qu.size(); ++j)
            for (std::size_t k = 0; k < lin.size(); ++k)
                for (std::size_t m = k + 1; m < lin.size(); ++m)
                    emit({quF(qu[i]), quF(qu[j]), linF(lin[k]), linF(lin[m])});
    for (const auto& pq : qu)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    for (std::size_t m = k + 1; m < lin.size(); ++m)
                        emit({quF(pq), linF(lin[i]), linF(lin[j]), linF(lin[k]), linF(lin[m])});
    for (std::size_t i = 0; i < lin.size(); ++i)
        for (std::size_t j = i + 1; j < lin.size(); ++j)
            for (std::size_t k = j + 1; k < lin.size(); ++k)
                for (std::size_t m = k + 1; m < lin.size(); ++m)
                    for (std::size_t n = m + 1; n < lin.size(); ++n)
                        for (std::size_t o = n + 1; o < lin.size(); ++o)
                            emit({linF(lin[i]), linF(lin[j]), linF(lin[k]), linF(lin[m]), linF(lin[n]), linF(lin[o])});
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 6>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            const T sc = std::max(T(1), std::max(std::abs(u.back()[0]),
                                 std::max(std::abs(u.back()[1]),
                                 std::max(std::abs(u.back()[2]),
                                 std::max(std::abs(u.back()[3]),
                                 std::max(std::abs(u.back()[4]), std::abs(u.back()[5])))))));
            if (std::abs(pr[0] - u.back()[0]) <= tol * sc &&
                std::abs(pr[1] - u.back()[1]) <= tol * sc &&
                std::abs(pr[2] - u.back()[2]) <= tol * sc &&
                std::abs(pr[3] - u.back()[3]) <= tol * sc &&
                std::abs(pr[4] - u.back()[4]) <= tol * sc &&
                std::abs(pr[5] - u.back()[5]) <= tol * sc) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
// A monic-in-x sextic factor of R, or false. Uses the first 8
// good probes: b(y) linear from 2 points (checks at the 3rd..8th), c(y)
// quadratic from 3 points (checks at the 4th..8th), d(y) cubic from 4
// points (checks at the 5th..8th), e(y) quartic from 5 points (checks
// at the 6th..8th), f(y) quintic from 6 points (checks at the 7th and 8th),
// g(y) sextic from 7 points (checks at the 8th); the candidate is
// confirmed by exact division of R.
template <typename T> inline bool Engine::sexticFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                      std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 6 || tot > 15 || degX < 6) return false;
    const T yv[14] = {T(0), T(1), T(-1), T(2), T(-2), T(3), T(-3), T(0.5),
                      T(-0.5), T(1.5), T(2.5), T(4), T(-4), T(0.25)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 6>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 6>> cc;
        if (!sexticCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 8) break;
    }
    if (ys.size() < 8) return false;
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3], y4 = ys[4], y5 = ys[5], y6 = ys[6], y7 = ys[7];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (part 40) Tolerance relative to the scale of R: the small
    // coefficients of the candidate (b..g ~ 0 of x^n+y^n+c) carry noise
    // ~1e-11 * scale from the DK roots in the near-coincident-root probe
    // (y0=-1, gap ~2e-7), amplified ~15-200x by
    // interpolation — above the old absolute 1e-6, which pruned the
    // true chain. 1e-9 * scR covers the noise with margin and stays
    // far below the gap (>= 1) between distinct candidates; exact
    // division (1e-9 * scR on the remainder) remains the gate.
    // (part 63) Cap 5 on the 1e-9*scR term: in a product scR ~ C^2
    // (1e16 for C=1e8) and the term became 1e7, above the scale of the
    // candidates (~3e6) — the chain gates passed everything and the
    // nested search exploded (quintic 15^7 in the 7x6 product, hang
    // >40 s). The 5e-2 cap of part 59 does not work here: DK noise
    // in the near-coincident-root probes deviates the true
    // chain by ~0,5 (C=1e8) and 5e-2 pruned it (sextic/septic
    // false); with 5 the case closes and pruning stays strong (gaps between
    // distinct candidates >> 5).
    auto tolOf = [&](T a, T b) { return std::max(T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), std::min(T(1e-9) * scR, T(5))); };
    auto evalPoly = [](const std::vector<T>& cf, T y) {
        T v = T(0);
        for (std::size_t i = cf.size(); i-- > 0;) v = v * y + cf[i];
        return v;
    };
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1[0] - c0[0]) / (y1 - y0);
                const T b2 = c0[0] + slope * (y2 - y0);
                if (std::abs(b2 - c2[0]) > tolOf(c0[0], c2[0])) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0[1], c1[1], c2[1]});
                if (cc.size() > 3) continue;
                const T b3 = c0[0] + slope * (y3 - y0);
                const T c3v = evalPoly(cc, y3);
                for (const auto& c3 : cands[3]) {
                    if (std::abs(c3[0] - b3) > tolOf(c3[0], b3)) continue;
                    if (std::abs(c3[1] - c3v) > tolOf(c3[1], c3v)) continue;
                    const std::vector<T> dc = interpNewtonT<T>({y0, y1, y2, y3}, {c0[2], c1[2], c2[2], c3[2]});
                    if (dc.size() > 4) continue;
                    const T b4 = c0[0] + slope * (y4 - y0);
                    const T c4v = evalPoly(cc, y4);
                    const T d4v = evalPoly(dc, y4);
                    for (const auto& c4 : cands[4]) {
                        if (std::abs(c4[0] - b4) > tolOf(c4[0], b4)) continue;
                        if (std::abs(c4[1] - c4v) > tolOf(c4[1], c4v)) continue;
                        if (std::abs(c4[2] - d4v) > tolOf(c4[2], d4v)) continue;
                        const std::vector<T> ec = interpNewtonT<T>({y0, y1, y2, y3, y4},
                                                                    {c0[3], c1[3], c2[3], c3[3], c4[3]});
                        if (ec.size() > 5) continue;
                        const T b5 = c0[0] + slope * (y5 - y0);
                        const T c5v = evalPoly(cc, y5);
                        const T d5v = evalPoly(dc, y5);
                        const T e5v = evalPoly(ec, y5);
                        for (const auto& c5 : cands[5]) {
                            if (std::abs(c5[0] - b5) > tolOf(c5[0], b5)) continue;
                            if (std::abs(c5[1] - c5v) > tolOf(c5[1], c5v)) continue;
                            if (std::abs(c5[2] - d5v) > tolOf(c5[2], d5v)) continue;
                            if (std::abs(c5[3] - e5v) > tolOf(c5[3], e5v)) continue;
                            const std::vector<T> fc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5},
                                                                        {c0[4], c1[4], c2[4], c3[4], c4[4], c5[4]});
                            if (fc.size() > 6) continue;
                            const T b6 = c0[0] + slope * (y6 - y0);
                            const T c6v = evalPoly(cc, y6);
                            const T d6v = evalPoly(dc, y6);
                            const T e6v = evalPoly(ec, y6);
                            const T f6v = evalPoly(fc, y6);
                            for (const auto& c6 : cands[6]) {
                                if (std::abs(c6[0] - b6) > tolOf(c6[0], b6)) continue;
                                if (std::abs(c6[1] - c6v) > tolOf(c6[1], c6v)) continue;
                                if (std::abs(c6[2] - d6v) > tolOf(c6[2], d6v)) continue;
                                if (std::abs(c6[3] - e6v) > tolOf(c6[3], e6v)) continue;
                                if (std::abs(c6[4] - f6v) > tolOf(c6[4], f6v)) continue;
                                const std::vector<T> gc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6},
                                                                            {c0[5], c1[5], c2[5], c3[5], c4[5], c5[5], c6[5]});
                                if (gc.size() > 7) continue;
                                const T b7 = c0[0] + slope * (y7 - y0);
                                const T c7v = evalPoly(cc, y7);
                                const T d7v = evalPoly(dc, y7);
                                const T e7v = evalPoly(ec, y7);
                                const T f7v = evalPoly(fc, y7);
                                const T g7v = evalPoly(gc, y7);
                                bool match = false;
                                for (const auto& c7 : cands[7]) {
                                    if (std::abs(c7[0] - b7) > tolOf(c7[0], b7)) continue;
                                    if (std::abs(c7[1] - c7v) > tolOf(c7[1], c7v)) continue;
                                    if (std::abs(c7[2] - d7v) > tolOf(c7[2], d7v)) continue;
                                    if (std::abs(c7[3] - e7v) > tolOf(c7[3], e7v)) continue;
                                    if (std::abs(c7[4] - f7v) > tolOf(c7[4], f7v)) continue;
                                    if (std::abs(c7[5] - g7v) > tolOf(c7[5], g7v)) continue;
                                    match = true; break;
                                }
                                if (!match) continue;
                                std::vector<std::vector<T>> q(7, std::vector<T>(7, T(0)));
                                q[6][0] = T(1);
                                q[5][0] = c0[0] - slope * y0;  // b(0)
                                q[5][1] = slope;               // b(y) = b0 + slope*y
                                if (!cc.empty()) q[4][0] = cc[0];
                                if (cc.size() > 1) q[4][1] = cc[1];
                                if (cc.size() > 2) q[4][2] = cc[2];
                                if (!dc.empty()) q[3][0] = dc[0];
                                if (dc.size() > 1) q[3][1] = dc[1];
                                if (dc.size() > 2) q[3][2] = dc[2];
                                if (dc.size() > 3) q[3][3] = dc[3];
                                if (!ec.empty()) q[2][0] = ec[0];
                                if (ec.size() > 1) q[2][1] = ec[1];
                                if (ec.size() > 2) q[2][2] = ec[2];
                                if (ec.size() > 3) q[2][3] = ec[3];
                                if (ec.size() > 4) q[2][4] = ec[4];
                                if (!fc.empty()) q[1][0] = fc[0];
                                if (fc.size() > 1) q[1][1] = fc[1];
                                if (fc.size() > 2) q[1][2] = fc[2];
                                if (fc.size() > 3) q[1][3] = fc[3];
                                if (fc.size() > 4) q[1][4] = fc[4];
                                if (fc.size() > 5) q[1][5] = fc[5];
                                if (!gc.empty()) q[0][0] = gc[0];
                                if (gc.size() > 1) q[0][1] = gc[1];
                                if (gc.size() > 2) q[0][2] = gc[2];
                                if (gc.size() > 3) q[0][3] = gc[3];
                                if (gc.size() > 4) q[0][4] = gc[4];
                                if (gc.size() > 5) q[0][5] = gc[5];
                                if (gc.size() > 6) q[0][6] = gc[6];
                                {   // zero out interpolation noise (~1e-16): a
                                    // spurious coefficient of 1e-16 in x^6 would change the
                                    // degree of Q and break exact division.
                                    T mx = T(0);
                                    for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                                    const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (part 66) cap 0,5: without it, mx >= 1e12 => tol >= 1 and the monic 1 (and any genuine coef. <= tol) was zeroed
                                    for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                                }
                                ptrim2T<T>(q);
                                std::vector<std::vector<T>> Qq, Rr;
                                if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                                if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;  // (part 67) scaled cap: see septic (part 65)
                                if (Qq.empty()) continue;
                                Q = std::move(q);
                                return true;
                            }
                        }
                    }
                }
            }
    return false;
}
// A sextic factor of R, monic in x or in y (via transposition).
template <typename T> inline bool Engine::sexticFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                     std::vector<std::vector<T>>& Q) {
    if (sexticFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!sexticFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Factors a polynomial in x, y with sextic factors (part 23):
// extracts the sextics one by one (with multiplicity), splitting a
// reducible sextic into its factors (linear x quintic, quartic x
// quadratic, cubic x cubic, or linears/quadratics) so as not to
// count L*Q or Q1*Q2 as a single factor; the remainder follows the same
// treatment as factorQuintic2T (univariate / linear / quadratic /
// cubic / quartic / quintic / degree <= 3 as a single irreducible
// factor; degree >= 4 without factorization returns false). Returns the
// scalar lc and the factors.
template <typename T> inline bool Engine::factorSextic2T(const std::vector<std::vector<T>>& c,
                                                 T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (part 62) Absolute cap at the split gate: with large C the
        // relative gate tolRel*pnorm(A) accepts structural remainder O(1)
        // (the y^n term, which the y=0 slice does not see) — spurious remainder 1,0
        // vs genuine <= 0,052 (part 61). In the lower-degree functions
        // the cap also applies in the no-split case: the decic/undecic tail
        // calls factorQuad2T(R) and the no-split divExact accepts the same
        // structural remainder (decic C=1e10 still gave 5). In nonic/decic/
        // undecic the no-split case follows 1e-9*pnorm (part 44: remainder 1,007).
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        // (part 64) Cap in scale, not absolute: the genuine divExact remainder
        // no-split is DK/interpolation noise ~2e-16*pnorm(A) (measured: 2 at C=1e8,
        // 128 at C=1e9, 16384 at C=1e10 in the 7x6 product, pnorm(A)=C^2) — the 0,5 cap
        // absolute rejected the right factor when 1e-16*C^2 > 0,5. The 0,5 floor
        // still holds while 1e-13*pnorm(A) < 0,5, i.e. pnorm(A) < 5e12:
        // the structural spurious remainder (y^n term, pnorm 1,0, part 61/62) is still
        // rejected in sums up to C=5e12 — far beyond where the chains reach
        // (C=1e12 already fails) — and in a product the spurious remainder is O(C), accepted only if
        // C > 1e13. Coefficient 1e-13: ~500x above the measured genuine noise.
        tolDiv = std::min(tolDiv, std::max(T(0.5), T(1e-13) * std::max(T(1), pnorm2T<T>(A))));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!sexticFactorOnce2T<T>(R, Q)) break;
        // Q reducible? Split it into its factors (otherwise the count
        // comes out wrong: L*Q or Q1*Q2 would count as a single factor).
        using SplitFn = bool (*)(const std::vector<std::vector<T>>&, T&,
                                std::vector<std::vector<std::vector<T>>>&);
        const SplitFn splits[5] = {&factorLin2T<T>, &factorQuad2T<T>, &factorCubic2T<T>, &factorQuartic2T<T>, &factorQuintic2T<T>};
        bool split = false;
        for (SplitFn sf : splits) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (!sf(Q, qlc, qfac) || qfac.size() < 2) continue;
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, T(5e-10))) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
                break;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorCubic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuartic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuintic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// ---- multivariate factorization in 2 variables: septic factors ----
// (part 24) A septic factor Q of total degree 7, monic in x, has the
// form Q = x^7 + b(y)*x^6 + c(y)*x^5 + d(y)*x^4 + e(y)*x^3 + f(y)*x^2
// + g(y)*x + h(y), with b linear, c quadratic, d cubic, e quartic,
// f quintic, g sextic and h septic in y. At y = y0, Q(x, y0) is a
// monic septic factor of P(x, y0) — factorPolyT only returns linear
// and quadratic factors, so the partitions are 7 linears,
// 5 linears x 1 quadratic, 3 linears x 2 quadratics and
// 1 linear x 3 quadratics (the code also accepts the dead cases
// irreducible septic, sextic x linear, quintic x quadratic,
// quintic x 2 linears, quartic x cubic, quartic x quadratic x
// linear, quartic x 3 linears, cubic x cubic x linear,
// cubic x quadratic x 2 linears and cubic x 4 linears, as in the
// sextic path). Interpolating (b, c, d, e, f, g, h) from 9 probes
// (b from 2 points, c from 3, d from 4, e from 5, f from 6, g from 7,
// h from 8, checking at the 9th), the candidate is rebuilt and
// confirmed by exact division (polyDivMod2XT, remainder 1e-9 of the scale);
// the search repeats on the quotient (multiplicity) and also tries the
// monic-in-y orientation (transposed grid). It is not the forbidden polynomial
// parts rule (rounds 7/8) — it is polynomial algebra, with no
// expansion that cancels.
// Monic-in-x septic candidates of P(x, y0): (b, c, d, e, f, g, h)
// with x^7 + b*x^6 + c*x^5 + d*x^4 + e*x^3 + f*x^2 + g*x + h — products
// of lower-degree factors (factorPolyT only returns linears and
// quadratics; the partitions of 7 into 1s and 2s are 1+1+1+1+1+1+1,
// 1+1+1+1+1+2, 1+1+1+2+2 and 1+2+2+2).
// Returns false when the probe is bad (degree in x drops, P(x, y0)
// constant, or factorPolyT fails).
template <typename T> inline bool Engine::septicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                  std::vector<std::array<T, 7>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<T> lin;                // c0 of each linear (x + c0)
    std::vector<std::pair<T, T>> qu;   // (p, q) of each quadratic x^2 + p*x + q
    std::vector<std::array<T, 3>> cu;  // (c2, c1, c0) of each cubic x^3 + c2*x^2 + c1*x + c0
    std::vector<std::array<T, 4>> qa;  // (c3, c2, c1, c0) of each quartic
    std::vector<std::array<T, 5>> qi;  // (c4, c3, c2, c1, c0) of each quintic
    std::vector<std::array<T, 6>> sx;  // (c5, c4, c3, c2, c1, c0) of each sextic
    for (const auto& f : fac) {
        if (f.size() == 8) { const T s = f[7]; out.push_back({f[6] / s, f[5] / s, f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 7) { const T s = f[6]; sx.push_back({f[5] / s, f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 6) { const T s = f[5]; qi.push_back({f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 5) { const T s = f[4]; qa.push_back({f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 4) { const T s = f[3]; cu.push_back({f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 3) { const T s = f[2]; qu.emplace_back(f[1] / s, f[0] / s); }
        else if (f.size() == 2) lin.push_back(f[0] / f[1]);
    }
    auto emit = [&](const std::vector<std::vector<T>>& fs) {
        std::vector<T> p{T(1)};
        for (const auto& f : fs) p = pmul(p, f);
        if (p.size() != 8) return;
        out.push_back({p[6], p[5], p[4], p[3], p[2], p[1], p[0]});
    };
    auto linF = [&](T l) { return std::vector<T>{l, T(1)}; };
    auto quF = [&](const std::pair<T, T>& pq) { return std::vector<T>{pq.second, pq.first, T(1)}; };
    auto cuF = [&](const std::array<T, 3>& c) { return std::vector<T>{c[2], c[1], c[0], T(1)}; };
    auto qaF = [&](const std::array<T, 4>& q) { return std::vector<T>{q[3], q[2], q[1], q[0], T(1)}; };
    auto qiF = [&](const std::array<T, 5>& q) { return std::vector<T>{q[4], q[3], q[2], q[1], q[0], T(1)}; };
    auto sxF = [&](const std::array<T, 6>& s) { return std::vector<T>{s[5], s[4], s[3], s[2], s[1], s[0], T(1)}; };
    // dead cases: sextic x linear, quintic x quadratic,
    // quintic x 2 linears, quartic x cubic, quartic x quadratic
    // x linear, quartic x 3 linears, cubic x cubic x linear,
    // cubic x quadratic x 2 linears, cubic x 4 linears.
    for (const auto& s : sx)
        for (const T& l : lin) emit({sxF(s), linF(l)});
    for (const auto& q : qi)
        for (const auto& pq : qu) emit({qiF(q), quF(pq)});
    for (const auto& q : qi)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                emit({qiF(q), linF(lin[i]), linF(lin[j])});
    for (const auto& q : qa)
        for (const auto& c : cu) emit({qaF(q), cuF(c)});
    for (const auto& q : qa)
        for (const auto& pq : qu)
            for (const T& l : lin) emit({qaF(q), quF(pq), linF(l)});
    for (const auto& q : qa)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    emit({qaF(q), linF(lin[i]), linF(lin[j]), linF(lin[k])});
    for (std::size_t i = 0; i < cu.size(); ++i)
        for (std::size_t j = i + 1; j < cu.size(); ++j)
            for (const T& l : lin) emit({cuF(cu[i]), cuF(cu[j]), linF(l)});
    for (const auto& c : cu)
        for (const auto& pq : qu)
            for (std::size_t i = 0; i < lin.size(); ++i)
                for (std::size_t j = i + 1; j < lin.size(); ++j)
                    emit({cuF(c), quF(pq), linF(lin[i]), linF(lin[j])});
    for (const auto& c : cu)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    for (std::size_t m = k + 1; m < lin.size(); ++m)
                        emit({cuF(c), linF(lin[i]), linF(lin[j]), linF(lin[k]), linF(lin[m])});
    // live partitions: 1 linear x 3 quadratics, 3 linears x
    // 2 quadratics, 5 linears x 1 quadratic, 7 linears.
    for (const T& l : lin)
        for (std::size_t i = 0; i < qu.size(); ++i)
            for (std::size_t j = i + 1; j < qu.size(); ++j)
                for (std::size_t k = j + 1; k < qu.size(); ++k)
                    emit({linF(l), quF(qu[i]), quF(qu[j]), quF(qu[k])});
    for (std::size_t i = 0; i < qu.size(); ++i)
        for (std::size_t j = i + 1; j < qu.size(); ++j)
            for (std::size_t k = 0; k < lin.size(); ++k)
                for (std::size_t m = k + 1; m < lin.size(); ++m)
                    for (std::size_t n = m + 1; n < lin.size(); ++n)
                        emit({quF(qu[i]), quF(qu[j]), linF(lin[k]), linF(lin[m]), linF(lin[n])});
    for (const auto& pq : qu)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    for (std::size_t m = k + 1; m < lin.size(); ++m)
                        for (std::size_t n = m + 1; n < lin.size(); ++n)
                            emit({quF(pq), linF(lin[i]), linF(lin[j]), linF(lin[k]), linF(lin[m]), linF(lin[n])});
    for (std::size_t i = 0; i < lin.size(); ++i)
        for (std::size_t j = i + 1; j < lin.size(); ++j)
            for (std::size_t k = j + 1; k < lin.size(); ++k)
                for (std::size_t m = k + 1; m < lin.size(); ++m)
                    for (std::size_t n = m + 1; n < lin.size(); ++n)
                        for (std::size_t o = n + 1; o < lin.size(); ++o)
                            for (std::size_t p = o + 1; p < lin.size(); ++p)
                                emit({linF(lin[i]), linF(lin[j]), linF(lin[k]), linF(lin[m]), linF(lin[n]), linF(lin[o]), linF(lin[p])});
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 7>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            const T sc = std::max(T(1), std::max(std::abs(u.back()[0]),
                                 std::max(std::abs(u.back()[1]),
                                 std::max(std::abs(u.back()[2]),
                                 std::max(std::abs(u.back()[3]),
                                 std::max(std::abs(u.back()[4]),
                                 std::max(std::abs(u.back()[5]), std::abs(u.back()[6]))))))));
            if (std::abs(pr[0] - u.back()[0]) <= tol * sc &&
                std::abs(pr[1] - u.back()[1]) <= tol * sc &&
                std::abs(pr[2] - u.back()[2]) <= tol * sc &&
                std::abs(pr[3] - u.back()[3]) <= tol * sc &&
                std::abs(pr[4] - u.back()[4]) <= tol * sc &&
                std::abs(pr[5] - u.back()[5]) <= tol * sc &&
                std::abs(pr[6] - u.back()[6]) <= tol * sc) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
// A monic-in-x septic factor of R, or false. Uses the first 9
// good probes: b(y) linear from 2 points (checks at 3rd..9th), c(y)
// quadratic from 3 points (checks at 4th..9th), d(y) cubic from 4
// points (checks at 5th..9th), e(y) quartic from 5 points (checks
// at 6th..9th), f(y) quintic from 6 points (checks at 7th..9th),
// g(y) sextic from 7 points (checks at 8th and 9th), h(y) septic
// from 8 points (checks at 9th); the candidate is confirmed by
// exact division of R.
template <typename T> inline bool Engine::septicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                      std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 7 || tot > 15 || degX < 7) return false;
    const T yv[14] = {T(0), T(1), T(-1), T(2), T(-2), T(3), T(-3), T(0.5),
                      T(-0.5), T(1.5), T(2.5), T(4), T(-4), T(0.25)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 7>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 7>> cc;
        if (!septicCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 9) break;
    }
    if (ys.size() < 9) return false;
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3], y4 = ys[4], y5 = ys[5], y6 = ys[6], y7 = ys[7], y8 = ys[8];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (part 40) Tolerance relative to the scale of R: the small
    // coefficients of the candidate (b..g ~ 0 of x^n+y^n+c) carry noise
    // ~1e-11 * scale coming from the DK roots at the probe with nearly
    // coincident roots (y0=-1, gap ~2e-7), amplified ~15-200x by the
    // interpolation — above the old absolute 1e-6, which pruned the
    // true chain. 1e-9 * scR covers the noise with margin and stays
    // well below the gap (>= 1) between distinct candidates; the
    // exact division (1e-9 * scR on the remainder) remains the gate.
    // (part 63) Cap 5 on the 1e-9*scR term: in a product scR ~ C^2
    // (1e16 for C=1e8) and the term became 1e7, above the scale of the
    // candidates (~3e6) — the chain gates passed everything and the
    // nested search exploded (quintic 15^7 in the 7x6 product, hang
    // >40 s). The 5e-2 cap of part 59 does not work here: the DK noise
    // at probes with nearly coincident roots deviates the true
    // chain by ~0,5 (C=1e8) and 5e-2 pruned it (sextic/septic
    // false); with 5 the case closes and pruning stays strong (gaps between
    // distinct candidates >> 5).
    auto tolOf = [&](T a, T b) { return std::max(T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), std::min(T(1e-9) * scR, T(5))); };
    auto evalPoly = [](const std::vector<T>& cf, T y) {
        T v = T(0);
        for (std::size_t i = cf.size(); i-- > 0;) v = v * y + cf[i];
        return v;
    };
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1[0] - c0[0]) / (y1 - y0);
                const T b2 = c0[0] + slope * (y2 - y0);
                if (std::abs(b2 - c2[0]) > tolOf(c0[0], c2[0])) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0[1], c1[1], c2[1]});
                if (cc.size() > 3) continue;
                const T b3 = c0[0] + slope * (y3 - y0);
                const T c3v = evalPoly(cc, y3);
                for (const auto& c3 : cands[3]) {
                    if (std::abs(c3[0] - b3) > tolOf(c3[0], b3)) continue;
                    if (std::abs(c3[1] - c3v) > tolOf(c3[1], c3v)) continue;
                    const std::vector<T> dc = interpNewtonT<T>({y0, y1, y2, y3}, {c0[2], c1[2], c2[2], c3[2]});
                    if (dc.size() > 4) continue;
                    const T b4 = c0[0] + slope * (y4 - y0);
                    const T c4v = evalPoly(cc, y4);
                    const T d4v = evalPoly(dc, y4);
                    for (const auto& c4 : cands[4]) {
                        if (std::abs(c4[0] - b4) > tolOf(c4[0], b4)) continue;
                        if (std::abs(c4[1] - c4v) > tolOf(c4[1], c4v)) continue;
                        if (std::abs(c4[2] - d4v) > tolOf(c4[2], d4v)) continue;
                        const std::vector<T> ec = interpNewtonT<T>({y0, y1, y2, y3, y4},
                                                                    {c0[3], c1[3], c2[3], c3[3], c4[3]});
                        if (ec.size() > 5) continue;
                        const T b5 = c0[0] + slope * (y5 - y0);
                        const T c5v = evalPoly(cc, y5);
                        const T d5v = evalPoly(dc, y5);
                        const T e5v = evalPoly(ec, y5);
                        for (const auto& c5 : cands[5]) {
                            if (std::abs(c5[0] - b5) > tolOf(c5[0], b5)) continue;
                            if (std::abs(c5[1] - c5v) > tolOf(c5[1], c5v)) continue;
                            if (std::abs(c5[2] - d5v) > tolOf(c5[2], d5v)) continue;
                            if (std::abs(c5[3] - e5v) > tolOf(c5[3], e5v)) continue;
                            const std::vector<T> fc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5},
                                                                        {c0[4], c1[4], c2[4], c3[4], c4[4], c5[4]});
                            if (fc.size() > 6) continue;
                            const T b6 = c0[0] + slope * (y6 - y0);
                            const T c6v = evalPoly(cc, y6);
                            const T d6v = evalPoly(dc, y6);
                            const T e6v = evalPoly(ec, y6);
                            const T f6v = evalPoly(fc, y6);
                            for (const auto& c6 : cands[6]) {
                                if (std::abs(c6[0] - b6) > tolOf(c6[0], b6)) continue;
                                if (std::abs(c6[1] - c6v) > tolOf(c6[1], c6v)) continue;
                                if (std::abs(c6[2] - d6v) > tolOf(c6[2], d6v)) continue;
                                if (std::abs(c6[3] - e6v) > tolOf(c6[3], e6v)) continue;
                                if (std::abs(c6[4] - f6v) > tolOf(c6[4], f6v)) continue;
                                const std::vector<T> gc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6},
                                                                            {c0[5], c1[5], c2[5], c3[5], c4[5], c5[5], c6[5]});
                                if (gc.size() > 7) continue;
                                const T b7 = c0[0] + slope * (y7 - y0);
                                const T c7v = evalPoly(cc, y7);
                                const T d7v = evalPoly(dc, y7);
                                const T e7v = evalPoly(ec, y7);
                                const T f7v = evalPoly(fc, y7);
                                const T g7v = evalPoly(gc, y7);
                                for (const auto& c7 : cands[7]) {
                                    if (std::abs(c7[0] - b7) > tolOf(c7[0], b7)) continue;
                                    if (std::abs(c7[1] - c7v) > tolOf(c7[1], c7v)) continue;
                                    if (std::abs(c7[2] - d7v) > tolOf(c7[2], d7v)) continue;
                                    if (std::abs(c7[3] - e7v) > tolOf(c7[3], e7v)) continue;
                                    if (std::abs(c7[4] - f7v) > tolOf(c7[4], f7v)) continue;
                                    if (std::abs(c7[5] - g7v) > tolOf(c7[5], g7v)) continue;
                                    const std::vector<T> hc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7},
                                                                                {c0[6], c1[6], c2[6], c3[6], c4[6], c5[6], c6[6], c7[6]});
                                    if (hc.size() > 8) continue;
                                    const T b8 = c0[0] + slope * (y8 - y0);
                                    const T c8v = evalPoly(cc, y8);
                                    const T d8v = evalPoly(dc, y8);
                                    const T e8v = evalPoly(ec, y8);
                                    const T f8v = evalPoly(fc, y8);
                                    const T g8v = evalPoly(gc, y8);
                                    const T h8v = evalPoly(hc, y8);
                                    bool match = false;
                                    for (const auto& c8 : cands[8]) {
                                        if (std::abs(c8[0] - b8) > tolOf(c8[0], b8)) continue;
                                        if (std::abs(c8[1] - c8v) > tolOf(c8[1], c8v)) continue;
                                        if (std::abs(c8[2] - d8v) > tolOf(c8[2], d8v)) continue;
                                        if (std::abs(c8[3] - e8v) > tolOf(c8[3], e8v)) continue;
                                        if (std::abs(c8[4] - f8v) > tolOf(c8[4], f8v)) continue;
                                        if (std::abs(c8[5] - g8v) > tolOf(c8[5], g8v)) continue;
                                        if (std::abs(c8[6] - h8v) > tolOf(c8[6], h8v)) continue;
                                        match = true; break;
                                    }
                                    if (!match) continue;
                                    std::vector<std::vector<T>> q(8, std::vector<T>(8, T(0)));
                                    q[7][0] = T(1);
                                    q[6][0] = c0[0] - slope * y0;  // b(0)
                                    q[6][1] = slope;               // b(y) = b0 + slope*y
                                    if (!cc.empty()) q[5][0] = cc[0];
                                    if (cc.size() > 1) q[5][1] = cc[1];
                                    if (cc.size() > 2) q[5][2] = cc[2];
                                    if (!dc.empty()) q[4][0] = dc[0];
                                    if (dc.size() > 1) q[4][1] = dc[1];
                                    if (dc.size() > 2) q[4][2] = dc[2];
                                    if (dc.size() > 3) q[4][3] = dc[3];
                                    if (!ec.empty()) q[3][0] = ec[0];
                                    if (ec.size() > 1) q[3][1] = ec[1];
                                    if (ec.size() > 2) q[3][2] = ec[2];
                                    if (ec.size() > 3) q[3][3] = ec[3];
                                    if (ec.size() > 4) q[3][4] = ec[4];
                                    if (!fc.empty()) q[2][0] = fc[0];
                                    if (fc.size() > 1) q[2][1] = fc[1];
                                    if (fc.size() > 2) q[2][2] = fc[2];
                                    if (fc.size() > 3) q[2][3] = fc[3];
                                    if (fc.size() > 4) q[2][4] = fc[4];
                                    if (fc.size() > 5) q[2][5] = fc[5];
                                    if (!gc.empty()) q[1][0] = gc[0];
                                    if (gc.size() > 1) q[1][1] = gc[1];
                                    if (gc.size() > 2) q[1][2] = gc[2];
                                    if (gc.size() > 3) q[1][3] = gc[3];
                                    if (gc.size() > 4) q[1][4] = gc[4];
                                    if (gc.size() > 5) q[1][5] = gc[5];
                                    if (gc.size() > 6) q[1][6] = gc[6];
                                    if (!hc.empty()) q[0][0] = hc[0];
                                    if (hc.size() > 1) q[0][1] = hc[1];
                                    if (hc.size() > 2) q[0][2] = hc[2];
                                    if (hc.size() > 3) q[0][3] = hc[3];
                                    if (hc.size() > 4) q[0][4] = hc[4];
                                    if (hc.size() > 5) q[0][5] = hc[5];
                                    if (hc.size() > 6) q[0][6] = hc[6];
                                    if (hc.size() > 7) q[0][7] = hc[7];
                                    {   // zeroes the interpolation noise (~1e-16): a
                                        // spurious coefficient of 1e-16 in x^7 would change the
                                        // degree of Q and break the exact division.
                                        T mx = T(0);
                                        for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                                        const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (part 66) cap 0,5: without it, mx >= 1e12 => tol >= 1 and the monic 1 (and any genuine coef. <= tol) was zeroed
                                        for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                                    }
                                    ptrim2T<T>(q);
                                    std::vector<std::vector<T>> Qq, Rr;
                                    if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                                    // (part 65) Same scale cap as the divExact of part 64:
                                    // the gate 1e-9*scR (= 1e13 for C=1e11) accepted the first
                                    // spurious chain (Q[0][0] = 3,3e11, remainder 2,0e12) and
                                    // returned it as a factor; the divExact of factorSeptic2T
                                    // (cap 1e-13*pnorm = 1e9) rejected it and the loop broke
                                    // without trying the true chain (which passes all the
                                    // gates; genuine remainder ~2e6 << 1e9). With the cap, the
                                    // spurious ones are rejected here and the search continues.
                                    if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;
                                    if (Qq.empty()) continue;
                                    Q = std::move(q);
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
    return false;
}
// A septic factor of R, monic in x or in y (via transposition).
template <typename T> inline bool Engine::septicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                     std::vector<std::vector<T>>& Q) {
    if (septicFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!septicFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Factors a polynomial in x, y with septic factors (part 24):
// extracts the septics one by one (with multiplicity), splitting a
// reducible septic into its factors (linear x sextic, quintic x
// quadratic, quartic x cubic, or linears/quadratics) so as not to
// count L*Q or Q1*Q2 as a single factor; the remainder follows the same
// treatment as factorSextic2T (univariate / linear / quadratic /
// cubic / quartic / quintic / sextic / degree <= 3 as a single
// irreducible factor; degree >= 4 without factorization returns false). Returns the
// scalar lc and the factors.
template <typename T> inline bool Engine::factorSeptic2T(const std::vector<std::vector<T>>& c,
                                                 T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (part 62) Absolute cap at the split gate: with large C the
        // relative gate tolRel*pnorm(A) accepts structural remainder O(1)
        // (the y^n term, which the y=0 slice does not see) — spurious remainder 1,0
        // vs genuine <= 0,052 (part 61). In the lower-degree functions
        // the cap also applies in the no-split case: the decic/undecic tail
        // calls factorQuad2T(R) and the no-split divExact accepts the same
        // structural remainder (decic C=1e10 still gave 5). In nonic/decic/
        // undecic the no-split case follows 1e-9*pnorm (part 44: remainder 1,007).
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        // (part 64) Cap in scale, not absolute: the genuine divExact remainder
        // no-split is DK/interpolation noise ~2e-16*pnorm(A) (measured: 2 at C=1e8,
        // 128 at C=1e9, 16384 at C=1e10 in the 7x6 product, pnorm(A)=C^2) — the 0,5 cap
        // absolute rejected the right factor when 1e-16*C^2 > 0,5. The 0,5 floor
        // still holds while 1e-13*pnorm(A) < 0,5, i.e. pnorm(A) < 5e12:
        // the structural spurious remainder (y^n term, pnorm 1,0, part 61/62) is still
        // rejected in sums up to C=5e12 — far beyond where the chains reach
        // (C=1e12 already fails) — and in a product the spurious remainder is O(C), accepted only if
        // C > 1e13. Coefficient 1e-13: ~500x above the measured genuine noise.
        tolDiv = std::min(tolDiv, std::max(T(0.5), T(1e-13) * std::max(T(1), pnorm2T<T>(A))));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!septicFactorOnce2T<T>(R, Q)) break;
        // Q reducible? Split it into its factors (otherwise the count
        // comes out wrong: L*Q or Q1*Q2 would count as a single factor).
        using SplitFn = bool (*)(const std::vector<std::vector<T>>&, T&,
                                std::vector<std::vector<std::vector<T>>>&);
        const SplitFn splits[6] = {&factorLin2T<T>, &factorQuad2T<T>, &factorCubic2T<T>, &factorQuartic2T<T>, &factorQuintic2T<T>, &factorSextic2T<T>};
        bool split = false;
        for (SplitFn sf : splits) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (!sf(Q, qlc, qfac) || qfac.size() < 2) continue;
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, T(5e-10))) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
                break;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorCubic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuartic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuintic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSextic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
template <typename T> inline bool Engine::octicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                 std::vector<std::array<T, 8>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<T> lin;                // c0 of each linear (x + c0)
    std::vector<std::pair<T, T>> qu;   // (p, q) of each quadratic x^2 + p*x + q
    std::vector<std::array<T, 3>> cu;  // (c2, c1, c0) of each cubic x^3 + c2*x^2 + c1*x + c0
    std::vector<std::array<T, 4>> qa;  // (c3, c2, c1, c0) of each quartic
    std::vector<std::array<T, 5>> qi;  // (c4, c3, c2, c1, c0) of each quintic
    std::vector<std::array<T, 6>> sx;  // (c5, c4, c3, c2, c1, c0) of each sextic
    std::vector<std::array<T, 7>> sp;  // (c6, c5, c4, c3, c2, c1, c0) of each septic
    for (const auto& f : fac) {
        if (f.size() == 9) { const T s = f[8]; out.push_back({f[7] / s, f[6] / s, f[5] / s, f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 8) { const T s = f[7]; sp.push_back({f[6] / s, f[5] / s, f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 7) { const T s = f[6]; sx.push_back({f[5] / s, f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 6) { const T s = f[5]; qi.push_back({f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 5) { const T s = f[4]; qa.push_back({f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 4) { const T s = f[3]; cu.push_back({f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 3) { const T s = f[2]; qu.emplace_back(f[1] / s, f[0] / s); }
        else if (f.size() == 2) lin.push_back(f[0] / f[1]);
    }
    auto emit = [&](const std::vector<std::vector<T>>& fs) {
        std::vector<T> p{T(1)};
        for (const auto& f : fs) p = pmul(p, f);
        if (p.size() != 9) return;
        out.push_back({p[7], p[6], p[5], p[4], p[3], p[2], p[1], p[0]});
    };
    auto linF = [&](T l) { return std::vector<T>{l, T(1)}; };
    auto quF = [&](const std::pair<T, T>& pq) { return std::vector<T>{pq.second, pq.first, T(1)}; };
    auto cuF = [&](const std::array<T, 3>& c) { return std::vector<T>{c[2], c[1], c[0], T(1)}; };
    auto qaF = [&](const std::array<T, 4>& q) { return std::vector<T>{q[3], q[2], q[1], q[0], T(1)}; };
    auto qiF = [&](const std::array<T, 5>& q) { return std::vector<T>{q[4], q[3], q[2], q[1], q[0], T(1)}; };
    auto sxF = [&](const std::array<T, 6>& s) { return std::vector<T>{s[5], s[4], s[3], s[2], s[1], s[0], T(1)}; };
    auto spF = [&](const std::array<T, 7>& s) { return std::vector<T>{s[6], s[5], s[4], s[3], s[2], s[1], s[0], T(1)}; };
    // dead cases: septic x linear, sextic x quadratic,
    // sextic x 2 linears, quintic x cubic, quintic x
    // quadratic x linear, quintic x 3 linears, quartic x
    // quartic, quartic x cubic x linear, quartic x quadratic
    // x 2 linears, quartic x 4 linears, cubic x cubic x
    // quadratic, cubic x cubic x 2 linears, cubic x quadratic
    // x 3 linears, cubic x 5 linears.
    for (const auto& s : sp)
        for (const T& l : lin) emit({spF(s), linF(l)});
    for (const auto& s : sx)
        for (const auto& pq : qu) emit({sxF(s), quF(pq)});
    for (const auto& s : sx)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                emit({sxF(s), linF(lin[i]), linF(lin[j])});
    for (const auto& q : qi)
        for (const auto& c : cu) emit({qiF(q), cuF(c)});
    for (const auto& q : qi)
        for (const auto& pq : qu)
            for (const T& l : lin) emit({qiF(q), quF(pq), linF(l)});
    for (const auto& q : qi)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    emit({qiF(q), linF(lin[i]), linF(lin[j]), linF(lin[k])});
    for (std::size_t i = 0; i < qa.size(); ++i)
        for (std::size_t j = i + 1; j < qa.size(); ++j)
            emit({qaF(qa[i]), qaF(qa[j])});
    for (const auto& q : qa)
        for (const auto& c : cu)
            for (const T& l : lin) emit({qaF(q), cuF(c), linF(l)});
    for (const auto& q : qa)
        for (const auto& pq : qu)
            for (std::size_t i = 0; i < lin.size(); ++i)
                for (std::size_t j = i + 1; j < lin.size(); ++j)
                    emit({qaF(q), quF(pq), linF(lin[i]), linF(lin[j])});
    for (const auto& q : qa)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    for (std::size_t m = k + 1; m < lin.size(); ++m)
                        emit({qaF(q), linF(lin[i]), linF(lin[j]), linF(lin[k]), linF(lin[m])});
    for (std::size_t i = 0; i < cu.size(); ++i)
        for (std::size_t j = i + 1; j < cu.size(); ++j)
            for (const auto& pq : qu) emit({cuF(cu[i]), cuF(cu[j]), quF(pq)});
    for (std::size_t i = 0; i < cu.size(); ++i)
        for (std::size_t j = i + 1; j < cu.size(); ++j)
            for (std::size_t k = 0; k < lin.size(); ++k)
                for (std::size_t m = k + 1; m < lin.size(); ++m)
                    emit({cuF(cu[i]), cuF(cu[j]), linF(lin[k]), linF(lin[m])});
    for (const auto& c : cu)
        for (const auto& pq : qu)
            for (std::size_t i = 0; i < lin.size(); ++i)
                for (std::size_t j = i + 1; j < lin.size(); ++j)
                    for (std::size_t k = j + 1; k < lin.size(); ++k)
                        emit({cuF(c), quF(pq), linF(lin[i]), linF(lin[j]), linF(lin[k])});
    for (const auto& c : cu)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    for (std::size_t m = k + 1; m < lin.size(); ++m)
                        for (std::size_t n = m + 1; n < lin.size(); ++n)
                            emit({cuF(c), linF(lin[i]), linF(lin[j]), linF(lin[k]), linF(lin[m]), linF(lin[n])});
    // live partitions: 2 linears x 3 quadratics, 4 linears x
    // 2 quadratics, 6 linears x 1 quadratic, 8 linears,
    // 4 quadratics.
    for (std::size_t i = 0; i < qu.size(); ++i)
        for (std::size_t j = i + 1; j < qu.size(); ++j)
            for (std::size_t k = j + 1; k < qu.size(); ++k)
                for (std::size_t m = k + 1; m < qu.size(); ++m)
                    emit({quF(qu[i]), quF(qu[j]), quF(qu[k]), quF(qu[m])});
    for (std::size_t i = 0; i < qu.size(); ++i)
        for (std::size_t j = i + 1; j < qu.size(); ++j)
            for (std::size_t k = j + 1; k < qu.size(); ++k)
                for (std::size_t a = 0; a < lin.size(); ++a)
                    for (std::size_t b = a + 1; b < lin.size(); ++b)
                        emit({quF(qu[i]), quF(qu[j]), quF(qu[k]), linF(lin[a]), linF(lin[b])});
    for (std::size_t i = 0; i < qu.size(); ++i)
        for (std::size_t j = i + 1; j < qu.size(); ++j)
            for (std::size_t a = 0; a < lin.size(); ++a)
                for (std::size_t b = a + 1; b < lin.size(); ++b)
                    for (std::size_t c = b + 1; c < lin.size(); ++c)
                        for (std::size_t d = c + 1; d < lin.size(); ++d)
                            emit({quF(qu[i]), quF(qu[j]), linF(lin[a]), linF(lin[b]), linF(lin[c]), linF(lin[d])});
    for (const auto& pq : qu)
        for (std::size_t a = 0; a < lin.size(); ++a)
            for (std::size_t b = a + 1; b < lin.size(); ++b)
                for (std::size_t c = b + 1; c < lin.size(); ++c)
                    for (std::size_t d = c + 1; d < lin.size(); ++d)
                        for (std::size_t e = d + 1; e < lin.size(); ++e)
                            for (std::size_t f = e + 1; f < lin.size(); ++f)
                                emit({quF(pq), linF(lin[a]), linF(lin[b]), linF(lin[c]), linF(lin[d]), linF(lin[e]), linF(lin[f])});
    for (std::size_t a = 0; a < lin.size(); ++a)
        for (std::size_t b = a + 1; b < lin.size(); ++b)
            for (std::size_t c = b + 1; c < lin.size(); ++c)
                for (std::size_t d = c + 1; d < lin.size(); ++d)
                    for (std::size_t e = d + 1; e < lin.size(); ++e)
                        for (std::size_t f = e + 1; f < lin.size(); ++f)
                            for (std::size_t g = f + 1; g < lin.size(); ++g)
                                for (std::size_t h = g + 1; h < lin.size(); ++h)
                                    emit({linF(lin[a]), linF(lin[b]), linF(lin[c]), linF(lin[d]), linF(lin[e]), linF(lin[f]), linF(lin[g]), linF(lin[h])});
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 8>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            const T sc = std::max(T(1), std::max(std::abs(u.back()[0]),
                                 std::max(std::abs(u.back()[1]),
                                 std::max(std::abs(u.back()[2]),
                                 std::max(std::abs(u.back()[3]),
                                 std::max(std::abs(u.back()[4]),
                                 std::max(std::abs(u.back()[5]),
                                 std::max(std::abs(u.back()[6]), std::abs(u.back()[7])))))))));
            if (std::abs(pr[0] - u.back()[0]) <= tol * sc &&
                std::abs(pr[1] - u.back()[1]) <= tol * sc &&
                std::abs(pr[2] - u.back()[2]) <= tol * sc &&
                std::abs(pr[3] - u.back()[3]) <= tol * sc &&
                std::abs(pr[4] - u.back()[4]) <= tol * sc &&
                std::abs(pr[5] - u.back()[5]) <= tol * sc &&
                std::abs(pr[6] - u.back()[6]) <= tol * sc &&
                std::abs(pr[7] - u.back()[7]) <= tol * sc) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
// A monic-in-x octic factor of R, or false. Uses the first 10
// good probes: b(y) linear from 2 points (checks at 3rd..10th), c(y)
// quadratic from 3 points (checks at 4th..10th), d(y) cubic from 4
// points (checks at 5th..10th), e(y) quartic from 5 points (checks
// at 6th..10th), f(y) quintic from 6 points (checks at 7th..10th),
// g(y) sextic from 7 points (checks at 8th..10th), h(y) septic
// from 8 points (checks at 9th and 10th), i(y) octic from 9 points
// (checks at 10th); the candidate is confirmed by exact division of R.
template <typename T> inline bool Engine::octicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                     std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 8 || tot > 16 || degX < 8) return false;
    const T yv[14] = {T(0), T(1), T(-1), T(2), T(-2), T(3), T(-3), T(0.5),
                      T(-0.5), T(1.5), T(2.5), T(4), T(-4), T(0.25)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 8>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 8>> cc;
        if (!octicCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 10) break;
    }
    if (ys.size() < 10) return false;
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3], y4 = ys[4], y5 = ys[5], y6 = ys[6], y7 = ys[7], y8 = ys[8], y9 = ys[9];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (part 40) Tolerance relative to the scale of R: the small
    // coefficients of the candidate (b..g ~ 0 of x^n+y^n+c) carry noise
    // ~1e-11 * scale from the DK roots at the probe with nearly
    // coincident roots (y0=-1, gap ~2e-7), amplified ~15-200x by
    // interpolation — above the old absolute 1e-6, which pruned the
    // true chain. 1e-9 * scR covers the noise with margin and stays
    // well below the gap (>= 1) between distinct candidates; the
    // exact division (1e-9 * scR on the remainder) remains the gate.
    // (part 63) Cap 5 on the 1e-9*scR term: in a product scR ~ C^2
    // (1e16 for C=1e8) and the term became 1e7, above the scale of the
    // candidates (~3e6) — the chain gates passed everything and the
    // nested search exploded (quintic 15^7 in the 7x6 product, hang
    // >40 s). The 5e-2 cap from part 59 does not work here: DK noise
    // at the near-coincident root probes shifts the true chain
    // by ~0,5 (C=1e8) and 5e-2 pruned it (sextic/septic
    // false); with 5 the case closes and pruning stays strong (gaps between
    // distinct candidates >> 5).
    auto tolOf = [&](T a, T b) { return std::max(T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), std::min(T(1e-9) * scR, T(5))); };
    auto evalPoly = [](const std::vector<T>& cf, T y) {
        T v = T(0);
        for (std::size_t i = cf.size(); i-- > 0;) v = v * y + cf[i];
        return v;
    };
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1[0] - c0[0]) / (y1 - y0);
                const T b2 = c0[0] + slope * (y2 - y0);
                if (std::abs(b2 - c2[0]) > tolOf(c0[0], c2[0])) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0[1], c1[1], c2[1]});
                if (cc.size() > 3) continue;
                const T b3 = c0[0] + slope * (y3 - y0);
                const T c3v = evalPoly(cc, y3);
                for (const auto& c3 : cands[3]) {
                    if (std::abs(c3[0] - b3) > tolOf(c3[0], b3)) continue;
                    if (std::abs(c3[1] - c3v) > tolOf(c3[1], c3v)) continue;
                    const std::vector<T> dc = interpNewtonT<T>({y0, y1, y2, y3}, {c0[2], c1[2], c2[2], c3[2]});
                    if (dc.size() > 4) continue;
                    const T b4 = c0[0] + slope * (y4 - y0);
                    const T c4v = evalPoly(cc, y4);
                    const T d4v = evalPoly(dc, y4);
                    for (const auto& c4 : cands[4]) {
                        if (std::abs(c4[0] - b4) > tolOf(c4[0], b4)) continue;
                        if (std::abs(c4[1] - c4v) > tolOf(c4[1], c4v)) continue;
                        if (std::abs(c4[2] - d4v) > tolOf(c4[2], d4v)) continue;
                        const std::vector<T> ec = interpNewtonT<T>({y0, y1, y2, y3, y4},
                                                                    {c0[3], c1[3], c2[3], c3[3], c4[3]});
                        if (ec.size() > 5) continue;
                        const T b5 = c0[0] + slope * (y5 - y0);
                        const T c5v = evalPoly(cc, y5);
                        const T d5v = evalPoly(dc, y5);
                        const T e5v = evalPoly(ec, y5);
                        for (const auto& c5 : cands[5]) {
                            if (std::abs(c5[0] - b5) > tolOf(c5[0], b5)) continue;
                            if (std::abs(c5[1] - c5v) > tolOf(c5[1], c5v)) continue;
                            if (std::abs(c5[2] - d5v) > tolOf(c5[2], d5v)) continue;
                            if (std::abs(c5[3] - e5v) > tolOf(c5[3], e5v)) continue;
                            const std::vector<T> fc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5},
                                                                        {c0[4], c1[4], c2[4], c3[4], c4[4], c5[4]});
                            if (fc.size() > 6) continue;
                            const T b6 = c0[0] + slope * (y6 - y0);
                            const T c6v = evalPoly(cc, y6);
                            const T d6v = evalPoly(dc, y6);
                            const T e6v = evalPoly(ec, y6);
                            const T f6v = evalPoly(fc, y6);
                            for (const auto& c6 : cands[6]) {
                                if (std::abs(c6[0] - b6) > tolOf(c6[0], b6)) continue;
                                if (std::abs(c6[1] - c6v) > tolOf(c6[1], c6v)) continue;
                                if (std::abs(c6[2] - d6v) > tolOf(c6[2], d6v)) continue;
                                if (std::abs(c6[3] - e6v) > tolOf(c6[3], e6v)) continue;
                                if (std::abs(c6[4] - f6v) > tolOf(c6[4], f6v)) continue;
                                const std::vector<T> gc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6},
                                                                            {c0[5], c1[5], c2[5], c3[5], c4[5], c5[5], c6[5]});
                                if (gc.size() > 7) continue;
                                const T b7 = c0[0] + slope * (y7 - y0);
                                const T c7v = evalPoly(cc, y7);
                                const T d7v = evalPoly(dc, y7);
                                const T e7v = evalPoly(ec, y7);
                                const T f7v = evalPoly(fc, y7);
                                const T g7v = evalPoly(gc, y7);
                                for (const auto& c7 : cands[7]) {
                                    if (std::abs(c7[0] - b7) > tolOf(c7[0], b7)) continue;
                                    if (std::abs(c7[1] - c7v) > tolOf(c7[1], c7v)) continue;
                                    if (std::abs(c7[2] - d7v) > tolOf(c7[2], d7v)) continue;
                                    if (std::abs(c7[3] - e7v) > tolOf(c7[3], e7v)) continue;
                                    if (std::abs(c7[4] - f7v) > tolOf(c7[4], f7v)) continue;
                                    if (std::abs(c7[5] - g7v) > tolOf(c7[5], g7v)) continue;
                                    const std::vector<T> hc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7},
                                                                                {c0[6], c1[6], c2[6], c3[6], c4[6], c5[6], c6[6], c7[6]});
                                    if (hc.size() > 8) continue;
                                    const T b8 = c0[0] + slope * (y8 - y0);
                                    const T c8v = evalPoly(cc, y8);
                                    const T d8v = evalPoly(dc, y8);
                                    const T e8v = evalPoly(ec, y8);
                                    const T f8v = evalPoly(fc, y8);
                                    const T g8v = evalPoly(gc, y8);
                                    const T h8v = evalPoly(hc, y8);
                                    for (const auto& c8 : cands[8]) {
                                        if (std::abs(c8[0] - b8) > tolOf(c8[0], b8)) continue;
                                        if (std::abs(c8[1] - c8v) > tolOf(c8[1], c8v)) continue;
                                        if (std::abs(c8[2] - d8v) > tolOf(c8[2], d8v)) continue;
                                        if (std::abs(c8[3] - e8v) > tolOf(c8[3], e8v)) continue;
                                        if (std::abs(c8[4] - f8v) > tolOf(c8[4], f8v)) continue;
                                        if (std::abs(c8[5] - g8v) > tolOf(c8[5], g8v)) continue;
                                        if (std::abs(c8[6] - h8v) > tolOf(c8[6], h8v)) continue;
                                        const std::vector<T> ic = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7, y8},
                                                                                    {c0[7], c1[7], c2[7], c3[7], c4[7], c5[7], c6[7], c7[7], c8[7]});
                                        if (ic.size() > 9) continue;
                                        const T b9 = c0[0] + slope * (y9 - y0);
                                        const T c9v = evalPoly(cc, y9);
                                        const T d9v = evalPoly(dc, y9);
                                        const T e9v = evalPoly(ec, y9);
                                        const T f9v = evalPoly(fc, y9);
                                        const T g9v = evalPoly(gc, y9);
                                        const T h9v = evalPoly(hc, y9);
                                        const T i9v = evalPoly(ic, y9);
                                        bool match = false;
                                        for (const auto& c9 : cands[9]) {
                                            if (std::abs(c9[0] - b9) > tolOf(c9[0], b9)) continue;
                                            if (std::abs(c9[1] - c9v) > tolOf(c9[1], c9v)) continue;
                                            if (std::abs(c9[2] - d9v) > tolOf(c9[2], d9v)) continue;
                                            if (std::abs(c9[3] - e9v) > tolOf(c9[3], e9v)) continue;
                                            if (std::abs(c9[4] - f9v) > tolOf(c9[4], f9v)) continue;
                                            if (std::abs(c9[5] - g9v) > tolOf(c9[5], g9v)) continue;
                                            if (std::abs(c9[6] - h9v) > tolOf(c9[6], h9v)) continue;
                                            if (std::abs(c9[7] - i9v) > tolOf(c9[7], i9v)) continue;
                                            match = true; break;
                                        }
                                        if (!match) continue;
                                        std::vector<std::vector<T>> q(9, std::vector<T>(9, T(0)));
                                        q[8][0] = T(1);
                                        q[7][0] = c0[0] - slope * y0;  // b(0)
                                        q[7][1] = slope;               // b(y) = b0 + slope*y
                                        if (!cc.empty()) q[6][0] = cc[0];
                                        if (cc.size() > 1) q[6][1] = cc[1];
                                        if (cc.size() > 2) q[6][2] = cc[2];
                                        if (!dc.empty()) q[5][0] = dc[0];
                                        if (dc.size() > 1) q[5][1] = dc[1];
                                        if (dc.size() > 2) q[5][2] = dc[2];
                                        if (dc.size() > 3) q[5][3] = dc[3];
                                        if (!ec.empty()) q[4][0] = ec[0];
                                        if (ec.size() > 1) q[4][1] = ec[1];
                                        if (ec.size() > 2) q[4][2] = ec[2];
                                        if (ec.size() > 3) q[4][3] = ec[3];
                                        if (ec.size() > 4) q[4][4] = ec[4];
                                        if (!fc.empty()) q[3][0] = fc[0];
                                        if (fc.size() > 1) q[3][1] = fc[1];
                                        if (fc.size() > 2) q[3][2] = fc[2];
                                        if (fc.size() > 3) q[3][3] = fc[3];
                                        if (fc.size() > 4) q[3][4] = fc[4];
                                        if (fc.size() > 5) q[3][5] = fc[5];
                                        if (!gc.empty()) q[2][0] = gc[0];
                                        if (gc.size() > 1) q[2][1] = gc[1];
                                        if (gc.size() > 2) q[2][2] = gc[2];
                                        if (gc.size() > 3) q[2][3] = gc[3];
                                        if (gc.size() > 4) q[2][4] = gc[4];
                                        if (gc.size() > 5) q[2][5] = gc[5];
                                        if (gc.size() > 6) q[2][6] = gc[6];
                                        if (!hc.empty()) q[1][0] = hc[0];
                                        if (hc.size() > 1) q[1][1] = hc[1];
                                        if (hc.size() > 2) q[1][2] = hc[2];
                                        if (hc.size() > 3) q[1][3] = hc[3];
                                        if (hc.size() > 4) q[1][4] = hc[4];
                                        if (hc.size() > 5) q[1][5] = hc[5];
                                        if (hc.size() > 6) q[1][6] = hc[6];
                                        if (hc.size() > 7) q[1][7] = hc[7];
                                        if (!ic.empty()) q[0][0] = ic[0];
                                        if (ic.size() > 1) q[0][1] = ic[1];
                                        if (ic.size() > 2) q[0][2] = ic[2];
                                        if (ic.size() > 3) q[0][3] = ic[3];
                                        if (ic.size() > 4) q[0][4] = ic[4];
                                        if (ic.size() > 5) q[0][5] = ic[5];
                                        if (ic.size() > 6) q[0][6] = ic[6];
                                        if (ic.size() > 7) q[0][7] = ic[7];
                                        if (ic.size() > 8) q[0][8] = ic[8];
                                        {   // zeroes the interpolation noise (~1e-16): a
                                            // spurious coefficient of 1e-16 in x^8 would change the
                                            // degree of Q and break the exact division.
                                            T mx = T(0);
                                            for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                                            const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (part 66) cap 0,5: without it, mx >= 1e12 => tol >= 1 and the monic 1 (and any genuine coef. <= tol) was zeroed
                                            for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                                        }
                                        ptrim2T<T>(q);
                                        std::vector<std::vector<T>> Qq, Rr;
                                        if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                                        if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;  // (part 67) cap on scale: see septic (part 65)
                                        if (Qq.empty()) continue;
                                        Q = std::move(q);
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
    return false;
}
// An octic factor of R, monic in x or in y (via transposition).
template <typename T> inline bool Engine::octicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                    std::vector<std::vector<T>>& Q) {
    if (octicFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!octicFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Factors a polynomial in x, y with octic factors (part 27):
// extracts the octics one by one (with multiplicity), splitting a
// reducible octic into its factors (septic x linear, sextic x
// quadratic, quintic x cubic, quartic x quartic, or
// linears/quadratics) so as not to count L*Q or Q1*Q2 as a single
// factor; the remainder follows the same treatment as factorSeptic2T
// (univariate / linear / quadratic / cubic / quartic / quintic
// / sextic / septic / degree <= 3 as a single irreducible factor;
// degree >= 4 with no factorization returns false). Returns the scalar lc and
// the factors.
template <typename T> inline bool Engine::factorOctic2T(const std::vector<std::vector<T>>& c,
                                                T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (part 62) Absolute cap at the split gate: with large C the
        // relative gate tolRel*pnorm(A) accepts structural remainder O(1)
        // (the y^n term, which the y=0 slice does not see) — spurious remainder 1,0
        // vs genuine <= 0,052 (part 61). In lower-degree functions
        // the cap also applies in the no-split case: the decic/undecic tail
        // calls factorQuad2T(R) and the no-split divExact accepts the same
        // structural remainder (decic C=1e10 still gave 5). In nonic/decic/
        // undecic the no-split stays 1e-9*pnorm (part 44: remainder 1,007).
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        // (part 64) Cap on scale, not absolute: the genuine divExact remainder
        // without split is DK/interpolation noise ~2e-16*pnorm(A) (measured: 2 at C=1e8,
        // 128 at C=1e9, 16384 at C=1e10 in the 7x6 product, pnorm(A)=C^2) — the 0,5
        // absolute cap rejected the right factor when 1e-16*C^2 > 0,5. The 0,5 floor
        // still applies while 1e-13*pnorm(A) < 0,5, i.e. pnorm(A) < 5e12:
        // the structural spurious remainder (y^n term, pnorm 1,0, part 61/62) stays
        // rejected in sums up to C=5e12 — far beyond where the chains reach
        // (C=1e12 already fails) — and in a product the spurious remainder is O(C), accepted only if
        // C > 1e13. Coefficient 1e-13: ~500x above the measured genuine noise.
        tolDiv = std::min(tolDiv, std::max(T(0.5), T(1e-13) * std::max(T(1), pnorm2T<T>(A))));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!octicFactorOnce2T<T>(R, Q)) break;
        // Q reducible? Split it into its factors (otherwise the count
        // comes out wrong: L*Q or Q1*Q2 would count as a single factor).
        using SplitFn = bool (*)(const std::vector<std::vector<T>>&, T&,
                                std::vector<std::vector<std::vector<T>>>&);
        const SplitFn splits[7] = {&factorLin2T<T>, &factorQuad2T<T>, &factorCubic2T<T>, &factorQuartic2T<T>, &factorQuintic2T<T>, &factorSextic2T<T>, &factorSeptic2T<T>};
        bool split = false;
        for (SplitFn sf : splits) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (!sf(Q, qlc, qfac) || qfac.size() < 2) continue;
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, T(5e-10))) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
                break;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorCubic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuartic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuintic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSextic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSeptic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// Candidates for a monic nonic factor in x of P(x, y0), as the
// coefficients {b, c, d, e, f, g, h, i, j} of x^8..x^0 (part 29):
// at y = y0, Q(x, y0) is a monic nonic factor of P(x, y0), and
// factorPolyT returns the irreducible factors of P(x, y0) — each
// candidate is a product of a subset of them whose degrees sum
// to 9. They are exactly the 30 partitions of 9 (9; 8+1; 7+2,
// 7+1+1; 6+3, 6+2+1, 6+1+1+1; 5+4, 5+3+1, 5+2+2, 5+2+1+1,
// 5+1+1+1+1; 4+4+1, 4+3+2, 4+3+1+1, 4+2+2+1, 4+2+1+1+1,
// 4+1+1+1+1+1; 3+3+3, 3+3+2+1, 3+3+1+1+1, 3+2+2+2, 3+2+2+1+1,
// 3+2+1+1+1+1, 3+1+1+1+1+1+1; 2+2+2+2+1, 2+2+2+1+1+1,
// 2+2+1+1+1+1+1, 2+1+1+1+1+1+1+1, 1x9) that the lower-degree paths
// enumerate by hand (quartic..octic); here the enumeration is
// generic by DFS with pruning (factors sorted by increasing degree;
// sum > 9 does not proceed), because 30 hand-written nested loops would be
// prone to typing errors. The live partitions (only linears and
// quadratics) are 9 linears, 7 linears x 1 quadratic, 5
// linears x 2 quadratics, 3 linears x 3 quadratics and 1 linear
// x 4 quadratics; the others are the dead cases (irreducible factor
// of degree >= 3 in the subset).
template <typename T> inline bool Engine::nonicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                 std::vector<std::array<T, 9>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<std::vector<T>> fs;  // monic irreducible factors
    for (const auto& f : fac) {
        if (f.size() < 2 || f.size() > 10) return false;
        const T s = f.back();
        if (s == T(0)) return false;
        std::vector<T> g(f.size());
        for (std::size_t i = 0; i < f.size(); ++i) g[i] = f[i] / s;
        fs.push_back(std::move(g));
    }
    std::sort(fs.begin(), fs.end(), [](const std::vector<T>& a, const std::vector<T>& b) {
        if (a.size() != b.size()) return a.size() < b.size();
        return a < b;
    });
    auto emit = [&](const std::vector<std::vector<T>>& part) {
        std::vector<T> p{T(1)};
        for (const auto& f : part) p = pmul(p, f);
        if (p.size() != 10) return;
        out.push_back({p[8], p[7], p[6], p[5], p[4], p[3], p[2], p[1], p[0]});
    };
    std::vector<std::vector<T>> cur;
    auto dfs = [&](auto&& self, std::size_t idx, int sum) -> void {
        if (sum == 9) { emit(cur); return; }
        for (std::size_t i = idx; i < fs.size(); ++i) {
            const int d = static_cast<int>(fs[i].size()) - 1;
            if (sum + d > 9) break;  // increasing degrees: the rest only gets worse
            cur.push_back(fs[i]);
            self(self, i + 1, sum + d);
            cur.pop_back();
        }
    };
    dfs(dfs, 0, 0);
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 9>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            T sc = T(1);
            for (const T& v : u.back()) sc = std::max(sc, std::abs(v));
            bool dup = true;
            for (std::size_t k = 0; k < 9; ++k)
                if (std::abs(pr[k] - u.back()[k]) > tol * sc) { dup = false; break; }
            if (dup) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
template <typename T> inline bool Engine::decicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                 std::vector<std::array<T, 10>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<std::vector<T>> fs;  // monic irreducible factors
    for (const auto& f : fac) {
        if (f.size() < 2 || f.size() > 11) return false;
        const T s = f.back();
        if (s == T(0)) return false;
        std::vector<T> g(f.size());
        for (std::size_t i = 0; i < f.size(); ++i) g[i] = f[i] / s;
        fs.push_back(std::move(g));
    }
    std::sort(fs.begin(), fs.end(), [](const std::vector<T>& a, const std::vector<T>& b) {
        if (a.size() != b.size()) return a.size() < b.size();
        return a < b;
    });
    auto emit = [&](const std::vector<std::vector<T>>& part) {
        std::vector<T> p{T(1)};
        for (const auto& f : part) p = pmul(p, f);
        if (p.size() != 11) return;
        out.push_back({p[9], p[8], p[7], p[6], p[5], p[4], p[3], p[2], p[1], p[0]});
    };
    std::vector<std::vector<T>> cur;
    auto dfs = [&](auto&& self, std::size_t idx, int sum) -> void {
        if (sum == 10) { emit(cur); return; }
        for (std::size_t i = idx; i < fs.size(); ++i) {
            const int d = static_cast<int>(fs[i].size()) - 1;
            if (sum + d > 10) break;  // increasing degrees: the rest only gets worse
            cur.push_back(fs[i]);
            self(self, i + 1, sum + d);
            cur.pop_back();
        }
    };
    dfs(dfs, 0, 0);
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 10>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            T sc = T(1);
            for (const T& v : u.back()) sc = std::max(sc, std::abs(v));
            bool dup = true;
            for (std::size_t k = 0; k < 10; ++k)
                if (std::abs(pr[k] - u.back()[k]) > tol * sc) { dup = false; break; }
            if (dup) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
template <typename T> inline bool Engine::undecicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                 std::vector<std::array<T, 11>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<std::vector<T>> fs;  // monic irreducible factors
    for (const auto& f : fac) {
        if (f.size() < 2 || f.size() > 12) return false;
        const T s = f.back();
        if (s == T(0)) return false;
        std::vector<T> g(f.size());
        for (std::size_t i = 0; i < f.size(); ++i) g[i] = f[i] / s;
        fs.push_back(std::move(g));
    }
    std::sort(fs.begin(), fs.end(), [](const std::vector<T>& a, const std::vector<T>& b) {
        if (a.size() != b.size()) return a.size() < b.size();
        return a < b;
    });
    auto emit = [&](const std::vector<std::vector<T>>& part) {
        std::vector<T> p{T(1)};
        for (const auto& f : part) p = pmul(p, f);
        if (p.size() != 12) return;
        out.push_back({p[10], p[9], p[8], p[7], p[6], p[5], p[4], p[3], p[2], p[1], p[0]});
    };
    std::vector<std::vector<T>> cur;
    auto dfs = [&](auto&& self, std::size_t idx, int sum) -> void {
        if (sum == 11) { emit(cur); return; }
        for (std::size_t i = idx; i < fs.size(); ++i) {
            const int d = static_cast<int>(fs[i].size()) - 1;
            if (sum + d > 11) break;  // increasing degrees: the rest only gets worse
            cur.push_back(fs[i]);
            self(self, i + 1, sum + d);
            cur.pop_back();
        }
    };
    dfs(dfs, 0, 0);
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 11>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            T sc = T(1);
            for (const T& v : u.back()) sc = std::max(sc, std::abs(v));
            bool dup = true;
            for (std::size_t k = 0; k < 11; ++k)
                if (std::abs(pr[k] - u.back()[k]) > tol * sc) { dup = false; break; }
            if (dup) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
// A monic nonic factor in x of R, or false. Uses the first 11
// good probes: b(y) linear from 2 points (checked at 3rd..11th), c(y)
// quadratic from 3 points (checked at 4th..11th), d(y) cubic from 4
// points (checked at 5th..11th), e(y) quartic from 5 points (checked
// at 6th..11th), f(y) quintic from 6 points (checked at 7th..11th),
// g(y) sextic from 7 points (checked at 8th..11th), h(y) septic
// from 8 points (checked at 9th..11th), i(y) octic from 9 points
// (checked at 10th and 11th), j(y) nonic from 10 points (checked at
// 11th); the candidate is confirmed by exact division of R. Total-degree guard
// 18 (same per-variable cap as polyCoef3T): a
// nonic with a septic fits (9+7) and two nonics fit (9+9)
// since part 30 (polyCoef3T cap 16->18; 18->20 in part 49).
template <typename T> inline bool Engine::nonicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                     std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 9 || tot > 20 || degX < 9) return false;
    // Small probes first (|y| <= 2.5): at |y| >= 3 the two
    // root circles of (x^9+A)(x^9+B) are so close that
    // Durand-Kerner collapses them into a middle circle (at y=3
    // factorPolyT fails; at y=+-4 the two factors come out identical) and
    // the chain does not close — only the nonic path uses 11 probes and
    // reaches y=+-4, so only it changes list (part 30).
    const T yv[17] = {T(0), T(1), T(-1), T(2), T(-2), T(0.5), T(-0.5),
                      T(1.5), T(-1.5), T(2.5), T(-2.5), T(0.25), T(-0.25),
                      T(3), T(-3), T(4), T(-4)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 9>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 9>> cc;
        if (!nonicCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 11) break;
    }
    if (ys.size() < 11) return false;
    // (part 51) Scale by index for tolOf: largest |coefficient|
    // among all candidates from all probes, by index.
    std::vector<T> scIdx(9, T(0));
    for (const auto& cl : cands) for (const auto& cc : cl)
        for (int m = 0; m < 9; ++m) scIdx[static_cast<std::size_t>(m)] = std::max(scIdx[static_cast<std::size_t>(m)], std::abs(cc[static_cast<std::size_t>(m)]));
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3], y4 = ys[4], y5 = ys[5], y6 = ys[6], y7 = ys[7], y8 = ys[8], y9 = ys[9], y10 = ys[10];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (part 40) Tolerance relative to the scale of R: the small
    // coefficients of the candidate (b..g ~ 0 of x^n+y^n+c) carry noise
    // ~1e-11 * scale from the DK roots at the probe with nearly
    // coincident roots (y0=-1, gap ~2e-7), amplified ~15-200x by
    // interpolation — above the old absolute 1e-6, which pruned the
    // true chain. 1e-9 * scR covers the noise with margin and stays
    // well below the gap (>= 1) between distinct candidates; the
    // exact division (1e-9 * scR on the remainder) remains the gate.
    // (part 51) Tolerance by index: 1e-9*scR explodes when
    // pnorm(R) carries C^2 (e.g. C=1048577 -> scR~1e12 -> tol~1100,
    // above any variation of the coefficients between probes) and the
    // chain loses all pruning (tree 126^11, never ends). The right scale
    // for the noise of each coefficient is the magnitude of the candidates themselves
    // at that index (scIdx), not the norm of the product R.
    // (part 59) Hybrid term 1e-9*scR capped at 5e-2, same pattern as
    // part 284 in the decic: interpolation noise in the coefficient of
    // x (index 7, true value 0) grows with C — at C=1,1e8 the
    // Newton prediction at 9 points errs by 1,34e-6 against the 1e-6 floor
    // (at C=8e7 it errs by 8,2e-7 and passes by a thread) and the true chain
    // is pruned at level 9. The capped term covers the noise (~1e-16*C*100)
    // and the cap preserves pruning (gap >= 1 between distinct candidates);
    // exact division (1e-9*scR) remains the final gate.
    auto tolOf = [&](T a, T b, int m) { return std::max({T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), T(1e-7) * scIdx[static_cast<std::size_t>(m)], std::min(T(1e-9) * scR, T(5e-2))}); };
    auto evalPoly = [](const std::vector<T>& cf, T y) {
        T v = T(0);
        for (std::size_t i = cf.size(); i-- > 0;) v = v * y + cf[i];
        return v;
    };
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1[0] - c0[0]) / (y1 - y0);
                const T b2 = c0[0] + slope * (y2 - y0);
                if (std::abs(b2 - c2[0]) > tolOf(c0[0], c2[0], 0)) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0[1], c1[1], c2[1]});
                if (cc.size() > 3) continue;
                const T b3 = c0[0] + slope * (y3 - y0);
                const T c3v = evalPoly(cc, y3);
                for (const auto& c3 : cands[3]) {
                    if (std::abs(c3[0] - b3) > tolOf(c3[0], b3, 0)) continue;
                    if (std::abs(c3[1] - c3v) > tolOf(c3[1], c3v, 1)) continue;
                    const std::vector<T> dc = interpNewtonT<T>({y0, y1, y2, y3}, {c0[2], c1[2], c2[2], c3[2]});
                    if (dc.size() > 4) continue;
                    const T b4 = c0[0] + slope * (y4 - y0);
                    const T c4v = evalPoly(cc, y4);
                    const T d4v = evalPoly(dc, y4);
                    for (const auto& c4 : cands[4]) {
                        if (std::abs(c4[0] - b4) > tolOf(c4[0], b4, 0)) continue;
                        if (std::abs(c4[1] - c4v) > tolOf(c4[1], c4v, 1)) continue;
                        if (std::abs(c4[2] - d4v) > tolOf(c4[2], d4v, 2)) continue;
                        const std::vector<T> ec = interpNewtonT<T>({y0, y1, y2, y3, y4},
                                                                    {c0[3], c1[3], c2[3], c3[3], c4[3]});
                        if (ec.size() > 5) continue;
                        const T b5 = c0[0] + slope * (y5 - y0);
                        const T c5v = evalPoly(cc, y5);
                        const T d5v = evalPoly(dc, y5);
                        const T e5v = evalPoly(ec, y5);
                        for (const auto& c5 : cands[5]) {
                            if (std::abs(c5[0] - b5) > tolOf(c5[0], b5, 0)) continue;
                            if (std::abs(c5[1] - c5v) > tolOf(c5[1], c5v, 1)) continue;
                            if (std::abs(c5[2] - d5v) > tolOf(c5[2], d5v, 2)) continue;
                            if (std::abs(c5[3] - e5v) > tolOf(c5[3], e5v, 3)) continue;
                            const std::vector<T> fc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5},
                                                                        {c0[4], c1[4], c2[4], c3[4], c4[4], c5[4]});
                            if (fc.size() > 6) continue;
                            const T b6 = c0[0] + slope * (y6 - y0);
                            const T c6v = evalPoly(cc, y6);
                            const T d6v = evalPoly(dc, y6);
                            const T e6v = evalPoly(ec, y6);
                            const T f6v = evalPoly(fc, y6);
                            for (const auto& c6 : cands[6]) {
                                if (std::abs(c6[0] - b6) > tolOf(c6[0], b6, 0)) continue;
                                if (std::abs(c6[1] - c6v) > tolOf(c6[1], c6v, 1)) continue;
                                if (std::abs(c6[2] - d6v) > tolOf(c6[2], d6v, 2)) continue;
                                if (std::abs(c6[3] - e6v) > tolOf(c6[3], e6v, 3)) continue;
                                if (std::abs(c6[4] - f6v) > tolOf(c6[4], f6v, 4)) continue;
                                const std::vector<T> gc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6},
                                                                            {c0[5], c1[5], c2[5], c3[5], c4[5], c5[5], c6[5]});
                                if (gc.size() > 7) continue;
                                const T b7 = c0[0] + slope * (y7 - y0);
                                const T c7v = evalPoly(cc, y7);
                                const T d7v = evalPoly(dc, y7);
                                const T e7v = evalPoly(ec, y7);
                                const T f7v = evalPoly(fc, y7);
                                const T g7v = evalPoly(gc, y7);
                                for (const auto& c7 : cands[7]) {
                                    if (std::abs(c7[0] - b7) > tolOf(c7[0], b7, 0)) continue;
                                    if (std::abs(c7[1] - c7v) > tolOf(c7[1], c7v, 1)) continue;
                                    if (std::abs(c7[2] - d7v) > tolOf(c7[2], d7v, 2)) continue;
                                    if (std::abs(c7[3] - e7v) > tolOf(c7[3], e7v, 3)) continue;
                                    if (std::abs(c7[4] - f7v) > tolOf(c7[4], f7v, 4)) continue;
                                    if (std::abs(c7[5] - g7v) > tolOf(c7[5], g7v, 5)) continue;
                                    const std::vector<T> hc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7},
                                                                                {c0[6], c1[6], c2[6], c3[6], c4[6], c5[6], c6[6], c7[6]});
                                    if (hc.size() > 8) continue;
                                    const T b8 = c0[0] + slope * (y8 - y0);
                                    const T c8v = evalPoly(cc, y8);
                                    const T d8v = evalPoly(dc, y8);
                                    const T e8v = evalPoly(ec, y8);
                                    const T f8v = evalPoly(fc, y8);
                                    const T g8v = evalPoly(gc, y8);
                                    const T h8v = evalPoly(hc, y8);
                                    for (const auto& c8 : cands[8]) {
                                        if (std::abs(c8[0] - b8) > tolOf(c8[0], b8, 0)) continue;
                                        if (std::abs(c8[1] - c8v) > tolOf(c8[1], c8v, 1)) continue;
                                        if (std::abs(c8[2] - d8v) > tolOf(c8[2], d8v, 2)) continue;
                                        if (std::abs(c8[3] - e8v) > tolOf(c8[3], e8v, 3)) continue;
                                        if (std::abs(c8[4] - f8v) > tolOf(c8[4], f8v, 4)) continue;
                                        if (std::abs(c8[5] - g8v) > tolOf(c8[5], g8v, 5)) continue;
                                        if (std::abs(c8[6] - h8v) > tolOf(c8[6], h8v, 6)) continue;
                                        const std::vector<T> ic = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7, y8},
                                                                                    {c0[7], c1[7], c2[7], c3[7], c4[7], c5[7], c6[7], c7[7], c8[7]});
                                        if (ic.size() > 9) continue;
                                        const T b9 = c0[0] + slope * (y9 - y0);
                                        const T c9v = evalPoly(cc, y9);
                                        const T d9v = evalPoly(dc, y9);
                                        const T e9v = evalPoly(ec, y9);
                                        const T f9v = evalPoly(fc, y9);
                                        const T g9v = evalPoly(gc, y9);
                                        const T h9v = evalPoly(hc, y9);
                                        const T i9v = evalPoly(ic, y9);
                                        for (const auto& c9 : cands[9]) {
                                            if (std::abs(c9[0] - b9) > tolOf(c9[0], b9, 0)) continue;
                                            if (std::abs(c9[1] - c9v) > tolOf(c9[1], c9v, 1)) continue;
                                            if (std::abs(c9[2] - d9v) > tolOf(c9[2], d9v, 2)) continue;
                                            if (std::abs(c9[3] - e9v) > tolOf(c9[3], e9v, 3)) continue;
                                            if (std::abs(c9[4] - f9v) > tolOf(c9[4], f9v, 4)) continue;
                                            if (std::abs(c9[5] - g9v) > tolOf(c9[5], g9v, 5)) continue;
                                            if (std::abs(c9[6] - h9v) > tolOf(c9[6], h9v, 6)) continue;
                                            if (std::abs(c9[7] - i9v) > tolOf(c9[7], i9v, 7)) continue;
                                            const std::vector<T> jc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7, y8, y9},
                                                                                        {c0[8], c1[8], c2[8], c3[8], c4[8], c5[8], c6[8], c7[8], c8[8], c9[8]});
                                            if (jc.size() > 10) continue;
                                            const T b10 = c0[0] + slope * (y10 - y0);
                                            const T c10v = evalPoly(cc, y10);
                                            const T d10v = evalPoly(dc, y10);
                                            const T e10v = evalPoly(ec, y10);
                                            const T f10v = evalPoly(fc, y10);
                                            const T g10v = evalPoly(gc, y10);
                                            const T h10v = evalPoly(hc, y10);
                                            const T i10v = evalPoly(ic, y10);
                                            const T j10v = evalPoly(jc, y10);
                                            bool match = false;
                                            for (const auto& c10 : cands[10]) {
                                                if (std::abs(c10[0] - b10) > tolOf(c10[0], b10, 0)) continue;
                                                if (std::abs(c10[1] - c10v) > tolOf(c10[1], c10v, 1)) continue;
                                                if (std::abs(c10[2] - d10v) > tolOf(c10[2], d10v, 2)) continue;
                                                if (std::abs(c10[3] - e10v) > tolOf(c10[3], e10v, 3)) continue;
                                                if (std::abs(c10[4] - f10v) > tolOf(c10[4], f10v, 4)) continue;
                                                if (std::abs(c10[5] - g10v) > tolOf(c10[5], g10v, 5)) continue;
                                                if (std::abs(c10[6] - h10v) > tolOf(c10[6], h10v, 6)) continue;
                                                if (std::abs(c10[7] - i10v) > tolOf(c10[7], i10v, 7)) continue;
                                                if (std::abs(c10[8] - j10v) > tolOf(c10[8], j10v, 8)) continue;
                                                match = true; break;
                                            }
                                            if (!match) continue;
                                            std::vector<std::vector<T>> q(10, std::vector<T>(10, T(0)));
                                            q[9][0] = T(1);
                                            q[8][0] = c0[0] - slope * y0;  // b(0)
                                            q[8][1] = slope;               // b(y) = b0 + slope*y
                                            if (!cc.empty()) q[7][0] = cc[0];
                                            if (cc.size() > 1) q[7][1] = cc[1];
                                            if (cc.size() > 2) q[7][2] = cc[2];
                                            if (!dc.empty()) q[6][0] = dc[0];
                                            if (dc.size() > 1) q[6][1] = dc[1];
                                            if (dc.size() > 2) q[6][2] = dc[2];
                                            if (dc.size() > 3) q[6][3] = dc[3];
                                            if (!ec.empty()) q[5][0] = ec[0];
                                            if (ec.size() > 1) q[5][1] = ec[1];
                                            if (ec.size() > 2) q[5][2] = ec[2];
                                            if (ec.size() > 3) q[5][3] = ec[3];
                                            if (ec.size() > 4) q[5][4] = ec[4];
                                            if (!fc.empty()) q[4][0] = fc[0];
                                            if (fc.size() > 1) q[4][1] = fc[1];
                                            if (fc.size() > 2) q[4][2] = fc[2];
                                            if (fc.size() > 3) q[4][3] = fc[3];
                                            if (fc.size() > 4) q[4][4] = fc[4];
                                            if (fc.size() > 5) q[4][5] = fc[5];
                                            if (!gc.empty()) q[3][0] = gc[0];
                                            if (gc.size() > 1) q[3][1] = gc[1];
                                            if (gc.size() > 2) q[3][2] = gc[2];
                                            if (gc.size() > 3) q[3][3] = gc[3];
                                            if (gc.size() > 4) q[3][4] = gc[4];
                                            if (gc.size() > 5) q[3][5] = gc[5];
                                            if (gc.size() > 6) q[3][6] = gc[6];
                                            if (!hc.empty()) q[2][0] = hc[0];
                                            if (hc.size() > 1) q[2][1] = hc[1];
                                            if (hc.size() > 2) q[2][2] = hc[2];
                                            if (hc.size() > 3) q[2][3] = hc[3];
                                            if (hc.size() > 4) q[2][4] = hc[4];
                                            if (hc.size() > 5) q[2][5] = hc[5];
                                            if (hc.size() > 6) q[2][6] = hc[6];
                                            if (hc.size() > 7) q[2][7] = hc[7];
                                            if (!ic.empty()) q[1][0] = ic[0];
                                            if (ic.size() > 1) q[1][1] = ic[1];
                                            if (ic.size() > 2) q[1][2] = ic[2];
                                            if (ic.size() > 3) q[1][3] = ic[3];
                                            if (ic.size() > 4) q[1][4] = ic[4];
                                            if (ic.size() > 5) q[1][5] = ic[5];
                                            if (ic.size() > 6) q[1][6] = ic[6];
                                            if (ic.size() > 7) q[1][7] = ic[7];
                                            if (ic.size() > 8) q[1][8] = ic[8];
                                            if (!jc.empty()) q[0][0] = jc[0];
                                            if (jc.size() > 1) q[0][1] = jc[1];
                                            if (jc.size() > 2) q[0][2] = jc[2];
                                            if (jc.size() > 3) q[0][3] = jc[3];
                                            if (jc.size() > 4) q[0][4] = jc[4];
                                            if (jc.size() > 5) q[0][5] = jc[5];
                                            if (jc.size() > 6) q[0][6] = jc[6];
                                            if (jc.size() > 7) q[0][7] = jc[7];
                                            if (jc.size() > 8) q[0][8] = jc[8];
                                            if (jc.size() > 9) q[0][9] = jc[9];
                                            {   // zeroes the interpolation noise (~1e-16): a
                                                // spurious coefficient of 1e-16 in x^9 would change the
                                                // degree of Q and break the exact division.
                                                T mx = T(0);
                                                for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                                                const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (part 66) cap 0,5: without it, mx >= 1e12 => tol >= 1 and the monic 1 (and any genuine coef. <= tol) was zeroed
                                                for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                                            }
                                            ptrim2T<T>(q);
                                            std::vector<std::vector<T>> Qq, Rr;
                                            if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                                            if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(10), T(1e-12) * scR))) continue;  // (part 69) calibrated nonic cap: measured genuine remainder 384 at C=1e9 (scR 1e18) and 2,1e6 at C=1e11 (scR 1e22) — ~4e-16*scR; spurious 4,4e8 at C=1e9 and 2,0e12 at C=1e11 — ~2-4e-10*scR. The 1e-12*scR cap sits ~2500x above the genuine and ~200-400x below the spurious; the floor 10 covers the absolute noise (~1,08 in the (9,1) C=1e9 of part 67). Below scR 1e10 the gate is identical to the old 1e-9*scR.
                                            if (Qq.empty()) continue;
                                            Q = std::move(q);
                                            return true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
    return false;
}
// A monic decic factor in x of R, or false. Uses the first 12
// good probes: b(y) linear from 2 points (checked at 3rd..12th), c(y)
// quadratic from 3 points (checked at 4th..12th), d(y) cubic from 4
// points (checked at 5th..12th), e(y) quartic from 5 points (checked
// at 6th..12th), f(y) quintic from 6 points (checked at 7th..12th),
// g(y) sextic from 7 points (checked at 8th..12th), h(y) septic
// from 8 points (checked at 9th..12th), i(y) octic from 9 points
// (checked at 10th..12th), j(y) nonic from 10 points (checked at
// 11th and 12th), k(y) decic from 11 points (checked at 12th); the
// candidate is confirmed by exact division of R. Total-degree guard
// 20 (same per-variable cap as polyCoef3T): a decic with
// an octic fits (10+8); two decics fit (10+10).
template <typename T> inline bool Engine::decicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                     std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 10 || tot > 20 || degX < 10) return false;
    // Small probes first (|y| <= 2.5): at |y| >= 3 the two
    // root circles of (x^10+A)(x^10+B) are so close that
    // Durand-Kerner collapses them into a middle circle (at y=3
    // factorPolyT fails; at y=+-4 the two factors come out identical) and
    // the chain does not close — only the nonic and decic paths use 11
    // and 12 probes and reach y=+-4 (part 30).
    const T yv[17] = {T(0), T(1), T(-1), T(2), T(-2), T(0.5), T(-0.5),
                      T(1.5), T(-1.5), T(2.5), T(-2.5), T(0.25), T(-0.25),
                      T(3), T(-3), T(4), T(-4)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 10>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 10>> cc;
        if (!decicCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 12) break;
    }
    if (ys.size() < 12) return false;
    // (part 51b) Hybrid in the decic: the pure per-index tolOf from part 51
    // pruned the true chain in the 3D n=10 slices with C=60466176
    // (zj=+-6) and 3D n=10 errored in the default mode (regression from 283,
    // 09:35); the old tolOf (1e-9*scR) explodes when scR ~ C^2
    // (hang >30 s in the decic x nonic with C=1048577 in both factors).
    // The floor stays: per index (1e-7*scIdx[m]) PLUS 1e-9*scR CAPPED at
    // 5e-2 — the cap keeps the pruning (gap >= 1 between distinct candidates)
    // and covers the interpolation noise of the high coefficients.
    std::vector<T> scIdx(10, T(0));
    for (const auto& cl : cands) for (const auto& cc : cl)
        for (int m = 0; m < 10; ++m) scIdx[static_cast<std::size_t>(m)] = std::max(scIdx[static_cast<std::size_t>(m)], std::abs(cc[static_cast<std::size_t>(m)]));
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3], y4 = ys[4], y5 = ys[5], y6 = ys[6], y7 = ys[7], y8 = ys[8], y9 = ys[9], y10 = ys[10], y11 = ys[11];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (part 40) Tolerance relative to the scale of R: the small
    // coefficients of the candidate (b..g ~ 0 of x^n+y^n+c) carry noise
    // ~1e-11 * scale coming from the DK roots in the probe of nearly
    // coincident roots (y0=-1, gap ~2e-7), amplified ~15-200x by the
    // interpolation — above the old absolute 1e-6, which pruned the
    // true chain. 1e-9 * scR covers the noise with margin and stays
    // far below the gap (>= 1) between distinct candidates; the
    // exact division (1e-9 * scR on the remainder) remains the gate.
    // (part 51) Per-index tolerance: 1e-9*scR blows up when
    // pnorm(R) carries C^2 (e.g.: C=1048577 -> scR~1e12 -> tol~1100,
    // above any variation of the coefficients between probes) and the
    // chain loses all pruning (tree 126^11, never finishes). The right
    // scale for each coefficient's noise is the magnitude of the
    // candidates themselves at that index (scIdx), not the norm of the product R.
    auto tolOf = [&](T a, T b, int m) { return std::max({T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), T(1e-7) * scIdx[static_cast<std::size_t>(m)], std::min(T(1e-9) * scR, T(5e-2))}); };
    auto evalPoly = [](const std::vector<T>& cf, T y) {
        T v = T(0);
        for (std::size_t i = cf.size(); i-- > 0;) v = v * y + cf[i];
        return v;
    };
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1[0] - c0[0]) / (y1 - y0);
                const T b2 = c0[0] + slope * (y2 - y0);
                if (std::abs(b2 - c2[0]) > tolOf(c0[0], c2[0], 0)) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0[1], c1[1], c2[1]});
                if (cc.size() > 3) continue;
                const T b3 = c0[0] + slope * (y3 - y0);
                const T c3v = evalPoly(cc, y3);
                for (const auto& c3 : cands[3]) {
                    if (std::abs(c3[0] - b3) > tolOf(c3[0], b3, 0)) continue;
                    if (std::abs(c3[1] - c3v) > tolOf(c3[1], c3v, 1)) continue;
                    const std::vector<T> dc = interpNewtonT<T>({y0, y1, y2, y3}, {c0[2], c1[2], c2[2], c3[2]});
                    if (dc.size() > 4) continue;
                    const T b4 = c0[0] + slope * (y4 - y0);
                    const T c4v = evalPoly(cc, y4);
                    const T d4v = evalPoly(dc, y4);
                    for (const auto& c4 : cands[4]) {
                        if (std::abs(c4[0] - b4) > tolOf(c4[0], b4, 0)) continue;
                        if (std::abs(c4[1] - c4v) > tolOf(c4[1], c4v, 1)) continue;
                        if (std::abs(c4[2] - d4v) > tolOf(c4[2], d4v, 2)) continue;
                        const std::vector<T> ec = interpNewtonT<T>({y0, y1, y2, y3, y4},
                                                                    {c0[3], c1[3], c2[3], c3[3], c4[3]});
                        if (ec.size() > 5) continue;
                        const T b5 = c0[0] + slope * (y5 - y0);
                        const T c5v = evalPoly(cc, y5);
                        const T d5v = evalPoly(dc, y5);
                        const T e5v = evalPoly(ec, y5);
                        for (const auto& c5 : cands[5]) {
                            if (std::abs(c5[0] - b5) > tolOf(c5[0], b5, 0)) continue;
                            if (std::abs(c5[1] - c5v) > tolOf(c5[1], c5v, 1)) continue;
                            if (std::abs(c5[2] - d5v) > tolOf(c5[2], d5v, 2)) continue;
                            if (std::abs(c5[3] - e5v) > tolOf(c5[3], e5v, 3)) continue;
                            const std::vector<T> fc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5},
                                                                        {c0[4], c1[4], c2[4], c3[4], c4[4], c5[4]});
                            if (fc.size() > 6) continue;
                            const T b6 = c0[0] + slope * (y6 - y0);
                            const T c6v = evalPoly(cc, y6);
                            const T d6v = evalPoly(dc, y6);
                            const T e6v = evalPoly(ec, y6);
                            const T f6v = evalPoly(fc, y6);
                            for (const auto& c6 : cands[6]) {
                                if (std::abs(c6[0] - b6) > tolOf(c6[0], b6, 0)) continue;
                                if (std::abs(c6[1] - c6v) > tolOf(c6[1], c6v, 1)) continue;
                                if (std::abs(c6[2] - d6v) > tolOf(c6[2], d6v, 2)) continue;
                                if (std::abs(c6[3] - e6v) > tolOf(c6[3], e6v, 3)) continue;
                                if (std::abs(c6[4] - f6v) > tolOf(c6[4], f6v, 4)) continue;
                                const std::vector<T> gc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6},
                                                                            {c0[5], c1[5], c2[5], c3[5], c4[5], c5[5], c6[5]});
                                if (gc.size() > 7) continue;
                                const T b7 = c0[0] + slope * (y7 - y0);
                                const T c7v = evalPoly(cc, y7);
                                const T d7v = evalPoly(dc, y7);
                                const T e7v = evalPoly(ec, y7);
                                const T f7v = evalPoly(fc, y7);
                                const T g7v = evalPoly(gc, y7);
                                for (const auto& c7 : cands[7]) {
                                    if (std::abs(c7[0] - b7) > tolOf(c7[0], b7, 0)) continue;
                                    if (std::abs(c7[1] - c7v) > tolOf(c7[1], c7v, 1)) continue;
                                    if (std::abs(c7[2] - d7v) > tolOf(c7[2], d7v, 2)) continue;
                                    if (std::abs(c7[3] - e7v) > tolOf(c7[3], e7v, 3)) continue;
                                    if (std::abs(c7[4] - f7v) > tolOf(c7[4], f7v, 4)) continue;
                                    if (std::abs(c7[5] - g7v) > tolOf(c7[5], g7v, 5)) continue;
                                    const std::vector<T> hc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7},
                                                                                {c0[6], c1[6], c2[6], c3[6], c4[6], c5[6], c6[6], c7[6]});
                                    if (hc.size() > 8) continue;
                                    const T b8 = c0[0] + slope * (y8 - y0);
                                    const T c8v = evalPoly(cc, y8);
                                    const T d8v = evalPoly(dc, y8);
                                    const T e8v = evalPoly(ec, y8);
                                    const T f8v = evalPoly(fc, y8);
                                    const T g8v = evalPoly(gc, y8);
                                    const T h8v = evalPoly(hc, y8);
                                    for (const auto& c8 : cands[8]) {
                                        if (std::abs(c8[0] - b8) > tolOf(c8[0], b8, 0)) continue;
                                        if (std::abs(c8[1] - c8v) > tolOf(c8[1], c8v, 1)) continue;
                                        if (std::abs(c8[2] - d8v) > tolOf(c8[2], d8v, 2)) continue;
                                        if (std::abs(c8[3] - e8v) > tolOf(c8[3], e8v, 3)) continue;
                                        if (std::abs(c8[4] - f8v) > tolOf(c8[4], f8v, 4)) continue;
                                        if (std::abs(c8[5] - g8v) > tolOf(c8[5], g8v, 5)) continue;
                                        if (std::abs(c8[6] - h8v) > tolOf(c8[6], h8v, 6)) continue;
                                        const std::vector<T> ic = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7, y8},
                                                                                    {c0[7], c1[7], c2[7], c3[7], c4[7], c5[7], c6[7], c7[7], c8[7]});
                                        if (ic.size() > 9) continue;
                                        const T b9 = c0[0] + slope * (y9 - y0);
                                        const T c9v = evalPoly(cc, y9);
                                        const T d9v = evalPoly(dc, y9);
                                        const T e9v = evalPoly(ec, y9);
                                        const T f9v = evalPoly(fc, y9);
                                        const T g9v = evalPoly(gc, y9);
                                        const T h9v = evalPoly(hc, y9);
                                        const T i9v = evalPoly(ic, y9);
                                        for (const auto& c9 : cands[9]) {
                                            if (std::abs(c9[0] - b9) > tolOf(c9[0], b9, 0)) continue;
                                            if (std::abs(c9[1] - c9v) > tolOf(c9[1], c9v, 1)) continue;
                                            if (std::abs(c9[2] - d9v) > tolOf(c9[2], d9v, 2)) continue;
                                            if (std::abs(c9[3] - e9v) > tolOf(c9[3], e9v, 3)) continue;
                                            if (std::abs(c9[4] - f9v) > tolOf(c9[4], f9v, 4)) continue;
                                            if (std::abs(c9[5] - g9v) > tolOf(c9[5], g9v, 5)) continue;
                                            if (std::abs(c9[6] - h9v) > tolOf(c9[6], h9v, 6)) continue;
                                            if (std::abs(c9[7] - i9v) > tolOf(c9[7], i9v, 7)) continue;
                                            const std::vector<T> jc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7, y8, y9},
                                                                                        {c0[8], c1[8], c2[8], c3[8], c4[8], c5[8], c6[8], c7[8], c8[8], c9[8]});
                                            if (jc.size() > 10) continue;
                                            const T b10 = c0[0] + slope * (y10 - y0);
                                            const T c10v = evalPoly(cc, y10);
                                            const T d10v = evalPoly(dc, y10);
                                            const T e10v = evalPoly(ec, y10);
                                            const T f10v = evalPoly(fc, y10);
                                            const T g10v = evalPoly(gc, y10);
                                            const T h10v = evalPoly(hc, y10);
                                            const T i10v = evalPoly(ic, y10);
                                            const T j10v = evalPoly(jc, y10);
                                            for (const auto& c10 : cands[10]) {
                                                if (std::abs(c10[0] - b10) > tolOf(c10[0], b10, 0)) continue;
                                                if (std::abs(c10[1] - c10v) > tolOf(c10[1], c10v, 1)) continue;
                                                if (std::abs(c10[2] - d10v) > tolOf(c10[2], d10v, 2)) continue;
                                                if (std::abs(c10[3] - e10v) > tolOf(c10[3], e10v, 3)) continue;
                                                if (std::abs(c10[4] - f10v) > tolOf(c10[4], f10v, 4)) continue;
                                                if (std::abs(c10[5] - g10v) > tolOf(c10[5], g10v, 5)) continue;
                                                if (std::abs(c10[6] - h10v) > tolOf(c10[6], h10v, 6)) continue;
                                                if (std::abs(c10[7] - i10v) > tolOf(c10[7], i10v, 7)) continue;
                                                if (std::abs(c10[8] - j10v) > tolOf(c10[8], j10v, 8)) continue;
                                                const std::vector<T> kc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10},
                                                                                           {c0[9], c1[9], c2[9], c3[9], c4[9], c5[9], c6[9], c7[9], c8[9], c9[9], c10[9]});
                                                if (kc.size() > 11) continue;
                                                const T b11 = c0[0] + slope * (y11 - y0);
                                                const T c11v = evalPoly(cc, y11);
                                                const T d11v = evalPoly(dc, y11);
                                                const T e11v = evalPoly(ec, y11);
                                                const T f11v = evalPoly(fc, y11);
                                                const T g11v = evalPoly(gc, y11);
                                                const T h11v = evalPoly(hc, y11);
                                                const T i11v = evalPoly(ic, y11);
                                                const T j11v = evalPoly(jc, y11);
                                                const T k11v = evalPoly(kc, y11);
                                                for (const auto& c11 : cands[11]) {
                                                    if (std::abs(c11[0] - b11) > tolOf(c11[0], b11, 0)) continue;
                                                    if (std::abs(c11[1] - c11v) > tolOf(c11[1], c11v, 1)) continue;
                                                    if (std::abs(c11[2] - d11v) > tolOf(c11[2], d11v, 2)) continue;
                                                    if (std::abs(c11[3] - e11v) > tolOf(c11[3], e11v, 3)) continue;
                                                    if (std::abs(c11[4] - f11v) > tolOf(c11[4], f11v, 4)) continue;
                                                    if (std::abs(c11[5] - g11v) > tolOf(c11[5], g11v, 5)) continue;
                                                    if (std::abs(c11[6] - h11v) > tolOf(c11[6], h11v, 6)) continue;
                                                    if (std::abs(c11[7] - i11v) > tolOf(c11[7], i11v, 7)) continue;
                                                    if (std::abs(c11[8] - j11v) > tolOf(c11[8], j11v, 8)) continue;
                                                    if (std::abs(c11[9] - k11v) > tolOf(c11[9], k11v, 9)) continue;
                                                    std::vector<std::vector<T>> q(11, std::vector<T>(11, T(0)));
                                                    q[10][0] = T(1);
                                                    q[9][0] = c0[0] - slope * y0;  // b(0)
                                                    q[9][1] = slope;               // b(y) = b0 + slope*y
                                                    if (!cc.empty()) q[8][0] = cc[0];
                                                    if (cc.size() > 1) q[8][1] = cc[1];
                                                    if (cc.size() > 2) q[8][2] = cc[2];
                                                    if (!dc.empty()) q[7][0] = dc[0];
                                                    if (dc.size() > 1) q[7][1] = dc[1];
                                                    if (dc.size() > 2) q[7][2] = dc[2];
                                                    if (dc.size() > 3) q[7][3] = dc[3];
                                                    if (!ec.empty()) q[6][0] = ec[0];
                                                    if (ec.size() > 1) q[6][1] = ec[1];
                                                    if (ec.size() > 2) q[6][2] = ec[2];
                                                    if (ec.size() > 3) q[6][3] = ec[3];
                                                    if (ec.size() > 4) q[6][4] = ec[4];
                                                    if (!fc.empty()) q[5][0] = fc[0];
                                                    if (fc.size() > 1) q[5][1] = fc[1];
                                                    if (fc.size() > 2) q[5][2] = fc[2];
                                                    if (fc.size() > 3) q[5][3] = fc[3];
                                                    if (fc.size() > 4) q[5][4] = fc[4];
                                                    if (fc.size() > 5) q[5][5] = fc[5];
                                                    if (!gc.empty()) q[4][0] = gc[0];
                                                    if (gc.size() > 1) q[4][1] = gc[1];
                                                    if (gc.size() > 2) q[4][2] = gc[2];
                                                    if (gc.size() > 3) q[4][3] = gc[3];
                                                    if (gc.size() > 4) q[4][4] = gc[4];
                                                    if (gc.size() > 5) q[4][5] = gc[5];
                                                    if (gc.size() > 6) q[4][6] = gc[6];
                                                    if (!hc.empty()) q[3][0] = hc[0];
                                                    if (hc.size() > 1) q[3][1] = hc[1];
                                                    if (hc.size() > 2) q[3][2] = hc[2];
                                                    if (hc.size() > 3) q[3][3] = hc[3];
                                                    if (hc.size() > 4) q[3][4] = hc[4];
                                                    if (hc.size() > 5) q[3][5] = hc[5];
                                                    if (hc.size() > 6) q[3][6] = hc[6];
                                                    if (hc.size() > 7) q[3][7] = hc[7];
                                                    if (!ic.empty()) q[2][0] = ic[0];
                                                    if (ic.size() > 1) q[2][1] = ic[1];
                                                    if (ic.size() > 2) q[2][2] = ic[2];
                                                    if (ic.size() > 3) q[2][3] = ic[3];
                                                    if (ic.size() > 4) q[2][4] = ic[4];
                                                    if (ic.size() > 5) q[2][5] = ic[5];
                                                    if (ic.size() > 6) q[2][6] = ic[6];
                                                    if (ic.size() > 7) q[2][7] = ic[7];
                                                    if (ic.size() > 8) q[2][8] = ic[8];
                                                    if (!jc.empty()) q[1][0] = jc[0];
                                                    if (jc.size() > 1) q[1][1] = jc[1];
                                                    if (jc.size() > 2) q[1][2] = jc[2];
                                                    if (jc.size() > 3) q[1][3] = jc[3];
                                                    if (jc.size() > 4) q[1][4] = jc[4];
                                                    if (jc.size() > 5) q[1][5] = jc[5];
                                                    if (jc.size() > 6) q[1][6] = jc[6];
                                                    if (jc.size() > 7) q[1][7] = jc[7];
                                                    if (jc.size() > 8) q[1][8] = jc[8];
                                                    if (jc.size() > 9) q[1][9] = jc[9];
                                                    if (!kc.empty()) q[0][0] = kc[0];
                                                    if (kc.size() > 1) q[0][1] = kc[1];
                                                    if (kc.size() > 2) q[0][2] = kc[2];
                                                    if (kc.size() > 3) q[0][3] = kc[3];
                                                    if (kc.size() > 4) q[0][4] = kc[4];
                                                    if (kc.size() > 5) q[0][5] = kc[5];
                                                    if (kc.size() > 6) q[0][6] = kc[6];
                                                    if (kc.size() > 7) q[0][7] = kc[7];
                                                    if (kc.size() > 8) q[0][8] = kc[8];
                                                    if (kc.size() > 9) q[0][9] = kc[9];
                                                    if (kc.size() > 10) q[0][10] = kc[10];
                                                    {   // zeroes the interpolation noise (~1e-16): a
                                                        // spurious coefficient of 1e-16 in x^10 would change the
                                                        // degree of Q and break the exact division.
                                                        T mx = T(0);
                                                        for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                                                        const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (part 66) cap 0.5: without it, mx >= 1e12 => tol >= 1 and the monic 1 (and any genuine coef. <= tol) was zeroed
                                                        for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                                                    }
                                                    ptrim2T<T>(q);
                                                    std::vector<std::vector<T>> Qq, Rr;
                                                    if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                                                    if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;  // (part 67) cap on scale: see septic (part 65)
                                                    if (Qq.empty()) continue;
                                                    Q = std::move(q);
                                                    return true;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
    return false;
}
// A monic undecic factor in x of R, or false. Uses the first 13
// good probes: b(y) linear from 2 points (checked at the 3rd..13th), c(y)
// quadratic from 3 points (checked at the 4th..13th), d(y) cubic from 4
// points (checked at the 5th..13th), e(y) quartic from 5 points (checked
// at the 6th..13th), f(y) quintic from 6 points (checked at the 7th..13th),
// g(y) sextic from 7 points (checked at the 8th..13th), h(y) septic
// from 8 points (checked at the 9th..13th), i(y) octic from 9 points
// (checked at the 10th..13th), j(y) nonic from 10 points (checked at the
// 11th..13th), k(y) decic from 11 points (checked at the 12th and 13th),
// l(y) undecic from 12 points (checked at the 13th); the candidate is
// confirmed by exact division of R. Total-degree guard 20
// (same per-variable cap as polyCoef3T): an undecic with a
// septic fits (11+7). Unlike the nonic/decic — hand-written nested
// loops — the chain here is recursive, with the
// same pruning (interpolation of the coefficient at index m happens
// at probe m+1 and is checked at the following probes); without it, 13
// levels of nesting would be impractical to write by hand.
template <typename T> inline bool Engine::undecicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                       std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 11 || tot > 20 || degX < 11) return false;
    // Small probes first (|y| <= 2.5): same reason as the
    // nonic/decic (part 30) — at |y| >= 3 the two root circles
    // get so close that Durand-Kerner collapses them.
    const T yv[25] = {T(0), T(1), T(-1), T(2), T(-2), T(0.5), T(-0.5),
                      T(1.5), T(-1.5), T(2.5), T(-2.5), T(0.25), T(-0.25),
                      T(3), T(-3), T(4), T(-4),
                      // (part 53) Reserve probes at small |y|:
                      // with C ~ 3e8 the probe y0=3 fails (the DK of
                      // factorPolyT does not separate the two root
                      // circles) and only 12 good probes < 13 remain — the
                      // undecic returns false without even trying the
                      // chain. The reserves are only reached when
                      // the first 17 do not suffice (the loop stops at
                      // 13 good ones), so they change no case that already
                      // closed; |y| <= 2.25 keeps DK away from the
                      // collapse region (|y| >= 3).
                      T(0.75), T(-0.75), T(1.25), T(-1.25), T(1.75), T(-1.75), T(2.25), T(-2.25)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 11>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 11>> cc;
        if (!undecicCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 13) break;
    }
    if (ys.size() < 13) return false;
    // (part 51) Per-index scale for tolOf: largest |coefficient|
    // among all candidates from all probes, per index.
    std::vector<T> scIdx(11, T(0));
    for (const auto& cl : cands) for (const auto& cc : cl)
        for (int m = 0; m < 11; ++m) scIdx[static_cast<std::size_t>(m)] = std::max(scIdx[static_cast<std::size_t>(m)], std::abs(cc[static_cast<std::size_t>(m)]));
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (part 40) Same tolerance relative to scale as the nonic/decic.
    // (part 51) Per-index tolerance: 1e-9*scR blows up when
    // pnorm(R) carries C^2 (e.g.: C=1048577 -> scR~1e12 -> tol~1100,
    // above any variation of the coefficients between probes) and the
    // chain loses all pruning (tree 126^11, never finishes). The right
    // scale for each coefficient's noise is the magnitude of the
    // candidates themselves at that index (scIdx), not the norm of the product R.
    // (part 59) Hybrid term 1e-9*scR capped at 5e-2, same pattern as
    // part 284 in the decic: the interpolation noise in the coefficient of
    // x (index 7, true value 0) grows with C — at C=1.1e8 the
    // Newton prediction at 9 points errs by 1.34e-6 against the floor 1e-6
    // (at C=8e7 it errs by 8.2e-7 and passes by a hair) and the true chain
    // is pruned at level 9. The capped term covers the noise (~1e-16*C*100)
    // and the cap preserves the pruning (gap >= 1 between distinct candidates);
    // the exact division (1e-9*scR) remains the final gate.
    auto tolOf = [&](T a, T b, int m) { return std::max({T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), T(1e-7) * scIdx[static_cast<std::size_t>(m)], std::min(T(1e-9) * scR, T(5e-2))}); };
    auto evalPoly = [](const std::vector<T>& cf, T y) {
        T v = T(0);
        for (std::size_t i = cf.size(); i-- > 0;) v = v * y + cf[i];
        return v;
    };
    // chosen[k] = candidate from probe k; polys[p] = polynomial of the
    // coefficient at index p+1 (degree p+2 in y), interpolated when
    // probe p+2 is chosen and checked at the following probes.
    std::vector<std::array<T, 11>> chosen(13);
    std::vector<std::vector<T>> polys(10);
    std::vector<char> hasPoly(10, 0);
    auto step = [&](auto&& self, int k) -> bool {
        for (const auto& c : cands[static_cast<std::size_t>(k)]) {
            const T slope = (chosen[1][0] - chosen[0][0]) / (ys[1] - ys[0]);
            if (k >= 2) {
                const T bpred = chosen[0][0] + slope * (ys[static_cast<std::size_t>(k)] - ys[0]);
                if (std::abs(bpred - c[0]) > tolOf(c[0], bpred, 0)) continue;
            }
            bool ok = true;
            for (int p = 0; p < 10; ++p) {
                if (!hasPoly[static_cast<std::size_t>(p)]) continue;
                const T v = evalPoly(polys[static_cast<std::size_t>(p)], ys[static_cast<std::size_t>(k)]);
                if (std::abs(c[static_cast<std::size_t>(p) + 1] - v) > tolOf(c[static_cast<std::size_t>(p) + 1], v, p + 1)) { ok = false; break; }
            }
            if (!ok) continue;
            chosen[static_cast<std::size_t>(k)] = c;
            // Interpolates the polynomial of the coefficient at index k-1
            // (polys[k-2]) with probes 0..k; the size in the power
            // basis must be <= k+1, as in the nonic/decic.
            // Only up to k=11: the last polynomial (l(y), index 10) is
            // interpolated at probe 11; at probe 12 there is only the
            // final check, with nothing new interpolated.
            bool made = false;
            if (k >= 2 && k <= 11) {
                const int p = k - 2;
                std::vector<T> nodes(ys.begin(), ys.begin() + k + 1);
                std::vector<T> vals;
                vals.reserve(static_cast<std::size_t>(k) + 1);
                for (int t = 0; t <= k; ++t) vals.push_back(chosen[static_cast<std::size_t>(t)][static_cast<std::size_t>(p) + 1]);
                std::vector<T> ip = interpNewtonT<T>(nodes, vals);
                if (ip.size() > static_cast<std::size_t>(k) + 1) continue;
                polys[static_cast<std::size_t>(p)] = std::move(ip);
                hasPoly[static_cast<std::size_t>(p)] = 1;
                made = true;
            }
            if (k == 12) {
                // Last probe: builds Q and confirms by exact division.
                std::vector<std::vector<T>> q(12, std::vector<T>(12, T(0)));
                q[11][0] = T(1);
                q[10][0] = chosen[0][0] - slope * ys[0];  // b(0)
                q[10][1] = slope;                         // b(y) = b0 + slope*y
                for (int p = 0; p < 10; ++p) {
                    const auto& cf = polys[static_cast<std::size_t>(p)];
                    for (std::size_t t = 0; t < cf.size(); ++t)
                        q[static_cast<std::size_t>(9 - p)][t] = cf[t];
                }
                {   // zeroes the interpolation noise (~1e-16): same
                    // pattern as the nonic/decic (1e-12 relative).
                    T mx = T(0);
                    for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                    const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (part 66) cap 0.5: without it, mx >= 1e12 => tol >= 1 and the monic 1 (and any genuine coef. <= tol) was zeroed
                    for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                }
                ptrim2T<T>(q);
                std::vector<std::vector<T>> Qq, Rr;
                if (polyDivMod2XT<T>(R, q, Qq, Rr) && (Rr.empty() || pnorm2T<T>(Rr) <= std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) && !Qq.empty()) {  // (part 67) cap on scale: see septic (part 65)
                    Q = std::move(q);
                    return true;
                }
            } else if (self(self, k + 1)) {
                return true;
            }
            if (made) hasPoly[static_cast<std::size_t>(k) - 2] = 0;
        }
        return false;
    };
    return step(step, 0);
}
// A nonic factor of R, monic in x or in y (via transposition).
template <typename T> inline bool Engine::nonicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                    std::vector<std::vector<T>>& Q) {
    if (nonicFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!nonicFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// A decic factor of R, monic in x or in y (via transposition).
template <typename T> inline bool Engine::decicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                    std::vector<std::vector<T>>& Q) {
    if (decicFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!decicFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// An undecic factor of R, monic in x or in y (via transposition).
template <typename T> inline bool Engine::undecicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                      std::vector<std::vector<T>>& Q) {
    if (undecicFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!undecicFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Factors a polynomial in x, y with nonic factors (part 29):
// extracts the nonics one by one (with multiplicity), splitting a
// reducible nonic into its factors (octic x linear, septic x
// quadratic, sextic x cubic, quintic x quartic, or
// linears/quadratics) so as not to count L*Q or Q1*Q2 as a single
// factor; the remainder follows the same treatment as factorOctic2T
// (univariate / linear / quadratic / cubic / quartic / quintic
// / sextic / septic / octic / degree <= 3 as a single irreducible
// factor; degree >= 4 with no factorization returns false). Returns the
// scalar lc and the factors.
template <typename T> inline bool Engine::factorNonic2T(const std::vector<std::vector<T>>& c,
                                                T& lc, std::vector<std::vector<std::vector<T>>>& fac,
                                                T splitTol) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (part 62) Absolute cap on the split gate: with large C the
        // relative gate tolRel*pnorm(A) accepts an O(1) structural remainder
        // (the y^n term, which the y=0 slice does not see) — spurious remainder 1.0
        // against genuine <= 0.052 (part 61). The cap applies only in the split
        // (tolRel < 1e-9); the no-split path follows 1e-9*pnorm.
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        if (tolRel < T(1e-9)) tolDiv = std::min(tolDiv, T(0.5));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        {   // zeroes the division noise (~1e-15): a spurious coefficient
            // in the quotient breaks factorQuad2T of the remainder (part 29:
            // nonic factor monic in y, extracted via transposition).
            // Same pattern as the interpolation cleanup (1e-12 relative).
            T mx = T(0);
            for (const auto& row : Qout) for (const T& v : row) mx = std::max(mx, std::abs(v));
            const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (part 66) cap 0.5: without it, mx >= 1e12 => tol >= 1 and the monic 1 (and any genuine coef. <= tol) was zeroed
            for (auto& row : Qout) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
        }
        ptrim2T<T>(Qout);
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!nonicFactorOnce2T<T>(R, Q)) break;
        // Reducible Q? Split it into its factors (otherwise the count
        // comes out wrong: L*Q or Q1*Q2 would count as a single factor).
        using SplitFn = bool (*)(const std::vector<std::vector<T>>&, T&,
                                std::vector<std::vector<std::vector<T>>>&);
        const SplitFn splits[8] = {&factorLin2T<T>, &factorQuad2T<T>, &factorCubic2T<T>, &factorQuartic2T<T>, &factorQuintic2T<T>, &factorSextic2T<T>, &factorSeptic2T<T>, &factorOctic2T<T>};
        bool split = false;
        for (SplitFn sf : splits) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (!sf(Q, qlc, qfac) || qfac.size() < 2) continue;
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                // Split gate tighter than that of the no-split
                // path (1e-9, divExact default): the spurious split
                // from part 44 — (x^9+y^9-1e9) split into the 5
                // quadratics of the y=0 slice — leaves a remainder of pnorm 9.0
                // against the tolerance 1e-9*pnorm(R) = 9.0, i.e.,
                // it passes EXACTLY at the boundary (at +1e9 it is 11.0 vs
                // 11.0, and only escapes by a rounding hair).
                // With 5e-10 (half) the spurious split is rejected and Q
                // stays whole, and R/Q returns the correct linear. The
                // no-split path stays at 1e-9: the R/Q division has
                // remainder ~0.1*tol (1.007 vs 9) and does not need the tightening.
                // Do not go back to 1e-9 here: it reintroduces the false positive
                // count of 6 at -1e9. The slices of the 3D path use
                // 1e-9 (see factorNonHom3T) — there the spurious split only
                // disqualifies the slice, and the tightening changed the set
                // of good slices and broke the 3D n=9.
                if (!divExact(RR, g, Qq, splitTol)) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
                break;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorCubic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuartic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuintic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSextic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSeptic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorOctic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// Factors a polynomial in x, y with decic factors (part 36):
// extracts the decics one by one (with multiplicity), splitting a
// reducible decic into its factors (nonic x linear, octic x
// quadratic, septic x cubic, sextic x quartic, quintic x
// quintic, or linears/quadratics) so as not to count L*Q or
// Q1*Q2 as a single factor; the remainder follows the same treatment as
// factorNonic2T (univariate / linear / quadratic / cubic /
// quartic / quintic / sextic / septic / octic / nonic /
// degree <= 3 as a single irreducible factor; degree >= 4 with no
// factorization returns false). Returns the scalar lc and the factors.
template <typename T> inline bool Engine::factorDecic2T(const std::vector<std::vector<T>>& c,
                                                T& lc, std::vector<std::vector<std::vector<T>>>& fac,
                                                T splitTol) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (part 62) Absolute cap on the split gate: with large C the
        // relative gate tolRel*pnorm(A) accepts an O(1) structural remainder
        // (the y^n term, which the y=0 slice does not see) — spurious remainder 1.0
        // against genuine <= 0.052 (part 61). The cap applies only in the split
        // (tolRel < 1e-9); the no-split path follows 1e-9*pnorm.
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        if (tolRel < T(1e-9)) tolDiv = std::min(tolDiv, T(0.5));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        {   // zeroes the division noise (~1e-15): a spurious coefficient
            // in the quotient breaks factorQuad2T of the remainder (part 36:
            // decic factor monic in y, extracted via transposition).
            // Same pattern as the interpolation cleanup (1e-12 relative).
            T mx = T(0);
            for (const auto& row : Qout) for (const T& v : row) mx = std::max(mx, std::abs(v));
            const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (part 66) cap 0.5: without it, mx >= 1e12 => tol >= 1 and the monic 1 (and any genuine coef. <= tol) was zeroed
            for (auto& row : Qout) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
        }
        ptrim2T<T>(Qout);
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!decicFactorOnce2T<T>(R, Q)) break;
        // Reducible Q? Split it into its factors (otherwise the count
        // comes out wrong: L*Q or Q1*Q2 would count as a single factor).
        using SplitFn = bool (*)(const std::vector<std::vector<T>>&, T&,
                                std::vector<std::vector<std::vector<T>>>&);
        const SplitFn splits[8] = {&factorLin2T<T>, &factorQuad2T<T>, &factorCubic2T<T>, &factorQuartic2T<T>, &factorQuintic2T<T>, &factorSextic2T<T>, &factorSeptic2T<T>, &factorOctic2T<T>};
        bool split = false;
        // Same split gate as factorNonic2T (see the comment
        // there): the spurious split into the quadratics of the y=0 slice passes
        // exactly at the boundary of the 1e-9 gate of the no-split
        // path. The slices of the 3D path use 1e-9 (see
        // factorNonHom3T).
        auto trySplit = [&](std::vector<std::vector<std::vector<T>>> qfac) {
            std::vector<std::vector<T>> RR = R;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, splitTol)) return false;
                RR = std::move(Qq);
            }
            for (auto& g : qfac) fac.push_back(std::move(g));
            R = std::move(RR);
            return true;
        };
        for (SplitFn sf : splits) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (!sf(Q, qlc, qfac) || qfac.size() < 2) continue;
            if (trySplit(std::move(qfac))) { split = true; break; }
        }
        if (!split) {
            // Nonic outside the pointer table (the split gate
            // is a parameter): same order as before (last).
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (factorNonic2T<T>(Q, qlc, qfac, splitTol) && qfac.size() >= 2 && trySplit(std::move(qfac))) split = true;
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorCubic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuartic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuintic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSextic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSeptic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorOctic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorNonic2T<T>(R, lcQ, fac2, splitTol)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// Factors a polynomial in x, y with undecic factors (part 46):
// extracts the undecics one by one (with multiplicity), splitting a
// reducible undecic into its factors (decic x linear, nonic x
// quadratic, octic x cubic, septic x quartic, sextic x
// quintic, or linears/quadratics) so as not to count L*Q or Q1*Q2
// as a single factor; the remainder follows the same treatment as
// factorUndecic2T (univariate / linear / quadratic / cubic /
// quartic / quintic / sextic / septic / octic / nonic /
// decic / degree <= 3 as a single irreducible factor; degree >= 4
// with no factorization returns false). Returns the scalar lc and the factors.
// The undecic probe chain is recursive (see
// undecicFactorOnceX2T) — same pruning as the nonic/decic, without 13
// levels of nested loops.
template <typename T> inline bool Engine::factorUndecic2T(const std::vector<std::vector<T>>& c,
                                                T& lc, std::vector<std::vector<std::vector<T>>>& fac,
                                                T splitTol) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (part 62) Absolute cap on the split gate: with large C the
        // relative gate tolRel*pnorm(A) accepts an O(1) structural remainder
        // (the y^n term, which the y=0 slice does not see) — spurious remainder 1.0
        // against genuine <= 0.052 (part 61). The cap applies only in the split
        // (tolRel < 1e-9); the no-split path follows 1e-9*pnorm.
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        if (tolRel < T(1e-9)) tolDiv = std::min(tolDiv, T(0.5));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        {   // zeroes the division noise (~1e-15): a spurious coefficient
            // in the quotient breaks factorQuad2T of the remainder (part 46:
            // undecic factor monic in y, extracted via transposition).
            // Same pattern as the interpolation cleanup (1e-12 relative).
            T mx = T(0);
            for (const auto& row : Qout) for (const T& v : row) mx = std::max(mx, std::abs(v));
            const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (part 66) cap 0.5: without it, mx >= 1e12 => tol >= 1 and the monic 1 (and any genuine coef. <= tol) was zeroed
            for (auto& row : Qout) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
        }
        ptrim2T<T>(Qout);
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!undecicFactorOnce2T<T>(R, Q)) break;
        // Reducible Q? Split it into its factors (otherwise the count
        // comes out wrong: L*Q or Q1*Q2 would count as a single factor).
        using SplitFn = bool (*)(const std::vector<std::vector<T>>&, T&,
                                std::vector<std::vector<std::vector<T>>>&);
        const SplitFn splits[8] = {&factorLin2T<T>, &factorQuad2T<T>, &factorCubic2T<T>, &factorQuartic2T<T>, &factorQuintic2T<T>, &factorSextic2T<T>, &factorSeptic2T<T>, &factorOctic2T<T>};
        bool split = false;
        // Same split gate as factorNonic2T (see the comment
        // there): the spurious split into the quadratics of the y=0 slice passes
        // exactly at the boundary of the 1e-9 gate of the no-split
        // path. The slices of the 3D path use 1e-9 (see
        // factorNonHom3T).
        auto trySplit = [&](std::vector<std::vector<std::vector<T>>> qfac) {
            std::vector<std::vector<T>> RR = R;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, splitTol)) return false;
                RR = std::move(Qq);
            }
            for (auto& g : qfac) fac.push_back(std::move(g));
            R = std::move(RR);
            return true;
        };
        for (SplitFn sf : splits) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (!sf(Q, qlc, qfac) || qfac.size() < 2) continue;
            if (trySplit(std::move(qfac))) { split = true; break; }
        }
        if (!split) {
            // Nonic/decic outside the pointer table (the split
            // gate is a parameter): same order as before (the nonic
            // last in decic; here nonic and then decic).
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (factorNonic2T<T>(Q, qlc, qfac, splitTol) && qfac.size() >= 2 && trySplit(std::move(qfac))) split = true;
        }
        if (!split) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (factorDecic2T<T>(Q, qlc, qfac, splitTol) && qfac.size() >= 2 && trySplit(std::move(qfac))) split = true;
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorCubic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuartic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuintic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSextic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSeptic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorOctic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorNonic2T<T>(R, lcQ, fac2, splitTol)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorDecic2T<T>(R, lcQ, fac2, splitTol)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// (part 72) Eisenstein: a*x^n + b*y^m + C with a, b, C != 0 and n, m >= 2
// is irreducible over C (hence over R): as a polynomial in x over
// C[y], it is Eisenstein at the prime (y - s), s^m = -C/b — the root s of
// b*y^m + C is simple (the derivative m*b*y^(m-1) vanishes only at y = 0,
// where b*y^m + C = C != 0), so the constant term in x lies in the
// prime exactly once, the other coefficients (0) lie in it, and the
// leading one (a != 0) does not. Holds for any nonzero signs/coefficients
// and swapping x for y. Covers x^n + y^n + C with n >= 12,
// which the degree <= 11 machinery does not reach (e.g.: x^19 + y^19 + 1,
// and the z = 1 cut of x^19 + y^19 + z^19 in factorHom3T). Returns the
// polynomial itself as the sole factor; the tryAccept validation
// checks lc * product == c.
template <typename T> inline bool Engine::factorSumPow2T(const std::vector<std::vector<T>>& c,
                                                 T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    int nx = -1, ny = -1, nTerms = 0;
    T cx = T(0), cy = T(0), cc = T(0);
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j) {
            if (c[i][j] == T(0)) continue;
            ++nTerms;
            if (j == 0 && i > 0) { if (nx >= 0) return false; nx = static_cast<int>(i); cx = c[i][j]; }
            else if (i == 0 && j > 0) { if (ny >= 0) return false; ny = static_cast<int>(j); cy = c[i][j]; }
            else if (i == 0 && j == 0) { cc = c[i][j]; }
            else return false;
        }
    if (nTerms != 3 || nx < 2 || ny < 2 || cx == T(0) || cy == T(0) || cc == T(0)) return false;
    fac.clear();
    fac.push_back(c);
    lc = T(1);
    return true;
}
// Factors a polynomial in x, y (3D grid with z absent): tries the
// homogeneous case, the monomial substitution, the linear factors, the
// quadratic factors, the cubic factors, the quartic factors and
// the quintic factors and the sextic factors and the septic factors and the octic factors and the nonic factors and the decic factors and the
// undecic factors, and finally the sum of powers + constant (part 72, irreducible by Eisenstein);
// returns the scalar lc and the factors as 3D grids. Validation: lc * product of the factors ==
// original grid, coefficient by coefficient (1e-6 of the scale).
template <typename T> inline bool Engine::factorMul2T(const std::vector<std::vector<std::vector<T>>>& c3,
                                              T& lc, std::vector<std::vector<std::vector<std::vector<T>>>>& fac,
                                              T splitTol) {
    std::vector<std::vector<T>> c;
    c.assign(c3.size(), std::vector<T>());
    for (std::size_t i = 0; i < c3.size(); ++i) {
        std::size_t ny = 0;
        for (const auto& row : c3[i]) ny = std::max(ny, row.size());
        if (ny > 1) return false;  // z present: outside this part
        c[i].assign(c3[i].size(), T(0));
        for (std::size_t j = 0; j < c3[i].size(); ++j) {
            if (c3[i][j].size() > 1) return false;
            if (!c3[i][j].empty()) c[i][j] = c3[i][j][0];
        }
    }
    ptrim2T(c);
    if (c.empty()) return false;
    // (part 43b) Fallback with final validation (regression of part 43):
    // the old chain accepted the first path that returned true
    // and only validated at the end — if the validation failed, the
    // factorMul2T returned false without trying the following paths. With part 43
    // the factorQuad2T began extracting a spurious quadratic in
    // (x^9+y^9+1e9)*(x+y+11) and in the 2D slices of (x^9+y^9+z^9)*(x+y+z+1)
    // (the DK in long double / long polishing changed the probe roots
    // and the exact division 1e-9 accepts the quadratic), and the nonic — which
    // factors these cases — was never tried. Now each path is
    // accepted only if it passes the final validation (lc * product == c3);
    // otherwise it falls through to the next path. The path order does not
    // change, and a path that validated before remains the first
    // accepted (the validation is the same as before, only per attempt).
    auto tryAccept = [&](T lcTry, std::vector<std::vector<std::vector<T>>> fac2) -> bool {
        if (fac2.empty()) return false;
    // Canonical factor order (part 28): the exact point of the standard/precise
    // flip located. The order in which the factors are
    // discovered depends on the candidate order in the probes, and
    // each *CandsAt2T path sorts its candidates with
    // std::sort over the raw coefficients (e.g.: quarticCandsAt2T
    // sorts std::array<T,4> {b,c,d,e} by exact <). Truly
    // equal coefficients — e.g.: b = 0 in x^4+y^4+1 and in
    // x^4+y^4+2, or c = q1+q2+p1*p2 = 2-2 with fl(sqrt(2)^2) =
    // 2.0000000000000004 in double — carry interpolation/root
    // noise (~1e-16 in double, ~1e-19 in long double),
    // and the strict comparison decides the order by the noise: the first
    // candidate in the list wins the probe chain and becomes the factor
    // k=1, which flipped in the even paths (quartic 4, sextic 6,
    // octic 8 interpolated coefficients; 6, 8 and 10 probes) and not
    // in the odd ones (bilinear 3, quintic 5, septic 7). The values
    // were correct in both modes — only the order swapped. Fix:
    // sort the final list by a canonical key quantized to
    // 1e-9 relative (well above the noise ~1e-15, well below
    // any real difference between distinct factors), with
    // exact tiebreak only for factors equal up to 1e-9 (in practice,
    // multiplicity — same value). The order of the k-th factor becomes
    // independent of the mode in all paths, present and
    // future, without touching the probe chain.
    {
        auto coefAt = [](const std::vector<std::vector<T>>& g, std::size_t i, std::size_t j) {
            if (i >= g.size() || j >= g[i].size()) return T(0);
            return g[i][j];
        };
        auto quantKey = [&](const std::vector<std::vector<T>>& g, T sc) {
            std::vector<long long> key;
            for (std::size_t i = 0; i < g.size(); ++i)
                for (std::size_t j = 0; j < g[i].size(); ++j) {
                    const long double q = (long double)g[i][j] / (1e-9L * (long double)sc);
                    long long v = q > 4.0e18L ? (long long)4e18 : (q < -4.0e18L ? -(long long)4e18 : llround(q));
                    key.push_back(v);
                }
            return key;
        };
        // Scale COMMON to the list (not one per factor: normalizing each
        // factor by its own scale would equalize the constant
        // terms 1 and 2 of x^4+y^4+1 and x^4+y^4+2 — the first
        // prototype of this fix sorted +2 before +1 for that reason).
        T scAll = T(1);
        for (const auto& g : fac2)
            for (const auto& row : g) for (const T& v : row) scAll = std::max(scAll, std::abs(v));
        std::vector<std::vector<long long>> keys;
        keys.reserve(fac2.size());
        for (const auto& g : fac2) keys.push_back(quantKey(g, scAll));
        std::vector<std::size_t> idx(fac2.size());
        for (std::size_t i = 0; i < idx.size(); ++i) idx[i] = i;
        std::sort(idx.begin(), idx.end(), [&](std::size_t a, std::size_t b) {
            if (keys[a] != keys[b]) return keys[a] < keys[b];
            const std::size_t nR = std::max(fac2[a].size(), fac2[b].size());
            std::size_t nC = 0;
            for (const auto& g : {fac2[a], fac2[b]})
                for (const auto& row : g) nC = std::max(nC, row.size());
            for (std::size_t i = 0; i < nR; ++i)
                for (std::size_t j = 0; j < nC; ++j) {
                    const T va = coefAt(fac2[a], i, j), vb = coefAt(fac2[b], i, j);
                    if (va != vb) return va < vb;
                }
            return false;
        });
        std::vector<std::vector<std::vector<T>>> sorted;
        sorted.reserve(fac2.size());
        for (std::size_t i : idx) sorted.push_back(std::move(fac2[i]));
        fac2 = std::move(sorted);
    }
    std::vector<std::vector<std::vector<std::vector<T>>>> facTry;
    for (const auto& g : fac2) {
        std::vector<std::vector<std::vector<T>>> g3;
        g3.assign(g.size(), std::vector<std::vector<T>>());
        for (std::size_t i = 0; i < g.size(); ++i) {
            g3[i].assign(g[i].size(), std::vector<T>(1, T(0)));
            for (std::size_t j = 0; j < g[i].size(); ++j) g3[i][j][0] = g[i][j];
        }
        facTry.push_back(g3);
    }
    // Validation: lc * product of the factors == c3. Part 37: the
    // product is formed balanced (pairwise tree) first -- sequential
    // multiplication of ~33 quadratics at degree 64 (x^64-y^64) rounds
    // past the 1e-6 tolerance exactly as in the univariate validation
    // of part 33, while the balanced tree keeps partials small. The
    // sequential product remains as fallback, so every previously
    // accepted factorisation is preserved.
    std::vector<std::vector<std::vector<T>>> cc = c3;
    ptrim3T<T>(cc);
    const T sc = std::max(T(1), pnorm3T<T>(cc));
    auto prodMatches = [&](std::vector<std::vector<std::vector<T>>> prod) {
        ptrim3T<T>(prod);
        if (prod.size() != cc.size()) return false;
        for (std::size_t i = 0; i < cc.size(); ++i) {
            if (prod[i].size() != cc[i].size()) return false;
            for (std::size_t j = 0; j < cc[i].size(); ++j) {
                if (prod[i][j].size() != cc[i][j].size()) return false;
                for (std::size_t k = 0; k < cc[i][j].size(); ++k)
                    if (std::abs(lcTry * prod[i][j][k] - cc[i][j][k]) > T(1e-6) * sc) return false;
            }
        }
        return true;
    };
    bool ok = false;
    {
        std::vector<std::vector<std::vector<std::vector<T>>>> level = facTry;
        bool mulOk = true;
        while (mulOk && level.size() > 1) {
            std::vector<std::vector<std::vector<std::vector<T>>>> next;
            for (std::size_t i = 0; i + 1 < level.size(); i += 2) {
                std::vector<std::vector<std::vector<T>>> tmp;
                if (!pmulGrid3T<T>(level[i], level[i + 1], tmp, 64)) { mulOk = false; break; }
                next.push_back(std::move(tmp));
            }
            if (mulOk && level.size() % 2 == 1) next.push_back(level.back());
            level = std::move(next);
        }
        if (mulOk && !level.empty()) ok = prodMatches(level[0]);
    }
    if (!ok) {
        std::vector<std::vector<std::vector<T>>> prod{{{T(1)}}}, tmp;
        bool mulOk = true;
        for (const auto& g : facTry) {
            if (!pmulGrid3T<T>(prod, g, tmp, 64)) { mulOk = false; break; }
            prod = std::move(tmp);
        }
        if (mulOk) ok = prodMatches(prod);
    }
    if (!ok) {
        // Part 37: above degree 20 the coefficient product itself is
        // ill-conditioned (partial products of x^48-y^48 already round
        // past 1e-6 even balanced), so fall back to point evaluation,
        // as the separable validation does. Only the homogeneous and
        // monomial routes reach this territory (the probe paths cap
        // at total degree 20), and their factors come from the
        // univariate core's own validation; degree <= 20 keeps the
        // coefficient check as the sole gate, byte-identical to before.
        int totDeg = 0;
        for (std::size_t i = 0; i < cc.size(); ++i)
            for (std::size_t j = 0; j < cc[i].size(); ++j)
                for (std::size_t k = 0; k < cc[i][j].size(); ++k)
                    if (cc[i][j][k] != T(0)) totDeg = std::max(totDeg, static_cast<int>(i + j + k));
        if (totDeg <= 20) return false;
        static const T pts[10][3] = {{T(0.3), T(1.7), T(-0.9)}, {T(1), T(2), T(3)}, {T(2), T(-1), T(0.5)},
                                     {T(-1.5), T(0.25), T(2)}, {T(0), T(1), T(1)}, {T(3), T(3), T(3)},
                                     {T(0.5), T(0.5), T(0.5)}, {T(2), T(2), T(-2)}, {T(-0.7), T(1.3), T(0.9)},
                                     {T(1.1), T(-0.4), T(-1.9)}};
        for (const auto& pt : pts) {
            T sc0 = T(0);
            const T v0 = eval3T<T>(cc, pt[0], pt[1], pt[2], sc0);
            T vp = lcTry;
            for (const auto& g : facTry) {
                T scg = T(0);
                vp *= eval3T<T>(g, pt[0], pt[1], pt[2], scg);
            }
            if (!std::isfinite(v0) || !std::isfinite(vp)) return false;
            if (std::abs(v0 - vp) > T(1e-9) * std::max(T(1), std::max(sc0, std::abs(vp)))) return false;
        }
    }
    lc = lcTry;
    fac = std::move(facTry);
    return true;
    };
    using PathFn = bool (*)(const std::vector<std::vector<T>>&, T&, std::vector<std::vector<std::vector<T>>>&);
    static const PathFn paths[] = { &factorHom2T<T>, &factorMono2T<T>, &factorLin2T<T>, &factorQuad2T<T>, &factorBilinear2T<T>, &factorCubic2T<T>, &factorQuartic2T<T>, &factorQuintic2T<T>, &factorSextic2T<T>, &factorSeptic2T<T>, &factorOctic2T<T> };
    for (PathFn p : paths) {
        std::vector<std::vector<std::vector<T>>> try2;
        T tryLc;
        if (!p(c, tryLc, try2)) continue;
        if (tryAccept(tryLc, std::move(try2))) return true;
    }
    // Nonic/decic outside the pointer table (the split gate
    // is a parameter, does not fit the PathFn type): same order as before
    // (nonic, then decic), with the received tolerance.
    {
        std::vector<std::vector<std::vector<T>>> try2;
        T tryLc;
        if (factorNonic2T<T>(c, tryLc, try2, splitTol) && tryAccept(tryLc, std::move(try2))) return true;
    }
    {
        std::vector<std::vector<std::vector<T>>> try2;
        T tryLc;
        if (factorDecic2T<T>(c, tryLc, try2, splitTol) && tryAccept(tryLc, std::move(try2))) return true;
    }
    // Undecic (part 46): same order — after the decic.
    {
        std::vector<std::vector<std::vector<T>>> try2;
        T tryLc;
        if (factorUndecic2T<T>(c, tryLc, try2, splitTol) && tryAccept(tryLc, std::move(try2))) return true;
    }
    // (part 72) Sum of powers + constant: irreducible by
    // Eisenstein; only fires when no path above factored, so it
    // never shadows an existing factorization — only converts error into 1.
    {
        std::vector<std::vector<std::vector<T>>> try2;
        T tryLc;
        if (factorSumPow2T<T>(c, tryLc, try2) && tryAccept(tryLc, std::move(try2))) return true;
    }
    // Part 37: univariate in a single variable (the z=1 cut of a
    // homogeneous 3D polynomial like x^30+z^30 lands here as x^30+1,
    // and a y-only polynomial has no other route above degree 20).
    // Last in the chain, so it never shadows an existing route; the
    // univariate core factors up to degree 64 and tryAccept validates.
    {
        bool xOnly = true, yOnly = true;
        std::size_t maxJ = 0;
        for (std::size_t i = 0; i < c.size(); ++i)
            for (std::size_t j = 0; j < c[i].size(); ++j)
                if (c[i][j] != T(0)) {
                    if (j > 0) xOnly = false;
                    if (i > 0) yOnly = false;
                    maxJ = std::max(maxJ, j);
                }
        if (xOnly && c.size() > 1) {
            std::vector<T> px(c.size(), T(0));
            for (std::size_t i = 0; i < c.size(); ++i) if (!c[i].empty()) px[i] = c[i][0];
            T tryLc; std::vector<std::vector<T>> fp;
            if (factorPolyT<T>(px, tryLc, fp, 64)) {
                std::vector<std::vector<std::vector<T>>> try2;
                for (const auto& f1 : fp) {
                    std::vector<std::vector<T>> g(f1.size(), std::vector<T>(1, T(0)));
                    for (std::size_t i = 0; i < f1.size(); ++i) g[i][0] = f1[i];
                    try2.push_back(std::move(g));
                }
                if (tryAccept(tryLc, std::move(try2))) return true;
            }
        }
        if (yOnly && maxJ >= 1) {
            std::vector<T> py(maxJ + 1, T(0));
            if (!c.empty()) for (std::size_t j = 0; j < c[0].size(); ++j) py[j] = c[0][j];
            T tryLc; std::vector<std::vector<T>> fp;
            if (factorPolyT<T>(py, tryLc, fp, 64)) {
                std::vector<std::vector<std::vector<T>>> try2;
                for (const auto& f1 : fp) try2.push_back(std::vector<std::vector<T>>{f1});
                if (tryAccept(tryLc, std::move(try2))) return true;
            }
        }
    }
    return false;
}
// Number of irreducible factors of a multivariate polynomial in x,
// y (counting multiplicity); -1 when it does not factor by this part.
template <typename T> inline int Engine::factorCountMul2T(Id f) const {
    std::vector<std::vector<std::vector<T>>> c;
    if (!polyCoef3T<T>(f, c, 0, 64)) return -1;
    T lc;
    std::vector<std::vector<std::vector<std::vector<T>>>> fac;
    if (!factorMul2T<T>(c, lc, fac)) return -1;
    return static_cast<int>(fac.size());
}
// factor(f[,k]) for a multivariate polynomial in x, y: tries first
// the separable (part 15) and then the homogeneous/monomial of this part;
// in 3 variables, also tries the homogeneous (part 31).
// Same semantics as factorRatSep3T.
template <typename T> inline Id Engine::factorRatMulT(Id f, int k) {
    Id r = factorRatSep3T<T>(f, k);
    if (k >= 0) { if (r != NIL) return r; }
    else if (r != f) return r;
    std::vector<std::vector<std::vector<T>>> c;
    if (!polyCoef3T<T>(f, c, 0, 64)) return k < 0 ? f : NIL;
    T lc;
    std::vector<std::vector<std::vector<std::vector<T>>>> fac;
    if (!factorMul2T<T>(c, lc, fac) && !factorHom3T<T>(c, lc, fac) && !factorNonHom3T<T>(c, lc, fac) &&
        !factorStructMulT<T>(f, lc, fac))  // round 694: structural spine fallback
        return k < 0 ? f : NIL;
    if (k == 0) return cst(T(fac.size()));
    if (k >= 1) {
        if (k > static_cast<int>(fac.size())) return NIL;
        return fromCoef3T<T>(fac[static_cast<std::size_t>(k) - 1]);
    }
    Id rr = cst(lc);
    for (const auto& g : fac) rr = mul(rr, fromCoef3T<T>(g));
    return rr;
}
template <typename T> inline int Engine::factorCountMulT(Id f) const {
    int n = factorCountSep3T<T>(f);
    if (n >= 0) return n;
    n = factorCountMul2T<T>(f);
    if (n >= 0) return n;
    n = factorCountHom3T<T>(f);
    if (n >= 0) return n;
    n = factorCountNonHom3T<T>(f);
    if (n >= 0) return n;
    T lc;
    std::vector<std::vector<std::vector<std::vector<T>>>> fac;
    if (!factorStructMulT<T>(f, lc, fac)) return -1;  // round 694
    return static_cast<int>(fac.size());
}
// ======== item 11 (algebraic core), part 31: factorization in 3 variables — homogeneous polynomials ========
// factor(f[,k]) for homogeneous polynomials in x, y, z: P homogeneous of
// total degree d (1 <= d <= 20). Extracts the monomial prefactor x^a*y^b*z^c
// (smallest exponents); the remainder S is homogeneous of degree d' and has a term with
// k = 0, so S(x,y,1) has exact total degree d' and factors by the 2D
// machinery (factorMul2T, which returns the polynomial itself as a sole factor
// when irreducible); each factor Q(x,y) is re-homogenized to its
// own total degree (Q~(x,y,z) = sum q_ij x^i y^j z^(d_Q-i-j)) and
// lc * x^a*y^b*z^c * prod Q~ == P, since a homogeneous polynomial is
// determined by its z = 1 cut and no factor of S is divisible by
// z (the smallest k of S is 0). Cases: (x+y+z)(x-y+z), (x+y+z)^3,
// x^3+y^3+z^3-3xyz = (x+y+z)(x^2+y^2+z^2-xy-yz-zx), x(x+z)^2,
// z(x+y+z), x^2-z^2 = (x-z)(x+z), xyz, (x^2-y^2)(y^2-z^2),
// x^3+y^3+z^3 and x^2+y^2+z^2 irreducible (1 factor). Does not cover
// homogeneous ones whose cut S(x,y,1) has a factor of degree > 10 in x/y
// (e.g.: x^10+y^10+z^10) nor non-homogeneous polynomials in 3 variables
// (next part). Validation: lc * product of the factors == original
// grid, coefficient by coefficient (tolerance 1e-6 of the scale).
// It is not the forbidden polynomial parts rule (rounds 7/8) — it is polynomial
// algebra, without cancelling expansion. Guards: total degree <= 20.
template <typename T> inline bool Engine::factorHom3T(const std::vector<std::vector<std::vector<T>>>& c3,
                                              T& lc, std::vector<std::vector<std::vector<std::vector<T>>>>& fac) {
    std::vector<std::vector<std::vector<T>>> c = c3;
    ptrim3T<T>(c);
    if (c.empty()) return false;
    int d = -1;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k)
                if (c[i][j][k] != T(0)) d = std::max(d, static_cast<int>(i + j + k));
    if (d < 1 || d > 64) return false;  // part 37: total degree up to 64, as in the 2D routes
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k)
                if (c[i][j][k] != T(0) && static_cast<int>(i + j + k) != d) return false;
    int a = 1 << 28, b = 1 << 28, cz = 1 << 28;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k)
                if (c[i][j][k] != T(0)) {
                    a = std::min(a, static_cast<int>(i));
                    b = std::min(b, static_cast<int>(j));
                    cz = std::min(cz, static_cast<int>(k));
                }
    // S = P / (x^a y^b z^cz), homogeneous of degree d' = d-a-b-cz.
    const int dp = d - a - b - cz;
    std::size_t ny = 0, nz = 0;
    for (const auto& pl : c) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
    std::vector<std::vector<std::vector<T>>> s(c.size() - static_cast<std::size_t>(a),
        std::vector<std::vector<T>>(ny - static_cast<std::size_t>(b), std::vector<T>(nz - static_cast<std::size_t>(cz), T(0))));
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k)
                if (c[i][j][k] != T(0))
                    s[i - static_cast<std::size_t>(a)][j - static_cast<std::size_t>(b)][k - static_cast<std::size_t>(cz)] = c[i][j][k];
    ptrim3T<T>(s);
    fac.clear();
    if (dp == 0) {  // P = lc * x^a y^b z^cz
        lc = s[0][0][0];
    } else {
        // z = 1 cut of S as a 3D grid of z dimension 1, for the
        // 2D machinery (factorMul2T refuses z present, but accepts
        // z-dim 1: it is the cut). The cut SUMS over k (z = 1), does not
        // slice k = 0: the term 2*x*z of (x+y+z)(x-y+z) = x^2+2xz+z^2-y^2
        // becomes 2*x in the cut x^2+2x+1-y^2.
        std::vector<std::vector<std::vector<T>>> g3;
        g3.assign(s.size(), std::vector<std::vector<T>>());
        for (std::size_t i = 0; i < s.size(); ++i) {
            g3[i].assign(s[i].size(), std::vector<T>(1, T(0)));
            for (std::size_t j = 0; j < s[i].size(); ++j)
                for (const T& v : s[i][j]) g3[i][j][0] += v;
        }
        std::vector<std::vector<std::vector<std::vector<T>>>> fac3;
        if (!factorMul2T<T>(g3, lc, fac3)) return false;
        for (const auto& g : fac3) {
            int dq = -1;
            for (std::size_t i = 0; i < g.size(); ++i)
                for (std::size_t j = 0; j < g[i].size(); ++j)
                    for (std::size_t k = 0; k < g[i][j].size(); ++k)
                        if (g[i][j][k] != T(0)) dq = std::max(dq, static_cast<int>(i + j));
            if (dq < 0) return false;
            std::vector<std::vector<std::vector<T>>> h(static_cast<std::size_t>(dq) + 1,
                std::vector<std::vector<T>>(static_cast<std::size_t>(dq) + 1,
                    std::vector<T>(static_cast<std::size_t>(dq) + 1, T(0))));
            for (std::size_t i = 0; i < g.size(); ++i)
                for (std::size_t j = 0; j < g[i].size(); ++j)
                    for (std::size_t k = 0; k < g[i][j].size(); ++k)
                        if (g[i][j][k] != T(0))
                            h[i][j][static_cast<std::size_t>(dq) - i - j] = g[i][j][k];
            ptrim3T<T>(h);
            fac.push_back(std::move(h));
        }
    }
    // Monomial prefactor as factors x, y, z.
    const std::vector<std::vector<std::vector<T>>> fx{{{T(0)}}, {{T(1)}}};
    const std::vector<std::vector<std::vector<T>>> fy{{{T(0)}, {T(1)}}};
    const std::vector<std::vector<std::vector<T>>> fz{{{T(0), T(1)}}};
    for (int t = 0; t < a; ++t) fac.push_back(fx);
    for (int t = 0; t < b; ++t) fac.push_back(fy);
    for (int t = 0; t < cz; ++t) fac.push_back(fz);
    if (fac.empty()) return false;
    // Canonical factor order (part 28, adapted to 3D): same
    // key quantized to 1e-9 relative over the 3D grid, with exact
    // tiebreak — the order of the k-th factor becomes independent of the mode.
    {
        auto coefAt = [](const std::vector<std::vector<std::vector<T>>>& g, std::size_t i, std::size_t j, std::size_t k) {
            if (i >= g.size() || j >= g[i].size() || k >= g[i][j].size()) return T(0);
            return g[i][j][k];
        };
        auto quantKey = [&](const std::vector<std::vector<std::vector<T>>>& g, T sc) {
            std::vector<long long> key;
            for (std::size_t i = 0; i < g.size(); ++i)
                for (std::size_t j = 0; j < g[i].size(); ++j)
                    for (std::size_t k = 0; k < g[i][j].size(); ++k) {
                        const long double q = (long double)g[i][j][k] / (1e-9L * (long double)sc);
                        long long v = q > 4.0e18L ? (long long)4e18 : (q < -4.0e18L ? -(long long)4e18 : llround(q));
                        key.push_back(v);
                    }
            return key;
        };
        T scAll = T(1);
        for (const auto& g : fac)
            for (const auto& pl : g) for (const auto& row : pl) for (const T& v : row) scAll = std::max(scAll, std::abs(v));
        std::vector<std::vector<long long>> keys;
        keys.reserve(fac.size());
        for (const auto& g : fac) keys.push_back(quantKey(g, scAll));
        std::vector<std::size_t> idx(fac.size());
        for (std::size_t i = 0; i < idx.size(); ++i) idx[i] = i;
        std::sort(idx.begin(), idx.end(), [&](std::size_t p, std::size_t q) {
            if (keys[p] != keys[q]) return keys[p] < keys[q];
            const std::size_t nX = std::max(fac[p].size(), fac[q].size());
            std::size_t nY = 0, nZ = 0;
            for (const auto& g : {fac[p], fac[q]})
                for (const auto& pl : g) { nY = std::max(nY, pl.size()); for (const auto& row : pl) nZ = std::max(nZ, row.size()); }
            for (std::size_t i = 0; i < nX; ++i)
                for (std::size_t j = 0; j < nY; ++j)
                    for (std::size_t k = 0; k < nZ; ++k) {
                        const T va = coefAt(fac[p], i, j, k), vb = coefAt(fac[q], i, j, k);
                        if (va != vb) return va < vb;
                    }
            return false;
        });
        std::vector<std::vector<std::vector<std::vector<T>>>> sorted;
        sorted.reserve(fac.size());
        for (std::size_t i : idx) sorted.push_back(std::move(fac[i]));
        fac = std::move(sorted);
    }
    // Validation: lc * product of the factors == c3. Part 37: same
    // scheme as the 2D validation -- balanced product first, the
    // sequential product as fallback (so every previously accepted
    // factorisation is preserved), and above total degree 20 a
    // point-evaluation check when the coefficient product itself is
    // too ill-conditioned to certify.
    std::vector<std::vector<std::vector<T>>> cc = c3;
    ptrim3T<T>(cc);
    const T sc = std::max(T(1), pnorm3T<T>(cc));
    auto prodMatches = [&](std::vector<std::vector<std::vector<T>>> prod) {
        ptrim3T<T>(prod);
        if (prod.size() != cc.size()) return false;
        for (std::size_t i = 0; i < cc.size(); ++i) {
            if (prod[i].size() != cc[i].size()) return false;
            for (std::size_t j = 0; j < cc[i].size(); ++j) {
                if (prod[i][j].size() != cc[i][j].size()) return false;
                for (std::size_t k = 0; k < cc[i][j].size(); ++k)
                    if (std::abs(lc * prod[i][j][k] - cc[i][j][k]) > T(1e-6) * sc) return false;
            }
        }
        return true;
    };
    bool ok = false;
    {
        std::vector<std::vector<std::vector<std::vector<T>>>> level = fac;
        bool mulOk = true;
        while (mulOk && level.size() > 1) {
            std::vector<std::vector<std::vector<std::vector<T>>>> next;
            for (std::size_t i = 0; i + 1 < level.size(); i += 2) {
                std::vector<std::vector<std::vector<T>>> tmp;
                if (!pmulGrid3T<T>(level[i], level[i + 1], tmp, 64)) { mulOk = false; break; }
                next.push_back(std::move(tmp));
            }
            if (mulOk && level.size() % 2 == 1) next.push_back(level.back());
            level = std::move(next);
        }
        if (mulOk && !level.empty()) ok = prodMatches(level[0]);
    }
    if (!ok) {
        std::vector<std::vector<std::vector<T>>> prod{{{T(1)}}}, tmp;
        bool mulOk = true;
        for (const auto& g : fac) {
            if (!pmulGrid3T<T>(prod, g, tmp, 64)) { mulOk = false; break; }
            prod = std::move(tmp);
        }
        if (mulOk) ok = prodMatches(prod);
    }
    if (!ok) {
        if (d <= 20) return false;
        static const T pts[10][3] = {{T(0.3), T(1.7), T(-0.9)}, {T(1), T(2), T(3)}, {T(2), T(-1), T(0.5)},
                                     {T(-1.5), T(0.25), T(2)}, {T(0), T(1), T(1)}, {T(3), T(3), T(3)},
                                     {T(0.5), T(0.5), T(0.5)}, {T(2), T(2), T(-2)}, {T(-0.7), T(1.3), T(0.9)},
                                     {T(1.1), T(-0.4), T(-1.9)}};
        for (const auto& pt : pts) {
            T sc0 = T(0);
            const T v0 = eval3T<T>(cc, pt[0], pt[1], pt[2], sc0);
            T vp = lc;
            for (const auto& g : fac) {
                T scg = T(0);
                vp *= eval3T<T>(g, pt[0], pt[1], pt[2], scg);
            }
            if (!std::isfinite(v0) || !std::isfinite(vp)) return false;
            if (std::abs(v0 - vp) > T(1e-9) * std::max(T(1), std::max(sc0, std::abs(vp)))) return false;
        }
    }
    return true;
}
// Number of irreducible factors of a homogeneous polynomial in x, y, z
// (counting multiplicity); -1 when it does not factor by this part.
template <typename T> inline int Engine::factorCountHom3T(Id f) const {
    std::vector<std::vector<std::vector<T>>> c;
    if (!polyCoef3T<T>(f, c, 0, 64)) return -1;  // part 37
    T lc;
    std::vector<std::vector<std::vector<std::vector<T>>>> fac;
    if (!factorHom3T<T>(c, lc, fac)) return -1;
    return static_cast<int>(fac.size());
}
// ======== item 11 (algebraic core), part 32: factorization in 3 variables — non-homogeneous polynomials ========
// factor(f[,k]) for non-homogeneous polynomials in x, y, z, by
// slicing in z + interpolation: P of total degree d (1 <= d <= 18).
// Extracts the monomial prefactor x^a*y^b*z^c (smallest exponents) as in
// part 31; the remainder S has degree in z dz <= d. For slices z = zj
// (integers 0, 1, 2, ...), S(x,y,zj) factors by the 2D machinery
// (factorMul2T); each slice factor is renormalized by its
// leading coefficient in x (slot (dx, j0): largest i with nonzero
// coefficient, smallest j in it) and the factors are matched between slices by
// permutation of least distance between the normalized coefficient
// vectors; each coefficient is interpolated in z by
// interpNewtonT (dz+1 slices) and the scalar m(zj) = lc_j * prod s_jt
// interpolates the factor M(z) in pure z (factored by factorPolyT when
// non-constant — e.g.: (z^2+1)(x+y+z)). Cases: (x+y+z+1)(x-y+z+2),
// (x+y+z+1)^2, (x^2+y+z)(x^2-y+z+1), (x+y+1)(x+y+z), (z^2+1)(x+y+z),
// (x+y+z+1)(x+2y+3z+4), x^2+y^2+z^2+x+1 irreducible (1 factor),
// (z+1)*x+y irreducible (1 factor — the constant slot is the (0,1) = 1).
// Limit: each factor must have at least one coefficient constant
// in z (almost always true — e.g.: the coefficient of y in
// (z+1)x+y); the slot choice is arbitrated by the product
// validation, trying the candidates in order up to 256 combinations.
// Also outside: 2D slices that the 2D machinery does not factor (e.g.:
// (x^2+y+1)(x+y+1), gap of the 2D cubic path) and total degree > 18.
// Validation: lc * product of the factors == original grid,
// coefficient by coefficient (tolerance 1e-6 of the scale). It is not the
// forbidden polynomial parts rule (rounds 7/8) — it is polynomial
// algebra, without cancelling expansion. Guards: total degree <= 18.
// (part 73) 3D sum of powers + constant: a*x^n + b*y^m + c*z^p + C,
// a,b,c,C != 0, n,m,p >= 2, exactly 4 terms — IRREDUCIBLE over C by
// Eisenstein in two steps: Q = b*y^m + c*z^p + C is irreducible in
// C[y,z] (Eisenstein in y over C[z] at the prime (z-gamma), gamma^p = -C/c
// != 0: the constant term c*z^p + C lies in the prime exactly once,
// since c*z^p + C = c*(z^p - gamma^p) and the cofactor at z = gamma equals
// c*p*gamma^(p-1) != 0), hence Q is prime in C[y,z]; and P = a*x^n + Q is
// Eisenstein in x over C[y,z] at the prime (Q). Holds for any
// nonzero signs/coefficients. Covers x^19 + y^19 + z^19 + 1, which
// factorNonHom3T does not close: the 13 2D slices factor into 1 each
// (irreducible, part 72), but the refined cap nRef = 20 requires 20
// slices. Returns the polynomial itself as the sole factor (lc = 1); the
// product is exactly the input grid. 3D analogue of factorSumPow2T
// (part 72).
template <typename T> inline bool Engine::factorSumPow3T(const std::vector<std::vector<std::vector<T>>>& c3,
                                                 T& lc, std::vector<std::vector<std::vector<std::vector<T>>>>& fac) {
    int nx = -1, ny = -1, nz = -1, nTerms = 0;
    T cx = T(0), cy = T(0), cz = T(0), cc = T(0);
    for (std::size_t i = 0; i < c3.size(); ++i)
        for (std::size_t j = 0; j < c3[i].size(); ++j)
            for (std::size_t k = 0; k < c3[i][j].size(); ++k) {
                if (c3[i][j][k] == T(0)) continue;
                ++nTerms;
                if (j == 0 && k == 0 && i > 0) { if (nx >= 0) return false; nx = static_cast<int>(i); cx = c3[i][j][k]; }
                else if (i == 0 && k == 0 && j > 0) { if (ny >= 0) return false; ny = static_cast<int>(j); cy = c3[i][j][k]; }
                else if (i == 0 && j == 0 && k > 0) { if (nz >= 0) return false; nz = static_cast<int>(k); cz = c3[i][j][k]; }
                else if (i == 0 && j == 0 && k == 0) { cc = c3[i][j][k]; }
                else return false;
            }
    if (nTerms != 4 || nx < 2 || ny < 2 || nz < 2 || cx == T(0) || cy == T(0) || cz == T(0) || cc == T(0)) return false;
    fac.clear();
    fac.push_back(c3);
    lc = T(1);
    return true;
}
template <typename T> inline bool Engine::factorNonHom3T(const std::vector<std::vector<std::vector<T>>>& c3,
                                                 T& lc, std::vector<std::vector<std::vector<std::vector<T>>>>& fac) {
    std::vector<std::vector<std::vector<T>>> c = c3;
    ptrim3T<T>(c);
    if (c.empty()) return false;
    int d = -1, dz = -1;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k)
                if (c[i][j][k] != T(0)) {
                    d = std::max(d, static_cast<int>(i + j + k));
                    dz = std::max(dz, static_cast<int>(k));
                }
    if (d < 1 || d > 20 || dz < 1) return false;
    // (part 73) 3D sum of powers + constant, irreducible by
    // Eisenstein (see factorSumPow3T): tried before the slice
    // scan — the slices factor into 1 each but never suffice (nRef = 20
    // requires 20, only 13 exist), and the path would cost ~5 s of error. Only
    // converts error into 1: the polynomial is irreducible, so no
    // previous path could truly factor it.
    if (factorSumPow3T<T>(c, lc, fac)) return true;
    // (part 50) Budget for d >= 19: the cap 18->20 unlocks the 3D
    // non-homogeneous of degree 19-20, but the 2D slices with large
    // constant hang the CLI: the slice zj=+-3 of
    // (x^10+y^10+z^10+1)*(x^9+y^9+z^9+1) (slice constant
    // ~1,2e9) takes >90 s in factorMul2T, and that of zj=+-4 (~1,1e12)
    // also; whereas slices with a single large-constant factor
    // (e.g.: (x^10+y^10+59050)*(x^9+y^9+1), constant 59050) close
    // in ~0,3 s. Two protections, both measured in this round:
    // (a) slices with d >= 19 and |constant| > 1e9 are skipped — the measured
    // safe slices stay <= 3,6e8 and the hanging ones >=
    // 1,2e9; the cases with d <= 18 are untouched (the 3D n=11 has
    // slices with constant ~2,5e9 and works). Without enough good
    // slices the path returns false (clean refusal), never hangs.
    // (b) deadline per call, checked before each slice,
    // to limit the scan when the slices fail slowly
    // (10 s in standard; 60 s in precise — see part 54 at the
    // check site).
    const auto t0 = std::chrono::steady_clock::now();
    const bool bigD = d >= 19;
    int a = 1 << 28, b = 1 << 28, cz = 1 << 28;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k)
                if (c[i][j][k] != T(0)) {
                    a = std::min(a, static_cast<int>(i));
                    b = std::min(b, static_cast<int>(j));
                    cz = std::min(cz, static_cast<int>(k));
                }
    std::size_t ny = 0, nz = 0;
    for (const auto& pl : c) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
    std::vector<std::vector<std::vector<T>>> s(c.size() - static_cast<std::size_t>(a),
        std::vector<std::vector<T>>(ny - static_cast<std::size_t>(b), std::vector<T>(nz - static_cast<std::size_t>(cz), T(0))));
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k)
                if (c[i][j][k] != T(0))
                    s[i - static_cast<std::size_t>(a)][j - static_cast<std::size_t>(b)][k - static_cast<std::size_t>(cz)] = c[i][j][k];
    ptrim3T<T>(s);
    // S constant: P = lc * x^a y^b z^cz.
    if (s.size() == 1 && s[0].size() == 1 && s[0][0].size() == 1) {
        if (a == 0 && b == 0 && cz == 0) return false;
        lc = s[0][0][0];
        fac.clear();
        const std::vector<std::vector<std::vector<T>>> fx{{{T(0)}}, {{T(1)}}};
        const std::vector<std::vector<std::vector<T>>> fy{{{T(0)}, {T(1)}}};
        const std::vector<std::vector<std::vector<T>>> fz{{{T(0), T(1)}}};
        for (int t = 0; t < a; ++t) fac.push_back(fx);
        for (int t = 0; t < b; ++t) fac.push_back(fy);
        for (int t = 0; t < cz; ++t) fac.push_back(fz);
        return true;
    }
    const int nNeed = dz + 1;  // good slices with the same count
    struct Slice { T z; T lc; std::vector<std::vector<std::vector<T>>> fac; };
    // (part 71) Slice memo: the 2D slice at zj depends only on the
    // evaluated polynomial g3, not on zj itself — when g3 repeats
    // (e.g.: even polynomial in z, where the slices at +k and -k are
    // bit-identical), the factorization is reused instead of
    // refactoring. Exact grid comparison: only reuses when the
    // evaluated polynomial is identical; the trySlots validation does not
    // change. Cuts ~half the cost in the z-even 3D cases.
    struct SliceMemo { std::vector<std::vector<std::vector<T>>> g3; T lc; std::vector<std::vector<std::vector<std::vector<T>>>> fac; };
    std::vector<SliceMemo> sliceMemo;
    std::vector<Slice> slices;
    std::vector<int> cntHist;
    // Slices at NEGATIVE z too (part 42): for n=9/n=10 the 2D slices
    // with large constant fail (z>=7/z>=6) or unfold (decic
    // at z>=9), so the slices z>=0 with count 2 are only 8 — fewer
    // than nNeed = dz+1 (10/11). At z<0 the nonic/decic has constant
    // (-k)^n and the linear (x+y+1-k), and the slices factor into 2 (n=9:
    // -1,-2,-3,-4,-7,-8,-9,-10; n=10: -1..-7) — with them there are slices
    // to spare. Newton interpolation accepts negative nodes (distinct
    // nodes); the chain matching and the two-level validation
    // of trySlots do not assume zj >= 0.
    // (part 48) Slice order by increasing |zj| (0, -1, 1, -2, 2,
    // ...): the good slices of the 3D n=11 are at small |zj| (-7..6) and
    // those with large |zj| besides failing are increasingly expensive
    // (zj=-13: 4,3 s; zj=16: 25 s — the constant zj^11 explodes and the
    // undecic chain suffers). In the old order (-13..26) the loop
    // needed 13 good slices but only found 12 before entering the
    // expensive region, and did not finish in 150 s. With increasing |zj|
    // the 13 good ones arrive in ~1,5 s and the expensive ones are not even tried. The sets
    // of good slices of the old cases change order (and,
    // in n=10, composition: {+-1..+-6} instead of {-7..-1,1..5}),
    // but the nodes stay smaller in modulus, which reduces the z
    // interpolation noise; the trySlots validation keeps guarding.
    std::vector<int> zord;
    for (int zj = -(dz + 1); zj <= 2 * dz + 2; ++zj) zord.push_back(zj);
    std::sort(zord.begin(), zord.end(), [](int u, int v) {
        const int au = u < 0 ? -u : u, av = v < 0 ? -v : v;
        if (au != av) return au < av;
        return u < v;
    });
    for (int zj : zord) {
        const T z = T(zj);
        std::vector<std::vector<std::vector<T>>> g3;
        g3.assign(s.size(), std::vector<std::vector<T>>());
        for (std::size_t i = 0; i < s.size(); ++i) {
            g3[i].assign(s[i].size(), std::vector<T>(1, T(0)));
            for (std::size_t j = 0; j < s[i].size(); ++j) {
                T v = T(0), pw = T(1);
                for (const T& cf : s[i][j]) { v += cf * pw; pw *= z; }
                g3[i][j][0] = v;
            }
        }
        // (part 50) Budget: per-call deadline and slice
        // constant guard (only d >= 19; see the comment at the cap).
        // (part 54) Deadline scaled by type: in precise mode (long
        // double) each undecic slice costs ~4.5x the standard one
        // (measured: 2D slice C=362797057 takes 5.3 s in precise vs
        // 1.2 s in standard; the undecic x nonic 3D closes in 32.3 s
        // in precise vs 8.4 s in standard), so the 10 s deadline
        // fired before the 12th good slice. 60 s in precise
        // (margin ~85% over the measured, with the machine quiet); 10 s
        // in standard, unchanged. The bigD constant guard
        // keeps skipping the known pathological slices.
        // (part 71) Budget 10 s -> 30 s in standard and 60 s -> 120 s in
        // precise: the 3D (x^10+y^10+z^10+1)*(x^10+y^10+z^10+2) needs
        // 11 slices and the decic x decic slices cost 0.1-12 s
        // each (the decic chain explodes when C1 ~= C2: ~240
        // candidates per probe and probes at |y| <= 2.5 where y^10 << C,
        // so the chain's initial tests hardly prune); with the
        // slice memoization below there are 6 distinct slices, ~17 s
        // in standard (~75 s in precise, 4.5x). The constant guard
        // (1e15) keeps skipping the known pathological slices.
        const double budget = std::is_same_v<T, long double> ? 120.0 : 30.0;
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() > budget) return false;
        // (part 55) Constant guard loosened from 1e9 to 1e15:
        // the 1e9 of part 50 protected against the slices that hung
        // (>90 s) before the DK fixes (parts 51-55); with the
        // tight initial radius and the stop at the root scale, the
        // decic x nonic slices with large constant became fast
        // (measured: zj=+-6, C1=6e7/C2=1e7, ~0.5 s). The 3D case with z
        // in both factors needs the slices up to |zj|=6 (product
        // constant 6.1e14) to gather 11 good slices of count
        // 2 (zj=-1 unfolds into 6); 1e15 covers |zj|<=6 and keeps skipping
        // |zj|>=7 (1.1e16). The per-call deadline keeps protecting
        // the CLI from pathological slices.
        if (bigD && !g3.empty() && !g3[0].empty() && !g3[0][0].empty()
            && std::abs(g3[0][0][0]) > T(1e15)) continue;
        T lcs;
        std::vector<std::vector<std::vector<std::vector<T>>>> facs;
        bool memoHit = false;
        for (const auto& mm : sliceMemo) {
            if (mm.g3 == g3) { lcs = mm.lc; facs = mm.fac; memoHit = true; break; }
        }
        if (memoHit) {
            Slice sl;
            sl.z = z; sl.lc = lcs;
            bool ok = true;
            for (const auto& g : facs) {
                std::vector<std::vector<T>> gg(g.size());
                for (std::size_t i = 0; i < g.size(); ++i) {
                    gg[i].assign(g[i].size(), T(0));
                    for (std::size_t j = 0; j < g[i].size(); ++j)
                        if (!g[i][j].empty()) gg[i][j] = g[i][j][0];
                }
                bool any = false;
                for (const auto& row : gg) for (const T& v : row) if (v != T(0)) any = true;
                if (!any) { ok = false; break; }
                sl.fac.push_back(std::move(gg));
            }
            if (ok) {
                slices.push_back(std::move(sl));
                const int nn = static_cast<int>(slices.back().fac.size());
                if (static_cast<int>(cntHist.size()) <= nn) cntHist.resize(static_cast<std::size_t>(nn) + 1, 0);
                if (++cntHist[static_cast<std::size_t>(nn)] >= nNeed) break;
            }
            continue;
        }
        // Slices with the split gate at 1e-9 (not 5e-10): in use
        // as a slice, the spurious split of -1e9 only disqualifies the
        // slice (count 6, not 2 — it is discarded), and what
        // matters is the set of good slices. With 5e-10 the slice
        // z=-10 of the 3D n=9 came to count 2 — with the noisy nonic
        // factor (~0.01-0.1 in the spurious coefficients) — and entered
        // the good set in place of z=2; the interpolation in z
        // amplified the noise and the trySlots validation failed, and
        // the 3D n=9 went to error (regression of part 44). With 1e-9 the
        // good set returns to what it was before the tightening (-9..-1, 1,
        // 2). The final trySlots validation keeps guarding
        // correctness, so the looser gate here is safe.
        // (part 48) Retry with the split gate at 5e-10 when the
        // slice fails at 1e-9: the slice zj=-7 of the 3D n=11 only factors at
        // 5e-10 (at 1e-9 factorMul2T fails) and it is the 13th good slice
        // — without it the loop never closes. The 1e-9 remains the
        // first attempt (preserves the 3D n=9 of part 45, where the
        // 5e-10 admits the noisy slice z=-10); the retry only fires
        // where the 1e-9 fails, so it changes no current good
        // set. The slices zj=-13..-8 of n=11 fail at both
        // gates and remain discarded.
        if (!factorMul2T<T>(g3, lcs, facs, T(1e-9))) {
            if (!factorMul2T<T>(g3, lcs, facs, T(5e-10)) || facs.empty()) continue;
        } else if (facs.empty()) continue;
        sliceMemo.push_back(SliceMemo{g3, lcs, facs});  // (part 71)
        Slice sl;
        sl.z = z; sl.lc = lcs;
        bool ok = true;
        for (const auto& g : facs) {
            std::vector<std::vector<T>> gg(g.size());
            for (std::size_t i = 0; i < g.size(); ++i) {
                gg[i].assign(g[i].size(), T(0));
                for (std::size_t j = 0; j < g[i].size(); ++j)
                    if (!g[i][j].empty()) gg[i][j] = g[i][j][0];
            }
            bool any = false;
            for (const auto& row : gg) for (const T& v : row) if (v != T(0)) any = true;
            if (!any) { ok = false; break; }
            sl.fac.push_back(std::move(gg));
        }
        if (!ok) continue;
        slices.push_back(std::move(sl));
        const int nn = static_cast<int>(slices.back().fac.size());
        if (static_cast<int>(cntHist.size()) <= nn) cntHist.resize(static_cast<std::size_t>(nn) + 1, 0);
        if (++cntHist[static_cast<std::size_t>(nn)] >= nNeed) break;
    }
    if (slices.empty()) return false;
    int nFac = -1, nBest = 0;
    for (int n = 0; n < static_cast<int>(cntHist.size()); ++n)
        if (cntHist[static_cast<std::size_t>(n)] > nBest) { nBest = cntHist[static_cast<std::size_t>(n)]; nFac = n; }
    if (nFac < 1 || nBest < 1) return false;
    std::vector<Slice> good;
    for (const auto& sl : slices)
        if (static_cast<int>(sl.fac.size()) == nFac) good.push_back(sl);
    if (good.empty()) return false;
    // (part 56) The cut to nNeed happens after the matching
    // (see below): when there are fewer good slices than nNeed, the refined
    // cap may suffice — the chain matching is prefix-stable,
    // so match with all the good slices and cut afterwards.
    // Matching between slices: permutation of smallest total distance
    // between the RAW coefficient vectors (without renormalizing
    // by shape: the 2D machinery returns the factors monic in x,
    // so the scale is already comparable between slices, and dividing by the
    // largest coefficient — which is the constant term, the one that drifts most
    // with z — made (x+y+1) match (x+2y+2) instead of (x+y+2)).
    // Distance weighted by (i+j+1)^2: the high-degree coefficients
    // in (x,y) — the most stable in z — weigh more than the
    // constant term, which drifts up to dz per slice. In a CHAIN — each
    // slice matches the previous one, not the reference. Brute force
    // up to 7 factors, greedy above.
    std::size_t nx = 0, nyy = 0;
    for (const auto& sl : good)
        for (const auto& g : sl.fac) { nx = std::max(nx, g.size()); for (const auto& row : g) nyy = std::max(nyy, row.size()); }
    auto flat = [&](const std::vector<std::vector<T>>& g) {
        std::vector<T> v(nx * nyy, T(0));
        for (std::size_t i = 0; i < g.size(); ++i)
            for (std::size_t j = 0; j < g[i].size(); ++j) v[i * nyy + j] = g[i][j];
        return v;
    };
    auto dist2 = [&](const std::vector<T>& u, const std::vector<T>& w) {
        long double num = 0, den = 1;
        for (std::size_t p = 0; p < u.size(); ++p) {
            const std::size_t i = nyy ? p / nyy : 0, j = nyy ? p % nyy : 0;
            const long double wt = (long double)(i + j + 1) * (long double)(i + j + 1);
            const long double du = (long double)u[p] - (long double)w[p];
            num += wt * du * du; den += wt * (long double)u[p] * (long double)u[p];
        }
        return num / den;
    };
    // (round 676) Dense 3-variable factors drift a lot between slices:
    // the slices arrive in |z| order (0,-1,1,-2,2,...), so the chain
    // matching below jumps dz=4 on the last step and can swap two
    // similar factors (measured on a dense quadratic x quadratic:
    // straight cost 3.82 vs crossed 2.33 on the -2 -> 2 step), which
    // makes every slot combination fail validation. The matching +
    // slot search therefore runs as an attempt: first exactly as
    // before (every case that already factors keeps its result bit
    // for bit), and only on failure again with the slices sorted by
    // z, where consecutive slices differ by dz=1 and the coefficients
    // move the least. Product validation guards both attempts.
    // (round 677) Third attempt, predictive matching: when two factor
    // paths cross between slices (dense linear x linear x linear is
    // the measured case: 10 of 12 random triples refused), nearest-
    // neighbour chain matching swaps them at the crossing and every
    // slot combination fails validation. Each slice factor's
    // coefficients are polynomials in z, so linear extrapolation
    // from the two previous matched slices predicts the next slice's
    // coefficients (exactly, for linear factors) and the crossing
    // no longer confuses the assignment. Runs only after the plain
    // and z-sorted attempts fail, so existing results are untouched.
    auto attemptMatch = [&](bool predict) -> bool {
    std::vector<std::vector<T>> prev, prevPrev;
    for (const auto& g : good[0].fac) prev.push_back(flat(g));
    // perm[m][t] = index of the factor of slice m that matches factor t of the reference.
    std::vector<std::vector<int>> perm(good.size(), std::vector<int>(static_cast<std::size_t>(nFac), 0));
    for (int t = 0; t < nFac; ++t) perm[0][static_cast<std::size_t>(t)] = t;
    for (std::size_t m = 1; m < good.size(); ++m) {
        std::vector<std::vector<T>> cur;
        for (const auto& g : good[m].fac) cur.push_back(flat(g));
        // Reference vectors: the previous slice, or (round 677,
        // predictive attempt) the linear extrapolation in z from
        // the two previous matched slices.
        std::vector<std::vector<T>> ref = prev;
        if (predict && m >= 2 && good[m - 1].z != good[m - 2].z) {
            const T ratio = T(good[m].z - good[m - 1].z) / T(good[m - 1].z - good[m - 2].z);
            for (int t = 0; t < nFac; ++t)
                for (std::size_t p = 0; p < ref[static_cast<std::size_t>(t)].size(); ++p)
                    ref[static_cast<std::size_t>(t)][p] = prev[static_cast<std::size_t>(t)][p]
                        + (prev[static_cast<std::size_t>(t)][p] - prevPrev[static_cast<std::size_t>(t)][p]) * ratio;
        }
        std::vector<int> best(static_cast<std::size_t>(nFac), 0);
        long double bestCost = 1e300L;
        if (nFac <= 7) {
            std::vector<int> p(static_cast<std::size_t>(nFac));
            for (int t = 0; t < nFac; ++t) p[static_cast<std::size_t>(t)] = t;
            do {
                long double cost = 0;
                for (int t = 0; t < nFac; ++t) cost += dist2(ref[static_cast<std::size_t>(t)], cur[static_cast<std::size_t>(p[static_cast<std::size_t>(t)])]);
                if (cost < bestCost) { bestCost = cost; best = p; }
            } while (std::next_permutation(p.begin(), p.end()));
        } else {
            std::vector<char> used(static_cast<std::size_t>(nFac), 0);
            for (int t = 0; t < nFac; ++t) {
                long double bd = 1e300L; int bi = -1;
                for (int u = 0; u < nFac; ++u) if (!used[static_cast<std::size_t>(u)]) {
                    const long double dd = dist2(ref[static_cast<std::size_t>(t)], cur[static_cast<std::size_t>(u)]);
                    if (dd < bd) { bd = dd; bi = u; }
                }
                best[static_cast<std::size_t>(t)] = bi; used[static_cast<std::size_t>(bi)] = 1;
            }
        }
        perm[m] = best;
        std::vector<std::vector<T>> nprev(static_cast<std::size_t>(nFac));
        for (int t = 0; t < nFac; ++t) nprev[static_cast<std::size_t>(t)] = cur[static_cast<std::size_t>(best[static_cast<std::size_t>(t)])];
        prevPrev = std::move(prev);
        prev = std::move(nprev);
    }
    // (part 56) Refined nNeed: nNeed = dz+1 counts the degree in z of the
    // PRODUCT, but interpolation in z only needs (degree in z of the
    // largest factor)+1 nodes — and the degree in z of a factor is <= its total
    // degree, which is d minus the sum of the total degrees of the other factors.
    // Each total degree is >= the (x,y) degree of its slices (slicing only
    // erases terms in z), so with m_t = mode of the (x,y) degree of factor
    // t in the good slices, degree-z(F_t) <= d - sum_{u!=t} m_u holds. In the
    // case (x^10+y^10+z^10+1)*(x^9+y^9+z^9+1): dz = 19 (z^19 in the
    // product) asked for 20 slices, but only 11 good ones exist (|zj| <= 6,
    // the bigD guard skips the rest) — and the refined cap is
    // max(19-9, 19-10)+1 = 11, exactly the 11 there are. The mode with
    // relative 1e-9 threshold protects against an isolated spurious coefficient
    // (which would inflate m_t and shrink the cap); getting the cap too low
    // only makes the trySlots validation fail — it never returns a wrong
    // factor. When there are already >= nNeed slices, the old behavior is
    // preserved bit for bit (cut at nNeed).
    if (static_cast<int>(good.size()) >= nNeed) {
        good.resize(static_cast<std::size_t>(nNeed));
    } else {
        std::vector<int> mt(static_cast<std::size_t>(nFac), 0);
        for (int t = 0; t < nFac; ++t) {
            int freq[32] = {0};
            for (std::size_t m = 0; m < good.size(); ++m) {
                const auto& g = good[m].fac[static_cast<std::size_t>(perm[m][static_cast<std::size_t>(t)])];
                T mx = T(0);
                for (const auto& row : g) for (const T& v : row) mx = std::max(mx, std::abs(v));
                const T thr = T(1e-9) * std::max(T(1), mx);
                int dg = 0;
                for (std::size_t i = 0; i < g.size(); ++i)
                    for (std::size_t j = 0; j < g[i].size(); ++j)
                        if (std::abs(g[i][j]) > thr) dg = std::max(dg, static_cast<int>(i + j));
                if (dg < 32) ++freq[dg];
            }
            int bestD = 0, bestC = -1;
            for (int dg2 = 0; dg2 < 32; ++dg2)
                if (freq[dg2] > bestC) { bestC = freq[dg2]; bestD = dg2; }
            mt[static_cast<std::size_t>(t)] = bestD;
        }
        int nRef = 1;
        for (int t = 0; t < nFac; ++t) {
            int ssum = 0;
            for (int u = 0; u < nFac; ++u) if (u != t) ssum += mt[static_cast<std::size_t>(u)];
            nRef = std::max(nRef, d - ssum + 1);
        }
        if (static_cast<int>(good.size()) < nRef) return false;
        good.resize(static_cast<std::size_t>(nRef));
    }
    // Normalization per slot: each slice factor comes from the 2D
    // machinery already normalized (e.g.: monic in x), so a slot can be
    // 1 in all slices by an artifact of the normalization — and hide
    // that the true leading coefficient varies with z (e.g.: (z+1)x+y:
    // the slices (x+y) and (x+y/2) are monic in x, but the true
    // factor has coefficient (1+z)). The right slot is the one whose
    // coefficient is constant in the TRUE FACTOR, which is not seen
    // in the slices — so try each candidate slot (nonzero
    // positions of slice 0, i descending, j ascending, up to 4 per
    // factor, 256 combinations at most) and keep the first
    // combination whose product validation passes. With no valid
    // combination, the part returns false (clean error, never a wrong value).
    std::vector<std::vector<std::pair<int, int>>> cands(static_cast<std::size_t>(nFac));
    for (int t = 0; t < nFac; ++t) {
        const auto& g0 = good[0].fac[static_cast<std::size_t>(perm[0][static_cast<std::size_t>(t)])];
        for (int ii = static_cast<int>(g0.size()) - 1; ii >= 0 && cands[static_cast<std::size_t>(t)].size() < 4; --ii)
            for (std::size_t jj = 0; jj < g0[static_cast<std::size_t>(ii)].size() && cands[static_cast<std::size_t>(t)].size() < 4; ++jj)
                if (g0[static_cast<std::size_t>(ii)][jj] != T(0))
                    cands[static_cast<std::size_t>(t)].push_back({ii, static_cast<int>(jj)});
        if (cands[static_cast<std::size_t>(t)].empty()) return false;
    }
    std::vector<T> zs;
    for (const auto& sl : good) zs.push_back(sl.z);
    const T scS = std::max(T(1), pnorm3T<T>(s));
    // Tries a slot combination: normalizes, interpolates in z,
    // includes M(z) and the monomial prefactor, sorts and validates the product.
    auto trySlots = [&](const std::vector<std::pair<int, int>>& slots,
                        std::vector<std::vector<std::vector<std::vector<T>>>>& outFac, T& outLc) -> bool {
        std::vector<std::vector<std::vector<std::vector<T>>>> nrmF(good.size());
        std::vector<std::vector<T>> svv(good.size(), std::vector<T>(static_cast<std::size_t>(nFac), T(0)));
        for (int t = 0; t < nFac; ++t) {
            const int si = slots[static_cast<std::size_t>(t)].first;
            const int sj = slots[static_cast<std::size_t>(t)].second;
            for (std::size_t m = 0; m < good.size(); ++m) {
                const auto& gg = good[m].fac[static_cast<std::size_t>(perm[m][static_cast<std::size_t>(t)])];
                if (static_cast<std::size_t>(si) >= gg.size() || static_cast<std::size_t>(sj) >= gg[static_cast<std::size_t>(si)].size()) return false;
                const T v = gg[static_cast<std::size_t>(si)][static_cast<std::size_t>(sj)];
                if (v == T(0)) return false;
                std::vector<std::vector<T>> g2 = gg;
                for (auto& row : g2) for (T& x : row) x /= v;
                nrmF[m].push_back(std::move(g2));
                svv[m][static_cast<std::size_t>(t)] = v;
            }
        }
        std::vector<std::vector<std::vector<std::vector<T>>>> facL;
        for (int t = 0; t < nFac; ++t) {
            std::vector<std::vector<std::vector<T>>> g(nx, std::vector<std::vector<T>>(nyy, std::vector<T>(static_cast<std::size_t>(nNeed), T(0))));
            for (std::size_t i = 0; i < nx; ++i)
                for (std::size_t j = 0; j < nyy; ++j) {
                    std::vector<T> vals;
                    for (std::size_t m = 0; m < good.size(); ++m) {
                        const auto& gg = nrmF[m][static_cast<std::size_t>(t)];
                        vals.push_back(i < gg.size() && j < gg[i].size() ? gg[i][j] : T(0));
                    }
                    const std::vector<T> cf = interpNewtonT<T>(zs, vals);
                    for (std::size_t k = 0; k < cf.size() && k < g[i][j].size(); ++k) g[i][j][k] = cf[k];
                }
            ptrimTol3T<T>(g, T(1e-12) * scS);
            if (g.empty()) return false;
            facL.push_back(std::move(g));
        }
        // Factor M(z) in pure z, from m(zj) = lc_j * prod s_jt.
        {
            std::vector<T> mvals;
            for (std::size_t m = 0; m < good.size(); ++m) {
                T mv = good[m].lc;
                for (int t = 0; t < nFac; ++t) mv *= svv[m][static_cast<std::size_t>(t)];
                mvals.push_back(mv);
            }
            std::vector<T> mc = interpNewtonT<T>(zs, mvals);
            T scM = T(0);
            for (const T& v : mc) scM = std::max(scM, std::abs(v));
            for (T& v : mc) if (std::abs(v) <= T(1e-12) * std::max(T(1), scM)) v = T(0);
            while (!mc.empty() && mc.back() == T(0)) mc.pop_back();
            if (mc.empty()) return false;
            if (mc.size() > 1) {
                T lcM;
                std::vector<std::vector<T>> mfac;
                if (!factorPolyT<T>(mc, lcM, mfac)) return false;
                for (const auto& f1 : mfac) {
                    std::vector<std::vector<std::vector<T>>> g(1, std::vector<std::vector<T>>(1, f1));
                    facL.push_back(std::move(g));
                }
                (void)lcM;  // absorbed into the global lc of the validation below
            }
        }
        // Monomial prefactor as factors x, y, z.
        const std::vector<std::vector<std::vector<T>>> fx{{{T(0)}}, {{T(1)}}};
        const std::vector<std::vector<std::vector<T>>> fy{{{T(0)}, {T(1)}}};
        const std::vector<std::vector<std::vector<T>>> fz{{{T(0), T(1)}}};
        for (int t = 0; t < a; ++t) facL.push_back(fx);
        for (int t = 0; t < b; ++t) facL.push_back(fy);
        for (int t = 0; t < cz; ++t) facL.push_back(fz);
        if (facL.empty()) return false;
        // Canonical order of the factors (part 28, adapted to 3D): same
        // key quantized to 1e-9 relative over the 3D grid, with exact
        // tie-breaking — the order of the k-th factor stays independent of the mode.
        {
            auto coefAt = [](const std::vector<std::vector<std::vector<T>>>& g, std::size_t i, std::size_t j, std::size_t k) {
                if (i >= g.size() || j >= g[i].size() || k >= g[i][j].size()) return T(0);
                return g[i][j][k];
            };
            auto quantKey = [&](const std::vector<std::vector<std::vector<T>>>& g, T sc) {
                std::vector<long long> key;
                for (std::size_t i = 0; i < g.size(); ++i)
                    for (std::size_t j = 0; j < g[i].size(); ++j)
                        for (std::size_t k = 0; k < g[i][j].size(); ++k) {
                            const long double q = (long double)g[i][j][k] / (1e-9L * (long double)sc);
                            long long v = q > 4.0e18L ? (long long)4e18 : (q < -4.0e18L ? -(long long)4e18 : llround(q));
                            key.push_back(v);
                        }
                return key;
            };
            T scAll = T(1);
            for (const auto& g : facL)
                for (const auto& pl : g) for (const auto& row : pl) for (const T& v : row) scAll = std::max(scAll, std::abs(v));
            std::vector<std::vector<long long>> keys;
            keys.reserve(facL.size());
            for (const auto& g : facL) keys.push_back(quantKey(g, scAll));
            std::vector<std::size_t> idx(facL.size());
            for (std::size_t i = 0; i < idx.size(); ++i) idx[i] = i;
            std::sort(idx.begin(), idx.end(), [&](std::size_t p, std::size_t q) {
                if (keys[p] != keys[q]) return keys[p] < keys[q];
                const std::size_t nX = std::max(facL[p].size(), facL[q].size());
                std::size_t nY = 0, nZ = 0;
                for (const auto& g : {facL[p], facL[q]})
                    for (const auto& pl : g) { nY = std::max(nY, pl.size()); for (const auto& row : pl) nZ = std::max(nZ, row.size()); }
                for (std::size_t i = 0; i < nX; ++i)
                    for (std::size_t j = 0; j < nY; ++j)
                        for (std::size_t k = 0; k < nZ; ++k) {
                            const T va = coefAt(facL[p], i, j, k), vb = coefAt(facL[q], i, j, k);
                            if (va != vb) return va < vb;
                        }
                return false;
            });
            std::vector<std::vector<std::vector<std::vector<T>>>> sorted;
            sorted.reserve(facL.size());
            for (std::size_t i : idx) sorted.push_back(std::move(facL[i]));
            facL = std::move(sorted);
        }
        // Validation: outLc * product of the factors == c3.
        // checkProd computes the product, the lc (ratio at the largest |cc| with
        // nonzero product) and the maximum residual; accepts when the
        // residual stays below tolRel * sc. In tier 1 (strict,
        // 1e-6, old behavior) it requires exactly equal sizes;
        // in tier 2 the comparison is index by index (absent = 0).
        std::vector<std::vector<std::vector<T>>> cc = c3;
        ptrim3T<T>(cc);
        const T sc = std::max(T(1), pnorm3T<T>(cc));
        auto checkProd = [&](const std::vector<std::vector<std::vector<std::vector<T>>>>& fl,
                             T tolRel, bool strictSize, T& lcOut, T& resOut) -> bool {
            std::vector<std::vector<std::vector<T>>> pr{{{T(1)}}}, tp;
            for (const auto& g : fl) {
                if (g.empty()) return false;
                if (!pmulGrid3T<T>(pr, g, tp)) return false;
                pr = std::move(tp);
            }
            ptrim3T<T>(pr);
            T bestCc = T(0);
            bool haveLc = false;
            for (std::size_t i = 0; i < cc.size(); ++i)
                for (std::size_t j = 0; j < cc[i].size(); ++j)
                    for (std::size_t k = 0; k < cc[i][j].size(); ++k) {
                        const T pv = (i < pr.size() && j < pr[i].size() && k < pr[i][j].size()) ? pr[i][j][k] : T(0);
                        if (pv != T(0) && std::abs(cc[i][j][k]) > bestCc) { bestCc = std::abs(cc[i][j][k]); lcOut = cc[i][j][k] / pv; haveLc = true; }
                    }
            if (!haveLc) return false;
            resOut = T(0);
            const std::size_t nX = std::max(cc.size(), pr.size());
            for (std::size_t i = 0; i < nX; ++i) {
                const std::size_t nY = std::max(i < cc.size() ? cc[i].size() : std::size_t(0),
                                                i < pr.size() ? pr[i].size() : std::size_t(0));
                for (std::size_t j = 0; j < nY; ++j) {
                    const std::size_t nZ = std::max((i < cc.size() && j < cc[i].size()) ? cc[i][j].size() : std::size_t(0),
                                                    (i < pr.size() && j < pr[i].size()) ? pr[i][j].size() : std::size_t(0));
                    for (std::size_t k = 0; k < nZ; ++k) {
                        const T cv = (i < cc.size() && j < cc[i].size() && k < cc[i][j].size()) ? cc[i][j][k] : T(0);
                        const T pv = (i < pr.size() && j < pr[i].size() && k < pr[i][j].size()) ? pr[i][j][k] : T(0);
                        resOut = std::max(resOut, std::abs(lcOut * pv - cv));
                    }
                }
            }
            if (strictSize) {
                if (pr.size() != cc.size()) return false;
                for (std::size_t i = 0; i < cc.size(); ++i) {
                    if (pr[i].size() != cc[i].size()) return false;
                    for (std::size_t j = 0; j < cc[i].size(); ++j)
                        if (pr[i][j].size() != cc[i][j].size()) return false;
                }
            }
            return resOut <= tolRel * sc;
        };
        T lcL = T(0), resL = T(0);
        if (checkProd(facL, T(1e-6), true, lcL, resL)) { outFac = std::move(facL); outLc = lcL; return true; }
        // Tier 2 (part 41): relaxed validation + cleanup of the noise
        // inherited from the 2D slices. When the probe y0=-1 has nearly
        // coincident roots, the 2D factor of each slice carries spurious
        // coefficients ~1e-5 (measured: [x^0 y^1] = 1.57e-5 in the slice z=7 of the
        // septic) and interpolation in z amplifies to ~1e-4..4e-4
        // in the 3D factor — above the strict gate 1e-6*sc (product
        // residual 6.4e-3 in (x^7+y^7+z^7)*(x+y+z+1), with dz=8 and 9
        // slices). Tier 2 only tries when the pre-cleanup residual is
        // <= 2e-2*sc (a wrong slot combination differs by O(1),
        // not by 1e-2) and zeroes, in each factor, the coefficients up to the
        // threshold min(3*eta, 10% of the factor scale), where eta = resL /
        // scale of the product of the other factors estimates the noise in the
        // coefficients of this factor: the threshold is the noise scale, not that of the
        // magnitude — so it does not zero genuine coefficients 1 when
        // the scale is large (the trap of the 1e-9 cleanup reverted in
        // part 40). Measured in (x^7+y^7+z^7)*(x+y+z+1): largest spurious
        // 5.3e-3 with eta = 3.2e-3, and the largest genuine error (y^7) is
        // 3.7e-5 — there is a clean gap between noise and signal. The cleaned
        // product must pass the relaxed gate 1e-3*sc; otherwise the
        // combination is rejected as before.
        // (part 43b) Entry gate 2e-2 -> 5e-2: the changes of
        // part 43 in DK (evaluation in long double, Newton
        // polishing of 60 steps) raised the noise of the 2D grids of the
        // slices — the nonic factors now carry spurious coefficients
        // ~1e-3 absolute (before ~1e-5, part 41), and
        // interpolation in z widens them to a product residual of 0.032
        // in (x^9+y^9+z^9)*(x+y+z+1) (measured) — above the old
        // gate, but still 30x below O(1), which is how much a
        // wrong slot combination differs. The cleanup below (which
        // zeroes up to min(3*eta, 10% of the scale)) removes these spurious ones
        // and the cleaned product still has to pass the relaxed
        // gate 1e-3*sc — the entry gate only decides whether to try.
        if (resL > T(5e-2) * sc) return false;
        auto facS = facL;
        std::vector<T> mxF;
        for (const auto& g : facS) {
            T mx = T(0);
            for (const auto& pl : g) for (const auto& row : pl) for (const T& v : row) mx = std::max(mx, std::abs(v));
            mxF.push_back(mx);
        }
        std::vector<T> thrs;
        for (std::size_t t = 0; t < facS.size(); ++t) {
            T cof = T(1);
            for (std::size_t u = 0; u < facS.size(); ++u) if (u != t) cof *= std::max(T(1), mxF[u]);
            const T eta = resL / cof;
            // Threshold = 3x the noise scale (the largest spurious measured
            // was 5.3e-3 with eta = 3.2e-3), capped at 10% of the factor
            // scale — a coefficient above 10% of the maximum is
            // structural, never noise.
            const T thr = std::min(T(3) * eta, T(0.1) * std::max(T(1), mxF[t]));
            thrs.push_back(thr);
            ptrimTol3T<T>(facS[t], thr);
            if (facS[t].empty()) return false;
        }
        T lcS = T(0), resS = T(0);
        const bool okS = checkProd(facS, T(1e-3), false, lcS, resS);
        // (part 47) Snap to nearby integers: the zeroing above
        // only removes SMALL coefficients, but the noise of the 3D n=9
        // lives in a coefficient ~1 — the y^9 of the nonic factor comes out
        // 1.0005 instead of 1, and at 2.1^9 ≈ 794 that becomes +0.41 at the
        // point (0.3,2.1,-0.7), relative error 5.2e-4 in the product,
        // above the harness target 1e-4 (precise mode gives the same
        // 794.65 — it is not just double noise). The true factors
        // here have integer coefficients, so round each
        // coefficient to the nearest integer when the distance
        // is <= thr (the same noise scale) — and only accept the
        // "snapped" version if the product residual is SMALLER than that of the
        // zeroed-only version (or if only it passes the gate 1e-3*sc):
        // if the true coefficient is not an integer, the residual
        // grows and the original version is kept. It never worsens
        // acceptance — it only swaps the factor when the product becomes more
        // exact.
        auto facN = facS;
        bool snapOk = true;
        for (std::size_t t = 0; t < facN.size(); ++t) {
            for (auto& pl : facN[t]) for (auto& row : pl) for (T& v : row) {
                if (v == T(0)) continue;
                const T r = std::round(v);
                if (std::abs(v - r) <= thrs[t]) v = r;
            }
            ptrimTol3T<T>(facN[t], T(0));
            if (facN[t].empty()) { snapOk = false; break; }
        }
        if (snapOk) {
            T lcN = T(0), resN = T(0);
            if (checkProd(facN, T(1e-3), false, lcN, resN) && (!okS || resN < resS)) {
                outFac = std::move(facN); outLc = lcN; return true;
            }
        }
        if (okS) { outFac = std::move(facS); outLc = lcS; return true; }
        return false;
    };
    // Iterates the slot combinations (odometer; the first is the preferred one).
    std::vector<int> pick(static_cast<std::size_t>(nFac), 0);
    for (int combo = 0; combo < 256; ++combo) {
        std::vector<std::pair<int, int>> slots;
        for (int t = 0; t < nFac; ++t) slots.push_back(cands[static_cast<std::size_t>(t)][static_cast<std::size_t>(pick[static_cast<std::size_t>(t)])]);
        std::vector<std::vector<std::vector<std::vector<T>>>> outFac;
        T outLc = T(0);
        if (trySlots(slots, outFac, outLc)) { fac = std::move(outFac); lc = outLc; return true; }
        int t = 0;
        while (t < nFac) {
            if (++pick[static_cast<std::size_t>(t)] < static_cast<int>(cands[static_cast<std::size_t>(t)].size())) break;
            pick[static_cast<std::size_t>(t)] = 0; ++t;
        }
        if (t >= nFac) break;
    }
    return false;
    };
    if (attemptMatch(false)) return true;
    bool zSorted = true;
    for (std::size_t m = 1; m < good.size(); ++m)
        if (good[m].z < good[m - 1].z) zSorted = false;
    if (!zSorted) {
        std::sort(good.begin(), good.end(),
                  [](const Slice& u, const Slice& w) { return u.z < w.z; });
        if (attemptMatch(false)) return true;
    }
    // (round 677) Predictive matching on the z-sorted slices, then
    // descending: a crossing between the first two slices swaps the
    // tracks before prediction has two slices to extrapolate from,
    // but that crossing is late (and predicted) in the other
    // direction.
    if (attemptMatch(true)) return true;
    std::sort(good.begin(), good.end(),
              [](const Slice& u, const Slice& w) { return u.z > w.z; });
    if (attemptMatch(true)) return true;
    return false;
}
// Number of irreducible factors of a non-homogeneous polynomial in
// x, y, z (counting multiplicity); -1 when it does not factor by this part.
template <typename T> inline int Engine::factorCountNonHom3T(Id f) const {
    std::vector<std::vector<std::vector<T>>> c;
    if (!polyCoef3T<T>(f, c)) return -1;
    T lc;
    std::vector<std::vector<std::vector<std::vector<T>>>> fac;
    if (!factorNonHom3T<T>(c, lc, fac)) return -1;
    return static_cast<int>(fac.size());
}
// ======== item 3, part 37 (round 694): structural multivariate spine ========
// Multivariate factor() refused cleanly past total degree ~20 for
// power/product-shaped trees -- (x+y)^21, (x+y+z)^21, (x^2+y^2)^11,
// (x-y)^11*(x+y)^11, (x+y+1)^21 -- even though each leaf factors
// trivially at its own small degree: the grid routes cap out (the
// non-homogeneous 3D route at total degree 20, the 2D probe paths
// likewise) and the homogeneous quotient goes through the numeric
// core alone, without the exact-tree route the univariate CLI has.
// This is the multivariate analogue of the univariate structural
// route (rounds 692-693): factor the Mul/PowI/Neg/Div-by-constant
// spine recursively, each leaf polynomial by the existing grid
// routes (separable, 2D, homogeneous 3D, non-homogeneous 3D), and
// validate the assembled list against the expanded grid. It runs
// only after every existing route has failed, so every case that
// already factored stays byte-identical by construction. Total
// degree is capped at 64, matching the univariate ceiling; anything
// else refuses cleanly, never a wrong count.
template <typename T> inline bool Engine::factorStructMulT(
        Id f, T& lc, std::vector<std::vector<std::vector<std::vector<T>>>>& fac) const {
    using Grid = std::vector<std::vector<std::vector<T>>>;
    Grid c;
    if (!polyCoef3T<T>(f, c, 0, 64)) return false;
    ptrim3T<T>(c);
    if (c.empty()) return false;
    auto gridDeg = [](const Grid& g) {
        int d = -1;
        for (std::size_t i = 0; i < g.size(); ++i)
            for (std::size_t j = 0; j < g[i].size(); ++j)
                for (std::size_t k = 0; k < g[i][j].size(); ++k)
                    if (g[i][j][k] != T(0)) d = std::max(d, static_cast<int>(i + j + k));
        return d;
    };
    const int totDeg = gridDeg(c);
    if (totDeg < 1 || totDeg > 64) return false;
    // Spine qualification: a PowI(n>=2) over a variable-dependent
    // base, or at least two variable-dependent multiplicative leaves.
    // A single leaf would only retry the routes that just failed.
    std::function<int(Id, int, bool&)> spine = [&](Id i, int depth, bool& hasPow) -> int {
        if (depth > 200 || (!t[i].hasX && !t[i].hasY)) return 0;
        const Node nd = t[i];
        switch (nd.op) {
            case Op::Mul: {
                const int s = spine(nd.a, depth + 1, hasPow) + spine(nd.b, depth + 1, hasPow);
                return s > 2 ? 2 : s;
            }
            case Op::PowI:
                if (nd.n >= 2) hasPow = true;
                return spine(nd.a, depth + 1, hasPow);
            case Op::Div: return spine(nd.a, depth + 1, hasPow);
            case Op::Neg: return spine(nd.a, depth + 1, hasPow);
            default: return 1;
        }
    };
    bool hasPow = false;
    const int leaves = spine(f, 0, hasPow);
    if (!hasPow && leaves < 2) return false;
    std::function<bool(Id, int, T&, std::vector<Grid>&)> solve =
        [&](Id i, int depth, T& lco, std::vector<Grid>& fo) -> bool {
        if (depth > 200) return false;
        const Node nd = t[i];
        switch (nd.op) {
            case Op::Const:
                lco = static_cast<T>(nd.v);
                fo.clear();
                return lco != T(0) && std::isfinite(lco);
            case Op::Neg:
                if (!solve(nd.a, depth + 1, lco, fo)) return false;
                lco = -lco;
                return true;
            case Op::Div: {
                // hasY also covers z (VarZ sets it), as in polyCoef3T.
                if (t[nd.b].hasX || t[nd.b].hasY) return false;
                if (!solve(nd.a, depth + 1, lco, fo)) return false;
                const T dv = static_cast<T>(t[nd.b].v);
                if (dv == T(0)) return false;
                lco /= dv;
                return lco != T(0) && std::isfinite(lco);
            }
            case Op::Mul: {
                T l1, l2;
                std::vector<Grid> f1, f2;
                if (!solve(nd.a, depth + 1, l1, f1) || !solve(nd.b, depth + 1, l2, f2))
                    return false;
                lco = l1 * l2;
                fo = std::move(f1);
                fo.insert(fo.end(), std::make_move_iterator(f2.begin()),
                          std::make_move_iterator(f2.end()));
                return lco != T(0) && std::isfinite(lco) && fo.size() <= 128;
            }
            case Op::PowI: {
                if (nd.n < 1 || nd.n > 64) return false;
                T lb;
                std::vector<Grid> fb;
                if (!solve(nd.a, depth + 1, lb, fb)) return false;
                if (fb.size() * static_cast<std::size_t>(nd.n) > 128) return false;
                lco = T(1);
                for (int k = 0; k < nd.n; ++k) lco *= lb;
                fo.clear();
                for (int k = 0; k < nd.n; ++k) fo.insert(fo.end(), fb.begin(), fb.end());
                return lco != T(0) && std::isfinite(lco);
            }
            default: break;
        }
        // Leaf polynomial: existing grid routes at its own degree.
        Grid g;
        if (!polyCoef3T<T>(i, g, 0, 64)) return false;
        ptrim3T<T>(g);
        if (g.empty()) return false;
        if (gridDeg(g) == 0) {  // constant leaf, e.g. (2+3)*(x+y)^21
            lco = g[0][0][0];
            fo.clear();
            return lco != T(0) && std::isfinite(lco);
        }
        std::vector<std::pair<int, std::vector<T>>> sepFac;
        if (factorSep3T<T>(g, lco, sepFac)) {
            fo.clear();
            for (const auto& fv : sepFac) {
                Grid gr(1, std::vector<std::vector<T>>(1, std::vector<T>(1, T(0))));
                if (fv.first == 0) {
                    gr.assign(fv.second.size(), std::vector<std::vector<T>>(1, std::vector<T>(1, T(0))));
                    for (std::size_t k = 0; k < fv.second.size(); ++k) gr[k][0][0] = fv.second[k];
                } else if (fv.first == 1) {
                    gr.assign(1, std::vector<std::vector<T>>(fv.second.size(), std::vector<T>(1, T(0))));
                    for (std::size_t k = 0; k < fv.second.size(); ++k) gr[0][k][0] = fv.second[k];
                } else {
                    gr.assign(1, std::vector<std::vector<T>>(1, fv.second));
                }
                fo.push_back(std::move(gr));
            }
            return !fo.empty();
        }
        if (factorMul2T<T>(g, lco, fo)) return true;
        if (factorHom3T<T>(g, lco, fo)) return true;
        if (factorNonHom3T<T>(g, lco, fo)) return true;
        return false;
    };
    T lcTry;
    std::vector<Grid> facTry;
    if (!solve(f, 0, lcTry, facTry) || facTry.empty()) return false;
    int degSum = 0;
    for (const Grid& g : facTry) {
        const int d = gridDeg(g);
        if (d < 1) return false;
        degSum += d;
    }
    if (degSum != totDeg) return false;
    // Canonical order, as in factorMul2T's tryAccept: quantised key
    // (1e-9 relative to a common scale) so the k-th factor does not
    // flip between standard and precise modes on interpolation noise.
    {
        std::size_t mx = 0, my = 0, mz = 0;
        T scAll = T(1);
        for (const Grid& g : facTry) {
            mx = std::max(mx, g.size());
            for (const auto& pl : g) {
                my = std::max(my, pl.size());
                for (const auto& row : pl) {
                    mz = std::max(mz, row.size());
                    for (const T& v : row) scAll = std::max(scAll, std::abs(v));
                }
            }
        }
        auto coefAt = [](const Grid& g, std::size_t i, std::size_t j, std::size_t k) {
            if (i >= g.size() || j >= g[i].size() || k >= g[i][j].size()) return T(0);
            return g[i][j][k];
        };
        std::vector<std::vector<long long>> keys;
        for (const Grid& g : facTry) {
            std::vector<long long> key{gridDeg(g)};
            for (std::size_t i = 0; i < mx; ++i)
                for (std::size_t j = 0; j < my; ++j)
                    for (std::size_t k = 0; k < mz; ++k) {
                        const long double q = (long double)coefAt(g, i, j, k) /
                                              (1e-9L * (long double)scAll);
                        key.push_back(q > 4.0e18L ? (long long)4e18
                                      : q < -4.0e18L ? -(long long)4e18 : llround(q));
                    }
            keys.push_back(std::move(key));
        }
        std::vector<std::size_t> idx(facTry.size());
        for (std::size_t i = 0; i < idx.size(); ++i) idx[i] = i;
        std::sort(idx.begin(), idx.end(), [&](std::size_t a, std::size_t b) {
            if (keys[a] != keys[b]) return keys[a] < keys[b];
            for (std::size_t i = 0; i < mx; ++i)
                for (std::size_t j = 0; j < my; ++j)
                    for (std::size_t k = 0; k < mz; ++k) {
                        const T va = coefAt(facTry[a], i, j, k);
                        const T vb = coefAt(facTry[b], i, j, k);
                        if (va != vb) return va < vb;
                    }
            return false;
        });
        std::vector<Grid> sorted;
        sorted.reserve(facTry.size());
        for (std::size_t i : idx) sorted.push_back(std::move(facTry[i]));
        facTry = std::move(sorted);
    }
    // Validation: lc * product of the factors == expanded grid.
    // Balanced product first, sequential as fallback, then point
    // evaluation above degree 20 -- the same ladder as factorMul2T's
    // tryAccept, where the coefficient product itself is the
    // ill-conditioned step at high degree.
    const T sc = std::max(T(1), pnorm3T<T>(c));
    auto prodMatches = [&](Grid prod) {
        ptrim3T<T>(prod);
        if (prod.size() != c.size()) return false;
        for (std::size_t i = 0; i < c.size(); ++i) {
            if (prod[i].size() != c[i].size()) return false;
            for (std::size_t j = 0; j < c[i].size(); ++j) {
                if (prod[i][j].size() != c[i][j].size()) return false;
                for (std::size_t k = 0; k < c[i][j].size(); ++k)
                    if (std::abs(lcTry * prod[i][j][k] - c[i][j][k]) > T(1e-6) * sc)
                        return false;
            }
        }
        return true;
    };
    bool ok = false;
    {
        std::vector<Grid> level = facTry;
        bool mulOk = true;
        while (mulOk && level.size() > 1) {
            std::vector<Grid> next;
            for (std::size_t i = 0; i + 1 < level.size(); i += 2) {
                Grid tmp;
                if (!pmulGrid3T<T>(level[i], level[i + 1], tmp, 64)) { mulOk = false; break; }
                next.push_back(std::move(tmp));
            }
            if (mulOk && level.size() % 2 == 1) next.push_back(level.back());
            level = std::move(next);
        }
        if (mulOk && !level.empty()) ok = prodMatches(level[0]);
    }
    if (!ok) {
        Grid prod{{{T(1)}}}, tmp;
        bool mulOk = true;
        for (const Grid& g : facTry) {
            if (!pmulGrid3T<T>(prod, g, tmp, 64)) { mulOk = false; break; }
            prod = std::move(tmp);
        }
        if (mulOk) ok = prodMatches(prod);
    }
    if (!ok) {
        if (totDeg <= 20) return false;
        static const T pts[10][3] = {{T(0.3), T(1.7), T(-0.9)}, {T(1), T(2), T(3)}, {T(2), T(-1), T(0.5)},
                                     {T(-1.5), T(0.25), T(2)}, {T(0), T(1), T(1)}, {T(3), T(3), T(3)},
                                     {T(0.5), T(0.5), T(0.5)}, {T(2), T(2), T(-2)}, {T(-0.7), T(1.3), T(0.9)},
                                     {T(1.1), T(-0.4), T(-1.9)}};
        for (const auto& pt : pts) {
            T sc0 = T(0);
            const T v0 = eval3T<T>(c, pt[0], pt[1], pt[2], sc0);
            T vp = lcTry;
            for (const Grid& g : facTry) {
                T scg = T(0);
                vp *= eval3T<T>(g, pt[0], pt[1], pt[2], scg);
            }
            if (!std::isfinite(v0) || !std::isfinite(vp)) return false;
            if (std::abs(v0 - vp) > T(1e-9) * std::max(T(1), std::max(sc0, std::abs(vp))))
                return false;
        }
    }
    lc = lcTry;
    fac = std::move(facTry);
    return true;
}
