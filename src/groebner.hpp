// groebner.hpp -- inline definitions of struct Engine members declared
// in symbolic.hpp (split phase 2, round 521).
// 2D/3D GCD, Groebner bases, gsolve/gcsolve.
// Included by symbolic.hpp after the class definition; not a standalone header.
// simplify(f) for a separable rational function in x, y, z: cancels, in
// each variable, the GCD of the monic parts of N and D (polyGCDT) and
// returns the rebuilt N'/D' (D' with scalar 1). With no cancellation,
// or f not separable, returns f unchanged (without rebuilding the node).
// Validation: N' * D == N * D' at 8 points (eval3T, 1e-6 of scale).
template <typename T> inline Id Engine::simplifyRatSep3T(Id f) {
    std::vector<std::vector<std::vector<T>>> N, D;
    if (!ratCoef3T<T>(f, N, D)) return f;
    ptrim3T<T>(N);
    ptrim3T<T>(D);
    if (D.empty() || pnorm3T<T>(D) == T(0)) return f;
    if (N.empty() || pnorm3T<T>(N) == T(0)) return cst(T(0));  // round 760
    if (D.size() == 1 && D[0].size() == 1 && D[0][0].size() == 1) return f;  // polynomial: nothing to cancel
    T sN, sD;
    std::vector<T> Nx, Ny, Nz, Dx, Dy, Dz;
    if (!separable3T<T>(N, sN, Nx, Ny, Nz)) return f;
    if (!separable3T<T>(D, sD, Dx, Dy, Dz)) return f;
    bool changed = false;
    std::vector<T>* nps[3] = {&Nx, &Ny, &Nz};
    std::vector<T>* dps[3] = {&Dx, &Dy, &Dz};
    for (int v = 0; v < 3; ++v) {
        std::vector<T>& np = *nps[static_cast<std::size_t>(v)];
        std::vector<T>& dp = *dps[static_cast<std::size_t>(v)];
        if (np.size() <= 1 || dp.size() <= 1) continue;
        std::vector<T> G = polyGCDT<T>(np, dp);
        if (G.empty()) return f;  // Euclid failure
        if (G.size() <= 1) continue;  // trivial GCD in this variable
        const T scn = polyNormT<T>(np), scd = polyNormT<T>(dp);
        auto qN = polyDivModT<T>(np, G);
        auto qD = polyDivModT<T>(dp, G);
        if (!qN.second.empty() && !pzero(qN.second) && polyNormT<T>(qN.second) > T(1e-9) * scn) return f;
        if (!qD.second.empty() && !pzero(qD.second) && polyNormT<T>(qD.second) > T(1e-9) * scd) return f;
        np = qN.first;
        dp = qD.first;
        ptrim(np);
        ptrim(dp);
        changed = true;
    }
    if (!changed) return f;
    // N' with scalar sN/sD, D' with scalar 1 (D' scalar-monic).
    if (sD == T(0) || !std::isfinite(sD)) return f;
    std::vector<std::vector<std::vector<T>>> Np = outer3T<T>(sN / sD, Nx, Ny, Nz);
    std::vector<std::vector<std::vector<T>>> Dp = outer3T<T>(T(1), Dx, Dy, Dz);
    static const T pts[8][3] = {{T(0.3), T(1.7), T(-0.9)}, {T(1), T(2), T(3)}, {T(2), T(-1), T(0.5)},
                                {T(-1.5), T(0.25), T(2)}, {T(0), T(1), T(1)}, {T(3), T(3), T(3)},
                                {T(0.5), T(0.5), T(0.5)}, {T(2), T(2), T(-2)}};
    for (const auto& pt : pts) {
        T s1 = T(0), s2 = T(0), s3 = T(0), s4 = T(0);
        const T v1 = eval3T<T>(Np, pt[0], pt[1], pt[2], s1) * eval3T<T>(D, pt[0], pt[1], pt[2], s2);
        const T v2 = eval3T<T>(N, pt[0], pt[1], pt[2], s3) * eval3T<T>(Dp, pt[0], pt[1], pt[2], s4);
        if (std::abs(v1 - v2) > T(1e-6) * (s1 * s2 + s3 * s4 + T(1))) return f;
    }
    if (Dp.size() == 1 && Dp[0].size() == 1 && Dp[0][0].size() == 1) return fromCoef3T<T>(Np);
    return dv(fromCoef3T<T>(Np), fromCoef3T<T>(Dp));
}

// ======== item 11 (algebraic core), part 16: multivariate GCD in 2 variables ========
// GCD of two polynomials in x and y by evaluation-interpolation (Brown):
// evaluate at y = y0 and take the univariate GCD in x (polyGCDT);
// the x-degree of the GCD is the mode of the image degrees (bad points
// give a larger or smaller degree, rarely the same); each coefficient of
// x^i of the monic GCD is a rational function in y, which becomes a polynomial
// on multiplying by the leading x-coefficient of A (lc_x(A) =
// lc_x(G) * lc_x(A'), since A = G * A') -- then interpolate
// H = G * lc_x(A') at enough points and divide H by its
// x-content (GCD in y of the coefficients) to recover G
// primitive in x. Validation: G divides A and B exactly (negligible
// remainder, 1e-9 of scale). If G divides A and B and has the x-degree
// of the GCD, then G = GCD up to a constant (any common divisor
// divides the GCD; the y-factor vanishes in the content). Failure of any
// step -> {} and the caller leaves f unchanged: never a wrong GCD.
// Not the forbidden polynomial by-parts rule (rounds 7/8) -- it is
// polynomial algebra, with no cancelling expansion. Guards: degree
// <= 12 in each variable and total degree <= 20 (as in the 2D groebner).
template <typename T> inline T Engine::eval2T(const std::vector<std::vector<T>>& c, T x, T y, T& sc) {
    T v = T(0); sc = T(0);
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j) {
            T xp = T(1), yp = T(1);
            for (std::size_t q = 0; q < i; ++q) xp *= x;
            for (std::size_t q = 0; q < j; ++q) yp *= y;
            const T term = c[i][j] * xp * yp;
            v += term; sc += std::abs(term);
        }
    return v;
}
// Evaluate the 2D grid at y = y0: coefficients of the polynomial in x.
template <typename T> inline std::vector<T> Engine::evalY2T(const std::vector<std::vector<T>>& p, T y0) {
    std::vector<T> r(p.size(), T(0));
    for (std::size_t i = 0; i < p.size(); ++i) {
        T acc = T(0);
        for (int j = static_cast<int>(p[i].size()) - 1; j >= 0; --j) acc = acc * y0 + p[i][static_cast<std::size_t>(j)];
        r[i] = acc;
    }
    ptrim(r);
    return r;
}
// Newton interpolation (divided differences) with conversion to
// the power basis in y.
template <typename T> inline std::vector<T> Engine::interpNewtonT(const std::vector<T>& ys, const std::vector<T>& vs) {
    const std::size_t n = ys.size();
    std::vector<T> d = vs;
    for (std::size_t j = 1; j < n; ++j)
        for (std::size_t i = n - 1; i >= j; --i)
            d[i] = (d[i] - d[i - 1]) / (ys[i] - ys[i - j]);
    std::vector<T> r{T(0)};
    std::vector<T> basis{T(1)};
    for (std::size_t i = 0; i < n; ++i) {
        if (r.size() < basis.size()) r.resize(basis.size(), T(0));
        for (std::size_t k = 0; k < basis.size(); ++k) r[k] += d[i] * basis[k];
        std::vector<T> nb(basis.size() + 1, T(0));
        for (std::size_t k = 0; k < basis.size(); ++k) {
            nb[k] += -ys[i] * basis[k];
            nb[k + 1] += basis[k];
        }
        basis = std::move(nb);
    }
    ptrim(r);
    return r;
}
// Divide A by B as polynomials in x with coefficients in R[y]:
// each step divides the leading coefficient in y (polyDivModT) and requires
// a negligible remainder (1e-9 of scale) -- false when the division is not
// exact. Returns {Q, R} by parameter.
template <typename T> inline bool Engine::polyDivMod2XT(const std::vector<std::vector<T>>& A,
                                                const std::vector<std::vector<T>>& B,
                                                std::vector<std::vector<T>>& Q,
                                                std::vector<std::vector<T>>& R) {
    Q.clear(); R.clear();
    std::vector<std::vector<T>> b = B;
    ptrim2T(b);
    if (b.empty()) return false;
    const int db = static_cast<int>(b.size()) - 1;
    std::vector<T> lc = b[static_cast<std::size_t>(db)];
    ptrim(lc);
    if (lc.empty()) return false;
    const T scL = polyNormT<T>(lc);
    if (scL == T(0) || !std::isfinite(scL)) return false;
    std::vector<std::vector<T>> r = A;
    ptrim2T(r);
    const int da = static_cast<int>(r.size()) - 1;
    if (da < db) { Q = {{T(0)}}; R = r; return true; }
    Q.assign(static_cast<std::size_t>(da - db + 1), std::vector<T>());
    for (int k = da - db; k >= 0; --k) {
        if (static_cast<int>(r.size()) - 1 < k + db) continue;
        std::vector<T> rc = r[static_cast<std::size_t>(k + db)];
        ptrim(rc);
        if (rc.empty()) continue;
        auto qr = polyDivModT<T>(rc, lc);
        if (!qr.second.empty() && !pzero(qr.second) &&
            polyNormT<T>(qr.second) > T(1e-9) * std::max(polyNormT<T>(rc), scL)) return false;
        std::vector<T> q = qr.first;
        ptrim(q);
        Q[static_cast<std::size_t>(k)] = q;
        for (int i = 0; i <= db; ++i) {
            const std::vector<T> term = pmul<T>(q, b[static_cast<std::size_t>(i)]);
            std::vector<T>& row = r[static_cast<std::size_t>(k + i)];
            if (row.size() < term.size()) row.resize(term.size(), T(0));
            for (std::size_t j = 0; j < term.size(); ++j) row[j] -= term[j];
        }
        for (T& v : r[static_cast<std::size_t>(k + db)]) v = T(0);
        ptrim2T(r);
    }
    ptrim2T(Q);
    R = r;
    return true;
}
// ======== item 11 (algebraic core), part 35: step 4b in the GCD in
// 2 variables -- the interpolated GCD is only the primitive part in x; the
// true GCD multiplies it by c = gcd(cont_x(A), cont_x(B)),
// where cont_x is the GCD in y of all x-coefficients (same
// correction as part 34 in 3D; without it, an x-imprimitive GCD,
// e.g. (y-1)(x+1), came out as just (x+1) and simplify left 0/0
// at the removable point). Validation (step 5, exact division) stays
// as a safety net: any error here returns {}.
template <typename T> inline std::vector<std::vector<T>> Engine::polyGCD2TImpl(const std::vector<std::vector<T>>& Ain,
                                                                       const std::vector<std::vector<T>>& Bin) {
    std::vector<std::vector<T>> A = Ain, B = Bin;
    ptrim2T(A); ptrim2T(B);
    if (A.empty() || B.empty()) return {};
    auto degX = [](const std::vector<std::vector<T>>& p) { return static_cast<int>(p.size()) - 1; };
    auto degY = [](const std::vector<std::vector<T>>& p) {
        std::size_t m = 0;
        for (const auto& row : p) m = std::max(m, row.size());
        return static_cast<int>(m) - 1;
    };
    const int dax = degX(A), day = degY(A), dbx = degX(B), dby = degY(B);
    // r697: per-variable cap 12 -> 24 and the old bounding-box sum
    // (dax + day <= 20, which refused even x^12 - y^12) replaced by
    // the true total degree <= 32. Interpolation points grow with
    // day, but the exact-division validation below still guards
    // every result: failure returns {} and f stays unchanged.
    if (dax > 24 || day > 24 || dbx > 24 || dby > 24) return {};
    auto totDeg2 = [](const std::vector<std::vector<T>>& p) {
        int m = 0;
        for (std::size_t i = 0; i < p.size(); ++i)
            for (std::size_t j = 0; j < p[i].size(); ++j)
                if (p[i][j] != T(0)) m = std::max(m, static_cast<int>(i + j));
        return m;
    };
    if (totDeg2(A) > 32 || totDeg2(B) > 32) return {};
    if ((dax == 0 && day == 0) || (dbx == 0 && dby == 0)) return {{T(1)}};  // one of them constant: trivial GCD
    // 1) x-degree of the GCD: mode of the image degrees at 5 points.
    const T yprobe[5] = {T(0.7), T(1.3), T(-0.9), T(2.1), T(0.31)};
    int votes[25] = {};  // r697: x-degree cap 12 -> 24
    for (T y0 : yprobe) {
        const std::vector<T> ax = evalY2T<T>(A, y0), bx = evalY2T<T>(B, y0);
        if (ax.empty() || bx.empty()) continue;
        const std::vector<T> g = polyGCDT<T>(ax, bx);
        if (g.empty()) continue;
        const int d = static_cast<int>(g.size()) - 1;
        if (d >= 0 && d <= 24) votes[d]++;
    }
    int m = -1, best = 0;
    for (int d = 0; d <= 24; ++d) if (votes[d] > best) { best = votes[d]; m = d; }
    if (m < 0 || best < 3) return {};  // no consensus
    if (m == 0) return {{T(1)}};  // trivial GCD
    // 2) interpolation points: N = min(day,dby) + day + 1 (bound on the
    // y-degree of H = G * lc_x(A')); candidates y_j = 0.31 + 0.83*j,
    // equally spaced on the interval -- Chebyshev points were tried
    // and REVERTED: they cluster at one end of the interval and
    // recovering the coefficients in the power basis in y requires
    // catastrophic cancellation (the error in x^6-y^6 rose from 2.2e-12
    // to 1.5e-10 and the precise one of x^4-y^4 from 3.3e-18 to 1.3e-13).
    // r698: tighter grid bound. H = lc_x(A) * G_monic, and
    // lc_x(G) divides lc_x(A), so deg_y H_i <= deg_y lc_x(A) +
    // min(day, dby) -- the actual degree of the leading x
    // coefficient, not day. When lc_x(A) is constant (the common
    // monic-in-x case, e.g. (x+y)^n*(x-y) over (x+y)^n*(x+y)) the
    // grid shrinks from 2n+3 to n+2 points: fewer, tamer points,
    // far less Newton noise amplification. Validation unchanged.
    const std::vector<T> lcA = A[static_cast<std::size_t>(dax)];
    int degLcY = 0;
    for (int k = static_cast<int>(lcA.size()) - 1; k >= 0; --k)
        if (lcA[static_cast<std::size_t>(k)] != T(0)) { degLcY = k; break; }
    const int N = std::min(day, dby) + degLcY + 1;
    std::vector<T> ys;
    std::vector<std::vector<T>> hs;
    ys.reserve(static_cast<std::size_t>(N));
    hs.reserve(static_cast<std::size_t>(N));
    for (int j = 0; static_cast<int>(ys.size()) < N && j < N + 10; ++j) {
        // r697: for day > 8 (new territory; old scope keeps the
        // original points byte-identical) the positive ray reaches
        // y ~ 15+ and h_i(y) values ~1e7+ drown the Newton divided
        // differences -- x^12-y^12 failed validation. Symmetric
        // small-step points keep |y| <= ~6 and values tame; bad
        // points are skipped as before, validation still guards.
        const T y0 = day > 8 ? T(0.13) + std::min(T(0.41), T(7) / T(N)) * (T(j) - T(N - 1) / T(2))
                             : T(0.31) + T(0.83) * T(j);
        const std::vector<T> ax = evalY2T<T>(A, y0), bx = evalY2T<T>(B, y0);
        if (ax.empty() || bx.empty()) continue;
        std::vector<T> g = polyGCDT<T>(ax, bx);
        if (g.empty() || static_cast<int>(g.size()) - 1 != m) continue;  // bad point
        T lcv = T(0);
        for (int k = static_cast<int>(lcA.size()) - 1; k >= 0; --k) lcv = lcv * y0 + lcA[static_cast<std::size_t>(k)];
        if (lcv == T(0)) continue;
        for (T& v : g) v *= lcv;
        ys.push_back(y0);
        hs.push_back(g);
    }
    if (static_cast<int>(ys.size()) < N) return {};
    // 3) interpolate each coefficient h_i(y), i = 0..m.
    std::vector<std::vector<T>> H(static_cast<std::size_t>(m) + 1);
    for (int i = 0; i <= m; ++i) {
        std::vector<T> vs(static_cast<std::size_t>(N));
        for (int j = 0; j < N; ++j) vs[static_cast<std::size_t>(j)] = hs[static_cast<std::size_t>(j)][static_cast<std::size_t>(i)];
        std::vector<T> coef = interpNewtonT<T>(ys, vs);
        T mx = T(0);
        for (T v : coef) mx = std::max(mx, std::abs(v));
        for (T& v : coef) if (std::abs(v) <= T(1e-9) * mx) v = T(0);
        ptrim(coef);
        H[static_cast<std::size_t>(i)] = coef;
    }
    ptrim2T(H);
    if (H.empty() || static_cast<int>(H.size()) - 1 != m) return {};
    // 4) x-content: GCD in y of all coefficients h_i.
    // (A coefficient can be the zero polynomial {0} -- ptrim keeps
    // 1 element -- and polyGCDT refuses a zero input: skip with pzero,
    // not only with empty; without this, every GCD with a missing
    // power of x, e.g. x^2-y^2, failed here.)
    std::vector<T> cont;
    bool first = true;
    for (int i = 0; i <= m; ++i) {
        std::vector<T> c = H[static_cast<std::size_t>(i)];
        ptrim(c);
        if (c.empty() || pzero(c)) continue;
        if (first) { cont = c; first = false; }
        else {
            cont = polyGCDT<T>(cont, c);
            if (cont.empty()) return {};
        }
    }
    if (first) return {};  // zero H
    std::vector<std::vector<T>> G = H;
    const T scH = pnorm2T<T>(H);
    for (int i = 0; i <= m; ++i) {
        std::vector<T> c = H[static_cast<std::size_t>(i)];
        if (c.empty() || pzero(c)) { G[static_cast<std::size_t>(i)].clear(); continue; }
        auto qr = polyDivModT<T>(c, cont);
        if (!qr.second.empty() && !pzero(qr.second) && polyNormT<T>(qr.second) > T(1e-9) * scH) return {};
        G[static_cast<std::size_t>(i)] = qr.first;
        ptrim(G[static_cast<std::size_t>(i)]);
    }
    ptrim2T(G);
    if (G.empty()) return {};
    // 4b) x-content of A and B: the G above is the GCD of the primitive
    // parts in x; the true GCD multiplies it by
    // c = gcd(cont_x(A), cont_x(B)), where cont_x is the GCD in y
    // of all x-coefficients (same bug as part 34, which
    // fixed the 3D case: an x-imprimitive GCD, e.g. (y-1)(x+1),
    // came out as just (x+1) and simplify left 0/0 at the removable
    // point).
    {
        std::vector<T> cA, cB;
        bool fA = true, fB = true;
        for (int i = 0; i <= dax; ++i) {
            std::vector<T> c = A[static_cast<std::size_t>(i)];
            ptrim(c);
            if (c.empty() || pzero(c)) continue;
            if (fA) { cA = c; fA = false; }
            else { cA = polyGCDT<T>(cA, c); if (cA.empty()) return {}; }
        }
        for (int i = 0; i <= dbx; ++i) {
            std::vector<T> c = B[static_cast<std::size_t>(i)];
            ptrim(c);
            if (c.empty() || pzero(c)) continue;
            if (fB) { cB = c; fB = false; }
            else { cB = polyGCDT<T>(cB, c); if (cB.empty()) return {}; }
        }
        if (fA || fB) return {};
        const std::vector<T> c = polyGCDT<T>(cA, cB);
        if (c.empty()) return {};
        if (c.size() > 1) {
            for (int i = 0; i <= m; ++i) {
                const std::vector<T>& r = G[static_cast<std::size_t>(i)];
                if (r.empty() || pzero(r)) { G[static_cast<std::size_t>(i)].clear(); continue; }
                std::vector<T> prod(r.size() + c.size() - 1, T(0));
                for (std::size_t a = 0; a < r.size(); ++a)
                    for (std::size_t b = 0; b < c.size(); ++b)
                        prod[a + b] += r[a] * c[b];
                G[static_cast<std::size_t>(i)] = prod;
                ptrim(G[static_cast<std::size_t>(i)]);
            }
            ptrim2T(G);
            if (G.empty()) return {};
        }
    }
    // 5) validation: G divides A and B exactly.
    // r698: try an integer-snapped G first (interpolation noise
    // leaves 0.99999999999994-style coefficients; exact integer
    // GCDs snap clean). The snapped candidate must pass the same
    // exact-division validation; if it does not, the original G
    // path below runs unchanged -- no regression is possible.
    const T scA = pnorm2T<T>(A), scB = pnorm2T<T>(B);
    auto divides2 = [&](const std::vector<std::vector<T>>& g) {
        std::vector<std::vector<T>> Q, R;
        if (!polyDivMod2XT<T>(A, g, Q, R)) return false;
        if (!R.empty() && pnorm2T<T>(R) > T(1e-9) * scA) return false;
        if (!polyDivMod2XT<T>(B, g, Q, R)) return false;
        if (!R.empty() && pnorm2T<T>(R) > T(1e-9) * scB) return false;
        return true;
    };
    {
        std::vector<std::vector<T>> Gs = G;
        bool snapped = false, allNear = true;
        for (auto& row : Gs) for (T& v : row) {
            const T r = std::round(v);
            if (std::abs(v - r) <= T(1e-9) * std::max(T(1), std::abs(v))) {
                if (v != r) snapped = true;
                v = r;
            } else allNear = false;
        }
        ptrim2T(Gs);
        if (allNear && snapped && !Gs.empty() && divides2(Gs)) return Gs;
    }
    if (!divides2(G)) return {};
    return G;
}
// GCD in 2 variables: compute in long double and convert back.
// Newton interpolation amplifies rounding noise and,
// in double, the error reached ~1e-12 in the coefficients (e.g.
// simplify((x^6-y^6)/(x^3-y^3)) evaluated with 2.2e-12 error vs
// mpmath); in long double the error drops to the 1-ulp floor of double
// after rounding. The Impl validation (exact division) already runs
// in long double; the caller revalidates in T.
template <typename T> inline std::vector<std::vector<T>> Engine::polyGCD2T(const std::vector<std::vector<T>>& Ain,
                                                                    const std::vector<std::vector<T>>& Bin) {
    std::vector<std::vector<long double>> Al, Bl;
    Al.assign(Ain.size(), std::vector<long double>());
    for (std::size_t i = 0; i < Ain.size(); ++i) {
        Al[i].assign(Ain[i].size(), 0.0L);
        for (std::size_t j = 0; j < Ain[i].size(); ++j) Al[i][j] = static_cast<long double>(Ain[i][j]);
    }
    Bl.assign(Bin.size(), std::vector<long double>());
    for (std::size_t i = 0; i < Bin.size(); ++i) {
        Bl[i].assign(Bin[i].size(), 0.0L);
        for (std::size_t j = 0; j < Bin[i].size(); ++j) Bl[i][j] = static_cast<long double>(Bin[i][j]);
    }
    const std::vector<std::vector<long double>> Gl = polyGCD2TImpl<long double>(Al, Bl);
    if (Gl.empty()) return {};
    std::vector<std::vector<T>> G;
    G.assign(Gl.size(), std::vector<T>());
    for (std::size_t i = 0; i < Gl.size(); ++i) {
        G[i].assign(Gl[i].size(), T(0));
        for (std::size_t j = 0; j < Gl[i].size(); ++j) G[i][j] = static_cast<T>(Gl[i][j]);
    }
    ptrim2T(G);
    return G;
}
// simplify(f) for a rational function in x and y (no z): cancels the
// multivariate GCD of N and D (polyGCD2T) and returns the rebuilt N'/D'
// (D' with lex leading coefficient 1). With no cancellation, or f not
// rational in x, y, returns f unchanged (without rebuilding the node).
// Validation: N' * D == N * D' at 8 points (eval2T, 1e-6 of scale).
template <typename T> inline Id Engine::simplifyRat2T(Id f) {
    std::vector<std::vector<std::vector<T>>> N3, D3;
    if (!ratCoef3T<T>(f, N3, D3, 0, 32)) return f;  // r697
    auto zdeg = [](const std::vector<std::vector<std::vector<T>>>& p) {
        std::size_t m = 0;
        for (const auto& pl : p) for (const auto& row : pl) m = std::max(m, row.size());
        return static_cast<int>(m) - 1;
    };
    if (zdeg(N3) > 0 || zdeg(D3) > 0) return f;  // has z: not 2 variables
    std::vector<std::vector<T>> N, D;
    N.assign(N3.size(), std::vector<T>());
    for (std::size_t i = 0; i < N3.size(); ++i) {
        N[i].assign(N3[i].size(), T(0));
        for (std::size_t j = 0; j < N3[i].size(); ++j) N[i][j] = N3[i][j][0];
    }
    D.assign(D3.size(), std::vector<T>());
    for (std::size_t i = 0; i < D3.size(); ++i) {
        D[i].assign(D3[i].size(), T(0));
        for (std::size_t j = 0; j < D3[i].size(); ++j) D[i][j] = D3[i][j][0];
    }
    ptrim2T(N); ptrim2T(D);
    if (D.empty()) return f;
    if (N.empty() || pnorm2T<T>(N) == T(0)) return cst(T(0));  // round 760
    if (D.size() == 1 && D[0].size() == 1) return f;  // polynomial: nothing to cancel
    const std::vector<std::vector<T>> G = polyGCD2T<T>(N, D);
    if (G.empty()) return f;
    if (G.size() == 1 && G[0].size() == 1) return f;  // constant GCD
    const T scN = pnorm2T<T>(N), scD = pnorm2T<T>(D);
    std::vector<std::vector<T>> QN, RN, QD, RD;
    if (!polyDivMod2XT<T>(N, G, QN, RN)) return f;
    if (!polyDivMod2XT<T>(D, G, QD, RD)) return f;
    if (!RN.empty() && pnorm2T<T>(RN) > T(1e-9) * scN) return f;
    if (!RD.empty() && pnorm2T<T>(RD) > T(1e-9) * scD) return f;
    std::vector<std::vector<T>> Np = QN, Dp = QD;
    ptrim2T(Np); ptrim2T(Dp);
    if (Dp.empty()) return f;
    const auto [li, lj] = lm2T<T>(Dp);
    if (li < 0) return f;
    const T lc = Dp[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0) || !std::isfinite(lc)) return f;
    for (auto& row : Np) for (T& v : row) v /= lc;
    for (auto& row : Dp) for (T& v : row) v /= lc;
    ptrim2T(Np); ptrim2T(Dp);
    static const T pts[8][2] = {{T(0.3), T(1.7)}, {T(1), T(2)}, {T(2), T(-1)}, {T(-1.5), T(0.25)},
                                {T(0), T(1)}, {T(3), T(3)}, {T(0.5), T(0.5)}, {T(2), T(-2)}};
    for (const auto& pt : pts) {
        T s1 = T(0), s2 = T(0), s3 = T(0), s4 = T(0);
        const T v1 = eval2T<T>(Np, pt[0], pt[1], s1) * eval2T<T>(D, pt[0], pt[1], s2);
        const T v2 = eval2T<T>(N, pt[0], pt[1], s3) * eval2T<T>(Dp, pt[0], pt[1], s4);
        if (std::abs(v1 - v2) > T(1e-6) * (s1 * s2 + s3 * s4 + T(1))) return f;
    }
    if (Dp.size() == 1 && Dp[0].size() == 1) return fromCoef2T<T>(Np);
    return dv(fromCoef2T<T>(Np), fromCoef2T<T>(Dp));
}

// ======== item 11 (algebraic core), part 34: GCD in 3 variables and general simplify in 3 variables ========
// GCD of polynomials in x, y, z (polyGCD3T) and simplify(f) for a genuinely
// multivariate rational function in 3 variables (simplifyRat3T):
// before this part, simplify only cancelled common factors in 1
// variable (polyGCDT), in 2 variables (polyGCD2T, part 16) or in 3
// separable variables (part 15) -- a rational function like
// (x^2-y^2)(x+y+z)/((x-y)(x+y+z)) came back unchanged and evaluated 0/0
// at the removable singularity point. The GCD follows the same design
// as polyGCD2T (part 16): x-degree by vote at 5 probes (y0,z0),
// univariate GCDs on a tensor grid (y_j, z_l) normalized by
// lc_x(A)(y_j,z_l), tensor Newton interpolation of the
// coefficients h_i(y,z), removal of the x-content (GCD in (y,z) of the
// h_i, via polyGCD2T) and validation by exact division in 3 variables
// (polyDivMod3XT, remainder 1e-9 of scale). As in polyGCD2T, the computation
// runs in long double and converts back (Newton interpolation
// amplifies noise). Guards: x-degree <= 12, y/z degree <= 6, total
// degree <= 20; any failure returns {} / f unchanged, never a wrong
// value. Not the forbidden polynomial by-parts rule
// (rounds 7/8) -- it is polynomial algebra, with no cancelling expansion.
// Evaluate the 3D grid at y = y0, z = z0: coefficients of the polynomial in x.
template <typename T> inline std::vector<T> Engine::evalYZ3T(const std::vector<std::vector<std::vector<T>>>& p, T y0, T z0) {
    std::vector<T> r(p.size(), T(0));
    for (std::size_t i = 0; i < p.size(); ++i) {
        T acc = T(0);
        for (int j = static_cast<int>(p[i].size()) - 1; j >= 0; --j) {
            T az = T(0);
            for (int k = static_cast<int>(p[i][static_cast<std::size_t>(j)].size()) - 1; k >= 0; --k)
                az = az * z0 + p[i][static_cast<std::size_t>(j)][static_cast<std::size_t>(k)];
            acc = acc * y0 + az;
        }
        r[i] = acc;
    }
    ptrim(r);
    return r;
}
// Product of two 2D grids (convolution in y and z).
template <typename T> inline std::vector<std::vector<T>> Engine::mul2DT(const std::vector<std::vector<T>>& a,
                                                                 const std::vector<std::vector<T>>& b) {
    if (a.empty() || b.empty()) return {};
    std::vector<std::vector<T>> r(a.size() + b.size() - 1);
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < a[i].size(); ++j) {
            if (a[i][j] == T(0)) continue;
            for (std::size_t u = 0; u < b.size(); ++u)
                for (std::size_t v = 0; v < b[u].size(); ++v) {
                    if (r[i + u].size() < j + v + 1) r[i + u].resize(j + v + 1, T(0));
                    r[i + u][j + v] += a[i][j] * b[u][v];
                }
        }
    ptrim2T(r);
    return r;
}
// Divide A by B as polynomials in x with coefficients in R[y,z]:
// each step divides the leading coefficient in (y,z) (polyDivMod2XT,
// which here divides in y with coefficients in R[z]) and requires a negligible
// remainder (1e-9 of scale) -- false when the division is not exact.
template <typename T> inline bool Engine::polyDivMod3XT(const std::vector<std::vector<std::vector<T>>>& A,
                                                const std::vector<std::vector<std::vector<T>>>& B,
                                                std::vector<std::vector<std::vector<T>>>& Q,
                                                std::vector<std::vector<std::vector<T>>>& R) {
    Q.clear(); R.clear();
    std::vector<std::vector<std::vector<T>>> b = B;
    ptrim3T(b);
    if (b.empty()) return false;
    const int db = static_cast<int>(b.size()) - 1;
    std::vector<std::vector<T>> lc = b[static_cast<std::size_t>(db)];
    ptrim2T(lc);
    if (lc.empty()) return false;
    const T scL = pnorm2T<T>(lc);
    if (scL == T(0) || !std::isfinite(scL)) return false;
    std::vector<std::vector<std::vector<T>>> r = A;
    ptrim3T(r);
    const int da = static_cast<int>(r.size()) - 1;
    if (da < db) { Q = {{{T(0)}}}; R = r; return true; }
    Q.assign(static_cast<std::size_t>(da - db + 1), std::vector<std::vector<T>>());
    for (int k = da - db; k >= 0; --k) {
        if (static_cast<int>(r.size()) - 1 < k + db) continue;
        std::vector<std::vector<T>> rc = r[static_cast<std::size_t>(k + db)];
        ptrim2T(rc);
        if (rc.empty()) continue;
        std::vector<std::vector<T>> qq, rr;
        if (!polyDivMod2XT<T>(rc, lc, qq, rr)) return false;
        const T scR = pnorm2T<T>(rc);
        if (!rr.empty() && pnorm2T<T>(rr) > T(1e-9) * std::max(scR, scL)) return false;
        ptrim2T(qq);
        Q[static_cast<std::size_t>(k)] = qq;
        for (int i = 0; i <= db; ++i) {
            const std::vector<std::vector<T>> term = mul2DT<T>(qq, b[static_cast<std::size_t>(i)]);
            std::vector<std::vector<T>>& row = r[static_cast<std::size_t>(k + i)];
            if (row.size() < term.size()) row.resize(term.size());
            for (std::size_t j = 0; j < term.size(); ++j) {
                if (row[j].size() < term[j].size()) row[j].resize(term[j].size(), T(0));
                for (std::size_t v = 0; v < term[j].size(); ++v) row[j][v] -= term[j][v];
            }
        }
        for (auto& row : r[static_cast<std::size_t>(k + db)]) for (T& v : row) v = T(0);
        ptrim3T(r);
    }
    ptrim3T(Q);
    R = r;
    return true;
}
template <typename T> inline std::vector<std::vector<std::vector<T>>> Engine::polyGCD3TImpl(const std::vector<std::vector<std::vector<T>>>& Ain,
                                                                                     const std::vector<std::vector<std::vector<T>>>& Bin) {
    std::vector<std::vector<std::vector<T>>> A = Ain, B = Bin;
    ptrim3T(A); ptrim3T(B);
    if (A.empty() || B.empty()) return {};
    auto degX = [](const std::vector<std::vector<std::vector<T>>>& p) { return static_cast<int>(p.size()) - 1; };
    auto degY = [](const std::vector<std::vector<std::vector<T>>>& p) {
        std::size_t m = 0;
        for (const auto& pl : p) m = std::max(m, pl.size());
        return static_cast<int>(m) - 1;
    };
    auto degZ = [](const std::vector<std::vector<std::vector<T>>>& p) {
        std::size_t m = 0;
        for (const auto& pl : p) for (const auto& row : pl) m = std::max(m, row.size());
        return static_cast<int>(m) - 1;
    };
    const int dax = degX(A), day = degY(A), daz = degZ(A), dbx = degX(B), dby = degY(B), dbz = degZ(B);
    // r697: caps x 12 -> 24, y/z 6 -> 12, bounding-box sum replaced
    // by true total degree <= 32 (same rationale as polyGCD2TImpl;
    // tensor grid is at most 25 x 25 univariate GCDs, and exact
    // division validation still guards the result).
    // r701: y/z caps 12 -> 24, matching x and polyGCD2TImpl. The
    // y/z cap was the binding constraint for the declared r697/r698
    // debt: (x+y+z)^12*(x-y) has y-degree 13 (z-degree 12), so the
    // GCD refused before the grid even ran, while ^11 cancelled.
    // Total degree <= 32 still bounds the work (the tensor grid is
    // at most 25 x 25, and in practice far smaller when the total
    // degree is capped), and exact-division validation below still
    // guards every result: failure returns {} and f stays unchanged.
    if (dax > 24 || dbx > 24 || day > 24 || dby > 24 || daz > 24 || dbz > 24) return {};
    auto totDeg3 = [](const std::vector<std::vector<std::vector<T>>>& p) {
        int m = 0;
        for (std::size_t i = 0; i < p.size(); ++i)
            for (std::size_t j = 0; j < p[i].size(); ++j)
                for (std::size_t k = 0; k < p[i][j].size(); ++k)
                    if (p[i][j][k] != T(0)) m = std::max(m, static_cast<int>(i + j + k));
        return m;
    };
    const int totA = totDeg3(A), totB = totDeg3(B);  // r701: kept for the H bound below
    if (totA > 32 || totB > 32) return {};
    if ((dax == 0 && day == 0 && daz == 0) || (dbx == 0 && dby == 0 && dbz == 0)) return {{{T(1)}}};
    // 1) x-degree of the GCD: mode of the image degrees at 5 points.
    const T yprobe[5] = {T(0.7), T(1.3), T(-0.9), T(2.1), T(0.31)};
    const T zprobe[5] = {T(0.5), T(-0.8), T(1.1), T(0.31), T(2.3)};
    int votes[25] = {};  // r697: x-degree cap 12 -> 24
    for (int q = 0; q < 5; ++q) {
        const std::vector<T> ax = evalYZ3T<T>(A, yprobe[q], zprobe[q]), bx = evalYZ3T<T>(B, yprobe[q], zprobe[q]);
        if (ax.empty() || bx.empty()) continue;
        const std::vector<T> g = polyGCDT<T>(ax, bx);
        if (g.empty()) continue;
        const int d = static_cast<int>(g.size()) - 1;
        if (d >= 0 && d <= 24) votes[d]++;
    }
    int m = -1, best = 0;
    for (int d = 0; d <= 24; ++d) if (votes[d] > best) { best = votes[d]; m = d; }
    if (m < 0 || best < 3) return {};
    if (m == 0) {
        // GCD purely in (y, z) (part 36): the x-degree vote
        // gave 0, so the GCD is c = gcd(cont_x(A), cont_x(B)) -- the
        // same content as step 4b, but here it IS the GCD (the
        // primitive parts in x have constant GCD, since they are
        // primitive). Before, the {{{1}}} return discarded it and
        // simplify left 0/0 at the removable point, e.g.
        // simplify(((x+y+z)^2-(x-y-z)^2)/((x+y+z)-(x-y-z))) = 2x
        // gave -nan at y+z=0.
        std::vector<std::vector<T>> cA, cB;
        bool fA = true, fB = true;
        for (int i = 0; i <= dax; ++i) {
            std::vector<std::vector<T>> c = A[static_cast<std::size_t>(i)];
            ptrim2T(c);
            if (c.empty() || pnorm2T<T>(c) == T(0)) continue;
            if (fA) { cA = c; fA = false; }
            else { cA = polyGCD2T<T>(cA, c); if (cA.empty()) return {}; }
        }
        for (int i = 0; i <= dbx; ++i) {
            std::vector<std::vector<T>> c = B[static_cast<std::size_t>(i)];
            ptrim2T(c);
            if (c.empty() || pnorm2T<T>(c) == T(0)) continue;
            if (fB) { cB = c; fB = false; }
            else { cB = polyGCD2T<T>(cB, c); if (cB.empty()) return {}; }
        }
        if (fA || fB) return {};
        const std::vector<std::vector<T>> c = polyGCD2T<T>(cA, cB);
        if (c.empty()) return {};
        if (c.size() == 1 && c[0].size() == 1) return {{{T(1)}}};  // constant content
        std::vector<std::vector<std::vector<T>>> G(1, c);
        ptrim3T(G);
        if (G.empty()) return {};
        // Validation (same as step 5): G divides A and B exactly.
        std::vector<std::vector<std::vector<T>>> Q, R;
        const T scA = pnorm3T<T>(A), scB = pnorm3T<T>(B);
        if (!polyDivMod3XT<T>(A, G, Q, R)) return {};
        if (!R.empty() && pnorm3T<T>(R) > T(1e-9) * scA) return {};
        if (!polyDivMod3XT<T>(B, G, Q, R)) return {};
        if (!R.empty() && pnorm3T<T>(R) > T(1e-9) * scB) return {};
        return G;
    }
    // 2) tensor grid of univariate GCDs, normalized by
    // lc_x(A)(y_j, z_l). Three attempts with different shifts
    // (a bad point -- zero lc or a dropping degree -- invalidates the grid).
    // r698: same tighter grid bound as polyGCD2TImpl, per axis:
    // deg_y H_i <= deg_y lc_x(A) + min(day, dby) and likewise in z.
    // The old tensor grid (min+day+1) x (min+daz+1) reached 21x21
    // for (x+y+z)^10 and the double Newton interpolation drowned
    // in noise -- validation refused and simplify left the common
    // factor standing (declared r697 debt; even (x+y+z)^5 failed
    // and ^3/^4 cancelled with 1e-14 junk coefficients). With
    // lc_x(A) constant the grid is (n+2) x (n+1) instead.
    const std::vector<std::vector<T>> lcA = A[static_cast<std::size_t>(dax)];
    int degLcY = 0, degLcZ = 0;
    for (std::size_t j = 0; j < lcA.size(); ++j)
        for (std::size_t k = 0; k < lcA[j].size(); ++k)
            if (lcA[j][k] != T(0)) {
                degLcY = std::max(degLcY, static_cast<int>(j));
                degLcZ = std::max(degLcZ, static_cast<int>(k));
            }
    const int Ny = std::min(day, dby) + degLcY + 1;
    const int Nz = std::min(daz, dbz) + degLcZ + 1;
    // Steps 4-5 as a lambda (r701) so an integer-snapped H can be
    // tried first with the original H as fallback: interpolation
    // junk (~1e-6..1e-2 at these degrees) otherwise poisons the
    // content GCD in step 4 before the snapped-G validation in
    // step 5 ever runs. A snapped candidate is accepted only if
    // it passes the same exact-division validation, so a wrong
    // snap can only cost time, never correctness.
    auto finishFromH = [&](const std::vector<std::vector<std::vector<T>>>& Hc,
                           std::vector<std::vector<std::vector<T>>>& Gout) -> bool {
    const std::vector<std::vector<std::vector<T>>>& H = Hc;
    // 4) x-content: GCD in (y, z) of all coefficients h_i.
    std::vector<std::vector<T>> cont;
    bool first = true;
    // r701: a nonzero constant h_i forces the content constant;
    // skip the (y,z) GCD chain, which at degree ~20 is both the
    // slowest and the most fragile part of this step.
    for (int i = 0; i <= m && first; ++i) {
        std::vector<std::vector<T>> c = H[static_cast<std::size_t>(i)];
        ptrim2T(c);
        if (c.size() == 1 && c[0].size() == 1 && c[0][0] != T(0)) {
            cont = {{T(1)}};
            first = false;
        }
    }
    for (int i = 0; i <= m && !(cont.size() == 1 && cont[0].size() == 1); ++i) {
        std::vector<std::vector<T>> c = H[static_cast<std::size_t>(i)];
        ptrim2T(c);
        if (c.empty() || pnorm2T<T>(c) == T(0)) continue;
        if (first) { cont = c; first = false; }
        else {
            cont = polyGCD2T<T>(cont, c);
            if (cont.empty()) return false;
        }
    }
    if (first) return false;
    std::vector<std::vector<std::vector<T>>> G = H;
    const T scH = pnorm3T<T>(H);
    for (int i = 0; i <= m; ++i) {
        std::vector<std::vector<T>> c = H[static_cast<std::size_t>(i)];
        if (c.empty() || pnorm2T<T>(c) == T(0)) { G[static_cast<std::size_t>(i)].clear(); continue; }
        std::vector<std::vector<T>> qq, rr;
        if (!polyDivMod2XT<T>(c, cont, qq, rr)) return false;
        if (!rr.empty() && pnorm2T<T>(rr) > T(1e-9) * scH) return false;
        G[static_cast<std::size_t>(i)] = qq;
        ptrim2T(G[static_cast<std::size_t>(i)]);
    }
    ptrim3T(G);
    if (G.empty()) return false;
    // 4b) x-content of A and B: the G above is the GCD of the primitive
    // parts in x; the true GCD multiplies it by
    // c = gcd(cont_x(A), cont_x(B)), where cont_x is the GCD in (y,z)
    // of all x-coefficients (without this, an x-imprimitive GCD,
    // e.g. (y-z)(x+1), came out as just (x+1) and simplify left
    // 0/0 at the removable point).
    // r701: same shortcut -- a constant lc_x(A) or lc_x(B) makes
    // that side's content constant, hence c constant.
    auto constPlane = [](const std::vector<std::vector<T>>& c0) {
        std::vector<std::vector<T>> c = c0;
        ptrim2T(c);
        return c.size() == 1 && c[0].size() == 1 && c[0][0] != T(0);
    };
    if (!constPlane(A[static_cast<std::size_t>(dax)]) &&
        !constPlane(B[static_cast<std::size_t>(dbx)])) {
        std::vector<std::vector<T>> cA, cB;
        bool fA = true, fB = true;
        for (int i = 0; i <= dax; ++i) {
            std::vector<std::vector<T>> c = A[static_cast<std::size_t>(i)];
            ptrim2T(c);
            if (c.empty() || pnorm2T<T>(c) == T(0)) continue;
            if (fA) { cA = c; fA = false; }
            else { cA = polyGCD2T<T>(cA, c); if (cA.empty()) return false; }
        }
        for (int i = 0; i <= dbx; ++i) {
            std::vector<std::vector<T>> c = B[static_cast<std::size_t>(i)];
            ptrim2T(c);
            if (c.empty() || pnorm2T<T>(c) == T(0)) continue;
            if (fB) { cB = c; fB = false; }
            else { cB = polyGCD2T<T>(cB, c); if (cB.empty()) return false; }
        }
        if (fA || fB) return false;
        const std::vector<std::vector<T>> c = polyGCD2T<T>(cA, cB);
        if (c.empty()) return false;
        if (!(c.size() == 1 && c[0].size() == 1)) {
            for (int i = 0; i <= m; ++i) {
                G[static_cast<std::size_t>(i)] = mul2DT<T>(G[static_cast<std::size_t>(i)], c);
                ptrim2T(G[static_cast<std::size_t>(i)]);
            }
            ptrim3T(G);
            if (G.empty()) return false;
        }
    }
    // 5) validation: G divides A and B exactly.
    // r698: integer-snapped G tried first, same validation, with
    // fallback to the original G (see polyGCD2TImpl). This kills
    // the 8.9e-16*z junk coefficients in (x+y+z)^5/^6 quotients.
    const T scA = pnorm3T<T>(A), scB = pnorm3T<T>(B);
    auto divides3 = [&](const std::vector<std::vector<std::vector<T>>>& g) {
        std::vector<std::vector<std::vector<T>>> Q, R;
        if (!polyDivMod3XT<T>(A, g, Q, R)) return false;
        if (!R.empty() && pnorm3T<T>(R) > T(1e-9) * scA) return false;
        if (!polyDivMod3XT<T>(B, g, Q, R)) return false;
        if (!R.empty() && pnorm3T<T>(R) > T(1e-9) * scB) return false;
        return true;
    };
    {
        std::vector<std::vector<std::vector<T>>> Gs = G;
        bool snapped = false, allNear = true;
        for (auto& pl : Gs) for (auto& row : pl) for (T& v : row) {
            const T r = std::round(v);
            if (std::abs(v - r) <= T(1e-9) * std::max(T(1), std::abs(v))) {
                if (v != r) snapped = true;
                v = r;
            } else allNear = false;
        }
        ptrim3T(Gs);
        if (allNear && snapped && !Gs.empty() && divides3(Gs)) { Gout = Gs; return true; }
    }
    if (!divides3(G)) return false;
    Gout = G;
    return true;
    };

    // r701: exact modular fallback for integer-coefficient A, B.
    // At degree >= 12 the univariate Euclid images on the numeric
    // grid start returning degree 0 at some points (high-multiplicity
    // root, coefficient scale ~1e5+, remainder noise swamps the
    // 1e-12 validation -- same failure the modular Yun in
    // poly_algebra.hpp was built for), so the whole grid is refused
    // even though the GCD is a clean integer polynomial. Over a
    // prime field everything is exact: evaluate A, B at integer
    // (y, z) grid points mod p, take univariate GCDs mod p
    // (modGCD from poly_algebra.hpp), interpolate h_i(y, z) mod p,
    // lift coefficients symmetrically, and let finishFromH's
    // exact-division validation in T decide. One prime just below
    // 2^26 (residue products fit in int64): if a true coefficient
    // exceeds p/2 the lift is wrong, validation refuses, and the
    // caller returns {} exactly as before. Retry-only: the numeric
    // path runs first and its successes are untouched.
    auto tryModularH = [&](std::vector<std::vector<std::vector<T>>>& Gout) -> bool {
        const std::int64_t p = 67108859;  // prime < 2^26, as in modular Yun
        auto toMod = [&](T v, std::int64_t& r) -> bool {
            if (v != std::round(v) || std::abs(v) > T(1e12)) return false;
            const long long iv = static_cast<long long>(v);
            r = static_cast<std::int64_t>(iv % p);
            if (r < 0) r += p;
            return true;
        };
        // Convert A, B, lcA once.
        using Mod3 = std::vector<std::vector<std::vector<std::int64_t>>>;
        auto conv3 = [&](const std::vector<std::vector<std::vector<T>>>& P, Mod3& Q) -> bool {
            Q.assign(P.size(), {});
            for (std::size_t i = 0; i < P.size(); ++i) {
                Q[i].assign(P[i].size(), {});
                for (std::size_t j = 0; j < P[i].size(); ++j) {
                    Q[i][j].assign(P[i][j].size(), 0);
                    for (std::size_t k = 0; k < P[i][j].size(); ++k)
                        if (!toMod(P[i][j][k], Q[i][j][k])) return false;
                }
            }
            return true;
        };
        Mod3 Am, Bm;
        if (!conv3(A, Am) || !conv3(B, Bm)) return false;
        std::vector<std::vector<std::int64_t>> lcAm(lcA.size());
        for (std::size_t j = 0; j < lcA.size(); ++j) {
            lcAm[j].assign(lcA[j].size(), 0);
            for (std::size_t k = 0; k < lcA[j].size(); ++k)
                if (!toMod(lcA[j][k], lcAm[j][k])) return false;
        }
        int lcTot = 0;
        for (std::size_t j = 0; j < lcA.size(); ++j)
            for (std::size_t k = 0; k < lcA[j].size(); ++k)
                if (lcA[j][k] != T(0)) lcTot = std::max(lcTot, static_cast<int>(j + k));
        auto interpMod = [&](const std::vector<std::int64_t>& xs,
                             const std::vector<std::int64_t>& vs) {
            const std::size_t n = xs.size();
            std::vector<std::int64_t> d = vs;
            for (std::size_t j = 1; j < n; ++j)
                for (std::size_t i = n - 1; i >= j; --i) {
                    std::int64_t diff = (xs[i] - xs[i - j]) % p;
                    if (diff < 0) diff += p;
                    std::int64_t num = (d[i] - d[i - 1]) % p;
                    if (num < 0) num += p;
                    d[i] = num * modPowI(diff, p - 2, p) % p;
                }
            std::vector<std::int64_t> r{0}, basis{1};
            for (std::size_t i = 0; i < n; ++i) {
                if (r.size() < basis.size()) r.resize(basis.size(), 0);
                for (std::size_t k = 0; k < basis.size(); ++k)
                    r[k] = (r[k] + d[i] * basis[k]) % p;
                std::vector<std::int64_t> nb(basis.size() + 1, 0);
                for (std::size_t k = 0; k < basis.size(); ++k) {
                    nb[k] = (nb[k] + (p - xs[i]) % p * basis[k]) % p;
                    nb[k + 1] = (nb[k + 1] + basis[k]) % p;
                }
                basis = std::move(nb);
            }
            while (r.size() > 1 && r.back() == 0) r.pop_back();
            return r;
        };
        // Disjoint y/z ranges: lc_x(A) often vanishes on a diagonal
        // (e.g. lc = y - z when the cofactor has no x), and a grid
        // crossing it loses every attempt. Points are exact mod p
        // at any size, so large offsets cost nothing.
        const int offsM[3][2] = {{20, 0}, {0, 20}, {37, 5}};
        for (const auto& off : offsM) {
            std::vector<std::int64_t> ysM(static_cast<std::size_t>(Ny)), zsM(static_cast<std::size_t>(Nz));
            for (int j = 0; j < Ny; ++j) ysM[static_cast<std::size_t>(j)] = off[0] + j;
            for (int l = 0; l < Nz; ++l) zsM[static_cast<std::size_t>(l)] = off[1] + l;
            // hsM[j][l] = monic gcd image scaled by lcA(y_j, z_l), mod p
            std::vector<std::vector<std::vector<std::int64_t>>> hsM(
                static_cast<std::size_t>(Ny), std::vector<std::vector<std::int64_t>>(static_cast<std::size_t>(Nz)));
            bool ok = true;
            for (int j = 0; j < Ny && ok; ++j)
                for (int l = 0; l < Nz && ok; ++l) {
                    const std::int64_t y0 = ysM[static_cast<std::size_t>(j)], z0 = zsM[static_cast<std::size_t>(l)];
                    auto evalMod = [&](const Mod3& P) {
                        std::vector<std::int64_t> out(P.size(), 0);
                        for (std::size_t i = 0; i < P.size(); ++i) {
                            std::int64_t acc = 0, ypow = 1;
                            for (std::size_t jj = 0; jj < P[i].size(); ++jj) {
                                std::int64_t row = 0, zpow = 1;
                                for (std::size_t kk = 0; kk < P[i][jj].size(); ++kk) {
                                    row = (row + P[i][jj][kk] * zpow) % p;
                                    zpow = zpow * z0 % p;
                                }
                                acc = (acc + row * ypow) % p;
                                ypow = ypow * y0 % p;
                            }
                            out[i] = acc;
                        }
                        while (out.size() > 1 && out.back() == 0) out.pop_back();
                        return out;
                    };
                    std::vector<std::int64_t> ax = evalMod(Am), bx = evalMod(Bm);
                    if ((ax.size() == 1 && ax[0] == 0) || (bx.size() == 1 && bx[0] == 0)) { ok = false; break; }
                    std::vector<std::int64_t> g = modGCD(ax, bx, p);
                    if (static_cast<int>(g.size()) - 1 != m) { ok = false; break; }
                    std::int64_t lcv = 0, ypow = 1;
                    for (std::size_t jj = 0; jj < lcAm.size(); ++jj) {
                        std::int64_t row = 0, zpow = 1;
                        for (std::size_t kk = 0; kk < lcAm[jj].size(); ++kk) {
                            row = (row + lcAm[jj][kk] * zpow) % p;
                            zpow = zpow * z0 % p;
                        }
                        lcv = (lcv + row * ypow) % p;
                        ypow = ypow * y0 % p;
                    }
                    if (lcv == 0) { ok = false; break; }
                    for (std::int64_t& v : g) v = v * lcv % p;
                    hsM[static_cast<std::size_t>(j)][static_cast<std::size_t>(l)] = g;
                }
            if (!ok) continue;
            std::vector<std::vector<std::vector<T>>> Hm(static_cast<std::size_t>(m) + 1);
            for (int i = 0; i <= m; ++i) {
                std::vector<std::vector<std::int64_t>> cy(static_cast<std::size_t>(Nz));
                for (int l = 0; l < Nz; ++l) {
                    std::vector<std::int64_t> vs(static_cast<std::size_t>(Ny));
                    for (int j = 0; j < Ny; ++j)
                        vs[static_cast<std::size_t>(j)] = hsM[static_cast<std::size_t>(j)][static_cast<std::size_t>(l)][static_cast<std::size_t>(i)];
                    cy[static_cast<std::size_t>(l)] = interpMod(ysM, vs);
                }
                std::vector<std::vector<T>> Hi;
                const int bound = lcTot + std::min(totA, totB) - i;
                for (int pp = 0; pp < Ny; ++pp) {
                    std::vector<std::int64_t> ws(static_cast<std::size_t>(Nz), 0);
                    for (int l = 0; l < Nz; ++l)
                        if (pp < static_cast<int>(cy[static_cast<std::size_t>(l)].size()))
                            ws[static_cast<std::size_t>(l)] = cy[static_cast<std::size_t>(l)][static_cast<std::size_t>(pp)];
                    std::vector<std::int64_t> coef = interpMod(zsM, ws);
                    std::vector<T> row(coef.size(), T(0));
                    for (std::size_t q = 0; q < coef.size(); ++q) {
                        if (pp + static_cast<int>(q) > bound) continue;  // exact truncation, as numeric path
                        std::int64_t v = coef[q];
                        if (v > p / 2) v -= p;  // symmetric lift
                        row[q] = static_cast<T>(v);
                    }
                    if (static_cast<int>(Hi.size()) <= pp) Hi.resize(static_cast<std::size_t>(pp) + 1);
                    Hi[static_cast<std::size_t>(pp)] = row;
                }
                ptrim2T(Hi);
                Hm[static_cast<std::size_t>(i)] = Hi;
            }
            ptrim3T(Hm);
            if (Hm.empty() || static_cast<int>(Hm.size()) - 1 != m) continue;
            if (finishFromH(Hm, Gout)) return true;
        }
        return false;
    };
    std::vector<T> ys, zs;
    std::vector<std::vector<std::vector<T>>> hs;  // hs[j][l] = g(x) at the point (y_j, z_l)
    const T offs[3][4] = {{T(0.31), T(0.83), T(0.53), T(0.67)},
                          {T(0.47), T(0.79), T(0.29), T(0.73)},
                          {T(0.19), T(0.91), T(0.61), T(0.59)}};
    bool okGrid = false;
    for (int att = 0; att < 3 && !okGrid; ++att) {
        ys.assign(static_cast<std::size_t>(Ny), T(0));
        zs.assign(static_cast<std::size_t>(Nz), T(0));
        // r697: same symmetric small-step points as polyGCD2TImpl
        // when day/daz exceed the old caps (6); old scope unchanged.
        // (r701 note: centring this grid on 0 was tried and
        // reverted -- points with y+z near 0 put a high-multiplicity
        // root of the univariate images near 0 and Euclid returns
        // degree 0 there, so every attempt failed even at n=11.
        // The 0.13/0.29 offsets keep y+z away from 0 on the grid;
        // the interpolation junk they leave is handled below by
        // total-degree truncation + integer snap of H.)
        for (int j = 0; j < Ny; ++j)
            ys[static_cast<std::size_t>(j)] = day > 6 ? T(0.13) + T(0.17) * T(att) + std::min(T(0.41), T(7) / T(Ny)) * (T(j) - T(Ny - 1) / T(2))
                                                      : offs[att][0] + offs[att][1] * T(j);
        for (int l = 0; l < Nz; ++l)
            zs[static_cast<std::size_t>(l)] = daz > 6 ? T(0.29) + T(0.19) * T(att) + std::min(T(0.43), T(7) / T(Nz)) * (T(l) - T(Nz - 1) / T(2))
                                                      : offs[att][2] + offs[att][3] * T(l);
        hs.assign(static_cast<std::size_t>(Ny), std::vector<std::vector<T>>(static_cast<std::size_t>(Nz)));
        okGrid = true;
        for (int j = 0; j < Ny && okGrid; ++j)
            for (int l = 0; l < Nz && okGrid; ++l) {
                const std::vector<T> ax = evalYZ3T<T>(A, ys[static_cast<std::size_t>(j)], zs[static_cast<std::size_t>(l)]);
                const std::vector<T> bx = evalYZ3T<T>(B, ys[static_cast<std::size_t>(j)], zs[static_cast<std::size_t>(l)]);
                if (ax.empty() || bx.empty()) { okGrid = false; break; }
                std::vector<T> g = polyGCDT<T>(ax, bx);
                if (g.empty() || static_cast<int>(g.size()) - 1 != m) { okGrid = false; break; }
                T sc0 = T(0);
                const T lcv = eval2T<T>(lcA, ys[static_cast<std::size_t>(j)], zs[static_cast<std::size_t>(l)], sc0);
                if (lcv == T(0)) { okGrid = false; break; }
                for (T& v : g) v *= lcv;
                hs[static_cast<std::size_t>(j)][static_cast<std::size_t>(l)] = g;
            }
    }
    if (!okGrid) {
        std::vector<std::vector<std::vector<T>>> G;
        if (tryModularH(G)) return G;  // r701 exact fallback
        return {};
    }
    // 3) interpolate each coefficient h_i(y, z): Newton in y for each
    // z_l, then Newton in z for each power of y.
    std::vector<std::vector<std::vector<T>>> H(static_cast<std::size_t>(m) + 1);
    for (int i = 0; i <= m; ++i) {
        std::vector<std::vector<T>> cy(static_cast<std::size_t>(Nz));  // cy[l][p]: coef of y^p at z = z_l
        for (int l = 0; l < Nz; ++l) {
            std::vector<T> vs(static_cast<std::size_t>(Ny));
            for (int j = 0; j < Ny; ++j) vs[static_cast<std::size_t>(j)] = hs[static_cast<std::size_t>(j)][static_cast<std::size_t>(l)][static_cast<std::size_t>(i)];
            std::vector<T> coef = interpNewtonT<T>(ys, vs);
            T mx = T(0);
            for (T v : coef) mx = std::max(mx, std::abs(v));
            for (T& v : coef) if (std::abs(v) <= T(1e-9) * mx) v = T(0);
            ptrim(coef);
            cy[static_cast<std::size_t>(l)] = coef;
        }
        std::vector<std::vector<T>> Hi;  // Hi[p][q]: coef of z^q in the power y^p
        for (int p = 0; p < Ny; ++p) {
            std::vector<T> ws(static_cast<std::size_t>(Nz), T(0));
            for (int l = 0; l < Nz; ++l)
                if (p < static_cast<int>(cy[static_cast<std::size_t>(l)].size())) ws[static_cast<std::size_t>(l)] = cy[static_cast<std::size_t>(l)][static_cast<std::size_t>(p)];
            std::vector<T> coef = interpNewtonT<T>(zs, ws);
            T mx = T(0);
            for (T v : coef) mx = std::max(mx, std::abs(v));
            for (T& v : coef) if (std::abs(v) <= T(1e-9) * mx) v = T(0);
            ptrim(coef);
            if (static_cast<int>(Hi.size()) <= p) Hi.resize(static_cast<std::size_t>(p) + 1);
            Hi[static_cast<std::size_t>(p)] = coef;
        }
        ptrim2T(Hi);
        H[static_cast<std::size_t>(i)] = Hi;
    }
    ptrim3T(H);
    if (H.empty() || static_cast<int>(H.size()) - 1 != m) return {};
    // r701: total-degree truncation of H. Mathematically
    // H = (lc_x(A)/lc_x(G)) * G, so the y/z degree of h_i is at
    // most deg(lc_x(A)) + min(totA, totB) - i (G divides both A
    // and B). Coefficients past that bound are pure interpolation
    // junk -- and they are the largest junk, since the tensor grid
    // overshoots the true degree in each axis separately (for
    // (x+y+z)^16 the worst junk sat at y^16 z^6, total 22 > 17).
    // Zeroing them is exact, not a tolerance.
    {
        int lcTot = 0;
        for (std::size_t j = 0; j < lcA.size(); ++j)
            for (std::size_t k = 0; k < lcA[j].size(); ++k)
                if (lcA[j][k] != T(0)) lcTot = std::max(lcTot, static_cast<int>(j + k));
        for (int i = 0; i <= m; ++i) {
            const int bound = lcTot + std::min(totA, totB) - i;
            auto& Hi = H[static_cast<std::size_t>(i)];
            for (std::size_t j = 0; j < Hi.size(); ++j)
                for (std::size_t k = 0; k < Hi[j].size(); ++k)
                    if (static_cast<int>(j + k) > bound) Hi[j][k] = T(0);
            ptrim2T(Hi);
        }
        ptrim3T(H);
        if (H.empty() || static_cast<int>(H.size()) - 1 != m) return {};
    }
    {
        std::vector<std::vector<std::vector<T>>> Hs = H;
        bool snapped = false, allNear = true;
        for (auto& pl : Hs) for (auto& row : pl) for (T& v : row) {
            const T r = std::round(v);
            // Junk scale at these degrees is 1e-6..1e-2 (simulated);
            // 0.02 relative is far above it and far below the 0.5
            // ambiguity point. Validation inside finishFromH is
            // the guard, with the original H as fallback below.
            if (std::abs(v - r) <= T(0.02) * std::max(T(1), std::abs(v))) {
                if (v != r) snapped = true;
                v = r;
            } else allNear = false;
        }
        ptrim3T(Hs);
        std::vector<std::vector<std::vector<T>>> G;
        if (allNear && snapped && !Hs.empty() &&
            static_cast<int>(Hs.size()) - 1 == m && finishFromH(Hs, G))
            return G;
    }
    {
        std::vector<std::vector<std::vector<T>>> G;
        if (finishFromH(H, G)) return G;
        if (tryModularH(G)) return G;  // r701 exact fallback
    }
    return {};
}
// GCD in 3 variables: compute in long double and convert back
// (same reason as polyGCD2T: Newton interpolation amplifies
// noise; the Impl validation already runs in long double and the caller
// revalidates in T).
template <typename T> inline std::vector<std::vector<std::vector<T>>> Engine::polyGCD3T(const std::vector<std::vector<std::vector<T>>>& Ain,
                                                                                 const std::vector<std::vector<std::vector<T>>>& Bin) {
    auto conv = [](const std::vector<std::vector<std::vector<T>>>& p) {
        std::vector<std::vector<std::vector<long double>>> q(p.size());
        for (std::size_t i = 0; i < p.size(); ++i) {
            q[i].assign(p[i].size(), std::vector<long double>());
            for (std::size_t j = 0; j < p[i].size(); ++j) {
                q[i][j].assign(p[i][j].size(), 0.0L);
                for (std::size_t k = 0; k < p[i][j].size(); ++k) q[i][j][k] = static_cast<long double>(p[i][j][k]);
            }
        }
        return q;
    };
    const std::vector<std::vector<std::vector<long double>>> Al = conv(Ain), Bl = conv(Bin);
    const std::vector<std::vector<std::vector<long double>>> Gl = polyGCD3TImpl<long double>(Al, Bl);
    if (Gl.empty()) return {};
    std::vector<std::vector<std::vector<T>>> G(Gl.size());
    for (std::size_t i = 0; i < Gl.size(); ++i) {
        G[i].assign(Gl[i].size(), std::vector<T>());
        for (std::size_t j = 0; j < Gl[i].size(); ++j) {
            G[i][j].assign(Gl[i][j].size(), T(0));
            for (std::size_t k = 0; k < Gl[i][j].size(); ++k) G[i][j][k] = static_cast<T>(Gl[i][j][k]);
        }
    }
    ptrim3T(G);
    return G;
}
// simplify(f) for a genuinely multivariate rational function in
// x, y, z: cancels the 3D GCD of N and D (polyGCD3T) and returns the rebuilt
// N'/D' (D' with lex leading coefficient 1). With no cancellation,
// or f not rational in 3 variables, returns f unchanged (without
// rebuilding the node). Validation: N' * D == N * D' at 8 points
// (eval3T, 1e-6 of scale).
template <typename T> inline Id Engine::simplifyRat3T(Id f) {
    std::vector<std::vector<std::vector<T>>> N, D;
    if (!ratCoef3T<T>(f, N, D, 0, 32)) return f;  // r697
    ptrim3T<T>(N); ptrim3T<T>(D);
    if (D.empty() || pnorm3T<T>(D) == T(0)) return f;
    if (N.empty() || pnorm3T<T>(N) == T(0)) return cst(T(0));  // round 760
    auto zdeg = [](const std::vector<std::vector<std::vector<T>>>& p) {
        std::size_t m = 0;
        for (const auto& pl : p) for (const auto& row : pl) m = std::max(m, row.size());
        return static_cast<int>(m) - 1;
    };
    if (zdeg(N) == 0 && zdeg(D) == 0) return f;  // no z: simplifyRat2T domain
    if (D.size() == 1 && D[0].size() == 1 && D[0][0].size() == 1) return f;  // polynomial: nothing to cancel
    const std::vector<std::vector<std::vector<T>>> G = polyGCD3T<T>(N, D);
    if (G.empty()) return f;
    if (G.size() == 1 && G[0].size() == 1 && G[0][0].size() == 1) return f;  // constant GCD
    const T scN = pnorm3T<T>(N), scD = pnorm3T<T>(D);
    std::vector<std::vector<std::vector<T>>> QN, RN, QD, RD;
    if (!polyDivMod3XT<T>(N, G, QN, RN)) return f;
    if (!polyDivMod3XT<T>(D, G, QD, RD)) return f;
    if (!RN.empty() && pnorm3T<T>(RN) > T(1e-9) * scN) return f;
    if (!RD.empty() && pnorm3T<T>(RD) > T(1e-9) * scD) return f;
    std::vector<std::vector<std::vector<T>>> Np = QN, Dp = QD;
    ptrim3T(Np); ptrim3T(Dp);
    if (Dp.empty()) return f;
    const auto [li, lj, lk] = lm3T<T>(Dp);
    if (li < 0) return f;
    const T lc = Dp[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)][static_cast<std::size_t>(lk)];
    if (lc == T(0) || !std::isfinite(lc)) return f;
    for (auto& pl : Np) for (auto& row : pl) for (T& v : row) v /= lc;
    for (auto& pl : Dp) for (auto& row : pl) for (T& v : row) v /= lc;
    ptrim3T(Np); ptrim3T(Dp);
    static const T pts[8][3] = {{T(0.3), T(1.7), T(-0.9)}, {T(1), T(2), T(3)}, {T(2), T(-1), T(0.5)},
                                {T(-1.5), T(0.25), T(2)}, {T(0), T(1), T(1)}, {T(3), T(3), T(3)},
                                {T(0.5), T(0.5), T(0.5)}, {T(2), T(2), T(-2)}};
    for (const auto& pt : pts) {
        T s1 = T(0), s2 = T(0), s3 = T(0), s4 = T(0);
        const T v1 = eval3T<T>(Np, pt[0], pt[1], pt[2], s1) * eval3T<T>(D, pt[0], pt[1], pt[2], s2);
        const T v2 = eval3T<T>(N, pt[0], pt[1], pt[2], s3) * eval3T<T>(Dp, pt[0], pt[1], pt[2], s4);
        if (std::abs(v1 - v2) > T(1e-6) * (s1 * s2 + s3 * s4 + T(1))) return f;
    }
    if (Dp.size() == 1 && Dp[0].size() == 1 && Dp[0][0].size() == 1) return fromCoef3T<T>(Np);
    return dv(fromCoef3T<T>(Np), fromCoef3T<T>(Dp));
}

// ======== item 11 (algebraic core), part 7: Groebner bases ========
// Groebner basis of the ideal <f1, f2> in 2 variables (lex order x>y),
// by Buchberger's algorithm with floating-point coefficients
// (long double in precise mode). Polynomial in 2 variables: c[i][j] is the
// coefficient of x^i y^j (rows = x-degree, columns = y-degree,
// always the same length per row after ptrim2T). Guards:
// degree in each variable <= 18 on input, total degree <= 20 and basis
// <= 16 in Buchberger; any failure -- or the final validation (every
// S-pair of the basis reduces to 0 and the generators reduce to 0) -- returns
// false and the caller raises a clean error, never a wrong basis. Not the
// forbidden polynomial by-parts rule (rounds 7/8) -- it is polynomial
// algebra, with no cancelling expansion.
template <typename T> inline void Engine::ptrim2T(std::vector<std::vector<T>>& p) {
    while (!p.empty()) {
        bool allz = true;
        for (const T& v : p.back()) if (v != T(0)) { allz = false; break; }
        if (!allz) break;
        p.pop_back();
    }
    std::size_t my = 0;
    for (const auto& row : p) my = std::max(my, row.size());
    while (my > 0) {
        bool allz = true;
        for (const auto& row : p) if (row.size() > my - 1 && row[my - 1] != T(0)) { allz = false; break; }
        if (!allz) break;
        --my;
    }
    for (auto& row : p) row.resize(my);
    while (!p.empty() && p.back().empty()) p.pop_back();
}
template <typename T> inline T Engine::pnorm2T(const std::vector<std::vector<T>>& p) {
    T m = T(0);
    for (const auto& row : p) for (const T& v : row) m = std::max(m, std::abs(v));
    return m;
}
template <typename T> inline void Engine::ptrimTol2T(std::vector<std::vector<T>>& p, T tol) {
    for (auto& row : p) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
    ptrim2T(p);
}
// Leading monomial in lex order x>y: largest i, then largest j.
template <typename T> inline std::pair<int, int> Engine::lm2T(const std::vector<std::vector<T>>& p) {
    for (int i = static_cast<int>(p.size()) - 1; i >= 0; --i)
        for (int j = static_cast<int>(p[static_cast<std::size_t>(i)].size()) - 1; j >= 0; --j)
            if (p[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)] != T(0)) return {i, j};
    return {-1, -1};
}
template <typename T> inline std::vector<std::vector<T>> Engine::padd2T(const std::vector<std::vector<T>>& a,
                                                                 const std::vector<std::vector<T>>& b) {
    const std::size_t nx = std::max(a.size(), b.size());
    std::size_t ny = 0;
    for (const auto& r : a) ny = std::max(ny, r.size());
    for (const auto& r : b) ny = std::max(ny, r.size());
    std::vector<std::vector<T>> c(nx, std::vector<T>(ny, T(0)));
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < a[i].size(); ++j) c[i][j] += a[i][j];
    for (std::size_t i = 0; i < b.size(); ++i)
        for (std::size_t j = 0; j < b[i].size(); ++j) c[i][j] += b[i][j];
    ptrim2T(c);
    return c;
}
template <typename T> inline std::vector<std::vector<T>> Engine::psub2T(const std::vector<std::vector<T>>& a,
                                                                 const std::vector<std::vector<T>>& b) {
    const std::size_t nx = std::max(a.size(), b.size());
    std::size_t ny = 0;
    for (const auto& r : a) ny = std::max(ny, r.size());
    for (const auto& r : b) ny = std::max(ny, r.size());
    std::vector<std::vector<T>> c(nx, std::vector<T>(ny, T(0)));
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < a[i].size(); ++j) c[i][j] += a[i][j];
    for (std::size_t i = 0; i < b.size(); ++i)
        for (std::size_t j = 0; j < b[i].size(); ++j) c[i][j] -= b[i][j];
    ptrim2T(c);
    return c;
}
template <typename T> inline std::vector<std::vector<T>> Engine::pmulMono2T(const std::vector<std::vector<T>>& p,
                                                                     int di, int dj, T s) {
    if (p.empty() || s == T(0)) return {};
    const std::size_t ny = p[0].size();
    std::vector<std::vector<T>> c(p.size() + static_cast<std::size_t>(di),
                                   std::vector<T>(ny + static_cast<std::size_t>(dj), T(0)));
    for (std::size_t i = 0; i < p.size(); ++i)
        for (std::size_t j = 0; j < p[i].size(); ++j) c[i + static_cast<std::size_t>(di)][j + static_cast<std::size_t>(dj)] = s * p[i][j];
    ptrim2T(c);
    return c;
}
// S-polynomial: L = lcm of the leading monomials; S = (L/lt f) f - (L/lt g) g.
template <typename T> inline std::vector<std::vector<T>> Engine::sPoly2T(const std::vector<std::vector<T>>& f,
                                                                  const std::vector<std::vector<T>>& g) {
    const auto [fi, fj] = lm2T<T>(f);
    const auto [gi, gj] = lm2T<T>(g);
    const int li = std::max(fi, gi), lj = std::max(fj, gj);
    return psub2T<T>(pmulMono2T<T>(f, li - fi, lj - fj, T(1) / f[static_cast<std::size_t>(fi)][static_cast<std::size_t>(fj)]),
                     pmulMono2T<T>(g, li - gi, lj - gj, T(1) / g[static_cast<std::size_t>(gi)][static_cast<std::size_t>(gj)]));
}
// Multivariate division of h by G (remainder in r); false if it does not converge
// within the guard (2000 steps). Coefficients <= 1e-12 of scale are
// treated as zero (same practice as polyGCDT, there with 1e-9);
// round 739: 1e-16 in long double, whose noise floor is far lower
// (a flat 1e-12 trim destroyed legitimate coefficients when the
// intermediate scale reached ~1e6, shifted Himmelblau).
template <typename T> inline bool Engine::reduce2T(std::vector<std::vector<T>> h,
                                           const std::vector<std::vector<std::vector<T>>>& G,
                                           std::vector<std::vector<T>>& r, T* peak) {
    r.clear();
    if (peak) *peak = T(0);
    int guard = 0;
    while (true) {
        const T sc = std::max(T(1), pnorm2T<T>(h));
        if (peak) *peak = std::max(*peak, sc);  // r739: intermediate scale
        ptrimTol2T<T>(h, (std::is_same_v<T, double> ? T(1e-12) : T(1e-16)) * sc);
        if (h.empty()) return true;
        if (++guard > 2000) return false;
        const auto [li, lj] = lm2T<T>(h);
        const T hc = h[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
        bool done = false;
        for (const auto& g : G) {
            const auto [gi, gj] = lm2T<T>(g);
            if (gi < 0 || gi > li || gj > lj) continue;
            h = psub2T<T>(h, pmulMono2T<T>(g, li - gi, lj - gj,
                                           hc / g[static_cast<std::size_t>(gi)][static_cast<std::size_t>(gj)]));
            done = true;
            break;
        }
        if (!done) {  // leading term not divisible: goes to the remainder
            if (r.size() < static_cast<std::size_t>(li) + 1) r.resize(static_cast<std::size_t>(li) + 1);
            if (r[static_cast<std::size_t>(li)].size() < static_cast<std::size_t>(lj) + 1)
                r[static_cast<std::size_t>(li)].resize(static_cast<std::size_t>(lj) + 1, T(0));
            r[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)] += hc;
            h[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)] = T(0);
            ptrim2T<T>(h);
        }
    }
}
// ---------- Groebner in 3 variables (item 11, part 11) ----------
// Same machinery as part 7, on 3D grids c[i][j][k] = coef. of
// x^i y^j z^k, lex order x>y>z. Same guards: degree <= 18 in each
// variable on input, total degree <= 20 and basis <= 16 in Buchberger;
// any failure -- or the final validation -- returns false and the
// caller raises a clean error, never a wrong basis. Not the polynomial
// by-parts forbidden rule (rounds 7/8) -- it is polynomial algebra,
// with no cancelling expansion.
template <typename T> inline void Engine::ptrim3T(std::vector<std::vector<std::vector<T>>>& p) {
    while (!p.empty()) {
        bool allz = true;
        for (const auto& row : p.back()) {
            if (!allz) break;
            for (const T& v : row) if (v != T(0)) { allz = false; break; }
        }
        if (!allz) break;
        p.pop_back();
    }
    std::size_t my = 0, mz = 0;
    for (const auto& pl : p) {
        my = std::max(my, pl.size());
        for (const auto& row : pl) mz = std::max(mz, row.size());
    }
    while (my > 0) {
        bool allz = true;
        for (const auto& pl : p) {
            if (pl.size() > my - 1) {
                for (const T& v : pl[my - 1]) if (v != T(0)) { allz = false; break; }
                if (!allz) break;
            }
        }
        if (!allz) break;
        --my;
    }
    while (mz > 0) {
        bool allz = true;
        for (const auto& pl : p) {
            for (const auto& row : pl) {
                if (row.size() > mz - 1 && row[mz - 1] != T(0)) { allz = false; break; }
                if (!allz) break;
            }
            if (!allz) break;
        }
        if (!allz) break;
        --mz;
    }
    for (auto& pl : p) { pl.resize(my); for (auto& row : pl) row.resize(mz); }
    while (!p.empty() && p.back().empty()) p.pop_back();
}
template <typename T> inline T Engine::pnorm3T(const std::vector<std::vector<std::vector<T>>>& p) {
    T m = T(0);
    for (const auto& pl : p) for (const auto& row : pl) for (const T& v : row) m = std::max(m, std::abs(v));
    return m;
}
template <typename T> inline void Engine::ptrimTol3T(std::vector<std::vector<std::vector<T>>>& p, T tol) {
    for (auto& pl : p) for (auto& row : pl) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
    ptrim3T(p);
}
// Leading monomial in lex order x>y>z: largest i, then largest j, then largest k.
template <typename T> inline std::tuple<int, int, int> Engine::lm3T(const std::vector<std::vector<std::vector<T>>>& p) {
    for (int i = static_cast<int>(p.size()) - 1; i >= 0; --i)
        for (int j = static_cast<int>(p[static_cast<std::size_t>(i)].size()) - 1; j >= 0; --j)
            for (int k = static_cast<int>(p[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)].size()) - 1; k >= 0; --k)
                if (p[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)][static_cast<std::size_t>(k)] != T(0)) return {i, j, k};
    return {-1, -1, -1};
}
template <typename T> inline std::vector<std::vector<std::vector<T>>> Engine::padd3T(const std::vector<std::vector<std::vector<T>>>& a,
                                                                              const std::vector<std::vector<std::vector<T>>>& b) {
    const std::size_t nx = std::max(a.size(), b.size());
    std::size_t ny = 0, nz = 0;
    for (const auto& pl : a) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
    for (const auto& pl : b) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
    std::vector<std::vector<std::vector<T>>> c(nx, std::vector<std::vector<T>>(ny, std::vector<T>(nz, T(0))));
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < a[i].size(); ++j)
            for (std::size_t k = 0; k < a[i][j].size(); ++k) c[i][j][k] += a[i][j][k];
    for (std::size_t i = 0; i < b.size(); ++i)
        for (std::size_t j = 0; j < b[i].size(); ++j)
            for (std::size_t k = 0; k < b[i][j].size(); ++k) c[i][j][k] += b[i][j][k];
    ptrim3T(c);
    return c;
}
template <typename T> inline std::vector<std::vector<std::vector<T>>> Engine::psub3T(const std::vector<std::vector<std::vector<T>>>& a,
                                                                              const std::vector<std::vector<std::vector<T>>>& b) {
    const std::size_t nx = std::max(a.size(), b.size());
    std::size_t ny = 0, nz = 0;
    for (const auto& pl : a) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
    for (const auto& pl : b) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
    std::vector<std::vector<std::vector<T>>> c(nx, std::vector<std::vector<T>>(ny, std::vector<T>(nz, T(0))));
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < a[i].size(); ++j)
            for (std::size_t k = 0; k < a[i][j].size(); ++k) c[i][j][k] += a[i][j][k];
    for (std::size_t i = 0; i < b.size(); ++i)
        for (std::size_t j = 0; j < b[i].size(); ++j)
            for (std::size_t k = 0; k < b[i][j].size(); ++k) c[i][j][k] -= b[i][j][k];
    ptrim3T(c);
    return c;
}
template <typename T> inline std::vector<std::vector<std::vector<T>>> Engine::pmulMono3T(const std::vector<std::vector<std::vector<T>>>& p,
                                                                                  int di, int dj, int dk, T s) {
    if (p.empty() || s == T(0)) return {};
    const std::size_t ny = p[0].size();
    const std::size_t nz = p[0].empty() ? 0 : p[0][0].size();
    std::vector<std::vector<std::vector<T>>> c(p.size() + static_cast<std::size_t>(di),
        std::vector<std::vector<T>>(ny + static_cast<std::size_t>(dj), std::vector<T>(nz + static_cast<std::size_t>(dk), T(0))));
    for (std::size_t i = 0; i < p.size(); ++i)
        for (std::size_t j = 0; j < p[i].size(); ++j)
            for (std::size_t k = 0; k < p[i][j].size(); ++k)
                c[i + static_cast<std::size_t>(di)][j + static_cast<std::size_t>(dj)][k + static_cast<std::size_t>(dk)] = s * p[i][j][k];
    ptrim3T(c);
    return c;
}
// S-polynomial: L = lcm of the leading monomials; S = (L/lt f) f - (L/lt g) g.
template <typename T> inline std::vector<std::vector<std::vector<T>>> Engine::sPoly3T(const std::vector<std::vector<std::vector<T>>>& f,
                                                                               const std::vector<std::vector<std::vector<T>>>& g) {
    const auto [fi, fj, fk] = lm3T<T>(f);
    const auto [gi, gj, gk] = lm3T<T>(g);
    const int li = std::max(fi, gi), lj = std::max(fj, gj), lk = std::max(fk, gk);
    return psub3T<T>(pmulMono3T<T>(f, li - fi, lj - fj, lk - fk, T(1) / f[static_cast<std::size_t>(fi)][static_cast<std::size_t>(fj)][static_cast<std::size_t>(fk)]),
                     pmulMono3T<T>(g, li - gi, lj - gj, lk - gk, T(1) / g[static_cast<std::size_t>(gi)][static_cast<std::size_t>(gj)][static_cast<std::size_t>(gk)]));
}
// Multivariate division of h by G (remainder in r); false if it does not converge
// within the guard (2000 steps). Coefficients <= 1e-12 of scale are
// treated as zero (same practice as reduce2T; 1e-16 in long
// double, round 739).
template <typename T> inline bool Engine::reduce3T(std::vector<std::vector<std::vector<T>>> h,
                                           const std::vector<std::vector<std::vector<std::vector<T>>>>& G,
                                           std::vector<std::vector<std::vector<T>>>& r, T* peak) {
    r.clear();
    if (peak) *peak = T(0);
    int guard = 0;
    while (true) {
        const T sc = std::max(T(1), pnorm3T<T>(h));
        if (peak) *peak = std::max(*peak, sc);  // r739: intermediate scale
        ptrimTol3T<T>(h, (std::is_same_v<T, double> ? T(1e-12) : T(1e-16)) * sc);
        if (h.empty()) return true;
        if (++guard > 2000) return false;
        const auto [li, lj, lk] = lm3T<T>(h);
        const T hc = h[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)][static_cast<std::size_t>(lk)];
        bool done = false;
        for (const auto& g : G) {
            const auto [gi, gj, gk] = lm3T<T>(g);
            if (gi < 0 || gi > li || gj > lj || gk > lk) continue;
            h = psub3T<T>(h, pmulMono3T<T>(g, li - gi, lj - gj, lk - gk,
                                           hc / g[static_cast<std::size_t>(gi)][static_cast<std::size_t>(gj)][static_cast<std::size_t>(gk)]));
            done = true;
            break;
        }
        if (!done) {  // leading term not divisible: goes to the remainder
            if (r.size() < static_cast<std::size_t>(li) + 1) r.resize(static_cast<std::size_t>(li) + 1);
            if (r[static_cast<std::size_t>(li)].size() < static_cast<std::size_t>(lj) + 1)
                r[static_cast<std::size_t>(li)].resize(static_cast<std::size_t>(lj) + 1);
            if (r[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)].size() < static_cast<std::size_t>(lk) + 1)
                r[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)].resize(static_cast<std::size_t>(lk) + 1, T(0));
            r[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)][static_cast<std::size_t>(lk)] += hc;
            h[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)][static_cast<std::size_t>(lk)] = T(0);
            ptrim3T<T>(h);
        }
    }
}
// Buchberger in 3 variables: G is the reduced Groebner basis (monic,
// ordered by decreasing lex x>y>z leading monomial); false on any
// guard or validation failure.
template <typename T> inline bool Engine::groebnerBasis3T(const std::vector<std::vector<std::vector<std::vector<T>>>>& gensIn,
                                                  std::vector<std::vector<std::vector<std::vector<T>>>>& G,
                                                  int maxTotalDeg, int maxBasis) {
    G.clear();
    std::vector<std::vector<std::vector<std::vector<T>>>> gens;
    for (const auto& f : gensIn) {
        std::vector<std::vector<std::vector<T>>> p = f;
        ptrimTol3T<T>(p, (std::is_same_v<T, double> ? T(1e-12) : T(1e-16)) * std::max(T(1), pnorm3T<T>(p)));
        if (p.empty()) continue;
        const auto [li, lj, lk] = lm3T<T>(p);
        const T lc = p[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)][static_cast<std::size_t>(lk)];
        for (auto& pl : p) for (auto& row : pl) for (T& v : row) v /= lc;
        gens.push_back(std::move(p));
    }
    if (gens.empty()) return false;  // zero ideal: no basis
    if (gens.size() == 1) { G = gens; return true; }  // a single monic generator is already a reduced basis
    G = gens;
    std::vector<std::pair<int, int>> pairs;
    for (int i = 0; i < static_cast<int>(G.size()); ++i)
        for (int j = i + 1; j < static_cast<int>(G.size()); ++j) pairs.emplace_back(i, j);
    int iter = 0;
    while (!pairs.empty()) {
        if (++iter > 1000) return false;
        const auto [i, j] = pairs.back();
        pairs.pop_back();
        const auto [ai, aj, ak] = lm3T<T>(G[static_cast<std::size_t>(i)]);
        const auto [bi, bj, bk] = lm3T<T>(G[static_cast<std::size_t>(j)]);
        // product criterion: coprime leading monomials => S reduces to 0
        if (std::min(ai, bi) == 0 && std::min(aj, bj) == 0 && std::min(ak, bk) == 0) continue;
        const std::vector<std::vector<std::vector<T>>> s = sPoly3T<T>(G[static_cast<std::size_t>(i)], G[static_cast<std::size_t>(j)]);
        std::vector<std::vector<std::vector<T>>> r;
        T peak = T(0);
        if (!reduce3T<T>(s, G, r, &peak)) return false;
        const T sc = std::max({T(1), pnorm3T<T>(s), peak});
        // Round 739: a remainder tiny against the S-polynomial scale
        // sits at the rounding-noise floor (the Himmelblau gradient
        // in 2 variables left 5e-11 against scale 4393); normalising
        // it monic invents a basis polynomial and cascades to {1}.
        // In double, redo the whole basis in long double, whose
        // noise floor is far below; the scale-aware trim below then
        // only declares remainders below its trim floor zero.
        if (!r.empty() && pnorm3T<T>(r) <= T(1e-10) * sc) {
            if constexpr (std::is_same_v<T, double>) {
                std::vector<std::vector<std::vector<std::vector<long double>>>> gensL;
                for (const auto& f : gensIn) {
                    std::vector<std::vector<std::vector<long double>>> p;
                    for (const auto& pl : f) {
                        std::vector<std::vector<long double>> q;
                        for (const auto& row : pl) q.emplace_back(row.begin(), row.end());
                        p.push_back(std::move(q));
                    }
                    gensL.push_back(std::move(p));
                }
                std::vector<std::vector<std::vector<std::vector<long double>>>> GL;
                if (!groebnerBasis3T<long double>(gensL, GL, maxTotalDeg, maxBasis)) return false;
                G.clear();
                for (const auto& f : GL) {
                    std::vector<std::vector<std::vector<T>>> p;
                    for (const auto& pl : f) {
                        std::vector<std::vector<T>> q;
                        for (const auto& row : pl) q.emplace_back(row.begin(), row.end());
                        p.push_back(std::move(q));
                    }
                    G.push_back(std::move(p));
                }
                return true;
            }
        }
        ptrimTol3T<T>(r, (std::is_same_v<T, double> ? T(1e-12) : T(1e-14)) * std::max(sc, pnorm3T<T>(r)));
        if (r.empty()) continue;
        int deg = 0;
        for (int a = 0; a < static_cast<int>(r.size()); ++a)
            for (int b = 0; b < static_cast<int>(r[static_cast<std::size_t>(a)].size()); ++b)
                for (int c = 0; c < static_cast<int>(r[static_cast<std::size_t>(a)][static_cast<std::size_t>(b)].size()); ++c)
                    if (r[static_cast<std::size_t>(a)][static_cast<std::size_t>(b)][static_cast<std::size_t>(c)] != T(0))
                        deg = std::max(deg, a + b + c);
        if (deg > maxTotalDeg || static_cast<int>(G.size()) >= maxBasis) return false;
        const auto [li, lj, lk] = lm3T<T>(r);
        const T lc = r[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)][static_cast<std::size_t>(lk)];
        for (auto& pl : r) for (auto& row : pl) for (T& v : row) v /= lc;
        const int ni = static_cast<int>(G.size());
        G.push_back(r);
        for (int k = 0; k < ni; ++k) pairs.emplace_back(k, ni);
    }
    // minimal basis: drop g whose LM is divisible by another's LM
    // (on equal LM, the lowest index stays)
    std::vector<std::vector<std::vector<std::vector<T>>>> min;
    for (int i = 0; i < static_cast<int>(G.size()); ++i) {
        const auto [li, lj, lk] = lm3T<T>(G[static_cast<std::size_t>(i)]);
        bool drop = false;
        for (int j = 0; j < static_cast<int>(G.size()) && !drop; ++j) {
            if (i == j) continue;
            const auto [mi, mj, mk] = lm3T<T>(G[static_cast<std::size_t>(j)]);
            if (mi <= li && mj <= lj && mk <= lk && (mi < li || mj < lj || mk < lk || j < i)) drop = true;
        }
        if (!drop) min.push_back(G[static_cast<std::size_t>(i)]);
    }
    G = std::move(min);
    // reduced basis: each g reduced by the others, monic
    for (int i = 0; i < static_cast<int>(G.size()); ++i) {
        std::vector<std::vector<std::vector<std::vector<T>>>> others;
        for (int j = 0; j < static_cast<int>(G.size()); ++j)
            if (j != i) others.push_back(G[static_cast<std::size_t>(j)]);
        std::vector<std::vector<std::vector<T>>> r;
        if (!reduce3T<T>(G[static_cast<std::size_t>(i)], others, r)) return false;
        ptrimTol3T<T>(r, (std::is_same_v<T, double> ? T(1e-12) : T(1e-16)) * std::max(T(1), pnorm3T<T>(r)));
        if (r.empty()) return false;
        const auto [li, lj, lk] = lm3T<T>(r);
        const T lc = r[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)][static_cast<std::size_t>(lk)];
        for (auto& pl : r) for (auto& row : pl) for (T& v : row) v /= lc;
        G[static_cast<std::size_t>(i)] = std::move(r);
    }
    std::sort(G.begin(), G.end(), [](const std::vector<std::vector<std::vector<T>>>& a, const std::vector<std::vector<std::vector<T>>>& b) {
        const auto [ai, aj, ak] = lm3T<T>(a);
        const auto [bi, bj, bk] = lm3T<T>(b);
        if (ai != bi) return ai > bi;
        if (aj != bj) return aj > bj;
        return ak > bk;
    });
    // validation: every S-pair of the basis reduces to 0 and the
    // generators reduce to 0, measured against the intermediate
    // scale of the reduction (round 739: against the input norm
    // alone, a good basis failed when substitution amplified the
    // residual -- shifted Himmelblau left 3e-4 against peak 2e6)
    for (int i = 0; i < static_cast<int>(G.size()); ++i)
        for (int j = i + 1; j < static_cast<int>(G.size()); ++j) {
            const std::vector<std::vector<std::vector<T>>> s = sPoly3T<T>(G[static_cast<std::size_t>(i)], G[static_cast<std::size_t>(j)]);
            std::vector<std::vector<std::vector<T>>> r;
            T peak = T(0);
            if (!reduce3T<T>(s, G, r, &peak)) return false;
            if (pnorm3T<T>(r) > T(1e-9) * std::max({T(1), pnorm3T<T>(s), peak})) return false;
        }
    for (const auto& f : gensIn) {
        std::vector<std::vector<std::vector<T>>> r;
        T peak = T(0);
        if (!reduce3T<T>(f, G, r, &peak)) return false;
        if (pnorm3T<T>(r) > T(1e-9) * std::max({T(1), pnorm3T<T>(f), peak})) return false;
    }
    return true;
}
// Buchberger: G is the reduced Groebner basis (monic, ordered by
// decreasing lex leading monomial); false on any guard failure
// or validation failure. gensIn are the ideal generators (item 11,
// part 9: 2..4 generators; before only 2).
template <typename T> inline bool Engine::groebnerBasisT(const std::vector<std::vector<std::vector<T>>>& gensIn,
                                                 std::vector<std::vector<std::vector<T>>>& G,
                                                 int maxTotalDeg, int maxBasis) {
    G.clear();
    std::vector<std::vector<std::vector<T>>> gens;
    for (const auto& f : gensIn) {
        std::vector<std::vector<T>> p = f;
        ptrimTol2T<T>(p, (std::is_same_v<T, double> ? T(1e-12) : T(1e-16)) * std::max(T(1), pnorm2T<T>(p)));
        if (p.empty()) continue;
        const auto [li, lj] = lm2T<T>(p);
        const T lc = p[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
        for (auto& row : p) for (T& v : row) v /= lc;
        gens.push_back(std::move(p));
    }
    if (gens.empty()) return false;  // zero ideal: no basis
    if (gens.size() == 1) { G = gens; return true; }  // a single monic generator is already a reduced basis
    G = gens;
    std::vector<std::pair<int, int>> pairs;
    for (int i = 0; i < static_cast<int>(G.size()); ++i)
        for (int j = i + 1; j < static_cast<int>(G.size()); ++j) pairs.emplace_back(i, j);
    int iter = 0;
    while (!pairs.empty()) {
        if (++iter > 1000) return false;
        const auto [i, j] = pairs.back();
        pairs.pop_back();
        const auto [ai, aj] = lm2T<T>(G[static_cast<std::size_t>(i)]);
        const auto [bi, bj] = lm2T<T>(G[static_cast<std::size_t>(j)]);
        // product criterion: coprime leading monomials => S reduces to 0
        if (std::min(ai, bi) == 0 && std::min(aj, bj) == 0) continue;
        const std::vector<std::vector<T>> s = sPoly2T<T>(G[static_cast<std::size_t>(i)], G[static_cast<std::size_t>(j)]);
        std::vector<std::vector<T>> r;
        T peak = T(0);
        if (!reduce2T<T>(s, G, r, &peak)) return false;
        const T sc = std::max({T(1), pnorm2T<T>(s), peak});
        // Round 739: a remainder tiny against the S-polynomial scale
        // sits at the rounding-noise floor -- the Himmelblau
        // gradient left 5e-11 against an intermediate scale of 4393, and normalising
        // that noise monic invented a y^7 basis polynomial that
        // cascaded to {1} (gsolve/crit reported no real point).
        // In double, redo the whole basis in long double, whose
        // noise floor is far below; the scale-aware trim below then
        // only declares remainders below its trim floor zero.
        if (!r.empty() && pnorm2T<T>(r) <= T(1e-10) * sc) {
            if constexpr (std::is_same_v<T, double>) {
                std::vector<std::vector<std::vector<long double>>> gensL;
                for (const auto& f : gensIn) {
                    std::vector<std::vector<long double>> p;
                    for (const auto& row : f) p.emplace_back(row.begin(), row.end());
                    gensL.push_back(std::move(p));
                }
                std::vector<std::vector<std::vector<long double>>> GL;
                if (!groebnerBasisT<long double>(gensL, GL, maxTotalDeg, maxBasis)) return false;
                G.clear();
                for (const auto& f : GL) {
                    std::vector<std::vector<T>> p;
                    for (const auto& row : f) p.emplace_back(row.begin(), row.end());
                    G.push_back(std::move(p));
                }
                return true;
            }
        }
        ptrimTol2T<T>(r, (std::is_same_v<T, double> ? T(1e-12) : T(1e-14)) * std::max(sc, pnorm2T<T>(r)));
        if (r.empty()) continue;
        int deg = 0;
        for (int a = 0; a < static_cast<int>(r.size()); ++a)
            for (int b = 0; b < static_cast<int>(r[static_cast<std::size_t>(a)].size()); ++b)
                if (r[static_cast<std::size_t>(a)][static_cast<std::size_t>(b)] != T(0)) deg = std::max(deg, a + b);
        if (deg > maxTotalDeg || static_cast<int>(G.size()) >= maxBasis) return false;
        const auto [li, lj] = lm2T<T>(r);
        const T lc = r[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
        for (auto& row : r) for (T& v : row) v /= lc;
        const int ni = static_cast<int>(G.size());
        G.push_back(r);
        for (int k = 0; k < ni; ++k) pairs.emplace_back(k, ni);
    }
    // minimal basis: drop g whose LM is divisible by another's LM
    // (on equal LM, the lowest index stays)
    std::vector<std::vector<std::vector<T>>> min;
    for (int i = 0; i < static_cast<int>(G.size()); ++i) {
        const auto [li, lj] = lm2T<T>(G[static_cast<std::size_t>(i)]);
        bool drop = false;
        for (int j = 0; j < static_cast<int>(G.size()) && !drop; ++j) {
            if (i == j) continue;
            const auto [mi, mj] = lm2T<T>(G[static_cast<std::size_t>(j)]);
            if (mi <= li && mj <= lj && (mi < li || mj < lj || j < i)) drop = true;
        }
        if (!drop) min.push_back(G[static_cast<std::size_t>(i)]);
    }
    G = std::move(min);
    // reduced basis: each g reduced by the others, monic
    for (int i = 0; i < static_cast<int>(G.size()); ++i) {
        std::vector<std::vector<std::vector<T>>> others;
        for (int j = 0; j < static_cast<int>(G.size()); ++j)
            if (j != i) others.push_back(G[static_cast<std::size_t>(j)]);
        std::vector<std::vector<T>> r;
        if (!reduce2T<T>(G[static_cast<std::size_t>(i)], others, r)) return false;
        ptrimTol2T<T>(r, (std::is_same_v<T, double> ? T(1e-12) : T(1e-16)) * std::max(T(1), pnorm2T<T>(r)));
        if (r.empty()) return false;
        const auto [li, lj] = lm2T<T>(r);
        const T lc = r[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
        for (auto& row : r) for (T& v : row) v /= lc;
        G[static_cast<std::size_t>(i)] = std::move(r);
    }
    std::sort(G.begin(), G.end(), [](const std::vector<std::vector<T>>& a, const std::vector<std::vector<T>>& b) {
        const auto [ai, aj] = lm2T<T>(a);
        const auto [bi, bj] = lm2T<T>(b);
        if (ai != bi) return ai > bi;
        return aj > bj;
    });
    // validation: every S-pair of the basis reduces to 0 and the
    // generators reduce to 0, measured against the intermediate
    // scale of the reduction (round 739: against the input norm
    // alone, a good basis failed when substitution amplified the
    // residual -- shifted Himmelblau left 3e-4 against peak 2e6,
    // 1.6e-10 relative; downstream solvers residual-check roots
    // against the original equations)
    for (int i = 0; i < static_cast<int>(G.size()); ++i)
        for (int j = i + 1; j < static_cast<int>(G.size()); ++j) {
            const std::vector<std::vector<T>> s = sPoly2T<T>(G[static_cast<std::size_t>(i)], G[static_cast<std::size_t>(j)]);
            std::vector<std::vector<T>> r;
            T peak = T(0);
            if (!reduce2T<T>(s, G, r, &peak)) return false;
            if (pnorm2T<T>(r) > T(1e-9) * std::max({T(1), pnorm2T<T>(s), peak})) return false;
        }
    for (const auto& f : gensIn) {
        std::vector<std::vector<T>> r;
        T peak = T(0);
        if (!reduce2T<T>(f, G, r, &peak)) return false;
        if (pnorm2T<T>(r) > T(1e-9) * std::max({T(1), pnorm2T<T>(f), peak})) return false;
    }
    return true;
}
// coefficients of a polynomial in x and y: c[i][j] = coef. of x^i y^j.
// Template on T (item 9, part 3): like polyCoefT, but in 2 variables
// (item 11, part 7). Degree in each variable <= 18.
template <typename T> inline bool Engine::polyCoef2T(Id i, std::vector<std::vector<T>>& c, int depth, int maxDeg) const {
    if (depth > 40) return false;
    const Node nd = t[i];
    std::vector<std::vector<T>> p, q;
    switch (nd.op) {
        case Op::Const: c = {{static_cast<T>(nd.v)}}; return true;
        case Op::Var: c = {{T(0)}, {T(1)}}; return true;
        case Op::VarY: c = {{T(0), T(1)}}; return true;
        case Op::Neg:
            if (!polyCoef2T<T>(nd.a, c, depth + 1, maxDeg)) return false;
            for (auto& row : c) for (T& v : row) v = -v;
            return true;
        case Op::Add: case Op::Sub: {
            // (r675) Left-spine flattening, as in polyCoefT: a dense
            // expanded polynomial is a long left-associated sum and
            // must not spend recursion depth per term. Accumulation
            // order is the original one (bit-identical coefficients);
            // trim after each term mirrors the recursive version.
            std::vector<std::pair<Id, bool>> steps;  // (term, positive)
            Id cur = i;
            bool pos = true;
            while (true) {
                const Node cn = t[cur];
                if (cn.op == Op::Neg) { pos = !pos; cur = cn.a; continue; }
                if (cn.op != Op::Add && cn.op != Op::Sub) break;
                steps.emplace_back(cn.b, pos == (cn.op == Op::Add));
                cur = cn.a;
            }
            if (!polyCoef2T<T>(cur, c, depth + 1, maxDeg)) return false;
            if (!pos) for (auto& row : c) for (T& v : row) v = -v;
            for (std::size_t s = steps.size(); s-- > 0;) {
                if (!polyCoef2T<T>(steps[s].first, q, depth + 1, maxDeg)) return false;
                const std::size_t nx = std::max(c.size(), q.size());
                std::size_t ny = 0;
                for (const auto& r : c) ny = std::max(ny, r.size());
                for (const auto& r : q) ny = std::max(ny, r.size());
                c.resize(nx);
                for (auto& row : c) row.resize(ny, T(0));
                for (std::size_t a = 0; a < q.size(); ++a)
                    for (std::size_t b = 0; b < q[a].size(); ++b)
                        c[a][b] += steps[s].second ? q[a][b] : -q[a][b];
                ptrim2T<T>(c);
            }
            return true;
        }
        case Op::Mul: {
            // (r675) Left-spine flattening for products, as above.
            std::vector<Id> factors;
            Id cur = i;
            bool neg = false;
            while (true) {
                const Node cn = t[cur];
                if (cn.op == Op::Neg) { neg = !neg; cur = cn.a; continue; }
                if (cn.op != Op::Mul) break;
                factors.push_back(cn.b);
                cur = cn.a;
            }
            if (!polyCoef2T<T>(cur, c, depth + 1, maxDeg)) return false;
            for (std::size_t s = factors.size(); s-- > 0;) {
                if (!polyCoef2T<T>(factors[s], q, depth + 1, maxDeg)) return false;
                if (c.size() + q.size() > static_cast<std::size_t>(maxDeg) + 2) return false;  // degree in x <= maxDeg
                std::size_t py = 0, qy = 0;
                for (const auto& r : c) py = std::max(py, r.size());
                for (const auto& r : q) qy = std::max(qy, r.size());
                if (py + qy > static_cast<std::size_t>(maxDeg) + 2) return false;  // degree in y <= maxDeg
                if (c.empty() || q.empty()) { c.clear(); continue; }
                p.assign(c.size() + q.size() - 1, std::vector<T>(py + qy - 1, T(0)));
                for (std::size_t a = 0; a < c.size(); ++a)
                    for (std::size_t b = 0; b < c[a].size(); ++b)
                        for (std::size_t d = 0; d < q.size(); ++d)
                            for (std::size_t e = 0; e < q[d].size(); ++e) p[a + d][b + e] += c[a][b] * q[d][e];
                c = std::move(p);
                ptrim2T<T>(c);
            }
            if (neg) for (auto& row : c) for (T& v : row) v = -v;
            return true;
        }
        case Op::PowI: {
            if (nd.n < 0 || nd.n > std::max(32, maxDeg) || !polyCoef2T<T>(nd.a, p, depth + 1, maxDeg)) return false;
            c = {{T(1)}};
            for (int k = 0; k < nd.n; ++k) {
                std::size_t py = 0, cy = 0;
                for (const auto& r : p) py = std::max(py, r.size());
                for (const auto& r : c) cy = std::max(cy, r.size());
                if (c.size() + p.size() > static_cast<std::size_t>(maxDeg) + 2 || cy + py > static_cast<std::size_t>(maxDeg) + 2) return false;
                std::vector<std::vector<T>> r(c.size() + p.size() - 1, std::vector<T>(cy + py - 1, T(0)));
                for (std::size_t a = 0; a < c.size(); ++a)
                    for (std::size_t b = 0; b < c[a].size(); ++b)
                        for (std::size_t d = 0; d < p.size(); ++d)
                            for (std::size_t e = 0; e < p[d].size(); ++e) r[a + d][b + e] += c[a][b] * p[d][e];
                c = std::move(r);
            }
            ptrim2T<T>(c);
            return true;
        }
        case Op::Div:
            if (!t[nd.b].hasX && !t[nd.b].hasY && polyCoef2T<T>(nd.a, c, depth + 1, maxDeg)) {
                for (auto& row : c) for (T& v : row) v /= t[nd.b].v;
                return true;
            }
            return false;
        default: return false;
    }
}
inline bool Engine::polyCoef2(Id i, std::vector<std::vector<double>>& c, int depth) const { return polyCoef2T<double>(i, c, depth); }

inline bool Engine::polyCoef2L(Id i, std::vector<std::vector<long double>>& c, int depth) const { return polyCoef2T<long double>(i, c, depth); }

// Rebuild the node of a polynomial in x and y from c[i][j]
// (sum of terms c*x^i*y^j, as fromCoefT for 1 variable).
template <typename T> inline Id Engine::fromCoef2T(const std::vector<std::vector<T>>& c) {
    Id r = NIL;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j) {
            if (c[i][j] == 0) continue;
            Id term = cst(c[i][j]);
            if (i > 0) term = mul(term, ipw(X, static_cast<int>(i)));
            if (j > 0) term = mul(term, ipw(Y, static_cast<int>(j)));
            r = r == NIL ? term : add(r, term);
        }
    return r == NIL ? cst(0) : r;
}
// Coefficients of a polynomial in x, y and z: c[i][j][k] = coef. of
// x^i y^j z^k (item 11, part 11). Degree in each variable <= 18.
template <typename T> inline bool Engine::polyCoef3T(Id i, std::vector<std::vector<std::vector<T>>>& c, int depth, int maxDeg) const {
    if (depth > 40) return false;
    const Node nd = t[i];
    std::vector<std::vector<std::vector<T>>> p, q;
    switch (nd.op) {
        case Op::Const: c = {{{static_cast<T>(nd.v)}}}; return true;
        case Op::Var: c = {{{T(0)}}, {{T(1)}}}; return true;
        case Op::VarY: c = {{{T(0)}, {T(1)}}}; return true;
        case Op::VarZ: c = {{{T(0), T(1)}}}; return true;
        case Op::Neg:
            if (!polyCoef3T<T>(nd.a, c, depth + 1, maxDeg)) return false;
            for (auto& pl : c) for (auto& row : pl) for (T& v : row) v = -v;
            return true;
        case Op::Add: case Op::Sub: {
            // (r675) Left-spine flattening, as in polyCoefT: a dense
            // expanded polynomial is a long left-associated sum and
            // must not spend recursion depth per term. Accumulation
            // order is the original one (bit-identical coefficients);
            // trim after each term mirrors the recursive version.
            std::vector<std::pair<Id, bool>> steps;  // (term, positive)
            Id cur = i;
            bool pos = true;
            while (true) {
                const Node cn = t[cur];
                if (cn.op == Op::Neg) { pos = !pos; cur = cn.a; continue; }
                if (cn.op != Op::Add && cn.op != Op::Sub) break;
                steps.emplace_back(cn.b, pos == (cn.op == Op::Add));
                cur = cn.a;
            }
            if (!polyCoef3T<T>(cur, c, depth + 1, maxDeg)) return false;
            if (!pos) for (auto& pl : c) for (auto& row : pl) for (T& v : row) v = -v;
            for (std::size_t s = steps.size(); s-- > 0;) {
                if (!polyCoef3T<T>(steps[s].first, q, depth + 1, maxDeg)) return false;
                const std::size_t nx = std::max(c.size(), q.size());
                std::size_t ny = 0, nz = 0;
                for (const auto& pl : c) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
                for (const auto& pl : q) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
                c.resize(nx);
                for (auto& pl : c) {
                    pl.resize(ny);
                    for (auto& row : pl) row.resize(nz, T(0));
                }
                for (std::size_t a = 0; a < q.size(); ++a)
                    for (std::size_t b = 0; b < q[a].size(); ++b)
                        for (std::size_t d = 0; d < q[a][b].size(); ++d)
                            c[a][b][d] += steps[s].second ? q[a][b][d] : -q[a][b][d];
                ptrim3T<T>(c);
            }
            return true;
        }
        case Op::Mul: {
            // (r675) Left-spine flattening for products, as above.
            std::vector<Id> factors;
            Id cur = i;
            bool neg = false;
            while (true) {
                const Node cn = t[cur];
                if (cn.op == Op::Neg) { neg = !neg; cur = cn.a; continue; }
                if (cn.op != Op::Mul) break;
                factors.push_back(cn.b);
                cur = cn.a;
            }
            if (!polyCoef3T<T>(cur, c, depth + 1, maxDeg)) return false;
            for (std::size_t s = factors.size(); s-- > 0;) {
                if (!polyCoef3T<T>(factors[s], q, depth + 1, maxDeg)) return false;
                if (c.size() + q.size() > static_cast<std::size_t>(maxDeg) + 2) return false;  // degree in x <= maxDeg
                std::size_t py = 0, qy = 0, pz = 0, qz = 0;
                for (const auto& pl : c) { py = std::max(py, pl.size()); for (const auto& row : pl) pz = std::max(pz, row.size()); }
                for (const auto& pl : q) { qy = std::max(qy, pl.size()); for (const auto& row : pl) qz = std::max(qz, row.size()); }
                if (py + qy > static_cast<std::size_t>(maxDeg) + 2 || pz + qz > static_cast<std::size_t>(maxDeg) + 2) return false;  // degree in y, z <= maxDeg
                if (c.empty() || q.empty()) { c.clear(); continue; }
                p.assign(c.size() + q.size() - 1, std::vector<std::vector<T>>(py + qy - 1, std::vector<T>(pz + qz - 1, T(0))));
                for (std::size_t a = 0; a < c.size(); ++a)
                    for (std::size_t b = 0; b < c[a].size(); ++b)
                        for (std::size_t d = 0; d < c[a][b].size(); ++d) {
                            if (c[a][b][d] == T(0)) continue;
                            for (std::size_t e = 0; e < q.size(); ++e)
                                for (std::size_t f = 0; f < q[e].size(); ++f)
                                    for (std::size_t g = 0; g < q[e][f].size(); ++g)
                                        p[a + e][b + f][d + g] += c[a][b][d] * q[e][f][g];
                        }
                c = std::move(p);
                ptrim3T<T>(c);
            }
            if (neg) for (auto& pl : c) for (auto& row : pl) for (T& v : row) v = -v;
            return true;
        }
        case Op::PowI: {
            if (nd.n < 0 || nd.n > std::max(32, maxDeg) || !polyCoef3T<T>(nd.a, p, depth + 1, maxDeg)) return false;
            c = {{{T(1)}}};
            for (int k = 0; k < nd.n; ++k) {
                std::size_t py = 0, cy = 0, pz = 0, cz = 0;
                for (const auto& pl : p) { py = std::max(py, pl.size()); for (const auto& row : pl) pz = std::max(pz, row.size()); }
                for (const auto& pl : c) { cy = std::max(cy, pl.size()); for (const auto& row : pl) cz = std::max(cz, row.size()); }
                if (c.size() + p.size() > static_cast<std::size_t>(maxDeg) + 2 || cy + py > static_cast<std::size_t>(maxDeg) + 2 || cz + pz > static_cast<std::size_t>(maxDeg) + 2) return false;
                std::vector<std::vector<std::vector<T>>> r(c.size() + p.size() - 1,
                    std::vector<std::vector<T>>(cy + py - 1, std::vector<T>(cz + pz - 1, T(0))));
                for (std::size_t a = 0; a < c.size(); ++a)
                    for (std::size_t b = 0; b < c[a].size(); ++b)
                        for (std::size_t d = 0; d < c[a][b].size(); ++d) {
                            if (c[a][b][d] == T(0)) continue;
                            for (std::size_t e = 0; e < p.size(); ++e)
                                for (std::size_t f = 0; f < p[e].size(); ++f)
                                    for (std::size_t g = 0; g < p[e][f].size(); ++g)
                                        r[a + e][b + f][d + g] += c[a][b][d] * p[e][f][g];
                        }
                c = std::move(r);
            }
            ptrim3T<T>(c);
            return true;
        }
        case Op::Div:
            // hasY covers z (VarZ sets hy = true), so a divisor with
            // z is rejected as before; a constant divisor is ok.
            if (!t[nd.b].hasX && !t[nd.b].hasY && polyCoef3T<T>(nd.a, c, depth + 1, maxDeg)) {
                for (auto& pl : c) for (auto& row : pl) for (T& v : row) v /= t[nd.b].v;
                return true;
            }
            return false;
        default: return false;
    }
}
// Rebuild the node of a polynomial in x, y and z from c[i][j][k]
// (sum of terms c*x^i*y^j*z^k, as fromCoef2T).
template <typename T> inline Id Engine::fromCoef3T(const std::vector<std::vector<std::vector<T>>>& c) {
    Id r = NIL;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k) {
                if (c[i][j][k] == 0) continue;
                Id term = cst(c[i][j][k]);
                if (i > 0) term = mul(term, ipw(X, static_cast<int>(i)));
                if (j > 0) term = mul(term, ipw(Y, static_cast<int>(j)));
                if (k > 0) term = mul(term, ipw(Z, static_cast<int>(k)));
                r = r == NIL ? term : add(r, term);
            }
    return r == NIL ? cst(0) : r;
}
// Does any node of the tree use z? (VarZ; hasY does not distinguish y from z.)
// Dispatch groebner between the 2D and 3D paths.
inline bool Engine::hasVarZ(Id i, int depth) const {
    if (depth > 64) return false;
    const Node nd = t[i];
    if (nd.op == Op::VarZ) return true;
    if (nd.op == Op::Const || nd.op == Op::Var || nd.op == Op::VarY || nd.op == Op::VarYp || nd.op == Op::VarU) return false;
    return hasVarZ(nd.a, depth + 1) || hasVarZ(nd.b, depth + 1) || hasVarZ(nd.c, depth + 1);
}
// Groebner basis in 4..12 atoms (round 717, heavy algebraic core
// part 59; Cat's decision 19/12/2026 15:57: groebner 4D first,
// then factor 4D; widened to 5..8 atoms in round 723, part 65,
// and to 9..12 atoms in round 728, part 70,
// as factorQuad4T/factorLin4T were in rounds 721/722): the grid
// engines above are fixed 2D/3D, so groebner(x-a, y-b) and
// groebner(x-a, y-b, z-c) refused cleanly at the 3-atom ceiling.
// This route is a sparse Buchberger over four to twelve atoms
// (keys/ids in lex order: x, y, z when present,
// then parameters by index), reached only as a fallback after the
// grid and renaming routes refuse, so anything that worked before
// is byte-identical. Same semantics and guards as the 3D path:
// degree <= 32 in each atom on input, total degree <= 36 and
// basis <= 24 in Buchberger, reduced monic basis ordered by
// decreasing lex leading monomial, final validation (every S-pair
// and every generator reduces to 0); any failure returns NIL and
// the caller raises a clean error, never a wrong basis. Double
// failure retries in long double, as on the 3D path. Thirteen or
// more atoms still refuse cleanly. Exponent vectors carry twelve slots,
// zero beyond the atom count, so the 4-atom path is unchanged. Not the forbidden polynomial
// by-parts rule -- polynomial algebra, no cancelling expansion.
template <typename T> inline Id Engine::groebner4T(const std::vector<Id>& fs, int k,
                                                   const std::vector<int>& keys, const std::vector<Id>& ids) {
    using Exp = std::array<int, 12>;
    using Poly = std::map<Exp, T>;  // lex ascending; leading term is rbegin
    auto slotOf = [&](int key) {
        for (int s = 0; s < static_cast<int>(keys.size()); ++s) if (keys[static_cast<std::size_t>(s)] == key) return s;
        return -1;
    };
    auto norm = [](const Poly& p) {
        T m = T(0);
        for (const auto& kv : p) m = std::max(m, std::abs(kv.second));
        return m;
    };
    std::function<void(Poly&)> trimTol = [&](Poly& p) {
        const T tol = T(1e-12) * std::max(T(1), norm(p));
        for (auto it = p.begin(); it != p.end();)
            if (std::abs(it->second) <= tol) it = p.erase(it); else ++it;
    };
    auto addInto = [](Poly& p, const Poly& q, T sign) {
        for (const auto& kv : q) {
            T& v = p[kv.first];
            v += sign * kv.second;
            if (v == T(0)) p.erase(kv.first);
        }
    };
    std::function<bool(const Poly&, const Poly&, Poly&)> mulPoly =
        [](const Poly& a, const Poly& b, Poly& out) {
            out.clear();
            if (a.empty() || b.empty()) return true;
            if (a.size() > 4096 / b.size()) return false;  // pair guard
            for (const auto& ka : a)
                for (const auto& kb : b) {
                    Exp e;
                    for (int s = 0; s < 12; ++s) {
                        e[static_cast<std::size_t>(s)] = ka.first[static_cast<std::size_t>(s)] + kb.first[static_cast<std::size_t>(s)];
                        if (e[static_cast<std::size_t>(s)] > 32) return false;  // degree per atom
                    }
                    T& v = out[e];
                    v += ka.second * kb.second;
                    if (v == T(0)) out.erase(e);
                    if (out.size() > 4096) return false;
                }
            return true;
        };
    // Extraction of a polynomial in the atoms; division only by
    // a nonzero constant. Add/Sub and Mul spines are flattened so a
    // dense expanded sum does not spend recursion depth per term.
    std::function<bool(Id, int, Poly&)> extract = [&](Id i, int depth, Poly& out) -> bool {
        if (depth > 40) return false;
        const Node nd = t[i];
        out.clear();
        switch (nd.op) {
            case Op::Const:
                if (nd.v != 0) out[Exp{}] = static_cast<T>(nd.v);
                return true;
            case Op::Var: case Op::VarY: case Op::VarZ: case Op::Param: {
                const int key = nd.op == Op::Var ? 0 : nd.op == Op::VarY ? 1 : nd.op == Op::VarZ ? 2 : 3 + nd.n;
                const int s = slotOf(key);
                if (s < 0) return false;
                Exp e{};
                e[static_cast<std::size_t>(s)] = 1;
                out[e] = T(1);
                return true;
            }
            case Op::Neg:
                if (!extract(nd.a, depth + 1, out)) return false;
                for (auto& kv : out) kv.second = -kv.second;
                return true;
            case Op::Add: case Op::Sub: {
                std::vector<std::pair<Id, bool>> steps;
                Id cur = i;
                bool pos = true;
                while (true) {
                    const Node cn = t[cur];
                    if (cn.op == Op::Neg) { pos = !pos; cur = cn.a; continue; }
                    if (cn.op != Op::Add && cn.op != Op::Sub) break;
                    steps.emplace_back(cn.b, pos == (cn.op == Op::Add));
                    cur = cn.a;
                }
                if (!extract(cur, depth + 1, out)) return false;
                if (!pos) for (auto& kv : out) kv.second = -kv.second;
                Poly q;
                for (std::size_t s = steps.size(); s-- > 0;) {
                    if (!extract(steps[s].first, depth + 1, q)) return false;
                    addInto(out, q, steps[s].second ? T(1) : T(-1));
                    if (out.size() > 4096) return false;
                }
                return true;
            }
            case Op::Mul: {
                std::vector<Id> factors;
                Id cur = i;
                bool neg = false;
                while (true) {
                    const Node cn = t[cur];
                    if (cn.op == Op::Neg) { neg = !neg; cur = cn.a; continue; }
                    if (cn.op != Op::Mul) break;
                    factors.push_back(cn.b);
                    cur = cn.a;
                }
                if (!extract(cur, depth + 1, out)) return false;
                Poly q, r;
                for (std::size_t s = factors.size(); s-- > 0;) {
                    if (!extract(factors[s], depth + 1, q)) return false;
                    if (!mulPoly(out, q, r)) return false;
                    out = std::move(r);
                }
                if (neg) for (auto& kv : out) kv.second = -kv.second;
                return true;
            }
            case Op::PowI: {
                if (nd.n < 0 || nd.n > 32) return false;
                Poly base, r;
                if (!extract(nd.a, depth + 1, base)) return false;
                out[Exp{}] = T(1);
                for (int e = 0; e < nd.n; ++e) {
                    if (!mulPoly(out, base, r)) return false;
                    out = std::move(r);
                }
                return true;
            }
            case Op::Div: {
                Poly den;
                if (!extract(nd.b, depth + 1, den)) return false;
                if (den.size() != 1 || den.begin()->first != Exp{}) return false;
                if (!extract(nd.a, depth + 1, out)) return false;
                const T d = den.begin()->second;
                for (auto& kv : out) kv.second /= d;
                return true;
            }
            default: return false;
        }
    };
    std::vector<Poly> gensIn;
    for (const Id& f : fs) {
        Poly p;
        if (!extract(f, 0, p)) return NIL;
        gensIn.push_back(std::move(p));
    }
    auto subMono = [](Poly& h, const Poly& g, const Exp& shift, T s) {
        for (const auto& kv : g) {
            Exp e;
            for (int u = 0; u < 12; ++u)
                e[static_cast<std::size_t>(u)] = kv.first[static_cast<std::size_t>(u)] + shift[static_cast<std::size_t>(u)];
            T& v = h[e];
            v -= s * kv.second;
            if (v == T(0)) h.erase(e);
        }
    };
    std::function<bool(Poly, const std::vector<Poly>&, Poly&)> reduce =
        [&](Poly h, const std::vector<Poly>& G, Poly& r) {
            r.clear();
            int guard = 0;
            while (true) {
                trimTol(h);
                if (h.empty()) return true;
                if (++guard > 2000) return false;
                const Exp le = h.rbegin()->first;
                const T hc = h.rbegin()->second;
                bool done = false;
                for (const Poly& g : G) {
                    if (g.empty()) continue;
                    const Exp ge = g.rbegin()->first;
                    Exp shift;
                    bool divides = true;
                    for (int u = 0; u < 12; ++u) {
                        shift[static_cast<std::size_t>(u)] = le[static_cast<std::size_t>(u)] - ge[static_cast<std::size_t>(u)];
                        if (shift[static_cast<std::size_t>(u)] < 0) divides = false;
                    }
                    if (!divides) continue;
                    subMono(h, g, shift, hc / g.rbegin()->second);
                    done = true;
                    break;
                }
                if (!done) {
                    r[le] += hc;
                    h.erase(le);
                }
            }
        };
    auto sPoly = [&](const Poly& f, const Poly& g) {
        const Exp fe = f.rbegin()->first, ge = g.rbegin()->first;
        Exp fs_, gs_;
        for (int u = 0; u < 12; ++u) {
            const int l = std::max(fe[static_cast<std::size_t>(u)], ge[static_cast<std::size_t>(u)]);
            fs_[static_cast<std::size_t>(u)] = l - fe[static_cast<std::size_t>(u)];
            gs_[static_cast<std::size_t>(u)] = l - ge[static_cast<std::size_t>(u)];
        }
        Poly s;
        subMono(s, f, fs_, T(-1) / f.rbegin()->second);
        subMono(s, g, gs_, T(1) / g.rbegin()->second);
        return s;
    };
    // Buchberger, mirroring groebnerBasis3T: monic generators,
    // product criterion, minimal then reduced basis, validation.
    std::vector<Poly> G;
    {
        std::vector<Poly> gens;
        for (const Poly& f : gensIn) {
            Poly p = f;
            trimTol(p);
            if (p.empty()) continue;
            const T lc = p.rbegin()->second;
            for (auto& kv : p) kv.second /= lc;
            gens.push_back(std::move(p));
        }
        auto fail = [&]() -> Id {
            if constexpr (std::is_same_v<T, double>) return groebner4T<long double>(fs, k, keys, ids);
            else return NIL;
        };
        if (gens.empty()) return NIL;  // zero ideal: no basis
        if (gens.size() == 1) {
            G = gens;
        } else {
            G = gens;
            std::vector<std::pair<int, int>> pairs;
            for (int i = 0; i < static_cast<int>(G.size()); ++i)
                for (int j = i + 1; j < static_cast<int>(G.size()); ++j) pairs.emplace_back(i, j);
            int iter = 0;
            while (!pairs.empty()) {
                if (++iter > 1000) return fail();
                const auto [i, j] = pairs.back();
                pairs.pop_back();
                const Exp ae = G[static_cast<std::size_t>(i)].rbegin()->first;
                const Exp be = G[static_cast<std::size_t>(j)].rbegin()->first;
                bool coprime = true;
                for (int u = 0; u < 12; ++u)
                    if (std::min(ae[static_cast<std::size_t>(u)], be[static_cast<std::size_t>(u)]) != 0) coprime = false;
                if (coprime) continue;  // product criterion
                Poly r;
                if (!reduce(sPoly(G[static_cast<std::size_t>(i)], G[static_cast<std::size_t>(j)]), G, r)) return fail();
                trimTol(r);
                if (r.empty()) continue;
                int deg = 0;
                for (const auto& kv : r) {
                    int d = 0;
                    for (int u = 0; u < 12; ++u) d += kv.first[static_cast<std::size_t>(u)];
                    deg = std::max(deg, d);
                }
                if (deg > 36 || static_cast<int>(G.size()) >= 24) return fail();
                const T lc = r.rbegin()->second;
                for (auto& kv : r) kv.second /= lc;
                const int ni = static_cast<int>(G.size());
                G.push_back(std::move(r));
                for (int u = 0; u < ni; ++u) pairs.emplace_back(u, ni);
            }
            std::vector<Poly> min;
            for (int i = 0; i < static_cast<int>(G.size()); ++i) {
                const Exp le = G[static_cast<std::size_t>(i)].rbegin()->first;
                bool drop = false;
                for (int j = 0; j < static_cast<int>(G.size()) && !drop; ++j) {
                    if (i == j) continue;
                    const Exp me = G[static_cast<std::size_t>(j)].rbegin()->first;
                    bool leq = true, strict = false;
                    for (int u = 0; u < 12; ++u) {
                        if (me[static_cast<std::size_t>(u)] > le[static_cast<std::size_t>(u)]) leq = false;
                        if (me[static_cast<std::size_t>(u)] < le[static_cast<std::size_t>(u)]) strict = true;
                    }
                    if (leq && (strict || j < i)) drop = true;
                }
                if (!drop) min.push_back(G[static_cast<std::size_t>(i)]);
            }
            G = std::move(min);
            for (int i = 0; i < static_cast<int>(G.size()); ++i) {
                std::vector<Poly> others;
                for (int j = 0; j < static_cast<int>(G.size()); ++j)
                    if (j != i) others.push_back(G[static_cast<std::size_t>(j)]);
                Poly r;
                if (!reduce(G[static_cast<std::size_t>(i)], others, r)) return fail();
                trimTol(r);
                if (r.empty()) return fail();
                const T lc = r.rbegin()->second;
                for (auto& kv : r) kv.second /= lc;
                G[static_cast<std::size_t>(i)] = std::move(r);
            }
            std::sort(G.begin(), G.end(), [](const Poly& a, const Poly& b) {
                return a.rbegin()->first > b.rbegin()->first;
            });
            for (int i = 0; i < static_cast<int>(G.size()); ++i)
                for (int j = i + 1; j < static_cast<int>(G.size()); ++j) {
                    const Poly s = sPoly(G[static_cast<std::size_t>(i)], G[static_cast<std::size_t>(j)]);
                    Poly r;
                    if (!reduce(s, G, r)) return fail();
                    if (norm(r) > T(1e-9) * std::max(T(1), norm(s))) return fail();
                }
            for (const Poly& f : gensIn) {
                Poly r;
                if (!reduce(f, G, r)) return fail();
                if (norm(r) > T(1e-9) * std::max(T(1), norm(f))) return fail();
            }
        }
    }
    if (k == 0) return cst(T(G.size()));
    if (k >= 1 && k > static_cast<int>(G.size())) return NIL;
    const Poly& p = G[static_cast<std::size_t>(k >= 1 ? k - 1 : 0)];
    Id r = NIL;
    for (const auto& kv : p) {
        Id term = cst(kv.second);
        for (int u = 0; u < static_cast<int>(ids.size()); ++u)
            if (kv.first[static_cast<std::size_t>(u)] > 0)
                term = mul(term, ipw(ids[static_cast<std::size_t>(u)], kv.first[static_cast<std::size_t>(u)]));
        r = r == NIL ? term : add(r, term);
    }
    return r == NIL ? cst(0) : r;
}
// Groebner basis over symbolic parameters (round 700, heavy
// algebraic core part 43): groebner(x^2-a^2, x-a) used to fail,
// because the grid extraction only knows x, y, z with numeric
// coefficients and a Param leaf refuses. Same renaming as
// factorParamT (round 699), now across all generators: a system
// in at most three atoms drawn from {x, y, z} plus parameters is,
// under renaming those atoms onto the x/y/z slots (x, y, z keep
// their own slot when present, parameters fill the free slots in
// index order), exactly a system the existing Buchberger routes
// handle; the basis polynomials rename back through substVars,
// and since renaming is a ring isomorphism the renamed-back set
// is the Groebner basis of the original ideal for the lex order
// induced by the slot order. Runs only as a fallback after the
// existing routes refuse, so anything that worked before is
// byte-identical; four to eight atoms go to the sparse route
// above (rounds 717/723), nine or more still refuse cleanly, as do
// non-polynomial shapes. Same k
// semantics as groebnerRatT; NIL means refusal. gsolve/gcsolve
// stay numeric-only: a symbolic parameter has no numeric root.
template <typename T> inline Id Engine::groebnerParamT(const std::vector<Id>& fs, int k) {
    std::map<int, Id> atoms;  // 0,1,2 = x,y,z; 3+idx = parameter
    std::unordered_set<Id> seen;
    std::vector<Id> stack(fs.begin(), fs.end());
    bool ok = true;
    while (!stack.empty() && ok) {
        const Id i = stack.back();
        stack.pop_back();
        if (!seen.insert(i).second) continue;
        if (seen.size() > 50000) { ok = false; break; }
        const Node nd = t[i];
        switch (nd.op) {
            case Op::Const: break;
            case Op::Var: atoms.emplace(0, i); break;
            case Op::VarY: atoms.emplace(1, i); break;
            case Op::VarZ: atoms.emplace(2, i); break;
            case Op::Param: atoms.emplace(3 + nd.n, i); break;
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                stack.push_back(nd.a);
                stack.push_back(nd.b);
                break;
            case Op::Neg: case Op::PowI: stack.push_back(nd.a); break;
            default: ok = false; break;
        }
    }
    if (!ok || atoms.empty() || atoms.size() > 12) return NIL;
    if (atoms.size() >= 4) {  // rounds 717/723/728: sparse 4..12-atom Buchberger
        std::vector<int> keys;
        std::vector<Id> ids;
        for (const auto& kv : atoms) { keys.push_back(kv.first); ids.push_back(kv.second); }
        return groebner4T<T>(fs, k, keys, ids);
    }
    bool hasParam = false;
    for (const auto& kv : atoms) if (kv.first >= 3) hasParam = true;
    if (!hasParam) return NIL;
    int slotOf[3] = {-1, -1, -1};
    std::map<int, int> atomSlot;
    for (const auto& kv : atoms)
        if (kv.first < 3) { atomSlot[kv.first] = kv.first; slotOf[kv.first] = kv.first; }
    for (const auto& kv : atoms)
        if (kv.first >= 3) {
            int s = 0;
            while (s < 3 && slotOf[s] >= 0) ++s;
            if (s >= 3) return NIL;
            slotOf[s] = kv.first;
            atomSlot[kv.first] = s;
        }
    const Id slotId[3] = {X, Y, Z};
    Id repl[3] = {X, Y, Z};
    int active = 0;
    for (int s = 0; s < 3; ++s)
        if (slotOf[s] >= 0) { repl[s] = atoms[slotOf[s]]; active |= 1 << s; }
    std::unordered_map<Id, Id> memo;
    std::function<Id(Id)> rec = [&](Id i) -> Id {
        const auto it = memo.find(i);
        if (it != memo.end()) return it->second;
        const Node nd = t[i];
        Id r;
        switch (nd.op) {
            case Op::Const: r = i; break;
            case Op::Var: r = slotId[atomSlot[0]]; break;
            case Op::VarY: r = slotId[atomSlot[1]]; break;
            case Op::VarZ: r = slotId[atomSlot[2]]; break;
            case Op::Param: r = slotId[atomSlot[3 + nd.n]]; break;
            case Op::Add: r = add(rec(nd.a), rec(nd.b)); break;
            case Op::Sub: r = sub(rec(nd.a), rec(nd.b)); break;
            case Op::Mul: r = mul(rec(nd.a), rec(nd.b)); break;
            case Op::Div: r = dv(rec(nd.a), rec(nd.b)); break;
            case Op::Neg: r = ng(rec(nd.a)); break;
            default: r = ipw(rec(nd.a), nd.n); break;  // PowI
        }
        memo[i] = r;
        return r;
    };
    std::vector<Id> gs;
    for (const Id& f : fs) gs.push_back(rec(f));
    const Id r = groebnerRatT<T>(gs, k);  // no Param left: no re-entry
    if (r == NIL || k == 0) return r;
    return substVars(r, repl, active);
}
// Number of polynomials in the Groebner basis of <fs>; -1 when
// some fi is not a polynomial in x and y (degree <= 18 in each variable)
// or Buchberger does not converge within the guards. (item 11, part 9:
// fs has 2..4 generators.)
template <typename T> inline int Engine::groebnerCountT(const std::vector<Id>& fs) {
    for (const Id& f : fs) if (hasVarZ(f)) {
        const int n3 = groebnerCount3T<T>(fs);
        if (n3 >= 0) return n3;
        const Id r = groebnerParamT<T>(fs, 0);  // round 700: parameters as variables
        return r == NIL ? -1 : static_cast<int>(t[r].v);
    }
    std::vector<std::vector<std::vector<T>>> ps;
    std::vector<std::vector<std::vector<T>>> G;
    for (const Id& f : fs) {
        std::vector<std::vector<T>> p;
        if (!polyCoef2T<T>(f, p, 0, 32)) {  // r696: CLI degree cap 18 -> 32
            const Id r = groebnerParamT<T>(fs, 0);  // round 700
            return r == NIL ? -1 : static_cast<int>(t[r].v);
        }
        ps.push_back(std::move(p));
    }
    if (!groebnerBasisT<T>(ps, G, 36, 24)) {  // r696: total degree 20 -> 36, basis 16 -> 24
        const Id r = groebnerParamT<T>(fs, 0);  // round 700
        return r == NIL ? -1 : static_cast<int>(t[r].v);
    }
    return static_cast<int>(G.size());
}
// Count on the 3D path (some generator uses z): lex basis x>y>z.
// If Buchberger in double fails from noise (validation), redo it
// in long double -- the basis comes back validated; guard failures (total
// degree > 20, basis > 16) fail the same in both. The 2D path does not
// change (bit-identical behaviour preserved).
template <typename T> inline int Engine::groebnerCount3T(const std::vector<Id>& fs) const {
    std::vector<std::vector<std::vector<std::vector<T>>>> ps;
    std::vector<std::vector<std::vector<std::vector<T>>>> G;
    for (const Id& f : fs) {
        std::vector<std::vector<std::vector<T>>> p;
        if (!polyCoef3T<T>(f, p, 0, 32)) return -1;  // r696: CLI degree cap 20 -> 32
        ps.push_back(std::move(p));
    }
    if (groebnerBasis3T<T>(ps, G, 36, 24)) return static_cast<int>(G.size());  // r696
    if constexpr (std::is_same_v<T, double>) return groebnerCount3T<long double>(fs);
    if (groebnerBasis3TAnyT<T>(ps, G, 36, 24)) return static_cast<int>(G.size());  // part 14: alternate lex orders
    return -1;
}
inline int Engine::groebnerCount(Id f1, Id f2) { return groebnerCountT<double>({f1, f2}); }

inline int Engine::groebnerCountL(Id f1, Id f2) { return groebnerCountT<long double>({f1, f2}); }

inline int Engine::groebnerCountV(const std::vector<Id>& fs) { return groebnerCountT<double>(fs); }

inline int Engine::groebnerCountVL(const std::vector<Id>& fs) { return groebnerCountT<long double>(fs); }

// groebner(fs): the 1st polynomial of the basis; groebner(fs,0): the number
// of basis polynomials; groebner(fs,k): the k-th monic polynomial
// (k >= 1, in the decreasing lex leading-monomial order of
// groebnerBasisT). NIL when there is no basis (the parser raises a clean error).
template <typename T> inline Id Engine::groebnerRatT(const std::vector<Id>& fs, int k) {
    for (const Id& f : fs) if (hasVarZ(f)) {
        const Id r3 = groebnerRat3T<T>(fs, k);
        return r3 != NIL ? r3 : groebnerParamT<T>(fs, k);  // round 700
    }
    std::vector<std::vector<std::vector<T>>> ps;
    std::vector<std::vector<std::vector<T>>> G;
    for (const Id& f : fs) {
        std::vector<std::vector<T>> p;
        if (!polyCoef2T<T>(f, p, 0, 32)) return groebnerParamT<T>(fs, k);  // r696; round 700 fallback
        ps.push_back(std::move(p));
    }
    if (!groebnerBasisT<T>(ps, G, 36, 24)) return groebnerParamT<T>(fs, k);  // r696; round 700 fallback
    if (k == 0) return cst(T(G.size()));
    if (k >= 1) {
        if (k > static_cast<int>(G.size())) return NIL;
        return fromCoef2T<T>(G[static_cast<std::size_t>(k) - 1]);
    }
    return fromCoef2T<T>(G[0]);
}
// groebner on the 3D path (some generator uses z): same semantics,
// with the lex x>y>z basis from groebnerBasis3T and fromCoef3T. If
// Buchberger in double fails from noise (validation), redo it in long
// double and return the node with those coefficients (the node stores long
// double since item 9) -- same rule as the count above. If
// x>y>z fails at both precisions, try the other 5 lex orders
// (groebnerBasis3TAnyT, part 14) and return the first basis that
// validates, still reduced and of the same ideal -- only the lex order (and the
// order of the polynomials by k) changes.
template <typename T> inline Id Engine::groebnerRat3T(const std::vector<Id>& fs, int k) {
    std::vector<std::vector<std::vector<std::vector<T>>>> ps;
    std::vector<std::vector<std::vector<std::vector<T>>>> G;
    for (const Id& f : fs) {
        std::vector<std::vector<std::vector<T>>> p;
        if (!polyCoef3T<T>(f, p, 0, 32)) return NIL;  // r696
        ps.push_back(std::move(p));
    }
    if (!groebnerBasis3T<T>(ps, G, 36, 24)) {  // r696
        if constexpr (std::is_same_v<T, double>) return groebnerRat3T<long double>(fs, k);
        if (!groebnerBasis3TAnyT<T>(ps, G, 36, 24)) return NIL;  // part 14: alternate lex orders
    }
    if (k == 0) return cst(T(G.size()));
    if (k >= 1) {
        if (k > static_cast<int>(G.size())) return NIL;
        return fromCoef3T<T>(G[static_cast<std::size_t>(k) - 1]);
    }
    return fromCoef3T<T>(G[0]);
}
inline Id Engine::groebnerRat(Id f1, Id f2, int k) { return groebnerRatT<double>({f1, f2}, k); }

inline Id Engine::groebnerRatL(Id f1, Id f2, int k) { return groebnerRatT<long double>({f1, f2}, k); }

inline Id Engine::groebnerRatV(const std::vector<Id>& fs, int k) { return groebnerRatT<double>(fs, k); }

inline Id Engine::groebnerRatVL(const std::vector<Id>& fs, int k) { return groebnerRatT<long double>(fs, k); }


// Round 1150: odd-multiplicity real roots by derivative (Rolle)
// isolation, in long double. The old degree >= 3 path swept 4096
// uniform points over the Lagrange bound [-B,B]: roots clustered
// far from the origin (separation 1 at offset 1000, B ~ 2000, sweep
// step ~ 1) fell inside a single sweep cell, their sign changes
// vanished, and gsolve silently undercounted (x-5 with
// (y+567)(y+566)(y+568) counted 1 of 3 in both modes; the
// cross/circle at (1234,-567) counted 1 of 4 in precise mode).
// Here the sample points are the derivative's own odd roots,
// recursively: between two consecutive sample points there is at
// most one root, however clustered the roots are against B. An
// even-multiplicity root of the derivative may be missed, but it
// never separates two roots of the polynomial -- consecutive roots
// always have a sign-changing derivative root between them (or the
// shared root itself, of even multiplicity in the polynomial and
// odd in the derivative) -- so every odd-multiplicity root is
// isolated. The caller passes the Yun squarefree part, whose roots
// are all simple, hence all of them. Sign and bisection run in
// long double even for T = double: at a large offset the Horner
// terms cancel by many orders of magnitude and the sign at a
// critical point is exactly what decides a clustered pair.
// epsStop is the caller's epsilon: bisection stops there, since
// the root is cast back to the caller's type.
inline bool polyIsolateOddRootsLD(const std::vector<long double>& cin,
                                  std::vector<long double>& roots,
                                  long double epsStop,
                                  bool allowShift = true) {
    roots.clear();
    std::vector<long double> c = cin;
    while (c.size() > 1 && c.back() == 0.0L) c.pop_back();
    if (c.size() <= 1) return true;  // constant: no isolated root
    for (const long double& v : c) if (!std::isfinite(v)) return false;
    const int d = static_cast<int>(c.size()) - 1;
    if (d == 1) {
        long double r = -c[0] / c[1];
        if (r == 0.0L) r = 0.0L;
        roots.push_back(r);
        return true;
    }
    if (d == 2) {
        const long double c0 = c[0], c1 = c[1], c2 = c[2];
        const long double sc = c1 * c1 + 4.0L * std::abs(c2 * c0);
        const long double D = c1 * c1 - 4.0L * c2 * c0;
        if (D < 0.0L || !std::isfinite(D)) return true;
        if (D <= 100.0L * std::numeric_limits<long double>::epsilon() *
                     std::max(1.0L, sc)) {
            long double rd = -c1 / (2.0L * c2);
            if (rd == 0.0L) rd = 0.0L;
            roots.push_back(rd);
            return true;
        }
        const long double sq = std::sqrt(D);
        const long double q = -0.5L * (c1 + std::copysign(sq, c1));
        long double r1 = q / c2;
        long double r2 = q == 0.0L ? -c1 / c2 - r1 : c0 / q;
        if (r1 == 0.0L) r1 = 0.0L;
        if (r2 == 0.0L) r2 = 0.0L;
        if (r1 > r2) std::swap(r1, r2);
        roots.push_back(r1);
        roots.push_back(r2);
        return true;
    }
    // Clustered far from the origin, Horner evaluation of the
    // expanded form cancels so many digits that even long double
    // gets the sign at a critical point wrong ((y-99.999)(y-100)
    // (y-100.001) still counted 2, (y+1000)^4+1 counted a spurious
    // root in precise mode). Shift x = t + s by the centroid
    // s = -a_{d-1}/(d a_d) (Taylor shift by repeated synthetic
    // division) when the shifted roots are much closer to the
    // origin than s itself; evaluation then happens at the
    // cluster's own scale. Near-origin polynomials keep the
    // unshifted path byte for byte.
    if (allowShift) {
        const long double s =
            -c[static_cast<std::size_t>(d - 1)] /
            (static_cast<long double>(d) * c[static_cast<std::size_t>(d)]);
        if (std::isfinite(s) && std::abs(s) > 1.0L) {
            std::vector<long double> a = c;  // ascending, degree d
            std::vector<long double> cs(static_cast<std::size_t>(d) + 1, 0.0L);
            for (int k = 0; k <= d; ++k) {
                const int m = d - k;  // current degree of a
                std::vector<long double> b(static_cast<std::size_t>(m) + 1, 0.0L);
                b[static_cast<std::size_t>(m)] = a[static_cast<std::size_t>(m)];
                for (int i = m - 1; i >= 0; --i)
                    b[static_cast<std::size_t>(i)] =
                        a[static_cast<std::size_t>(i)] +
                        s * b[static_cast<std::size_t>(i) + 1];
                cs[static_cast<std::size_t>(k)] = b[0];
                a.assign(b.begin() + 1, b.end());
                if (a.empty()) a.push_back(0.0L);
            }
            bool finite = true;
            for (const long double& v : cs)
                if (!std::isfinite(v)) finite = false;
            if (finite && cs.back() != 0.0L) {
                long double Bs = 0.0L;
                for (int i = 0; i < d; ++i)
                    Bs = std::max(
                        Bs, std::pow(std::abs(cs[static_cast<std::size_t>(i)] /
                                              cs[static_cast<std::size_t>(d)]),
                                     1.0L / static_cast<long double>(d - i)));
                if (std::isfinite(Bs) && 2.02L * Bs < 0.25L * std::abs(s)) {
                    std::vector<long double> rt;
                    if (!polyIsolateOddRootsLD(cs, rt, epsStop, false))
                        return false;
                    for (long double r : rt) {
                        r += s;
                        if (r == 0.0L) r = 0.0L;
                        roots.push_back(r);
                    }
                    return true;
                }
            }
        }
    }
    // degree >= 3: Lagrange bound B = 2*max|a_i/a_n|^{1/(n-i)}
    long double B = 0.0L;
    for (int i = 0; i < d; ++i)
        B = std::max(B, std::pow(std::abs(c[static_cast<std::size_t>(i)] /
                                          c[static_cast<std::size_t>(d)]),
                                 1.0L / static_cast<long double>(d - i)));
    B = 2.02L * B;
    if (!std::isfinite(B)) return false;
    if (B == 0.0L) {
        // c = a_d x^d (e.g. the derivative 4t^3 of t^4+1): the only
        // root is 0, of odd multiplicity iff d is odd. Returning
        // false here made gsolve(y^4+1) refuse cleanly (round 1150).
        if (d % 2 == 1) roots.push_back(0.0L);
        return true;
    }
    std::vector<long double> dv(static_cast<std::size_t>(d));
    for (int i = 1; i <= d; ++i)
        dv[static_cast<std::size_t>(i) - 1] =
            c[static_cast<std::size_t>(i)] * static_cast<long double>(i);
    std::vector<long double> crit;
    if (!polyIsolateOddRootsLD(dv, crit, epsStop)) return false;
    auto F = [&](long double x) {
        long double v = 0.0L;
        for (int i = d; i >= 0; --i) v = v * x + c[static_cast<std::size_t>(i)];
        return v;
    };
    auto Dv = [&](long double x) {
        long double v = 0.0L;
        for (int i = d - 1; i >= 0; --i) v = v * x + dv[static_cast<std::size_t>(i)];
        return v;
    };
    std::vector<long double> pts;
    pts.push_back(-B);
    for (const long double& t : crit)
        if (t > -B && t < B) pts.push_back(t);
    pts.push_back(B);
    // Even-multiplicity root at a critical point: no sign change,
    // and after the centroid shift of a far cluster its F(crit) is
    // not exactly zero either -- the shift perturbs the coefficients
    // by ~eps*|s|^d, so (y+1000)^2(y+1001) shifted has
    // F(crit)/term-scale ~1e-10 and Yun's GCD (trim 1e-12) misses
    // the double root (round 1150). Accept a critical point as a
    // root when |F| <= 1e-7 of the Horner term scale there AND
    // neither adjacent interval changes sign (a close simple pair
    // straddling the critical point changes sign on both sides and
    // is found by bisection instead, never merged here).
    std::vector<long double> vals(pts.size());
    for (std::size_t k = 0; k < pts.size(); ++k) vals[k] = F(pts[k]);
    std::vector<bool> critRoot(pts.size(), false);
    for (std::size_t k = 1; k + 1 < pts.size(); ++k) {
        const long double u = pts[k], fu = vals[k];
        if (!std::isfinite(fu)) continue;
        long double sc = 0.0L, pw = 1.0L;
        for (int i = 0; i <= d; ++i) {
            sc += std::abs(c[static_cast<std::size_t>(i)]) * pw;
            pw *= std::abs(u);
        }
        if (!(std::abs(fu) <= 1e-7L * sc)) continue;
        const long double fl = vals[k - 1], fr = vals[k + 1];
        auto signChange = [](long double a, long double b) {
            return std::isfinite(a) && std::isfinite(b) && a != 0.0L &&
                   b != 0.0L && ((a < 0.0L) != (b < 0.0L));
        };
        if (signChange(fl, fu) || signChange(fu, fr)) continue;
        critRoot[k] = true;
    }
    std::vector<long double> found;
    for (std::size_t k = 0; k + 1 < pts.size(); ++k) {
        const long double u = pts[k], v = pts[k + 1];
        const long double fu = vals[k], fv = vals[k + 1];
        if (critRoot[k] || fu == 0.0L) { found.push_back(u); continue; }
        if (critRoot[k + 1]) continue;
        if (fv == 0.0L || !std::isfinite(fu) || !std::isfinite(fv)) continue;
        if ((fu < 0.0L) == (fv < 0.0L)) continue;
        long double lo = u, hi = v, flo = fu;
        long double x = 0.5L * (lo + hi);
        for (int it = 0; it < 200; ++it) {
            const long double fx = F(x);
            if (fx == 0.0L) break;
            if ((flo < 0.0L) == (fx < 0.0L)) { lo = x; flo = fx; }
            else hi = x;
            if (hi - lo <= 4.0L * epsStop * (1.0L + std::abs(x))) break;
            long double xn = 0.5L * (lo + hi);
            const long double dd = Dv(x);
            if (std::isfinite(dd) && dd != 0.0L) {
                const long double cand = x - fx / dd;
                if (cand > lo && cand < hi) xn = cand;
            }
            x = xn;
        }
        found.push_back(x);
    }
    if (F(B) == 0.0L) found.push_back(B);
    for (long double r : found) {
        if (r == 0.0L) r = 0.0L;
        if (!roots.empty() &&
            std::abs(r - roots.back()) <= 1e-9L * std::max(1.0L, std::abs(r)))
            continue;
        roots.push_back(r);
    }
    return true;
}
// ---------- distinct real roots of a univariate polynomial ----------
// (item 11, part 8: gsolve). Takes the coefficients c[j] of x^j and
// returns the distinct real roots in increasing order. Yun squarefree
// part (polySqfreeT) so as not to lose an even-multiplicity root
// (no sign change); degree <= 2 by the stable formula
// (same as solvePoly, with a double-root threshold at ~100 eps
// of scale); degree >= 3 by derivative (Rolle) isolation
// (polyIsolateOddRootsLD, round 1150) + Newton safeguarded by
// bisection on the coefficients (Horner). If
// Yun fails, use the original coefficients (losing only even-
// multiplicity roots -- same limitation as the numeric solve
// path). false only on a non-finite coefficient or invalid bound.
template <typename T> inline bool Engine::polyRealRootsT(const std::vector<T>& cin, std::vector<T>& roots) {
    roots.clear();
    std::vector<T> c = cin;
    ptrim(c);
    if (c.empty()) return true;  // zero polynomial: no isolated root
    for (const T& v : c) if (!std::isfinite(v)) return false;
    const int deg = static_cast<int>(c.size()) - 1;
    if (deg < 1) return true;  // nonzero constant: no root
    // Roots clustered far from the origin (round 1150): every
    // scale-relative tolerance downstream -- Yun's GCD trim above
    // all -- compares against the huge expanded coefficients and
    // declares a spurious common factor ((y-99.999)(y-100)
    // (y-100.001) counted 2 in both modes, (y+1000)^4+1 a spurious
    // root in precise mode, the +-1 cluster at -10000 counted 2
    // in std). Shift x = t + s by the centroid in long double
    // first, when the shifted roots sit much closer to the origin
    // than s, and run Yun + isolation at the cluster's own scale.
    if (deg >= 3) {
        std::vector<long double> cLD(c.begin(), c.end());
        const long double s =
            -cLD[static_cast<std::size_t>(deg - 1)] /
            (static_cast<long double>(deg) *
             cLD[static_cast<std::size_t>(deg)]);
        if (std::isfinite(s) && std::abs(s) > 1.0L) {
            std::vector<long double> a = cLD;
            std::vector<long double> cs(static_cast<std::size_t>(deg) + 1,
                                        0.0L);
            for (int k = 0; k <= deg; ++k) {
                const int m = deg - k;
                std::vector<long double> b(static_cast<std::size_t>(m) + 1,
                                           0.0L);
                b[static_cast<std::size_t>(m)] = a[static_cast<std::size_t>(m)];
                for (int i = m - 1; i >= 0; --i)
                    b[static_cast<std::size_t>(i)] =
                        a[static_cast<std::size_t>(i)] +
                        s * b[static_cast<std::size_t>(i) + 1];
                cs[static_cast<std::size_t>(k)] = b[0];
                a.assign(b.begin() + 1, b.end());
                if (a.empty()) a.push_back(0.0L);
            }
            bool finite = true;
            for (const long double& v : cs)
                if (!std::isfinite(v)) finite = false;
            if (finite && cs.back() != 0.0L) {
                long double Bs = 0.0L;
                for (int i = 0; i < deg; ++i)
                    Bs = std::max(
                        Bs, std::pow(std::abs(cs[static_cast<std::size_t>(i)] /
                                               cs[static_cast<std::size_t>(deg)]),
                                      1.0L / static_cast<long double>(deg - i)));
                if (std::isfinite(Bs) && 2.02L * Bs < 0.25L * std::abs(s)) {
                    std::vector<long double> sqLD = cs;
                    std::vector<std::pair<std::vector<long double>, int>> fac;
                    if (polySqfreeT<long double>(cs, fac)) {
                        sqLD = {1.0L};
                        for (const auto& fv : fac) {
                            std::vector<long double> r(
                                sqLD.size() + fv.first.size() - 1, 0.0L);
                            for (std::size_t i = 0; i < sqLD.size(); ++i)
                                for (std::size_t j = 0; j < fv.first.size(); ++j)
                                    r[i + j] += sqLD[i] * fv.first[j];
                            sqLD = std::move(r);
                        }
                        while (sqLD.size() > 1 && sqLD.back() == 0.0L)
                            sqLD.pop_back();
                        if (static_cast<int>(sqLD.size()) - 1 == deg)
                            sqLD = cs;
                    }
                    std::vector<long double> rLD;
                    if (!polyIsolateOddRootsLD(
                            sqLD, rLD,
                            static_cast<long double>(
                                std::numeric_limits<T>::epsilon()),
                            false))
                        return false;
                    for (long double r : rLD) {
                        r += s;
                        T rt = static_cast<T>(r);
                        if (rt == T(0)) rt = T(0);
                        roots.push_back(rt);
                    }
                    return true;
                }
            }
        }
    }
    // squarefree part: same distinct roots, all simple
    std::vector<T> sq = c;
    if (deg >= 2) {
        std::vector<std::pair<std::vector<T>, int>> fac;
        if (polySqfreeT<T>(c, fac)) {
            sq = {T(1)};
            for (const auto& fv : fac) {
                std::vector<T> r(sq.size() + fv.first.size() - 1, T(0));
                for (std::size_t i = 0; i < sq.size(); ++i)
                    for (std::size_t j = 0; j < fv.first.size(); ++j) r[i + j] += sq[i] * fv.first[j];
                sq = std::move(r);
            }
            ptrim(sq);
            // No repeated factor: the Yun product is c up to scale,
            // but computed through numeric GCD divisions it carries
            // perturbations that destroy a tight cluster far from
            // the origin ((y-99.999)(y-100)(y-100.001) counted 2,
            // (y+1000)^4+1 a spurious root, round 1150). Use c
            // itself; Yun only earns its keep when the degree drops.
            if (static_cast<int>(sq.size()) - 1 == deg) sq = c;
        }
    }
    const int d = static_cast<int>(sq.size()) - 1;
    if (d < 1) return true;
    if (d == 1) {
        T r = -sq[0] / sq[1];
        if (r == T(0)) r = T(0);
        roots.push_back(r);
        return true;
    }
    if (d == 2) {
        const T c0 = sq[0], c1 = sq[1], c2 = sq[2];
        const T sc = c1 * c1 + T(4) * std::abs(c2 * c0);
        const T D = c1 * c1 - T(4) * c2 * c0;
        if (D < T(0) || !std::isfinite(D)) return true;
        if (D <= T(100) * std::numeric_limits<T>::epsilon() * std::max(T(1), sc)) {
            T rd = -c1 / (T(2) * c2);
            if (rd == T(0)) rd = T(0);
            roots.push_back(rd);
            return true;
        }
        const T s = std::sqrt(D);
        const T q = T(-0.5) * (c1 + std::copysign(s, c1));
        T r1 = q / c2;
        T r2 = q == T(0) ? -c1 / c2 - r1 : c0 / q;
        if (r1 == T(0)) r1 = T(0);
        if (r2 == T(0)) r2 = T(0);
        if (r1 > r2) std::swap(r1, r2);
        roots.push_back(r1);
        roots.push_back(r2);
        return true;
    }
    // degree >= 3: derivative (Rolle) isolation in long double
    // (round 1150; the old uniform sweep lost clustered roots far
    // from the origin -- see polyIsolateOddRootsLD).
    std::vector<long double> sqLD(sq.begin(), sq.end());
    std::vector<long double> rLD;
    if (!polyIsolateOddRootsLD(
            sqLD, rLD,
            static_cast<long double>(std::numeric_limits<T>::epsilon())))
        return false;
    for (const long double& r : rLD) {
        T rt = static_cast<T>(r);
        if (rt == T(0)) rt = T(0);
        roots.push_back(rt);
    }
    return true;
}
// Lexicographic ordering of a solution list, grouped by the same 1e-9
// relative tolerance the dedup in each caller uses (round 1148):
// solutions that share a key up to rounding epsilon order by the next
// key, instead of swapping index on an epsilon in the first key (the
// exact sort put (-3,6) before (-3,4) for the cross/circle at (-3,5)).
// key(v, i) extracts the i-th ordering key; each group anchors on its
// first element so a chain of near-equal keys cannot drift.
template <typename T, typename V, typename Key>
inline void sortSolsLexT(std::vector<V>& sols, int nkeys, Key key) {
    std::function<void(std::size_t, std::size_t, int)> rec =
        [&](std::size_t lo, std::size_t hi, int k) {
            if (hi - lo < 2 || k >= nkeys) return;
            std::sort(sols.begin() + static_cast<std::ptrdiff_t>(lo),
                      sols.begin() + static_cast<std::ptrdiff_t>(hi),
                      [&](const V& a, const V& b) { return key(a, k) < key(b, k); });
            std::size_t i = lo;
            while (i < hi) {
                std::size_t j = i + 1;
                const T anchor = key(sols[i], k);
                while (j < hi && std::abs(key(sols[j], k) - anchor) <=
                                     T(1e-9) * std::max(T(1), std::abs(anchor)))
                    ++j;
                rec(i, j, k + 1);
                i = j;
            }
        };
    rec(0, sols.size(), 0);
}
// ---------- gsolve: solve a 2x2 polynomial system via Groebner ----------
// (item 11, part 8; part 9: fs has 2..4 equations). Lex basis x>y (groebnerBasisT): the last
// polynomial is univariate in y (zero-dimensional ideal); its real roots
// are the y values of the solutions; for each y, substitute into the other
// basis polynomials and solve in x (polyRealRootsT), checking the
// residual in every equation. Returns false when some fi is not a
// polynomial, Buchberger fails or the ideal is not zero-dimensional
// (infinitely many solutions) -- the parser raises a clean error. sols comes out empty when there is no
// real solution. Not the forbidden polynomial by-parts rule
// (rounds 7/8) -- it is polynomial algebra, with no cancelling expansion.
template <typename T> inline bool Engine::gsolveSolT(const std::vector<Id>& fs, std::vector<std::pair<T, T>>& sols) const {
    sols.clear();
    std::vector<std::vector<std::vector<T>>> ps;
    for (const Id& f : fs) {
        std::vector<std::vector<T>> p;
        if (!polyCoef2T<T>(f, p, 0, 32)) return false;  // r696
        ps.push_back(std::move(p));
    }
    // Round 1156: a system centred far from the origin
    // ((x-s)^2+(y+s)^2-2, (x-s)(y+s)-1) carries coefficients ~s^2
    // that swamp the small terms in every relative tolerance of
    // the basis computation: gsolve counted 0 of 2 solutions
    // silently from s=500 in both modes (clean error at s=100 in
    // double). So the solve below is a lambda over coefficient
    // grids, and when the centre estimated from the quadratic /
    // cross / cubic coefficients is far out and translating
    // x=u+a, y=v+b (in long double) shrinks the coefficient norm
    // strongly, the translated system is solved instead and the
    // centre added back; any failure falls back to the original
    // grid. The translation is exact algebra -- only rounding
    // differs, and long double keeps it below the original path.
    auto solvePolys = [&](const std::vector<std::vector<std::vector<T>>>& psIn,
                          std::vector<std::pair<T, T>>& out) -> bool {
    out.clear();
    std::vector<std::vector<std::vector<T>>> G;
    if (!groebnerBasisT<T>(psIn, G, 36, 24)) return false;  // r696
    // zero-dimensional: the last basis polynomial (smallest lex leading
    // monomial) is univariate in y -- only the i=0 row survives
    const std::vector<std::vector<T>>& h2 = G.back();
    if (h2.size() != 1) return false;
    const std::vector<T>& h = h2[0];
    if (h.size() <= 1) return true;  // nonzero constant: whole ideal, 0 solutions
    std::vector<T> yroots;
    if (!polyRealRootsT<T>(h, yroots)) return false;
    auto eval2 = [&](const std::vector<std::vector<T>>& c, T x, T y, T& sc) {
        T v = T(0); sc = T(0);
        for (std::size_t i = 0; i < c.size(); ++i)
            for (std::size_t j = 0; j < c[i].size(); ++j) {
                T xp = T(1), yp = T(1);
                for (std::size_t k = 0; k < i; ++k) xp *= x;
                for (std::size_t k = 0; k < j; ++k) yp *= y;
                const T term = c[i][j] * xp * yp;
                v += term; sc += std::abs(term);
            }
        return v;
    };
    for (const T& y0 : yroots) {
        // substitute y=y0 into each basis polynomial (except the
        // univariate one) and keep the one of smallest degree >= 1 in x
        // Round 1146: a basis polynomial that vanishes identically
        // at the exact y-root does not vanish at the computed y0
        // (3-eps in long double for the shifted cross/circle
        // system): xy-3x-2y+6 became the tiny linear [-2eps, eps],
        // won the smallest-degree selection over the genuine
        // quadratic x^2-4x+3, its spurious root x=2 was rejected
        // by the residual check, and the solutions (1,3),(3,3)
        // were silently lost (gsolve counted 2 of 4 in precise
        // mode; double landed y0 exactly on 3 and hid it). So
        // coefficients tiny against their own substitution scale
        // are trimmed, and a gx that is near-vanishing as a whole
        // (relative norm <= 1e-12) does not compete for smallest
        // degree while a genuine polynomial remains -- extra roots
        // of the higher-degree choice are already filtered by the
        // residual check in every original equation. If every gx
        // near-vanishes, the old smallest-degree choice stands.
        std::vector<T> best, fallback;
        for (std::size_t gi = 0; gi + 1 < G.size(); ++gi) {
            const auto& g = G[gi];
            std::vector<T> gx(g.size(), T(0));
            T relNorm = T(0);
            for (std::size_t i = 0; i < g.size(); ++i) {
                T s = T(0), sc = T(0);
                for (std::size_t j = 0; j < g[i].size(); ++j) {
                    T yp = T(1);
                    for (std::size_t k = 0; k < j; ++k) yp *= y0;
                    s += g[i][j] * yp;
                    sc += std::abs(g[i][j] * yp);
                }
                if (std::abs(s) <= T(1e-12) * sc) s = T(0);
                else relNorm = std::max(relNorm, std::abs(s) / sc);
                gx[i] = s;
            }
            ptrim(gx);
            if (gx.size() <= 1) continue;  // vanishes in x (or constant)
            if (fallback.empty() || gx.size() < fallback.size())
                fallback = gx;
            if (relNorm <= T(1e-12)) continue;  // near-vanishing fibre
            if (best.empty() || gx.size() < best.size()) best = std::move(gx);
        }
        if (best.empty()) best = std::move(fallback);
        if (best.empty()) continue;  // infinite fibre at y0 -- should not happen
        std::vector<T> xroots;
        if (!polyRealRootsT<T>(best, xroots)) return false;
        const T tol = T(1e-9);
        for (const T& x0 : xroots) {
            // residual in EVERY equation (part 9: not just f1/f2)
            bool ok = true;
            for (const auto& p : psIn) {
                T sc;
                const T r = eval2(p, x0, y0, sc);
                if (std::abs(r) > tol * std::max(T(1), sc)) { ok = false; break; }
            }
            if (ok) out.emplace_back(x0, y0);
        }
    }
    sortSolsLexT<T>(out, 2, [](const std::pair<T, T>& v, int k) {
        return k == 0 ? v.first : v.second;
    });
    std::vector<std::pair<T, T>> uniq;
    for (const auto& s : out) {
        if (!uniq.empty()) {
            const auto& p = uniq.back();
            if (std::abs(s.first - p.first) <= T(1e-9) * std::max(T(1), std::abs(s.first)) &&
                std::abs(s.second - p.second) <= T(1e-9) * std::max(T(1), std::abs(s.second))) continue;
        }
        uniq.push_back(s);
    }
    out = std::move(uniq);
    return true;
    };
    // centre estimate (round 1156): median of the per-equation
    // estimates from x^2/x, y^2/y, xy cross and cubic terms
    auto coef = [](const std::vector<std::vector<T>>& p, int i, int j) -> T {
        return (i < static_cast<int>(p.size()) && j < static_cast<int>(p[static_cast<std::size_t>(i)].size()))
                   ? p[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)] : T(0);
    };
    std::vector<T> estA, estB;
    for (const auto& p : ps) {
        const T bx = coef(p, 1, 0), by = coef(p, 0, 1);
        // a cubic term in the same axis makes the quadratic
        // estimate spurious ((y+s)^3 gives -s/2, not -s)
        if (coef(p, 2, 0) != T(0) && coef(p, 3, 0) == T(0)) estA.push_back(-bx / (T(2) * coef(p, 2, 0)));
        if (coef(p, 0, 2) != T(0) && coef(p, 0, 3) == T(0)) estB.push_back(-by / (T(2) * coef(p, 0, 2)));
        if (coef(p, 1, 1) != T(0)) {
            estA.push_back(-by / coef(p, 1, 1));
            estB.push_back(-bx / coef(p, 1, 1));
        }
        if (coef(p, 3, 0) != T(0)) estA.push_back(-coef(p, 2, 0) / (T(3) * coef(p, 3, 0)));
        if (coef(p, 0, 3) != T(0)) estB.push_back(-coef(p, 0, 2) / (T(3) * coef(p, 0, 3)));
    }
    auto median = [](std::vector<T> v) -> T {
        if (v.empty()) return T(0);
        std::sort(v.begin(), v.end());
        return v[(v.size() - 1) / 2];
    };
    const T ca = median(estA), cb = median(estB);
    if (std::max(std::abs(ca), std::abs(cb)) > T(8)) {
        auto comb = [](int n, int k) {
            long double c = 1.0L;
            for (int i = 1; i <= k; ++i) c = c * (n - k + i) / i;
            return c;
        };
        std::vector<std::vector<std::vector<T>>> qs;
        long double normOrig = 0.0L, normShift = 0.0L;
        for (const auto& p : ps) {
            normOrig += static_cast<long double>(pnorm2T<T>(p));
            std::vector<std::vector<long double>> qld(p.size());
            for (std::size_t i = 0; i < p.size(); ++i) qld[i].assign(p[i].size(), 0.0L);
            for (int i = 0; i < static_cast<int>(p.size()); ++i)
                for (int j = 0; j < static_cast<int>(p[static_cast<std::size_t>(i)].size()); ++j) {
                    const long double c = static_cast<long double>(p[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)]);
                    if (c == 0.0L) continue;
                    for (int u = 0; u <= i; ++u)
                        for (int v = 0; v <= j; ++v) {
                            long double term = c * comb(i, u) * comb(j, v);
                            for (int k = u; k < i; ++k) term *= static_cast<long double>(ca);
                            for (int k = v; k < j; ++k) term *= static_cast<long double>(cb);
                            qld[static_cast<std::size_t>(u)][static_cast<std::size_t>(v)] += term;
                        }
                }
            std::vector<std::vector<T>> q(qld.size());
            for (std::size_t i = 0; i < qld.size(); ++i)
                for (const long double v : qld[i]) q[i].push_back(static_cast<T>(v));
            normShift += static_cast<long double>(pnorm2T<T>(q));
            qs.push_back(std::move(q));
        }
        if (normShift * 4.0L < normOrig) {
            std::vector<std::pair<T, T>> shifted;
            if (solvePolys(qs, shifted)) {
                sols.clear();
                for (const auto& s : shifted) sols.emplace_back(s.first + ca, s.second + cb);
                return true;
            }
        }
    }
    return solvePolys(ps, sols);
}
// Number of real solutions of the system <fs>; -1 when some fi is not
// a polynomial, Buchberger does not converge or the ideal is not
// zero-dimensional (infinitely many solutions). (item 11, part 9:
// fs has 2..4 equations.)
template <typename T> inline int Engine::gsolveCountT(const std::vector<Id>& fs) const {
    for (const Id& f : fs) if (hasVarZ(f)) return gsolveCount3T<T>(fs);
    std::vector<std::pair<T, T>> sols;
    if (!gsolveSolT<T>(fs, sols)) return -1;
    return static_cast<int>(sols.size());
}
inline int Engine::gsolveCount(Id f1, Id f2) const { return gsolveCountT<double>({f1, f2}); }

inline int Engine::gsolveCountL(Id f1, Id f2) const { return gsolveCountT<long double>({f1, f2}); }

inline int Engine::gsolveCountV(const std::vector<Id>& fs) const { return gsolveCountT<double>(fs); }

inline int Engine::gsolveCountVL(const std::vector<Id>& fs) const { return gsolveCountT<long double>(fs); }

// gsolve(fs): x of the 1st real solution; gsolve(fs,0): the number of
// real solutions; gsolve(fs,s[,c]): component c (1=x, 2=y) of the
// s-th solution (s >= 1, order by increasing x, then y). NIL
// when there is no solution (the parser raises a clean error).
template <typename T> inline Id Engine::gsolveRatT(const std::vector<Id>& fs, int s, int c) {
    for (const Id& f : fs) if (hasVarZ(f)) return gsolveRat3T<T>(fs, s, c);
    std::vector<std::pair<T, T>> sols;
    if (!gsolveSolT<T>(fs, sols)) return NIL;
    if (s == 0) return cst(T(sols.size()));
    if (s < 0) { s = 1; c = 1; }
    if (s > static_cast<int>(sols.size())) return NIL;
    const auto& p = sols[static_cast<std::size_t>(s) - 1];
    return cst(c == 2 ? p.second : p.first);
}
inline Id Engine::gsolveRat(Id f1, Id f2, int s, int c) { return gsolveRatT<double>({f1, f2}, s, c); }

inline Id Engine::gsolveRatL(Id f1, Id f2, int s, int c) { return gsolveRatT<long double>({f1, f2}, s, c); }

inline Id Engine::gsolveRatV(const std::vector<Id>& fs, int s, int c) { return gsolveRatT<double>(fs, s, c); }

inline Id Engine::gsolveRatVL(const std::vector<Id>& fs, int s, int c) { return gsolveRatT<long double>(fs, s, c); }

// r744: every real solution in x, y in one solve (order by x, then
// y), widened to long double. The double path falls back to long
// double on failure, mirroring gsolveSols3V (r732).
inline bool Engine::gsolveSols2VL(const std::vector<Id>& fs,
        std::vector<std::pair<long double, long double>>& sols) const {
    return gsolveSolT<long double>(fs, sols);
}
inline bool Engine::gsolveSols2V(const std::vector<Id>& fs,
        std::vector<std::pair<long double, long double>>& sols) const {
    std::vector<std::pair<double, double>> sd;
    if (gsolveSolT<double>(fs, sd)) {
        sols.clear();
        for (const auto& q : sd)
            sols.emplace_back(static_cast<long double>(q.first),
                              static_cast<long double>(q.second));
        return true;
    }
    return gsolveSols2VL(fs, sols);
}


// ======== item 11 (algebraic core), part 10: gcsolve -- ALL solutions (real and complex) of a polynomial system in 2 variables ========
// Distinct complex roots of a real univariate polynomial: degree 1
// direct; degree >= 2 via the Yun squarefree part (polySqfreeT
// -- without it Durand-Kerner fails on a multiple root, since two starting
// points converge to the same root and the denominator vanishes) +
// Durand-Kerner (polyRootsDKT); if Yun fails, DK on the original
// polynomial. false when the degree leaves 1..16 or DK does not converge.
template <typename T> inline bool Engine::polyComplexRootsT(const std::vector<T>& pin, std::vector<std::complex<T>>& roots) {
    roots.clear();
    std::vector<T> p = pin;
    ptrim(p);
    const int d = static_cast<int>(p.size()) - 1;
    if (d < 1 || d > 32) return false;  // r696: complex-root degree cap 16 -> 32 (gcsolve only)
    if (d == 1) {
        roots.push_back(std::complex<T>(-p[0] / p[1], T(0)));
        return true;
    }
    std::vector<T> q = p;
    std::vector<std::pair<std::vector<T>, int>> fac;
    if (polySqfreeT<T>(p, fac)) {
        std::vector<T> sq{T(1)};
        for (const auto& pr : fac) sq = pmul(sq, pr.first);
        ptrim(sq);
        const int ds = static_cast<int>(sq.size()) - 1;
        if (ds == 1) {
            roots.push_back(std::complex<T>(-sq[0] / sq[1], T(0)));
            return true;
        }
        if (ds >= 2) q = sq;
    }
    return polyRootsDKT<T>(q, roots, 32);  // r696: match the complex-root cap above
}
// gcsolveSolT: all solutions (real and complex, distinct) of the
// system <fs> (item 11, part 10). Two Groebner bases: lex x>y
// (the final univariate gives the y roots) and lex y>x (transposing the
// coefficients c[i][j] -> c[j][i] -- the final univariate gives the x
// roots); the Cartesian product is filtered by the residual in EVERY
// equation. Avoids Durand-Kerner with complex coefficients (which
// would require a complex GCD) and handles multiple roots in both univariates
// via Yun (polyComplexRootsT). Returns false when some fi is not a
// polynomial, some basis fails or the ideal is not zero-dimensional
// (infinitely many solutions) -- the parser raises a clean error. sols comes out empty
// when there is no solution. Ordering: by Re(x), Im(x), Re(y), Im(y).
// Not the forbidden polynomial by-parts rule (rounds 7/8) -- it is
// polynomial algebra, with no cancelling expansion.
template <typename T> inline bool Engine::gcsolveSolT(const std::vector<Id>& fs, std::vector<std::pair<std::complex<T>, std::complex<T>>>& sols) const {
    sols.clear();
    std::vector<std::vector<std::vector<T>>> ps;
    for (const Id& f : fs) {
        std::vector<std::vector<T>> p;
        if (!polyCoef2T<T>(f, p, 0, 32)) return false;  // r696
        ps.push_back(std::move(p));
    }
    std::vector<std::vector<std::vector<T>>> G;
    if (!groebnerBasisT<T>(ps, G, 36, 24)) return false;  // r696
    const std::vector<std::vector<T>>& h2 = G.back();
    if (h2.size() != 1) return false;
    const std::vector<T>& h = h2[0];
    if (h.size() <= 1) return true;  // nonzero constant: whole ideal, 0 solutions
    std::vector<std::complex<T>> yroots;
    if (!polyComplexRootsT<T>(h, yroots)) return false;
    // lex y>x basis: transpose the coefficients of each generator
    std::vector<std::vector<std::vector<T>>> psS;
    for (const auto& p : ps) {
        std::size_t nx = p.size(), ny = 0;
        for (const auto& row : p) ny = std::max(ny, row.size());
        std::vector<std::vector<T>> q(ny, std::vector<T>(nx, T(0)));
        for (std::size_t i = 0; i < nx; ++i)
            for (std::size_t j = 0; j < p[i].size(); ++j) q[j][i] = p[i][j];
        ptrim2T<T>(q);
        psS.push_back(std::move(q));
    }
    std::vector<std::vector<std::vector<T>>> GS;
    if (!groebnerBasisT<T>(psS, GS, 36, 24)) return false;  // r696
    const std::vector<std::vector<T>>& hx2 = GS.back();
    if (hx2.size() != 1) return false;
    const std::vector<T>& hx = hx2[0];
    if (hx.size() <= 1) return true;
    std::vector<std::complex<T>> xroots;
    if (!polyComplexRootsT<T>(hx, xroots)) return false;
    auto eval2C = [&](const std::vector<std::vector<T>>& c, std::complex<T> x, std::complex<T> y, T& sc) {
        std::complex<T> v(0, 0);
        sc = T(0);
        for (std::size_t i = 0; i < c.size(); ++i)
            for (std::size_t j = 0; j < c[i].size(); ++j) {
                std::complex<T> xp(1, 0), yp(1, 0);
                for (std::size_t k = 0; k < i; ++k) xp *= x;
                for (std::size_t k = 0; k < j; ++k) yp *= y;
                const std::complex<T> term = std::complex<T>(c[i][j], T(0)) * xp * yp;
                v += term;
                sc += std::abs(term);
            }
        return v;
    };
    const T tol = T(1e-9);
    for (const auto& x0 : xroots)
        for (const auto& y0 : yroots) {
            bool ok = true;
            for (const auto& p : ps) {
                T sc;
                const std::complex<T> r = eval2C(p, x0, y0, sc);
                if (std::abs(r) > tol * std::max(T(1), sc)) { ok = false; break; }
            }
            if (ok) sols.emplace_back(x0, y0);
        }
    sortSolsLexT<T>(sols, 4, [](const std::pair<std::complex<T>, std::complex<T>>& v, int k) {
        return k == 0 ? v.first.real() : k == 1 ? v.first.imag()
               : k == 2 ? v.second.real() : v.second.imag();
    });
    std::vector<std::pair<std::complex<T>, std::complex<T>>> uniq;
    for (const auto& s : sols) {
        if (!uniq.empty()) {
            const auto& p = uniq.back();
            if (std::abs(s.first - p.first) <= tol * std::max(T(1), std::abs(s.first)) &&
                std::abs(s.second - p.second) <= tol * std::max(T(1), std::abs(s.second))) continue;
        }
        uniq.push_back(s);
    }
    sols = std::move(uniq);
    return true;
}
// Number of solutions (real + complex, distinct) of the system <fs>;
// -1 when some fi is not a polynomial, some basis does not converge or the
// ideal is not zero-dimensional (infinitely many solutions).
template <typename T> inline int Engine::gcsolveCountT(const std::vector<Id>& fs) const {
    for (const Id& f : fs) if (hasVarZ(f)) return gcsolveCount3T<T>(fs);
    std::vector<std::pair<std::complex<T>, std::complex<T>>> sols;
    if (!gcsolveSolT<T>(fs, sols)) return -1;
    return static_cast<int>(sols.size());
}
inline int Engine::gcsolveCountV(const std::vector<Id>& fs) const { return gcsolveCountT<double>(fs); }

inline int Engine::gcsolveCountVL(const std::vector<Id>& fs) const { return gcsolveCountT<long double>(fs); }

// gcsolve(fs): Re(x) of the 1st solution; gcsolve(fs,0): the number of
// solutions (real + complex); gcsolve(fs,s[,k]): component k of the
// s-th solution -- 1=Re(x), 2=Im(x), 3=Re(y), 4=Im(y) (csolve
// template, item 6); s >= 1, order by Re(x), Im(x), Re(y), Im(y). NIL
// when there is no solution (the parser raises a clean error).
template <typename T> inline Id Engine::gcsolveRatT(const std::vector<Id>& fs, int s, int k) {
    for (const Id& f : fs) if (hasVarZ(f)) return gcsolveRat3T<T>(fs, s, k);
    std::vector<std::pair<std::complex<T>, std::complex<T>>> sols;
    if (!gcsolveSolT<T>(fs, sols)) return NIL;
    if (s == 0) return cst(T(sols.size()));
    if (s < 0) { s = 1; k = 1; }
    if (s > static_cast<int>(sols.size())) return NIL;
    const auto& p = sols[static_cast<std::size_t>(s) - 1];
    const T out = k == 2 ? p.first.imag() : k == 3 ? p.second.real() : k == 4 ? p.second.imag() : p.first.real();
    return cst(out);
}
inline Id Engine::gcsolveRatV(const std::vector<Id>& fs, int s, int k) { return gcsolveRatT<double>(fs, s, k); }

inline Id Engine::gcsolveRatVL(const std::vector<Id>& fs, int s, int k) { return gcsolveRatT<long double>(fs, s, k); }


// ======== item 11 (algebraic core), part 12: gsolve/gcsolve in 3 variables ========
// Three lex bases (one per variable order) + Cartesian product
// filtered by the residual -- the same pattern as the 2D gcsolve (part 10),
// which avoids Durand-Kerner with complex coefficients. The order
// (x,y,z) gives the z roots, (y,z,x) the x roots and (z,x,y) the y roots:
// each lex basis ends in the univariate of the last variable of the order,
// and requiring the three univariates is exactly requiring the ideal to be
// zero-dimensional (if some coordinate takes infinitely many values,
// the elimination ideal in that variable is {0} and the basis does not end
// in a univariate). Multiple roots handled by Yun in polyRealRootsT /
// polyComplexRootsT; the long double retry follows the part 11
// template (3D groebner). Not the forbidden polynomial by-parts rule
// (rounds 7/8) -- it is polynomial algebra, with no cancelling expansion.
template <typename T> inline std::vector<std::vector<std::vector<T>>> Engine::relabel3T(
        const std::vector<std::vector<std::vector<T>>>& p, int p0, int p1, int p2) {
    std::size_t n[3] = {p.size(), 0, 0};
    for (const auto& pl : p) {
        n[1] = std::max(n[1], pl.size());
        for (const auto& row : pl) n[2] = std::max(n[2], row.size());
    }
    std::vector<std::vector<std::vector<T>>> d(n[static_cast<std::size_t>(p0)],
            std::vector<std::vector<T>>(n[static_cast<std::size_t>(p1)],
            std::vector<T>(n[static_cast<std::size_t>(p2)], T(0))));
    for (std::size_t i = 0; i < n[0]; ++i)
        for (std::size_t j = 0; j < n[1]; ++j)
            for (std::size_t k = 0; k < n[2]; ++k) {
                if (i >= p.size() || j >= p[i].size() || k >= p[i][j].size()) continue;
                const T v = p[i][j][k];
                if (v == T(0)) continue;
                std::size_t ix[3] = {i, j, k};
                d[ix[static_cast<std::size_t>(p0)]][ix[static_cast<std::size_t>(p1)]][ix[static_cast<std::size_t>(p2)]] = v;
            }
    ptrim3T<T>(d);
    return d;
}
// 3D Groebner basis with a given variable last: try the primary
// lex order (p0>p1>p2) and, if Buchberger fails from noise
// in validation (or from a guard), the alternate lex order with the same
// variable last (swap p0 and p1) -- the solution set does not
// depend on the order, only the intermediate basis. (item 11, part 13:
// the system x^2+yz-1/y^2+xz-2/z^2+xy-3 did not validate the basis of the
// order z>x>y even in long double; the order x>z>y validates.)
template <typename T> inline bool Engine::groebnerBasis3TLastT(
        const std::vector<std::vector<std::vector<std::vector<T>>>>& ps,
        int p0, int p1, int p2,
        std::vector<std::vector<std::vector<std::vector<T>>>>& G,
        int maxTotalDeg, int maxBasis) {
    std::vector<std::vector<std::vector<std::vector<T>>>> qs;
    for (const auto& p : ps) qs.push_back(relabel3T<T>(p, p0, p1, p2));
    if (groebnerBasis3T<T>(qs, G, maxTotalDeg, maxBasis)) return true;
    qs.clear();
    for (const auto& p : ps) qs.push_back(relabel3T<T>(p, p1, p0, p2));
    return groebnerBasis3T<T>(qs, G, maxTotalDeg, maxBasis);
}
// 3D Groebner basis in any lex order: try the 5 lex orders
// besides x>y>z (x>z>y, y>x>z, y>z>x, z>x>y, z>y>x), each by
// relabelling (relabel3T) + groebnerBasis3T, and return the first
// basis that validates, relabelled back to the original
// coordinates (the inverse of the permutation: inv[o[i]] = i). The returned
// basis is still a reduced Groebner basis of the same
// ideal -- only the lex order changes, and with it the order of the polynomials
// (k follows the decreasing leading monomial of that order). (item 11,
// part 14: the system y^2+zx-1/z^2+xy-2/x^2+yz-3 does not validate the
// lex x>y>z basis even in long double, but other orders validate.)
// The x>y>z order is not tried here: the caller already tried it.
template <typename T> inline bool Engine::groebnerBasis3TAnyT(
        const std::vector<std::vector<std::vector<std::vector<T>>>>& ps,
        std::vector<std::vector<std::vector<std::vector<T>>>>& G,
        int maxTotalDeg, int maxBasis) {
    static const int ords[5][3] = {{0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
    for (const auto& o : ords) {
        std::vector<std::vector<std::vector<std::vector<T>>>> qs;
        for (const auto& p : ps) qs.push_back(relabel3T<T>(p, o[0], o[1], o[2]));
        std::vector<std::vector<std::vector<std::vector<T>>>> Gr;
        if (!groebnerBasis3T<T>(qs, Gr, maxTotalDeg, maxBasis)) continue;
        int inv[3];
        for (int i = 0; i < 3; ++i) inv[o[i]] = i;
        G.clear();
        for (const auto& g : Gr) G.push_back(relabel3T<T>(g, inv[0], inv[1], inv[2]));
        return true;
    }
    return false;
}
// Last polynomial of the 3D basis as a univariate in the last variable:
// 2 = nonzero constant (whole ideal, 0 solutions); 1 = univariate
// of degree >= 1 (uni comes out with the coefficients); 0 = not univariate
// (ideal not zero-dimensional).
template <typename T> inline int Engine::univarLast3T(const std::vector<std::vector<std::vector<std::vector<T>>>>& G,
                                              std::vector<T>& uni) {
    uni.clear();
    if (G.empty()) return 0;
    const auto& h = G.back();
    if (h.size() != 1 || h[0].size() != 1) return 0;
    uni = h[0][0];
    ptrim(uni);
    return uni.size() <= 1 ? 2 : 1;
}
template <typename T> inline T Engine::eval3T(const std::vector<std::vector<std::vector<T>>>& c, T x, T y, T z, T& sc) {
    T v = T(0); sc = T(0);
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k) {
                T xp = T(1), yp = T(1), zp = T(1);
                for (std::size_t q = 0; q < i; ++q) xp *= x;
                for (std::size_t q = 0; q < j; ++q) yp *= y;
                for (std::size_t q = 0; q < k; ++q) zp *= z;
                const T term = c[i][j][k] * xp * yp * zp;
                v += term; sc += std::abs(term);
            }
    return v;
}
template <typename T> inline std::complex<T> Engine::eval3CT(const std::vector<std::vector<std::vector<T>>>& c,
        std::complex<T> x, std::complex<T> y, std::complex<T> z, T& sc) {
    std::complex<T> v(0, 0); sc = T(0);
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k) {
                std::complex<T> xp(1, 0), yp(1, 0), zp(1, 0);
                for (std::size_t q = 0; q < i; ++q) xp *= x;
                for (std::size_t q = 0; q < j; ++q) yp *= y;
                for (std::size_t q = 0; q < k; ++q) zp *= z;
                const std::complex<T> term = std::complex<T>(c[i][j][k], T(0)) * xp * yp * zp;
                v += term; sc += std::abs(term);
            }
    return v;
}
// Distinct real solutions of the system <fs> in x, y and z. false
// when some fi is not a polynomial, some basis fails or the ideal is not
// zero-dimensional (infinitely many solutions) -- the parser raises a clean error.
// sols comes out empty when there is no real solution. Order: by x, then y,
// then z.
template <typename T> inline bool Engine::gsolveSol3T(const std::vector<Id>& fs, std::vector<std::array<T, 3>>& sols,
        int maxTotalDeg, int maxBasis) const {
    sols.clear();
    std::vector<std::vector<std::vector<std::vector<T>>>> ps;
    for (const Id& f : fs) {
        std::vector<std::vector<std::vector<T>>> p;
        if (!polyCoef3T<T>(f, p, 0, 32)) return false;  // r696
        ps.push_back(std::move(p));
    }
    // Round 1158: same recentring as the 2D gsolve (round 1156) --
    // a system centred far from the origin carries coefficients
    // ~s^2 that swamp the small terms in every relative
    // tolerance of the basis computation: the 3D sphere/xy/yz
    // system centred at (500,-500,500) counted 0 of 4 solutions
    // silently in double (clean error in long double). The solve
    // below is a lambda over coefficient grids; when the centre
    // estimated from the quadratic / cross / cubic coefficients
    // is far out and translating x=u+a, y=v+b, z=w+c (in long
    // double) shrinks the coefficient norm strongly, the
    // translated system is solved instead and the centre added
    // back; any failure falls back to the original grid.
    auto solvePolys = [&](const std::vector<std::vector<std::vector<std::vector<T>>>>& psIn,
                          std::vector<std::array<T, 3>>& out) -> bool {
    out.clear();
    static const int ord[3][3] = {{0, 1, 2}, {1, 2, 0}, {2, 0, 1}};  // last variable: z, x, y
    static const int tgt[3] = {2, 0, 1};
    std::vector<T> roots[3];
    for (int o = 0; o < 3; ++o) {
        std::vector<std::vector<std::vector<std::vector<T>>>> G;
        if (!groebnerBasis3TLastT<T>(psIn, ord[o][0], ord[o][1], ord[o][2], G, maxTotalDeg, maxBasis)) return false;  // r696 caps; r807 raises them on the crit fallback path only
        std::vector<T> uni;
        const int u = univarLast3T<T>(G, uni);
        if (u == 0) return false;  // not zero-dimensional
        if (u == 2) return true;   // whole ideal: 0 solutions
        std::vector<T> r;
        if (!polyRealRootsT<T>(uni, r)) return false;
        roots[tgt[o]] = std::move(r);
    }
    if (roots[0].size() * roots[1].size() * roots[2].size() > 32768) return false;  // r696: Cartesian guard 4096 -> 32768 (= 32^3, matching the per-variable cap)
    const T tol = T(1e-9);
    for (const T& x0 : roots[0])
        for (const T& y0 : roots[1])
            for (const T& z0 : roots[2]) {
                bool ok = true;
                for (const auto& p : psIn) {
                    T sc;
                    const T r = eval3T<T>(p, x0, y0, z0, sc);
                    if (std::abs(r) > tol * std::max(T(1), sc)) { ok = false; break; }
                }
                if (ok) out.push_back({x0, y0, z0});
            }
    sortSolsLexT<T>(out, 3, [](const std::array<T, 3>& v, int k) {
        return v[static_cast<std::size_t>(k)];
    });
    std::vector<std::array<T, 3>> uniq;
    for (const auto& s : out) {
        if (!uniq.empty()) {
            const auto& p = uniq.back();
            if (std::abs(s[0] - p[0]) <= tol * std::max(T(1), std::abs(s[0])) &&
                std::abs(s[1] - p[1]) <= tol * std::max(T(1), std::abs(s[1])) &&
                std::abs(s[2] - p[2]) <= tol * std::max(T(1), std::abs(s[2]))) continue;
        }
        uniq.push_back(s);
    }
    out = std::move(uniq);
    return true;
    };

    // centre estimate (round 1158): median of the per-equation
    // estimates from quadratic, cross and cubic coefficients
    auto coef = [](const std::vector<std::vector<std::vector<T>>>& p, int i, int j, int k) -> T {
        return (i < static_cast<int>(p.size()) &&
                j < static_cast<int>(p[static_cast<std::size_t>(i)].size()) &&
                k < static_cast<int>(p[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)].size()))
                   ? p[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)][static_cast<std::size_t>(k)]
                   : T(0);
    };
    std::vector<T> est[3];
    for (const auto& p : ps) {
        const T lin[3] = {coef(p, 1, 0, 0), coef(p, 0, 1, 0), coef(p, 0, 0, 1)};
        const T quad[3] = {coef(p, 2, 0, 0), coef(p, 0, 2, 0), coef(p, 0, 0, 2)};
        const T cub[3] = {coef(p, 3, 0, 0), coef(p, 0, 3, 0), coef(p, 0, 0, 3)};
        for (int v = 0; v < 3; ++v) {
            // a cubic term in the same axis makes the quadratic
            // estimate spurious ((y+s)^3 gives -s/2, not -s)
            if (quad[v] != T(0) && cub[v] == T(0)) est[v].push_back(-lin[v] / (T(2) * quad[v]));
            if (cub[v] != T(0)) est[v].push_back(-quad[v] / (T(3) * cub[v]));
        }
        const T cross[3] = {coef(p, 1, 1, 0), coef(p, 1, 0, 1), coef(p, 0, 1, 1)};
        const int pairs[3][2] = {{0, 1}, {0, 2}, {1, 2}};
        for (int q = 0; q < 3; ++q)
            if (cross[q] != T(0)) {
                est[pairs[q][0]].push_back(-lin[pairs[q][1]] / cross[q]);
                est[pairs[q][1]].push_back(-lin[pairs[q][0]] / cross[q]);
            }
    }
    auto median = [](std::vector<T> v) -> T {
        if (v.empty()) return T(0);
        std::sort(v.begin(), v.end());
        return v[(v.size() - 1) / 2];
    };
    const T ctr[3] = {median(est[0]), median(est[1]), median(est[2])};
    if (std::max({std::abs(ctr[0]), std::abs(ctr[1]), std::abs(ctr[2])}) > T(8)) {
        auto comb = [](int n, int k) {
            long double c = 1.0L;
            for (int i = 1; i <= k; ++i) c = c * (n - k + i) / i;
            return c;
        };
        std::vector<std::vector<std::vector<std::vector<T>>>> qs;
        long double normOrig = 0.0L, normShift = 0.0L;
        for (const auto& p : ps) {
            normOrig += static_cast<long double>(pnorm3T<T>(p));
            std::vector<std::vector<std::vector<long double>>> qld(p.size());
            for (std::size_t i = 0; i < p.size(); ++i) {
                qld[i].resize(p[i].size());
                for (std::size_t j = 0; j < p[i].size(); ++j)
                    qld[i][j].assign(p[i][j].size(), 0.0L);
            }
            for (int i = 0; i < static_cast<int>(p.size()); ++i)
                for (int j = 0; j < static_cast<int>(p[static_cast<std::size_t>(i)].size()); ++j)
                    for (int k = 0; k < static_cast<int>(p[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)].size()); ++k) {
                        const long double c = static_cast<long double>(
                            p[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)][static_cast<std::size_t>(k)]);
                        if (c == 0.0L) continue;
                        for (int u = 0; u <= i; ++u)
                            for (int v = 0; v <= j; ++v)
                                for (int w = 0; w <= k; ++w) {
                                    long double term = c * comb(i, u) * comb(j, v) * comb(k, w);
                                    for (int q = u; q < i; ++q) term *= static_cast<long double>(ctr[0]);
                                    for (int q = v; q < j; ++q) term *= static_cast<long double>(ctr[1]);
                                    for (int q = w; q < k; ++q) term *= static_cast<long double>(ctr[2]);
                                    qld[static_cast<std::size_t>(u)][static_cast<std::size_t>(v)][static_cast<std::size_t>(w)] += term;
                                }
                    }
            std::vector<std::vector<std::vector<T>>> q(qld.size());
            for (std::size_t i = 0; i < qld.size(); ++i) {
                q[i].resize(qld[i].size());
                for (std::size_t j = 0; j < qld[i].size(); ++j)
                    for (const long double v : qld[i][j])
                        q[i][j].push_back(static_cast<T>(v));
            }
            normShift += static_cast<long double>(pnorm3T<T>(q));
            qs.push_back(std::move(q));
        }
        if (normShift * 4.0L < normOrig) {
            std::vector<std::array<T, 3>> shifted;
            if (solvePolys(qs, shifted)) {
                sols.clear();
                for (const auto& s : shifted) sols.push_back({s[0] + ctr[0], s[1] + ctr[1], s[2] + ctr[2]});
                return true;
            }
        }
    }
    return solvePolys(ps, sols);
}
template <typename T> inline int Engine::gsolveCount3T(const std::vector<Id>& fs) const {
    std::vector<std::array<T, 3>> sols;
    if (gsolveSol3T<T>(fs, sols)) return static_cast<int>(sols.size());
    if constexpr (std::is_same_v<T, double>) return gsolveCount3T<long double>(fs);
    return -1;
}
template <typename T> inline Id Engine::gsolveRat3T(const std::vector<Id>& fs, int s, int c) {
    std::vector<std::array<T, 3>> sols;
    if (gsolveSol3T<T>(fs, sols)) {
        if (s == 0) return cst(T(sols.size()));
        if (s < 0) { s = 1; c = 1; }
        if (s > static_cast<int>(sols.size())) return NIL;
        return cst(sols[static_cast<std::size_t>(s) - 1][static_cast<std::size_t>(c) - 1]);
    }
    if constexpr (std::is_same_v<T, double>) return gsolveRat3T<long double>(fs, s, c);
    return NIL;
}
// r732: every real solution in x, y, z in one solve (order by x,
// then y, then z), widened to long double. The double path falls
// back to long double on failure, exactly like gsolveCount3T.
inline bool Engine::gsolveSols3VL(const std::vector<Id>& fs,
        std::vector<std::array<long double, 3>>& sols) const {
    return gsolveSol3T<long double>(fs, sols);
}
// r807: raised-cap variant (see symbolic.hpp). The Cartesian
// guard inside gsolveSol3T still bounds the root product.
inline bool Engine::gsolveSols3VBigL(const std::vector<Id>& fs,
        std::vector<std::array<long double, 3>>& sols) const {
    return gsolveSol3T<long double>(fs, sols, 54, 80);
}
inline bool Engine::gsolveSols3V(const std::vector<Id>& fs,
        std::vector<std::array<long double, 3>>& sols) const {
    std::vector<std::array<double, 3>> sd;
    if (gsolveSol3T<double>(fs, sd)) {
        sols.clear();
        for (const auto& q : sd)
            sols.push_back({static_cast<long double>(q[0]),
                            static_cast<long double>(q[1]),
                            static_cast<long double>(q[2])});
        return true;
    }
    return gsolveSols3VL(fs, sols);
}
// Solutions (real and complex, distinct) of the system <fs> in x, y
// and z -- same pattern as gsolveSol3T, with polyComplexRootsT.
// Order: by Re(x), Im(x), Re(y), Im(y), Re(z), Im(z).
template <typename T> inline bool Engine::gcsolveSol3T(const std::vector<Id>& fs,
        std::vector<std::array<std::complex<T>, 3>>& sols) const {
    sols.clear();
    std::vector<std::vector<std::vector<std::vector<T>>>> ps;
    for (const Id& f : fs) {
        std::vector<std::vector<std::vector<T>>> p;
        if (!polyCoef3T<T>(f, p, 0, 32)) return false;  // r696
        ps.push_back(std::move(p));
    }
    // Round 1158: same recentring as the 2D gsolve (round 1156) --
    // a system centred far from the origin carries coefficients
    // ~s^2 that swamp the small terms in every relative
    // tolerance of the basis computation: the 3D sphere/xy/yz
    // system centred at (500,-500,500) counted 0 of 4 solutions
    // silently in double (clean error in long double). The solve
    // below is a lambda over coefficient grids; when the centre
    // estimated from the quadratic / cross / cubic coefficients
    // is far out and translating x=u+a, y=v+b, z=w+c (in long
    // double) shrinks the coefficient norm strongly, the
    // translated system is solved instead and the centre added
    // back; any failure falls back to the original grid.
    auto solvePolys = [&](const std::vector<std::vector<std::vector<std::vector<T>>>>& psIn,
                          std::vector<std::array<std::complex<T>, 3>>& out) -> bool {
    out.clear();
    static const int ord[3][3] = {{0, 1, 2}, {1, 2, 0}, {2, 0, 1}};  // last variable: z, x, y
    static const int tgt[3] = {2, 0, 1};
    std::vector<std::complex<T>> roots[3];
    for (int o = 0; o < 3; ++o) {
        std::vector<std::vector<std::vector<std::vector<T>>>> G;
        if (!groebnerBasis3TLastT<T>(psIn, ord[o][0], ord[o][1], ord[o][2], G, 36, 24)) return false;  // r696
        std::vector<T> uni;
        const int u = univarLast3T<T>(G, uni);
        if (u == 0) return false;  // not zero-dimensional
        if (u == 2) return true;   // whole ideal: 0 solutions
        std::vector<std::complex<T>> r;
        if (!polyComplexRootsT<T>(uni, r)) return false;
        roots[tgt[o]] = std::move(r);
    }
    if (roots[0].size() * roots[1].size() * roots[2].size() > 32768) return false;  // r696: Cartesian guard 4096 -> 32768 (= 32^3, matching the per-variable cap)
    const T tol = T(1e-9);
    for (const auto& x0 : roots[0])
        for (const auto& y0 : roots[1])
            for (const auto& z0 : roots[2]) {
                bool ok = true;
                for (const auto& p : psIn) {
                    T sc;
                    const std::complex<T> r = eval3CT<T>(p, x0, y0, z0, sc);
                    if (std::abs(r) > tol * std::max(T(1), sc)) { ok = false; break; }
                }
                if (ok) out.push_back({x0, y0, z0});
            }
    sortSolsLexT<T>(out, 6, [](const std::array<std::complex<T>, 3>& v, int k) {
        const std::complex<T>& c = v[static_cast<std::size_t>(k / 2)];
        return k % 2 == 0 ? c.real() : c.imag();
    });
    std::vector<std::array<std::complex<T>, 3>> uniq;
    for (const auto& s : out) {
        if (!uniq.empty()) {
            const auto& p = uniq.back();
            if (std::abs(s[0] - p[0]) <= tol * std::max(T(1), std::abs(s[0])) &&
                std::abs(s[1] - p[1]) <= tol * std::max(T(1), std::abs(s[1])) &&
                std::abs(s[2] - p[2]) <= tol * std::max(T(1), std::abs(s[2]))) continue;
        }
        uniq.push_back(s);
    }
    out = std::move(uniq);
    return true;
    };

    // centre estimate (round 1158): median of the per-equation
    // estimates from quadratic, cross and cubic coefficients
    auto coef = [](const std::vector<std::vector<std::vector<T>>>& p, int i, int j, int k) -> T {
        return (i < static_cast<int>(p.size()) &&
                j < static_cast<int>(p[static_cast<std::size_t>(i)].size()) &&
                k < static_cast<int>(p[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)].size()))
                   ? p[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)][static_cast<std::size_t>(k)]
                   : T(0);
    };
    std::vector<T> est[3];
    for (const auto& p : ps) {
        const T lin[3] = {coef(p, 1, 0, 0), coef(p, 0, 1, 0), coef(p, 0, 0, 1)};
        const T quad[3] = {coef(p, 2, 0, 0), coef(p, 0, 2, 0), coef(p, 0, 0, 2)};
        const T cub[3] = {coef(p, 3, 0, 0), coef(p, 0, 3, 0), coef(p, 0, 0, 3)};
        for (int v = 0; v < 3; ++v) {
            // a cubic term in the same axis makes the quadratic
            // estimate spurious ((y+s)^3 gives -s/2, not -s)
            if (quad[v] != T(0) && cub[v] == T(0)) est[v].push_back(-lin[v] / (T(2) * quad[v]));
            if (cub[v] != T(0)) est[v].push_back(-quad[v] / (T(3) * cub[v]));
        }
        const T cross[3] = {coef(p, 1, 1, 0), coef(p, 1, 0, 1), coef(p, 0, 1, 1)};
        const int pairs[3][2] = {{0, 1}, {0, 2}, {1, 2}};
        for (int q = 0; q < 3; ++q)
            if (cross[q] != T(0)) {
                est[pairs[q][0]].push_back(-lin[pairs[q][1]] / cross[q]);
                est[pairs[q][1]].push_back(-lin[pairs[q][0]] / cross[q]);
            }
    }
    auto median = [](std::vector<T> v) -> T {
        if (v.empty()) return T(0);
        std::sort(v.begin(), v.end());
        return v[(v.size() - 1) / 2];
    };
    const T ctr[3] = {median(est[0]), median(est[1]), median(est[2])};
    if (std::max({std::abs(ctr[0]), std::abs(ctr[1]), std::abs(ctr[2])}) > T(8)) {
        auto comb = [](int n, int k) {
            long double c = 1.0L;
            for (int i = 1; i <= k; ++i) c = c * (n - k + i) / i;
            return c;
        };
        std::vector<std::vector<std::vector<std::vector<T>>>> qs;
        long double normOrig = 0.0L, normShift = 0.0L;
        for (const auto& p : ps) {
            normOrig += static_cast<long double>(pnorm3T<T>(p));
            std::vector<std::vector<std::vector<long double>>> qld(p.size());
            for (std::size_t i = 0; i < p.size(); ++i) {
                qld[i].resize(p[i].size());
                for (std::size_t j = 0; j < p[i].size(); ++j)
                    qld[i][j].assign(p[i][j].size(), 0.0L);
            }
            for (int i = 0; i < static_cast<int>(p.size()); ++i)
                for (int j = 0; j < static_cast<int>(p[static_cast<std::size_t>(i)].size()); ++j)
                    for (int k = 0; k < static_cast<int>(p[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)].size()); ++k) {
                        const long double c = static_cast<long double>(
                            p[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)][static_cast<std::size_t>(k)]);
                        if (c == 0.0L) continue;
                        for (int u = 0; u <= i; ++u)
                            for (int v = 0; v <= j; ++v)
                                for (int w = 0; w <= k; ++w) {
                                    long double term = c * comb(i, u) * comb(j, v) * comb(k, w);
                                    for (int q = u; q < i; ++q) term *= static_cast<long double>(ctr[0]);
                                    for (int q = v; q < j; ++q) term *= static_cast<long double>(ctr[1]);
                                    for (int q = w; q < k; ++q) term *= static_cast<long double>(ctr[2]);
                                    qld[static_cast<std::size_t>(u)][static_cast<std::size_t>(v)][static_cast<std::size_t>(w)] += term;
                                }
                    }
            std::vector<std::vector<std::vector<T>>> q(qld.size());
            for (std::size_t i = 0; i < qld.size(); ++i) {
                q[i].resize(qld[i].size());
                for (std::size_t j = 0; j < qld[i].size(); ++j)
                    for (const long double v : qld[i][j])
                        q[i][j].push_back(static_cast<T>(v));
            }
            normShift += static_cast<long double>(pnorm3T<T>(q));
            qs.push_back(std::move(q));
        }
        if (normShift * 4.0L < normOrig) {
            std::vector<std::array<std::complex<T>, 3>> shifted;
            if (solvePolys(qs, shifted)) {
                sols.clear();
                for (const auto& s : shifted) sols.push_back({s[0] + ctr[0], s[1] + ctr[1], s[2] + ctr[2]});
                return true;
            }
        }
    }
    return solvePolys(ps, sols);
}
template <typename T> inline int Engine::gcsolveCount3T(const std::vector<Id>& fs) const {
    std::vector<std::array<std::complex<T>, 3>> sols;
    if (gcsolveSol3T<T>(fs, sols)) return static_cast<int>(sols.size());
    if constexpr (std::is_same_v<T, double>) return gcsolveCount3T<long double>(fs);
    return -1;
}
template <typename T> inline Id Engine::gcsolveRat3T(const std::vector<Id>& fs, int s, int k) {
    std::vector<std::array<std::complex<T>, 3>> sols;
    if (gcsolveSol3T<T>(fs, sols)) {
        if (s == 0) return cst(T(sols.size()));
        if (s < 0) { s = 1; k = 1; }
        if (s > static_cast<int>(sols.size())) return NIL;
        const auto& p = sols[static_cast<std::size_t>(s) - 1];
        const T out = k == 2 ? p[0].imag() : k == 3 ? p[1].real() : k == 4 ? p[1].imag()
                    : k == 5 ? p[2].real() : k == 6 ? p[2].imag() : p[0].real();
        return cst(out);
    }
    if constexpr (std::is_same_v<T, double>) return gcsolveRat3T<long double>(fs, s, k);
    return NIL;
}
template <typename T> inline T Engine::cubicRealRootT(T a2, T a1, T a0) {  // x^3 + a2 x^2 + a1 x + a0
    const T p = a1 - a2 * a2 / T(3), q = T(2) * a2 * a2 * a2 / T(27) - a2 * a1 / T(3) + a0;
    const T disc = q * q / T(4) + p * p * p / T(27);
    T y;
    if (disc >= 0) {
        const T sq = std::sqrt(disc);
        y = std::cbrt(-q / T(2) + sq) + std::cbrt(-q / T(2) - sq);
    } else {
        const T m = T(2) * std::sqrt(-p / T(3));
        y = m * std::cos(std::acos(std::clamp(T(3) * q / (p * m), T(-1), T(1))) / T(3));
    }
    T x = y - a2 / T(3);
    for (int it = 0; it < 3; ++it) {
        const T f = ((x + a2) * x + a1) * x + a0, df = (T(3) * x + T(2) * a2) * x + a1;
        if (df != 0) x -= f / df;
    }
    return x;
}
inline double Engine::cubicRealRoot(double a2, double a1, double a0) { return cubicRealRootT<double>(a2, a1, a0); }
