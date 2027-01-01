// poly_algebra.hpp -- inline definitions of struct Engine members declared
// in symbolic.hpp (split phase 2, round 512).
// Polynomial operations, GCD, Hermite, rational simplification, univariate factorisation.
// Included by symbolic.hpp after the class definition; not a standalone header.
// (const) * {exp,sin,cos,sinh,cosh}(linear) ?
inline bool Engine::isTrig(Id i) const {
    const Node nd = t[i];
    double a, b;
    switch (nd.op) {
        case Op::Exp: case Op::Sin: case Op::Cos: case Op::Sinh: case Op::Cosh:
            return lin(nd.a, a, b) && a != 0;
        case Op::Neg: return isTrig(nd.a);
        case Op::Mul:
            if (!t[nd.a].hasX) return isTrig(nd.b);
            if (!t[nd.b].hasX) return isTrig(nd.a);
            return false;
        case Op::Div: return !t[nd.b].hasX && isTrig(nd.a);
        default: return false;
    }
}

// ======== stage B: rationals, quadratic roots, trigonometry, substitution ========
inline bool Engine::noX(Id i) const { return !t[i].hasX; }
inline Id Engine::linNode(double a, double b) { return add(mul(cst(a), X), cst(b)); }
// Linear node a*x+b with coefficients of type T (item 9, part 3): in
// precise mode the rational coefficients arrive in long double.
template <typename T> inline Id Engine::linNodeT(T a, T b) { return add(mul(cst((long double)a), X), cst((long double)b)); }
// Symbolic coefficients in long double (item 9, part 2): in precise
// mode the coefficient is computed in long double; in the default
// mode it reproduces exactly the old double (bit-identical), so the
// gates do not change. Only the irrational coefficients (sqrt/pi/log)
// go through here; the rational ones of ratIntegrate/polyCoef are part 3.
inline Id Engine::cstP(double d, long double l) { return cst(kPrecise ? l : (long double)d); }
// Linear node a*x+b with long double coefficients in precise mode.
inline Id Engine::linNodeP(double a, double b, long double aL, long double bL) {
    return kPrecise ? add(mul(cst(aL), X), cst(bL)) : linNode(a, b);
}
inline Id Engine::lnAbs(Id L) { return mk(Op::Ln, mk(Op::Abs, L)); }
inline Id Engine::plus(Id a, Id b) { return a == NIL ? b : b == NIL ? a : add(a, b); }

template <typename T> inline void Engine::ptrim(std::vector<T>& p) { while (p.size() > 1 && p.back() == T(0)) p.pop_back(); }
template <typename T> inline std::vector<T> Engine::pmul(const std::vector<T>& a, const std::vector<T>& b) {
    std::vector<T> r(a.size() + b.size() - 1, T(0));
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < b.size(); ++j) r[i + j] += a[i] * b[j];
    return r;
}
template <typename T> inline std::vector<T> Engine::paddsub(const std::vector<T>& a, const std::vector<T>& b, T sb) {
    std::vector<T> r(std::max(a.size(), b.size()), T(0));
    for (std::size_t i = 0; i < a.size(); ++i) r[i] += a[i];
    for (std::size_t i = 0; i < b.size(); ++i) r[i] += sb * b[i];
    return r;
}
template <typename T> inline T Engine::peval(const std::vector<T>& p, T x) {
    T r = T(0);
    for (std::size_t i = p.size(); i-- > 0;) r = r * x + p[i];
    return r;
}
template <typename T> inline bool Engine::pzero(const std::vector<T>& p) {
    for (T v : p) if (v != T(0)) return false;
    return true;
}

// ======== item 11 (algebraic core), part 1: polynomial GCD ========
// Polynomial division with remainder (a = q*b + r, deg r < deg b).
template <typename T> inline std::pair<std::vector<T>, std::vector<T>> Engine::polyDivModT(std::vector<T> a, const std::vector<T>& b) {
    ptrim(a);
    const int da = static_cast<int>(a.size()) - 1, db = static_cast<int>(b.size()) - 1;
    std::vector<T> q(std::max(1, da - db + 1), T(0));
    if (db < 0 || b.back() == T(0)) return {q, a};
    const T lb = b.back();
    while (static_cast<int>(a.size()) - 1 >= db && !pzero(a)) {
        const int k = static_cast<int>(a.size()) - 1 - db;
        const T c = a.back() / lb;
        q[static_cast<std::size_t>(k)] = c;
        for (int j = 0; j <= db; ++j) a[static_cast<std::size_t>(k + j)] -= c * b[static_cast<std::size_t>(j)];
        // In exact arithmetic the leading coefficient vanishes; in
        // floating point a rounding residue remains (which can shrink
        // to a denormal and hang the loop: c = residue/lb becomes 0
        // and the degree never drops -- hang seen in round 162 in
        // polySqfreeT for D = (x^2+1)^2 (x-1)). Zero it explicitly:
        // each iteration drops the degree by exactly 1.
        a[static_cast<std::size_t>(k + db)] = T(0);
        ptrim(a);
    }
    ptrim(q);
    return {q, a};
}
template <typename T> inline std::vector<T> Engine::polyDerivT(const std::vector<T>& p) {
    if (p.size() <= 1) return {T(0)};
    std::vector<T> r(p.size() - 1);
    for (std::size_t k = 1; k < p.size(); ++k) r[k - 1] = p[k] * static_cast<T>(k);
    ptrim(r);
    return r;
}
template <typename T> inline T Engine::polyNormT(const std::vector<T>& p) {
    T m = T(0);
    for (T v : p) m = std::max(m, std::abs(v));
    return m;
}
// GCD (Euclid) of two polynomials, returned monic; {} on failure
// (degenerate input or no convergence) and {1} when the GCD is
// trivial. The remainder counts as zero when its norm falls below
// 1e-12 of the global scale -- 1e-9 was too loose: two very close
// simple real roots (separation ~3.5e-5, e.g. -4 and -3.99996512 in
// (x^7+16383)(x+4)) leave the Euclid remainder at ~3e-10 of scale,
// and Yun accepted the spurious factor (x-m), m = mean of the pair,
// treating it as a double root (part 38). The remainder of a true
// GCD is ~exact 0 (or ~eps of scale); 1e-12 separates the regimes.
template <typename T> inline std::vector<T> Engine::polyGCDT(std::vector<T> a, std::vector<T> b) {
    ptrim(a);
    ptrim(b);
    if (pzero(a) || pzero(b)) return {};
    const T sc = std::max(polyNormT<T>(a), polyNormT<T>(b));
    if (!(sc > T(0)) || !std::isfinite(sc)) return {};
    const std::vector<T> a0 = a, b0 = b;  // originals, to validate the GCD
    for (int it = 0; it < 512; ++it) {
        if (b.size() <= 1) return {T(1)};  // constant remainder: trivial GCD
        auto qr = polyDivModT<T>(a, b);
        std::vector<T>& r = qr.second;
        if (r.empty() || pzero(r) || polyNormT<T>(r) <= T(1e-12) * sc) {
            const T lb = b.back();
            if (lb == T(0)) return {};
            // Validation (part 38): the Euclid remainder is a bad
            // statistic -- it comes out deflated by the divisions by
            // the leading coefficients (~1e5) -- and accepts a spurious
            // (x-m) when two simple roots are close
            // (gap 2e-7: remainder ~1e-8, below 1e-12*scale). Direct
            // division does not deflate: b must divide a0 and b0 with
            // remainder <= 1e-12 of scale. For the spurious pair,
            // P'(m) ~ 0.9 (linear in the gap) vs ~1e-9 for a true double
            // root -- 5 orders of separation. Without the validation,
            // the trivial GCD is returned (fail-soft: Yun treats the
            // polynomial as squarefree and factorPolyT recovers the
            // simple roots).
            auto ra = polyDivModT<T>(a0, b);
            if (!pzero(ra.second) && polyNormT<T>(ra.second) > T(1e-12) * sc) return {T(1)};
            auto rb = polyDivModT<T>(b0, b);
            if (!pzero(rb.second) && polyNormT<T>(rb.second) > T(1e-12) * sc) return {T(1)};
            for (T& v : b) v /= lb;
            ptrim(b);
            return b;
        }
        a = b;
        b = r;
    }
    return {};
}

// ======== item 11 (algebraic core), part 2: extended Euclid, squarefree factorisation (Yun) and Hermite reduction ========
// Extended Euclid: s*a + t*b = g, with g monic; false on failure
// (same remainder tolerance as polyGCDT). If the GCD is trivial,
// g = {1} and (s, t) are the Bezout coefficients of the identity.
template <typename T> inline bool Engine::polyGCDXT(std::vector<T> a, std::vector<T> b,
                                             std::vector<T>& g, std::vector<T>& s, std::vector<T>& t) {
    ptrim(a);
    ptrim(b);
    if (pzero(a) || pzero(b)) return false;
    const T sc = std::max(polyNormT<T>(a), polyNormT<T>(b));
    if (!(sc > T(0)) || !std::isfinite(sc)) return false;
    std::vector<T> s0{1}, t0{0}, s1{0}, t1{1};
    for (int it = 0; it < 512; ++it) {
        if (b.size() <= 1) {  // constant remainder: trivial GCD {1}
            const T lb = b[0];
            if (lb == T(0)) return false;
            g = {T(1)};
            s = s1;
            t = t1;
            for (T& v : s) v /= lb;
            for (T& v : t) v /= lb;
            ptrim(s);
            ptrim(t);
            return true;
        }
        auto qr = polyDivModT<T>(a, b);
        std::vector<T>& r = qr.second;
        if (r.empty() || pzero(r) || polyNormT<T>(r) <= T(1e-9) * sc) {
            const T lb = b.back();
            if (lb == T(0)) return false;
            g = b;
            s = s1;
            t = t1;
            for (T& v : g) v /= lb;
            for (T& v : s) v /= lb;
            for (T& v : t) v /= lb;
            ptrim(g);
            ptrim(s);
            ptrim(t);
            return true;
        }
        const std::vector<T> q = qr.first;
        std::vector<T> s2 = paddsub(s0, pmul(q, s1), T(-1));
        std::vector<T> t2 = paddsub(t0, pmul(q, t1), T(-1));
        a = b;
        b = r;
        s0 = s1;
        t0 = t1;
        s1 = std::move(s2);
        t1 = std::move(t2);
    }
    return false;
}
// Inverse of a modulo m (m monic, coprime with a); {} if none or failure.
template <typename T> inline std::vector<T> Engine::polyModInvT(const std::vector<T>& a, const std::vector<T>& m) {
    std::vector<T> g, s, t;
    if (!polyGCDXT<T>(a, m, g, s, t)) return {};
    if (g.size() > 1) return {};  // nontrivial GCD: no inverse
    std::vector<T> r = polyDivModT<T>(s, m).second;
    ptrim(r);
    return r;
}
// Squarefree factorisation (Yun): D = lc * prod f_i^i, f_i monic,
// squarefree and pairwise coprime; false on numerical failure
// (inexact division or empty GCD). Only for degree >= 2.
template <typename T> inline bool Engine::polySqfreeT(std::vector<T> D, std::vector<std::pair<std::vector<T>, int>>& fac) {
    ptrim(D);
    if (D.size() < 3) return false;
    const T lc = D.back();
    if (lc == T(0) || !std::isfinite(lc)) return false;
    for (T& v : D) v /= lc;
    const std::vector<T> Dp = polyDerivT<T>(D);
    std::vector<T> c = polyGCDT<T>(D, Dp);
    if (c.empty()) return false;
    const T scD = polyNormT<T>(D);
    auto dv = polyDivModT<T>(D, c);
    if (!pzero(dv.second) && polyNormT<T>(dv.second) > T(1e-9) * scD) return false;
    std::vector<T> w = dv.first;
    fac.clear();
    for (int i = 1; i <= 64 && w.size() > 1; ++i) {
        std::vector<T> y = polyGCDT<T>(w, c);
        if (y.empty()) return false;
        auto q1 = polyDivModT<T>(w, y);
        if (!pzero(q1.second) && polyNormT<T>(q1.second) > T(1e-9) * polyNormT<T>(w)) return false;
        std::vector<T> f = q1.first;
        ptrim(f);
        // Clean the Euclid rounding noise (~1e-16) in the factor
        // coefficients (except the leading one, monic): without this,
        // an x factor comes out as x + 4.4e-16 and the antiderivative
        // has a shifted pole -- F(0) is finite and huge (~1e30) instead
        // of singular, and integral() subtracts that spurious constant
        // (bug seen in round 162 for D with a repeated x factor).
        if (f.size() > 1) {
            const T scf = polyNormT<T>(f);
            for (std::size_t k = 0; k + 1 < f.size(); ++k)
                if (std::abs(f[k]) <= std::min(T(1e-12) * scf, T(0.5))) f[k] = T(0);  // (part 70) cap 0.5, same pattern as part 66: with scf ~ 1e24 (e.g. (x^9+1e12)(x+1e12), y=0 slice of the (9,1) product C=1e12) the threshold 1e-12*scf = 1e12 zeroed the genuine 1e12 coefficients and Yun returned x^10+1e24 -- factorPolyT factored the wrong polynomial into 5 quadratics and nonicFactorOnce2T received 5 factors instead of 6; measured: the pre-cleanup f is exact (noise 0), so the cap only preserves genuine coefficients; below scf 5e11 nothing changes
            ptrim(f);
        }
        if (f.size() > 1) fac.push_back({f, i});
        auto q2 = polyDivModT<T>(c, y);
        if (!pzero(q2.second) && polyNormT<T>(q2.second) > T(1e-9) * polyNormT<T>(c)) return false;
        c = q2.first;
        w = std::move(y);
    }
    return w.size() <= 1;
}
// One Hermite step: int P/(U V^k) dx = A/V^(k-1) + int B/(U V^(k-1)) dx,
// with deg A < deg V, gcd(U, V) = 1 and V squarefree. A comes from the
// congruence -(k-1)*A*U*V' = P (mod V); B from exact division by V.
// false if the modular inverse does not exist or verification fails.
template <typename T> inline bool Engine::hermiteStepT(const std::vector<T>& P, const std::vector<T>& U,
                                                const std::vector<T>& V, int k,
                                                std::vector<T>& A, std::vector<T>& B) {
    const std::vector<T> Vp = polyDerivT<T>(V);
    std::vector<T> M = pmul(U, Vp);
    for (T& v : M) v *= T(k - 1);
    M = polyDivModT<T>(M, V).second;
    ptrim(M);
    const std::vector<T> inv = polyModInvT<T>(M, V);
    if (inv.empty()) return false;
    const std::vector<T> Pm = polyDivModT<T>(P, V).second;
    std::vector<T> prod = pmul(Pm, inv);
    for (T& v : prod) v = -v;
    A = polyDivModT<T>(prod, V).second;
    ptrim(A);
    const std::vector<T> Ap = polyDerivT<T>(A);
    std::vector<T> term2 = pmul(A, Vp);
    for (T& v : term2) v *= T(k - 1);
    const std::vector<T> inner = paddsub(pmul(Ap, V), term2, T(-1));
    const std::vector<T> rhs = paddsub(P, pmul(U, inner), T(-1));
    auto qb = polyDivModT<T>(rhs, V);
    const T sc = std::max(polyNormT<T>(rhs), T(1));
    if (!pzero(qb.second) && polyNormT<T>(qb.second) > T(1e-9) * sc) return false;
    B = qb.first;
    ptrim(B);
    return true;
}
// Hermite reduction for int N/D dx with D having repeated factors (degree
// <= 16, multiplicities <= 12): reduce each repeated factor until the
// denominator is squarefree and solve the rest by the normal path (dd <= 3 or Q^n).
// (integration -- overnight 11/12, part 1: the cap was 6; 1/(x-1)^7..12 and
// x^3/(x-1)^12 fell to quadrature. The Hermite step is pure polynomial
// arithmetic (derivative, remainder, inverse mod V), with no linear system --
// there is no structural limit at 6; sqfree already handles multiplicity 12,
// and the remainder checks (1e-9) still apply.)
// NIL when there is no repeated factor, when D is a pure power of a quadratic
// (its own Q^n branch) or when the squarefree rest does not close.
// (integration -- overnight 12/12, part 45: dd cap 16 -> 24. Same
// argument as part 1: Hermite steps are pure polynomial arithmetic
// with remainder checks, no structural limit at 16; x^13/(16+x^4)^5
// (dd = 20, V = x^4+16, m = 5) fell to quadrature only on this cap.
// The squarefree remainder still goes through ratIntegrateT, whose
// partial-fraction path keeps its own dd <= 16 cap, so a remainder
// that is too large or ill-conditioned still bails to quadrature.)
template <typename T> inline Id Engine::ratIntegrateHermiteT(std::vector<T> N, std::vector<T> D) {
    ptrim(N);
    ptrim(D);
    const int dd = static_cast<int>(D.size()) - 1;
    if (dd < 2 || dd > 24) return NIL;
    const T lead = D.back();
    if (lead == 0 || !std::isfinite(lead)) return NIL;
    for (T& v : N) v /= lead;
    for (T& v : D) v /= lead;
    std::vector<T> Q, R = N;
    if (R.size() >= D.size()) {
        Q.assign(R.size() - D.size() + 1, T(0));
        for (int k = static_cast<int>(R.size()) - static_cast<int>(D.size()); k >= 0; --k) {
            const T q = R[static_cast<std::size_t>(k + dd)];
            Q[static_cast<std::size_t>(k)] = q;
            for (int j = 0; j <= dd; ++j) R[static_cast<std::size_t>(k + j)] -= q * D[static_cast<std::size_t>(j)];
        }
        R.resize(static_cast<std::size_t>(dd));
    }
    R.resize(static_cast<std::size_t>(dd), T(0));
    std::vector<std::pair<std::vector<T>, int>> fac;
    if (!polySqfreeT<T>(D, fac)) return NIL;
    bool hasRep = false;
    for (const auto& f : fac) {
        if (f.second >= 2) hasRep = true;
        if (f.second > 12) return NIL;
    }
    if (!hasRep) return NIL;
    if (fac.size() == 1 && fac[0].first.size() == 3) return NIL;  // D = Q^n: its own branch
    Id ratParts = NIL;
    std::vector<T> P = R, Dcur = D;
    for (const auto& [V, m] : fac) {
        if (m < 2) continue;
        for (int k = m; k >= 2; --k) {
            std::vector<T> Vk{1};
            for (int j = 0; j < k; ++j) Vk = pmul(Vk, V);
            auto qu = polyDivModT<T>(Dcur, Vk);
            const T scu = std::max(polyNormT<T>(Dcur), T(1));
            if (!pzero(qu.second) && polyNormT<T>(qu.second) > T(1e-9) * scu) return NIL;
            const std::vector<T> U = qu.first;
            std::vector<T> A, B;
            if (!hermiteStepT<T>(P, U, V, k, A, B)) return NIL;
            if (!pzero(A)) {
                std::vector<T> Vk1{1};
                for (int j = 0; j < k - 1; ++j) Vk1 = pmul(Vk1, V);
                ratParts = plus(ratParts, dv(fromCoefT<T>(A, 0), fromCoefT<T>(Vk1, 0)));
                Dcur = pmul(U, Vk1);
            } else {
                std::vector<T> Vk1{1};
                for (int j = 0; j < k - 1; ++j) Vk1 = pmul(Vk1, V);
                Dcur = pmul(U, Vk1);
            }
            P = std::move(B);
        }
    }
    // Squarefree rest: full path (base -> Hermite -> general PF, part 3) --
    // the base alone would refuse Dcur of degree >= 4 (e.g. x^5/(x^4+1)^3,
    // which Hermite reduces to Dcur = x^4+1). (integration -- overnight
    // 11/12, part 2: zero rest) If Hermite zeroed the rest (e.g. N = V'/k,
    // as in x^3/(x^4+16)^k, x^5/(x^6+1)^2, x^4/(x^5+1)^2), the integral is
    // just the rational part: ratIntegrateT(0, Dcur) returns NIL (zero
    // mistaken for failure -- the base only returns nonzero for dd <= 3 and
    // PF returns NIL with R = 0), and the whole path failed. With P = 0 the
    // rest is 0, without calling the path.
    Id rest = pzero(P) ? cst(T(0)) : ratIntegrateT<T>(P, Dcur);
    if (rest == NIL) return NIL;
    Id polyPart = Q.empty() ? NIL : fromCoefT<T>(Q, 1);
    return plus(plus(polyPart, ratParts), rest);
}

// i as a ratio of polynomials N/D (coefficients, lowest degree first).
// Template on T (item 9, part 3); the double wrapper reproduces the old one.
template <typename T> inline bool Engine::ratCoefT(Id i, std::vector<T>& N, std::vector<T>& D, int depth) const {
    if (depth > 30) return false;
    std::vector<T> c;
    if (polyCoefT<T>(i, c)) { N = c; D = {T(1)}; return true; }
    const Node nd = t[i];
    std::vector<T> n1, d1, n2, d2;
    switch (nd.op) {
        case Op::Neg:
            if (!ratCoefT<T>(nd.a, N, D, depth + 1)) return false;
            for (T& v : N) v = -v;
            return true;
        case Op::Add: case Op::Sub:
            if (!ratCoefT<T>(nd.a, n1, d1, depth + 1) || !ratCoefT<T>(nd.b, n2, d2, depth + 1)) return false;
            N = paddsub(pmul(n1, d2), pmul(n2, d1), nd.op == Op::Add ? T(1) : T(-1));
            D = pmul(d1, d2);
            break;
        case Op::Mul:
            if (!ratCoefT<T>(nd.a, n1, d1, depth + 1) || !ratCoefT<T>(nd.b, n2, d2, depth + 1)) return false;
            N = pmul(n1, n2);
            D = pmul(d1, d2);
            break;
        case Op::Div:
            if (!ratCoefT<T>(nd.a, n1, d1, depth + 1) || !ratCoefT<T>(nd.b, n2, d2, depth + 1) || pzero(n2)) return false;
            N = pmul(n1, d2);
            D = pmul(d1, n2);
            break;
        case Op::PowI: {
            if (nd.n == 0 || std::abs(nd.n) > 110) return false;
            if (!ratCoefT<T>(nd.a, n1, d1, depth + 1)) return false;
            if (nd.n < 0) std::swap(n1, d1);
            if (pzero(n1) && nd.n < 0) return false;
            N = {T(1)};
            D = {T(1)};
            for (int k = 0; k < std::abs(nd.n); ++k) { N = pmul(N, n1); D = pmul(D, d1); if (N.size() > 222 || D.size() > 222) return false; }
            break;
        }
        default: return false;
    }
    if (N.size() > 222 || D.size() > 222) return false;
    return true;
}
inline bool Engine::ratCoef(Id i, std::vector<double>& N, std::vector<double>& D, int depth) const { return ratCoefT<double>(i, N, D, depth); }
inline bool Engine::ratCoefL(Id i, std::vector<long double>& N, std::vector<long double>& D, int depth) const { return ratCoefT<long double>(i, N, D, depth); }

// ======== item 11 (algebraic core), part 5: simplify(f) ========
// If f(x) is a rational function N/D (ratCoefT), cancel gcd(N, D)
// (polyGCDT) and return the reduced ratio N'/D' as a node (D' monic);
// if there is no common factor, or f is not rational, return f unchanged
// (without rebuilding the node -- no rounding change). The returned
// node evaluates equal to f where f is defined and extends continuously
// over removable-singularity points (e.g. simplify((x^2-1)/(x-1)) at
// x=1 is 2, where the original form gives 0/0 = nan). It is not the
// forbidden polynomial-parts rule (rounds 7/8) -- it is polynomial
// algebra, with no cancelling expansion. Guards: degrees <= 64;
// trivial/failed GCD or non-negligible division remainder (tolerance
// 1e-9 of scale, the same as polyGCDT) -> f unchanged.
// N identically 0 -> cst(0). Subexpressions are not simplified: only
// the whole, when it is rational.
// Part 23 (heavy symbolic, scope d): GCD cancellation with symbolic
// parameters. For a top-level quotient N/D whose sides are
// polynomials in at most 3 atoms (x, parameters, and non-polynomial
// subexpressions treated as independent indeterminates -- an identity
// in indeterminates stays valid under substitution), map the atoms
// onto x/y/z, reuse the validated numeric multivariate GCD paths
// (univariate / simplifyRat2T / simplifyRat3T, each with exact-
// division and point validation), then substitute the atoms back.
// simplify((a^2-b^2)/(a-b)) -> a+b, simplify((x^2-a^2)/(x-a)) -> x+a.
// No cancellation or a non-quotient shape: fall back to expandPoly
// (part 2), never a wrong value. The result equals f wherever f is
// defined and extends removable singularities, as in the numeric
// paths. Round 702 (heavy algebraic core, part 44): free y/z no
// longer refuse. They are atoms like any other (polyOf registers
// them under "y"/"z"), the slot map is a bijection, and the
// back-substitution returns each slot to its own atom, so nothing
// clashes -- the old guard only left simplify((a*x+a*y)/(x+y))
// and simplify((y^2-a^2)/(y-a)) uncancelled while the x-only and
// parameter-only shapes cancelled. Real variables keep their own
// slot rank (x, then y, then z, then the remaining atoms as met),
// the same convention as the factor/Groebner parameter renames of
// rounds 699/700; with no y/z present the order is exactly the old
// one. VarYp (y') still refuses: it is a differential unknown,
// not an indeterminate of the rational form.
// Part 25: cancelOnly=true is the subexpression mode -- no
// cancellation returns f itself (never expandPoly), so a quotient
// nested inside sin/ln/sqrt/... is only rewritten when a genuine
// common factor cancels.
template <typename T> inline Id Engine::simplifyRatParamT(Id f, bool cancelOnly) {
    auto fallback = [&]() { return cancelOnly ? f : expandPoly(f); };
    if (hasFreeVar(f, Op::VarYp)) return fallback();
    // Rational form N/D over the atoms, built structurally so
    // simplifyTree rewrites (a/b -> a*b^-1) and sums of quotients
    // are covered too, not only a literal top-level Div.
    std::unordered_map<std::string, Id> atoms;
    atoms.emplace("x", X);
    auto pmul = [](const PolyMap& p, const PolyMap& q, PolyMap& out) {
        if (p.size() * q.size() > 8192) return false;
        out.clear();
        for (const auto& [m1, c1] : p)
            for (const auto& [m2, c2] : q) {
                MonoKey m = m1;
                for (const auto& [k, e] : m2) {
                    int& s = m[k];
                    s += e;
                    if (s == 0) m.erase(k);
                    else if (s > 256 || s < -256) return false;
                }
                long double& s = out[m];
                s += c1 * c2;
                if (s == 0.0L) out.erase(m);
                if (out.size() > 1024) return false;
            }
        return true;
    };
    std::function<bool(Id, PolyMap&, PolyMap&, int)> ratOf =
        [&](Id i, PolyMap& N, PolyMap& D, int depth) -> bool {
        if (depth > 40) return false;
        const Node nd = t[i];
        PolyMap n1, d1, n2, d2;
        switch (nd.op) {
            case Op::Neg:
                if (!ratOf(nd.a, N, D, depth + 1)) return false;
                for (auto& [m, c] : N) c = -c;
                return true;
            case Op::Add: case Op::Sub: {
                if (!ratOf(nd.a, n1, d1, depth + 1) ||
                    !ratOf(nd.b, n2, d2, depth + 1)) return false;
                PolyMap p, q;
                if (!pmul(n1, d2, p) || !pmul(n2, d1, q) ||
                    !pmul(d1, d2, D)) return false;
                N = p;
                const long double s = nd.op == Op::Add ? 1.0L : -1.0L;
                for (const auto& [m, c] : q) {
                    long double& slot = N[m];
                    slot += s * c;
                    if (slot == 0.0L) N.erase(m);
                }
                return N.size() <= 1024;
            }
            case Op::Mul:
                return ratOf(nd.a, n1, d1, depth + 1) &&
                       ratOf(nd.b, n2, d2, depth + 1) &&
                       pmul(n1, n2, N) && pmul(d1, d2, D);
            case Op::Div:
                if (!ratOf(nd.a, n1, d1, depth + 1) ||
                    !ratOf(nd.b, n2, d2, depth + 1) || n2.empty())
                    return false;
                return pmul(n1, d2, N) && pmul(d1, n2, D);
            case Op::PowI: {
                // Round 704 (heavy algebraic core, part 46): cap
                // 16 -> 64, aligning the parameter path with the
                // routes it feeds -- univariate extraction reads
                // degree <= 64 (round 689) and the 2/3-atom GCD
                // routes degree <= 24, so simplify((a^20-b^20)/
                // (a-b)) and simplify((a^64-1)/(a-1)) refused
                // here while the y/z and x forms cancelled. The
                // pmul guards (<= 8192 pairs, <= 1024 monomials,
                // exponents <= 256) still bound the expansion:
                // a wide base hits them at low degree and falls
                // back exactly as before.
                if (nd.n == 0 || std::abs(nd.n) > 64) return false;
                if (!ratOf(nd.a, n1, d1, depth + 1)) return false;
                if (nd.n < 0) std::swap(n1, d1);
                if (n1.empty()) return false;
                N.clear(); N[MonoKey{}] = 1.0L;
                D.clear(); D[MonoKey{}] = 1.0L;
                for (int k = 0; k < std::abs(nd.n); ++k) {
                    PolyMap p, q;
                    if (!pmul(N, n1, p) || !pmul(D, d1, q)) return false;
                    N = p; D = q;
                }
                return true;
            }
            default: break;
        }
        if (!polyOf(i, N, atoms)) return false;
        D.clear();
        D[MonoKey{}] = 1.0L;
        return true;
    };
    PolyMap N, D;
    if (!ratOf(f, N, D, 0) || D.empty()) return fallback();
    if (N.empty()) return cst(T(0));
    const bool neg = false;
    // Collect atom keys; shift negative exponents (monomial
    // denominators inside N/D) away with a common monomial factor.
    std::vector<std::string> keys;
    std::map<std::string, int> minExp;
    for (const PolyMap* p : {&N, &D})
        for (const auto& [m, c] : *p)
            for (const auto& [k, e] : m) {
                if (std::find(keys.begin(), keys.end(), k) == keys.end())
                    keys.push_back(k);
                auto it = minExp.find(k);
                if (it == minExp.end() || e < it->second) minExp[k] = e;
            }
    if (keys.empty() || keys.size() > 6) return fallback();
    // Slot order (round 702): real variables first in x/y/z rank,
    // then the remaining atoms as met (stable, so the no-y/z order
    // is exactly the old x-first one).
    auto slotRank = [](const std::string& k) {
        return k == "x" ? 0 : k == "y" ? 1 : k == "z" ? 2 : 3;
    };
    std::stable_sort(keys.begin(), keys.end(),
                     [&](const std::string& u, const std::string& v) {
                         return slotRank(u) < slotRank(v);
                     });
    if (keys.size() > 3) {
        // Part 28 (heavy symbolic, scope d): GCD cancellation with
        // 4-6 atoms, where no x/y/z slot mapping exists. The
        // reduced pair (N', D') is recovered from the cross
        // identity N*D' = D*N', which is LINEAR in the unknown
        // coefficients of N' and D'. Degree bounds for N'/D' come
        // from the common factor's degree per atom and in total,
        // estimated by generic specialization (other atoms random,
        // resp. a random line; univariate GCD degree, mode of 7
        // seeded trials). With tight bounds the solution is unique
        // up to scale -- exactly the reduced pair; any other
        // nullspace dimension, a failed identity check (residual
        // <= 1e-10 of the term scale), no strict total-degree
        // reduction, or a failed point check falls back to the old
        // behaviour, never a wrong value. Equality holds wherever
        // the original is defined; removable singularities extend
        // as in the <=3-atom paths.
        const int na = static_cast<int>(keys.size());
        using EV = std::vector<int>;
        using MPoly = std::map<EV, long double>;
        auto shifted = [&](const PolyMap& p) {
            MPoly r;
            for (const auto& [m, c] : p) {
                EV e(na, 0);
                for (int i = 0; i < na; ++i) {
                    auto it = m.find(keys[i]);
                    const int v = it == m.end() ? 0 : it->second;
                    e[i] = v - std::min(0, minExp[keys[i]]);
                }
                long double& s = r[e];
                s += c;
                if (s == 0.0L) r.erase(e);
            }
            return r;
        };
        const MPoly Ns = shifted(N), Ds = shifted(D);
        if (Ns.empty() || Ds.empty()) return fallback();
        std::vector<int> degN(na, 0), degD(na, 0);
        int totN = 0, totD = 0;
        auto degs = [&](const MPoly& p, std::vector<int>& dg, int& tot) {
            for (const auto& [e, c] : p) {
                int s = 0;
                for (int i = 0; i < na; ++i) {
                    dg[i] = std::max(dg[i], e[i]);
                    s += e[i];
                }
                tot = std::max(tot, s);
            }
        };
        degs(Ns, degN, totN);
        degs(Ds, degD, totD);
        if (totN > 24 || totD > 24) return fallback();
        std::uint64_t rng = 0x9e3779b97f4a7c15ULL + 97ULL * na;
        auto rnd = [&]() {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            const long double u =
                static_cast<long double>(rng >> 11) / 9007199254740992.0L;
            long double v = -1.7L + 3.4L * u;
            if (std::fabs(v) < 0.23L) v += v < 0 ? -0.41L : 0.41L;
            return v;
        };
        auto modeDeg = [](const std::vector<int>& ds) {
            if (ds.empty()) return -1;
            std::map<int, int> cnt;
            for (int d : ds) cnt[d]++;
            int best = -1, bc = -1;
            for (const auto& [d, c] : cnt)
                if (c > bc) { bc = c; best = d; }
            return best;
        };
        std::vector<int> gdeg(na, 0);
        for (int i = 0; i < na; ++i) {
            std::vector<int> ds;
            for (int trial = 0; trial < 7; ++trial) {
                std::vector<long double> val(na);
                for (int j = 0; j < na; ++j) val[j] = rnd();
                auto spec = [&](const MPoly& p, int dg) {
                    std::vector<long double> cf(dg + 1, 0.0L);
                    for (const auto& [e, c] : p) {
                        long double pr = c;
                        for (int j = 0; j < na; ++j)
                            if (j != i)
                                pr *= std::pow(val[j],
                                               static_cast<long double>(e[j]));
                        cf[e[i]] += pr;
                    }
                    return cf;
                };
                const auto a = spec(Ns, degN[i]);
                const auto b = spec(Ds, degD[i]);
                if (pzero(a) || pzero(b)) continue;
                auto g = polyGCDT<long double>(a, b);
                if (g.empty()) continue;
                ptrim(g);
                ds.push_back(static_cast<int>(g.size()) - 1);
            }
            gdeg[i] = modeDeg(ds);
            if (gdeg[i] < 0) return fallback();
        }
        int gtot;
        {
            std::vector<int> ds;
            for (int trial = 0; trial < 7; ++trial) {
                std::vector<long double> sv(na), rv(na);
                for (int j = 0; j < na; ++j) { sv[j] = rnd(); rv[j] = rnd(); }
                auto specTot = [&](const MPoly& p, int tot) {
                    std::vector<long double> cf(tot + 1, 0.0L);
                    for (const auto& [e, c] : p) {
                        std::vector<long double> cur{c};
                        for (int j = 0; j < na; ++j)
                            for (int k = 0; k < e[j]; ++k) {
                                std::vector<long double> nxt(cur.size() + 1, 0.0L);
                                for (std::size_t m = 0; m < cur.size(); ++m) {
                                    nxt[m] += cur[m] * sv[j];
                                    nxt[m + 1] += cur[m] * rv[j];
                                }
                                cur = nxt;
                            }
                        for (std::size_t m = 0; m < cur.size(); ++m)
                            cf[m] += cur[m];
                    }
                    return cf;
                };
                const auto a = specTot(Ns, totN);
                const auto b = specTot(Ds, totD);
                if (pzero(a) || pzero(b)) continue;
                auto g = polyGCDT<long double>(a, b);
                if (g.empty()) continue;
                ptrim(g);
                ds.push_back(static_cast<int>(g.size()) - 1);
            }
            gtot = modeDeg(ds);
        }
        if (gtot <= 0) return fallback();  // no nonconstant common factor
        std::vector<int> bN(na), bD(na);
        for (int i = 0; i < na; ++i) {
            bN[i] = degN[i] - gdeg[i];
            bD[i] = degD[i] - gdeg[i];
            if (bN[i] < 0 || bD[i] < 0) return fallback();
        }
        const int tbN = totN - gtot, tbD = totD - gtot;
        if (tbN < 0 || tbD < 0) return fallback();
        auto gen = [&](const std::vector<int>& b, int tb) {
            std::vector<EV> out;
            EV cur(na, 0);
            std::function<void(int, int)> rec = [&](int idx, int sum) {
                if (static_cast<int>(out.size()) > 200) return;
                if (idx == na) { out.push_back(cur); return; }
                for (int e = 0; e <= b[idx] && sum + e <= tb; ++e) {
                    cur[idx] = e;
                    rec(idx + 1, sum + e);
                }
                cur[idx] = 0;
            };
            rec(0, 0);
            return out;
        };
        const std::vector<EV> monN = gen(bN, tbN), monD = gen(bD, tbD);
        const int U = static_cast<int>(monN.size() + monD.size());
        if (U > 180) return fallback();
        std::map<EV, std::vector<long double>> eq;
        auto addEq = [&](const MPoly& p, const std::vector<EV>& mon,
                         int off, long double sign) {
            for (const auto& [e, c] : p)
                for (std::size_t k = 0; k < mon.size(); ++k) {
                    EV s(na);
                    for (int i = 0; i < na; ++i) s[i] = e[i] + mon[k][i];
                    std::vector<long double>& row = eq[s];
                    if (row.empty()) row.assign(U, 0.0L);
                    row[off + static_cast<int>(k)] += sign * c;
                }
        };
        addEq(Ds, monN, 0, -1.0L);                            // -D*N'
        addEq(Ns, monD, static_cast<int>(monN.size()), 1.0L);  // +N*D'
        if (eq.size() > 700) return fallback();
        std::vector<std::vector<long double>> rows;
        long double scale = 0.0L;
        for (const auto& [e, r] : eq) {
            rows.push_back(r);
            for (long double v : r) scale = std::max(scale, std::fabs(v));
        }
        if (!(scale > 0.0L) || !std::isfinite(scale)) return fallback();
        std::vector<int> pivCol;
        std::vector<char> isPiv(U, 0);
        int r0 = 0;
        for (int col = 0; col < U && r0 < static_cast<int>(rows.size()); ++col) {
            int piv = -1;
            long double best = 1e-12L * scale;
            for (int i = r0; i < static_cast<int>(rows.size()); ++i)
                if (std::fabs(rows[i][col]) > best) {
                    best = std::fabs(rows[i][col]);
                    piv = i;
                }
            if (piv < 0) continue;
            std::swap(rows[piv], rows[r0]);
            const long double pv = rows[r0][col];
            for (int j = 0; j < U; ++j) rows[r0][j] /= pv;
            for (int i = 0; i < static_cast<int>(rows.size()); ++i) {
                if (i == r0) continue;
                const long double f = rows[i][col];
                if (f == 0.0L) continue;
                for (int j = 0; j < U; ++j) rows[i][j] -= f * rows[r0][j];
            }
            pivCol.push_back(col);
            isPiv[col] = 1;
            ++r0;
        }
        if (static_cast<int>(pivCol.size()) != U - 1) return fallback();
        int freeCol = -1;
        for (int col = 0; col < U; ++col)
            if (!isPiv[col]) freeCol = col;
        std::vector<long double> sol(U, 0.0L);
        sol[freeCol] = 1.0L;
        for (std::size_t i = 0; i < pivCol.size(); ++i)
            sol[pivCol[i]] = -rows[i][freeCol];
        auto buildPoly = [&](const std::vector<EV>& mon, int off) {
            MPoly p;
            long double mx = 0.0L;
            for (std::size_t k = 0; k < mon.size(); ++k)
                mx = std::max(mx, std::fabs(sol[off + static_cast<int>(k)]));
            for (std::size_t k = 0; k < mon.size(); ++k) {
                long double c = sol[off + static_cast<int>(k)];
                if (std::fabs(c) <= 1e-11L * mx) continue;
                for (int q = 1; q <= 16; ++q) {  // snap to p/q, q <= 16
                    const long double rq = std::round(c * q);
                    if (std::fabs(rq) <= 1e7L &&
                        std::fabs(c - rq / q) <=
                            1e-12L * std::max(1.0L, std::fabs(c))) {
                        c = rq / q;
                        break;
                    }
                }
                p[mon[k]] = c;
            }
            return p;
        };
        MPoly Np = buildPoly(monN, 0);
        MPoly Dp = buildPoly(monD, static_cast<int>(monN.size()));
        if (Np.empty() || Dp.empty()) return fallback();
        // Normalize by D's leading coefficient (highest total
        // degree, then lexicographically largest monomial), so
        // the printed denominator leads positive: (c+d)/(c-d),
        // not (-c-d)/(-c+d).
        long double lc = 0.0L;
        int lcTot = -1;
        EV lcEv;
        for (const auto& [e, c] : Dp) {
            int s = 0;
            for (int v : e) s += v;
            if (s > lcTot || (s == lcTot && e > lcEv)) {
                lcTot = s;
                lcEv = e;
                lc = c;
            }
        }
        if (lc == 0.0L) return fallback();
        for (auto& [e, c] : Np) c /= lc;
        for (auto& [e, c] : Dp) c /= lc;
        MPoly res;
        long double rscale = 0.0L;
        auto accum = [&](const MPoly& p, const MPoly& q, long double sign) {
            for (const auto& [e1, c1] : p)
                for (const auto& [e2, c2] : q) {
                    EV s(na);
                    for (int i = 0; i < na; ++i) s[i] = e1[i] + e2[i];
                    res[s] += sign * c1 * c2;
                    rscale += std::fabs(c1 * c2);
                }
        };
        accum(Ns, Dp, 1.0L);
        accum(Ds, Np, -1.0L);
        long double rmax = 0.0L;
        for (const auto& [e, c] : res) rmax = std::max(rmax, std::fabs(c));
        if (rmax > 1e-10L * rscale) return fallback();
        auto totOf = [](const MPoly& p) {
            int tot = 0;
            for (const auto& [e, c] : p) {
                int s = 0;
                for (int v : e) s += v;
                tot = std::max(tot, s);
            }
            return tot;
        };
        if (totOf(Np) + totOf(Dp) >= totN + totD) return fallback();
        auto evalP = [&](const MPoly& p, const std::vector<long double>& v) {
            long double s = 0.0L;
            for (const auto& [e, c] : p) {
                long double pr = c;
                for (int j = 0; j < na; ++j)
                    pr *= std::pow(v[j], static_cast<long double>(e[j]));
                s += pr;
            }
            return s;
        };
        int checked = 0;
        for (int trial = 0; trial < 12 && checked < 5; ++trial) {
            std::vector<long double> v(na);
            for (int j = 0; j < na; ++j) v[j] = rnd();
            const long double d0 = evalP(Ds, v), d1 = evalP(Dp, v);
            if (std::fabs(d0) < 1e-6L || std::fabs(d1) < 1e-6L) continue;
            const long double lhs = evalP(Ns, v) / d0;
            const long double rhs = evalP(Np, v) / d1;
            if (std::fabs(lhs - rhs) >
                1e-9L * std::max(1.0L, std::fabs(lhs)))
                return fallback();
            ++checked;
        }
        if (checked < 3) return fallback();
        auto nodeOf = [&](const MPoly& p) {
            std::vector<std::pair<EV, long double>> terms(p.begin(), p.end());
            std::sort(terms.begin(), terms.end(),
                      [](const std::pair<EV, long double>& u,
                         const std::pair<EV, long double>& w) {
                          int tu = 0, tw = 0;
                          for (int v : u.first) tu += v;
                          for (int v : w.first) tw += v;
                          if (tu != tw) return tu > tw;
                          return u.first > w.first;
                      });
            Id r = NIL;
            for (const auto& [e, c] : terms) {
                MonoKey mk;
                for (int i = 0; i < na; ++i)
                    if (e[i] != 0) mk[keys[i]] = e[i];
                bool neg = false;
                const Id term = monoNode(mk, c, atoms, neg);
                if (r == NIL) r = neg ? ng(term) : term;
                else r = neg ? sub(r, term) : add(r, term);
            }
            return r == NIL ? cst(T(0)) : r;
        };
        const Id num = nodeOf(Np);
        const bool dConst = Dp.size() == 1 &&
                            Dp.begin()->first == EV(na, 0) &&
                            Dp.begin()->second == 1.0L;
        return dConst ? num : dv(num, nodeOf(Dp));
    }
    static const Id slot[3] = {X, Y, Z};
    // Round 702: try slot assignments in permutation order, the
    // ranked order first (so every cancellation that already
    // worked is byte-identical). The multivariate GCD paths are
    // not symmetric in the slots: a common factor that does not
    // involve the last slot, with the remaining atom as content,
    // refuses in one assignment and cancels in another --
    // (z*x+z*y)/(x+y) stays, (x*y+x*z)/(y+z) cancels -- so
    // simplify((a*x+a*y)/(x+y)) needs the parameter in the x
    // slot. Each attempt is validated by the GCD path itself
    // (exact division + point checks) in slot coordinates, and
    // the renaming is a bijection, so an accepted attempt is an
    // identity in the original atoms. No assignment cancelling
    // keeps the old fallback.
    std::vector<int> perm(keys.size());
    for (std::size_t i = 0; i < keys.size(); ++i)
        perm[i] = static_cast<int>(i);
    Id r = NIL;
    std::unordered_map<Id, Id> back;
    do {
        std::unordered_map<std::string, Id> keySlot;
        for (std::size_t i = 0; i < keys.size(); ++i)
            keySlot[keys[static_cast<std::size_t>(perm[i])]] = slot[i];
        auto build = [&](const PolyMap& p) {
            Id br = NIL;
            for (const auto& [m, c] : p) {
                MonoKey ms;
                for (const auto& [k, e] : m) {
                    const int sh = e - std::min(0, minExp[k]);
                    if (sh != 0) ms[k] = sh;
                }
                bool isNeg = false;
                const Id term = monoNode(ms, c, keySlot, isNeg);
                if (br == NIL) br = isNeg ? ng(term) : term;
                else br = isNeg ? sub(br, term) : add(br, term);
            }
            return br == NIL ? cst(T(0)) : br;
        };
        const Id g = dv(build(N), build(D));
        Id attempt;
        if (keys.size() == 1) attempt = simplifyRatT<T>(g, true);  // pure quotient attempt (part 25)
        else if (keys.size() == 2) attempt = simplifyRat2T<T>(g);
        else attempt = simplifyRat3T<T>(g);
        if (attempt == g) continue;  // no cancellation in this assignment
        // Substitute atoms back for the slots.
        back.clear();
        bool ok = true;
        for (std::size_t i = 0; i < keys.size(); ++i) {
            auto it = atoms.find(keys[static_cast<std::size_t>(perm[i])]);
            if (it == atoms.end()) { ok = false; break; }
            back[slot[i]] = it->second;
        }
        if (!ok) return fallback();
        r = attempt;
        break;
    } while (std::next_permutation(perm.begin(), perm.end()));
    if (r == NIL) return fallback();  // no cancellation: old behaviour
    std::unordered_map<Id, Id> memo;
    std::function<Id(Id)> subst = [&](Id i) -> Id {
        if (auto it = back.find(i); it != back.end()) return it->second;
        if (auto it = memo.find(i); it != memo.end()) return it->second;
        const Node nd = t[i];
        Id out;
        if (nd.op == Op::Const) out = i;
        else if (nd.op == Op::PowI) out = mk(Op::PowI, subst(nd.a), 0, 0, nd.n);
        else if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
                 nd.op == Op::Div || nd.op == Op::Pow)
            out = mk(nd.op, subst(nd.a), subst(nd.b));
        else out = mk(nd.op, subst(nd.a));
        memo[i] = out;
        return out;
    };
    const Id out = subst(r);
    return neg ? ng(out) : out;
}

// Part 25 (heavy symbolic, scope d): GCD cancellation in
// subexpressions. Bottom-up: children first, then every
// Add/Sub/Mul/Div/PowI/Neg node that still contains a Div or a
// negative PowI is offered to simplifyRatT in cancelOnly mode,
// so simplify(sin((a^2-b^2)/(a-b))) = sin(a+b) and
// simplify(ln((x^2-a^2)/(x-a))) = ln(x+a), nested and multiple
// quotients included, while a quotient with no common factor
// (sin((a^2+c)/(a-b)), sin((a+b)/2)) is left identical -- no
// expandPoly churn inside a function. The equality is exact
// wherever the original is defined (the quotient equals the
// reduced form there; no branch choice is involved), and
// removable singularities extend as at top level (a=b gives
// sin(2a); the printed conditions are those of the reduced
// form). Op::Int subtrees are not entered: cancelling inside
// an integrand could move a singularity the quadrature or
// branch logic relies on. Guards: depth <= 64, at most 128
// cancellation attempts; past them the node is left as is.
template <typename T> inline Id Engine::cancelSubRatT(Id f) {
    std::unordered_map<Id, Id> memo;
    int attempts = 0;
    auto hasDiv = [&](Id root) {
        std::vector<Id> st{root};
        std::unordered_map<Id, char> seen;
        while (!st.empty()) {
            const Id j = st.back();
            st.pop_back();
            if (j >= t.size() || seen.count(j)) continue;
            seen[j] = 1;
            const Node nd = t[j];
            if (nd.op == Op::Div || (nd.op == Op::PowI && nd.n < 0))
                return true;
            if (nd.op == Op::Const || nd.op == Op::Var ||
                nd.op == Op::VarY || nd.op == Op::VarYp ||
                nd.op == Op::VarZ || nd.op == Op::VarU ||
                nd.op == Op::Param || nd.op == Op::Int)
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
    std::function<Id(Id, int)> go = [&](Id i, int depth) -> Id {
        if (auto it = memo.find(i); it != memo.end()) return it->second;
        const Node nd = t[i];
        Id r = i;
        if (depth <= 64) {
            switch (nd.op) {
                case Op::Const: case Op::Var: case Op::VarY:
                case Op::VarYp: case Op::VarZ: case Op::VarU:
                case Op::Param: case Op::Int:
                    break;  // leaf, or integrand subtree: untouched
                case Op::Neg: {
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = ng(a);
                    break;
                }
                case Op::PowI: {
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = ipw(a, nd.n);
                    break;
                }
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min: {
                    const Id a = go(nd.a, depth + 1);
                    const Id b = go(nd.b, depth + 1);
                    if (a != nd.a || b != nd.b) {
                        if (nd.op == Op::Add) r = add(a, b);
                        else if (nd.op == Op::Sub) r = sub(a, b);
                        else if (nd.op == Op::Mul) r = mul(a, b);
                        else if (nd.op == Op::Div) r = dv(a, b);
                        else if (nd.op == Op::Pow) r = pw(a, b);
                        else r = mk(nd.op, a, b);
                    }
                    break;
                }
                default: {  // unary function
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = mk(nd.op, a);
                    break;
                }
            }
            // depth > 0: the root is the whole-expression pass's
            // job (its expandPoly fallback and term order are
            // the established top-level behaviour).
            if (depth > 0 &&
                (nd.op == Op::Add || nd.op == Op::Sub ||
                 nd.op == Op::Mul || nd.op == Op::Div ||
                 nd.op == Op::PowI || nd.op == Op::Neg) &&
                attempts < 128 && hasDiv(r)) {
                ++attempts;
                const Id c = simplifyRatT<T>(r, true);
                if (c != r) r = c;
            }
        }
        memo[i] = r;
        return r;
    };
    return go(f, 0);
}
// Round 708 (heavy algebraic core, part 50): parity identities
// inside simplify(). simplify(sin(-a)) and simplify(cos(-a))
// came back unchanged (likewise tan/sinh/tanh/asin/atan/asinh/
// atanh/erf/cbrt and cosh; abs(-a) already folded), so
// sin(-a)+sin(a) did not collect either. Bottom-up over the
// simplify argument, mirroring pythagSimplify: when the
// argument of an odd function (sin, tan, sinh, tanh, asin,
// atan, asinh, atanh, erf, cbrt) is a sum whose every term is
// negated -- -a, -(a+b), -a-b, -2*a, -a/2 -- the sign moves
// outside, f(-u) = -f(u); for the even cos/cosh it drops,
// f(-u) = f(u). A mixed-sign argument (sin(b-a), sin(-a+b))
// keeps its exact previous form, as do exp/ln/acos/sqrt (no
// parity identity, or a branch condition would be owed).
// The identities hold on the whole domain of each function,
// so no condition is owed beyond the one already printed for
// the argument (asin(-a) keeps -1 <= a <= 1, restated on a).
// Only the whole-expression simplify path calls this (never
// cancelOnly, never simplifyTree), so integration dispatch
// and antiderivatives are untouched. Int/Pw/special payload
// subtrees are not entered. Guard: depth <= 64, at most 512
// flattened terms scanned per argument.
inline Id Engine::paritySimplify(Id f) {
    std::unordered_map<Id, Id> memo;
    // Positive counterpart of a negated term body, or NIL when
    // the body is not visibly negated: Neg(u), a product with
    // exactly one negative constant factor, or a quotient with
    // a negated side.
    std::function<Id(Id)> posTerm = [&](Id i) -> Id {
        const Node nd = t[i];
        if (nd.op == Op::Neg) return nd.a;
        if (nd.op == Op::Const)
            return nd.v < 0.0L ? cst(-nd.v) : NIL;
        if (nd.op == Op::Div) {
            const Id na = posTerm(nd.a);
            if (na != NIL) return dv(na, nd.b);
            const Id nb = posTerm(nd.b);
            if (nb != NIL) return dv(nd.a, nb);
            return NIL;
        }
        if (nd.op != Op::Mul) return NIL;
        std::vector<Id> facs;
        std::function<void(Id)> flat = [&](Id j) {
            if (t[j].op == Op::Mul) { flat(t[j].a); flat(t[j].b); }
            else facs.push_back(j);
        };
        flat(i);
        int negAt = -1;
        for (size_t k = 0; k < facs.size(); ++k) {
            const Id g = facs[k];
            if (t[g].op == Op::Neg ||
                (t[g].op == Op::Const && t[g].v < 0.0L)) {
                if (negAt >= 0) return NIL;  // two signs: positive
                negAt = static_cast<int>(k);
            }
        }
        if (negAt < 0) return NIL;
        Id r = NIL;
        for (size_t k = 0; k < facs.size(); ++k) {
            Id g = facs[k];
            if (static_cast<int>(k) == negAt) {
                g = t[g].op == Op::Neg ? t[g].a : cst(-t[g].v);
                if (t[g].op == Op::Const && t[g].v == 1.0L)
                    continue;  // coefficient -1 drops out
            }
            r = r == NIL ? g : mul(r, g);
        }
        return r == NIL ? cst(1.0L) : r;
    };
    // Positive counterpart of an all-negated sum, else NIL.
    std::function<Id(Id)> posSum = [&](Id i) -> Id {
        struct T { int sign; Id body; };
        std::vector<T> terms;
        std::function<void(Id, int)> flat = [&](Id j, int sign) {
            const Node nd = t[j];
            if (nd.op == Op::Add) { flat(nd.a, sign); flat(nd.b, sign); }
            else if (nd.op == Op::Sub) {
                flat(nd.a, sign); flat(nd.b, -sign);
            } else if (nd.op == Op::Neg) flat(nd.a, -sign);
            else terms.push_back({sign, j});
        };
        flat(i, 1);
        if (terms.empty() || terms.size() > 512) return NIL;
        Id r = NIL;
        for (const T& tm : terms) {
            Id body = tm.body;
            if (tm.sign > 0) {
                body = posTerm(body);
                if (body == NIL) return NIL;  // a positive term
            }
            r = r == NIL ? body : add(r, body);
        }
        return r;
    };
    auto parity = [](Op op) -> int {  // -1 odd, +1 even, 0 none
        switch (op) {
            case Op::Sin: case Op::Tan: case Op::Sinh:
            case Op::Tanh: case Op::Asin: case Op::Atan:
            case Op::Asinh: case Op::Atanh: case Op::Erf:
            case Op::Cbrt:
                return -1;
            case Op::Cos: case Op::Cosh:
                return 1;
            default:
                return 0;
        }
    };
    std::function<Id(Id, int)> go = [&](Id i, int depth) -> Id {
        if (auto it = memo.find(i); it != memo.end()) return it->second;
        const Node nd = t[i];
        Id r = i;
        if (depth <= 64) {
            switch (nd.op) {
                case Op::Const: case Op::Var: case Op::VarY:
                case Op::VarYp: case Op::VarZ: case Op::VarU:
                case Op::Param: case Op::Int: case Op::Pw:
                case Op::Hyp2F1: case Op::CDilog: case Op::AppellF1:
                case Op::CGammaInc: case Op::SHyp2F1: case Op::SCHyp2F1:
                case Op::Dirac: case Op::SBessel: case Op::SHyp1F1:
                    break;  // leaf or payload subtree: untouched
                case Op::Neg: {
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a)
                        r = t[a].op == Op::Neg ? t[a].a : ng(a);
                    break;
                }
                case Op::PowI: {
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = ipw(a, nd.n);
                    break;
                }
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min: {
                    const Id a = go(nd.a, depth + 1);
                    const Id b = go(nd.b, depth + 1);
                    if (a != nd.a || b != nd.b) {
                        if (nd.op == Op::Add) r = add(a, b);
                        else if (nd.op == Op::Sub) r = sub(a, b);
                        else if (nd.op == Op::Mul) r = mul(a, b);
                        else if (nd.op == Op::Div) r = dv(a, b);
                        else if (nd.op == Op::Pow) r = pw(a, b);
                        else r = mk(nd.op, a, b);
                    }
                    break;
                }
                default: {  // unary function
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = mk(nd.op, a);
                    const int par = parity(nd.op);
                    if (par != 0) {
                        const Id pos = posSum(t[r].a);
                        if (pos != NIL) {
                            r = mk(nd.op, pos);
                            if (par < 0) r = ng(r);
                        }
                    }
                    break;
                }
            }
        }
        memo[i] = r;
        return r;
    };
    return go(f, 0);
}
// Round 712 (heavy algebraic core, part 54): inverse-function
// pairs inside simplify(). simplify(exp(ln(a))),
// simplify(sqrt(a)^2), simplify(cbrt(a)^3),
// simplify(sin(asin(a))) and their kin all came back unchanged
// (ln(exp(u)), sqrt(u^2) and cbrt(u^3) already folded in
// simplifyTree), so exp(ln(a))-a did not collect either.
// Bottom-up over the simplify argument, mirroring
// paritySimplify: an outer function applied to its inverse
// collapses to the inner argument -- exp(ln(u)), log1p(expm1(u))
// and expm1(log1p(u)); sin(asin(u)), cos(acos(u)), tan(atan(u));
// sinh(asinh(u)), cosh(acosh(u)), tanh(atanh(u)) and the
// everywhere-defined reverses asinh(sinh(u)), atanh(tanh(u));
// sqrt(u)^2, cbrt(u)^3 and (u^(1/2))^2 (PowI or constant Pow).
// acosh(cosh(u)) = |u|, the one pair whose result is not u
// itself. Domain/branch: every identity holds (real) wherever
// the original is defined -- u > 0 for exp(ln(u)), u >= 0 for
// sqrt(u)^2, |u| <= 1 for sin(asin(u))/cos(acos(u)), u >= 1 for
// cosh(acosh(u)), |u| < 1 for tanh(atanh(u)), u > -1 for
// expm1(log1p(u)); tan(atan(u)), cbrt(u)^3, asinh(sinh(u)),
// atanh(tanh(u)) and log1p(expm1(u)) hold for every real u.
// Like the rational routes (simplify((a^2-1)/(a-1)) = a+1,
// simplify(a/a) = 1), simplify() extends the result over the
// removable domain points instead of restating the condition,
// matching the giants (SymPy/Mathematica collapse the same
// pairs). The non-identities asin(sin(u)), acos(cos(u)) and
// atan(tan(u)) keep their exact previous form, as do scaled
// shapes such as exp(2*ln(u)) (declared debt). Only the
// whole-expression simplify path calls this (never cancelOnly,
// never simplifyTree), so integration dispatch and
// antiderivatives are untouched. Int/Pw/special payload
// subtrees are not entered. Guard: depth <= 64.
inline Id Engine::inverseSimplify(Id f) {
    std::unordered_map<Id, Id> memo;
    // Inner op whose application `outer` undoes, or Op::Const
    // (no pair) -- Const is never a unary function node here.
    auto inverseOf = [](Op outer) -> Op {
        switch (outer) {
            case Op::Exp: return Op::Ln;
            case Op::Ln: return Op::Exp;
            case Op::Log1p: return Op::Expm1;
            case Op::Expm1: return Op::Log1p;
            case Op::Sin: return Op::Asin;
            case Op::Cos: return Op::Acos;
            case Op::Tan: return Op::Atan;
            case Op::Sinh: return Op::Asinh;
            case Op::Cosh: return Op::Acosh;
            case Op::Tanh: return Op::Atanh;
            case Op::Asinh: return Op::Sinh;
            case Op::Atanh: return Op::Tanh;
            default: return Op::Const;
        }
    };
    // Round 713 (heavy algebraic core, part 55): scaled exp/ln
    // shapes, the debt declared in round 712. exp(2*ln(a)),
    // exp(-ln(a)), exp(ln(a)/2), exp(ln(a)+ln(b)), exp(ln(a)+b),
    // ln(a^3), ln(sqrt(a)) and (exp(a))^0.5 all came back
    // unchanged. scaledLn reads k*ln(u) in its parser shapes
    // (ln(u), -ln(u), c*ln(u), ln(u)*c, ln(u)/c, nested scalings)
    // with a finite constant k; exp(k*ln(u)) = u^k wherever the
    // original is defined (u > 0). A sum inside exp() splits off
    // its scaled-ln terms as factors: exp(ln(a)+ln(b)) = a*b,
    // exp(ln(a)+b) = a*exp(b), exp(b-ln(a)) = exp(b)*a^-1 --
    // safe because each ln term already forces its argument
    // positive. The reverse split ln(a*b) is NOT done (sign of
    // a and b is unknown there). ln(u^n) for odd integer n is
    // n*ln(u) (u^n > 0 forces u > 0; even n already folds to
    // n*ln(abs(u)) in simplifyTree and is left alone), and
    // ln(sqrt(u)) / ln(cbrt(u)) are (1/2)*ln(u) / (1/3)*ln(u)
    // on their domains. ln(u^k) for non-integer constant k was
    // declared debt here (rational powers of a negative base
    // are real: ln(a^(2/3)) at a = -8 is ln(4), while
    // (2/3)*ln(a) is NaN); round 714 folds it with the sign
    // guard below.
    // (exp(u))^k for non-integer constant k is
    // exp(k*u) (integer k already folds, round 711); sqrt(exp(u))
    // already folded elsewhere. Same domain philosophy as
    // round 712: equality wherever the original is defined,
    // extension over removable points, no condition restated.
    std::function<bool(Id, long double&, Id&, int)> scaledLn =
        [&](Id i, long double& k, Id& u, int depth) -> bool {
        if (depth > 8) return false;
        const Node nd = t[i];
        if (nd.op == Op::Ln) { k = 1.0L; u = nd.a; return true; }
        if (nd.op == Op::Neg && scaledLn(nd.a, k, u, depth + 1)) {
            k = -k; return true;
        }
        if (nd.op == Op::Mul) {
            if (t[nd.a].op == Op::Const &&
                scaledLn(nd.b, k, u, depth + 1)) {
                k *= t[nd.a].v; return std::isfinite((double)k);
            }
            if (t[nd.b].op == Op::Const &&
                scaledLn(nd.a, k, u, depth + 1)) {
                k *= t[nd.b].v; return std::isfinite((double)k);
            }
        }
        if (nd.op == Op::Div && t[nd.b].op == Op::Const &&
            t[nd.b].v != 0.0L && scaledLn(nd.a, k, u, depth + 1)) {
            k /= t[nd.b].v; return std::isfinite((double)k);
        }
        return false;
    };
    // u^k for constant k (integer k via pw's PowI route).
    auto constPow = [&](Id u, long double k) -> Id {
        return pw(u, cst(k));
    };
    // exp(sum): split scaled-ln terms off as factors, else NIL.
    std::function<Id(Id)> expSum = [&](Id arg) -> Id {
        std::vector<std::pair<int, Id>> terms;  // sign, term
        std::function<void(Id, int)> flat = [&](Id i, int sign) {
            if (t[i].op == Op::Add) {
                flat(t[i].a, sign); flat(t[i].b, sign);
            } else if (t[i].op == Op::Sub) {
                flat(t[i].a, sign); flat(t[i].b, -sign);
            } else terms.push_back({sign, i});
        };
        flat(arg, 1);
        if (terms.size() < 2) return NIL;
        Id factor = NIL, rest = NIL;
        bool anyLn = false;
        for (auto& [sign, term] : terms) {
            long double k; Id u;
            if (scaledLn(term, k, u, 0)) {
                anyLn = true;
                const Id f = constPow(u, sign * k);
                factor = factor == NIL ? f : mul(factor, f);
            } else {
                const Id s = sign > 0 ? term : ng(term);
                rest = rest == NIL ? s : add(rest, s);
            }
        }
        if (!anyLn) return NIL;
        if (rest == NIL) return factor;
        return mul(factor, mk(Op::Exp, rest));
    };
    // ln(power) shapes above, else NIL.
    auto lnPower = [&](Id arg) -> Id {
        const Node nd = t[arg];
        if (nd.op == Op::Sqrt)
            return mul(cst(0.5L), mk(Op::Ln, nd.a));
        if (nd.op == Op::Cbrt)
            return dv(mk(Op::Ln, nd.a), cst(3.0L));
        long double k; Id u;
        if (nd.op == Op::PowI) { k = nd.n; u = nd.a; }
        else if (nd.op == Op::Pow && t[nd.b].op == Op::Const) {
            k = t[nd.b].v; u = nd.a;
        } else return NIL;
        if (!std::isfinite((double)k) || k == 0.0L) return NIL;
        if (k == std::floor(k)) {
            if (std::fabs(k) > 9.0e18L) return NIL;
            if ((long long)k % 2 == 0) return NIL;  // even: old route
            return mul(cst(k), mk(Op::Ln, u));
        }
        // Round 714 (heavy algebraic core, part 56): ln(u^k) for
        // non-integer constant k, the debt declared in round
        // 713. The evaluator's real_pow (engine.hpp) gives a
        // negative base a real value exactly when k matches
        // p/q with q odd in 3..31 to 1e-12, with sign (-1)^p;
        // every other non-integer k is NaN on a negative base.
        // Mirror that test here: p even (ln(a^(2/3)) at a = -8
        // is ln(4)) folds to k*ln(abs(u)), valid for u != 0;
        // p odd, and every k with no odd-q match (0.5, 1.5,
        // 0.1, 0.6666667), is defined only for u > 0 where the
        // ln is, so it folds to k*ln(u). A detected p/q prints
        // as the exact fraction (2/3*ln(abs(a)), not the
        // decimal the parser folded 2/3 into). |k| is capped
        // so p stays a small integer.
        if (std::fabs(k) > 1.0e6L) return NIL;
        for (int q = 3; q <= 31; q += 2) {
            const long double pd = std::round(k * q);
            if (pd == 0.0L) continue;
            const long long p = static_cast<long long>(pd);
            if (std::fabs(k - static_cast<long double>(p) / q) >
                1e-12L)
                continue;
            const Id ln = (p % 2 == 0)
                ? mk(Op::Ln, mk(Op::Abs, u)) : mk(Op::Ln, u);
            return dv(mul(cst(static_cast<long double>(p)), ln),
                      cst(static_cast<long double>(q)));
        }
        return mul(cst(k), mk(Op::Ln, u));
    };
    // sqrt(u)^2 / cbrt(u)^3 / (u^(1/2))^2 collapse to u, else NIL.
    auto rootPower = [&](Id base, long double n) -> Id {
        if (n == 2.0L && t[base].op == Op::Sqrt) return t[base].a;
        if (n == 3.0L && t[base].op == Op::Cbrt) return t[base].a;
        if (n == 2.0L && t[base].op == Op::Pow &&
            t[t[base].b].op == Op::Const && t[t[base].b].v == 0.5L)
            return t[base].a;
        return NIL;
    };
    std::function<Id(Id, int)> go = [&](Id i, int depth) -> Id {
        if (auto it = memo.find(i); it != memo.end()) return it->second;
        const Node nd = t[i];
        Id r = i;
        if (depth <= 64) {
            switch (nd.op) {
                case Op::Const: case Op::Var: case Op::VarY:
                case Op::VarYp: case Op::VarZ: case Op::VarU:
                case Op::Param: case Op::Int: case Op::Pw:
                case Op::Hyp2F1: case Op::CDilog: case Op::AppellF1:
                case Op::CGammaInc: case Op::SHyp2F1: case Op::SCHyp2F1:
                case Op::Dirac: case Op::SBessel: case Op::SHyp1F1:
                    break;  // leaf or payload subtree: untouched
                case Op::Neg: {
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a)
                        r = t[a].op == Op::Neg ? t[a].a : ng(a);
                    break;
                }
                case Op::PowI: {
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = ipw(a, nd.n);
                    const Id u = rootPower(a, nd.n);
                    if (u != NIL) r = u;
                    break;
                }
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min: {
                    const Id a = go(nd.a, depth + 1);
                    const Id b = go(nd.b, depth + 1);
                    if (a != nd.a || b != nd.b) {
                        if (nd.op == Op::Add) r = add(a, b);
                        else if (nd.op == Op::Sub) r = sub(a, b);
                        else if (nd.op == Op::Mul) r = mul(a, b);
                        else if (nd.op == Op::Div) r = dv(a, b);
                        else if (nd.op == Op::Pow) r = pw(a, b);
                        else r = mk(nd.op, a, b);
                    }
                    if (nd.op == Op::Pow && t[b].op == Op::Const) {
                        const Id u = rootPower(a, t[b].v);
                        if (u != NIL) r = u;
                        // Round 713: (exp(u))^k = exp(k*u),
                        // non-integer constant k only.
                        else if (t[a].op == Op::Exp &&
                                 std::isfinite((double)t[b].v) &&
                                 t[b].v != std::floor(t[b].v))
                            r = mk(Op::Exp, mul(cst(t[b].v), t[a].a));
                    }
                    break;
                }
                default: {  // unary function
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = mk(nd.op, a);
                    if (nd.op == Op::Acosh && t[a].op == Op::Cosh)
                        r = mk(Op::Abs, t[a].a);  // acosh(cosh(u)) = |u|
                    else {
                        const Op inv = inverseOf(nd.op);
                        if (inv != Op::Const && t[a].op == inv)
                            r = t[a].a;
                        else if (nd.op == Op::Exp) {  // round 713
                            long double k; Id u;
                            if (scaledLn(a, k, u, 0))
                                r = constPow(u, k);
                            else {
                                const Id s = expSum(a);
                                if (s != NIL) r = s;
                            }
                        } else if (nd.op == Op::Ln) {  // round 713
                            const Id s = lnPower(a);
                            if (s != NIL) r = s;
                        }
                    }
                    break;
                }
            }
        }
        memo[i] = r;
        return r;
    };
    return go(f, 0);
}
// Round 1023 (pre-debut robustness): identical-term cancellation
// inside simplify(), before constant folding. Two probed gaps
// shared one root -- no structural pass ever compared whole
// terms: simplify((a+b)^300-(a+b)^300) came back unchanged
// (a multi-term base past exponent 256 busts the polyOf cap, so
// simplifyRat gives up on the whole sum; 3*(a+b)^300+2*(a+b)^300
// and (a+b)^300/(a+b)^300 likewise, the ratio even carrying its
// a+b != 0 condition without becoming 1), and with bound values
// that overflow, or spelled with constants outright --
// simplify(exp(1000)-exp(1000)), simplify((x+1)^10000/(x+1)^10000)
// -- the answer was -nan, because foldConstTree folded
// exp(1000) = inf before anything could cancel. The argument
// reaches simplify() unfolded (round 694), so this pass runs on
// that tree, ahead of exactRadicalConst/foldConstTree: at every
// Add/Sub node the flattened signed terms are split into a
// finite constant coefficient and a rest (only Const factors and
// division by a Const move; parameters stay in the rest; round
// 1032: every finite Const factor of a product chain moves, and
// a quotient splits numerator and denominator alike),
// identical rests merge (round 1034: up to commutative
// reordering of factors/signed terms, Max/Min/Hypot swap and
// Neg placement), and a sum is rebuilt only
// when a non-constant group actually merged or a child changed
// -- otherwise the node is returned untouched, so every form
// the later routes already handled stays byte-identical. A
// Div whose numerator is identical to its denominator becomes
// 1, the convention simplify(a/a) = 1 already used, except a
// zero or non-finite-constant numerator (0/0, inf/inf stay
// honest nan). No residue dropping (unlike leanSum): a merged
// coefficient is exact long double arithmetic on the written
// constants, and a non-finite coefficient makes its term
// ungroupable. Int/Pw/special payload subtrees are not entered,
// mirroring powerSimplify; only the parser simplify() entry
// calls this, so integration dispatch never sees it.
inline Id Engine::identicalTermSimplify(Id f) {
    std::unordered_map<Id, Id> memo;
    struct Term {
        long double coeff;
        Id rest;        // NIL: pure constant term
        bool groupable;
    };
    // A term mentioning a non-finite constant (inf*a, sin(nan))
    // never merges: inf*a - inf*a stays nan, as before.
    std::unordered_map<Id, bool> nfMemo;
    std::function<bool(Id, int)> hasNF = [&](Id i, int depth) -> bool {
        if (auto it = nfMemo.find(i); it != nfMemo.end())
            return it->second;
        const Node nd = t[i];
        bool r = false;
        if (depth <= 280) {
            if (nd.op == Op::Const)
                r = !std::isfinite(nd.v);
            else if (nd.op == Op::Param || nd.op == Op::Var ||
                     nd.op == Op::VarY || nd.op == Op::VarYp ||
                     nd.op == Op::VarZ || nd.op == Op::VarU ||
                     nd.op == Op::Int || nd.op == Op::Pw)
                r = false;
            else if (nd.op == Op::Add || nd.op == Op::Sub ||
                     nd.op == Op::Mul || nd.op == Op::Div ||
                     nd.op == Op::Pow || nd.op == Op::Hypot ||
                     nd.op == Op::Atan2 || nd.op == Op::Max ||
                     nd.op == Op::Min || nd.op == Op::Hyp2F1 ||
                     nd.op == Op::CDilog || nd.op == Op::AppellF1 ||
                     nd.op == Op::CGammaInc || nd.op == Op::SCHyp2F1)
                r = hasNF(nd.a, depth + 1) || hasNF(nd.b, depth + 1);
            else
                r = hasNF(nd.a, depth + 1);
        }
        nfMemo[i] = r;
        return r;
    };
    // Round 1034: commutative equivalence of rests, local to
    // this pass (sameLean stays order-sensitive for its other
    // callers). Written order hid identical terms from the
    // merge: exp(1000)*x - x*exp(1000) folded to inf-inf,
    // a*b - b*a and (a+b)*c - c*(b+a) came back intact at the
    // top level, sin(a+b) - sin(b+a) likewise, and the ratio
    // (a*b)/(b*a) never became 1. Mul factors and Add/Sub
    // signed terms match as multisets, Max/Min/Hypot may swap,
    // Neg placement normalizes by sign parity ((-a)*b, a*(-b)
    // and -(a*b) are one rest), and every other node recurses
    // into its children in written order -- Atan2/Div/Pow never
    // swap, payload subtrees (Int/Pw/special kernels) match
    // only through sameLean. Matching is budgeted so a long
    // chain of near-identical factors cannot blow up the
    // backtracking; past the budget the terms simply do not
    // merge, as before.
    std::function<bool(Id, Id, int, int&)> sameComm =
        [&](Id a, Id b, int depth, int& budget) -> bool {
        if (a == b || sameLean(a, b)) return true;
        if (depth > 96 || budget <= 0) return false;
        --budget;
        auto isSum = [&](Id i) {
            const Node nd = t[i];
            return nd.op == Op::Add || nd.op == Op::Sub ||
                   (nd.op == Op::Neg &&
                    (t[nd.a].op == Op::Add ||
                     t[nd.a].op == Op::Sub));
        };
        // Multiset match under sameComm, with backtracking.
        auto matchAll = [&](const std::vector<Id>& xs,
                            const std::vector<Id>& ys,
                            const std::vector<int>& sx,
                            const std::vector<int>& sy) -> bool {
            if (xs.size() != ys.size()) return false;
            std::vector<bool> used(ys.size(), false);
            std::function<bool(size_t)> go = [&](size_t k) -> bool {
                if (k == xs.size()) return true;
                for (size_t j = 0; j < ys.size(); ++j) {
                    if (used[j] || sx[k] != sy[j]) continue;
                    if (!sameComm(xs[k], ys[j], depth + 1, budget))
                        continue;
                    used[j] = true;
                    if (go(k + 1)) return true;
                    used[j] = false;
                    if (budget <= 0) return false;
                }
                return false;
            };
            return go(0);
        };
        if (isSum(a) || isSum(b)) {
            if (!isSum(a) || !isSum(b)) return false;
            auto flatSum = [&](Id i, std::vector<Id>& terms,
                               std::vector<int>& signs) {
                std::vector<std::pair<Id, int>> st{{i, 1}};
                while (!st.empty()) {
                    const auto [j, s] = st.back();
                    st.pop_back();
                    const Node jd = t[j];
                    if (jd.op == Op::Add) {
                        st.emplace_back(jd.b, s);
                        st.emplace_back(jd.a, s);
                    } else if (jd.op == Op::Sub) {
                        st.emplace_back(jd.b, -s);
                        st.emplace_back(jd.a, s);
                    } else if (jd.op == Op::Neg &&
                               (t[jd.a].op == Op::Add ||
                                t[jd.a].op == Op::Sub)) {
                        st.emplace_back(jd.a, -s);
                    } else if (jd.op == Op::Neg) {
                        terms.push_back(jd.a);
                        signs.push_back(-s);
                    } else {
                        terms.push_back(j);
                        signs.push_back(s);
                    }
                }
            };
            std::vector<Id> ta, tb;
            std::vector<int> sa, sb;
            flatSum(a, ta, sa);
            flatSum(b, tb, sb);
            return matchAll(ta, tb, sa, sb);
        }
        // Sign parity + product factors, Neg placement erased.
        auto flatProd = [&](Id i, std::vector<Id>& facs,
                            int& sign) {
            sign = 1;
            std::vector<Id> st{i};
            while (!st.empty()) {
                const Id j = st.back();
                st.pop_back();
                const Node jd = t[j];
                if (jd.op == Op::Mul) {
                    st.push_back(jd.b);
                    st.push_back(jd.a);
                } else if (jd.op == Op::Neg) {
                    sign = -sign;
                    st.push_back(jd.a);
                } else {
                    facs.push_back(j);
                }
            }
        };
        const bool prodA = t[a].op == Op::Mul || t[a].op == Op::Neg;
        const bool prodB = t[b].op == Op::Mul || t[b].op == Op::Neg;
        if (prodA || prodB) {
            std::vector<Id> fa, fb;
            int sa = 1, sb = 1;
            flatProd(a, fa, sa);
            flatProd(b, fb, sb);
            if (sa != sb) return false;
            if (fa.size() == 1 && fb.size() == 1)
                return sameComm(fa[0], fb[0], depth + 1, budget);
            const std::vector<int> onesA(fa.size(), 1),
                onesB(fb.size(), 1);
            return matchAll(fa, fb, onesA, onesB);
        }
        const Node na = t[a], nb = t[b];
        if (na.op != nb.op || na.n != nb.n || na.v != nb.v)
            return false;
        switch (na.op) {
            case Op::Max: case Op::Min: case Op::Hypot:
                return (sameComm(na.a, nb.a, depth + 1, budget) &&
                        sameComm(na.b, nb.b, depth + 1, budget)) ||
                       (sameComm(na.a, nb.b, depth + 1, budget) &&
                        sameComm(na.b, nb.a, depth + 1, budget));
            case Op::Div: case Op::Pow: case Op::Atan2:
                return sameComm(na.a, nb.a, depth + 1, budget) &&
                       sameComm(na.b, nb.b, depth + 1, budget);
            case Op::Const: case Op::Var: case Op::VarY:
            case Op::VarYp: case Op::VarZ: case Op::VarU:
            case Op::Param: case Op::Int: case Op::Pw:
            case Op::Hyp2F1: case Op::CDilog: case Op::AppellF1:
            case Op::CGammaInc: case Op::SHyp2F1:
            case Op::SCHyp2F1: case Op::Dirac: case Op::SBessel:
            case Op::SHyp1F1:
                return false;  // leaves/payloads: sameLean decided
            default:  // unary function, PowI
                return sameComm(na.a, nb.a, depth + 1, budget);
        }
    };
    // Round 1038: signed equivalence of rests, a = s*b with
    // s = +1 or -1, local to this pass. The commutative match
    // above did not know a sign flip, so abs(a-b)-abs(b-a),
    // (a-b)*(c-d)-(d-c)*(b-a), sin(a-b)+sin(b-a),
    // cos(a-b)-cos(b-a) and (a-b)^2-(b-a)^2 came back intact
    // at the top level and (a-b)/(b-a) never became -1.
    // Sums/products match as multisets carrying the sign,
    // even functions (abs/cos/cosh) erase a flipped argument,
    // odd ones (sin/tan/sinh/tanh/atan/asin/erf/cbrt/...)
    // pass it through, PowI/Pow with an integer exponent
    // follows its parity, Div multiplies the two signs,
    // Hypot is even in each argument and Atan2 odd in the
    // first. Everything else (exp/ln/sqrt/acos/floor,
    // payload subtrees) only matches with s = +1 through
    // identical children. Budgeted like sameComm; past the
    // budget the terms simply do not merge, as before.
    std::function<int(Id, Id, int, int&)> signedEq =
        [&](Id a, Id b, int depth, int& budget) -> int {
        if (a == b || sameLean(a, b)) return 1;
        if (depth > 96 || budget <= 0) return 0;
        --budget;
        auto isSum = [&](Id i) {
            const Node nd = t[i];
            return nd.op == Op::Add || nd.op == Op::Sub ||
                   (nd.op == Op::Neg &&
                    (t[nd.a].op == Op::Add ||
                     t[nd.a].op == Op::Sub));
        };
        if (isSum(a) || isSum(b)) {
            if (!isSum(a) || !isSum(b)) return 0;
            auto flatSum = [&](Id i, std::vector<Id>& terms,
                               std::vector<int>& signs) {
                std::vector<std::pair<Id, int>> st{{i, 1}};
                while (!st.empty()) {
                    const auto [j, s] = st.back();
                    st.pop_back();
                    const Node jd = t[j];
                    if (jd.op == Op::Add) {
                        st.emplace_back(jd.b, s);
                        st.emplace_back(jd.a, s);
                    } else if (jd.op == Op::Sub) {
                        st.emplace_back(jd.b, -s);
                        st.emplace_back(jd.a, s);
                    } else if (jd.op == Op::Neg &&
                               (t[jd.a].op == Op::Add ||
                                t[jd.a].op == Op::Sub)) {
                        st.emplace_back(jd.a, -s);
                    } else if (jd.op == Op::Neg) {
                        terms.push_back(jd.a);
                        signs.push_back(-s);
                    } else {
                        terms.push_back(j);
                        signs.push_back(s);
                    }
                }
            };
            std::vector<Id> ta, tb;
            std::vector<int> sa, sb;
            flatSum(a, ta, sa);
            flatSum(b, tb, sb);
            if (ta.size() != tb.size()) return 0;
            for (int s : {1, -1}) {
                std::vector<bool> used(tb.size(), false);
                std::function<bool(size_t)> go =
                    [&](size_t k) -> bool {
                    if (k == ta.size()) return true;
                    for (size_t j = 0; j < tb.size(); ++j) {
                        if (used[j]) continue;
                        if (signedEq(ta[k], tb[j], depth + 1,
                                     budget) !=
                            sa[k] * s * sb[j])
                            continue;
                        used[j] = true;
                        if (go(k + 1)) return true;
                        used[j] = false;
                        if (budget <= 0) return false;
                    }
                    return false;
                };
                if (go(0)) return s;
                if (budget <= 0) return 0;
            }
            return 0;
        }
        auto flatProd = [&](Id i, std::vector<Id>& facs,
                            int& sign) {
            sign = 1;
            std::vector<Id> st{i};
            while (!st.empty()) {
                const Id j = st.back();
                st.pop_back();
                const Node jd = t[j];
                if (jd.op == Op::Mul) {
                    st.push_back(jd.b);
                    st.push_back(jd.a);
                } else if (jd.op == Op::Neg) {
                    sign = -sign;
                    st.push_back(jd.a);
                } else {
                    facs.push_back(j);
                }
            }
        };
        const bool prodA = t[a].op == Op::Mul || t[a].op == Op::Neg;
        const bool prodB = t[b].op == Op::Mul || t[b].op == Op::Neg;
        if (prodA || prodB) {
            std::vector<Id> fa, fb;
            int sa = 1, sb = 1;
            flatProd(a, fa, sa);
            flatProd(b, fb, sb);
            if (fa.size() != fb.size()) return 0;
            if (fa.size() == 1) {
                const int q = signedEq(fa[0], fb[0],
                                       depth + 1, budget);
                return q == 0 ? 0 : sa * q * sb;
            }
            for (int s : {1, -1}) {
                const int target = sa * s * sb;
                std::vector<bool> used(fb.size(), false);
                std::function<bool(size_t, int)> go =
                    [&](size_t k, int prod) -> bool {
                    if (k == fa.size()) return prod == target;
                    for (size_t j = 0; j < fb.size(); ++j) {
                        if (used[j]) continue;
                        const int q = signedEq(fa[k], fb[j],
                                               depth + 1, budget);
                        if (q == 0) continue;
                        used[j] = true;
                        if (go(k + 1, prod * q)) return true;
                        used[j] = false;
                        if (budget <= 0) return false;
                    }
                    return false;
                };
                if (go(0, 1)) return s;
                if (budget <= 0) return 0;
            }
            return 0;
        }
        const Node na = t[a], nb = t[b];
        if (na.op == Op::Const && nb.op == Op::Const)
            return na.v != 0.0L && na.v == -nb.v ? -1 : 0;
        if (na.op != nb.op || na.n != nb.n) return 0;
        switch (na.op) {
            case Op::Cos: case Op::Cosh: case Op::Abs:
                return signedEq(na.a, nb.a, depth + 1, budget)
                           ? 1 : 0;
            case Op::Sin: case Op::Tan: case Op::Sinh:
            case Op::Tanh: case Op::Atan: case Op::Asin:
            case Op::Erf: case Op::Erfi: case Op::Cbrt:
            case Op::Si: case Op::FresnelC: case Op::FresnelS:
            case Op::Asinh: case Op::Atanh:
                return signedEq(na.a, nb.a, depth + 1, budget);
            case Op::PowI: {
                const int q = signedEq(na.a, nb.a,
                                       depth + 1, budget);
                if (q == 0) return 0;
                return na.n % 2 == 0 ? 1 : q;
            }
            case Op::Pow: {
                const int qe = signedEq(na.b, nb.b,
                                        depth + 1, budget);
                if (qe != 1) return 0;
                const int q = signedEq(na.a, nb.a,
                                       depth + 1, budget);
                if (q == 1) return 1;
                if (q == 0) return 0;
                const Node eb = t[na.b];
                const long double ev =
                    eb.op == Op::Const ? eb.v
                    : eb.op == Op::Neg &&
                              t[eb.a].op == Op::Const
                          ? -t[eb.a].v
                          : std::numeric_limits<long double>::
                                quiet_NaN();
                if (!std::isfinite(ev) ||
                    ev != std::floor(ev) ||
                    std::fabs(ev) > 1000000.0L)
                    return 0;
                return static_cast<long long>(ev) % 2 == 0
                           ? 1 : -1;
            }
            case Op::Div: {
                const int qn = signedEq(na.a, nb.a,
                                        depth + 1, budget);
                const int qd = signedEq(na.b, nb.b,
                                        depth + 1, budget);
                return qn == 0 || qd == 0 ? 0 : qn * qd;
            }
            case Op::Hypot:
                return (signedEq(na.a, nb.a, depth + 1, budget) &&
                        signedEq(na.b, nb.b, depth + 1, budget)) ||
                       (signedEq(na.a, nb.b, depth + 1, budget) &&
                        signedEq(na.b, nb.a, depth + 1, budget))
                           ? 1 : 0;
            case Op::Max: case Op::Min:
                return (signedEq(na.a, nb.a, depth + 1, budget) == 1 &&
                        signedEq(na.b, nb.b, depth + 1, budget) == 1) ||
                       (signedEq(na.a, nb.b, depth + 1, budget) == 1 &&
                        signedEq(na.b, nb.a, depth + 1, budget) == 1)
                           ? 1 : 0;
            case Op::Atan2: {
                const int qa = signedEq(na.a, nb.a,
                                        depth + 1, budget);
                const int qb = signedEq(na.b, nb.b,
                                        depth + 1, budget);
                return qb == 1 ? qa : 0;
            }
            case Op::Var: case Op::VarY: case Op::VarYp:
            case Op::VarZ: case Op::VarU: case Op::Param:
            case Op::Int: case Op::Pw: case Op::Hyp2F1:
            case Op::CDilog: case Op::AppellF1:
            case Op::CGammaInc: case Op::SHyp2F1:
            case Op::SCHyp2F1: case Op::Dirac: case Op::SBessel:
            case Op::SHyp1F1:
                return 0;  // leaves/payloads: sameLean decided
            default:  // other unary: identical child only
                if (na.v != nb.v) return 0;
                return signedEq(na.a, nb.a, depth + 1, budget) == 1
                           ? 1 : 0;
        }
    };
    // s != 0 with a = s*b; the commutative match keeps its
    // exact old +1 paths, signedEq adds the sign flip.
    auto signedRest = [&](Id a, Id b) {
        int budget = 4096;
        if (sameComm(a, b, 0, budget)) return 1;
        budget = 4096;
        return signedEq(a, b, 0, budget);
    };
    // Split a signed term into coefficient x rest.
    std::function<Term(Id, long double, int)> split =
        [&](Id i, long double sign, int depth) -> Term {
        const Node nd = t[i];
        if (depth <= 32) {
            if (nd.op == Op::Const && std::isfinite(nd.v))
                return {sign * nd.v, NIL, true};
            if (nd.op == Op::Neg) {
                const Term e = split(nd.a, -sign, depth + 1);
                if (e.groupable) return e;
                return {sign, i, false};
            }
            if (nd.op == Op::Mul) {
                // Round 1032: flatten the whole product chain and
                // pull out every finite constant factor, wherever
                // it sits -- 3*exp(1000)*x hid its coefficient
                // inside ((3*exp(1000))*x), so the term never
                // merged with 2*exp(1000)*x and the sum folded
                // to inf-inf. The rest keeps the remaining
                // factors in written order; a non-finite constant
                // factor stays in the rest and hasNF below keeps
                // the term ungroupable (inf*a - inf*a is honest).
                std::vector<Id> facs;
                std::function<void(Id, int)> flat =
                    [&](Id j, int d) {
                    if (d <= 64 && t[j].op == Op::Mul) {
                        flat(t[j].a, d + 1);
                        flat(t[j].b, d + 1);
                    } else {
                        facs.push_back(j);
                    }
                };
                flat(i, 0);
                long double coeff = sign;
                std::vector<Id> restFacs;
                bool pulled = false;
                for (Id fc : facs) {
                    if (t[fc].op == Op::Const &&
                        std::isfinite(t[fc].v)) {
                        coeff *= t[fc].v;
                        pulled = true;
                    } else if (t[fc].op == Op::Neg &&
                               t[t[fc].a].op == Op::Const &&
                               std::isfinite(t[t[fc].a].v)) {
                        // -3*a*x parses with Neg(3) as a factor.
                        coeff *= -t[t[fc].a].v;
                        pulled = true;
                    } else if (t[fc].op == Op::Neg) {
                        coeff = -coeff;
                        restFacs.push_back(t[fc].a);
                        pulled = true;
                    } else {
                        restFacs.push_back(fc);
                    }
                }
                if (!pulled) return {sign, i, !hasNF(i, 0)};
                if (!std::isfinite(coeff))
                    return {sign, i, !hasNF(i, 0)};
                if (restFacs.empty())
                    return {coeff, NIL, true};
                Id rest = restFacs[0];
                for (size_t k = 1; k < restFacs.size(); ++k)
                    rest = mk(Op::Mul, rest, restFacs[k]);
                return {coeff, rest, !hasNF(rest, 0)};
            }
            if (nd.op == Op::Div) {
                // Round 1032: coefficient of numerator over
                // coefficient of denominator, rest over rest --
                // 3*a/b, 3/a and a/(3*b) merge like 3*(a/b) did.
                const Term num = split(nd.a, sign, depth + 1);
                if (!num.groupable ||
                    !std::isfinite(num.coeff))
                    return {sign, i, !hasNF(i, 0)};
                const Term den = split(nd.b, 1.0L, depth + 1);
                if (!den.groupable ||
                    !std::isfinite(den.coeff) ||
                    den.coeff == 0.0L)
                    return {sign, i, !hasNF(i, 0)};
                const long double coeff =
                    num.coeff / den.coeff;
                if (!std::isfinite(coeff))
                    return {sign, i, !hasNF(i, 0)};
                if (num.rest == NIL && den.rest == NIL)
                    return {coeff, NIL, true};
                if (den.rest == NIL)
                    return {coeff, num.rest,
                            !hasNF(num.rest, 0)};
                const Id rest = mk(Op::Div,
                                   num.rest == NIL
                                       ? cst(1)
                                       : num.rest,
                                   den.rest);
                return {coeff, rest, !hasNF(rest, 0)};
            }
        }
        return {sign, i, !hasNF(i, 0)};
    };

    // Round 1036 (pre-debut robustness): constant exponential /
    // power compositions that overflow or underflow only in an
    // intermediate -- exp(1000)*exp(-1000), exp(1000)/exp(999)
    // and 2^10000/2^9999 folded to inf/inf = -nan, log(exp(1000))
    // to inf (true 1000), sqrt(exp(1000)) to inf (e^500 is
    // finite), likewise simplify/int/d/limit and a bound
    // parameter (exp(a)*exp(-a) at a=1000). The rewrites below
    // fire only when every exponent/base is a finite numeric
    // constant (bound parameter included) AND an intermediate
    // exp/pow is non-finite or zero in double, so ordinary and
    // symbolic forms stay byte-identical: exp factors in a
    // product/quotient chain merge into exp(sum/difference),
    // same-base (c>0) power factors into c^(sum/difference),
    // ln(exp(u)) = u, ln(c^p) = p*ln(c), sqrt(exp(u)) =
    // exp(u/2), sqrt(c^p) = c^(p/2), exp(u)^k = exp(u*k) and
    // (c^p)^k = c^(p*k). Negative bases stay untouched
    // ((-2)^10000/(-2)^9999 keeps its honest -nan).
    std::function<bool(Id, long double&, int)> constVal =
        [&](Id i, long double& v, int depth) -> bool {
        if (depth > 32) return false;
        const Node nd = t[i];
        long double x, y;
        switch (nd.op) {
            case Op::Const:
                if (!std::isfinite(nd.v)) return false;
                v = nd.v; return true;
            case Op::Param:
                if (nd.n < 0 ||
                    static_cast<size_t>(nd.n) >= paramVals.size())
                    return false;
                v = paramVals[static_cast<size_t>(nd.n)];
                return std::isfinite(v);
            case Op::Neg:
                if (!constVal(nd.a, x, depth + 1)) return false;
                v = -x; return true;
            case Op::Add: case Op::Sub: case Op::Mul:
            case Op::Div: {
                if (!constVal(nd.a, x, depth + 1) ||
                    !constVal(nd.b, y, depth + 1))
                    return false;
                if (nd.op == Op::Add) v = x + y;
                else if (nd.op == Op::Sub) v = x - y;
                else if (nd.op == Op::Mul) v = x * y;
                else {
                    if (y == 0.0L) return false;
                    v = x / y;
                }
                return std::isfinite(v);
            }
            case Op::PowI:
                if (!constVal(nd.a, x, depth + 1)) return false;
                v = std::pow(x, static_cast<long double>(nd.n));
                return std::isfinite(v);
            case Op::Pow:
                if (!constVal(nd.a, x, depth + 1) ||
                    !constVal(nd.b, y, depth + 1) || x < 0.0L)
                    return false;
                v = std::pow(x, y);
                return std::isfinite(v);
            case Op::Exp: case Op::Ln: case Op::Sqrt:
            case Op::Abs: {
                if (!constVal(nd.a, x, depth + 1)) return false;
                if (nd.op == Op::Exp) v = std::exp(x);
                else if (nd.op == Op::Ln) {
                    if (x <= 0.0L) return false;
                    v = std::log(x);
                } else if (nd.op == Op::Sqrt) {
                    if (x < 0.0L) return false;
                    v = std::sqrt(x);
                } else v = std::fabs(x);
                return std::isfinite(v);
            }
            default: return false;
        }
    };
    auto expArg = [&](Id i, long double& u) {
        return t[i].op == Op::Exp && constVal(t[i].a, u, 0);
    };
    auto powParts = [&](Id i, long double& c, long double& p) {
        if (t[i].op == Op::Pow)
            return constVal(t[i].a, c, 0) &&
                   constVal(t[i].b, p, 0) && c > 0.0L;
        if (t[i].op == Op::PowI) {
            p = static_cast<long double>(t[i].n);
            return constVal(t[i].a, c, 0) && c > 0.0L;
        }
        return false;
    };
    auto badExp = [](long double u) {
        const double e = std::exp(static_cast<double>(u));
        return !std::isfinite(e) || e == 0.0;
    };
    auto badPow = [](long double c, long double p) {
        const double r = std::pow(static_cast<double>(c),
                                  static_cast<double>(p));
        return !std::isfinite(r) || r == 0.0;
    };
    // Round 1041 (pre-debut robustness): constant hyperbolic /
    // logistic compositions that overflow only in an
    // intermediate -- cosh(1000)-sinh(1000), sinh(1000)/
    // cosh(1000), cosh(1000)^2-sinh(1000)^2 and exp(1000)/
    // (exp(1000)+1) folded to -nan, log(cosh(1000)),
    // asinh(exp(1000)), sqrt(cosh(1000)) and atanh(tanh(1000))
    // to inf (all true values finite), likewise simplify/
    // int/d and a bound parameter (a=1000). Same discipline
    // as round 1036: rewrites fire only for a finite numeric
    // constant argument (bound parameter included) AND a
    // non-finite intermediate in double (atanh(tanh(u)): tanh
    // rounded to +-1), so ordinary and symbolic forms stay
    // byte-identical and honest nan/inf (log(sinh(-1000)),
    // cosh(-1000)-sinh(-1000)=e^1000) is untouched.
    auto hypArg = [&](Id i, Op op, long double& u) {
        return t[i].op == op && constVal(t[i].a, u, 0);
    };
    auto badHyp = [](long double u) {
        return !std::isfinite(
            std::cosh(static_cast<double>(u)));
    };
    auto cstFinite = [&](long double v) -> Id {
        if (!std::isfinite(v) ||
            std::fabs(v) >
                std::numeric_limits<double>::max())
            return NIL;
        return cst(v);
    };
    // Round 1043: q*exp(s) as a constant when the exp
    // intermediate is out of double range but the scaled
    // result is inside it (exp(1000)*1e-300, 1e308/exp(1000),
    // gamma(172)/gamma(171) once gamma returns exp(lgamma));
    // NIL when the result itself over/underflows double, so
    // honest inf/0 forms stay untouched.
    auto expScaled = [&](long double q, long double s) -> Id {
        if (q == 0.0L || !std::isfinite(q) ||
            !std::isfinite(s))
            return NIL;
        const long double tot = s + std::log(std::fabs(q));
        if (tot > std::log(std::numeric_limits<double>::max()) ||
            tot < std::log(
                      std::numeric_limits<double>::denorm_min()))
            return NIL;
        return cstFinite(std::copysign(std::exp(tot), q));
    };
    auto flatFactors = [](Id i, std::vector<Id>& facs,
                          const std::vector<Node>& tt) {
        std::vector<Id> st{i};
        std::vector<Id> rev;
        while (!st.empty()) {
            const Id j = st.back(); st.pop_back();
            if (tt[j].op == Op::Mul) {
                st.push_back(tt[j].b);
                st.push_back(tt[j].a);
            } else rev.push_back(j);
        }
        facs.insert(facs.end(), rev.begin(), rev.end());
    };
    auto rebuildProd = [&](const std::vector<Id>& facs) {
        Id acc = facs.empty() ? cst(1) : facs[0];
        for (size_t k = 1; k < facs.size(); ++k)
            acc = mul(acc, facs[k]);
        return acc;
    };
    std::function<Id(Id, int)> go = [&](Id i, int depth) -> Id {
        if (auto it = memo.find(i); it != memo.end())
            return it->second;
        const Node nd = t[i];
        Id r = i;
        if (depth <= 280) {
            switch (nd.op) {
                case Op::Const: case Op::Var: case Op::VarY:
                case Op::VarYp: case Op::VarZ: case Op::VarU:
                case Op::Param: case Op::Int: case Op::Pw:
                case Op::Hyp2F1: case Op::CDilog: case Op::AppellF1:
                case Op::CGammaInc: case Op::SHyp2F1: case Op::SCHyp2F1:
                case Op::Dirac: case Op::SBessel: case Op::SHyp1F1:
                    break;  // leaf or payload subtree: untouched
                case Op::Add: case Op::Sub: {
                    // Flatten the signed terms; each raw term is
                    // visited once (nested sums inside a term are
                    // handled by its own go() call).
                    std::vector<std::pair<Id, long double>> raw;
                    std::function<void(Id, long double, int)> flat =
                        [&](Id j, long double sign, int d) {
                        const Node jd = t[j];
                        if (d <= 300 && jd.op == Op::Add) {
                            flat(jd.a, sign, d + 1);
                            flat(jd.b, sign, d + 1);
                        } else if (d <= 300 && jd.op == Op::Sub) {
                            flat(jd.a, sign, d + 1);
                            flat(jd.b, -sign, d + 1);
                        } else if (d <= 300 && jd.op == Op::Neg &&
                                   (t[jd.a].op == Op::Add ||
                                    t[jd.a].op == Op::Sub)) {
                            flat(jd.a, -sign, d + 1);
                        } else if (d <= 300 && jd.op == Op::Neg) {
                            raw.emplace_back(jd.a, -sign);
                        } else {
                            raw.emplace_back(j, sign);
                        }
                    };
                    flat(i, 1.0L, 0);
                    std::vector<Term> groups;
                    bool merged = false, changed = false, bail = false;
                    for (const auto& [rawId, sign] : raw) {
                        const Id termId = go(rawId, depth + 1);
                        if (termId != rawId) changed = true;
                        Term tm = split(termId, sign, 0);
                        if (!std::isfinite(tm.coeff))
                            tm = {sign, termId, false};
                        bool found = false;
                        if (tm.groupable) {
                            for (Term& g : groups) {
                                if (!g.groupable) continue;
                                // Round 1038: tm.rest may be
                                // -g.rest (sin(b-a) against
                                // sin(a-b)); its coefficient
                                // enters with that sign.
                                const int sgn =
                                    (g.rest == NIL && tm.rest == NIL)
                                        ? 1
                                        : (g.rest != NIL &&
                                                   tm.rest != NIL
                                               ? signedRest(tm.rest,
                                                            g.rest)
                                               : 0);
                                if (sgn == 0) continue;
                                const long double sum =
                                    g.coeff + sgn * tm.coeff;
                                // A merged coefficient past
                                // double range would print/eval
                                // as inf (1e308+1e308), turning
                                // 0 at a+b=0 into nan: bail and
                                // keep the written sum.
                                if (!std::isfinite(sum) ||
                                    std::fabs(sum) >
                                        std::numeric_limits<double>::max()) {
                                    bail = true;
                                    break;
                                }
                                g.coeff = sum;
                                if (tm.rest != NIL) merged = true;
                                found = true;
                                break;
                            }
                        }
                        if (bail) break;
                        if (!found) groups.push_back(tm);
                    }
                    // Round 1041: A*cosh(u) +- A*sinh(+-u) =
                    // A*exp(-+u) and A*cosh^2(u)-A*sinh^2(u)=A
                    // when cosh(u) overflows in double.
                    if (!bail) {
                        for (size_t gi = 0; gi < groups.size();
                             ++gi) {
                            if (!groups[gi].groupable ||
                                groups[gi].rest == NIL ||
                                groups[gi].coeff == 0.0L)
                                continue;
                            long double u = 0;
                            const bool sq =
                                t[groups[gi].rest].op ==
                                    Op::PowI &&
                                t[groups[gi].rest].n == 2 &&
                                hypArg(t[groups[gi].rest].a,
                                       Op::Cosh, u);
                            if (!sq &&
                                !hypArg(groups[gi].rest,
                                        Op::Cosh, u))
                                continue;
                            if (!badHyp(u)) continue;
                            for (size_t gj = 0;
                                 gj < groups.size(); ++gj) {
                                if (gj == gi ||
                                    !groups[gj].groupable ||
                                    groups[gj].rest == NIL)
                                    continue;
                                long double v = 0;
                                const bool ok = sq
                                    ? (t[groups[gj].rest].op ==
                                           Op::PowI &&
                                       t[groups[gj].rest].n ==
                                           2 &&
                                       hypArg(
                                           t[groups[gj].rest].a,
                                           Op::Sinh, v))
                                    : hypArg(groups[gj].rest,
                                             Op::Sinh, v);
                                if (!ok || (v != u && v != -u))
                                    continue;
                                const long double A =
                                    groups[gi].coeff;
                                // sinh(-u) = -sinh(u).
                                const long double B =
                                    v == u ? groups[gj].coeff
                                           : -groups[gj].coeff;
                                Term rep;
                                if (sq) {
                                    if (B != -A) continue;
                                    rep = {A, NIL, true};
                                } else if (B == A) {
                                    rep = {A,
                                           mk(Op::Exp, cst(u)),
                                           true};
                                } else if (B == -A) {
                                    rep = {A,
                                           mk(Op::Exp, cst(-u)),
                                           true};
                                } else continue;
                                groups[gi] = rep;
                                groups.erase(groups.begin() +
                                             static_cast<long>(
                                                 gj));
                                merged = true;
                                break;
                            }
                        }
                    }
                    if (!bail && (merged || changed)) {
                        Id acc = NIL;
                        for (const Term& g : groups) {
                            if (g.coeff == 0.0L) continue;
                            const long double mag =
                                std::fabs(g.coeff);
                            Id term;
                            if (g.rest == NIL)
                                term = cst(mag);
                            else if (mag == 1.0L)
                                term = g.rest;
                            else
                                term = mul(cst(mag), g.rest);
                            if (acc == NIL)
                                acc = g.coeff < 0.0L ? ng(term) : term;
                            else
                                acc = g.coeff < 0.0L ? sub(acc, term)
                                                     : add(acc, term);
                        }
                        r = acc == NIL ? cst(0) : acc;
                    }
                    break;
                }
                case Op::Div: {
                    const Id a = go(nd.a, depth + 1);
                    const Id b = go(nd.b, depth + 1);
                    // Round 1043: (q1*exp(u))/(q2*exp(v)) with
                    // either rest possibly a bare constant --
                    // gamma(172)/gamma(171) = exp(lgamma(172)) /
                    // 7.25...e306 read inf, 1e308/exp(1000) read
                    // 0, 1e-300/exp(-1000) read inf. Fires only
                    // when an exp intermediate is out of double
                    // range and the scaled result is inside it.
                    {
                        const Term numT = split(a, 1.0L, 0);
                        const Term denT = split(b, 1.0L, 0);
                        long double u = 0, v = 0;
                        const bool nExp =
                            numT.rest != NIL &&
                            expArg(numT.rest, u);
                        const bool dExp =
                            denT.rest != NIL &&
                            expArg(denT.rest, v);
                        if (numT.groupable && denT.groupable &&
                            denT.coeff != 0.0L &&
                            (nExp || numT.rest == NIL) &&
                            (dExp || denT.rest == NIL) &&
                            (nExp || dExp) &&
                            ((nExp && badExp(u)) ||
                             (dExp && badExp(v)))) {
                            const Id scaled = expScaled(
                                numT.coeff / denT.coeff,
                                (nExp ? u : 0.0L) -
                                    (dExp ? v : 0.0L));
                            if (scaled != NIL) {
                                r = scaled;
                                break;
                            }
                        }
                    }
                    // Round 1036: exp(u)/exp(v) and c^p/c^q in a
                    // quotient chain, only when an intermediate
                    // over/underflows in double.
                    {
                        std::vector<Id> nf, df;
                        flatFactors(a, nf, t);
                        flatFactors(b, df, t);
                        auto mergeDiv = [&](bool isExp) -> Id {
                            std::vector<Id> nKeep, dKeep;
                            long double sum = 0.0L, base = 0.0L;
                            bool anyBad = false, nHit = false,
                                 dHit = false;
                            auto scan = [&](const std::vector<Id>& facs,
                                            std::vector<Id>& keep,
                                            long double sign,
                                            bool& hit) {
                                for (Id fc : facs) {
                                    long double u = 0, c = 0, p = 0;
                                    const bool m = isExp
                                        ? expArg(fc, u)
                                        : (powParts(fc, c, p) &&
                                           (base == 0.0L || c == base));
                                    if (!m) { keep.push_back(fc); continue; }
                                    if (!isExp && base == 0.0L) base = c;
                                    const long double e = isExp ? u : p;
                                    if (isExp ? badExp(u) : badPow(c, p))
                                        anyBad = true;
                                    sum += sign * e;
                                    hit = true;
                                }
                            };
                            scan(nf, nKeep, 1.0L, nHit);
                            scan(df, dKeep, -1.0L, dHit);
                            if (!nHit || !dHit || !anyBad ||
                                !std::isfinite(sum))
                                return NIL;
                            const Id merged = isExp
                                ? mk(Op::Exp, cst(sum))
                                : pw(cst(base), cst(sum));
                            nKeep.push_back(merged);
                            const Id num = rebuildProd(nKeep);
                            return dKeep.empty()
                                ? num
                                : dv(num, rebuildProd(dKeep));
                        };
                        const Id merged = mergeDiv(true);
                        if (merged != NIL) { r = merged; break; }
                        const Id mergedPow = mergeDiv(false);
                        if (mergedPow != NIL) { r = mergedPow; break; }
                    }
                    // Round 1041: sinh(u)/cosh(+-u) = tanh(u),
                    // cosh(u)/sinh(+-u) = +-1/tanh(u) and the
                    // logistic exp(u)/(exp(u)+c) =
                    // 1/(1+c*exp(-u)), only when the
                    // intermediate overflows in double.
                    {
                        const Term numT = split(a, 1.0L, 0);
                        const Term denT = split(b, 1.0L, 0);
                        long double u = 0, v = 0;
                        const long double ratio =
                            numT.coeff / denT.coeff;
                        const bool coeffOk =
                            numT.groupable && denT.groupable &&
                            denT.coeff != 0.0L &&
                            std::isfinite(ratio) &&
                            std::fabs(ratio) <=
                                std::numeric_limits<double>::
                                    max();
                        if (coeffOk && numT.rest != NIL &&
                            denT.rest != NIL &&
                            hypArg(numT.rest, Op::Sinh, u) &&
                            hypArg(denT.rest, Op::Cosh, v) &&
                            (v == u || v == -u) && badHyp(u)) {
                            const Id th = mk(Op::Tanh, cst(u));
                            r = ratio == 1.0L
                                    ? th
                                    : mul(cst(ratio), th);
                            break;
                        }
                        if (coeffOk && numT.rest != NIL &&
                            denT.rest != NIL &&
                            hypArg(numT.rest, Op::Cosh, u) &&
                            hypArg(denT.rest, Op::Sinh, v) &&
                            (v == u || v == -u) && badHyp(u)) {
                            const long double sg =
                                v == u ? ratio : -ratio;
                            r = dv(cst(sg),
                                   mk(Op::Tanh, cst(u)));
                            break;
                        }
                        // Logistic: numerator coeff*exp(u),
                        // denominator exp(u)+c (either order,
                        // c a finite numeric constant).
                        long double eu = 0;
                        if (numT.groupable &&
                            numT.rest != NIL &&
                            std::isfinite(numT.coeff) &&
                            expArg(numT.rest, eu) &&
                            badExp(eu) && eu > 0.0L &&
                            (t[b].op == Op::Add ||
                             t[b].op == Op::Sub)) {
                            const Id sides[2] = {t[b].a, t[b].b};
                            for (int k = 0; k < 2; ++k) {
                                long double w = 0, c = 0;
                                if (!expArg(sides[k], w) ||
                                    w != eu)
                                    continue;
                                // exp(u) must enter with +1:
                                // first side of Sub, either of
                                // Add; the other side signed.
                                if (t[b].op == Op::Sub && k == 1)
                                    continue;
                                if (!constVal(sides[1 - k], c,
                                              0))
                                    continue;
                                if (t[b].op == Op::Sub)
                                    c = -c;
                                r = dv(cst(numT.coeff),
                                       add(cst(1),
                                           mul(cst(c),
                                               mk(Op::Exp,
                                                  cst(-eu)))));
                                break;
                            }
                            if (r != i) break;
                        }
                    }
                    // Round 1034: zero anywhere in the flattened
                    // product chain, not just a direct factor --
                    // (0*a*b)/(b*a*0) is 0/0, never 1 by the
                    // commutative match above.
                    const bool zeroNum = [&] {
                        std::vector<Id> st{a};
                        while (!st.empty()) {
                            const Id j = st.back();
                            st.pop_back();
                            if (isC(j, 0)) return true;
                            if (t[j].op == Op::Mul) {
                                st.push_back(t[j].a);
                                st.push_back(t[j].b);
                            } else if (t[j].op == Op::Neg) {
                                st.push_back(t[j].a);
                            }
                        }
                        return false;
                    }();
                    const int divSgn = zeroNum || hasNF(a, 0)
                                           ? 0
                                           : signedRest(a, b);
                    if (divSgn != 0)
                        r = cst(divSgn);
                    else if (!zeroNum) {
                        // Round 1032: (3*u)/(2*u) = 3/2 and
                        // 2*exp(1000)/exp(1000) = 2, same split
                        // as the sum terms; identical rests only,
                        // finite coefficients, no non-finite
                        // constant in the rest (inf/inf honest).
                        const Term num = split(a, 1.0L, 0);
                        const Term den = split(b, 1.0L, 0);
                        const long double ratio =
                            num.coeff / den.coeff;
                        const int restSgn =
                            num.groupable && den.groupable &&
                                    num.rest != NIL &&
                                    den.rest != NIL
                                ? signedRest(num.rest, den.rest)
                                : 0;
                        if (restSgn != 0 &&
                            den.coeff != 0.0L &&
                            std::isfinite(ratio) &&
                            std::fabs(ratio) <=
                                std::numeric_limits<double>::max())
                            r = cst(restSgn * ratio);
                        else if (a != nd.a || b != nd.b)
                            r = dv(a, b);
                    } else if (a != nd.a || b != nd.b)
                        r = dv(a, b);
                    break;
                }
                case Op::Neg: {
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = ng(a);
                    break;
                }
                case Op::PowI: {
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = ipw(a, nd.n);
                    // Round 1036: exp(u)^n / (c^p)^n with an
                    // over/underflowing intermediate.
                    long double u, c, p;
                    if (expArg(a, u) && badExp(u) &&
                        std::isfinite(u * nd.n))
                        r = mk(Op::Exp, cst(u * nd.n));
                    else if (powParts(a, c, p) && badPow(c, p) &&
                             std::isfinite(p * nd.n))
                        r = pw(cst(c), cst(p * nd.n));
                    break;
                }
                case Op::Mul: {
                    const Id a = go(nd.a, depth + 1);
                    const Id b = go(nd.b, depth + 1);
                    if (a != nd.a || b != nd.b) r = mul(a, b);
                    // Round 1036: merge constant exp factors and
                    // same-base constant power factors in the
                    // product chain, only when an intermediate
                    // over/underflows in double (2*exp(1000)*
                    // exp(-1000) = 2, not -nan).
                    std::vector<Id> facs;
                    flatFactors(r, facs, t);
                    std::vector<Id> keep;
                    long double expSum = 0.0L;
                    int expCount = 0;
                    bool expBad = false;
                    struct PG { long double c, sum; int count; bool bad; };
                    std::vector<PG> groups;
                    for (Id fc : facs) {
                        long double u, c, p;
                        if (expArg(fc, u)) {
                            expSum += u; ++expCount;
                            if (badExp(u)) expBad = true;
                        } else if (powParts(fc, c, p)) {
                            bool found = false;
                            for (PG& g : groups) {
                                if (g.c != c) continue;
                                g.sum += p; ++g.count;
                                if (badPow(c, p)) g.bad = true;
                                found = true; break;
                            }
                            if (!found)
                                groups.push_back({c, p, 1, badPow(c, p)});
                        } else keep.push_back(fc);
                    }
                    bool mergedAny = false;
                    std::vector<Id> out = keep;
                    if (expCount >= 2 && expBad &&
                        std::isfinite(expSum)) {
                        out.push_back(mk(Op::Exp, cst(expSum)));
                        mergedAny = true;
                    } else {
                        for (Id fc : facs) {
                            long double u;
                            if (expArg(fc, u)) out.push_back(fc);
                        }
                    }
                    for (const PG& g : groups) {
                        if (g.count >= 2 && g.bad &&
                            std::isfinite(g.sum)) {
                            out.push_back(pw(cst(g.c), cst(g.sum)));
                            mergedAny = true;
                        } else {
                            for (Id fc : facs) {
                                long double c, p;
                                if (powParts(fc, c, p) && c == g.c)
                                    out.push_back(fc);
                            }
                        }
                    }
                    if (mergedAny) r = rebuildProd(out);
                    // Round 1043: q*exp(u) with the exp out of
                    // double range but the product inside it
                    // (exp(1000)*1e-300, gamma(172)*1e-300 read
                    // inf). A symbolic factor keeps the rest a
                    // product, so exp(1000)*x is untouched.
                    {
                        const Term tm = split(r, 1.0L, 0);
                        long double u = 0;
                        if (tm.groupable && tm.rest != NIL &&
                            expArg(tm.rest, u) && badExp(u)) {
                            const Id scaled =
                                expScaled(tm.coeff, u);
                            if (scaled != NIL) r = scaled;
                        }
                    }
                    break;
                }
                case Op::Pow: {
                    const Id a = go(nd.a, depth + 1);
                    const Id b = go(nd.b, depth + 1);
                    if (a != nd.a || b != nd.b) r = pw(a, b);
                    // Round 1036: exp(u)^k / (c^p)^k with an
                    // over/underflowing intermediate.
                    long double u, c, p, k;
                    if (constVal(b, k, 0) && expArg(a, u) &&
                        badExp(u) && std::isfinite(u * k))
                        r = mk(Op::Exp, cst(u * k));
                    else if (constVal(b, k, 0) &&
                             powParts(a, c, p) && badPow(c, p) &&
                             std::isfinite(p * k))
                        r = pw(cst(c), cst(p * k));
                    break;
                }
                case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min: {
                    const Id a = go(nd.a, depth + 1);
                    const Id b = go(nd.b, depth + 1);
                    if (a != nd.a || b != nd.b)
                        r = mk(nd.op, a, b);
                    break;
                }
                default: {  // unary function
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = mk(nd.op, a);
                    // Round 1036: ln/sqrt of an over/underflowing
                    // constant exp/power intermediate.
                    long double u, c, p;
                    if (nd.op == Op::Ln && expArg(a, u) &&
                        badExp(u) &&
                        std::fabs(u) <=
                            std::numeric_limits<double>::max())
                        r = cst(u);
                    else if (nd.op == Op::Ln &&
                             powParts(a, c, p) && badPow(c, p) &&
                             std::isfinite(p * std::log(c)) &&
                             std::fabs(p * std::log(c)) <=
                                 std::numeric_limits<double>::max())
                        r = cst(p * std::log(c));
                    else if (nd.op == Op::Sqrt && expArg(a, u) &&
                             badExp(u))
                        r = mk(Op::Exp, cst(u / 2.0L));
                    else if (nd.op == Op::Sqrt &&
                             powParts(a, c, p) && badPow(c, p))
                        r = pw(cst(c), cst(p / 2.0L));
                    // Round 1041: ln/asinh/acosh/sqrt of an
                    // overflowing constant cosh/sinh/exp, by
                    // stable long-double formulas; atanh of a
                    // tanh that rounded to +-1. A result past
                    // double range keeps the honest inf.
                    {
                        long double hu = 0;
                        const long double ln2 =
                            std::log(2.0L);
                        Id rep = NIL;
                        if (nd.op == Op::Ln &&
                            hypArg(a, Op::Cosh, hu) &&
                            badHyp(hu)) {
                            const long double m =
                                std::fabs(hu);
                            rep = cstFinite(
                                m - ln2 +
                                std::log1p(
                                    std::exp(-2.0L * m)));
                        } else if (nd.op == Op::Ln &&
                                   hypArg(a, Op::Sinh, hu) &&
                                   hu > 0.0L && badHyp(hu)) {
                            rep = cstFinite(
                                hu - ln2 +
                                std::log1p(
                                    -std::exp(-2.0L * hu)));
                        } else if (nd.op == Op::Asinh &&
                                   hypArg(a, Op::Sinh, hu) &&
                                   badHyp(hu)) {
                            rep = cstFinite(hu);
                        } else if (nd.op == Op::Acosh &&
                                   hypArg(a, Op::Cosh, hu) &&
                                   badHyp(hu)) {
                            rep = cstFinite(std::fabs(hu));
                        } else if (nd.op == Op::Asinh &&
                                   hypArg(a, Op::Cosh, hu) &&
                                   badHyp(hu)) {
                            const long double m =
                                std::fabs(hu);
                            const long double q =
                                std::exp(-2.0L * m);
                            const long double h =
                                (1.0L + q) / 2.0L;
                            rep = cstFinite(
                                m + std::log(
                                        h + std::sqrt(
                                                h * h +
                                                std::exp(
                                                    -2.0L * m))));
                        } else if (nd.op == Op::Acosh &&
                                   hypArg(a, Op::Sinh, hu) &&
                                   hu > 0.0L && badHyp(hu)) {
                            const long double q =
                                std::exp(-2.0L * hu);
                            const long double h =
                                (1.0L - q) / 2.0L;
                            rep = cstFinite(
                                hu + std::log(
                                         h + std::sqrt(
                                                 h * h -
                                                 std::exp(
                                                     -2.0L *
                                                     hu))));
                        } else if (nd.op == Op::Asinh &&
                                   expArg(a, hu) && hu > 0.0L &&
                                   badExp(hu)) {
                            rep = cstFinite(
                                hu + std::log(
                                         1.0L + std::sqrt(
                                                    1.0L +
                                                    std::exp(
                                                        -2.0L *
                                                        hu))));
                        } else if (nd.op == Op::Acosh &&
                                   expArg(a, hu) && hu >= 0.0L &&
                                   badExp(hu)) {
                            rep = cstFinite(
                                hu + std::log(
                                         1.0L + std::sqrt(
                                                    1.0L -
                                                    std::exp(
                                                        -2.0L *
                                                        hu))));
                        } else if (nd.op == Op::Sqrt &&
                                   hypArg(a, Op::Cosh, hu) &&
                                   badHyp(hu)) {
                            const long double m =
                                std::fabs(hu);
                            rep = cstFinite(
                                std::exp(m / 2.0L) *
                                std::sqrt(
                                    (1.0L +
                                     std::exp(-2.0L * m)) /
                                    2.0L));
                        } else if (nd.op == Op::Sqrt &&
                                   hypArg(a, Op::Sinh, hu) &&
                                   hu > 0.0L && badHyp(hu)) {
                            rep = cstFinite(
                                std::exp(hu / 2.0L) *
                                std::sqrt(
                                    (1.0L -
                                     std::exp(-2.0L * hu)) /
                                    2.0L));
                        } else if (nd.op == Op::Atanh &&
                                   hypArg(a, Op::Tanh, hu) &&
                                   std::fabs(std::tanh(
                                       static_cast<double>(
                                           hu))) == 1.0) {
                            rep = cstFinite(hu);
                        }
                        if (rep != NIL) r = rep;
                    }
                    break;
                }
        }
        }
        memo[i] = r;
        return r;
    };
    return go(f, 0);
}
// Round 715 (heavy algebraic core, part 57): power and abs
// identities inside simplify(), probed in round 714.
// simplify(1^a), simplify(a^b*a^c), simplify(a^b/a^c),
// simplify((a^b)^2), simplify(abs(a*b)), simplify(abs(a/b)),
// simplify(abs(a^3)) and simplify(abs(a^(1/3))) all came back
// unchanged. Bottom-up over the simplify() result, mirroring
// inverseSimplify, as a post-pass in the parser simplify()
// entry after the exp fusion (round 710) -- fusing same-base
// powers before the rational routes would strand shapes like
// (a^b*a^c+a^b)/a^b = 1+a^c behind the distinct atoms
// a^(b+c) and a^b, exactly the trap round 710 avoided.
// Identities, each valid wherever the original is defined
// (the evaluator's real_pow gives a negative base a real
// value exactly for exponents p/q with odd q, sign (-1)^p,
// so same-base products and integer outer powers keep the
// right sign by parity of the numerator; removable domain
// points are extended over, as in rounds 712-714):
//   1^u = 1;
//   (u^b)^n = u^(n*b) for integer n only -- (u^n)^c with
//     non-integer c is NOT done ((a^2)^0.5 is |a|, not a);
//   same-base product fusion a^b*a^c = a^(b+c), including
//     PowI and bare factors (a^2*a^b = a^(2+b), a*a^b =
//     a^(1+b), three or more factors, constant exponents
//     summed, opposite exponent terms cancelling so
//     a^b*a^(-b) = 1 and a^(b+c)*a^(-c) = a^b); a quotient
//     a^b/a^c reaches here as a^b*(a^c)^-1 and leaves as
//     a^(b-c). Negative constant bases are left alone;
//   abs distribution: abs(a*b) = abs(a)*abs(b),
//     abs(a/b) = abs(a)/abs(b), abs(u^n) = u^n (n even) or
//     abs(u)^n (n odd), abs(cbrt(u)) = cbrt(abs(u)), and
//     abs(u^k) for non-integer constant k by the round-714
//     sign test: even p, or no odd-q match (defined only
//     for u >= 0, value >= 0), drops the abs; odd p gives
//     abs(u)^k. abs(exp(u))/abs(sqrt(u))/abs(cosh(u))
//     already folded upstream.
// A mini-collection on Add/Sub nodes whose children this
// pass changed (u-u = 0, u+u = 2*u) closes shapes the fusion
// itself created, e.g. a^b*a^c-a^(b+c) = 0. Only the parser
// simplify() entry calls this (never cancelOnly, never
// simplifyTree), so integration dispatch and antiderivatives
// are untouched. Int/Pw/special payload subtrees are not
// entered. Guard: depth <= 64.
inline Id Engine::powerSimplify(Id f) {
    std::unordered_map<Id, Id> memo;
    // Exponent sum with opposite signed terms cancelling and
    // constant terms summed: buildExponent({b, -b}) = 0,
    // ({b+c, -c}) = b, ({2, b}) = 2+b, ({b, -c}) = b-c.
    auto buildExponent = [&](const std::vector<Id>& exps) -> Id {
        struct T { int sign; Id body; };
        std::vector<T> terms;
        long double csum = 0.0L;
        std::function<void(Id, int)> flat = [&](Id i, int sign) {
            const Node nd = t[i];
            if (nd.op == Op::Add) {
                flat(nd.a, sign); flat(nd.b, sign);
            } else if (nd.op == Op::Sub) {
                flat(nd.a, sign); flat(nd.b, -sign);
            } else if (nd.op == Op::Neg) {
                flat(nd.a, -sign);
            } else if (nd.op == Op::Const) {
                csum += sign * nd.v;
            } else terms.push_back({sign, i});
        };
        for (Id e : exps) flat(e, 1);
        std::vector<T> kept;
        for (const T& tm : terms) {
            bool cancelled = false;
            for (size_t k = 0; k < kept.size(); ++k) {
                if (kept[k].sign == -tm.sign &&
                    sameLean(kept[k].body, tm.body)) {
                    kept.erase(kept.begin() + k);
                    cancelled = true;
                    break;
                }
            }
            if (!cancelled) kept.push_back(tm);
        }
        Id r = NIL;
        if (csum != 0.0L || kept.empty()) r = cst(csum);
        for (const T& tm : kept) {
            if (r == NIL)
                r = tm.sign > 0 ? tm.body : ng(tm.body);
            else
                r = tm.sign > 0 ? add(r, tm.body) : sub(r, tm.body);
        }
        return r;
    };
    // Simplified abs(i), distributing over product/quotient/
    // power shapes; mk(Op::Abs, i) when nothing applies.
    std::function<Id(Id, int)> absOf = [&](Id i, int depth) -> Id {
        if (depth > 32) return mk(Op::Abs, i);
        const Node nd = t[i];
        switch (nd.op) {
            case Op::Const:
                return cst(std::fabs(nd.v));
            case Op::Abs:
                return absOf(nd.a, depth + 1);
            case Op::Neg:
                return absOf(nd.a, depth + 1);
            case Op::Mul: {
                std::vector<Id> facs;
                std::function<void(Id)> flat = [&](Id j) {
                    if (t[j].op == Op::Mul) {
                        flat(t[j].a); flat(t[j].b);
                    } else facs.push_back(j);
                };
                flat(i);
                Id r = NIL;
                for (Id g : facs) {
                    const Id ag = absOf(g, depth + 1);
                    r = r == NIL ? ag : mul(r, ag);
                }
                return r;
            }
            case Op::Div:
                return dv(absOf(nd.a, depth + 1),
                          absOf(nd.b, depth + 1));
            case Op::Cbrt:
                return mk(Op::Cbrt, absOf(nd.a, depth + 1));
            case Op::PowI:
                if (nd.n % 2 == 0) return ipw(nd.a, nd.n);
                return ipw(absOf(nd.a, depth + 1), nd.n);
            case Op::Pow: {
                if (t[nd.b].op != Op::Const) break;
                const long double k = t[nd.b].v;
                if (!std::isfinite((double)k) ||
                    std::fabs(k) > 1.0e6L)
                    break;
                if (k == std::floor(k)) {
                    const long long n = static_cast<long long>(k);
                    if (n % 2 == 0) return pw(nd.a, nd.b);
                    return pw(absOf(nd.a, depth + 1), nd.b);
                }
                // Round-714 sign test (see lnPower): odd p
                // keeps a sign to strip, everything else is
                // already >= 0 wherever defined.
                for (int q = 3; q <= 31; q += 2) {
                    const long double pd = std::round(k * q);
                    if (pd == 0.0L) continue;
                    const long long p =
                        static_cast<long long>(pd);
                    if (std::fabs(k - static_cast<long double>(p) /
                                          q) > 1e-12L)
                        continue;
                    if (p % 2 != 0)
                        return pw(absOf(nd.a, depth + 1), nd.b);
                    return i;  // u^k >= 0: abs drops
                }
                return i;  // no odd-q match: u >= 0 domain
            }
            default:
                break;
        }
        return mk(Op::Abs, i);
    };
    // (u^b)^n for integer n, else NIL.
    auto powOfPow = [&](Id base, long long n) -> Id {
        if (t[base].op != Op::Pow) return NIL;
        const Id u = t[base].a, b = t[base].b;
        if (t[b].op == Op::Const) {
            const long double k = t[b].v * (long double)n;
            if (!std::isfinite((double)k) ||
                std::fabs(k) > 1.0e6L)
                return NIL;
            return pw(u, cst(k));
        }
        if (n == -1) return pw(u, ng(b));
        return pw(u, mul(cst((long double)n), b));
    };
    // Same-base fusion over a flattened product, else NIL.
    auto fuseMul = [&](Id i) -> Id {
        std::vector<Id> facs;
        std::function<void(Id)> flat = [&](Id j) {
            if (t[j].op == Op::Mul) { flat(t[j].a); flat(t[j].b); }
            else facs.push_back(j);
        };
        flat(i);
        if (facs.size() < 2 || facs.size() > 512) return NIL;
        struct Group {
            Id base;
            std::vector<Id> exps;
            std::vector<size_t> idx;
            bool hasPow = false;
        };
        std::vector<Group> groups;
        for (size_t k = 0; k < facs.size(); ++k) {
            const Id g = facs[k];
            const Node nd = t[g];
            Id base, exp;
            bool hasPow = false;
            if (nd.op == Op::Pow) {
                base = nd.a; exp = nd.b; hasPow = true;
            } else if (nd.op == Op::PowI) {
                base = nd.a; exp = cst((long double)nd.n);
            } else if (nd.op == Op::Const || nd.op == Op::Neg) {
                continue;  // coefficient / signed factor: alone
            } else {
                base = g; exp = cst(1.0L);  // bare factor
            }
            if (t[base].op == Op::Const && t[base].v < 0.0L)
                continue;  // negative constant base: alone
            bool placed = false;
            for (Group& gr : groups) {
                if (sameLean(gr.base, base)) {
                    gr.exps.push_back(exp);
                    gr.idx.push_back(k);
                    gr.hasPow = gr.hasPow || hasPow;
                    placed = true;
                    break;
                }
            }
            if (!placed)
                groups.push_back({base, {exp}, {k}, hasPow});
        }
        std::vector<Id> out = facs;
        bool any = false;
        for (const Group& gr : groups) {
            if (gr.idx.size() < 2 || !gr.hasPow) continue;
            const Id e = buildExponent(gr.exps);
            if (t[e].op == Op::Const &&
                std::fabs(t[e].v) > 1.0e6L)
                continue;
            out[gr.idx[0]] = pw(gr.base, e);
            for (size_t k = 1; k < gr.idx.size(); ++k)
                out[gr.idx[k]] = NIL;
            any = true;
        }
        if (!any) return NIL;
        Id r = NIL;
        for (Id g : out) {
            if (g == NIL) continue;
            r = r == NIL ? g : mul(r, g);
        }
        return r == NIL ? cst(1.0L) : r;
    };
    std::function<Id(Id, int)> go = [&](Id i, int depth) -> Id {
        if (auto it = memo.find(i); it != memo.end()) return it->second;
        const Node nd = t[i];
        Id r = i;
        if (depth <= 64) {
            switch (nd.op) {
                case Op::Const: case Op::Var: case Op::VarY:
                case Op::VarYp: case Op::VarZ: case Op::VarU:
                case Op::Param: case Op::Int: case Op::Pw:
                case Op::Hyp2F1: case Op::CDilog: case Op::AppellF1:
                case Op::CGammaInc: case Op::SHyp2F1: case Op::SCHyp2F1:
                case Op::Dirac: case Op::SBessel: case Op::SHyp1F1:
                    break;  // leaf or payload subtree: untouched
                case Op::Neg: {
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a)
                        r = t[a].op == Op::Neg ? t[a].a : ng(a);
                    break;
                }
                case Op::PowI: {
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = ipw(a, nd.n);
                    if (t[a].op == Op::Const && t[a].v == 1.0L)
                        r = cst(1.0L);
                    else {
                        const Id s = powOfPow(a, nd.n);
                        if (s != NIL) r = s;
                    }
                    break;
                }
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min: {
                    const Id a = go(nd.a, depth + 1);
                    const Id b = go(nd.b, depth + 1);
                    const bool changed = a != nd.a || b != nd.b;
                    if (changed) {
                        if (nd.op == Op::Add) r = add(a, b);
                        else if (nd.op == Op::Sub) r = sub(a, b);
                        else if (nd.op == Op::Mul) r = mul(a, b);
                        else if (nd.op == Op::Div) r = dv(a, b);
                        else if (nd.op == Op::Pow) r = pw(a, b);
                        else r = mk(nd.op, a, b);
                    }
                    if (nd.op == Op::Pow) {
                        if (t[a].op == Op::Const &&
                            t[a].v == 1.0L)
                            r = cst(1.0L);  // 1^u = 1
                        else if (t[b].op == Op::Const &&
                                 std::isfinite((double)t[b].v) &&
                                 t[b].v == std::floor(t[b].v) &&
                                 std::fabs(t[b].v) <= 1.0e6L) {
                            const Id s = powOfPow(
                                a, static_cast<long long>(t[b].v));
                            if (s != NIL) r = s;
                        }
                    } else if (nd.op == Op::Mul) {
                        const Id s = fuseMul(r);
                        if (s != NIL) r = s;
                    } else if (changed && nd.op == Op::Sub &&
                               sameLean(a, b)) {
                        r = cst(0.0L);  // fusion-created u-u
                    } else if (changed && nd.op == Op::Add) {
                        if (sameLean(a, b))
                            r = mul(cst(2.0L), a);
                        else if (t[b].op == Op::Neg &&
                                 sameLean(a, t[b].a))
                            r = cst(0.0L);
                        else if (t[a].op == Op::Neg &&
                                 sameLean(t[a].a, b))
                            r = cst(0.0L);
                    }
                    break;
                }
                default: {  // unary function
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = mk(nd.op, a);
                    if (nd.op == Op::Abs) r = absOf(a, 0);
                    break;
                }
            }
        }
        memo[i] = r;
        return r;
    };
    return go(f, 0);
}
// Round 709 (heavy algebraic core, part 51): the reciprocal
// Pythagorean identities inside simplify(), the debt declared
// in round 705. simplify(tan(a)^2+1), simplify(cot(a)^2+1),
// simplify(sec(a)^2-tan(a)^2), simplify(csc(a)^2-cot(a)^2),
// simplify(1-tanh(a)^2) and simplify(coth(a)^2-1) all came
// back unchanged (cot/csc/coth in their expanded
// cos^2*sin^-2 style shapes). The pythagSimplify scan now
// classifies every squared factor -- sin/cos/sinh/cosh/tan/
// tanh squared, cos/sin/cosh/sinh to the -2 (sec/csc/sech/
// csch squared), and the two-factor expanded shapes
// sin^2*cos^-2 (tan^2), cos^2*sin^-2 (cot^2),
// sinh^2*cosh^-2 (tanh^2), cosh^2*sinh^-2 (coth^2) -- plus
// a bare coefficient term as the "1" of the identity, and
// pairs them by table: tan^2+1 = cos^-2, cot^2+1 = sin^-2,
// sec^2-tan^2 = 1, csc^2-cot^2 = 1, 1-tanh^2 = cosh^-2,
// coth^2-1 = sinh^-2, cosh^-2+tanh^2 = 1, coth^2-csch^2 = 1,
// and the reverse sec^2-1 = tan^2, csc^2-1 = cot^2,
// 1-cosh^-2 = tanh^2, sinh^-2+1 = coth^2, all with a common
// coefficient tree (a*tan(b)^2+a = a*cos(b)^-2,
// 2*tan(a)^2+2 = 2*cos(a)^-2). Conditions: a cos^-2 / sin^-2
// / sinh^-2 result prints its cos(a) != 0 / sin(a) != 0 /
// sinh(a) != 0 through the usual condition scan, exactly as
// simplify(sec(a)^2) already did; a tan^2 or bare 1 result
// prints no condition, as simplify(tan(a)) never did and
// cancellation to a polynomial drops the denominator
// condition elsewhere ((a^2-b^2)/(a-b) = a+b). Mismatched
// coefficients or arguments keep their exact previous form.
// Only the whole-expression simplify path calls this (never
// cancelOnly, never simplifyTree), so integration dispatch
// and antiderivatives are untouched.
inline Id Engine::pythagSimplify(Id f) {
    std::unordered_map<Id, Id> memo;
    struct Term { int sign; Id body; };
    // Squared-factor kinds; One is a bare coefficient term.
    enum Kind { KSin, KCos, KSinh, KCosh, KTan, KSec, KCot,
                KCsc, KTanh, KSech, KCoth, KCsch, KOne };
    struct Cand { bool ok = false; int kind = KOne; Id arg = NIL;
                  Id coef = NIL; int flip = 1; };
    auto squaredTrig = [&](Id i, int& kind, Id& arg) -> bool {
        const Node nd = t[i];
        Id base = NIL;
        long double e = 0.0L;
        if (nd.op == Op::PowI && (nd.n == 2 || nd.n == -2)) {
            base = nd.a; e = nd.n;
        } else if (nd.op == Op::Pow && t[nd.b].op == Op::Const &&
                   (t[nd.b].v == 2.0L || t[nd.b].v == -2.0L)) {
            base = nd.a; e = t[nd.b].v;
        } else return false;
        while (t[base].op == Op::Neg) base = t[base].a;  // round 708
        const Op bop = t[base].op;
        if (e > 0) {
            if (bop == Op::Sin) kind = KSin;
            else if (bop == Op::Cos) kind = KCos;
            else if (bop == Op::Sinh) kind = KSinh;
            else if (bop == Op::Cosh) kind = KCosh;
            else if (bop == Op::Tan) kind = KTan;
            else if (bop == Op::Tanh) kind = KTanh;
            else if (bop != Op::Div) return false;
        } else {
            if (bop == Op::Cos) kind = KSec;
            else if (bop == Op::Sin) kind = KCsc;
            else if (bop == Op::Cosh) kind = KSech;
            else if (bop == Op::Sinh) kind = KCsch;
            else if (bop == Op::Tan) kind = KCot;
            else if (bop == Op::Tanh) kind = KCoth;
            else return false;
        }
        if (bop == Op::Div && e > 0) {
            // Quotient base: (sin(u)/cos(u))^2 = tan^2 and kin.
            Id num = t[base].a, den = t[base].b;
            while (t[num].op == Op::Neg) num = t[num].a;
            while (t[den].op == Op::Neg) den = t[den].a;
            const Op no = t[num].op, do_ = t[den].op;
            auto trigArg = [&](Id x, Id y) {
                return t[x].a == t[y].a ||
                       sameLean(t[x].a, t[y].a);
            };
            if (no == Op::Sin && do_ == Op::Cos && trigArg(num, den))
                kind = KTan;
            else if (no == Op::Cos && do_ == Op::Sin && trigArg(num, den))
                kind = KCot;
            else if (no == Op::Sinh && do_ == Op::Cosh && trigArg(num, den))
                kind = KTanh;
            else if (no == Op::Cosh && do_ == Op::Sinh && trigArg(num, den))
                kind = KCoth;
            else if (t[num].op == Op::Const && t[num].v == 1.0L &&
                     do_ == Op::Cos) kind = KSec;
            else if (t[num].op == Op::Const && t[num].v == 1.0L &&
                     do_ == Op::Sin) kind = KCsc;
            else if (t[num].op == Op::Const && t[num].v == 1.0L &&
                     do_ == Op::Cosh) kind = KSech;
            else if (t[num].op == Op::Const && t[num].v == 1.0L &&
                     do_ == Op::Sinh) kind = KCsch;
            else return false;
            arg = (t[num].op == Op::Const) ? t[den].a : t[num].a;
            while (t[arg].op == Op::Neg) arg = t[arg].a;
            return true;
        }
        arg = t[base].a;
        while (t[arg].op == Op::Neg) arg = t[arg].a;  // squares are even
        return true;
    };
    // Round 932: a term may carry two squared-trig factors of
    // different arguments (cos(y)^2*sin(z)^2, from the sph
    // substitution): either factor can be the identity kind
    // with the other folded into the coefficient, so analyse
    // returns every candidate reading and trySum pairs over
    // the cross product. Single-reading terms return one.
    std::function<std::vector<Cand>(const Term&)> analyse =
        [&](const Term& tm) -> std::vector<Cand> {
        Cand c;
        struct Fac { Id id; bool inv; };
        std::vector<Fac> facs;
        std::vector<Id> restNum, restDen;
        std::function<void(Id, bool)> flat = [&](Id i, bool inv) {
            if (t[i].op == Op::Mul) { flat(t[i].a, inv); flat(t[i].b, inv); }
            else if (t[i].op == Op::Div) {
                flat(t[i].a, inv); flat(t[i].b, !inv);
            } else facs.push_back({i, inv});
        };
        flat(tm.body, false);
        struct Sq { int kind; Id arg; Id fac; bool inv; };
        std::vector<Sq> sqs;
        auto invertKind = [](int kind) {
            switch (kind) {
                case KSin: return KCsc; case KCsc: return KSin;
                case KCos: return KSec; case KSec: return KCos;
                case KSinh: return KCsch; case KCsch: return KSinh;
                case KCosh: return KSech; case KSech: return KCosh;
                case KTan: return KCot; case KCot: return KTan;
                case KTanh: return KCoth; default: return KTanh;
            }
        };
        for (const Fac& fc : facs) {
            Id g = fc.id;
            int flips = 0;
            while (t[g].op == Op::Neg) { g = t[g].a; ++flips; }
            int kind; Id arg;
            if (squaredTrig(g, kind, arg)) {
                if (fc.inv) kind = invertKind(kind);
                sqs.push_back({kind, arg, g, fc.inv});
                if (flips % 2) c.flip = -c.flip;
            } else if (fc.inv) restDen.push_back(fc.id);
            else restNum.push_back(fc.id);
        }
        if (sqs.empty()) {  // bare coefficient term: the "1"
            c.ok = true; c.kind = KOne; c.coef = tm.body;
            return {c};
        }
        auto prod = [&](const std::vector<Id>& v) -> Id {
            if (v.empty()) return NIL;
            Id p = v[0];
            for (size_t k = 1; k < v.size(); ++k) p = mul(p, v[k]);
            return p;
        };
        auto finish = [&](Cand cc, std::vector<Id> num,
                          std::vector<Id> den) {
            const Id pn = prod(num), pd = prod(den);
            if (pd == NIL) cc.coef = pn;
            else cc.coef = dv(pn == NIL ? cst(1.0L) : pn, pd);
            if (cc.coef != NIL && t[cc.coef].op == Op::Const) {
                if (t[cc.coef].v == 1.0L) cc.coef = NIL;
                else if (t[cc.coef].v == -1.0L) {
                    cc.coef = NIL; cc.flip = -cc.flip;
                }
            }
            cc.ok = true;
            return cc;
        };
        if (sqs.size() == 1) {
            c.kind = sqs[0].kind; c.arg = sqs[0].arg;
            return {finish(c, restNum, restDen)};
        }
        if (sqs.size() == 2 && sameLean(sqs[0].arg, sqs[1].arg)) {
            // Expanded quotient shapes: sin^2*cos^-2 = tan^2 etc.
            const int a = sqs[0].kind, b = sqs[1].kind;
            auto is = [&](int x, int y) {
                return (a == x && b == y) || (a == y && b == x);
            };
            if (is(KSin, KSec)) c.kind = KTan;
            else if (is(KCos, KCsc)) c.kind = KCot;
            else if (is(KSinh, KSech)) c.kind = KTanh;
            else if (is(KCosh, KCsch)) c.kind = KCoth;
            else return {c};
            c.arg = sqs[0].arg;
            return {finish(c, restNum, restDen)};
        }
        if (sqs.size() == 2) {
            std::vector<Cand> out;
            for (int k = 0; k < 2; ++k) {
                Cand cc = c;
                cc.kind = sqs[k].kind; cc.arg = sqs[k].arg;
                std::vector<Id> num = restNum, den = restDen;
                (sqs[1 - k].inv ? den : num).push_back(sqs[1 - k].fac);
                out.push_back(finish(cc, num, den));
            }
            return out;
        }
        return {c};
    };
    // Pair table: on a match, result kind (-1 = bare coefficient)
    // and result sign; false when the pair is no identity.
    auto pairRule = [](int ka, int sa, int kb, int sb,
                       int& rkind, int& rsign) -> bool {
        struct Rule { int a, b; int rel; int res; int signFrom; };
        // rel: +1 signs equal, -1 signs opposite (a vs b).
        // signFrom: 0 = sign of a, 1 = sign of b.
        static const Rule rules[] = {
            {KSin, KCos, +1, -1, 0},    // sin^2+cos^2 = 1
            {KCosh, KSinh, -1, -1, 0},  // cosh^2-sinh^2 = 1
            {KTan, KOne, +1, KSec, 0},  // tan^2+1 = sec^2
            {KCot, KOne, +1, KCsc, 0},  // cot^2+1 = csc^2
            {KSec, KTan, -1, -1, 0},    // sec^2-tan^2 = 1
            {KCsc, KCot, -1, -1, 0},    // csc^2-cot^2 = 1
            {KTanh, KOne, -1, KSech, 1},  // 1-tanh^2 = sech^2
            {KCoth, KOne, -1, KCsch, 0},  // coth^2-1 = csch^2
            {KSech, KTanh, +1, -1, 0},  // sech^2+tanh^2 = 1
            {KCoth, KCsch, -1, -1, 0},  // coth^2-csch^2 = 1
            {KSec, KOne, -1, KTan, 0},  // sec^2-1 = tan^2
            {KCsc, KOne, -1, KCot, 0},  // csc^2-1 = cot^2
            {KSech, KOne, -1, KTanh, 1},  // 1-sech^2 = tanh^2
            {KCsch, KOne, +1, KCoth, 0},  // csch^2+1 = coth^2
        };
        for (const Rule& r : rules) {
            if (ka == r.a && kb == r.b) {
                if (sa != r.rel * sb) return false;
                rkind = r.res;
                rsign = r.signFrom == 0 ? sa : sb;
                return true;
            }
            if (ka == r.b && kb == r.a) {
                if (sb != r.rel * sa) return false;
                rkind = r.res;
                rsign = r.signFrom == 0 ? sb : sa;
                return true;
            }
        }
        return false;
    };
    auto buildKind = [&](int kind, Id arg, Id coef) -> Id {
        Id core;
        switch (kind) {
            case KSec: core = ipw(mk(Op::Cos, arg), -2); break;
            case KCsc: core = ipw(mk(Op::Sin, arg), -2); break;
            case KSech: core = ipw(mk(Op::Cosh, arg), -2); break;
            case KCsch: core = ipw(mk(Op::Sinh, arg), -2); break;
            case KTan: core = ipw(mk(Op::Tan, arg), 2); break;
            case KCot:
                core = mul(ipw(mk(Op::Cos, arg), 2),
                           ipw(mk(Op::Sin, arg), -2));
                break;
            case KTanh: core = ipw(mk(Op::Tanh, arg), 2); break;
            case KCoth:
                core = mul(ipw(mk(Op::Cosh, arg), 2),
                           ipw(mk(Op::Sinh, arg), -2));
                break;
            default: core = cst(1.0L); break;  // bare coefficient
        }
        if (coef == NIL) return core;
        return kind < 0 ? coef : mul(coef, core);
    };
    auto trySum = [&](Id root) -> Id {
        std::vector<Term> terms;
        std::function<void(Id, int)> collect = [&](Id i, int sign) {
            const Node nd = t[i];
            if (nd.op == Op::Add) { collect(nd.a, sign); collect(nd.b, sign); }
            else if (nd.op == Op::Sub) { collect(nd.a, sign); collect(nd.b, -sign); }
            else if (nd.op == Op::Neg) collect(nd.a, -sign);
            else terms.push_back({sign, i});
        };
        collect(root, 1);
        if (terms.size() < 2 || terms.size() > 512) return root;
        bool fired = false;
        while (true) {
            std::vector<std::vector<Cand>> cs(terms.size());
            for (size_t k = 0; k < terms.size(); ++k) cs[k] = analyse(terms[k]);
            bool paired = false;
            for (size_t i = 0; i < terms.size() && !paired; ++i) {
              for (const Cand& ci : cs[i]) {
                if (!ci.ok || paired) continue;
                for (size_t j = i + 1; j < terms.size() && !paired; ++j) {
                  for (const Cand& cj : cs[j]) {
                    if (!cj.ok) continue;
                    if (ci.kind != KOne && cj.kind != KOne &&
                        !sameLean(ci.arg, cj.arg)) continue;
                    // Common coefficient: for a KOne term its body
                    // is the coefficient, matched against the other
                    // term's coefficient (1 when bare).
                    Id coef = NIL;
                    if (ci.kind == KOne || cj.kind == KOne) {
                        const Cand& one = ci.kind == KOne ? ci : cj;
                        const Cand& oth = ci.kind == KOne ? cj : ci;
                        if (oth.coef == NIL) {
                            if (!(t[one.coef].op == Op::Const &&
                                  t[one.coef].v == 1.0L)) continue;
                        } else {
                            if (!sameLean(oth.coef, one.coef)) continue;
                            coef = oth.coef;
                        }
                    } else {
                        const bool coefEq =
                            (ci.coef == NIL && cj.coef == NIL) ||
                            (ci.coef != NIL && cj.coef != NIL &&
                             sameLean(ci.coef, cj.coef));
                        if (!coefEq) continue;
                        coef = ci.coef;
                    }
                    int rkind, rsign;
                    if (!pairRule(ci.kind, terms[i].sign * ci.flip,
                                  cj.kind, terms[j].sign * cj.flip,
                                  rkind, rsign)) continue;
                    const Id arg = ci.kind == KOne ? cj.arg
                                                      : ci.arg;
                    terms[i] = {rsign, buildKind(rkind, arg, coef)};
                    terms.erase(terms.begin() + static_cast<long>(j));
                    paired = fired = true;
                    break;
                }
            }
                  }
              }
            if (!paired) break;
        }
        if (!fired) return root;
        if (terms.empty()) return cst(0.0L);
        Id r = terms[0].sign < 0 ? ng(terms[0].body) : terms[0].body;
        for (size_t k = 1; k < terms.size(); ++k)
            r = terms[k].sign < 0 ? sub(r, terms[k].body) : add(r, terms[k].body);
        return r;
    };
    std::function<Id(Id, int)> go = [&](Id i, int depth) -> Id {
        if (auto it = memo.find(i); it != memo.end()) return it->second;
        const Node nd = t[i];
        Id r = i;
        if (depth <= 64) {
            switch (nd.op) {
                case Op::Const: case Op::Var: case Op::VarY:
                case Op::VarYp: case Op::VarZ: case Op::VarU:
                case Op::Param: case Op::Int: case Op::Pw:
                case Op::Hyp2F1: case Op::CDilog: case Op::AppellF1:
                case Op::CGammaInc: case Op::SHyp2F1: case Op::SCHyp2F1:
                case Op::Dirac: case Op::SBessel: case Op::SHyp1F1:
                    break;  // leaf or payload subtree: untouched
                case Op::Neg: {
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = ng(a);
                    break;
                }
                case Op::PowI: {
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = ipw(a, nd.n);
                    break;
                }
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min: {
                    const Id a = go(nd.a, depth + 1);
                    const Id b = go(nd.b, depth + 1);
                    if (a != nd.a || b != nd.b) {
                        if (nd.op == Op::Add) r = add(a, b);
                        else if (nd.op == Op::Sub) r = sub(a, b);
                        else if (nd.op == Op::Mul) r = mul(a, b);
                        else if (nd.op == Op::Div) r = dv(a, b);
                        else if (nd.op == Op::Pow) r = pw(a, b);
                        else r = mk(nd.op, a, b);
                    }
                    if (nd.op == Op::Add || nd.op == Op::Sub) r = trySum(r);
                    break;
                }
                default: {  // unary function
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = mk(nd.op, a);
                    break;
                }
            }
        }
        memo[i] = r;
        return r;
    };
    return go(f, 0);
}
// Round 706 (heavy algebraic core, part 48): exp(u)*exp(-u) = 1
// inside simplify(), the debt declared in round 705.
// simplify(exp(a)*exp(-a)) came back unchanged (likewise
// exp(x+a)*exp(-x-a), exp(a-b)*exp(b-a), exp(2*a)*exp(-2*a) and
// the four-factor exp(a)*exp(b)*exp(-a)*exp(-b); exp(a)/exp(a)
// already cancelled through the rational routes). Bottom-up over
// the simplify argument, mirroring pythagSimplify: at every
// Mul/Div node the flattened factors are scanned for a pair of
// exponential factors whose scaled arguments sum to zero, and
// the pair is dropped. An exponential factor is exp(u),
// exp(u)^k (integer k, PowI or constant Pow) or either in a
// denominator (power negated). Arguments are compared as signed
// sums: flattened Add/Sub/Neg terms, each split into a signed
// constant coefficient and a multiset of core factors, matched
// term by term with exact coefficient equality after scaling by
// the factor powers -- so exp(a)^2*exp(-2*a) and
// exp(a/2)*exp(-a/2) cancel, while exp(a+a)*exp(-2*a) (term
// counts differ) and exp(2*(x+a))*exp(-2*x-2*a) (undistributed
// core) refuse cleanly and unchanged. The identity holds for
// every (complex) u, so no condition is owed. Only the
// whole-expression simplify path calls this (never cancelOnly,
// never simplifyTree), so integration dispatch and
// antiderivatives are untouched; a product with no pair keeps
// its exact previous form. Int/Pw/special payload subtrees are
// not entered. Guards: depth <= 64, at most 512 flattened
// factors scanned per product. Declared debts: partial
// cancellation (exp(a)^3*exp(-a) stays, although it is exp(a)^2),
// exp(u)*exp(v) merging into exp(u+v), and the undistributed /
// repeated-term argument shapes above.
// Round 707 (part 49) pays the partial-cancellation debt: a pair
// whose scaled arguments share at least one like term with
// opposite sign (exp(3*a)*exp(-a), exp(a)*exp(-2*a),
// exp(2*a+2*b)*exp(-a-b), exp(a/2)*exp(-a), exp(a+b)*exp(-a))
// is replaced by the single exp of the termwise summed
// argument, rebuilt term by term; the full cancellation above
// is the empty-sum case. Argument terms with equal cores are
// merged first, so exp(a+a)*exp(-2*a) now cancels too, and a
// constant denominator folds into the coefficient (a/2 reads
// as 0.5*a). Pairs with no opposite-sign like term keep their
// exact previous form (exp(a)*exp(a) still collects to
// exp(a)^2 downstream, exp(a)*exp(b) is not merged into
// exp(a+b), exp(a)*exp(a+b) stays); undistributed cores still
// refuse. Combined coefficients must stay finite and bounded,
// else the pair is left alone.
// Round 710 (part 52) pays the remaining fusion debt:
// exp(u)*exp(v) -> exp(u+v) with no cancellation at all
// (exp(a)*exp(b), exp(a)/exp(b), exp(a)^2*exp(b)^3, three or
// more factors folding into one). fuseAll=true is called only
// as a post-pass on the parser simplify() result, after the
// rational routes already cancelled what separate exp atoms
// could cancel -- fusing first would strand shapes like
// (exp(a)*exp(b)+exp(a))/exp(a) = 1+exp(b) behind the distinct
// atoms exp(a+b) and exp(a). The pre-pass inside simplifyRatT
// keeps fuseAll=false (cancelling pairs only), so integration
// dispatch and antiderivatives are untouched. The identity
// holds for every (complex) u and v and exp never vanishes, so
// no condition is owed. Declared debts: exp(a)*exp(a) still
// collects to exp(a)^2 upstream (a single factor by the time
// fusion runs), and exp(a)*exp(b)-exp(a+b) fuses to
// exp(a+b)-exp(a+b) without a second collection pass.
// Round 711 (part 53) pays both debts, still fuseAll-only: a
// lone integer power exp(u)^n (n != 0, 1; denominator and
// negative powers included, so 1/exp(u) reads exp(-u)) folds
// into exp(n*u) -- integer n only, since a fractional power
// would owe a branch choice -- and after fusion changes the
// tree, one like-term collection pass over Add/Sub sums
// merges the duplicates fusion created (exp(a+b)-exp(a+b)
// collects to 0, 2*exp(a+b)-exp(a+b) to exp(a+b)). The
// collector rebuilds a sum only when a merge actually
// happens, so untouched shapes keep their exact form; it
// never runs when fusion changed nothing.
inline Id Engine::expProdSimplify(Id f, bool fuseAll) {
    std::unordered_map<Id, Id> memo;
    struct Term { long double coef; std::vector<Id> core; };
    // Signed-sum terms of an exp argument: Add/Sub/Neg flatten,
    // each term split into signed constant coefficient times a
    // multiset of core factors (empty core = constant term).
    std::function<void(Id, int, std::vector<Term>&)> argTerms =
        [&](Id i, int sign, std::vector<Term>& out) {
            const Node nd = t[i];
            if (nd.op == Op::Add) {
                argTerms(nd.a, sign, out);
                argTerms(nd.b, sign, out);
                return;
            }
            if (nd.op == Op::Sub) {
                argTerms(nd.a, sign, out);
                argTerms(nd.b, -sign, out);
                return;
            }
            if (nd.op == Op::Neg) {
                argTerms(nd.a, -sign, out);
                return;
            }
            long double coef = sign;
            std::vector<Id> core;
            std::function<void(Id)> flat = [&](Id j) {
                if (t[j].op == Op::Mul) { flat(t[j].a); flat(t[j].b); }
                else if (t[j].op == Op::Const) coef *= t[j].v;
                else if (t[j].op == Op::Neg) { coef = -coef; flat(t[j].a); }
                else if (t[j].op == Op::Div &&
                         t[t[j].b].op == Op::Const && t[t[j].b].v != 0.0L) {
                    coef /= t[t[j].b].v;  // round 707: a/2 reads as 0.5*a
                    flat(t[j].a);
                }
                else core.push_back(j);
            };
            flat(i);
            if (coef != 0.0L) out.push_back({coef, core});
        };
    auto coreEq = [&](const std::vector<Id>& A,
                      const std::vector<Id>& B) -> bool {
        if (A.size() != B.size()) return false;
        std::vector<bool> used(B.size(), false);
        for (Id a : A) {
            bool ok = false;
            for (size_t k = 0; k < B.size(); ++k)
                if (!used[k] && sameLean(a, B[k])) {
                    used[k] = true; ok = true; break;
                }
            if (!ok) return false;
        }
        return true;
    };
    // Merge argument terms with equal cores (round 707), so
    // a+a reads as 2*a; zero coefficients drop out.
    auto mergeTerms = [&](std::vector<Term>& ts) {
        std::vector<Term> out;
        for (const Term& tm : ts) {
            bool hit = false;
            for (Term& o : out)
                if (coreEq(o.core, tm.core)) {
                    o.coef += tm.coef; hit = true; break;
                }
            if (!hit) out.push_back(tm);
        }
        ts.clear();
        for (const Term& o : out)
            if (o.coef != 0.0L) ts.push_back(o);
    };
    // Round 707: if p*u and q*v share at least one like term
    // (equal cores) with opposite-sign scaled coefficients,
    // fill `sum` with the termwise summed argument (empty =
    // full cancellation) and return true; otherwise refuse
    // and change nothing. Round 710: with fuseAll the
    // opposite-sign requirement drops and any pair fuses.
    auto combine = [&](const std::vector<Term>& U, long double p,
                       const std::vector<Term>& V, long double q,
                       std::vector<Term>& sum) -> bool {
        if (U.empty() || V.empty() || U.size() + V.size() > 512)
            return false;
        bool cancelling = fuseAll;
        for (const Term& u : U)
            for (const Term& v : V)
                if (coreEq(u.core, v.core) &&
                    (u.coef * p) * (v.coef * q) < 0.0L)
                    cancelling = true;
        if (!cancelling) return false;
        std::vector<Term> out;
        auto addScaled = [&](const std::vector<Term>& ts,
                             long double s) -> bool {
            for (const Term& tm : ts) {
                const long double c = tm.coef * s;
                if (!std::isfinite(c) || std::fabs(c) > 1.0e18L)
                    return false;
                bool hit = false;
                for (Term& o : out)
                    if (coreEq(o.core, tm.core)) {
                        o.coef += c; hit = true; break;
                    }
                if (!hit) out.push_back({c, tm.core});
            }
            return true;
        };
        if (!addScaled(U, p) || !addScaled(V, q)) return false;
        sum.clear();
        for (const Term& o : out) {
            if (!std::isfinite(o.coef) || std::fabs(o.coef) > 1.0e18L)
                return false;
            if (o.coef != 0.0L) sum.push_back(o);
        }
        return true;
    };
    // Rebuild an argument tree from summed terms: c*core per
    // term, joined with add/sub so signs print plainly.
    auto termsTree = [&](const std::vector<Term>& ts) -> Id {
        Id r = NIL;
        for (const Term& tm : ts) {
            Id core = NIL;
            for (Id id : tm.core)
                core = core == NIL ? id : mul(core, id);
            const long double ac = std::fabs(tm.coef);
            Id term = core == NIL ? cst(ac)
                      : ac == 1.0L ? core
                                   : mul(cst(ac), core);
            if (r == NIL)
                r = tm.coef >= 0.0L ? term
                    : core == NIL ? cst(tm.coef)
                    : tm.coef == -1.0L ? ng(core)
                                       : mul(cst(tm.coef), core);
            else r = tm.coef < 0.0L ? sub(r, term) : add(r, term);
        }
        return r == NIL ? cst(0.0L) : r;
    };
    // Round 711: exp(s*u) from u's merged argument terms, or
    // NIL when a scaled coefficient leaves the bounded range
    // (the caller then keeps the previous form).
    auto scaledExp = [&](const std::vector<Term>& ts,
                         long double s) -> Id {
        if (ts.empty() || ts.size() > 512) return NIL;
        std::vector<Term> out;
        for (const Term& tm : ts) {
            const long double c = tm.coef * s;
            if (!std::isfinite(c) || std::fabs(c) > 1.0e18L)
                return NIL;
            if (c != 0.0L) out.push_back({c, tm.core});
        }
        if (out.empty()) return NIL;
        return mk(Op::Exp, termsTree(out));
    };
    struct Fac {
        Id node; bool den; bool isExp = false;
        long double power = 0.0L; std::vector<Term> terms;
    };
    auto tryProduct = [&](Id root) -> Id {
        std::vector<Fac> facs;
        int sign = 1;
        std::function<void(Id, bool)> collect = [&](Id i, bool den) {
            const Node nd = t[i];
            if (nd.op == Op::Mul) { collect(nd.a, den); collect(nd.b, den); }
            else if (nd.op == Op::Div) { collect(nd.a, den); collect(nd.b, !den); }
            else if (nd.op == Op::Neg) { sign = -sign; collect(nd.a, den); }
            else facs.push_back({i, den});
        };
        collect(root, false);
        if (facs.size() < 2 || facs.size() > 512) return root;
        for (Fac& fc : facs) {
            Id g = fc.node;
            long double pw = 1.0L;
            if (t[g].op == Op::PowI && t[t[g].a].op == Op::Exp && t[g].n != 0) {
                pw = t[g].n; g = t[g].a;
            } else if (t[g].op == Op::Pow && t[t[g].a].op == Op::Exp &&
                       t[t[g].b].op == Op::Const) {
                const long double e = t[t[g].b].v;
                if (e == 0.0L || e != std::floor(e) || std::fabs(e) > 1024.0L)
                    continue;
                pw = e; g = t[g].a;
            } else if (t[g].op != Op::Exp) continue;
            fc.isExp = true;
            fc.power = fc.den ? -pw : pw;
            argTerms(t[g].a, 1, fc.terms);
            mergeTerms(fc.terms);  // round 707: a+a reads as 2*a
            if (fc.terms.empty()) fc.isExp = false;  // exp(0): not a pair
        }
        bool fired = false;
        while (true) {
            bool paired = false;
            for (size_t i = 0; i < facs.size() && !paired; ++i) {
                if (!facs[i].isExp) continue;
                for (size_t j = i + 1; j < facs.size(); ++j) {
                    if (!facs[j].isExp) continue;
                    std::vector<Term> sum;
                    if (!combine(facs[i].terms, facs[i].power,
                                 facs[j].terms, facs[j].power, sum))
                        continue;
                    if (sum.empty()) {  // full cancellation
                        facs.erase(facs.begin() + static_cast<long>(j));
                        facs.erase(facs.begin() + static_cast<long>(i));
                    } else {  // round 707: one exp of the summed argument
                        Fac merged;
                        merged.node = mk(Op::Exp, termsTree(sum));
                        merged.den = false;
                        merged.isExp = true;
                        merged.power = 1.0L;
                        merged.terms = sum;
                        facs[i] = merged;
                        facs.erase(facs.begin() + static_cast<long>(j));
                    }
                    paired = fired = true;
                    break;
                }
            }
            if (!paired) break;
        }
        // Round 711: a remaining exp factor whose effective
        // power is not 1 (exp(u)^2, exp(u)^-1, 1/exp(u),
        // 1/exp(u)^2) folds into exp(power*u) in the numerator.
        if (fuseAll) {
            for (Fac& fc : facs) {
                if (!fc.isExp || fc.power == 1.0L) continue;
                const Id e = scaledExp(fc.terms, fc.power);
                if (e == NIL) continue;
                fc.node = e;
                fc.den = false;
                fc.power = 1.0L;
                fired = true;
            }
        }
        if (!fired) return root;
        Id num = NIL, den = NIL;
        for (const Fac& fc : facs) {
            Id& acc = fc.den ? den : num;
            acc = acc == NIL ? fc.node : mul(acc, fc.node);
        }
        Id r = num == NIL ? cst(1.0L) : num;
        if (den != NIL) r = dv(r, den);
        if (sign < 0) r = ng(r);
        return r;
    };
    std::function<Id(Id, int)> go = [&](Id i, int depth) -> Id {
        if (auto it = memo.find(i); it != memo.end()) return it->second;
        const Node nd = t[i];
        Id r = i;
        if (depth <= 64) {
            switch (nd.op) {
                case Op::Const: case Op::Var: case Op::VarY:
                case Op::VarYp: case Op::VarZ: case Op::VarU:
                case Op::Param: case Op::Int: case Op::Pw:
                case Op::Hyp2F1: case Op::CDilog: case Op::AppellF1:
                case Op::CGammaInc: case Op::SHyp2F1: case Op::SCHyp2F1:
                case Op::Dirac: case Op::SBessel: case Op::SHyp1F1:
                    break;  // leaf or payload subtree: untouched
                case Op::Neg: {
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = ng(a);
                    break;
                }
                case Op::PowI: {
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = ipw(a, nd.n);
                    // Round 711: lone exp(u)^n -> exp(n*u).
                    if (fuseAll && t[a].op == Op::Exp &&
                        nd.n != 0 && nd.n != 1) {
                        std::vector<Term> ts;
                        argTerms(t[a].a, 1, ts);
                        mergeTerms(ts);
                        const Id e = scaledExp(ts, nd.n);
                        if (e != NIL) r = e;
                    }
                    break;
                }
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min: {
                    const Id a = go(nd.a, depth + 1);
                    const Id b = go(nd.b, depth + 1);
                    if (a != nd.a || b != nd.b) {
                        if (nd.op == Op::Add) r = add(a, b);
                        else if (nd.op == Op::Sub) r = sub(a, b);
                        else if (nd.op == Op::Mul) r = mul(a, b);
                        else if (nd.op == Op::Div) r = dv(a, b);
                        else if (nd.op == Op::Pow) r = pw(a, b);
                        else r = mk(nd.op, a, b);
                    }
                    if (nd.op == Op::Mul || nd.op == Op::Div) r = tryProduct(r);
                    // Round 711: lone exp(u)^n with a constant
                    // integer exponent node, same fold as PowI.
                    if (fuseAll && nd.op == Op::Pow &&
                        t[a].op == Op::Exp && t[b].op == Op::Const) {
                        const long double e0 = t[b].v;
                        if (e0 != 0.0L && e0 != 1.0L &&
                            e0 == std::floor(e0) &&
                            std::fabs(e0) <= 1024.0L) {
                            std::vector<Term> ts;
                            argTerms(t[a].a, 1, ts);
                            mergeTerms(ts);
                            const Id e = scaledExp(ts, e0);
                            if (e != NIL) r = e;
                        }
                    }
                    break;
                }
                default: {  // unary function
                    const Id a = go(nd.a, depth + 1);
                    if (a != nd.a) r = mk(nd.op, a);
                    break;
                }
            }
        }
        memo[i] = r;
        return r;
    };
    const Id fused = go(f, 0);
    if (!fuseAll || fused == f) return fused;
    // Round 711: one like-term collection over the fused tree.
    // A sum is rebuilt only when two of its terms actually
    // merge (equal core factor multisets); every other node
    // keeps its exact previous form unless a child changed.
    std::unordered_map<Id, Id> cmemo;
    std::function<Id(Id, int)> collectGo = [&](Id i, int depth) -> Id {
        if (auto it = cmemo.find(i); it != cmemo.end()) return it->second;
        const Node nd = t[i];
        Id r = i;
        if (depth <= 64) {
            switch (nd.op) {
                case Op::Const: case Op::Var: case Op::VarY:
                case Op::VarYp: case Op::VarZ: case Op::VarU:
                case Op::Param: case Op::Int: case Op::Pw:
                case Op::Hyp2F1: case Op::CDilog: case Op::AppellF1:
                case Op::CGammaInc: case Op::SHyp2F1: case Op::SCHyp2F1:
                case Op::Dirac: case Op::SBessel: case Op::SHyp1F1:
                    break;  // leaf or payload subtree: untouched
                case Op::Neg: {
                    const Id a = collectGo(nd.a, depth + 1);
                    if (a != nd.a) r = ng(a);
                    break;
                }
                case Op::PowI: {
                    const Id a = collectGo(nd.a, depth + 1);
                    if (a != nd.a) r = ipw(a, nd.n);
                    break;
                }
                case Op::Add: case Op::Sub: {
                    const Id a = collectGo(nd.a, depth + 1);
                    const Id b = collectGo(nd.b, depth + 1);
                    r = nd.op == Op::Add ? add(a, b) : sub(a, b);
                    // Flatten the (child-collected) sum into
                    // signed coefficient-times-core terms.
                    std::vector<Term> ts;
                    std::function<void(Id, int)> flatSum =
                        [&](Id j, int sign) {
                            const Node jd = t[j];
                            if (jd.op == Op::Add) {
                                flatSum(jd.a, sign);
                                flatSum(jd.b, sign);
                                return;
                            }
                            if (jd.op == Op::Sub) {
                                flatSum(jd.a, sign);
                                flatSum(jd.b, -sign);
                                return;
                            }
                            long double coef = sign;
                            std::vector<Id> core;
                            std::function<void(Id)> flat =
                                [&](Id k) {
                                    if (t[k].op == Op::Mul) {
                                        flat(t[k].a); flat(t[k].b);
                                    } else if (t[k].op == Op::Const)
                                        coef *= t[k].v;
                                    else if (t[k].op == Op::Neg) {
                                        coef = -coef; flat(t[k].a);
                                    } else if (t[k].op == Op::Div &&
                                               t[t[k].b].op == Op::Const &&
                                               t[t[k].b].v != 0.0L) {
                                        coef /= t[t[k].b].v;
                                        flat(t[k].a);
                                    } else core.push_back(k);
                                };
                            flat(j);
                            ts.push_back({coef, core});
                        };
                    flatSum(r, 1);
                    if (ts.size() <= 512) {
                        std::vector<Term> out;
                        bool merged = false, bad = false;
                        for (const Term& tm : ts) {
                            if (!std::isfinite(tm.coef) ||
                                std::fabs(tm.coef) > 1.0e18L)
                                bad = true;
                            bool hit = false;
                            for (Term& o : out)
                                if (coreEq(o.core, tm.core)) {
                                    o.coef += tm.coef;
                                    hit = merged = true;
                                    break;
                                }
                            if (!hit) out.push_back(tm);
                        }
                        if (merged && !bad) {
                            Id sum = NIL;
                            for (const Term& o : out) {
                                if (o.coef == 0.0L) continue;
                                Id core = NIL;
                                for (Id id : o.core)
                                    core = core == NIL ? id
                                                       : mul(core, id);
                                const long double ac =
                                    std::fabs(o.coef);
                                Id term = core == NIL ? cst(ac)
                                          : ac == 1.0L ? core
                                          : mul(cst(ac), core);
                                if (sum == NIL)
                                    sum = o.coef >= 0.0L ? term
                                          : core == NIL ? cst(o.coef)
                                          : o.coef == -1.0L ? ng(core)
                                          : mul(cst(o.coef), core);
                                else
                                    sum = o.coef < 0.0L
                                              ? sub(sum, term)
                                              : add(sum, term);
                            }
                            r = sum == NIL ? cst(0.0L) : sum;
                        }
                    }
                    break;
                }
                case Op::Mul: case Op::Div: case Op::Pow:
                case Op::Hypot: case Op::Atan2:
                case Op::Max: case Op::Min: {
                    const Id a = collectGo(nd.a, depth + 1);
                    const Id b = collectGo(nd.b, depth + 1);
                    if (a != nd.a || b != nd.b) {
                        if (nd.op == Op::Mul) r = mul(a, b);
                        else if (nd.op == Op::Div) r = dv(a, b);
                        else if (nd.op == Op::Pow) r = pw(a, b);
                        else r = mk(nd.op, a, b);
                    }
                    break;
                }
                default: {  // unary function
                    const Id a = collectGo(nd.a, depth + 1);
                    if (a != nd.a) r = mk(nd.op, a);
                    break;
                }
            }
        }
        cmemo[i] = r;
        return r;
    };
    return collectGo(fused, 0);
}
// cancelOnly=true (part 25): f is a subexpression whose children
// were already processed; only a genuine GCD cancellation may
// rewrite it, otherwise f itself comes back (no simplifyTree,
// no expandPoly, no subexpression pass).

// Round 694: refold a tree parsed under noFoldConst (the simplify
// argument) back to exactly what the folding parse would have
// built: fully constant subtrees collapse through eval/evalL as
// mk does, plain ops rebuild through mk (shortcuts included), and
// special nodes (Int, Pw, kernel nodes carrying v/n) are copied
// with folded children so their payload survives.
// Round 1026: a node whose refolded children are the very same
// ids -- and where no construction shortcut (add/mul/dv/pw/ipw)
// would have changed the shape -- is returned as itself instead
// of a fresh copy. Only constant folding distinguishes the
// noFold parse tree from the folded one, so an untouched subtree
// already is what the folding parse would have built; keeping
// its identity preserves id-keyed registries built during the
// parse (the dmap entry int(d(F)) is recognised by, round 1025
// lost it and fell back to generic integration) and the payload
// of kernel nodes. SBessel/SHyp1F1 join the payload-copy list:
// the generic unary rebuild dropped their n/v (order/parameter
// index), so simplify(besselj(b,x)) after besselj(a,x) in one
// expression silently returned besselj(a,x).
inline Id Engine::foldConstTree(Id f) {
    std::unordered_map<Id, Id> memo;
    // Round 1045 (pre-debut robustness): a constant subtree whose
    // double fold is non-finite only because an intermediate
    // overflowed or underflowed double -- sqrt(1e200^2+1e200^2),
    // 1e200*1e200/1e200, sinh(1000)*exp(-1000), log(erfc(30)),
    // likewise with a bound parameter -- silently printed
    // inf/-nan (or made int() refuse a phantom singularity),
    // while --precise (evalL) had the finite value all along.
    // Rescue exactly that case: double non-finite, long double
    // finite and inside double range, becomes the Const. Every
    // other fold is byte-identical: honest inf (exp(1000),
    // gamma(172), 1/0), honest nan (log(-1), 0/0, inf-inf) and
    // symbolic forms keep their previous behaviour, because the
    // long double value is non-finite or out of double range
    // there too. Bound-parameter subtrees qualify only with no
    // free variable and no Int/Pw/Dirac payload (eval of an Int
    // node is quadrature, not a fold).
    auto boundNumeric = [&](Id root) {
        if (hasUnboundParam(root) || hasFreeVar(root, Op::VarY) ||
            hasFreeVar(root, Op::VarYp) || hasFreeVar(root, Op::VarZ) ||
            hasFreeVar(root, Op::VarU))
            return false;
        std::vector<Id> st{root};
        std::vector<char> seen(t.size(), 0);
        while (!st.empty()) {
            const Id j = st.back();
            st.pop_back();
            if (j >= t.size() || seen[j]) continue;
            seen[j] = 1;
            const Node jd = t[j];
            if (jd.op == Op::Int || jd.op == Op::Pw ||
                jd.op == Op::Dirac)
                return false;
            if (jd.op == Op::Const || jd.op == Op::Var ||
                jd.op == Op::VarY || jd.op == Op::VarYp ||
                jd.op == Op::VarZ || jd.op == Op::VarU ||
                jd.op == Op::Param)
                continue;
            st.push_back(jd.a);
            if (jd.op == Op::Add || jd.op == Op::Sub ||
                jd.op == Op::Mul || jd.op == Op::Div ||
                jd.op == Op::Pow || jd.op == Op::Hypot ||
                jd.op == Op::Atan2 || jd.op == Op::Max ||
                jd.op == Op::Min || jd.op == Op::Hyp2F1 ||
                jd.op == Op::CDilog || jd.op == Op::CGammaInc ||
                jd.op == Op::AppellF1 || jd.op == Op::SCHyp2F1)
                st.push_back(jd.b);
            if (jd.op == Op::SHyp2F1)
                for (Id q : symHypParams[static_cast<size_t>(jd.n)])
                    st.push_back(q);
            if (jd.op == Op::SBessel)
                st.push_back(symBesselParams[static_cast<size_t>(jd.n)]);
            if (jd.op == Op::SHyp1F1)
                for (Id q : symHyp1Params[static_cast<size_t>(jd.n)])
                    st.push_back(q);
            if (jd.op == Op::SCHyp2F1)
                for (Id q : symCHypParams[static_cast<size_t>(jd.n)])
                    st.push_back(q);
        }
        return true;
    };
    auto rescue = [&](Id i, Id& out) {
        const double v = eval(i);
        if (std::isfinite(v)) return false;
        const long double w = evalL(i);
        if (!std::isfinite(w) ||
            std::fabs(w) > std::numeric_limits<double>::max())
            return false;
        out = cst(w);
        return true;
    };
    std::function<Id(Id)> go = [&](Id i) -> Id {
        auto mi = memo.find(i);
        if (mi != memo.end()) return mi->second;
        const Node nd = t[i];
        Id r;
        if (nd.op == Op::Const || nd.op == Op::Var || nd.op == Op::VarY ||
            nd.op == Op::VarYp || nd.op == Op::VarZ || nd.op == Op::VarU ||
            nd.op == Op::Param)
            r = i;
        else if (!nd.hasX && !nd.hasY) {
            if (kPrecise)
                r = cst(evalL(i));
            else if (!rescue(i, r))
                r = cst(static_cast<long double>(eval(i)));
        } else if (!nd.hasX && !kPrecise && boundNumeric(i) &&
                   rescue(i, r)) {
            // rescued bound-parameter subtree, r already set
        } else {
            switch (nd.op) {
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min: {
                    const Id a = go(nd.a), b = go(nd.b);
                    bool shortcut = false;
                    if (nd.op == Op::Add)
                        shortcut = isC(a, 0) || isC(b, 0);
                    else if (nd.op == Op::Sub)
                        shortcut = isC(a, 0) || isC(b, 0);
                    else if (nd.op == Op::Mul)
                        shortcut = (isC(a, 0) &&
                                    !zeroSwallowsNonFinite(b)) ||
                                   (isC(b, 0) &&
                                    !zeroSwallowsNonFinite(a)) ||
                                   isC(a, 1) || isC(b, 1);
                    else if (nd.op == Op::Div)
                        shortcut = (isC(a, 0) && !isC(b, 0) &&
                                    !(t[b].op == Op::Const &&
                                      std::isnan(t[b].v)) &&
                                    !hasBoundInfParam(b)) ||
                                   isC(b, 1);
                    else if (nd.op == Op::Pow)
                        shortcut = t[b].op == Op::Const &&
                                   t[b].v == std::floor(t[b].v) &&
                                   std::abs(t[b].v) <= 318;
                    if (a == nd.a && b == nd.b && !shortcut)
                        r = i;
                    else if (nd.op == Op::Add) r = add(a, b);
                    else if (nd.op == Op::Sub) r = sub(a, b);
                    else if (nd.op == Op::Mul) r = mul(a, b);
                    else if (nd.op == Op::Div) r = dv(a, b);
                    else if (nd.op == Op::Pow) r = pw(a, b);
                    else r = mk(nd.op, a, b);
                    break;
                }
                case Op::PowI: {
                    const Id a = go(nd.a);
                    r = (a == nd.a && nd.n != 0 && nd.n != 1)
                            ? i : ipw(a, nd.n);
                    break;
                }
                case Op::Neg: {
                    const Id a = go(nd.a);
                    r = a == nd.a ? i : ng(a);
                    break;
                }
                case Op::Int: case Op::Pw: case Op::Dirac:
                case Op::Hyp2F1: case Op::CDilog: case Op::AppellF1:
                case Op::CGammaInc: case Op::SHyp2F1: case Op::SCHyp2F1:
                case Op::SBessel: case Op::SHyp1F1: {
                    const Id a = go(nd.a), b = go(nd.b), c = go(nd.c);
                    if (a == nd.a && b == nd.b && c == nd.c) {
                        r = i;
                    } else {
                        Node cp = nd;
                        cp.a = a; cp.b = b; cp.c = c;
                        cp.hasX = t[cp.a].hasX || t[cp.b].hasX ||
                                  t[cp.c].hasX ||
                                  nd.op == Op::Pw || nd.op == Op::Dirac;
                        // Parameter trees behind n also carry
                        // hasY (SHyp2F1/SBessel/SHyp1F1 kin);
                        // they do not change here, so keep it.
                        cp.hasY = nd.hasY || t[cp.a].hasY ||
                                  t[cp.b].hasY || t[cp.c].hasY;
                        t.push_back(cp);
                        r = static_cast<Id>(t.size() - 1);
                    }
                    break;
                }
                default: {  // unary functions
                    const Id a = go(nd.a);
                    r = a == nd.a ? i : mk(nd.op, a);
                    break;
                }
            }
        }
        // Round 1212: a refolded derivative node keeps its dmap
        // registration under the new id, so evaluation still routes
        // through derivValue (the refolded tree is the same function;
        // without this the identity was lost and d() cancellation
        // came back through the top-level refold).
        if (r != i) {
            const auto dit = dmap.find(i);
            if (dit != dmap.end()) dmap[r] = dit->second;
            if (derivBases.find(i) != derivBases.end())
                derivBases.insert(r);
        }
        memo.emplace(i, r);
        return r;
    };
    return go(f);
}

// Round 1026 (pre-debut robustness): identical-term cancellation
// at the expand/factor/d/int entries, reapplying round 1025
// (rejected: the refold rebuilt every node, int(d(F)) lost its
// dmap key and the --rand 500 checksum moved). The argument
// arrived unfolded (NoFoldGuard in atom()); cancel identical
// terms on that tree -- expand(exp(1000)-exp(1000)) was -nan,
// expand((a+b)^300-(a+b)^300) refused past the expansion cap,
// int(exp(1000)-exp(1000),0,1) refused as an unresolved
// singularity -- then refold. With nothing to cancel, the
// identity-preserving refold returns the argument node itself,
// so dispatch, dmap keys and printed forms stay byte-identical
// to the folding parse. Callers apply this to every argument
// (order/limits/k included, so constInt and a limit spelled
// exp(1000)-exp(1000) both see the folded/cancelled form) and
// restore folding before executing the operation itself.
inline Id Engine::identicalThenFold(Id f) {
    const bool saved = noFoldConst;
    noFoldConst = true;
    const Id pre = identicalTermSimplify(f);
    noFoldConst = false;
    const Id r = foldConstTree(pre);
    noFoldConst = saved;
    if (r != f) {  // round 1212: keep the derivative registration
        const auto dit = dmap.find(f);
        if (dit != dmap.end()) dmap[r] = dit->second;
        if (derivBases.find(f) != derivBases.end())
            derivBases.insert(r);
    }
    return r;
}

// Round 694 (heavy algebraic core, part 37): exact algebraic
// equality for constant expressions in a multiquadratic field.
// Constant folding has already turned sqrt(2) into a plain Const
// by the time simplify() sees the tree, so simplify(sqrt(2)^2-2)
// used to print 4.44e-16 and simplify(sqrt(2)*sqrt(3)-sqrt(6))
// likewise, while luckier shapes printed exact 0. Here a constant
// leaf that is not rational (ratFromConst) is recognised as
// +-sqrt(p/q) when its square lies within a few double ulps of a
// small-denominator rational -- a typed decimal such as
// 1.4142135623731 misses that window by two orders of magnitude
// and is refused. The whole constant tree is then evaluated
// exactly over Q(sqrt(d1), sqrt(d2), ...) with squarefree-kernel
// basis elements and overflow-checked Rat coefficients (round
// 682 machinery); division inverts through conjugates. The
// rewrite fires only when at least one radical leaf was used and
// the exact value is rational, and only after a numeric check
// against eval(f): irrational results, nested radicals such as
// sqrt(2+sqrt(3)), cbrt of a non-cube and every overflow keep the
// previous behaviour untouched.
// Round 695 (heavy algebraic core, part 38): the two debts round
// 694 declared. (1) A Pow exponent is now read as an exact
// rational from its tree -- (2)^(1/2) arrives as Pow(2, Div(1,2))
// under noFoldConst, not as a Const -- and any half exponent p/2
// works as sqrt(base)^p for rational base >= 0, while a general
// p/q works when the rational base is an exact q-th power
// ((27)^(2/3) = 9, (-8)^(1/3) = -2, q odd for negative base).
// (2) The rewrite is bottom-up over the whole simplify argument:
// any constant subtree whose exact value is rational (with a
// radical leaf used) is replaced by that constant, so composition
// works -- simplify(sin(sqrt(2)^2-2)) = 0 and
// simplify((sqrt(2)^2-2)+a) = a -- and the caller then refolds
// and runs the usual simplifyRat on the result. Subtrees without a radical
// leaf, irrational exact values and every refusal keep the
// previous tree node for node.
// Round 696 (heavy algebraic core, part 39): the cubic-field debt
// rounds 694/695 declared -- simplify(cbrt(2)*cbrt(4)-2) printed
// 4.44e-16. Basis elements are now sqrt(k)*cbrt(m) with k
// squarefree and m cubefree, closed under multiplication (cube
// factors extracted), so mixed quadratic/cubic products evaluate
// exactly in the same Elem arithmetic. cbrt of a rational and the
// p/3 Pow exponent normalise to coef*cbrt(m); a folded Const is
// also recognised as a cube root of a small-denominator rational
// within a few double ulps, the same window as the square root
// (a typed decimal misses it). Inversion: single term in closed
// form, pure multiquadratic by conjugates as before, and a pure
// cubic field Q(cbrt(m)) by Cramer's rule on {1, t, t^2}; a
// multi-term mixed sqrt+cbrt denominator still refuses. As
// before the rewrite fires only on an exact rational value with
// a radical leaf used, checked numerically -- formal arithmetic
// maps homomorphically to the reals, so a rational formal value
// is the true value regardless of basis independence.
// Round 698 (heavy algebraic core, part 41): the same exact
// evaluation now also rewrites a constant subtree that used a
// structural fraction (a Div node, or a Pow with negative or
// fractional exponent) even with no radical leaf, so
// simplify((2/3)^10-1024/59049), simplify(1/49*49-1) and
// simplify(10/3-3-1/3) print exact 0 instead of epsilons around
// 1e-16. A typed decimal alone does not qualify: 0.1+0.2-0.3 and
// 0.333333333333333*3-1 keep their previous epsilon, because the
// decimal as typed is not the small-denominator rational it sits
// near. The numeric-agreement guard is unchanged.
inline Id Engine::exactRadicalConst(Id f) {
    // (squarefree kernel k, cubefree kernel m) -> coef of sqrt(k)*cbrt(m)
    using Elem = std::map<std::pair<long long, long long>, Rat>;
    auto trim = [](Elem& e) {
        for (auto it = e.begin(); it != e.end();)
            if (it->second.p == 0) it = e.erase(it); else ++it;
    };
    std::function<bool(const Elem&, const Elem&, int, Elem&)> addE =
        [&](const Elem& a, const Elem& b, int sign, Elem& out) {
            out = a;
            for (const auto& [k, c] : b) {
                Rat s = sign < 0 ? Rat{-c.p, c.q} : c;
                auto it = out.find(k);
                if (it == out.end()) out.emplace(k, s);
                else if (!ratAdd(it->second, s, it->second)) return false;
            }
            trim(out);
            return out.size() <= 64;
        };
    // v = s^3 * kern with kern cubefree (v >= 1).
    auto cubeSplit = [](long long v, long long& s, long long& kern) {
        s = 1; kern = v;
        for (long long d = 2; d <= 1000000; d += d == 2 ? 1 : 2) {
            if (d > kern / d / d) break;  // d^3 > kern
            const long long d3 = d * d * d;
            while (kern % d3 == 0) { kern /= d3; s *= d; }
        }
    };
    std::function<bool(const Elem&, const Elem&, Elem&)> mulE =
        [&](const Elem& a, const Elem& b, Elem& out) {
            out.clear();
            for (const auto& [key1, c1] : a)
                for (const auto& [key2, c2] : b) {
                    const long long k1 = key1.first, m1 = key1.second;
                    const long long k2 = key2.first, m2 = key2.second;
                    const long long g = static_cast<long long>(ratGcd(
                        static_cast<unsigned long long>(k1),
                        static_cast<unsigned long long>(k2)));
                    if (k1 / g > (4LL << 40) / (k2 / g)) return false;
                    const long long kern = (k1 / g) * (k2 / g);
                    if (m1 > 1000000000000LL / m2) return false;
                    long long cs, mkern;
                    cubeSplit(m1 * m2, cs, mkern);
                    Rat c;
                    if (!ratMul(c1, c2, c) || !ratMul(c, Rat{g, 1}, c) ||
                        !ratMul(c, Rat{cs, 1}, c))
                        return false;
                    const auto k = std::make_pair(kern, mkern);
                    auto it = out.find(k);
                    if (it == out.end()) out.emplace(k, c);
                    else if (!ratAdd(it->second, c, it->second)) return false;
                    if (out.size() > 64) return false;
                }
            trim(out);
            return true;
        };
    std::function<bool(const Elem&, Elem&)> invE =
        [&](const Elem& a, Elem& out) -> bool {
            if (a.empty()) return false;  // division by exact zero
            if (a.size() == 1) {
                // 1/(c*sqrt(k)*cbrt(m)) = sqrt(k)*cbrt(m^2)/(c*k*m),
                // with the cube factor of m^2 extracted.
                const auto [k, m] = a.begin()->first;
                const Rat r = a.begin()->second;
                if (m > 1000000) return false;
                long long cs, mkern;
                cubeSplit(m * m, cs, mkern);
                Rat coef;
                if (!ratMul(Rat{cs, 1}, Rat{r.q, 1}, coef) ||
                    !ratMul(coef, Rat{1, k}, coef) ||
                    !ratMul(coef, Rat{1, m}, coef) ||
                    !ratMul(coef, Rat{1, r.p < 0 ? -r.p : r.p}, coef))
                    return false;
                if (r.p < 0) coef.p = -coef.p;
                out = {{std::make_pair(k, mkern), coef}};
                return true;
            }
            bool pureQuad = true, pureCubic = true;
            for (const auto& [key, c] : a) {
                if (key.second != 1) pureQuad = false;
                if (key.first != 1) pureCubic = false;
            }
            if (pureCubic) {
                // Inverse in Q(cbrt(m0)) on the basis {1, t, t^2}:
                // (a + b t + c t^2)(x + y t + z t^2) = 1 with
                // t^3 = m0 is a 3x3 rational system, solved by
                // Cramer's rule. The element may be written with
                // t = cbrt(m) or t = cbrt(m^2 normalised) for any
                // key m present; try both. Keys outside one such
                // field (cbrt(2) + cbrt(3)) refuse.
                long long mFirst = 1;
                for (const auto& [key, c] : a)
                    if (key.second != 1) { mFirst = key.second; break; }
                if (mFirst == 1 || mFirst > 1000000) return false;
                long long csq, mSq;
                cubeSplit(mFirst * mFirst, csq, mSq);
                for (const long long m0 : {mFirst, mSq}) {
                    if (m0 == 1) continue;
                    long long cs2, m0sq;
                    cubeSplit(m0 * m0, cs2, m0sq);
                    Rat av{}, bv{}, cv{};
                    bool fits = true;
                    for (const auto& [key, c] : a) {
                        if (key.second == 1) av = c;
                        else if (key.second == m0) bv = c;
                        else if (key.second == m0sq) cv = c;
                        else { fits = false; break; }
                    }
                    if (!fits) continue;
                    // Basis e1 = cbrt(m0), e2 = cbrt(m0sq) with
                    // e1^2 = A e2, e1 e2 = B, e2^2 = C e1; the
                    // extracted cube factors matter (m0 = 4:
                    // A = B = 2, C = 1, not A = 1, B = C = m0).
                    long long csB, kernB, csC, kernC;
                    cubeSplit(m0 * m0sq, csB, kernB);
                    cubeSplit(m0sq * m0sq, csC, kernC);
                    if (kernB != 1 || kernC != m0) continue;
                    const long long A = cs2, B = csB, C = csC;
                    // Rows: [a, B c, B b] [b, a, C c] [c, A b, a]
                    Rat Bc, Bb, Cc, Ab;
                    if (!ratMul(cv, Rat{B, 1}, Bc) ||
                        !ratMul(bv, Rat{B, 1}, Bb) ||
                        !ratMul(cv, Rat{C, 1}, Cc) ||
                        !ratMul(bv, Rat{A, 1}, Ab))
                        return false;
                    const Rat M[3][3] = {{av, Bc, Bb}, {bv, av, Cc},
                                         {cv, Ab, av}};
                    auto det3 = [&](const Rat (&X)[3][3], Rat& d) {
                        Rat t1, t2, t3, u1, u2, u3;
                        return ratMul(X[0][0], X[1][1], t1) &&
                               ratMul(t1, X[2][2], t1) &&
                               ratMul(X[0][1], X[1][2], t2) &&
                               ratMul(t2, X[2][0], t2) &&
                               ratMul(X[0][2], X[1][0], t3) &&
                               ratMul(t3, X[2][1], t3) &&
                               ratMul(X[0][2], X[1][1], u1) &&
                               ratMul(u1, X[2][0], u1) &&
                               ratMul(X[0][1], X[1][0], u2) &&
                               ratMul(u2, X[2][2], u2) &&
                               ratMul(X[0][0], X[1][2], u3) &&
                               ratMul(u3, X[2][1], u3) &&
                               ratAdd(t1, t2, d) && ratAdd(d, t3, d) &&
                               ratAdd(d, Rat{-u1.p, u1.q}, d) &&
                               ratAdd(d, Rat{-u2.p, u2.q}, d) &&
                               ratAdd(d, Rat{-u3.p, u3.q}, d);
                    };
                    Rat det;
                    if (!det3(M, det)) return false;
                    if (det.p == 0) continue;
                    Rat sol[3];
                    for (int col = 0; col < 3; ++col) {
                        Rat X[3][3];
                        for (int i = 0; i < 3; ++i)
                            for (int j = 0; j < 3; ++j)
                                X[i][j] = j == col
                                              ? Rat{i == 0 ? 1 : 0, 1}
                                              : M[i][j];
                        Rat dc;
                        if (!det3(X, dc) ||
                            !ratMul(dc, Rat{det.p < 0 ? -det.q : det.q,
                                            det.p < 0 ? -det.p : det.p},
                                    sol[col]))
                            return false;
                    }
                    out.clear();
                    if (sol[0].p) out[{1, 1}] = sol[0];
                    if (sol[1].p) out[{1, m0}] = sol[1];
                    if (sol[2].p) out[{1, m0sq}] = sol[2];
                    return true;
                }
                return false;
            }
            if (!pureQuad) return false;  // mixed multi-term: refuse
            // Split off a prime p dividing some kernel:
            // a = A + B*sqrt(p) with A, B p-free, then conjugate.
            long long p = 0;
            for (const auto& [key, c] : a) {
                const long long k = key.first;
                if (k == 1) continue;
                long long m = k;
                for (long long d = 2; d * d <= m && d <= 4000000; d += d == 2 ? 1 : 2)
                    if (m % d == 0) { p = d; break; }
                if (!p && m > 1) p = m;  // prime (or product of two big primes: split still valid only if p squarefree divisor; k squarefree and p|k keeps k/p squarefree)
                if (p) break;
            }
            if (!p) return false;
            Elem A, B;
            for (const auto& [key, c] : a) {
                const long long k = key.first;
                if (k % p == 0) B[{k / p, 1}] = c; else A[key] = c;
            }
            Elem A2, B2, den, conj, denInv;
            if (!mulE(A, A, A2) || !mulE(B, B, B2)) return false;
            for (auto& [key, c] : B2) if (!ratMul(c, Rat{p, 1}, c)) return false;
            if (!addE(A2, B2, -1, den)) return false;
            conj = A;
            for (const auto& [key, c] : B) {
                Rat s{-c.p, c.q};
                const auto kk = std::make_pair(key.first * p, 1LL);
                auto it = conj.find(kk);
                if (it == conj.end()) conj.emplace(kk, s);
                else if (!ratAdd(it->second, s, it->second)) return false;
            }
            trim(conj);
            if (!invE(den, denInv)) return false;
            return mulE(conj, denInv, out);
        };
    auto sqfreeSplit = [](long long v, long long& sq, long long& kern) {
        sq = 1; kern = v;
        for (long long d = 2; d * d <= kern && d <= 2000000; d += d == 2 ? 1 : 2)
            while (kern % (d * d) == 0) { kern /= d * d; sq *= d; }
    };
    // sqrt of a rational Rat >= 0 as an Elem; false past caps.
    std::function<bool(const Rat&, Elem&)> sqrtRat =
        [&](const Rat& r, Elem& out) {
            if (r.p < 0 || r.p > 1000000000000LL || r.q > 1000000000000LL)
                return false;
            if (r.p == 0) { out.clear(); return true; }
            long long s1, k1, s2, k2;
            sqfreeSplit(r.p, s1, k1);
            sqfreeSplit(r.q, s2, k2);
            const long long g = static_cast<long long>(ratGcd(
                static_cast<unsigned long long>(k1),
                static_cast<unsigned long long>(k2)));
            if (k1 / g > (4LL << 40) / (k2 / g)) return false;
            const long long kern = (k1 / g) * (k2 / g);
            Rat coef;
            if (!ratMul(Rat{s1, 1}, Rat{g, 1}, coef)) return false;
            long long den;
            if (!ratMulLL(s2, k2, den)) return false;
            coef = Rat{coef.p, den};
            const long long gg = static_cast<long long>(ratGcd(
                ratAbs(coef.p), static_cast<unsigned long long>(coef.q)));
            coef.p /= gg; coef.q /= gg;
            out = {{std::make_pair(kern, 1LL), coef}};
            return true;
        };
    // cbrt of a rational Rat (any sign) as coef*cbrt(m), m
    // cubefree; false past caps. Exact cubes stay rational;
    // otherwise the cubefree parts of numerator and denominator
    // must each be <= 1e6 and the normalised kernel <= 1e12.
    std::function<bool(const Rat&, Elem&)> cbrtRat =
        [&](const Rat& r, Elem& out) {
            if (r.p == 0) { out.clear(); return true; }
            if (r.p > 1000000000000LL || r.p < -1000000000000LL ||
                r.q > 1000000000000LL)
                return false;
            long long s1, m1, s2, m2;
            cubeSplit(r.p < 0 ? -r.p : r.p, s1, m1);
            cubeSplit(r.q, s2, m2);
            if (m1 == 1 && m2 == 1) {  // exact cube
                Rat coef;
                if (!ratMul(Rat{s1, 1}, Rat{1, s2}, coef)) return false;
                if (r.p < 0) coef.p = -coef.p;
                out = {{std::make_pair(1LL, 1LL), coef}};
                return true;
            }
            if (m1 > 1000000 || m2 > 1000000) return false;
            // cbrt(m1/m2) = cbrt(m1*m2^2)/m2, cube factor extracted.
            long long cs, mkern;
            cubeSplit(m1 * m2 * m2, cs, mkern);
            if (mkern > 1000000000000LL) return false;
            Rat coef;
            if (!ratMul(Rat{s1, 1}, Rat{cs, 1}, coef) ||
                !ratMul(coef, Rat{1, s2}, coef) ||
                !ratMul(coef, Rat{1, m2}, coef))
                return false;
            if (r.p < 0) coef.p = -coef.p;
            out = {{std::make_pair(1LL, mkern), coef}};
            return true;
        };
    bool usedRadical = false;
    bool usedFrac = false;  // round 698: structural Div / fractional Pow
    long long budget = 8192;
    std::unordered_map<Id, Elem> memo;
    std::unordered_set<Id> failed;
    std::unordered_set<Id> radicalMemo;  // nodes whose exact value used a radical
    std::unordered_set<Id> fracMemo;     // round 698: same, for a structural fraction
    std::function<bool(Id, int, Elem&)> ev;
    std::function<bool(Id, int, Elem&)> evRaw =
        [&](Id i, int depth, Elem& out) -> bool {
            if (depth > 64 || --budget < 0) return false;
            auto mi = memo.find(i);
            if (mi != memo.end()) { out = mi->second; return true; }
            if (failed.count(i)) return false;
            const Node nd = t[i];
            Elem a, b;
            bool ok = false;
            switch (nd.op) {
                case Op::Const: {
                    Rat r;
                    if (ratFromConst(nd.v, r)) {
                        out.clear();
                        if (r.p) out[{1, 1}] = r;
                        ok = true;
                        break;
                    }
                    const long double v = nd.v;
                    if (v == 0 || !std::isfinite(v)) break;
                    // Best p/q (q <= 10000) for v^power by
                    // convergents, accepted only within a few
                    // double ulps -- a typed decimal misses.
                    auto recognise = [&](int power, Rat& rr) {
                        long double pw = v;
                        for (int k = 1; k < power; ++k) pw *= v;
                        if (std::fabs(pw) > 1.0e12L) return false;
                        long double x = pw;
                        long long pm2 = 0, pm1 = 1, qm2 = 1, qm1 = 0,
                                  bp = 0, bq = 1;
                        for (int it = 0; it < 64; ++it) {
                            const long double fa = std::floor(x);
                            if (fa > 1.0e12L || fa < -1.0e12L) break;
                            const long double pn = fa * pm1 + pm2;
                            const long double qn = fa * qm1 + qm2;
                            if (std::fabs(pn) > 1.0e12L || qn > 10000.0L)
                                break;
                            bp = static_cast<long long>(pn);
                            bq = static_cast<long long>(qn);
                            pm2 = pm1; pm1 = bp; qm2 = qm1; qm1 = bq;
                            const long double frac = x - fa;
                            if (frac < 1.0e-18L) break;
                            x = 1.0L / frac;
                        }
                        if (bp == 0) return false;
                        const long double approx =
                            static_cast<long double>(bp) / bq;
                        const long double tol =
                            16.0L * 2.220446049250313e-16L *
                            (std::fabs(pw) > 1.0L ? std::fabs(pw) : 1.0L);
                        if (std::fabs(pw - approx) > tol) return false;
                        rr = Rat{bp, bq};
                        return true;
                    };
                    Rat rr;
                    if (recognise(2, rr) && sqrtRat(rr, out) &&
                        !(out.size() == 1 &&
                          out.begin()->first ==
                              std::make_pair(1LL, 1LL))) {
                        if (v < 0)
                            for (auto& [k, c] : out) c.p = -c.p;
                        usedRadical = true;
                        ok = true;
                        break;
                    }
                    // Round 696: folded cube root of a rational.
                    if (recognise(3, rr) && cbrtRat(rr, out) &&
                        !(out.size() == 1 &&
                          out.begin()->first ==
                              std::make_pair(1LL, 1LL))) {
                        usedRadical = true;
                        ok = true;
                        break;
                    }
                    break;
                }
                case Op::Add:
                    ok = ev(nd.a, depth + 1, a) && ev(nd.b, depth + 1, b) &&
                         addE(a, b, 1, out);
                    break;
                case Op::Sub:
                    ok = ev(nd.a, depth + 1, a) && ev(nd.b, depth + 1, b) &&
                         addE(a, b, -1, out);
                    break;
                case Op::Neg:
                    ok = ev(nd.a, depth + 1, a);
                    out = a;
                    for (auto& [k, c] : out) c.p = -c.p;
                    break;
                case Op::Mul:
                    ok = ev(nd.a, depth + 1, a) && ev(nd.b, depth + 1, b) &&
                         mulE(a, b, out);
                    break;
                case Op::Div: {
                    usedFrac = true;  // round 698
                    Elem inv;
                    ok = ev(nd.a, depth + 1, a) && ev(nd.b, depth + 1, b) &&
                         invE(b, inv) && mulE(a, inv, out);
                    break;
                }
                case Op::PowI: case Op::Pow: {
                    // Round 695: exponent as exact rational p/q from
                    // its tree (Div/Neg/Const/...), q == 1 integer
                    // power of any Elem, q == 2 as sqrt(base)^p for
                    // rational base >= 0, general q only when the
                    // rational base is an exact q-th power.
                    long long ep = 0, eq = 1;
                    if (nd.op == Op::PowI) ep = nd.n;
                    else {
                        Elem eb;
                        if (!ev(nd.b, depth + 1, eb)) break;
                        if (!(eb.empty() ||
                              (eb.size() == 1 && eb.begin()->first == std::make_pair(1LL, 1LL))))
                            break;  // irrational exponent: refuse
                        const Rat er = eb.empty() ? Rat{} : eb.begin()->second;
                        ep = er.p; eq = er.q;
                    }
                    if (ep > 64 || ep < -64 || eq > 64) break;
                    if (ep < 0 || eq > 1) usedFrac = true;  // round 698
                    if (!ev(nd.a, depth + 1, a)) break;
                    Elem base = a;
                    long long n = ep;
                    if (eq == 2) {
                        if (!(a.empty() ||
                              (a.size() == 1 && a.begin()->first == std::make_pair(1LL, 1LL))))
                            break;
                        const Rat r = a.empty() ? Rat{} : a.begin()->second;
                        if (ep < 0 && r.p == 0) break;
                        if (!sqrtRat(r, base)) break;  // r < 0 refused inside
                        usedRadical = true;
                    } else if (eq == 3) {
                        // Round 696: any p/3 exponent as cbrt(base)^p
                        // for rational base of either sign.
                        if (!(a.empty() ||
                              (a.size() == 1 &&
                               a.begin()->first ==
                                   std::make_pair(1LL, 1LL))))
                            break;
                        const Rat r = a.empty() ? Rat{} : a.begin()->second;
                        if (ep < 0 && r.p == 0) break;
                        if (!cbrtRat(r, base)) break;
                        usedRadical = true;
                    } else if (eq > 3) {
                        if (!(a.empty() ||
                              (a.size() == 1 && a.begin()->first == std::make_pair(1LL, 1LL))))
                            break;
                        const Rat r = a.empty() ? Rat{} : a.begin()->second;
                        if (r.p < 0 && eq % 2 == 0) break;
                        if (ep < 0 && r.p == 0) break;
                        // Exact eq-th root of |r.p| and r.q by binary
                        // search with overflow-checked powering.
                        auto iroot = [](long long v, long long q,
                                        long long& root) {
                            long long lo = 0, hi = v < 2 ? v : 1000000;
                            if (hi > v) hi = v;
                            while (lo < hi) {
                                const long long mid = lo + (hi - lo + 1) / 2;
                                long long pw = 1;
                                bool over = false;
                                for (long long k = 0; k < q; ++k) {
                                    if (mid != 0 && pw > v / mid) { over = true; break; }
                                    pw *= mid;
                                }
                                if (!over && pw <= v) lo = mid; else hi = mid - 1;
                            }
                            long long pw = 1;
                            for (long long k = 0; k < q; ++k) {
                                if (lo != 0 && pw > v / lo) return false;
                                pw *= lo;
                            }
                            if (pw != v) return false;
                            root = lo;
                            return true;
                        };
                        long long rp, rq;
                        if (!iroot(r.p < 0 ? -r.p : r.p, eq, rp) ||
                            !iroot(r.q, eq, rq))
                            break;  // not an exact q-th power
                        if (r.p < 0) rp = -rp;
                        base.clear();
                        if (rp) base[{1, 1}] = Rat{rp, rq};
                        usedRadical = true;
                    }
                    if (n < 0) {
                        Elem inv;
                        if (!invE(base, inv)) break;
                        base = inv;
                        n = -n;
                    }
                    out = {{std::make_pair(1LL, 1LL), Rat{1, 1}}};
                    ok = true;
                    while (n) {
                        if (n & 1) { Elem tmp; if (!mulE(out, base, tmp)) { ok = false; break; } out = tmp; }
                        n >>= 1;
                        if (n) { Elem tmp; if (!mulE(base, base, tmp)) { ok = false; break; } base = tmp; }
                    }
                    break;
                }
                case Op::Sqrt:
                    if (!ev(nd.a, depth + 1, a)) break;
                    if (!(a.empty() ||
                          (a.size() == 1 && a.begin()->first == std::make_pair(1LL, 1LL))))
                        break;  // nested radical: not this slice
                    ok = sqrtRat(a.empty() ? Rat{} : a.begin()->second, out);
                    if (ok) usedRadical = true;  // round 695: sqrt(4) counts too
                    break;
                case Op::Abs:
                    if (!ev(nd.a, depth + 1, a)) break;
                    if (!(a.empty() ||
                          (a.size() == 1 && a.begin()->first == std::make_pair(1LL, 1LL))))
                        break;
                    out = a;
                    if (!out.empty() && out.begin()->second.p < 0)
                        out.begin()->second.p = -out.begin()->second.p;
                    ok = true;
                    break;
                case Op::Cbrt: {
                    // Round 696: cbrt of any rational in caps, not
                    // only exact cubes.
                    if (!ev(nd.a, depth + 1, a)) break;
                    if (!(a.empty() ||
                          (a.size() == 1 &&
                           a.begin()->first ==
                               std::make_pair(1LL, 1LL))))
                        break;
                    ok = cbrtRat(a.empty() ? Rat{} : a.begin()->second,
                                 out);
                    if (ok) usedRadical = true;
                    break;
                }
                default:
                    break;
            }
            if (ok) memo.emplace(i, out);
            else failed.insert(i);
            return ok;
        };
    // Per-node radical tracking: a memo hit must re-report that the
    // subtree used a radical leaf, or a parent attempted after its
    // children (bottom-up rewrite) would see a rational value with
    // usedRadical still false and refuse the rewrite.
    ev = [&](Id i, int depth, Elem& out) -> bool {
        auto mi = memo.find(i);
        if (mi != memo.end()) {
            out = mi->second;
            if (radicalMemo.count(i)) usedRadical = true;
            if (fracMemo.count(i)) usedFrac = true;
            return true;
        }
        const bool saved = usedRadical;
        const bool savedFrac = usedFrac;
        usedRadical = false;
        usedFrac = false;
        const bool ok = evRaw(i, depth, out);
        const bool nodeUsed = usedRadical;
        const bool nodeFrac = usedFrac;
        usedRadical = saved || nodeUsed;
        usedFrac = savedFrac || nodeFrac;
        if (ok && nodeUsed) radicalMemo.insert(i);
        if (ok && nodeFrac) fracMemo.insert(i);
        return ok;
    };
    // Round 695: bottom-up rewrite. Children first, then try this
    // node if it is a constant subtree; a node is replaced only by
    // an exact rational value that used a radical leaf and agrees
    // numerically with eval(). Rebuild only along changed paths, so
    // an argument with no exact-radical subtree comes back as the
    // identical root id and the caller runs the old path untouched.
    std::unordered_map<Id, Id> rwMemo;
    // Round 698: nodes rebuilt from, or replaced by, an exact
    // rewrite. A rewritten Div becomes a plain Const, erasing the
    // structural fraction its parent would have seen, so the
    // parent qualifies through this set instead -- a typed decimal
    // leaf is never in it.
    std::unordered_set<Id> exactIds;
    std::function<Id(Id, int)> rw = [&](Id i, int depth) -> Id {
        auto mi = rwMemo.find(i);
        if (mi != rwMemo.end()) return mi->second;
        const Node nd = t[i];
        Id r = i;
        if (depth <= 512) {
            Id ca = nd.a, cb = nd.b;
            bool known = true, binary = false;
            switch (nd.op) {
                case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                case Op::Pow: case Op::Hypot: case Op::Atan2:
                case Op::Max: case Op::Min:
                    binary = true;
                    ca = rw(nd.a, depth + 1);
                    cb = rw(nd.b, depth + 1);
                    break;
                case Op::Neg: case Op::PowI:
                case Op::Sin: case Op::Cos: case Op::Tan: case Op::Exp:
                case Op::Ln: case Op::Sqrt: case Op::Abs: case Op::Atan:
                case Op::Sinh: case Op::Cosh: case Op::Tanh:
                case Op::Asin: case Op::Acos: case Op::Erf: case Op::Cbrt:
                case Op::Erfi: case Op::Ei: case Op::Li: case Op::Si:
                case Op::Ci: case Op::Dilog: case Op::Clausen:
                case Op::FresnelC: case Op::FresnelS: case Op::Asinh:
                case Op::Acosh: case Op::Atanh: case Op::Log1p:
                case Op::Expm1: case Op::Floor: case Op::LambertW:
                case Op::LambertWm1:
                    ca = rw(nd.a, depth + 1);
                    break;
                default:
                    known = false;  // leaves and payload nodes: untouched
                    break;
            }
            const bool childExact =
                known && (exactIds.count(ca) ||
                          (binary && exactIds.count(cb)));
            if (known && (ca != nd.a || cb != nd.b)) {
                switch (nd.op) {
                    case Op::Add: r = add(ca, cb); break;
                    case Op::Sub: r = sub(ca, cb); break;
                    case Op::Mul: r = mul(ca, cb); break;
                    case Op::Div: r = dv(ca, cb); break;
                    case Op::Pow: r = pw(ca, cb); break;
                    case Op::PowI: r = ipw(ca, nd.n); break;
                    case Op::Neg: r = ng(ca); break;
                    default: r = binary ? mk(nd.op, ca, cb) : mk(nd.op, ca); break;
                }
            }
            // Exact attempt on the (possibly rebuilt) constant subtree.
            if (known && !t[r].hasX && !t[r].hasY && t[r].op != Op::Const) {
                Elem e;
                usedRadical = false;
                usedFrac = false;
                if (ev(r, 0, e) &&
                    (usedRadical || usedFrac || childExact) &&
                    (e.empty() ||
                     (e.size() == 1 && e.begin()->first == std::make_pair(1LL, 1LL)))) {
                    const Rat v = e.empty() ? Rat{} : e.begin()->second;
                    const long double exact =
                        static_cast<long double>(v.p) /
                        static_cast<long double>(v.q);
                    const long double numeric = eval(r);
                    if (std::isfinite(numeric) &&
                        std::fabs(exact - numeric) <=
                            1.0e-9L * (std::fabs(numeric) > 1.0L
                                           ? std::fabs(numeric) : 1.0L)) {
                        r = cst(exact);
                        exactIds.insert(r);
                    }
                }
            }
            if (childExact) exactIds.insert(r);
        }
        rwMemo.emplace(i, r);
        return r;
    };
    // Round 698 rescue fix: rebuilds must not constant-fold. The
    // caller clears noFoldConst before calling, so a rebuilt
    // Mul(Const(1/49), 49) folded straight to an epsilon Const
    // and the exact attempt below it never ran (op == Const).
    // With folding off the rebuilt node stays a tree, the exact
    // attempt fires, and the caller's foldConstTree refolds
    // whatever survives, exactly as before.
    const bool savedNoFold = noFoldConst;
    noFoldConst = true;
    const Id out = rw(f, 0);
    noFoldConst = savedNoFold;
    return out;
}

template <typename T> inline Id Engine::simplifyRatT(Id f, bool cancelOnly) {
    if (!cancelOnly) {
        // Part 22: sign identities first (sqrt(a^2) -> abs(a),
        // ln(exp(a)) -> a, ...; see simplifyTree), so simplify()
        // reaches them too, not only antiderParam results.
        f = simplifyTree(f);
        // Part 25: cancel common factors in subexpressions
        // (inside sin/ln/sqrt/...) before the whole-expression
        // pass below.
        f = cancelSubRatT<T>(f);
        f = inverseSimplify(f);  // round 712: exp(ln(u)) = u and kin
        f = paritySimplify(f);  // round 708: f(-u) = -f(u) / f(u)
        f = pythagSimplify(f);  // rounds 705/709: Pythagorean identities
        f = expProdSimplify(f);  // round 706: exp(u)*exp(-u) = 1
    }
    // Symbolic parameters: GCD cancellation over the atoms (part 23),
    // falling back to expandPoly (part 2). The numeric GCD paths
    // below read a Param coefficient as 0, so they must not run
    // directly on a parametric f.
    if (hasParam(f)) return simplifyRatParamT<T>(f, cancelOnly);
    std::vector<T> N, D;
    if (!ratCoefT<T>(f, N, D)) {
        // Round 688 (heavy algebraic core, part 31): a pure-x
        // expression ratCoefT cannot read (atoms such as sin(x),
        // abs(x), sqrt(x)) collects through expandPoly, exactly as
        // the parameter path and (since round 685) the y/z path do.
        // Before this, simplify(sin(x)+sin(x)) came back unchanged
        // while simplify(sin(a)+sin(a)) collected to 2*sin(a).
        // cancelOnly (subexpression mode) never expands, and a
        // guard hit inside expandPoly returns f unchanged.
        if (!t[f].hasY) return cancelOnly ? f : expandPoly(f);
        Id r = simplifyRat2T<T>(f);  // part 16: multivariate GCD in x, y
        if (r != f) return r;
        r = simplifyRat3T<T>(f);  // part 34: general GCD in x, y, z
        if (r != f) return r;
        r = simplifyRatSep3T<T>(f);  // part 15: rational in x, y, z
        if (r != f) return r;
        // Round 703 (heavy algebraic core, part 45): the pure x/y/z
        // GCD routes are not symmetric in the slots -- the same
        // asymmetry round 702 worked around for parameters. A
        // common factor that does not involve the last slot, with
        // the remaining variable as content, refused here:
        // simplify((z*x+z*y)/(x+y)) and
        // simplify((z^2-x*z)/(z-x)) came back uncancelled while
        // simplify((x*y+x*z)/(y+z)) cancelled. Retry the same
        // validated routes (2T/3T/Sep3, each exact-division and
        // point checked) under the five nontrivial permutations
        // of x/y/z and rename back; a permutation is a ring
        // isomorphism, so an accepted attempt is an identity in
        // the original variables. Only after every route above
        // refused, so anything that cancelled before is
        // byte-identical. Guards: a quotient must be present
        // (a polynomial has nothing to cancel), at least two of
        // x/y/z free, and no y' or u (differential unknowns, not
        // indeterminates -- permuting y would strand them).
        if (!hasFreeVar(f, Op::VarYp) && !hasFreeVar(f, Op::VarU)) {
            const int nfree = (hasFreeVar(f, Op::Var) ? 1 : 0) +
                              (hasFreeVar(f, Op::VarY) ? 1 : 0) +
                              (hasFreeVar(f, Op::VarZ) ? 1 : 0);
            bool hasDiv = false;
            {
                std::vector<Id> st{f};
                std::unordered_set<Id> seen;
                while (!st.empty() && !hasDiv) {
                    const Id j = st.back();
                    st.pop_back();
                    if (j >= t.size() || !seen.insert(j).second) continue;
                    const Node nd = t[j];
                    if (nd.op == Op::Div ||
                        (nd.op == Op::PowI && nd.n < 0))
                        hasDiv = true;
                    else if (nd.op != Op::Const && nd.op != Op::Var &&
                             nd.op != Op::VarY && nd.op != Op::VarZ &&
                             nd.op != Op::Int) {
                        st.push_back(nd.a);
                        if (nd.op == Op::Add || nd.op == Op::Sub ||
                            nd.op == Op::Mul || nd.op == Op::Pow ||
                            nd.op == Op::Hypot || nd.op == Op::Atan2 ||
                            nd.op == Op::Max || nd.op == Op::Min)
                            st.push_back(nd.b);
                    }
                }
            }
            if (nfree >= 2 && hasDiv) {
                static const Id slotId[3] = {X, Y, Z};
                // perm[v] = slot original variable v is renamed to.
                static const int perms[5][3] = {{2, 1, 0}, {1, 0, 2},
                                                {0, 2, 1}, {1, 2, 0},
                                                {2, 0, 1}};
                for (const auto& perm : perms) {
                    Id repl[3], back[3];
                    for (int v = 0; v < 3; ++v) {
                        repl[v] = slotId[perm[v]];
                        back[perm[v]] = slotId[v];
                    }
                    const Id g = substVars(f, repl, 7);
                    Id attempt = simplifyRat2T<T>(g);
                    if (attempt == g) attempt = simplifyRat3T<T>(g);
                    if (attempt == g) attempt = simplifyRatSep3T<T>(g);
                    if (attempt != g) return substVars(attempt, back, 7);
                }
            }
        }
        if (cancelOnly) return f;
        // Round 685 (heavy algebraic core, part 28): no GCD
        // cancellation in y/z -- collect the polynomial, exactly
        // as the parameter path above falls back to expandPoly.
        // Before this, simplify(y+y) and the exact cancellation
        // simplify((y/3+1/3)^10-(y+1)^10/59049) came back
        // unchanged while the same shapes in a parameter (or with
        // one present) collected to 2*a and 0; the exact-rational
        // collection of round 682 now reaches y/z too. A guard
        // hit inside expandPoly returns f unchanged, and
        // cancelOnly (subexpression mode) never expands.
        return expandPoly(f);
    }
    ptrim(N);
    ptrim(D);
    if (N.size() > 65 || D.size() > 65) return f;
    if (pzero(D)) return f;  // should not happen (ratCoefT refuses D=0)
    if (pzero(N)) return cst(T(0));
    // Round 688 (heavy algebraic core, part 31): a univariate-x
    // polynomial (nothing to cancel) or a rational function with
    // trivial GCD still collects through expandPoly when this is
    // the whole-expression pass, mirroring the parameter and y/z
    // fallbacks. Before this, simplify((x/3+1/3)^10-(x+1)^10/59049)
    // evaluated to -3.55e-15 at x=3 instead of the exact 0 the
    // exact-rational collection of round 682 gives, and
    // simplify((x+1)*(x-1)) stayed factored while the y and
    // parameter forms collected. cancelOnly never expands; a
    // guard hit inside expandPoly returns f unchanged, so
    // simplify((x+1)^300) keeps its written form. A GCD failure
    // (empty G) still returns f: failure is not triviality.
    if (D.size() <= 1) return cancelOnly ? f : expandPoly(f);
    std::vector<T> G = polyGCDT<T>(N, D);
    if (G.empty()) return f;  // GCD failure
    if (G.size() <= 1) return cancelOnly ? f : expandPoly(f);
    const T scN = polyNormT<T>(N), scD = polyNormT<T>(D);
    auto qN = polyDivModT<T>(N, G);
    auto qD = polyDivModT<T>(D, G);
    if (!qN.second.empty() && !pzero(qN.second) && polyNormT<T>(qN.second) > T(1e-9) * scN) return f;
    if (!qD.second.empty() && !pzero(qD.second) && polyNormT<T>(qD.second) > T(1e-9) * scD) return f;
    std::vector<T> Np = qN.first, Dp = qD.first;
    ptrim(Np);
    ptrim(Dp);
    if (Dp.empty() || Dp.back() == T(0)) return f;
    const T lc = Dp.back();  // D' monic (value preserved: N' and D' divided by lc)
    for (T& v : Np) v /= lc;
    for (T& v : Dp) v /= lc;
    ptrim(Np);
    ptrim(Dp);
    if (Dp.size() <= 1) return fromCoefT<T>(Np, 0);
    return dv(fromCoefT<T>(Np, 0), fromCoefT<T>(Dp, 0));
}
inline Id Engine::simplifyRat(Id f) { return simplifyRatT<double>(f); }
inline Id Engine::simplifyRatL(Id f) { return simplifyRatT<long double>(f); }

// ======== item 11 (algebraic core), part 6: factor(f[,k]) ========
// Product validation for factorisation (item 3, part 33): does
// mult * prod(fac) reproduce target coefficient-wise within
// tol*scale? Multiplying the factors sequentially is badly
// conditioned when the roots sit on a circle: for x^64-1 the
// partial products reach L1 coefficient norm ~1e9 while the result
// is x^64-1, so rounding amplified through the chain leaves a
// ~1e-5 coefficient error even in long double -- past the 1e-6
// validation tolerance, and factor(x^63-1) / factor(x^64-1)
// refused cleanly although the roots themselves are accurate.
// Pairing factors with opposite root sums (sort by -coef[d-1],
// pair the extremes, repeat) keeps the partial products small:
// the same product then lands within ~4e-15 in double (measured),
// and neutrally on Wilkinson-50 and random-root cases. The
// sequential product stays as a fallback, so every acceptance
// from before is preserved exactly; pairing only adds the cases
// sequential rounding was blocking. Validation only -- the factor
// list itself never changes.
namespace {
template <typename T> inline bool factorProdMatches(
        const std::vector<std::vector<T>>& fac,
        const std::vector<T>& target, T mult, T scale, T tol) {
    auto check = [&](const std::vector<T>& prod) {
        if (prod.size() != target.size()) return false;
        for (std::size_t k = 0; k < target.size(); ++k)
            if (std::abs(mult * prod[k] - target[k]) > tol * scale)
                return false;
        return true;
    };
    if (fac.empty()) return check(std::vector<T>{T(1)});
    std::vector<std::vector<T>> lvl = fac;
    auto rootSum = [](const std::vector<T>& f) {
        if (f.size() < 2 || f.back() == T(0)) return T(0);
        const T s = -f[f.size() - 2] / f.back();
        return std::isfinite(s) ? s : T(0);
    };
    while (lvl.size() > 1) {
        std::sort(lvl.begin(), lvl.end(),
                  [&](const std::vector<T>& a, const std::vector<T>& b) {
                      return rootSum(a) < rootSum(b);
                  });
        std::vector<std::vector<T>> nxt;
        std::size_t i = 0, j = lvl.size() - 1;
        while (i < j) {
            nxt.push_back(Engine::pmul(lvl[i], lvl[j]));
            ++i;
            --j;
        }
        if (i == j) nxt.push_back(lvl[i]);
        lvl = std::move(nxt);
    }
    if (check(lvl[0])) return true;
    std::vector<T> prod{T(1)};
    for (const auto& fv : fac) prod = Engine::pmul(prod, fv);
    return check(prod);
}
}  // namespace

// Factor a polynomial over the reals into monic irreducible factors
// (linear x-r and quadratic x^2+px+q), counting multiplicity:
// factorPolyT returns the leading coefficient lc and the factor list
// (each factor repeated by its multiplicity), in deterministic order
// -- linears by increasing root, then quadratics by increasing real
// part. Algorithm: Yun squarefree factorisation (polySqfreeT, which
// separates the multiplicities) + roots of each squarefree factor by
// Durand-Kerner (polyRootsDKT; the roots are simple, so DK converges
// well) + grouping into linears/quadratics as in ratIntegratePFT. Each
// step is validated (product of factors == squarefree factor and total
// product * lc == original polynomial); any failure returns false and
// the caller returns f unchanged. It is not the forbidden polynomial-
// parts rule (rounds 7/8) -- it is polynomial algebra, with no cancelling
// expansion. Guards: degree 1..maxDeg (item 3, part 16: raised from
// 20 to 40; part 32: the univariate CLI passes 64, integration and
// multivariate callers keep 40; DK takes the cap as a parameter so
// integration paths keep 20). Every path validates the product of
// the factors against P, so past the cap -- or whenever validation
// fails -- the refusal is clean, never a plausible wrong factor list.
template <typename T> inline bool Engine::factorPolyCoreT(const std::vector<T>& P, T& lc,
                                              std::vector<std::vector<T>>& fac,
                                              int maxDeg) {
    std::vector<T> Pm = P;
    ptrim(Pm);
    const int d = static_cast<int>(Pm.size()) - 1;
    if (d < 1 || d > maxDeg) return false;
    lc = Pm.back();
    if (lc == T(0) || !std::isfinite(lc)) return false;
    for (T& v : Pm) v /= lc;  // monic
    fac.clear();
    const T sc = std::max(T(1), polyNormT<T>(Pm));
    if (d == 1) {  // linear: a single factor (x + c0)
        fac.push_back(Pm);
        return true;
    }
    std::vector<std::pair<std::vector<T>, int>> sqf;
    if (!polySqfreeT<T>(Pm, sqf)) {
        // Yun failed (numerical Euclid at high degree, e.g.
        // (x-1)(x^5+2)(x^5+3) or (x^5+2x^4+3x^3+4x^2+5x+7)(x^5+3)
        // -- DK converges well in these cases): try DK directly on the
        // monic polynomial, as if it were squarefree (same fallback as
        // polyComplexRootsT). If there is a multiple root, DK fails
        // (den -> 0) or product validation rejects --
        // same behaviour as before (false), without touching the cases
        // that passed Yun.
        sqf = {{Pm, 1}};
    }
    const T rtol = T(1e-8);  // same tolerance as ratIntegratePFT
    // Root validation (part 39): Yun can merge two very close simple
    // roots (gap ~1e-6, e.g. -7 and -6.99999878 in (x^7+823542)(x+7),
    // z=7 slice of (x^7+y^7+z^7)(x+y+z+1)) into a spurious factor of
    // multiplicity 2 -- the Euclid remainder and the direct division
    // of part 38 do not tell the pair from a true double root, because
    // P(m) and P'(m) at the midpoint m are quadratic in the gap
    // (~3e-7, below 1e-12*scale). The DK roots of the original
    // polynomial do tell: a true double root comes back twice,
    // coincident, and the simple pair comes back separated by the gap.
    // If some part with mult == 2 has no two coincident DK roots
    // (within 1e-8*(1+|m|)), discard Yun and use the squarefree
    // fallback (direct DK recovers the simple roots). Fail-soft: if
    // DK fails, keep Yun.
    // Item 3, part 17: only mult == 2 parts are tested, and against
    // DK roots of Pm deflated by the mult >= 3 parts. A root of
    // multiplicity m >= 3 comes back from DK as a cluster spread
    // ~eps^(1/m) wide, so the coincidence test is meaningless there
    // -- it discarded good Yun results ((x^2+x+1)^12..^20,
    // (x-1)^5(x^2+1)^10 refused cleanly) and the cluster pollutes
    // the double roots sharing the polynomial ((x^2+x+1)^3(x-2)^2
    // refused). Deflating the claimed high-multiplicity parts out
    // of Pm leaves a polynomial whose roots are simple or double,
    // where DK is accurate and the part-39 test keeps its teeth.
    // A spurious merge into mult >= 3 would need 3+ simple roots
    // within a gap whose residuals already pass Yun's divisions;
    // the total product validation below still bounds the error.
    {
        bool hasMult2 = false;
        for (const auto& sq : sqf) if (sq.second == 2) { hasMult2 = true; break; }
        if (hasMult2) {
            std::vector<T> pTest = Pm;
            bool deflated = false;
            {
                std::vector<T> defl{T(1)};
                for (const auto& sq : sqf)
                    if (sq.second >= 3)
                        for (int m = 0; m < sq.second; ++m) defl = pmul(defl, sq.first);
                if (defl.size() > 1) {
                    auto dv = polyDivModT<T>(Pm, defl);
                    if (pzero(dv.second) || polyNormT<T>(dv.second) <= T(1e-9) * sc) {
                        pTest = dv.first;
                        deflated = true;
                    }
                }
            }
            std::vector<std::complex<T>> z;
            if (polyRootsDKT<T>(pTest, z, maxDeg)) {
                bool spurious = false;
                for (const auto& sq : sqf) {
                    if (sq.second != 2 || spurious) continue;
                    const std::vector<T>& g = sq.first;
                    std::vector<std::complex<T>> zg;
                    if (g.size() == 2) {
                        zg.push_back(std::complex<T>(-g[0] / g[1], T(0)));
                    } else if (!polyRootsDKT<T>(g, zg, maxDeg)) { spurious = true; break; }
                    for (const auto& m : zg) {
                        const T tol = (deflated ? T(2e-7) : T(1e-8)) * (T(1) + std::abs(m));
                        std::vector<std::complex<T>> near;
                        for (const auto& r : z) if (std::abs(r - m) <= tol) near.push_back(r);
                        if (near.size() < 2) { spurious = true; break; }
                        // (part 43) Mutual distance: two coincident DK
                        // roots (a true double root) sit ~1e-10 apart with
                        // the long polishing of part 43; a close simple pair
                        // (e.g. -7 and -6.99999998, gap 2e-8, in
                        // (x^9+40353606)(x+7)) stays separated by the gap --
                                            // and both fall within tol of m, so the count alone
                        // does not distinguish. If the two closest are more
                        // than 1e-9*(1+|m|) apart, Yun's "double factor" is
                        // spurious: discard Yun and direct DK recovers the
                        // simple roots.
                        T best = std::abs(near[0] - near[1]);
                        for (std::size_t a = 0; a < near.size(); ++a)
                            for (std::size_t b = a + 1; b < near.size(); ++b)
                                best = std::min(best, std::abs(near[a] - near[b]));
                        if (best > (deflated ? T(1e-7) : T(1e-9)) * (T(1) + std::abs(m))) { spurious = true; break; }
                    }
                }
                if (spurious) sqf = {{Pm, 1}};
            }
        }
    }
    for (const auto& sq : sqf) {
        const std::vector<T>& fi = sq.first;
        const int mult = sq.second;
        const int di = static_cast<int>(fi.size()) - 1;
        std::vector<std::vector<T>> fiFac;
        if (di == 1) {
            fiFac.push_back(fi);
        } else {
            std::vector<std::complex<T>> z;
            if (!polyRootsDKT<T>(fi, z, maxDeg)) return false;
            std::vector<char> used(static_cast<std::size_t>(di), 0);
            for (int i = 0; i < di; ++i) {
                if (used[static_cast<std::size_t>(i)]) continue;
                const std::complex<T> zi = z[static_cast<std::size_t>(i)];
                if (std::abs(zi.imag()) <= rtol * (T(1) + std::abs(zi))) {
                    fiFac.push_back({-zi.real(), T(1)});
                    used[static_cast<std::size_t>(i)] = 1;
                } else {
                    int j = -1;
                    for (int k = i + 1; k < di; ++k) {
                        if (used[static_cast<std::size_t>(k)]) continue;
                        const std::complex<T> zk = z[static_cast<std::size_t>(k)];
                        if (std::abs(zk.real() - zi.real()) <= rtol * (T(1) + std::abs(zi)) &&
                            std::abs(zk.imag() + zi.imag()) <= rtol * (T(1) + std::abs(zi))) { j = k; break; }
                    }
                    if (j < 0) return false;  // complex root without conjugate
                    const T a = zi.real(), b = std::abs(zi.imag());
                    fiFac.push_back({a * a + b * b, T(-2) * a, T(1)});
                    used[static_cast<std::size_t>(i)] = 1;
                    used[static_cast<std::size_t>(j)] = 1;
                }
            }
            {  // validation: the product of factors reproduces fi
                // (part 33: paired product, sequential fallback)
                const T scf = std::max(T(1), polyNormT<T>(fi));
                if (!factorProdMatches<T>(fiFac, fi, T(1), scf, T(1e-6)))
                    return false;
            }
        }
        for (int m = 0; m < mult; ++m)
            for (const auto& fv : fiFac) fac.push_back(fv);
    }
    // Deterministic order: linears by increasing root, then
    // quadratics by increasing real part (p = -2a) and increasing q.
    std::sort(fac.begin(), fac.end(), [](const std::vector<T>& a, const std::vector<T>& b) {
        const bool al = a.size() == 2, bl = b.size() == 2;
        if (al != bl) return al;  // linears first
        if (al) return -a[0] < -b[0];
        if (a[1] != b[1]) return a[1] > b[1];
        return a[0] < b[0];
    });
    {  // total validation: lc * product of factors == P
        // (part 33: paired product, sequential fallback)
        const std::vector<T> target(P.begin(),
                                    P.begin() + static_cast<std::ptrdiff_t>(Pm.size()));
        if (!factorProdMatches<T>(fac, target, lc, sc, T(1e-6)))
            return false;
    }
    return true;
}

// Exact modular Yun (item 3, part 21): mixed high multiplicities at
// large coefficient scale ((x^2+2x+2)^13(x+3)^3, coefficients ~1e10;
// (x+1)^20(x+2)^20, ~5e14) defeat Euclid/Yun in double AND in long
// double -- the remainder noise (~1e-12 of scale even in long double,
// measured) swamps the 1e-12 GCD validation, so the GCD is rejected
// or truncated and factorisation refuses cleanly. When the
// coefficients are exact integers, Yun over finite fields is exact
// (non-monic case via the classic monic scaling, part 22): run it
// modulo several
// primes just below 2^26 (residue products fit in 64 bits, no
// extension types), keep the primes agreeing on the (multiplicity,
// degree) pattern (a prime dividing the discriminant or a factor
// difference is a bad prime and disagrees), recover the monic
// integer squarefree parts by Garner/CRT (product of 8 primes
// ~4e62, far beyond any coefficient a double factor could carry),
// and verify prod f_i^i == P exactly modulo a fresh prime before
// factoring each squarefree part with the usual core. Any mismatch
// refuses cleanly. Retry-only: cases that already factored never
// reach here and stay byte-identical.
namespace {
using ModPoly = std::vector<std::int64_t>;
inline void modTrim(ModPoly& a) { while (a.size() > 1 && a.back() == 0) a.pop_back(); }
inline std::int64_t modPowI(std::int64_t a, std::int64_t e, std::int64_t p) {
    std::int64_t r = 1 % p;
    a %= p;
    while (e > 0) { if (e & 1) r = r * a % p; a = a * a % p; e >>= 1; }
    return r;
}
inline std::pair<ModPoly, ModPoly> modDivMod(ModPoly a, const ModPoly& b, std::int64_t p) {
    modTrim(a);
    const int db = static_cast<int>(b.size()) - 1;
    if (static_cast<int>(a.size()) - 1 < db) return {{0}, a};
    ModPoly q(static_cast<std::size_t>(a.size()) - static_cast<std::size_t>(db), 0);
    const std::int64_t invLead = modPowI(b.back(), p - 2, p);
    for (int k = static_cast<int>(a.size()) - 1 - db; k >= 0; --k) {
        const std::int64_t c = a[static_cast<std::size_t>(k + db)] * invLead % p;
        q[static_cast<std::size_t>(k)] = c;
        for (int j = 0; j <= db; ++j) {
            std::int64_t& v = a[static_cast<std::size_t>(k + j)];
            v = (v - c * b[static_cast<std::size_t>(j)]) % p;
            if (v < 0) v += p;
        }
    }
    modTrim(q);
    modTrim(a);
    return {q, a};
}
inline ModPoly modGCD(ModPoly a, ModPoly b, std::int64_t p) {
    modTrim(a);
    modTrim(b);
    while (!(b.size() == 1 && b[0] == 0)) {
        ModPoly r = modDivMod(a, b, p).second;
        a = b;
        b = r;
    }
    if (a.size() == 1 && a[0] == 0) return a;
    const std::int64_t inv = modPowI(a.back(), p - 2, p);
    for (std::int64_t& v : a) v = v * inv % p;
    modTrim(a);
    return a;
}
inline bool modYun(const ModPoly& D, std::int64_t p,
                   std::vector<std::pair<ModPoly, int>>& fac) {
    ModPoly Dp;
    if (D.size() <= 1) return false;
    Dp.assign(D.size() - 1, 0);
    for (std::size_t k = 1; k < D.size(); ++k)
        Dp[k - 1] = D[k] * static_cast<std::int64_t>(k) % p;
    modTrim(Dp);
    ModPoly c = modGCD(D, Dp, p);
    auto exactDiv = [&](const ModPoly& a, const ModPoly& b, ModPoly& q) {
        auto qr = modDivMod(a, b, p);
        if (!(qr.second.size() == 1 && qr.second[0] == 0)) return false;
        q = qr.first;
        return true;
    };
    ModPoly w;
    if (!exactDiv(D, c, w)) return false;
    fac.clear();
    for (int i = 1; i <= 64 && w.size() > 1; ++i) {
        ModPoly y = modGCD(w, c, p);
        ModPoly f, cNext;
        if (!exactDiv(w, y, f) || !exactDiv(c, y, cNext)) return false;
        modTrim(f);
        if (f.size() > 1) fac.push_back({f, i});
        c = cNext;
        w = y;
    }
    return w.size() <= 1;
}
// Minimal unsigned bigint (base 2^32) for the CRT reconstruction:
// only multiply/add by a small int, compare, subtract, convert.
struct BigUint {
    std::vector<std::uint32_t> w;  // little-endian, no trailing zeros
    void trim() { while (!w.empty() && w.back() == 0) w.pop_back(); }
    void mulSmall(std::uint32_t m) {
        std::uint64_t carry = 0;
        for (std::uint32_t& v : w) {
            const std::uint64_t cur = static_cast<std::uint64_t>(v) * m + carry;
            v = static_cast<std::uint32_t>(cur);
            carry = cur >> 32;
        }
        if (carry) w.push_back(static_cast<std::uint32_t>(carry));
        trim();
    }
    void addSmall(std::uint32_t a) {
        std::uint64_t carry = a;
        for (std::size_t i = 0; carry && i < w.size(); ++i) {
            const std::uint64_t cur = static_cast<std::uint64_t>(w[i]) + carry;
            w[i] = static_cast<std::uint32_t>(cur);
            carry = cur >> 32;
        }
        if (carry) w.push_back(static_cast<std::uint32_t>(carry));
    }
    int cmp(const BigUint& o) const {
        if (w.size() != o.w.size()) return w.size() < o.w.size() ? -1 : 1;
        for (std::size_t i = w.size(); i-- > 0;)
            if (w[i] != o.w[i]) return w[i] < o.w[i] ? -1 : 1;
        return 0;
    }
    BigUint sub(const BigUint& o) const {  // requires *this >= o
        BigUint r;
        r.w.assign(w.size(), 0);
        std::int64_t borrow = 0;
        for (std::size_t i = 0; i < w.size(); ++i) {
            std::int64_t cur = static_cast<std::int64_t>(w[i]) - borrow -
                               (i < o.w.size() ? static_cast<std::int64_t>(o.w[i]) : 0);
            if (cur < 0) { cur += std::int64_t(1) << 32; borrow = 1; } else borrow = 0;
            r.w[i] = static_cast<std::uint32_t>(cur);
        }
        r.trim();
        return r;
    }
    long double toLongDouble() const {
        long double r = 0;
        for (std::size_t i = w.size(); i-- > 0;) r = r * 4294967296.0L + (long double)w[i];
        return r;
    }
};
}  // namespace
template <typename T> inline bool Engine::factorExactYunT(const std::vector<T>& P, T& lc,
                                              std::vector<std::vector<T>>& fac,
                                              int maxDeg) {
    std::vector<T> Pm = P;
    ptrim(Pm);
    const int d = static_cast<int>(Pm.size()) - 1;
    if (d < 2 || d > maxDeg) return false;
    const T lead = Pm.back();
    if (!std::isfinite(lead) || lead == T(0)) return false;
    // Non-monic integer case (item 3, part 22): the classic scaling
    // Q(y) = lead^(d-1) * P(y/lead) is monic with integer
    // coefficients q_k = coef_k * lead^(d-1-k) (k < d), q_d = 1, and
    // roots lead times P's roots. Q's coefficients can overflow any
    // machine integer, so they are only ever formed modulo a prime.
    // The monic-up-to-sign path is unchanged (scaled == false), so
    // cases that landed in part 21 stay byte-identical. Factors of
    // Q's squarefree parts are unscaled coefficient-wise below:
    // a monic degree-e factor with coefficients a_k in y becomes
    // a_k / lead^(e-k) in x, and lc stays lead.
    //
    // Rational coefficients (item 3, part 23): when the integer
    // reading fails, reconstruct the monic normalisation
    // R = P/lead coefficient-wise as rationals a_k/b_k by continued
    // fractions. Acceptance needs |r - a/b| below 0.2/b^2 (so the
    // rational is the unique one that close, by Legendre) and below
    // ~5000 eps of T relative (the extraction noise floor), with
    // b <= 1e6. With s = lcm of the denominators (capped at 1e7),
    // Q(y) = s^d * R(y/s) is monic with integer coefficients
    // q_k = r_k * s^(d-k) and roots s times P's roots, formed only
    // modulo a prime; factors unscale by s^(e-k) and lc stays lead.
    // This covers scalar multiples of monic integer polynomials
    // ((x^2/2+x+1)^10(x+3)^3, lead 1/1024) and small-denominator
    // monic rationals ((x^2/2+x/3+1)^8(x+3)^3). Anything the
    // reconstruction cannot pin down refuses cleanly, and the exact
    // fresh-prime check plus the final product validation against P
    // guard the result.
    bool scaled = false;
    bool rational = false;
    std::int64_t leadInt = 0;
    std::int64_t scaleS = 1;  // rational path: denominator lcm
    std::vector<std::int64_t> coef(static_cast<std::size_t>(d) + 1, 0);
    std::vector<std::int64_t> den(static_cast<std::size_t>(d) + 1, 1);
    const bool leadIntOk = std::abs(lead) <= T(9007199254740992.0L) &&
                           lead == std::floor(lead);
    bool intOk = leadIntOk;
    if (intOk) {
        scaled = std::abs(lead) > T(1);
        leadInt = static_cast<std::int64_t>(lead);
        for (int k = 0; k <= d && intOk; ++k) {
            const T v = scaled ? Pm[static_cast<std::size_t>(k)]
                               : Pm[static_cast<std::size_t>(k)] / lead;
            if (!std::isfinite(v) || std::abs(v) > T(9007199254740992.0L) ||
                v != std::floor(v))
                intOk = false;
            else
                coef[static_cast<std::size_t>(k)] = static_cast<std::int64_t>(v);
        }
    }
    if (!intOk) {
        rational = true;
        scaled = false;
        const long double tolRel =
            5000.0L * static_cast<long double>(std::numeric_limits<T>::epsilon());
        auto recon = [&](long double r, std::int64_t& a, std::int64_t& b) {
            if (!std::isfinite(r)) return false;
            const long double tolAbs = tolRel * std::max(1.0L, std::abs(r));
            if (std::abs(r) <= std::min(0.01L, tolAbs)) { a = 0; b = 1; return true; }
            const bool neg = r < 0;
            long double x = std::abs(r);
            std::int64_t pPrev2 = 0, pPrev1 = 1, qPrev2 = 1, qPrev1 = 0;
            for (int i = 0; i < 64; ++i) {
                const long double fl = std::floor(x);
                if (fl > 4.0e18L) return false;
                const std::int64_t term = static_cast<std::int64_t>(fl);
                if (term > 0 &&
                    (pPrev1 > (4000000000000000000LL - pPrev2) / term ||
                     qPrev1 > (1000000LL - qPrev2) / term))
                    return false;  // next convergent out of bounds
                const std::int64_t p = term * pPrev1 + pPrev2;
                const std::int64_t q = term * qPrev1 + qPrev2;
                if (q >= 1 && q <= 1000000LL) {
                    const long double err =
                        std::abs(std::abs(r) - (long double)p / (long double)q);
                    const long double tol =
                        std::min({0.01L, 0.2L / ((long double)q * (long double)q),
                                  tolAbs});
                    if (err <= tol) { a = neg ? -p : p; b = q; return true; }
                }
                const long double frac = x - fl;
                if (frac <= 0) return false;
                x = 1.0L / frac;
                pPrev2 = pPrev1; pPrev1 = p;
                qPrev2 = qPrev1; qPrev1 = q;
            }
            return false;
        };
        for (int k = 0; k < d; ++k) {
            const long double r = static_cast<long double>(Pm[static_cast<std::size_t>(k)]) /
                                  static_cast<long double>(lead);
            if (!recon(r, coef[static_cast<std::size_t>(k)],
                       den[static_cast<std::size_t>(k)]))
                return false;  // coefficient not a pinned-down rational
            const std::int64_t b = den[static_cast<std::size_t>(k)];
            std::int64_t g = scaleS, h = b;
            while (h) { const std::int64_t t = g % h; g = h; h = t; }
            const std::int64_t lcm = scaleS / g;
            if (lcm > 10000000LL / b) return false;  // scale too large
            scaleS = lcm * b;
        }
        coef[static_cast<std::size_t>(d)] = 1;
        den[static_cast<std::size_t>(d)] = 1;
    }
    // Coefficient k of the monic polynomial actually factored
    // (P/lead when unscaled, Q when scaled or rational), modulo p.
    auto monicCoefMod = [&](int k, std::int64_t p) {
        if ((scaled || rational) && k == d) return std::int64_t(1) % p;
        std::int64_t r = coef[static_cast<std::size_t>(k)] % p;
        if (r < 0) r += p;
        if (rational) {
            r = r * modPowI(den[static_cast<std::size_t>(k)] % p, p - 2, p) % p;
            r = r * modPowI(scaleS % p, d - k, p) % p;
        } else if (scaled) {
            std::int64_t lm = leadInt % p;
            if (lm < 0) lm += p;
            r = r * modPowI(lm, d - 1 - k, p) % p;
        }
        return r;
    };
    static const std::int64_t kPrimes[] = {67108859, 67108837, 67108819, 67108777,
                                           67108763, 67108757, 67108753, 67108747};
    constexpr int kNumPrimes = 8;
    constexpr std::int64_t kFreshPrime = 67108739;  // verification only
    struct PrimeRun { std::int64_t p; std::vector<std::pair<ModPoly, int>> fac; };
    std::vector<PrimeRun> runs;
    for (int pi = 0; pi < kNumPrimes; ++pi) {
        const std::int64_t p = kPrimes[pi];
        if (scaled && leadInt % p == 0) continue;  // scaling collapses mod p
        if (rational && scaleS % p == 0) continue;  // denominators vanish mod p
        ModPoly D(static_cast<std::size_t>(d) + 1);
        for (int k = 0; k <= d; ++k)
            D[static_cast<std::size_t>(k)] = monicCoefMod(k, p);
        modTrim(D);
        if (static_cast<int>(D.size()) - 1 != d) continue;  // cannot happen (monic)
        PrimeRun run;
        run.p = p;
        if (modYun(D, p, run.fac)) runs.push_back(std::move(run));
    }
    if (runs.size() < 4) return false;
    // Majority (multiplicity, degree) pattern; bad primes disagree.
    auto patternOf = [](const PrimeRun& r) {
        std::vector<std::pair<int, int>> pat;
        for (const auto& f : r.fac)
            pat.push_back({f.second, static_cast<int>(f.first.size()) - 1});
        return pat;
    };
    std::size_t bestIdx = 0;
    std::size_t bestCount = 0;
    for (std::size_t i = 0; i < runs.size(); ++i) {
        std::size_t cnt = 0;
        for (std::size_t j = 0; j < runs.size(); ++j)
            if (patternOf(runs[j]) == patternOf(runs[i])) ++cnt;
        if (cnt > bestCount) { bestCount = cnt; bestIdx = i; }
    }
    if (bestCount < 4) return false;
    std::vector<PrimeRun> good;
    for (const auto& r : runs)
        if (patternOf(r) == patternOf(runs[bestIdx])) good.push_back(r);
    const std::size_t np = good.size();
    int degSum = 0;
    for (const auto& f : good[0].fac)
        degSum += f.second * (static_cast<int>(f.first.size()) - 1);
    if (degSum != d) return false;
    // CRT-recover each squarefree part's integer coefficients, and
    // its residues modulo the fresh prime for exact verification.
    BigUint modulus;
    modulus.addSmall(1);
    std::int64_t modulusFresh = 1 % kFreshPrime;
    for (const auto& r : good) {
        modulus.mulSmall(static_cast<std::uint32_t>(r.p));
        modulusFresh = modulusFresh * r.p % kFreshPrime;
    }
    std::vector<std::pair<std::vector<long double>, int>> parts;
    std::vector<std::pair<ModPoly, int>> partsFresh;
    for (std::size_t fi = 0; fi < good[0].fac.size(); ++fi) {
        const int mult = good[0].fac[fi].second;
        const std::size_t ncoef = good[0].fac[fi].first.size();
        std::vector<long double> part(ncoef);
        ModPoly partFresh(ncoef);
        for (std::size_t k = 0; k < ncoef; ++k) {
            // Garner mixed-radix digits of the CRT solution.
            std::vector<std::int64_t> digit(np);
            for (std::size_t i = 0; i < np; ++i) {
                const std::int64_t p = good[i].p;
                std::int64_t cur = 0, prod = 1 % p;
                for (std::size_t j = 0; j < i; ++j) {
                    cur = (cur + digit[j] * prod) % p;
                    prod = prod * good[j].p % p;
                }
                std::int64_t diff = (good[i].fac[fi].first[k] - cur) % p;
                if (diff < 0) diff += p;
                digit[i] = diff * modPowI(prod, p - 2, p) % p;
            }
            BigUint x;
            x.addSmall(static_cast<std::uint32_t>(digit[np - 1]));
            std::int64_t xFresh = digit[np - 1] % kFreshPrime;
            for (std::size_t i = np - 1; i-- > 0;) {
                x.mulSmall(static_cast<std::uint32_t>(good[i].p));
                x.addSmall(static_cast<std::uint32_t>(digit[i]));
                xFresh = (xFresh * good[i].p + digit[i]) % kFreshPrime;
            }
            BigUint twice = x;
            twice.mulSmall(2);
            const bool neg = twice.cmp(modulus) > 0;
            const BigUint mag = neg ? modulus.sub(x) : x;
            if (rational) {
                // Parts of Q are integers well inside the CRT range;
                // a representative near the modulus means the true
                // coefficient overflowed it -- refuse, never guess.
                BigUint big = mag;
                big.mulSmall(1000);
                if (big.cmp(modulus) >= 0) return false;
            }
            part[k] = neg ? -mag.toLongDouble() : mag.toLongDouble();
            std::int64_t rf = neg ? (xFresh - modulusFresh) % kFreshPrime : xFresh;
            if (rf < 0) rf += kFreshPrime;
            partFresh[k] = rf;
        }
        if (part.back() != 1.0L) return false;  // parts are monic
        parts.push_back({part, mult});
        partsFresh.push_back({partFresh, mult});
    }
    {  // exact verification: prod f_i^i == P (mod fresh prime)
        ModPoly prod{1};
        for (const auto& pf : partsFresh) {
            for (int m = 0; m < pf.second; ++m) {
                ModPoly next(prod.size() + pf.first.size() - 1, 0);
                for (std::size_t i = 0; i < prod.size(); ++i)
                    for (std::size_t j = 0; j < pf.first.size(); ++j)
                        next[i + j] = (next[i + j] + prod[i] * pf.first[j]) % kFreshPrime;
                prod = next;
                modTrim(prod);
            }
        }
        if (static_cast<int>(prod.size()) - 1 != d) return false;
        for (int k = 0; k <= d; ++k)
            if (prod[static_cast<std::size_t>(k)] != monicCoefMod(k, kFreshPrime))
                return false;
    }
    // Factor each squarefree part with the usual core (simple roots,
    // DK converges well) and repeat by multiplicity.
    std::vector<std::vector<long double>> facL;
    for (const auto& part : parts) {
        std::vector<std::vector<long double>> partFac;
        if (part.first.size() == 2) {
            partFac.push_back(part.first);
        } else {
            long double lcPart = 0;
            if (!factorPolyCoreT<long double>(part.first, lcPart, partFac, maxDeg)) return false;
            if (std::abs(lcPart - 1.0L) > 1e-9L) return false;
        }
        for (int m = 0; m < part.second; ++m)
            for (const auto& fv : partFac) {
                if (!scaled && !rational) { facL.push_back(fv); continue; }
                // Unscale y = c*x (c = lead in part 22, c = s in
                // part 23): monic degree-e factor sum a_k y^k
                // becomes sum (a_k / c^(e-k)) x^k.
                const long double c = scaled
                    ? static_cast<long double>(lead)
                    : static_cast<long double>(scaleS);
                const int e = static_cast<int>(fv.size()) - 1;
                std::vector<long double> fx(fv.size());
                long double pw = 1.0L;  // c^(e-k), built downward
                for (int k = e; k >= 0; --k) {
                    fx[static_cast<std::size_t>(k)] =
                        fv[static_cast<std::size_t>(k)] / pw;
                    pw *= c;
                }
                facL.push_back(fx);
            }
    }
    std::sort(facL.begin(), facL.end(),
              [](const std::vector<long double>& a, const std::vector<long double>& b) {
                  const bool al = a.size() == 2, bl = b.size() == 2;
                  if (al != bl) return al;
                  if (al) return -a[0] < -b[0];
                  if (a[1] != b[1]) return a[1] > b[1];
                  return a[0] < b[0];
              });
    lc = lead;
    fac.clear();
    for (const auto& fv : facL) fac.emplace_back(fv.begin(), fv.end());
    // Numeric sanity in long double (part 32): the exact fresh-prime
    // check above is the proof; in double the product of ~30 factors
    // at degree 60 rounds past 1e-6 and refused x^60-1, which the
    // long double path factored. Same 1e-6 relative tolerance, now meaningful.
    long double sc = 1.0L;
    for (T v : Pm) sc = std::max(sc, std::abs(static_cast<long double>(v)));
    // Part 33: paired product (sequential fallback) -- sequential
    // rounding alone refused x^63-1/x^64-1 here and in the core.
    const std::vector<long double> target(Pm.begin(), Pm.end());
    if (!factorProdMatches<long double>(
            facL, target, static_cast<long double>(lead), sc, 1e-6L))
        return false;
    return true;
}

// Exact tree extraction for the modular Yun (item 3, part 29):
// the rational retry of part 23 reconstructs the monic
// normalisation R = P/lead from the numeric coefficients, which
// fails when they are too large or too noisy for continued
// fractions ((2x/3+1)^15(x/5+2)^10, denominators 32768 in R;
// (x/2+1)^20(x/3+1)^20, R coefficients ~5e20; (x^2/7+x+1)^12
// (x+1)^3, R integer but P coefficients ~1e-10 scale). Here the
// tree itself is evaluated in F_p[x] for the same primes: leaf
// constants must be exact rationals (ratFromConst, so a typed
// 0.333333333333333 or sqrt(2) refuses), division only by a
// constant, degree capped at 64 throughout (part 32; was 40).
// Coefficient size
// never enters. The squarefree parts of R are monic rationals;
// each coefficient a/b is recovered from its residues by
// rational reconstruction: with x the Garner/CRT representative
// mod M (product of the agreeing primes, ~4e62), t/b with
// b*x - a = t*M approximates x/M to |a|/(b*M), so t/b (reduced)
// is a continued-fraction convergent of x/M. Convergents are
// generated from the long double value of x/M (denominator cap
// 1e8, far inside what 19 digits determine), each candidate is
// formed exactly with BigUint arithmetic (|a| <= 9e15) and
// verified against every residue; a coefficient outside the
// bounds refuses cleanly. The product of the parts is then
// verified exactly modulo the fresh prime (residues a/b there,
// R extracted from the tree there) and numerically against P,
// as in part 21. Since part 30 this runs BEFORE the numeric
// core in factorCountT/factorRatT whenever the tree qualifies:
// the numeric core pairs repeated real roots into spurious
// complex quadratics on inputs like (x/13+1)^17(x/17-1)^17
// (18 factors reported instead of 34, product still within
// tolerance), while the exact squarefree parts cannot. When
// the tree does not qualify or reconstruction refuses, the
// numeric core runs exactly as before.
namespace {
inline BigUint bigAdd(const BigUint& a, const BigUint& b) {
    BigUint r;
    r.w.assign(std::max(a.w.size(), b.w.size()), 0);
    std::uint64_t carry = 0;
    for (std::size_t i = 0; i < r.w.size(); ++i) {
        const std::uint64_t cur = carry +
            (i < a.w.size() ? a.w[i] : 0) + (i < b.w.size() ? b.w[i] : 0);
        r.w[i] = static_cast<std::uint32_t>(cur);
        carry = cur >> 32;
    }
    if (carry) r.w.push_back(static_cast<std::uint32_t>(carry));
    r.trim();
    return r;
}
inline BigUint bigMulU64(const BigUint& a, std::uint64_t m) {
    BigUint lo = a;
    lo.mulSmall(static_cast<std::uint32_t>(m));
    if (m >> 32) {
        BigUint hi = a;
        hi.mulSmall(static_cast<std::uint32_t>(m >> 32));
        hi.w.insert(hi.w.begin(), 0);  // shift left 32
        lo = bigAdd(lo, hi);
    }
    lo.trim();
    return lo;
}

// Rational roots of a squarefree part (item 3, part 34): a part
// that splits into linear factors with rational roots but whose
// coefficients overflow the reconstruction bounds above --
// Wilkinson (x-1)...(x-20) and up, roots in steps of 1/2,
// (2x-1)(2x-2)... -- refused cleanly: reconRat caps |a| at 9e15
// and Durand-Kerner on the huge coefficients is too ill
// conditioned to validate. The roots themselves are small
// rationals, so find them modulo two of the Yun primes instead:
// gcd(part, x^p - x) keeps exactly the linear factors over F_p
// (degree short of the part's means some root is not rational,
// refuse), Cantor-Zassenhaus splits that into linears, and each
// pair of residues (one per prime) that comes from a common
// rational root a/b (|a|, b <= 4e7, inside the uniqueness bound
// for the ~4.5e15 product of two primes) is recovered by
// rational reconstruction and verified exactly as a root of the
// whole polynomial modulo the fresh prime. Spurious pairs
// reconstruct to random rationals and fail that check; the part
// is accepted only when exactly deg distinct verified roots are
// found, and the usual fresh-prime product verification and
// numeric validation still guard the final factor list.
inline ModPoly modMulModP(const ModPoly& a, const ModPoly& b,
                          const ModPoly& mod, std::int64_t p) {
    if ((a.size() == 1 && a[0] == 0) || (b.size() == 1 && b[0] == 0))
        return {0};
    ModPoly c(a.size() + b.size() - 1, 0);
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < b.size(); ++j)
            c[i + j] = (c[i + j] + a[i] * b[j]) % p;
    modTrim(c);
    return modDivMod(c, mod, p).second;
}
inline ModPoly modPowModP(ModPoly base, std::int64_t e,
                          const ModPoly& mod, std::int64_t p) {
    ModPoly r{1};
    base = modDivMod(base, mod, p).second;
    while (e > 0) {
        if (e & 1) r = modMulModP(r, base, mod, p);
        e >>= 1;
        if (e) base = modMulModP(base, base, mod, p);
    }
    return r;
}
inline bool splitLinearRootsModP(const ModPoly& part, std::int64_t p,
                                 std::vector<std::int64_t>& roots) {
    const int d = static_cast<int>(part.size()) - 1;
    if (d < 1) return false;
    roots.clear();
    if (d == 1) {
        roots.push_back((p - part[0]) % p);
        return true;
    }
    ModPoly xp = modPowModP({0, 1}, p, part, p);
    if (xp.size() < 2) xp.resize(2, 0);
    xp[1] = (xp[1] - 1 + p) % p;  // x^p - x
    modTrim(xp);
    ModPoly g = modGCD(part, xp, p);
    // g is the product of the linear factors over F_p; its degree
    // may fall short of d when the part also carries irreducible
    // quadratics (Wilkinson times x^2+1) -- the caller factors the
    // remaining cofactor separately. No linear factor: refuse.
    if (static_cast<int>(g.size()) - 1 < 1) return false;
    std::vector<ModPoly> stack{g};
    while (!stack.empty()) {
        ModPoly f = stack.back();
        stack.pop_back();
        const int df = static_cast<int>(f.size()) - 1;
        if (df == 1) {
            roots.push_back((p - f[0]) % p);
            continue;
        }
        bool split = false;
        for (std::int64_t a = 1; a <= 500 && !split; ++a) {
            ModPoly h = modPowModP({a % p, 1}, (p - 1) / 2, f, p);
            h[0] = (h[0] - 1 + p) % p;
            modTrim(h);
            ModPoly gg = modGCD(f, h, p);
            const int dg = static_cast<int>(gg.size()) - 1;
            if (dg >= 1 && dg < df) {
                stack.push_back(gg);
                stack.push_back(modDivMod(f, gg, p).first);
                split = true;
            }
        }
        if (!split) return false;
    }
    return !roots.empty();
}
inline bool ratReconPair(std::int64_t r, std::int64_t p,
                         std::int64_t s, std::int64_t q,
                         std::int64_t& aOut, std::int64_t& bOut) {
    const std::int64_t M = p * q;
    const std::int64_t bound = 40000000LL;
    std::int64_t diff = (s - r) % q;
    if (diff < 0) diff += q;
    const std::int64_t x = r + p * (diff * modPowI(p % q, q - 2, q) % q);
    std::int64_t u0 = M, u1 = x, v0 = 0, v1 = 1;
    while (u1 > bound) {
        const std::int64_t qq = u0 / u1;
        const std::int64_t u2 = u0 - qq * u1;
        const std::int64_t v2 = v0 - qq * v1;
        u0 = u1; u1 = u2; v0 = v1; v1 = v2;
    }
    std::int64_t a = u1, b = v1;
    if (b < 0) { a = -a; b = -b; }
    if (b == 0 || b > bound || a > bound) return false;
    if ((a - b * r) % p != 0 || (a - b * s) % q != 0) return false;
    aOut = a;
    bOut = b;
    return true;
}
}  // namespace
template <typename T> inline bool Engine::factorExactTreeT(
        Id f, const std::vector<T>& P, T& lc,
        std::vector<std::vector<T>>& fac) const {
    std::vector<T> Pm = P;
    ptrim(Pm);
    const int d = static_cast<int>(Pm.size()) - 1;
    if (d < 2 || d > 64) return false;
    const T lead = Pm.back();
    if (!std::isfinite(lead) || lead == T(0)) return false;
    // Tree -> coefficients in F_p[x]; false on any non-rational
    // leaf, non-constant division, or degree past 64.
    std::function<bool(Id, std::int64_t, ModPoly&, int)> extract =
        [&](Id i, std::int64_t p, ModPoly& out, int depth) -> bool {
        if (depth > 128) return false;
        const Node nd = t[i];
        ModPoly a, b;
        auto mulCap = [&](const ModPoly& u, const ModPoly& v, ModPoly& r) {
            if (u.size() + v.size() - 1 > 65) return false;
            r.assign(u.size() + v.size() - 1, 0);
            for (std::size_t j = 0; j < u.size(); ++j)
                for (std::size_t k = 0; k < v.size(); ++k)
                    r[j + k] = (r[j + k] + u[j] * v[k]) % p;
            modTrim(r);
            return true;
        };
        switch (nd.op) {
            case Op::Const: {
                Rat r;
                if (!ratFromConst(nd.v, r)) return false;
                const std::int64_t qm = static_cast<std::int64_t>(r.q % p);
                if (qm == 0) return false;
                std::int64_t v = static_cast<std::int64_t>(r.p % p);
                if (v < 0) v += p;
                out = {v * modPowI(qm, p - 2, p) % p};
                return true;
            }
            case Op::Var:
                if (i != X) return false;
                out = {0, 1};
                return true;
            case Op::Neg:
                if (!extract(nd.a, p, out, depth + 1)) return false;
                for (std::int64_t& v : out) v = v ? p - v : 0;
                return true;
            case Op::Add: case Op::Sub:
                if (!extract(nd.a, p, a, depth + 1) ||
                    !extract(nd.b, p, b, depth + 1)) return false;
                out.assign(std::max(a.size(), b.size()), 0);
                for (std::size_t k = 0; k < out.size(); ++k) {
                    std::int64_t v = (k < a.size() ? a[k] : 0) +
                        (nd.op == Op::Add ? 1 : -1) * (k < b.size() ? b[k] : 0);
                    v %= p;
                    out[k] = v < 0 ? v + p : v;
                }
                modTrim(out);
                return true;
            case Op::Mul:
                if (!extract(nd.a, p, a, depth + 1) ||
                    !extract(nd.b, p, b, depth + 1)) return false;
                return mulCap(a, b, out);
            case Op::Div:
                if (!extract(nd.a, p, a, depth + 1) ||
                    !extract(nd.b, p, b, depth + 1)) return false;
                modTrim(b);
                if (b.size() != 1 || b[0] == 0) return false;
                out = a;
                { const std::int64_t inv = modPowI(b[0], p - 2, p);
                  for (std::int64_t& v : out) v = v * inv % p; }
                modTrim(out);
                return true;
            case Op::PowI: {
                if (nd.n < 0 || nd.n > 65) return false;
                if (!extract(nd.a, p, a, depth + 1)) return false;
                out = {1};
                for (int k = 0; k < nd.n; ++k) {
                    ModPoly step;
                    if (!mulCap(out, a, step)) return false;
                    out = std::move(step);
                }
                return true;
            }
            default: return false;
        }
    };
    auto monicMod = [&](std::int64_t p, ModPoly& R) {
        ModPoly c;
        if (!extract(f, p, c, 0)) return false;
        modTrim(c);
        if (static_cast<int>(c.size()) - 1 != d) return false;
        const std::int64_t inv = modPowI(c.back(), p - 2, p);
        R = c;
        for (std::int64_t& v : R) v = v * inv % p;
        return true;
    };
    static const std::int64_t kPrimes[] = {67108859, 67108837, 67108819, 67108777,
                                           67108763, 67108757, 67108753, 67108747};
    constexpr int kNumPrimes = 8;
    constexpr std::int64_t kFreshPrime = 67108739;
    struct PrimeRun { std::int64_t p; std::vector<std::pair<ModPoly, int>> fac; };
    std::vector<PrimeRun> runs;
    for (int pi = 0; pi < kNumPrimes; ++pi) {
        ModPoly R;
        if (!monicMod(kPrimes[pi], R)) continue;
        PrimeRun run;
        run.p = kPrimes[pi];
        if (modYun(R, run.p, run.fac)) runs.push_back(std::move(run));
    }
    if (runs.size() < 4) return false;
    auto patternOf = [](const PrimeRun& r) {
        std::vector<std::pair<int, int>> pat;
        for (const auto& fc : r.fac)
            pat.push_back({fc.second, static_cast<int>(fc.first.size()) - 1});
        return pat;
    };
    std::size_t bestIdx = 0, bestCount = 0;
    for (std::size_t i = 0; i < runs.size(); ++i) {
        std::size_t cnt = 0;
        for (std::size_t j = 0; j < runs.size(); ++j)
            if (patternOf(runs[j]) == patternOf(runs[i])) ++cnt;
        if (cnt > bestCount) { bestCount = cnt; bestIdx = i; }
    }
    if (bestCount < 4) return false;
    std::vector<PrimeRun> good;
    for (const auto& r : runs)
        if (patternOf(r) == patternOf(runs[bestIdx])) good.push_back(r);
    const std::size_t np = good.size();
    int degSum = 0;
    for (const auto& fc : good[0].fac)
        degSum += fc.second * (static_cast<int>(fc.first.size()) - 1);
    if (degSum != d) return false;
    BigUint modulus;
    modulus.addSmall(1);
    for (const auto& r : good) modulus.mulSmall(static_cast<std::uint32_t>(r.p));
    const long double modulusLD = modulus.toLongDouble();
    // Recover one part coefficient a/b from its residues.
    auto reconRat = [&](const std::vector<std::int64_t>& res,
                        std::int64_t& aOut, std::int64_t& bOut) {
        std::vector<std::int64_t> digit(np);
        for (std::size_t i = 0; i < np; ++i) {
            const std::int64_t p = good[i].p;
            std::int64_t cur = 0, prod = 1 % p;
            for (std::size_t j = 0; j < i; ++j) {
                cur = (cur + digit[j] * prod) % p;
                prod = prod * good[j].p % p;
            }
            std::int64_t diff = (res[i] - cur) % p;
            if (diff < 0) diff += p;
            digit[i] = diff * modPowI(prod, p - 2, p) % p;
        }
        BigUint x;
        x.addSmall(static_cast<std::uint32_t>(digit[np - 1]));
        for (std::size_t i = np - 1; i-- > 0;) {
            x.mulSmall(static_cast<std::uint32_t>(good[i].p));
            x.addSmall(static_cast<std::uint32_t>(digit[i]));
        }
        const long double alpha = x.toLongDouble() / modulusLD;
        long double y = alpha;
        std::int64_t pPrev2 = 0, pPrev1 = 1, qPrev2 = 1, qPrev1 = 0;
        for (int it = 0; it < 64; ++it) {
            const long double fl = std::floor(y);
            if (!(fl >= 0) || fl > 1.0e12L) return false;
            const std::int64_t term = static_cast<std::int64_t>(fl);
            if (term > 0 && qPrev1 > (100000000LL - qPrev2) / term)
                return false;  // denominator past the cap
            const std::int64_t pc = term * pPrev1 + pPrev2;
            const std::int64_t qc = term * qPrev1 + qPrev2;
            if (qc >= 1) {
                const BigUint lhs = bigMulU64(x, static_cast<std::uint64_t>(qc));
                const BigUint rhs = bigMulU64(modulus, static_cast<std::uint64_t>(pc));
                const bool neg = lhs.cmp(rhs) < 0;
                const BigUint mag = neg ? rhs.sub(lhs) : lhs.sub(rhs);
                if (mag.w.size() <= 2) {
                    std::uint64_t magV = mag.w.empty() ? 0 : mag.w[0];
                    if (mag.w.size() == 2)
                        magV += static_cast<std::uint64_t>(mag.w[1]) << 32;
                    if (magV <= 9000000000000000ULL) {
                        const std::int64_t a = neg
                            ? -static_cast<std::int64_t>(magV)
                            : static_cast<std::int64_t>(magV);
                        bool ok = true;
                        for (std::size_t i = 0; i < np && ok; ++i) {
                            const std::int64_t p = good[i].p;
                            std::int64_t am = a % p;
                            if (am < 0) am += p;
                            ok = am == (qc % p) * res[i] % p;
                        }
                        if (ok) { aOut = a; bOut = qc; return true; }
                    }
                }
            }
            const long double frac = y - fl;
            if (frac <= 0) return false;
            y = 1.0L / frac;
            pPrev2 = pPrev1; pPrev1 = pc;
            qPrev2 = qPrev1; qPrev1 = qc;
        }
        return false;
    };
    // Part 34 fallback: split a part into exact rational linear
    // factors from its residues modulo two primes (see
    // splitLinearRootsModP). Only reached when coefficient
    // reconstruction refused or the numeric core cannot factor
    // the reconstructed part, so factored cases stay identical.
    auto tryRootSplitPair = [&](std::size_t fi, std::size_t ia,
                                std::size_t ib,
                                std::vector<std::vector<long double>>& outFac,
                                ModPoly& outFresh) {
        const int deg =
            static_cast<int>(good[0].fac[fi].first.size()) - 1;
        if (deg < 1) return false;
        std::vector<std::int64_t> roots0, roots1;
        if (!splitLinearRootsModP(good[ia].fac[fi].first, good[ia].p,
                                  roots0) ||
            !splitLinearRootsModP(good[ib].fac[fi].first, good[ib].p,
                                  roots1) ||
            roots0.size() != roots1.size())
            return false;
        const int linDeg = static_cast<int>(roots0.size());
        ModPoly Rfresh;
        if (!monicMod(kFreshPrime, Rfresh)) return false;
        std::vector<std::pair<std::int64_t, std::int64_t>> found;
        for (std::int64_t r : roots0)
            for (std::int64_t sres : roots1) {
                std::int64_t a, b;
                if (!ratReconPair(r, good[ia].p, sres, good[ib].p, a, b))
                    continue;
                if (b % kFreshPrime == 0) continue;
                bool dup = false;
                for (const auto& ab : found)
                    if (ab.first * b == a * ab.second) { dup = true; break; }
                if (dup) continue;
                std::int64_t am = a % kFreshPrime;
                if (am < 0) am += kFreshPrime;
                const std::int64_t xv =
                    am * modPowI(b % kFreshPrime, kFreshPrime - 2,
                                 kFreshPrime) % kFreshPrime;
                std::int64_t acc = 0;
                for (std::size_t k = Rfresh.size(); k-- > 0;)
                    acc = (acc * xv + Rfresh[k]) % kFreshPrime;
                if (acc != 0) continue;  // not a root: spurious pair
                found.push_back({a, b});
                if (static_cast<int>(found.size()) > linDeg) return false;
            }
        if (static_cast<int>(found.size()) != linDeg) return false;
        std::sort(found.begin(), found.end(),
                  [](const std::pair<std::int64_t, std::int64_t>& u,
                     const std::pair<std::int64_t, std::int64_t>& v) {
                      return static_cast<long double>(u.first) / u.second <
                             static_cast<long double>(v.first) / v.second;
                  });
        outFac.clear();
        outFresh = {1};
        for (const auto& ab : found) {
            outFac.push_back(
                {-static_cast<long double>(ab.first) /
                     static_cast<long double>(ab.second),
                 1.0L});
            std::int64_t am = ab.first % kFreshPrime;
            if (am < 0) am += kFreshPrime;
            const std::int64_t xv =
                am * modPowI(ab.second % kFreshPrime, kFreshPrime - 2,
                             kFreshPrime) % kFreshPrime;
            ModPoly next(outFresh.size() + 1, 0);
            for (std::size_t i = 0; i < outFresh.size(); ++i) {
                next[i] = (next[i] +
                           outFresh[i] * ((kFreshPrime - xv) % kFreshPrime)) %
                          kFreshPrime;
                next[i + 1] = (next[i + 1] + outFresh[i]) % kFreshPrime;
            }
            outFresh = next;
            modTrim(outFresh);
        }
        if (linDeg == deg) return true;
        // Mixed part: the cofactor (irreducible quadratics and
        // any higher factors) is recovered coefficient-wise from
        // its residues -- part divided by the exact linear
        // product modulo each prime -- then factored by the
        // numeric core. Exact division is checked, so a verified
        // root belonging to another part refuses here.
        const int cofDeg = deg - linDeg;
        std::vector<std::vector<std::int64_t>> cofRes(
            static_cast<std::size_t>(cofDeg) + 1);
        for (std::size_t i = 0; i < np; ++i) {
            const std::int64_t pr = good[i].p;
            ModPoly lin{1};
            for (const auto& ab : found) {
                if (ab.second % pr == 0) return false;
                std::int64_t am = ab.first % pr;
                if (am < 0) am += pr;
                const std::int64_t xv =
                    am * modPowI(ab.second % pr, pr - 2, pr) % pr;
                ModPoly next(lin.size() + 1, 0);
                for (std::size_t j = 0; j < lin.size(); ++j) {
                    next[j] = (next[j] + lin[j] * ((pr - xv) % pr)) % pr;
                    next[j + 1] = (next[j + 1] + lin[j]) % pr;
                }
                lin = next;
                modTrim(lin);
            }
            auto qr = modDivMod(good[i].fac[fi].first, lin, pr);
            if (!(qr.second.size() == 1 && qr.second[0] == 0))
                return false;
            if (static_cast<int>(qr.first.size()) - 1 != cofDeg)
                return false;
            for (int k = 0; k <= cofDeg; ++k)
                cofRes[static_cast<std::size_t>(k)].push_back(
                    qr.first[static_cast<std::size_t>(k)]);
        }
        std::vector<long double> cof(static_cast<std::size_t>(cofDeg) + 1);
        ModPoly cofFresh(static_cast<std::size_t>(cofDeg) + 1);
        for (int k = 0; k <= cofDeg; ++k) {
            std::int64_t a, b;
            if (!reconRat(cofRes[static_cast<std::size_t>(k)], a, b) ||
                b % kFreshPrime == 0)
                return false;
            cof[static_cast<std::size_t>(k)] =
                static_cast<long double>(a) / static_cast<long double>(b);
            std::int64_t am = a % kFreshPrime;
            if (am < 0) am += kFreshPrime;
            cofFresh[static_cast<std::size_t>(k)] =
                am * modPowI(b % kFreshPrime, kFreshPrime - 2,
                             kFreshPrime) % kFreshPrime;
        }
        if (cof.back() != 1.0L) return false;
        std::vector<std::vector<long double>> cofFac;
        if (cofDeg == 1) {
            cofFac.push_back(cof);
        } else {
            long double lcCof = 0;
            if (!factorPolyCoreT<long double>(cof, lcCof, cofFac, 64) ||
                std::abs(lcCof - 1.0L) > 1e-9L)
                return false;
        }
        for (const auto& fv : cofFac) outFac.push_back(fv);
        ModPoly prod(outFresh.size() + cofFresh.size() - 1, 0);
        for (std::size_t i = 0; i < outFresh.size(); ++i)
            for (std::size_t j = 0; j < cofFresh.size(); ++j)
                prod[i + j] = (prod[i + j] + outFresh[i] * cofFresh[j]) %
                              kFreshPrime;
        outFresh = prod;
        modTrim(outFresh);
        return true;
    };
    // A quadratic factor may split modulo one prime and not the
    // other (x^2+1 splits exactly when p == 1 mod 4), so the
    // linear-root counts of a fixed pair can disagree on a mixed
    // part; try ordered pairs until one agrees and verifies.
    auto tryRootSplit = [&](std::size_t fi,
                            std::vector<std::vector<long double>>& outFac,
                            ModPoly& outFresh) {
        for (std::size_t ia = 0; ia < np; ++ia)
            for (std::size_t ib = 0; ib < np; ++ib) {
                if (ia == ib) continue;
                if (tryRootSplitPair(fi, ia, ib, outFac, outFresh))
                    return true;
            }
        return false;
    };
    std::vector<std::pair<std::vector<long double>, int>> parts;
    std::vector<std::pair<ModPoly, int>> partsFresh;
    std::vector<std::vector<std::vector<long double>>> partOverride;
    for (std::size_t fi = 0; fi < good[0].fac.size(); ++fi) {
        const int mult = good[0].fac[fi].second;
        const std::size_t ncoef = good[0].fac[fi].first.size();
        std::vector<long double> part(ncoef);
        ModPoly partFresh(ncoef);
        bool reconOk = true;
        for (std::size_t k = 0; k < ncoef; ++k) {
            std::vector<std::int64_t> res(np);
            for (std::size_t i = 0; i < np; ++i)
                res[i] = good[i].fac[fi].first[k];
            std::int64_t a, b;
            if (!reconRat(res, a, b) || b % kFreshPrime == 0) {
                reconOk = false;
                break;
            }
            part[k] = static_cast<long double>(a) / static_cast<long double>(b);
            std::int64_t am = a % kFreshPrime;
            if (am < 0) am += kFreshPrime;
            partFresh[k] = am * modPowI(b % kFreshPrime, kFreshPrime - 2,
                                        kFreshPrime) % kFreshPrime;
        }
        if (!reconOk) {
            std::vector<std::vector<long double>> splitFac;
            ModPoly splitFresh;
            if (!tryRootSplit(fi, splitFac, splitFresh)) return false;
            part.assign(ncoef, 0.0L);
            part.back() = 1.0L;  // placeholder; override carries factors
            parts.push_back({part, mult});
            partsFresh.push_back({splitFresh, mult});
            partOverride.push_back(splitFac);
            continue;
        }
        if (part.back() != 1.0L) return false;  // parts are monic
        parts.push_back({part, mult});
        partsFresh.push_back({partFresh, mult});
        partOverride.push_back({});
    }
    {  // exact verification: prod f_i^i == R (mod fresh prime)
        ModPoly Rfresh;
        if (!monicMod(kFreshPrime, Rfresh)) return false;
        ModPoly prod{1};
        for (const auto& pf : partsFresh) {
            for (int m = 0; m < pf.second; ++m) {
                ModPoly next(prod.size() + pf.first.size() - 1, 0);
                for (std::size_t i = 0; i < prod.size(); ++i)
                    for (std::size_t j = 0; j < pf.first.size(); ++j)
                        next[i + j] = (next[i + j] + prod[i] * pf.first[j]) % kFreshPrime;
                prod = next;
                modTrim(prod);
            }
        }
        if (prod.size() != Rfresh.size()) return false;
        for (std::size_t k = 0; k < Rfresh.size(); ++k)
            if (prod[k] != Rfresh[k]) return false;
    }
    std::vector<std::vector<long double>> facL;
    for (std::size_t pi2 = 0; pi2 < parts.size(); ++pi2) {
        const auto& part = parts[pi2];
        std::vector<std::vector<long double>> partFac;
        if (!partOverride[pi2].empty()) {
            partFac = partOverride[pi2];
        } else if (part.first.size() == 2) {
            partFac.push_back(part.first);
        } else {
            long double lcPart = 0;
            if (!factorPolyCoreT<long double>(part.first, lcPart, partFac, 64) ||
                std::abs(lcPart - 1.0L) > 1e-9L) {
                // Part 34: reconstructed but too ill conditioned
                // for the numeric core; exact rational roots or
                // a clean refusal.
                ModPoly unusedFresh;
                if (!tryRootSplit(pi2, partFac, unusedFresh)) return false;
            }
        }
        for (int m = 0; m < part.second; ++m)
            for (const auto& fv : partFac) facL.push_back(fv);
    }
    std::sort(facL.begin(), facL.end(),
              [](const std::vector<long double>& a,
                 const std::vector<long double>& b) {
                  const bool al = a.size() == 2, bl = b.size() == 2;
                  if (al != bl) return al;
                  if (al) return -a[0] < -b[0];
                  if (a[1] != b[1]) return a[1] > b[1];
                  return a[0] < b[0];
              });
    lc = lead;
    fac.clear();
    for (const auto& fv : facL) fac.emplace_back(fv.begin(), fv.end());
    // Numeric sanity in long double (part 32): the exact fresh-prime
    // check above is the proof; in double the product of ~30 factors
    // at degree 60 rounds past 1e-6 and refused x^60-1, which the
    // long double path factored. Same 1e-6 relative tolerance, now meaningful.
    long double sc = 1.0L;
    for (T v : Pm) sc = std::max(sc, std::abs(static_cast<long double>(v)));
    // Part 33: paired product (sequential fallback) -- sequential
    // rounding alone refused x^63-1/x^64-1 here and in the core.
    const std::vector<long double> target(Pm.begin(), Pm.end());
    if (!factorProdMatches<long double>(
            facL, target, static_cast<long double>(lead), sc, 1e-6L))
        return false;
    return true;
}
// factorPolyT wrapper (item 3, part 17): the double core fails on
// mixed high multiplicities ((x-1)^5(x^2+1)^10, (x^2+2x+2)^13(x+3)^3)
// where Euclid/Yun rounding in double exceeds the 1e-12 GCD
// validation, and on deflated double roots whose coefficient noise
// (~1e-15) splits the DK pair by ~sqrt(noise). Long double
// (eps ~1e-19) clears both. Retry only on failure, so every case
// that already factored stays byte-identical; the cast-back factors
// are revalidated against P in double before returning.
template <typename T> inline bool Engine::factorPolyT(const std::vector<T>& P, T& lc,
                                              std::vector<std::vector<T>>& fac,
                                              int maxDeg) {
    if (factorPolyCoreT<T>(P, lc, fac, maxDeg)) return true;
    if constexpr (std::is_same_v<T, double>) {
        std::vector<long double> Pl(P.begin(), P.end());
        long double lcL;
        std::vector<std::vector<long double>> facL;
        if (factorPolyCoreT<long double>(Pl, lcL, facL, maxDeg)) {
            lc = static_cast<T>(lcL);
            fac.clear();
            for (const auto& fv : facL) fac.emplace_back(fv.begin(), fv.end());
            std::vector<T> Pm = P;
            ptrim(Pm);
            const T sc = std::max(T(1), polyNormT<T>(Pm));
            // Part 33: paired product, sequential fallback.
            if (!factorProdMatches<T>(fac, Pm, lc, sc, T(1e-6)))
                return false;
            return true;
        }
    }
    // Exact modular Yun retry (item 3, parts 21-22): integer
    // polynomials whose mixed multiplicities defeated both numeric
    // cores. Failure-only, so factored cases stay byte-identical.
    return factorExactYunT<T>(P, lc, fac, maxDeg);
}
// Structural tree factorisation (item 3, part 35): non-exact
// high-multiplicity trees -- (sqrt(2)x^2+x+1)^24,
// (x-sqrt(2))^30(x+sqrt(3))^30, (0.333333333333333x+1)^30(x/5+2)^20
// -- defeat the numeric core on the expanded coefficients: Yun in
// floating point loses the squarefree part at degree 48-60, so
// factor() either refused cleanly or, worse, paired repeated real
// roots into spurious complex quadratics and reported a wrong count
// (32 or 20 instead of 60/40, product still within the 1e-6
// validation tolerance at that coefficient scale; precise mode
// disagreed with itself, 32 vs 31). The tree itself carries the
// multiplicity structure exactly, though: factor the spine
// recursively -- Mul combines, PowI repeats the base factors,
// Neg/Div-by-constant fold into lc -- and factor each leaf
// polynomial (Add/Sub/Var subtree) by the existing exact-tree /
// numeric routes at its own, much smaller degree. Runs after the
// exact tree (part 30, so exact cases stay byte-identical) and
// before the numeric core, and only when the spine carries a
// PowI with exponent >= 2 over an x-dependent base, so plain
// products and sums keep their old route exactly. The assembled
// list is sorted in the core's deterministic order and validated
// against the expanded coefficients (paired product, part 33);
// any failure falls through to the numeric core unchanged.
template <typename T> inline bool Engine::factorStructTreeT(
        Id f, const std::vector<T>& P, T& lc,
        std::vector<std::vector<T>>& fac, bool requirePow) const {
    std::vector<T> Pm = P;
    ptrim(Pm);
    const int d = static_cast<int>(Pm.size()) - 1;
    if (d < 2 || d > 64) return false;
    // Spine qualification: a PowI(n>=2) over an x-dependent base,
    // reachable through Mul/Div/Neg/PowI only.
    std::function<bool(Id, int)> hasPow = [&](Id i, int depth) -> bool {
        if (depth > 200) return false;
        const Node nd = t[i];
        switch (nd.op) {
            case Op::PowI:
                if (nd.n >= 2 && t[nd.a].hasX) return true;
                return hasPow(nd.a, depth + 1);
            case Op::Mul: case Op::Div:
                return hasPow(nd.a, depth + 1) || hasPow(nd.b, depth + 1);
            case Op::Neg:
                return hasPow(nd.a, depth + 1);
            default:
                return false;
        }
    };
    if (requirePow) {
        if (!hasPow(f, 0)) return false;
    } else {
        // Mul-spine fallback (item 3, part 36): plain products with
        // no PowI -- prod(x^2-i) i=1..20, prod(x^2+i), repeated
        // leaves written out as Mul -- refused cleanly in the
        // numeric core at degree ~30-40 (expanded coefficients too
        // ill conditioned), while each leaf factors trivially.
        // This route runs only after the numeric core has failed,
        // so every case that already factored stays byte-identical
        // by construction. Qualify on at least two x-dependent
        // multiplicative leaves; a PowI(n>=2) spine was already
        // tried by the requirePow call, so it does not qualify
        // again here.
        std::function<int(Id, int)> mulLeaves = [&](Id i, int depth) -> int {
            if (depth > 200 || !t[i].hasX) return 0;
            const Node nd = t[i];
            switch (nd.op) {
                case Op::Mul: {
                    const int s = mulLeaves(nd.a, depth + 1) +
                                  mulLeaves(nd.b, depth + 1);
                    return s > 2 ? 2 : s;
                }
                case Op::Div: return mulLeaves(nd.a, depth + 1);
                case Op::Neg: return mulLeaves(nd.a, depth + 1);
                case Op::PowI:
                    return nd.n == 1 ? mulLeaves(nd.a, depth + 1) : 0;
                default: return 1;
            }
        };
        if (mulLeaves(f, 0) < 2) return false;
    }
    using Fac = std::vector<std::vector<T>>;
    auto facDeg = [](const Fac& v) {
        int s = 0;
        for (const auto& fv : v) s += static_cast<int>(fv.size()) - 1;
        return s;
    };
    std::function<bool(Id, T&, Fac&, int)> rec =
        [&](Id i, T& lcOut, Fac& facOut, int depth) -> bool {
        // Part 36: a left-deep Mul spine of up to 64 degree-1
        // leaves nests ~64 deep; 200 covers it with wrappers.
        if (depth > 200) return false;
        const Node nd = t[i];
        if (!nd.hasX) {  // constant subtree: folds into lc
            std::vector<T> N, D;
            if (!ratCoefT<T>(i, N, D)) return false;
            ptrim(N); ptrim(D);
            if (D.size() > 1 || N.size() > 1) return false;
            const T den = D.empty() ? T(1) : D[0];
            if (den == T(0) || !std::isfinite(den)) return false;
            lcOut = (N.empty() ? T(0) : N[0]) / den;
            facOut.clear();
            return std::isfinite(lcOut);
        }
        switch (nd.op) {
            case Op::Neg: {
                if (!rec(nd.a, lcOut, facOut, depth + 1)) return false;
                lcOut = -lcOut;
                return true;
            }
            case Op::Mul: {
                T lcB; Fac facB;
                if (!rec(nd.a, lcOut, facOut, depth + 1) ||
                    !rec(nd.b, lcB, facB, depth + 1)) return false;
                if (facDeg(facOut) + facDeg(facB) > 64) return false;
                lcOut *= lcB;
                facOut.insert(facOut.end(), facB.begin(), facB.end());
                return std::isfinite(lcOut);
            }
            case Op::Div: {
                T lcB; Fac facB;
                if (!rec(nd.a, lcOut, facOut, depth + 1) ||
                    !rec(nd.b, lcB, facB, depth + 1)) return false;
                if (!facB.empty() || lcB == T(0)) return false;
                lcOut /= lcB;
                return std::isfinite(lcOut);
            }
            case Op::PowI: {
                if (nd.n < 1) return false;
                if (!rec(nd.a, lcOut, facOut, depth + 1)) return false;
                if (nd.n == 1) return true;
                if (facDeg(facOut) * nd.n > 64) return false;
                Fac rep;
                rep.reserve(facOut.size() * static_cast<std::size_t>(nd.n));
                for (int k = 0; k < nd.n; ++k)
                    rep.insert(rep.end(), facOut.begin(), facOut.end());
                facOut = std::move(rep);
                T p = T(1);
                for (int k = 0; k < nd.n; ++k) p *= lcOut;
                lcOut = p;
                return std::isfinite(lcOut);
            }
            default: {  // leaf polynomial: existing routes at its degree
                std::vector<T> N, D;
                if (!ratCoefT<T>(i, N, D)) return false;
                ptrim(N); ptrim(D);
                if (D.size() > 1 || N.size() <= 1 || N.size() > 65) return false;
                if (factorExactTreeT<T>(i, N, lcOut, facOut)) return true;
                return factorPolyT<T>(N, lcOut, facOut, 64);
            }
        }
    };
    Fac out;
    T lcOut;
    if (!rec(f, lcOut, out, 0)) return false;
    if (lcOut == T(0) || !std::isfinite(lcOut)) return false;
    if (facDeg(out) != d) return false;
    std::sort(out.begin(), out.end(),
              [](const std::vector<T>& a, const std::vector<T>& b) {
                  const bool al = a.size() == 2, bl = b.size() == 2;
                  if (al != bl) return al;
                  if (al) return -a[0] < -b[0];
                  if (a[1] != b[1]) return a[1] > b[1];
                  return a[0] < b[0];
              });
    const T sc = std::max(T(1), polyNormT<T>(Pm));
    if (!factorProdMatches<T>(out, Pm, lcOut, sc, T(1e-6))) return false;
    lc = lcOut;
    fac = std::move(out);
    return true;
}
// Factor over symbolic parameters (round 699, heavy algebraic
// core part 42): factor(a^2-b^2), factor(x^2-a^2) and
// factor(x^2+2*a*x+a^2) used to come back unchanged, because the
// multivariate routes only extract grids in x, y, z with numeric
// coefficients and a Param leaf refuses extraction. But a
// polynomial in at most three atoms drawn from {x, y, z} plus
// parameters is, under renaming those atoms onto the x/y/z slots
// (x, y, z keep their own slot when present, parameters fill the
// free slots in index order), exactly a polynomial the existing
// multivariate factor already handles -- and every route there
// validates its product against the extracted grid, so the
// renamed factorisation is a polynomial identity in the original
// atoms too. This runs only as a fallback after the existing
// routes refuse, so anything that factored before is
// byte-identical; four or more atoms (a, b, c, d) still refuse
// cleanly (the 4+ variable debt), as do non-polynomial shapes
// (sin(a), a^b, division by a parameter: the renamed grid
// extraction refuses). Same k semantics as factorRatT; NIL means
// refusal for every k (callers map it to f / error).
template <typename T> inline Id Engine::factorParamT(Id f, int k) {
    std::map<int, Id> atoms;  // 0,1,2 = x,y,z; 3+idx = parameter
    std::unordered_set<Id> seen;
    std::vector<Id> stack{f};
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
    if (!ok || atoms.empty() || atoms.size() > 3) return NIL;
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
    const Id g = rec(f);
    if (k == 0) {
        const int n = factorCountMulT<T>(g);
        return n < 0 ? NIL : cst(T(n));
    }
    const Id r = factorRatMulT<T>(g, k);
    if (r == NIL || (k < 0 && r == g)) return NIL;
    return substVars(r, repl, active);
}
// Common-factor extraction with 4+ atoms (round 716, Cat's forced
// slice of 19/12/2026 15:24): factor(a*b+a*c+a*d) = a*(b+c+d),
// factor((a+b)*c+(a+b)*d) = (a+b)*(c+d). The 4+ atom wall is real
// (factorParamT renames into the x/y/z slots and refuses > 3 atoms;
// a 4D grid in factor_mv is the parked big item), but the most
// common case -- a factor shared by every term of a sum -- is pure
// tree reading: flatten the sum, split each term into a constant
// coefficient and a multiset of polynomial bases with exponents
// (atoms, or Add/Sub subtrees like a+b), intersect the multisets
// with minimum exponents, and take the integer gcd of the
// coefficients. Dividing each term by that common part is exact by
// construction, so the product lc * common * cofactor is a
// polynomial identity in the original atoms -- no numeric
// validation needed. This runs only as a fallback after the grid
// routes and factorParamT refuse, so anything that factored before
// is byte-identical. Same k semantics as factorRatT (count counts
// each common base with multiplicity, then the cofactor); NIL
// means refusal. The cofactor is not factored further (grouping,
// e.g. a*b*d+a*b*f+a*c*d+a*c*f = a*(b+c)*(d+f), stays a declared
// debt), non-polynomial shapes (sin(a) as a base, division by a
// parameter, negative powers) refuse cleanly, and the total degree
// of each term stays within the factor contract (<= 64).
template <typename T> inline Id Engine::factorCommonT(Id f, int k) {
    // Polynomial degree of a subtree, -1 when not polynomial.
    std::function<int(Id, int, int&)> polyDeg = [&](Id i, int depth, int& nodes) -> int {
        if (depth > 128 || ++nodes > 4096) return -1;
        const Node nd = t[i];
        switch (nd.op) {
            case Op::Const: return 0;
            case Op::Var: case Op::VarY: case Op::VarZ: case Op::Param: return 1;
            case Op::Neg: return polyDeg(nd.a, depth + 1, nodes);
            case Op::Add: case Op::Sub: {
                const int da = polyDeg(nd.a, depth + 1, nodes);
                const int db = polyDeg(nd.b, depth + 1, nodes);
                return da < 0 || db < 0 ? -1 : std::max(da, db);
            }
            case Op::Mul: {
                const int da = polyDeg(nd.a, depth + 1, nodes);
                const int db = polyDeg(nd.b, depth + 1, nodes);
                return da < 0 || db < 0 || da + db > 64 ? -1 : da + db;
            }
            case Op::Div:
                return t[nd.b].op == Op::Const && t[nd.b].v != 0
                           ? polyDeg(nd.a, depth + 1, nodes) : -1;
            case Op::PowI: {
                if (nd.n < 0) return -1;
                const int da = polyDeg(nd.a, depth + 1, nodes);
                return da < 0 || da * nd.n > 64 ? -1 : da * nd.n;
            }
            default: return -1;
        }
    };
    // Flatten the top sum into signed terms.
    std::vector<std::pair<Id, int>> raw;
    std::function<bool(Id, int, int)> collect = [&](Id i, int sign, int depth) -> bool {
        if (depth > 128 || raw.size() > 256) return false;
        const Node nd = t[i];
        if (nd.op == Op::Add) return collect(nd.a, sign, depth + 1) && collect(nd.b, sign, depth + 1);
        if (nd.op == Op::Sub) return collect(nd.a, sign, depth + 1) && collect(nd.b, -sign, depth + 1);
        if (nd.op == Op::Neg) return collect(nd.a, -sign, depth + 1);
        raw.emplace_back(i, sign);
        return true;
    };
    if (!collect(f, 1, 0) || raw.size() < 2) return NIL;
    struct Term {
        long double coeff = 1;
        std::vector<std::pair<Id, int>> fac;  // base, exponent
    };
    std::vector<Term> terms;
    for (const auto& rs : raw) {
        Term tm;
        tm.coeff = rs.second;
        std::function<bool(Id, int)> dec = [&](Id i, int depth) -> bool {
            if (depth > 128) return false;
            const Node nd = t[i];
            auto addFac = [&](Id base, int exp) {
                for (auto& fe : tm.fac)
                    if (sameTreeComm(fe.first, base)) { fe.second += exp; return; }
                tm.fac.emplace_back(base, exp);
            };
            switch (nd.op) {
                case Op::Const: tm.coeff *= nd.v; return true;
                case Op::Neg: tm.coeff = -tm.coeff; return dec(nd.a, depth + 1);
                case Op::Mul: return dec(nd.a, depth + 1) && dec(nd.b, depth + 1);
                case Op::Div:
                    if (t[nd.b].op != Op::Const || t[nd.b].v == 0) return false;
                    tm.coeff /= t[nd.b].v;
                    return dec(nd.a, depth + 1);
                case Op::PowI: {
                    if (nd.n < 0) return false;
                    if (nd.n == 0) return true;
                    if (t[nd.a].op == Op::Const) {
                        tm.coeff *= std::pow(t[nd.a].v, (long double)nd.n);
                        return true;
                    }
                    int nodes = 0;
                    if (polyDeg(nd.a, 0, nodes) < 0) return false;
                    addFac(nd.a, nd.n);
                    return true;
                }
                case Op::Var: case Op::VarY: case Op::VarZ: case Op::Param:
                    addFac(i, 1);
                    return true;
                case Op::Add: case Op::Sub: {
                    int nodes = 0;
                    if (polyDeg(i, 0, nodes) < 0) return false;
                    addFac(i, 1);
                    return true;
                }
                default: return false;
            }
        };
        if (!dec(rs.first, 0)) return NIL;
        if (!std::isfinite(tm.coeff) || tm.coeff == 0) return NIL;
        int deg = 0;
        for (const auto& fe : tm.fac) {
            int nodes = 0;
            const int d = polyDeg(fe.first, 0, nodes);
            if (d < 0 || (deg += d * fe.second) > 64) return NIL;
        }
        terms.push_back(std::move(tm));
    }
    // Intersect the factor multisets (minimum exponent per base).
    std::vector<std::pair<Id, int>> common = terms[0].fac;
    for (std::size_t j = 1; j < terms.size() && !common.empty(); ++j) {
        for (auto& ce : common) {
            int have = 0;
            for (const auto& fe : terms[j].fac)
                if (sameTreeComm(fe.first, ce.first)) { have = fe.second; break; }
            ce.second = std::min(ce.second, have);
        }
        common.erase(std::remove_if(common.begin(), common.end(),
                                     [](const std::pair<Id, int>& ce) { return ce.second <= 0; }),
                     common.end());
    }
    // Integer gcd of the coefficients, when they are all integers.
    long long g = 0;
    bool allInt = true;
    for (const auto& tm : terms) {
        if (tm.coeff != std::floor(tm.coeff) || std::abs(tm.coeff) > 1e12L) { allInt = false; break; }
        long long a = g, b = (long long)std::abs(tm.coeff);
        while (b) { const long long r = a % b; a = b; b = r; }
        g = a;
    }
    if (!allInt) g = 1;
    if (common.empty() && g <= 1) return NIL;
    // Sign follows the first term, like the grid routes
    // (factor(-a*b-a*c) = -1*a*(c+b)).
    long double lc = (long double)g;
    if (terms[0].coeff < 0) lc = -lc;
    // Cofactor: each term divided by lc * common, summed in order.
    Id cofactor = NIL;
    for (const auto& tm : terms) {
        const long double c = tm.coeff / lc;
        Id term = cst(std::abs(c));
        for (const auto& fe : tm.fac) {
            int have = fe.second;
            for (const auto& ce : common)
                if (sameTreeComm(fe.first, ce.first)) { have -= ce.second; break; }
            if (have > 0) term = mul(term, ipw(fe.first, have));
        }
        cofactor = cofactor == NIL ? (c < 0 ? ng(term) : term)
                                    : (c < 0 ? sub(cofactor, term) : add(cofactor, term));
    }
    std::vector<Id> factors;
    for (const auto& ce : common)
        for (int e = 0; e < ce.second; ++e) factors.push_back(ce.first);
    if (t[cofactor].op == Op::Const) lc *= t[cofactor].v;
    else factors.push_back(cofactor);
    if (factors.empty()) return NIL;
    if (k == 0) return cst((long double)factors.size());
    if (k >= 1)
        return k <= (int)factors.size() ? factors[(std::size_t)k - 1] : NIL;
    Id r = cst(lc);
    for (const auto& ce : common) r = mul(r, ipw(ce.first, ce.second));
    if (t[cofactor].op != Op::Const) r = mul(r, cofactor);
    return r;
}
// True when r is a product of constant/linear factors only, so a
// common-factor result needs no further splitting (round 718).
inline bool Engine::factorLinearProduct(Id r) const {
    std::function<int(Id, int)> deg = [&](Id i, int depth) -> int {
        if (depth > 128) return 99;
        const Node nd = t[i];
        switch (nd.op) {
            case Op::Const: return 0;
            case Op::Var: case Op::VarY: case Op::VarZ: case Op::Param: return 1;
            case Op::Neg: return deg(nd.a, depth + 1);
            case Op::Add: case Op::Sub:
                return std::max(deg(nd.a, depth + 1), deg(nd.b, depth + 1));
            case Op::Mul: {
                const int da = deg(nd.a, depth + 1), db = deg(nd.b, depth + 1);
                return da > 2 || db > 2 ? 99 : da + db;
            }
            case Op::Div:
                return t[nd.b].op == Op::Const ? deg(nd.a, depth + 1) : 99;
            case Op::PowI:
                return nd.n < 0 ? 99 : nd.n * deg(nd.a, depth + 1);
            default: return 99;
        }
    };
    std::vector<Id> stack{r};
    while (!stack.empty()) {
        const Id i = stack.back();
        stack.pop_back();
        const Node nd = t[i];
        if (nd.op == Op::Mul) { stack.push_back(nd.a); stack.push_back(nd.b); continue; }
        if (nd.op == Op::Neg) { stack.push_back(nd.a); continue; }
        if (deg(i, 0) > 1) return false;
    }
    return true;
}
// Quadratic factorisation in four to eight atoms (round 718,
// generalised past four atoms in round 721, heavy
// algebraic core part 60; first brick of Cat's factor-4D decision
// of 19/12/2026 15:57, after groebner 4D in round 717):
// factor(a*c+a*d+b*c+b*d), factor(x*y+x*b+a*y+a*b) and the expanded
// (a+b+c)^2-d^2 used to come back unchanged, because factorParamT
// renames into the x/y/z slots and refuses a fourth atom, and
// factorCommonT only extracts a factor shared by every term. A
// quadratic Q(v) = v^T A v + l^T v + c in 4..8 atoms that splits
// into two real linear factors has a symmetric A of rank at most
// two with at most one positive and one negative eigenvalue:
// with A = lp u u^T + ln w w^T (lp > 0 > ln), the linear parts are
// sqrt(lp) u +/- sqrt(-ln) w; rank one is a signed square (or two
// parallel linear factors). The constants then solve
// l = lc*(p0 q + q0 p), c = lc*p0*q0. Sparse extraction reuses the
// round-717 groebner pattern (exponent-vector map, Add/Sub and Mul
// spines flattened, division only by a constant); a Jacobi
// eigensolver in long double gives the candidate, coefficients are
// snapped to rationals with denominator <= 1000 when that close,
// and the candidate is accepted only when multiplying it back out
// reproduces A, l and c to 1e-9 relative -- otherwise refusal,
// never a plausible wrong product. Factors are normalised monic
// in their first atom (x, y, z, then parameters by index) and
// ordered by that atom, as on the grid routes. This runs after
// the grid, renaming and (when it already splits fully) common
// routes, so anything that factored completely before is
// byte-identical; a common result with a quadratic cofactor
// (6*(a*c+a*d+b*c+b*d)) is completed here; since round 721 the
// same Jacobi route takes five to eight atoms
// (factor(a*c+a*d+b*c+b*d+g*c+g*d) = (g+b+a)*(d+c)), and a
// common cofactor that is such a quadratic completes through
// factorGroupT. Round 728 widens the same Jacobi route to nine
// to twelve atoms (exponent vectors carry twelve slots, zero
// beyond the atom count, so the <=8-atom path is unchanged).
// Declared debts: degree != 2, thirteen or more
// atoms, definite rank-two forms and quadratics whose linear
// part leaves the span still refuse cleanly (the remaining
// factor-4D bricks). Same k semantics as
// factorRatT; NIL means refusal.
template <typename T> inline Id Engine::factorQuad4T(Id f, int k) {
    std::map<int, Id> atoms;  // 0,1,2 = x,y,z; 3+idx = parameter
    std::unordered_set<Id> seen;
    std::vector<Id> stack{f};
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
    if (!ok || atoms.size() < 4 || atoms.size() > 12) return NIL;
    const int n = static_cast<int>(atoms.size());  // rounds 721/728: 4..12 atoms
    std::vector<int> keys;
    std::vector<Id> ids;
    for (const auto& kv : atoms) { keys.push_back(kv.first); ids.push_back(kv.second); }
    auto slotOf = [&](int key) {
        for (int s = 0; s < n; ++s) if (keys[static_cast<std::size_t>(s)] == key) return s;
        return -1;
    };
    using Exp = std::array<int, 12>;
    using Poly = std::map<Exp, long double>;
    auto addInto = [](Poly& p, const Poly& q, long double sign) {
        for (const auto& kv : q) {
            long double& v = p[kv.first];
            v += sign * kv.second;
            if (v == 0) p.erase(kv.first);
        }
    };
    std::function<bool(const Poly&, const Poly&, Poly&)> mulPoly =
        [&](const Poly& a, const Poly& b, Poly& out) {
            out.clear();
            if (a.empty() || b.empty()) return true;
            if (a.size() > 4096 / b.size()) return false;
            for (const auto& ka : a)
                for (const auto& kb : b) {
                    Exp e{};  // zero past n atoms
                    int tot = 0;
                    for (int s = 0; s < n; ++s) {
                        e[static_cast<std::size_t>(s)] =
                            ka.first[static_cast<std::size_t>(s)] + kb.first[static_cast<std::size_t>(s)];
                        tot += e[static_cast<std::size_t>(s)];
                    }
                    if (tot > 2) return false;  // quadratic scope
                    long double& v = out[e];
                    v += ka.second * kb.second;
                    if (v == 0) out.erase(e);
                    if (out.size() > 4096) return false;
                }
            return true;
        };
    std::function<bool(Id, int, Poly&)> extract = [&](Id i, int depth, Poly& out) -> bool {
        if (depth > 40) return false;
        const Node nd = t[i];
        out.clear();
        switch (nd.op) {
            case Op::Const:
                if (nd.v != 0) out[Exp{}] = nd.v;
                return true;
            case Op::Var: case Op::VarY: case Op::VarZ: case Op::Param: {
                const int key = nd.op == Op::Var ? 0 : nd.op == Op::VarY ? 1
                                : nd.op == Op::VarZ ? 2 : 3 + nd.n;
                const int s = slotOf(key);
                if (s < 0) return false;
                Exp e{};
                e[static_cast<std::size_t>(s)] = 1;
                out[e] = 1;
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
                    addInto(out, q, steps[s].second ? 1.0L : -1.0L);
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
                if (nd.n < 0) return false;
                if (nd.n == 0) { out[Exp{}] = 1; return true; }
                if (t[nd.a].op == Op::Const) {
                    const long double v = std::pow(t[nd.a].v, (long double)nd.n);
                    if (v != 0) out[Exp{}] = v;
                    return true;
                }
                if (nd.n > 2) return false;
                Poly base, r;
                if (!extract(nd.a, depth + 1, base)) return false;
                out[Exp{}] = 1;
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
                const long double d = den.begin()->second;
                for (auto& kv : out) kv.second /= d;
                return true;
            }
            default: return false;
        }
    };
    Poly poly;
    if (!extract(f, 0, poly)) return NIL;
    long double A[12][12] = {};
    long double lin[12] = {};
    long double con = 0;
    for (const auto& kv : poly) {
        int idx[2] = {-1, -1};
        int deg = 0;
        for (int s = 0; s < n; ++s)
            for (int e = 0; e < kv.first[static_cast<std::size_t>(s)]; ++e) idx[deg++] = s;
        if (deg == 0) con = kv.second;
        else if (deg == 1) lin[idx[0]] = kv.second;
        else if (idx[0] == idx[1]) A[idx[0]][idx[0]] = kv.second;
        else A[idx[0]][idx[1]] = A[idx[1]][idx[0]] = kv.second / 2;
    }
    long double scale = 1;
    for (int i = 0; i < n; ++i) {
        scale = std::max(scale, std::abs(lin[i]));
        for (int j = 0; j < n; ++j) scale = std::max(scale, std::abs(A[i][j]));
    }
    scale = std::max(scale, std::abs(con));
    // Cyclic Jacobi eigensolver for the symmetric n x n A.
    long double a[12][12], V[12][12] = {};
    for (int i = 0; i < n; ++i) {
        V[i][i] = 1;
        for (int j = 0; j < n; ++j) a[i][j] = A[i][j];
    }
    for (int sweep = 0; sweep < 100; ++sweep) {
        long double off = 0;
        for (int p = 0; p < n; ++p)
            for (int q = p + 1; q < n; ++q) off = std::max(off, std::abs(a[p][q]));
        if (off <= 1e-18L * scale) break;
        for (int p = 0; p < n; ++p)
            for (int q = p + 1; q < n; ++q) {
                if (std::abs(a[p][q]) <= 1e-18L * scale) continue;
                const long double tau = (a[q][q] - a[p][p]) / (2 * a[p][q]);
                const long double tt = (tau >= 0 ? 1.0L : -1.0L) /
                                       (std::abs(tau) + std::sqrt(1 + tau * tau));
                const long double cs = 1 / std::sqrt(1 + tt * tt);
                const long double sn = tt * cs;
                for (int i = 0; i < n; ++i) {
                    const long double aip = a[i][p], aiq = a[i][q];
                    a[i][p] = cs * aip - sn * aiq;
                    a[i][q] = sn * aip + cs * aiq;
                }
                for (int i = 0; i < n; ++i) {
                    const long double api = a[p][i], aqi = a[q][i];
                    a[p][i] = cs * api - sn * aqi;
                    a[q][i] = sn * api + cs * aqi;
                }
                for (int i = 0; i < n; ++i) {
                    const long double vip = V[i][p], viq = V[i][q];
                    V[i][p] = cs * vip - sn * viq;
                    V[i][q] = sn * vip + cs * viq;
                }
            }
    }
    long double lam[12];
    long double lamMax = 0;
    for (int i = 0; i < n; ++i) {
        lam[i] = a[i][i];
        lamMax = std::max(lamMax, std::abs(lam[i]));
    }
    if (lamMax == 0) return NIL;  // degree < 2
    int sig = 0, iPos = -1, iNeg = -1;
    for (int i = 0; i < n; ++i) {
        if (std::abs(lam[i]) <= 1e-12L * lamMax) continue;
        ++sig;
        if (lam[i] > 0) iPos = i; else iNeg = i;
    }
    long double p[12], q[12], lc = 1;
    long double p0 = 0, q0 = 0;
    if (sig == 2 && iPos >= 0 && iNeg >= 0) {
        const long double al = std::sqrt(lam[iPos]);
        const long double be = std::sqrt(-lam[iNeg]);
        for (int i = 0; i < n; ++i) {
            p[i] = al * V[i][iPos] + be * V[i][iNeg];
            q[i] = al * V[i][iPos] - be * V[i][iNeg];
        }
        long double gpp = 0, gpq = 0, gqq = 0, rp = 0, rq = 0;
        for (int i = 0; i < n; ++i) {
            gpp += p[i] * p[i];
            gpq += p[i] * q[i];
            gqq += q[i] * q[i];
            rp += p[i] * lin[i];
            rq += q[i] * lin[i];
        }
        const long double det = gpp * gqq - gpq * gpq;
        if (std::abs(det) <= 1e-24L * gpp * gqq) return NIL;
        q0 = (rp * gqq - rq * gpq) / det;  // l = q0 p + p0 q
        p0 = (rq * gpp - rp * gpq) / det;
    } else if (sig == 1) {
        const int i0 = iPos >= 0 ? iPos : iNeg;
        lc = lam[i0] > 0 ? 1.0L : -1.0L;
        const long double al = std::sqrt(std::abs(lam[i0]));
        for (int i = 0; i < n; ++i) p[i] = q[i] = al * V[i][i0];
        long double pp = 0, rp = 0;
        for (int i = 0; i < n; ++i) { pp += p[i] * p[i]; rp += p[i] * lin[i]; }
        const long double s = rp / (lc * pp);       // p0 + q0
        const long double prod = con / lc;           // p0 * q0
        long double disc = s * s - 4 * prod;
        if (disc < -1e-12L * scale) return NIL;
        disc = std::sqrt(std::max(disc, 0.0L));
        p0 = (s + disc) / 2;
        q0 = (s - disc) / 2;
    } else {
        return NIL;  // definite rank two, or rank > 2: no real split
    }
    // Factor vectors with the constant last; normalise monic in
    // the first atom present, folding the scale into lc.
    long double F[2][13];  // constant term at index n (round 728: n<=12)
    for (int i = 0; i < n; ++i) { F[0][i] = p[i]; F[1][i] = q[i]; }
    F[0][n] = p0;
    F[1][n] = q0;
    for (int g = 0; g < 2; ++g) {
        long double mx = 0;
        for (int i = 0; i < n; ++i) mx = std::max(mx, std::abs(F[g][i]));
        if (mx == 0) return NIL;
        int first = -1;
        for (int i = 0; i < n; ++i)
            if (std::abs(F[g][i]) > 1e-12L * mx) { first = i; break; }
        if (first < 0) return NIL;
        const long double d = F[g][first];
        for (int i = 0; i <= n; ++i) F[g][i] /= d;
        lc *= d;
        for (int i = 0; i <= n; ++i)
            if (std::abs(F[g][i]) <= 1e-13L) F[g][i] = 0;
    }
    auto validate = [&](long double lcV, const long double FV[2][13]) {
        long double err = std::abs(lcV * FV[0][n] * FV[1][n] - con);
        for (int i = 0; i < n; ++i) {
            err = std::max(err, std::abs(lcV * (FV[0][n] * FV[1][i] +
                                               FV[1][n] * FV[0][i]) - lin[i]));
            for (int j = 0; j < n; ++j)
                err = std::max(err, std::abs(lcV * (FV[0][i] * FV[1][j] +
                                                   FV[1][i] * FV[0][j]) / 2 - A[i][j]));
        }
        return err <= 1e-9L * scale;
    };
    auto snap = [](long double v) {
        if (std::abs(v) <= 1e-13L) return 0.0L;
        for (long long den = 1; den <= 1000; ++den) {
            const long double num = std::round(v * (long double)den);
            if (std::abs(v - num / (long double)den) <=
                1e-12L * std::max(1.0L, std::abs(v)))
                return num / (long double)den;
        }
        return v;
    };
    long double FS[2][13], lcS = snap(lc);
    for (int g = 0; g < 2; ++g)
        for (int i = 0; i <= n; ++i) FS[g][i] = snap(F[g][i]);
    if (validate(lcS, FS)) {
        lc = lcS;
        for (int g = 0; g < 2; ++g)
            for (int i = 0; i <= n; ++i) F[g][i] = FS[g][i];
    } else if (!validate(lc, F)) {
        return NIL;
    }
    // Order by first atom present, then coefficients ascending
    // (so (a-b) precedes (a+b), as on the grid routes).
    auto firstIdx = [&](int g) {
        for (int i = 0; i < n; ++i) if (F[g][i] != 0) return i;
        return n;
    };
    int ord[2] = {0, 1};
    bool swapOrd = firstIdx(1) < firstIdx(0);
    if (firstIdx(1) == firstIdx(0)) {
        for (int i = 0; i <= n && !swapOrd; ++i) {
            if (F[1][i] < F[0][i]) swapOrd = true;
            else if (F[1][i] > F[0][i]) break;
        }
    }
    if (swapOrd) { ord[0] = 1; ord[1] = 0; }
    if (k == 0) return cst(2);
    auto build = [&](int g) {
        Id r = F[g][n] != 0 ? cst(F[g][n]) : NIL;
        for (int i = n - 1; i >= 0; --i) {  // reverse atom order, as fromCoef3T
            if (F[g][i] == 0) continue;
            const Id term = F[g][i] == 1 ? ids[static_cast<std::size_t>(i)]
                                          : mul(cst(F[g][i]), ids[static_cast<std::size_t>(i)]);
            r = r == NIL ? term : add(r, term);
        }
        return r == NIL ? cst(0) : r;
    };
    if (k >= 1) return k <= 2 ? build(ord[k - 1]) : NIL;
    return mul(mul(cst(lc), build(ord[0])), build(ord[1]));
}
// Linear factor of a degree 3..10 polynomial in four to eight atoms
// (round 719, generalised past four atoms in round 722, heavy
// algebraic core part 61; second brick of Cat's factor-4D decision
// of 19/12/2026 15:57, after groebner 4D in round 717 and the
// quadratic split in round 718):
// factor(expand((a+b)*(c+d)*(a+c))) and the expanded
// (a+b+c+d)^3-(a-b)^3 used to come back unchanged, and so did
// cubics in five or more atoms such as expand((a+b)*(c+d)*(g+h))
// until round 722. A linear factor
// L, normalised monic in a pivot atom, is recovered by
// specialisation: fix the other atoms at a base point and at
// base+e_j for each j; L then shows up as a real root of the
// univariate polynomial in the pivot atom, and the root at
// base+e_j minus the root at base is minus the coefficient of
// atom j in L. Every combination of real roots (Durand-Kerner in
// long double, Newton-refined) gives a candidate L; the candidate
// is divided into the sparse polynomial exactly (synthetic
// division in the pivot atom) and accepted only when multiplying
// L back by the quotient reproduces the input to 1e-9 relative,
// after snapping coefficients to rationals with denominator
// <= 1000 when that close -- otherwise refusal, never a plausible
// wrong product. The quotient is then factored further by the
// existing routes (it has strictly smaller degree, so the
// recursion terminates): a cubic can split as three linears, a
// quartic as linear times cubic, and so on. This runs after the
// grid, renaming, complete-common and quadratic routes, so
// anything that factored completely before is byte-identical; a
// partial common result is completed here when a linear factor
// exists; since round 722 the same specialisation route takes
// five to eight atoms (the first four base coordinates are
// unchanged, so the four-atom path is identical), with a global
// candidate budget so many-atom refusals stay fast. Round 724
// raises the degree ceiling from 6 to 10 and the combination
// cap from 10000 to 100000, guarded by a cheap prefilter: a
// candidate's predicted root at a second base point must lie
// near a real root there before the exact division runs, so
// enumerating degree 7..10 combinations stays fast on
// refusals. Round 728 widens the route to nine to twelve
// atoms: the root-combination walk would explode there
// (degree^atoms combinations), so many-atom candidates come
// from the gradient instead -- at a point xi where a linear
// factor L (monic in the pivot atom) vanishes and the
// cofactor Q does not, grad P(xi) = Q(xi) grad L, so the
// coefficient ratios grad_s/grad_pivot read L off directly.
// The gradient is sampled at xi +/- delta along the pivot
// and averaged, cancelling the O(delta) term; that also
// reaches a repeated linear factor, whose gradient vanishes
// at xi itself. Candidates still face the exact division and
// multiply-back validation, under a small attempt budget so
// many-atom refusals stay fast; the <=8-atom walk is
// unchanged. Declared
// debts: degree outside 3..10, thirteen or more atoms, root
// combinations past the cap/budget (high degree in many
// atoms, e.g. degree 7 in six atoms), and
// products with no real linear factor (quad*quad,
// a^3+b^3+c^3+d^3) still refuse cleanly. Same k semantics as
// factorRatT (the count excludes the leading constant); NIL means
// refusal.
template <typename T> inline Id Engine::factorLin4T(Id f, int k) {
    std::map<int, Id> atoms;  // 0,1,2 = x,y,z; 3+idx = parameter
    std::unordered_set<Id> seen;
    std::vector<Id> stack{f};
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
    if (!ok || atoms.size() < 4 || atoms.size() > 12) return NIL;
    const int n = static_cast<int>(atoms.size());  // rounds 722/728: 4..12 atoms
    std::vector<int> keys;
    std::vector<Id> ids;
    for (const auto& kv : atoms) { keys.push_back(kv.first); ids.push_back(kv.second); }
    auto slotOf = [&](int key) {
        for (int s = 0; s < n; ++s) if (keys[static_cast<std::size_t>(s)] == key) return s;
        return -1;
    };
    using Exp = std::array<int, 12>;
    using Poly = std::map<Exp, long double>;
    auto addInto = [](Poly& p, const Poly& q, long double sign) {
        for (const auto& kv : q) {
            long double& v = p[kv.first];
            v += sign * kv.second;
            if (v == 0) p.erase(kv.first);
        }
    };
    std::function<bool(const Poly&, const Poly&, Poly&)> mulPoly =
        [&](const Poly& a, const Poly& b, Poly& out) {
            out.clear();
            if (a.empty() || b.empty()) return true;
            if (a.size() > 4096 / b.size()) return false;
            for (const auto& ka : a)
                for (const auto& kb : b) {
                    Exp e{};  // zero past n slots (round 722)
                    int tot = 0;
                    for (int s = 0; s < n; ++s) {
                        e[static_cast<std::size_t>(s)] =
                            ka.first[static_cast<std::size_t>(s)] + kb.first[static_cast<std::size_t>(s)];
                        tot += e[static_cast<std::size_t>(s)];
                    }
                    if (tot > 10) return false;  // degree 3..10 scope (round 724)
                    long double& v = out[e];
                    v += ka.second * kb.second;
                    if (v == 0) out.erase(e);
                    if (out.size() > 4096) return false;
                }
            return true;
        };
    std::function<bool(Id, int, Poly&)> extract = [&](Id i, int depth, Poly& out) -> bool {
        if (depth > 40) return false;
        const Node nd = t[i];
        out.clear();
        switch (nd.op) {
            case Op::Const:
                if (nd.v != 0) out[Exp{}] = nd.v;
                return true;
            case Op::Var: case Op::VarY: case Op::VarZ: case Op::Param: {
                const int key = nd.op == Op::Var ? 0 : nd.op == Op::VarY ? 1
                                : nd.op == Op::VarZ ? 2 : 3 + nd.n;
                const int s = slotOf(key);
                if (s < 0) return false;
                Exp e{0, 0, 0, 0};
                e[static_cast<std::size_t>(s)] = 1;
                out[e] = 1;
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
                    addInto(out, q, steps[s].second ? 1.0L : -1.0L);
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
                if (nd.n < 0) return false;
                if (nd.n == 0) { out[Exp{}] = 1; return true; }
                if (t[nd.a].op == Op::Const) {
                    const long double v = std::pow(t[nd.a].v, (long double)nd.n);
                    if (v != 0) out[Exp{}] = v;
                    return true;
                }
                if (nd.n > 10) return false;  // round 724
                Poly base, r;
                if (!extract(nd.a, depth + 1, base)) return false;
                out[Exp{}] = 1;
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
                const long double d = den.begin()->second;
                for (auto& kv : out) kv.second /= d;
                return true;
            }
            default: return false;
        }
    };
    Poly poly;
    if (!extract(f, 0, poly) || poly.empty() || poly.size() > 4096) return NIL;  // round 724
    int deg = 0;
    long double scale = 0;
    for (const auto& kv : poly) {
        int tot = 0;
        for (int s = 0; s < n; ++s) tot += kv.first[static_cast<std::size_t>(s)];
        deg = std::max(deg, tot);
        scale = std::max(scale, std::abs(kv.second));
    }
    if (deg < 3 || deg > 10 || scale == 0) return NIL;  // round 724: was 6
    auto snap = [](long double v) {
        if (std::abs(v) <= 1e-13L) return 0.0L;
        for (long long den = 1; den <= 1000; ++den) {
            const long double num = std::round(v * (long double)den);
            if (std::abs(v - num / (long double)den) <=
                1e-8L * std::max(1.0L, std::abs(v)))
                return num / (long double)den;
        }
        return v;
    };
    auto buildPoly = [&](const Poly& p) {
        Id r = NIL;
        for (auto it = p.rbegin(); it != p.rend(); ++it) {
            if (it->second == 0) continue;
            Id mono = NIL;
            for (int s = 0; s < n; ++s) {
                const int e = it->first[static_cast<std::size_t>(s)];
                if (e == 0) continue;
                const Id fac = ipw(ids[static_cast<std::size_t>(s)], e);
                mono = mono == NIL ? fac : mul(mono, fac);
            }
            const Id term = mono == NIL ? cst(it->second)
                            : it->second == 1 ? mono
                                              : mul(cst(it->second), mono);
            r = r == NIL ? term : add(r, term);
        }
        return r == NIL ? cst(0) : r;
    };
    Poly foundL, foundQ;
    auto tryCandidate = [&](int pivot, const long double pIn[12], long double p0In) {
        for (int variant = 0; variant < 2; ++variant) {
            long double p[12];
            for (int s = 0; s < n; ++s) p[s] = variant == 0 ? snap(pIn[s]) : pIn[s];
            p[pivot] = 1;
            const long double p0 = variant == 0 ? snap(p0In) : p0In;
            Poly lin, rest;  // L = pivot atom + rest
            Exp ep{0, 0, 0, 0};
            ep[static_cast<std::size_t>(pivot)] = 1;
            lin[ep] = 1;
            if (p0 != 0) { lin[Exp{}] = p0; rest[Exp{}] = p0; }
            for (int s = 0; s < n; ++s) {
                if (s == pivot || p[s] == 0) continue;
                Exp e{0, 0, 0, 0};
                e[static_cast<std::size_t>(s)] = 1;
                lin[e] = p[s];
                rest[e] = p[s];
            }
            int dp = 0;
            for (const auto& kv : poly)
                dp = std::max(dp, kv.first[static_cast<std::size_t>(pivot)]);
            if (dp < 1) return false;
            std::vector<Poly> A(static_cast<std::size_t>(dp) + 1);
            for (const auto& kv : poly) {
                Exp e = kv.first;
                const int m = e[static_cast<std::size_t>(pivot)];
                e[static_cast<std::size_t>(pivot)] = 0;
                A[static_cast<std::size_t>(m)][e] += kv.second;
            }
            std::vector<Poly> Q(static_cast<std::size_t>(dp));
            Q[static_cast<std::size_t>(dp) - 1] = A[static_cast<std::size_t>(dp)];
            bool divOk = true;
            for (int m = dp - 1; m >= 1 && divOk; --m) {
                Poly prod;
                if (!mulPoly(rest, Q[static_cast<std::size_t>(m)], prod)) { divOk = false; break; }
                Q[static_cast<std::size_t>(m) - 1] = A[static_cast<std::size_t>(m)];
                addInto(Q[static_cast<std::size_t>(m) - 1], prod, -1.0L);
            }
            if (!divOk) continue;
            Poly prod0;
            if (!mulPoly(rest, Q[0], prod0)) continue;
            Poly rem = A[0];
            addInto(rem, prod0, -1.0L);
            long double remMax = 0;
            for (const auto& kv : rem) remMax = std::max(remMax, std::abs(kv.second));
            if (remMax > 1e-7L * scale) continue;
            Poly quot;
            for (int m = 0; m < dp; ++m)
                for (const auto& kv : Q[static_cast<std::size_t>(m)]) {
                    Exp e = kv.first;
                    e[static_cast<std::size_t>(pivot)] = m;
                    long double v = kv.second;
                    if (std::abs(v) <= 1e-12L * scale) continue;
                    if (variant == 0) v = snap(v);
                    if (v != 0) quot[e] = v;
                }
            Poly back;
            if (!mulPoly(lin, quot, back)) continue;
            long double err = 0;
            for (const auto& kv : poly) {
                const auto it = back.find(kv.first);
                err = std::max(err, std::abs((it == back.end() ? 0.0L : it->second) - kv.second));
            }
            for (const auto& kv : back)
                if (poly.find(kv.first) == poly.end())
                    err = std::max(err, std::abs(kv.second));
            if (err <= 1e-9L * scale) {
                foundL = lin;
                foundQ = quot;
                return true;
            }
        }
        return false;
    };
    auto realRoots = [&](int pivot, const long double assign[12]) {
        std::vector<long double> roots;
        std::vector<long double> c(static_cast<std::size_t>(deg) + 1, 0.0L);
        for (const auto& kv : poly) {
            long double v = kv.second;
            for (int s = 0; s < n; ++s) {
                if (s == pivot) continue;
                for (int e = 0; e < kv.first[static_cast<std::size_t>(s)]; ++e)
                    v *= assign[s];
            }
            c[static_cast<std::size_t>(kv.first[static_cast<std::size_t>(pivot)])] += v;
        }
        long double cScale = 0;
        for (long double v : c) cScale = std::max(cScale, std::abs(v));
        while (c.size() > 1 && std::abs(c.back()) <= 1e-12L * cScale) c.pop_back();
        if (c.size() < 2) return roots;
        const int n = static_cast<int>(c.size()) - 1;
        if (n == 1) {
            roots.push_back(-c[0] / c[1]);
            return roots;
        }
        std::vector<std::complex<long double>> z(static_cast<std::size_t>(n));
        long double radius = 1;
        for (int i = 0; i < n; ++i)
            radius = std::max(radius, 1.0L + std::pow(std::abs(c[static_cast<std::size_t>(i)] /
                                                             c[static_cast<std::size_t>(n)]),
                                                       1.0L / (long double)(n - i)));
        const long double pi = std::acos(-1.0L);
        for (int i = 0; i < n; ++i)
            z[static_cast<std::size_t>(i)] =
                std::polar(radius, 2.0L * pi * (long double)i / (long double)n + 0.3L);
        for (int iter = 0; iter < 300; ++iter) {
            long double maxCorr = 0;
            for (int i = 0; i < n; ++i) {
                std::complex<long double> val = c[static_cast<std::size_t>(n)];
                for (int j = n - 1; j >= 0; --j)
                    val = val * z[static_cast<std::size_t>(i)] + c[static_cast<std::size_t>(j)];
                std::complex<long double> den = c[static_cast<std::size_t>(n)];
                for (int j = 0; j < n; ++j) {
                    if (j == i) continue;
                    den *= z[static_cast<std::size_t>(i)] - z[static_cast<std::size_t>(j)];
                }
                if (std::abs(den) == 0) {
                    z[static_cast<std::size_t>(i)] += std::complex<long double>(1e-9L, 1e-9L);
                    continue;
                }
                const std::complex<long double> corr = val / den;
                z[static_cast<std::size_t>(i)] -= corr;
                maxCorr = std::max(maxCorr, std::abs(corr));
            }
            if (maxCorr <= 1e-18L * radius) break;
        }
        for (int i = 0; i < n; ++i) {
            const std::complex<long double> zi = z[static_cast<std::size_t>(i)];
            if (std::abs(zi.imag()) > 1e-7L * std::max(1.0L, std::abs(zi))) continue;
            long double x = zi.real();
            for (int iter = 0; iter < 30; ++iter) {  // Newton refinement
                long double val = c[static_cast<std::size_t>(n)];
                long double der = 0;
                for (int j = n - 1; j >= 0; --j) {
                    der = der * x + val;
                    val = val * x + c[static_cast<std::size_t>(j)];
                }
                if (der == 0) break;
                const long double step = val / der;
                x -= step;
                if (std::abs(step) <= 1e-18L * std::max(1.0L, std::abs(x))) break;
            }
            long double val = c[static_cast<std::size_t>(n)];
            long double bound = std::abs(c[static_cast<std::size_t>(n)]);
            for (int j = n - 1; j >= 0; --j) {
                val = val * x + c[static_cast<std::size_t>(j)];
                bound = bound * std::abs(x) + std::abs(c[static_cast<std::size_t>(j)]);
            }
            if (std::abs(val) > 1e-6L * bound) continue;
            bool dup = false;
            for (long double r : roots)
                if (std::abs(r - x) <= 1e-9L * std::max(1.0L, std::abs(x))) dup = true;
            if (!dup) roots.push_back(x);
        }
        std::sort(roots.begin(), roots.end());
        return roots;
    };
    static const long double bases[3][12] = {
        {0.37L, -1.13L, 2.71L, 0.53L, 1.91L, -0.67L, 2.29L, -1.47L,
         1.17L, -0.31L, 2.03L, -1.89L},
        {-1.71L, 0.43L, 0.97L, -2.33L, 0.83L, -2.07L, 1.39L, 0.29L,
         -1.07L, 2.41L, -0.59L, 1.73L},
        {2.13L, 1.57L, -0.61L, 1.03L, -0.97L, 2.53L, -1.83L, 0.71L,
         -2.21L, 0.89L, 1.31L, -0.43L},
    };
    long long candBudget = 200000;  // rounds 722/724: bounds many-atom refusals
    bool found = false;
    if (n > 8) {  // round 728: gradient candidates, 9..12 atoms
        int gradBudget = 48;
        auto gradientAt = [&](const long double pt[12], long double grad[12]) {
            for (int s = 0; s < n; ++s) grad[s] = 0;
            for (const auto& kv : poly) {
                for (int s = 0; s < n; ++s) {
                    const int e = kv.first[static_cast<std::size_t>(s)];
                    if (e == 0) continue;
                    long double v = kv.second * (long double)e;
                    for (int u = 0; u < n; ++u) {
                        int eu = kv.first[static_cast<std::size_t>(u)];
                        if (u == s) --eu;
                        for (int j = 0; j < eu; ++j) v *= pt[u];
                    }
                    grad[s] += v;
                }
            }
        };
        for (int pivot = 0; pivot < n && !found && gradBudget > 0; ++pivot)
            for (int b = 0; b < 3 && !found && gradBudget > 0; ++b) {
                long double base[12];
                for (int s = 0; s < n; ++s) base[s] = bases[b][s];
                for (long double r : realRoots(pivot, base)) {
                    if (gradBudget <= 0) break;
                    const long double delta = 1e-7L * std::max(1.0L, std::abs(r));
                    long double coef[12] = {};
                    bool usable = true;
                    for (int side = 0; side < 2; ++side) {
                        long double pt[12], grad[12];
                        for (int s = 0; s < n; ++s) pt[s] = base[s];
                        pt[pivot] = r + (side == 0 ? delta : -delta);
                        gradientAt(pt, grad);
                        long double gMax = 0;
                        for (int s = 0; s < n; ++s)
                            gMax = std::max(gMax, std::abs(grad[s]));
                        if (gMax == 0 ||
                            std::abs(grad[pivot]) <= 1e-12L * gMax) {
                            usable = false;
                            break;
                        }
                        for (int s = 0; s < n; ++s)
                            coef[s] += 0.5L * grad[s] / grad[pivot];
                    }
                    if (!usable) continue;
                    coef[pivot] = 1;
                    long double p0 = -r;
                    for (int s = 0; s < n; ++s)
                        if (s != pivot) p0 -= coef[s] * base[s];
                    --gradBudget;
                    found = tryCandidate(pivot, coef, p0);
                    if (found) break;
                }
            }
    }
    for (int pivot = 0; pivot < n && !found && n <= 8; ++pivot) {
        std::vector<int> others;
        for (int s = 0; s < n; ++s) if (s != pivot) others.push_back(s);
        for (int b = 0; b < 3 && !found; ++b) {
            long double assign[12][12];
            for (int s = 0; s < n; ++s) assign[0][s] = bases[b][s];
            for (int j = 0; j < n - 1; ++j) {
                for (int s = 0; s < n; ++s) assign[j + 1][s] = bases[b][s];
                assign[j + 1][others[static_cast<std::size_t>(j)]] += 1.0L;
            }
            std::vector<std::vector<long double>> lists;
            std::size_t combos = 1;
            bool bad = false;
            for (int a = 0; a < n; ++a) {
                lists.push_back(realRoots(pivot, assign[a]));
                if (lists.back().empty()) bad = true;
                combos *= lists.back().size();
            }
            if (bad || combos > 100000) continue;  // round 724: was 10000
            // Round 724 prefilter: a true factor's root at a second
            // base point must appear in that assignment's real-root
            // list. Checking that is far cheaper than the exact
            // division in tryCandidate, so degree 7..10 (and
            // many-atom degree 5..6) combinations can be enumerated
            // without the division cost exploding on refusals. The
            // tolerance is loose (multiple roots are only located
            // to ~eps^(1/m)); false positives still face the exact
            // multiply-back validation, and an empty check list
            // disables the filter rather than rejecting everything.
            long double checkAssign[12];
            for (int s2 = 0; s2 < n; ++s2) checkAssign[s2] = bases[(b + 1) % 3][s2];
            const std::vector<long double> checkRoots = realRoots(pivot, checkAssign);
            long double chosen[12] = {};
            std::function<bool(int)> walk = [&](int idx) -> bool {
                if (idx == n) {
                    if (--candBudget < 0) return false;
                    long double p[12] = {};
                    p[pivot] = 1;
                    long double p0 = -chosen[0];
                    for (int j = 0; j < n - 1; ++j) {
                        const int s = others[static_cast<std::size_t>(j)];
                        p[s] = chosen[0] - chosen[j + 1];
                        p0 -= p[s] * bases[b][s];
                    }
                    if (!checkRoots.empty()) {
                        long double pred = -p0;
                        for (int s2 = 0; s2 < n; ++s2)
                            if (s2 != pivot) pred -= p[s2] * checkAssign[s2];
                        const long double tol = 2e-3L * std::max(1.0L, std::abs(pred));
                        bool near = false;
                        for (long double r : checkRoots)
                            if (std::abs(r - pred) <= tol) { near = true; break; }
                        if (!near) return false;
                    }
                    return tryCandidate(pivot, p, p0);
                }
                for (long double r : lists[static_cast<std::size_t>(idx)]) {
                    chosen[idx] = r;
                    if (walk(idx + 1)) return true;
                }
                return false;
            };
            found = walk(0);
        }
    }
    if (!found) return NIL;
    const Id linNode = buildPoly(foundL);
    const Id quotNode = buildPoly(foundQ);
    const int qCount = factorCountT<T>(quotNode);
    if (qCount >= 1) {
        if (k == 0) return cst(1 + qCount);
        if (k == 1) return linNode;
        if (k > 1) return factorRatT<T>(quotNode, k - 1);
        Id qProd = factorRatT<T>(quotNode, -1);
        if (qProd == NIL) qProd = quotNode;
        std::function<Id(Id, Id)> flatten = [&](Id left, Id right) -> Id {
            if (t[right].op == Op::Mul)
                return mul(flatten(left, t[right].a), t[right].b);
            return mul(left, right);
        };
        return flatten(linNode, qProd);
    }
    // Unsplit cofactor: normalise by its leading coefficient, as
    // the quadratic route folds its scale into lc.
    long double lcQ = 1;
    int bestDeg = -1;
    Exp bestExp{};
    for (const auto& kv : foundQ) {
        int tot = 0;
        for (int s = 0; s < n; ++s) tot += kv.first[static_cast<std::size_t>(s)];
        if (tot > bestDeg || (tot == bestDeg && kv.first > bestExp)) {
            bestDeg = tot;
            bestExp = kv.first;
            lcQ = kv.second;
        }
    }
    Poly quotMonic = foundQ;
    for (auto& kv : quotMonic) kv.second /= lcQ;
    if (k == 0) return cst(2);
    if (k == 1) return linNode;
    if (k == 2) return buildPoly(quotMonic);
    if (k > 2) return NIL;
    return mul(mul(cst(lcQ), linNode), buildPoly(quotMonic));
}
// Quartic in four to eight atoms as a product of two quadratics
// with no real linear factor (round 725, heavy algebraic core
// part 67; last named brick of Cat's factor-4D decision of
// 19/12/2026 15:57): the expanded (a^2+b^2+1)*(c^2+d^2+1) and
// (a^2+a*b+b^2+1)*(c^2-c*d+d^2+2) used to come back unchanged,
// because the quadratic route splits degree two and the linear
// route needs a real linear factor, which definite quadratics
// do not have. Here both quadratic factors are recovered at
// once by undetermined coefficients: with Q1, Q2 ranging over
// the monomials of degree <= 2, every coefficient of Q1*Q2 is a
// bilinear equation in the unknown coefficients, solved by
// Levenberg-damped Gauss-Newton in long double from
// deterministic starts (two structured diagonal starts, then
// fixed-seed pseudo-random ones), with one balance row
// |Q1|^2 = |Q2|^2 fixing the reciprocal scaling. Coefficients
// snap to rationals with denominator <= 1000 when that close,
// and a candidate is accepted only when multiplying it back
// out reproduces the input coefficients to 1e-9 relative --
// otherwise refusal, never a plausible wrong product. Each
// factor is normalised monic in its first monomial (degree
// two first, then linear, then constant) and the pair is
// ordered by that monomial, then coefficients. Runs after the
// grid, renaming, complete-common, quadratic and linear
// routes, so anything that factored completely before is
// byte-identical; a partial common result whose cofactor is
// such a quartic completes through factorGroupT. Round 726 generalises the same
// undetermined-coefficient solve to degree five
// (quadratic*cubic, up to seven atoms) and degree six
// (cubic*cubic, up to six atoms), the next candidate named in
// round 725; the quartic path keeps its exact starts, so its
// results are unchanged. Round 727 extends the same solve to
// degree seven (cubic*quartic, up to six atoms) and degree
// eight (quartic*quartic, up to five atoms) with leaner start
// budgets, the next candidate named in round 726; degrees
// 4..6 keep their exact starts and caps. Declared debts:
// degree outside 4..8, nine or more atoms (eight at degree
// five, seven at degrees six and seven, six at degree eight),
// and inputs whose factors the deterministic starts do not
// reach (a^4+b^4+c^4+d^4 refuses) still refuse cleanly.
// Same k
// semantics as factorRatT (the count excludes the leading
// constant); NIL means refusal.
template <typename T> inline Id Engine::factorQuadQuadT(Id f, int k) {
    std::map<int, Id> atoms;  // 0,1,2 = x,y,z; 3+idx = parameter
    std::unordered_set<Id> seen;
    std::vector<Id> stack{f};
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
    if (!ok || atoms.size() < 4 || atoms.size() > 8) return NIL;
    const int n = static_cast<int>(atoms.size());
    std::vector<int> keys;
    std::vector<Id> ids;
    for (const auto& kv : atoms) { keys.push_back(kv.first); ids.push_back(kv.second); }
    auto slotOf = [&](int key) {
        for (int s = 0; s < n; ++s) if (keys[static_cast<std::size_t>(s)] == key) return s;
        return -1;
    };
    using Exp = std::array<int, 8>;
    using Poly = std::map<Exp, long double>;
    auto addInto = [](Poly& p, const Poly& q, long double sign) {
        for (const auto& kv : q) {
            long double& v = p[kv.first];
            v += sign * kv.second;
            if (v == 0) p.erase(kv.first);
        }
    };
    std::function<bool(const Poly&, const Poly&, Poly&)> mulPoly =
        [&](const Poly& a, const Poly& b, Poly& out) {
            out.clear();
            if (a.empty() || b.empty()) return true;
            if (a.size() > 4096 / b.size()) return false;
            for (const auto& ka : a)
                for (const auto& kb : b) {
                    Exp e{};  // zero past n atoms
                    int tot = 0;
                    for (int s = 0; s < n; ++s) {
                        e[static_cast<std::size_t>(s)] =
                            ka.first[static_cast<std::size_t>(s)] + kb.first[static_cast<std::size_t>(s)];
                        tot += e[static_cast<std::size_t>(s)];
                    }
                    if (tot > 8) return false;  // degree <= 8 scope
                    long double& v = out[e];
                    v += ka.second * kb.second;
                    if (v == 0) out.erase(e);
                    if (out.size() > 4096) return false;
                }
            return true;
        };
    std::function<bool(Id, int, Poly&)> extract = [&](Id i, int depth, Poly& out) -> bool {
        if (depth > 40) return false;
        const Node nd = t[i];
        out.clear();
        switch (nd.op) {
            case Op::Const:
                if (nd.v != 0) out[Exp{}] = nd.v;
                return true;
            case Op::Var: case Op::VarY: case Op::VarZ: case Op::Param: {
                const int key = nd.op == Op::Var ? 0 : nd.op == Op::VarY ? 1
                                : nd.op == Op::VarZ ? 2 : 3 + nd.n;
                const int s = slotOf(key);
                if (s < 0) return false;
                Exp e{};
                e[static_cast<std::size_t>(s)] = 1;
                out[e] = 1;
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
                    addInto(out, q, steps[s].second ? 1.0L : -1.0L);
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
                if (nd.n < 0) return false;
                if (nd.n == 0) { out[Exp{}] = 1; return true; }
                if (t[nd.a].op == Op::Const) {
                    const long double v = std::pow(t[nd.a].v, (long double)nd.n);
                    if (v != 0) out[Exp{}] = v;
                    return true;
                }
                if (nd.n > 8) return false;
                Poly base, r;
                if (!extract(nd.a, depth + 1, base)) return false;
                out[Exp{}] = 1;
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
                const long double d = den.begin()->second;
                for (auto& kv : out) kv.second /= d;
                return true;
            }
            default: return false;
        }
    };
    Poly poly;
    if (!extract(f, 0, poly) || poly.empty()) return NIL;
    int maxDeg = 0;
    long double scale = 0;
    for (const auto& kv : poly) {
        int tot = 0;
        for (int s = 0; s < n; ++s) tot += kv.first[static_cast<std::size_t>(s)];
        maxDeg = std::max(maxDeg, tot);
        scale = std::max(scale, std::abs(kv.second));
    }
    if (maxDeg < 4 || maxDeg > 8 || scale == 0) return NIL;
    // Round 726: degree five splits quadratic*cubic and degree
    // six cubic*cubic (the quartic quadratic*quadratic route of
    // round 725 generalised); round 727 adds degree seven
    // cubic*quartic and degree eight quartic*quartic. Larger
    // atom counts at the higher degrees refuse cleanly rather
    // than burn the start budget.
    if (maxDeg == 5 && n > 7) return NIL;
    if (maxDeg == 6 && n > 6) return NIL;
    if (maxDeg == 7 && n > 6) return NIL;
    if (maxDeg == 8 && n > 5) return NIL;
    const int d1 = maxDeg / 2, d2 = maxDeg - d1;
    // Monomials of degree <= 2 (factor basis) and <= 4 (equations),
    // ordered degree descending, then exponent vector descending,
    // so a^2, a*b, ..., b^2, ..., a, b, ..., 1.
    auto monomials = [&](int maxD) {
        std::vector<Exp> out;
        Exp cur{};
        std::function<void(int, int)> rec = [&](int pos, int rem) {
            if (pos == n - 1) {
                for (int e = 0; e <= rem; ++e) {
                    cur[static_cast<std::size_t>(pos)] = e;
                    out.push_back(cur);
                }
                cur[static_cast<std::size_t>(pos)] = 0;
                return;
            }
            for (int e = 0; e <= rem; ++e) {
                cur[static_cast<std::size_t>(pos)] = e;
                rec(pos + 1, rem - e);
            }
            cur[static_cast<std::size_t>(pos)] = 0;
        };
        rec(0, maxD);
        auto degOf = [&](const Exp& e) {
            int d = 0;
            for (int s = 0; s < n; ++s) d += e[static_cast<std::size_t>(s)];
            return d;
        };
        std::sort(out.begin(), out.end(), [&](const Exp& a, const Exp& b) {
            const int da = degOf(a), db = degOf(b);
            if (da != db) return da > db;
            return a > b;
        });
        return out;
    };
    const std::vector<Exp> M2 = monomials(d1);
    const std::vector<Exp> M3 = monomials(d2);
    const std::vector<Exp> M4 = monomials(maxDeg);
    const int m = static_cast<int>(M2.size());
    const int mB = static_cast<int>(M3.size());
    const int E = static_cast<int>(M4.size());
    std::map<Exp, int> idx4, idx2, idx3;
    for (int i = 0; i < E; ++i) idx4[M4[static_cast<std::size_t>(i)]] = i;
    for (int i = 0; i < m; ++i) idx2[M2[static_cast<std::size_t>(i)]] = i;
    for (int i = 0; i < mB; ++i) idx3[M3[static_cast<std::size_t>(i)]] = i;
    std::vector<long double> P(static_cast<std::size_t>(E), 0);
    for (const auto& kv : poly) P[static_cast<std::size_t>(idx4[kv.first])] = kv.second / scale;
    // Convolution pairs per equation.
    std::vector<std::vector<std::pair<int, int>>> pairs(static_cast<std::size_t>(E));
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < mB; ++j) {
            Exp e{};
            for (int s = 0; s < n; ++s)
                e[static_cast<std::size_t>(s)] = M2[static_cast<std::size_t>(i)][static_cast<std::size_t>(s)] +
                                                 M3[static_cast<std::size_t>(j)][static_cast<std::size_t>(s)];
            pairs[static_cast<std::size_t>(idx4[e])].emplace_back(i, j);
        }
    auto residual = [&](const std::vector<long double>& q, std::vector<long double>& r) {
        r.assign(static_cast<std::size_t>(E) + 1, 0);
        for (int e = 0; e < E; ++e) {
            long double acc = -P[static_cast<std::size_t>(e)];
            for (const auto& pr : pairs[static_cast<std::size_t>(e)])
                acc += q[static_cast<std::size_t>(pr.first)] * q[static_cast<std::size_t>(m + pr.second)];
            r[static_cast<std::size_t>(e)] = acc;
        }
        long double bal = 0;
        for (int i = 0; i < m; ++i) bal += q[static_cast<std::size_t>(i)] * q[static_cast<std::size_t>(i)];
        for (int i = 0; i < mB; ++i)
            bal -= q[static_cast<std::size_t>(m + i)] * q[static_cast<std::size_t>(m + i)];
        r[static_cast<std::size_t>(E)] = 0.1L * bal;
    };
    auto maxResid = [&](const std::vector<long double>& q) {
        std::vector<long double> r;
        residual(q, r);
        long double mx = 0;
        for (int e = 0; e < E; ++e) mx = std::max(mx, std::abs(r[static_cast<std::size_t>(e)]));
        return mx;
    };
    const int starts = maxDeg == 4 ? (n <= 4 ? 24 : n <= 5 ? 16 : n <= 6 ? 12 : 8)
                       : maxDeg == 5 ? (n <= 5 ? 12 : 4)
                       : maxDeg == 6 ? (n <= 4 ? 12 : n == 5 ? 5 : 3)
                       : maxDeg == 7 ? (n <= 5 ? 6 : 3)
                                     : (n <= 4 ? 5 : 2);
    std::vector<long double> best;
    for (int start = 0; start < starts && best.empty(); ++start) {
        std::vector<long double> q(static_cast<std::size_t>(m + mB), 0);
        if (start < 2) {
            // Structured diagonal starts: Q1 = Q2 (a square), and
            // the atoms split between the two factors.
            for (int s = 0; s < n; ++s) {
                Exp e4{}, e2{}, e3{};
                e4[static_cast<std::size_t>(s)] = maxDeg;
                e2[static_cast<std::size_t>(s)] = d1;
                e3[static_cast<std::size_t>(s)] = d2;
                const long double p = P[static_cast<std::size_t>(idx4[e4])];
                const long double v = std::sqrt(std::abs(p));
                const int i2 = idx2[e2];
                const int i3 = idx3[e3];
                if (start == 0) {
                    q[static_cast<std::size_t>(i2)] = v;
                    q[static_cast<std::size_t>(m + i3)] = (p < 0 ? -v : v);
                    if (maxDeg > 4) {
                        // Diagonal coefficients at degrees d1/d2
                        // seed each factor when the top diagonal
                        // vanishes (disjoint atom sets).
                        if (q[static_cast<std::size_t>(i2)] == 0)
                            q[static_cast<std::size_t>(i2)] =
                                P[static_cast<std::size_t>(idx4[e2])];
                        if (q[static_cast<std::size_t>(m + i3)] == 0)
                            q[static_cast<std::size_t>(m + i3)] =
                                P[static_cast<std::size_t>(idx4[e3])];
                    }
                } else if (s < (n + 1) / 2) {
                    q[static_cast<std::size_t>(i2)] = v;
                    if (maxDeg > 4 && v == 0)
                        q[static_cast<std::size_t>(i2)] =
                            P[static_cast<std::size_t>(idx4[e2])];
                } else {
                    q[static_cast<std::size_t>(m + i3)] = v;
                    if (maxDeg > 4 && v == 0)
                        q[static_cast<std::size_t>(m + i3)] =
                            P[static_cast<std::size_t>(idx4[e3])];
                }
            }
            const long double p0 = P[static_cast<std::size_t>(idx4[Exp{}])];
            const long double v0 = std::sqrt(std::abs(p0));
            const int i0 = idx2[Exp{}];
            const int i0B = idx3[Exp{}];
            q[static_cast<std::size_t>(i0)] = v0;
            q[static_cast<std::size_t>(m + i0B)] = (p0 < 0 ? -v0 : v0);
            // Small deterministic jitter breaks exact symmetry.
            for (int i = 0; i < m + mB; ++i)
                q[static_cast<std::size_t>(i)] += 0.01L * std::sin(12.9898L * (i + 1) * (start + 1));
        } else {
            unsigned long long state = 0x9E3779B97F4A7C15ULL +
                                       0x2545F4914F6CDD1DULL * static_cast<unsigned long long>(start);
            auto uni = [&]() {
                state = state * 6364136223846793005ULL + 1442695040888963407ULL;
                return static_cast<long double>((state >> 11) & 0xFFFFFFFFFFFFFULL) /
                           static_cast<long double>(0x10000000000000ULL) * 2 - 1;
            };
            long double norm = 0;
            for (int i = 0; i < m + mB; ++i) {
                q[static_cast<std::size_t>(i)] = uni() + uni() + uni();
                norm += q[static_cast<std::size_t>(i)] * q[static_cast<std::size_t>(i)];
            }
            const long double fct =
                std::sqrt(static_cast<long double>(m + mB) / 2) / std::sqrt(norm);
            for (int i = 0; i < m + mB; ++i) q[static_cast<std::size_t>(i)] *= fct;
        }
        long double lam = 1e-3L;
        std::vector<long double> r;
        residual(q, r);
        long double cost = 0;
        for (const long double v : r) cost += v * v;
        for (int iter = 0; iter < (maxDeg == 4 ? 60 : maxDeg <= 6 ? 40 : 30); ++iter) {
            if (maxResid(q) <= 1e-11L) { best = q; break; }
            // Jacobian (E+1) x 2m, then normal equations.
            const int N = m + mB;
            std::vector<std::vector<long double>> J(
                static_cast<std::size_t>(E) + 1, std::vector<long double>(static_cast<std::size_t>(N), 0));
            for (int e = 0; e < E; ++e)
                for (const auto& pr : pairs[static_cast<std::size_t>(e)]) {
                    J[static_cast<std::size_t>(e)][static_cast<std::size_t>(pr.first)] +=
                        q[static_cast<std::size_t>(m + pr.second)];
                    J[static_cast<std::size_t>(e)][static_cast<std::size_t>(m + pr.second)] +=
                        q[static_cast<std::size_t>(pr.first)];
                }
            for (int i = 0; i < m; ++i)
                J[static_cast<std::size_t>(E)][static_cast<std::size_t>(i)] =
                    0.2L * q[static_cast<std::size_t>(i)];
            for (int i = 0; i < mB; ++i)
                J[static_cast<std::size_t>(E)][static_cast<std::size_t>(m + i)] =
                    -0.2L * q[static_cast<std::size_t>(m + i)];
            std::vector<std::vector<long double>> A(
                static_cast<std::size_t>(N), std::vector<long double>(static_cast<std::size_t>(N) + 1, 0));
            for (int e = 0; e <= E; ++e) {
                const std::vector<long double>& Je = J[static_cast<std::size_t>(e)];
                // Sparse accumulation: only nonzero Jacobian entries
                // pair up (round 726; degree six refusals were
                // dominated by the dense inner loop).
                int nz[512];
                int nnz = 0;
                for (int i = 0; i < N; ++i)
                    if (Je[static_cast<std::size_t>(i)] != 0) nz[nnz++] = i;
                for (int a = 0; a < nnz; ++a) {
                    const int i = nz[a];
                    A[static_cast<std::size_t>(i)][static_cast<std::size_t>(N)] -=
                        Je[static_cast<std::size_t>(i)] * r[static_cast<std::size_t>(e)];
                    for (int b = a; b < nnz; ++b) {
                        const int j = nz[b];
                        A[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)] +=
                            Je[static_cast<std::size_t>(i)] * Je[static_cast<std::size_t>(j)];
                    }
                }
            }
            for (int i = 0; i < N; ++i) {
                A[static_cast<std::size_t>(i)][static_cast<std::size_t>(i)] += lam;
                for (int j = 0; j < i; ++j)
                    A[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)] =
                        A[static_cast<std::size_t>(j)][static_cast<std::size_t>(i)];
            }
            // Gaussian elimination with partial pivoting.
            bool singular = false;
            for (int col = 0; col < N && !singular; ++col) {
                int piv = col;
                for (int row = col + 1; row < N; ++row)
                    if (std::abs(A[static_cast<std::size_t>(row)][static_cast<std::size_t>(col)]) >
                        std::abs(A[static_cast<std::size_t>(piv)][static_cast<std::size_t>(col)]))
                        piv = row;
                if (std::abs(A[static_cast<std::size_t>(piv)][static_cast<std::size_t>(col)]) <= 1e-300L) {
                    singular = true;
                    break;
                }
                if (piv != col) std::swap(A[static_cast<std::size_t>(piv)], A[static_cast<std::size_t>(col)]);
                const long double d = A[static_cast<std::size_t>(col)][static_cast<std::size_t>(col)];
                for (int row = col + 1; row < N; ++row) {
                    const long double fct =
                        A[static_cast<std::size_t>(row)][static_cast<std::size_t>(col)] / d;
                    if (fct == 0) continue;
                    for (int j = col; j <= N; ++j)
                        A[static_cast<std::size_t>(row)][static_cast<std::size_t>(j)] -=
                            fct * A[static_cast<std::size_t>(col)][static_cast<std::size_t>(j)];
                }
            }
            if (singular) break;
            std::vector<long double> dq(static_cast<std::size_t>(N), 0);
            for (int row = N - 1; row >= 0; --row) {
                long double acc = A[static_cast<std::size_t>(row)][static_cast<std::size_t>(N)];
                for (int j = row + 1; j < N; ++j)
                    acc -= A[static_cast<std::size_t>(row)][static_cast<std::size_t>(j)] *
                           dq[static_cast<std::size_t>(j)];
                dq[static_cast<std::size_t>(row)] =
                    acc / A[static_cast<std::size_t>(row)][static_cast<std::size_t>(row)];
            }
            std::vector<long double> qn = q;
            long double step = 0;
            for (int i = 0; i < N; ++i) {
                qn[static_cast<std::size_t>(i)] += dq[static_cast<std::size_t>(i)];
                step = std::max(step, std::abs(dq[static_cast<std::size_t>(i)]));
            }
            std::vector<long double> rn;
            residual(qn, rn);
            long double costN = 0;
            for (const long double v : rn) costN += v * v;
            if (costN < cost) {
                q = std::move(qn);
                r = std::move(rn);
                cost = costN;
                lam = std::max(lam * 0.3L, 1e-14L);
                if (step <= 1e-15L) break;
            } else {
                lam *= 10;
                if (lam > 1e13L) break;
            }
        }
        if (best.empty() && maxResid(q) <= 1e-11L) best = q;
    }
    if (best.empty()) return NIL;
    // Zero tiny coefficients, normalise each factor monic in its
    // first monomial (folding the scale into lc), snap to
    // rationals, and validate by multiplying back out against
    // the normalised input.
    auto validate = [&](const std::vector<long double>& q, long double lcV) {
        std::vector<long double> qs = q;
        const long double fct = std::sqrt(std::abs(lcV / scale));
        for (int i = 0; i < m; ++i) qs[static_cast<std::size_t>(i)] *= fct;
        for (int i = 0; i < mB; ++i)
            qs[static_cast<std::size_t>(m + i)] *= (lcV < 0 ? -fct : fct);
        return maxResid(qs) <= 1e-9L;
    };
    auto snap = [](long double v) {
        if (std::abs(v) <= 1e-12L) return 0.0L;
        for (long long den = 1; den <= 1000; ++den) {
            const long double num = std::round(v * (long double)den);
            if (std::abs(v - num / (long double)den) <=
                1e-9L * std::max(1.0L, std::abs(v)))
                return num / (long double)den;
        }
        return v;
    };
    long double qMax = 0;
    for (const long double v : best) qMax = std::max(qMax, std::abs(v));
    std::vector<long double> q = best;
    for (long double& v : q)
        if (std::abs(v) <= 1e-11L * qMax) v = 0;
    // Each factor must genuinely reach its degree (d1 resp. d2);
    // normalise monic in its first monomial, folding the scale
    // into lc.
    long double lc = scale;
    int firstIdx[2] = {-1, -1};
    const int sz[2] = {m, mB};
    const int off[2] = {0, m};
    const std::vector<Exp>* basis[2] = {&M2, &M3};
    const int fdeg[2] = {d1, d2};
    for (int g = 0; g < 2; ++g) {
        long double mx = 0;
        bool hasTop = false;
        for (int i = 0; i < sz[g]; ++i) {
            const long double v = q[static_cast<std::size_t>(off[g] + i)];
            mx = std::max(mx, std::abs(v));
            int deg = 0;
            for (int s = 0; s < n; ++s)
                deg += (*basis[g])[static_cast<std::size_t>(i)][static_cast<std::size_t>(s)];
            if (deg == fdeg[g] && v != 0) hasTop = true;
            if (firstIdx[g] < 0 && v != 0) firstIdx[g] = i;
        }
        if (!hasTop || mx == 0 || firstIdx[g] < 0) return NIL;
        const long double d = q[static_cast<std::size_t>(off[g] + firstIdx[g])];
        for (int i = 0; i < sz[g]; ++i) q[static_cast<std::size_t>(off[g] + i)] /= d;
        lc *= d;
    }
    std::vector<long double> qs = q;
    for (long double& v : qs) v = snap(v);
    const long double lcS = snap(lc);
    if (validate(qs, lcS)) {
        q = qs;
        lc = lcS;
    } else if (!validate(q, lc)) {
        return NIL;
    }
    for (int g = 0; g < 2; ++g) {
        firstIdx[g] = -1;
        for (int i = 0; i < sz[g]; ++i)
            if (q[static_cast<std::size_t>(off[g] + i)] != 0) { firstIdx[g] = i; break; }
        if (firstIdx[g] < 0) return NIL;
    }
    int ord[2] = {0, 1};
    // Unequal degrees keep the lower-degree factor first; equal
    // degrees order by first monomial, then coefficients.
    bool swapOrd = d1 == d2 && firstIdx[1] < firstIdx[0];
    if (d1 == d2 && firstIdx[1] == firstIdx[0]) {
        for (int i = 0; i < m && !swapOrd; ++i) {
            const long double a = q[static_cast<std::size_t>(i)];
            const long double b = q[static_cast<std::size_t>(m + i)];
            if (b < a) swapOrd = true;
            else if (b > a) break;
        }
    }
    if (swapOrd) { ord[0] = 1; ord[1] = 0; }
    if (k == 0) return cst(2);
    auto build = [&](int g) {
        Id r = NIL;
        for (int i = 0; i < sz[g]; ++i) {
            const long double v = q[static_cast<std::size_t>(off[g] + i)];
            if (v == 0) continue;
            Id mono = NIL;
            for (int s = 0; s < n; ++s) {
                const int e = (*basis[g])[static_cast<std::size_t>(i)][static_cast<std::size_t>(s)];
                if (e == 0) continue;
                const Id pw = e == 1 ? ids[static_cast<std::size_t>(s)]
                                     : mk(Op::PowI, ids[static_cast<std::size_t>(s)], 0, 0, e);
                mono = mono == NIL ? pw : mul(mono, pw);
            }
            const Id term = mono == NIL ? cst(v)
                            : v == 1    ? mono
                                        : mul(cst(v), mono);
            r = r == NIL ? term : add(r, term);
        }
        return r == NIL ? cst(0) : r;
    };
    if (k >= 1) return k <= 2 ? build(ord[k - 1]) : NIL;
    return mul(mul(cst(lc), build(ord[0])), build(ord[1]));
}
// Grouping completion of a partial common factor (round 720,
// heavy algebraic core part 62; next factor-4D brick named in
// round 719): factor(a*b*d+a*b*f+a*c*d+a*c*f) used to stop at
// a*(b*d+b*f+c*d+c*f) (count 2), although the cofactor is a
// four-atom quadratic round 718 already splits, and likewise
// (a^2-b^2)*c+(a^2-b^2)*d+(a^2-b^2)*f stopped at the unsplit
// common base. This takes the factorCommonT product, flattens
// it, and tries to factor every sum-shaped piece (common base
// or cofactor) further through the existing routes -- grid,
// renaming, common, quadratic-4, linear-4, and recursively this
// grouping, so nested grouping completes too. A piece is only
// replaced when it splits into at least two non-constant
// factors, and the whole route only answers when the total
// factor count strictly grows over the common result;
// otherwise NIL, and the caller returns the old common result
// byte-identical. Every replacement is a factorisation the
// existing routes already validated, so the spliced product
// is the same polynomial identity; constants from the pieces
// fold into one leading coefficient, powers expand to repeated
// factors, and k semantics match factorCommonT (the constant
// is not counted). Recursion terminates because a non-constant
// common factor leaves a strictly smaller cofactor, a constant
// -only common leaves a cofactor with no common factor left,
// and a depth cap guards the rest. Runs after the grid,
// renaming, complete-common, quadratic-4 and linear-4 routes,
// so complete old results are byte-identical. Declared debts:
// grouping with no common factor at all (a*b*g+a*c*g+d*b*f+
// d*c*f = (b+c)*(a*g+d*f)), quad*quad with no linear factor,
// degree 7+ linear-4 and five-atom linear forms still
// refuse or stop partial, cleanly (five-atom quadratic
// cofactors complete since round 721).
template <typename T> inline Id Engine::factorGroupT(Id f, int k) {
    static thread_local int depth = 0;
    if (depth >= 8) return NIL;
    ++depth;
    struct DepthGuard {
        int& d;
        ~DepthGuard() { --d; }
    } guard{depth};
    const Id cfull = factorCommonT<T>(f, -1);
    const Id c0 = factorCommonT<T>(f, 0);
    if (cfull == NIL || c0 == NIL) return NIL;
    const int oldCount = static_cast<int>(t[c0].v);
    std::vector<Id> flat;
    std::function<void(Id)> flatten = [&](Id i) {
        if (t[i].op == Op::Mul) {
            flatten(t[i].a);
            flatten(t[i].b);
        } else {
            flat.push_back(i);
        }
    };
    flatten(cfull);
    long double totalLc = 1;
    std::vector<Id> expanded;
    std::function<void(Id)> push = [&](Id i) {
        const Node nd = t[i];
        if (nd.op == Op::Const) {
            totalLc *= nd.v;
        } else if (nd.op == Op::Neg) {
            totalLc = -totalLc;
            push(nd.a);
        } else if (nd.op == Op::Div && t[nd.b].op == Op::Const && t[nd.b].v != 0) {
            totalLc /= t[nd.b].v;
            push(nd.a);
        } else if (nd.op == Op::PowI && nd.n > 0 && t[nd.a].op != Op::Const) {
            for (int e = 0; e < nd.n; ++e) push(nd.a);
        } else {
            expanded.push_back(i);
        }
    };
    for (const Id fac : flat) {
        bool spliced = false;
        if (t[fac].op == Op::Add || t[fac].op == Op::Sub) {
            const int subCount = factorCountT<T>(fac);
            if (subCount >= 2) {
                const Id subProd = factorRatT<T>(fac, -1);
                if (subProd != NIL && subProd != fac) {
                    const std::size_t before = expanded.size();
                    const long double lcBefore = totalLc;
                    std::vector<Id> subFlat;
                    std::function<void(Id)> subFlatten = [&](Id i) {
                        if (t[i].op == Op::Mul) {
                            subFlatten(t[i].a);
                            subFlatten(t[i].b);
                        } else {
                            subFlat.push_back(i);
                        }
                    };
                    subFlatten(subProd);
                    for (const Id sf : subFlat) push(sf);
                    if (expanded.size() - before >= 2) {
                        spliced = true;
                    } else {  // not a real split: roll back
                        expanded.resize(before);
                        totalLc = lcBefore;
                    }
                }
            }
        }
        if (!spliced) push(fac);
    }
    if (static_cast<int>(expanded.size()) <= oldCount) return NIL;
    if (k == 0) return cst((long double)expanded.size());
    if (k >= 1)
        return k <= static_cast<int>(expanded.size())
                   ? expanded[static_cast<std::size_t>(k) - 1]
                   : NIL;
    Id r = cst(totalLc);
    for (const Id fac : expanded) r = mul(r, fac);
    return r;
}
// Number of irreducible factors of f (counting multiplicity);
// -1 when f is not a factorable polynomial of degree 1..64.
template <typename T> inline int Engine::factorCountT(Id f) {
    std::vector<T> N, D;
    if (!ratCoefT<T>(f, N, D)) {
        const int n = t[f].hasY ? factorCountMulT<T>(f) : -1;  // part 15 + 17: separable and multivariate
        if (n >= 0) return n;
        const Id r = factorParamT<T>(f, 0);  // round 699: parameters as variables
        if (r != NIL) return static_cast<int>(t[r].v);
        const Id cfull = factorCommonT<T>(f, -1);  // round 716: common factor, 4+ atoms
        if (cfull == NIL || !factorLinearProduct(cfull)) {
            const Id q = factorQuad4T<T>(f, 0);  // rounds 718/721/728: quadratic, 4..12 atoms
            if (q != NIL) return static_cast<int>(t[q].v);
            const Id l = factorLin4T<T>(f, 0);  // rounds 719/722/728: linear factor, 4..12 atoms
            if (l != NIL) return static_cast<int>(t[l].v);
            const Id qq = factorQuadQuadT<T>(f, 0);  // round 725: quad*quad, 4..8 atoms
            if (qq != NIL) return static_cast<int>(t[qq].v);
            if (cfull != NIL) {  // round 720: complete a partial common factor
                const Id gr = factorGroupT<T>(f, 0);
                if (gr != NIL) return static_cast<int>(t[gr].v);
            }
        }
        if (cfull == NIL) return -1;
        const Id c = factorCommonT<T>(f, 0);
        return c == NIL ? -1 : static_cast<int>(t[c].v);
    }
    ptrim(N);
    ptrim(D);
    if (D.size() > 1 || N.size() <= 1 || N.size() > 65) return -1;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorExactTreeT<T>(f, N, lc, fac) && !factorStructTreeT<T>(f, N, lc, fac) &&
        !factorPolyT<T>(N, lc, fac, 64) &&
        !factorStructTreeT<T>(f, N, lc, fac, false))  // part 36: Mul spine
        return -1;
    return static_cast<int>(fac.size());
}
inline int Engine::factorCount(Id f) { return factorCountT<double>(f); }
inline int Engine::factorCountL(Id f) { return factorCountT<long double>(f); }
// factor(f): the product lc * factors, as a node (evaluates equal to f);
// factor(f,0): the number of factors; factor(f,k): the k-th monic
// factor (k >= 1, in factorPolyT's deterministic order). When f is
// not factorable, k < 0 returns f unchanged and k >= 0 returns NIL
// (the parser turns it into a clear error with the count).
template <typename T> inline Id Engine::factorRatT(Id f, int k) {
    std::vector<T> N, D;
    if (!ratCoefT<T>(f, N, D)) {
        const Id r = t[f].hasY ? factorRatMulT<T>(f, k) : NIL;  // part 15 + 17
        if (k >= 0 ? r != NIL : (r != NIL && r != f)) return r;
        const Id p = factorParamT<T>(f, k);  // round 699: parameters as variables
        if (p != NIL) return p;
        const Id cfull = factorCommonT<T>(f, -1);  // round 716: common factor, 4+ atoms
        if (cfull == NIL || !factorLinearProduct(cfull)) {
            const Id q = factorQuad4T<T>(f, k);  // rounds 718/721/728: quadratic, 4..12 atoms
            if (q != NIL) return q;
            const Id l = factorLin4T<T>(f, k);  // rounds 719/722/728: linear factor, 4..12 atoms
            if (l != NIL) return l;
            const Id qq = factorQuadQuadT<T>(f, k);  // round 725: quad*quad, 4..8 atoms
            if (qq != NIL) return qq;
            if (cfull != NIL) {  // round 720: complete a partial common factor
                const Id gr = factorGroupT<T>(f, k);
                if (gr != NIL) return gr;
            }
        }
        if (cfull != NIL) {
            const Id c = factorCommonT<T>(f, k);
            if (c != NIL) return c;
        }
        return k < 0 ? f : NIL;
    }
    ptrim(N);
    ptrim(D);
    if (D.size() > 1 || N.size() <= 1 || N.size() > 65) return k < 0 ? f : NIL;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorExactTreeT<T>(f, N, lc, fac) && !factorStructTreeT<T>(f, N, lc, fac) &&
        !factorPolyT<T>(N, lc, fac, 64) &&
        !factorStructTreeT<T>(f, N, lc, fac, false))  // part 36: Mul spine
        return k < 0 ? f : NIL;
    if (k == 0) return cst(T(fac.size()));
    if (k >= 1) {
        if (k > static_cast<int>(fac.size())) return NIL;
        return fromCoefT<T>(fac[static_cast<std::size_t>(k) - 1], 0);
    }
    Id r = cst(lc);
    for (const auto& fv : fac) r = mul(r, fromCoefT<T>(fv, 0));
    return r;
}
inline Id Engine::factorRat(Id f, int k) { return factorRatT<double>(f, k); }
inline Id Engine::factorRatL(Id f, int k) { return factorRatT<long double>(f, k); }
