// integrate_base.hpp -- inline definitions of struct Engine members
// declared in symbolic.hpp (split phase 2, round 520).
// Rational integration, basic trig/exp rules, substitution and collectors.
// Included by symbolic.hpp after the class definition; not a standalone header.

// Speed item 3 (round 516): antider session bookkeeping; see
// the state comment in symbolic.hpp. antiderEnter returns
// false when the call must refuse outright (budget exhausted
// or memoised failure); antiderLeave must run on every path.
// Round 618: structural-hash failure memo, persistent across
// sessions (see AntiderFailKey in symbolic.hpp).
inline std::uint64_t Engine::structHash(Id root) {
    // Iterative post-order: integrand trees built by repeated
    // transforms can be deep enough to overflow a recursive walk.
    auto mix = [](std::uint64_t h, std::uint64_t v) {
        h ^= v + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2);
        return h;
    };
    if (root >= structHashCache.size())
        structHashCache.resize(t.size(), 0);
    if (structHashCache[root]) return structHashCache[root];
    std::vector<std::pair<Id, bool>> stack;
    stack.emplace_back(root, false);
    while (!stack.empty()) {
        const auto [i, expanded] = stack.back();
        stack.pop_back();
        if (i >= structHashCache.size())
            structHashCache.resize(t.size(), 0);
        if (structHashCache[i]) continue;
        const Node nd = t[i];
        Id kids[3];
        int nk = 0;
        switch (nd.op) {
            case Op::Const: case Op::Var: case Op::VarY: case Op::VarYp:
            case Op::VarZ: case Op::VarU: case Op::Param:
                break;  // leaves (child slots are dummy zeroes)
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
            case Op::Pow: case Op::Hypot: case Op::Atan2: case Op::Max:
            case Op::Min: case Op::Hyp2F1: case Op::CDilog:
            case Op::AppellF1: case Op::CGammaInc: case Op::SCHyp2F1:
                kids[nk++] = nd.a; kids[nk++] = nd.b;
                break;
            case Op::Int: case Op::Pw:
                kids[nk++] = nd.a; kids[nk++] = nd.b; kids[nk++] = nd.c;
                break;
            default:  // unary, child in a
                kids[nk++] = nd.a;
                break;
        }
        if (!expanded) {
            stack.emplace_back(i, true);
            for (int k = 0; k < nk; ++k) {
                const Id c = kids[k];
                if (c >= structHashCache.size())
                    structHashCache.resize(t.size(), 0);
                if (!structHashCache[c]) stack.emplace_back(c, false);
            }
            continue;
        }
        std::uint64_t h = 0xcbf29ce484222325ull;
        h = mix(h, static_cast<std::uint64_t>(nd.op) + 1);
        h = mix(h, static_cast<std::uint64_t>(
                       static_cast<std::int64_t>(nd.n)));
        // Node::v carries the Const value and the special-function
        // kind (bessely vs besselj etc.); hash it as double +
        // residual so long-double values beyond double precision
        // stay apart.
        const double vd = static_cast<double>(nd.v);
        std::uint64_t vb;
        std::memcpy(&vb, &vd, sizeof vb);
        h = mix(h, vb);
        const double vr =
            static_cast<double>(nd.v - static_cast<long double>(vd));
        std::memcpy(&vb, &vr, sizeof vb);
        h = mix(h, vb);
        static constexpr std::uint64_t kSalt[3] = {
            0, 0x517cc1b727220a95ull, 0x2545f4914f6cdd1dull};
        for (int k = 0; k < nk; ++k)
            h = mix(h, structHashCache[kids[k]] ^ kSalt[k]);
        if (h == 0) h = 1;
        structHashCache[i] = h;
    }
    return structHashCache[root];
}
inline std::uint64_t Engine::antiderCtxHash() {
    auto mix = [](std::uint64_t h, std::uint64_t v) {
        h ^= v + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2);
        return h;
    };
    std::uint64_t h = 0x84222325cbf29ce4ull;
    h = mix(h, conds.size());
    for (const Cond& c : conds) {
        h = mix(h, static_cast<std::uint64_t>(
                       static_cast<std::int64_t>(c.kind)));
        h = mix(h, structHash(c.e));
        h = mix(h, structHash(c.lo) ^ 0x517cc1b727220a95ull);
        h = mix(h, structHash(c.hi) ^ 0x2545f4914f6cdd1dull);
    }
    h = mix(h, paramVals.size() ^ 0xa5a5a5a5a5a5a5a5ull);
    for (long double v : paramVals) {
        const double vd = static_cast<double>(v);
        std::uint64_t vb;
        std::memcpy(&vb, &vd, sizeof vb);
        h = mix(h, vb);  // NaN (unbound) hashes as its bit pattern
    }
    return h;
}
inline bool Engine::antiderEnter(Id i, int depth, int kind, bool& top,
                  Engine::AntiderFailKey& key) {
    top = antiderActive == 0;
    if (top) {
        antiderCalls = 0;
        antiderArena0 = t.size();
        antiderBudgetHit = false;
        antiderMemoHits = 0;
        // Round 618: antiderFailMemo intentionally not cleared.
        antiderCallCap = kAntiderCallBudget;
        antiderArenaCap = kAntiderArenaBudget;
        if (const char* e = std::getenv("CALC_ANTIDER_BUDGET")) {
            const long long v = std::strtoll(e, nullptr, 10);
            if (v > 0) antiderCallCap = v;
        }
        if (const char* e = std::getenv("CALC_ANTIDER_ARENA")) {
            const long long v = std::strtoll(e, nullptr, 10);
            if (v > 0) antiderArenaCap = static_cast<std::size_t>(v);
        }
    }
    ++antiderActive;
    ++antiderCalls;
    if (dsolveBudgetHit) antiderBudgetHit = true;  // round 638
    if (antiderBudgetHit || antiderCalls > antiderCallCap ||
        t.size() - antiderArena0 > antiderArenaCap) {
        antiderBudgetHit = true;
        return false;
    }
    key = AntiderFailKey {structHash(i), antiderCtxHash(), depth,
                          kind, paramForce};
    if (antiderFailMemo.contains(key)) {
        ++antiderMemoHits;
        return false;
    }
    return true;
}
inline void Engine::antiderLeave(bool top, bool entered, const Engine::AntiderFailKey& key,
                  Id r) {
    if (entered && r == NIL && !antiderBudgetHit)
        antiderFailMemo.insert(key);
    --antiderActive;
    if (top && envFlagOn("CALC_ANTIDER_STATS"))
        std::fprintf(stderr,
                     "antider stats: calls=%lld arena=%zu "
                     "memo_hits=%lld budget_hit=%d ok=%d\n",
                     antiderCalls, t.size() - antiderArena0,
                     antiderMemoHits, antiderBudgetHit ? 1 : 0,
                     r != NIL ? 1 : 0);
}

// ∫ (r1 x + r0)/(x² + b x + c) dx. Template on T (item 9, part 3):
// the double instantiation reproduces exactly the old behaviour
// (in standard mode, cst(k) with k double; part 2 is no longer needed
// here — precise mode calls quadFracL with long double coefficients
// from the start, instead of recomputing kL from doubles).
template <typename T> inline Id Engine::quadFracT(T r1, T r0, T b, T c) {
    const T disc = b * b - T(4) * c, scale = b * b + std::abs(c) + T(1e-300);
    Id res = NIL;
    if (disc < -T(1e-13) * scale) {
        const T sq = std::sqrt(-disc);
        if (r1 != 0) res = plus(res, mul(cst(r1 / T(2)), mk(Op::Ln, add(add(ipw(X, 2), mul(cst(b), X)), cst(c)))));
        const T k = (r0 - r1 * b / T(2)) * T(2) / sq;
        if (k != 0) res = plus(res, mul(cst(k), mk(Op::Atan, dv(linNodeT<T>(T(2), b), cst(sq)))));
    } else if (disc > T(1e-13) * scale) {
        const T sq = std::sqrt(disc), x1 = (-b + sq) / T(2), x2 = (-b - sq) / T(2);
        const T A1 = (r1 * x1 + r0) / sq, A2 = -(r1 * x2 + r0) / sq;
        if (A1 != 0) res = plus(res, mul(cst(A1), lnAbs(linNodeT<T>(T(1), -x1))));
        if (A2 != 0) res = plus(res, mul(cst(A2), lnAbs(linNodeT<T>(T(1), -x2))));
    } else {
        const T x0 = -b / T(2), k2 = r1 * x0 + r0;
        if (r1 != 0) res = plus(res, mul(cst(r1), lnAbs(linNodeT<T>(T(1), -x0))));
        if (k2 != 0) res = plus(res, mul(cst(-k2), dv(cst(T(1)), linNodeT<T>(T(1), -x0))));
    }
    return res == NIL ? cst(0) : res;
}
inline Id Engine::quadFrac(double r1, double r0, double b, double c) { return quadFracT<double>(r1, r0, b, c); }
inline Id Engine::quadFracL(long double r1, long double r0, long double b, long double c) { return quadFracT<long double>(r1, r0, b, c); }

// ∫ N/D dx for D of degree 1..3, or (quadratic)^n with n <= 110 (degree up to 220).
// Template on T (item 9, part 3): the double instantiation reproduces
// exactly the old behaviour; the long double one extracts and computes the
// rational coefficients to ~19 digits in precise mode.
template <typename T> inline Id Engine::ratIntegrateBaseT(std::vector<T> N, std::vector<T> D) {
    ptrim(N);
    ptrim(D);
    const int dd = static_cast<int>(D.size()) - 1;
    if (dd < 1 || dd > 220) return NIL;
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
    Id polyPart = Q.empty() ? NIL : fromCoefT<T>(Q, 1);
    Id frac;
    if (dd == 1) {
        frac = mul(cst(R[0]), lnAbs(linNodeT<T>(T(1), D[0])));
    } else if (dd == 2) {
        frac = quadFracT<T>(R[1], R[0], D[1], D[0]);
    } else if (dd == 3) {
        const T r = cubicRealRootT<T>(D[2], D[1], D[0]);
        const T q1 = D[2] + r, q0 = D[1] + r * q1;
        const T qr = r * r + q1 * r + q0;
        if (std::abs(qr) < T(1e-9) * (T(1) + std::abs(r))) return NIL;  // repeated root: not handled
        std::vector<T> Rr = R;
        Rr.resize(3, T(0));
        const T A = peval(Rr, r) / qr;
        const T S0 = Rr[0] - A * q0, S1 = Rr[1] - A * q1, S2 = Rr[2] - A;
        const T B = S2, C = S1 + r * B;
        (void)S0;
        frac = plus(A != 0 ? mul(cst(A), lnAbs(linNodeT<T>(T(1), -r))) : NIL, quadFracT<T>(B, C, q1, q0));
    } else if (dd % 2 == 0 && dd >= 4) {  // denominator = (x^2 + b x + c)^n, n = dd/2 (partial fractions + reduction)
        // generalises the Q^2/Q^3/Q^4 branches: arbitrary I_n via
        // d/dx[(2x+b)/Q^(n-1)] = (6-4n)/Q^(n-1) + (n-1)Delta/Q^n, Delta = 4c-b^2
        const int n = dd / 2;
        const T b = D[static_cast<std::size_t>(dd - 1)] / T(n);
        T c = (D[static_cast<std::size_t>(dd - 2)] - T(n) * T(n - 1) / T(2) * b * b) / T(n);
        // Item 11, part 1 (GCD): D = Q^n has repeated factors, so
        // GCD(D, D') is non-constant. The formula for c above suffers
        // catastrophic cancellation when the true c is 0 (e.g.:
        // D = x^2(5-6x)^2: c comes out -5.55e-17 instead of 0) and the spurious
        // Q(0) != 0 makes F(0) finite and huge (~1e14) instead of
        // singular — integral() subtracts that spurious constant from the
        // antiderivative (Timofeev bug #162: int(1/(x^2*(5-6*x)^2),1)
        // returned the constant ~7.72e14). If |c| is already at the level of
        // rounding noise, the GCD confirms the repeated factors
        // and c is zeroed; the Q^n == D check below validates the zeroed
        // value. The GCD only runs in this borderline case (a healthy c does not pay
        // the cost and does not change behaviour).
        {
            const T csc = b * b + std::abs(D[static_cast<std::size_t>(dd - 2)]) + T(1);
            if (std::abs(c) <= T(1e-12) * csc) {
                const std::vector<T> Dp = polyDerivT<T>(D);
                const std::vector<T> G = polyGCDT<T>(D, Dp);
                if (!G.empty() && G.size() >= 2) c = T(0);
            }
        }
        // check D == Q^n by polynomial multiplication
        std::vector<T> qn {T(1)};
        const std::vector<T> qv {c, b, T(1)};
        for (int k = 0; k < n; ++k) qn = pmul(qn, qv);
        const T sc = std::max(T(1), std::abs(D[static_cast<std::size_t>(dd - 2)]));
        bool ok = qn.size() == D.size();
        for (std::size_t k = 0; ok && k < D.size(); ++k)
            if (std::abs(qn[k] - D[k]) > T(1e-9) * sc) ok = false;
        if (!ok) return NIL;
        const T disc = b * b - T(4) * c;
        if (std::abs(disc) < T(1e-12) * (b * b + std::abs(c) + T(1e-300))) return NIL;  // Q with a double root: not handled
        // discriminator (round 102): if Q > 0 on [0,1] and Qmin^n > 1e12,
        // the integral on [0,1] is <= 1/Qmin^n < 1e-12 and lies below the
        // absolute floor of the closed form (O(1) terms cancelling): refuse the
        // Q^n branch and leave it to quadrature, faster and more accurate
        // in this family (e.g.: x^2+2x+2, Qmin=2: at n=48 the value ~7.4e-17
        // came out 0 at x=1 and with flipped sign at x=1.3; the batch sum
        // showed ~1.9e-12 of noise). Q with a root in [0,1] (Qmin <= 0)
        // keeps the previous behaviour.
        {
            T qmin = std::min(c, T(1) + b + c);
            const T xv = -b / T(2);
            if (xv > T(0) && xv < T(1)) qmin = std::min(qmin, xv * xv + b * xv + c);
            if (qmin > T(0)) {
                T p = T(1);
                for (int k = 0; k < n; ++k) { p *= qmin; if (p > T(1e12)) return NIL; }
            }
        }
        const T dl = T(4) * c - b * b;  // = -disc
        const Id Qn = add(add(ipw(X, 2), mul(cst(b), X)), cst(c));
        // powers Q^0..Q^(n-1) as nodes and as coefficients
        std::vector<Id> qpow(static_cast<std::size_t>(n));
        qpow[0] = cst(1.0);
        for (int k = 1; k < n; ++k) qpow[static_cast<std::size_t>(k)] = mul(qpow[static_cast<std::size_t>(k - 1)], Qn);
        std::vector<std::vector<T>> pw(static_cast<std::size_t>(n));
        pw[0] = {T(1)};
        for (int k = 1; k < n; ++k) pw[static_cast<std::size_t>(k)] = pmul(pw[static_cast<std::size_t>(k - 1)], qv);
        // I_p = ∫dx/Q^p, p = 1..n
        std::vector<Id> Ip(static_cast<std::size_t>(n) + 1, NIL);
        Ip[1] = quadFracT<T>(T(0), T(1), b, c);
        for (int p = 2; p <= n; ++p) {
            const Id invQ = dv(cst(T(1)), qpow[static_cast<std::size_t>(p - 1)]);
            Ip[static_cast<std::size_t>(p)] = plus(
                mul(mul(linNodeT<T>(T(2), b), cst(T(1) / ((p - 1) * dl))), invQ),
                mul(cst((T(4) * p - T(6)) / ((p - 1) * dl)), Ip[static_cast<std::size_t>(p - 1)]));
        }
        // partial fractions: R = Σ (A_m x + B_m) Q^m, from m = n-1 down to 0 (triangular)
        std::vector<T> res = R;
        res.resize(static_cast<std::size_t>(dd), T(0));
        frac = NIL;
        for (int m = n - 1; m >= 0; --m) {
            const int p = n - m;  // ∫(A x + B)/Q^p
            const T A = res[static_cast<std::size_t>(2 * m + 1)];
            for (std::size_t j = 0; j < pw[static_cast<std::size_t>(m)].size(); ++j)
                res[j + 1] -= A * pw[static_cast<std::size_t>(m)][j];
            const T B = res[static_cast<std::size_t>(2 * m)];
            for (std::size_t j = 0; j < pw[static_cast<std::size_t>(m)].size(); ++j)
                res[j] -= B * pw[static_cast<std::size_t>(m)][j];
            if (p == 1) {
                frac = plus(frac, quadFracT<T>(A, B, b, c));
            } else {
                Id term = NIL;
                if (A != 0) term = plus(term, mul(cst(-A / (T(2) * (p - 1))), dv(cst(T(1)), qpow[static_cast<std::size_t>(p - 1)])));
                const T e = B - A * b / T(2);
                if (e != 0) term = plus(term, mul(cst(e), Ip[static_cast<std::size_t>(p)]));
                frac = plus(frac, term);
            }
        }
    } else {
        return NIL;  // degree 5, 7 or another unhandled denominator
    }
    return plus(polyPart, frac);
}
// ======== item 11 (algebraic core), part 3: general partial fractions ========
// Roots (complex) of a monic polynomial by Durand-Kerner, with
// Newton polishing and residual check. false if it does not converge
// (the caller falls back to quadrature). This is not the forbidden
// polynomial by-parts rule (rounds 7/8) — it is polynomial algebra, with no
// expansion that cancels.
template <typename T> inline bool Engine::polyRootsDKT(const std::vector<T>& D, std::vector<std::complex<T>>& roots, int maxDeg) {
    const int d = static_cast<int>(D.size()) - 1;
    if (d < 2 || d > maxDeg) return false;  // (item 3, part 16) cap is a parameter: integration keeps 20, factor passes 40
    T mx = T(0);
    for (int i = 0; i < d; ++i) mx = std::max(mx, std::abs(D[static_cast<std::size_t>(i)]));
    const T R = T(1) + mx;  // Cauchy radius: all roots have |z| < R
    // (part 55) Tight initial radius: the Cauchy radius 1+max|coef|
    // explodes when the constant term dominates — e.g.: (x^10+C)(x^9+C)
    // with C=4e6 has R ~ 1.6e13 for roots of radius ~5 — and DK,
    // spiralling in from far away, collapses two iterates onto the same root
    // (measured: (0, 4.57i) twice; (-0.94, +5.33i) missing) —
    // factorPolyT fails on ALL probes and 2D/3D goes to error
    // (C=2e6 passes; C=4e6 fails on 17/17 probes). The radius
    // 2*max_k |a_ {d-k}|^ {1/k} also contains all roots
    // (|z| >= 2M -> |z|^d > sum |a||z|^ {d-k}, since each term is
    // <= (|z|/2)^k |z|^ {d-k} and sum 2^-k < 1) and stays ~2x the largest
    // root modulus. Only the initial guess changes (the stopping criterion
    // and polishing still use R); if M is 0 or non-finite, fall back
    // to the old radius.
    T Rinit = R;
    {
        long double M = 0;
        for (int k = 1; k <= d; ++k) {
            const long double ak = std::abs(static_cast<long double>(D[static_cast<std::size_t>(d - k)]));
            if (ak > 0) M = std::max(M, std::pow(ak, 1.0L / static_cast<long double>(k)));
        }
        const long double r2 = 2.0L * M;
        if (r2 > 0 && r2 < 1.0e300L) Rinit = static_cast<T>(r2);
    }
    roots.assign(static_cast<std::size_t>(d), std::complex<T>(0, 0));
    std::complex<T> w(T(0.4), T(0.9)), pw(1, 0);
    for (int k = 0; k < d; ++k) { roots[static_cast<std::size_t>(k)] = Rinit * pw; pw *= w; }
    // (part 43) Evaluation in long double: with T == double, Horner
    // over the expanded coefficients (scale ~1e8, e.g.: x^10 + 7x^9
    // + 40353606x + 282475242) has absolute noise ~1e-7, and two real roots
    // separated by ~2e-8 (e.g.: -7 and -6.99999998 in
    // (x^9+40353606)(x+7)) come out of the separation bisection with error
    // ~2e-7 — enough for the nonic chain to fail (the error amplifies
    // by 7^8 in coefficient j and ~120x in the nonic interpolation, above
    // tolOf). In long double the noise drops to ~1e-10 and bisection
    // locates the roots to ~1e-10. Only the evaluation precision changes
    // (the rest of the DK/Newton iteration stays in T); with T == long double
    // it is the same arithmetic as before.
    std::vector<long double> DL(D.size());
    for (std::size_t i = 0; i < D.size(); ++i) DL[i] = static_cast<long double>(D[i]);
    auto pevalCL = [&](std::complex<long double> z) {
        std::complex<long double> r(0, 0);
        for (int i = d; i >= 0; --i) r = r * z + DL[static_cast<std::size_t>(i)];
        return r;
    };
    auto pevalC = [&](std::complex<T> z) {
        const std::complex<long double> r = pevalCL(std::complex<long double>(static_cast<long double>(z.real()), static_cast<long double>(z.imag())));
        return std::complex<T>(static_cast<T>(r.real()), static_cast<T>(r.imag()));
    };
    // (part 55) Stopping at the root scale: the old criterion
    // 1e-13*(1+R) uses the Cauchy radius, which explodes with the constant
    // term (C=4e6 -> tol 1.6) and stops DK with the roots only ~0.5
    // accurate — Newton polishing diverges from there (measured: one root
    // goes to z~24, |P|~2e26, and the residual rejects it). The right stop
    // is 1e-13*(1+Rinit), with floor 1e-16*(1+R) so as not to demand below
    // the noise floor of close root pairs (part 43: the
    // corrections hover around ~1e-9 and the 3e-5 floor keeps the previous
    // stopping; without the floor DK would hit 400 iterations and return false).
    // (part 58) Cap on the floor at the root scale: the floor 1e-16*(1+R)
    // uses the COEFFICIENT scale (R = 1+max|coef|); when the constant term
    // dominates (C=1e8 -> R~1e16) the floor becomes 1.0 and DK stops
    // with the roots ~1 off — Newton does not recover them (residual
    // ~1e18, rejected) and factorPolyT fails on ALL probes
    // (decic x nonic 2D with C>=9e7 went to clean refusal in 0.03 s).
    // The floor exists for the near-coincident root pairs of
    // part 43 (corrections hover around ~1e-9); the cap 1e-9*(1+Rinit)
    // keeps DK above that plateau and below the error Newton
    // cannot fix (~0.5).
    const T dkTol55 = std::min(T(0.5), std::max(T(1e-13) * (T(1) + Rinit), std::min(T(1e-16) * (T(1) + R), T(1e-9) * (T(1) + Rinit))));  // (part 68) cap 0.5: the 1e-9*(1+Rinit) cap of part 58 becomes 200 when Rinit ~ 2e11 (one root at -1e11) and DK stops with the small roots (~17) off by ~200 — Newton does not recover them and factorPolyT fails on ALL probes; the 0.5 cap is part 58's own bound ("below the error Newton cannot fix (~0.5)") and only bites when Rinit > 5e8
    for (int it = 0; it < 400; ++it) {
        T worst = T(0);
        for (int i = 0; i < d; ++i) {
            std::complex<T> den(1, 0);
            for (int j = 0; j < d; ++j)
                if (j != i) den *= (roots[static_cast<std::size_t>(i)] - roots[static_cast<std::size_t>(j)]);
            if (std::abs(den) == T(0)) return false;
            const std::complex<T> corr = pevalC(roots[static_cast<std::size_t>(i)]) / den;
            roots[static_cast<std::size_t>(i)] -= corr;
            worst = std::max(worst, std::abs(corr));
        }
        if (worst <= dkTol55) break;
        if (it == 399) return false;
    }
    for (int i = 0; i < d; ++i) {  // Newton polishing (up to 60 steps)
        // (part 43) It used to be 5 steps: enough for isolated roots
        // (quadratic convergence), but near a pair of real roots
        // separated by ~2e-8 (e.g.: -7 and -6.99999998 in
        // (x^9+40353606)(x+7)) Newton converges only linearly
        // (factor ~1/2 per step, as for a double root) — 5 steps
        // leave error ~2e-7, which the nonic chain amplifies until
        // it fails. With 60 steps the error drops to the noise floor of
        // long double evaluation (~1e-10); isolated roots exit
        // early by the stopping criterion. The separation bisection
        // below does not rescue this case: the mean m of the two DK values falls
        // outside the pair (asymmetric errors), so no [m-delta,m]
        // or [m,m+delta] contains a single root and every delta is
        // skipped — the long polishing is the mechanism that resolves it.
        for (int s = 0; s < 60; ++s) {
            std::complex<T> dp(0, 0);
            for (int k = d; k >= 1; --k) dp = dp * roots[static_cast<std::size_t>(i)] + D[static_cast<std::size_t>(k)] * T(k);
            if (std::abs(dp) == T(0)) break;
            const std::complex<T> corr = pevalC(roots[static_cast<std::size_t>(i)]) / dp;
            roots[static_cast<std::size_t>(i)] -= corr;
            if (std::abs(corr) <= T(1e-15) * (T(1) + std::abs(roots[static_cast<std::size_t>(i)]))) break;
        }
    }
    // Separation of DK-duplicated roots (part 37): DK collapses
    // two very close simple real roots (e.g.: -4 and -3.99996512,
    // separated by 3.5e-5) onto their mean, returned twice —
    // Newton from m+-delta does not separate them (the step crosses the
    // upper root and slides to the lower one, since p' ~ 0 between them),
    // and factorPolyT returns two identical linears; 2D candidate
    // generation loses the true candidate and 2D/3D factorisation
    // fails (e.g.: (x^7+y^7+16384)*(x+y+5) in 2D and
    // (x^7+y^7+z^7)*(x+y+z+1) in 3D). For each (near-)real pair with
    // |zi-zj| <= 1e-7*(1+R), use bisection: m (the mean) lies between
    // the two roots, so p(m) has the "inside" sign and p(m+-delta)
    // has the "outside" sign once delta exceeds the half-separation;
    // bisect [m-delta, m] and [m, m+delta] (delta on the ladder
    // 1e-6..1e-3, smallest to largest). Accept when the two
    // roots are distinct, with small residual and no collision with the
    // other roots. Without acceptance, the pair stays as is (fail-soft).
    // The residual check below revalidates everything.
    {
        const T dupTol = T(1e-7) * (T(1) + R);
        auto pevalR = [&](long double x) {  // (part 43) long double: see pevalCL above
            long double r = 0;
            for (int k = d; k >= 0; --k) r = r * x + DL[static_cast<std::size_t>(k)];
            return r;
        };
        auto residOk = [&](std::complex<T> z) {
            T sc = T(1), az = T(1);
            for (int k = 0; k <= d; ++k) { sc += std::abs(D[static_cast<std::size_t>(k)]) * az; az *= std::abs(z); }
            return std::abs(pevalC(z)) <= T(1e-7) * sc;
        };
        auto bisect = [&](T lo, T hi) {
            long double flo = pevalR(static_cast<long double>(lo));
            if (flo == 0) return lo;
            for (int s = 0; s < 200; ++s) {
                const T mid = (lo + hi) / T(2);
                if (mid == lo || mid == hi) break;
                const long double fm = pevalR(static_cast<long double>(mid));
                if (fm == 0) return mid;
                if ((fm < 0) == (flo < 0)) { lo = mid; flo = fm; }
                else hi = mid;
                if (hi - lo <= T(1e-14) * (T(1) + std::abs(mid))) break;
            }
            return (lo + hi) / T(2);
        };
        const T deltas[7] = {T(1e-6), T(3e-6), T(1e-5), T(3e-5), T(1e-4), T(3e-4), T(1e-3)};
        for (int i = 0; i < d; ++i) {
            if (std::abs(roots[static_cast<std::size_t>(i)].imag()) > T(1e-8) * (T(1) + std::abs(roots[static_cast<std::size_t>(i)]))) continue;
            for (int j = i + 1; j < d; ++j) {
                if (std::abs(roots[static_cast<std::size_t>(j)].imag()) > T(1e-8) * (T(1) + std::abs(roots[static_cast<std::size_t>(j)]))) continue;
                if (std::abs(roots[static_cast<std::size_t>(i)] - roots[static_cast<std::size_t>(j)]) > dupTol) continue;
                const T m = (roots[static_cast<std::size_t>(i)].real() + roots[static_cast<std::size_t>(j)].real()) / T(2);
                const T scM = T(1) + std::abs(m);
                const long double pm = pevalR(static_cast<long double>(m));
                if (pm == 0) continue;
                for (T dl : deltas) {
                    const T delta = dl * scM;
                    const long double plo = pevalR(static_cast<long double>(m - delta)), phi = pevalR(static_cast<long double>(m + delta));
                    if (plo == 0 || phi == 0) continue;
                    if ((plo < 0) == (pm < 0) || (phi < 0) == (pm < 0)) continue;
                    const T zm = bisect(m - delta, m), zp = bisect(m, m + delta);
                    if (std::abs(zp - zm) <= T(1e-6) * scM) continue;
                    if (!residOk(std::complex<T>(zp, T(0))) || !residOk(std::complex<T>(zm, T(0)))) continue;
                    bool clash = false;
                    for (int k = 0; k < d; ++k) if (k != i && k != j) {
                        if (std::abs(roots[static_cast<std::size_t>(k)] - std::complex<T>(zp, T(0))) <= dupTol ||
                            std::abs(roots[static_cast<std::size_t>(k)] - std::complex<T>(zm, T(0))) <= dupTol) { clash = true; break; }
                    }
                    if (clash) continue;
                    roots[static_cast<std::size_t>(i)] = std::complex<T>(zp, T(0));
                    roots[static_cast<std::size_t>(j)] = std::complex<T>(zm, T(0));
                    break;
                }
            }
        }
    }
    for (int i = 0; i < d; ++i) {  // residual check
        T sc = T(1), az = T(1);
        for (int k = 0; k <= d; ++k) { sc += std::abs(D[static_cast<std::size_t>(k)]) * az; az *= std::abs(roots[static_cast<std::size_t>(i)]); }
        if (std::abs(pevalC(roots[static_cast<std::size_t>(i)])) > T(1e-7) * sc) return false;
    }
    return true;
}

// ∫ N/D dx by general partial fractions, for squarefree D of
// degree 4..16: roots by Durand-Kerner -> linear factors (real root)
// and quadratics (conjugate pair) -> coefficients by linear system ->
// each term falls to the existing lnAbs/quadFrac. Only runs when the normal
// path (dd <= 3 or Q^n) and Hermite have already refused; trivial GCD(D, D')
// guarantees D squarefree (repeated factors belong to
// Hermite). Every step is validated (product of factors == D,
// linear-system residual); any failure returns NIL.
template <typename T> inline Id Engine::ratIntegratePFT(std::vector<T> N, std::vector<T> D) {
    ptrim(N);
    ptrim(D);
    const int dd = static_cast<int>(D.size()) - 1;
    if (dd < 4 || dd > 16) return NIL;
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
    {   // D must be squarefree (GCD with the derivative trivial)
        const std::vector<T> G = polyGCDT<T>(D, polyDerivT<T>(D));
        if (G.empty() || G.size() >= 2) return NIL;
    }
    std::vector<std::complex<T>> z;
    if (!polyRootsDKT<T>(D, z)) return NIL;
    const T rtol = T(1e-8);  // relative tolerance for the imaginary part
    T rmax = T(1);
    for (const auto& zi : z) rmax = std::max(rmax, std::abs(zi));
    for (int i = 0; i < dd; ++i)  // near-coincident roots: ill-conditioned
        for (int j = i + 1; j < dd; ++j)
            if (std::abs(z[static_cast<std::size_t>(i)] - z[static_cast<std::size_t>(j)]) <= T(1e-6) * rmax) return NIL;
    struct Fac { bool lin; T r, p, q; };  // lin: (x - r); quad: x^2 + p x + q
    std::vector<Fac> fac;
    std::vector<char> used(static_cast<std::size_t>(dd), 0);
    for (int i = 0; i < dd; ++i) {
        if (used[static_cast<std::size_t>(i)]) continue;
        const std::complex<T> zi = z[static_cast<std::size_t>(i)];
        if (std::abs(zi.imag()) <= rtol * (T(1) + std::abs(zi))) {
            fac.push_back( {true, zi.real(), T(0), T(0)});
            used[static_cast<std::size_t>(i)] = 1;
        } else {
            int j = -1;
            for (int k = i + 1; k < dd; ++k) {
                if (used[static_cast<std::size_t>(k)]) continue;
                const std::complex<T> zk = z[static_cast<std::size_t>(k)];
                if (std::abs(zk.real() - zi.real()) <= rtol * (T(1) + std::abs(zi)) &&
                    std::abs(zk.imag() + zi.imag()) <= rtol * (T(1) + std::abs(zi))) { j = k; break; }
            }
            if (j < 0) return NIL;  // complex root without conjugate: do not trust
            const T a = zi.real(), b = std::abs(zi.imag());
            fac.push_back( {false, T(0), T(-2) * a, a * a + b * b});
            used[static_cast<std::size_t>(i)] = 1;
            used[static_cast<std::size_t>(j)] = 1;
        }
    }
    {   // validation: the product of factors must reproduce D
        std::vector<T> prod {T(1)};
        for (const Fac& f : fac)
            prod = pmul(prod, f.lin ? std::vector<T> {-f.r, T(1)} : std::vector<T> {f.q, f.p, T(1)});
        if (prod.size() != D.size()) return NIL;
        const T sc = std::max(T(1), polyNormT<T>(D));
        for (std::size_t k = 0; k < D.size(); ++k)
            if (std::abs(prod[k] - D[k]) > T(1e-6) * sc) return NIL;
    }
    // Linear system: R = sum of terms (A_i or B_j x + C_j) * (D / factor).
    // Columns: for a linear factor, the cofactor; for a quadratic, x*cofactor and cofactor.
    const int nu = dd;
    std::vector<std::vector<T>> M(static_cast<std::size_t>(dd), std::vector<T>(static_cast<std::size_t>(nu) + 1, T(0)));
    {
        int u = 0;
        for (const Fac& f : fac) {
            const std::vector<T> fv = f.lin ? std::vector<T> {-f.r, T(1)} : std::vector<T> {f.q, f.p, T(1)};
            auto qu = polyDivModT<T>(D, fv);
            if (!pzero(qu.second) && polyNormT<T>(qu.second) > T(1e-6) * std::max(T(1), polyNormT<T>(D))) return NIL;
            const std::vector<T>& cf = qu.first;
            if (f.lin) {
                for (int k = 0; k < dd; ++k) M[static_cast<std::size_t>(k)][static_cast<std::size_t>(u)] = k < (int)cf.size() ? cf[static_cast<std::size_t>(k)] : T(0);
                ++u;
            } else {
                for (int k = 0; k < dd; ++k) {
                    M[static_cast<std::size_t>(k)][static_cast<std::size_t>(u)] = k - 1 >= 0 && k - 1 < (int)cf.size() ? cf[static_cast<std::size_t>(k - 1)] : T(0);
                    M[static_cast<std::size_t>(k)][static_cast<std::size_t>(u + 1)] = k < (int)cf.size() ? cf[static_cast<std::size_t>(k)] : T(0);
                }
                u += 2;
            }
        }
        for (int k = 0; k < dd; ++k) M[static_cast<std::size_t>(k)][static_cast<std::size_t>(nu)] = R[static_cast<std::size_t>(k)];
    }
    std::vector<T> sol(static_cast<std::size_t>(nu), T(0));
    {   // Gaussian elimination with partial pivoting
        for (int col = 0, row = 0; col < nu && row < dd; ++col, ++row) {
            int piv = row;
            for (int i = row + 1; i < dd; ++i)
                if (std::abs(M[static_cast<std::size_t>(i)][static_cast<std::size_t>(col)]) > std::abs(M[static_cast<std::size_t>(piv)][static_cast<std::size_t>(col)])) piv = i;
            if (std::abs(M[static_cast<std::size_t>(piv)][static_cast<std::size_t>(col)]) <= T(1e-12) * std::max(T(1), polyNormT<T>(D))) return NIL;
            if (piv != row) std::swap(M[static_cast<std::size_t>(piv)], M[static_cast<std::size_t>(row)]);
            for (int i = row + 1; i < dd; ++i) {
                const T f = M[static_cast<std::size_t>(i)][static_cast<std::size_t>(col)] / M[static_cast<std::size_t>(row)][static_cast<std::size_t>(col)];
                if (f == T(0)) continue;
                for (int k = col; k <= nu; ++k) M[static_cast<std::size_t>(i)][static_cast<std::size_t>(k)] -= f * M[static_cast<std::size_t>(row)][static_cast<std::size_t>(k)];
            }
        }
        for (int i = dd - 1; i >= 0; --i) {
            T s = M[static_cast<std::size_t>(i)][static_cast<std::size_t>(nu)];
            for (int k = i + 1; k < nu; ++k) s -= M[static_cast<std::size_t>(i)][static_cast<std::size_t>(k)] * sol[static_cast<std::size_t>(k)];
            if (std::abs(M[static_cast<std::size_t>(i)][static_cast<std::size_t>(i)]) <= T(1e-12) * std::max(T(1), polyNormT<T>(D))) return NIL;
            sol[static_cast<std::size_t>(i)] = s / M[static_cast<std::size_t>(i)][static_cast<std::size_t>(i)];
        }
    }
    {   // residual validation: the coefficients must reproduce R
        const T sc = std::max(T(1), polyNormT<T>(R));
        for (int k = 0; k < dd; ++k) {
            T s = T(0);
            // rebuild row k from the factors (same basis as the system)
            // using the already-implicit cofactors: direct sum per factor
            int u = 0;
            for (const Fac& f : fac) {
                const std::vector<T> fv = f.lin ? std::vector<T> {-f.r, T(1)} : std::vector<T> {f.q, f.p, T(1)};
                auto qu = polyDivModT<T>(D, fv);
                const std::vector<T>& cf = qu.first;
                if (f.lin) {
                    if (k < (int)cf.size()) s += sol[static_cast<std::size_t>(u)] * cf[static_cast<std::size_t>(k)];
                    ++u;
                } else {
                    if (k - 1 >= 0 && k - 1 < (int)cf.size()) s += sol[static_cast<std::size_t>(u)] * cf[static_cast<std::size_t>(k - 1)];
                    if (k < (int)cf.size()) s += sol[static_cast<std::size_t>(u + 1)] * cf[static_cast<std::size_t>(k)];
                    u += 2;
                }
            }
            if (std::abs(s - R[static_cast<std::size_t>(k)]) > T(1e-6) * sc) return NIL;
        }
    }
    Id frac = NIL;
    {
        int u = 0;
        for (const Fac& f : fac) {
            if (f.lin) {
                const T A = sol[static_cast<std::size_t>(u++)];
                if (A != T(0)) frac = plus(frac, mul(cst(A), lnAbs(linNodeT<T>(T(1), -f.r))));
            } else {
                const T B = sol[static_cast<std::size_t>(u++)], C = sol[static_cast<std::size_t>(u++)];
                if (B != T(0) || C != T(0)) frac = plus(frac, quadFracT<T>(B, C, f.p, f.q));
            }
        }
    }
    Id polyPart = Q.empty() ? NIL : fromCoefT<T>(Q, 1);
    return plus(polyPart, frac);
}
// Normal path (dd <= 3 or Q^n); if it fails, Hermite reduction
// (item 11, part 2) tries denominators with general repeated factors;
// if that fails, general partial fractions (part 3) try squarefree D of
// degree 4..16.
template <typename T> inline Id Engine::ratIntegrateT(std::vector<T> N, std::vector<T> D) {
    Id r = ratIntegrateBaseT<T>(N, D);
    if (r != NIL) return r;
    r = ratIntegrateHermiteT<T>(N, D);
    if (r != NIL) return r;
    return ratIntegratePFT<T>(std::move(N), std::move(D));
}
inline Id Engine::ratIntegrate(std::vector<double> N, std::vector<double> D) { return ratIntegrateT<double>(std::move(N), std::move(D)); }
inline Id Engine::ratIntegrateL(std::vector<long double> N, std::vector<long double> D) { return ratIntegrateT<long double>(std::move(N), std::move(D)); }

// ∫ 1/sqrt(a x² + b x + c) dx, a != 0. Template on T (item 9, part 8):
// in precise mode a, b, c and the antiderivative coefficients come out in long
// double; in standard mode, the double instantiation reproduces exactly the old
// (part 2 already used cstP/linNodeP here; what was missing was a, b, c in
// long double, which came from polyCoef in double via sqrtOfQuad/divSpecial).
template <typename T> inline Id Engine::invSqrtQuadT(T a, T b, T c, Id P) {
    if (a > 0) {
        const T gam = c - b * b / (T(4) * a), sa = std::sqrt(a);
        const Id u = linNodeT<T>(T(1), b / (T(2) * a));
        if (std::abs(gam) < T(1e-14) * (std::abs(c) + b * b / (T(4) * a) + T(1e-300))) return dv(lnAbs(u), cst(sa));
        if (gam > 0) return dv(mk(Op::Asinh, mul(cst(std::sqrt(a / gam)), u)), cst(sa));
        return dv(lnAbs(add(mul(cst(T(2) * sa), mk(Op::Sqrt, P)), linNodeT<T>(T(2) * a, b))), cst(sa));
    }
    const T disc = b * b - T(4) * a * c;
    if (!(disc > 0)) return NIL;
    return dv(mk(Op::Asin, mul(cst(T(1) / std::sqrt(disc)), linNodeT<T>(-T(2) * a, -b))), cst(std::sqrt(-a)));
}
inline Id Engine::invSqrtQuad(double a, double b, double c, Id P) { return invSqrtQuadT<double>(a, b, c, P); }
inline Id Engine::invSqrtQuadL(long double a, long double b, long double c, Id P) { return invSqrtQuadT<long double>(a, b, c, P); }
// ∫ sqrt(P), P of degree 2
inline Id Engine::sqrtOfQuad(Id sq, Node nd) {
    if (kPrecise) {
        std::vector<long double> c;
        if (!polyCoefL(nd.a, c)) return NIL;
        ptrim(c);
        if (c.size() != 3) return NIL;
        const long double a = c[2], b = c[1], c0 = c[0];
        const Id IS = invSqrtQuadL(a, b, c0, nd.a);
        if (IS == NIL) return NIL;
        return add(dv(mul(linNodeT<long double>(2 * a, b), sq), cst(4 * a)), mul(cst((4 * a * c0 - b * b) / (8 * a)), IS));
    }
    std::vector<double> c;
    if (!polyCoef(nd.a, c)) return NIL;
    ptrim(c);
    if (c.size() != 3) return NIL;
    const double a = c[2], b = c[1], c0 = c[0];
    const Id IS = invSqrtQuad(a, b, c0, nd.a);
    if (IS == NIL) return NIL;
    return add(dv(mul(linNode(2 * a, b), sq), cst(4 * a)), mul(cst((4 * a * c0 - b * b) / (8 * a)), IS));
}
// c / sqrt(P) and c / (1 + exp(L))
inline Id Engine::divSpecial(Node nd) {
    if (!noX(nd.a)) return NIL;
    const Node dn = t[nd.b];
    if (dn.op == Op::Sqrt) {
        if (kPrecise) {
            std::vector<long double> c;
            if (!polyCoefL(dn.a, c)) return NIL;
            ptrim(c);
            if (c.size() == 2 && c[1] != 0) return dv(mul(mul(cst(2.0), nd.a), nd.b), cst(c[1]));  // 2 c sqrt(P)/a
            if (c.size() == 3) {
                const Id IS = invSqrtQuadL(c[2], c[1], c[0], dn.a);
                return IS == NIL ? NIL : mul(nd.a, IS);
            }
            return NIL;
        }
        std::vector<double> c;
        if (!polyCoef(dn.a, c)) return NIL;
        ptrim(c);
        if (c.size() == 2 && c[1] != 0) return dv(mul(mul(cst(2.0), nd.a), nd.b), cst(c[1]));  // 2 c sqrt(P)/a
        if (c.size() == 3) {
            const Id IS = invSqrtQuad(c[2], c[1], c[0], dn.a);
            return IS == NIL ? NIL : mul(nd.a, IS);
        }
        return NIL;
    }
    if (dn.op == Op::Add) {
        for (int sd = 0; sd < 2; ++sd) {
            const Id u = sd == 0 ? dn.a : dn.b, v = sd == 0 ? dn.b : dn.a;
            double a, b;
            if (noX(u) && t[u].v == 1 && t[v].op == Op::Exp && lin(t[v].a, a, b) && a != 0) {
                const Id L = t[v].a;
                return dv(mul(nd.a, sub(L, mk(Op::Ln, nd.b))), cst(a));  // c (L - ln(1+e^L)) / a
            }
        }
    }
    // c / ln(L) -> c*li(L)/a (L linear, a != 0)
    if (dn.op == Op::Ln) {
        double a, b;
        if (lin(dn.a, a, b) && a != 0)
            return dv(mul(nd.a, mk(Op::Li, dn.a)), cst(a));
    }
    return NIL;
}

// ∫ sin^n, cos^n, tan^n (n>=2) of L = a x + b
// Template on T (item 9, part 10): the slope and the integer
// recurrence coefficients in long double in precise mode; in standard mode,
// the double instantiation reproduces the old (bit-identical).
template <typename T> inline Id Engine::trigPowT(Op op, Id L, T a, int n) {
    const Id sL = mk(Op::Sin, L), cL = mk(Op::Cos, L), tL = mk(Op::Tan, L);
    std::vector<Id> I(static_cast<std::size_t>(n) + 1);
    I[0] = L;
    if (op == Op::Sin) {
        I[1] = ng(cL);
        for (int m = 2; m <= n; ++m)
            I[static_cast<std::size_t>(m)] = dv(add(ng(mul(ipw(sL, m - 1), cL)), mul(cst((long double)(m - 1)), I[static_cast<std::size_t>(m - 2)])), cst((long double)m));
    } else if (op == Op::Cos) {
        I[1] = sL;
        for (int m = 2; m <= n; ++m)
            I[static_cast<std::size_t>(m)] = dv(add(mul(ipw(cL, m - 1), sL), mul(cst((long double)(m - 1)), I[static_cast<std::size_t>(m - 2)])), cst((long double)m));
    } else {
        I[1] = ng(lnAbs(cL));
        for (int m = 2; m <= n; ++m)
            I[static_cast<std::size_t>(m)] = sub(dv(ipw(tL, m - 1), cst((long double)(m - 1))), I[static_cast<std::size_t>(m - 2)]);
    }
    return dv(I[static_cast<std::size_t>(n)], cst((long double)a));
}
inline Id Engine::trigPow(Op op, Id L, double a, int n) { return trigPowT<double>(op, L, a, n); }
inline Id Engine::trigPowL(Op op, Id L, long double a, int n) { return trigPowT<long double>(op, L, a, n); }

// ∫ sin(L)^-n, cos(L)^-n, tan(L)^-n (n>=1) of L = a x + b
// (integration — overnight 11/12, part 7): reduction of negative
// powers. csc: I_1 = ln|tan(L/2)|, I_2 = -cot L,
//   I_m = -cos L * sin(L)^(1-m)/(m-1) + (m-2)/(m-1) * I_ {m-2};
// sec: I_1 = ln|tan(L/2+pi/4)|, I_2 = tan L,
//   I_m = sin L * cos(L)^(1-m)/(m-1) + (m-2)/(m-1) * I_ {m-2};
// cot: I_1 = ln|sin L|, I_2 = -cot L - L,
//   I_m = -cot(L)^(m-1)/(m-1) - I_ {m-2}. (I_0 = L; divide by a.)
// Template on T as in trigPowT (item 9, part 10).
template <typename T> inline Id Engine::trigPowNegT(Op op, Id L, T a, int n) {
    const Id sL = mk(Op::Sin, L), cL = mk(Op::Cos, L), tL = mk(Op::Tan, L);
    std::vector<Id> I(static_cast<std::size_t>(n) + 1);
    I[0] = L;
    if (op == Op::Sin) {
        I[1] = lnAbs(mk(Op::Tan, dv(L, cst(2))));
        if (n >= 2) I[2] = ng(dv(cL, sL));
        for (int m = 3; m <= n; ++m)
            I[static_cast<std::size_t>(m)] = add(ng(dv(mul(cL, ipw(sL, 1 - m)), cst((long double)(m - 1)))),
                mul(cst((long double)(m - 2) / (long double)(m - 1)), I[static_cast<std::size_t>(m - 2)]));
    } else if (op == Op::Cos) {
        I[1] = lnAbs(mk(Op::Tan, add(dv(L, cst(2)), cst(std::numbers::pi_v<T> / T(4)))));
        if (n >= 2) I[2] = dv(sL, cL);
        for (int m = 3; m <= n; ++m)
            I[static_cast<std::size_t>(m)] = add(dv(mul(sL, ipw(cL, 1 - m)), cst((long double)(m - 1))),
                mul(cst((long double)(m - 2) / (long double)(m - 1)), I[static_cast<std::size_t>(m - 2)]));
    } else {  // Tan: cot^n
        I[1] = lnAbs(sL);
        if (n >= 2) I[2] = sub(ng(dv(cL, sL)), L);
        for (int m = 3; m <= n; ++m)
            I[static_cast<std::size_t>(m)] = sub(ng(dv(ipw(tL, 1 - m), cst((long double)(m - 1)))), I[static_cast<std::size_t>(m - 2)]);
    }
    return dv(I[static_cast<std::size_t>(n)], cst((long double)a));
}
inline Id Engine::trigPowNeg(Op op, Id L, double a, int n) { return trigPowNegT<double>(op, L, a, n); }
inline Id Engine::trigPowNegL(Op op, Id L, long double a, int n) { return trigPowNegT<long double>(op, L, a, n); }
// ∫ sin^m(L)/cos^n(L) and ∫ cos^m(L)/sin^n(L) (m odd >=1, n>=1, not
// both 1) of L = a x + b (integration — overnight 11/12, part 14):
// substitution u = cos L (sin numerator) or u = sin L (cos numerator):
// sin^m(L) = sin(L)*(1-u^2)^k, k=(m-1)/2; expand (1-u^2)^k * u^-n and
// integrate term by term (ln|u| if the exponent is -1). Sign: -1/a in the
// sin case (du = -a sin dx), +1/a in the cos case. Template on T.
template <typename T> inline Id Engine::trigMixDivT(Op numOp, Id L, T a, int m, int n) {
    const Id u = mk(numOp == Op::Sin ? Op::Cos : Op::Sin, L);
    const int k = (m - 1) / 2;
    Id sum = NIL;
    long long bin = 1;  // C(k,0); exact integer recursion below
    for (int j = 0; j <= k; ++j) {
        if (j > 0) bin = bin * (k - j + 1) / j;
        const long double cf = (long double)bin * ((j % 2) ? -1.0L : 1.0L);
        const int e = 2 * j - n;
        Id term = (e == -1) ? mul(cst(cf), lnAbs(u))
                            : dv(mul(cst(cf), ipw(u, e + 1)), cst((long double)(e + 1)));
        sum = (sum == NIL) ? term : add(sum, term);
    }
    const T sgn = (numOp == Op::Sin) ? T(-1) : T(1);
    return mul(cst((long double)sgn / (long double)a), sum);
}
inline Id Engine::trigMixDiv(Op numOp, Id L, double a, int m, int n) { return trigMixDivT<double>(numOp, L, a, m, n); }
inline Id Engine::trigMixDivL(Op numOp, Id L, long double a, int m, int n) { return trigMixDivT<long double>(numOp, L, a, m, n); }
// ∫ cf·sin^S(L)·cos^C(L) dx with L linear, from any product/
// quotient/power of sin/cos/tan of the SAME L (integration — round 345):
// (1/cos)·tan, (1/sin)·(1/tan), (1/sin)^7, (1/tan)^3·(1/sin) etc. did not
// match the existing rules (which expect Div(sin^m, cos^n) or
// pure PowI(trig)). Normalise the exponents (tan = sin/cos; Div/PowI
// add/subtract) and dispatch: S or C zero -> pure power
// (trigPow/trigPowNeg); odd numerator and denominator -> trigMixDiv;
// even numerator >= 2 and denominator -> expand sin^S=(1-cos^2)^(S/2)
// (or cos^C=(1-sin^2)^(C/2)) into pure powers of the other trig.
// Small integer binomial coefficients — no polynomial expansion
// in x, this is not the forbidden by-parts rule (7/8).
template <typename T> inline Id Engine::trigRatT(Id root) {
    long double cf = 1;
    int S = 0, C = 0;
    Id L = NIL; T a0 = T(0), b0 = T(0);
    bool seen = false;
    std::function<bool(Id, int)> walk = [&](Id f, int m) -> bool {
        const Node fn = t[f];
        switch (fn.op) {
            case Op::Mul: return walk(fn.a, m) && walk(fn.b, m);
            case Op::Div: return walk(fn.a, m) && walk(fn.b, -m);
            case Op::PowI: return walk(fn.a, m * fn.n);
            case Op::Neg: cf *= (std::abs(m) % 2 ? -1.0L : 1.0L); return walk(fn.a, m);
            case Op::Const: {
                if (fn.v == 0) return false;
                cf *= powl(fn.v, (long double)m);
                return true;
            }
            case Op::Sin: case Op::Cos: case Op::Tan: {
                T a, b;
                if (!linT<T>(fn.a, a, b) || a == 0) return false;
                if (!seen) { seen = true; L = fn.a; a0 = a; b0 = b; }
                else if (a != a0 || b != b0) return false;
                if (fn.op == Op::Sin) S += m;
                else if (fn.op == Op::Cos) C += m;
                else { S += m; C -= m; }
                return true;
            }
            default: return false;
        }
    };
    if (!walk(root, 1) || !seen || cf == 0 || !std::isfinite(cf)) return NIL;
    if ((S == 0 && C == 0) || S < -31 || S > 31 || C < -31 || C > 31) return NIL;
    auto purePow = [&](Op op, int e) -> Id {
        if (e == 0) return dv(L, cst((long double)a0));
        if (e > 0) return trigPowT<T>(op, L, a0, e);
        return trigPowNegT<T>(op, L, a0, -e);
    };
    Id r = NIL;
    if (S == 0) r = purePow(Op::Cos, C);
    else if (C == 0) r = purePow(Op::Sin, S);
    else if (S >= 1 && S % 2 == 1 && C < 0) r = trigMixDivT<T>(Op::Sin, L, a0, S, -C);
    else if (C >= 1 && C % 2 == 1 && S < 0) r = trigMixDivT<T>(Op::Cos, L, a0, C, -S);
    else if (S > 0 && S % 2 == 0 && C < 0) {
        const int k = S / 2; long long bin = 1;
        for (int j = 0; j <= k; ++j) {
            if (j > 0) bin = bin * (k - j + 1) / j;
            const long double coef = (long double)bin * (j % 2 ? -1.0L : 1.0L);
            Id term = mul(cst(coef), purePow(Op::Cos, 2 * j + C));
            r = r == NIL ? term : add(r, term);
        }
    } else if (C > 0 && C % 2 == 0 && S < 0) {
        const int k = C / 2; long long bin = 1;
        for (int j = 0; j <= k; ++j) {
            if (j > 0) bin = bin * (k - j + 1) / j;
            const long double coef = (long double)bin * (j % 2 ? -1.0L : 1.0L);
            Id term = mul(cst(coef), purePow(Op::Sin, 2 * j + S));
            r = r == NIL ? term : add(r, term);
        }
    } else return NIL;
    if (r == NIL) return NIL;
    return cf == 1 ? r : mul(cst(cf), r);
}
inline Id Engine::trigRat(Id root) { return trigRatT<double>(root); }
inline Id Engine::trigRatL(Id root) { return trigRatT<long double>(root); }
template <typename T> inline Id Engine::lnPowT(Id L, T a, int n) {  // ∫ ln(L)^n
    const Id lnL = mk(Op::Ln, L);
    std::vector<Id> I(static_cast<std::size_t>(n) + 1);
    I[0] = L;
    I[1] = sub(mul(L, lnL), L);
    for (int m = 2; m <= n; ++m)
        I[static_cast<std::size_t>(m)] = sub(mul(L, ipw(lnL, m)), mul(cst((long double)m), I[static_cast<std::size_t>(m - 1)]));
    return dv(I[static_cast<std::size_t>(n)], cst((long double)a));
}
inline Id Engine::lnPow(Id L, double a, int n) { return lnPowT<double>(L, a, n); }
inline Id Engine::lnPowL(Id L, long double a, int n) { return lnPowT<long double>(L, a, n); }

// sin/cos × sin/cos (product -> sum)
// Template on T (item 9, part 10): linear coefficients and the factor
// 1/2 in long double in precise mode; in standard mode, the double
// instantiation reproduces the old (bit-identical).
template <typename T> inline Id Engine::trigProductT(Node nd, int depth) {
    const Node A = t[nd.a], B = t[nd.b];
    T a1, b1, a2, b2;
    const bool sa = A.op == Op::Sin || A.op == Op::Cos, sb = B.op == Op::Sin || B.op == Op::Cos;
    if (!sa || !sb || !linT<T>(A.a, a1, b1) || !linT<T>(B.a, a2, b2)) return NIL;
    const Id sum = linNodeT<T>(a1 + a2, b1 + b2), dif = linNodeT<T>(a1 - a2, b1 - b2);
    Id e;
    if (A.op == Op::Sin && B.op == Op::Sin) e = mul(cst(0.5L), sub(mk(Op::Cos, dif), mk(Op::Cos, sum)));
    else if (A.op == Op::Cos && B.op == Op::Cos) e = mul(cst(0.5L), add(mk(Op::Cos, dif), mk(Op::Cos, sum)));
    else if (A.op == Op::Sin) e = mul(cst(0.5L), add(mk(Op::Sin, sum), mk(Op::Sin, dif)));
    else e = mul(cst(0.5L), sub(mk(Op::Sin, sum), mk(Op::Sin, dif)));
    return antider(e, depth + 1);
}
inline Id Engine::trigProduct(Node nd, int depth) { return trigProductT<double>(nd, depth); }
inline Id Engine::trigProductL(Node nd, int depth) { return trigProductT<long double>(nd, depth); }
// exp(L1) × sin/cos(L2) × sin/cos(L3) — product -> sum; each term falls to
// expTrig with a single trig factor (or to exp alone). No polynomial
// expansion — this is not the forbidden by-parts rule (rounds 7/8).
template <typename T> inline Id Engine::expTrigProdT(Node nd, int depth) {
    std::vector<Id> fs;
    flatten(nd.a, fs);
    flatten(nd.b, fs);
    Id E = NIL, T1 = NIL, T2 = NIL, kc = NIL;
    for (Id f : fs) {
        if (t[f].op == Op::Exp && E == NIL) E = f;
        else if ((t[f].op == Op::Sin || t[f].op == Op::Cos) && T1 == NIL) T1 = f;
        else if ((t[f].op == Op::Sin || t[f].op == Op::Cos) && T2 == NIL) T2 = f;
        else if (!t[f].hasX) kc = kc == NIL ? f : mul(kc, f);
        else return NIL;
    }
    if (E == NIL || T1 == NIL || T2 == NIL) return NIL;
    T a1, b1, a2, b2;
    if (!linT<T>(t[T1].a, a1, b1) || !linT<T>(t[T2].a, a2, b2)) return NIL;
    const Id sum = linNodeT<T>(a1 + a2, b1 + b2), dif = linNodeT<T>(a1 - a2, b1 - b2);
    const bool s1 = t[T1].op == Op::Sin, s2 = t[T2].op == Op::Sin;
    Id e;
    if (s1 && s2) e = mul(cst(0.5L), sub(mk(Op::Cos, dif), mk(Op::Cos, sum)));
    else if (!s1 && !s2) e = mul(cst(0.5L), add(mk(Op::Cos, dif), mk(Op::Cos, sum)));
    else if (s1) e = mul(cst(0.5L), add(mk(Op::Sin, sum), mk(Op::Sin, dif)));
    else e = mul(cst(0.5L), sub(mk(Op::Sin, sum), mk(Op::Sin, dif)));
    const Id r = antider(mul(E, e), depth + 1);
    if (r == NIL) return NIL;
    return kc == NIL ? r : mul(kc, r);
}
inline Id Engine::expTrigProd(Node nd, int depth) { return expTrigProdT<double>(nd, depth); }
inline Id Engine::expTrigProdL(Node nd, int depth) { return expTrigProdT<long double>(nd, depth); }
// exp(L1) × sin/cos(L2) — and, by half-angle, exp(L1) × sin²/cos²(L2):
// sin²L = (1−cos 2L)/2, cos²L = (1+cos 2L)/2; both terms fall to the
// existing rules (exp alone and expTrig with cos 2L). With n=3,
// sin³L = (3 sin L − sin 3L)/4, cos³L = (3 cos L + cos 3L)/4; both
// terms fall to expTrig with a single trig factor. With n ≥ 4, general
// binomial/multiple-angle reduction: n odd, sinⁿL = 2^(1−n)Σ(−1)^k·C(n,k)·
// sin((n−2k)L) and cosⁿL = 2^(1−n)ΣC(n,k)·cos((n−2k)L); n even, sinⁿL and
// cosⁿL = C(n,n/2)/2ⁿ + 2^(1−n)Σ(±)C(n,k)·cos((n−2k)L), with the sign
// (−1)^(n/2−k) only for sine. Each term falls to expTrig with a single factor
// (or to exp alone). No polynomial expansion — this is not the forbidden
// by-parts rule (rounds 7/8).
template <typename TT> inline Id Engine::expTrigT(Node nd, int depth) {
    Id E, T;
    int pw = 0;  // 0 = plain sin/cos, 2 = square, 3 = cube, 4..318 = general
    if (t[nd.a].op == Op::Exp && (t[nd.b].op == Op::Sin || t[nd.b].op == Op::Cos)) { E = nd.a; T = nd.b; }
    else if (t[nd.b].op == Op::Exp && (t[nd.a].op == Op::Sin || t[nd.a].op == Op::Cos)) { E = nd.b; T = nd.a; }
    else if (t[nd.a].op == Op::Exp && t[nd.b].op == Op::PowI && t[nd.b].n >= 2 && t[nd.b].n <= 318 &&
             (t[t[nd.b].a].op == Op::Sin || t[t[nd.b].a].op == Op::Cos)) { E = nd.a; T = nd.b; pw = t[nd.b].n; }
    else if (t[nd.b].op == Op::Exp && t[nd.a].op == Op::PowI && t[nd.a].n >= 2 && t[nd.a].n <= 318 &&
             (t[t[nd.a].a].op == Op::Sin || t[t[nd.a].a].op == Op::Cos)) { E = nd.b; T = nd.a; pw = t[nd.a].n; }
    else return NIL;
    TT a1, b1, a2, b2;
    if (!linT<TT>(t[E].a, a1, b1)) return NIL;
    if (pw == 2) {
        const Id base = t[T].a;  // Sin/Cos
        if (!linT<TT>(t[base].a, a2, b2) || a2 == 0) return NIL;
        const Id intE = antider(E, depth + 1);
        if (intE == NIL) return NIL;
        const Id intC = antider(mul(E, mk(Op::Cos, linNodeT<TT>(TT(2) * a2, TT(2) * b2))), depth + 1);
        if (intC == NIL) return NIL;
        const Id half = cst(0.5L);
        return t[base].op == Op::Sin ? sub(mul(half, intE), mul(half, intC))
                                     : add(mul(half, intE), mul(half, intC));
    }
    if (pw == 3) {
        const Id base = t[T].a;  // Sin/Cos
        const Op op = t[base].op;
        if (!linT<TT>(t[base].a, a2, b2) || a2 == 0) return NIL;
        const Id i1 = antider(mul(E, mk(op, t[base].a)), depth + 1);
        if (i1 == NIL) return NIL;
        const Id i3 = antider(mul(E, mk(op, linNodeT<TT>(TT(3) * a2, TT(3) * b2))), depth + 1);
        if (i3 == NIL) return NIL;
        return op == Op::Sin ? dv(sub(mul(cst(3.0L), i1), i3), cst(4.0L))
                             : dv(add(mul(cst(3.0L), i1), i3), cst(4.0L));
    }
    if (pw >= 4) {
        const Id base = t[T].a;  // Sin/Cos
        const Op op = t[base].op;
        if (!linT<TT>(t[base].a, a2, b2) || a2 == 0) return NIL;
        const int n = pw;
        TT c[319] = {TT(1)};  // C(n,k), n <= 318
        for (int k = 1; k <= n; ++k) c[k] = c[k - 1] * TT(n - k + 1) / TT(k);
        const TT sc = powiT<TT>(TT(2), 1 - n);  // 2^(1-n), exact
        Id res = NIL;
        auto addTerm = [&](TT cf, Id term) {
            const Id t2 = mul(cst((long double)cf), term);
            res = res == NIL ? t2 : add(res, t2);
        };
        if (n % 2 == 0) {
            const Id intE = antider(E, depth + 1);
            if (intE == NIL) return NIL;
            res = mul(cst((long double)(c[n / 2] * powiT<TT>(TT(2), -n))), intE);
            for (int k = 0; k < n / 2; ++k) {
                const int m = n - 2 * k;
                const TT sgn = (op == Op::Sin && ((n / 2 - k) % 2 != 0)) ? TT(-1) : TT(1);
                const Id it = antider(mul(E, mk(Op::Cos, linNodeT<TT>(TT(m) * a2, TT(m) * b2))), depth + 1);
                if (it == NIL) return NIL;
                addTerm(sgn * sc * c[k], it);
            }
        } else {
            // odd sine: sinⁿL = 2^(1−n)·(−1)^((n−1)/2)·Σ(−1)^k·C(n,k)·sin((n−2k)L);
            // the factor (−1)^((n−1)/2) comes from i^(1−n) in the expansion of
            // ((e^ {iL}−e^ {−iL})/(2i))ⁿ — without it, n ≡ 3 (mod 4) (7, 11, ...)
            // comes out with flipped sign. Odd cosine has no such factor.
            const TT base = (((n - 1) / 2) % 2 != 0) ? TT(-1) : TT(1);
            for (int k = 0; k <= (n - 1) / 2; ++k) {
                const int m = n - 2 * k;
                const TT sgn = op == Op::Sin ? (k % 2 != 0 ? -base : base) : TT(1);
                const Id it = antider(mul(E, mk(op, linNodeT<TT>(TT(m) * a2, TT(m) * b2))), depth + 1);
                if (it == NIL) return NIL;
                addTerm(sgn * sc * c[k], it);
            }
        }
        return res;
    }
    if (!linT<TT>(t[T].a, a2, b2)) return NIL;
    const TT den = a1 * a1 + a2 * a2;
    if (den == 0) return NIL;
    const Id L2 = t[T].a;
    const Id inner = t[T].op == Op::Sin ? sub(mul(cst((long double)a1), mk(Op::Sin, L2)), mul(cst((long double)a2), mk(Op::Cos, L2)))
                                        : add(mul(cst((long double)a1), mk(Op::Cos, L2)), mul(cst((long double)a2), mk(Op::Sin, L2)));
    return dv(mul(E, inner), cst((long double)den));
}
inline Id Engine::expTrig(Node nd, int depth) { return expTrigT<double>(nd, depth); }
inline Id Engine::expTrigL(Node nd, int depth) { return expTrigT<long double>(nd, depth); }

// sin^m(L1) * cos^n(L2) (m,n >= 1) of L1 = a1 x + b1, L2 = a2 x + b2
// (integration — overnight 11/12, part 8: L1 == L2, m,n >= 2;
// part 9: L1 != L2 and exponent 1 allowed — the bare sin/cos factor counts
// as power 1; the same-op/same-L case stays NIL because
// trigPow covers sin^(m+n)/cos^(m+n) in a single PowI node, not the product).
// Each power becomes a multiple-angle sum (binomial, as in
// expTrig n >= 4) and each pair of terms falls to trigProduct (product ->
// sum) or to the basic sin/cos rule; the constant term integrates to
// c*x. No polynomial expansion — this is not the forbidden by-parts rule
// (rounds 7/8).
template <typename T> inline Id Engine::trigPowMixT(Node nd, int depth) {
    auto powInfo = [&](Id f, Op& op, int& pw, Id& L) -> bool {
        const Node fn = t[f];
        if (fn.op == Op::Sin || fn.op == Op::Cos) { op = fn.op; pw = 1; L = fn.a; return true; }
        if (fn.op != Op::PowI || fn.n < 2 || fn.n > 8) return false;
        const Node bn = t[fn.a];
        if (bn.op != Op::Sin && bn.op != Op::Cos) return false;
        op = bn.op; pw = fn.n; L = bn.a; return true;
    };
    Op op1, op2; int m, n; Id L1, L2;
    if (!powInfo(nd.a, op1, m, L1) || !powInfo(nd.b, op2, n, L2)) return NIL;
    T a1, b1, a2, b2;
    if (!linT<T>(L1, a1, b1) || !linT<T>(L2, a2, b2) || a1 == 0 || a2 == 0) return NIL;
    if (op1 == op2 && a1 == a2 && b1 == b2) return NIL;  // same-op, same L: trigPow already covers it
    if (m == 1 && n == 1) return NIL;  // sin(L1)*cos(L2): trigProduct already covers it
    // same L, different ops, one exponent 1: substitution u = sin/cos L
    // ∫ sin^p(L)*cos(L) dx = sin^(p+1)(L)/((p+1)*a); ∫ cos^p(L)*sin(L) dx = -cos^(p+1)(L)/((p+1)*a)
    if (op1 != op2 && a1 == a2 && b1 == b2 && (m == 1 || n == 1)) {
        const int p = m == 1 ? n : m;
        const Op pwOp = m == 1 ? op2 : op1;
        const Id r = dv(ipw(mk(pwOp, L1), p + 1), cst((long double)(p + 1) * (long double)a1));
        return pwOp == Op::Sin ? r : ng(r);
    }
    struct Tm { T cf; Op op; int k; };  // op == Op::Const -> constant term
    auto expand = [&](Op op, int p) {
        std::vector<Tm> v;
        T c[9] = {T(1)};
        for (int k = 1; k <= p; ++k) c[k] = c[k - 1] * T(p - k + 1) / T(k);
        const T sc = powiT<T>(T(2), 1 - p);  // 2^(1-p), exact
        if (p % 2 == 0) {
            v.push_back( {c[p / 2] * powiT<T>(T(2), -p), Op::Const, 0});
            for (int k = 0; k < p / 2; ++k) {
                const int mm = p - 2 * k;
                const T sgn = (op == Op::Sin && ((p / 2 - k) % 2 != 0)) ? T(-1) : T(1);
                v.push_back( {sgn * sc * c[k], Op::Cos, mm});
            }
        } else {
            const T base = (op == Op::Sin && (((p - 1) / 2) % 2 != 0)) ? T(-1) : T(1);
            for (int k = 0; k <= (p - 1) / 2; ++k) {
                const int mm = p - 2 * k;
                const T sgn = op == Op::Sin ? (k % 2 != 0 ? -base : base) : T(1);
                v.push_back( {sgn * sc * c[k], op, mm});
            }
        }
        return v;
    };
    const std::vector<Tm> S = expand(op1, m), C = expand(op2, n);
    Id res = NIL;
    auto addRes = [&](Id r) { res = res == NIL ? r : add(res, r); };
    for (const Tm& s : S) for (const Tm& c : C) {
        const T cf = s.cf * c.cf;
        if (cf == 0) continue;
        if (s.op == Op::Const && c.op == Op::Const) { addRes(mul(cst((long double)cf), X)); continue; }
        if (s.op == Op::Const || c.op == Op::Const) {
            // the non-constant term uses the slope of its own side
            const Tm& u = s.op == Op::Const ? c : s;
            const T ua = s.op == Op::Const ? a2 : a1, ub = s.op == Op::Const ? b2 : b1;
            const Id it = antider(mul(cst((long double)cf), mk(u.op, linNodeT<T>(T(u.k) * ua, T(u.k) * ub))), depth + 1);
            if (it == NIL) return NIL;
            addRes(it); continue;
        }
        const Id s1 = mk(s.op, linNodeT<T>(T(s.k) * a1, T(s.k) * b1));
        const Id s2 = mk(c.op, linNodeT<T>(T(c.k) * a2, T(c.k) * b2));
        const Id it = antider(mul(cst((long double)cf), mul(s1, s2)), depth + 1);
        if (it == NIL) return NIL;
        addRes(it);
    }
    return res;
}
inline Id Engine::trigPowMix(Node nd, int depth) { return trigPowMixT<double>(nd, depth); }
inline Id Engine::trigPowMixL(Node nd, int depth) { return trigPowMixT<long double>(nd, depth); }

// substitution: product = H(g(x)) * k * g'(x)  ->  k * G(g(x)),  G' = H
inline void Engine::flatten(Id i, std::vector<Id>& out) const {
    const Node n = t[i];
    if (n.op == Op::Mul) { flatten(n.a, out); flatten(n.b, out); }
    else out.push_back(i);
}
inline Id Engine::substX(Id f, Id g, std::unordered_map<Id, Id>& memo) {
    if (!t[f].hasX) return f;
    if (t[f].op == Op::Var) return g;
    if (auto it = memo.find(f); it != memo.end()) return it->second;
    const Node n = t[f];
    Id r;
    switch (n.op) {
        case Op::Add: case Op::Sub: case Op::Mul: case Op::Div: case Op::Pow:
        case Op::Hypot: case Op::Atan2: case Op::Max: case Op::Min:
            r = mk(n.op, substX(n.a, g, memo), substX(n.b, g, memo));
            break;
        case Op::PowI: r = mk(Op::PowI, substX(n.a, g, memo), 0, 0, n.n); break;
        case Op::Hyp2F1:
            r = hypNode(hypParams[static_cast<std::size_t>(n.n)],
                        substX(n.a, g, memo), substX(n.b, g, memo),
                        n.v == 2.0L ? 2 : 1);
            break;
        case Op::CDilog:
            r = cdilogNode(substX(n.a, g, memo), substX(n.b, g, memo),
                           n.v == 2.0L ? 2 : 1);
            break;
        case Op::CGammaInc:
            r = cgammaincNode(substX(n.a, g, memo),
                              substX(n.b, g, memo),
                              static_cast<int>(n.v));
            break;
        case Op::AppellF1:
            r = appellNode(appellParams[static_cast<std::size_t>(n.n)],
                           substX(n.a, g, memo), substX(n.b, g, memo));
            break;
        case Op::SHyp2F1: {
            const auto p = symHypParams[static_cast<std::size_t>(n.n)];
            r = shypNode(p[0], p[1], p[2], substX(n.a, g, memo));
            break;
        }
        case Op::SBessel:
            r = sbesselNode(static_cast<int>(n.v),
                            symBesselParams[static_cast<std::size_t>(n.n)],
                            substX(n.a, g, memo));
            break;
        case Op::SHyp1F1: {
            const auto p = symHyp1Params[static_cast<std::size_t>(n.n)];
            r = shyp1Node(p[0], p[1], substX(n.a, g, memo));
            break;
        }
        case Op::SCHyp2F1: {
            const auto p = symCHypParams[static_cast<std::size_t>(n.n)];
            r = schypNode(p, substX(n.a, g, memo),
                          substX(n.b, g, memo), n.v == 2.0L ? 2 : 1);
            break;
        }
        case Op::Pw: {
            // x := g moves the selection point to g vs threshold:
            // decidable by sign or bound values, else NIL (the
            // caller falls back; never a wrong branch).
            const int sc = signClass(sub(g, n.b));
            if (sc == -2) { r = substX(n.a, g, memo); break; }
            if (sc == 0 || sc == 1 || sc == 2) { r = substX(n.c, g, memo); break; }
            if (!t[g].hasX && !hasFreeYZ(g) && !hasUnboundParam(g) &&
                !t[n.b].hasX && !hasFreeYZ(n.b) && !hasUnboundParam(n.b)) {
                r = substX(evalL(g) < evalL(n.b) ? n.a : n.c, g, memo);
                break;
            }
            return NIL;
        }
        case Op::Int: return NIL;
        default: r = mk(n.op, substX(n.a, g, memo)); break;
    }
    memo[f] = r;
    return r;
}
inline Id Engine::substRule(Node nd, int depth) {
    std::vector<Id> fs;
    flatten(nd.a, fs);
    flatten(nd.b, fs);
    if (fs.size() > 8) return NIL;
    for (std::size_t j = 0; j < fs.size(); ++j) {
        const Node fn = t[fs[j]];
        Id g = NIL, H = NIL;
        switch (fn.op) {
            case Op::Exp: case Op::Sin: case Op::Cos: case Op::Sinh: case Op::Cosh: case Op::Tanh:
            case Op::Sqrt: case Op::Ln: case Op::Atan: case Op::Tan: g = fn.a; H = mk(fn.op, X); break;
            case Op::PowI: g = fn.a; H = mk(Op::PowI, X, 0, 0, fn.n); break;
            case Op::Pow: if (noX(fn.b)) { g = fn.a; H = mk(Op::Pow, X, fn.b); } break;
            default: break;
        }
        double la, lb;
        if (g == NIL || !t[g].hasX || lin(g, la, lb)) continue;
        const Id dg = diff(g);
        Id rest = cst(1.0);
        for (std::size_t m = 0; m < fs.size(); ++m)
            if (m != j) rest = mul(rest, fs[m]);
        // Constant factor k of the substitution, measured numerically at
        // 4 points (rest/dg must be constant). Precise mode (item 9,
        // part 3): the probe is in long double (evalAtL) — without this, k
        // came out double (e.g.: 1/3) and limited the antiderivative to ~1e-16; in
        // standard mode, the double probe is identical to the old one.
        long double kL = 0;
        double k = 0;
        int ok = 0;
        bool bad = false;
        for (double xt : {0.37, 0.91, 1.43, 2.17}) {
            if (kPrecise) {
                const long double rv = evalAtL(rest, (long double)xt), dv2 = evalAtL(dg, (long double)xt);
                if (!std::isfinite(rv) || !std::isfinite(dv2) || dv2 == 0) continue;
                const long double q = rv / dv2;
                if (ok == 0) kL = q;
                else if (std::abs(q - kL) > 1e-9L * std::max(1.0L, std::abs(kL))) { bad = true; break; }
                ++ok;
            } else {
                const double rv = evalAt(rest, xt), dv2 = evalAt(dg, xt);
                if (!std::isfinite(rv) || !std::isfinite(dv2) || dv2 == 0.0) continue;
                const double q = rv / dv2;
                if (ok == 0) k = q;
                else if (std::abs(q - k) > 1e-9 * std::max(1.0, std::abs(k))) { bad = true; break; }
                ++ok;
            }
        }
        if (bad || ok < 3) continue;
        const Id Gx = antider(H, depth + 1);
        if (Gx == NIL) continue;
        std::unordered_map<Id, Id> memo;
        const Id res = substX(Gx, g, memo);
        if (res == NIL) continue;
        return mul(cst(kPrecise ? kL : (long double)k), res);
    }
    return NIL;
}

// ∫ x^m exp(-s x^2) dx by recurrence (E = exp(-s x^2) node)
inline Id Engine::gaussMono(int m, double s, Id E) {
    std::vector<Id> I(static_cast<std::size_t>(m) + 1);
    const double rs = std::sqrt(s);
    const long double rsL = std::sqrt((long double)s);
    const long double piL = std::numbers::pi_v<long double>;
    I[0] = mul(cstP(std::sqrt(std::numbers::pi) / (2.0 * rs), std::sqrt(piL) / (2.0L * rsL)), mk(Op::Erf, mul(cstP(rs, rsL), X)));
    if (m >= 1) I[1] = mul(cstP(-1.0 / (2.0 * s), -1.0L / (2.0L * (long double)s)), E);
    for (int k = 2; k <= m; ++k)
        I[static_cast<std::size_t>(k)] = mul(cstP(1.0 / (2.0 * s), 1.0L / (2.0L * (long double)s)), add(ng(mul(ipw(X, k - 1), E)), mul(cst(k - 1), I[static_cast<std::size_t>(k - 2)])));
    return I[static_cast<std::size_t>(m)];
}

// (a x + b)^r with fractional r? (Pow with non-integer exponent, Sqrt, Cbrt)
// Template on T (item 9, part 8): r and the linear coefficients in long
// double in precise mode; in standard mode, the double instantiation reproduces the old.
template <typename T> inline bool Engine::linPowT(Id i, T& a, T& b, T& r) const {
    const Node nd = t[i];
    if (nd.op == Op::Pow) {
        if (t[nd.b].hasX || !linT<T>(nd.a, a, b) || a == 0) return false;
        r = static_cast<T>(t[nd.b].v);
        return r != std::floor(r);
    }
    if (nd.op == Op::Sqrt) { if (!linT<T>(nd.a, a, b) || a == 0) return false; r = T(1) / T(2); return true; }
    if (nd.op == Op::Cbrt) { if (!linT<T>(nd.a, a, b) || a == 0) return false; r = T(1) / T(3); return true; }
    return false;
}
inline bool Engine::linPow(Id i, double& a, double& b, double& r) const { return linPowT<double>(i, a, b, r); }
// ∫ P(x)·(a x+b)^r dx, r fractional, via u = a x + b (rsgn = -1: P/(a x+b)^r)
template <typename T> inline T Engine::powiT(T x, int n) {
    if (n < 0) return T(1) / powiT<T>(x, -n);
    T r = T(1);
    while (n) { if (n & 1) r *= x; x *= x; n >>= 1; }
    return r;
}
template <typename T> inline Id Engine::linPowPolyT(Id f, Id g, T rsgn ) {
    T a, b, r;
    if (!linPowT<T>(f, a, b, r)) return NIL;
    r *= rsgn;
    std::vector<T> c;
    if (!polyCoefT<T>(g, c)) return NIL;
    ptrim(c);
    if (c.size() > 24) return NIL;
    const int deg = static_cast<int>(c.size()) - 1;
    std::vector<T> q(static_cast<std::size_t>(deg) + 1, T(0));  // P in u
    for (int k = 0; k <= deg; ++k) {
        if (c[static_cast<std::size_t>(k)] == 0) continue;
        const T ak = powiT<T>(a, k);
        T bin = T(1);  // C(k,j)
        for (int j = 0; j <= k; ++j) {
            q[static_cast<std::size_t>(j)] += c[static_cast<std::size_t>(k)] * bin * powiT<T>(-b, k - j) / ak;
            bin = bin * T(k - j) / T(j + 1);
        }
    }
    const Id L = linNodeT<T>(a, b);
    Id res = NIL;
    for (int j = 0; j <= deg; ++j) {
        const T qj = q[static_cast<std::size_t>(j)];
        if (qj == 0) continue;
        const T e = T(j) + r + T(1);
        Id term;
        if (e == T(0)) term = mul(cst(qj / a), lnAbs(L));  // r = -1, j = 0
        else {
            Id up;
            if (e == std::floor(e) && std::abs(e) <= T(64)) up = ipw(L, static_cast<int>(e));
            else up = mk(Op::Pow, L, cst(e));
            term = mul(cst(qj / (a * e)), up);
        }
        res = plus(res, term);
    }
    return res == NIL ? cst(0) : res;
}
inline Id Engine::linPowPoly(Id f, Id g, double rsgn ) { return linPowPolyT<double>(f, g, rsgn); }
inline Id Engine::linPowPolyL(Id f, Id g, long double rsgn ) { return linPowPolyT<long double>(f, g, rsgn); }
