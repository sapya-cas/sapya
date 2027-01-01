#pragma once
// vmath.hpp — batch exp/ln/sin/cos/atan, with NO branches in the loops (the compiler
// vectorises on NEON). Accuracy target: ~1-2 ulp (relative error < ~4e-16).
// Inputs outside the fast domain (|x| >= 1e6 in sin/cos) fall back to libm per lane.
#include "common.hpp"

namespace {

constexpr double V_LOG2E = 1.44269504088896340736;
constexpr double V_LN2HI = 6.93147180369123816490e-01;  // final 32 bits zeroed
constexpr double V_LN2LO = 1.90821492927058770002e-10;
constexpr double V_MAGIC = 6755399441055744.0;           // 1.5 * 2^52
constexpr double V_INF = std::numeric_limits<double>::infinity();
constexpr double V_NAN = std::numeric_limits<double>::quiet_NaN();

inline void vexp(double* __restrict d, const double* a, int L) {
    constexpr double C[14] = {1.0, 1.0, 1.0 / 2, 1.0 / 6, 1.0 / 24, 1.0 / 120, 1.0 / 720,
                              1.0 / 5040, 1.0 / 40320, 1.0 / 362880, 1.0 / 3628800,
                              1.0 / 39916800, 1.0 / 479001600, 1.0 / 6227020800.0};
    for (int l = 0; l < L; ++l) {
        const double x0 = a[l];
        double x = x0 != x0 ? 0.0 : x0;
        x = x > 709.8 ? 709.8 : x;
        x = x < -745.1 ? -745.1 : x;
        const double t = x * V_LOG2E + V_MAGIC;
        const double kd = t - V_MAGIC;
        const std::int64_t ki = std::bit_cast<std::int64_t>(t) - std::bit_cast<std::int64_t>(V_MAGIC);
        double r = x - kd * V_LN2HI;
        r -= kd * V_LN2LO;
        double p = C[13];
        for (int k = 12; k >= 0; --k) p = p * r + C[k];
        const std::int64_t k1 = ki >> 1, k2 = ki - k1;
        const double s1 = std::bit_cast<double>((k1 + 1023) << 52);
        const double s2 = std::bit_cast<double>((k2 + 1023) << 52);
        double res = p * s1 * s2;
        res = x0 > 709.782712893384 ? V_INF : res;
        res = x0 < -745.2 ? 0.0 : res;
        res = x0 != x0 ? x0 : res;
        d[l] = res;
    }
}

inline void vlog(double* __restrict d, const double* a, int L) {
    constexpr double Lg1 = 6.666666666666735130e-01, Lg2 = 3.999999999940941908e-01,
                     Lg3 = 2.857142874366239149e-01, Lg4 = 2.222219843214978396e-01,
                     Lg5 = 1.818357216161805012e-01, Lg6 = 1.531383769920937332e-01,
                     Lg7 = 1.479819860511658591e-01;
    for (int l = 0; l < L; ++l) {
        const double x0 = a[l];
        const bool sub = x0 < 2.2250738585072014e-308;
        const double x = sub ? x0 * 18014398509481984.0 : x0;  // * 2^54
        const std::int64_t bx = std::bit_cast<std::int64_t>(x);
        std::int64_t e = ((bx >> 52) & 0x7ff) - 1023 - (sub ? 54 : 0);
        double m = std::bit_cast<double>((bx & 0x000fffffffffffffLL) | 0x3ff0000000000000LL);
        const bool big = m > 1.4142135623730951;
        m = big ? m * 0.5 : m;
        e += big ? 1 : 0;
        const double f = m - 1.0;
        const double s = f / (2.0 + f);
        const double z = s * s;
        const double R = z * (Lg1 + z * (Lg2 + z * (Lg3 + z * (Lg4 + z * (Lg5 + z * (Lg6 + z * Lg7))))));
        const double hfsq = 0.5 * f * f;
        const double dk = static_cast<double>(e);
        double res = dk * V_LN2HI - ((hfsq - (s * (hfsq + R) + dk * V_LN2LO)) - f);
        res = x0 < 0.0 ? V_NAN : res;
        res = x0 == 0.0 ? -V_INF : res;
        res = x0 == V_INF ? V_INF : res;
        res = x0 != x0 ? x0 : res;
        d[l] = res;
    }
}

// straight-line SCALAR version (no loops): lower latency when L == 1.
// Polynomials in Estrin form (shorter dependency chain than Horner).
inline void ssincos2(double x0, double& sn, double& cs) {
    constexpr double TWO_OVER_PI = 6.36619772367581382433e-01;
    constexpr double P1 = 1.57079632673412561417e+00;
    constexpr double P2 = 6.07710050630396597660e-11;
    constexpr double P3 = 2.02226624871116645580e-21;
    constexpr double S1 = -1.66666666666666324348e-01, S2 = 8.33333333332248946124e-03,
                     S3 = -1.98412698298579493134e-04, S4 = 2.75573137070700676789e-06,
                     S5 = -2.50507602534068634195e-08, S6 = 1.58969099521155010221e-10;
    constexpr double C1 = 4.16666666666666019037e-02, C2 = -1.38888888888741095749e-03,
                     C3 = 2.48015872894767294178e-05, C4 = -2.75573143513906633035e-07,
                     C5 = 2.08757232129817482790e-09, C6 = -1.13596475577881948265e-11;
    if (!(std::abs(x0) < 1.0e6)) { sn = std::sin(x0); cs = std::cos(x0); return; }
    const double t = x0 * TWO_OVER_PI + V_MAGIC;
    const double nd = t - V_MAGIC;
    const std::int64_t q = std::bit_cast<std::int64_t>(t) - std::bit_cast<std::int64_t>(V_MAGIC);
    double r = x0 - nd * P1;
    r = r - nd * P2;
    r = r - nd * P3;
    const double z = r * r, z2 = z * z;
    const double ps = (S1 + z * S2) + z2 * ((S3 + z * S4) + z2 * (S5 + z * S6));
    const double pc = (C1 + z * C2) + z2 * ((C3 + z * C4) + z2 * (C5 + z * C6));
    const double sk = r + r * z * ps;
    const double w = 1.0 - 0.5 * z;
    const double ck = w + (((1.0 - w) - 0.5 * z) + z2 * pc);
    sn = (q & 1) ? ck : sk;
    if (q & 2) sn = -sn;
    cs = (q & 1) ? -sk : ck;
    if (q & 2) cs = -cs;
}
inline double ssincos(double x0, int phase) {
    double sn, cs;
    ssincos2(x0, sn, cs);
    return phase ? cs : sn;
}

// scalar tan: libm tan is slow (~19 ns here); sin/cos from ssincos2 share the
// range reduction, so the ratio costs ~11 ns at <= 3 ulp vs libm on [-20,20].
// Near a pole (|cos| < 0.02) and for |x| >= 1e6 / non-finite, libm decides.
inline double stan(double x) {
    if (!(std::abs(x) < 1.0e6)) return std::tan(x);
    double sn, cs;
    ssincos2(x, sn, cs);
    if (std::abs(cs) < 0.02) return std::tan(x);
    return sn / cs;
}

// scalar tanh: libm tanh is slow (~18 ns); exp form for |x| >= 0.2 (no
// cancellation there: exp(-2|x|) <= 0.67) and a [5/5] Pade in x^2 below,
// ~9 ns at <= 3 ulp vs libm on [-30,30]. Large/non-finite go to libm.
inline double stanh(double x) {
    const double ax = std::abs(x);
    if (ax >= 0.2) {
        if (!(ax < 19.0)) return std::tanh(x);
        const double t = std::exp(-2.0 * ax);
        return std::copysign((1.0 - t) / (1.0 + t), x);
    }
    const double z = x * x;
    return x * (1.0 + z * (1.0 / 7 + z * (4.0 / 855 + z * (1.0 / 20349 + z * (1.0 / 6409935 + z / 13749310575.0))))) /
           (1.0 + z * (10.0 / 21 + z * (4.0 / 133 + z * (8.0 / 14535 + z * (1.0 / 305235 + z * (2.0 / 416645775))))));
}
inline void vtan(double* __restrict d, const double* a, int L) {  // vmtest wrapper; tape batch stays libm
    for (int l = 0; l < L; ++l) d[l] = stan(a[l]);
}
inline void vtanh(double* __restrict d, const double* a, int L) {
    for (int l = 0; l < L; ++l) d[l] = stanh(a[l]);
}

// phase 0 = sin, phase 1 = cos
inline void vsincos(double* __restrict d, const double* a, int L, int phase) {
    constexpr double TWO_OVER_PI = 6.36619772367581382433e-01;
    constexpr double P1 = 1.57079632673412561417e+00;
    constexpr double P2 = 6.07710050630396597660e-11;
    constexpr double P3 = 2.02226624871116645580e-21;
    constexpr double S1 = -1.66666666666666324348e-01, S2 = 8.33333333332248946124e-03,
                     S3 = -1.98412698298579493134e-04, S4 = 2.75573137070700676789e-06,
                     S5 = -2.50507602534068634195e-08, S6 = 1.58969099521155010221e-10;
    constexpr double C1 = 4.16666666666666019037e-02, C2 = -1.38888888888741095749e-03,
                     C3 = 2.48015872894767294178e-05, C4 = -2.75573143513906633035e-07,
                     C5 = 2.08757232129817482790e-09, C6 = -1.13596475577881948265e-11;
    if (L == 1) { d[0] = ssincos(a[0], phase); return; }
    bool bad = false;
    for (int l = 0; l < L; ++l) {
        const double x0 = a[l];
        const bool ok = std::abs(x0) < 1.0e6;
        bad |= !ok;
        const double x = ok ? x0 : 0.0;
        const double t = x * TWO_OVER_PI + V_MAGIC;
        const double nd = t - V_MAGIC;
        const std::int64_t q =
            (std::bit_cast<std::int64_t>(t) - std::bit_cast<std::int64_t>(V_MAGIC)) + phase;
        double r = x - nd * P1;
        r = r - nd * P2;
        r = r - nd * P3;
        const double z = r * r;
        const double sk = r + r * z * (S1 + z * (S2 + z * (S3 + z * (S4 + z * (S5 + z * S6)))));
        const double w = 1.0 - 0.5 * z;
        const double ck = w + (((1.0 - w) - 0.5 * z) +
                               z * z * (C1 + z * (C2 + z * (C3 + z * (C4 + z * (C5 + z * C6))))));
        double v = (q & 1) ? ck : sk;
        v = (q & 2) ? -v : v;
        d[l] = v;
    }
    if (bad)
        for (int l = 0; l < L; ++l)
            if (!(std::abs(a[l]) < 1.0e6)) d[l] = phase ? std::cos(a[l]) : std::sin(a[l]);
}
inline void vsin(double* __restrict d, const double* a, int L) { vsincos(d, a, L, 0); }
inline void vcos(double* __restrict d, const double* a, int L) { vsincos(d, a, L, 1); }

inline double satan(double x0) {
    constexpr double T0 = 3.33333333333329318027e-01, T1 = -1.99999999998764832476e-01,
                     T2 = 1.42857142725034663711e-01, T3 = -1.11111104054623557880e-01,
                     T4 = 9.09088713343650656196e-02, T5 = -7.69187620504482999495e-02,
                     T6 = 6.66107313738753120669e-02, T7 = -5.83357013379057348645e-02,
                     T8 = 4.97687799461593236017e-02, T9 = -3.65315727442169155270e-02,
                     T10 = 1.62858201153657823623e-02;
    constexpr double AH[4] = {4.63647609000806093515e-01, 7.85398163397448278999e-01,
                              9.82793723247329054082e-01, 1.57079632679489655800e+00};
    constexpr double AL[4] = {2.26987774529616870924e-17, 3.06161699786838301793e-17,
                              1.39033110312309984516e-17, 6.12323399573676603587e-17};
    const double ax = std::abs(x0);
    int id;
    double num, den;
    if (ax < 0.4375) { id = -1; num = ax; den = 1.0; }
    else if (ax < 0.6875) { id = 0; num = 2.0 * ax - 1.0; den = 2.0 + ax; }
    else if (ax < 1.1875) { id = 1; num = ax - 1.0; den = ax + 1.0; }
    else if (ax < 2.4375) { id = 2; num = ax - 1.5; den = 1.0 + 1.5 * ax; }
    else { id = 3; num = -1.0; den = ax; }
    const double x = num / den;
    const double z = x * x, w = z * z, w2 = w * w;
    // Estrin: pairs (T_{2k}, T_{2k+1}) in z ... and powers of w
    const double s1 = z * ((T0 + w * T2) + w2 * ((T4 + w * T6) + w2 * (T8 + w * T10)));
    const double s2 = w * ((T1 + w * T3) + w2 * ((T5 + w * T7) + w2 * T9));
    const double t = x * (s1 + s2);
    const double hi = id < 0 ? 0.0 : AH[id], lo = id < 0 ? 0.0 : AL[id];
    return std::copysign(hi - ((t - lo) - x), x0);
}

inline void vatan(double* __restrict d, const double* a, int L) {
    if (L == 1) { d[0] = satan(a[0]); return; }
    constexpr double T0 = 3.33333333333329318027e-01, T1 = -1.99999999998764832476e-01,
                     T2 = 1.42857142725034663711e-01, T3 = -1.11111104054623557880e-01,
                     T4 = 9.09088713343650656196e-02, T5 = -7.69187620504482999495e-02,
                     T6 = 6.66107313738753120669e-02, T7 = -5.83357013379057348645e-02,
                     T8 = 4.97687799461593236017e-02, T9 = -3.65315727442169155270e-02,
                     T10 = 1.62858201153657823623e-02;
    constexpr double AH0 = 4.63647609000806093515e-01, AH1 = 7.85398163397448278999e-01,
                     AH2 = 9.82793723247329054082e-01, AH3 = 1.57079632679489655800e+00;
    constexpr double AL0 = 2.26987774529616870924e-17, AL1 = 3.06161699786838301793e-17,
                     AL2 = 1.39033110312309984516e-17, AL3 = 6.12323399573676603587e-17;
    for (int l = 0; l < L; ++l) {
        const double x0 = a[l];
        const double ax = std::abs(x0);
        const bool r0 = ax < 0.4375, r1 = ax < 0.6875, r2 = ax < 1.1875, r3 = ax < 2.4375;
        const double num = r0 ? ax : r1 ? 2.0 * ax - 1.0 : r2 ? ax - 1.0 : r3 ? ax - 1.5 : -1.0;
        const double den = r0 ? 1.0 : r1 ? 2.0 + ax : r2 ? ax + 1.0 : r3 ? 1.0 + 1.5 * ax : ax;
        const double hi = r0 ? 0.0 : r1 ? AH0 : r2 ? AH1 : r3 ? AH2 : AH3;
        const double lo = r0 ? 0.0 : r1 ? AL0 : r2 ? AL1 : r3 ? AL2 : AL3;
        const double x = num / den;
        const double z = x * x, w = z * z;
        const double s1 = z * (T0 + w * (T2 + w * (T4 + w * (T6 + w * (T8 + w * T10)))));
        const double s2 = w * (T1 + w * (T3 + w * (T5 + w * (T7 + w * T9))));
        const double t = x * (s1 + s2);
        d[l] = std::copysign(hi - ((t - lo) - x), x0);
    }
}

}  // namespace
