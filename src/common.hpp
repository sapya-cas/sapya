#pragma once
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <complex>
#include <cerrno>
#include <cfloat>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <numbers>
#include <stdexcept>
#include <string>
#include <string_view>
#include <tuple>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
#include <bit>
#include <limits>

namespace {

thread_local bool kVmath = true;  // CALC_VMATH=0 disables the vectorized functions
thread_local double kTol = 1e-12;  // quadrature tolerance (CALC_TOL)
thread_local bool kPrecise = false;  // precise mode (CALC_PRECISE=1 / --precise): evaluation in
                        // long double (~19 digits) + quadrature in long double; slower
                        // than the default, with a warning to the user (item 9, part 1)

// Internal debug/budget environment variables (round 1006).  The public
// CALC_* variables got a strict parse on the CLI (round 994) and the
// ABI (round 1005), but the internal ones were still presence-only
// flags -- CALC_SCAN_DENSE=0 turned the dense acceptance scan ON, the
// opposite of what was asked, and CALC_SCAN_DEBUG=0 printed debug --
// and numeric budgets read with bare strtoll/atoi, so junk silently
// fell back to the default and a numeric prefix was accepted.  Flags
// now follow the public contract (integer, 0 = off, nonzero = on) and
// budgets must be positive integers consumed in full; both boundaries
// validate with validateInternalEnv() before the engine reads them
// (the ABI on every call, since the engine re-reads them per call and
// the environment can change between calls).
inline bool envFlagOn(const char* name) {
    const char* s = std::getenv(name);
    if (!s || !*s) return false;
    errno = 0;
    char* end = nullptr;
    const long v = std::strtol(s, &end, 10);
    return end != s && *end == '\0' && errno != ERANGE && v != 0;
}

// Empty string when every internal variable is unset or valid;
// otherwise the error message naming the first offending variable,
// worded like the public-env errors of rounds 994/1005.
inline std::string validateInternalEnv() {
    static const char* const kFlags[] = {
        "CALC_SCAN_DENSE", "CALC_SCAN_DEBUG", "CALC_DSOLVE_PROFILE",
        "CALC_ANTIDER_STATS", "CALC_DEBUG_SERIES",
        "CALC_ENDPOINT_DEBUG", "CALC_OSC_DEBUG",
    };
    for (const char* name : kFlags) {
        const char* s = std::getenv(name);
        if (!s) continue;
        errno = 0;
        char* end = nullptr;
        const long v = std::strtol(s, &end, 10);
        if (end == s || *end != '\0' || errno == ERANGE ||
            v < -1000000L || v > 1000000L)
            return std::string(name) + " expects an integer (0 or 1)";
    }
    struct Num { const char* name; long long hi; const char* what; };
    static const Num kNums[] = {
        {"CALC_SCAN_STRIDE", 64, "an integer stride in 1..64"},
        {"CALC_DSOLVE_ARENA", 9223372036854775807LL, "a positive integer budget"},
        {"CALC_DSOLVE_WORK", 9223372036854775807LL, "a positive integer budget"},
        {"CALC_ANTIDER_BUDGET", 9223372036854775807LL, "a positive integer budget"},
        {"CALC_ANTIDER_ARENA", 9223372036854775807LL, "a positive integer budget"},
    };
    for (const Num& num : kNums) {
        const char* s = std::getenv(num.name);
        if (!s) continue;
        errno = 0;
        char* end = nullptr;
        const long long v = std::strtoll(s, &end, 10);
        if (end == s || *end != '\0' || errno == ERANGE || v < 1 || v > num.hi)
            return std::string(num.name) + " expects " + num.what;
    }
    return {};
}

enum class Op : std::uint8_t {
    Const, Var, VarY, VarYp, VarZ, VarU, Add, Sub, Mul, Div, Neg, PowI, Pow,
    Sin, Cos, Tan, Exp, Ln, Sqrt, Abs, Atan, Sinh, Cosh, Tanh, Asin, Acos, Erf, Cbrt,
    Erfi, Ei, Li,
    Si, Ci, Dilog, Clausen,
    FresnelC, FresnelS,
    Asinh, Acosh, Atanh, Log1p, Expm1, Hypot, Atan2, Max, Min,
    Param,  // symbolic parameter (general symbolic resolution, part 1): index in Node::n
    Floor,  // floor(x): branch correction for atan(tan(.)) antiderivatives (heavy pass, item 1)
    Int,
    Pw,  // piecewise(f, t, g): a = f (x < t), b = threshold t (x-free), c = g (x >= t); heavy pass item 1, scope (e)
    Hyp2F1,  // Re/Im of 2F1(a,b;c;z): a = Re z, b = Im z (children), n = index
            // into EngineBase::hypParams (ar,ai,br,bi,cr,ci), v = 1 (Re) or
            // 2 (Im); heavy pass item 2, e^x*R(trig) wall part 2 (round 486)
    CDilog,  // Re/Im of Li2(z): a = Re z, b = Im z (children), v = 1 (Re) or
             // 2 (Im); heavy pass item 2 part 25 (round 491)
    AppellF1, // Appell F1(a;b1,b2;a+1;u,v): a = u, b = v (children), n = index
              // into EngineBase::appellParams (a,b1,b2,c); heavy pass item 2
              // part 28 (round 494)
    SHyp2F1,  // real 2F1(a,b;c;z) with symbolic (x-free) parameters: a = z
              // (child), n = index into EngineBase::symHypParams (the three
              // parameter trees); post-705 part 2 (round 499)
    CGammaInc, // Re/Im of the lower incomplete gamma gamma(a,z), a and z
              // real (children a, b), a x-free, z may depend on x;
              // v = 1 (Re) or 2 (Im); post-705 part 2 (round 506).
              // v = 3 (Re) or 4 (Im) of gamma(a, i*z) (round 538)
    SCHyp2F1, // Re/Im of 2F1(a,b;c;z) with symbolic (x-free) complex
              // parameters: a = Re z, b = Im z (children), n = index
              // into EngineBase::symCHypParams (ar,ai,br,bi,cr,ci
              // trees), v = 1 (Re) or 2 (Im); post-705 part 2
              // (round 508)
    Dirac,  // DiracDelta(x - t): a = threshold t (x-free); the delta
           // distribution at x = t (heavy pass item 4 part 4,
           // round 566). Evaluates to 0 a.e.; only dsolve/dsolve2
           // and the antiderivative (step) give it meaning.
    SBessel,  // Bessel J/Y/I/K with symbolic (x-free) order: a = z
             // (child), n = index into EngineBase::symBesselParams
             // (the order tree nu), v = 0 (J), 1 (Y), 2 (I) or 3 (K);
             // heavy pass item 4 part 32 (round 594)
    SHyp1F1, // real confluent hypergeometric 1F1(a;b;z) = M(a;b;z)
             // with symbolic (x-free) parameters: a = z (child),
             // n = index into EngineBase::symHyp1Params (the two
             // parameter trees); heavy pass item 4 part 34 (round 596)
    LambertW, // principal real branch W_0(z) of the Lambert W
             // function (W e^W = z, W >= -1), a = z (child);
             // heavy pass item 4 part 76 (round 642). Real domain
             // z >= -1/e; below it NaN.
    LambertWm1 // lower real branch W_{-1}(z) (W e^W = z, W <= -1),
             // a = z (child); heavy pass item 4 part 83 (round
             // 649). Real domain -1/e <= z < 0; outside it NaN.
};
using Id = std::uint32_t;
constexpr Id NIL = ~Id{0};

struct Node {
    Op op;
    bool hasX;   // depends on free x?
    bool hasY;   // depends on free y? (y only exists inside solve2)
    int n;       // exponent (PowI) or order (Int)
    Id a, b, c;  // children; Int: a=integrand, b=lower limit, c=upper limit
    long double v;  // value (Const): long double (item 9, part 1) -- precise mode
                    // folds constants in long double; in default mode
                    // the value remains the previous double, exact
    long double v2 = 0;  // round 1130: residual of a decimal literal (and of
                    // Add/Sub/Neg folds of such constants), so the true
                    // value is v + v2.  Only the upper-tail quantiles
                    // read it, in precise mode: p near 1 in long double
                    // alone loses q = 1 - p (see parser.hpp).
};

// Gauss-Kronrod 7/15 (QUADPACK constants)
constexpr double XGK[8] = {
    0.991455371120812639206854697526329, 0.949107912342758524526189684047851,
    0.864864423359769072789712788640926, 0.741531185599394439863864773280788,
    0.586087235467691130294144838258730, 0.405845151377397166906606412076961,
    0.207784955007898467600689403773245, 0.0};
constexpr double WGK[8] = {
    0.022935322010529224963732008058970, 0.063092092629978553290700663189204,
    0.104790010322250183839876322541518, 0.140653259715525918745189590510238,
    0.169004726639267902826583426598550, 0.190350578064785409913256402421014,
    0.204432940075298892414161999234649, 0.209482141084727828012999174891714};
constexpr double WG[4] = {
    0.129484966168869693270611432679082, 0.279705391489276667901467771423780,
    0.381830050505118944950369775488975, 0.417959183673469387755102040816327};

// Kronrod/Gauss weights per "lane" (lane 0 = center; 1+2j and 2+2j = ±XGK[j])
struct KW {
    double k[15], g[15];
    KW() {
        k[0] = WGK[7];
        g[0] = WG[3];
        for (int j = 0; j < 7; ++j) {
            const double gw = j == 1 ? WG[0] : j == 3 ? WG[1] : j == 5 ? WG[2] : 0.0;
            k[1 + 2 * j] = k[2 + 2 * j] = WGK[j];
            g[1 + 2 * j] = g[2 + 2 * j] = gw;
        }
    }
};
const KW kw;

double powi(double x, int n) {
    if (n < 0) return 1.0 / powi(x, -n);
    double r = 1.0;
    while (n) {
        if (n & 1) r *= x;
        x *= x;
        n >>= 1;
    }
    return r;
}

inline long double powi_ld(long double x, int n) {
    if (n < 0) return 1.0L / powi_ld(x, -n);
    long double r = 1.0L;
    while (n) {
        if (n & 1) r *= x;
        x *= x;
        n >>= 1;
    }
    return r;
}

// Fast paths for pow with a small rational exponent and a positive
// base (round 518, speed item 5, the tail): profiling the full
// Timofeev table showed eval/quadrature dominating, with real_pow
// and libm pow/powl together a large share -- fractional powers
// like (1+x^2)^(3/4) or (x^2-1)^(-5/2) paid a full std::pow at
// every quadrature node. Half/quarter/third exponents now go
// through sqrt/cbrt plus integer powering (a few ulp, typically
// more accurate than pow); anything else falls back to std::pow
// unchanged. Domain/branch: positive base only here, so no real
// branch question; base == 0 and negative bases keep the exact
// std::pow / odd-denominator semantics of real_pow below.
inline double pow_fast_pos(double base, double exp) {
    if (base > 0.0 && std::isfinite(exp)) {
        if (exp == std::floor(exp)) {
            if (std::abs(exp) <= 16.0) return powi(base, static_cast<int>(exp));
        } else {
            const double m2 = 2.0 * exp;
            if (m2 == std::floor(m2) && std::abs(m2) <= 17.0) {
                const double s = std::sqrt(base);
                const int m = static_cast<int>(m2);
                return m >= 0 ? powi(s, m) : powi(1.0 / s, -m);
            }
            const double m4 = 4.0 * exp;
            if (m4 == std::floor(m4) && std::abs(m4) <= 17.0) {
                const double q = std::sqrt(std::sqrt(base));
                const int m = static_cast<int>(m4);
                return m >= 0 ? powi(q, m) : powi(1.0 / q, -m);
            }
            const double m3 = std::round(3.0 * exp);
            if (std::abs(m3) <= 16.0 && exp == m3 / 3.0) {
                const double c = std::cbrt(base);
                const int m = static_cast<int>(m3);
                return m >= 0 ? powi(c, m) : powi(1.0 / c, -m);
            }
        }
    }
    return std::pow(base, exp);
}

inline long double powl_fast_pos(long double base, long double exp) {
    if (base > 0.0L && std::isfinite(static_cast<double>(exp))) {
        if (exp == std::floor(exp)) {
            if (std::fabs(exp) <= 16.0L)
                return powi_ld(base, static_cast<int>(exp));
        } else {
            const long double m2 = 2.0L * exp;
            if (m2 == std::floor(m2) && std::fabs(m2) <= 17.0L) {
                const long double s = std::sqrt(base);
                const int m = static_cast<int>(m2);
                return m >= 0 ? powi_ld(s, m) : powi_ld(1.0L / s, -m);
            }
            const long double m4 = 4.0L * exp;
            if (m4 == std::floor(m4) && std::fabs(m4) <= 17.0L) {
                const long double q = std::sqrt(std::sqrt(base));
                const int m = static_cast<int>(m4);
                return m >= 0 ? powi_ld(q, m) : powi_ld(1.0L / q, -m);
            }
            const long double m3 = std::round(3.0L * exp);
            if (std::fabs(m3) <= 16.0L && exp == m3 / 3.0L) {
                const long double c = std::cbrt(base);
                const int m = static_cast<int>(m3);
                return m >= 0 ? powi_ld(c, m) : powi_ld(1.0L / c, -m);
            }
        }
    }
    return std::pow(base, exp);
}

// Real root of a negative base for a fractional exponent with odd denominator.
// E.g.: (-8)^(1/3) = -2, (-8)^(2/3) = 4, (-32)^(3/5) = -8.
// std::pow returns NaN in these cases (its real domain is base >= 0 for
// non-integer exponents), which made (1-x)^(1/3) give NaN for x > 1.
// Common path at no extra cost: base >= 0 or integer exponent go straight
// to std::pow, with only a cheap test first. Only a negative base with a
// non-integer exponent enters the slow branch, which looks for p/q, with
// small odd q, such that exp ≈ p/q. The literal 1/3 arrives as the double
// 0.3333333333333333 (error ~2e-17); the 1e-12 tolerance is loose without
// mistaking 0.34, 0.5 (even q) etc. for an odd-denominator fraction.
// (-|b|)^(p/q) = (-1)^p * |b|^(p/q), with q odd: p even -> +, p odd -> -.
// Even denominator (1/2, 1/4, ...) stays NaN, as it should over the reals.
inline double real_pow(double base, double exp) {
    // Round 518: small integer exponents by multiplication (any
    // base sign; powi keeps the inf/zero signs of std::pow), and
    // small rational exponents on a positive base via pow_fast_pos.
    // base == 0 keeps std::pow exactly (signed zero / pole signs).
    if (exp == std::floor(exp) && std::abs(exp) <= 16.0)
        return powi(base, static_cast<int>(exp));
    if (base > 0.0) return pow_fast_pos(base, exp);
    if (base == 0.0 || exp == std::floor(exp)) return std::pow(base, exp);
    if (!std::isfinite(exp)) return std::pow(base, exp);  // exp inf/nan: let libm decide
    // Here base < 0 and exp non-integer: std::pow would return NaN.
    for (int q = 3; q <= 31; q += 2) {
        const double pd = std::round(exp * q);
        if (pd == 0.0) continue;
        const long long p = static_cast<long long>(pd);
        if (std::abs(exp - static_cast<double>(p) / q) > 1e-12) continue;
        double mag;
        if (q == 3) {  // cbrt is exact in integer cases: (-8)^(1/3) = -2, not -1.999...
            const double c = std::cbrt(-base);
            mag = powi(c, static_cast<int>(p));
        } else {
            mag = std::pow(-base, exp);
        }
        return (p % 2 != 0) ? -mag : mag;
    }
    return std::pow(base, exp);  // no odd-denominator fraction: NaN, as before
}

constexpr long double kEulerGammaL = 0.57721566490153286060651209008240243104215933593992L;

// erfi(x) = (2/sqrt(pi)) * sum_{n>=0} x^(2n+1) / (n! (2n+1)).
// All terms have the sign of x: no cancellation; converges for every x.
inline long double erfi_ld(long double x) {
    if (x == 0.0L) return 0.0L;
    if (!std::isfinite(x)) return x;  // erfi(+-inf) = +-inf, NaN stays NaN
    const long double x2 = x * x;
    if (std::fabs(x) >= 30.0L) {
        // Round 937: asymptotic expansion erfi(x) ~ e^(x^2)/(sqrt(pi) x)
        // * sum_k (2k-1)!!/(2x^2)^k. The Taylor series peaks at term
        // n ~ x^2, so past |x| ~ 95 it hit the 10000-term cap and
        // returned NaN for values still finite in long double
        // (erfi(99) ~ 10^4255). Here terms fall by (2k-1)/(2x^2) <=
        // 1/1800 at first and the truncation error at |x| = 30 is
        // already ~e^(-2x^2), far under long double precision; stop
        // when a term stops shrinking (optimal truncation) or is
        // negligible. e^(x^2) overflowing is a genuine overflow:
        // signed infinity through the 1/x factor.
        long double term = 1.0L, sum = 1.0L;
        for (int k = 1; k < 10000; ++k) {
            const long double next = term * (2.0L * k - 1.0L) / (2.0L * x2);
            if (next >= term) break;
            term = next;
            sum += term;
            if (term <= 1e-21L * sum) break;
        }
        return std::exp(x2) / (std::sqrt(std::numbers::pi_v<long double>) * x) * sum;
    }
    long double term = x, sum = x;
    for (int n = 1; n < 10000; ++n) {
        term *= x2 * (2.0L * n - 1.0L) / (static_cast<long double>(n) * (2.0L * n + 1.0L));
        sum += term;
        // Round 937: every term has the sign of x, so an overflowed
        // partial sum is a genuine overflow of erfi itself (the true
        // value is past the long double range), not a lost series:
        // signed infinity, as ei/gamma already give, never NaN from
        // inf-inf in the convergence test below (erfi(100) was NaN).
        if (!std::isfinite(sum))
            return std::copysign(std::numeric_limits<long double>::infinity(), x);
        if (std::fabs(term) <= 1e-19L * std::fabs(sum))
            return sum * (2.0L / std::sqrt(std::numbers::pi_v<long double>));
    }
    // Round 517 (speed item 4): honest cap -- a partial sum that
    // never met the convergence criterion is NaN, not a value.
    return std::numeric_limits<long double>::quiet_NaN();
}

// E1(y) = int_y^inf e^-t/t dt, y > 1: continued fraction (Lentz) of
// E1(y) = e^-y / (y+1 - 1/(y+3 - 4/(y+5 - 9/(...)))), b_n = y+2n-1, a_n = -n^2.
inline long double e1_cf_ld(long double y) {
    const long double tiny = 1e-30L;
    long double b = y + 1.0L;
    long double c = 1.0L / tiny;  // C_0 huge (f_0 = 0): a_1/C_0 ~ 0
    long double d = 1.0L / b;
    long double h = d;
    for (int i = 1; i <= 1000; ++i) {
        const long double a = -static_cast<long double>(i) * static_cast<long double>(i);
        b += 2.0L;
        d = 1.0L / (a * d + b);
        c = b + a / c;
        if (c == 0.0L) c = tiny;
        const long double del = c * d;
        h *= del;
        if (std::fabs(del - 1.0L) < 1e-19L) return h * std::exp(-y);
    }
    return std::numeric_limits<long double>::quiet_NaN();  // honest cap, round 517
}

// Ei(x) = gamma + ln|x| + sum_{k>=1} x^k/(k*k!) for x > 0 (positive terms,
// no cancellation); for x < 0, Ei(x) = -E1(-x): series if -x <= 1, continued
// fraction if -x > 1 (the alternating series would lose digits to cancellation).
inline long double ei_ld(long double x) {
    if (x == 0.0L) return -std::numeric_limits<long double>::infinity();
    // Round 950: Ei(-inf) = 0- (the continued fraction returned NaN);
    // Ei(+inf) = +inf already fell out of the series overflow.
    if (x == -std::numeric_limits<long double>::infinity()) return -0.0L;
    if (x == std::numeric_limits<long double>::infinity()) return x;
    if (x >= 9000.0L) {
        // Round 1092: asymptotic expansion Ei(x) ~ e^x/x * sum_k k!/x^k.
        // The Taylor series below peaks at term k ~ x, so past x ~ 9130
        // it hit the 10000-term cap and returned NaN for values still
        // finite in long double (ei(10000) ~ 8.81e4338, li(1e4932) too;
        // genuine overflow only near x ~ 11366) -- the erfi round-937
        // family. Here terms fall by k/x <= 1/9000 at first, so the
        // truncation error is far under long double precision; stop
        // when a term stops shrinking (optimal truncation) or is
        // negligible. The exponential is split as e^(x-9000) * e^9000
        // (x - 9000 is exact by Sterbenz in this range): e^x alone
        // overflows past x ~ 11356.5 while Ei(x) = e^x/x stays finite
        // to x ~ 11365.9, and exp(x - ln x) would round the exponent
        // at ulp(11350) ~ 1e-15. Past the genuine overflow the
        // product is +inf. The series is untouched below 9000.
        long double term = 1.0L, sum = 1.0L;
        for (int k = 1; k < 10000; ++k) {
            const long double next = term * (static_cast<long double>(k) / x);
            if (next >= term) break;
            term = next;
            sum += term;
            if (term <= 1e-21L * sum) break;
        }
        return std::exp(x - 9000.0L) / x * std::exp(9000.0L) * sum;
    }
    if (x > 0.0L) {
        long double term = x, sum = x;  // k = 1
        for (int k = 2; k < 10000; ++k) {
            term *= x * (k - 1) / (1.0L * k * k);
            sum += term;
            if (!std::isfinite(sum))  // round 937: genuine overflow, as erfi
                return std::numeric_limits<long double>::infinity();
            if (term <= 1e-19L * sum)
                return kEulerGammaL + std::log(x) + sum;
        }
        return std::numeric_limits<long double>::quiet_NaN();  // honest cap, round 517
    }
    const long double y = -x;
    long double e1;
    if (y <= 1.0L) {
        long double term = -y, sum = -y;  // k = 1: (-y)^1/(1*1!)
        bool conv = false;
        for (int k = 2; k < 1000; ++k) {
            term *= (-y) * (k - 1) / (1.0L * k * k);
            sum += term;
            if (std::fabs(term) <= 1e-19L * std::fabs(sum)) { conv = true; break; }
        }
        if (!conv) return std::numeric_limits<long double>::quiet_NaN();  // honest cap, round 517
        e1 = -kEulerGammaL - std::log(y) - sum;
    } else {
        e1 = e1_cf_ld(y);
    }
    return -e1;
}

// li(x) = Ei(ln x), x > 0; li(1) = -inf (Ei(0) = -inf); li(0) = Ei(-inf) = 0; x < 0: NaN.
inline long double li_ld(long double x) {
    if (x == 0.0L) return 0.0L;
    if (x < 0.0L) return std::numeric_limits<long double>::quiet_NaN();
    return ei_ld(std::log(x));
}

// Round 959: near the branch point z = -1/e both Lambert branches
// lost ~12 digits: e*z + 1 cancels (the long-double rounding of e
// alone is ~1e-19 against a true e*z + 1 of ~1e-16 for the double
// nearest the branch point) and the Halley polish divides a
// cancelled residual by a derivative that vanishes at w = -1.
// Solve instead for p = |w + 1| in the log form, where the
// singularity is quadratic and nothing cancels: with
// delta = e*z + 1 (e as a long-double pair, fma for the product)
// and s = -ln(1 - delta) = -ln(-e*z), W_0 = -1 + p solves
// -ln(1-p) - p = s and W_{-1} = -1 - p solves p - ln(1+p) = s.
// delta < 0 is below the branch point: NaN, as before.
inline long double lambertw_branch_p(long double z, bool lower) {
    const long double eHi = 2.718281828459045235428168107993940338929L;
    const long double eLo = -6.788063664127784117170385680338972923225e-20L;
    const long double delta = std::fma(eHi, z, 1.0L) + eLo * z;
    if (!(delta >= 0.0L))
        return std::numeric_limits<long double>::quiet_NaN();
    if (delta == 0.0L) return 0.0L;
    const long double s = -std::log1p(-delta);
    long double p = std::sqrt(2.0L * s);
    for (int it = 0; it < 100; ++it) {
        const long double h = lower ? p - std::log1p(p)
                                    : -std::log1p(-p) - p;
        const long double dh = lower ? p / (1.0L + p) : p / (1.0L - p);
        const long double dp = (h - s) / dh;
        p -= dp;
        if (std::fabs(dp) <= 1e-19L * (1.0L + p)) break;
    }
    return p;
}

// Principal real branch W_0(z) of Lambert W (W e^W = z, W >= -1),
// round 642. Domain z >= -1/e (below it NaN, never a silent complex
// part); Halley iteration in long double from the standard initial
// guesses (series at the branch point, log asymptotics for large
// z), polished to long-double precision.
inline long double lambertw_ld(long double z) {
    const long double nan =
        std::numeric_limits<long double>::quiet_NaN();
    if (z < -0.3L) {  // branch-point neighbourhood (round 959)
        const long double p = lambertw_branch_p(z, false);
        return std::isnan(p) ? nan : -1.0L + p;
    }
    if (!(z >= -0.3L)) return nan;  // NaN input
    if (z == 0.0L) return 0.0L;
    // Round 950: W(+inf) = +inf (log asymptotics gave inf - inf = NaN).
    if (std::isinf(z)) return z;
    long double w;
    if (z < 3.0L) {
        w = std::log1p(z);
    } else {
        const long double l1 = std::log(z), l2 = std::log(l1);
        w = l1 - l2 + l2 / l1;
    }
    for (int it = 0; it < 100; ++it) {
        const long double ew = std::exp(w);
        const long double f = w * ew - z;
        if (f == 0.0L) break;
        const long double den = ew * (w + 1.0L) -
            (w + 2.0L) * f / (2.0L * w + 2.0L);
        if (den == 0.0L) break;
        const long double dw = f / den;
        w -= dw;
        if (std::fabs(dw) <= 1e-19L * (1.0L + std::fabs(w))) break;
    }
    return w;
}

// Lower real branch W_{-1}(z) of Lambert W (round 649): domain
// -1/e <= z < 0, W <= -1. Branch-point series near z = -1/e,
// log asymptotics near z = 0-, Halley polish as in lambertw_ld.
inline long double lambertwm1_ld(long double z) {
    const long double nan =
        std::numeric_limits<long double>::quiet_NaN();
    if (!(z < 0.0L)) return nan;
    if (z < -0.3L) {  // branch-point neighbourhood (round 959)
        const long double p = lambertw_branch_p(z, true);
        return std::isnan(p) ? nan : -1.0L - p;
    }
    long double w;
    {
        const long double l1 = std::log(-z), l2 = std::log(-l1);
        w = l1 - l2 + l2 / l1;
    }
    for (int it = 0; it < 100; ++it) {
        const long double ew = std::exp(w);
        const long double f = w * ew - z;
        if (f == 0.0L) break;
        const long double den = ew * (w + 1.0L) -
            (w + 2.0L) * f / (2.0L * w + 2.0L);
        if (den == 0.0L) break;
        const long double dw = f / den;
        w -= dw;
        if (std::fabs(dw) <= 1e-19L * (1.0L + std::fabs(w))) break;
    }
    return w;
}

// E1(z) for large |z|, complex z: same continued fraction (Lentz) as the
// real e1_cf_ld. E1(ix) = -Ci(x) + i*(Si(x) - pi/2), so Ci(x) = -Re E1(ix)
// and Si(x) = pi/2 + Im E1(ix). Gives full long-double precision for |x| > 20,
// where the series loses digits to cancellation and the asymptotic expansion in
// 1/x^2 stays at ~1e-11. Slow (complex long double, ~4-13 us/eval), so the
// 5 < |x| <= 20 band uses the compensated series below instead (round 1128).
inline std::complex<long double> e1_cf_cld(std::complex<long double> z) {
    const long double tiny = 1e-30L;
    std::complex<long double> b = z + 1.0L;
    std::complex<long double> c = 1.0L / tiny;
    std::complex<long double> d = 1.0L / b;
    std::complex<long double> h = d;
    for (int i = 1; i <= 1000; ++i) {
        const long double a = -static_cast<long double>(i) * static_cast<long double>(i);
        b += 2.0L;
        d = 1.0L / (a * d + b);
        c = b + a / c;
        if (c == std::complex<long double>(0.0L, 0.0L)) c = tiny;
        const std::complex<long double> del = c * d;
        h *= del;
        if (std::abs(del - 1.0L) < 1e-19L) return h * std::exp(-z);
    }
    const long double nan = std::numeric_limits<long double>::quiet_NaN();
    return {nan, nan};  // honest cap, round 517
}

// Si(x) = int_0^x sin(t)/t dt (odd); Ci(x) = gamma + ln x + int_0^x (cos(t)-1)/t dt (even).
// Plain series up to |x| <= 5; compensated series (below) for 5 < |x| <= 20,
// where peak terms reach ~2e6 and cancel down to O(1) (plain long double lost
// ~1.4e-13 at x = 20, round 1128); E1(ix) continued fraction above 20.

// Series sum for Si (isCi = false) or Ci - gamma - ln x (isCi = true),
// 5 < ax <= 20, in double-double double (~106 bits): the cancellation of the
// ~2e6 peak terms then leaves the error at the final long-double rounding.
// Double-double long double is not an option here: std::fma(long double) is a
// software path (~1 us/op measured), while double fma is hardware.
inline long double sici_series_dd_ld(long double ax, bool isCi) {
    struct DD { double hi, lo; };
    auto twoSum = [](double x, double y) {
        const double s = x + y;
        const double bb = s - x;
        return DD{s, (x - (s - bb)) + (y - bb)};
    };
    auto quickTwoSum = [](double x, double y) {
        const double s = x + y;
        return DD{s, y - (s - x)};
    };
    auto twoProd = [](double x, double y) {
        const double p = x * y;
        return DD{p, std::fma(x, y, -p)};
    };
    auto ddAdd = [&](DD x, DD y) {
        const DD s = twoSum(x.hi, y.hi);
        return quickTwoSum(s.hi, s.lo + (x.lo + y.lo));
    };
    auto ddMul = [&](DD x, DD y) {
        const DD p = twoProd(x.hi, y.hi);
        return quickTwoSum(p.hi, p.lo + (x.hi * y.lo + x.lo * y.hi));
    };
    auto ddDivInt = [&](DD x, double d) {
        const double q1 = x.hi / d;
        const double r = std::fma(-q1, d, x.hi) + x.lo;
        return quickTwoSum(q1, r / d);
    };
    const double xh = static_cast<double>(ax);
    const DD x{xh, static_cast<double>(ax - xh)};
    const DD x2 = ddMul(x, x);
    DD term, sum;
    int n0;
    if (isCi) {
        term = ddDivInt(DD{-x2.hi, -x2.lo}, 4.0);
        sum = term;
        n0 = 2;
    } else {
        term = x;
        sum = term;
        n0 = 1;
    }
    for (int n = n0; n < 1000; ++n) {
        double numFactor, den;
        if (isCi) {
            // term_n/term_{n-1} = -x^2 (n-1)/(2n^2(2n-1))
            numFactor = -static_cast<double>(n - 1);
            den = 2.0 * n * n * (2.0 * n - 1.0);
        } else {
            // term_n/term_{n-1} = -x^2(2n-1)/(2n(2n+1)^2)
            numFactor = -(2.0 * n - 1.0);
            den = 2.0 * n * (2.0 * n + 1.0) * (2.0 * n + 1.0);
        }
        const DD ratio = ddDivInt(ddMul(x2, DD{numFactor, 0.0}), den);
        term = ddMul(term, ratio);
        sum = ddAdd(sum, term);
        if (std::fabs(term.hi) <= 1e-25 * (1.0 + std::fabs(sum.hi)))
            return static_cast<long double>(sum.hi) + sum.lo;
    }
    return std::numeric_limits<long double>::quiet_NaN();  // honest cap
}
inline long double si_ld(long double x) {
    if (x == 0.0L) return 0.0L;
    // Round 950: Si(+-inf) = +-pi/2 (the E1 fraction returned NaN).
    if (std::isinf(x))
        return std::copysign(std::numbers::pi_v<long double> / 2.0L, x);
    const long double ax = std::fabs(x);
    long double s;
    if (ax <= 5.0L) {
        // Si(x) = sum (-1)^n x^(2n+1)/((2n+1)(2n+1)!); term_n/term_{n-1} = -x^2(2n-1)/(2n(2n+1)^2)
        // Series in ax (odd): the sign comes back at the end, as in the E1 branch.
        const long double x2 = ax * ax;
        long double term = ax, sum = ax;
        bool conv = false;
        for (int n = 1; n < 1000; ++n) {
            term *= -x2 * (2.0L * n - 1.0L) / (2.0L * n * (2.0L * n + 1.0L) * (2.0L * n + 1.0L));
            sum += term;
            if (std::fabs(term) <= 1e-19L * std::fabs(sum)) { conv = true; break; }
        }
        if (!conv) return std::numeric_limits<long double>::quiet_NaN();  // honest cap, round 517
        s = sum;
    } else if (ax <= 20.0L) {
        s = sici_series_dd_ld(ax, false);
    } else {
        s = std::numbers::pi_v<long double> / 2.0L +
            std::imag(e1_cf_cld(std::complex<long double>(0.0L, ax)));
    }
    return x < 0.0L ? -s : s;
}

inline long double ci_ld(long double x) {
    if (x == 0.0L) return -std::numeric_limits<long double>::infinity();
    // Round 950: Ci(+-inf) = 0 in the even real convention used here
    // (the E1 fraction returned NaN).
    if (std::isinf(x)) return 0.0L;
    const long double ax = std::fabs(x);
    if (ax <= 5.0L) {
        // Ci(x) = gamma + ln x + sum_{n>=1} (-1)^n x^(2n)/(2n(2n)!);
        // term_n/term_{n-1} = -x^2 (n-1)/(2n^2(2n-1))
        const long double x2 = ax * ax;
        long double term = -x2 / 4.0L, sum = term;  // n = 1
        for (int n = 2; n < 1000; ++n) {
            term *= -x2 * static_cast<long double>(n - 1) /
                    (2.0L * n * n * (2.0L * n - 1.0L));
            sum += term;
            if (std::fabs(term) <= 1e-19L * std::fabs(sum))
                return kEulerGammaL + std::log(ax) + sum;
        }
        return std::numeric_limits<long double>::quiet_NaN();  // honest cap, round 517
    }
    if (ax <= 20.0L)
        return kEulerGammaL + std::log(ax) + sici_series_dd_ld(ax, true);
    return -std::real(e1_cf_cld(std::complex<long double>(0.0L, ax)));
}

// Li2(x) = sum_{k>=1} x^k/k^2, |x| <= 1/2 (direct series; terms fall as x^k).
inline long double dilog_series_ld(long double x) {
    long double term = x, sum = x;  // k = 1
    for (int k = 2; k < 10000; ++k) {
        term *= x * static_cast<long double>(k - 1) * static_cast<long double>(k - 1) /
                (static_cast<long double>(k) * static_cast<long double>(k));
        sum += term;
        if (std::fabs(term) <= 1e-19L * std::fabs(sum)) return sum;
    }
    return std::numeric_limits<long double>::quiet_NaN();  // honest cap, round 517
}

// dilog(x) = real Li2(x): Euler reflection Li2(x) = pi^2/6 - Li2(1-x) - ln x ln(1-x)
// for 1/2 < x < 1; inversion Li2(x) = -Li2(1/x) - pi^2/6 - (1/2)ln^2(-x) (real part
// for x > 1: pi^2/3 - Li2(1/x) - (1/2)ln^2 x); Li2(x) = (1/2)Li2(x^2) - Li2(-x)
// for -1 < x < -1/2. Recursion depth <= 3.
inline long double dilog_ld(long double x) {
    const long double pi2o6 = std::numbers::pi_v<long double> * std::numbers::pi_v<long double> / 6.0L;
    if (std::isnan(x)) return x;  // NaN fell through to the x < -1 branch and recursed forever (round 476 fix)
    if (x == 0.0L) return 0.0L;
    if (x == 1.0L) return pi2o6;
    if (x == -1.0L) return -pi2o6 / 2.0L;
    if (std::fabs(x) <= 0.5L) return dilog_series_ld(x);
    if (x > 0.5L && x < 1.0L)
        return pi2o6 - dilog_series_ld(1.0L - x) - std::log(x) * std::log(1.0L - x);
    if (x > 1.0L)
        return 2.0L * pi2o6 - dilog_ld(1.0L / x) - 0.5L * std::log(x) * std::log(x);
    if (x > -1.0L)  // -1 < x < -1/2
        return 0.5L * dilog_ld(x * x) - dilog_ld(-x);
    // x < -1: inversion (all real, -x > 0)
    return -dilog_ld(1.0L / x) - pi2o6 - 0.5L * std::log(-x) * std::log(-x);
}


// Complex dilogarithm Li2(z), principal branch (cut [1,+inf); real
// z > 1 is the limit from below, Im = -pi*ln z, the mpmath
// convention; Re matches dilog_ld). Direct series for |z| <= 1/2;
// otherwise Taylor stepping of y' = -Log(1-z)/z along the ray from
// the seed z0 = z/(2|z|) to z (the ray meets the cut only for real
// z > 1, handled above), step <= 0.4*min(|z0|,|1-z0|), order 48.
// Coefficients: (z0+t) G(t) = -Log(1-z0-t) with G = sum g_k t^k gives
// z0 g_0 = -Log(1-z0), z0 g_k + g_{k-1} = 1/(k (1-z0)^k) for k >= 1,
// and the increment is sum_k g_k h^(k+1)/(k+1). Round 491.
inline std::complex<long double> cdilog_series_cld(std::complex<long double> z) {
    std::complex<long double> term = z, sum = z;
    for (int k = 2; k < 10000; ++k) {
        const long double r = static_cast<long double>(k - 1) / static_cast<long double>(k);
        term *= z * (r * r);
        sum += term;
        if (std::abs(term) <= std::abs(sum) * 1e-21L) return sum;
    }
    const long double nan = std::numeric_limits<long double>::quiet_NaN();
    return {nan, nan};  // honest cap, round 517
}
inline std::complex<long double> cdilog_cld(std::complex<long double> z) {
    using CL = std::complex<long double>;
    if (std::isnan(z.real()) || std::isnan(z.imag())) return z;
    if (z == CL(0.0L, 0.0L)) return CL(0.0L, 0.0L);
    if (z.imag() == 0.0L) {
        const long double x = z.real();
        return CL(dilog_ld(x), x > 1.0L ? -std::numbers::pi_v<long double> * std::log(x) : 0.0L);
    }
    const long double az = std::abs(z);
    if (az <= 0.5L) return cdilog_series_cld(z);
    // Round 964: Euler reflection near z = 1.  Taylor stepping to a
    // target within ~1e-8 of the branch point accumulated an absolute
    // error ~1e-19, which is a large relative error in the small
    // component (Im Li2(1 + 1e-12 i) was off by 1.2e-9 relative,
    // 1 + 1e-15 i by 2.8e-7).  Li2(z) = pi^2/6 - Li2(1-z)
    // - Log z Log(1-z) holds on this disk (Re z >= 1/2 keeps both
    // principal logs off their cuts; the real cut z > 1 is handled
    // above), and every term's small component is formed without
    // cancellation, so the reflection is accurate componentwise.
    if (std::abs(CL(1.0L, 0.0L) - z) <= 0.5L) {
        const long double pi = std::numbers::pi_v<long double>;
        return CL(pi * pi / 6.0L, 0.0L) - cdilog_series_cld(CL(1.0L, 0.0L) - z) -
               std::log(z) * std::log(CL(1.0L, 0.0L) - z);
    }
    CL z0 = z * (0.5L / az);
    CL y = cdilog_series_cld(z0);
    constexpr int kOrder = 48;
    // Round 514 (speed): real stopping criterion.  Legitimate stepping
    // reaches z in O(log |1-z|) steps (each step shrinks the distance
    // to the singularity geometrically); the old 100000 guard only
    // ever fired when the target was the singularity itself or the
    // step underflowed, burning seconds to produce a discarded NaN.
    // Cap at 10000 (still covers |1-z| down to ~1e-1900) and return
    // an honest NaN on no progress instead of spinning.
    const long double nan = std::numeric_limits<long double>::quiet_NaN();
    for (int guard = 0; z0 != z; ++guard) {
        if (guard >= 10000) return CL(nan, nan);
        const CL delta = z - z0;
        const long double radius = std::min(std::abs(z0), std::abs(CL(1.0L, 0.0L) - z0));
        if (!(radius > 0.0L)) return CL(nan, nan);
        const long double stepMax = 0.4L * radius;
        const CL h = std::abs(delta) <= stepMax ? delta : delta * (stepMax / std::abs(delta));
        if (z0 + h == z0) return CL(nan, nan);  // step underflowed
        CL g[kOrder];
        const CL inv = CL(1.0L, 0.0L) / (CL(1.0L, 0.0L) - z0);
        CL pw = inv;  // (1-z0)^-k
        g[0] = -std::log(CL(1.0L, 0.0L) - z0) / z0;
        for (int k = 1; k < kOrder; ++k) {
            g[k] = (pw / static_cast<long double>(k) - g[k - 1]) / z0;
            pw *= inv;
        }
        CL inc = g[kOrder - 1] / static_cast<long double>(kOrder);
        for (int k = kOrder - 2; k >= 0; --k)
            inc = inc * h + g[k] / static_cast<long double>(k + 1);
        y += inc * h;
        z0 += h;
    }
    return y;
}

// Coefficients of the Bernoulli series of Cl2, c_n = (-1)^{n+1} B_{2n} /
// (2 (2n)! n (2n+1)), n = 1..40, precomputed with mpmath at 50 digits
// (round 86, item 9 part 9). All positive: the series does not cancel.
// B_{2n} as an exact ratio would overflow the 64-bit mantissa of long double
// for large n; the combined coefficient fits with room to spare (~1e-2 to ~1e-68).
inline constexpr long double kClausenC[40] = {
    0.0138888888888888888889L, 0.0000694444444444444444444L,
    7.87351977828168304359e-7L, 1.14822163433274544386e-8L,
    1.89788699889709990720e-10L, 3.38730137095352127234e-12L,
    6.37263644318318039658e-14L, 1.24620599129506723045e-15L,
    2.51054446089995455092e-17L, 5.17825880609062350724e-19L,
    1.08873573683008488443e-20L, 2.32574411430208722345e-22L,
    5.03519521314738956082e-24L, 1.10264992943812153330e-25L,
    2.43865855090073447345e-27L, 5.44014267885625231559e-29L,
    1.22283401312173521165e-30L, 2.76726346896795058422e-32L,
    6.30009059183201394874e-34L, 1.44208683884184752107e-35L,
    3.31709399915954280435e-37L, 7.66391355792065788743e-39L,
    1.77787147338306578734e-40L, 4.13960589823413734493e-42L,
    9.67155703608110179257e-44L, 2.26671870167661237052e-45L,
    5.32795631132825397223e-47L, 1.25572483895643357410e-48L,
    2.96700054224709418809e-50L, 7.02678731760074248613e-52L,
    1.66780748469887735063e-53L, 3.96666103531166455651e-55L,
    9.45235329837059225430e-57L, 2.25652912781391917525e-58L,
    5.39613519368364319143e-60L, 1.29248085066731758172e-61L,
    3.10046443543809097394e-63L, 7.44827465712387874812e-65L,
    1.79175477177615494171e-66L, 4.31584184163292362223e-68L
};

// Cl2(x) = sum_{k>=1} sin(kx)/k^2, 2pi-periodic and odd. For |x| <= pi:
// Cl2(x) = x(1 - ln|x|) + sum_{n>=1} c_n x^{2n+1}.
// Terms ~ (x/2pi)^{2n}/n^2: at |x| = pi they fall as 4^-n; with n = 40 the tail
// is ~1e-28 (prototype checked against mpmath.clsin at 50 digits) and the
// error becomes long-double rounding (~1e-19). Before (n = 20,
// B_{2n} as ratios) the tail left ~5e-16 -- that was the floor of int(x*tan(x),1)
// in precise mode (the antiderivative evaluates Cl2(pi) at F(0)).
// Round 950: exact argument reduction of ax > 0 modulo 2pi, returning
// r in [-pi, pi]. The plain fmod(x, 2*pi_ld) reduction inherits the
// long-double rounding of pi amplified by the quotient x/(2pi):
// clausen(1e12) was off by 7e-9, clausen(1e16) by 9e-5 and
// clausen(1e20) by 0.4 -- a silent wrong answer, since Cl2 is
// bounded by ~1.02 and its derivative is O(1) away from 0 mod 2pi.
// Here pi is recomputed to as many bits as the exponent of ax
// demands (Machin: pi = 16 atan(1/5) - 4 atan(1/239), fixed-point
// big integers, 66 guard bits) and ax*2^S mod round(2pi*2^S) is
// taken exactly, with S = E + 90 for ax ~ 2^E, so the rounding of
// the divisor costs under 2^-90 in r at any magnitude up to the
// long-double range. Only used for |x| > 50, where the fmod error
// (~|x| * 2^-64) starts to matter; below that fmod is exact enough
// and the outputs stay byte-identical to earlier rounds.
namespace clausen_detail {
using Big = std::vector<std::uint32_t>;  // little-endian, trimmed
inline void trim(Big &a) {
    while (!a.empty() && a.back() == 0) a.pop_back();
}
inline int cmp(const Big &a, const Big &b) {
    if (a.size() != b.size()) return a.size() < b.size() ? -1 : 1;
    for (std::size_t i = a.size(); i-- > 0;)
        if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    return 0;
}
inline Big add(Big a, const Big &b) {
    if (a.size() < b.size()) a.resize(b.size(), 0);
    std::uint64_t carry = 0;
    for (std::size_t i = 0; i < a.size(); ++i) {
        const std::uint64_t cur = carry + a[i] + (i < b.size() ? b[i] : 0);
        a[i] = static_cast<std::uint32_t>(cur);
        carry = cur >> 32;
    }
    if (carry) a.push_back(static_cast<std::uint32_t>(carry));
    return a;
}
inline Big sub(Big a, const Big &b) {  // requires a >= b
    std::int64_t borrow = 0;
    for (std::size_t i = 0; i < a.size(); ++i) {
        const std::int64_t cur = static_cast<std::int64_t>(a[i]) - borrow -
                                 (i < b.size() ? static_cast<std::int64_t>(b[i]) : 0);
        a[i] = static_cast<std::uint32_t>(cur);
        borrow = cur < 0 ? 1 : 0;
    }
    trim(a);
    return a;
}
inline void divSmall(Big &a, std::uint32_t d) {
    std::uint64_t rem = 0;
    for (std::size_t i = a.size(); i-- > 0;) {
        const std::uint64_t cur = (rem << 32) | a[i];
        a[i] = static_cast<std::uint32_t>(cur / d);
        rem = cur % d;
    }
    trim(a);
}
inline void mulSmall(Big &a, std::uint32_t m) {
    std::uint64_t carry = 0;
    for (auto &limb : a) {
        const std::uint64_t cur = carry + static_cast<std::uint64_t>(limb) * m;
        limb = static_cast<std::uint32_t>(cur);
        carry = cur >> 32;
    }
    if (carry) a.push_back(static_cast<std::uint32_t>(carry));
}
inline void shl(Big &a, int bits) {
    if (a.empty() || bits <= 0) return;
    const int words = bits / 32, rem = bits % 32;
    if (rem) {
        std::uint32_t carry = 0;
        for (auto &limb : a) {
            const std::uint32_t next = limb >> (32 - rem);
            limb = (limb << rem) | carry;
            carry = next;
        }
        if (carry) a.push_back(carry);
    }
    if (words) a.insert(a.begin(), static_cast<std::size_t>(words), 0);
}
inline void shr(Big &a, int bits) {
    const int words = bits / 32, rem = bits % 32;
    if (words >= static_cast<int>(a.size())) { a.clear(); return; }
    if (words) a.erase(a.begin(), a.begin() + words);
    if (rem) {
        std::uint32_t carry = 0;
        for (std::size_t i = a.size(); i-- > 0;) {
            const std::uint32_t next = a[i] << (32 - rem);
            a[i] = (a[i] >> rem) | carry;
            carry = next;
        }
    }
    trim(a);
}
inline bool bit(const Big &a, int i) {
    const std::size_t w = static_cast<std::size_t>(i) / 32;
    return w < a.size() && ((a[w] >> (i % 32)) & 1u);
}
inline int bitLen(const Big &a) {
    if (a.empty()) return 0;
    return static_cast<int>(a.size() - 1) * 32 +
           (32 - std::countl_zero(a.back()));
}
// arctan(1/q) * 2^scale, floored; total truncation a few thousand
// ulps at most (one per series term), absorbed by the guard bits.
inline Big atanInv(int q, int scale) {
    Big term{1};
    shl(term, scale);
    divSmall(term, static_cast<std::uint32_t>(q));
    Big pos, neg;
    for (int n = 0; !term.empty(); ++n) {
        Big contrib = term;
        divSmall(contrib, static_cast<std::uint32_t>(2 * n + 1));
        if (n % 2 == 0) pos = add(std::move(pos), contrib);
        else neg = add(std::move(neg), contrib);
        divSmall(term, static_cast<std::uint32_t>(q * q));
    }
    return sub(std::move(pos), neg);
}
inline Big piScaled(int scale) {  // pi * 2^scale (Machin)
    Big a = atanInv(5, scale);
    mulSmall(a, 16);
    Big b = atanInv(239, scale);
    mulSmall(b, 4);
    return sub(std::move(a), b);
}
inline long double reduce2pi(long double ax) {  // ax > 0, finite
    int E = 0;
    const long double f = std::frexp(ax, &E);  // ax = f * 2^E
    // M = f * 2^64, an exact integer in [2^63, 2^64).
    const long double m = f * 18446744073709551616.0L;
    const std::uint64_t hi =
        static_cast<std::uint64_t>(m / 4294967296.0L);
    const std::uint64_t lo = static_cast<std::uint64_t>(
        m - static_cast<long double>(hi) * 4294967296.0L);
    const std::uint64_t M = (hi << 32) | lo;
    int S = E + 90;
    if (S < 160) S = 160;
    // D = round(2pi * 2^S), from pi at scale S + 66 (guard bits).
    Big D = piScaled(S + 66);
    const bool roundUp = bit(D, 64);
    shr(D, 65);
    if (roundUp) D = add(std::move(D), Big{1});
    // X = ax * 2^S = M << (E - 64 + S), exact.
    Big X{static_cast<std::uint32_t>(M),
          static_cast<std::uint32_t>(M >> 32)};
    trim(X);
    shl(X, E - 64 + S);
    Big rem;
    for (int i = bitLen(X) - 1; i >= 0; --i) {
        shl(rem, 1);
        if (bit(X, i)) {
            if (rem.empty()) rem.push_back(0);
            rem[0] |= 1u;
        }
        if (cmp(rem, D) >= 0) rem = sub(std::move(rem), D);
    }
    Big half = D;
    shr(half, 1);
    bool neg = false;
    if (cmp(rem, half) > 0) {  // centre into [-pi, pi]
        rem = sub(std::move(D), rem);
        neg = true;
    }
    // r = rem / 2^S: keep the top 64 bits (error under pi * 2^-63).
    const int L = bitLen(rem);
    if (L == 0) return 0.0L;
    const int drop = L > 64 ? L - 64 : 0;
    Big top = rem;
    shr(top, drop);
    std::uint64_t t = top[0];
    if (top.size() > 1) t |= static_cast<std::uint64_t>(top[1]) << 32;
    const long double r =
        std::ldexp(static_cast<long double>(t), drop - S);
    return neg ? -r : r;
}
}  // namespace clausen_detail

inline long double clausen_ld(long double x) {
    if (x == 0.0L) return 0.0L;
    const long double pi = std::numbers::pi_v<long double>;
    long double r;
    if (std::fabs(x) > 50.0L && std::isfinite(x)) {
        // Round 950: exact reduction (see clausen_detail above);
        // Cl2 is odd, so reduce |x| and restore the sign.
        r = clausen_detail::reduce2pi(std::fabs(x));
        if (x < 0.0L) r = -r;
    } else {
        r = std::fmod(x, 2.0L * pi);
        if (r > pi) r -= 2.0L * pi;
        else if (r < -pi) r += 2.0L * pi;
    }
    if (r == 0.0L) return 0.0L;
    long double sum = r * (1.0L - std::log(std::fabs(r)));
    long double xpow = r * r * r;  // r^(2n+1), n = 1
    for (int n = 1; n <= 40; ++n) {
        sum += kClausenC[n - 1] * xpow;
        xpow *= r * r;
    }
    return sum;
}

// erfc(z) via Laplace's continued fraction (A&S 7.1.14), valid for
// |arg z| < 3pi/4: sqrt(pi) e^{z^2} erfc(z) =
// 1/(z + (1/2)/(z + 1/(z + (3/2)/(z + 2/(z + ...))))), Lentz algorithm.
// Fresnel: C(x) + iS(x) = (1+i)/2 erf((1-i) sqrt(pi) x/2), so the argument
// falls at arg z = -pi/4 and the fraction converges in a few dozen terms for
// |x| > 2.5 (checked against mpmath at ~1e-19; at 0.5 it still converges, but
// needs ~1400 terms -- there the series below is faster).
inline std::complex<long double> erfc_laplace_cld(std::complex<long double> z) {
    const long double tiny = 1e-30L;
    std::complex<long double> c = 1.0L / tiny;
    std::complex<long double> d = 1.0L / z;
    std::complex<long double> h = d;
    for (int i = 1; i <= 3000; ++i) {
        const long double a = 0.5L * static_cast<long double>(i);
        d = 1.0L / (a * d + z);
        c = z + a / c;
        if (c == std::complex<long double>(0.0L, 0.0L)) c = tiny;
        const std::complex<long double> del = c * d;
        h *= del;
        if (std::abs(del - 1.0L) < 1e-19L)
            return std::exp(-z * z) / std::sqrt(std::numbers::pi_v<long double>) * h;
    }
    return {std::numeric_limits<long double>::quiet_NaN(),
            std::numeric_limits<long double>::quiet_NaN()};
}

// Fresnel integrals C(x) = int_0^x cos(pi t^2/2) dt and
// S(x) = int_0^x sin(pi t^2/2) dt (odd; C/S -> +-1/2 as x -> +-inf).
// Series up to |x| <= 2.5 (peak terms ~600, error ~1e-16); above that, the
// Laplace continued fraction above (the series would lose digits to
// cancellation: peak terms ~1e8 at x = 4).
inline void fresnelCS_ld(long double x, long double &C, long double &S) {
    if (x == 0.0L) { C = 0.0L; S = 0.0L; return; }
    if (!std::isfinite(x)) { C = std::copysign(0.5L, x); S = std::copysign(0.5L, x); return; }
    const long double ax = std::fabs(x);
    long double c, s;
    if (ax <= 2.5L) {
        const long double p2 = std::numbers::pi_v<long double> / 2.0L;
        const long double x4 = ax * ax * ax * ax;
        // C: term_n/term_{n-1} = -(pi/2)^2 x^4 (4n-3)/((2n-1)(2n)(4n+1))
        long double tc = ax, sc = ax;
        bool convC = false;
        for (int n = 1; n < 1000; ++n) {
            tc *= -p2 * p2 * x4 * (4.0L * n - 3.0L) /
                  ((2.0L * n - 1.0L) * (2.0L * n) * (4.0L * n + 1.0L));
            sc += tc;
            if (std::fabs(tc) <= 1e-19L * std::fabs(sc)) { convC = true; break; }
        }
        // S: term_n/term_{n-1} = -(pi/2)^2 x^4 (4n-1)/((2n)(2n+1)(4n+3))
        long double ts = p2 * ax * ax * ax / 3.0L, ss = ts;
        bool convS = false;
        for (int n = 1; n < 1000; ++n) {
            ts *= -p2 * p2 * x4 * (4.0L * n - 1.0L) /
                  ((2.0L * n) * (2.0L * n + 1.0L) * (4.0L * n + 3.0L));
            ss += ts;
            if (std::fabs(ts) <= 1e-19L * std::fabs(ss)) { convS = true; break; }
        }
        if (!convC || !convS) {  // honest cap, round 517
            C = S = std::numeric_limits<long double>::quiet_NaN();
            return;
        }
        c = sc; s = ss;
    } else if (ax >= 50.0L && LDBL_MANT_DIG <= 64) {
        // Round 937: large argument. The continued fraction forms
        // exp(-w*w) with w*w ~ -i*pi*ax^2/2, whose phase a long
        // double cannot hold once ax^2 passes ~2^64 (fresnels(1e10)
        // came back 0.5+3.18e-11, the true deviation is -3.18e-11:
        // right magnitude, wrong sign). Use the auxiliary-function
        // asymptotics C = 1/2 + f sin(theta) - g cos(theta),
        // S = 1/2 - f cos(theta) - g sin(theta), theta = pi*ax^2/2,
        // f = 1/(pi ax) - 3/(pi^3 ax^5) + 105/(pi^5 ax^9) - ...,
        // g = 1/(pi^2 ax^3) - 15/(pi^4 ax^7) + 10395/(pi^6 ax^11) - ...
        // (first omitted term ~1e-18 at ax = 50, falling as ax^-13),
        // with theta reduced exactly: sin/cos(pi*t) only need
        // t = ax^2/2 mod 2, and ax = m*2^(E-64) with integer
        // m < 2^64 (mantissa <= 64 bits), so m*m is exact in
        // unsigned __int128 and t mod 2 is its low bits scaled.
        int E = 0;
        const long double fr = std::frexp(ax, &E);  // ax = fr*2^E, fr in [1/2,1)
        const unsigned __int128 m =
            static_cast<unsigned __int128>(std::ldexp(fr, 64));  // integer < 2^64
        const unsigned __int128 m2 = m * m;                      // exact
        const int sh = 2 * E - 129;  // t = m2 * 2^sh
        long double tmod2 = 0.0L;
        if (sh < 1) {
            const int keep = 1 - sh;  // low bits of m2 that survive mod 2
            const unsigned __int128 low =
                keep >= 128 ? m2 : (m2 & ((static_cast<unsigned __int128>(1) << keep) - 1));
            const unsigned long long lo = static_cast<unsigned long long>(low);
            const unsigned long long hi = static_cast<unsigned long long>(low >> 64);
            tmod2 = std::ldexp(static_cast<long double>(hi), sh + 64) +
                    std::ldexp(static_cast<long double>(lo), sh);
        }  // sh >= 1: t is a multiple of 2, phase is exactly 0 mod 2pi
        const long double theta = std::numbers::pi_v<long double> * tmod2;
        const long double pi = std::numbers::pi_v<long double>;
        const long double u = 1.0L / (pi * ax);
        const long double u2 = u * u, u4 = u2 * u2;
        const long double p2u4 = pi * pi * u4;  // 1/(pi^2 ax^4)
        const long double f = u * (1.0L - 3.0L * p2u4 + 105.0L * p2u4 * p2u4);
        const long double g = pi * u * u2 * (1.0L - 15.0L * p2u4 + 10395.0L * p2u4 * p2u4);
        const long double sn = std::sin(theta), cs = std::cos(theta);
        c = 0.5L + f * sn - g * cs;
        s = 0.5L - f * cs - g * sn;
    } else {
        const std::complex<long double> w =
            std::complex<long double>(1.0L, -1.0L) * std::sqrt(std::numbers::pi_v<long double>) * ax / 2.0L;
        const std::complex<long double> CS =
            std::complex<long double>(0.5L, 0.5L) * (1.0L - erfc_laplace_cld(w));
        c = CS.real(); s = CS.imag();
    }
    if (x < 0.0L) { c = -c; s = -s; }
    C = c; S = s;
}

inline long double fresnelC_ld(long double x) {
    long double C, S;
    fresnelCS_ld(x, C, S);
    return C;
}

inline long double fresnelS_ld(long double x) {
    long double C, S;
    fresnelCS_ld(x, C, S);
    return S;
}


// ---- Front 5, part 6: special functions (long double kernels) ----
// Numeric coverage widening: gamma/lgamma/digamma/trigamma, beta and
// the regularized incomplete gamma/beta, Riemann zeta, polylog, and
// Bessel J/Y/I/K (the last via the C++ standard library's long double
// cyl_bessel_* / cyl_neumann, verified against mpmath in test_r429.py;
// zero external dependencies either way). Dispatch and domain checks
// live in parser.hpp; the kernels below assume their documented domain.

// digamma psi(x), x not a non-positive integer: reflection for x < 1/2,
// recurrence up to x >= 16, then the Bernoulli asymptotic series
// psi(x) ~ ln x - 1/(2x) - sum B_{2k} / (2k x^{2k}) (k = 1..8; at
// x = 16 the first omitted term is ~1e-22).
inline long double digamma_ld(long double x) {
    const long double pi = std::numbers::pi_v<long double>;
    // Reflection through tan(pi*d), d = x - round(x) (exact), not
    // tan(pi*x): the rounding of pi is amplified by the quotient
    // near a pole and for large |x| (round 952: digamma(-1+1e-9)
    // was off by 4e-11 relative, digamma(-1e9-1/2) by 5e-12).
    if (x < 0.5L) return digamma_ld(1.0L - x) -
                          pi / std::tan(pi * (x - std::round(x)));
    long double acc = 0;
    while (x < 16.0L) { acc -= 1.0L / x; x += 1.0L; }
    const long double inv = 1.0L / x, inv2 = inv * inv;
    // B2..B16 over 2k: 1/12, -1/120, 1/252, -1/240, 1/132, -691/32760,
    // 1/12, -3617/8160 -- with the overall minus sign folded in below.
    long double s = inv2 * (1.0L / 12 + inv2 * (-1.0L / 120 + inv2 * (1.0L / 252 +
                    inv2 * (-1.0L / 240 + inv2 * (1.0L / 132 + inv2 * (-691.0L / 32760 +
                    inv2 * (1.0L / 12 + inv2 * (-3617.0L / 8160))))))));
    return acc + std::log(x) - inv / 2 - s;
}

// trigamma psi'(x), same domain: reflection psi'(x) + psi'(1-x) =
// pi^2/sin^2(pi x), recurrence psi'(x) = psi'(x+1) + 1/x^2, asymptotic
// 1/x + 1/(2x^2) + sum B_{2k} / x^{2k+1} (k = 1..8).
inline long double trigamma_ld(long double x) {
    const long double pi = std::numbers::pi_v<long double>;
    if (x < 0.5L) {
        // sin^2(pi*x) = sin^2(pi*d), d = x - round(x) exact; same
        // argument-reduction fix as digamma_ld (round 952).
        const long double sn = std::sin(pi * (x - std::round(x)));
        return pi * pi / (sn * sn) - trigamma_ld(1.0L - x);
    }
    long double acc = 0;
    while (x < 16.0L) { acc += 1.0L / (x * x); x += 1.0L; }
    const long double inv = 1.0L / x, inv2 = inv * inv;
    long double s = inv * inv2 * (1.0L / 6 + inv2 * (-1.0L / 30 + inv2 * (1.0L / 42 +
                    inv2 * (-1.0L / 30 + inv2 * (5.0L / 66 + inv2 * (-691.0L / 2730 +
                    inv2 * (7.0L / 6 + inv2 * (-3617.0L / 510))))))));
    return acc + inv + inv2 / 2 + s;
}

// Bessel J/Y for giant argument (round 1058): the standard
// library's cyl_bessel_j/cyl_neumann forms the phase
// z - (nu/2 + 1/4)pi in long double, so the phase error grows
// like z * eps_ld -- envelope error 2.4e-14 at z = 1e6, 2% at
// 1e18, wrong sign and magnitude at 1e100. Hankel's asymptotic
// expansion instead, when z >= 1e5 and nu^2 <= z (nu >= 0):
//   J ~ sqrt(2/(pi z)) (P cos w - Q sin w),
//   Y ~ sqrt(2/(pi z)) (P sin w + Q cos w),
//   w = z - (nu/2 + 1/4) pi,
//   P = sum_k (-1)^k a_{2k} / z^{2k},
//   Q = sum_k (-1)^k a_{2k+1} / z^{2k+1},
//   a_0 = 1, a_k = a_{k-1} (4 nu^2 - (2k-1)^2) / (8k).
// Under nu^2 <= z the terms obey |a_k / z^k| <= 1/(2^k k!), so
// they decay superexponentially and truncating below 1e-21 is
// far past long double precision. cos/sin(w) come from
// cos/sin(z) and cos/sin((nu/2+1/4)pi) separately: sinl/cosl
// reduce a giant z exactly (Payne-Hanek), which forming w
// first would destroy. Round 1107: the same phase rounding
// already costs up to 2.2e-14 relative at moderate z for
// nu < 20 (bessely(0, 1000), besselj(1, 1000)), the region
// the standard library still served; Hankel's series there
// truncates below 1e-20 relative (largest term ~10 as
// nu -> 20 at z = 50, <= 1 for nu <= 10), so the gate also
// covers z >= 50 with |nu| < 20 (callers pass |nu|). Outside both gates the
// standard library path is unchanged.
inline long double cyl_bessel_j_ld(long double nu, long double z);
inline long double cyl_neumann_ld(long double nu, long double z);
inline long double bessel_jy_hankel_ld(int kind, long double nu,
                                       long double z) {
    const long double pi = std::numbers::pi_v<long double>;
    const long double mu = 4.0L * nu * nu;
    long double P = 1.0L, Q = 0.0L, term = 1.0L;  // term = a_k / z^k
    for (int k = 1; k <= 60; ++k) {
        const long double odd = 2.0L * k - 1.0L;
        term *= (mu - odd * odd) / (8.0L * k * z);
        if (k % 2 == 0) P += ((k / 2) % 2 ? -term : term);
        else Q += (((k - 1) / 2) % 2 ? -term : term);
        if (std::fabs(term) < 1e-21L) break;
    }
    const long double c = (nu / 2.0L + 0.25L) * pi;
    const long double sz = std::sin(z), cz = std::cos(z);
    const long double sc = std::sin(c), cc = std::cos(c);
    const long double cosw = cz * cc + sz * sc;  // cos(z - c)
    const long double sinw = sz * cc - cz * sc;  // sin(z - c)
    const long double amp = std::sqrt(2.0L / (pi * z));
    return amp * (kind == 0 ? P * cosw - Q * sinw
                            : P * sinw + Q * cosw);
}
// Bessel J/Y/I of large order (round 1074): the standard
// library silently breaks for nu in the hundreds with z > nu
// -- cyl_bessel_j(1000, 2000) returned -2.08e84 for the true
// 0.01336, cyl_neumann(1000, 2000) -5.32e83 for -0.01375,
// cyl_bessel_j(500, 1500) 1.84e13 for 0.02121 -- and
// cyl_bessel_i(1000, 500) was off by 1.1e-14 relative.  For
// nu >= 20 the values come from the order recurrences instead,
// which are stable in the right direction: Y is dominant, so
// it recurs forward from the fractional base orders f, f+1
// (f = nu - floor(nu) < 1; base from Hankel above for z >= 50,
// where its terms fall below 1e-21 by k ~ 25 at nu <= 2, else
// the standard library, accurate at nu < 2).  J and I are
// minimal, so they come from Miller's backward recurrence
// started above max(nu, z) + 60 + 40*cbrt(max(nu, z)) (the
// cbrt buffer is the Airy turning-point width: the Y/K
// contamination of the arbitrary start decays like
// exp(-(4/3)(buffer/z^(1/3))^(3/2))), rescaled by powers of
// two on the way down and normalized by the Wronskians
// J_{nu+1} Y_nu - J_nu Y_{nu+1} = 2/(pi z) and
// I_{nu+1} K_nu + I_nu K_{nu+1} = 1/z, with Y from the forward
// recurrence and K from the standard library (accurate to
// ~1e-17 relative in this region, round-1074 probe).  The
// Hankel gate above still covers z >= 1e5 with nu^2 <= z, so
// Miller's descent is at most ~1e6 steps (nu <= 1000 in scope);
// I only recurs for z <= 20000, past which I_nu overflows long
// double for every nu <= 1000 and the library's inf is honest.
// Y's forward pair is likewise rescaled by powers of two, so
// an overflowing Y_{nu+1} cannot poison a finite Y_nu (and a
// truly overflowing Y_nu still returns inf).
struct BesselPairLd { long double v0, v1; int e; };  // v * 2^e
inline BesselPairLd bessel_y_pair_ld(long double nu, long double z) {
    const long double n = std::floor(nu), f = nu - n;
    auto base = [&](long double m) {
        return z >= 50.0L ? bessel_jy_hankel_ld(1, m, z)
                          : std::cyl_neumann(m, z);
    };
    long double y0 = base(f), y1 = base(f + 1.0L);
    int e = 0;
    for (long double m = f + 1.0L; m < nu + 1.0L; m += 1.0L) {
        const long double y2 = 2.0L * m / z * y1 - y0;
        y0 = y1; y1 = y2;
        if (std::fabs(y1) > 1e100L) {
            y0 = std::ldexp(y0, -332); y1 = std::ldexp(y1, -332);
            e += 332;
        }
    }
    return {y0, y1, e};  // Y_nu, Y_{nu+1} (scaled by 2^e)
}
inline BesselPairLd bessel_miller_ld(long double nu, long double z,
                                     bool modified) {
    const long double top = std::max(nu, z);
    // Start an integer number of orders above nu so the descent
    // lands exactly on nu+1 and nu.
    long double m = nu + std::ceil(top - nu) + 60.0L +
                    std::ceil(40.0L * std::cbrt(top));
    long double j1 = 0.0L, j0 = 1.0L;  // orders m+1, m (unnormalized)
    long double c0 = 0.0L, c1 = 0.0L;  // captured at nu, nu+1
    int e = 0;
    for (; m >= nu; m -= 1.0L) {
        if (m == nu + 1.0L) c1 = j0;
        if (m == nu) { c0 = j0; break; }
        const long double jm1 = modified ? j1 + 2.0L * m / z * j0
                                         : 2.0L * m / z * j0 - j1;
        j1 = j0; j0 = jm1;
        if (std::fabs(j0) > 1e100L) {
            j0 = std::ldexp(j0, -332); j1 = std::ldexp(j1, -332);
            c1 = std::ldexp(c1, -332); e += 332;
        }
    }
    return {c0, c1, e};
}
inline long double cyl_bessel_j_ld(long double nu, long double z) {
    if ((z >= 1e5L && nu * nu <= z) || (z >= 50.0L && nu > -20.0L && nu < 20.0L))
        return bessel_jy_hankel_ld(0, nu, z);
    if (nu >= 20.0L && z > 0.0L) {
        const BesselPairLd y = bessel_y_pair_ld(nu, z);
        const BesselPairLd j = bessel_miller_ld(nu, z, false);
        const long double pi = std::numbers::pi_v<long double>;
        const long double w = j.v1 * y.v0 - j.v0 * y.v1;
        // Miller's own 2^j.e cancels in the Wronskian ratio;
        // only Y's scale survives.
        return std::ldexp(2.0L / (pi * z) * j.v0 / w, -y.e);
    }
    return std::cyl_bessel_j(nu, z);
}
inline long double cyl_neumann_ld(long double nu, long double z) {
    if ((z >= 1e5L && nu * nu <= z) || (z >= 50.0L && nu > -20.0L && nu < 20.0L))
        return bessel_jy_hankel_ld(1, nu, z);
    if (nu >= 20.0L && z > 0.0L) {
        const BesselPairLd y = bessel_y_pair_ld(nu, z);
        return std::ldexp(y.v0, y.e);
    }
    return std::cyl_neumann(nu, z);
}
inline long double cyl_bessel_i_ld(long double nu, long double z) {
    if (nu >= 20.0L && z > 0.0L && z <= 20000.0L) {
        const long double k0 = std::cyl_bessel_k(nu, z);
        const long double k1 = std::cyl_bessel_k(nu + 1.0L, z);
        if (std::isfinite(k0) && std::isfinite(k1) && k0 > 0.0L) {
            const BesselPairLd i = bessel_miller_ld(nu, z, true);
            int ek = 0;
            const long double ks = std::frexp(k0, &ek);
            const long double w = i.v1 * ks +
                                  i.v0 * std::ldexp(k1, -ek);
            // Miller's own 2^i.e cancels likewise; only K's scale
            // survives.
            return std::ldexp(i.v0 / (z * w), -ek);
        }
    }
    return std::cyl_bessel_i(nu, z);
}

// Round 1095: sin(nu*pi)/cos(nu*pi) for the negative-order Bessel
// reflection below, exact at integer and half-integer nu. The
// direct std::sin(nu*pi) leaves ~1e-20 at nu = 5.5 instead of 0,
// and the reflection multiplies it by Y_nu(z)/K_nu(z), which are
// enormous at small z: bessely(-5.5,0.001) read 11.517 instead of
// -2.43e-21 and besseli(-5,0.001) read -0.00831 instead of
// 2.60e-19. Reduce to the fractional part first (argument in
// [0,pi), shifted near the half-integer so the small quantity is
// a sine of a small angle, never a cosine near pi/2).
inline long double sinPi_ld(long double nu) {
    const long double pi = std::numbers::pi_v<long double>;
    const long double n = std::floor(nu);
    const long double f = nu - n;
    long double s;
    if (f == 0.0L) s = 0.0L;
    else if (f == 0.5L) s = 1.0L;
    else if (f < 0.5L) s = std::sin(f * pi);
    else s = std::sin((1.0L - f) * pi);
    return std::fmod(n, 2.0L) == 0.0L ? s : -s;
}
inline long double cosPi_ld(long double nu) {
    const long double pi = std::numbers::pi_v<long double>;
    const long double n = std::floor(nu);
    const long double f = nu - n;
    long double c;
    if (f == 0.0L) c = 1.0L;
    else if (f == 0.5L) c = 0.0L;
    else if (f > 0.25L && f < 0.75L) c = -std::sin((f - 0.5L) * pi);
    else if (f < 0.5L) c = std::cos(f * pi);
    else c = -std::cos((1.0L - f) * pi);
    return std::fmod(n, 2.0L) == 0.0L ? c : -c;
}

// Bessel J/Y/I/K of real order nu at real z (kind 0/1/2/3), via
// the standard library's long double cyl_bessel_*/cyl_neumann
// (round 594, shared by the symbolic SBessel node; the numeric
// parser path keeps its own copy with CLI errors). Domain: J/I
// need z >= 0, Y/K need z > 0, |nu| <= 1000; outside it NaN,
// never a silent complex part. Negative order via
// J_-nu = cos(nu pi) J_nu - sin(nu pi) Y_nu,
// Y_-nu = sin(nu pi) J_nu + cos(nu pi) Y_nu,
// I_-nu = I_nu + (2/pi) sin(nu pi) K_nu, K_-nu = K_nu (nu = |order|).
inline long double bessel_ld(int kind, long double nu0, long double z) {
    const long double nan = std::numeric_limits<long double>::quiet_NaN();
    if (!std::isfinite(nu0) || !std::isfinite(z) ||
        std::fabs(nu0) > 1000.0L)
        return nan;
    if ((kind == 0 || kind == 2) && z < 0.0L) return nan;
    if ((kind == 1 || kind == 3) && !(z > 0.0L)) return nan;
    const long double nu = std::fabs(nu0);
    const long double pi = std::numbers::pi_v<long double>;
    long double r;
    if (kind == 0) {
        r = cyl_bessel_j_ld(nu, z);
        if (nu0 < 0.0L && z > 0.0L)
            r = cosPi_ld(nu) * r -
                sinPi_ld(nu) * cyl_neumann_ld(nu, z);
        else if (nu0 < 0.0L)  // z = 0, as in the numeric parser path
            r = nu == std::floor(nu)
                    ? 0.0L
                    : std::copysign(
                          std::numeric_limits<long double>::infinity(),
                          std::tgamma(1.0L - nu));
    } else if (kind == 1) {
        r = cyl_neumann_ld(nu, z);
        if (nu0 < 0.0L)
            r = sinPi_ld(nu) * cyl_bessel_j_ld(nu, z) +
                cosPi_ld(nu) * r;
    } else if (kind == 2) {
        r = cyl_bessel_i_ld(nu, z);
        if (nu0 < 0.0L && z > 0.0L)
            r += (2.0L / pi) * sinPi_ld(nu) *
                 std::cyl_bessel_k(nu, z);
        else if (nu0 < 0.0L)
            r = nu == std::floor(nu)
                    ? 0.0L
                    : std::copysign(
                          std::numeric_limits<long double>::infinity(),
                          std::tgamma(1.0L - nu));
    } else {
        r = std::cyl_bessel_k(nu, z);
    }
    return r;
}

// Confluent hypergeometric 1F1(a;b;z) = M(a;b;z), real a/b/z
// (round 596, shared by the symbolic SHyp1F1 node). Entire in z;
// b a non-positive integer is a pole (NaN) unless the series
// terminates first (a = -n with n < 1-b). Direct series with the
// Kummer transform M(a;b;z) = e^z M(b-a;b;-z) for z < -1, which
// keeps the summed argument positive; terms run until they fall
// below 1e-19 of the partial sum past the term peak, with an
// honest NaN cap instead of a silently truncated sum.
// Round 958: the series can cancel catastrophically when both
// signs carry huge terms -- hyp1f1(-100,2,50) returned 1.86e28
// for 8760691.82, hyp1f1(-50,3,100) the wrong sign, and the
// Kummer path hyp1f1(100,50,-20) was off by 3%.  When the
// smaller of the positive/negative term peaks exceeds 100x the
// sum (or the sum is non-finite with both peaks huge), the
// series is redone in the 1024-bit floating point of round 954
// (defined below; forward-declared here).  The Kummer factor
// e^z also under/overflows against the series for z << -1
// (hyp1f1(0.5,1.5,-100000) returned NaN for 0.00280249...):
// that product is then formed in 1024-bit too.  Cases under
// the threshold keep the plain sum bit-identical.
static long double hyp1f1SeriesBFLD(long double a, long double b,
                                    long double z, bool& ok);
static long double hyp1f1KummerBFLD(long double a, long double b,
                                    long double z, bool& ok);
inline long double hyp1f1_series_ld(long double a, long double b,
                                    long double z) {
    const long double nan =
        std::numeric_limits<long double>::quiet_NaN();
    long double term = 1.0L, sum = 1.0L;
    long double peakPos = 1.0L, peakNeg = 0.0L;
    auto finish = [&]() -> long double {
        const long double both = std::min(peakPos, peakNeg);
        if (both > 100.0L * fabsl(sum) ||
            (!std::isfinite(sum) && both > 1e4900L)) {
            bool ok = false;
            const long double r = hyp1f1SeriesBFLD(a, b, z, ok);
            return ok ? r : nan;  // honest cap, never partial
        }
        return sum;
    };
    for (long k = 0; k < 100000; ++k) {
        if (a + k == 0.0L) return finish();  // terminating polynomial
        if (b + k == 0.0L) return nan;  // pole in b
        term *= (a + k) / (b + k) * z / (k + 1.0L);
        sum += term;
        if (term > 0.0L) peakPos = std::max(peakPos, term);
        else if (term < 0.0L) peakNeg = std::max(peakNeg, -term);
        if (!std::isfinite(sum)) return finish();
        if (k > fabsl(z) + fabsl(a) + 10.0L &&
            fabsl(term) < 1e-19L * fabsl(sum))
            return finish();
    }
    return nan;  // honest cap
}
// Round 1082: M(a;b;-x) for very large x.  The Kummer path
// sums M(b-a;b;+x), whose series needs O(x) terms, so past
// x ~ 300000 both the plain cap (100000) and the 1024-bit cap
// (300000) give up and hyp1f1(1,2,-1e6) returned NaN for 1e-6
// (after ~2 s of doomed summation).  For x >= 250000 use the
// two-term asymptotic expansion (DLMF 13.7.1)
//   M(a;b;-x) ~ Gamma(b)/Gamma(b-a) x^-a A
//             + Gamma(b)/Gamma(a) e^-x x^(a-b) cos(pi(a-b)) B,
//   A = sum (a)_k (1+a-b)_k / (k! x^k),
//   B = sum (b-a)_k (1-a)_k / (k! (-x)^k),
// each series summed while its terms decrease, stopping once
// a term falls below 1e-21 of the peak (the first omitted
// term then bounds the truncation error at long-double
// level; a 300-case random grid over a, b in [-1000, 1000]
// and x in [250000, 1e12] against mpmath stayed under
// 2e-23 relative wherever the guards below passed).
// Guards, outside which ok=false and the old path runs
// untouched: neither sum may cancel against its peak by
// more than 100x, and a non-terminating series must reach
// the tolerance before its terms grow again past the peak.  A series that
// terminates (A when b-a is a positive integer, B when b-a
// is a non-positive integer or a a positive integer) is
// summed exactly under the same peak guard.  The two terms
// are combined in log form, so a term that over/underflows
// long double on its own still contributes correctly against
// the other; 1/Gamma at a non-positive integer zeroes its
// term.  Caller excludes a a non-positive integer (direct
// polynomial) and b a non-positive integer (pole).
static long double hyp1f1AsympLD(long double a, long double b,
                                 long double x, bool& ok) {
    ok = false;
    auto gammaSign = [](long double t) {
        if (t > 0) return 1.0L;
        return std::fmod(std::floor(-t), 2.0L) == 0 ? -1.0L : 1.0L;
    };
    auto nonposInt = [](long double t) {
        return t <= 0 && t == std::floor(t);
    };
    // Asymptotic (or terminating) series
    //   sum (p)_k (q)_k / (k! (sx)^k),  sx = +/- x.
    auto series = [&](long double p, long double q, long double sx,
                      long double& sum, long double& peakOut) {
        const bool terminating = nonposInt(p) || nonposInt(q);
        long double term = 1.0L;
        sum = 1.0L;
        long double peak = 1.0L;
        for (long k = 1; k < 100000; ++k) {
            const long double prev = fabsl(term);
            const long double peakPrev = peak;
            term *= (p + k - 1) * (q + k - 1) / (k * sx);
            sum += term;
            peak = std::max(peak, fabsl(term));
            if (term == 0.0L) break;  // terminating, exact
            if (fabsl(term) <= 1e-21L * peak) break;
            // Growth is allowed up to the term peak (large
            // parameters make the first ratios exceed 1 even
            // at x = 250000, e.g. a = -999.5, b = 2, and the
            // expansion still truncates at ~1e-25 relative
            // there); growth again after the peak, before the
            // tolerance, means the optimal truncation error
            // is not negligible -- bail to the old path.
            if (!terminating && fabsl(term) > prev && prev < peakPrev) {
                peakOut = peak;
                return false;
            }
            if (!std::isfinite(sum)) {
                peakOut = peak;
                return false;
            }
        }
        peakOut = peak;
        return std::isfinite(sum) && peak <= 100.0L * fabsl(sum);
    };
    // ln|Gamma(t)|, by reflection for t < 0 so a near-pole
    // argument keeps full relative accuracy: lgamma(-1+1e-9)
    // directly cost 1.6e-11 relative in the result, while
    // sin(pi t) with t reduced modulo 1 (exact in long
    // double) is accurate.  t a non-positive integer is a
    // pole; callers exclude it.
    auto logGammaAbs = [](long double t) {
        if (t >= 0) return std::lgamma(t);
        const long double r = t - std::round(t);
        const long double pi = std::numbers::pi_v<long double>;
        return std::log(pi) - std::log(fabsl(std::sin(pi * r))) -
               std::lgamma(1.0L - t);
    };
    long double A = 0, B = 0, peakA = 1, peakB = 1;
    if (!series(a, 1.0L + a - b, x, A, peakA)) return 0.0L;
    const bool bOk = series(b - a, 1.0L - a, -x, B, peakB);
    const long double lnx = std::log(x);
    // Log magnitudes and signs of the two terms; -inf marks a
    // term zeroed by a 1/Gamma pole factor.
    const long double negInf =
        -std::numeric_limits<long double>::infinity();
    long double log1 = negInf, sign1 = 1.0L;
    if (!nonposInt(b - a)) {
        log1 = logGammaAbs(b) - logGammaAbs(b - a) - a * lnx +
               std::log(fabsl(A));
        sign1 = gammaSign(b) * gammaSign(b - a) * (A < 0 ? -1.0L : 1.0L);
    }
    long double log2 = negInf, sign2 = 1.0L;
    const long double cs = std::cos(std::numbers::pi_v<long double> *
                                    (a - b));
    if (!bOk) {
        // The B series cancelled against its peak (e.g.
        // a = -999.5, b = 2: B terms alternate around 1), but
        // at x >= 250000 the exponential term is usually far
        // below the algebraic one anyway: bound |B| by the
        // term cap times its peak and drop the term only
        // when even that bound is negligible against term 1
        // (or below the long-double range).  Otherwise bail.
        if (nonposInt(a) || cs == 0.0L) {
            // Term 2 is zero regardless of B.
        } else {
            const long double log2Bound =
                -x + logGammaAbs(b) - logGammaAbs(a) +
                (a - b) * lnx + std::log(peakB) + std::log(100000.0L);
            if (!(log2Bound < log1 - 60.0L || log2Bound < -12000.0L))
                return 0.0L;
        }
    } else if (!nonposInt(a) && cs != 0.0L) {
        log2 = -x + logGammaAbs(b) - logGammaAbs(a) +
               (a - b) * lnx + std::log(fabsl(B)) +
               std::log(fabsl(cs));
        sign2 = gammaSign(b) * gammaSign(a) * (B < 0 ? -1.0L : 1.0L) *
                (cs < 0 ? -1.0L : 1.0L);
    }
    const long double L = std::max(log1, log2);
    ok = true;
    if (L == negInf) return 0.0L;
    if (L < -12000.0L) return 0.0L;  // below the long-double range
    const long double s = sign1 * std::exp(log1 - L) +
                          sign2 * std::exp(log2 - L);
    return s * std::exp(L);  // inf only past the long-double range
}
inline long double hyp1f1_ld(long double a, long double b,
                             long double z) {
    const long double nan =
        std::numeric_limits<long double>::quiet_NaN();
    if (!std::isfinite(a) || !std::isfinite(b) ||
        !std::isfinite(z) || fabsl(a) > 1000.0L ||
        fabsl(b) > 1000.0L)
        return nan;
    if (z <= -250000.0L && !(a <= 0.0L && a == floorl(a)) &&
        !(b <= 0.0L && b == floorl(b))) {
        // Round 1082: asymptotic expansion, above; outside its
        // guards the Kummer path below runs untouched.
        bool ok = false;
        const long double r = hyp1f1AsympLD(a, b, -z, ok);
        if (ok) return r;
    }
    if (z < -1.0L && !(a <= 0.0L && a == floorl(a))) {
        const long double s = hyp1f1_series_ld(b - a, b, -z);
        const long double ez = std::exp(z);
        const long double r = ez * s;
        if (s != 0.0L && (ez == 0.0L || !std::isfinite(s) ||
                          std::isnan(r))) {
            // e^z underflows (or the series overflows) while the
            // product is moderate: form it in 1024-bit (round 958).
            bool ok = false;
            const long double r = hyp1f1KummerBFLD(a, b, z, ok);
            return ok ? r : nan;
        }
        return r;
    }
    return hyp1f1_series_ld(a, b, z);
}


// Round 1050: large-shape regularized incomplete gamma/beta by
// adaptive Simpson quadrature in the standardized variable
// u = (t - mean)/sd.  The series/CF kernels below need O(sqrt(a))
// terms near x = a (honest NaN cap from round 517: gammap(1e9,1e9)
// refused) and their exp(lgamma(...)) prefactor cancels
// catastrophically for huge shapes (betainc(1e12,1e12,0.5) read
// 0.500000313965182 for exactly 1/2, betainc(2,1e100,2e-100) read
// 5.9e-201 for ~0.594).  Here the log density of u is formed with
// the Stirling part cancelled analytically: with
// D(t) = lgamma(t) - (t-1/2) log t + t (Stirling series for
// t >= 100, exact lgamma below), the gamma log density is
// -D(a) + (a-1) log1p(u/sqrt(a)) - sqrt(a) u and the beta one is
// C + (a-1) log1p(alpha u) + (b-1) log1p(-beta u) with
// C = -D(a) - D(b) + D(a+b) - log1p(1/(a+b))/2,
// alpha = sd/mean, beta = sd/(1-mean).  When alpha|u| (resp.
// |u|/sqrt(a)) is small those two terms are each ~m|u| with
// m = sqrt(ab/(a+b+1)) and cancel, so a Taylor series in u with
// stably formed coefficients is used there instead.  The smaller
// tail is integrated directly, so tail relative accuracy holds.
inline long double stirlingD_ld(long double t) {
    // Round 1105: series from t >= 50 (with the t^-9 term the
    // first omitted term is ~4e-22 there), not 100: below 100 the
    // exact form carried ulp(lgamma(t)) ~ 1e-17 of absolute error
    // into D, which is an O(1) exponent in every grouped
    // prefactor that uses it.
    if (t >= 50.0L) {
        const long double pi = std::numbers::pi_v<long double>;
        const long double t2 = t * t;
        return 0.5L * std::log(2.0L * pi) + 1.0L / (12.0L * t) -
               1.0L / (360.0L * t2 * t) + 1.0L / (1260.0L * t2 * t2 * t) -
               1.0L / (1680.0L * t2 * t2 * t2 * t) +
               1.0L / (1188.0L * t2 * t2 * t2 * t2 * t);
    }
    return std::lgamma(t) - (t - 0.5L) * std::log(t) + t;
}

// log1p(d) - d, by series for small |d| so a grouped prefactor
// a*(log1p(d) - d) near d = 0 does not cancel (round 1105; the
// same series the statistics pdfs already used inline).
inline long double log1pMinus_ld(long double d) {
    if (std::fabs(d) < 0.05L) {
        long double term = 0.5L;
        // To i = 24, not 12: the first omitted term d^13/13 at
        // |d| ~ 0.045 is ~1e-18, and the caller multiplies by
        // a ~ 500, which put gammap(500, 500-sqrt(500)) off by
        // 6e-16 relative (measured round 1105).
        for (int i = 24; i >= 2; --i) term = 1.0L / i - d * term;
        return -d * d * term;
    }
    return std::log1p(d) - d;
}

// Round 1105: log of the regularized-gamma prefactor
// exp(-x + a log x - lgamma(a)), grouped for a >= 50 with
// D = stirlingD_ld: a*(log1p(d) - d) + log(a)/2 - D(a),
// d = (x-a)/a.  Ungrouped, the terms are ~a log a and cancel to
// O(log a), losing ~1e-14 relative at a ~ 1e4 (gammaq(5000,5000)
// was off by 4.0e-15, gammap(9999,4999.5) by 9.0e-15) -- the
// betainc prefactor got this grouping in round 1097, the gamma
// one did not.  For d < -1/2 (x far below a) log1p(d) would
// amplify the rounding of d against 1+d, so the log-ratio form
// -x + a log(x/a) + a + log(a)/2 - D(a) is used there instead.
inline long double gammaLogPrefactor_ld(long double a, long double x) {
    if (a >= 50.0L) {
        const long double d = (x - a) / a;
        if (d < -0.5L)
            return -x + a * (std::log(x) - std::log(a)) + a +
                   0.5L * std::log(a) - stirlingD_ld(a);
        return a * log1pMinus_ld(d) + 0.5L * std::log(a) -
               stirlingD_ld(a);
    }
    return -x + a * std::log(x) - std::lgamma(a);
}

// Round 1056: log B(a,b) for a,b > 0 with the Stirling part grouped,
// so a giant argument no longer cancels in lgamma(a)+lgamma(b)
// -lgamma(a+b) (beta(1e100,2) read 1 for ~1e-200, beta(1e12,3) had
// relative error 1.2e-6).  With D(t) = stirlingD_ld(t),
// log B = (a-1/2) log(a/s) + (b-1/2) log(b/s) - log(s)/2
//         + D(a) + D(b) - D(s),  s = a+b,
// and log(a/s) = -log1p(b/a) stays accurate when b << a (the product
// is ~-b, formed without cancellation); symmetric in a,b.  Caller
// uses it when max(a,b) >= 100, where D switches to its Stirling
// series; below that D is exact lgamma and the grouping is still
// exact algebra.  s overflowing to inf means B underflows to 0.
inline long double betaLog_ld(long double a, long double b) {
    const long double s = a + b;
    if (!std::isfinite(s))
        return -std::numeric_limits<long double>::infinity();
    return -(a - 0.5L) * std::log1p(b / a) -
           (b - 0.5L) * std::log1p(a / b) - 0.5L * std::log(s) +
           stirlingD_ld(a) + stirlingD_ld(b) - stirlingD_ld(s);
}

// Adaptive Simpson on [lo,hi] for f = exp(logf), absolute error
// target eps (scaled by the caller to the expected integral, so
// tiny tails keep relative accuracy).  NaN on non-finite density
// or exhausted depth: an honest refusal, never a partial value.
template <typename LogF>
inline long double adaptiveSimpsonExp_ld(LogF logf, long double lo,
                                         long double hi, long double eps) {
    const long double nan = std::numeric_limits<long double>::quiet_NaN();
    auto f = [&](long double u) -> long double {
        const long double lf = logf(u);
        if (std::isnan(lf)) return nan;
        if (lf == -std::numeric_limits<long double>::infinity()) return 0.0L;
        return std::exp(lf);  // +inf propagates to the NaN check below
    };
    std::function<long double(long double, long double, long double,
                              long double, long double, long double, int)>
        rec = [&](long double a, long double b, long double fa,
                  long double fm, long double fb, long double e,
                  int depth) -> long double {
        const long double m = 0.5L * (a + b);
        const long double lm = 0.5L * (a + m), rm = 0.5L * (m + b);
        const long double flm = f(lm), frm = f(rm);
        if (!std::isfinite(flm) || !std::isfinite(frm)) return nan;
        const long double whole = (b - a) / 6.0L * (fa + 4.0L * fm + fb);
        const long double left = (m - a) / 6.0L * (fa + 4.0L * flm + fm);
        const long double right = (b - m) / 6.0L * (fm + 4.0L * frm + fb);
        const long double delta = left + right - whole;
        if (std::fabs(delta) <= 15.0L * e)
            return left + right + delta / 15.0L;
        if (depth <= 0) return nan;  // honest cap
        const long double l = rec(a, m, fa, flm, fm, 0.5L * e, depth - 1);
        if (std::isnan(l)) return nan;
        const long double r = rec(m, b, fm, frm, fb, 0.5L * e, depth - 1);
        if (std::isnan(r)) return nan;
        return l + r;
    };
    const long double mid = 0.5L * (lo + hi);
    const long double flo = f(lo), fmid = f(mid), fhi = f(hi);
    if (!std::isfinite(flo) || !std::isfinite(fmid) ||
        !std::isfinite(fhi))
        return nan;
    const long double r = rec(lo, hi, flo, fmid, fhi, eps, 60);
    if (std::isnan(r)) return nan;
    if (r < 0.0L) return r > -1e-15L ? 0.0L : nan;
    if (r > 1.0L) return r < 1.0L + 1e-15L ? 1.0L : nan;
    return r;
}

// Lower-tail integral of exp(logf) up to z <= 0 (mass below -40 is
// under e^-600 for log-concave standardized densities, and loBound
// is the support edge when that is nearer).  Round 1070: a beta far
// shape under 1 is not log-concave and its standardized tail decays
// only like exp(-sqrt(shape)*|u|), so mass below -40 was 2.9e-8 at
// shape 0.1 (betainc(0.1,20000,1e-4) read high by that much, and
// the far tail betainc(0.1,20000,0.001) read 4.8e-12 for 1.4e-11).
// When the density at the truncation point is not yet negligible,
// extend left in doubling chunks until it is (log f <= log f(z) - 80) or the
// support edge is reached; log-concave callers never enter the loop.
// Round 1072: the Simpson eps used to carry an absolute 1e-25
// floor, which stopped the recursion far too early on tiny tails
// (betainc(1000,20000,mu/2) read 2.7e-87 for 6.9e-89, a factor 40;
// betainc(10,20000,mu/1000) was off by 4.7%).  eps is now
// width * fz * relEps, the same form the extension chunks below
// already used: the recursion halves eps per level while the
// mass sits in a sliver at the endpoint, so an eps scaled to
// the tail estimate alone (est * relEps) lands below the
// density's own rounding noise -- about ulp(|lf|) relative,
// relEps never under that -- in every leaf that carries mass,
// and the criterion is unreachable (depth-cap NaN where the
// floored eps at least answered, betainc(1000,100000,mu/2)).
template <typename LogF>
inline long double lowerTailIntegral_ld(LogF logf, long double z,
                                        long double loBound) {
    const long double nan = std::numeric_limits<long double>::quiet_NaN();
    const long double lf = logf(z);
    if (std::isnan(lf)) return nan;
    const long double fz = std::exp(lf);
    if (fz == 0.0L) return 0.0L;  // tail below long double range
    long double lo;
    if (z <= -40.0L) lo = z - 80.0L / std::fabs(z);
    else lo = -40.0L;
    // Round 1111: the truncation above assumes a Gaussian slope
    // ~|z| at the endpoint, but a beta with one small shape has
    // standardized slope ~sqrt(small shape) ~ 1 however far z sits
    // (betainc(19999,1,0.99) read 1.70e-88 for 5.11e-88, and the
    // extension below never entered because log f(z) ~ -200 was
    // already under its absolute -70 cutoff).  Widen lo to 80
    // e-folds at the actual endpoint slope, estimated from one
    // extra logf probe; the extension criterion is likewise
    // relative to log f(z) now, not absolute.
    {
        const long double h = 1.0L / std::max(1.0L, std::fabs(z));
        if (z - h > loBound) {
            const long double lfh = logf(z - h);
            if (std::isfinite(lfh) && lf > lfh) {
                const long double loSlope =
                    z - 80.0L * h / (lf - lfh);
                if (loSlope < lo) lo = loSlope;
            }
        }
    }
    if (lo < loBound) lo = loBound;
    if (!(lo < z)) return 0.0L;
    long double total = adaptiveSimpsonExp_ld(
        logf, lo, z,
        (z - lo) * fz * std::max(1e-17L, std::fabs(lf) * 4e-19L));
    if (std::isnan(total)) return total;
    long double hi = lo, step = 40.0L;
    for (int i = 0; i < 200 && hi > loBound; ++i) {
        const long double lhi = logf(hi);
        if (std::isnan(lhi)) return nan;
        if (lhi <= lf - 80.0L) break;  // round 1111: relative
        const long double loChunk =
            hi - step > loBound ? hi - step : loBound;
        const long double chunk = adaptiveSimpsonExp_ld(
            logf, loChunk, hi,
            std::exp(lhi) * (hi - loChunk) *
                std::max(1e-17L, std::fabs(lhi) * 4e-19L));
        if (std::isnan(chunk)) return chunk;
        total += chunk;
        hi = loChunk;
        step *= 2.0L;
    }
    return total > 1.0L && total < 1.0L + 1e-15L ? 1.0L : total;
}

inline long double gammaLogDensityU_ld(long double a, long double u) {
    const long double sa = std::sqrt(a);
    const long double delta = u / sa;
    const long double c = -stirlingD_ld(a);
    if (std::fabs(delta) <= 0.5L) {
        // (a-1) log1p(delta) - sqrt(a) u, combined so the
        // +-sqrt(a) u pieces cancel analytically:
        //   sum_{k>=2} (-1)^(k+1) u^k/(k a^((k-2)/2)) - log1p(delta)
        long double sum = c - delta;
        long double powU = u * u, denom = 1.0L, powD = delta * delta;
        for (int k = 2; k < 400; ++k) {
            const long double main =
                ((k % 2 == 1) ? 1.0L : -1.0L) * powU /
                (static_cast<long double>(k) * denom);
            const long double corr =
                ((k % 2 == 0) ? 1.0L : -1.0L) * powD /
                static_cast<long double>(k);
            sum += main + corr;
            if (k >= 8 && std::fabs(main) + std::fabs(corr) < 1e-22L)
                break;
            powU *= u;
            denom *= sa;
            powD *= delta;
        }
        return sum;
    }
    if (delta <= -1.0L)
        return -std::numeric_limits<long double>::infinity();
    return c + (a - 1.0L) * std::log1p(delta) - sa * u;
}

// P(a,x) (upper=false) or Q(a,x) for a >= 1e4, x > 0 finite.
inline long double regGammaLarge_ld(long double a, long double x,
                                    bool upper) {
    const long double sa = std::sqrt(a);
    const long double z = (x - a) / sa;
    auto logf = [&](long double u) { return gammaLogDensityU_ld(a, u); };
    if (z <= 0.0L) {
        const long double p = lowerTailIntegral_ld(logf, z, -sa);
        return upper ? 1.0L - p : p;
    }
    const long double lf = logf(z);
    if (std::isnan(lf))
        return std::numeric_limits<long double>::quiet_NaN();
    const long double fz = std::exp(lf);
    if (fz == 0.0L) return upper ? 0.0L : 1.0L;
    const long double hi = z > 40.0L ? z + 80.0L / z : 40.0L;
    // eps scaled as in lowerTailIntegral_ld (round 1072).
    const long double q = adaptiveSimpsonExp_ld(
        logf, z, hi,
        (hi - z) * fz * std::max(1e-17L, std::fabs(lf) * 4e-19L));
    return upper ? q : 1.0L - q;
}

struct BetaUParams {
    long double a, b, s, mu, sigma, alpha, beta, m, c;
};
inline BetaUParams betaUParams_ld(long double a, long double b) {
    BetaUParams p;
    p.a = a; p.b = b; p.s = a + b;
    p.mu = a / p.s;
    // sigma from mu*(b/s), not mu*(1-mu): for a >> b the latter
    // cancels (mu rounds toward 1) and sigma loses digits.
    p.sigma = std::sqrt(p.mu * (b / p.s) / (p.s + 1.0L));
    p.alpha = std::sqrt(b / (a * (p.s + 1.0L)));   // sigma/mu
    p.beta = std::sqrt(a / (b * (p.s + 1.0L)));    // sigma/(1-mu)
    p.m = std::sqrt(a * b / (p.s + 1.0L));         // a*alpha = b*beta
    p.c = -stirlingD_ld(a) - stirlingD_ld(b) + stirlingD_ld(p.s) -
          0.5L * std::log1p(1.0L / p.s);
    return p;
}
inline long double betaLogDensityU_ld(const BetaUParams& p, long double u) {
    const long double mx = std::max(p.alpha, p.beta);
    if (std::fabs(u) * mx <= 0.5L) {
        // Taylor series: c_1 = beta - alpha and, for k >= 2,
        // c_k = [(-1)^(k+1) alpha^(k-1)(m-alpha)
        //        - beta^(k-1)(m-beta)] / k, all stably formed.
        long double sum = p.c;
        long double powA = 1.0L, powB = 1.0L, powU = 1.0L;
        for (int k = 1; k < 400; ++k) {
            if (k > 1) { powA *= p.alpha; powB *= p.beta; }
            powU *= u;
            const long double ck =
                k == 1 ? (p.beta - p.alpha)
                       : (((k % 2 == 1) ? powA * (p.m - p.alpha)
                                        : -powA * (p.m - p.alpha)) -
                          powB * (p.m - p.beta)) /
                             static_cast<long double>(k);
            const long double term = ck * powU;
            sum += term;
            if (k >= 8 && std::fabs(term) < 1e-22L) break;
        }
        return sum;
    }
    if (p.alpha * u <= -1.0L || p.beta * u >= 1.0L)
        return -std::numeric_limits<long double>::infinity();
    return p.c + (p.a - 1.0L) * std::log1p(p.alpha * u) +
           (p.b - 1.0L) * std::log1p(-p.beta * u);
}

// I_x(a,b) for a+b >= 2e4 and x <= mean (the caller swaps sides
// otherwise).  a < 2 is shifted up twice via
// I_x(a,b) = I_x(a+1,b) + x^a (1-x)^b/(a B(a,b)), whose term is
// (1-x) (x/mu)/m * f_u(z) in the standardized density, so the
// density at the support edge never has to be integrated through
// its singularity.  Round 1070: the (1-x) factor was missing, a
// relative error of about x in the tail (betainc(1,20000,4e-5)
// off by 3.7e-5 relative, binomcdf(0,20000,4e-5) by 4.5e-5, and
// the round-1068 candidate binomcdf(0,1000000,1e-9) by 1e-12
// absolute).  In the direct branch of the term density,
// log1p(alpha*z) is also replaced by the exact log(x/mu)
// (1 + alpha*z = x/mu cancels when x << mu).
inline long double regBetaLargeDirect_ld(long double a, long double b,
                                         long double x, long double z) {
    if (a < 2.0L) {
        // mu is tiny here, so the shifted z below is stable from x.
        const BetaUParams p2 = betaUParams_ld(a + 2.0L, b);
        long double total = regBetaLargeDirect_ld(
            a + 2.0L, b, x, (x - p2.mu) / p2.sigma);
        if (std::isnan(total)) return total;
        for (long double aa : {a, a + 1.0L}) {
            const BetaUParams p = betaUParams_ld(aa, b);
            const long double z = (x - p.mu) / p.sigma;
            const long double mx = std::max(p.alpha, p.beta);
            const long double logDensity =
                std::fabs(z) * mx <= 0.5L
                    ? betaLogDensityU_ld(p, z)
                    : p.c + (aa - 1.0L) * std::log(x / p.mu) +
                          (b - 1.0L) * std::log1p(-p.beta * z);
            const long double logTerm = std::log(x / p.mu) -
                                        std::log(p.m) +
                                        std::log1p(-x) + logDensity;
            total += std::exp(logTerm);
        }
        return total > 1.0L && total < 1.0L + 1e-15L ? 1.0L : total;
    }
    const BetaUParams p = betaUParams_ld(a, b);
    // Round 1072: when r = x/mu is small, the u nodes sit against
    // the support edge -1/alpha and 1 + alpha*u (= x_node/mu)
    // cancels to a few ulps, a relative density error of about
    // (a-1)*1e-19/r (betainc(3,20000,1e-12) off by 3.6e-11,
    // betainc(2,20000,mu*1e-9) by 1.1e-10).  Integrate instead in
    // the edge variable w = u + 1/alpha over [0, x/sigma], where
    // 1 + alpha*u = alpha*w exactly and
    // 1 - beta*u = (s/b) * (1 - (m/s)*w), neither cancelling.
    // The threshold keeps that error under ~5e-18 outside; inside,
    // the density is monotone (r <= 1/2 is below the mode) and
    // Simpson eps scales with the endpoint density times width.
    const long double r = x / p.mu;
    const long double rMax =
        std::min(0.5L, std::max(0.01L, (a - 1.0L) * 0.02L));
    const long double wMax = x / p.sigma;
    // wMax <= a keeps ig ~ r/m under the Simpson helper's <= 1
    // clamp; outside it the u quadrature is already accurate.
    if (r <= rMax && wMax <= a) {
        const long double logSB = std::log1p(a / b);  // log(s/b)
        auto logfw = [&](long double w) -> long double {
            if (w <= 0.0L)
                return -std::numeric_limits<long double>::infinity();
            return p.c + (a - 1.0L) * std::log(p.alpha * w) +
                   (b - 1.0L) * (logSB +
                                 std::log1p(-(p.m / p.s) * w));
        };
        const long double lf = logfw(wMax);
        if (std::isnan(lf))
            return std::numeric_limits<long double>::quiet_NaN();
        const long double fz = std::exp(lf);
        if (fz == 0.0L) return 0.0L;  // tail below long double range
        // Integrate the scaled density g(w) = exp(logfw(w) - lf),
        // formed as an analytic difference so its values carry no
        // ulp(|lf|) noise: with lf ~ -2000 (a = 100, r = 1e-9) a
        // relative eps under ~1e-15 is unreachable and the direct
        // form recursed to the depth cap (NaN, seconds) where the
        // old floored quadrature at least answered, 7.8x off.
        const long double k = p.m / p.s;
        const long double denomB = 1.0L - k * wMax;  // = (s/b)(1-x)
        auto logg = [&](long double w) -> long double {
            if (w <= 0.0L)
                return -std::numeric_limits<long double>::infinity();
            // log1p forms: plain log(w/wMax) rounds at ulp(1) and
            // (a-1) times that is a ~1e-16 relative noise in g at
            // a = 1000, again an unreachable eps (NaN at the cap).
            return (a - 1.0L) * std::log1p((w - wMax) / wMax) +
                   (b - 1.0L) *
                       std::log1p(k * (wMax - w) / denomB);
        };
        // eps is wMax * 1e-17, not ig * 1e-17: the recursion
        // halves eps per level and the mass sits in a sliver of
        // width wMax/a at the right edge, so by the time it gets
        // there eps has halved ~log2(a) times and lands at
        // ig * 1e-17.  Passing ig * 1e-17 up front made the
        // criterion unreachable for a >= 100 (depth-cap NaN where
        // the old quadrature answered).
        const long double ig = adaptiveSimpsonExp_ld(
            logg, 0.0L, wMax, wMax * 1e-17L);
        if (std::isnan(ig)) return ig;
        return fz * ig;
    }
    // z comes from the caller: when this side was reached by
    // swapping, 1-x may have rounded to 1 (x tiny) and recomputing
    // z from it would move the endpoint by whole sigmas.
    auto logf = [&](long double u) { return betaLogDensityU_ld(p, u); };
    return lowerTailIntegral_ld(logf, z, -p.mu / p.sigma);
}

// Regularized incomplete gamma P(a,x) and Q(a,x) = 1 - P, a > 0,
// x >= 0 (series / Lentz continued fraction, as in the statistics
// kernels of round 424, factored out here for reuse).
inline long double regGammaP_ld(long double a, long double x) {
    if (x <= 0) return 0;
    if (std::isinf(x)) return 1;
    if (a >= 10000.0L) return regGammaLarge_ld(a, x, false);  // round 1050
    if (x < a + 1) {
        long double ap = a, sum = 1 / a, del = sum;
        for (int i = 0; i < 100000; ++i) {
            ap += 1; del *= x / ap; sum += del;
            if (std::fabs(del) < std::fabs(sum) * 1e-19L)
                return sum * std::exp(gammaLogPrefactor_ld(a, x));
        }
        // Round 517 (speed item 4): honest cap.  The series needs
        // O(sqrt(a)) terms near x = a, so a >~ 1e9 exhausts the cap
        // and the truncated sum was silently wrong (P(1e10,1e10)
        // read 0.341 instead of ~0.500004).  NaN, not a value.
        return std::numeric_limits<long double>::quiet_NaN();
    }
    const long double tiny = 1e-290L;
    long double b = x + 1 - a, c = 1 / tiny, d = 1 / b, h = d;
    for (int i = 1; i < 100000; ++i) {
        const long double an = -static_cast<long double>(i) * (i - a);
        b += 2;
        d = an * d + b; if (std::fabs(d) < tiny) d = tiny;
        c = b + an / c; if (std::fabs(c) < tiny) c = tiny;
        d = 1 / d;
        const long double del = d * c;
        h *= del;
        if (std::fabs(del - 1) < 1e-19L)
            return 1 - std::exp(gammaLogPrefactor_ld(a, x)) * h;
    }
    return std::numeric_limits<long double>::quiet_NaN();  // honest cap, round 517
}
inline long double regGammaQ_ld(long double a, long double x) {
    if (x <= 0) return 1;
    if (std::isinf(x)) return 0;
    if (a >= 10000.0L) return regGammaLarge_ld(a, x, true);  // round 1050
    if (x < a + 1) {
        // Round 1068: Q directly, not 1 - P.  For tiny a the P
        // series (sum ~ 1/a times exp(-lgamma(a)) ~ a) carries an
        // absolute error ~1e-17, which became a floor for Q:
        // gammaq(1e-300,1e-300) read 3.3e-17 for 6.9e-298, and
        // gammaincu(1e-300,1e-300) read 3.3e283 for ~690.  With
        // P = exp(-x + a*log(x) - lgamma(a+1)) * S,
        // S = sum_k x^k/(a+1)_k, logP stays accurate as P -> 1
        // and Q = -expm1(logP) keeps the tiny tail.  Terms decay
        // since x < a+1 (cap as in the P series; a < 10000 here).
        // S - 1 accumulated separately: for x below long-double
        // eps, S itself rounds to 1 and log(S) would lose the
        // +x that cancels the -x in logP (gammaq(1e-300,1e-200)
        // read 1e-200 for 4.6e-298 in the first cut of this fix).
        // But logP still cancels O(x) terms (-x against log S) to
        // reach a logP of size Q ~ a*E1(x): when Q << x*1e-19 the
        // long-double ulp of those terms swamps it (second cut:
        // gammaq(1e-300,0.001) read -0, gammaq(1e-300,0.5) read
        // 2.7e-20 for 5.6e-301, and lgamma(a+1) loses its -gamma*a
        // outright once a+1 rounds to 1, an 8e-4 relative error in
        // gammaincu(1e-300,1e-300)).  For tiny a use the expansion
        // in a instead: with L = log(x), T_m = sum_k (-x)^k/(k^m k!)
        // (T_1 with a minus sign), E1 = -gamma - L - T_0,
        // G1 = c1 - T_1 - L*T_0 - L^2/2,
        // G2 = c2 - T_2 - L*T_1 - L^2*T_0/2 - L^3/6,
        // c1 = gamma^2/2 + zeta2/2, c2 = -gamma^3/6 - gamma*zeta2/2
        // - zeta3/3, d2 = gamma^2/2 - zeta2/2:
        // Q = a*E1 + a^2*(G1 + gamma*E1) + a^3*(G2 + gamma*G1
        //     + d2*E1) + O(a^4).
        // Gated to a < 3e-5 and a*|L| < 1e-4 (the expansion
        // parameter is a*L when x is tiny); outside the gate Q is
        // large enough that the logP route's ulp floor is < 1e-13
        // relative.  Verified against mpmath at 50 digits before
        // landing: worst relative error 1.8e-14 inside the gate.
        if (a < 3e-5L) {
            const long double L = std::log(x);
            if (std::fabs(a * L) < 1e-4L) {
                const long double gam = kEulerGammaL;
                const long double z2 = 1.64493406684822643647241516664602519L;
                const long double z3 = 1.20205690315959428539973816151144999L;
                long double t0 = 0, t1 = 0, t2 = 0, tk = 1;
                for (int k = 1; k < 10000; ++k) {
                    tk *= -x / k;
                    t0 += tk / k;
                    t1 -= tk / (static_cast<long double>(k) * k);
                    t2 += tk / (static_cast<long double>(k) * k * k);
                    if (std::fabs(tk) / k < 1e-22L) break;
                }
                const long double e1 = -gam - L - t0;
                const long double c1 = gam * gam / 2 + z2 / 2;
                const long double c2 = -gam * gam * gam / 6 - gam * z2 / 2 - z3 / 3;
                const long double d2 = gam * gam / 2 - z2 / 2;
                const long double g1 = c1 - t1 - L * t0 - L * L / 2;
                const long double g2 = c2 - t2 - L * t1 - L * L * t0 / 2
                    - L * L * L / 6;
                return a * e1 + a * a * (g1 + gam * e1)
                    + a * a * a * (g2 + gam * g1 + d2 * e1);
            }
        }
        long double term = 1, sum1 = 0;
        for (int k = 1; k < 100000; ++k) {
            term *= x / (a + k);
            sum1 += term;
            if (term < (1 + sum1) * 1e-19L) {
                // Round 1105: grouped as in gammaLogPrefactor_ld
                // (s = a+1): logP = s*(log1p(d) - d) - log1p(d)
                // - log(s)/2 - D(s) + log1p(sum1), d = (x-s)/s,
                // with the log-ratio form for d < -1/2.
                long double logP;
                if (a >= 50.0L) {
                    const long double s = a + 1.0L;
                    const long double d = (x - s) / s;
                    if (d < -0.5L)
                        logP = -x + a * (std::log(x) - std::log(s)) -
                               0.5L * std::log(s) + s -
                               stirlingD_ld(s) + std::log1p(sum1);
                    else
                        logP = s * log1pMinus_ld(d) - std::log1p(d) -
                               0.5L * std::log(s) - stirlingD_ld(s) +
                               std::log1p(sum1);
                } else {
                    logP = -x + a * std::log(x) - std::lgamma(a + 1) +
                           std::log1p(sum1);
                }
                return -std::expm1(logP);
            }
        }
        return std::numeric_limits<long double>::quiet_NaN();
    }
    const long double tiny = 1e-290L;
    long double b = x + 1 - a, c = 1 / tiny, d = 1 / b, h = d;
    for (int i = 1; i < 100000; ++i) {
        const long double an = -static_cast<long double>(i) * (i - a);
        b += 2;
        d = an * d + b; if (std::fabs(d) < tiny) d = tiny;
        c = b + an / c; if (std::fabs(c) < tiny) c = tiny;
        d = 1 / d;
        const long double del = d * c;
        h *= del;
        if (std::fabs(del - 1) < 1e-19L)
            return std::exp(gammaLogPrefactor_ld(a, x)) * h;
    }
    return std::numeric_limits<long double>::quiet_NaN();  // honest cap, round 517
}


// Round 1060: log of the unregularized incomplete gammas, for
// when the regularized P/Q underflows long double (reg == 0)
// while P*Gamma(a) is huge or merely representable:
// gammainc(2000,2) read 0 for a value past double overflow
// (the reg==0 shortcut), cgammainc(1e6,2,1) likewise, and
// gammaincu(2000,30000) read 0 for ~1e-4080 in long double.
// Lower: gamma(a,x) = x^a e^-x sum_k x^k/(a)_{k+1}, terms
// decaying once a+k > x (reg underflow means x << a in every
// reachable case).  Upper: Gamma(a,x) = e^-x x^a h with h the
// Lentz continued fraction of regGammaQ_ld (x >> a there).
// Honest NaN past the iteration caps.
inline long double gammaIncLowerLog_ld(long double a, long double x) {
    long double term = 1.0L / a, sum = term;
    for (long long k = 1; k < 50000000LL; ++k) {
        term *= x / (a + static_cast<long double>(k));
        sum += term;
        if (term <= sum * 1e-21L)
            return a * std::log(x) - x + std::log(sum);
    }
    return std::numeric_limits<long double>::quiet_NaN();
}
inline long double gammaIncUpperLog_ld(long double a, long double x) {
    const long double tiny = 1e-290L;
    long double b = x + 1 - a, c = 1 / tiny, d = 1 / b, h = d;
    for (int i = 1; i < 100000; ++i) {
        const long double an = -static_cast<long double>(i) * (i - a);
        b += 2;
        d = an * d + b; if (std::fabs(d) < tiny) d = tiny;
        c = b + an / c; if (std::fabs(c) < tiny) c = tiny;
        d = 1 / d;
        const long double del = d * c;
        h *= del;
        if (std::fabs(del - 1) < 1e-19L)
            return -x + a * std::log(x) + std::log(h);
    }
    return std::numeric_limits<long double>::quiet_NaN();
}
// Round 1060: exp(logmag + i phase) with the magnitude past
// long-double overflow reported as signed infinities per
// component (exp(a log w) formed directly overflowed to
// inf/nan components in cgammainc_i_cld: cgammainc(1e6,2,3)
// read -nan for +inf).  Only used when logmag is huge, so
// the moderate path stays bit-identical.
inline std::complex<long double> expLogPhase_ld(long double logmag,
                                                long double phase) {
    using CL = std::complex<long double>;
    const long double cs = std::cos(phase), sn = std::sin(phase);
    if (logmag > 11356.0L) {
        const long double inf =
            std::numeric_limits<long double>::infinity();
        return CL(cs == 0.0L ? 0.0L : std::copysign(inf, cs),
                  sn == 0.0L ? 0.0L : std::copysign(inf, sn));
    }
    const long double mag = std::exp(logmag);
    return CL(mag * cs, mag * sn);
}
// a * arg(i z) = a * sign(z) * pi/2, reduced exactly when 2a
// is an integer in range (phase error otherwise ~a ulps).
inline long double gammaIncIPhase0_ld(long double a, long double z) {
    const long double pi = std::numbers::pi_v<long double>;
    const long double two_a = 2.0L * a;
    if (two_a == std::floor(two_a) && std::fabs(two_a) < 9.0e18L) {
        const long long m = static_cast<long long>(two_a);
        const long long r = ((m % 8) + 8) % 8;
        return std::copysign(static_cast<long double>(r) * pi / 4.0L, z);
    }
    return a * std::copysign(pi / 2.0L, z);
}

// Lower incomplete gamma gamma(a,z) for real a, z, principal
// branch (z < 0 is the limit from above, arg z = pi, the mpmath
// convention), complex value. z > 0, a > 0 through regGammaP_ld;
// a < 0 (non-integer) by the recurrence
// gamma(a,z) = (gamma(a+1,z) + z^a e^-z)/a; z < 0 by the series
// gamma(a,-t) = e^(i pi a) t^a sum_k t^k/(k! (a+k)), t = -z, whose
// terms are eventually positive (no cancellation for a > 0).
// Poles at a integer <= 0 and z = 0 with a <= 0 are NaN, as is
// a < -100 (lean scope). Round 506.
inline std::complex<long double> cgammainc_cld(long double a, long double z) {
    using CL = std::complex<long double>;
    const long double nan = std::numeric_limits<long double>::quiet_NaN();
    if (std::isnan(a) || std::isnan(z)) return CL(nan, nan);
    if (a <= 0.0L && a == std::floor(a)) return CL(nan, nan);
    if (a < -100.0L) return CL(nan, nan);
    if (z == 0.0L) return a > 0.0L ? CL(0.0L, 0.0L) : CL(nan, nan);
    if (z > 0.0L) {
        if (a < 0.0L)
            return (cgammainc_cld(a + 1.0L, z) +
                    CL(std::exp(a * std::log(z) - z), 0.0L)) / a;
        const long double reg = regGammaP_ld(a, z);
        if (reg == 0.0L)  // round 1060: P underflowed, gamma may not
            return CL(std::exp(gammaIncLowerLog_ld(a, z)), 0.0L);
        return CL(std::exp(std::log(reg) + std::lgamma(a)), 0.0L);
    }
    const long double t = -z;
    long double term = 1.0L / a, sum = term;
    for (int k = 1; k < 300000; ++k) {
        term *= (t / static_cast<long double>(k)) *
                ((a + k - 1.0L) / (a + k));
        sum += term;
        if (k > t && std::fabs(term) <= std::fabs(sum) * 1e-21L) break;
        if (k == 299999) return CL(nan, nan);
    }
    const long double mag = std::exp(a * std::log(t)) * sum;
    // Round 961: for integer or half-integer a the phase
    // e^(i pi a) is exactly +-1 or +-i, so one component is
    // exactly zero; cos/sin(pi*a) instead leaked a spurious
    // component ~1e-17 of the magnitude (a=50, z=-9 read
    // Im = -2.2e32 for a purely real 7.1e49; a=50.5 read
    // Re = -1.1e33 for a purely imaginary value).  Use the
    // exact unit phase there; other a keep the old path.
    const long double two_a = 2.0L * a;
    if (two_a == std::floor(two_a) && std::fabs(two_a) < 9.0e18L) {
        const long long m = static_cast<long long>(two_a);
        switch (static_cast<int>(((m % 4) + 4) % 4)) {
            case 0: return CL(mag, 0.0L);
            case 1: return CL(0.0L, mag);
            case 2: return CL(-mag, 0.0L);
            default: return CL(0.0L, -mag);
        }
    }
    const long double pi = std::numbers::pi_v<long double>;
    return CL(mag * std::cos(pi * a), mag * std::sin(pi * a));
}

// Lower incomplete gamma gamma(a, i*z) for real a, z (round 538):
// the imaginary-argument companion of cgammainc_cld, nodes k=3 (Re)
// and k=4 (Im). Series gamma(a,w) = w^a sum_k (-w)^k/(k!(a+k)),
// w = i*z, for |z| <= 8 (cancellation bounded by ~e^8, harmless in
// long double); for |z| > 8 the Lentz continued fraction for the
// upper gamma Gamma(a,w) (Numerical Recipes gcf, complex w on the
// imaginary axis) and gamma = Gamma(a) - Gamma(a,w), a > 0.
// a < 0 (non-integer) by the same recurrence as cgammainc_cld.
// Poles and a < -100 are NaN. Verified against mpmath (40 digits)
// for a in {1/4,1/2,7/4,11/4}, |z| up to 400, both signs.
inline std::complex<long double> cgammainc_i_cld(long double a,
                                                 long double z) {
    using CL = std::complex<long double>;
    const long double nan = std::numeric_limits<long double>::quiet_NaN();
    if (std::isnan(a) || std::isnan(z)) return CL(nan, nan);
    if (a <= 0.0L && a == std::floor(a)) return CL(nan, nan);
    if (a < -100.0L) return CL(nan, nan);
    if (z == 0.0L) return a > 0.0L ? CL(0.0L, 0.0L) : CL(nan, nan);
    const CL w(0.0L, z);
    if (a < 0.0L)
        return (cgammainc_i_cld(a + 1.0L, z) +
                std::exp(a * std::log(w) - w)) / a;
    if (std::fabs(z) <= 8.0L) {
        CL term(1.0L / a, 0.0L), sum = term;
        for (int k = 1; k < 10000; ++k) {
            term *= (-w / static_cast<long double>(k)) *
                    ((a + k - 1.0L) / (a + k));
            sum += term;
            if (std::abs(term) <= std::abs(sum) * 1e-21L) break;
            if (k == 9999) return CL(nan, nan);
        }
        const long double logmag =
            a * std::log(std::fabs(z)) + std::log(std::abs(sum));
        if (logmag > 11000.0L)  // round 1060, above
            return expLogPhase_ld(
                logmag, gammaIncIPhase0_ld(a, z) + std::arg(sum));
        return std::exp(a * std::log(w)) * sum;
    }
    // Round 960: for a >> |z| the CF route below forms
    // Gamma(a) - Gamma(a,w) with Gamma(a) dwarfing the result
    // (a=50, z=9: 6e62 against 1e46, ~17 digits cancelled;
    // a=200, z=9 read inf for 3e188).  There gamma(a,w) =
    // w^a e^-w * sum_k w^k/(a)_{k+1}, whose terms decay once
    // a+k > |z|; sum it with peak tracking and accept only
    // when the peak term stays within 1e6 of the sum (at most
    // ~6 digits of cancellation in long double).  Outside
    // |z| <= 2a+30 the CF result is dominated by the upper
    // gamma and does not cancel; the guard there turns any
    // residual cancellation into an honest NaN, never garbage.
    const long double t = std::fabs(z);
    if (t <= 2.0L * a + 30.0L && t <= 200000.0L) {
        CL term(1.0L / a, 0.0L), sum = term;
        long double peak = std::abs(term);
        bool done = false;
        for (long long k = 1; k < 4000000LL; ++k) {
            term *= w / (a + static_cast<long double>(k));
            sum += term;
            peak = std::max(peak, std::abs(term));
            if (!std::isfinite(peak)) break;
            if (a + k > 2.0L * t &&
                std::abs(term) <= std::max(std::abs(sum), peak) * 1e-21L) {
                done = true;
                break;
            }
        }
        if (done && peak <= 1e6L * std::abs(sum)) {
            const long double logmag =
                a * std::log(t) + std::log(std::abs(sum));
            if (logmag > 11000.0L)  // round 1060, above
                return expLogPhase_ld(
                    logmag,
                    gammaIncIPhase0_ld(a, z) - z + std::arg(sum));
            return std::exp(a * std::log(w) - w) * sum;
        }
    }
    const long double tiny = 1e-290L;
    CL b = w + (1.0L - a), c(1.0L / tiny, 0.0L), d = 1.0L / b, h = d;
    for (int i = 1; i < 100000; ++i) {
        const long double an = -static_cast<long double>(i) * (i - a);
        b += 2.0L;
        d = an * d + b;
        if (std::abs(d) < tiny) d = CL(tiny, 0.0L);
        c = b + an / c;
        if (std::abs(c) < tiny) c = CL(tiny, 0.0L);
        d = 1.0L / d;
        const CL del = d * c;
        h *= del;
        if (std::abs(del - 1.0L) < 1e-19L) {
            const long double logmag =
                a * std::log(t) + std::log(std::abs(h));
            // Round 1060: magnitude/phase form when either side
            // overflows; comparable magnitudes keep the plain
            // subtraction (inf-inf an honest NaN there).
            const CL upper =
                logmag > 11000.0L
                    ? expLogPhase_ld(logmag, gammaIncIPhase0_ld(a, z) -
                                                 z + std::arg(h))
                    : std::exp(-w + a * std::log(w)) * h;
            const long double lg = std::lgamma(a);
            // Round 1060: when the upper gamma dwarfs Gamma(a)
            // (the usual CF-branch overflow: t > 2a makes
            // a log t exceed lgamma(a) by ~1.7a), gamma is
            // -upper to relative e^-50; forming inf - inf
            // instead read -nan for -inf (a=5000, z=20003).
            if (logmag > 11000.0L && logmag > lg + 50.0L)
                return -upper;
            if (logmag > 11000.0L && lg > logmag + 50.0L)
                return CL(std::exp(lg), -upper.imag());
            const long double ga = std::exp(lg);
            const CL res = CL(ga, 0.0L) - upper;
            // Round 960 guard: if Gamma(a) still dwarfs the
            // difference, the subtraction cancelled away the
            // answer (the M-series above declined); honest NaN.
            if (ga > 1e6L * std::abs(res)) return CL(nan, nan);
            return res;
        }
    }
    return CL(nan, nan);  // honest cap, as in regGammaP_ld
}

// Regularized incomplete beta I_x(a,b), a,b > 0, x in [0,1]
// (continued fraction, as in round 424).  xc = 1-x passed
// separately when the caller knows it without cancellation
// (round 1054: binomial CDF, where x = 1-p and p can be tiny
// against huge shapes -- recovering p from 1-p would move the
// endpoint by whole sigmas), else computed by the wrapper.
inline long double regBetaI2_ld(long double a, long double b, long double x,
                                long double xc) {
    if (x <= 0) return 0;
    if (x >= 1) return 1;
    if (a + b >= 20000.0L) {  // round 1050: quadrature, smaller tail
        const long double s = a + b, mu = a / s, muC = b / s;
        const long double sigma = std::sqrt(mu * muC / (s + 1.0L));
        // z formed on whichever side does not cancel, numerator
        // scaled by s: x-mu = (x*s-a)/s, muC-xc = (b-xc*s)/s.
        // Plain x-mu rounds mu to ulp(1/2) ~ 2.7e-20, which at
        // s = 1e18 swallows a 1/(2s) offset whole sigmas wide
        // (round 1054: binomcdf(5e17,1e18,1/2) read
        // 0.500000000389 for 0.500000000399).
        // Round 1132: fma, so the product does not round before
        // the subtraction -- at s = 1e6 with sigma ~ 3e-6
        // (binomcdf with p -> 1) the product rounding alone moved
        // z by ~1e-14 and the tail by ~1e-13 relative.  Form z
        // from whichever of x/xc is the small side: the large
        // side near 1 is only known to ulp(1) absolute, and
        // s times that swamps the numerator when sigma is tiny
        // (x-form everywhere put binomcdf(2, 1e6, 1e-6) 4.9e-15
        // relative off; the small side is known to full relative
        // precision -- q with its literal residual, or p itself).
        const long double z = x <= 0.5L
                                  ? std::fma(x, s, -a) / (s * sigma)
                                  : -std::fma(xc, s, -b) / (s * sigma);
        if (z <= 0.0L) return regBetaLargeDirect_ld(a, b, x, z);
        return 1.0L - regBetaLargeDirect_ld(b, a, xc, -z);
    }
    auto betacf = [](long double a, long double b, long double x) {
        const long double tiny = 1e-290L;
        const long double qab = a + b, qap = a + 1, qam = a - 1;
        long double c = 1, d = 1 - qab * x / qap;
        if (std::fabs(d) < tiny) d = tiny;
        d = 1 / d;
        long double h = d;
        for (int m = 1; m < 100000; ++m) {
            const int m2 = 2 * m;
            long double aa = static_cast<long double>(m) * (b - m) * x /
                             ((qam + m2) * (a + m2));
            d = 1 + aa * d; if (std::fabs(d) < tiny) d = tiny;
            c = 1 + aa / c; if (std::fabs(c) < tiny) c = tiny;
            d = 1 / d; h *= d * c;
            aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2));
            d = 1 + aa * d; if (std::fabs(d) < tiny) d = tiny;
            c = 1 + aa / c; if (std::fabs(c) < tiny) c = tiny;
            d = 1 / d;
            const long double del = d * c;
            h *= del;
            if (std::fabs(del - 1) < 3e-19L) return h;
        }
        // Honest cap, round 517: truncated CF was silently wrong
        // for huge a = b (I_0.5(1e9,1e9) read 0.500000000629
        // instead of exactly 1/2).
        return std::numeric_limits<long double>::quiet_NaN();
    };
    // log(xc), but log1p(-x) when xc is just the rounded 1-x and
    // x is tiny (the pre-1054 form, kept byte-close for betainc).
    const long double logxc =
        (x < 0.5L && xc == 1.0L - x) ? std::log1p(-x) : std::log(xc);
    // Round 1097: with a large shape (but a+b < 20000, so still the
    // CF path, not the round-1050 quadrature) the lgamma difference
    // cancels values ~1e4-8e4 down to an O(1) exponent and bt loses
    // ~1e-15 relative (betainc(10000,1,0.999) off by 4.2e-15,
    // betainc(1000,1000,0.5) read 0.5000000000000002589).  Group
    // log bt around the mean instead, with D = stirlingD_ld:
    //   log bt = a ln(x/mu) + b ln(xc/muC) + ln(ab/s)/2
    //            - D(a) - D(b) + D(s),  s = a+b, mu = a/s.
    // Each log-ratio uses log1p((x*s-a)/a) via fma when the ratio
    // is near 1 (the fma numerator does not round x*s first), and
    // plain logs when it is far (there log1p would lose the small
    // ratio against the -1).  Below max(a,b) < 100 the original
    // form is kept byte-identical.
    long double bt;
    if (std::max(a, b) >= 100.0L) {
        const long double s = a + b;
        // Round 1132: v > 1/2 goes through the complement --
        // log(v*s/shape) = log1p(-comp) + log(s/shape) -- because
        // v near 1 is only known to ulp(1) ~ 5e-20 absolute while
        // the caller multiplies by the other shape, which can be
        // ~1e4 (binomcdf(9980, 10000, 0.999): b = 9981, xc = p,
        // bt was 3.3e-16 relative off through b*log(xc/muC)
        // alone; comp = q is known to full relative precision).
        auto logRatio = [](long double v, long double shape,
                           long double s, long double comp,
                           long double other) {
            if (v > 0.5L) {
                const long double ratio = other / shape;
                return std::log1p(-comp) +
                       (ratio < 1e18L
                            ? std::log1p(ratio)
                            : std::log(s) - std::log(shape));
            }
            const long double num = std::fma(v, s, -shape);
            if (std::fabs(num) <= 0.5L * shape)
                return std::log1p(num / shape);
            return std::log(v) - std::log(shape) + std::log(s);
        };
        bt = std::exp(a * logRatio(x, a, s, xc, b) +
                      b * logRatio(xc, b, s, x, a) +
                      0.5L * std::log(a * b / s) - stirlingD_ld(a) -
                      stirlingD_ld(b) + stirlingD_ld(s));
    } else {
        bt = std::exp(std::lgamma(a + b) - std::lgamma(a) -
                      std::lgamma(b) + a * std::log(x) + b * logxc);
    }
    if (x < (a + 1) / (a + b + 2)) return bt * betacf(a, b, x) / a;
    return 1 - bt * betacf(b, a, xc) / b;
}
inline long double regBetaI_ld(long double a, long double b, long double x) {
    return regBetaI2_ld(a, b, x, 1.0L - x);
}

// Riemann zeta for real s != 1. For s > 0 (and s = 0 by continuity
// value -1/2) Euler-Maclaurin with N = 32, Bernoulli terms k = 1..8:
// zeta(s) = sum_{n<N} n^-s + N^{1-s}/(s-1) + N^-s/2 +
//           sum B_{2k}/(2k)! (s)_{2k-1} N^{-s-2k+1},
// truncation ~1e-27 there. For s < 0 the functional equation
// zeta(s) = 2^s pi^{s-1} sin(pi s/2) Gamma(1-s) zeta(1-s), evaluated
// in log form for the magnitude so s down to -100 stays in range
// (zeta(-100) ~ 1e77); negative even integers give exact 0.
inline long double zeta_ld(long double s) {
    const long double pi = std::numbers::pi_v<long double>;
    if (s == 0) return -0.5L;
    if (s < 0) {
        if (s == std::floor(s) && std::fmod(s, 2.0L) == 0) return 0;
        const long double sn = std::sin(pi * s / 2);
        const long double lg = s * std::log(2.0L) + (s - 1) * std::log(pi) +
                               std::lgamma(1 - s) + std::log(zeta_ld(1 - s));
        return (sn < 0 ? -1.0L : 1.0L) * std::exp(lg) * std::fabs(sn);
    }
    constexpr long double B[8] = {1.0L/6, -1.0L/30, 1.0L/42, -1.0L/30,
                                  5.0L/66, -691.0L/2730, 7.0L/6, -3617.0L/510};
    const long double N = 32;
    long double sum = 0;
    for (int n = 1; n < 32; ++n) sum += std::pow(static_cast<long double>(n), -s);
    sum += std::pow(N, 1 - s) / (s - 1) + 0.5L * std::pow(N, -s);
    long double rising = s;  // (s)_{2k-1}, built up
    long double fact = 1;    // (2k)!
    for (int k = 1; k <= 8; ++k) {
        if (k > 1) rising *= (s + 2 * k - 3) * (s + 2 * k - 2);
        fact *= (2.0L * k - 1) * (2.0L * k);
        sum += B[k - 1] / fact * rising * std::pow(N, -s - 2.0L * k + 1);
    }
    return sum;
}

// Polylog Li_s(z) for real s and z in [-1,1] (z = 1 needs s > 1).
// |z| <= 1/2: defining series. z in (1/2,1): Jonquiere expansion in
// mu = -ln z, Li_s(z) = Gamma(1-s) mu^{s-1} + sum zeta(s-k) (ln z)^k/k!
// (converges for |ln z| < 2pi); integer s = n >= 1 uses the limit form
// with H_{n-1} - ln mu in place of the k = n-1 term. s near an integer
// n >= 1 (|s-n| < 2e-3, not equal): the two singular terms
// Gamma(1-s) mu^{s-1} and zeta(1+delta) (ln z)^{n-1}/(n-1)! cancel to
// O(1); they are paired analytically (Stieltjes expansion of
// zeta(1+delta) - 1/delta, and Gamma(1-n-delta) via reflection written
// as (1/delta) exp(E) with E = O(delta), so (expm1(E))/delta is exact)
// instead of cancelling ~1/delta terms in long double. z in [-1,-1/2):
// Taylor at z = -1 in t = -ln(-z), Li_s(-e^{-t}) =
// sum_k (-t)^k/k! Li_{s-k}(-1) with Li_u(-1) = -(1-2^{1-u}) zeta(u)
// (limit -ln 2 at u = 1). Round 951: the old duplication
// 2^{1-s} Li_s(z^2) - Li_s(-z) cancelled catastrophically as z -> -1
// for s < 1 (both terms diverge like (1+z)^{s-1}; polylog(-0.5,
// -0.999999999) returned -509 instead of -0.380). The Taylor series
// has radius pi (nearest singularity z = 1 at t = i pi), so at
// z <= -1/2 the term ratio is <= t/pi < 0.23 and nothing cancels
// beyond the alternating (-t)^k itself.
inline long double polylog_ld(long double s, long double z) {
    if (z == 0) return 0;
    if (s == 0) return z / (1 - z);
    if (s == 1) return -std::log1p(-z);
    if (z == 1) return zeta_ld(s);  // s > 1 checked by caller
    if (std::fabs(z) <= 0.5L) {
        long double sum = 0, zk = z;
        for (int k = 1; k < 100000; ++k) {
            const long double term = zk * std::pow(static_cast<long double>(k), -s);
            sum += term;
            if (k > 4 && std::fabs(term) <= 1e-19L * std::fabs(sum))
                return sum;
            zk *= z;
        }
        return std::numeric_limits<long double>::quiet_NaN();  // honest cap, round 517
    }
    if (z == -1) return -(1 - std::pow(2.0L, 1 - s)) * zeta_ld(s);
    if (z < 0) {  // -1 < z < -1/2: Taylor at z = -1 (see header)
        const long double t = -std::log(-z);
        long double sum = 0, term = 1;  // (-t)^k / k!
        int small = 0;
        for (int k = 0; k < 200; ++k) {
            if (k > 0) term *= -t / k;
            const long double u = s - k;
            const long double coeff =
                u == 1 ? -std::log(2.0L)
                       : -(1 - std::pow(2.0L, 1 - u)) * zeta_ld(u);
            const long double tk = term * coeff;
            sum += tk;
            // Coefficients can vanish at isolated k (zeta at negative
            // even integers), so require consecutive small terms.
            if (k >= 20 && std::fabs(tk) <= 1e-20L * (1 + std::fabs(sum))) {
                if (++small >= 3) return sum;
            } else {
                small = 0;
            }
        }
        return std::numeric_limits<long double>::quiet_NaN();  // honest cap
    }
    // 1/2 < z < 1: Jonquiere.
    const long double lz = std::log(z), mu = -lz;
    const long double nround = std::round(s);
    const bool isInt = (s == nround && nround >= 1);
    const long double delta = s - nround;
    const bool nearInt = !isInt && nround >= 1 && std::fabs(delta) < 2e-3L;
    long double sum = 0, term = 1;  // (ln z)^k / k!
    for (int k = 0; k < 200; ++k) {
        if (k > 0) term *= lz / k;
        const bool singular = (isInt || nearInt) && k == static_cast<int>(nround) - 1;
        if (!singular) {
            const long double t = zeta_ld(s - k) * term;
            sum += t;
            if (k > 8 && std::fabs(t) <= 1e-19L * (1 + std::fabs(sum))) break;
        }
    }
    if (isInt) {
        const int n = static_cast<int>(nround);
        long double H = 0, fact = 1;
        for (int k = 1; k < n; ++k) H += 1.0L / k;
        for (int k = 2; k < n; ++k) fact *= k;
        sum += std::pow(lz, n - 1) / fact * (H - std::log(mu));
        return sum;
    }
    if (!nearInt) return sum + std::tgamma(1 - s) * std::pow(mu, s - 1);
    // Paired singular terms, s = n + delta:
    //   pair = (-mu)^{n-1}/(n-1)! * [ zeta(1+delta) - G(delta) mu^delta ],
    //   G(delta) = (-1)^n (n-1)! Gamma(1-n-delta)
    //            = (1/delta) * (pi delta/sin(pi delta)) *
    //              (n-1)!/Gamma(n+delta).
    const int n = static_cast<int>(nround);
    long double fact = 1;
    for (int k = 2; k < n; ++k) fact *= k;
    // zeta(1+delta) - 1/delta = sum_{m>=0} (-1)^m gamma_m delta^m/m!
    // (Stieltjes constants gamma_0..gamma_5).
    constexpr long double st[6] = {
        0.577215664901532860606512090082402431L,
        -0.072815845483676724860586375874901319L,
        -0.009690363192872318484530386035212529L,
        0.002053834420303345866160695713729097L,
        0.002325370065467300057468177193404679L,
        0.000793323817301062701753336749015690L};
    long double zreg = 0, dp = 1, mf = 1;
    for (int m = 0; m < 6; ++m) {
        if (m > 0) { dp *= delta; mf *= m; }
        zreg += ((m % 2) ? -1.0L : 1.0L) * st[m] * dp / mf;
    }
    // E = ln(pi delta/sin(pi delta)) - (lnGamma(n+delta)-lnGamma(n))
    //     + delta ln mu;  lnGamma difference via polygamma values
    // psi_m(n) = (-1)^{m+1} m! (zeta(m+1) - sum_{k<n} k^{-(m+1)}).
    const long double pi = std::numbers::pi_v<long double>;
    long double E = std::log(pi * delta / std::sin(pi * delta)) + delta * std::log(mu);
    dp = delta; mf = 1;
    for (int m = 0; m <= 5; ++m) {
        long double psi;  // polygamma(m, n)
        if (m == 0) psi = digamma_ld(n);
        else {
            long double tail = zeta_ld(m + 1.0L);
            for (int k = 1; k < n; ++k)
                tail -= std::pow(static_cast<long double>(k), -(m + 1.0L));
            long double fm = 1;
            for (int k = 2; k <= m; ++k) fm *= k;
            psi = ((m % 2) ? 1.0L : -1.0L) * fm * tail;
        }
        if (m > 0) { dp *= delta; mf *= (m + 1); }
        E -= psi * dp / mf;  // psi_m(n) delta^{m+1}/(m+1)!
    }
    const long double bracket = zreg - std::expm1(E) / delta;
    return sum + std::pow(-mu, n - 1) / fact * bracket;
}

// ---- Heavy pass, item 2 (the e^x*R(trig) wall), part 1: 2F1 kernel ----
// Gauss hypergeometric 2F1(a,b;c;z), complex parameters and argument,
// principal branch (cut [1,+inf); real z > 1 is the limit from
// below, the mpmath/Mathematica convention).
// This is the evaluation core the wall antiderivatives need: their
// parameters are complex (e.g. 2F1(2,1-i;2-i;-e^{ix})) with |z| = 1 and
// c-a-b a negative integer, where the direct series diverges and the
// Kummer 1-z transformation is the logarithmic case.  Instead of a
// transformation zoo, analytic continuation is done by Taylor stepping
// of the hypergeometric ODE
//   z(1-z) y'' + [c-(a+b+1)z] y' - a b y = 0
// along a polygonal path from a seed point |z0| = 1/2 (direct series,
// also for y' = (ab/c) 2F1(a+1,b+1;c+1;z0)) to z, detouring above the
// cut when the straight segment would cross it (below for real
// z > 1, matching mpmath).  Each step is at most
// 0.45 * min(|z0|, |1-z0|) (the Taylor radius is the distance to the
// nearest singularity 0 or 1), order 48, coefficients by the ODE
// recurrence; long double throughout.  Terminating series (a or b a
// non-positive integer, degree <= 10000) are summed directly, which
// also covers c a non-positive integer when the polynomial is defined
// (degree < -c+1 or the c-pole is past the last term).  Caller checks:
// finite arguments, |a|,|b|,|c| <= 100, z != 1 unless terminating or
// Re(c-a-b) > 0 handled by the path limit (z == 1 itself is rejected
// by the caller except terminating), c not a non-positive integer
// unless terminating with degree < 1-c.  Round 514 (speed): the
// kernel itself now also returns NaN at z == 1 (non-terminating),
// because the Op::Hyp2F1 node path evaluates F(0) for normalization
// and pole antiderivatives (e^x/(1-cos x) and kin) ask exactly for
// z = e^{i*0} = 1 there -- Taylor stepping toward the singularity
// never arrives (step ~ distance to 1) and burned the full 100000
// guard, ~6 s per pole term, for a value the caller discards.  The
// stepping loop likewise stops on no progress / a 10000 cap (see
// cdilog_cld); legitimate continuation needs O(log |1-z|) steps.
// Round 944: templated on the scalar type so the acceptance-scan
// double filter can evaluate 2F1 in double (series tolerance
// scales with epsilon; the long-double instantiation is the
// original kernel, bit-identical operations).
// Round 954: terminating 2F1 series can cancel catastrophically
// in long double when the degree is large: hyp2f1(-100,1,2,0.9)
// returned 302561.17 for 0.011001100110011 (peak term / sum
// ~1e27), and hyp2f1(-100,100,50,0.9) returned -1.6e18 for
// -6.9e-60 (ratio ~1e98).  No fixed double-double extension
// covers that range, so when the plain sum's peak term exceeds
// 100x the sum (or the sum is non-finite), the terminating sum
// is redone in the 1024-bit floating point below (standard
// library only, truncation rounding, ~2^-1023 relative error
// per operation; inputs converted exactly from long double).
// Cases under the threshold keep the plain sum bit-identical.
// 1024-bit floating point (sign, exponent, 16x64-bit mantissa limbs),
// truncation rounding: error ~2^-1023 relative per operation.
struct BF {
    static constexpr int NL = 16;
    int s = 0;          // -1, 0, +1
    int e = 0;          // value = s * M * 2^e, M normalized (top bit set)
    uint64_t m[NL] = {};
};
static void bfNormalize(BF& a) {
    if (a.s == 0) return;
    int idx = BF::NL - 1;
    while (idx >= 0 && a.m[idx] == 0) --idx;
    if (idx < 0) { a.s = 0; a.e = 0; return; }
    int shift = (BF::NL - 1 - idx) * 64 + std::countl_zero(a.m[idx]);
    if (shift > 0) {
        int limbShift = shift / 64, bitShift = shift % 64;
        for (int i = BF::NL - 1; i >= 0; --i) {
            uint64_t lo = i - limbShift >= 0 ? a.m[i - limbShift] : 0;
            uint64_t hi = (bitShift && i - limbShift - 1 >= 0)
                              ? a.m[i - limbShift - 1] : 0;
            a.m[i] = bitShift ? (lo << bitShift) | (hi >> (64 - bitShift)) : lo;
        }
        a.e -= shift;
    }
}
static BF bfFromLD(long double x) {
    BF r;
    if (x == 0 || !std::isfinite(x)) return r;
    r.s = x < 0 ? -1 : 1;
    int e0;
    long double frac = std::frexp(std::fabs(x), &e0);  // [0.5,1)
    unsigned __int128 mant = (unsigned __int128)std::ldexp(frac, 64);
    r.m[BF::NL - 1] = (uint64_t)mant;
    r.e = e0 - 1024;
    bfNormalize(r);
    return r;
}
static long double bfToLD(const BF& a) {
    if (a.s == 0) return 0.0L;
    long double v = (long double)a.m[BF::NL - 1]
                  + (long double)a.m[BF::NL - 2] / 18446744073709551616.0L;
    return a.s * std::ldexp(v, a.e + 960);
}
static BF bfNeg(BF a) { a.s = -a.s; return a; }
static BF bfAdd(const BF& a, const BF& b) {
    if (a.s == 0) return b;
    if (b.s == 0) return a;
    // Align to the larger exponent, truncating the smaller.
    const BF *big = &a, *small = &b;
    if (b.e > a.e) { big = &b; small = &a; }
    int diff = big->e - small->e;
    uint64_t sm[BF::NL] = {};
    if (diff < 1024) {
        int limbShift = diff / 64, bitShift = diff % 64;
        for (int i = 0; i < BF::NL; ++i) {
            uint64_t lo = i + limbShift < BF::NL ? small->m[i + limbShift] : 0;
            uint64_t hi = (bitShift && i + limbShift + 1 < BF::NL)
                              ? small->m[i + limbShift + 1] : 0;
            sm[i] = bitShift ? (lo >> bitShift) | (hi << (64 - bitShift)) : lo;
        }
    }
    BF r;
    r.e = big->e;
    if (big->s == small->s) {
        r.s = big->s;
        unsigned __int128 carry = 0;
        for (int i = 0; i < BF::NL; ++i) {
            unsigned __int128 cur = (unsigned __int128)big->m[i] + sm[i] + carry;
            r.m[i] = (uint64_t)cur;
            carry = cur >> 64;
        }
        if (carry) {  // shift right by 1
            for (int i = 0; i < BF::NL; ++i) {
                uint64_t hi = i + 1 < BF::NL ? r.m[i + 1] : (uint64_t)carry;
                r.m[i] = (r.m[i] >> 1) | (hi << 63);
            }
            r.e += 1;
        }
    } else {
        // Subtract smaller magnitude from larger.
        int cmp = 0;
        for (int i = BF::NL - 1; i >= 0; --i)
            if (big->m[i] != sm[i]) { cmp = big->m[i] > sm[i] ? 1 : -1; break; }
        if (cmp == 0) return BF{};
        const uint64_t* hiM = cmp > 0 ? big->m : sm;
        const uint64_t* loM = cmp > 0 ? sm : big->m;
        r.s = cmp > 0 ? big->s : small->s;
        unsigned __int128 borrow = 0;
        for (int i = 0; i < BF::NL; ++i) {
            unsigned __int128 cur = (unsigned __int128)hiM[i] - loM[i] - borrow;
            r.m[i] = (uint64_t)cur;
            borrow = (cur >> 127) ? 1 : 0;  // wrapped negative
        }
        bfNormalize(r);
    }
    return r;
}
static BF bfSub(const BF& a, const BF& b) { return bfAdd(a, bfNeg(b)); }
static BF bfMul(const BF& a, const BF& b) {
    if (a.s == 0 || b.s == 0) return BF{};
    uint64_t prod[2 * BF::NL] = {};
    for (int i = 0; i < BF::NL; ++i) {
        unsigned __int128 carry = 0;
        for (int j = 0; j < BF::NL; ++j) {
            unsigned __int128 cur = (unsigned __int128)a.m[i] * b.m[j]
                                  + prod[i + j] + carry;
            prod[i + j] = (uint64_t)cur;
            carry = cur >> 64;
        }
        int k = i + BF::NL;
        while (carry) {
            unsigned __int128 cur = (unsigned __int128)prod[k] + carry;
            prod[k] = (uint64_t)cur;
            carry = cur >> 64;
            ++k;
        }
    }
    BF r;
    r.s = a.s * b.s;
    r.e = a.e + b.e + 1024;
    for (int i = 0; i < BF::NL; ++i) r.m[i] = prod[i + BF::NL];
    bfNormalize(r);
    return r;
}
static BF bfDiv(const BF& a, const BF& b) {
    if (a.s == 0) return BF{};
    // Reciprocal of b by Newton iteration from a long-double seed.
    long double mb = std::ldexp((long double)b.m[BF::NL - 1], -64);  // [0.5,1)
    BF r = bfFromLD(1.0L / mb);
    r.s = b.s;
    r.e -= b.e + 1024;
    const BF two = bfFromLD(2.0L);
    for (int i = 0; i < 7; ++i)
        r = bfMul(r, bfSub(two, bfMul(b, r)));
    BF q = bfMul(a, r);
    // One refinement step.
    q = bfAdd(q, bfMul(r, bfSub(a, bfMul(b, q))));
    return q;
}
struct CBF { BF re, im; };
static CBF cbfFromCL(std::complex<long double> z) {
    return {bfFromLD(z.real()), bfFromLD(z.imag())};
}
static CBF cbfAdd(const CBF& a, const CBF& b) {
    return {bfAdd(a.re, b.re), bfAdd(a.im, b.im)};
}
static CBF cbfMul(const CBF& a, const CBF& b) {
    return {bfSub(bfMul(a.re, b.re), bfMul(a.im, b.im)),
            bfAdd(bfMul(a.re, b.im), bfMul(a.im, b.re))};
}
static CBF cbfDiv(const CBF& a, const CBF& b) {
    BF den = bfAdd(bfMul(b.re, b.re), bfMul(b.im, b.im));
    CBF num{bfAdd(bfMul(a.re, b.re), bfMul(a.im, b.im)),
            bfSub(bfMul(a.im, b.re), bfMul(a.re, b.im))};
    return {bfDiv(num.re, den), bfDiv(num.im, den)};
}
static std::complex<long double> hypTermSumBF(std::complex<long double> a,
        std::complex<long double> b, std::complex<long double> c,
        std::complex<long double> z, long long deg) {
    CBF A = cbfFromCL(a), B = cbfFromCL(b), C = cbfFromCL(c), Z = cbfFromCL(z);
    CBF term{bfFromLD(1.0L), BF{}}, sum = term;
    for (long long n = 0; n < deg; ++n) {
        CBF nn{bfFromLD((long double)n), BF{}};
        CBF num = cbfMul(cbfAdd(A, nn), cbfAdd(B, nn));
        CBF den = cbfMul(cbfAdd(C, nn),
                         CBF{bfFromLD((long double)(n + 1)), BF{}});
        term = cbfMul(term, cbfMul(cbfDiv(num, den), Z));
        sum = cbfAdd(sum, term);
    }
    return {bfToLD(sum.re), bfToLD(sum.im)};
}

// Round 958: 1F1 series in 1024-bit (see hyp1f1_series_ld).
// Stops past the term peak once terms fall 2^-1100 below the
// peak exponent, so even a cancellation ratio near 2^1000
// keeps full long-double accuracy; ok=false on the honest cap
// (never a partial sum).  A pole in b also reports ok=false;
// the caller has already excluded it on the plain path.
// Round 1103: the cancellation can also exceed the 1024 bits
// themselves -- hyp1f1(1000,1,-1000) sums the Kummer series
// M(-999;1;1000), whose peak term is ~1e683 against a sum of
// ~6e214 (~1554 bits of cancellation), and the 1024-bit sum
// returned its own rounding noise (1.2e-60 for -3.4e-220)
// with no check.  When the peak-to-sum exponent gap passes
// 930 bits (1024 minus the 64-bit long-double result and
// accumulation slack over up to 300000 terms), or the sum
// cancelled to exactly zero under a large peak, report
// ok=false so the caller returns an honest NaN instead of
// silently wrong digits.  Recovering the representable value
// there (backward/Miller recurrence in a) is a declared debt.
static BF hyp1f1SeriesBF(long double a, long double b, long double z,
                         bool& ok) {
    ok = false;
    const BF A = bfFromLD(a), B = bfFromLD(b), Z = bfFromLD(z);
    BF term = bfFromLD(1.0L), sum = term;
    int peakE = term.e;
    auto finish = [&]() -> BF {
        if (sum.s == 0 ? peakE > 930 : peakE - sum.e > 930)
            return BF{};  // cancellation past the 1024 bits
        ok = true;
        return sum;
    };
    for (long k = 0; k < 300000; ++k) {
        if (a + k == 0.0L) return finish();
        if (b + k == 0.0L) return BF{};
        const BF kk = bfFromLD((long double)k);
        const BF num = bfMul(bfAdd(A, kk), Z);
        const BF den = bfMul(bfAdd(B, kk),
                             bfFromLD((long double)(k + 1)));
        term = bfMul(term, bfDiv(num, den));
        sum = bfAdd(sum, term);
        if (term.s != 0) peakE = std::max(peakE, term.e);
        if (k > fabsl(z) + fabsl(a) + 10.0L &&
            (term.s == 0 || term.e < peakE - 1100))
            return finish();
    }
    return BF{};
}
// exp(z) in 1024-bit for the Kummer factor (round 958):
// z = k*ln2 + r with ln2 split hi (exact long double) + lo,
// r formed in 1024-bit so k up to ~1e6 loses nothing, then
// exp(r) from long double and the exponent shifted by k.
static long double hyp1f1SeriesBFLD(long double a, long double b,
                                    long double z, bool& ok) {
    return bfToLD(hyp1f1SeriesBF(a, b, z, ok));
}
static BF bfExpLD(long double z) {
    const long double ln2hi = 0x1.62e42fefa39ef358p-1L;
    const long double ln2lo = -1.1458352726798732811e-20L;
    const long double k = std::round(z / ln2hi);
    BF r = bfSub(bfSub(bfFromLD(z),
                       bfMul(bfFromLD(k), bfFromLD(ln2hi))),
                 bfMul(bfFromLD(k), bfFromLD(ln2lo)));
    BF e = bfFromLD(std::exp(bfToLD(r)));
    e.e += (int)k;
    return e;
}

static long double hyp1f1KummerBFLD(long double a, long double b,
                                    long double z, bool& ok) {
    BF bs = hyp1f1SeriesBF(b - a, b, -z, ok);
    if (!ok) return 0.0L;
    return bfToLD(bfMul(bfExpLD(z), bs));
}

// Round 955: the non-terminating seed series can cancel just
// as catastrophically when both parameters are large and z is
// negative: hyp2f1(100,100,50,-0.9) returned 7.0e43 for
// 1.45e-50 and hyp2f1(50,1,2,-10) returned -7.4e11 for
// 0.00204 (seed at |z0| = 1/2, peak term / sum up to ~1e87,
// beyond even the double-double seed of round 953).  When the
// plain seed sum's peak term exceeds 100x the sum, the whole
// evaluation -- seed series at |z0| = min(|z|, 1/2) on the ray
// to z, then the same Taylor stepping along the same path
// (cut detour included) -- is redone in the 1024-bit floating
// point above.  Long double only; the double filter path and
// every case under the threshold keep the old code untouched.
static CBF cbfSub(const CBF& a, const CBF& b) {
    return {bfSub(a.re, b.re), bfSub(a.im, b.im)};
}
static int cbfExp(const CBF& v) {
    int e = -1000000000;
    if (v.re.s) e = std::max(e, v.re.e);
    if (v.im.s) e = std::max(e, v.im.e);
    return e;
}
static std::complex<long double> cbfToCL(const CBF& v) {
    return {bfToLD(v.re), bfToLD(v.im)};
}
// Round 1090: parameters arrive already in CBF.  Forming the
// shifted parameters a+1, b+1, c+1 in long double first (as
// the derivative seed used to) rounds c+1 at the 1.5 scale,
// and in the near-pole band (c-a within 1e-6 of a pole) that
// rounding is amplified by ~1/offset in the seed derivative,
// injecting the dominant mode at ~1e-14 relative even though
// every subsequent operation is 1024-bit --
// hyp2f1(1.5,2.5,0.499999,-1e9) was off by 9.9e-15 relative
// on the BF route itself.  All parameter combinations in
// hyp2f1BF are therefore formed in CBF from the exact
// long-double inputs.
static CBF hypSeriesBF(const CBF& A, const CBF& B, const CBF& C,
        const CBF& Z) {
    CBF term{bfFromLD(1.0L), BF{}}, sum = term;
    int peakExp = cbfExp(term);
    for (int n = 0; n < 200000; ++n) {
        const CBF nn{bfFromLD((long double)n), BF{}};
        const CBF num = cbfMul(cbfAdd(A, nn), cbfAdd(B, nn));
        const CBF den = cbfMul(cbfAdd(C, nn),
                               CBF{bfFromLD((long double)(n + 1)), BF{}});
        term = cbfMul(term, cbfMul(cbfDiv(num, den), Z));
        sum = cbfAdd(sum, term);
        peakExp = std::max(peakExp, cbfExp(term));
        // Terms decay geometrically (|z| <= 1/2 at the seed);
        // stop once they are far below both the peak (the
        // 1024-bit rounding floor) and the cancelled sum.
        // Round 1088: the sum margin was 80 bits, enough for
        // a long-double answer but not when the BF route is
        // shielding a subdominant solution at large |z| (seed
        // error 2^-80 injects the dominant mode, amplified
        // by (2|z|)^sep); 512 bits puts the seed far below
        // the stepping truncation.  A zero sum has no scale
        // to be below -- the peak criterion alone ends it
        // (before, that case ran to the 200000 cap).
        const int sumExp = cbfExp(sum);
        if (n >= 50 && cbfExp(term) < peakExp - 1000 &&
            (sumExp < -100000000 ||
             cbfExp(term) < sumExp - 512))
            break;
    }
    return sum;
}
static std::complex<long double> hyp2f1BF(
        std::complex<long double> a, std::complex<long double> b,
        std::complex<long double> c, std::complex<long double> z,
        std::complex<long double>* derOut) {
    using CL = std::complex<long double>;
    const long double az = std::abs(z);
    CL z0 = az <= 0.5L ? z : z * (0.5L / az);
    const CBF aB = cbfFromCL(a), bB = cbfFromCL(b),
              cB = cbfFromCL(c), z0B0 = cbfFromCL(z0);
    const CBF oneB{bfFromLD(1.0L), BF{}};
    CBF y = hypSeriesBF(aB, bB, cB, z0B0);
    CBF yp = cbfMul(cbfDiv(cbfMul(aB, bB), cB),
                    hypSeriesBF(cbfAdd(aB, oneB),
                                cbfAdd(bB, oneB),
                                cbfAdd(cB, oneB), z0B0));
    if (z0 == z) {
        if (derOut) *derOut = cbfToCL(yp);
        return cbfToCL(y);
    }
    // Round 1088: z0 is carried in CBF, not long double.  With
    // z0 in long double, each step's rounding of z0 perturbed
    // the initial condition by ~eps*z0*y' even in 1024-bit
    // arithmetic -- hyp2f1(100,100,50,-1e12) was off by
    // 1.2e-15 relative and hyp2f1(10,10,5,-1e12) by 1.4e-16,
    // and for a subdominant solution (below) the perturbation
    // injects the dominant mode at long-double level, which
    // is exactly what the BF route exists to avoid.  The step
    // size is still chosen from a long-double shadow; the
    // step itself, the ODE coefficients and the final landing
    // on z are exact in BF.
    CBF z0B = z0B0;
    // a+b+1 formed in CBF, not long double (round 1090, above).
    const CBF ab1B = cbfAdd(cbfAdd(aB, bB), oneB);
    // Same path as the long-double stepping below.
    std::vector<CL> path;
    auto crossesCut = [](CL p, CL q) {
        if ((p.imag() > 0) == (q.imag() > 0) && p.imag() != 0 &&
            q.imag() != 0)
            return false;
        if (p.imag() == q.imag())
            return p.imag() == 0 &&
                   std::max(p.real(), q.real()) >= 1.0L;
        const long double t = p.imag() / (p.imag() - q.imag());
        if (t < 0 || t > 1) return false;
        return p.real() + t * (q.real() - p.real()) >= 1.0L;
    };
    if (crossesCut(z0, z)) {
        const long double sgn = z.imag() > 0 ? 1.0L : -1.0L;
        path.push_back(CL(0.5L, sgn));
        path.push_back(CL(1.5L, sgn));
    }
    path.push_back(z);
    // Round 1088: order 48 -> 80 (with the step ratio below,
    // the per-step Taylor truncation drops from ~1e-27 to
    // ~1e-69 relative for small parameters -- the BF route
    // must not reinject the dominant mode it was routed to
    // avoid; amplification (2|z|)^sep up to ~1e52 is then
    // covered, beyond that remains a declared debt).
    constexpr int kOrder = 80;
    const long double nan = std::numeric_limits<long double>::quiet_NaN();
    for (CL target : path) {
        const CBF targetB = cbfFromCL(target);
        for (int guard = 0;; ++guard) {
            const CBF deltaB = cbfSub(targetB, z0B);
            if (deltaB.re.s == 0 && deltaB.im.s == 0) break;
            z0 = cbfToCL(z0B);
            if (guard >= 10000) {
                if (derOut) *derOut = CL(nan, nan);
                return CL(nan, nan);
            }
            const CL delta = target - z0;
            const long double radius =
                std::min(std::abs(z0), std::abs(CL(1, 0) - z0));
            if (!(radius > 0)) {
                if (derOut) *derOut = CL(nan, nan);
                return CL(nan, nan);
            }
            // Step also capped by the parameter scale: with
            // |a|, |b| ~ 100 the Taylor terms peak near
            // n ~ lambda |h| (lambda = |a|+|b|+|c|+2, relaxed
            // by |z0| where the modes are z^-a, z^-b), so a
            // radius-only step truncates catastrophically at
            // order 48 even in 1024-bit arithmetic.
            const long double lam = std::abs(a) + std::abs(b) +
                                    std::abs(c) + 2.0L;
            // Round 1084: step/radius 0.45 at order 48 leaves a
            // truncation tail ~(n+1) 0.45^48 ~ 1e-15 relative
            // per step in the large-|z| geometric regime
            // (radius = |z0| there, so the ratio stays pinned);
            // hyp2f1(2,3,4,-1e6) was off by 2.2e-12 relative.
            // Round 1088: 0.25 -> 0.125 with order 80 (above):
            // at 0.25/order 48 the BF tail itself injected the
            // dominant mode at ~1e-27 per step, so a routed
            // subdominant case still lost digits
            // (hyp2f1(1.5,2.5,0.5,-1e12) rel. 1e-14) and
            // hyp2f1(10,10,5,-1e12) sat at 1.8e-16.
            // Round 1113: 0.125 -> 0.0625.  Near z = 1 with a
            // large singular exponent c-a-b (hyp2f1(100,100,
            // 50,0.99), exponent -150) the order-80 tail at
            // step/radius 0.125 still left 8.2e-17 relative
            // on this route; halving the ratio drops the
            // tail by ~2^80 per step at twice the steps.
            const long double stepMax = std::min(
                0.0625L * radius,
                6.0L * std::max(1.0L, std::abs(z0)) / lam);
            const CL h = std::abs(delta) <= stepMax
                ? delta : delta * (stepMax / std::abs(delta));
            const CBF hB = std::abs(delta) <= stepMax
                ? deltaB : cbfFromCL(h);
            if (hB.re.s == 0 && hB.im.s == 0) {
                if (derOut) *derOut = CL(nan, nan);
                return CL(nan, nan);
            }
            const CBF A = cbfMul(z0B, cbfSub(oneB, z0B));
            const CBF B = cbfSub(oneB,
                cbfMul(CBF{bfFromLD(2.0L), BF{}}, z0B));
            const CBF D = cbfSub(cB, cbfMul(ab1B, z0B));
            const CBF E{bfNeg(ab1B.re), bfNeg(ab1B.im)};
            const CBF AB = cbfMul(aB, bB);
            auto scal = [](long double v) {
                return CBF{bfFromLD(v), BF{}};
            };
            CBF u[kOrder + 1];
            u[0] = y; u[1] = yp;
            for (int n = 0; n + 2 <= kOrder; ++n) {
                const long double nn = n;
                CBF num = cbfMul(scal(-(nn + 1) * nn),
                                 cbfMul(B, u[n + 1]));
                num = cbfAdd(num, cbfMul(scal((nn - 1) * nn), u[n]));
                num = cbfSub(num, cbfMul(scal(nn + 1),
                                         cbfMul(D, u[n + 1])));
                num = cbfSub(num, cbfMul(scal(nn),
                                         cbfMul(E, u[n])));
                num = cbfAdd(num, cbfMul(AB, u[n]));
                u[n + 2] = cbfDiv(num, cbfMul(A, scal((nn + 2) *
                                                      (nn + 1))));
            }
            const CBF H = hB;
            CBF ny = u[kOrder];
            CBF nyp = cbfMul(u[kOrder], scal(kOrder));
            for (int n = kOrder - 1; n >= 1; --n) {
                ny = cbfAdd(cbfMul(ny, H), u[n]);
                nyp = cbfAdd(cbfMul(nyp, H),
                             cbfMul(u[n], scal(n)));
            }
            ny = cbfAdd(cbfMul(ny, H), u[0]);
            y = ny; yp = nyp; z0B = cbfAdd(z0B, hB);
        }
    }
    if (derOut) *derOut = cbfToCL(yp);
    return cbfToCL(y);
}

// Round 1088: log|Gamma(w)| for the connection-coefficient
// estimate below, with poles regularized to the log residue
// magnitude (-log(m!) at w = -m).  Only an estimate (routing
// decision), so Stirling with a fixed shift plus reflection
// is plenty; parameters are caller-bounded (|a|,|b|,|c|<=100
// on the named-function path).
static long double hypLogGammaAbsReg(std::complex<long double> w,
                                     bool& pole) {
    using CL = std::complex<long double>;
    pole = w.imag() == 0 && w.real() <= 0 &&
           w.real() == std::floor(w.real());
    if (pole) return -std::lgamma(-w.real() + 1.0L);
    if (w.real() < 0.5L) {
        // |Gamma(w)| = pi / (|sin(pi w)| |Gamma(1-w)|), with
        // log|sin(pi(x+iy))| in the overflow-free form
        // pi|y| - log 2 + (1/2) log(1 - 2 cos(2 pi x) e^{-2 pi|y|}
        //                            + e^{-4 pi|y|}).
        const long double pi = std::acos(-1.0L);
        const long double ay = std::fabs(w.imag());
        const long double e1 = std::exp(-2.0L * pi * ay);
        const long double logSin = pi * ay - std::log(2.0L) +
            0.5L * std::log(1.0L -
                2.0L * std::cos(2.0L * pi * w.real()) * e1 +
                e1 * e1);
        bool dummy = false;
        return std::log(pi) - logSin -
               hypLogGammaAbsReg(CL(1.0L, 0) - w, dummy);
    }
    const CL u = w + 12.0L;
    const CL logU = std::log(u);
    CL lg = (u - 0.5L) * logU - u +
            0.5L * std::log(2.0L * std::acos(-1.0L)) +
            1.0L / (12.0L * u) - 1.0L / (360.0L * u * u * u) +
            1.0L / (1260.0L * u * u * u * u * u);
    long double out = lg.real();
    for (int k = 0; k < 12; ++k) out -= std::log(std::abs(w + (long double)k));
    return out;
}
// log|Gamma(n1) Gamma(n2) / (Gamma(d1) Gamma(d2))| for a
// connection coefficient, or zero=true when the coefficient
// vanishes exactly (a denominator pole with no numerator
// pole: 1/Gamma at a non-positive integer).  A numerator
// pole is the logarithmic case at infinity; the residue
// magnitude estimates the log-term coefficient, which is
// the right scale for the routing decision.
//
// Round 1090: near-pole band.  When a numerator pole is exact
// (a-b a negative integer) and a denominator sits near a pole
// (c-b within 0.1 of a non-positive integer, because c-a is
// near one), regularizing only the exact pole underestimates
// the coefficient by ~1/offset: hyp2f1(1.5,2.5,0.499999,-1e9)
// has dominant coefficient 1.33e-6 but a subdominant term
// -4*(-z)^-2.5, while the estimate read the subdominant
// coefficient as 4e-6 and left the case on the long-double
// stepping path (relative error 9.9e-15, up to 2.5e-11 in
// the complex-z kin).  The limit coefficient is O(1) -- the
// two near-poles cancel -- so a denominator within 0.1 of a
// pole is also regularized to its residue magnitude and the
// larger of the two estimates wins.  Outside this family the
// estimate is unchanged.
static long double hypConnCoefLog(std::complex<long double> n1,
        std::complex<long double> n2, std::complex<long double> d1,
        std::complex<long double> d2, bool& zero) {
    bool pn1, pn2, pd1, pd2;
    const long double ln1 = hypLogGammaAbsReg(n1, pn1);
    const long double ln2 = hypLogGammaAbsReg(n2, pn2);
    long double ld1 = hypLogGammaAbsReg(d1, pd1);
    long double ld2 = hypLogGammaAbsReg(d2, pd2);
    zero = (pd1 || pd2) && !pn1 && !pn2;
    if (pn1 || pn2) {
        auto nearPoleReg = [](std::complex<long double> w,
                              long double ld) {
            const long double m = std::round(-w.real());
            if (m >= 0 && std::abs(w + m) <= 0.1L)
                ld = std::min(ld, -std::lgamma(m + 1.0L));
            return ld;
        };
        ld1 = nearPoleReg(d1, ld1);
        ld2 = nearPoleReg(d2, ld2);
    }
    return ln1 + ln2 - ld1 - ld2;
}
template <typename T>
inline std::complex<T> hyp2f1_series_c(
        std::complex<T> a, std::complex<T> b,
        std::complex<T> c, std::complex<T> z) {
    std::complex<T> term = T(1), sum = T(1);
    // Long double keeps the original 1e-21 exactly; double
    // stops at its own rounding floor.
    const T tol = sizeof(T) > 8 ? T(1e-21L)
        : std::numeric_limits<T>::epsilon() * T(0.01L);
    for (int n = 0; n < 100000; ++n) {
        term *= (a + static_cast<T>(n)) *
                (b + static_cast<T>(n)) /
                (c + static_cast<T>(n)) /
                static_cast<T>(n + 1) * z;
        sum += term;
        if (std::abs(term) <= std::abs(sum) * tol) return sum;
    }
    // Honest cap, round 517: seed is |z| <= 1/2 with bounded
    // parameters, so this only fires on a pathological parameter
    // set; a truncated sum would be a silent wrong value.
    const T nan = std::numeric_limits<T>::quiet_NaN();
    return {nan, nan};
}
// Round 945: optional derivative output.  The Taylor stepping
// already carries yp = d/dz 2F1 along and discarded it; the
// acceptance-scan double filter was paying a second full
// hyp2f1_c(a+1,b+1,c+1,z) evaluation per grid point just for
// its error bound.  With derOut set, the stepping path returns
// yp for free and the seed-only / terminating paths sum the
// shifted series once.  Value operations are unchanged, so
// the long-double kernel stays bit-identical.
template <typename T>
inline std::complex<T> hyp2f1_c_impl(
        std::complex<T> a, std::complex<T> b,
        std::complex<T> c, std::complex<T> z,
        std::complex<T>* derOut) {
    using CL = std::complex<T>;
    auto nonposInt = [](CL w) {
        return w.imag() == 0 && w.real() <= 0 &&
               w.real() == std::floor(w.real());
    };
    if (nonposInt(a) || nonposInt(b)) {
        // Terminating polynomial (caller bounded the degree).
        const T deg = nonposInt(a) && nonposInt(b)
            ? std::min(-a.real(), -b.real())
            : (nonposInt(a) ? -a.real() : -b.real());
        auto termSum = [&](CL pa, CL pb, CL pc, T pdeg) -> CL {
            CL term = T(1), sum = T(1);
            T peak = T(1);
            for (T n = 0; n < pdeg; ++n) {
                term *= (pa + n) * (pb + n) / (pc + n) / (n + 1) * z;
                sum += term;
                peak = std::max(peak, std::abs(term));
            }
            if constexpr (sizeof(T) > 8) {
                // Round 954: catastrophic cancellation (or a
                // non-finite plain sum) -- redo in 1024-bit
                // arithmetic, above.  The double filter path
                // keeps the plain sum (its error bound only
                // needs the old accuracy).
                if (!(peak <= std::abs(sum) * T(100)))
                    return CL(hypTermSumBF(pa, pb, pc, z,
                                           static_cast<long long>(pdeg)));
            }
            return sum;
        };
        CL sum = termSum(a, b, c, deg);
        if (derOut) {
            // d/dz = ab/c * 2F1(a+1,b+1;c+1;z), also terminating
            // (degree deg-1; empty when deg == 0).
            *derOut = deg == 0 ? CL(T(0), T(0))
                               : a * b / c *
                                     termSum(a + T(1), b + T(1),
                                             c + T(1), deg - T(1));
        }
        return sum;
    }
    if (z == CL(T(0), T(0))) {
        if (derOut) *derOut = a * b / c;
        return CL(T(1), T(0));
    }
    const T nan = std::numeric_limits<T>::quiet_NaN();
    if (z == CL(T(1), T(0))) {  // round 514, above
        if (derOut) *derOut = CL(nan, nan);
        return CL(nan, nan);
    }
    // Round 955: catastrophic cancellation in the seed series
    // (large parameters, z negative) -- redo in 1024-bit
    // arithmetic, above.  Detection is the plain seed sum at
    // |z0| = min(|z|, 1/2) on the ray to z, peak term against
    // sum, for the value and the derivative series alike.
    if constexpr (sizeof(T) > 8) {
        const T az0 = std::abs(z);
        const CL zs = az0 <= T(0.5L) ? z : z * (T(0.5L) / az0);
        auto seedCancels = [&](CL pa, CL pb, CL pc) {
            CL term = T(1), sum = T(1);
            T peak = T(1);
            for (int n = 0; n < 100000; ++n) {
                term *= (pa + static_cast<T>(n)) *
                        (pb + static_cast<T>(n)) /
                        (pc + static_cast<T>(n)) /
                        static_cast<T>(n + 1) * zs;
                sum += term;
                peak = std::max(peak, std::abs(term));
                if (std::abs(term) <= std::abs(sum) * T(1e-21L))
                    break;
            }
            return !(peak <= std::abs(sum) * T(100));
        };
        if (seedCancels(a, b, c) ||
            seedCancels(a + T(1), b + T(1), c + T(1)))
            return CL(hyp2f1BF(a, b, c, z, derOut));
    }
    // Round 1088: subdominant solution at large |z|.  The two
    // modes at infinity are (-z)^-a and (-z)^-b; when the
    // dominant mode's connection coefficient is zero or tiny
    // (c-a or c-b a non-positive integer, or near one), the
    // true solution is the subdominant mode, but each Taylor
    // step in long double injects the dominant mode at
    // rounding level and it grows by ~(2|z|)^sep relative to
    // the answer (sep = |Re(a-b)|, seed at |z0| = 1/2):
    // hyp2f1(1.5,2.5,0.5,-1e12) was off by 3e-9 relative,
    // hyp2f1(1.5,3.5,0.5,-1e12) by a factor 481 and
    // hyp2f1(2,5,1,-1e12) by 1e14 -- silently wrong, not
    // merely imprecise.  Estimate both connection
    // coefficients and route to the 1024-bit evaluation when
    // the predicted injection eps*(2|z|)^sep*Rs/(Rd+Rs)
    // exceeds ~1e-18 relative.  Dominant-coefficient cases
    // (the overwhelming majority) keep the long-double path
    // bit-identical; the double filter is untouched.
    if constexpr (sizeof(T) > 8) {
        const T az = std::abs(z);
        const T sep = std::fabs(a.real() - b.real());
        if (az > T(0.5L) && sep > 0) {
            using CLD = std::complex<long double>;
            const CLD aD(a), bD(b), cD(c);
            const CLD d = a.real() <= b.real() ? aD : bD;
            const CLD s = a.real() <= b.real() ? bD : aD;
            bool zeroD = false, zeroS = false;
            const long double logCd = hypConnCoefLog(
                cD, s - d, s, cD - d, zeroD);
            const long double logCs = hypConnCoefLog(
                cD, d - s, d, cD - s, zeroS);
            if (!zeroS) {
                const long double logAz = std::log((long double)az);
                const long double logRd = zeroD
                    ? -std::numeric_limits<long double>::infinity()
                    : logCd - d.real() * logAz;
                const long double logRs = logCs - s.real() * logAz;
                const long double diff = logRd - logRs;
                const long double logFrac = diff > 50.0L ? -diff
                    : diff < -50.0L ? 0.0L
                    : -std::log1p(std::exp(diff));
                if (sep * std::log(2.0L * (long double)az) +
                        logFrac > std::log(10.0L))
                    return CL(hyp2f1BF(a, b, c, z, derOut));
            }
        }
    }
    // Round 1113: the t = -Log(1-z) stepping below (round
    // 953) loses digits when the parameters are large: the
    // Taylor coefficient recurrence cancels at a level that
    // grows with |a|+|b|+|c| and the distance travelled in
    // t (hyp2f1(50,50,51,0.99) relative error 2.1e-16,
    // hyp2f1(100,100,100,0.999) 5.5e-16, hyp2f1(20,20,21,
    // 0.999) 7.5e-17, all in precise mode; small parameters
    // stay <= 2.5e-18).  Route large parameters with a
    // non-trivial t journey to the 1024-bit evaluation
    // above; small parameters and the double filter keep
    // the old path bit-identical.
    if constexpr (sizeof(T) > 8) {
        const CL w = CL(T(1), T(0)) - z;
        const T aw = std::abs(w);
        const T lam = std::abs(a) + std::abs(b) + std::abs(c);
        if (aw <= T(1.5L) && lam >= T(30)) {
            const T pi = std::acos(T(-1));
            T argw = std::atan2(w.imag(), w.real());
            if (w.imag() == 0 && w.real() < 0) argw = pi;
            const CL dt(-std::log(aw) - std::log(T(2)), -argw);
            if (std::abs(dt) >= T(0.2L))
                return CL(hyp2f1BF(a, b, c, z, derOut));
        }
    }
    // Round 953: Taylor stepping in z loses digits near the
    // singularity z = 1 (hyp2f1(5,5,3,0.999) relative error
    // 7.8e-10; hyp2f1(50,50,10,0.99) and (100,100,100,0.99)
    // wrong by orders of magnitude; a straight z-path passing
    // near 1 toward z = 2-0.001i is catastrophic).  In the
    // variable t = -Log(1-z) the singular mode (1-z)^(c-a-b)
    // is a plain exponential e^{-(c-a-b)t} and the ODE becomes
    //   (1-w) Y'' + [(c-a-b) + (a+b) w] Y' - a b w Y = 0,
    // w = e^{-t}, with singularities only at t = 2 pi i k.
    // Seed at z = 1/2 (t = ln 2) with the series summed in
    // double-double long double (the plain series cancels
    // catastrophically there when one parameter is large
    // negative, peak term / sum up to 3e13; a smaller seed
    // instead makes the coefficient recurrence
    // ill-conditioned through its 1/z factor) and Taylor-step
    // in t (order 40, coefficients by convolution with the
    // e^{-s} series of w) along the straight segment to
    // t = -ln|1-z| - i arg(1-z); arg = +pi on the cut, i.e.
    // real z > 1 is the limit from below, as before.  Used
    // when |1-z| <= 3/2 and the segment stays >= 0.3 from
    // t = 0 (the z = 0 singularity; distance to +-2 pi i is
    // >= pi since |Im t| <= pi); otherwise the z-stepping
    // below, which is accurate away from 1.  Long double only:
    // the round-944 double filter keeps the old path (its
    // error bound only needs the old accuracy).
    if constexpr (sizeof(T) > 8) {
        const CL w = CL(T(1), T(0)) - z;
        const T aw = std::abs(w);
        if (aw <= T(1.5L)) {
            const T pi = std::acos(T(-1));
            T argw = std::atan2(w.imag(), w.real());
            if (w.imag() == 0 && w.real() < 0) argw = pi;
            const CL tTgt(-std::log(aw), -argw);
            const CL t0(std::log(T(2)), T(0));
            // Distance from t = 0 to the segment t0 -> tTgt.
            const CL dseg = tTgt - t0;
            const T seg2 = std::norm(dseg);
            T frac = seg2 > 0
                ? -std::real(std::conj(dseg) * t0) / seg2 : T(0);
            frac = std::max(T(0), std::min(T(1), frac));
            if (std::abs(t0 + frac * dseg) >= T(0.3L)) {
                // Seed series at z = 1/2 in double-double long
                // double (see above); returns the value rounded
                // to long double, error ~eps of the sum rather
                // than eps of the peak term.
                struct DD { long double hi, lo; };
                auto twoSum = [](long double x, long double y) {
                    const long double s = x + y;
                    const long double bb = s - x;
                    return DD{s, (x - (s - bb)) + (y - bb)};
                };
                auto quickTwoSum = [](long double x, long double y) {
                    const long double s = x + y;
                    return DD{s, y - (s - x)};
                };
                auto twoProd = [](long double x, long double y) {
                    const long double p = x * y;
                    return DD{p, std::fma(x, y, -p)};
                };
                std::function<DD(DD, DD)> ddAdd =
                    [&](DD x, DD y) {
                        const DD s = twoSum(x.hi, y.hi);
                        return quickTwoSum(s.hi,
                                           s.lo + (x.lo + y.lo));
                    };
                std::function<DD(DD, DD)> ddMul =
                    [&](DD x, DD y) {
                        const DD p = twoProd(x.hi, y.hi);
                        return quickTwoSum(
                            p.hi, p.lo + (x.hi * y.lo + x.lo * y.hi));
                    };
                std::function<DD(DD, DD)> ddDiv =
                    [&](DD x, DD y) {
                        const long double q1 = x.hi / y.hi;
                        const DD r = ddAdd(
                            x, ddMul(DD{-q1, 0}, y));
                        return quickTwoSum(q1, r.hi / y.hi);
                    };
                struct CDD { DD re, im; };
                auto seedSeries = [&](CL pa, CL pb, CL pc) {
                    CDD term{{1, 0}, {0, 0}}, sum{{1, 0}, {0, 0}};
                    for (int n = 0; n < 100000; ++n) {
                        const long double nn = n;
                        const CL an = pa + nn, bn = pb + nn,
                                 cn = pc + nn;
                        const DD nre = ddAdd(
                            twoProd(an.real(), bn.real()),
                            ddMul(DD{-1, 0},
                                  twoProd(an.imag(), bn.imag())));
                        const DD nim = ddAdd(
                            twoProd(an.real(), bn.imag()),
                            twoProd(an.imag(), bn.real()));
                        const DD dre = twoProd(cn.real(), nn + 1);
                        const DD dim = twoProd(cn.imag(), nn + 1);
                        const DD den = ddAdd(ddMul(dre, dre),
                                             ddMul(dim, dim));
                        DD fre = ddDiv(
                            ddAdd(ddMul(nre, dre), ddMul(nim, dim)),
                            den);
                        DD fim = ddDiv(
                            ddAdd(ddMul(nim, dre),
                                  ddMul(DD{-1, 0}, ddMul(nre, dim))),
                            den);
                        fre.hi *= 0.5L; fre.lo *= 0.5L;
                        fim.hi *= 0.5L; fim.lo *= 0.5L;
                        term = CDD{
                            ddAdd(ddMul(term.re, fre),
                                  ddMul(DD{-1, 0},
                                        ddMul(term.im, fim))),
                            ddAdd(ddMul(term.re, fim),
                                  ddMul(term.im, fre))};
                        sum = CDD{ddAdd(sum.re, term.re),
                                  ddAdd(sum.im, term.im)};
                        const long double at = std::hypot(
                            term.re.hi, term.im.hi);
                        const long double as = std::hypot(
                            sum.re.hi, sum.im.hi);
                        if (n > 60 && at <= as * 1e-36L) break;
                        if (n == 99999)
                            return CL(nan, nan);
                    }
                    return CL(sum.re.hi + sum.re.lo,
                              sum.im.hi + sum.im.lo);
                };
                CL Y = seedSeries(a, b, c);
                CL Yt = a * b / c * T(0.5L) *
                        seedSeries(a + T(1), b + T(1), c + T(1));
                if (std::isfinite(Y.real()) && std::isfinite(Y.imag()) &&
                    std::isfinite(Yt.real()) &&
                    std::isfinite(Yt.imag())) {
                    const CL m = c - a - b;
                    const T lam = std::abs(a) + std::abs(b) +
                                  std::abs(c) + T(2);
                    constexpr int kOrd = 40;
                    T invFact[kOrd + 1];
                    invFact[0] = T(1);
                    for (int k = 1; k <= kOrd; ++k)
                        invFact[k] = invFact[k - 1] / T(k);
                    CL t = t0;
                    for (int guard = 0; t != tTgt; ++guard) {
                        if (guard >= 20000) {
                            if (derOut) *derOut = CL(nan, nan);
                            return CL(nan, nan);
                        }
                        const T radius = std::min(
                            std::abs(t),
                            std::min(std::abs(t - CL(T(0), T(2) * pi)),
                                     std::abs(t + CL(T(0), T(2) * pi))));
                        const T stepMax = std::min(
                            T(0.3L),
                            std::min(T(7) / lam, T(0.45L) * radius));
                        const CL delta = tTgt - t;
                        const CL h = std::abs(delta) <= stepMax
                            ? delta : delta * (stepMax / std::abs(delta));
                        const CL w0 = std::exp(-t);
                        CL u[kOrd + 1];
                        u[0] = Y; u[1] = Yt;
                        for (int n = 0; n + 2 <= kOrd; ++n) {
                            CL s1(0, 0), s2(0, 0), s3(0, 0);
                            for (int k = 0; k <= n; ++k) {
                                const T cf = (k % 2 ? -invFact[k]
                                                    : invFact[k]);
                                if (k >= 1)
                                    s1 += cf * T((n - k + 2) *
                                                 (n - k + 1)) *
                                          u[n - k + 2];
                                s2 += cf * T(n - k + 1) * u[n - k + 1];
                                s3 += cf * u[n - k];
                            }
                            u[n + 2] =
                                (w0 * s1 - m * T(n + 1) * u[n + 1] -
                                 (a + b) * w0 * s2 + a * b * w0 * s3) /
                                (T((n + 2) * (n + 1)) * (T(1) - w0));
                        }
                        CL nY = u[kOrd], nYt = u[kOrd] * T(kOrd);
                        for (int n = kOrd - 1; n >= 1; --n) {
                            nY = nY * h + u[n];
                            nYt = nYt * h + u[n] * T(n);
                        }
                        nY = nY * h + u[0];
                        Y = nY; Yt = nYt; t += h;
                    }
                    if (derOut) *derOut = Yt / w;
                    return Y;
                }
            }
        }
    }
    // Seed on the ray to z at |z0| = min(|z|, 1/2): series territory.
    const T az = std::abs(z);
    CL z0 = az <= T(0.5L) ? z : z * (T(0.5L) / az);
    CL y = hyp2f1_series_c(a, b, c, z0);
    if (z0 == z) {
        if (derOut)
            *derOut = a * b / c *
                hyp2f1_series_c(a + T(1), b + T(1), c + T(1), z0);
        return y;
    }
    CL yp = a * b / c * hyp2f1_series_c(a + T(1), b + T(1), c + T(1), z0);
    // Path: straight to z, unless that crosses the cut [1,+inf) on the
    // real axis; then detour via 1/2 + i*s (s = side of z, +1 if z is
    // real > 1: principal value from above).
    std::vector<CL> path;
    auto crossesCut = [](CL p, CL q) {
        // Segment p->q meets {Im = 0, Re >= 1}?
        if ((p.imag() > 0) == (q.imag() > 0) && p.imag() != 0 && q.imag() != 0)
            return false;
        if (p.imag() == q.imag()) return p.imag() == 0 &&
            std::max(p.real(), q.real()) >= T(1);
        const T t = p.imag() / (p.imag() - q.imag());
        if (t < 0 || t > 1) return false;
        return p.real() + t * (q.real() - p.real()) >= T(1);
    };
    if (crossesCut(z0, z)) {
        const T s = z.imag() > 0 ? T(1) : T(-1);
        path.push_back(CL(T(0.5L), s));
        path.push_back(CL(T(1.5L), s));
    }
    path.push_back(z);
    constexpr int kOrder = 48;
    for (CL target : path) {
        for (int guard = 0; z0 != target; ++guard) {
            if (guard >= 10000) {
                if (derOut) *derOut = CL(nan, nan);
                return CL(nan, nan);
            }
            const CL delta = target - z0;
            const T radius =
                std::min(std::abs(z0), std::abs(CL(T(1), T(0)) - z0));
            if (!(radius > T(0))) {
                if (derOut) *derOut = CL(nan, nan);
                return CL(nan, nan);
            }
            // Round 955: long-double stepping also caps the
            // step by the parameter scale (see hyp2f1BF): a
            // radius-only step truncates at order 48 when
            // |a|, |b| are large, even with an accurate seed
            // (hyp2f1(22.6,12.7,90.7,-3.61) returned 2.9e53
            // for 5.5e-4).  The double filter keeps the old
            // step (its error bound only needs old accuracy).
            const T lam = std::abs(a) + std::abs(b) +
                          std::abs(c) + T(2);
            // Round 1084: long-double step/radius 0.45 -> 0.25
            // (see hyp2f1BF above): at order 48 the truncation
            // tail per step in the large-|z| geometric regime
            // was ~1e-15 relative, compounding to 2.2e-12 at
            // hyp2f1(2,3,4,-1e6).  The double filter keeps
            // 0.45 (its error bound only needs old accuracy).
            const T stepMax = sizeof(T) > 8
                ? std::min(T(0.25L) * radius,
                           T(6) * std::max(T(1), std::abs(z0)) / lam)
                : T(0.45L) * radius;
            const CL h = std::abs(delta) <= stepMax
                ? delta : delta * (stepMax / std::abs(delta));
            if (z0 + h == z0) {  // step underflowed
                if (derOut) *derOut = CL(nan, nan);
                return CL(nan, nan);
            }
            // Taylor coefficients u[0..kOrder] of y at z0 from the ODE.
            // (A + B t - t^2) y'' + (D + E t) y' - ab y = 0 with
            // A = z0(1-z0), B = 1-2z0, D = c-(a+b+1)z0, E = -(a+b+1).
            const CL A = z0 * (T(1) - z0), B = T(1) - T(2) * z0;
            const CL D = c - (a + b + T(1)) * z0, E = -(a + b + T(1));
            CL u[kOrder + 1];
            u[0] = y; u[1] = yp;
            for (int n = 0; n + 2 <= kOrder; ++n) {
                const T nn = static_cast<T>(n);
                u[n + 2] = (-B * (nn + 1) * nn * u[n + 1]
                            + (nn - 1) * nn * u[n]
                            - D * (nn + 1) * u[n + 1]
                            - E * nn * u[n]
                            + a * b * u[n])
                           / (A * (nn + 2) * (nn + 1));
            }
            CL ny = u[kOrder], nyp = u[kOrder] * static_cast<T>(kOrder);
            for (int n = kOrder - 1; n >= 1; --n) {
                ny = ny * h + u[n];
                nyp = nyp * h + u[n] * static_cast<T>(n);
            }
            ny = ny * h + u[0];
            y = ny; yp = nyp; z0 += h;
        }
    }
    if (derOut) *derOut = yp;
    return y;
}
template <typename T>
inline std::complex<T> hyp2f1_c(
        std::complex<T> a, std::complex<T> b,
        std::complex<T> c, std::complex<T> z) {
    return hyp2f1_c_impl<T>(a, b, c, z, nullptr);
}
inline std::complex<long double> hyp2f1_series_cld(
        std::complex<long double> a, std::complex<long double> b,
        std::complex<long double> c, std::complex<long double> z) {
    return hyp2f1_series_c(a, b, c, z);
}
inline std::complex<long double> hyp2f1_cld(
        std::complex<long double> a, std::complex<long double> b,
        std::complex<long double> c, std::complex<long double> z) {
    return hyp2f1_c(a, b, c, z);
}


// ---- Heavy pass, item 2 part 28 (round 494): Appell F1 kernel ----
// Appell F1(a; b1, b2; c; u, v) in the c = a+1 slice, a > 0, real
// parameters and arguments u, v < 1 (the slice the two-binomial
// antiderivative family needs: a = (m+1)/n, c = a+1 there, and the
// derivative shifts a -> a+1, c -> c+1 stay in the slice).  Euler
// integral representation with c-a = 1:
//   F1 = a * int_0^1 t^(a-1) (1-u t)^(-b1) (1-v t)^(-b2) dt,
// evaluated in long double after t = w^L, L = ceil(2/a) (so the
// endpoint factor w^(L*a-1) is smooth at w = 0 even for a < 1, e.g.
// a = 1/4 in the Timofeev case), by 10-point Gauss-Legendre on a
// geometrically graded mesh: breakpoints 2^(-k/2) and 1-2^(-k/2)
// (endpoint layers at w = 0 and w = 1, the latter for u or v -> 1-)
// plus w0*2^(j/2) around each transition w0 = |u|^(-1/L),
// |v|^(-1/L) in (0,1) (the layer where 1-u t changes scale for
// large negative u).  Panel width stays comparable to the distance
// to the nearest layer/singularity, so GL10 converges to long
// double precision on every panel (checked against mpmath at 40
// digits incl. u = -10000 and u = 0.999, b = 10); a plain adaptive
// Simpson explodes near u -> 1- instead.  u >= 1 or v >= 1 is
// outside the real domain (branch cut / pole of the integrand
// factor) and returns NaN, matching the integrand being non-real
// or singular there in the family below.
// Round 945: templated on the scalar type so the acceptance-
// scan double filter can evaluate Appell F1 in double (the
// four Appell Timofeev cases were 17 s of the 47.7 s table in
// round 944, all of it this quadrature in long double at 4095
// grid points, filter refused as a kernel op).  The mesh,
// panels and operations are unchanged, so the long-double
// instantiation is bit-identical; the breakpoint list moves
// from a heap vector to a stack array (same points, same
// sorted order), which also removes an allocation + sort
// setup from every long-double call.  Double accuracy: the
// integrand is positive on the domain (a > 0, u, v < 1), so
// the panel sum has no cancellation and the graded GL10 mesh
// that reaches long-double precision is far past double
// precision on every panel; the filter bound in engine.hpp
// carries a generous 1e5-eps term for it.
template <typename T>
inline T appellf1_t(T a, T b1, T b2, T u, T v) {
    const T nan = std::numeric_limits<T>::quiet_NaN();
    if (!std::isfinite(a) || !std::isfinite(b1) || !std::isfinite(b2) ||
        !std::isfinite(u) || !std::isfinite(v) || a <= T(0) ||
        u >= T(1) || v >= T(1))
        return nan;
    if (u == T(0) && v == T(0)) return T(1);
    const T L = std::max(T(1), std::ceil(T(2) / a));
    // 10-point Gauss-Legendre nodes/weights on [-1,1] by Newton on
    // the Legendre recurrence. Round 518 (speed item 5): cached
    // in a static -- the nodes are constants, and recomputing
    // them (Newton + cos) on every call was pure overhead.
    constexpr int kN = 10;
    struct GL10 {
        T gx[kN], gw[kN];
        GL10() {
    for (int i = 0; i < kN; ++i) {
        T z = std::cos(std::numbers::pi_v<T> *
                                 (i + T(0.75L)) / (kN + T(0.5L)));
        for (int it = 0; it < 100; ++it) {
            T p0 = T(1), p1 = z;
            for (int k = 2; k <= kN; ++k) {
                const T p2 =
                    ((2 * k - 1) * z * p1 - (k - 1) * p0) / k;
                p0 = p1; p1 = p2;
            }
            const T dp = kN * (z * p1 - p0) / (z * z - T(1));
            const T dz = p1 / dp;
            z -= dz;
            if (std::fabs(dz) <= T(1e-21L)) break;
        }
        T p0 = T(1), p1 = z;
        for (int k = 2; k <= kN; ++k) {
            const T p2 =
                ((2 * k - 1) * z * p1 - (k - 1) * p0) / k;
            p0 = p1; p1 = p2;
        }
        const T dp = kN * (z * p1 - p0) / (z * z - T(1));
        gx[i] = z;
        gw[i] = T(2) / ((T(1) - z * z) * dp * dp);
    }
        }
    };
    static const GL10 gl;
    const T* gx = gl.gx;
    const T* gw = gl.gw;
    // Round 518: panel grading by iterated multiplication instead
    // of a pow per break point (same geometric meshes).
    const T kInvSqrt2 = T(0.70710678118654752440084436210484903928483593768847L);
    const T kSqrt2 = T(1.41421356237309504880168872420969807856967187537695L);
    // Breakpoints: 2 + 2*~120 graded + 2*(81 transition +
    // up to 2*1500 fine transition, round 1086) < 8192.
    T pts[8192];
    int npts = 0;
    auto push = [&](T w) {
        if (npts < 8192) pts[npts++] = w;
    };
    push(T(0));
    push(T(1));
    for (T h = kInvSqrt2; h > T(1e-18L); h *= kInvSqrt2) {
        push(h);
        push(T(1) - h);
    }
    for (T z : {u, v}) {
        if (z < T(-1)) {
            // transition layer at w0 = |z|^(-1/L) in (0,1)
            const T w0 = std::pow(-z, T(-1) / L);
            T f = T(0x1p-20L);  // 2^(j/2), j = -40..40
            for (int j = -40; j <= 40; ++j, f *= kSqrt2) {
                const T w = w0 * f;
                if (w > T(0) && w < T(1)) push(w);
            }
            // Round 1086: for L > 4 (a < 1/2) the complex
            // roots of 1 + |z| w^L sit at angle pi/L from the
            // real axis, only ~w0 pi/L from the transition
            // point, so the sqrt(2)-graded panels next to w0
            // have half-width comparable to the singularity
            // distance and GL10 converges slowly there
            // (appellf1(0.05;2,3;-1e5,-2) was off by 1.45e-13
            // relative, (0.1;2,3;-1e5,-2) by 2.1e-14).  Add a
            // fine grading exp(j * 0.5/L) over f in [1/8, 8]:
            // panel half-width ~w0/(4L) against distance
            // ~w0 pi/L keeps the GL10 error under 1e-24 at
            // every L.  The point cap floors the step for
            // tiny a (L in the thousands), where the layer
            // also sits against w = 1.  L <= 4 and the z > 0
            // branch keep the old mesh bit-identical.
            if (L > T(4)) {
                const T lnr = std::max(T(0.5L) / L,
                    std::log(T(8)) / T(1500));
                const int jmax = static_cast<int>(
                    std::log(T(8)) / lnr);
                const T r = std::exp(lnr);
                T fw = std::exp(-lnr * T(jmax));
                for (int j = -jmax; j <= jmax; ++j, fw *= r) {
                    const T w = w0 * fw;
                    if (w > T(0) && w < T(1)) push(w);
                }
            }
        } else if (z > T(0)) {
            // branch point at w_s = z^(-1/L) > 1: grade toward
            // w = 1 on the scale d = w_s - 1 (u -> 1- layer)
            const T d = std::pow(z, T(-1) / L) - T(1);
            if (d > T(0)) {
                T f = T(0x1p-20L);  // 2^(j/2), j = -40..40
                for (int j = -40; j <= 40; ++j, f *= kSqrt2) {
                    const T w = T(1) - d * f;
                    if (w > T(0) && w < T(1)) push(w);
                }
            }
        }
    }
    std::sort(pts, pts + npts);
    T total = T(0);
    for (int pi = 0; pi + 1 < npts; ++pi) {
        const T x0 = pts[pi], x1 = pts[pi + 1];
        if (x1 - x0 <= T(0)) continue;
        const T mid = T(0.5L) * (x0 + x1), half = T(0.5L) * (x1 - x0);
        T sum = T(0);
        for (int i = 0; i < kN; ++i) {
            const T w = mid + half * gx[i];
            // Round 518: L is integer-valued (ceil), w > 0 and
            // 1-u*t, 1-v*t > 0 on the domain (u, v < 1, t in
            // [0,1]), so the small-rational-exponent fast paths
            // apply; generic exponents still go through pow.
            T t;
            if (L <= T(64)) {
                if constexpr (sizeof(T) > 8)
                    t = powi_ld(w, static_cast<int>(L));
                else
                    t = powi(w, static_cast<int>(L));
            } else {
                t = std::pow(w, L);
            }
            auto pwf = [](T base, T exp) -> T {
                if constexpr (sizeof(T) > 8)
                    return powl_fast_pos(base, exp);
                else
                    return pow_fast_pos(base, exp);
            };
            sum += gw[i] * L * pwf(w, L * a - T(1)) *
                   pwf(T(1) - u * t, -b1) *
                   pwf(T(1) - v * t, -b2);
        }
        total += half * sum;
    }
    return a * total;
}
inline long double appellf1_ld(long double a, long double b1,
                               long double b2, long double u,
                               long double v) {
    return appellf1_t<long double>(a, b1, b2, u, v);
}

}  // namespace
