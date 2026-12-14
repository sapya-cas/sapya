#pragma once
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <complex>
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

bool kVmath = true;  // CALC_VMATH=0 desliga as funcoes vetorizadas
double kTol = 1e-12;  // tolerância da quadratura (CALC_TOL)
bool kPrecise = false;  // modo preciso (CALC_PRECISE=1 / --precise): avaliação em
                        // long double (~19 dígitos) + quadratura em long double; mais
                        // lento que o padrão, com aviso ao usuário (item 9, parte 1)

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
              // v = 1 (Re) or 2 (Im); post-705 part 2 (round 506)
    SCHyp2F1  // Re/Im of 2F1(a,b;c;z) with symbolic (x-free) complex
              // parameters: a = Re z, b = Im z (children), n = index
              // into EngineBase::symCHypParams (ar,ai,br,bi,cr,ci
              // trees), v = 1 (Re) or 2 (Im); post-705 part 2
              // (round 508)
};
using Id = std::uint32_t;
constexpr Id NIL = ~Id{0};

struct Node {
    Op op;
    bool hasX;   // depende de x livre?
    bool hasY;   // depende de y livre? (y so existe dentro de solve2)
    int n;       // expoente (PowI) ou ordem (Int)
    Id a, b, c;  // filhos; Int: a=integrando, b=limite inferior, c=superior
    long double v;  // valor (Const): long double (item 9, parte 1) — o modo
                    // preciso dobra constantes em long double; no modo padrão
                    // o valor continua sendo o double de antes, exato
};

// Gauss-Kronrod 7/15 (constantes QUADPACK)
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

// pesos Kronrod/Gauss por "lane" (lane 0 = centro; 1+2j e 2+2j = ±XGK[j])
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

// Raiz real de base negativa para expoente fracionário com denominador ímpar.
// Ex: (-8)^(1/3) = -2, (-8)^(2/3) = 4, (-32)^(3/5) = -8.
// std::pow devolve NaN nesses casos (o domínio real dele é base >= 0 para
// expoente não-inteiro), e era isso que fazia (1-x)^(1/3) dar NaN para x > 1.
// Caminho comum sem custo extra: base >= 0 ou expoente inteiro vão direto
// para std::pow, com só um teste barato antes. Só a base negativa com
// expoente não-inteiro entra no ramo lento, onde se procura p/q, com
// q ímpar pequeno, tal que exp ≈ p/q. O literal 1/3 chega como double
// 0.3333333333333333 (erro ~2e-17); a tolerância 1e-12 é folgada sem
// confundir 0.34, 0.5 (q par) etc. com fração de denominador ímpar.
// (-|b|)^(p/q) = (-1)^p * |b|^(p/q), com q ímpar: p par -> +, p ímpar -> -.
// Denominador par (1/2, 1/4, ...) continua NaN, como deve ser no real.
inline double real_pow(double base, double exp) {
    // Round 518: small integer exponents by multiplication (any
    // base sign; powi keeps the inf/zero signs of std::pow), and
    // small rational exponents on a positive base via pow_fast_pos.
    // base == 0 keeps std::pow exactly (signed zero / pole signs).
    if (exp == std::floor(exp) && std::abs(exp) <= 16.0)
        return powi(base, static_cast<int>(exp));
    if (base > 0.0) return pow_fast_pos(base, exp);
    if (base == 0.0 || exp == std::floor(exp)) return std::pow(base, exp);
    if (!std::isfinite(exp)) return std::pow(base, exp);  // exp inf/nan: deixa a libm decidir
    // Aqui base < 0 e exp não-inteiro: std::pow devolveria NaN.
    for (int q = 3; q <= 31; q += 2) {
        const double pd = std::round(exp * q);
        if (pd == 0.0) continue;
        const long long p = static_cast<long long>(pd);
        if (std::abs(exp - static_cast<double>(p) / q) > 1e-12) continue;
        double mag;
        if (q == 3) {  // cbrt é exato nos casos inteiros: (-8)^(1/3) = -2, não -1.999...
            const double c = std::cbrt(-base);
            mag = powi(c, static_cast<int>(p));
        } else {
            mag = std::pow(-base, exp);
        }
        return (p % 2 != 0) ? -mag : mag;
    }
    return std::pow(base, exp);  // sem fração de denominador ímpar: NaN, como antes
}

constexpr long double kEulerGammaL = 0.57721566490153286060651209008240243104215933593992L;

// erfi(x) = (2/sqrt(pi)) * sum_{n>=0} x^(2n+1) / (n! (2n+1)).
// Todos os termos tem o sinal de x: sem cancelamento; converge para todo x.
inline long double erfi_ld(long double x) {
    if (x == 0.0L) return 0.0L;
    const long double x2 = x * x;
    long double term = x, sum = x;
    for (int n = 1; n < 10000; ++n) {
        term *= x2 * (2.0L * n - 1.0L) / (static_cast<long double>(n) * (2.0L * n + 1.0L));
        sum += term;
        if (std::fabs(term) <= 1e-19L * std::fabs(sum))
            return sum * (2.0L / std::sqrt(std::numbers::pi_v<long double>));
    }
    // Round 517 (speed item 4): honest cap -- a partial sum that
    // never met the convergence criterion is NaN, not a value.
    return std::numeric_limits<long double>::quiet_NaN();
}

// E1(y) = int_y^inf e^-t/t dt, y > 1: fracao continua (Lentz) de
// E1(y) = e^-y / (y+1 - 1/(y+3 - 4/(y+5 - 9/(...)))), b_n = y+2n-1, a_n = -n^2.
inline long double e1_cf_ld(long double y) {
    const long double tiny = 1e-30L;
    long double b = y + 1.0L;
    long double c = 1.0L / tiny;  // C_0 enorme (f_0 = 0): a_1/C_0 ~ 0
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

// Ei(x) = gamma + ln|x| + sum_{k>=1} x^k/(k*k!) para x > 0 (termos positivos,
// sem cancelamento); para x < 0, Ei(x) = -E1(-x): serie se -x <= 1, fracao
// continua se -x > 1 (a serie alternada perderia digitos por cancelamento).
inline long double ei_ld(long double x) {
    if (x == 0.0L) return -std::numeric_limits<long double>::infinity();
    if (x > 0.0L) {
        long double term = x, sum = x;  // k = 1
        for (int k = 2; k < 10000; ++k) {
            term *= x * (k - 1) / (1.0L * k * k);
            sum += term;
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

// E1(z) para |z| grande, z complexo: mesma fracao continua (Lentz) do
// e1_cf_ld real. E1(ix) = -Ci(x) + i*(Si(x) - pi/2), logo Ci(x) = -Re E1(ix)
// e Si(x) = pi/2 + Im E1(ix). Da precisao total em long double para |x| > 20,
// onde a serie perde digitos por cancelamento e a expansao assintotica em
// 1/x^2 fica em ~1e-11.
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

// Si(x) = int_0^x sin(t)/t dt (impar); Ci(x) = gamma + ln x + int_0^x (cos(t)-1)/t dt (par).
// Serie ate |x| <= 20: os termos de pico sao ~2e6 (x = 20), erro ~2e-13 no
// pior ponto da faixa; |x| <= 15 da ~2e-15. Acima de 20, E1(ix) pela fracao
// continua acima (precisao total).
inline long double si_ld(long double x) {
    if (x == 0.0L) return 0.0L;
    const long double ax = std::fabs(x);
    long double s;
    if (ax <= 20.0L) {
        // Si(x) = sum (-1)^n x^(2n+1)/((2n+1)(2n+1)!); termo_n/termo_{n-1} = -x^2(2n-1)/(2n(2n+1)^2)
        // Serie em ax (impar): o sinal volta no fim, como no ramo E1.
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
    } else {
        s = std::numbers::pi_v<long double> / 2.0L +
            std::imag(e1_cf_cld(std::complex<long double>(0.0L, ax)));
    }
    return x < 0.0L ? -s : s;
}

inline long double ci_ld(long double x) {
    if (x == 0.0L) return -std::numeric_limits<long double>::infinity();
    const long double ax = std::fabs(x);
    if (ax <= 20.0L) {
        // Ci(x) = gamma + ln x + sum_{n>=1} (-1)^n x^(2n)/(2n(2n)!);
        // termo_n/termo_{n-1} = -x^2 (n-1)/(2n^2(2n-1))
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
    return -std::real(e1_cf_cld(std::complex<long double>(0.0L, ax)));
}

// Li2(x) = sum_{k>=1} x^k/k^2, |x| <= 1/2 (serie direta; termos caem como x^k).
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

// dilog(x) = Li2(x) real: reflexao de Euler Li2(x) = pi^2/6 - Li2(1-x) - ln x ln(1-x)
// para 1/2 < x < 1; inversao Li2(x) = -Li2(1/x) - pi^2/6 - (1/2)ln^2(-x) (parte
// real para x > 1: pi^2/3 - Li2(1/x) - (1/2)ln^2 x); Li2(x) = (1/2)Li2(x^2) - Li2(-x)
// para -1 < x < -1/2. Recursao de profundidade <= 3.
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
    // x < -1: inversao (tudo real, -x > 0)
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

// Coeficientes da serie de Bernoulli de Cl2, c_n = (-1)^{n+1} B_{2n} /
// (2 (2n)! n (2n+1)), n = 1..40, pre-computados com mpmath a 50 digitos
// (rodada 86, item 9 parte 9). Todos positivos: a serie nao cancela.
// B_{2n} como razao exata estouraria a mantissa de 64 bits do long double
// em n grande; o coeficiente combinado cabe com folga (~1e-2 a ~1e-68).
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

// Cl2(x) = sum_{k>=1} sin(kx)/k^2, 2pi-periodica e impar. Para |x| <= pi:
// Cl2(x) = x(1 - ln|x|) + sum_{n>=1} c_n x^{2n+1}.
// Termos ~ (x/2pi)^{2n}/n^2: em |x| = pi caem como 4^-n; com n = 40 a cauda
// fica ~1e-28 (prototipo conferido contra mpmath.clsin a 50 digitos) e o
// erro passa a ser o arredondamento do long double (~1e-19). Antes (n = 20,
// B_{2n} como razoes) a cauda deixava ~5e-16 — era o piso de int(x*tan(x),1)
// no modo preciso (a primitiva avalia Cl2(pi) em F(0)).
inline long double clausen_ld(long double x) {
    if (x == 0.0L) return 0.0L;
    const long double pi = std::numbers::pi_v<long double>;
    long double r = std::fmod(x, 2.0L * pi);
    if (r > pi) r -= 2.0L * pi;
    else if (r < -pi) r += 2.0L * pi;
    if (r == 0.0L) return 0.0L;
    long double sum = r * (1.0L - std::log(std::fabs(r)));
    long double xpow = r * r * r;  // r^(2n+1), n = 1
    for (int n = 1; n <= 40; ++n) {
        sum += kClausenC[n - 1] * xpow;
        xpow *= r * r;
    }
    return sum;
}

// erfc(z) pela fracao continua de Laplace (A&S 7.1.14), valida para
// |arg z| < 3pi/4: sqrt(pi) e^{z^2} erfc(z) =
// 1/(z + (1/2)/(z + 1/(z + (3/2)/(z + 2/(z + ...))))), algoritmo de Lentz.
// Fresnel: C(x) + iS(x) = (1+i)/2 erf((1-i) sqrt(pi) x/2), logo o argumento
// cai em arg z = -pi/4 e a fracao converge em poucas dezenas de termos para
// |x| > 2,5 (conferido contra mpmath a ~1e-19; a 0,5 ainda converge, mas
// precisa de ~1400 termos — la a serie abaixo e mais rapida).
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

// Integrais de Fresnel C(x) = int_0^x cos(pi t^2/2) dt e
// S(x) = int_0^x sin(pi t^2/2) dt (impares; C/S -> +-1/2 quando x -> +-inf).
// Serie ate |x| <= 2,5 (termos de pico ~600, erro ~1e-16); acima disso, a
// fracao continua de Laplace acima (a serie perderia digitos por
// cancelamento: termos de pico ~1e8 em x = 4).
inline void fresnelCS_ld(long double x, long double &C, long double &S) {
    if (x == 0.0L) { C = 0.0L; S = 0.0L; return; }
    if (!std::isfinite(x)) { C = std::copysign(0.5L, x); S = std::copysign(0.5L, x); return; }
    const long double ax = std::fabs(x);
    long double c, s;
    if (ax <= 2.5L) {
        const long double p2 = std::numbers::pi_v<long double> / 2.0L;
        const long double x4 = ax * ax * ax * ax;
        // C: termo_n/termo_{n-1} = -(pi/2)^2 x^4 (4n-3)/((2n-1)(2n)(4n+1))
        long double tc = ax, sc = ax;
        bool convC = false;
        for (int n = 1; n < 1000; ++n) {
            tc *= -p2 * p2 * x4 * (4.0L * n - 3.0L) /
                  ((2.0L * n - 1.0L) * (2.0L * n) * (4.0L * n + 1.0L));
            sc += tc;
            if (std::fabs(tc) <= 1e-19L * std::fabs(sc)) { convC = true; break; }
        }
        // S: termo_n/termo_{n-1} = -(pi/2)^2 x^4 (4n-1)/((2n)(2n+1)(4n+3))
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
    if (x < 0.5L) return digamma_ld(1.0L - x) - pi / std::tan(pi * x);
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
        const long double sn = std::sin(pi * x);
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

// Regularized incomplete gamma P(a,x) and Q(a,x) = 1 - P, a > 0,
// x >= 0 (series / Lentz continued fraction, as in the statistics
// kernels of round 424, factored out here for reuse).
inline long double regGammaP_ld(long double a, long double x) {
    if (x <= 0) return 0;
    if (std::isinf(x)) return 1;
    const long double gln = std::lgamma(a);
    if (x < a + 1) {
        long double ap = a, sum = 1 / a, del = sum;
        for (int i = 0; i < 100000; ++i) {
            ap += 1; del *= x / ap; sum += del;
            if (std::fabs(del) < std::fabs(sum) * 1e-19L)
                return sum * std::exp(-x + a * std::log(x) - gln);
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
            return 1 - std::exp(-x + a * std::log(x) - gln) * h;
    }
    return std::numeric_limits<long double>::quiet_NaN();  // honest cap, round 517
}
inline long double regGammaQ_ld(long double a, long double x) {
    if (x <= 0) return 1;
    if (std::isinf(x)) return 0;
    if (x < a + 1) return 1 - regGammaP_ld(a, x);
    const long double gln = std::lgamma(a), tiny = 1e-290L;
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
            return std::exp(-x + a * std::log(x) - gln) * h;
    }
    return std::numeric_limits<long double>::quiet_NaN();  // honest cap, round 517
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
        if (reg == 0.0L) return CL(0.0L, 0.0L);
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
    const long double pi = std::numbers::pi_v<long double>;
    return CL(mag * std::cos(pi * a), mag * std::sin(pi * a));
}

// Regularized incomplete beta I_x(a,b), a,b > 0, x in [0,1]
// (continued fraction, as in round 424).
inline long double regBetaI_ld(long double a, long double b, long double x) {
    if (x <= 0) return 0;
    if (x >= 1) return 1;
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
    const long double bt = std::exp(std::lgamma(a + b) - std::lgamma(a) -
                                    std::lgamma(b) + a * std::log(x) +
                                    b * std::log1p(-x));
    if (x < (a + 1) / (a + b + 2)) return bt * betacf(a, b, x) / a;
    return 1 - bt * betacf(b, a, 1 - x) / b;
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
// duplication Li_s(z) = 2^{1-s} Li_s(z^2) - Li_s(-z).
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
    if (z < 0)  // -1 < z < -1/2: duplication
        return std::pow(2.0L, 1 - s) * polylog_ld(s, z * z) - polylog_ld(s, -z);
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
inline std::complex<long double> hyp2f1_series_cld(
        std::complex<long double> a, std::complex<long double> b,
        std::complex<long double> c, std::complex<long double> z) {
    std::complex<long double> term = 1.0L, sum = 1.0L;
    for (int n = 0; n < 100000; ++n) {
        term *= (a + static_cast<long double>(n)) *
                (b + static_cast<long double>(n)) /
                (c + static_cast<long double>(n)) /
                static_cast<long double>(n + 1) * z;
        sum += term;
        if (std::abs(term) <= std::abs(sum) * 1e-21L) return sum;
    }
    // Honest cap, round 517: seed is |z| <= 1/2 with bounded
    // parameters, so this only fires on a pathological parameter
    // set; a truncated sum would be a silent wrong value.
    const long double nan = std::numeric_limits<long double>::quiet_NaN();
    return {nan, nan};
}
inline std::complex<long double> hyp2f1_cld(
        std::complex<long double> a, std::complex<long double> b,
        std::complex<long double> c, std::complex<long double> z) {
    using CL = std::complex<long double>;
    auto nonposInt = [](CL w) {
        return w.imag() == 0 && w.real() <= 0 &&
               w.real() == std::floor(w.real());
    };
    if (nonposInt(a) || nonposInt(b)) {
        // Terminating polynomial (caller bounded the degree).
        const long double deg = nonposInt(a) && nonposInt(b)
            ? std::min(-a.real(), -b.real())
            : (nonposInt(a) ? -a.real() : -b.real());
        CL term = 1.0L, sum = 1.0L;
        for (long double n = 0; n < deg; ++n) {
            term *= (a + n) * (b + n) / (c + n) / (n + 1) * z;
            sum += term;
        }
        return sum;
    }
    if (z == CL(0.0L, 0.0L)) return CL(1.0L, 0.0L);
    const long double nan = std::numeric_limits<long double>::quiet_NaN();
    if (z == CL(1.0L, 0.0L)) return CL(nan, nan);  // round 514, above
    // Seed on the ray to z at |z0| = min(|z|, 1/2): series territory.
    const long double az = std::abs(z);
    CL z0 = az <= 0.5L ? z : z * (0.5L / az);
    CL y = hyp2f1_series_cld(a, b, c, z0);
    if (z0 == z) return y;
    CL yp = a * b / c * hyp2f1_series_cld(a + 1.0L, b + 1.0L, c + 1.0L, z0);
    // Path: straight to z, unless that crosses the cut [1,+inf) on the
    // real axis; then detour via 1/2 + i*s (s = side of z, +1 if z is
    // real > 1: principal value from above).
    std::vector<CL> path;
    auto crossesCut = [](CL p, CL q) {
        // Segment p->q meets {Im = 0, Re >= 1}?
        if ((p.imag() > 0) == (q.imag() > 0) && p.imag() != 0 && q.imag() != 0)
            return false;
        if (p.imag() == q.imag()) return p.imag() == 0 &&
            std::max(p.real(), q.real()) >= 1.0L;
        const long double t = p.imag() / (p.imag() - q.imag());
        if (t < 0 || t > 1) return false;
        return p.real() + t * (q.real() - p.real()) >= 1.0L;
    };
    if (crossesCut(z0, z)) {
        const long double s = z.imag() > 0 ? 1.0L : -1.0L;
        path.push_back(CL(0.5L, s));
        path.push_back(CL(1.5L, s));
    }
    path.push_back(z);
    constexpr int kOrder = 48;
    for (CL target : path) {
        for (int guard = 0; z0 != target; ++guard) {
            if (guard >= 10000) return CL(nan, nan);
            const CL delta = target - z0;
            const long double radius =
                std::min(std::abs(z0), std::abs(CL(1.0L, 0.0L) - z0));
            if (!(radius > 0.0L)) return CL(nan, nan);
            const long double stepMax = 0.45L * radius;
            const CL h = std::abs(delta) <= stepMax
                ? delta : delta * (stepMax / std::abs(delta));
            if (z0 + h == z0) return CL(nan, nan);  // step underflowed
            // Taylor coefficients u[0..kOrder] of y at z0 from the ODE.
            // (A + B t - t^2) y'' + (D + E t) y' - ab y = 0 with
            // A = z0(1-z0), B = 1-2z0, D = c-(a+b+1)z0, E = -(a+b+1).
            const CL A = z0 * (1.0L - z0), B = 1.0L - 2.0L * z0;
            const CL D = c - (a + b + 1.0L) * z0, E = -(a + b + 1.0L);
            CL u[kOrder + 1];
            u[0] = y; u[1] = yp;
            for (int n = 0; n + 2 <= kOrder; ++n) {
                const long double nn = static_cast<long double>(n);
                u[n + 2] = (-B * (nn + 1) * nn * u[n + 1]
                            + (nn - 1) * nn * u[n]
                            - D * (nn + 1) * u[n + 1]
                            - E * nn * u[n]
                            + a * b * u[n])
                           / (A * (nn + 2) * (nn + 1));
            }
            CL ny = u[kOrder], nyp = u[kOrder] * static_cast<long double>(kOrder);
            for (int n = kOrder - 1; n >= 1; --n) {
                ny = ny * h + u[n];
                nyp = nyp * h + u[n] * static_cast<long double>(n);
            }
            ny = ny * h + u[0];
            y = ny; yp = nyp; z0 += h;
        }
    }
    return y;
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
inline long double appellf1_ld(long double a, long double b1,
                               long double b2, long double u,
                               long double v) {
    const long double nan = std::numeric_limits<long double>::quiet_NaN();
    if (!std::isfinite(a) || !std::isfinite(b1) || !std::isfinite(b2) ||
        !std::isfinite(u) || !std::isfinite(v) || a <= 0.0L ||
        u >= 1.0L || v >= 1.0L)
        return nan;
    if (u == 0.0L && v == 0.0L) return 1.0L;
    const long double L = std::max(1.0L, std::ceil(2.0L / a));
    // 10-point Gauss-Legendre nodes/weights on [-1,1] by Newton on
    // the Legendre recurrence (long double). Round 518 (speed
    // item 5): cached in a static -- the nodes are constants, and
    // recomputing them (Newton + cosl) on every call was pure
    // overhead in the sampled-derivative gate of the Appell rule
    // and in every F(x) evaluation. Same values, computed once.
    constexpr int kN = 10;
    struct GL10 {
        long double gx[kN], gw[kN];
        GL10() {
    for (int i = 0; i < kN; ++i) {
        long double z = std::cos(std::numbers::pi_v<long double> *
                                 (i + 0.75L) / (kN + 0.5L));
        for (int it = 0; it < 100; ++it) {
            long double p0 = 1.0L, p1 = z;
            for (int k = 2; k <= kN; ++k) {
                const long double p2 =
                    ((2.0L * k - 1.0L) * z * p1 - (k - 1.0L) * p0) / k;
                p0 = p1; p1 = p2;
            }
            const long double dp = kN * (z * p1 - p0) / (z * z - 1.0L);
            const long double dz = p1 / dp;
            z -= dz;
            if (std::fabs(dz) <= 1e-21L) break;
        }
        long double p0 = 1.0L, p1 = z;
        for (int k = 2; k <= kN; ++k) {
            const long double p2 =
                ((2.0L * k - 1.0L) * z * p1 - (k - 1.0L) * p0) / k;
            p0 = p1; p1 = p2;
        }
        const long double dp = kN * (z * p1 - p0) / (z * z - 1.0L);
        gx[i] = z;
        gw[i] = 2.0L / ((1.0L - z * z) * dp * dp);
    }
        }
    };
    static const GL10 gl;
    const long double* gx = gl.gx;
    const long double* gw = gl.gw;
    // Round 518: panel grading by iterated multiplication instead
    // of a powl per break point (same geometric meshes).
    const long double kInvSqrt2 = 0.70710678118654752440084436210484903928483593768847L;
    const long double kSqrt2 = 1.41421356237309504880168872420969807856967187537695L;
    std::vector<long double> pts{0.0L, 1.0L};
    for (long double h = kInvSqrt2; h > 1e-18L; h *= kInvSqrt2) {
        pts.push_back(h);
        pts.push_back(1.0L - h);
    }
    for (long double z : {u, v}) {
        if (z < -1.0L) {
            // transition layer at w0 = |z|^(-1/L) in (0,1)
            const long double w0 = std::pow(-z, -1.0L / L);
            long double f = 0x1p-20L;  // 2^(j/2), j = -40..40
            for (int j = -40; j <= 40; ++j, f *= kSqrt2) {
                const long double w = w0 * f;
                if (w > 0.0L && w < 1.0L) pts.push_back(w);
            }
        } else if (z > 0.0L) {
            // branch point at w_s = z^(-1/L) > 1: grade toward
            // w = 1 on the scale d = w_s - 1 (u -> 1- layer)
            const long double d = std::pow(z, -1.0L / L) - 1.0L;
            if (d > 0.0L) {
                long double f = 0x1p-20L;  // 2^(j/2), j = -40..40
                for (int j = -40; j <= 40; ++j, f *= kSqrt2) {
                    const long double w = 1.0L - d * f;
                    if (w > 0.0L && w < 1.0L) pts.push_back(w);
                }
            }
        }
    }
    std::sort(pts.begin(), pts.end());
    long double total = 0.0L;
    for (std::size_t pi = 0; pi + 1 < pts.size(); ++pi) {
        const long double x0 = pts[pi], x1 = pts[pi + 1];
        if (x1 - x0 <= 0.0L) continue;
        const long double mid = 0.5L * (x0 + x1), half = 0.5L * (x1 - x0);
        long double sum = 0.0L;
        for (int i = 0; i < kN; ++i) {
            const long double w = mid + half * gx[i];
            // Round 518: L is integer-valued (ceil), w > 0 and
            // 1-u*t, 1-v*t > 0 on the domain (u, v < 1, t in
            // [0,1]), so the small-rational-exponent fast paths
            // apply; generic exponents still go through powl.
            const long double t = L <= 64.0L
                ? powi_ld(w, static_cast<int>(L)) : std::pow(w, L);
            sum += gw[i] * L * powl_fast_pos(w, L * a - 1.0L) *
                   powl_fast_pos(1.0L - u * t, -b1) *
                   powl_fast_pos(1.0L - v * t, -b2);
        }
        total += half * sum;
    }
    return a * total;
}

}  // namespace
