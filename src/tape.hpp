#pragma once
#include "symbolic.hpp"
#include "vmath.hpp"

namespace {

thread_local bool kVexp = false;     // vectorised exp/ln (on the A76 Bionic's libm won: off by default)
thread_local bool kVscalar = false;  // fast scalar sin/cos/atan/tan/tanh on the scalar path (L=1)
thread_local bool kCheb = true;      // inner integrals (upper limit = x) approximated by Chebyshev
constexpr int kChebAfter = 100;  // only builds after this many direct evaluations
constexpr int kChebSplits = 10;  // and the outer integral has already subdivided at least this much (it will continue)

// ---------------- tape (bytecode) with CSE and batched execution ----------------
constexpr int LW = 16;  // lanes per register

enum class I : std::uint8_t {
    LoadX, LoadC,
    Add, Sub, Mul, Div, AddC, MulC, SubCR, DivC, DivCR,
    Neg, Sq, PowI, PowC, PowCR, PowRR, Poly,
    Sin, Cos, Tan, Exp, Ln, Sqrt, Abs, Atan, Sinh, Cosh, Tanh, Asin, Acos, Erf, Cbrt,
    Erfi, Ei, Li,
    Si, Ci, Dilog, Clausen,
    FresnelC, FresnelS,
    Asinh, Acosh, Atanh, Log1p, Expm1, Hypot, Atan2, Max, Min, Floor,
    Int
};

struct Ins {
    I op;
    std::uint8_t cheb;  // Int: constant lower limit and upper = x
    int n;
    std::uint32_t dst, a, b, c;
    double imm;
    double period = 0;  // Int: common period of sin/cos(a*x+b) factors (round 562), 0 = none
    std::uint32_t node = 0;  // Int: integrand tree id (long-double period blocks)
};
struct Prog {
    std::vector<Ins> code;
    std::uint32_t nregs = 0, out = 0;
    std::vector<double> coefs;  // Poly coefficients (lowest degree first)
};

struct Tape {
    Engine& e;
    std::vector<Prog> progs;
    std::vector<double> arena;
    std::size_t sp = 0;
    std::vector<std::uint8_t> pst;  // memo: is the node a sum of monomials? (0 ?, 1 yes, 2 no)

    struct Cheb { int state = 0; int uses = 0; double A = 0, B = 0; std::vector<double> a; };
    struct Act { bool on = false; double A = 0, B = 0; int splits = 0; };
    std::vector<Act> act;                   // per programme: integrating by quadrature right now?
    std::vector<std::vector<Cheb>> chebs;   // per programme, per instruction
    std::vector<std::uint8_t> hasCheb;
    int intDepth = 0;  // quadrature nesting depth (rounds 912/923: initial panels per level)
    long relWork = 0;  // round 929: shared relative-subdivision budget (see engine.hpp)
    bool relCharge(std::uint32_t pi) {
        int rem = pi < progNest.size() ? progNest[pi] : 0;
        if (rem > 2) rem = 2;
        long charge = 1;
        for (int i = 0; i < rem; ++i) charge *= 100;
        if (relWork < charge) return false;
        relWork -= charge;
        return true;
    }
    std::vector<int> progNest;  // per programme: deepest Int nesting inside it (round 923)

    using Key = std::tuple<int, int, std::uint32_t, std::uint32_t, std::uint32_t, std::uint64_t>;
    struct Sc {
        std::uint32_t pi;
        std::unordered_map<Id, std::uint32_t> byNode;
        std::map<Key, std::uint32_t> memo;
    };

    Tape(Engine& en, Id root) : e(en) {
        pst.assign(e.t.size(), 0);
        progs.emplace_back();
        Sc sc{0, {}, {}};
        progs[0].out = comp(root, sc);
        std::size_t total = LW;
        for (const Prog& p : progs) total += static_cast<std::size_t>(p.nregs) * LW;
        arena.assign(total, 0.0);
        act.assign(progs.size(), Act{});
        chebs.resize(progs.size());
        hasCheb.assign(progs.size(), 0);
        for (std::size_t i = 0; i < progs.size(); ++i) {
            chebs[i].resize(progs[i].code.size());
            for (const Ins& ins : progs[i].code)
                if (ins.op == I::Int && ins.cheb) hasCheb[i] = 1;
        }
        progNest.assign(progs.size(), -1);
        std::function<int(std::uint32_t)> nest = [&](std::uint32_t pi) -> int {
            if (progNest[pi] >= 0) return progNest[pi];
            progNest[pi] = 0;  // cycle guard (programmes form a DAG)
            int d = 0;
            for (const Ins& ins : progs[pi].code)
                if (ins.op == I::Int) d = std::max(d, 1 + nest(ins.c));
            progNest[pi] = d;
            return d;
        };
        for (std::size_t i = 0; i < progs.size(); ++i) nest(static_cast<std::uint32_t>(i));
    }

    std::uint32_t emit(Sc& sc, I op, std::uint32_t a, std::uint32_t b, std::uint32_t c, int n, double imm) {
        std::uint64_t bits;
        std::memcpy(&bits, &imm, sizeof bits);
        const Key k{static_cast<int>(op), n, a, b, c, bits};
        if (auto it = sc.memo.find(k); it != sc.memo.end()) return it->second;
        Prog& p = progs[sc.pi];
        const std::uint32_t r = p.nregs++;
        p.code.push_back({op, 0, n, r, a, b, c, imm});
        sc.memo.emplace(k, r);
        return r;
    }

    // sum of monomials c*x^k (already-expanded form): Horner is never worse than that.
    // Factored forms like (x-1)^8 do NOT enter: expanding loses precision near the roots.
    // A product of linear factors only folds into Poly if the coefficients
    // are all the same sign (no cancellation in Horner) and the degree is
    // small (<= 16): (x+1)*(x+2)*... enters, (x-1)^8 (alternating signs)
    // stays out, as before. A power of a polynomial does NOT enter: folding
    // (x^2+9x)^2 changed the rounding of u and sin(u) near the root
    // amplified the error in --rand (2.44e-14 -> 7.05e-13, reverted).
    bool mulFoldOk(Id i) {
        std::vector<double> co;
        if (!e.polyCoef(i, co)) return false;
        while (co.size() > 1 && co.back() == 0) co.pop_back();
        if (co.size() < 2 || co.size() > 17) return false;  // degree <= 16
        bool pos = false, neg = false;
        for (double v : co) { if (v > 0) pos = true; else if (v < 0) neg = true; }
        return !(pos && neg);
    }
    // product of linear factors (x+a) only? (x+9)*x folds to Horner
    // bit-equal to the factored form; whereas (x^2+9x)^2 as Poly changes the rounding
    // of u and sin(u) near the root amplifies the error (~1e-13 in --rand).
    bool isLinProd(Id i) {
        const Node nd = e.t[i];
        if (nd.op == Op::Mul) return isLinProd(nd.a) && isLinProd(nd.b);
        std::vector<double> co;
        if (!e.polyCoef(i, co)) return false;
        while (co.size() > 1 && co.back() == 0) co.pop_back();
        return co.size() <= 2;
    }
    bool isPoly(Id i) {
        std::uint8_t& st = pst[i];
        if (st) return st == 1;
        const Node nd = e.t[i];
        bool r = false;
        switch (nd.op) {
            case Op::Const: case Op::Var: r = true; break;
            case Op::PowI: r = nd.n >= 0 && nd.n <= 32 && e.t[nd.a].op == Op::Var; break;
            case Op::Neg: r = isPoly(nd.a); break;
            case Op::Add: case Op::Sub: r = isPoly(nd.a) && isPoly(nd.b); break;
            case Op::Mul:
                r = (!e.t[nd.a].hasX && isPoly(nd.b)) || (!e.t[nd.b].hasX && isPoly(nd.a)) ||
                    (isPoly(nd.a) && isPoly(nd.b) && isLinProd(i) && mulFoldOk(i)); break;
            case Op::Div: r = !e.t[nd.b].hasX && isPoly(nd.a); break;
            default: r = false; break;
        }
        pst[i] = r ? 1 : 2;
        return r;
    }

    std::uint32_t comp(Id id, Sc& sc) {
        if (auto it = sc.byNode.find(id); it != sc.byNode.end()) return it->second;
        const Node nd = e.t[id];
        // polynomial subtree in x -> ONE instruction (Horner with FMA)
        if (nd.hasX && (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul || nd.op == Op::PowI ||
                        nd.op == Op::Div || nd.op == Op::Neg) && isPoly(id)) {
            std::vector<double> co;
            if (e.polyCoef(id, co)) {
                while (co.size() > 1 && co.back() == 0) co.pop_back();
                if (co.size() >= 2) {
                    const std::uint32_t xr = emit(sc, I::LoadX, 0, 0, 0, 0, 0.0);
                    Prog& P = progs[sc.pi];
                    const std::uint32_t off = static_cast<std::uint32_t>(P.coefs.size());
                    P.coefs.insert(P.coefs.end(), co.begin(), co.end());
                    const std::uint32_t r = emit(sc, I::Poly, xr, 0, off, static_cast<int>(co.size()) - 1, 0.0);
                    sc.byNode.emplace(id, r);
                    return r;
                }
            }
        }
        auto isc = [&](Id x) { return e.t[x].op == Op::Const; };  // Param is !hasX but not a numeric constant
        auto cv = [&](Id x) { return e.t[x].v; };
        std::uint32_t r = 0;
        switch (nd.op) {
            case Op::Const: r = emit(sc, I::LoadC, 0, 0, 0, 0, nd.v); break;
            case Op::Var: r = emit(sc, I::LoadX, 0, 0, 0, 0, 0.0); break;
            case Op::Param: r = emit(sc, I::LoadC, 0, 0, 0, 0, static_cast<double>(e.paramVals[static_cast<std::size_t>(nd.n)])); break;
            case Op::Add:
                if (isc(nd.a)) { auto b = comp(nd.b, sc); r = emit(sc, I::AddC, b, 0, 0, 0, cv(nd.a)); }
                else if (isc(nd.b)) { auto a = comp(nd.a, sc); r = emit(sc, I::AddC, a, 0, 0, 0, cv(nd.b)); }
                else { auto a = comp(nd.a, sc), b = comp(nd.b, sc); if (a > b) std::swap(a, b); r = emit(sc, I::Add, a, b, 0, 0, 0.0); }
                break;
            case Op::Sub:
                if (isc(nd.b)) { auto a = comp(nd.a, sc); r = emit(sc, I::AddC, a, 0, 0, 0, -cv(nd.b)); }
                else if (isc(nd.a)) { auto b = comp(nd.b, sc); r = emit(sc, I::SubCR, b, 0, 0, 0, cv(nd.a)); }
                else { auto a = comp(nd.a, sc), b = comp(nd.b, sc); r = emit(sc, I::Sub, a, b, 0, 0, 0.0); }
                break;
            case Op::Mul:
                if (isc(nd.a)) { auto b = comp(nd.b, sc); r = emit(sc, I::MulC, b, 0, 0, 0, cv(nd.a)); }
                else if (isc(nd.b)) { auto a = comp(nd.a, sc); r = emit(sc, I::MulC, a, 0, 0, 0, cv(nd.b)); }
                else { auto a = comp(nd.a, sc), b = comp(nd.b, sc); if (a > b) std::swap(a, b); r = emit(sc, I::Mul, a, b, 0, 0, 0.0); }
                break;
            case Op::Div:
                if (isc(nd.b)) { auto a = comp(nd.a, sc); r = emit(sc, I::DivC, a, 0, 0, 0, cv(nd.b)); }
                else if (isc(nd.a)) { auto b = comp(nd.b, sc); r = emit(sc, I::DivCR, b, 0, 0, 0, cv(nd.a)); }
                else { auto a = comp(nd.a, sc), b = comp(nd.b, sc); r = emit(sc, I::Div, a, b, 0, 0, 0.0); }
                break;
            case Op::Neg: { auto a = comp(nd.a, sc); r = emit(sc, I::Neg, a, 0, 0, 0, 0.0); break; }
            case Op::PowI: {
                auto a = comp(nd.a, sc);
                r = nd.n == 2 ? emit(sc, I::Sq, a, 0, 0, 0, 0.0) : emit(sc, I::PowI, a, 0, 0, nd.n, 0.0);
                break;
            }
            case Op::Pow:
                if (isc(nd.b)) { auto a = comp(nd.a, sc); r = emit(sc, I::PowC, a, 0, 0, 0, cv(nd.b)); }
                else if (isc(nd.a)) { auto b = comp(nd.b, sc); r = emit(sc, I::PowCR, b, 0, 0, 0, cv(nd.a)); }
                else { auto a = comp(nd.a, sc), b = comp(nd.b, sc); r = emit(sc, I::PowRR, a, b, 0, 0, 0.0); }
                break;
            case Op::Hypot: case Op::Atan2: case Op::Max: case Op::Min: {
                auto a = comp(nd.a, sc), b = comp(nd.b, sc);
                const I op = nd.op == Op::Hypot ? I::Hypot : nd.op == Op::Atan2 ? I::Atan2 : nd.op == Op::Max ? I::Max : I::Min;
                r = emit(sc, op, a, b, 0, 0, 0.0);
                break;
            }
            case Op::Pw:  // no tape form yet: tree evaluation (like pint)
                throw std::runtime_error("piecewise: no tape, evaluate the tree");
            case Op::Dirac:  // no tape form: tree evaluation (0 a.e.)
                throw std::runtime_error("DiracDelta: no tape, evaluate the tree");
            case Op::Hyp2F1:  // no tape form: tree evaluation (round 486)
                throw std::runtime_error("chyp2f1: no tape, evaluate the tree");
            case Op::CDilog:  // no tape form: tree evaluation (round 491)
                throw std::runtime_error("cdilog: no tape, evaluate the tree");
            case Op::CGammaInc:  // no tape form: tree evaluation (round 506)
                throw std::runtime_error("cgammainc: no tape, evaluate the tree");
            case Op::AppellF1:  // no tape form: tree evaluation (round 494)
                throw std::runtime_error("appellf1: no tape, evaluate the tree");
            case Op::SHyp2F1:  // no tape form: tree evaluation (round 499)
                throw std::runtime_error("hyp2f1: no tape, evaluate the tree");
            case Op::SBessel:  // no tape form: tree evaluation (round 594)
                throw std::runtime_error("bessel: no tape, evaluate the tree");
            case Op::SHyp1F1:  // no tape form: tree evaluation (round 596)
                throw std::runtime_error("hyp1f1: no tape, evaluate the tree");
            case Op::LambertW:  // no tape form: tree evaluation (round 642)
            case Op::LambertWm1:  // idem (round 649)
                throw std::runtime_error("lambertw: no tape, evaluate the tree");
            case Op::SCHyp2F1:  // no tape form: tree evaluation (round 508)
                throw std::runtime_error("schyp2f1: no tape, evaluate the tree");
            case Op::Int: {
                if (nd.n < 0) throw std::runtime_error("pint: no tape, evaluate the tree");
                const auto lo = comp(nd.b, sc), hi = comp(nd.c, sc);
                progs.emplace_back();
                const std::uint32_t pi2 = static_cast<std::uint32_t>(progs.size() - 1);
                Sc sub{pi2, {}, {}};
                const std::uint32_t out = comp(nd.a, sub);
                progs[pi2].out = out;
                double inv = 1.0;
                for (int k = 2; k < nd.n; ++k) inv /= k;
                r = emit(sc, I::Int, lo, hi, pi2, nd.n, inv);
                if (nd.n == 1) {
                    progs[sc.pi].code[r].period = static_cast<double>(e.oscPeriod(nd.a));
                    progs[sc.pi].code[r].node = nd.a;
                }
                if (e.t[nd.c].op == Op::Var && !e.t[nd.b].hasX) progs[sc.pi].code[r].cheb = 1;
                break;
            }
            default: {
                I op = I::Sin;
                switch (nd.op) {
                    case Op::Sin: op = I::Sin; break;
                    case Op::Cos: op = I::Cos; break;
                    case Op::Tan: op = I::Tan; break;
                    case Op::Exp: op = I::Exp; break;
                    case Op::Ln: op = I::Ln; break;
                    case Op::Sqrt: op = I::Sqrt; break;
                    case Op::Abs: op = I::Abs; break;
                    case Op::Atan: op = I::Atan; break;
                    case Op::Sinh: op = I::Sinh; break;
                    case Op::Cosh: op = I::Cosh; break;
                    case Op::Tanh: op = I::Tanh; break;
                    case Op::Asin: op = I::Asin; break;
                    case Op::Acos: op = I::Acos; break;
                    case Op::Erf: op = I::Erf; break;
                    case Op::Erfi: op = I::Erfi; break;
                    case Op::Ei: op = I::Ei; break;
                    case Op::Li: op = I::Li; break;
                    case Op::Si: op = I::Si; break;
                    case Op::Ci: op = I::Ci; break;
                    case Op::Dilog: op = I::Dilog; break;
                    case Op::Clausen: op = I::Clausen; break;
                    case Op::FresnelC: op = I::FresnelC; break;
                    case Op::FresnelS: op = I::FresnelS; break;
                    case Op::Asinh: op = I::Asinh; break;
                    case Op::Acosh: op = I::Acosh; break;
                    case Op::Atanh: op = I::Atanh; break;
                    case Op::Log1p: op = I::Log1p; break;
                    case Op::Expm1: op = I::Expm1; break;
                    case Op::Floor: op = I::Floor; break;
                    default: op = I::Cbrt; break;
                }
                auto a = comp(nd.a, sc);
                r = emit(sc, op, a, 0, 0, 0, 0.0);
            }
        }
        sc.byNode.emplace(id, r);
        return r;
    }

    // runs programme pi at L points (L <= LW); returns a pointer to the output
    const double* run(std::uint32_t pi, const double* xs, int L) {
        return L == 1 ? runImpl<true>(pi, xs, 1) : runImpl<false>(pi, xs, L);
    }
    template <bool S>
    const double* runImpl(std::uint32_t pi, const double* xs, int L) {
        const int Lc = S ? 1 : L;
        // scalar: DENSE registers (stride 1) — only lane 0 is live, and with
        // stride 16 the registers were spread over nregs*128 bytes.
        // The arena slice is already reserved per call (sp), so nested
        // calls (Int) keep their own slices; the batch (S=false)
        // keeps stride LW, bit-equal to before.
        constexpr int ST = S ? 1 : LW;
        const Prog& P = progs[pi];
        const std::size_t save = sp;
        double* R = arena.data() + sp;
        sp += static_cast<std::size_t>(P.nregs) * LW;
#define LN for (int l = 0; l < Lc; ++l)
#define TRANS(F, V) /* sin, cos, atan */                                  \
    if constexpr (S) { if (kVscalar) { V(d, a, 1); } else { LN d[l] = F(a[l]); } } \
    else if (kVmath) { V(d, a, L); }                                       \
    else { LN d[l] = F(a[l]); }
#define TRANSE(F, V) /* exp, ln */                                         \
    if constexpr (S) { LN d[l] = F(a[l]); }                                \
    else if (kVmath && kVexp) { V(d, a, L); }                              \
    else { LN d[l] = F(a[l]); }
        const Ins* code = P.code.data();
        const std::size_t ni = P.code.size();
        // Round 910 (scalar L=1 recovery): sin/cos/tan of the same
        // argument each ran a full ssincos2 range reduction
        // (sin(x)+cos(x)+tan(x) paid it three times). Cache the
        // last (arg, sin, cos) pair in this run; a hit returns the
        // identical bits ssincos2/stan would have produced, so
        // results are bit-equal and only the redundant reductions
        // disappear. Bit comparison keeps -0.0 distinct from 0.0.
        // Scalar only; the batch path is untouched.
        double scX = 0, scSn = 0, scCs = 0;
        bool scOk = false;
        auto sincosCached = [&](double x, double& sn, double& cs) {
            if (scOk && std::bit_cast<std::uint64_t>(x) ==
                            std::bit_cast<std::uint64_t>(scX)) {
                sn = scSn; cs = scCs; return;
            }
            ssincos2(x, sn, cs);
            scX = x; scSn = sn; scCs = cs; scOk = true;
        };
        for (std::size_t ip = 0; ip < ni; ++ip) {
            const Ins& s = code[ip];
            double* __restrict d = R + static_cast<std::size_t>(s.dst) * ST;
            const double* a = R + static_cast<std::size_t>(s.a) * ST;
            const double* b = R + static_cast<std::size_t>(s.b) * ST;
            const double im = s.imm;
            switch (s.op) {
                case I::LoadX: LN d[l] = xs[l]; break;
                case I::LoadC: LN d[l] = im; break;
                case I::Add: LN d[l] = a[l] + b[l]; break;
                case I::Sub: LN d[l] = a[l] - b[l]; break;
                case I::Mul: LN d[l] = a[l] * b[l]; break;
                case I::Div: LN d[l] = a[l] / b[l]; break;
                case I::AddC: LN d[l] = a[l] + im; break;
                case I::MulC: LN d[l] = a[l] * im; break;
                case I::SubCR: LN d[l] = im - a[l]; break;
                case I::DivC: LN d[l] = a[l] / im; break;
                case I::DivCR: LN d[l] = im / a[l]; break;
                case I::Neg: LN d[l] = -a[l]; break;
                case I::Sq: LN d[l] = a[l] * a[l]; break;
                case I::PowI: { const int n = s.n; LN d[l] = powi(a[l], n); break; }
                case I::PowC: {  // 1/3 and 2/3 with base < 0: direct cbrt, bit-equal to real_pow
                    if (im == 1.0 / 3.0) { LN d[l] = a[l] < 0.0 ? -std::cbrt(-a[l]) : std::pow(a[l], im); break; }
                    if (im == 2.0 / 3.0) { LN d[l] = a[l] < 0.0 ? ([](double v) { const double c = std::cbrt(v); return c * c; })(-a[l]) : std::pow(a[l], im); break; }
                    LN d[l] = real_pow(a[l], im); break;
                }
                case I::PowCR: LN d[l] = real_pow(im, a[l]); break;
                case I::PowRR: LN d[l] = real_pow(a[l], b[l]); break;
                case I::Poly: {
                    const double* cf = P.coefs.data() + s.c;
                    const int deg = s.n;
                    LN d[l] = cf[deg];
                    for (int k = deg - 1; k >= 0; --k) {
                        const double ck = cf[k];
                        LN d[l] = d[l] * a[l] + ck;
                    }
                    break;
                }
                case I::Sin:
                    if constexpr (S) {
                        if (kVscalar) { double sn, cs; sincosCached(a[0], sn, cs); d[0] = sn; }
                        else d[0] = std::sin(a[0]);
                    } else TRANS(std::sin, vsin)
                    break;
                case I::Cos:
                    if constexpr (S) {
                        if (kVscalar) { double sn, cs; sincosCached(a[0], sn, cs); d[0] = cs; }
                        else d[0] = std::cos(a[0]);
                    } else TRANS(std::cos, vcos)
                    break;
                case I::Tan:
                    if constexpr (S) {
                        if (!kVscalar || !(std::abs(a[0]) < 1.0e6)) d[0] = std::tan(a[0]);
                        else {
                            double sn, cs; sincosCached(a[0], sn, cs);
                            d[0] = std::abs(cs) < 0.02 ? std::tan(a[0]) : sn / cs;
                        }
                    } else { LN d[l] = std::tan(a[l]); }
                    break;
                case I::Exp: TRANSE(std::exp, vexp) break;
                case I::Ln: TRANSE(std::log, vlog) break;
                case I::Sqrt: LN d[l] = std::sqrt(a[l]); break;
                case I::Abs: LN d[l] = std::abs(a[l]); break;
                case I::Floor: LN d[l] = std::floor(a[l]); break;
                case I::Atan: TRANS(std::atan, vatan) break;
                case I::Sinh: LN d[l] = std::sinh(a[l]); break;
                case I::Cosh: LN d[l] = std::cosh(a[l]); break;
                case I::Tanh: if constexpr (S) { d[0] = kVscalar ? stanh(a[0]) : std::tanh(a[0]); } else { LN d[l] = std::tanh(a[l]); } break;
                case I::Asin: LN d[l] = std::asin(a[l]); break;
                case I::Acos: LN d[l] = std::acos(a[l]); break;
                case I::Erf: LN d[l] = std::erf(a[l]); break;
                case I::Erfi: LN d[l] = static_cast<double>(erfi_ld(a[l])); break;
                case I::Ei: LN d[l] = static_cast<double>(ei_ld(a[l])); break;
                case I::Li: LN d[l] = static_cast<double>(li_ld(a[l])); break;
                case I::Si: LN d[l] = static_cast<double>(si_ld(a[l])); break;
                case I::Ci: LN d[l] = static_cast<double>(ci_ld(a[l])); break;
                case I::Dilog: LN d[l] = static_cast<double>(dilog_ld(a[l])); break;
                case I::Clausen: LN d[l] = static_cast<double>(clausen_ld(a[l])); break;
                case I::FresnelC: LN d[l] = static_cast<double>(fresnelC_ld(a[l])); break;
                case I::FresnelS: LN d[l] = static_cast<double>(fresnelS_ld(a[l])); break;
                case I::Cbrt: LN d[l] = std::cbrt(a[l]); break;
                case I::Asinh: LN d[l] = std::asinh(a[l]); break;
                case I::Acosh: LN d[l] = std::acosh(a[l]); break;
                case I::Atanh: LN d[l] = std::atanh(a[l]); break;
                case I::Log1p: LN d[l] = std::log1p(a[l]); break;
                case I::Expm1: LN d[l] = std::expm1(a[l]); break;
                case I::Hypot: LN d[l] = std::hypot(a[l], b[l]); break;
                case I::Atan2: LN d[l] = std::atan2(a[l], b[l]); break;
                case I::Max: LN d[l] = std::fmax(a[l], b[l]); break;
                case I::Min: LN d[l] = std::fmin(a[l], b[l]); break;
                case I::Int: LN d[l] = intLane(pi, ip, s, a[l], b[l]); break;
            }
        }
#undef TRANSE
#undef TRANS
#undef LN
        sp = save;
        return R + static_cast<std::size_t>(P.out) * ST;
    }

    // map: 0 none | 1 [base,inf) | 2 (-inf,base] | 3 (-inf,inf)  (see Engine::Ctx)
    struct Q { std::uint32_t pi; int n; double hi, inv, tol; int budget; int map = 0; double base = 0; bool capped = false; };

    static void mapPoint(const Q& q, double s, double& x, double& w) {
        x = s;
        w = 1.0;
        if (q.map == 1) { const double u = 1.0 - s; x = q.base + s / u; w = 1.0 / (u * u); }
        else if (q.map == 2) { const double u = 1.0 - s; x = q.base - s / u; w = 1.0 / (u * u); }
        else if (q.map == 3) { const double u = 1.0 - s * s; x = s / u; w = (1.0 + s * s) / (u * u); }
        else if (q.map == 4) x = q.base + s;  // round 930: far octaves in the natural variable
        else if (q.map == 5) x = q.base - s;
        else if (q.map == 6) x = s;
    }

    std::array<double, 3> gk15(const Q& q, double A, double B) {
        const double m = 0.5 * (A + B), h = 0.5 * (B - A);
        double xs[15];
        xs[0] = m;
        for (int j = 0; j < 7; ++j) {
            const double d = h * XGK[j];
            xs[1 + 2 * j] = m - d;
            xs[2 + 2 * j] = m + d;
        }
        double xr[15], wj[15];
        for (int l = 0; l < 15; ++l) mapPoint(q, xs[l], xr[l], wj[l]);
        const double* f = run(q.pi, xr, 15);
        double rk = 0, rg = 0, ra = 0;
        for (int l = 0; l < 15; ++l) {
            const double k = q.n > 1 ? powi(q.hi - xs[l], q.n - 1) * q.inv : 1.0;
            const double v = k * wj[l] * f[l];
            rk += kw.k[l] * v;
            rg += kw.g[l] * v;
            ra += kw.k[l] * std::abs(v);
        }
        return {rk * h, std::abs(rk - rg) * std::abs(h),
                ra * std::abs(h)};
    }
    double panel(Q& q, double A, double B, double k, double err,
                 double l1, int depth) {
        // Round 929: same relative acceptance for same-sign panels
        // as EngineBase::panel (see engine.hpp) -- a panel sampling
        // only the tail of a narrow peak has integral and error far
        // below the absolute tol, but Gauss/Kronrod disagree by
        // O(panel integral) until the peak is resolved.
        if (err <= q.tol &&
            (l1 > 4.0 * std::abs(k) || err <= 1e-8 * std::abs(k) ||
             std::abs(k) <= q.tol * 1e-60))
            return k;
        if (err <= q.tol && !relCharge(q.pi)) return k;
        if (depth >= 30 || q.budget <= 0) { q.capped = true; return k; }
        --q.budget;
        ++act[q.pi].splits;
        const double m = 0.5 * (A + B);
        auto [kl, el, al] = gk15(q, A, m);
        auto [kr, er, ar] = gk15(q, m, B);
        return panel(q, A, m, kl, el, al, depth + 1) +
               panel(q, m, B, kr, er, ar, depth + 1);
    }
    // ---------- Chebyshev for inner integrals F(x) = I^n[g](lo -> x) ----------
    static double clenshaw(const Cheb& ch, double x) {
        const double t = (2.0 * x - ch.A - ch.B) / (ch.B - ch.A);
        double b1 = 0, b2 = 0;
        for (std::size_t k = ch.a.size() - 1; k >= 1; --k) {
            const double b0 = ch.a[k] + 2.0 * t * b1 - b2;
            b2 = b1;
            b1 = b0;
        }
        return ch.a[0] + t * b1 - b2;
    }

    // interpolates F on [A,B] (the outer integral's range); doubles 16,32,64 reusing nodes;
    // accepts only if the final coefficients decay AND 3 test points match exact quadrature
    bool buildCheb(const Ins& s, Cheb& ch, double lo, double A, double B) {
        if (!(B > A)) return false;
        // Round 912: the exact quadrature below subdivides (one-off
        // build), so reset the nesting depth it would otherwise see.
        struct DepthGuard { Tape& t; int saved; ~DepthGuard() { t.intDepth = saved; } } guard{*this, intDepth};
        intDepth = 0;
        const double mid = 0.5 * (A + B), half = 0.5 * (B - A);
        const double tolC = 0.1 * kTol;
        std::vector<double> F;
        for (int level = 0; level < 3; ++level) {
            const int n = 16 << level;
            std::vector<double> G(static_cast<std::size_t>(n) + 1);
            for (int j = 0; j <= n; ++j) {
                if (level > 0 && j % 2 == 0) G[static_cast<std::size_t>(j)] = F[static_cast<std::size_t>(j / 2)];
                else
                    G[static_cast<std::size_t>(j)] =
                        integrate(s.c, lo, mid + half * std::cos(std::numbers::pi * j / n), s.n, s.imm, 0, s.node, true);
            }
            F.swap(G);
            std::vector<double> T(static_cast<std::size_t>(2 * n));
            for (int m = 0; m < 2 * n; ++m) T[static_cast<std::size_t>(m)] = std::cos(std::numbers::pi * m / n);
            std::vector<double> a(static_cast<std::size_t>(n) + 1);
            double amax = 0;
            for (int k = 0; k <= n; ++k) {
                double sum = 0.5 * (F[0] + (k % 2 ? -F[static_cast<std::size_t>(n)] : F[static_cast<std::size_t>(n)]));
                for (int j = 1; j < n; ++j)
                    sum += F[static_cast<std::size_t>(j)] * T[static_cast<std::size_t>((static_cast<long>(j) * k) % (2 * n))];
                a[static_cast<std::size_t>(k)] = sum * 2.0 / n;
            }
            a[0] *= 0.5;
            a[static_cast<std::size_t>(n)] *= 0.5;
            for (double v : a) amax = std::max(amax, std::abs(v));
            if (!std::isfinite(amax)) return false;
            const double tail = std::max({std::abs(a[static_cast<std::size_t>(n)]), std::abs(a[static_cast<std::size_t>(n) - 1]),
                                          std::abs(a[static_cast<std::size_t>(n) - 2])});
            if (tail > tolC * amax) {
                if (tail > 1e-2 * amax) return false;  // far from converging: not worth spending more nodes
                continue;
            }
            std::size_t m = a.size() - 1;
            while (m > 0 && std::abs(a[m]) <= tolC * amax) --m;
            a.resize(m + 1);
            ch.a = std::move(a);
            ch.A = A;
            ch.B = B;
            for (double tv : {0.3137, -0.7121, 0.9217}) {  // validation against exact quadrature
                const double x = mid + half * tv;
                const double ex = integrate(s.c, lo, x, s.n, s.imm, 0, s.node, true);
                if (std::abs(clenshaw(ch, x) - ex) > 10.0 * kTol * (1.0 + amax)) { ch.a.clear(); return false; }
            }
            return true;
        }
        return false;
    }

    double intLane(std::uint32_t pi, std::size_t ip, const Ins& s, double lo, double hi) {
        if (s.cheb && kCheb && act[pi].on) {
            Cheb& ch = chebs[pi][ip];
            if (ch.state == 0 && ++ch.uses >= kChebAfter && act[pi].splits >= kChebSplits) ch.state = buildCheb(s, ch, lo, act[pi].A, act[pi].B) ? 1 : 2;
            if (ch.state == 1 && hi >= ch.A && hi <= ch.B) return clenshaw(ch, hi);
        }
        return integrate(s.c, lo, hi, s.n, s.imm, s.period, s.node, !s.cheb);
    }

    // tanh-sinh on [A,B]: handles integrable endpoint singularities (1/sqrt(x), ln(x))
    double tanhSinh(const Q& q, double A, double B) {
        constexpr double TMAX = 6.5;
        const double L = B - A;
        double xs[LW], ws[LW], sum = 0;
        int cnt = 0;
        auto flush = [&]() {
            if (!cnt) return;
            double xr[LW], wj[LW];
            for (int i = 0; i < cnt; ++i) mapPoint(q, xs[i], xr[i], wj[i]);
            const double* f = run(q.pi, xr, cnt);
            for (int i = 0; i < cnt; ++i) {
                const double k = q.n > 1 ? powi(q.hi - xs[i], q.n - 1) * q.inv : 1.0;
                const double v = k * wj[i] * f[i];
                if (std::isfinite(v)) sum += ws[i] * v;
            }
            cnt = 0;
        };
        auto add = [&](double t) {
            const double e = std::exp(std::numbers::pi * std::abs(std::sinh(t)));
            const double y = L / (1.0 + e);
            const double x = t >= 0 ? B - y : A + y;
            if (x == A || x == B) return;
            xs[cnt] = x;
            ws[cnt] = L * std::numbers::pi * std::cosh(t) / (e + 2.0 + 1.0 / e);
            if (++cnt == LW) flush();
        };
        double h = 1.0;
        for (int k = -6; k <= 6; ++k) add(k * h);
        flush();
        double I = h * sum, prev = 0;
        for (int level = 1; level <= 7; ++level) {
            h *= 0.5;
            for (double t = h; t <= TMAX; t += 2 * h) { add(t); add(-t); }
            flush();
            prev = I;
            I = h * sum;
            if (level >= 3 && std::abs(I - prev) <= std::pow(kTol, 0.75) * std::abs(I) + 1e-300) break;
        }
        return I;
    }

    // needs tanh-sinh? (non-finite result, or quadrature stalled AND the integrand blows up at an endpoint)
    bool needTanhSinh(const Q& q, double r, double A, double B) {
        if (!std::isfinite(r)) return true;
        if (!q.capped || q.map != 0) return false;
        double ends[2] = {A, B};
        const double* f = run(q.pi, ends, 2);
        return !std::isfinite(f[0]) || !std::isfinite(f[1]);
    }

    double integrateInf(std::uint32_t pi, double lo, double hi, int n, double period = 0, std::uint32_t node = 0, bool subdivide = false) {
        if (intDepth == 0) relWork = 100000;
        if (n != 1) return std::numeric_limits<double>::quiet_NaN();
        double sign = 1.0;
        if (lo > hi) { std::swap(lo, hi); sign = -1.0; }
        if (period > 0.0 && std::isfinite(period)) {  // oscillatory tail (round 562, see EngineBase::oscTail)
            // Long-double period blocks, as in EngineBase::evalInt:
            // double block noise is amplified by the extrapolation.
            auto block = [&](long double A, long double B) { return e.quadFiniteL(node, A, B); };
            auto sample = [&](long double x) { double xd = static_cast<double>(x); return static_cast<long double>(run(pi, &xd, 1)[0]); };
            const long double T = period;
            long double oscR = 0.0L;
            bool oscOk;
            if (std::isinf(lo) && std::isinf(hi)) {
                long double rp, rm;
                oscOk = e.oscTail(0.0L, +1, T, 3e-11L, 3e-10L, block, sample, rp) &&
                        e.oscTail(0.0L, -1, T, 3e-11L, 3e-10L, block, sample, rm);
                oscR = rp + rm;
            } else if (std::isinf(hi)) oscOk = e.oscTail(static_cast<long double>(lo), +1, T, 3e-11L, 3e-10L, block, sample, oscR);
            else oscOk = e.oscTail(static_cast<long double>(hi), -1, T, 3e-11L, 3e-10L, block, sample, oscR);
            if (oscOk) return sign * static_cast<double>(oscR);
            // Round 930: non-decaying oscillatory envelope is a
            // clear divergence (sin(x) alone returned -1.8e6 from
            // the mapped fallback); see EngineBase::
            // oscEnvelopeDiverges. Sampled at two far distances so
            // a single far peak cannot trigger it.
            auto envelope = [&](double base, int dir, double dist) {
                double mx = 0.0;
                for (int j = 0; j < 24; ++j) {
                    double xd = base + dir * (dist + (j + 0.5) / 24.0 * period);
                    const double v = std::fabs(run(pi, &xd, 1)[0]);
                    if (std::isfinite(v)) mx = std::max(mx, v);
                }
                return mx;
            };
            auto diverges = [&](double base, int dir) {
                const double early = envelope(base, dir, 2.0 * period);
                const double late1 = envelope(base, dir, std::max(1.0e6, 1000.0 * period));
                const double late2 = envelope(base, dir, std::max(1.0e7, 10000.0 * period));
                return late1 > 0.6 * early && late2 > 0.6 * early && late2 * period > 1e-9;
            };
            if ((std::isinf(lo) && std::isinf(hi) && (diverges(0.0, +1) || diverges(0.0, -1))) ||
                (std::isinf(hi) && !std::isinf(lo) && diverges(lo, +1)) ||
                (std::isinf(lo) && !std::isinf(hi) && diverges(hi, -1)))
                throw std::runtime_error(
                    "int: improper integral diverges (oscillatory envelope does not decay)");
        }
        Q q{pi, 1, 0.0, 1.0, 0.0, 4000};
        double A = 0.0, B = 1.0;
        if (std::isinf(lo) && std::isinf(hi)) { q.map = 3; A = -1.0; }
        else if (std::isinf(hi)) { q.map = 1; q.base = lo; }
        else { q.map = 2; q.base = hi; }
        auto [k0, e0, a0] = gk15(q, A, B);
        q.tol = kTol * (1.0 + std::abs(k0));
        // Round 924 (robustness sweep): same geometric initial panels
        // on infinite limits as EngineBase::runQuad -- the mapped
        // single panel silently missed narrow peaks on the half-line
        // (Gaussian width 1e-6 at x=0.3713 on [0,inf) returned 0 for
        // 0.00177). Octave blocks in distance from the base, each
        // split into panels/2 equal panels, plus an adaptive mapped
        // tail panel; counts by nesting depth as in integrate().
        double r;
        if (subdivide) {
            // Round 930: same far-octave panels and tail verdict as
            // EngineBase::runQuad (see there): slow or non-decaying
            // tails returned a plausible wrong number from the
            // mapped tail panel beyond d=4095 (int(1,0,inf)=3.7e8,
            // int(1/x,1,inf)=29.2). Octaves now run to d=2^50;
            // negligible last blocks keep the mapped tail, power-law
            // decay (ratio q>0.99) gets the geometric tail, and
            // growing/constant/too-slow blocks are a clear
            // divergence error. Far panels capping out (oscillation
            // aliasing, e.g. cos(x^2)) fall back to the pre-930 sum.
            const int total = 1 + (pi < progNest.size() ? progNest[pi] : 0);
            const int panels = total <= 1 ? 256 : total == 2 ? (intDepth < 1 ? 96 : 64) : 16;
            struct Seg { double a, b; int oct, side; };
            std::vector<Seg> nearSegs, farSegs, tailSegs, oldTailSegs;
            auto sOf = [&](double d) {
                if (q.map != 3) return d / (1.0 + d);
                return d == 0.0 ? 0.0
                                : (std::sqrt(1.0 + 4.0 * d * d) - 1.0) / (2.0 * d);
            };
            const int sides = q.map == 3 ? 2 : 1;
            for (int side = 0; side < sides; ++side) {
                for (int j = 0; j < 80; ++j) {
                    const double loD = j == 0 ? 0.0 : std::ldexp(1.0, j) - 1.0;
                    const double hiD = std::ldexp(1.0, j + 1) - 1.0;
                    const int per = j < 12 ? std::max(4, panels / 2)
                                           : std::max(2, panels / 64);
                    for (int i = 0; i < per; ++i) {
                        const double d0 = loD + (hiD - loD) * i / per;
                        const double d1 = loD + (hiD - loD) * (i + 1) / per;
                        Seg sg = side == 0 ? Seg{sOf(d0), sOf(d1), j, side}
                                           : Seg{-sOf(d1), -sOf(d0), j, side};
                        if (j < 12) nearSegs.push_back(sg);
                        else farSegs.push_back(side == 0 ? Seg{d0, d1, j, side}
                                                         : Seg{-d1, -d0, j, side});
                    }
                }
                const double sOld = sOf(4095.0), sTail = sOf(std::ldexp(1.0, 50) - 1.0);
                oldTailSegs.push_back(side == 0 ? Seg{sOld, 1.0, 50, side}
                                                : Seg{-1.0, -sOld, 50, side});
                tailSegs.push_back(side == 0 ? Seg{sTail, 1.0, 50, side}
                                             : Seg{-1.0, -sTail, 50, side});
            }
            q.tol /= static_cast<double>(nearSegs.size() + farSegs.size() + tailSegs.size());
            double blocks[2][80] = {};
            double sumNear = 0.0, sumFar = 0.0, oldTail = 0.0;
            ++intDepth;
            auto runSegs = [&](const std::vector<Seg>& segs, double& sum, bool record,
                               bool far = false) {
                for (const Seg& sg : segs) {
                    auto [ki, ei, ai] = gk15(q, sg.a, sg.b);
                    // Far panels can carry a huge integral (1 on
                    // [2^49,2^50] is ~5e14): the absolute tol would
                    // subdivide them to the budget cap and trigger
                    // the aliasing fallback, so far panels accept
                    // on a relative tolerance instead.
                    const double savedTol = q.tol;
                    if (far) q.tol = std::max(q.tol, 1e-11 * (1.0 + std::abs(ki)));
                    const double v = panel(q, sg.a, sg.b, ki, ei, ai, 0);
                    q.tol = savedTol;
                    sum += v;
                    if (record) blocks[sg.side][sg.oct] += v;
                }
            };
            runSegs(nearSegs, sumNear, true);
            runSegs(oldTailSegs, oldTail, false);
            const bool cappedBeforeFar = q.capped;
            q.capped = false;
            q.budget = 4000;
            q.map += 3;  // far octaves in d, not mapped s (mapped pole is self-similar: panels never accept)
            runSegs(farSegs, sumFar, true, true);
            q.map -= 3;
            bool farCapped = q.capped;
            if (!std::isfinite(sumFar))
                throw std::runtime_error("int: improper integral diverges (tail overflow)");
            double newTail[2] = {0.0, 0.0};  // model tail from last blocks below
            --intDepth;
            q.capped = cappedBeforeFar;
            if (farCapped) {
                // Round 931: mean+oscillation decomposition per
                // side (see EngineBase::oscMeanTail); near panels
                // already integrated d<4095 exactly.
                bool meanDone = false;
                if (period >= 0.5 && std::isfinite(period)) {
                    double meanTail = 0.0;
                    meanDone = true;
                    for (int side = 0; side < sides && meanDone; ++side) {
                        const int dir = q.map == 3 ? (side ? -1 : 1)
                                                   : (q.map == 1 ? 1 : -1);
                        const double base = q.map == 3 ? 0.0 : q.base;
                        double tail = 0.0;
                        auto sample = [&](double x) { return run(pi, &x, 1)[0]; };
                        const int st = e.oscMeanTail(sample, base, dir, period, 4095.0,
                                                     1.0 + std::abs(sumNear), tail);
                        if (st < 0)
                            throw std::runtime_error(
                                "int: improper integral diverges (mean tail does not decay)");
                        if (st == 0) meanDone = false;
                        else meanTail += tail;
                    }
                    if (meanDone) r = sumNear + meanTail;
                }
                if (!meanDone) {
                // Far panels capped (oscillation aliasing): sampled
                // octave-block verdict -- a same-sign sampled block
                // decaying like 1/(x ln x) or slower is divergence
                // ((2+sin x)/(x ln x) fell back to a wrong number);
                // sign-changing sampled blocks (cos(x^2)) keep the
                // pre-930 fallback. Round 931: a same-sign sampled
                // tail still material beyond the near panels is a
                // clean refusal, never the silent mapped number.
                for (int side = 0; side < sides; ++side) {
                    double B[5]; bool okS = true;
                    const int js[5] = {24, 28, 32, 36, 40};
                    for (int k = 0; k < 5 && okS; ++k) {
                        const double d0 = std::ldexp(1.0, js[k]) - 1.0;
                        const double width = std::ldexp(1.0, js[k]);
                        double sum = 0.0;
                        for (int i = 0; i < 48; ++i) {
                            const double d = d0 + width * (i + 0.5) / 48.0;
                            const double x = q.map == 1 ? q.base + d
                                             : q.map == 2 ? q.base - d
                                                          : (side ? -d : d);
                            double xd = x;
                            const double v = run(pi, &xd, 1)[0];
                            if (!std::isfinite(v)) { okS = false; break; }
                            sum += v;
                        }
                        B[k] = width * sum / 48.0;
                    }
                    if (!okS || B[0] == 0.0) continue;
                    bool same = true;
                    for (int k = 1; k < 5; ++k)
                        if (B[k] == 0.0 || (B[k] > 0.0) != (B[0] > 0.0)) same = false;
                    if (!same) continue;
                    const double qq = std::pow(std::abs(B[4] / B[0]), 1.0 / 16.0);
                    if (!(qq < 0.9999) || (qq <= 0.99 && -std::log(qq) * 32.0 < 1.25))
                        throw std::runtime_error(
                            "int: improper integral diverges (sampled tail blocks do not decay)");
                    const double tailEst = std::abs(B[4]) * qq / (1.0 - qq);
                    if (tailEst > 1e-7 * (1.0 + std::abs(sumNear + oldTail)))
                        throw std::runtime_error(
                            "int: improper integral tail does not decay "
                            "(unresolved oscillatory tail)");
                }
                r = sumNear + oldTail;
                }
            } else {
                r = sumNear + sumFar;
                const double scale = 1.0 + std::abs(r);
                for (int side = 0; side < sides; ++side) {
                    const double b44 = blocks[side][74], b48 = blocks[side][78],
                                 b49 = blocks[side][79];
                    const double bmax = std::max(std::abs(b48), std::abs(b49));
                    if (bmax <= 1e-11 * scale) { r += newTail[side]; continue; }
                    bool sameSign = true;
                    for (int j = 75; j <= 79; ++j)
                        if ((blocks[side][j] > 0.0) != (b44 > 0.0) || blocks[side][j] == 0.0)
                            sameSign = false;
                    if (!sameSign || b44 == 0.0)
                        throw std::runtime_error(
                            "int: improper integral tail does not decay "
                            "(divergent or unresolved oscillatory tail)");
                    const double qq = std::pow(std::abs(b49 / b44), 0.2);
                    if (!(qq < 0.9999))
                        throw std::runtime_error(
                            "int: improper integral diverges (tail blocks do not decay)");
                    if (qq <= 0.99 && -std::log(qq) * 54.0 < 1.25)
                        throw std::runtime_error(
                            "int: improper integral diverges (tail decays too slowly)");
                    // Tail model: power law keeps qq constant across
                    // octaves (geometric tail); ln law has -log qq
                    // shrinking like 1/j (tail ~ B*79/(p-1),
                    // p = -76 log qq). Compare qq at blocks 44-49.
                    const double qqOld = (blocks[side][44] != 0.0 &&
                                          (blocks[side][49] > 0.0) == (b49 > 0.0))
                        ? std::pow(std::abs(blocks[side][49] / blocks[side][44]), 0.2) : qq;
                    if (qq > 0.99 || qqOld <= 0.0 || qqOld >= 1.0 ||
                        -std::log(qq) > 0.85 * -std::log(qqOld))
                        r += b49 * qq / (1.0 - qq);
                    else {
                        const double p = -76.0 * std::log(qq);
                        r += p > 1.25 ? b49 * 79.0 / (p - 1.0) : newTail[side];
                    }
                }
            }
        } else {
            r = panel(q, A, B, k0, e0, a0, 0);
        }
        bool ts = !std::isfinite(r);
        if (!ts && q.capped && q.map != 3) {  // singularity at the finite endpoint (x = base)?
            double bx = q.base;
            ts = !std::isfinite(run(pi, &bx, 1)[0]);
        }
        if (ts) {
            const double t = tanhSinh(q, A, B);
            if (std::isfinite(t)) r = t;
        }
        return sign * r;
    }

    double integrate(std::uint32_t pi, double lo, double hi, int n, double inv, double period = 0, std::uint32_t node = 0, bool subdivide = false, bool endpointDone = false, int interiorDepth = 0, int forceSing = 0) {
        if (subdivide && hi > lo && !std::isinf(lo) && !std::isinf(hi)) {
            // Round 934: split at an interior singularity (see
            // EngineBase::interiorSingularity); each half then
            // decides convergence/divergence at its endpoint.
            auto isample = [&](double x) {
                const double k = n > 1 ? powi(hi - x, n - 1) * inv : 1.0;
                return k * run(pi, &x, 1)[0];
            };
            double cc = 0;
            if (e.interiorSingularity(isample, lo, hi, cc) &&
                !e.quadNarrowNear(node, 0, lo, hi, (hi - lo) / 256.0, cc,
                                  [&](double x) { return run(pi, &x, 1)[0]; })) {
                // The repeated-integral kernel (hi-x)^(n-1) is tied
                // to the original hi, so a split would change it:
                // refuse cleanly for n > 1 instead of a wrong sum.
                if (interiorDepth >= 8 || n > 1)
                    throw std::runtime_error(
                        "int: interior singularity unresolved");
                // Force cc singular on both halves (tan(pi/2) is
                // finite at the double nearest pi/2).
                return integrate(pi, lo, cc, n, inv, period, node,
                                 subdivide, false, interiorDepth + 1, 2) +
                       integrate(pi, cc, hi, n, inv, period, node,
                                 subdivide, false, interiorDepth + 1, 1);
            }
        }
        if (!endpointDone && hi > lo && !std::isinf(lo) && !std::isinf(hi)) {
            // Round 932: singular finite endpoint (see
            // EngineBase::endpointNear).
            auto sample = [&](double x) {
                const double k = n > 1 ? powi(hi - x, n - 1) * inv : 1.0;
                return k * run(pi, &x, 1)[0];
            };
            auto endpointVal = [&](double x) {
                try { return sample(x); }
                catch (...) { return std::numeric_limits<double>::quiet_NaN(); }
            };
            bool singL = (forceSing & 1) || !std::isfinite(endpointVal(lo));
            bool singR = (forceSing & 2) || !std::isfinite(endpointVal(hi));
            if (subdivide && (!singL || !singR)) {
                // Round 1205: finite-but-pole-like endpoint
                // (see EngineBase::endpointLayer).
                double dSat = 0;
                const int layL = singL ? 0 : e.endpointLayer(
                    sample, lo, +1, 0.5 * (hi - lo), dSat);
                const int layR = singR ? 0 : e.endpointLayer(
                    sample, hi, -1, 0.5 * (hi - lo), dSat);
                if (layL == 2 || layR == 2)
                    throw std::runtime_error(
                        "int: endpoint singularity unresolved (oscillatory or too slow)");
                if (layL == 1) singL = true;
                if (layR == 1) singR = true;
            }
            if (singL || singR) {
                const double mid = 0.5 * (lo + hi), half = 0.5 * (hi - lo);
                double left = 0, right = 0;
                int stL = 0, stR = 0;
                if (singL) stL = e.endpointNear(sample, lo, +1, half, left);
                if (singR) stR = e.endpointNear(sample, hi, -1, half, right);
                if (stL == 1 || stR == 1)
                    throw std::runtime_error(
                        "int: integral diverges (endpoint singularity does not decay)");
                if (stL == 2 || stR == 2)
                    throw std::runtime_error(
                        "int: endpoint singularity unresolved (oscillatory or too slow)");
                if (stL != 3 && stR != 3) {
                    if (!singL) left = integrate(pi, lo, mid, n, inv, period, node, subdivide, true);
                    if (!singR) right = integrate(pi, mid, hi, n, inv, period, node, subdivide, true);
                    return left + right;
                }
            }
        }
        if (intDepth == 0) relWork = 100000;
        if (lo == hi) return 0.0;
        if ((std::isinf(lo) || std::isinf(hi)) && subdivide && n == 1 && node != 0) {
            // Round 1164: narrow peak on an infinite interval --
            // split off a finite window around the written centre
            // (geometric breakpoints resolve it there).
            auto sample = [&](double x) { return run(pi, &x, 1)[0]; };
            for (long double cl : e.quadCentres(node, 0, lo, hi)) {
                const double ctr = static_cast<double>(cl);
                if (!e.quadNarrowAt(ctr, 1.0, sample)) continue;
                double a = ctr - 2.0, b = ctr + 2.0;
                if (std::isfinite(lo)) a = std::max(a, lo);
                if (std::isfinite(hi)) b = std::min(b, hi);
                double r = 0.0;
                if (a > lo) r += integrate(pi, lo, a, n, inv, period, node, subdivide, false, interiorDepth, 0);
                r += integrate(pi, a, b, n, inv, period, node, subdivide, false, interiorDepth, 0);
                if (b < hi) r += integrate(pi, b, hi, n, inv, period, node, subdivide, false, interiorDepth, 0);
                return r;
            }
        }
        if (std::isinf(lo) || std::isinf(hi)) return integrateInf(pi, lo, hi, n, period, node, subdivide);
        const bool hc = kCheb && hasCheb[pi];
        if (hc) {
            act[pi] = {true, std::min(lo, hi), std::max(lo, hi), 0};
            for (Cheb& c : chebs[pi]) { c.state = 0; c.uses = 0; c.a.clear(); }
        }
        Q q{pi, n, hi, inv, 0.0, 4000};
        auto [k0, e0, a0] = gk15(q, lo, hi);
        q.tol = kTol * (1.0 + std::abs(k0));
        // Round 912 (robustness sweep): a single GK15 panel over the
        // whole interval can miss a narrow peak entirely -- every node
        // lands in the flat tail, the error estimate is ~0 and the
        // wrong ~0 is accepted silently (Gaussian width 1e-4 on [0,1]
        // returned 0 for 1.77e-4; cos(10000 x^2) aliased to 0.0063 for
        // 0.0379). Start from equal panels so a narrow peak (or a fast
        // oscillation) is sampled by some node and the error estimate
        // forces the refinement that resolves it. Round 923: panels
        // at every nesting level, not only the outer one -- the inner
        // integral of a nested quadrature missed narrow peaks at
        // every outer node (int2 Gaussian width 1e-6 returned ~0 for
        // pi*1e-6 through the tree path; same defect here). Counts by
        // total nesting depth bound the sampled-node product: 256 for
        // a single integral, 96/64 for two levels, 16 per level for
        // three or more. Per-panel tolerance is tol/panels so the
        // total stays at the old tolerance scale. Only for a definite
        // integral (constant limits, typically evaluated once) or the
        // one-off Chebyshev build/validation: F(x) = int(f,1,0,x)
        // tabulated over many x keeps the single panel (256 panels
        // measured 284 ns -> 93 us per evaluation).
        double r;
        ++intDepth;
        const int total = 1 + (pi < progNest.size() ? progNest[pi] : 0);
        const int kPanels = total <= 1 ? 256 : total == 2 ? (intDepth <= 1 ? 96 : 64) : 16;
        if (subdivide) {
            // Round 1164: equal panels plus geometric breakpoints
            // around a written narrow centre (see
            // EngineBase::quadBreakpoints).
            const std::vector<double> pts = e.quadBreakpoints(
                node, 0, lo, hi, kPanels,
                [&](double x) { return run(pi, &x, 1)[0]; });
            q.tol /= static_cast<double>(pts.size() - 1);
            r = 0.0;
            for (std::size_t i = 0; i + 1 < pts.size(); ++i) {
                auto [ki, ei, ai] = gk15(q, pts[i], pts[i + 1]);
                r += panel(q, pts[i], pts[i + 1], ki, ei, ai, 0);
            }
        } else {
            r = panel(q, lo, hi, k0, e0, a0, 0);
        }
        --intDepth;
        if (needTanhSinh(q, r, lo, hi)) {
            const double t = tanhSinh(q, lo, hi);
            if (std::isfinite(t)) r = t;
        }
        if (hc) act[pi].on = false;
        return r;
    }

    double eval1(double x) { return run(0, &x, 1)[0]; }
    void evalMany(const double* xs, double* out, std::size_t n) {
        for (std::size_t i = 0; i < n; i += LW) {
            const int L = static_cast<int>(std::min<std::size_t>(LW, n - i));
            const double* r = run(0, xs + i, L);
            for (int l = 0; l < L; ++l) out[i + static_cast<std::size_t>(l)] = r[l];
        }
    }
    bool hasQuadrature() const { return progs.size() > 1; }
};

}  // namespace
