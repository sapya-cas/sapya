#pragma once
#include "symbolic.hpp"
#include "vmath.hpp"

namespace {

bool kVexp = false;     // exp/ln vetorizados (no A76 a libm do Bionic ganhou: padrao desligado)
bool kVscalar = false;  // sin/cos/atan vetorizados tambem no caminho escalar (L=1)
bool kCheb = true;      // integrais internas (limite superior = x) aproximadas por Chebyshev
constexpr int kChebAfter = 100;  // so constroi apos esse numero de avaliacoes diretas
constexpr int kChebSplits = 10;  // e a integral externa ja subdividiu ao menos isso (vai continuar)

// ---------------- fita (bytecode) com CSE e execução em lotes ----------------
constexpr int LW = 16;  // lanes por registrador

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
    std::uint8_t cheb;  // Int: limite inferior constante e superior = x
    int n;
    std::uint32_t dst, a, b, c;
    double imm;
};
struct Prog {
    std::vector<Ins> code;
    std::uint32_t nregs = 0, out = 0;
    std::vector<double> coefs;  // coeficientes dos Poly (menor grau primeiro)
};

struct Tape {
    Engine& e;
    std::vector<Prog> progs;
    std::vector<double> arena;
    std::size_t sp = 0;
    std::vector<std::uint8_t> pst;  // memo: nó é soma de monômios? (0 ?, 1 sim, 2 não)

    struct Cheb { int state = 0; int uses = 0; double A = 0, B = 0; std::vector<double> a; };
    struct Act { bool on = false; double A = 0, B = 0; int splits = 0; };
    std::vector<Act> act;                   // por programa: integrando em quadratura agora?
    std::vector<std::vector<Cheb>> chebs;   // por programa, por instrução
    std::vector<std::uint8_t> hasCheb;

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

    // soma de monômios c*x^k (forma já expandida): Horner nunca é pior que isso.
    // Fatorados como (x-1)^8 NÃO entram: expandir perde precisão perto das raízes.
    // Produto de fatores lineares só dobra em Poly se os coeficientes
    // forem todos do mesmo sinal (sem cancelamento no Horner) e o grau for
    // pequeno (<= 16): (x+1)*(x+2)*... entra, (x-1)^8 (sinais alternados)
    // continua fora, como antes. Potência de polinômio NÃO entra: dobrar
    // (x^2+9x)^2 mudou o arredondamento de u e o sin(u) perto da raiz
    // amplificou o erro no --rand (2,44e-14 -> 7,05e-13, revertido).
    bool mulFoldOk(Id i) {
        std::vector<double> co;
        if (!e.polyCoef(i, co)) return false;
        while (co.size() > 1 && co.back() == 0) co.pop_back();
        if (co.size() < 2 || co.size() > 17) return false;  // grau <= 16
        bool pos = false, neg = false;
        for (double v : co) { if (v > 0) pos = true; else if (v < 0) neg = true; }
        return !(pos && neg);
    }
    // produto só de fatores lineares (x+a)? (x+9)*x dobra para Horner
    // bit-igual ao fatorado; já (x^2+9x)^2 como Poly muda o arredondamento
    // de u e o sin(u) perto da raiz amplifica o erro (~1e-13 no --rand).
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
        // subárvore polinomial em x -> UMA instrução (Horner com FMA)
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
                throw std::runtime_error("piecewise: sem fita, avalia a arvore");
            case Op::Hyp2F1:  // no tape form: tree evaluation (round 486)
                throw std::runtime_error("chyp2f1: sem fita, avalia a arvore");
            case Op::CDilog:  // no tape form: tree evaluation (round 491)
                throw std::runtime_error("cdilog: sem fita, avalia a arvore");
            case Op::CGammaInc:  // no tape form: tree evaluation (round 506)
                throw std::runtime_error("cgammainc: sem fita, avalia a arvore");
            case Op::AppellF1:  // no tape form: tree evaluation (round 494)
                throw std::runtime_error("appellf1: sem fita, avalia a arvore");
            case Op::SHyp2F1:  // no tape form: tree evaluation (round 499)
                throw std::runtime_error("hyp2f1: sem fita, avalia a arvore");
            case Op::SCHyp2F1:  // no tape form: tree evaluation (round 508)
                throw std::runtime_error("schyp2f1: sem fita, avalia a arvore");
            case Op::Int: {
                if (nd.n < 0) throw std::runtime_error("pint: sem fita, avalia a arvore");
                const auto lo = comp(nd.b, sc), hi = comp(nd.c, sc);
                progs.emplace_back();
                const std::uint32_t pi2 = static_cast<std::uint32_t>(progs.size() - 1);
                Sc sub{pi2, {}, {}};
                const std::uint32_t out = comp(nd.a, sub);
                progs[pi2].out = out;
                double inv = 1.0;
                for (int k = 2; k < nd.n; ++k) inv /= k;
                r = emit(sc, I::Int, lo, hi, pi2, nd.n, inv);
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

    // executa o programa pi em L pontos (L <= LW); devolve ponteiro p/ a saída
    const double* run(std::uint32_t pi, const double* xs, int L) {
        return L == 1 ? runImpl<true>(pi, xs, 1) : runImpl<false>(pi, xs, L);
    }
    template <bool S>
    const double* runImpl(std::uint32_t pi, const double* xs, int L) {
        const int Lc = S ? 1 : L;
        // escalar: registradores DENSOS (stride 1) — só a lane 0 vive, e com
        // stride 16 os registradores ficavam espalhados por nregs*128 bytes.
        // A fatia da arena já é reservada por chamada (sp), então chamadas
        // aninhadas (Int) continuam com fatias próprias; o lote (S=false)
        // mantém stride LW, bit-igual a antes.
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
                case I::PowC: {  // 1/3 e 2/3 com base < 0: cbrt direto, bit-igual ao real_pow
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
                case I::Sin: TRANS(std::sin, vsin) break;
                case I::Cos: TRANS(std::cos, vcos) break;
                case I::Tan: LN d[l] = std::tan(a[l]); break;
                case I::Exp: TRANSE(std::exp, vexp) break;
                case I::Ln: TRANSE(std::log, vlog) break;
                case I::Sqrt: LN d[l] = std::sqrt(a[l]); break;
                case I::Abs: LN d[l] = std::abs(a[l]); break;
                case I::Floor: LN d[l] = std::floor(a[l]); break;
                case I::Atan: TRANS(std::atan, vatan) break;
                case I::Sinh: LN d[l] = std::sinh(a[l]); break;
                case I::Cosh: LN d[l] = std::cosh(a[l]); break;
                case I::Tanh: LN d[l] = std::tanh(a[l]); break;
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

    // map: 0 nenhum | 1 [base,inf) | 2 (-inf,base] | 3 (-inf,inf)  (ver Engine::Ctx)
    struct Q { std::uint32_t pi; int n; double hi, inv, tol; int budget; int map = 0; double base = 0; bool capped = false; };

    static void mapPoint(const Q& q, double s, double& x, double& w) {
        x = s;
        w = 1.0;
        if (q.map == 1) { const double u = 1.0 - s; x = q.base + s / u; w = 1.0 / (u * u); }
        else if (q.map == 2) { const double u = 1.0 - s; x = q.base - s / u; w = 1.0 / (u * u); }
        else if (q.map == 3) { const double u = 1.0 - s * s; x = s / u; w = (1.0 + s * s) / (u * u); }
    }

    std::pair<double, double> gk15(const Q& q, double A, double B) {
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
        double rk = 0, rg = 0;
        for (int l = 0; l < 15; ++l) {
            const double k = q.n > 1 ? powi(q.hi - xs[l], q.n - 1) * q.inv : 1.0;
            const double v = k * wj[l] * f[l];
            rk += kw.k[l] * v;
            rg += kw.g[l] * v;
        }
        return {rk * h, std::abs(rk - rg) * std::abs(h)};
    }
    double panel(Q& q, double A, double B, double k, double err, int depth) {
        if (err <= q.tol) return k;
        if (depth >= 30 || q.budget <= 0) { q.capped = true; return k; }
        --q.budget;
        ++act[q.pi].splits;
        const double m = 0.5 * (A + B);
        auto [kl, el] = gk15(q, A, m);
        auto [kr, er] = gk15(q, m, B);
        return panel(q, A, m, kl, el, depth + 1) + panel(q, m, B, kr, er, depth + 1);
    }
    // ---------- Chebyshev para integrais internas F(x) = I^n[g](lo -> x) ----------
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

    // interpola F em [A,B] (faixa da integral externa); dobra 16,32,64 reaproveitando nós;
    // aceita só se os coeficientes finais decaem E 3 pontos de teste batem com a quadratura exata
    bool buildCheb(const Ins& s, Cheb& ch, double lo, double A, double B) {
        if (!(B > A)) return false;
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
                        integrate(s.c, lo, mid + half * std::cos(std::numbers::pi * j / n), s.n, s.imm);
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
                if (tail > 1e-2 * amax) return false;  // longe de convergir: nao vale gastar mais nos
                continue;
            }
            std::size_t m = a.size() - 1;
            while (m > 0 && std::abs(a[m]) <= tolC * amax) --m;
            a.resize(m + 1);
            ch.a = std::move(a);
            ch.A = A;
            ch.B = B;
            for (double tv : {0.3137, -0.7121, 0.9217}) {  // validação contra a quadratura exata
                const double x = mid + half * tv;
                const double ex = integrate(s.c, lo, x, s.n, s.imm);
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
        return integrate(s.c, lo, hi, s.n, s.imm);
    }

    // tanh-sinh em [A,B]: aguenta singularidades integráveis nos extremos (1/sqrt(x), ln(x))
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

    // precisa de tanh-sinh? (resultado não finito, ou quadratura travou E o integrando explode num extremo)
    bool needTanhSinh(const Q& q, double r, double A, double B) {
        if (!std::isfinite(r)) return true;
        if (!q.capped || q.map != 0) return false;
        double ends[2] = {A, B};
        const double* f = run(q.pi, ends, 2);
        return !std::isfinite(f[0]) || !std::isfinite(f[1]);
    }

    double integrateInf(std::uint32_t pi, double lo, double hi, int n) {
        if (n != 1) return std::numeric_limits<double>::quiet_NaN();
        double sign = 1.0;
        if (lo > hi) { std::swap(lo, hi); sign = -1.0; }
        Q q{pi, 1, 0.0, 1.0, 0.0, 4000};
        double A = 0.0, B = 1.0;
        if (std::isinf(lo) && std::isinf(hi)) { q.map = 3; A = -1.0; }
        else if (std::isinf(hi)) { q.map = 1; q.base = lo; }
        else { q.map = 2; q.base = hi; }
        auto [k0, e0] = gk15(q, A, B);
        q.tol = kTol * (1.0 + std::abs(k0));
        double r = panel(q, A, B, k0, e0, 0);
        bool ts = !std::isfinite(r);
        if (!ts && q.capped && q.map != 3) {  // singularidade no extremo finito (x = base)?
            double bx = q.base;
            ts = !std::isfinite(run(pi, &bx, 1)[0]);
        }
        if (ts) {
            const double t = tanhSinh(q, A, B);
            if (std::isfinite(t)) r = t;
        }
        return sign * r;
    }

    double integrate(std::uint32_t pi, double lo, double hi, int n, double inv) {
        if (lo == hi) return 0.0;
        if (std::isinf(lo) || std::isinf(hi)) return integrateInf(pi, lo, hi, n);
        const bool hc = kCheb && hasCheb[pi];
        if (hc) {
            act[pi] = {true, std::min(lo, hi), std::max(lo, hi), 0};
            for (Cheb& c : chebs[pi]) { c.state = 0; c.uses = 0; c.a.clear(); }
        }
        Q q{pi, n, hi, inv, 0.0, 4000};
        auto [k0, e0] = gk15(q, lo, hi);
        q.tol = kTol * (1.0 + std::abs(k0));
        double r = panel(q, lo, hi, k0, e0, 0);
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
