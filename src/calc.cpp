// calc v4 — build:
//   clang++ -std=c++23 -O3 -march=native -fno-math-errno -fno-trapping-math -ffp-contract=fast -flto calc.cpp -o calc
//   g++     -std=c++23 -O3 -march=native -fno-math-errno -fno-trapping-math -ffp-contract=fast -flto calc.cpp -o calc
//   (v5-improved: ver Makefile / build.sh e README.md — o g++ 13.3 compila limpo;
//    a v5 corrige (1-x)^(1/3) para x>1 com raiz real, e o comparador da tabela
//    passa a conferir primitivas a menos de constante num intervalo limpo.)
// Arquivos: common.hpp engine.hpp symbolic.hpp parser.hpp vmath.hpp tape.hpp gen.hpp calc.cpp
// Comandos:
//   ./calc "expr" [x] [N]                         avalia (sem N: escolhe arvore ou fita; --time mostra o tempo)
//   ./calc "solve(f,a,b)"                          raiz de f(x)=0 em [a,b] (a,b constantes; parte 1 do item 3)
//   ./calc "solve(LHS=RHS,a,b[,k])"                equacao LHS=RHS em [a,b] (parte 4 do item 3)
//   ./calc "lsolve2(a1,b1,c1,a2,b2,c2[,k])"        sistema linear 2x2, k=1 -> x, k=2 -> y (item 4, parte 1)
//   ./calc "lsolve3(a1,b1,c1,d1,a2,b2,c2,d2,a3,b3,c3,d3[,k])"  sistema linear 3x3, k=1 -> x, k=2 -> y, k=3 -> z (item 4, parte 2)
//   ./calc "lsolve4(a1,b1,c1,d1,e1,a2,b2,c2,d2,e2,a3,b3,c3,d3,e3,a4,b4,c4,d4,e4[,k])"  sistema linear 4x4, k=1 -> x, k=2 -> y, k=3 -> z, k=4 -> w (item 4, parte 3)
//   ./calc "lsolve(n,a11,...,a1n,b1,...,an1,...,ann,bn[,k])"  sistema linear n x n generico, n=2..16, k=1..n (item 4, parte 4)
//   ./calc "solve2(eq1,eq2[,k])"  sistema linear 2x2 em sintaxe de equacao com x e y, k=1 -> x, k=2 -> y (item 4, parte 5)
//   ./calc "det(mat(r,c, a11,...,arc))"  determinante de matriz quadrada n x n, n=1..16 (item 5, parte 1)
//   ./calc "inv(mat(r,c, a11,...,arc), i, j)"  elemento (i,j) da inversa, indices 1..n (item 5, parte 2)
//   ./calc "trace(mat(r,c, a11,...,arc))"  traco (soma da diagonal) de matriz quadrada n x n (item 5, parte 2)
//   ./calc "transpose(mat(r,c, a11,...,arc), i, j)"  elemento (i,j) da transposta A^T, i em 1..c, j em 1..r (item 5, parte 3)
//   ./calc "mmul(mat(...), mat(...), i, j)"  elemento (i,j) do produto A*B, A r x m, B m x s (item 5, parte 3)
//   ./calc "eig(mat(n,n,...),k[,p])"  k-esimo autovalor (ordem decrescente; p=1 Re padrao, p=2 Im; 2x2 com D<0 = par conjugado) (frente autovalores, partes 1, 3 e 4: n>=3 nao-simetrica via QR)
//   ./calc "eigvec(mat(n,n,...),k,i[,p])"  i-esima componente do k-esimo autovetor (p=1 Re padrao, p=2 Im; fase: dominante real positiva) (frente autovalores, partes 2, 3 e 4: n>=3 nao-simetrica via QR)
//   ./calc "cabs(re,im)"  modulo |re+i*im|; ./calc "carg(re,im)"  argumento em (-pi,pi] (item 6, parte 1)
//   ./calc "cadd/csub/cmul/cdiv(a,b,c,d[,k])"  soma/diferenca/produto/quociente de (a+bi) e (c+di), k=1 -> re, k=2 -> im (item 6, parte 1)
//   ./calc "cinv(a,b[,k])"  1/(a+bi); ./calc "cconj(a,b[,k])"  conjugado (a,-b) (item 6, parte 1)
//   ./calc "cexp/clog/csqrt/csin/ccos/ctan(a,b[,k])"  funcoes elementares de (a+bi), k=1 -> re, k=2 -> im (item 6, parte 2)
//   ./calc "csinh/ccosh/ctanh(a,b[,k])"  hiperbolicas de (a+bi), k=1 -> re, k=2 -> im (item 6, parte 3)
//   ./calc "cpow(a,b,c,d[,k])"  (a+bi)^(c+di), k=1 -> re, k=2 -> im (item 6, parte 2)
//   ./calc "csolve(a,b,c[,k])"  raizes de a*x^2+b*x+c=0, k=1 -> Re(raiz 1), k=2 -> Im(raiz 1), k=3 -> Re(raiz 2), k=4 -> Im(raiz 2) (item 6, parte 3)
//   ./calc "groebner(f1,f2,...[,k])"  base de Groebner (ordem lex x>y, x>y>z com z) do ideal <f1,f2,...> em x, y e z (2..4 geradores); k=0 -> no. de polinomios, k>=1 -> k-esimo polinomio monico, sem k -> o 1o (item 11, partes 7, 9 e 11); na avaliacao, y e z valem 0
//   ./calc "gsolve(f1,f2,...[,s[,c]])"  resolve o sistema polinomial f1=0, f2=0, ... em x e y (2..4 equacoes; com z, em x, y e z); s=0 -> no. de solucoes reais, s>=1 -> componente c (1=x, 2=y, 3=z) da s-esima solucao (ordem por x, depois y, depois z), sem s -> x da 1a (item 11, partes 8, 9 e 12)
//   ./calc "gcsolve(f1,f2,...[,s[,k]])"  TODAS as solucoes (reais e complexas) do sistema polinomial em x e y (2..4 equacoes; com z, em x, y e z); s=0 -> no. de solucoes, s>=1 -> componente k (1=Re x, 2=Im x, 3=Re y, 4=Im y, 5=Re z, 6=Im z) da s-esima solucao (ordem por Re x, Im x, Re y, Im y, Re z, Im z), sem s -> Re x da 1a (item 11, partes 10 e 12)
//   ./calc "limit(f,a[,s])"  limite de f(x) quando x -> a; s=-1 esquerda, +1 direita, 0 (padrao) bilateral; a pode ser inf/-inf (item 7, parte 1)
//   ./calc "taylor(f,a,n,k)"  k-esimo coeficiente da serie de Taylor de f em torno de a, 0 <= k <= n <= 32 (item 7, parte 2)
//   ./calc "erfi(x)"  funcao erro imaginaria; "ei(x)"  integral exponencial Ei; "li(x)"  integral logaritmica li (item 8, parte 1)
//     (tambem: int(exp(x^2),1) = sqrt(pi)/2*erfi(x), int(exp(x)/x,1) = Ei(x), int(1/ln(x),1) = li(x))
//   ./calc "si(x)"  seno integral Si; "ci(x)"  cosseno integral Ci; "dilog(x)"  dilogaritmo Li2 (parte real); "clausen(x)"  Clausen Cl2 (item 8, parte 2)
//     (tambem: int(sin(x)/x,1) = Si(x), int(x*tan(x),1) e int(x*tanh(x),1) em forma fechada)
//   ./calc "fresnelc(x)"  integral de Fresnel C; "fresnels(x)"  integral de Fresnel S (item 8, parte 3)
//     (tambem: int(sin(x^2),1) e int(cos(x^2),1) em forma fechada)
//   ./calc "ode(f,x0,y0,x1)"  PVI y'=f(x,y), y(x0)=y0 — devolve y(x1); f em x e y, x0/y0/x1 constantes (item 8, parte 4)
//   ./calc "ode2(f,x0,y0,dy0,x1[,k])"  PVI y''=f(x,y,y'), y(x0)=y0, y'(x0)=dy0 — devolve y(x1) (k=1) ou y'(x1) (k=2); f em x, y e yp (=y') (item 8, parte 5)
//   ./calc "odesys(f1,f2,x0,y0,z0,x1[,k])"  PVI do sistema y'=f1(x,y,z), z'=f2(x,y,z), y(x0)=y0, z(x0)=z0 — devolve y(x1) (k=1) ou z(x1) (k=2); f1 e f2 em x, y e z (item 8, parte 6)
//   ./calc "odesysn(n,f1..fn,x0,y01..y0n,x1[,k])"  PVI do sistema n x n y_i'=f_i(x,y1..yn), y_i(x0)=y0_i, 2 <= n <= 16 — devolve y_k(x1) (k=1..n); f_i em x e y1..yn (item 8, parte 7)
//   ./calc "odelin(a,b,f,x0,y0,dy0,x1[,k])"  PVI y''+a*y'+b*y=f(x), y(x0)=y0, y'(x0)=dy0 — forma fechada (equacao caracteristica + coeficientes indeterminados; moldes estendidos via sistema aumentado), devolve y(x1) (k=1) ou y'(x1) (k=2); f polinomio (grau <= 6), P(x)*e^(m*x+d), P(x)*sin/cos(m*x+d), P(x)*sinh/cosh(m*x+d) ou soma (item 8, parte 8; rank 3, parte 4)
//   ./calc "odesyslin(mat(n,n,...),x0,y01..y0n,x1[,k])"  PVI linear homogeneo y'=A*y, y(x0)=y0, A constante via mat(...) — forma fechada expm(A*(x1-x0))*y0 (escala-e-quadratura; cobre complexos e defeituosas), devolve y_k(x1) (k=1..n) (rank 3, parte 1)
//   ./calc "odesyslinf(mat(n,n,...),f1..fn,x0,y01..y0n,x1[,k])"  PVI linear com termo forcado y'=A*y+f(x) — forma fechada via sistema aumentado (expm; cobre ressonancia), devolve y_k(x1); fi: polinomio (grau <= 6), P(x)*e^(m*x+d), P(x)*sin/cos(m*x+d), P(x)*sinh/cosh(m*x+d) ou soma (rank 3, partes 2-3)
//   ./calc "dsolve(f[,x0,y0])"  solucao geral de y'=f(x,y) com C1 (f linear em y, coeficiente livre de x; parametros simbolicos valem), ou particular com y(x0)=y0 — devolve expressao em x (simbólico parte 5)
//   ./calc "dsolve2(a,b,g[,x0,y0,dy0])"  solucao geral de y''+a*y'+b*y=g(x) com C1,C2 (a,b livres de x, g nulo/livre de x/polinomio grau<=3), ou particular com condicoes iniciais (simbólico parte 5)
//   ./calc --help                                 uso (esta ajuda), sem avaliar nada
//   ./calc --gen [seed] [maxint] [ext]            expressão aleatória
//   ./calc --rand [count] [seed] [reps] [maxint] [ext] [check]
//   ./calc --selftest                             simbólico vs numérico
//   ./calc --vmtest                               precisão (ulp) e velocidade do vmath vs libm
//   ./calc --table arquivo.csv                    roadmap: roda cada linha (Expressão,Cai em,Trivial?) e confere
//   ./calc --precise "expr" [x] [N]              modo preciso (item 9, parte 1): avalia em long double
//     (~19 dígitos decimais) com quadratura em long double (tol 1e-17), mais lento que o padrão;
//     imprime um aviso em stderr; sem fita (avalia a árvore). Ex.: ./calc --precise "int(x^x,1)" 1
// Ambiente: CALC_TOL=1e-12 (quadratura)  CALC_VMATH=0 (desliga vmath, usa libm)
//           CALC_PRECISE=1 (liga o modo preciso)
//           CALC_VEXP=1 (vmath tambem em exp/ln)  CALC_VSCALAR=0 (sin/cos/atan escalares: libm em vez do vmath)
//           CALC_CHEB=0 (sem Chebyshev nas integrais internas)  CALC_WARMUP=ms (aquecimento da CPU, padrao 300)
// Precisao (qualquer posicao na linha de comando): --digits=N (tol=10^-N) | --tol=X |
//           --prec=max(1e-14) | std(1e-12, padrao) | fast(1e-9) | turbo(1e-6)
#include <fstream>
#include <numeric>
#include "gen.hpp"
#include "parser.hpp"
#include "tape.hpp"
#include "vmath.hpp"

namespace {

using clk = std::chrono::steady_clock;
long kWarmMs = 300;

// aquece a CPU (no celular o governador de frequencia demora a subir)
void warmup() {
    if (kWarmMs <= 0) return;
    const auto t0 = clk::now();
    double s = 0;
    for (long i = 0;; ++i) {
        s += std::sin(static_cast<double>(i) * 1e-3) * std::cos(static_cast<double>(i) * 7e-4);
        if ((i & 0xfff) == 0 && std::chrono::duration<double, std::milli>(clk::now() - t0).count() > static_cast<double>(kWarmMs)) break;
    }
    if (s == 12345.678) std::puts("");
}

// a expressão ainda tem integral numérica (quadratura)? senão basta avaliar a árvore
bool hasInt(const Engine& e, Id root) {
    std::vector<Id> st{root};
    std::vector<char> seen(e.t.size(), 0);
    while (!st.empty()) {
        const Id i = st.back();
        st.pop_back();
        if (seen[i]) continue;
        seen[i] = 1;
        const Node& n = e.t[i];
        switch (n.op) {
            case Op::Const: case Op::Var: case Op::VarY: case Op::VarYp: case Op::VarZ: case Op::VarU: break;
            case Op::Int: return true;
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div: case Op::Pow:
            case Op::Hypot: case Op::Atan2: case Op::Max: case Op::Min:
            case Op::Hyp2F1: case Op::CDilog: case Op::AppellF1:
            case Op::CGammaInc:
                st.push_back(n.a);
                st.push_back(n.b);
                break;
            case Op::SHyp2F1:
                st.push_back(n.a);
                for (Id q : e.symHypParams[static_cast<std::size_t>(n.n)])
                    st.push_back(q);
                break;
            case Op::SCHyp2F1:
                st.push_back(n.a);
                st.push_back(n.b);
                for (Id q : e.symCHypParams[static_cast<std::size_t>(n.n)])
                    st.push_back(q);
                break;
            default: st.push_back(n.a); break;
        }
    }
    return false;
}

// pint node (multivariable part 3): Op::Int with n < 0 -- the tape
// quadrature varies x only, so these always evaluate on the tree.
bool hasPint(const Engine& e, Id root) {
    std::vector<Id> st{root};
    std::vector<char> seen(e.t.size(), 0);
    while (!st.empty()) {
        const Id i = st.back(); st.pop_back();
        if (seen[i]) continue;
        seen[i] = 1;
        const Node& n = e.t[i];
        if (n.op == Op::Int && n.n < 0) return true;
        if (n.op == Op::Hyp2F1 || n.op == Op::CDilog || n.op == Op::CGammaInc || n.op == Op::AppellF1 || n.op == Op::SHyp2F1 || n.op == Op::SCHyp2F1) return true;  // no tape form (rounds 486/491/494/499)
        if (n.op == Op::Const || n.op == Op::Var || n.op == Op::VarY || n.op == Op::VarYp ||
            n.op == Op::VarZ || n.op == Op::VarU || n.op == Op::Param) continue;
        st.push_back(n.a);
        if (n.op == Op::Add || n.op == Op::Sub || n.op == Op::Mul || n.op == Op::Div ||
            n.op == Op::Pow || n.op == Op::Hypot || n.op == Op::Atan2 || n.op == Op::Max ||
            n.op == Op::Min || n.op == Op::Hyp2F1 || n.op == Op::CDilog || n.op == Op::CGammaInc || n.op == Op::AppellF1 || n.op == Op::SCHyp2F1) st.push_back(n.b);
        if (n.op == Op::SHyp2F1)
            for (Id q : e.symHypParams[static_cast<std::size_t>(n.n)]) st.push_back(q);
        if (n.op == Op::SCHyp2F1)
            for (Id q : e.symCHypParams[static_cast<std::size_t>(n.n)]) st.push_back(q);
        if (n.op == Op::Int || n.op == Op::Pw) { st.push_back(n.b); st.push_back(n.c); }
    }
    return false;
}
double relDiff(double a, double b) { return std::abs(a - b) / (1.0 + std::abs(b)); }

int runRand(long count, std::uint64_t seed, long reps, int maxInt, int ext, int check) {
    warmup();
    Rng r{seed};
    std::vector<double> ns;
    ns.reserve(static_cast<std::size_t>(count));
    double parseUs = 0, compUs = 0, sink = 0, worst = 0;
    std::vector<double> bns, one, treeNs;
    bns.reserve(static_cast<std::size_t>(count));
    one.reserve(static_cast<std::size_t>(count));
    long noInt = 0;
    std::vector<double> bxs(static_cast<std::size_t>(std::max<long>(reps, 16))), bout(bxs.size());
    long bad = 0, withQuad = 0;
    std::string slowest, worstEx;
    double slowNs = -1;
    for (long i = 0; i < count; ++i) {
        const std::string ex = genExpr(r, 10, maxInt, ext);
        const double x0 = 0.2 + 1.8 * r.unit();
        Engine e;
        auto t0 = clk::now();
        Id root = Parser(e, ex).parse();
        auto t1 = clk::now();
        Tape tape(e, root);
        auto t2 = clk::now();
        parseUs += std::chrono::duration<double, std::micro>(t1 - t0).count();
        compUs += std::chrono::duration<double, std::micro>(t2 - t1).count();
        if (tape.hasQuadrature()) ++withQuad;
        const double v0 = tape.eval1(x0);  // aquecimento + checagem
        if (!std::isfinite(v0)) ++bad;
        if (check) {  // referência: árvore sem integração simbólica
            Engine en;
            en.symbolic = false;
            Id rn = Parser(en, ex).parse();
            en.xv = x0;
            const double saveTol = kTol;
            kTol = 1e-14;  // referência apertada: mede o erro real, não só a concordância
            const double ref = en.eval(rn);
            kTol = saveTol;
            if (std::isfinite(ref) && std::isfinite(v0)) {
                const double d = relDiff(v0, ref);
                if (d > worst) { worst = d; worstEx = ex; }
            }
        }
        auto b0 = clk::now();
        for (long k = 0; k < reps; ++k) sink += tape.eval1(x0 + 1e-9 * static_cast<double>(k));
        auto b1 = clk::now();
        double per = std::chrono::duration<double, std::nano>(b1 - b0).count() / static_cast<double>(reps);
        ns.push_back(per);
        for (std::size_t k = 0; k < bxs.size(); ++k) bxs[k] = x0 + 1e-9 * static_cast<double>(k);
        auto c0 = clk::now();
        tape.evalMany(bxs.data(), bout.data(), bxs.size());
        auto c1 = clk::now();
        bns.push_back(std::chrono::duration<double, std::nano>(c1 - c0).count() / static_cast<double>(bxs.size()));
        sink += bout[3];
        {   // execução única: parse + (árvore direta se não há integral; senão compila a fita + avalia)
            const double parseI = std::chrono::duration<double, std::micro>(t1 - t0).count();
            if (!hasInt(e, root)) {
                ++noInt;
                auto d0 = clk::now();
                for (long k = 0; k < reps; ++k) {
                    e.xv = x0 + 1e-9 * static_cast<double>(k);
                    sink += e.eval(root);
                }
                auto d1 = clk::now();
                const double tns = std::chrono::duration<double, std::nano>(d1 - d0).count() / static_cast<double>(reps);
                treeNs.push_back(tns);
                one.push_back(parseI + tns * 1e-3);
            } else {
                one.push_back(parseI + std::chrono::duration<double, std::micro>(t2 - t1).count() + per * 1e-3);
            }
        }
        if (per > slowNs) { slowNs = per; slowest = ex; }
    }
    std::vector<double> sorted = ns;
    std::sort(sorted.begin(), sorted.end());
    double sum = 0;
    for (double v : ns) sum += v;
    auto pct = [&](double q) { return sorted[static_cast<std::size_t>(q * static_cast<double>(sorted.size() - 1))]; };
    std::printf("expressoes: %ld | reps: %ld | maxint: %d | ext: %d | nao-finitas: %ld\n", count, reps, maxInt, ext, bad);
    std::printf("flags: vmath=%d vexp=%d vscalar=%d | tol=%g\n", kVmath ? 1 : 0, kVexp ? 1 : 0, kVscalar ? 1 : 0, kTol);
    std::printf("parse medio: %.1f us | compila medio: %.1f us | com quadratura restante: %ld\n",
                parseUs / static_cast<double>(count), compUs / static_cast<double>(count), withQuad);
    std::printf("ns/eval  min %.0f | mediana %.0f | media %.0f | p99 %.0f | max %.0f\n",
                sorted.front(), pct(0.5), sum / static_cast<double>(count), pct(0.99), sorted.back());
    {
        std::sort(bns.begin(), bns.end());
        double bsum = 0;
        for (double v : bns) bsum += v;
        std::printf("lote(%d) ns/eval  mediana %.0f | media %.0f | p99 %.0f\n", static_cast<int>(LW),
                    bns[bns.size() / 2], bsum / static_cast<double>(count),
                    bns[static_cast<std::size_t>(0.99 * static_cast<double>(bns.size() - 1))]);
    }
    {
        std::sort(one.begin(), one.end());
        std::sort(treeNs.begin(), treeNs.end());
        double osum = 0;
        for (double v : one) osum += v;
        std::printf("execucao unica (parse + resolver, sem compilar quando nao ha integral): media %.1f us | mediana %.1f us | p99 %.1f us\n",
                    osum / static_cast<double>(one.size()), one[one.size() / 2],
                    one[static_cast<std::size_t>(0.99 * static_cast<double>(one.size() - 1))]);
        if (!treeNs.empty())
            std::printf("  %ld de %ld sem integral | arvore direta ns/eval: mediana %.0f | media %.0f\n", noInt, count,
                        treeNs[treeNs.size() / 2], std::accumulate(treeNs.begin(), treeNs.end(), 0.0) / static_cast<double>(treeNs.size()));
    }
    if (check) std::printf("maior dif. relativa vs referencia numerica: %.3g\n", worst);
    if (check && worst > 1e-13) std::printf("  pior caso: %s\n", worstEx.c_str());
    std::printf("mais lenta (%.0f ns): %s\n(checksum %g)\n", slowNs, slowest.c_str(), sink);
    return 0;
}

// precisão (ulp) e velocidade do vmath contra a libm
int vmtest() {
    warmup();
    struct T { const char* name; void (*v)(double*, const double*, int); double (*f)(double); double lo, hi; bool logu; };
    static double (*const fe)(double) = [](double x) { return std::exp(x); };
    static double (*const fl)(double) = [](double x) { return std::log(x); };
    static double (*const fs)(double) = [](double x) { return std::sin(x); };
    static double (*const fc)(double) = [](double x) { return std::cos(x); };
    static double (*const fa)(double) = [](double x) { return std::atan(x); };
    const T ts[] = {
        {"exp  [-700,700]", vexp, fe, -700, 700, false}, {"exp  [-2,2]", vexp, fe, -2, 2, false},
        {"log  1e-300..1e300", vlog, fl, 1e-300, 1e300, true}, {"log  [0.5,2]", vlog, fl, 0.5, 2, false},
        {"sin  [-10,10]", vsin, fs, -10, 10, false}, {"sin  [-1e5,1e5]", vsin, fs, -1e5, 1e5, false},
        {"cos  [-10,10]", vcos, fc, -10, 10, false}, {"cos  [-1e5,1e5]", vcos, fc, -1e5, 1e5, false},
        {"atan [-3,3]", vatan, fa, -3, 3, false}, {"atan 1e-8..1e8", vatan, fa, 1e-8, 1e8, true}};
    constexpr int N = 1 << 18;
    std::vector<double> x(N), y(N);
    Rng g{12345};
    std::printf("%-20s %-8s %-8s %-10s %-10s | %-10s %-10s  (ns/valor; esc = latencia L=1)\n", "funcao", "ulp(16)",
                "ulp esc", "vmath(16)", "libm", "vmath esc", "libm esc");
    double sink = 0;
    for (const T& t : ts) {
        for (int i = 0; i < N; ++i) {
            const double u = g.unit();
            x[i] = t.logu ? std::exp(std::log(t.lo) + u * (std::log(t.hi) - std::log(t.lo))) : t.lo + u * (t.hi - t.lo);
        }
        for (int i = 0; i < N; i += 16) t.v(&y[i], &x[i], 16);
        double mx = 0;
        for (int i = 0; i < N; ++i) {
            const double r = t.f(x[i]);
            const double ulp = std::nextafter(std::abs(r), INFINITY) - std::abs(r);
            mx = std::max(mx, std::abs(y[i] - r) / ulp);
        }
        double mx1 = 0;  // precisão do caminho escalar (L=1)
        for (int i = 0; i < N; i += 5) {
            double o;
            t.v(&o, &x[i], 1);
            const double r = t.f(x[i]);
            const double ulp = std::nextafter(std::abs(r), INFINITY) - std::abs(r);
            mx1 = std::max(mx1, std::abs(o - r) / ulp);
        }
        auto t0 = clk::now();
        for (int rep = 0; rep < 10; ++rep)
            for (int i = 0; i < N; i += 16) t.v(&y[i], &x[i], 16);
        auto t1 = clk::now();
        for (int rep = 0; rep < 10; ++rep)
            for (int i = 0; i < N; ++i) y[i] = t.f(x[i]);
        sink += y[5];
        auto t2 = clk::now();
        // latência escalar: cadeia dependente y = f(x[i] + 0*y), como numa expressão de verdade
        double yv = 0.0;
        for (int rep = 0; rep < 4; ++rep)
            for (int i = 0; i < N; ++i) {
                const double in = x[i] + yv * 0.0;
                double out;
                t.v(&out, &in, 1);
                yv = out;
            }
        auto t3 = clk::now();
        double yl = 0.0;
        for (int rep = 0; rep < 4; ++rep)
            for (int i = 0; i < N; ++i) yl = t.f(x[i] + yl * 0.0);
        auto t4 = clk::now();
        sink += yv + yl;
        auto ns = [](auto d, double n) { return std::chrono::duration<double, std::nano>(d).count() / n; };
        std::printf("%-20s %-8.2f %-8.2f %-10.2f %-10.2f | %-10.2f %-10.2f\n", t.name, mx, mx1, ns(t1 - t0, 10.0 * N),
                    ns(t2 - t1, 10.0 * N), ns(t3 - t2, 4.0 * N), ns(t4 - t3, 4.0 * N));
    }
    if (sink == 12345.6) std::puts("");
    return 0;
}


// lê uma linha CSV (campos entre aspas podem conter vírgulas)
std::vector<std::string> csvSplit(const std::string& line) {
    std::vector<std::string> out;
    std::string cur;
    bool q = false;
    for (std::size_t i = 0; i < line.size(); ++i) {
        const char ch = line[i];
        if (q) {
            if (ch == '"') {
                if (i + 1 < line.size() && line[i + 1] == '"') { cur += '"'; ++i; }
                else q = false;
            } else cur += ch;
        } else if (ch == '"') q = true;
        else if (ch == ',') { out.push_back(cur); cur.clear(); }
        else if (ch != '\r') cur += ch;
    }
    out.push_back(cur);
    return out;
}

// "int(<inner>)" com um só argumento? devolve <inner> (senão string vazia)
std::string singleArgInner(const std::string& ex) {
    if (ex.rfind("int(", 0) != 0 || ex.back() != ')') return "";
    const std::string inner = ex.substr(4, ex.size() - 5);
    int depth = 0;
    for (char ch : inner) {
        if (ch == '(') ++depth;
        else if (ch == ')') --depth;
        else if (ch == ',' && depth == 0) return "";
    }
    return inner;
}


// Decidable-subclass d(F)-f simplification (heavy pass item 1a,
// round 451): when d(int(f)) - f is a rational function of x (only
// Const/Var/Neg/Add/Sub/Mul/Div/PowI and integer-constant Pow), it
// can be normalised to a single numerator/denominator polynomial
// pair in long double and checked to be identically zero -- a
// symbolic proof for that subclass, not just numeric sampling.
// `scale` tracks the largest numerator-coefficient magnitude seen
// before cancellation, so the residual is judged relative to the
// terms that cancelled. Anything outside the subclass (trig, exp,
// ln, Floor, Int, parameters, ...) returns false: not decidable
// here, never counted as a failure.
struct RatFn {
    std::vector<long double> n, d;  // numerator / denominator polys
    long double scale = 0;
};
long double polyNorm(const std::vector<long double>& a) {
    long double m = 0;
    for (long double c : a) m = std::max(m, std::fabs(c));
    return m;
}
std::vector<long double> polyMul(const std::vector<long double>& a,
                                 const std::vector<long double>& b) {
    if (a.empty() || b.empty()) return {};
    std::vector<long double> r(a.size() + b.size() - 1, 0.0L);
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < b.size(); ++j) r[i + j] += a[i] * b[j];
    while (!r.empty() && r.back() == 0.0L) r.pop_back();
    return r;
}
std::vector<long double> polyAddSub(const std::vector<long double>& a,
                                    const std::vector<long double>& b, bool sub) {
    std::vector<long double> r(std::max(a.size(), b.size()), 0.0L);
    for (std::size_t i = 0; i < a.size(); ++i) r[i] += a[i];
    for (std::size_t i = 0; i < b.size(); ++i) r[i] += sub ? -b[i] : b[i];
    while (!r.empty() && r.back() == 0.0L) r.pop_back();
    return r;
}
bool ratExtract(const Engine& e, Id i, RatFn& out, int& budget) {
    if (--budget < 0) return false;
    const Node& nd = e.t[i];
    RatFn a, b;
    switch (nd.op) {
        case Op::Const:
            if (!std::isfinite((double)nd.v)) return false;
            out = {{nd.v}, {1.0L}, std::fabs(nd.v)};
            return true;
        case Op::Var:
            out = {{0.0L, 1.0L}, {1.0L}, 1.0L};
            return true;
        case Op::Neg:
            if (!ratExtract(e, nd.a, a, budget)) return false;
            for (long double& c : a.n) c = -c;
            out = a;
            return true;
        case Op::Add: case Op::Sub: {
            if (!ratExtract(e, nd.a, a, budget) || !ratExtract(e, nd.b, b, budget))
                return false;
            const auto t1 = polyMul(a.n, b.d), t2 = polyMul(b.n, a.d);
            out.n = polyAddSub(t1, t2, nd.op == Op::Sub);
            out.d = polyMul(a.d, b.d);
            out.scale = std::max({polyNorm(t1), polyNorm(t2),
                                  a.scale * polyNorm(b.d), b.scale * polyNorm(a.d),
                                  polyNorm(out.n)});
            break;
        }
        case Op::Mul:
            if (!ratExtract(e, nd.a, a, budget) || !ratExtract(e, nd.b, b, budget))
                return false;
            out.n = polyMul(a.n, b.n);
            out.d = polyMul(a.d, b.d);
            out.scale = std::max({a.scale * polyNorm(b.n), b.scale * polyNorm(a.n),
                                  polyNorm(out.n)});
            break;
        case Op::Div:
            if (!ratExtract(e, nd.a, a, budget) || !ratExtract(e, nd.b, b, budget))
                return false;
            if (b.n.empty()) return false;  // division by zero polynomial
            out.n = polyMul(a.n, b.d);
            out.d = polyMul(a.d, b.n);
            out.scale = std::max(a.scale * polyNorm(b.d), polyNorm(out.n));
            break;
        case Op::PowI: case Op::Pow: {
            long k;
            if (nd.op == Op::PowI) k = nd.n;
            else {
                const Node& ex = e.t[nd.b];
                if (ex.op != Op::Const || ex.v != std::floor((double)ex.v)) return false;
                k = (long)ex.v;
            }
            if (k < -32 || k > 32) return false;
            if (!ratExtract(e, nd.a, a, budget)) return false;
            if (k == 0) { out = {{1.0L}, {1.0L}, 1.0L}; return true; }
            const auto& baseN = k > 0 ? a.n : a.d;
            const auto& baseD = k > 0 ? a.d : a.n;
            if (baseD.empty()) return false;
            out.n = {1.0L}; out.d = {1.0L};
            for (long j = 0; j < std::labs(k); ++j) {
                out.n = polyMul(out.n, baseN);
                out.d = polyMul(out.d, baseD);
                if (out.n.size() > 129 || out.d.size() > 129) return false;
            }
            const long double bs = std::max({a.scale, polyNorm(a.n), polyNorm(a.d), 1.0L});
            out.scale = std::min(std::pow(bs, (long double)std::labs(k)), 1e290L);
            break;
        }
        default:
            return false;
    }
    if (out.n.size() > 129 || out.d.size() > 129 || out.d.empty()) return false;
    if (!std::isfinite((double)out.scale)) return false;
    return true;
}

// roadmap: roda cada linha do CSV (Expressão,Cai em,Trivial?). Confere (1) contra a quadratura numérica e
// (2) pela derivada: d(int(f)) tem que voltar f (vale também onde a quadratura diverge, como 1/x)
int tableTest(const char* path) {
    std::ifstream in(path);
    if (!in) { std::fprintf(stderr, "nao consegui abrir %s\n", path); return 1; }
    std::string line;
    std::getline(in, line);  // cabeçalho
    int total = 0, closed = 0, quad = 0, err = 0, mismatch = 0, rawMismatch = 0, dfail = 0, expectedOpen = 0;
    long hardChecks = 0, hardSkipped = 0;
    long ratDecidable = 0, ratProven = 0;
    double ratWorst = 0;
    std::vector<std::string> ratFails;
    std::vector<std::string> hardFails;
    std::vector<std::string> pending, cleared;
    std::printf("%-34s %-12s %-14s %-9s %s\n", "expressao", "tabela", "agora", "vs num.", "d/dx");
    while (std::getline(in, line)) {
        if (line.empty()) continue;
        const auto f = csvSplit(line);
        if (f.size() < 3) continue;
        ++total;
        std::string status;
        double worst = -1, dworst = -1, worstDef = -1;
        bool isClosed = false;
        try {
            Engine es;
            const Id rs = Parser(es, f[0]).parse();
            isClosed = !hasInt(es, rs);
            status = isClosed ? "forma fechada" : "quadratura";
            Engine en;
            en.symbolic = false;
            const Id rn = Parser(en, f[0]).parse();
            for (double x : {0.1, 0.2, 0.35}) {
                es.xv = en.xv = x;
                const double a = es.eval(rs), b = en.eval(rn);
                if (std::isfinite(a) && std::isfinite(b)) worst = std::max(worst, relDiff(a, b));
            }
            const std::string inner = singleArgInner(f[0]);
            if (isClosed && !inner.empty()) {  // d/dx da primitiva == integrando
                Engine ed, ei;
                const Id rd = Parser(ed, "d(" + f[0] + ")").parse();
                const Id ri = Parser(ei, inner).parse();
                for (double x : {0.15, 0.3, 0.45}) {
                    ed.xv = ei.xv = x;
                    const double a = ed.eval(rd), b = ei.eval(ri);
                    if (std::isfinite(a) && std::isfinite(b)) dworst = std::max(dworst, relDiff(a, b));
                }
                // Checagem a menos de constante, num intervalo limpo [0.1,0.2]:
                // compara F(0.2)-F(0.1) com a integral definida numérica no
                // mesmo intervalo. A comparação direta contra a quadratura
                // de 0 a x é inválida quando o integrando diverge em 0
                // (1/x, x^-2, 1/(x(x+1)), (x+1)/x) ou tem um polo dentro
                // de [0,x] (tan(2x+1), polo em x≈0.285): nesses casos a
                // "referência" numérica não é uma primitiva — ela devolve
                // uma constante espúria (ex: ~709.71 para int(1/x)) ou
                // valores sem sentido (~1e153 para int(x^-2)). A primitiva
                // simbólica está certa: a derivada dela bate (dworst ~ 0)
                // e a diferença em [0.1,0.2] bate a ~1e-15.
                try {
                    Engine edef;
                    edef.symbolic = false;
                    const Id rdef = Parser(edef, "int(" + inner + ",1,0.1,0.2)").parse();
                    edef.xv = 0;
                    const double numDef = edef.eval(rdef);
                    es.xv = 0.1;
                    const double f01 = es.eval(rs);
                    es.xv = 0.2;
                    const double f02 = es.eval(rs);
                    if (std::isfinite(numDef) && std::isfinite(f01) && std::isfinite(f02))
                        worstDef = relDiff(f02 - f01, numDef);
                } catch (const std::exception&) { worstDef = -1; }
                // Hardened verification (heavy pass item 1a, round 450):
                // seeded pseudo-random points/intervals, including ranges
                // beyond pi/2 and pi, where atan/log branch jumps hide
                // from the fixed small-x checks above. Derivative checks
                // at random points in [-3.7, 6.9]; definite-difference
                // checks F(b)-F(a) vs numeric quadrature on intervals
                // crossing pi/2 / pi (both signs) plus seeded random
                // intervals. A numeric reference is trusted only when
                // the whole-interval quadrature agrees with the sum of
                // its halves and the integrand stays finite and sane at
                // 33 sample points (poles/domain gaps are skipped, not
                // counted as failures).
                {
                    std::uint64_t rng = 0x9E3779B97F4A7C15ull ^ (std::uint64_t)(total * 2654435761u);
                    auto rnd = [&]() { rng = rng * 6364136223846793005ull + 1442695040888963407ull;
                                       return (double)(rng >> 11) * (1.0 / 9007199254740992.0); };
                    for (int i = 0; i < 12; ++i) {
                        const double x = -3.7 + 10.6 * rnd();
                        ed.xv = ei.xv = x;
                        const double a = ed.eval(rd), b = ei.eval(ri);
                        if (!std::isfinite(a) || !std::isfinite(b)) { ++hardSkipped; continue; }
                        ++hardChecks;
                        if (relDiff(a, b) > 1e-9) {
                            char buf[200];
                            std::snprintf(buf, sizeof buf, "%s d/dx at x=%.6g: %.3g", f[0].c_str(), x, relDiff(a, b));
                            hardFails.push_back(buf);
                        }
                    }
                    std::vector<std::pair<double,double>> ivals{{0.7,2.2},{2.2,3.8},{3.8,5.2},{-2.2,-0.7},{-3.8,-2.2}};
                    for (int i = 0; i < 6; ++i) {
                        const double a = -4.0 + 9.5 * rnd();
                        ivals.push_back({a, a + 0.4 + 1.2 * rnd()});
                    }
                    auto numDef = [&](double a, double b, double& out) {
                        char expr[512];
                        std::snprintf(expr, sizeof expr, "int(%s,1,%.17g,%.17g)", inner.c_str(), a, b);
                        Engine e; e.symbolic = false;
                        const Id r = Parser(e, expr).parse();
                        e.xv = 0; out = e.eval(r);
                        return std::isfinite(out);
                    };
                    for (auto [a, b] : ivals) {
                        double whole = 0, h1 = 0, h2 = 0;
                        bool ok = false;
                        try { ok = numDef(a, b, whole) && numDef(a, 0.5*(a+b), h1) && numDef(0.5*(a+b), b, h2); }
                        catch (const std::exception&) { ok = false; }
                        double maxF = 0, trap = 0; bool sane = ok;
                        for (int i = 0; sane && i <= 256; ++i) {
                            ei.xv = a + (b - a) * i / 256.0;
                            const double v = ei.eval(ri);
                            if (!std::isfinite(v)) sane = false;
                            else { maxF = std::max(maxF, std::abs(v));
                                   trap += v * (i == 0 || i == 256 ? 0.5 : 1.0); }
                        }
                        trap *= (b - a) / 256.0;
                        es.xv = a; const double fa = es.eval(rs);
                        es.xv = b; const double fb = es.eval(rs);
                        if (!sane || !std::isfinite(fa) || !std::isfinite(fb) ||
                            std::abs(whole - (h1 + h2)) > 1e-9 * (1.0 + std::abs(whole)) ||
                            maxF * (b - a) > 1e4 * (1.0 + std::abs(whole)) ||
                            // a pole inside can make adaptive quadrature
                            // return consistent finite garbage (whole ==
                            // halves); a coarse trapezoid over 257 samples
                            // disagrees grossly there, so distrust it
                            std::abs(trap - whole) > 0.02 * (1.0 + std::abs(whole)) +
                                                     0.02 * maxF * (b - a) / 32.0) { ++hardSkipped; continue; }
                        ++hardChecks;
                        if (relDiff(fb - fa, whole) > 1e-8) {
                            char buf[220];
                            std::snprintf(buf, sizeof buf, "%s on [%.6g,%.6g]: F diff vs quad %.3g",
                                          f[0].c_str(), a, b, relDiff(fb - fa, whole));
                            hardFails.push_back(buf);
                        }
                    }
                }
                // Rational-subclass d(F)-f == 0 proof (round 451).
                try {
                    Engine er;
                    const Id rr = Parser(er, "d(" + f[0] + ")-(" + inner + ")").parse();
                    RatFn rf;
                    int budget = 10000;
                    if (ratExtract(er, rr, rf, budget)) {
                        ++ratDecidable;
                        const double ratio = (double)(polyNorm(rf.n) /
                            std::max(1.0L, rf.scale));
                        ratWorst = std::max(ratWorst, ratio);
                        if (ratio <= 1e-12) ++ratProven;
                        else {
                            char buf[220];
                            std::snprintf(buf, sizeof buf,
                                          "%s: d(F)-f rational residual %.3g",
                                          f[0].c_str(), ratio);
                            ratFails.push_back(buf);
                        }
                    }
                } catch (const std::exception&) {}
            }
        } catch (const std::exception& ex) {
            status = std::string("ERRO: ") + ex.what();
            ++err;
        }
        if (status.rfind("ERRO", 0) != 0) (isClosed ? closed : quad)++;
        if (worst > 1e-8) {
            ++rawMismatch;
            if (worstDef >= 0 && worstDef <= 1e-8) {
                char buf[160], db[32];
                if (dworst < 0) std::snprintf(db, sizeof db, "-"); else std::snprintf(db, sizeof db, "%.1g", dworst);
                std::snprintf(buf, sizeof buf, "%s (vs num. em [0.1,0.2]: %.1g, d/dx: %s)", f[0].c_str(), worstDef, db);
                cleared.push_back(buf);
            } else ++mismatch;
        }
        if (dworst > 1e-9) ++dfail;
        const bool nonElem = f[2].rfind("imposs", 0) == 0 || f[0] == "int(x*tan(x))" || f[0] == "int(x*tanh(x))";
        if (!isClosed) {
            if (nonElem) ++expectedOpen;
            else pending.push_back(f[0]);
        }
        char wb[32], db[32];
        if (worst < 0) std::snprintf(wb, sizeof wb, "-"); else std::snprintf(wb, sizeof wb, "%.1g", worst);
        if (dworst < 0) std::snprintf(db, sizeof db, "-"); else std::snprintf(db, sizeof db, "%.1g", dworst);
        std::printf("%-34s %-12.12s %-14.14s %-9s %s\n", f[0].c_str(), f[2].c_str(), status.c_str(), wb, db);
    }
    std::printf("\ntotal %d | forma fechada %d | quadratura %d | erro de parser %d\n", total, closed, quad, err);
    std::printf("divergem da quadratura (>1e-8): %d (bruto, contra integral de 0: %d) | d/dx nao bate (>1e-9): %d\n", mismatch, rawMismatch, dfail);
    if (!cleared.empty()) {
        std::printf("sem divergencia real (%zu): a primitiva confere a menos de constante em [0.1,0.2];\n", cleared.size());
        std::printf("  a quadratura de referencia parte de 0, onde o integrando diverge (ou tem polo no intervalo):\n");
        for (const std::string& c : cleared) std::printf("    - %s\n", c.c_str());
    }
    std::printf("verificacao endurecida (pontos/intervalos com semente, alem de pi/2 e pi): %ld checagens, %ld puladas (polo/dominio), falhas: %zu\n", hardChecks, hardSkipped, hardFails.size());
    for (const std::string& h : hardFails) std::printf("  FALHA endurecida: %s\n", h.c_str());
    std::printf("d(F)-f racional decidivel: %ld casos, %ld provados zero (residuo <= 1e-12 do cancelamento), pior residuo %.3g, falhas: %zu\n",
                ratDecidable, ratProven, ratWorst, ratFails.size());
    for (const std::string& h : ratFails) std::printf("  FALHA d(F)-f: %s\n", h.c_str());
    std::printf("quadratura esperada (sem forma elementar / funcoes especiais): %d | pendentes: %zu\n", expectedOpen, pending.size());
    for (const std::string& p : pending) std::printf("  pendente: %s\n", p.c_str());
    return 0;
}

int selftest() {
    warmup();
    static const char* cases[] = {
        "int(x+3,5)/2", "int(x*exp(x),3)", "int(x^2*sin(2*x+1),2)", "int(cos(3*x),4,1,x)",
        "int(atan(x),2)", "int(exp(-x^2),1)", "int(1/(1+x^2),1)", "int(sqrt(2*x+1),2)",
        "int(ln(x+1),3)", "int((x+1)*(x+2)*exp(x),2)", "int(d(sin(x^2),3),3)", "int(tanh(x),2)",
        "int(erf(x),1)", "int(x*cosh(2*x),2)", "int(int(sin(x),2),3)", "int(exp(x),5)",
        "int(cbrt(x+1),2)", "int(sin(x)^2,2)", "d(x^3*sin(x),2)+int(cos(x),1,0,pi)",
        "asin(x/3)+acos(x/3)+log10(x+9)", "int(x*ln(x+1),1)",
        // branch cases (heavy pass item 1, round 430): antiderivatives
        // whose atan(tan(.)) form used to jump at pi/2 / pi; checked
        // below at points beyond both, against quadrature from 0.
        "int(sin(x)^2*cos(x)^2,1)", "int(1/(4-cos(x)^2),1)",
        "int(1/(2+sin(x)),1)", "int(1/(2+cos(x)),1)"};
    std::printf("%-40s %-9s %-11s %-11s %-11s %s\n", "expressao", "caminho", "ns simb.", "ns numer.", "dif. rel", "dif. sem.");
    const std::size_t ncases = sizeof(cases) / sizeof(cases[0]);
    long seedChecks = 0, seedSkipped = 0, seedFails = 0;
    double seedWorstAll = 0;
    for (std::size_t ci = 0; ci < ncases; ++ci) {
        const char* ex = cases[ci];
        Engine es, en;
        en.symbolic = false;
        Id rs = Parser(es, ex).parse(), rn = Parser(en, ex).parse();
        Tape ts(es, rs), tn(en, rn);
        double worst = 0;
        // Original cases keep the original points (gate comparability);
        // the branch cases (last 4) also check beyond pi/2 and pi.
        const bool branch = ci + 4 >= ncases;
        for (double x : {0.3, 1.1, 1.9}) worst = std::max(worst, relDiff(ts.eval1(x), tn.eval1(x)));
        if (branch)
            for (double x : {3.3, 4.2, 6.5}) worst = std::max(worst, relDiff(ts.eval1(x), tn.eval1(x)));
        // Seeded hardened points (heavy pass item 1a, round 451):
        // 16 pseudo-random x in [0.05, 2.9] for every case (inside
        // every case's domain), plus 16 more in [2.9, 7.0] for the
        // branch cases, beyond pi/2 and pi where atan/log jumps
        // hide. Kept in a separate column so the original diff
        // column stays comparable as a gate. Non-finite values on
        // either side are skipped, never counted as failures.
        double seedWorst = 0;
        {
            std::uint64_t rng = 0x9E3779B97F4A7C15ull ^ (std::uint64_t)((ci + 1) * 2654435761u);
            auto rnd = [&]() { rng = rng * 6364136223846793005ull + 1442695040888963407ull;
                               return (double)(rng >> 11) * (1.0 / 9007199254740992.0); };
            const int npts = branch ? 32 : 16;
            for (int i = 0; i < npts; ++i) {
                const double x = i < 16 ? 0.05 + 2.85 * rnd() : 2.9 + 4.1 * rnd();
                const double a = ts.eval1(x), b = tn.eval1(x);
                if (!std::isfinite(a) || !std::isfinite(b)) { ++seedSkipped; continue; }
                ++seedChecks;
                const double rd = relDiff(a, b);
                seedWorst = std::max(seedWorst, rd);
                if (rd > 1e-9) ++seedFails;
            }
            seedWorstAll = std::max(seedWorstAll, seedWorst);
        }
        auto bench = [&](Tape& tp, long n) {
            double acc = 0;
            auto b0 = clk::now();
            for (long k = 0; k < n; ++k) acc += tp.eval1(1.1 + 1e-9 * static_cast<double>(k));
            auto b1 = clk::now();
            if (acc == 12345.678) std::puts("");
            return std::chrono::duration<double, std::nano>(b1 - b0).count() / static_cast<double>(n);
        };
        std::printf("%-40s %-9s %-11.0f %-11.0f %-11.2g %.2g\n", ex, ts.hasQuadrature() ? "quadr." : "simbol.",
                    bench(ts, 20000), bench(tn, 2000), worst, seedWorst);
    }
    std::printf("verificacao com semente: %ld checagens, %ld puladas (dominio), falhas (>1e-9): %ld, pior dif. %.3g\n",
                seedChecks, seedSkipped, seedFails, seedWorstAll);
    return 0;
}

}  // namespace

int main(int argc, char** argv) {
    // --help (pedido da Cat, 09/12/2026): imprime o uso e sai com codigo 0,
    // sem avaliar nada. Aceito em qualquer posicao da linha de comando.
    auto printHelp = [&](const char* prog) {
        std::printf("uso: %s \"expr\" [x] [N]\n", prog);
        std::printf("  avalia a expressao em x (padrao 0); com N, mede ns/eval (escalar e lote)\n");
        std::printf("  ex.: %s \"int(x^2*sin(x),1)\" 1 200000\n", prog);
        std::printf("opcoes (qualquer posicao):\n");
        std::printf("  --time            mostra o tempo de parse+compilacao\n");
        std::printf("  --precise         modo preciso: long double (~19 digitos), mais lento, com aviso\n");
        std::printf("  --digits=N        tolerancia da quadratura = 10^-N\n");
        std::printf("  --tol=X           tolerancia da quadratura = X\n");
        std::printf("  --prec=max|std|fast|turbo   tolerancia 1e-14 | 1e-12 | 1e-9 | 1e-6\n");
        std::printf("  --selftest        simbolico vs numerico (25 casos, incl. ramo alem de pi)\n");
        std::printf("  --vmtest          precisao (ulp) e velocidade do vmath vs libm\n");
        std::printf("  --table arquivo.csv   roda o roadmap e confere cada linha\n");
        std::printf("  --gen [seed] [maxint] [ext]   expressao aleatoria\n");
        std::printf("  --rand [count] [seed] [reps] [maxint] [ext] [check]   bateria aleatoria\n");
        std::printf("  --help, -h        esta ajuda\n");
        std::printf("  --set a=2         liga o parametro simbolico a ao valor 2 (tambem: a=2 apos a expressao);\n");
        std::printf("                    identificador desconhecido vira parametro simbolico e, sem ligacao,\n");
        std::printf("                    o resultado sai impresso em forma simbolica (ex.: \"a*x+b\"),\n");
        std::printf("                    seguido de \"condicoes: ...\" quando a forma so vale sob condicoes\n");
        std::printf("                    (ex.: solve(a*x+b,-inf,inf) -> -(b/a), condicoes: a != 0);\n");
        std::printf("                    condicao violada por valor ligado e erro claro, nao inf/nan\n");
        std::printf("  --assume a>0      declara o sinal do parametro (a>0, a>=0, a<0, a<=0, a!=0;\n");
        std::printf("                    repetivel, intersecao) ou uma relacao (a>b, a>=b, a!=b,\n");
        std::printf("                    a>1, a<=-2.5; transitiva) ou o sinal de uma expressao\n");
        std::printf("                    composta de parametros (a+b>0, a*b!=0, sin(a)>0,\n");
        std::printf("                    a+b>c; sem x): regras de ramo, condicoes e simplify\n");
        std::printf("                    usam o declarado (ex.: --assume a>b\n");
        std::printf("                    simplify(abs(a-b)) -> a-b); contradicao com outro\n");
        std::printf("                    --assume ou com --set e erro claro\n");
        std::printf("funcoes: int(f,k[,a,b]) d(f,k) pd(f,v[,v...]) grad(f,k) hess(f,i,j) lap(f) jac(f1..fm,i,j) jacdet(f1,f2[,f3]) div(f1,f2[,f3]) curl(f1,f2) curl(f1,f2,f3,k) pint(f,v,lo,hi) int2(f,v1,lo1,hi1,v2,lo2,hi2) int3(f,v1,lo1,hi1,v2,lo2,hi2,v3,lo3,hi3) cov2(f,g1,g2,lo1,hi1,lo2,hi2) cov3(f,g1,g2,g3,lo1,hi1,lo2,hi2,lo3,hi3) polar(f,rlo,rhi,tlo,thi) cyl(f,rlo,rhi,tlo,thi,zlo,zhi) sph(f,rlo,rhi,tlo,thi,plo,phi) lint(F1,F2,px,py,lo,hi) lint(F1,F2,F3,px,py,pz,lo,hi) surf(f,px,py,pz,lo1,hi1,lo2,hi2) surf(F1,F2,F3,px,py,pz,lo1,hi1,lo2,hi2) crit(f[,s[,c]]) critval(f,s) critclass(f,s) lagr(f,g[,s[,c]]) lagrval(f,g,s) mtaylor(f,ax,ay,n) mtaylor3(f,ax,ay,az,n) mlimit(f,ax,ay) mlimit3(f,ax,ay,az) solve(f,a,b[,k]) lsolve2/3/4 lsolve solve2 simplify(f) expand(f) factor(f[,k]) groebner(f1,f2,...[,k]) gsolve(f1,f2,...[,s[,c]]) gcsolve(f1,f2,...[,s[,k]])\n");
        std::printf("  det inv trace transpose mmul eig eigvec (matrizes) cabs carg cadd/csub/cmul/cdiv\n");
        std::printf("  cinv cconj cexp clog csqrt csin ccos ctan csinh ccosh ctanh cpow csolve\n");
        std::printf("  limit taylor erfi ei li si ci dilog clausen fresnelc fresnels\n");
        std::printf("  ode ode2 odesys odesysn odelin odesyslin odesyslinf dsolve dsolve2\n");
        std::printf("  normpdf/normcdf(x[,mu,sigma]) norminv(p[,mu,sigma]) binompmf/binomcdf(k,n,p) binominv(p,n,prob) poispmf/poiscdf(k,lambda) poisinv(p,lambda) exppdf/expcdf(x,lambda) expinv(p,lambda) tpdf/tcdf(x,nu) tinv(p,nu) chi2pdf/chi2cdf(x,k) chi2inv(p,k) mean/var/varp/sd/sdp/median(x1,...) corr/regresslope/regressintercept(x1,y1,...)\n");
        std::printf("  laplace(f) ilaplace(F) fourier(f[,p]) ifourier(F[,p]) ztrans(f) iztrans(F): transformadas enxutas, x faz todos os papeis (t/s, t/w, n/z); fourier p=1 real, p=2 imag\n");
        std::printf("  heat(f,L,alpha[,N|x0,t0]) heatn(f,L,alpha[,N|x0,t0]) heatb(f,L,alpha,u0,u1[,N|x0,t0]) wave(f,g,L,c[,N|x0,t0]) laprect(f,L,H[,N|x0,y0]): EDP enxuta por separacao de variaveis (serie em x,y com N termos, padrao 50; ou valor numerico no ponto)\n");
        std::printf("  findroot(f,x0) nsolve2(f,g,x0,y0[,k]) nsolve3(f,g,h,x0,y0,z0[,k]): equacoes gerais (Newton amortecido / LM a partir do chute, k=componente); solve isola com varredura 1024, rejeita polo e acha raiz de multiplicidade par\n");
        std::printf("  seriesum(f,a[,b]) seriesconv(f,a): series (x=indice; b omitido/inf=infinita: formas fechadas classicas, Euler alternante, Euler-Maclaurin; conv 1/0, inconclusivo=erro)\n");
        std::printf("  gamma/lgamma/digamma/trigamma/erfc/zeta(x) beta(a,b) gammainc/gammaincu/gammap/gammaq(a,x) betainc(a,b,x) besselj/bessely/besseli/besselk(nu,x) polylog(s,z) hyp2f1(a,b,c,z) chyp2f1(ar,ai,br,bi,cr,ci,zr,zi[,k]) schyp2f1(ar,ai,br,bi,cr,ci,zr,zi[,k]) appellf1(a,b1,b2,a+1,u,v) cgammainc(a,z[,k]): funcoes especiais numericas (argumentos livres de x; gammainc=incompleta inferior, gammap/gammaq=regularizadas P/Q, betainc=I_x regularizada, polylog z em [-1,1])\n");
        std::printf("ambiente: CALC_TOL=1e-12 (quadratura) CALC_VMATH=0 (desliga vmath, usa libm)\n");
        std::printf("  CALC_PRECISE=1 (liga o modo preciso) CALC_VEXP=1 (vmath tambem em exp/ln)\n");
        std::printf("  CALC_VSCALAR=0 (sin/cos/atan escalares: libm em vez do vmath)\n");
        std::printf("  CALC_CHEB=0 (sem Chebyshev nas integrais internas) CALC_WARMUP=ms (padrao 300)\n");
        std::printf("  CALC_DIGITS=N (tol=10^-N) CALC_SYMBOLIC=0 (desliga o simbolico)\n");
        return 0;
    };
    if (argc < 2) {
        std::fprintf(stderr, "uso: %s \"expr\" [x] [N] | --gen | --rand | --selftest | --help\n", argv[0]);
        return 1;
    }
    kVscalar = true;  // sin/cos/atan escalares de linha reta ligados por padrao (CALC_VSCALAR=0 desliga)
    if (const char* s = std::getenv("CALC_TOL")) kTol = std::strtod(s, nullptr);
    if (const char* s = std::getenv("CALC_VEXP")) kVexp = std::strtol(s, nullptr, 10) != 0;
    if (const char* s = std::getenv("CALC_VSCALAR")) kVscalar = std::strtol(s, nullptr, 10) != 0;
    if (const char* s = std::getenv("CALC_VMATH")) kVmath = std::strtol(s, nullptr, 10) != 0;
    if (const char* s = std::getenv("CALC_SYMBOLIC")) kSymbolicDefault = std::strtol(s, nullptr, 10) != 0;
    if (const char* s = std::getenv("CALC_CHEB")) kCheb = std::strtol(s, nullptr, 10) != 0;
    if (const char* s = std::getenv("CALC_WARMUP")) kWarmMs = std::strtol(s, nullptr, 10);
    if (const char* s = std::getenv("CALC_DIGITS")) kTol = std::pow(10.0, -std::strtod(s, nullptr));
    if (const char* s = std::getenv("CALC_PRECISE")) kPrecise = std::strtol(s, nullptr, 10) != 0;
    bool showTime = false;
    std::vector<std::pair<std::string, long double>> bindings;  // --set a=2 / a=2 (symbolic parameters, part 1)
    std::vector<std::pair<std::string, int>> assumptions;  // --assume a>0 (part 24): name -> sign mask
    // --assume a>b / a>1 (part 26): lhs, kind (2 >, 1 >=, -1 <=, -2 <, 0 !=),
    // rhs name ("" = numeric constant in the last field)
    std::vector<std::tuple<std::string, int, std::string, long double>> relAssumptions;
    // --assume a+b>0 / sin(a)>0 / a+b>c (part 27): lhs text, kind, rhs text,
    // parsed with the main Parser once the Engine exists.
    std::vector<std::tuple<std::string, int, std::string>> exprAssumptions;
    {   // opções de precisão na linha de comando
        int w = 1;
        for (int i = 1; i < argc; ++i) {
            const std::string a = argv[i];
            if (a == "--time") showTime = true;
            else if (a == "--help" || a == "-h") return printHelp(argv[0]);
            else if (a == "--precise") kPrecise = true;
            else if (a.rfind("--digits=", 0) == 0) kTol = std::pow(10.0, -std::strtod(a.c_str() + 9, nullptr));
            else if (a.rfind("--tol=", 0) == 0) kTol = std::strtod(a.c_str() + 6, nullptr);
            else if (a.rfind("--set=", 0) == 0 || a == "--set") {
                const std::string kv = a == "--set" ? (i + 1 < argc ? argv[++i] : "") : a.substr(6);
                const std::size_t eq = kv.find('=');
                if (eq == std::string::npos || eq == 0) { std::fprintf(stderr, "erro: --set espera nome=valor\n"); return 1; }
                bindings.emplace_back(kv.substr(0, eq), std::strtold(kv.c_str() + eq + 1, nullptr));
            } else if (a.rfind("--assume=", 0) == 0 || a == "--assume") {
                const std::string kv = a == "--assume" ? (i + 1 < argc ? argv[++i] : "") : a.substr(9);
                // name (> | >= | < | <= | !=) (0 | name | number)
                // rhs 0: sign masks >0:1 >=0:3 <0:4 <=0:6 !=0:5 (part 24);
                // rhs name/number: relational assumption (part 26).
                std::size_t pos = std::string::npos;
                int mask = 0, kind = 0; std::size_t oplen = 0;
                // The comparison operator must sit at parenthesis
                // depth 0 (part 27: max(a,b)>0); the first <, > or !
                // inside parentheses is not it.
                pos = std::string::npos; mask = 0; kind = 0; oplen = 0;
                {
                    int depth = 0;
                    for (std::size_t j = 0; j < kv.size(); ++j) {
                        if (kv[j] == '(') ++depth;
                        else if (kv[j] == ')') --depth;
                        else if (depth == 0 &&
                                 (kv[j] == '<' || kv[j] == '>' || kv[j] == '!')) {
                            pos = j;
                            const std::string op = kv.substr(j, 2);
                            if (op == ">=") { mask = 3; kind = 1; oplen = 2; }
                            else if (op == "<=") { mask = 6; kind = -1; oplen = 2; }
                            else if (op == "!=") { mask = 5; kind = 0; oplen = 2; }
                            else if (kv[j] == '>') { mask = 1; kind = 2; oplen = 1; }
                            else if (kv[j] == '<') { mask = 4; kind = -2; oplen = 1; }
                            break;
                        }
                    }
                }
                const std::string nm = pos == std::string::npos ? "" : kv.substr(0, pos);
                const std::string rhs = (pos == std::string::npos || !oplen) ? "" : kv.substr(pos + oplen);
                auto nameOk = [](const std::string& v) {
                    return !v.empty() &&
                        v.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_") == std::string::npos &&
                        !(v[0] >= '0' && v[0] <= '9');
                };
                char* endp = nullptr;
                const long double rhsNum = rhs.empty() ? 0.0L
                    : std::strtold(rhs.c_str(), &endp);
                const bool numOk = endp && *endp == '\0' && endp != rhs.c_str() &&
                                   std::isfinite(static_cast<double>(rhsNum));
                if (!mask || nm.empty() || rhs.empty()) {
                    std::fprintf(stderr, "erro: --assume espera nome>0, nome>=0, nome<0, nome<=0, nome!=0, nome>nome, nome>numero ou expressao>expressao sem x (idem >=, <, <=, !=)\n");
                    return 1;
                }
                if (nameOk(nm) && rhs == "0") assumptions.emplace_back(nm, mask);
                else if (nameOk(nm) && nameOk(rhs)) relAssumptions.emplace_back(nm, kind, rhs, 0.0L);
                else if (nameOk(nm) && numOk) relAssumptions.emplace_back(nm, kind, "", rhsNum);
                else exprAssumptions.emplace_back(nm, kind, rhs);
            } else if (i > 1 && a.find('=') != std::string::npos &&
                       ((a[0] >= 'a' && a[0] <= 'z') || (a[0] >= 'A' && a[0] <= 'Z') || a[0] == '_') &&
                       a.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_", 0) == a.find('=')) {
                const std::size_t eq = a.find('=');
                bindings.emplace_back(a.substr(0, eq), std::strtold(a.c_str() + eq + 1, nullptr));
            } else if (a.rfind("--prec=", 0) == 0) {
                const std::string p = a.substr(7);
                kTol = p == "max" ? 1e-14 : p == "std" ? 1e-12 : p == "fast" ? 1e-9 : p == "turbo" ? 1e-6 : kTol;
            } else argv[w++] = argv[i];
        }
        argc = w;
        if (argc < 2) { std::fprintf(stderr, "uso: %s \"expr\" [x] [N] | --gen | --rand | --selftest | --vmtest\n", argv[0]); return 1; }
    }
    auto num = [&](int i, double def) { return argc > i ? std::strtod(argv[i], nullptr) : def; };
    try {
        if (std::strcmp(argv[1], "--selftest") == 0) return selftest();
        if (std::strcmp(argv[1], "--vmtest") == 0) return vmtest();
        if (std::strcmp(argv[1], "--table") == 0) return argc > 2 ? tableTest(argv[2]) : 1;
        if (std::strcmp(argv[1], "--gen") == 0) {
            Rng r{static_cast<std::uint64_t>(num(2, 1))};
            std::puts(genExpr(r, 10, static_cast<int>(num(3, 2)), static_cast<int>(num(4, 1))).c_str());
            return 0;
        }
        if (std::strcmp(argv[1], "--rand") == 0)
            return runRand(static_cast<long>(num(2, 1000)), static_cast<std::uint64_t>(num(3, 1)),
                           static_cast<long>(num(4, 200)), static_cast<int>(num(5, 2)),
                           static_cast<int>(num(6, 1)), static_cast<int>(num(7, 1)));

        if (kPrecise)  // modo preciso (item 9, parte 1): aviso ao usuário, como pede a Cat
            std::fprintf(stderr, "aviso: modo preciso — avaliação em long double (~19 dígitos decimais), mais lenta que o padrão; use quando precisar de precisão absoluta.\n");
        Engine e;
        for (const auto& [nm, val] : bindings) e.bindParam(nm, val);
        for (const auto& [nm, mask] : assumptions)
            if (!e.assumeParam(nm, mask))
                throw std::runtime_error("assuncoes contraditorias para o parametro " + nm);
        for (const auto& [nm, kind, rhs, c] : relAssumptions)
            if (!e.assumeRel(nm, kind, rhs, c))
                throw std::runtime_error("assuncoes contraditorias envolvendo o parametro " + nm);
        for (const auto& [lhs, kind, rhs] : exprAssumptions) {
            // Composite assumption (part 27): parse both sides as
            // plain parameter expressions -- no x/y/z, no int node,
            // no side-effect conditions (solve/int/...), and at
            // least one parameter (2>1 declares nothing).
            const std::size_t condsBefore = e.conds.size();
            Id l, r;
            try {
                l = Parser(e, lhs).parse();
                r = Parser(e, rhs).parse();
            } catch (const std::exception& ex) {
                throw std::runtime_error("erro: --assume invalido (" + lhs +
                                         " / " + rhs + "): " + ex.what());
            }
            auto hasInt = [&](Id root) {
                std::vector<Id> st{root};
                std::vector<char> seen(e.t.size(), 0);
                while (!st.empty()) {
                    const Id i = st.back(); st.pop_back();
                    if (i >= e.t.size() || seen[i]) continue;
                    seen[i] = 1;
                    const Node& nd = e.t[i];
                    if (nd.op == Op::Int) return true;
                    if (nd.op == Op::Const || nd.op == Op::Var ||
                        nd.op == Op::VarY || nd.op == Op::VarYp ||
                        nd.op == Op::VarZ || nd.op == Op::VarU ||
                        nd.op == Op::Param) continue;
                    st.push_back(nd.a);
                    if (nd.op == Op::Add || nd.op == Op::Sub ||
                        nd.op == Op::Mul || nd.op == Op::Div ||
                        nd.op == Op::Pow || nd.op == Op::Hypot ||
                        nd.op == Op::Atan2 || nd.op == Op::Max ||
                        nd.op == Op::Min) st.push_back(nd.b);
                    if (nd.op == Op::Pw) { st.push_back(nd.b); st.push_back(nd.c); }
                }
                return false;
            };
            const char* op = kind == 2 ? ">" : kind == 1 ? ">="
                             : kind == -1 ? "<=" : kind == -2 ? "<" : "!=";
            const std::string text = lhs + op + rhs;
            if (e.t[l].hasX || e.t[r].hasX || e.hasFreeYZ(l) ||
                e.hasFreeYZ(r) || hasInt(l) || hasInt(r) ||
                e.conds.size() != condsBefore ||
                (!e.hasParam(l) && !e.hasParam(r)))
                throw std::runtime_error(
                    "erro: --assume composto espera expressoes de parametros sem x: " + text);
            if (!e.assumeExpr(l, r, kind, text))
                throw std::runtime_error("assuncoes contraditorias: " + text);
        }
        if (!e.assumptionsConsistent())
            throw std::runtime_error("assuncoes contraditorias");
        if (const std::string bad = e.assumptionViolation(); !bad.empty())
            throw std::runtime_error("assuncao violada: " + bad);
        const double x0 = num(2, 0.0);
        const long bench = static_cast<long>(num(3, 0));
        auto t0 = clk::now();
        Id root = Parser(e, argv[1]).parse();
        auto t1 = clk::now();
        // Conditional results (symbolic part 6): an explicit condition
        // (solve/lsolve/dsolve2) that bound values violate is a clear
        // error, not a silent inf/NaN or a root outside its interval.
        if (const std::string bad = e.violatedCond(); !bad.empty())
            throw std::runtime_error("condicao violada: " + bad +
                                     " (resultado condicional nao vale com os valores ligados)");
        // Free y/z also prints symbolically (multivariable part 1):
        // the CLI only supplies x, so evaluating at a silent y = z = 0
        // would hide the expression pd/grad/simplify/factor returned.
        // With a bench count N the numeric path below is kept (timing
        // at y = z = 0, as before).
        if (e.hasUnboundParam(root) || e.hasUnboundCond() ||
            (bench == 0 && e.hasFreeYZ(root))) {  // symbolic result: print expression + conditions, not NaN
            std::printf("%s\n", e.toString(root).c_str());
            const std::vector<std::string> conds = e.conditionsOf(root);
            if (!conds.empty()) {
                std::printf("condicoes: ");
                for (std::size_t i = 0; i < conds.size(); ++i)
                    std::printf("%s%s", i ? ", " : "", conds[i].c_str());
                std::printf("\n");
            }
            if (showTime) std::printf("[simbolico] parse+resolve: %.1f us\n", std::chrono::duration<double, std::micro>(clk::now() - t0).count());
            return 0;
        }
        if (kPrecise) {  // modo preciso: árvore em long double, sem fita (a fita é double)
            const long double x0L = argc > 2 ? std::strtold(argv[2], nullptr) : 0.0L;
            e.xvl = x0L;
            const long double v = e.evalL(root);
            std::printf("%.19Lg\n", v);
            if (showTime) std::printf("[preciso] parse+resolve: %.1f us\n", std::chrono::duration<double, std::micro>(clk::now() - t0).count());
            if (bench > 0) {
                long double acc = 0;
                auto b0 = clk::now();
                for (long i = 0; i < bench; ++i) { e.xvl = x0L + 1e-9L * static_cast<long double>(i); acc += e.evalL(root); }
                auto b1 = clk::now();
                if (acc == 12345.678L) std::puts("");
                std::printf("preciso: escalar: %.1f ns/eval\n",
                            std::chrono::duration<double, std::nano>(b1 - b0).count() / static_cast<double>(bench));
            }
            return 0;
        }
        if (((bench == 0 || e.t[root].hasY) && !hasInt(e, root)) || hasPint(e, root)) {  // conta avulsa sem integral: avalia a árvore, sem compilar
            // (a fita nao conhece y: VarY cairia no ramo default do
            // compilador e avaliaria errado — expressoes com y/z, so as
            // devolvidas por groebner, avaliam sempre a arvore, com y = z = 0)
            e.xv = x0;
            const double v = e.eval(root);
            auto t3 = clk::now();
            std::printf("%.15g\n", v);
            if (showTime) std::printf("[arvore direta] parse+resolve: %.1f us\n", std::chrono::duration<double, std::micro>(t3 - t0).count());
            if (bench > 0) {  // mede o escalar na arvore (sem lote: a fita nao avalia y)
                double acc = 0;
                auto b0 = clk::now();
                for (long i = 0; i < bench; ++i) { e.xv = x0 + 1e-9 * static_cast<double>(i); acc += e.eval(root); }
                auto b1 = clk::now();
                if (acc == 12345.678) std::puts("");
                std::printf("arvore: escalar: %.1f ns/eval\n",
                            std::chrono::duration<double, std::nano>(b1 - b0).count() / static_cast<double>(bench));
            }
            return 0;
        }
        Tape tape(e, root);
        auto t2 = clk::now();
        std::printf("%.15g\n", tape.eval1(x0));
        if (showTime) std::printf("[fita] parse+compila+resolve: %.1f us\n", std::chrono::duration<double, std::micro>(clk::now() - t0).count());
        if (bench > 0) {
            double acc = 0;
            auto b0 = clk::now();
            for (long i = 0; i < bench; ++i) acc += tape.eval1(x0 + 1e-9 * static_cast<double>(i));
            auto b1 = clk::now();
            std::vector<double> xs(static_cast<std::size_t>(bench)), out(static_cast<std::size_t>(bench));
            for (long i = 0; i < bench; ++i) xs[static_cast<std::size_t>(i)] = x0 + 1e-9 * static_cast<double>(i);
            auto c0 = clk::now();
            tape.evalMany(xs.data(), out.data(), xs.size());
            auto c1 = clk::now();
            for (double v : out) acc += v;
            std::printf("parse: %.1f us | compila: %.1f us | escalar: %.1f ns/eval | lote(16): %.1f ns/eval (soma=%g)\n",
                        std::chrono::duration<double, std::micro>(t1 - t0).count(),
                        std::chrono::duration<double, std::micro>(t2 - t1).count(),
                        std::chrono::duration<double, std::nano>(b1 - b0).count() / static_cast<double>(bench),
                        std::chrono::duration<double, std::nano>(c1 - c0).count() / static_cast<double>(bench), acc);
        }
    } catch (const std::exception& ex) {
        std::fprintf(stderr, "erro: %s\n", ex.what());
        return 1;
    }
}
