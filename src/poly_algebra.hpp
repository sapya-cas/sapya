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

// ======== etapa B: racionais, raízes quadráticas, trigonometria, substituição ========
inline bool Engine::noX(Id i) const { return !t[i].hasX; }
inline Id Engine::linNode(double a, double b) { return add(mul(cst(a), X), cst(b)); }
// Nó linear a*x+b com coeficientes do tipo T (item 9, parte 3): no
// modo preciso os coeficientes racionais chegam em long double.
template <typename T> inline Id Engine::linNodeT(T a, T b) { return add(mul(cst((long double)a), X), cst((long double)b)); }
// Coeficientes simbólicos em long double (item 9, parte 2): no modo
// preciso o coeficiente é calculado em long double; no padrão,
// reproduz exatamente o double antigo (bit-idêntico), para os gates
// não mudarem. Só os coeficientes irracionais (sqrt/pi/log) entram
// aqui; os racionais de ratIntegrate/polyCoef ficam para a parte 3.
inline Id Engine::cstP(double d, long double l) { return cst(kPrecise ? l : (long double)d); }
// Nó linear a*x+b com coeficientes em long double no modo preciso.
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

// ======== item 11 (nucleo algebrico), parte 1: MDC de polinomios ========
// Divisao polinomial com resto (a = q*b + r, grau r < grau b).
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
        // Em aritmetica exata o coeficiente lider some; em ponto
        // flutuante sobra um residuo de arredondamento (que pode
        // encolher ate denormal e travar o laco: c = residuo/lb vira 0
        // e o grau nunca baixa — travamento visto na rodada 162 em
        // polySqfreeT para D = (x^2+1)^2 (x-1)). Zerar explicito:
        // cada iteracao baixa o grau em exatamente 1.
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
// MDC (Euclides) de dois polinomios, devolvido monico; {} em caso de
// falha (entrada degenerada ou sem convergencia) e {1} quando o MDC e
// trivial. O resto e tratado como zero quando sua norma cai abaixo de
// 1e-12 da escala global — 1e-9 era frouxo demais: duas raizes reais
// simples muito proximas (separacao ~3,5e-5, ex.: -4 e -3,99996512 em
// (x^7+16383)(x+4)) deixam o resto do Euclides em ~3e-10 da escala,
// e a Yun aceitava o fator espurio (x-m), m = media do par, tratando-o
// como raiz dupla (parte 38). O resto de um MDC verdadeiro e ~0 exato
// (ou ~eps da escala); 1e-12 separa os dois regimes com margem.
template <typename T> inline std::vector<T> Engine::polyGCDT(std::vector<T> a, std::vector<T> b) {
    ptrim(a);
    ptrim(b);
    if (pzero(a) || pzero(b)) return {};
    const T sc = std::max(polyNormT<T>(a), polyNormT<T>(b));
    if (!(sc > T(0)) || !std::isfinite(sc)) return {};
    const std::vector<T> a0 = a, b0 = b;  // originais, para validar o MDC
    for (int it = 0; it < 512; ++it) {
        if (b.size() <= 1) return {T(1)};  // resto constante: MDC trivial
        auto qr = polyDivModT<T>(a, b);
        std::vector<T>& r = qr.second;
        if (r.empty() || pzero(r) || polyNormT<T>(r) <= T(1e-12) * sc) {
            const T lb = b.back();
            if (lb == T(0)) return {};
            // Validacao (parte 38): o resto do Euclides e uma
            // estatistica ruim — ele sai deflacionado pelas divisoes
            // pelos coeficientes lideres (~1e5) — e aceita (x-m)
            // espurio quando duas raizes simples estao proximas
            // (gap 2e-7: resto ~1e-8, abaixo de 1e-12*escala). A
            // divisao direta nao deflaciona: b tem de dividir a0 e b0
            // com resto <= 1e-12 da escala. Para o par espurio,
            // P'(m) ~ 0,9 (linear no gap) contra ~1e-9 de uma raiz
            // dupla verdadeira — 5 ordens de separacao. Sem a
            // validacao, devolve-se o MDC trivial (fail-soft: a Yun
            // trata o polinomio como livre de quadrados e o
            // factorPolyT recupera as raizes simples).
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

// ======== item 11 (nucleo algebrico), parte 2: Euclides estendido, fatoracao livre de quadrados (Yun) e reducao de Hermite ========
// Euclides estendido: s*a + t*b = g, com g monico; false em falha
// (mesma tolerancia de resto do polyGCDT). Se o MDC e trivial, g = {1}
// e (s, t) sao os coeficientes de Bezout da identidade.
template <typename T> inline bool Engine::polyGCDXT(std::vector<T> a, std::vector<T> b,
                                             std::vector<T>& g, std::vector<T>& s, std::vector<T>& t) {
    ptrim(a);
    ptrim(b);
    if (pzero(a) || pzero(b)) return false;
    const T sc = std::max(polyNormT<T>(a), polyNormT<T>(b));
    if (!(sc > T(0)) || !std::isfinite(sc)) return false;
    std::vector<T> s0{1}, t0{0}, s1{0}, t1{1};
    for (int it = 0; it < 512; ++it) {
        if (b.size() <= 1) {  // resto constante: MDC trivial {1}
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
// Inverso de a modulo m (m monico, coprimo com a); {} se nao existe ou falha.
template <typename T> inline std::vector<T> Engine::polyModInvT(const std::vector<T>& a, const std::vector<T>& m) {
    std::vector<T> g, s, t;
    if (!polyGCDXT<T>(a, m, g, s, t)) return {};
    if (g.size() > 1) return {};  // MDC nao-trivial: sem inverso
    std::vector<T> r = polyDivModT<T>(s, m).second;
    ptrim(r);
    return r;
}
// Fatoracao livre de quadrados (Yun): D = lc * prod f_i^i, f_i monicos,
// livres de quadrados e coprimos dois a dois; false em falha numerica
// (divisao nao-exata ou MDC vazio). So vale para grau >= 2.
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
        // Limpa o ruido de arredondamento do Euclides (~1e-16) nos
        // coeficientes do fator (exceto o lider, monico): sem isso, um
        // fator x sai como x + 4,4e-16 e a primitiva tem o polo
        // deslocado — F(0) sai finito e enorme (~1e30) em vez de
        // singular, e o integral() subtrai essa constante espuria
        // (bug visto na rodada 162 para D com fator x repetido).
        if (f.size() > 1) {
            const T scf = polyNormT<T>(f);
            for (std::size_t k = 0; k + 1 < f.size(); ++k)
                if (std::abs(f[k]) <= std::min(T(1e-12) * scf, T(0.5))) f[k] = T(0);  // (parte 70) teto 0,5, mesmo padrao da parte 66: com scf ~ 1e24 (ex.: (x^9+1e12)(x+1e12), fatia y=0 do produto (9,1) C=1e12) o limiar 1e-12*scf = 1e12 zerava os coeficientes genuinos 1e12 e a Yun devolvia x^10+1e24 — o factorPolyT fatorava o polinomio errado em 5 quadraticas e o nonicFactorOnce2T recebia 5 fatores em vez de 6; medido: o f pre-limpeza e exato (ruido 0), entao o teto so preserva coeficientes genuinos; abaixo de scf 5e11 nada muda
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
// Um passo de Hermite: ∫ P/(U V^k) dx = A/V^(k-1) + ∫ B/(U V^(k-1)) dx,
// com deg A < deg V, gcd(U, V) = 1 e V livre de quadrados. A sai da
// congruencia -(k-1)*A*U*V' = P (mod V); B sai da divisao exata por V.
// false se o inverso modular nao existe ou a verificacao falha.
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
// Reducao de Hermite para ∫ N/D dx com D de fatores repetidos (grau <= 16,
// multiplicidades <= 12): reduz cada fator repetido ate o denominador ficar
// livre de quadrados e resolve o resto pelo caminho normal (dd <= 3 ou Q^n).
// (integracao — madrugada 11/12, parte 1: o teto era 6; 1/(x-1)^7..12 e
// x^3/(x-1)^12 caiam em quadratura. O passo de Hermite e aritmetica
// polinomial pura (derivada, resto, inverso mod V), sem sistema linear —
// nao ha limite estrutural em 6; o sqfree ja lida com multiplicidade 12,
// e os checks de resto (1e-9) continuam valendo.)
// NIL quando nao ha fator repetido, quando D e potencia pura de quadratica
// (ramo Q^n proprio) ou quando o resto livre de quadrados nao fecha.
// (integracao — madrugada 12/12, parte 45: teto dd 16 -> 24. Same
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
    if (fac.size() == 1 && fac[0].first.size() == 3) return NIL;  // D = Q^n: ramo proprio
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
    // Resto livre de quadrados: caminho completo (base -> Hermite -> PF
    // geral, parte 3) — a base sozinha recusaria Dcur de grau >= 4
    // (ex.: x^5/(x^4+1)^3, que a Hermite reduz a Dcur = x^4+1).
    // (integracao — madrugada 11/12, parte 2: resto zero) Se a Hermite
    // zerou o resto (ex.: N = V'/k, como x^3/(x^4+16)^k, x^5/(x^6+1)^2,
    // x^4/(x^5+1)^2), a integral e so a parte racional: ratIntegrateT(0,
    // Dcur) devolve NIL (zero confundido com falha — a base so devolve
    // no-zero para dd <= 3 e a PF devolve NIL com R = 0), e o caminho
    // inteiro falhava. Com P = 0 o resto e 0, sem chamar o caminho.
    Id rest = pzero(P) ? cst(T(0)) : ratIntegrateT<T>(P, Dcur);
    if (rest == NIL) return NIL;
    Id polyPart = Q.empty() ? NIL : fromCoefT<T>(Q, 1);
    return plus(plus(polyPart, ratParts), rest);
}

// i como razão de polinômios N/D (coeficientes, menor grau primeiro).
// Template em T (item 9, parte 3); o wrapper double reproduz o antigo.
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

// ======== item 11 (nucleo algebrico), parte 5: simplify(f) ========
// Se f(x) e uma funcao racional N/D (ratCoefT), cancela o MDC(N, D)
// (polyGCDT) e devolve a razao reduzida N'/D' como no (D' monico);
// se nao ha fator comum, ou f nao e racional, devolve f inalterado
// (sem reconstruir o no — nenhuma mudanca de arredondamento). O no
// devolvido avalia igual a f onde f esta definida e estende
// continuamente os pontos de singularidade removivel (ex.:
// simplify((x^2-1)/(x-1)) em x=1 vale 2, onde a forma original da
// 0/0 = nan). Nao e a regra de partes polinomial proibida (rodadas
// 7/8) — e algebra de polinomios, sem expansao que cancele. Guardas:
// graus <= 64; MDC trivial/falha ou resto de divisao nao desprezivel
// (tolerancia 1e-9 da escala, a mesma do polyGCDT) -> f inalterado.
// N identicamente 0 -> cst(0). Nao simplifica subexpressoes: so o
// todo, quando ele e racional.
// Part 23 (heavy symbolic, scope d): GCD cancellation with symbolic
// parameters. For a top-level quotient N/D whose sides are
// polynomials in at most 3 atoms (x, parameters, and non-polynomial
// subexpressions treated as independent indeterminates -- an identity
// in indeterminates stays valid under substitution), map the atoms
// onto x/y/z, reuse the validated numeric multivariate GCD paths
// (univariate / simplifyRat2T / simplifyRat3T, each with exact-
// division and point validation), then substitute the atoms back.
// simplify((a^2-b^2)/(a-b)) -> a+b, simplify((x^2-a^2)/(x-a)) -> x+a.
// No cancellation, >3 atoms, free y/z (would clash with the slots),
// or a non-quotient shape: fall back to expandPoly (part 2), never
// a wrong value. The result equals f wherever f is defined and
// extends removable singularities, as in the numeric paths.
// Part 25: cancelOnly=true is the subexpression mode -- no
// cancellation returns f itself (never expandPoly), so a quotient
// nested inside sin/ln/sqrt/... is only rewritten when a genuine
// common factor cancels.
template <typename T> inline Id Engine::simplifyRatParamT(Id f, bool cancelOnly) {
    auto fallback = [&]() { return cancelOnly ? f : expandPoly(f); };
    if (hasFreeVar(f, Op::VarY) || hasFreeVar(f, Op::VarZ) ||
        hasFreeVar(f, Op::VarYp))
        return fallback();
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
                if (nd.n == 0 || std::abs(nd.n) > 16) return false;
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
    // Slot order: x first when present, then the rest as met.
    std::sort(keys.begin(), keys.end(), [](const std::string& u,
                                           const std::string& v) {
        return (u == "x") > (v == "x");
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
    std::unordered_map<std::string, Id> keySlot;
    for (std::size_t i = 0; i < keys.size(); ++i) keySlot[keys[i]] = slot[i];
    auto build = [&](const PolyMap& p) {
        Id r = NIL;
        for (const auto& [m, c] : p) {
            MonoKey ms;
            for (const auto& [k, e] : m) {
                const int sh = e - std::min(0, minExp[k]);
                if (sh != 0) ms[k] = sh;
            }
            bool isNeg = false;
            const Id term = monoNode(ms, c, keySlot, isNeg);
            if (r == NIL) r = isNeg ? ng(term) : term;
            else r = isNeg ? sub(r, term) : add(r, term);
        }
        return r == NIL ? cst(T(0)) : r;
    };
    const Id g = dv(build(N), build(D));
    Id r;
    if (keys.size() == 1) r = simplifyRatT<T>(g, true);  // pure quotient attempt (part 25)
    else if (keys.size() == 2) r = simplifyRat2T<T>(g);
    else r = simplifyRat3T<T>(g);
    if (r == g) return fallback();  // no cancellation: old behaviour
    // Substitute atoms back for the slots.
    std::unordered_map<Id, Id> back;
    for (std::size_t i = 0; i < keys.size(); ++i) {
        auto it = atoms.find(keys[i]);
        if (it == atoms.end()) return fallback();
        back[slot[i]] = it->second;
    }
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
// cancelOnly=true (part 25): f is a subexpression whose children
// were already processed; only a genuine GCD cancellation may
// rewrite it, otherwise f itself comes back (no simplifyTree,
// no expandPoly, no subexpression pass).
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
    }
    // Symbolic parameters: GCD cancellation over the atoms (part 23),
    // falling back to expandPoly (part 2). The numeric GCD paths
    // below read a Param coefficient as 0, so they must not run
    // directly on a parametric f.
    if (hasParam(f)) return simplifyRatParamT<T>(f, cancelOnly);
    std::vector<T> N, D;
    if (!ratCoefT<T>(f, N, D)) {
        if (!t[f].hasY) return f;
        Id r = simplifyRat2T<T>(f);  // parte 16: MDC multivariado em x, y
        if (r != f) return r;
        r = simplifyRat3T<T>(f);  // parte 34: MDC geral em x, y, z
        if (r != f) return r;
        return simplifyRatSep3T<T>(f);  // parte 15: racional em x, y, z
    }
    ptrim(N);
    ptrim(D);
    if (N.size() > 65 || D.size() > 65) return f;
    if (pzero(D)) return f;  // nao deve acontecer (ratCoefT recusa D=0)
    if (pzero(N)) return cst(T(0));
    if (D.size() <= 1) return f;  // polinomio: nada a cancelar
    std::vector<T> G = polyGCDT<T>(N, D);
    if (G.empty() || G.size() <= 1) return f;  // trivial ou falha
    const T scN = polyNormT<T>(N), scD = polyNormT<T>(D);
    auto qN = polyDivModT<T>(N, G);
    auto qD = polyDivModT<T>(D, G);
    if (!qN.second.empty() && !pzero(qN.second) && polyNormT<T>(qN.second) > T(1e-9) * scN) return f;
    if (!qD.second.empty() && !pzero(qD.second) && polyNormT<T>(qD.second) > T(1e-9) * scD) return f;
    std::vector<T> Np = qN.first, Dp = qD.first;
    ptrim(Np);
    ptrim(Dp);
    if (Dp.empty() || Dp.back() == T(0)) return f;
    const T lc = Dp.back();  // D' monico (valor preservado: N' e D' divididos por lc)
    for (T& v : Np) v /= lc;
    for (T& v : Dp) v /= lc;
    ptrim(Np);
    ptrim(Dp);
    if (Dp.size() <= 1) return fromCoefT<T>(Np, 0);
    return dv(fromCoefT<T>(Np, 0), fromCoefT<T>(Dp, 0));
}
inline Id Engine::simplifyRat(Id f) { return simplifyRatT<double>(f); }
inline Id Engine::simplifyRatL(Id f) { return simplifyRatT<long double>(f); }

// ======== item 11 (nucleo algebrico), parte 6: factor(f[,k]) ========
// Fatora um polinomio sobre os reais em fatores irredutiveis monicos
// (lineares x-r e quadraticos x^2+px+q), contando multiplicidade:
// factorPolyT devolve o coeficiente lider lc e a lista de fatores
// (cada fator repetido segundo a sua multiplicidade), ordenada de
// forma deterministica — lineares por raiz crescente, depois
// quadraticos por parte real crescente. Algoritmo: fatoracao livre
// de quadrados de Yun (polySqfreeT, que separa as multiplicidades)
// + raizes de cada fator livre de quadrados por Durand-Kerner
// (polyRootsDKT; as raizes sao simples, entao o DK converge bem) +
// agrupamento em lineares/quadraticos como no ratIntegratePFT. Cada
// passo e validado (produto dos fatores == fator livre de quadrados
// e produto total * lc == polinomio original); qualquer falha devolve
// false e o chamador devolve f inalterado. Nao e a regra de partes
// polinomial proibida (rodadas 7/8) — e algebra de polinomios, sem
// expansao que cancele. Guardas: grau 1..20 (o DK cobre ate 20).
template <typename T> inline bool Engine::factorPolyT(const std::vector<T>& P, T& lc,
                                              std::vector<std::vector<T>>& fac) {
    std::vector<T> Pm = P;
    ptrim(Pm);
    const int d = static_cast<int>(Pm.size()) - 1;
    if (d < 1 || d > 20) return false;
    lc = Pm.back();
    if (lc == T(0) || !std::isfinite(lc)) return false;
    for (T& v : Pm) v /= lc;  // monico
    fac.clear();
    const T sc = std::max(T(1), polyNormT<T>(Pm));
    if (d == 1) {  // linear: um so fator (x + c0)
        fac.push_back(Pm);
        return true;
    }
    std::vector<std::pair<std::vector<T>, int>> sqf;
    if (!polySqfreeT<T>(Pm, sqf)) {
        // Yun falhou (Euclides numerico em grau alto, ex.:
        // (x-1)(x^5+2)(x^5+3) ou (x^5+2x^4+3x^3+4x^2+5x+7)(x^5+3)
        // — o DK converge bem nesses casos): tenta o DK direto no
        // polinomio monico, como se fosse livre de quadrados (mesmo
        // fallback do polyComplexRootsT). Se houver raiz multipla, o
        // DK falha (den -> 0) ou a validacao do produto reprova —
        // mesmo comportamento de antes (false), sem tocar nos casos
        // que passavam pelo Yun.
        sqf = {{Pm, 1}};
    }
    const T rtol = T(1e-8);  // mesma tolerancia do ratIntegratePFT
    // Validacao por raizes (parte 39): a Yun pode fundir duas raizes
    // simples muito proximas (gap ~1e-6, ex.: -7 e -6,99999878 em
    // (x^7+823542)(x+7), fatia z=7 de (x^7+y^7+z^7)(x+y+z+1)) num
    // fator espurio de multiplicidade 2 — o resto do Euclides e a
    // divisao direta da parte 38 nao distinguem o par de uma raiz
    // dupla verdadeira, porque P(m) e P'(m) no ponto medio m sao
    // quadraticos no gap (~3e-7, abaixo de 1e-12*escala). As raizes
    // DK do polinomio original distinguem: uma raiz dupla verdadeira
    // volta duas vezes coincidentes, e o par simples volta separado
    // pelo gap. Se alguma parte de mult >= 2 nao tem duas raizes DK
    // coincidentes (dentro de 1e-8*(1+|m|)), descarta-se a Yun e usa
    // o fallback livre de quadrados (o DK direto recupera as raizes
    // simples). Fail-soft: se o DK falhar, mantem-se a Yun.
    {
        bool hasMult = false;
        for (const auto& sq : sqf) if (sq.second >= 2) { hasMult = true; break; }
        if (hasMult) {
            std::vector<std::complex<T>> z;
            if (polyRootsDKT<T>(Pm, z)) {
                bool spurious = false;
                for (const auto& sq : sqf) {
                    if (sq.second < 2 || spurious) continue;
                    const std::vector<T>& g = sq.first;
                    std::vector<std::complex<T>> zg;
                    if (g.size() == 2) {
                        zg.push_back(std::complex<T>(-g[0] / g[1], T(0)));
                    } else if (!polyRootsDKT<T>(g, zg)) { spurious = true; break; }
                    for (const auto& m : zg) {
                        const T tol = T(1e-8) * (T(1) + std::abs(m));
                        std::vector<std::complex<T>> near;
                        for (const auto& r : z) if (std::abs(r - m) <= tol) near.push_back(r);
                        if (near.size() < 2) { spurious = true; break; }
                        // (parte 43) Distancia mutua: duas raizes DK
                        // coincidentes (raiz dupla verdadeira) ficam
                        // a ~1e-10 uma da outra com o polimento longo
                        // da parte 43; um par simples proximo (ex.:
                        // -7 e -6,99999998, gap 2e-8, em
                        // (x^9+40353606)(x+7)) fica separado pelo gap
                        // — e ambas caem dentro de tol de m, entao a
                        // contagem sozinha nao distingue. Se as duas
                        // mais proximas estao separadas por mais de
                        // 1e-9*(1+|m|), o "fator duplo" da Yun e
                        // espurio: descarta-se a Yun e o DK direto
                        // recupera as raizes simples.
                        T best = std::abs(near[0] - near[1]);
                        for (std::size_t a = 0; a < near.size(); ++a)
                            for (std::size_t b = a + 1; b < near.size(); ++b)
                                best = std::min(best, std::abs(near[a] - near[b]));
                        if (best > T(1e-9) * (T(1) + std::abs(m))) { spurious = true; break; }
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
            if (!polyRootsDKT<T>(fi, z)) return false;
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
                    if (j < 0) return false;  // raiz complexa sem conjugado
                    const T a = zi.real(), b = std::abs(zi.imag());
                    fiFac.push_back({a * a + b * b, T(-2) * a, T(1)});
                    used[static_cast<std::size_t>(i)] = 1;
                    used[static_cast<std::size_t>(j)] = 1;
                }
            }
            {   // validacao: o produto dos fatores reproduz fi
                std::vector<T> prod{T(1)};
                for (const auto& fv : fiFac) prod = pmul(prod, fv);
                if (prod.size() != fi.size()) return false;
                const T scf = std::max(T(1), polyNormT<T>(fi));
                for (std::size_t k = 0; k < fi.size(); ++k)
                    if (std::abs(prod[k] - fi[k]) > T(1e-6) * scf) return false;
            }
        }
        for (int m = 0; m < mult; ++m)
            for (const auto& fv : fiFac) fac.push_back(fv);
    }
    // Ordem deterministica: lineares por raiz crescente, depois
    // quadraticos por parte real crescente (p = -2a) e q crescente.
    std::sort(fac.begin(), fac.end(), [](const std::vector<T>& a, const std::vector<T>& b) {
        const bool al = a.size() == 2, bl = b.size() == 2;
        if (al != bl) return al;  // lineares primeiro
        if (al) return -a[0] < -b[0];
        if (a[1] != b[1]) return a[1] > b[1];
        return a[0] < b[0];
    });
    {   // validacao total: lc * produto dos fatores == P
        std::vector<T> prod{T(1)};
        for (const auto& fv : fac) prod = pmul(prod, fv);
        if (prod.size() != Pm.size()) return false;
        for (std::size_t k = 0; k < Pm.size(); ++k)
            if (std::abs(lc * prod[k] - P[k]) > T(1e-6) * sc) return false;
    }
    return true;
}
// Numero de fatores irredutiveis de f (contando multiplicidade);
// -1 quando f nao e um polinomio de grau 1..18 fatoravel.
template <typename T> inline int Engine::factorCountT(Id f) const {
    std::vector<T> N, D;
    if (!ratCoefT<T>(f, N, D)) return t[f].hasY ? factorCountMulT<T>(f) : -1;  // parte 15 + 17: separavel e multivariado
    ptrim(N);
    ptrim(D);
    if (D.size() > 1 || N.size() <= 1 || N.size() > 19) return -1;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(N, lc, fac)) return -1;
    return static_cast<int>(fac.size());
}
inline int Engine::factorCount(Id f) const { return factorCountT<double>(f); }
inline int Engine::factorCountL(Id f) const { return factorCountT<long double>(f); }
// factor(f): o produto lc * fatores, como no (avalia igual a f);
// factor(f,0): o numero de fatores; factor(f,k): o k-esimo fator
// monico (k >= 1, na ordem deterministica do factorPolyT). Quando f
// nao e fatoravel, k < 0 devolve f inalterado e k >= 0 devolve NIL
// (o parser transforma em erro claro com a contagem).
template <typename T> inline Id Engine::factorRatT(Id f, int k) {
    std::vector<T> N, D;
    if (!ratCoefT<T>(f, N, D)) return t[f].hasY ? factorRatMulT<T>(f, k) : (k < 0 ? f : NIL);  // parte 15 + 17
    ptrim(N);
    ptrim(D);
    if (D.size() > 1 || N.size() <= 1 || N.size() > 19) return k < 0 ? f : NIL;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(N, lc, fac)) return k < 0 ? f : NIL;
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
