// factor_mv.hpp -- inline definitions of struct Engine members declared
// in symbolic.hpp (split phase 2, round 528; last module, split complete).
// Multivariate factorisation in 2D/3D.
// Included by symbolic.hpp after the class definition; not a standalone header.

// ======== item 11 (nucleo algebrico), parte 15: factor/simplify em 3 variaveis (separaveis) ========
// Polinomios/racionais em x, y, z que sao separaveis — f = s * X(x) * Y(y) * Z(z),
// produto de um polinomio univariado por variavel (vezes um escalar) — fatoram e
// simplificam por variavel, com o maquinario univariado das partes 1-6
// (polyGCDT / factorPolyT). Polinomios genuinamente multivariados em
// x, y fatoram na parte 17 (casos homogeneo e substituicao monomial);
// os demais (ex.: x^2-y^2+x-y) exigem fatoracao multivariada geral,
// que fica para a proxima parte; aqui eles devolvem f inalterado
// (sem k) / erro claro (com k), nunca um valor errado.
// Nao e a regra de partes polinomial proibida (rodadas 7/8) — e algebra de
// polinomios, sem expansao que cancele. Guardas: grau <= 20 por variavel
// (polyCoef3T) e <= 20 por fator univariado (factorPolyT).
// Testa se a grade 3D c e um produto externo: devolve o escalar s e as
// tres partes univariadas monicas (ou {1} quando a variavel nao aparece),
// com s * ax * ay * az == c. false quando nao e separavel.
template <typename T> inline bool Engine::separable3T(const std::vector<std::vector<std::vector<T>>>& cin,
                                              T& s, std::vector<T>& ax, std::vector<T>& ay, std::vector<T>& az) {
    std::vector<std::vector<std::vector<T>>> c = cin;
    ptrim3T<T>(c);
    const T sc = pnorm3T<T>(c);
    if (c.empty() || !(sc > T(0)) || !std::isfinite(sc)) return false;
    // Pivo: a entrada de maior modulo (minimiza o erro relativo).
    std::size_t i0 = 0, j0 = 0, k0 = 0;
    T piv = T(0);
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k)
                if (std::abs(c[i][j][k]) > std::abs(piv)) { piv = c[i][j][k]; i0 = i; j0 = j; k0 = k; }
    if (piv == T(0)) return false;
    const std::size_t nx = c.size();
    std::size_t ny = 0, nz = 0;
    for (const auto& pl : c) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
    ax.assign(nx, T(0));
    ay.assign(ny, T(0));
    az.assign(nz, T(0));
    for (std::size_t i = 0; i < nx; ++i) ax[i] = c[i][j0][k0];
    for (std::size_t j = 0; j < ny; ++j) ay[j] = c[i0][j][k0] / piv;
    for (std::size_t k = 0; k < nz; ++k) az[k] = c[i0][j0][k] / piv;
    // (parte 57) Tolerancia POR ENTRADA, nao pela escala global sc:
    // o modelo ax*ay*az e construido da linha/coluna do pivo, entao
    // ele casa a cruz do pivo por construcao; a unica coisa que o
    // teste verifica sao os termos cruzados (ex.: x^9*y^9). Com
    // tol = 1e-9*sc, um polinomio SOMA x^9+y^9+C passava como
    // separavel quando C >= ~31623: o termo cruzado que o modelo
    // inventa vale 1/C, e 1/C <= 1e-9*C; a validacao de 8 pontos do
    // factorSep3T tambem passava para C >= ~1,97e7 (no ponto (3,3,3)
    // o erro x^9*y^9/C = 3,87e8/C fica abaixo de 1e-6*C), e o
    // factor devolvia 10 fatores espurios (x^9+C)(y^9+C)/C em vez de
    // 1 — e 20 no produto decico x nonico com C = 7e7. A tolerancia
    // por entrada (relativa ao proprio coeficiente, com piso 1e-9
    // absoluto) rejeita o termo inventado (1/C >> 1e-9) e continua
    // aceitando separaveis genuinos: neles o modelo e exato a menos
    // de arredondamento ~1e-16 relativo, e entradas nulas do modelo
    // sao exatamente nulas (um dos fatores e 0).
    // (parte 60) Tolerancia relativa a max(|c|, |model|), SEM piso
    // absoluto: com o piso 1e-9 da parte 57, o termo cruzado
    // inventado 1/C passava quando C > 1e9 — x^10+y^10+1e12 virava
    // "separavel" com 10 fatores espurios (as 5 quadraticas de
    // x^10+C mais as 5 de y^10+C), e o mesmo para nonic (10) e
    // undecic (12); a validacao de 8 pontos do factorSep3T tambem
    // nao pegava (erro x^10*y^10/C ~ 3,5e-3 em (3,3,3) contra
    // 1e-6*C = 1e6). Sem piso, 1/C e rejeitado para qualquer C:
    // o modelo genuino e exato a menos de ~1e-16 relativo, e uma
    // entrada nula do modelo so e nao-nula quando os tres fatores
    // sao nao-nulos — i.e. termo inventado de verdade, nao ruido.
    for (std::size_t i = 0; i < nx; ++i)
        for (std::size_t j = 0; j < ny; ++j)
            for (std::size_t k = 0; k < nz; ++k) {
                const T model = ax[i] * ay[j] * az[k];
                if (std::abs(c[i][j][k] - model) > T(1e-9) * std::max(std::abs(c[i][j][k]), std::abs(model))) return false;
            }
    // Normaliza as partes para monicas, acumulando o escalar em s.
    s = T(1);
    std::vector<T>* parts[3] = {&ax, &ay, &az};
    for (auto* pp : parts) {
        ptrim(*pp);
        if (pp->empty()) return false;
        const T lc = pp->back();
        if (lc == T(0) || !std::isfinite(lc)) return false;
        s *= lc;
        for (T& v : *pp) v /= lc;
    }
    return true;
}
// Grade 3D do produto externo s * ax(x) * ay(y) * az(z).
template <typename T> inline std::vector<std::vector<std::vector<T>>> Engine::outer3T(T s, const std::vector<T>& ax,
                                                                               const std::vector<T>& ay, const std::vector<T>& az) {
    std::vector<std::vector<std::vector<T>>> c(ax.size(), std::vector<std::vector<T>>(ay.size(), std::vector<T>(az.size(), T(0))));
    for (std::size_t i = 0; i < ax.size(); ++i)
        for (std::size_t j = 0; j < ay.size(); ++j)
            for (std::size_t k = 0; k < az.size(); ++k) c[i][j][k] = s * ax[i] * ay[j] * az[k];
    ptrim3T<T>(c);
    return c;
}
// Produto de duas grades 3D (convolucao). false quando alguma
// dimensao passa de 21 (mesmo teto do Mul do polyCoef3T: grau <= 20);
// grade vazia na entrada (polinomio nulo) da produto nulo.
template <typename T> inline bool Engine::pmulGrid3T(
        const std::vector<std::vector<std::vector<T>>>& a, const std::vector<std::vector<std::vector<T>>>& b,
        std::vector<std::vector<std::vector<T>>>& c) {
    if (a.empty() || b.empty()) { c.clear(); return true; }
    std::size_t ay = 0, az = 0, by = 0, bz = 0;
    for (const auto& pl : a) { ay = std::max(ay, pl.size()); for (const auto& row : pl) az = std::max(az, row.size()); }
    for (const auto& pl : b) { by = std::max(by, pl.size()); for (const auto& row : pl) bz = std::max(bz, row.size()); }
    if (a.size() + b.size() > 22 || ay + by > 22 || az + bz > 22) return false;
    c.assign(a.size() + b.size() - 1,
        std::vector<std::vector<T>>(ay + by - 1, std::vector<T>(az + bz - 1, T(0))));
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < a[i].size(); ++j)
            for (std::size_t k = 0; k < a[i][j].size(); ++k) {
                if (a[i][j][k] == T(0)) continue;
                for (std::size_t d = 0; d < b.size(); ++d)
                    for (std::size_t e = 0; e < b[d].size(); ++e)
                        for (std::size_t g = 0; g < b[d][e].size(); ++g)
                            c[i + d][j + e][k + g] += a[i][j][k] * b[d][e][g];
            }
    ptrim3T<T>(c);
    return true;
}
// i como razao de polinomios N/D em x, y, z (grades 3D). Espelho do
// ratCoefT com polyCoef3T / padd3T / psub3T / pmulGrid3T; Div por
// constante ja vem do polyCoef3T. Guardas: profundidade <= 30,
// dimensao de grade <= 19, expoente |n| <= 16.
template <typename T> inline bool Engine::ratCoef3T(Id i, std::vector<std::vector<std::vector<T>>>& N,
                                     std::vector<std::vector<std::vector<T>>>& D, int depth) const {
    if (depth > 30) return false;
    std::vector<std::vector<std::vector<T>>> c;
    if (polyCoef3T<T>(i, c)) { N = c; D = {{{T(1)}}}; return true; }
    const Node nd = t[i];
    std::vector<std::vector<std::vector<T>>> n1, d1, n2, d2;
    switch (nd.op) {
        case Op::Neg:
            if (!ratCoef3T<T>(nd.a, N, D, depth + 1)) return false;
            for (auto& pl : N) for (auto& row : pl) for (T& v : row) v = -v;
            return true;
        case Op::Add: {
            if (!ratCoef3T<T>(nd.a, n1, d1, depth + 1) || !ratCoef3T<T>(nd.b, n2, d2, depth + 1)) return false;
            std::vector<std::vector<std::vector<T>>> p1, p2;
            if (!pmulGrid3T<T>(n1, d2, p1) || !pmulGrid3T<T>(n2, d1, p2) || !pmulGrid3T<T>(d1, d2, D)) return false;
            N = padd3T<T>(p1, p2);
            break;
        }
        case Op::Sub: {
            if (!ratCoef3T<T>(nd.a, n1, d1, depth + 1) || !ratCoef3T<T>(nd.b, n2, d2, depth + 1)) return false;
            std::vector<std::vector<std::vector<T>>> p1, p2;
            if (!pmulGrid3T<T>(n1, d2, p1) || !pmulGrid3T<T>(n2, d1, p2) || !pmulGrid3T<T>(d1, d2, D)) return false;
            N = psub3T<T>(p1, p2);
            break;
        }
        case Op::Mul:
            if (!ratCoef3T<T>(nd.a, n1, d1, depth + 1) || !ratCoef3T<T>(nd.b, n2, d2, depth + 1)) return false;
            if (!pmulGrid3T<T>(n1, n2, N) || !pmulGrid3T<T>(d1, d2, D)) return false;
            break;
        case Op::Div: {
            if (!ratCoef3T<T>(nd.a, n1, d1, depth + 1) || !ratCoef3T<T>(nd.b, n2, d2, depth + 1)) return false;
            if (pnorm3T<T>(n2) == T(0)) return false;
            if (!pmulGrid3T<T>(n1, d2, N) || !pmulGrid3T<T>(d1, n2, D)) return false;
            break;
        }
        case Op::PowI: {
            if (nd.n == 0 || std::abs(nd.n) > 16) return false;
            if (!ratCoef3T<T>(nd.a, n1, d1, depth + 1)) return false;
            if (nd.n < 0) std::swap(n1, d1);
            if (pnorm3T<T>(n1) == T(0) && nd.n < 0) return false;
            N = {{{T(1)}}};
            D = {{{T(1)}}};
            for (int k = 0; k < std::abs(nd.n); ++k) {
                std::vector<std::vector<std::vector<T>>> tN, tD;
                if (!pmulGrid3T<T>(N, n1, tN) || !pmulGrid3T<T>(D, d1, tD)) return false;
                N = std::move(tN);
                D = std::move(tD);
            }
            break;
        }
        default: return false;
    }
    if (N.empty() || D.empty()) return false;
    return true;
}
// No de um fator univariado na variavel var (0 = x, 1 = y, 2 = z).
template <typename T> inline Id Engine::fromCoefVar3T(int var, const std::vector<T>& coef) {
    std::vector<std::vector<std::vector<T>>> c;
    if (var == 0) { c.assign(coef.size(), std::vector<std::vector<T>>(1, std::vector<T>(1, T(0)))); for (std::size_t i = 0; i < coef.size(); ++i) c[i][0][0] = coef[i]; }
    else if (var == 1) { c.assign(1, std::vector<std::vector<T>>(coef.size(), std::vector<T>(1, T(0)))); for (std::size_t j = 0; j < coef.size(); ++j) c[0][j][0] = coef[j]; }
    else { c.assign(1, std::vector<std::vector<T>>(1, std::vector<T>(coef.size(), T(0)))); for (std::size_t k = 0; k < coef.size(); ++k) c[0][0][k] = coef[k]; }
    return fromCoef3T<T>(c);
}
// Fatora um polinomio separavel em x, y, z (grade 3D): devolve o
// escalar total lc e a lista de fatores (variavel, coeficientes
// univariados), na ordem x, depois y, depois z (em cada variavel, a
// ordem deterministica do factorPolyT). Validacao: lc * produto dos
// fatores == grade original em 8 pontos (eval3T, tolerancia 1e-6 da
// escala). false quando nao e separavel, constante ou nao fatoravel.
template <typename T> inline bool Engine::factorSep3T(const std::vector<std::vector<std::vector<T>>>& c,
                                              T& lc, std::vector<std::pair<int, std::vector<T>>>& fac) {
    T s;
    std::vector<T> ax, ay, az;
    if (!separable3T<T>(c, s, ax, ay, az)) return false;
    lc = s;
    fac.clear();
    const std::vector<T>* parts[3] = {&ax, &ay, &az};
    for (int v = 0; v < 3; ++v) {
        const std::vector<T>& p = *parts[static_cast<std::size_t>(v)];
        if (p.size() <= 1) continue;  // variavel ausente: so escalar
        T lcp;
        std::vector<std::vector<T>> fp;
        if (!factorPolyT<T>(p, lcp, fp)) return false;
        if (lcp != T(1)) return false;  // parte monica: nao deve acontecer
        for (const auto& fv : fp) fac.emplace_back(v, fv);
    }
    if (fac.empty()) return false;  // constante: nao fatoravel
    // Validacao numerica em 8 pontos (x, y, z).
    static const T pts[8][3] = {{T(0.3), T(1.7), T(-0.9)}, {T(1), T(2), T(3)}, {T(2), T(-1), T(0.5)},
                                {T(-1.5), T(0.25), T(2)}, {T(0), T(1), T(1)}, {T(3), T(3), T(3)},
                                {T(0.5), T(0.5), T(0.5)}, {T(2), T(2), T(-2)}};
    for (const auto& pt : pts) {
        T sc0 = T(0), sc1 = T(0);
        const T v0 = eval3T<T>(c, pt[0], pt[1], pt[2], sc0);
        T vp = lc;
        for (const auto& fv : fac) {
            const T& vv = fv.first == 0 ? pt[0] : fv.first == 1 ? pt[1] : pt[2];
            T acc = T(0);
            for (std::size_t q = fv.second.size(); q-- > 0;) acc = acc * vv + fv.second[q];
            vp *= acc;
        }
        sc1 = std::abs(vp);
        if (std::abs(v0 - vp) > T(1e-6) * std::max(T(1), std::max(sc0, sc1))) return false;
    }
    return true;
}
// Numero de fatores irredutiveis de um polinomio separavel em x, y, z
// (contando multiplicidade); -1 quando nao e separavel/fatoravel.
template <typename T> inline int Engine::factorCountSep3T(Id f) const {
    std::vector<std::vector<std::vector<T>>> c;
    if (!polyCoef3T<T>(f, c)) return -1;
    T lc;
    std::vector<std::pair<int, std::vector<T>>> fac;
    if (!factorSep3T<T>(c, lc, fac)) return -1;
    return static_cast<int>(fac.size());
}
// factor(f[,k]) para polinomio separavel em x, y, z (mesma semantica
// do factorRatT: sem k, o produto lc * fatores; k=0, a contagem;
// k>=1, o k-esimo fator). k < 0 devolve f inalterado quando nao e
// separavel/fatoravel; k >= 0 devolve NIL (erro claro no parser).
template <typename T> inline Id Engine::factorRatSep3T(Id f, int k) {
    std::vector<std::vector<std::vector<T>>> c;
    if (!polyCoef3T<T>(f, c)) return k < 0 ? f : NIL;
    T lc;
    std::vector<std::pair<int, std::vector<T>>> fac;
    if (!factorSep3T<T>(c, lc, fac)) return k < 0 ? f : NIL;
    if (k == 0) return cst(T(fac.size()));
    if (k >= 1) {
        if (k > static_cast<int>(fac.size())) return NIL;
        return fromCoefVar3T<T>(fac[static_cast<std::size_t>(k) - 1].first, fac[static_cast<std::size_t>(k) - 1].second);
    }
    Id r = cst(lc);
    for (const auto& fv : fac) r = mul(r, fromCoefVar3T<T>(fv.first, fv.second));
    return r;
}
// ======== item 11 (nucleo algebrico), parte 17: fatoracao multivariada em 2 variaveis ========
// factor(f[,k]) para polinomios genuinamente multivariados em x e y,
// em dois casos que se reduzem a fatoracao univariada (factorPolyT):
// (a) homogeneo de grau total n: P(x,y) = y^n * Q(x/y), Q(t) = P(t,1);
// cada fator de Q vira fator de P — linear (t-r) -> (x-r*y),
// quadratico (t^2+p*t+q) -> (x^2+p*x*y+q*y^2) — e o que sobra de
// y^n quando deg Q < n vira (n - deg Q) copias do fator y;
// (b) substituicao monomial: P = x^i0 * y^j0 * Q(x^a*y^b), com (a,b)
// primitivo e todos os termos sobre o raio (i0,j0) + k*(a,b); cada
// fator de Q vira fator em m = x^a*y^b, mais i0 copias de x e j0 de
// y. O caso (a) cobre x^2-y^2, x^3-y^3, x^4-y^4, x^2+xy+y^2
// (irredutivel: 1 fator) e monomios; o caso (b) cobre x^2*y^2-1 =
// (xy-1)(xy+1), x^2*y^2-x^4*y^4, etc. Polinomios fora dos dois casos
// (ex.: x^2-y^2+x-y = (x-y)(x+y+1)) seguem sem fatorar — exigem
// fatoracao multivariada geral (proxima parte). Validacao: lc *
// produto dos fatores == grade original, coeficiente a coeficiente
// (tolerancia 1e-6 da escala). Nao e a regra de partes polinomial
// proibida (rodadas 7/8) — e algebra de polinomios, sem expansao que
// cancele. Guardas: grau <= 20 por variavel (polyCoef3T), grau
// total <= 20 (factorPolyT), sem z.
// Fatora um polinomio homogeneo em x, y (grade 2D c[i][j]): devolve
// o escalar lc e os fatores como grades 2D. false quando nao e
// homogeneo, constante ou Q nao fatora.
template <typename T> inline bool Engine::factorHom2T(const std::vector<std::vector<T>>& c,
                                              T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    int n = -1;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            if (c[i][j] != T(0)) n = std::max(n, static_cast<int>(i + j));
    if (n < 1) return false;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            if (c[i][j] != T(0) && static_cast<int>(i + j) != n) return false;
    std::vector<T> Q(static_cast<std::size_t>(n) + 1, T(0));
    for (int k = 0; k <= n; ++k) {
        const int j = n - k;
        if (k < static_cast<int>(c.size()) && j >= 0 && j < static_cast<int>(c[static_cast<std::size_t>(k)].size()))
            Q[static_cast<std::size_t>(k)] = c[static_cast<std::size_t>(k)][static_cast<std::size_t>(j)];
    }
    ptrim(Q);
    if (Q.empty()) return false;
    fac.clear();
    if (Q.size() <= 1) {  // Q constante: P = lc * y^n
        lc = Q[0];
        for (int t = 0; t < n; ++t) fac.push_back(std::vector<std::vector<T>>{std::vector<T>{T(0), T(1)}});
        return true;
    }
    T lcQ;
    std::vector<std::vector<T>> qfac;
    if (!factorPolyT<T>(Q, lcQ, qfac)) return false;
    lc = lcQ;
    int m = 0;
    for (const auto& qf : qfac) {
        if (qf.size() == 2) {  // (t + c0) -> (x + c0*y)
            std::vector<std::vector<T>> g(2, std::vector<T>(2, T(0)));
            g[1][0] = T(1);
            g[0][1] = qf[0];
            fac.push_back(g);
            m += 1;
        } else if (qf.size() == 3) {  // (t^2 + p*t + q0) -> (x^2 + p*x*y + q0*y^2)
            std::vector<std::vector<T>> g(3, std::vector<T>(3, T(0)));
            g[2][0] = T(1);
            g[1][1] = qf[1];
            g[0][2] = qf[0];
            fac.push_back(g);
            m += 2;
        } else return false;
    }
    for (int t = 0; t < n - m; ++t) fac.push_back(std::vector<std::vector<T>>{std::vector<T>{T(0), T(1)}});  // fator y
    return true;
}
// Fatora P = x^i0 * y^j0 * Q(x^a*y^b) (grade 2D): devolve o escalar
// lc e os fatores como grades 2D. false quando os termos nao estao
// sobre um unico raio, (a,b) e axial (caso univariado, que o
// separavel ja cobre) ou Q nao fatora. Quando o raio desce em y
// (b < 0), P = x^i0 * y^jmin * S(x^a, y^|b|), com S homogeneo de
// grau K em (u,v) = (x^a, y^|b|) e S(t,1) = Q(t): cada fator de Q
// vira fator em (u,v) — linear (t-r) -> (x^a - r*y^|b|), quadratico
// (t^2+p*t+q) -> (x^2a + p*x^a*y^|b| + q*y^2|b|) — e o prefator
// monomial e x^i0 * y^jmin (jmin = j0 + b*K). Antes desta parte, o
// ramo b < 0 montava grades com b+1 colunas e lancava
// std::length_error (ex.: factor(x^4-y^2,0) e factor(y^2+x^2*y+x^4,0)
// abortavam o factor); agora fatora: x^4-y^2 = (x^2-y)(x^2+y) e
// y^2+x^2*y+x^4 e irredutivel (1 fator).
template <typename T> inline bool Engine::factorMono2T(const std::vector<std::vector<T>>& c,
                                               T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    int i0 = -1, j0 = -1, tot0 = -1;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            if (c[i][j] != T(0) && (tot0 < 0 || static_cast<int>(i + j) < tot0 ||
                                    (static_cast<int>(i + j) == tot0 && static_cast<int>(i) < i0))) {
                i0 = static_cast<int>(i);
                j0 = static_cast<int>(j);
                tot0 = static_cast<int>(i + j);
            }
    if (i0 < 0) return false;
    // Direcao: termo de menor grau total acima de (i0,j0).
    int i1 = -1, j1 = -1, tot1 = -1;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            if (c[i][j] != T(0) && static_cast<int>(i + j) > tot0 &&
                (tot1 < 0 || static_cast<int>(i + j) < tot1 ||
                 (static_cast<int>(i + j) == tot1 && static_cast<int>(i) < i1))) {
                i1 = static_cast<int>(i);
                j1 = static_cast<int>(j);
                tot1 = static_cast<int>(i + j);
            }
    if (i1 < 0) return false;  // monomio: homogeneo ja cobre
    int a = i1 - i0, b = j1 - j0;
    int g = a < 0 ? -a : a, h = b < 0 ? -b : b;
    while (h != 0) { const int r = g % h; g = h; h = r; }
    if (g == 0) return false;
    a /= g;
    b /= g;
    if (a < 0 || (a == 0 && b < 0)) { a = -a; b = -b; }  // a > 0, ou a == 0 e b > 0
    if (a == 0 || b == 0) return false;  // axial: univariado
    int K = -1;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j) {
            if (c[i][j] == T(0)) continue;
            const int ti = static_cast<int>(i) - i0, tj = static_cast<int>(j) - j0;
            if (ti * b != tj * a || ti % a != 0 || ti / a < 0) return false;
            K = std::max(K, ti / a);
        }
    if (K < 0) return false;
    std::vector<T> Q(static_cast<std::size_t>(K) + 1, T(0));
    for (int k = 0; k <= K; ++k)
        Q[static_cast<std::size_t>(k)] = c[static_cast<std::size_t>(i0 + a * k)][static_cast<std::size_t>(j0 + b * k)];
    ptrim(Q);
    if (Q.empty()) return false;
    fac.clear();
    // b >= 0: fatores em m = x^a*y^b, como antes — linear (m + c0),
    // quadratico (m^2 + p*m + q0). b < 0: fatores em (u,v) =
    // (x^a, y^|b|) — linear (u + c0*v), quadratico
    // (u^2 + p*u*v + q0*v^2). jmon e a menor potencia de y em P
    // (j0 quando b >= 0, j0 + b*K quando b < 0).
    const int bb = b < 0 ? -b : b;
    const int jmon = b < 0 ? j0 + b * K : j0;
    if (Q.size() <= 1) {  // Q constante: P = lc * x^i0 * y^jmon
        lc = Q[0];
    } else {
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(Q, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            if (qf.size() == 2) {
                if (b >= 0) {  // (m + c0), m = x^a*y^b
                    std::vector<std::vector<T>> gr(static_cast<std::size_t>(a) + 1, std::vector<T>(static_cast<std::size_t>(b) + 1, T(0)));
                    gr[static_cast<std::size_t>(a)][static_cast<std::size_t>(b)] = T(1);
                    gr[0][0] = qf[0];
                    fac.push_back(gr);
                } else {  // (u + c0*v), u = x^a, v = y^bb
                    std::vector<std::vector<T>> gr(static_cast<std::size_t>(a) + 1, std::vector<T>(static_cast<std::size_t>(bb) + 1, T(0)));
                    gr[static_cast<std::size_t>(a)][0] = T(1);
                    gr[0][static_cast<std::size_t>(bb)] = qf[0];
                    fac.push_back(gr);
                }
            } else if (qf.size() == 3) {
                if (b >= 0) {  // (m^2 + p*m + q0)
                    std::vector<std::vector<T>> gr(static_cast<std::size_t>(2 * a) + 1, std::vector<T>(static_cast<std::size_t>(2 * b) + 1, T(0)));
                    gr[static_cast<std::size_t>(2 * a)][static_cast<std::size_t>(2 * b)] = T(1);
                    gr[static_cast<std::size_t>(a)][static_cast<std::size_t>(b)] = qf[1];
                    gr[0][0] = qf[0];
                    fac.push_back(gr);
                } else {  // (u^2 + p*u*v + q0*v^2)
                    std::vector<std::vector<T>> gr(static_cast<std::size_t>(2 * a) + 1, std::vector<T>(static_cast<std::size_t>(2 * bb) + 1, T(0)));
                    gr[static_cast<std::size_t>(2 * a)][0] = T(1);
                    gr[static_cast<std::size_t>(a)][static_cast<std::size_t>(bb)] = qf[1];
                    gr[0][static_cast<std::size_t>(2 * bb)] = qf[0];
                    fac.push_back(gr);
                }
            } else return false;
        }
    }
    for (int t = 0; t < i0; ++t) fac.push_back(std::vector<std::vector<T>>{std::vector<T>{T(0)}, std::vector<T>{T(1)}});  // fator x
    for (int t = 0; t < jmon; ++t) fac.push_back(std::vector<std::vector<T>>{std::vector<T>{T(0), T(1)}});  // fator y
    return true;
}
// ======== item 11 (nucleo algebrico), parte 18: fatoracao multivariada geral em 2 variaveis — fatores lineares ========
// factor(f[,k]) para polinomios genuinamente multivariados em x e y
// com fatores lineares: (x + a*y + b) divide P sse P(-a*y-b, y) == 0
// em y, isto e, todos os coeficientes r_m(a,b) de y^m se anulam; os
// (a,b) sao as solucoes reais do sistema {r_m} (Groebner 2D +
// polyRealRootsT, espelhando o gsolveSolT, com verificacao do residuo
// em todos os r_m) — e os fatores (x + b) e (y + b) saem tambem pelo
// MDC dos coeficientes (polyGCDT). Cada candidato e confirmado por
// divisao exata (divLinX2T/divLinY2T, repetida pela multiplicidade);
// a busca repete no resto ate nao achar mais nada (o Groebner de P
// pode perder um fator que o do resto, menor, acha). O resto R e
// fatorado de novo (univariado / homogeneo / monomial) e, se tiver
// grau total <= 3 e nao fatorar por esses caminhos, conta como um
// unico fator irredutivel — qualquer fatoracao dele incluiria um
// fator linear, que a busca ja teria achado. Se R tiver grau >= 4 e
// nao fatorar, devolve false (nao afirmar fatoracao incompleta: R
// poderia ser produto de duas quadraticas — proxima parte). Guardas:
// grau total <= 12. Nao e a regra de partes polinomial proibida
// (rodadas 7/8) — e algebra de polinomios, sem expansao que cancele.
// (a*y + b) * p(y) (polinomio 1D em y).
template <typename T> inline std::vector<T> Engine::pmulLinYT(const std::vector<T>& p, T a, T b) {
    std::vector<T> r(p.size() + 1, T(0));
    for (std::size_t j = 0; j < p.size(); ++j) {
        r[j] += b * p[j];
        r[j + 1] += a * p[j];
    }
    ptrim(r);
    return r;
}
// p - q (polinomios 1D em y).
template <typename T> inline std::vector<T> Engine::psubYT(const std::vector<T>& a, const std::vector<T>& b) {
    std::vector<T> r(std::max(a.size(), b.size()), T(0));
    for (std::size_t j = 0; j < a.size(); ++j) r[j] += a[j];
    for (std::size_t j = 0; j < b.size(); ++j) r[j] -= b[j];
    ptrim(r);
    return r;
}
// Divide a grade 2D c por (x + a*y + b) (divisao sintetica em x, com
// coeficientes polinomiais em y); false quando o resto nao e ~0
// (tol, absoluta) ou o grau em x e < 1.
template <typename T> inline bool Engine::divLinX2T(const std::vector<std::vector<T>>& c, T a, T b,
                                            std::vector<std::vector<T>>& q, T tol) {
    std::vector<std::vector<T>> cc = c;
    ptrim2T<T>(cc);
    if (cc.size() < 2) return false;
    const int nx = static_cast<int>(cc.size());
    q.assign(static_cast<std::size_t>(nx) - 1, {});
    q[static_cast<std::size_t>(nx) - 2] = cc[static_cast<std::size_t>(nx) - 1];
    for (int i = nx - 3; i >= 0; --i)
        q[static_cast<std::size_t>(i)] = psubYT<T>(cc[static_cast<std::size_t>(i) + 1],
                                                   pmulLinYT<T>(q[static_cast<std::size_t>(i) + 1], a, b));
    const std::vector<T> rem = psubYT<T>(cc[0], pmulLinYT<T>(q[0], a, b));
    T mx = T(0);
    for (const T& v : rem) mx = std::max(mx, std::abs(v));
    if (mx > tol) return false;
    ptrim2T<T>(q);
    return true;
}
// Divide a grade 2D c por (y + b) (divisao sintetica em y); false
// quando o resto nao e ~0 (tol, absoluta) ou o grau em y e < 1.
template <typename T> inline bool Engine::divLinY2T(const std::vector<std::vector<T>>& c, T b,
                                            std::vector<std::vector<T>>& q, T tol) {
    std::vector<std::vector<T>> cc = c;
    ptrim2T<T>(cc);
    std::size_t ny = 0;
    for (const auto& row : cc) ny = std::max(ny, row.size());
    if (ny < 2) return false;
    q.assign(cc.size(), std::vector<T>(ny - 1, T(0)));
    T mx = T(0);
    for (std::size_t i = 0; i < cc.size(); ++i) {
        auto at = [&](std::size_t j) { return j < cc[i].size() ? cc[i][j] : T(0); };
        q[i][ny - 2] = at(ny - 1);
        for (int j = static_cast<int>(ny) - 3; j >= 0; --j)
            q[i][static_cast<std::size_t>(j)] = at(static_cast<std::size_t>(j) + 1) - b * q[i][static_cast<std::size_t>(j) + 1];
        mx = std::max(mx, std::abs(at(0) - b * q[i][0]));
    }
    if (mx > tol) return false;
    ptrim2T<T>(q);
    return true;
}
// Fatores lineares candidatos de P (grade 2D): (x + a*y + b) em linX
// e (y + b) em linY, ordenados e sem duplicatas. (x + b) sai tanto
// pelo sistema (a,b) (a = 0) quanto pelo MDC — a duplicata e tirada.
template <typename T> inline void Engine::linFactors2T(const std::vector<std::vector<T>>& c,
                                               std::vector<std::pair<T, T>>& linX, std::vector<T>& linY) {
    linX.clear();
    linY.clear();
    int n = 0;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            if (c[i][j] != T(0)) n = std::max(n, static_cast<int>(i + j));
    if (n < 1 || n > 12) return;
    // (a) sistema r_m(a,b): coef. de y^m em P(-a*y-b, y).
    auto Cnk = [](int nn, int kk) {
        long long r = 1;
        for (int t = 0; t < kk; ++t) r = r * (nn - t) / (t + 1);
        return static_cast<T>(r);
    };
    std::vector<std::vector<std::vector<T>>> gens;
    for (int m = 0; m <= n; ++m) {
        std::vector<std::vector<T>> r(static_cast<std::size_t>(n) + 1, std::vector<T>(static_cast<std::size_t>(n) + 1, T(0)));
        for (std::size_t i = 0; i < c.size(); ++i)
            for (std::size_t j = 0; j < c[i].size(); ++j) {
                if (c[i][j] == T(0)) continue;
                const int ii = static_cast<int>(i), jj = static_cast<int>(j);
                for (int p = 0; p <= ii; ++p) {
                    if (jj + p != m) continue;
                    const T sgn = (ii % 2 == 0) ? T(1) : T(-1);
                    r[static_cast<std::size_t>(p)][static_cast<std::size_t>(ii - p)] += c[i][j] * Cnk(ii, p) * sgn;
                }
            }
        ptrim2T<T>(r);
        if (!r.empty()) gens.push_back(std::move(r));
    }
    if (gens.size() >= 2) {
        std::vector<std::vector<std::vector<T>>> G;
        if (groebnerBasisT<T>(gens, G)) {
            const std::vector<std::vector<T>>& h2 = G.back();
            if (h2.size() == 1 && h2[0].size() > 1) {
                std::vector<T> broots;
                if (polyRealRootsT<T>(h2[0], broots)) {
                    auto eval2 = [&](const std::vector<std::vector<T>>& g, T a, T b, T& s) {
                        T v = T(0); s = T(0);
                        for (std::size_t i = 0; i < g.size(); ++i)
                            for (std::size_t j = 0; j < g[i].size(); ++j) {
                                T ap = T(1), bp = T(1);
                                for (std::size_t k = 0; k < i; ++k) ap *= a;
                                for (std::size_t k = 0; k < j; ++k) bp *= b;
                                const T term = g[i][j] * ap * bp;
                                v += term; s += std::abs(term);
                            }
                        return v;
                    };
                    for (const T& b0 : broots) {
                        std::vector<T> best;
                        for (std::size_t gi = 0; gi + 1 < G.size(); ++gi) {
                            const auto& g = G[gi];
                            std::vector<T> ga(g.size(), T(0));
                            for (std::size_t i = 0; i < g.size(); ++i) {
                                T s = T(0);
                                for (std::size_t j = 0; j < g[i].size(); ++j) {
                                    T bp = T(1);
                                    for (std::size_t k = 0; k < j; ++k) bp *= b0;
                                    s += g[i][j] * bp;
                                }
                                ga[i] = s;
                            }
                            ptrim(ga);
                            if (ga.size() <= 1) continue;
                            if (best.empty() || ga.size() < best.size()) best = std::move(ga);
                        }
                        if (best.empty()) continue;
                        std::vector<T> aroots;
                        if (!polyRealRootsT<T>(best, aroots)) continue;
                        for (const T& a0 : aroots) {
                            bool ok = true;
                            for (const auto& g : gens) {
                                T s;
                                if (std::abs(eval2(g, a0, b0, s)) > T(1e-9) * std::max(T(1), s)) { ok = false; break; }
                            }
                            if (ok) linX.emplace_back(a0, b0);
                        }
                    }
                }
            }
        }
    }
    // (b) fatores (x + b): (x + b) | P sse P(-b, y) == 0 em y, isto
    // e, d_j(-b) = 0 para todo j — b = -t0, com t0 raiz comum dos
    // d_j(t) = sum_i c[i][j] t^i.
    {
        std::vector<T> G;
        bool have = false;
        std::size_t ny = 0;
        for (const auto& row : c) ny = std::max(ny, row.size());
        for (std::size_t j = 0; j < ny; ++j) {
            std::vector<T> d;
            for (std::size_t i = 0; i < c.size(); ++i) d.push_back(j < c[i].size() ? c[i][j] : T(0));
            ptrim(d);
            if (pzero(d)) continue;  // ptrim deixa [0], nao vazio
            if (!have) { G = d; have = true; continue; }
            G = polyGCDT<T>(G, d);
            if (G.empty() || G.size() <= 1) break;
        }
        if (have && !G.empty() && G.size() > 1) {
            std::vector<T> roots;
            if (polyRealRootsT<T>(G, roots))
                for (const T& t0 : roots) linX.emplace_back(T(0), -t0);
        }
    }
    // (c) fatores (y + b): (y + b) | P sse P(x, -b) == 0 em x, isto
    // e, c_i(-b) = 0 para todo i — b = -t0, com t0 raiz comum dos
    // c_i(t) = sum_j c[i][j] t^j.
    {
        std::vector<T> G;
        bool have = false;
        for (std::size_t i = 0; i < c.size(); ++i) {
            std::vector<T> d = c[i];
            ptrim(d);
            if (pzero(d)) continue;  // ptrim deixa [0], nao vazio
            if (!have) { G = d; have = true; continue; }
            G = polyGCDT<T>(G, d);
            if (G.empty() || G.size() <= 1) break;
        }
        if (have && !G.empty() && G.size() > 1) {
            std::vector<T> roots;
            if (polyRealRootsT<T>(G, roots))
                for (const T& t0 : roots) linY.push_back(-t0);
        }
    }
    // ordena e tira duplicatas (1e-9 da escala).
    std::sort(linX.begin(), linX.end(), [](const std::pair<T, T>& u, const std::pair<T, T>& v) {
        if (u.first != v.first) return u.first < v.first;
        return u.second < v.second;
    });
    std::vector<std::pair<T, T>> ux;
    for (const auto& ab : linX) {
        if (!ux.empty()) {
            const auto& p = ux.back();
            if (std::abs(ab.first - p.first) <= T(1e-9) * std::max(T(1), std::abs(ab.first)) &&
                std::abs(ab.second - p.second) <= T(1e-9) * std::max(T(1), std::abs(ab.second))) continue;
        }
        ux.push_back(ab);
    }
    linX = std::move(ux);
    std::sort(linY.begin(), linY.end());
    std::vector<T> uy;
    for (const T& b : linY) {
        if (!uy.empty() && std::abs(b - uy.back()) <= T(1e-9) * std::max(T(1), std::abs(b))) continue;
        uy.push_back(b);
    }
    linY = std::move(uy);
}
// Fatora um polinomio em x, y (grade 2D) extraindo os fatores
// lineares (linFactors2T) e fatorando o resto (univariado /
// homogeneo / monomial); resto de grau total <= 3 sem fatoracao
// conhecida conta como um unico fator irredutivel; resto de grau
// >= 4 sem fatoracao devolve false. Devolve o escalar lc e os
// fatores como grades 2D.
template <typename T> inline bool Engine::factorLin2T(const std::vector<std::vector<T>>& c,
                                              T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    const T tolDiv = T(1e-9);
    auto addLinX = [&](T a, T b) {
        std::vector<std::vector<T>> g(2, std::vector<T>(2, T(0)));
        g[1][0] = T(1);
        g[0][1] = a;
        g[0][0] = b;
        fac.push_back(std::move(g));
    };
    auto addLinY = [&](T b) {
        std::vector<std::vector<T>> g(1, std::vector<T>(2, T(0)));
        g[0][1] = T(1);
        g[0][0] = b;
        fac.push_back(std::move(g));
    };
    while (true) {
        std::vector<std::pair<T, T>> linX;
        std::vector<T> linY;
        linFactors2T<T>(R, linX, linY);
        bool divided = false;
        for (const auto& ab : linX) {
            while (true) {
                std::vector<std::vector<T>> Q;
                if (!divLinX2T<T>(R, ab.first, ab.second, Q, tolDiv * std::max(T(1), pnorm2T<T>(R)))) break;
                addLinX(ab.first, ab.second);
                R = std::move(Q);
                divided = true;
            }
        }
        for (const T& b : linY) {
            while (true) {
                std::vector<std::vector<T>> Q;
                if (!divLinY2T<T>(R, b, Q, tolDiv * std::max(T(1), pnorm2T<T>(R)))) break;
                addLinY(b);
                R = std::move(Q);
                divided = true;
            }
        }
        if (!divided) break;
    }
    if (fac.empty()) return false;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    // Limpa o ruido da divisao (~1e-16) do resto: os (a,b) do
    // linFactors2T vem do Groebner e carregam ~1 ulp, e a divisao
    // sintetica deixa ~1e-16 no resto — uma coluna/linha de ruido
    // infla a grade, e a validacao do factorMul2T (que compara
    // tamanhos exatos) rejeitava a fatoracao: (x^2+y+1)(x+y+1)
    // falhava porque o resto x^2+y+1 vinha 3x3 com [0][2] ~ 4e-16
    // e o produto 4x4 nao cabia no 4x3 original (mesmo caso em
    // (x^2+1)(x+y+1); (x^2+y^2+1)(x+y+1) passava porque a coluna
    // de ruido coincidia com uma coluna verdadeira, e (x^2+y+1)x
    // (x+1) porque o (a,b) = (0,1) exato do MDC nao tem ruido).
    // A limpeza cobre tambem os ramos onlyX/onlyY/homogeneo/
    // monomial e o resto irredutivel abaixo. Mesmo padrao 1e-12
    // da limpeza do caminho nonico (parte 29). (parte 33)
    ptrimTol2T<T>(R, T(1e-12) * std::max(T(1), pnorm2T<T>(R)));
    if (R.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    // resto univariado em x ou em y?
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (factorPolyT<T>(px, lcQ, qfac)) {
            lc = lcQ;
            for (const auto& qf : qfac) {
                std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
                for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
                fac.push_back(std::move(g));
            }
            return true;
        }
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (factorPolyT<T>(py, lcQ, qfac)) {
            lc = lcQ;
            for (const auto& qf : qfac) {
                std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
                for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
                fac.push_back(std::move(g));
            }
            return true;
        }
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorHom2T<T>(R, lcQ, fac2) || factorMono2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    // resto de grau total <= 3: irredutivel (qualquer fatoracao
    // incluiria um linear, ja extraido); normaliza pelo monomio
    // lider lex. Grau >= 4 pode ser produto de quadraticas: false.
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// ---- fatoracao multivariada em 2 variaveis: fatores bilineares ----
// (parte 25) Um fator bilinear Q = (a*y+b)*x + (c*y+d), com a != 0
// (o caso a = 0 e um fator linear x + (c/b)*y + (d/b), ja coberto
// pelo linFactors2T), tem grau total 2, grau 1 em x e grau 1 em y.
// Em y = y0, Q(x, y0) e um fator linear de P(x, y0), de raiz
// r(y0) = -(c*y0+d)/(a*y0+b) — uma funcao de Moebius em y0. Com
// 3 sondas resolve-se r(y) = (al*y+be)/(y+de) (gamma = 1) por um
// sistema 3x3, confere-se numa 4a sonda e o candidato e confirmado
// por divisao exata (polyDivMod2XT, resto 1e-9 da escala); a busca
// repete no quociente (multiplicidade) e tenta tambem a orientacao
// monica em y (grade transposta). Nao e a regra de partes
// polinomial proibida (rodadas 7/8) — e algebra de polinomios, sem
// expansao que cancele. Fora desta parte: fatores com z.
template <typename T> inline bool Engine::bilinCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                 std::vector<T>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    for (const auto& f : fac) {
        if (f.size() != 2 || f[1] == T(0)) continue;
        out.push_back(-f[0] / f[1]);  // raiz de (x + c0)
    }
    std::sort(out.begin(), out.end());
    std::vector<T> u;
    const T tol = T(1e-7);
    for (const T& r : out) {
        if (!u.empty() && std::abs(r - u.back()) <= tol * std::max(T(1), std::abs(u.back()))) continue;
        u.push_back(r);
    }
    out = std::move(u);
    return !out.empty();
}
// Um fator bilinear de R, monico em x no sentido (y+de)*x - (al*y+be),
// ou false. Usa as 4 primeiras sondas boas: a raiz r(y) de Moebius
// por 3 pontos (confere no 4o); o candidato e confirmado por
// divisao exata de R.
template <typename T> inline bool Engine::bilinFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                     std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 2 || tot > 12 || degX < 1) return false;
    const T yv[14] = {T(0), T(1), T(-1), T(2), T(-2), T(3), T(-3), T(0.5),
                      T(-0.5), T(1.5), T(2.5), T(4), T(-4), T(0.25)};
    std::vector<T> ys;
    std::vector<std::vector<T>> cands;
    for (T y0 : yv) {
        std::vector<T> cc;
        if (!bilinCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 4) break;
    }
    if (ys.size() < 4) return false;
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    for (const T& r0 : cands[0])
        for (const T& r1 : cands[1])
            for (const T& r2 : cands[2]) {
                // r_i*(de) - y_i*al - be = -r_i*y_i  (gamma = 1).
                T m[3][4] = {{r0, -y0, T(-1), -r0 * y0},
                             {r1, -y1, T(-1), -r1 * y1},
                             {r2, -y2, T(-1), -r2 * y2}};
                bool ok = true;
                for (int col = 0; col < 3; ++col) {
                    int piv = col;
                    for (int r = col + 1; r < 3; ++r)
                        if (std::abs(m[r][col]) > std::abs(m[piv][col])) piv = r;
                    if (std::abs(m[piv][col]) < T(1e-12)) { ok = false; break; }
                    if (piv != col) for (int k = col; k < 4; ++k) std::swap(m[piv][k], m[col][k]);
                    for (int r = col + 1; r < 3; ++r) {
                        const T f = m[r][col] / m[col][col];
                        for (int k = col; k < 4; ++k) m[r][k] -= f * m[col][k];
                    }
                }
                if (!ok) continue;
                T u[3];
                for (int r = 2; r >= 0; --r) {
                    T s = m[r][3];
                    for (int k = r + 1; k < 3; ++k) s -= m[r][k] * u[k];
                    u[r] = s / m[r][r];
                }
                const T de = u[0], al = u[1], be = u[2];
                const T mx = std::max(T(1), std::max(std::abs(de), std::max(std::abs(al), std::abs(be))));
                if (mx > T(1e8)) continue;
                const T den3 = y3 + de;
                if (std::abs(den3) <= T(1e-9) * std::max(T(1), std::abs(y3))) continue;
                const T r3 = (al * y3 + be) / den3;
                bool match = false;
                for (const T& r : cands[3]) {
                    if (std::abs(r - r3) <= T(1e-6) * std::max(T(1), std::abs(r))) { match = true; break; }
                }
                if (!match) continue;
                std::vector<std::vector<T>> q(2, std::vector<T>(2, T(0)));
                q[1][1] = T(1);
                q[1][0] = de;
                q[0][1] = -al;
                q[0][0] = -be;
                {   // zera o ruido da interpolacao (~1e-16).
                    T mxq = T(0);
                    for (const auto& row : q) for (const T& v : row) mxq = std::max(mxq, std::abs(v));
                    const T tol = std::min(T(1e-12) * std::max(T(1), mxq), T(0.5));  // (parte 66) teto 0,5: ver decic
                    for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                }
                ptrim2T<T>(q);
                std::vector<std::vector<T>> Qq, Rr;
                if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;  // (parte 67) teto em escala: ver septic (parte 65)
                if (Qq.empty()) continue;
                Q = std::move(q);
                return true;
            }
    return false;
}
// Um fator bilinear de R, monico em x ou em y (via transposicao).
template <typename T> inline bool Engine::bilinFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                    std::vector<std::vector<T>>& Q) {
    if (bilinFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!bilinFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Fatora um polinomio em x, y com fatores bilineares (parte 25):
// extrai os bilineares um a um (com multiplicidade), desdobrando
// um bilinear redutivel em seus dois lineares (para nao contar
// L1*L2 como um so fator); o resto segue o mesmo tratamento do
// factorLin2T (univariado / linear / homogeneo / monomial /
// grau <= 3 como um unico fator irredutivel; grau >= 4 sem
// fatoracao devolve false). Devolve o escalar lc e os fatores.
template <typename T> inline bool Engine::factorBilinear2T(const std::vector<std::vector<T>>& c,
                                                   T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (parte 62) Cap absoluto no portao do split: com C grande o
        // portao relativo tolRel*pnorm(A) aceita resto estrutural O(1)
        // (o termo y^n, que a fatia y=0 nao ve) — resto espurio 1,0
        // contra genuino <= 0,052 (parte 61). Nas funcoes de grau menor
        // o cap vale tambem no sem-split: a cauda do decic/undecic
        // chama factorQuad2T(R) e o divExact sem-split aceita o mesmo
        // resto estrutural (decic C=1e10 seguia 5). No nonic/decic/
        // undecic o sem-split segue 1e-9*pnorm (parte 44: resto 1,007).
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        // (parte 64) Cap em escala, nao absoluto: o resto genuino do divExact
        // sem-split e ruido DK/interpolacao ~2e-16*pnorm(A) (medido: 2 em C=1e8,
        // 128 em C=1e9, 16384 em C=1e10 no produto 7x6, pnorm(A)=C^2) — o cap 0,5
        // absoluto rejeitava o fator certo quando 1e-16*C^2 > 0,5. O piso 0,5
        // segue valendo enquanto 1e-13*pnorm(A) < 0,5, i.e. pnorm(A) < 5e12:
        // o resto espurio estrutural (termo y^n, pnorm 1,0, parte 61/62) segue
        // rejeitado nas somas ate C=5e12 — muito alem de onde as cadeias chegam
        // (C=1e12 ja erra) — e num produto o resto espurio e O(C), aceito so se
        // C > 1e13. Coeficiente 1e-13: ~500x acima do ruido genuino medido.
        tolDiv = std::min(tolDiv, std::max(T(0.5), T(1e-13) * std::max(T(1), pnorm2T<T>(A))));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!bilinFactorOnce2T<T>(R, Q)) break;
        // Q redutivel em dois lineares? Desdobra (senao a contagem
        // sai errada: L1*L2 contaria como um so fator).
        std::vector<std::vector<std::vector<T>>> qfac;
        T qlc;
        bool split = false;
        if (factorLin2T<T>(Q, qlc, qfac) && qfac.size() >= 2) {
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, T(5e-10))) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// ---- fatoracao multivariada em 2 variaveis: fatores quadraticos ----
// (parte 19) Um fator quadratico Q de grau total 2, monico em x, tem
// a forma Q = x^2 + b(y)*x + c(y), com b linear e c quadratico em y
// (o coeficiente de x^2 e constante porque o grau total e 2). Em
// y = y0, Q(x, y0) = x^2 + b(y0)*x + c(y0) e um fator quadratico
// monico de P(x, y0) — ou irredutivel, ou produto de dois lineares
// — e o factorPolyT o devolve. Interpolando (b, c) por 3 sondas e
// conferindo numa 4a, o candidato e reconstruido e confirmado por
// divisao exata (polyDivMod2XT, resto 1e-9 da escala); a busca
// repete no quociente (multiplicidade) e tenta tambem a orientacao
// monica em y (grade transposta). Nao e a regra de partes polinomial
// proibida (rodadas 7/8) — e algebra de polinomios, sem expansao que
// cancele. Fora desta parte: fatores quadraticos com grau 1 em x e
// em y (ex.: x*y+1) e fatores de grau total >= 3.
template <typename T> inline std::vector<std::vector<T>> Engine::transpose2T(const std::vector<std::vector<T>>& c) {
    std::size_t ny = 0;
    for (const auto& row : c) ny = std::max(ny, row.size());
    std::vector<std::vector<T>> t(ny, std::vector<T>(c.size(), T(0)));
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j) t[j][i] = c[i][j];
    ptrim2T<T>(t);
    return t;
}
// Candidatos quadraticos monicos em x de P(x, y0): (p, r) com
// x^2 + p*x + r — quadraticos irredutiveis do factorPolyT e produtos
// de pares de fatores lineares (i <= j, cobre a raiz dupla).
// Devolve false quando a sonda e ruim (grau em x cai, P(x, y0)
// constante, ou o factorPolyT falha).
template <typename T> inline bool Engine::quadCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                std::vector<std::pair<T, T>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<T> lin;  // c0 de cada linear (x + c0)
    for (const auto& f : fac) {
        if (f.size() == 3) out.emplace_back(f[1], f[0]);  // x^2 + p x + r
        else if (f.size() == 2) lin.push_back(f[0]);
    }
    for (std::size_t i = 0; i < lin.size(); ++i)
        for (std::size_t j = i + 1; j < lin.size(); ++j)  // i < j:
            // entradas distintas — o factorPolyT ja repete um linear
            // segundo a multiplicidade, entao a raiz dupla sai de
            // duas entradas iguais; emparelhar i consigo mesmo
            // inventaria (x - r)^2 onde so ha um fator linear.
            out.emplace_back(lin[i] + lin[j], lin[i] * lin[j]);
    std::sort(out.begin(), out.end());
    std::vector<std::pair<T, T>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            const T sc = std::max(T(1), std::max(std::abs(u.back().first), std::abs(u.back().second)));
            if (std::abs(pr.first - u.back().first) <= tol * sc &&
                std::abs(pr.second - u.back().second) <= tol * sc) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
// Um fator quadratico monico em x de R, ou false. Usa as 4
// primeiras sondas boas: b(y) linear por 2 pontos (confere no 3o),
// c(y) quadratico por 3 pontos (confere no 4o); o candidato e
// confirmado por divisao exata de R.
template <typename T> inline bool Engine::quadFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                    std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 2 || tot > 12 || degX < 2) return false;
    const T yv[14] = {T(0), T(1), T(-1), T(2), T(-2), T(3), T(-3), T(0.5),
                      T(-0.5), T(1.5), T(2.5), T(4), T(-4), T(0.25)};
    std::vector<T> ys;
    std::vector<std::vector<std::pair<T, T>>> cands;
    for (T y0 : yv) {
        std::vector<std::pair<T, T>> cc;
        if (!quadCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 4) break;
    }
    if (ys.size() < 4) return false;
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1.first - c0.first) / (y1 - y0);
                const T b2 = c0.first + slope * (y2 - y0);
                const T tolB = T(1e-6) * std::max(T(1), std::max(std::abs(c0.first), std::abs(c2.first)));
                if (std::abs(b2 - c2.first) > tolB) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0.second, c1.second, c2.second});
                if (cc.size() > 3) continue;
                const T b3 = c0.first + slope * (y3 - y0);
                const T r3 = (cc.size() > 0 ? cc[0] : T(0)) + (cc.size() > 1 ? cc[1] * y3 : T(0)) +
                             (cc.size() > 2 ? cc[2] * y3 * y3 : T(0));
                bool match = false;
                for (const auto& c3 : cands[3]) {
                    const T tol = T(1e-6) * std::max(T(1), std::max(std::abs(c3.first), std::abs(c3.second)));
                    if (std::abs(c3.first - b3) <= tol && std::abs(c3.second - r3) <= tol) { match = true; break; }
                }
                if (!match) continue;
                std::vector<std::vector<T>> q(3, std::vector<T>(3, T(0)));
                q[2][0] = T(1);
                q[1][0] = c0.first - slope * y0;  // b(0)
                q[1][1] = slope;                  // b(y) = b0 + slope*y
                if (!cc.empty()) q[0][0] = cc[0];
                if (cc.size() > 1) q[0][1] = cc[1];
                if (cc.size() > 2) q[0][2] = cc[2];
                {   // zera o ruido da interpolacao (~1e-16): um
                    // coeficiente espurio de 1e-16 em x^2 mudaria o
                    // grau de Q e quebraria a divisao exata.
                    T mx = T(0);
                    for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                    const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (parte 66) teto 0,5: sem ele, mx >= 1e12 => tol >= 1 e o 1 monico (e qualquer coef. genuino <= tol) era zerado
                    for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                }
                ptrim2T<T>(q);
                std::vector<std::vector<T>> Qq, Rr;
                if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;  // (parte 67) teto em escala: ver septic (parte 65)
                if (Qq.empty()) continue;
                Q = std::move(q);
                return true;
            }
    return false;
}
// Um fator quadratico de R, monico em x ou em y (via transposicao).
template <typename T> inline bool Engine::quadFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                   std::vector<std::vector<T>>& Q) {
    if (quadFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!quadFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Fatora um polinomio em x, y com fatores quadraticos (parte 19):
// extrai os quadraticos um a um (com multiplicidade), desdobrando
// um quadratico redutivel em seus dois lineares (para nao contar
// L1*L2 como um so fator); o resto segue o mesmo tratamento do
// factorLin2T (univariado / linear / homogeneo / monomial /
// grau <= 3 como um unico fator irredutivel; grau >= 4 sem
// fatoracao devolve false). Devolve o escalar lc e os fatores.
template <typename T> inline bool Engine::factorQuad2T(const std::vector<std::vector<T>>& c,
                                               T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (parte 62) Cap absoluto no portao do split: com C grande o
        // portao relativo tolRel*pnorm(A) aceita resto estrutural O(1)
        // (o termo y^n, que a fatia y=0 nao ve) — resto espurio 1,0
        // contra genuino <= 0,052 (parte 61). Nas funcoes de grau menor
        // o cap vale tambem no sem-split: a cauda do decic/undecic
        // chama factorQuad2T(R) e o divExact sem-split aceita o mesmo
        // resto estrutural (decic C=1e10 seguia 5). No nonic/decic/
        // undecic o sem-split segue 1e-9*pnorm (parte 44: resto 1,007).
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        // (parte 64) Cap em escala, nao absoluto: o resto genuino do divExact
        // sem-split e ruido DK/interpolacao ~2e-16*pnorm(A) (medido: 2 em C=1e8,
        // 128 em C=1e9, 16384 em C=1e10 no produto 7x6, pnorm(A)=C^2) — o cap 0,5
        // absoluto rejeitava o fator certo quando 1e-16*C^2 > 0,5. O piso 0,5
        // segue valendo enquanto 1e-13*pnorm(A) < 0,5, i.e. pnorm(A) < 5e12:
        // o resto espurio estrutural (termo y^n, pnorm 1,0, parte 61/62) segue
        // rejeitado nas somas ate C=5e12 — muito alem de onde as cadeias chegam
        // (C=1e12 ja erra) — e num produto o resto espurio e O(C), aceito so se
        // C > 1e13. Coeficiente 1e-13: ~500x acima do ruido genuino medido.
        tolDiv = std::min(tolDiv, std::max(T(0.5), T(1e-13) * std::max(T(1), pnorm2T<T>(A))));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!quadFactorOnce2T<T>(R, Q)) break;
        // Q redutivel em dois lineares? Desdobra (senao a contagem
        // sai errada: L1*L2 contaria como um so fator).
        std::vector<std::vector<std::vector<T>>> qfac;
        T qlc;
        bool split = false;
        if (factorLin2T<T>(Q, qlc, qfac) && qfac.size() >= 2) {
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, T(5e-10))) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// ---- fatoracao multivariada em 2 variaveis: fatores cubicos ----
// (parte 20) Um fator cubico Q de grau total 3, monico em x, tem a
// forma Q = x^3 + b(y)*x^2 + c(y)*x + d(y), com b linear, c
// quadratico e d cubico em y (o coeficiente de x^3 e constante
// porque o grau total e 3). Em y = y0, Q(x, y0) e um fator cubico
// monico de P(x, y0) — irredutivel, linear x quadratico, ou tres
// lineares — e o factorPolyT o devolve. Interpolando (b, c, d) por
// 5 sondas (b por 2 pontos, c por 3, d por 4, conferindo na 5a), o
// candidato e reconstruido e confirmado por divisao exata
// (polyDivMod2XT, resto 1e-9 da escala); a busca repete no
// quociente (multiplicidade) e tenta tambem a orientacao monica em
// y (grade transposta). Nao e a regra de partes polinomial proibida
// (rodadas 7/8) — e algebra de polinomios, sem expansao que
// cancele. Fora desta parte: fatores cubicos com grau < 3 em x e
// em y (ex.: x^2*y + y^3 + 1, monico em y com b quadratico em x) e
// fatores de grau total >= 4.
// Candidatos cubicos monicos em x de P(x, y0): (b, c, d) com
// x^3 + b*x^2 + c*x + d — cubicos irredutiveis do factorPolyT,
// produtos linear x quadratico, e produtos de tres lineares
// (indices distintos; o factorPolyT ja repete um linear segundo a
// multiplicidade, entao a raiz dupla/tripla sai de entradas iguais).
// Devolve false quando a sonda e ruim (grau em x cai, P(x, y0)
// constante, ou o factorPolyT falha).
template <typename T> inline bool Engine::cubicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                 std::vector<std::array<T, 3>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<T> lin;               // c0 de cada linear (x + c0)
    std::vector<std::pair<T, T>> qu;  // (p, q) de cada quadratico x^2 + p*x + q
    for (const auto& f : fac) {
        if (f.size() == 4) { const T s = f[3]; out.push_back({f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 3) { const T s = f[2]; qu.emplace_back(f[1] / s, f[0] / s); }
        else if (f.size() == 2) lin.push_back(f[0] / f[1]);
    }
    for (const T& l : lin)
        for (const auto& pq : qu)
            out.push_back({l + pq.first, l * pq.first + pq.second, l * pq.second});
    for (std::size_t i = 0; i < lin.size(); ++i)
        for (std::size_t j = i + 1; j < lin.size(); ++j)
            for (std::size_t k = j + 1; k < lin.size(); ++k) {
                const T l1 = lin[i], l2 = lin[j], l3 = lin[k];
                out.push_back({l1 + l2 + l3, l1 * l2 + l1 * l3 + l2 * l3, l1 * l2 * l3});
            }
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 3>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            const T sc = std::max(T(1), std::max(std::abs(u.back()[0]),
                                 std::max(std::abs(u.back()[1]), std::abs(u.back()[2]))));
            if (std::abs(pr[0] - u.back()[0]) <= tol * sc &&
                std::abs(pr[1] - u.back()[1]) <= tol * sc &&
                std::abs(pr[2] - u.back()[2]) <= tol * sc) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
// Um fator cubico monico em x de R, ou false. Usa as 5 primeiras
// sondas boas: b(y) linear por 2 pontos (confere no 3o, 4o e 5o),
// c(y) quadratico por 3 pontos (confere no 4o e 5o), d(y) cubico
// por 4 pontos (confere no 5o); o candidato e confirmado por
// divisao exata de R.
template <typename T> inline bool Engine::cubicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                     std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 3 || tot > 15 || degX < 3) return false;
    const T yv[14] = {T(0), T(1), T(-1), T(2), T(-2), T(3), T(-3), T(0.5),
                      T(-0.5), T(1.5), T(2.5), T(4), T(-4), T(0.25)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 3>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 3>> cc;
        if (!cubicCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 5) break;
    }
    if (ys.size() < 5) return false;
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3], y4 = ys[4];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (parte 40) Tolerancia relativa a escala de R: os coeficientes
    // pequenos do candidato (b..g ~ 0 de x^n+y^n+c) carregam ruido
    // ~1e-11 * escala vindo das raizes DK na sonda de raizes quase
    // coincidentes (y0=-1, gap ~2e-7), amplificado ~15-200x pela
    // interpolacao — acima do 1e-6 absoluto antigo, que podava a
    // cadeia verdadeira. 1e-9 * scR cobre o ruido com margem e fica
    // muito abaixo do gap (>= 1) entre candidatos distintos; a
    // divisao exata (1e-9 * scR no resto) continua sendo o portao.
    // (parte 63) Teto 5 no termo 1e-9*scR: num produto scR ~ C^2
    // (1e16 p/ C=1e8) e o termo virava 1e7, acima da escala dos
    // candidatos (~3e6) — os portoes da cadeia passavam tudo e a
    // busca aninhada explodia (quintic 15^7 no produto 7x6, hang
    // >40 s). O teto 5e-2 da parte 59 nao serve aqui: o ruido DK
    // nas sondas de raizes quase coincidentes desvia a cadeia
    // verdadeira em ~0,5 (C=1e8) e o 5e-2 a podava (sextic/septic
    // false); com 5 o caso fecha e a poda segue forte (gaps entre
    // candidatos distintos >> 5).
    auto tolOf = [&](T a, T b) { return std::max(T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), std::min(T(1e-9) * scR, T(5))); };
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1[0] - c0[0]) / (y1 - y0);
                const T b2 = c0[0] + slope * (y2 - y0);
                if (std::abs(b2 - c2[0]) > tolOf(c0[0], c2[0])) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0[1], c1[1], c2[1]});
                if (cc.size() > 3) continue;
                const T b3 = c0[0] + slope * (y3 - y0);
                const T c3v = (cc.size() > 0 ? cc[0] : T(0)) + (cc.size() > 1 ? cc[1] * y3 : T(0)) +
                              (cc.size() > 2 ? cc[2] * y3 * y3 : T(0));
                for (const auto& c3 : cands[3]) {
                    if (std::abs(c3[0] - b3) > tolOf(c3[0], b3)) continue;
                    if (std::abs(c3[1] - c3v) > tolOf(c3[1], c3v)) continue;
                    const std::vector<T> dc = interpNewtonT<T>({y0, y1, y2, y3}, {c0[2], c1[2], c2[2], c3[2]});
                    if (dc.size() > 4) continue;
                    const T b4 = c0[0] + slope * (y4 - y0);
                    const T c4v = (cc.size() > 0 ? cc[0] : T(0)) + (cc.size() > 1 ? cc[1] * y4 : T(0)) +
                                  (cc.size() > 2 ? cc[2] * y4 * y4 : T(0));
                    const T d4v = (dc.size() > 0 ? dc[0] : T(0)) + (dc.size() > 1 ? dc[1] * y4 : T(0)) +
                                  (dc.size() > 2 ? dc[2] * y4 * y4 : T(0)) +
                                  (dc.size() > 3 ? dc[3] * y4 * y4 * y4 : T(0));
                    bool match = false;
                    for (const auto& c4 : cands[4]) {
                        if (std::abs(c4[0] - b4) > tolOf(c4[0], b4)) continue;
                        if (std::abs(c4[1] - c4v) > tolOf(c4[1], c4v)) continue;
                        if (std::abs(c4[2] - d4v) > tolOf(c4[2], d4v)) continue;
                        match = true; break;
                    }
                    if (!match) continue;
                    std::vector<std::vector<T>> q(4, std::vector<T>(4, T(0)));
                    q[3][0] = T(1);
                    q[2][0] = c0[0] - slope * y0;  // b(0)
                    q[2][1] = slope;               // b(y) = b0 + slope*y
                    if (!cc.empty()) q[1][0] = cc[0];
                    if (cc.size() > 1) q[1][1] = cc[1];
                    if (cc.size() > 2) q[1][2] = cc[2];
                    if (!dc.empty()) q[0][0] = dc[0];
                    if (dc.size() > 1) q[0][1] = dc[1];
                    if (dc.size() > 2) q[0][2] = dc[2];
                    if (dc.size() > 3) q[0][3] = dc[3];
                    {   // zera o ruido da interpolacao (~1e-16): um
                        // coeficiente espurio de 1e-16 em x^3 mudaria o
                        // grau de Q e quebraria a divisao exata.
                        T mx = T(0);
                        for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                        const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (parte 66) teto 0,5: sem ele, mx >= 1e12 => tol >= 1 e o 1 monico (e qualquer coef. genuino <= tol) era zerado
                        for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                    }
                    ptrim2T<T>(q);
                    std::vector<std::vector<T>> Qq, Rr;
                    if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                    if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;  // (parte 67) teto em escala: ver septic (parte 65)
                    if (Qq.empty()) continue;
                    Q = std::move(q);
                    return true;
                }
            }
    return false;
}
// Um fator cubico de R, monico em x ou em y (via transposicao).
template <typename T> inline bool Engine::cubicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                    std::vector<std::vector<T>>& Q) {
    if (cubicFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!cubicFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Fatora um polinomio em x, y com fatores cubicos (parte 20):
// extrai os cubicos um a um (com multiplicidade), desdobrando um
// cubico redutivel em seus fatores (linear x quadratico, ou tres
// lineares) para nao contar L*Q como um so fator; o resto segue o
// mesmo tratamento do factorLin2T (univariado / linear / homogeneo
// / monomial / quadratico / grau <= 3 como um unico fator
// irredutivel; grau >= 4 sem fatoracao devolve false). Devolve o
// escalar lc e os fatores.
template <typename T> inline bool Engine::factorCubic2T(const std::vector<std::vector<T>>& c,
                                                T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (parte 62) Cap absoluto no portao do split: com C grande o
        // portao relativo tolRel*pnorm(A) aceita resto estrutural O(1)
        // (o termo y^n, que a fatia y=0 nao ve) — resto espurio 1,0
        // contra genuino <= 0,052 (parte 61). Nas funcoes de grau menor
        // o cap vale tambem no sem-split: a cauda do decic/undecic
        // chama factorQuad2T(R) e o divExact sem-split aceita o mesmo
        // resto estrutural (decic C=1e10 seguia 5). No nonic/decic/
        // undecic o sem-split segue 1e-9*pnorm (parte 44: resto 1,007).
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        // (parte 64) Cap em escala, nao absoluto: o resto genuino do divExact
        // sem-split e ruido DK/interpolacao ~2e-16*pnorm(A) (medido: 2 em C=1e8,
        // 128 em C=1e9, 16384 em C=1e10 no produto 7x6, pnorm(A)=C^2) — o cap 0,5
        // absoluto rejeitava o fator certo quando 1e-16*C^2 > 0,5. O piso 0,5
        // segue valendo enquanto 1e-13*pnorm(A) < 0,5, i.e. pnorm(A) < 5e12:
        // o resto espurio estrutural (termo y^n, pnorm 1,0, parte 61/62) segue
        // rejeitado nas somas ate C=5e12 — muito alem de onde as cadeias chegam
        // (C=1e12 ja erra) — e num produto o resto espurio e O(C), aceito so se
        // C > 1e13. Coeficiente 1e-13: ~500x acima do ruido genuino medido.
        tolDiv = std::min(tolDiv, std::max(T(0.5), T(1e-13) * std::max(T(1), pnorm2T<T>(A))));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!cubicFactorOnce2T<T>(R, Q)) break;
        // Q redutivel? Desdobra em seus fatores (senao a contagem
        // sai errada: L*Q contaria como um so fator).
        std::vector<std::vector<std::vector<T>>> qfac;
        T qlc;
        bool split = false;
        if (factorLin2T<T>(Q, qlc, qfac) && qfac.size() >= 2) {
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, T(5e-10))) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// Candidatos quarticos monicos em x de P(x, y0): (b, c, d, e) com
// x^4 + b*x^3 + c*x^2 + d*x + e — quarticos irredutiveis do
// factorPolyT e produtos de fatores de grau menor (cubico x linear,
// quadratico x quadratico, quadratico x linear x linear, quatro
// lineares de indices distintos). Devolve false quando a sonda e
// ruim (grau em x cai, P(x, y0) constante, ou o factorPolyT falha).
template <typename T> inline bool Engine::quarticCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                   std::vector<std::array<T, 4>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<T> lin;               // c0 de cada linear (x + c0)
    std::vector<std::pair<T, T>> qu;  // (p, q) de cada quadratico x^2 + p*x + q
    std::vector<std::array<T, 3>> cu; // (c2, c1, c0) de cada cubico x^3 + c2*x^2 + c1*x + c0
    for (const auto& f : fac) {
        if (f.size() == 5) { const T s = f[4]; out.push_back({f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 4) { const T s = f[3]; cu.push_back({f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 3) { const T s = f[2]; qu.emplace_back(f[1] / s, f[0] / s); }
        else if (f.size() == 2) lin.push_back(f[0] / f[1]);
    }
    for (const auto& c : cu)
        for (const T& l : lin)
            out.push_back({l + c[0], l * c[0] + c[1], l * c[1] + c[2], l * c[2]});
    for (std::size_t i = 0; i < qu.size(); ++i)
        for (std::size_t j = i + 1; j < qu.size(); ++j) {
            const T p1 = qu[i].first, q1 = qu[i].second, p2 = qu[j].first, q2 = qu[j].second;
            out.push_back({p1 + p2, q1 + q2 + p1 * p2, p1 * q2 + p2 * q1, q1 * q2});
        }
    for (const auto& pq : qu)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j) {
                const T p2 = lin[i] + lin[j], q2 = lin[i] * lin[j];
                const T p1 = pq.first, q1 = pq.second;
                out.push_back({p1 + p2, q1 + q2 + p1 * p2, p1 * q2 + p2 * q1, q1 * q2});
            }
    for (std::size_t i = 0; i < lin.size(); ++i)
        for (std::size_t j = i + 1; j < lin.size(); ++j)
            for (std::size_t k = j + 1; k < lin.size(); ++k)
                for (std::size_t m = k + 1; m < lin.size(); ++m) {
                    const T l1 = lin[i], l2 = lin[j], l3 = lin[k], l4 = lin[m];
                    out.push_back({l1 + l2 + l3 + l4,
                                   l1 * l2 + l1 * l3 + l1 * l4 + l2 * l3 + l2 * l4 + l3 * l4,
                                   l1 * l2 * l3 + l1 * l2 * l4 + l1 * l3 * l4 + l2 * l3 * l4,
                                   l1 * l2 * l3 * l4});
                }
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 4>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            const T sc = std::max(T(1), std::max(std::abs(u.back()[0]),
                                 std::max(std::abs(u.back()[1]),
                                 std::max(std::abs(u.back()[2]), std::abs(u.back()[3])))));
            if (std::abs(pr[0] - u.back()[0]) <= tol * sc &&
                std::abs(pr[1] - u.back()[1]) <= tol * sc &&
                std::abs(pr[2] - u.back()[2]) <= tol * sc &&
                std::abs(pr[3] - u.back()[3]) <= tol * sc) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
// Um fator quartico monico em x de R, ou false. Usa as 6 primeiras
// sondas boas: b(y) linear por 2 pontos (confere no 3o, 4o, 5o e
// 6o), c(y) quadratico por 3 pontos (confere no 4o, 5o e 6o),
// d(y) cubico por 4 pontos (confere no 5o e 6o), e(y) quartico
// por 5 pontos (confere no 6o); o candidato e confirmado por
// divisao exata de R.
template <typename T> inline bool Engine::quarticFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                       std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 4 || tot > 15 || degX < 4) return false;
    const T yv[14] = {T(0), T(1), T(-1), T(2), T(-2), T(3), T(-3), T(0.5),
                      T(-0.5), T(1.5), T(2.5), T(4), T(-4), T(0.25)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 4>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 4>> cc;
        if (!quarticCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 6) break;
    }
    if (ys.size() < 6) return false;
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3], y4 = ys[4], y5 = ys[5];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (parte 40) Tolerancia relativa a escala de R: os coeficientes
    // pequenos do candidato (b..g ~ 0 de x^n+y^n+c) carregam ruido
    // ~1e-11 * escala vindo das raizes DK na sonda de raizes quase
    // coincidentes (y0=-1, gap ~2e-7), amplificado ~15-200x pela
    // interpolacao — acima do 1e-6 absoluto antigo, que podava a
    // cadeia verdadeira. 1e-9 * scR cobre o ruido com margem e fica
    // muito abaixo do gap (>= 1) entre candidatos distintos; a
    // divisao exata (1e-9 * scR no resto) continua sendo o portao.
    // (parte 63) Teto 5 no termo 1e-9*scR: num produto scR ~ C^2
    // (1e16 p/ C=1e8) e o termo virava 1e7, acima da escala dos
    // candidatos (~3e6) — os portoes da cadeia passavam tudo e a
    // busca aninhada explodia (quintic 15^7 no produto 7x6, hang
    // >40 s). O teto 5e-2 da parte 59 nao serve aqui: o ruido DK
    // nas sondas de raizes quase coincidentes desvia a cadeia
    // verdadeira em ~0,5 (C=1e8) e o 5e-2 a podava (sextic/septic
    // false); com 5 o caso fecha e a poda segue forte (gaps entre
    // candidatos distintos >> 5).
    auto tolOf = [&](T a, T b) { return std::max(T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), std::min(T(1e-9) * scR, T(5))); };
    auto evalPoly = [](const std::vector<T>& cf, T y) {
        T v = T(0);
        for (std::size_t i = cf.size(); i-- > 0;) v = v * y + cf[i];
        return v;
    };
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1[0] - c0[0]) / (y1 - y0);
                const T b2 = c0[0] + slope * (y2 - y0);
                if (std::abs(b2 - c2[0]) > tolOf(c0[0], c2[0])) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0[1], c1[1], c2[1]});
                if (cc.size() > 3) continue;
                const T b3 = c0[0] + slope * (y3 - y0);
                const T c3v = evalPoly(cc, y3);
                for (const auto& c3 : cands[3]) {
                    if (std::abs(c3[0] - b3) > tolOf(c3[0], b3)) continue;
                    if (std::abs(c3[1] - c3v) > tolOf(c3[1], c3v)) continue;
                    const std::vector<T> dc = interpNewtonT<T>({y0, y1, y2, y3}, {c0[2], c1[2], c2[2], c3[2]});
                    if (dc.size() > 4) continue;
                    const T b4 = c0[0] + slope * (y4 - y0);
                    const T c4v = evalPoly(cc, y4);
                    const T d4v = evalPoly(dc, y4);
                    for (const auto& c4 : cands[4]) {
                        if (std::abs(c4[0] - b4) > tolOf(c4[0], b4)) continue;
                        if (std::abs(c4[1] - c4v) > tolOf(c4[1], c4v)) continue;
                        if (std::abs(c4[2] - d4v) > tolOf(c4[2], d4v)) continue;
                        const std::vector<T> ec = interpNewtonT<T>({y0, y1, y2, y3, y4},
                                                                    {c0[3], c1[3], c2[3], c3[3], c4[3]});
                        if (ec.size() > 5) continue;
                        const T b5 = c0[0] + slope * (y5 - y0);
                        const T c5v = evalPoly(cc, y5);
                        const T d5v = evalPoly(dc, y5);
                        const T e5v = evalPoly(ec, y5);
                        bool match = false;
                        for (const auto& c5 : cands[5]) {
                            if (std::abs(c5[0] - b5) > tolOf(c5[0], b5)) continue;
                            if (std::abs(c5[1] - c5v) > tolOf(c5[1], c5v)) continue;
                            if (std::abs(c5[2] - d5v) > tolOf(c5[2], d5v)) continue;
                            if (std::abs(c5[3] - e5v) > tolOf(c5[3], e5v)) continue;
                            match = true; break;
                        }
                        if (!match) continue;
                        std::vector<std::vector<T>> q(5, std::vector<T>(5, T(0)));
                        q[4][0] = T(1);
                        q[3][0] = c0[0] - slope * y0;  // b(0)
                        q[3][1] = slope;               // b(y) = b0 + slope*y
                        if (!cc.empty()) q[2][0] = cc[0];
                        if (cc.size() > 1) q[2][1] = cc[1];
                        if (cc.size() > 2) q[2][2] = cc[2];
                        if (!dc.empty()) q[1][0] = dc[0];
                        if (dc.size() > 1) q[1][1] = dc[1];
                        if (dc.size() > 2) q[1][2] = dc[2];
                        if (dc.size() > 3) q[1][3] = dc[3];
                        if (!ec.empty()) q[0][0] = ec[0];
                        if (ec.size() > 1) q[0][1] = ec[1];
                        if (ec.size() > 2) q[0][2] = ec[2];
                        if (ec.size() > 3) q[0][3] = ec[3];
                        if (ec.size() > 4) q[0][4] = ec[4];
                        {   // zera o ruido da interpolacao (~1e-16): um
                            // coeficiente espurio de 1e-16 em x^4 mudaria o
                            // grau de Q e quebraria a divisao exata.
                            T mx = T(0);
                            for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                            const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (parte 66) teto 0,5: sem ele, mx >= 1e12 => tol >= 1 e o 1 monico (e qualquer coef. genuino <= tol) era zerado
                            for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                        }
                        ptrim2T<T>(q);
                        std::vector<std::vector<T>> Qq, Rr;
                        if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                        if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;  // (parte 67) teto em escala: ver septic (parte 65)
                        if (Qq.empty()) continue;
                        Q = std::move(q);
                        return true;
                    }
                }
            }
    return false;
}
// Um fator quartico de R, monico em x ou em y (via transposicao).
template <typename T> inline bool Engine::quarticFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                      std::vector<std::vector<T>>& Q) {
    if (quarticFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!quarticFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Fatora um polinomio em x, y com fatores quarticos (parte 21):
// extrai os quarticos um a um (com multiplicidade), desdobrando um
// quartico redutivel em seus fatores (linear x cubico, dois
// quadraticos, ou lineares) para nao contar L*Q ou Q1*Q2 como um
// so fator; o resto segue o mesmo tratamento do factorCubic2T
// (univariado / linear / quadratico / cubico / grau <= 3 como um
// unico fator irredutivel; grau >= 4 sem fatoracao devolve false).
// Devolve o escalar lc e os fatores.
template <typename T> inline bool Engine::factorQuartic2T(const std::vector<std::vector<T>>& c,
                                                  T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (parte 62) Cap absoluto no portao do split: com C grande o
        // portao relativo tolRel*pnorm(A) aceita resto estrutural O(1)
        // (o termo y^n, que a fatia y=0 nao ve) — resto espurio 1,0
        // contra genuino <= 0,052 (parte 61). Nas funcoes de grau menor
        // o cap vale tambem no sem-split: a cauda do decic/undecic
        // chama factorQuad2T(R) e o divExact sem-split aceita o mesmo
        // resto estrutural (decic C=1e10 seguia 5). No nonic/decic/
        // undecic o sem-split segue 1e-9*pnorm (parte 44: resto 1,007).
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        // (parte 64) Cap em escala, nao absoluto: o resto genuino do divExact
        // sem-split e ruido DK/interpolacao ~2e-16*pnorm(A) (medido: 2 em C=1e8,
        // 128 em C=1e9, 16384 em C=1e10 no produto 7x6, pnorm(A)=C^2) — o cap 0,5
        // absoluto rejeitava o fator certo quando 1e-16*C^2 > 0,5. O piso 0,5
        // segue valendo enquanto 1e-13*pnorm(A) < 0,5, i.e. pnorm(A) < 5e12:
        // o resto espurio estrutural (termo y^n, pnorm 1,0, parte 61/62) segue
        // rejeitado nas somas ate C=5e12 — muito alem de onde as cadeias chegam
        // (C=1e12 ja erra) — e num produto o resto espurio e O(C), aceito so se
        // C > 1e13. Coeficiente 1e-13: ~500x acima do ruido genuino medido.
        tolDiv = std::min(tolDiv, std::max(T(0.5), T(1e-13) * std::max(T(1), pnorm2T<T>(A))));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!quarticFactorOnce2T<T>(R, Q)) break;
        // Q redutivel? Desdobra em seus fatores (senao a contagem
        // sai errada: L*C ou Q1*Q2 contaria como um so fator).
        using SplitFn = bool (*)(const std::vector<std::vector<T>>&, T&,
                                std::vector<std::vector<std::vector<T>>>&);
        const SplitFn splits[3] = {&factorLin2T<T>, &factorQuad2T<T>, &factorCubic2T<T>};
        bool split = false;
        for (SplitFn sf : splits) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (!sf(Q, qlc, qfac) || qfac.size() < 2) continue;
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, T(5e-10))) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
                break;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorCubic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// ---- fatoracao multivariada em 2 variaveis: fatores quinticos ----
// (parte 22) Um fator quintico Q de grau total 5, monico em x, tem a
// forma Q = x^5 + b(y)*x^4 + c(y)*x^3 + d(y)*x^2 + e(y)*x + f(y),
// com b linear, c quadratico, d cubico, e quartico e f quintico em
// y. Em y = y0, Q(x, y0) e um fator quintico monico de P(x, y0) —
// o factorPolyT so devolve fatores lineares e quadraticos, entao
// as particoes sao 5 lineares, 3 lineares x 1 quadratico e 1 linear
// x 2 quadraticos (o codigo aceita tambem os casos mortos quintico
// irredutivel, quartico x linear e cubico x quadratico, como no
// caminho quartico). Interpolando (b, c, d, e, f) por 7 sondas (b
// por 2 pontos, c por 3, d por 4, e por 5, f por 6, conferindo na
// 7a), o candidato e reconstruido e confirmado por divisao exata
// (polyDivMod2XT, resto 1e-9 da escala); a busca repete no
// quociente (multiplicidade) e tenta tambem a orientacao monica em
// y (grade transposta). Nao e a regra de partes polinomial proibida
// (rodadas 7/8) — e algebra de polinomios, sem expansao que cancele.
// Candidatos quinticos monicos em x de P(x, y0): (b, c, d, e, f)
// com x^5 + b*x^4 + c*x^3 + d*x^2 + e*x + f — produtos de fatores
// de grau menor (o factorPolyT so devolve lineares e quadraticos;
// as particoes de 5 em 1s e 2s sao 1+1+1+1+1, 1+1+1+2 e 1+2+2).
// Devolve false quando a sonda e ruim (grau em x cai, P(x, y0)
// constante, ou o factorPolyT falha).
template <typename T> inline bool Engine::quinticCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                   std::vector<std::array<T, 5>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<T> lin;                // c0 de cada linear (x + c0)
    std::vector<std::pair<T, T>> qu;   // (p, q) de cada quadratico x^2 + p*x + q
    std::vector<std::array<T, 3>> cu;  // (c2, c1, c0) de cada cubico x^3 + c2*x^2 + c1*x + c0
    std::vector<std::array<T, 4>> qa;  // (c3, c2, c1, c0) de cada quartico
    for (const auto& f : fac) {
        if (f.size() == 6) { const T s = f[5]; out.push_back({f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 5) { const T s = f[4]; qa.push_back({f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 4) { const T s = f[3]; cu.push_back({f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 3) { const T s = f[2]; qu.emplace_back(f[1] / s, f[0] / s); }
        else if (f.size() == 2) lin.push_back(f[0] / f[1]);
    }
    auto emit = [&](const std::vector<std::vector<T>>& fs) {
        std::vector<T> p{T(1)};
        for (const auto& f : fs) p = pmul(p, f);
        if (p.size() != 6) return;
        out.push_back({p[4], p[3], p[2], p[1], p[0]});
    };
    auto linF = [&](T l) { return std::vector<T>{l, T(1)}; };
    auto quF = [&](const std::pair<T, T>& pq) { return std::vector<T>{pq.second, pq.first, T(1)}; };
    auto cuF = [&](const std::array<T, 3>& c) { return std::vector<T>{c[2], c[1], c[0], T(1)}; };
    auto qaF = [&](const std::array<T, 4>& q) { return std::vector<T>{q[3], q[2], q[1], q[0], T(1)}; };
    for (const auto& q : qa)
        for (const T& l : lin) emit({qaF(q), linF(l)});
    for (const auto& c : cu)
        for (const auto& pq : qu) emit({cuF(c), quF(pq)});
    for (const auto& c : cu)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                emit({cuF(c), linF(lin[i]), linF(lin[j])});
    for (std::size_t i = 0; i < qu.size(); ++i)
        for (std::size_t j = i + 1; j < qu.size(); ++j)
            for (const T& l : lin) emit({quF(qu[i]), quF(qu[j]), linF(l)});
    for (const auto& pq : qu)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    emit({quF(pq), linF(lin[i]), linF(lin[j]), linF(lin[k])});
    for (std::size_t i = 0; i < lin.size(); ++i)
        for (std::size_t j = i + 1; j < lin.size(); ++j)
            for (std::size_t k = j + 1; k < lin.size(); ++k)
                for (std::size_t m = k + 1; m < lin.size(); ++m)
                    for (std::size_t n = m + 1; n < lin.size(); ++n)
                        emit({linF(lin[i]), linF(lin[j]), linF(lin[k]), linF(lin[m]), linF(lin[n])});
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 5>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            const T sc = std::max(T(1), std::max(std::abs(u.back()[0]),
                                 std::max(std::abs(u.back()[1]),
                                 std::max(std::abs(u.back()[2]),
                                 std::max(std::abs(u.back()[3]), std::abs(u.back()[4]))))));
            if (std::abs(pr[0] - u.back()[0]) <= tol * sc &&
                std::abs(pr[1] - u.back()[1]) <= tol * sc &&
                std::abs(pr[2] - u.back()[2]) <= tol * sc &&
                std::abs(pr[3] - u.back()[3]) <= tol * sc &&
                std::abs(pr[4] - u.back()[4]) <= tol * sc) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
// Um fator quintico monico em x de R, ou false. Usa as 7 primeiras
// sondas boas: b(y) linear por 2 pontos (confere no 3o, 4o, 5o, 6o
// e 7o), c(y) quadratico por 3 pontos (confere no 4o, 5o, 6o e 7o),
// d(y) cubico por 4 pontos (confere no 5o, 6o e 7o), e(y) quartico
// por 5 pontos (confere no 6o e 7o), f(y) quintico por 6 pontos
// (confere no 7o); o candidato e confirmado por divisao exata de R.
template <typename T> inline bool Engine::quinticFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                       std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 5 || tot > 15 || degX < 5) return false;
    const T yv[14] = {T(0), T(1), T(-1), T(2), T(-2), T(3), T(-3), T(0.5),
                      T(-0.5), T(1.5), T(2.5), T(4), T(-4), T(0.25)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 5>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 5>> cc;
        if (!quinticCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 7) break;
    }
    if (ys.size() < 7) return false;
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3], y4 = ys[4], y5 = ys[5], y6 = ys[6];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (parte 40) Tolerancia relativa a escala de R: os coeficientes
    // pequenos do candidato (b..g ~ 0 de x^n+y^n+c) carregam ruido
    // ~1e-11 * escala vindo das raizes DK na sonda de raizes quase
    // coincidentes (y0=-1, gap ~2e-7), amplificado ~15-200x pela
    // interpolacao — acima do 1e-6 absoluto antigo, que podava a
    // cadeia verdadeira. 1e-9 * scR cobre o ruido com margem e fica
    // muito abaixo do gap (>= 1) entre candidatos distintos; a
    // divisao exata (1e-9 * scR no resto) continua sendo o portao.
    // (parte 63) Teto 5 no termo 1e-9*scR: num produto scR ~ C^2
    // (1e16 p/ C=1e8) e o termo virava 1e7, acima da escala dos
    // candidatos (~3e6) — os portoes da cadeia passavam tudo e a
    // busca aninhada explodia (quintic 15^7 no produto 7x6, hang
    // >40 s). O teto 5e-2 da parte 59 nao serve aqui: o ruido DK
    // nas sondas de raizes quase coincidentes desvia a cadeia
    // verdadeira em ~0,5 (C=1e8) e o 5e-2 a podava (sextic/septic
    // false); com 5 o caso fecha e a poda segue forte (gaps entre
    // candidatos distintos >> 5).
    auto tolOf = [&](T a, T b) { return std::max(T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), std::min(T(1e-9) * scR, T(5))); };
    auto evalPoly = [](const std::vector<T>& cf, T y) {
        T v = T(0);
        for (std::size_t i = cf.size(); i-- > 0;) v = v * y + cf[i];
        return v;
    };
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1[0] - c0[0]) / (y1 - y0);
                const T b2 = c0[0] + slope * (y2 - y0);
                if (std::abs(b2 - c2[0]) > tolOf(c0[0], c2[0])) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0[1], c1[1], c2[1]});
                if (cc.size() > 3) continue;
                const T b3 = c0[0] + slope * (y3 - y0);
                const T c3v = evalPoly(cc, y3);
                for (const auto& c3 : cands[3]) {
                    if (std::abs(c3[0] - b3) > tolOf(c3[0], b3)) continue;
                    if (std::abs(c3[1] - c3v) > tolOf(c3[1], c3v)) continue;
                    const std::vector<T> dc = interpNewtonT<T>({y0, y1, y2, y3}, {c0[2], c1[2], c2[2], c3[2]});
                    if (dc.size() > 4) continue;
                    const T b4 = c0[0] + slope * (y4 - y0);
                    const T c4v = evalPoly(cc, y4);
                    const T d4v = evalPoly(dc, y4);
                    for (const auto& c4 : cands[4]) {
                        if (std::abs(c4[0] - b4) > tolOf(c4[0], b4)) continue;
                        if (std::abs(c4[1] - c4v) > tolOf(c4[1], c4v)) continue;
                        if (std::abs(c4[2] - d4v) > tolOf(c4[2], d4v)) continue;
                        const std::vector<T> ec = interpNewtonT<T>({y0, y1, y2, y3, y4},
                                                                    {c0[3], c1[3], c2[3], c3[3], c4[3]});
                        if (ec.size() > 5) continue;
                        const T b5 = c0[0] + slope * (y5 - y0);
                        const T c5v = evalPoly(cc, y5);
                        const T d5v = evalPoly(dc, y5);
                        const T e5v = evalPoly(ec, y5);
                        for (const auto& c5 : cands[5]) {
                            if (std::abs(c5[0] - b5) > tolOf(c5[0], b5)) continue;
                            if (std::abs(c5[1] - c5v) > tolOf(c5[1], c5v)) continue;
                            if (std::abs(c5[2] - d5v) > tolOf(c5[2], d5v)) continue;
                            if (std::abs(c5[3] - e5v) > tolOf(c5[3], e5v)) continue;
                            const std::vector<T> fc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5},
                                                                        {c0[4], c1[4], c2[4], c3[4], c4[4], c5[4]});
                            if (fc.size() > 6) continue;
                            const T b6 = c0[0] + slope * (y6 - y0);
                            const T c6v = evalPoly(cc, y6);
                            const T d6v = evalPoly(dc, y6);
                            const T e6v = evalPoly(ec, y6);
                            const T f6v = evalPoly(fc, y6);
                            bool match = false;
                            for (const auto& c6 : cands[6]) {
                                if (std::abs(c6[0] - b6) > tolOf(c6[0], b6)) continue;
                                if (std::abs(c6[1] - c6v) > tolOf(c6[1], c6v)) continue;
                                if (std::abs(c6[2] - d6v) > tolOf(c6[2], d6v)) continue;
                                if (std::abs(c6[3] - e6v) > tolOf(c6[3], e6v)) continue;
                                if (std::abs(c6[4] - f6v) > tolOf(c6[4], f6v)) continue;
                                match = true; break;
                            }
                            if (!match) continue;
                            std::vector<std::vector<T>> q(6, std::vector<T>(6, T(0)));
                            q[5][0] = T(1);
                            q[4][0] = c0[0] - slope * y0;  // b(0)
                            q[4][1] = slope;               // b(y) = b0 + slope*y
                            if (!cc.empty()) q[3][0] = cc[0];
                            if (cc.size() > 1) q[3][1] = cc[1];
                            if (cc.size() > 2) q[3][2] = cc[2];
                            if (!dc.empty()) q[2][0] = dc[0];
                            if (dc.size() > 1) q[2][1] = dc[1];
                            if (dc.size() > 2) q[2][2] = dc[2];
                            if (dc.size() > 3) q[2][3] = dc[3];
                            if (!ec.empty()) q[1][0] = ec[0];
                            if (ec.size() > 1) q[1][1] = ec[1];
                            if (ec.size() > 2) q[1][2] = ec[2];
                            if (ec.size() > 3) q[1][3] = ec[3];
                            if (ec.size() > 4) q[1][4] = ec[4];
                            if (!fc.empty()) q[0][0] = fc[0];
                            if (fc.size() > 1) q[0][1] = fc[1];
                            if (fc.size() > 2) q[0][2] = fc[2];
                            if (fc.size() > 3) q[0][3] = fc[3];
                            if (fc.size() > 4) q[0][4] = fc[4];
                            if (fc.size() > 5) q[0][5] = fc[5];
                            {   // zera o ruido da interpolacao (~1e-16): um
                                // coeficiente espurio de 1e-16 em x^5 mudaria o
                                // grau de Q e quebraria a divisao exata.
                                T mx = T(0);
                                for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                                const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (parte 66) teto 0,5: sem ele, mx >= 1e12 => tol >= 1 e o 1 monico (e qualquer coef. genuino <= tol) era zerado
                                for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                            }
                            ptrim2T<T>(q);
                            std::vector<std::vector<T>> Qq, Rr;
                            if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                            if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;  // (parte 67) teto em escala: ver septic (parte 65)
                            if (Qq.empty()) continue;
                            Q = std::move(q);
                            return true;
                        }
                    }
                }
            }
    return false;
}
// Um fator quintico de R, monico em x ou em y (via transposicao).
template <typename T> inline bool Engine::quinticFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                      std::vector<std::vector<T>>& Q) {
    if (quinticFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!quinticFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Fatora um polinomio em x, y com fatores quinticos (parte 22):
// extrai os quinticos um a um (com multiplicidade), desdobrando um
// quintico redutivel em seus fatores (linear x quartico, cubico x
// quadratico, ou lineares/quadraticos) para nao contar L*C ou
// Q1*Q2 como um so fator; o resto segue o mesmo tratamento do
// factorQuartic2T (univariado / linear / quadratico / cubico /
// quartico / grau <= 3 como um unico fator irredutivel; grau >= 4
// sem fatoracao devolve false). Devolve o escalar lc e os fatores.
template <typename T> inline bool Engine::factorQuintic2T(const std::vector<std::vector<T>>& c,
                                                  T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (parte 62) Cap absoluto no portao do split: com C grande o
        // portao relativo tolRel*pnorm(A) aceita resto estrutural O(1)
        // (o termo y^n, que a fatia y=0 nao ve) — resto espurio 1,0
        // contra genuino <= 0,052 (parte 61). Nas funcoes de grau menor
        // o cap vale tambem no sem-split: a cauda do decic/undecic
        // chama factorQuad2T(R) e o divExact sem-split aceita o mesmo
        // resto estrutural (decic C=1e10 seguia 5). No nonic/decic/
        // undecic o sem-split segue 1e-9*pnorm (parte 44: resto 1,007).
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        // (parte 64) Cap em escala, nao absoluto: o resto genuino do divExact
        // sem-split e ruido DK/interpolacao ~2e-16*pnorm(A) (medido: 2 em C=1e8,
        // 128 em C=1e9, 16384 em C=1e10 no produto 7x6, pnorm(A)=C^2) — o cap 0,5
        // absoluto rejeitava o fator certo quando 1e-16*C^2 > 0,5. O piso 0,5
        // segue valendo enquanto 1e-13*pnorm(A) < 0,5, i.e. pnorm(A) < 5e12:
        // o resto espurio estrutural (termo y^n, pnorm 1,0, parte 61/62) segue
        // rejeitado nas somas ate C=5e12 — muito alem de onde as cadeias chegam
        // (C=1e12 ja erra) — e num produto o resto espurio e O(C), aceito so se
        // C > 1e13. Coeficiente 1e-13: ~500x acima do ruido genuino medido.
        tolDiv = std::min(tolDiv, std::max(T(0.5), T(1e-13) * std::max(T(1), pnorm2T<T>(A))));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!quinticFactorOnce2T<T>(R, Q)) break;
        // Q redutivel? Desdobra em seus fatores (senao a contagem
        // sai errada: L*C ou Q1*Q2 contaria como um so fator).
        using SplitFn = bool (*)(const std::vector<std::vector<T>>&, T&,
                                std::vector<std::vector<std::vector<T>>>&);
        const SplitFn splits[4] = {&factorLin2T<T>, &factorQuad2T<T>, &factorCubic2T<T>, &factorQuartic2T<T>};
        bool split = false;
        for (SplitFn sf : splits) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (!sf(Q, qlc, qfac) || qfac.size() < 2) continue;
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, T(5e-10))) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
                break;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorCubic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuartic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// ---- fatoracao multivariada em 2 variaveis: fatores sexticos ----
// (parte 23) Um fator sextico Q de grau total 6, monico em x, tem a
// forma Q = x^6 + b(y)*x^5 + c(y)*x^4 + d(y)*x^3 + e(y)*x^2 + f(y)*x + g(y),
// com b linear, c quadratico, d cubico, e quartico, f quintico e g
// sextico em y. Em y = y0, Q(x, y0) e um fator sextico monico de
// P(x, y0) — o factorPolyT so devolve fatores lineares e quadraticos,
// entao as particoes sao 6 lineares, 4 lineares x 1 quadratico,
// 2 lineares x 2 quadraticos e 3 quadraticos (o codigo aceita tambem
// os casos mortos sextico irredutivel, quintico x linear, quartico x
// quadratico, quartico x 2 lineares, cubico x cubico, cubico x
// quadratico x linear e cubico x 3 lineares, como no caminho
// quintico). Interpolando (b, c, d, e, f, g) por 8 sondas (b por 2
// pontos, c por 3, d por 4, e por 5, f por 6, g por 7, conferindo na
// 8a), o candidato e reconstruido e confirmado por divisao exata
// (polyDivMod2XT, resto 1e-9 da escala); a busca repete no
// quociente (multiplicidade) e tenta tambem a orientacao monica em
// y (grade transposta). Nao e a regra de partes polinomial proibida
// (rodadas 7/8) — e algebra de polinomios, sem expansao que cancele.
// Candidatos sexticos monicos em x de P(x, y0): (b, c, d, e, f, g)
// com x^6 + b*x^5 + c*x^4 + d*x^3 + e*x^2 + f*x + g — produtos de
// fatores de grau menor (o factorPolyT so devolve lineares e
// quadraticos; as particoes de 6 em 1s e 2s sao 1+1+1+1+1+1,
// 1+1+1+1+2, 1+1+2+2 e 2+2+2).
// Devolve false quando a sonda e ruim (grau em x cai, P(x, y0)
// constante, ou o factorPolyT falha).
template <typename T> inline bool Engine::sexticCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                  std::vector<std::array<T, 6>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<T> lin;                // c0 de cada linear (x + c0)
    std::vector<std::pair<T, T>> qu;   // (p, q) de cada quadratico x^2 + p*x + q
    std::vector<std::array<T, 3>> cu;  // (c2, c1, c0) de cada cubico x^3 + c2*x^2 + c1*x + c0
    std::vector<std::array<T, 4>> qa;  // (c3, c2, c1, c0) de cada quartico
    std::vector<std::array<T, 5>> qi;  // (c4, c3, c2, c1, c0) de cada quintico
    for (const auto& f : fac) {
        if (f.size() == 7) { const T s = f[6]; out.push_back({f[5] / s, f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 6) { const T s = f[5]; qi.push_back({f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 5) { const T s = f[4]; qa.push_back({f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 4) { const T s = f[3]; cu.push_back({f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 3) { const T s = f[2]; qu.emplace_back(f[1] / s, f[0] / s); }
        else if (f.size() == 2) lin.push_back(f[0] / f[1]);
    }
    auto emit = [&](const std::vector<std::vector<T>>& fs) {
        std::vector<T> p{T(1)};
        for (const auto& f : fs) p = pmul(p, f);
        if (p.size() != 7) return;
        out.push_back({p[5], p[4], p[3], p[2], p[1], p[0]});
    };
    auto linF = [&](T l) { return std::vector<T>{l, T(1)}; };
    auto quF = [&](const std::pair<T, T>& pq) { return std::vector<T>{pq.second, pq.first, T(1)}; };
    auto cuF = [&](const std::array<T, 3>& c) { return std::vector<T>{c[2], c[1], c[0], T(1)}; };
    auto qaF = [&](const std::array<T, 4>& q) { return std::vector<T>{q[3], q[2], q[1], q[0], T(1)}; };
    auto qiF = [&](const std::array<T, 5>& q) { return std::vector<T>{q[4], q[3], q[2], q[1], q[0], T(1)}; };
    for (const auto& q : qi)
        for (const T& l : lin) emit({qiF(q), linF(l)});
    for (const auto& q : qa)
        for (const auto& pq : qu) emit({qaF(q), quF(pq)});
    for (const auto& q : qa)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                emit({qaF(q), linF(lin[i]), linF(lin[j])});
    for (std::size_t i = 0; i < cu.size(); ++i)
        for (std::size_t j = i + 1; j < cu.size(); ++j)
            emit({cuF(cu[i]), cuF(cu[j])});
    for (const auto& c : cu)
        for (const auto& pq : qu)
            for (const T& l : lin) emit({cuF(c), quF(pq), linF(l)});
    for (const auto& c : cu)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    emit({cuF(c), linF(lin[i]), linF(lin[j]), linF(lin[k])});
    for (std::size_t i = 0; i < qu.size(); ++i)
        for (std::size_t j = i + 1; j < qu.size(); ++j)
            for (std::size_t k = j + 1; k < qu.size(); ++k)
                emit({quF(qu[i]), quF(qu[j]), quF(qu[k])});
    for (std::size_t i = 0; i < qu.size(); ++i)
        for (std::size_t j = i + 1; j < qu.size(); ++j)
            for (std::size_t k = 0; k < lin.size(); ++k)
                for (std::size_t m = k + 1; m < lin.size(); ++m)
                    emit({quF(qu[i]), quF(qu[j]), linF(lin[k]), linF(lin[m])});
    for (const auto& pq : qu)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    for (std::size_t m = k + 1; m < lin.size(); ++m)
                        emit({quF(pq), linF(lin[i]), linF(lin[j]), linF(lin[k]), linF(lin[m])});
    for (std::size_t i = 0; i < lin.size(); ++i)
        for (std::size_t j = i + 1; j < lin.size(); ++j)
            for (std::size_t k = j + 1; k < lin.size(); ++k)
                for (std::size_t m = k + 1; m < lin.size(); ++m)
                    for (std::size_t n = m + 1; n < lin.size(); ++n)
                        for (std::size_t o = n + 1; o < lin.size(); ++o)
                            emit({linF(lin[i]), linF(lin[j]), linF(lin[k]), linF(lin[m]), linF(lin[n]), linF(lin[o])});
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 6>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            const T sc = std::max(T(1), std::max(std::abs(u.back()[0]),
                                 std::max(std::abs(u.back()[1]),
                                 std::max(std::abs(u.back()[2]),
                                 std::max(std::abs(u.back()[3]),
                                 std::max(std::abs(u.back()[4]), std::abs(u.back()[5])))))));
            if (std::abs(pr[0] - u.back()[0]) <= tol * sc &&
                std::abs(pr[1] - u.back()[1]) <= tol * sc &&
                std::abs(pr[2] - u.back()[2]) <= tol * sc &&
                std::abs(pr[3] - u.back()[3]) <= tol * sc &&
                std::abs(pr[4] - u.back()[4]) <= tol * sc &&
                std::abs(pr[5] - u.back()[5]) <= tol * sc) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
// Um fator sextico monico em x de R, ou false. Usa as 8 primeiras
// sondas boas: b(y) linear por 2 pontos (confere no 3o..8o), c(y)
// quadratico por 3 pontos (confere no 4o..8o), d(y) cubico por 4
// pontos (confere no 5o..8o), e(y) quartico por 5 pontos (confere
// no 6o..8o), f(y) quintico por 6 pontos (confere no 7o e 8o),
// g(y) sextico por 7 pontos (confere no 8o); o candidato e
// confirmado por divisao exata de R.
template <typename T> inline bool Engine::sexticFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                      std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 6 || tot > 15 || degX < 6) return false;
    const T yv[14] = {T(0), T(1), T(-1), T(2), T(-2), T(3), T(-3), T(0.5),
                      T(-0.5), T(1.5), T(2.5), T(4), T(-4), T(0.25)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 6>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 6>> cc;
        if (!sexticCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 8) break;
    }
    if (ys.size() < 8) return false;
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3], y4 = ys[4], y5 = ys[5], y6 = ys[6], y7 = ys[7];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (parte 40) Tolerancia relativa a escala de R: os coeficientes
    // pequenos do candidato (b..g ~ 0 de x^n+y^n+c) carregam ruido
    // ~1e-11 * escala vindo das raizes DK na sonda de raizes quase
    // coincidentes (y0=-1, gap ~2e-7), amplificado ~15-200x pela
    // interpolacao — acima do 1e-6 absoluto antigo, que podava a
    // cadeia verdadeira. 1e-9 * scR cobre o ruido com margem e fica
    // muito abaixo do gap (>= 1) entre candidatos distintos; a
    // divisao exata (1e-9 * scR no resto) continua sendo o portao.
    // (parte 63) Teto 5 no termo 1e-9*scR: num produto scR ~ C^2
    // (1e16 p/ C=1e8) e o termo virava 1e7, acima da escala dos
    // candidatos (~3e6) — os portoes da cadeia passavam tudo e a
    // busca aninhada explodia (quintic 15^7 no produto 7x6, hang
    // >40 s). O teto 5e-2 da parte 59 nao serve aqui: o ruido DK
    // nas sondas de raizes quase coincidentes desvia a cadeia
    // verdadeira em ~0,5 (C=1e8) e o 5e-2 a podava (sextic/septic
    // false); com 5 o caso fecha e a poda segue forte (gaps entre
    // candidatos distintos >> 5).
    auto tolOf = [&](T a, T b) { return std::max(T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), std::min(T(1e-9) * scR, T(5))); };
    auto evalPoly = [](const std::vector<T>& cf, T y) {
        T v = T(0);
        for (std::size_t i = cf.size(); i-- > 0;) v = v * y + cf[i];
        return v;
    };
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1[0] - c0[0]) / (y1 - y0);
                const T b2 = c0[0] + slope * (y2 - y0);
                if (std::abs(b2 - c2[0]) > tolOf(c0[0], c2[0])) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0[1], c1[1], c2[1]});
                if (cc.size() > 3) continue;
                const T b3 = c0[0] + slope * (y3 - y0);
                const T c3v = evalPoly(cc, y3);
                for (const auto& c3 : cands[3]) {
                    if (std::abs(c3[0] - b3) > tolOf(c3[0], b3)) continue;
                    if (std::abs(c3[1] - c3v) > tolOf(c3[1], c3v)) continue;
                    const std::vector<T> dc = interpNewtonT<T>({y0, y1, y2, y3}, {c0[2], c1[2], c2[2], c3[2]});
                    if (dc.size() > 4) continue;
                    const T b4 = c0[0] + slope * (y4 - y0);
                    const T c4v = evalPoly(cc, y4);
                    const T d4v = evalPoly(dc, y4);
                    for (const auto& c4 : cands[4]) {
                        if (std::abs(c4[0] - b4) > tolOf(c4[0], b4)) continue;
                        if (std::abs(c4[1] - c4v) > tolOf(c4[1], c4v)) continue;
                        if (std::abs(c4[2] - d4v) > tolOf(c4[2], d4v)) continue;
                        const std::vector<T> ec = interpNewtonT<T>({y0, y1, y2, y3, y4},
                                                                    {c0[3], c1[3], c2[3], c3[3], c4[3]});
                        if (ec.size() > 5) continue;
                        const T b5 = c0[0] + slope * (y5 - y0);
                        const T c5v = evalPoly(cc, y5);
                        const T d5v = evalPoly(dc, y5);
                        const T e5v = evalPoly(ec, y5);
                        for (const auto& c5 : cands[5]) {
                            if (std::abs(c5[0] - b5) > tolOf(c5[0], b5)) continue;
                            if (std::abs(c5[1] - c5v) > tolOf(c5[1], c5v)) continue;
                            if (std::abs(c5[2] - d5v) > tolOf(c5[2], d5v)) continue;
                            if (std::abs(c5[3] - e5v) > tolOf(c5[3], e5v)) continue;
                            const std::vector<T> fc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5},
                                                                        {c0[4], c1[4], c2[4], c3[4], c4[4], c5[4]});
                            if (fc.size() > 6) continue;
                            const T b6 = c0[0] + slope * (y6 - y0);
                            const T c6v = evalPoly(cc, y6);
                            const T d6v = evalPoly(dc, y6);
                            const T e6v = evalPoly(ec, y6);
                            const T f6v = evalPoly(fc, y6);
                            for (const auto& c6 : cands[6]) {
                                if (std::abs(c6[0] - b6) > tolOf(c6[0], b6)) continue;
                                if (std::abs(c6[1] - c6v) > tolOf(c6[1], c6v)) continue;
                                if (std::abs(c6[2] - d6v) > tolOf(c6[2], d6v)) continue;
                                if (std::abs(c6[3] - e6v) > tolOf(c6[3], e6v)) continue;
                                if (std::abs(c6[4] - f6v) > tolOf(c6[4], f6v)) continue;
                                const std::vector<T> gc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6},
                                                                            {c0[5], c1[5], c2[5], c3[5], c4[5], c5[5], c6[5]});
                                if (gc.size() > 7) continue;
                                const T b7 = c0[0] + slope * (y7 - y0);
                                const T c7v = evalPoly(cc, y7);
                                const T d7v = evalPoly(dc, y7);
                                const T e7v = evalPoly(ec, y7);
                                const T f7v = evalPoly(fc, y7);
                                const T g7v = evalPoly(gc, y7);
                                bool match = false;
                                for (const auto& c7 : cands[7]) {
                                    if (std::abs(c7[0] - b7) > tolOf(c7[0], b7)) continue;
                                    if (std::abs(c7[1] - c7v) > tolOf(c7[1], c7v)) continue;
                                    if (std::abs(c7[2] - d7v) > tolOf(c7[2], d7v)) continue;
                                    if (std::abs(c7[3] - e7v) > tolOf(c7[3], e7v)) continue;
                                    if (std::abs(c7[4] - f7v) > tolOf(c7[4], f7v)) continue;
                                    if (std::abs(c7[5] - g7v) > tolOf(c7[5], g7v)) continue;
                                    match = true; break;
                                }
                                if (!match) continue;
                                std::vector<std::vector<T>> q(7, std::vector<T>(7, T(0)));
                                q[6][0] = T(1);
                                q[5][0] = c0[0] - slope * y0;  // b(0)
                                q[5][1] = slope;               // b(y) = b0 + slope*y
                                if (!cc.empty()) q[4][0] = cc[0];
                                if (cc.size() > 1) q[4][1] = cc[1];
                                if (cc.size() > 2) q[4][2] = cc[2];
                                if (!dc.empty()) q[3][0] = dc[0];
                                if (dc.size() > 1) q[3][1] = dc[1];
                                if (dc.size() > 2) q[3][2] = dc[2];
                                if (dc.size() > 3) q[3][3] = dc[3];
                                if (!ec.empty()) q[2][0] = ec[0];
                                if (ec.size() > 1) q[2][1] = ec[1];
                                if (ec.size() > 2) q[2][2] = ec[2];
                                if (ec.size() > 3) q[2][3] = ec[3];
                                if (ec.size() > 4) q[2][4] = ec[4];
                                if (!fc.empty()) q[1][0] = fc[0];
                                if (fc.size() > 1) q[1][1] = fc[1];
                                if (fc.size() > 2) q[1][2] = fc[2];
                                if (fc.size() > 3) q[1][3] = fc[3];
                                if (fc.size() > 4) q[1][4] = fc[4];
                                if (fc.size() > 5) q[1][5] = fc[5];
                                if (!gc.empty()) q[0][0] = gc[0];
                                if (gc.size() > 1) q[0][1] = gc[1];
                                if (gc.size() > 2) q[0][2] = gc[2];
                                if (gc.size() > 3) q[0][3] = gc[3];
                                if (gc.size() > 4) q[0][4] = gc[4];
                                if (gc.size() > 5) q[0][5] = gc[5];
                                if (gc.size() > 6) q[0][6] = gc[6];
                                {   // zera o ruido da interpolacao (~1e-16): um
                                    // coeficiente espurio de 1e-16 em x^6 mudaria o
                                    // grau de Q e quebraria a divisao exata.
                                    T mx = T(0);
                                    for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                                    const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (parte 66) teto 0,5: sem ele, mx >= 1e12 => tol >= 1 e o 1 monico (e qualquer coef. genuino <= tol) era zerado
                                    for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                                }
                                ptrim2T<T>(q);
                                std::vector<std::vector<T>> Qq, Rr;
                                if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                                if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;  // (parte 67) teto em escala: ver septic (parte 65)
                                if (Qq.empty()) continue;
                                Q = std::move(q);
                                return true;
                            }
                        }
                    }
                }
            }
    return false;
}
// Um fator sextico de R, monico em x ou em y (via transposicao).
template <typename T> inline bool Engine::sexticFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                     std::vector<std::vector<T>>& Q) {
    if (sexticFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!sexticFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Fatora um polinomio em x, y com fatores sexticos (parte 23):
// extrai os sexticos um a um (com multiplicidade), desdobrando um
// sextico redutivel em seus fatores (linear x quintico, quartico x
// quadratico, cubico x cubico, ou lineares/quadraticos) para nao
// contar L*Q ou Q1*Q2 como um so fator; o resto segue o mesmo
// tratamento do factorQuintic2T (univariado / linear / quadratico /
// cubico / quartico / quintico / grau <= 3 como um unico fator
// irredutivel; grau >= 4 sem fatoracao devolve false). Devolve o
// escalar lc e os fatores.
template <typename T> inline bool Engine::factorSextic2T(const std::vector<std::vector<T>>& c,
                                                 T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (parte 62) Cap absoluto no portao do split: com C grande o
        // portao relativo tolRel*pnorm(A) aceita resto estrutural O(1)
        // (o termo y^n, que a fatia y=0 nao ve) — resto espurio 1,0
        // contra genuino <= 0,052 (parte 61). Nas funcoes de grau menor
        // o cap vale tambem no sem-split: a cauda do decic/undecic
        // chama factorQuad2T(R) e o divExact sem-split aceita o mesmo
        // resto estrutural (decic C=1e10 seguia 5). No nonic/decic/
        // undecic o sem-split segue 1e-9*pnorm (parte 44: resto 1,007).
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        // (parte 64) Cap em escala, nao absoluto: o resto genuino do divExact
        // sem-split e ruido DK/interpolacao ~2e-16*pnorm(A) (medido: 2 em C=1e8,
        // 128 em C=1e9, 16384 em C=1e10 no produto 7x6, pnorm(A)=C^2) — o cap 0,5
        // absoluto rejeitava o fator certo quando 1e-16*C^2 > 0,5. O piso 0,5
        // segue valendo enquanto 1e-13*pnorm(A) < 0,5, i.e. pnorm(A) < 5e12:
        // o resto espurio estrutural (termo y^n, pnorm 1,0, parte 61/62) segue
        // rejeitado nas somas ate C=5e12 — muito alem de onde as cadeias chegam
        // (C=1e12 ja erra) — e num produto o resto espurio e O(C), aceito so se
        // C > 1e13. Coeficiente 1e-13: ~500x acima do ruido genuino medido.
        tolDiv = std::min(tolDiv, std::max(T(0.5), T(1e-13) * std::max(T(1), pnorm2T<T>(A))));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!sexticFactorOnce2T<T>(R, Q)) break;
        // Q redutivel? Desdobra em seus fatores (senao a contagem
        // sai errada: L*Q ou Q1*Q2 contaria como um so fator).
        using SplitFn = bool (*)(const std::vector<std::vector<T>>&, T&,
                                std::vector<std::vector<std::vector<T>>>&);
        const SplitFn splits[5] = {&factorLin2T<T>, &factorQuad2T<T>, &factorCubic2T<T>, &factorQuartic2T<T>, &factorQuintic2T<T>};
        bool split = false;
        for (SplitFn sf : splits) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (!sf(Q, qlc, qfac) || qfac.size() < 2) continue;
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, T(5e-10))) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
                break;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorCubic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuartic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuintic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// ---- fatoracao multivariada em 2 variaveis: fatores septicos ----
// (parte 24) Um fator septico Q de grau total 7, monico em x, tem a
// forma Q = x^7 + b(y)*x^6 + c(y)*x^5 + d(y)*x^4 + e(y)*x^3 + f(y)*x^2
// + g(y)*x + h(y), com b linear, c quadratico, d cubico, e quartico,
// f quintico, g sextico e h septico em y. Em y = y0, Q(x, y0) e um
// fator septico monico de P(x, y0) — o factorPolyT so devolve fatores
// lineares e quadraticos, entao as particoes sao 7 lineares,
// 5 lineares x 1 quadratico, 3 lineares x 2 quadraticos e
// 1 linear x 3 quadraticos (o codigo aceita tambem os casos mortos
// septico irredutivel, sextico x linear, quintico x quadratico,
// quintico x 2 lineares, quartico x cubico, quartico x quadratico x
// linear, quartico x 3 lineares, cubico x cubico x linear,
// cubico x quadratico x 2 lineares e cubico x 4 lineares, como no
// caminho sextico). Interpolando (b, c, d, e, f, g, h) por 9 sondas
// (b por 2 pontos, c por 3, d por 4, e por 5, f por 6, g por 7,
// h por 8, conferindo na 9a), o candidato e reconstruido e
// confirmado por divisao exata (polyDivMod2XT, resto 1e-9 da escala);
// a busca repete no quociente (multiplicidade) e tenta tambem a
// orientacao monica em y (grade transposta). Nao e a regra de partes
// polinomial proibida (rodadas 7/8) — e algebra de polinomios, sem
// expansao que cancele.
// Candidatos septicos monicos em x de P(x, y0): (b, c, d, e, f, g, h)
// com x^7 + b*x^6 + c*x^5 + d*x^4 + e*x^3 + f*x^2 + g*x + h — produtos
// de fatores de grau menor (o factorPolyT so devolve lineares e
// quadraticos; as particoes de 7 em 1s e 2s sao 1+1+1+1+1+1+1,
// 1+1+1+1+1+2, 1+1+1+2+2 e 1+2+2+2).
// Devolve false quando a sonda e ruim (grau em x cai, P(x, y0)
// constante, ou o factorPolyT falha).
template <typename T> inline bool Engine::septicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                  std::vector<std::array<T, 7>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<T> lin;                // c0 de cada linear (x + c0)
    std::vector<std::pair<T, T>> qu;   // (p, q) de cada quadratico x^2 + p*x + q
    std::vector<std::array<T, 3>> cu;  // (c2, c1, c0) de cada cubico x^3 + c2*x^2 + c1*x + c0
    std::vector<std::array<T, 4>> qa;  // (c3, c2, c1, c0) de cada quartico
    std::vector<std::array<T, 5>> qi;  // (c4, c3, c2, c1, c0) de cada quintico
    std::vector<std::array<T, 6>> sx;  // (c5, c4, c3, c2, c1, c0) de cada sextico
    for (const auto& f : fac) {
        if (f.size() == 8) { const T s = f[7]; out.push_back({f[6] / s, f[5] / s, f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 7) { const T s = f[6]; sx.push_back({f[5] / s, f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 6) { const T s = f[5]; qi.push_back({f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 5) { const T s = f[4]; qa.push_back({f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 4) { const T s = f[3]; cu.push_back({f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 3) { const T s = f[2]; qu.emplace_back(f[1] / s, f[0] / s); }
        else if (f.size() == 2) lin.push_back(f[0] / f[1]);
    }
    auto emit = [&](const std::vector<std::vector<T>>& fs) {
        std::vector<T> p{T(1)};
        for (const auto& f : fs) p = pmul(p, f);
        if (p.size() != 8) return;
        out.push_back({p[6], p[5], p[4], p[3], p[2], p[1], p[0]});
    };
    auto linF = [&](T l) { return std::vector<T>{l, T(1)}; };
    auto quF = [&](const std::pair<T, T>& pq) { return std::vector<T>{pq.second, pq.first, T(1)}; };
    auto cuF = [&](const std::array<T, 3>& c) { return std::vector<T>{c[2], c[1], c[0], T(1)}; };
    auto qaF = [&](const std::array<T, 4>& q) { return std::vector<T>{q[3], q[2], q[1], q[0], T(1)}; };
    auto qiF = [&](const std::array<T, 5>& q) { return std::vector<T>{q[4], q[3], q[2], q[1], q[0], T(1)}; };
    auto sxF = [&](const std::array<T, 6>& s) { return std::vector<T>{s[5], s[4], s[3], s[2], s[1], s[0], T(1)}; };
    // casos mortos: sextico x linear, quintico x quadratico,
    // quintico x 2 lineares, quartico x cubico, quartico x quadratico
    // x linear, quartico x 3 lineares, cubico x cubico x linear,
    // cubico x quadratico x 2 lineares, cubico x 4 lineares.
    for (const auto& s : sx)
        for (const T& l : lin) emit({sxF(s), linF(l)});
    for (const auto& q : qi)
        for (const auto& pq : qu) emit({qiF(q), quF(pq)});
    for (const auto& q : qi)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                emit({qiF(q), linF(lin[i]), linF(lin[j])});
    for (const auto& q : qa)
        for (const auto& c : cu) emit({qaF(q), cuF(c)});
    for (const auto& q : qa)
        for (const auto& pq : qu)
            for (const T& l : lin) emit({qaF(q), quF(pq), linF(l)});
    for (const auto& q : qa)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    emit({qaF(q), linF(lin[i]), linF(lin[j]), linF(lin[k])});
    for (std::size_t i = 0; i < cu.size(); ++i)
        for (std::size_t j = i + 1; j < cu.size(); ++j)
            for (const T& l : lin) emit({cuF(cu[i]), cuF(cu[j]), linF(l)});
    for (const auto& c : cu)
        for (const auto& pq : qu)
            for (std::size_t i = 0; i < lin.size(); ++i)
                for (std::size_t j = i + 1; j < lin.size(); ++j)
                    emit({cuF(c), quF(pq), linF(lin[i]), linF(lin[j])});
    for (const auto& c : cu)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    for (std::size_t m = k + 1; m < lin.size(); ++m)
                        emit({cuF(c), linF(lin[i]), linF(lin[j]), linF(lin[k]), linF(lin[m])});
    // particoes vivas: 1 linear x 3 quadraticos, 3 lineares x
    // 2 quadraticos, 5 lineares x 1 quadratico, 7 lineares.
    for (const T& l : lin)
        for (std::size_t i = 0; i < qu.size(); ++i)
            for (std::size_t j = i + 1; j < qu.size(); ++j)
                for (std::size_t k = j + 1; k < qu.size(); ++k)
                    emit({linF(l), quF(qu[i]), quF(qu[j]), quF(qu[k])});
    for (std::size_t i = 0; i < qu.size(); ++i)
        for (std::size_t j = i + 1; j < qu.size(); ++j)
            for (std::size_t k = 0; k < lin.size(); ++k)
                for (std::size_t m = k + 1; m < lin.size(); ++m)
                    for (std::size_t n = m + 1; n < lin.size(); ++n)
                        emit({quF(qu[i]), quF(qu[j]), linF(lin[k]), linF(lin[m]), linF(lin[n])});
    for (const auto& pq : qu)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    for (std::size_t m = k + 1; m < lin.size(); ++m)
                        for (std::size_t n = m + 1; n < lin.size(); ++n)
                            emit({quF(pq), linF(lin[i]), linF(lin[j]), linF(lin[k]), linF(lin[m]), linF(lin[n])});
    for (std::size_t i = 0; i < lin.size(); ++i)
        for (std::size_t j = i + 1; j < lin.size(); ++j)
            for (std::size_t k = j + 1; k < lin.size(); ++k)
                for (std::size_t m = k + 1; m < lin.size(); ++m)
                    for (std::size_t n = m + 1; n < lin.size(); ++n)
                        for (std::size_t o = n + 1; o < lin.size(); ++o)
                            for (std::size_t p = o + 1; p < lin.size(); ++p)
                                emit({linF(lin[i]), linF(lin[j]), linF(lin[k]), linF(lin[m]), linF(lin[n]), linF(lin[o]), linF(lin[p])});
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 7>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            const T sc = std::max(T(1), std::max(std::abs(u.back()[0]),
                                 std::max(std::abs(u.back()[1]),
                                 std::max(std::abs(u.back()[2]),
                                 std::max(std::abs(u.back()[3]),
                                 std::max(std::abs(u.back()[4]),
                                 std::max(std::abs(u.back()[5]), std::abs(u.back()[6]))))))));
            if (std::abs(pr[0] - u.back()[0]) <= tol * sc &&
                std::abs(pr[1] - u.back()[1]) <= tol * sc &&
                std::abs(pr[2] - u.back()[2]) <= tol * sc &&
                std::abs(pr[3] - u.back()[3]) <= tol * sc &&
                std::abs(pr[4] - u.back()[4]) <= tol * sc &&
                std::abs(pr[5] - u.back()[5]) <= tol * sc &&
                std::abs(pr[6] - u.back()[6]) <= tol * sc) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
// Um fator septico monico em x de R, ou false. Usa as 9 primeiras
// sondas boas: b(y) linear por 2 pontos (confere no 3o..9o), c(y)
// quadratico por 3 pontos (confere no 4o..9o), d(y) cubico por 4
// pontos (confere no 5o..9o), e(y) quartico por 5 pontos (confere
// no 6o..9o), f(y) quintico por 6 pontos (confere no 7o..9o),
// g(y) sextico por 7 pontos (confere no 8o e 9o), h(y) septico
// por 8 pontos (confere no 9o); o candidato e confirmado por
// divisao exata de R.
template <typename T> inline bool Engine::septicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                      std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 7 || tot > 15 || degX < 7) return false;
    const T yv[14] = {T(0), T(1), T(-1), T(2), T(-2), T(3), T(-3), T(0.5),
                      T(-0.5), T(1.5), T(2.5), T(4), T(-4), T(0.25)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 7>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 7>> cc;
        if (!septicCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 9) break;
    }
    if (ys.size() < 9) return false;
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3], y4 = ys[4], y5 = ys[5], y6 = ys[6], y7 = ys[7], y8 = ys[8];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (parte 40) Tolerancia relativa a escala de R: os coeficientes
    // pequenos do candidato (b..g ~ 0 de x^n+y^n+c) carregam ruido
    // ~1e-11 * escala vindo das raizes DK na sonda de raizes quase
    // coincidentes (y0=-1, gap ~2e-7), amplificado ~15-200x pela
    // interpolacao — acima do 1e-6 absoluto antigo, que podava a
    // cadeia verdadeira. 1e-9 * scR cobre o ruido com margem e fica
    // muito abaixo do gap (>= 1) entre candidatos distintos; a
    // divisao exata (1e-9 * scR no resto) continua sendo o portao.
    // (parte 63) Teto 5 no termo 1e-9*scR: num produto scR ~ C^2
    // (1e16 p/ C=1e8) e o termo virava 1e7, acima da escala dos
    // candidatos (~3e6) — os portoes da cadeia passavam tudo e a
    // busca aninhada explodia (quintic 15^7 no produto 7x6, hang
    // >40 s). O teto 5e-2 da parte 59 nao serve aqui: o ruido DK
    // nas sondas de raizes quase coincidentes desvia a cadeia
    // verdadeira em ~0,5 (C=1e8) e o 5e-2 a podava (sextic/septic
    // false); com 5 o caso fecha e a poda segue forte (gaps entre
    // candidatos distintos >> 5).
    auto tolOf = [&](T a, T b) { return std::max(T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), std::min(T(1e-9) * scR, T(5))); };
    auto evalPoly = [](const std::vector<T>& cf, T y) {
        T v = T(0);
        for (std::size_t i = cf.size(); i-- > 0;) v = v * y + cf[i];
        return v;
    };
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1[0] - c0[0]) / (y1 - y0);
                const T b2 = c0[0] + slope * (y2 - y0);
                if (std::abs(b2 - c2[0]) > tolOf(c0[0], c2[0])) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0[1], c1[1], c2[1]});
                if (cc.size() > 3) continue;
                const T b3 = c0[0] + slope * (y3 - y0);
                const T c3v = evalPoly(cc, y3);
                for (const auto& c3 : cands[3]) {
                    if (std::abs(c3[0] - b3) > tolOf(c3[0], b3)) continue;
                    if (std::abs(c3[1] - c3v) > tolOf(c3[1], c3v)) continue;
                    const std::vector<T> dc = interpNewtonT<T>({y0, y1, y2, y3}, {c0[2], c1[2], c2[2], c3[2]});
                    if (dc.size() > 4) continue;
                    const T b4 = c0[0] + slope * (y4 - y0);
                    const T c4v = evalPoly(cc, y4);
                    const T d4v = evalPoly(dc, y4);
                    for (const auto& c4 : cands[4]) {
                        if (std::abs(c4[0] - b4) > tolOf(c4[0], b4)) continue;
                        if (std::abs(c4[1] - c4v) > tolOf(c4[1], c4v)) continue;
                        if (std::abs(c4[2] - d4v) > tolOf(c4[2], d4v)) continue;
                        const std::vector<T> ec = interpNewtonT<T>({y0, y1, y2, y3, y4},
                                                                    {c0[3], c1[3], c2[3], c3[3], c4[3]});
                        if (ec.size() > 5) continue;
                        const T b5 = c0[0] + slope * (y5 - y0);
                        const T c5v = evalPoly(cc, y5);
                        const T d5v = evalPoly(dc, y5);
                        const T e5v = evalPoly(ec, y5);
                        for (const auto& c5 : cands[5]) {
                            if (std::abs(c5[0] - b5) > tolOf(c5[0], b5)) continue;
                            if (std::abs(c5[1] - c5v) > tolOf(c5[1], c5v)) continue;
                            if (std::abs(c5[2] - d5v) > tolOf(c5[2], d5v)) continue;
                            if (std::abs(c5[3] - e5v) > tolOf(c5[3], e5v)) continue;
                            const std::vector<T> fc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5},
                                                                        {c0[4], c1[4], c2[4], c3[4], c4[4], c5[4]});
                            if (fc.size() > 6) continue;
                            const T b6 = c0[0] + slope * (y6 - y0);
                            const T c6v = evalPoly(cc, y6);
                            const T d6v = evalPoly(dc, y6);
                            const T e6v = evalPoly(ec, y6);
                            const T f6v = evalPoly(fc, y6);
                            for (const auto& c6 : cands[6]) {
                                if (std::abs(c6[0] - b6) > tolOf(c6[0], b6)) continue;
                                if (std::abs(c6[1] - c6v) > tolOf(c6[1], c6v)) continue;
                                if (std::abs(c6[2] - d6v) > tolOf(c6[2], d6v)) continue;
                                if (std::abs(c6[3] - e6v) > tolOf(c6[3], e6v)) continue;
                                if (std::abs(c6[4] - f6v) > tolOf(c6[4], f6v)) continue;
                                const std::vector<T> gc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6},
                                                                            {c0[5], c1[5], c2[5], c3[5], c4[5], c5[5], c6[5]});
                                if (gc.size() > 7) continue;
                                const T b7 = c0[0] + slope * (y7 - y0);
                                const T c7v = evalPoly(cc, y7);
                                const T d7v = evalPoly(dc, y7);
                                const T e7v = evalPoly(ec, y7);
                                const T f7v = evalPoly(fc, y7);
                                const T g7v = evalPoly(gc, y7);
                                for (const auto& c7 : cands[7]) {
                                    if (std::abs(c7[0] - b7) > tolOf(c7[0], b7)) continue;
                                    if (std::abs(c7[1] - c7v) > tolOf(c7[1], c7v)) continue;
                                    if (std::abs(c7[2] - d7v) > tolOf(c7[2], d7v)) continue;
                                    if (std::abs(c7[3] - e7v) > tolOf(c7[3], e7v)) continue;
                                    if (std::abs(c7[4] - f7v) > tolOf(c7[4], f7v)) continue;
                                    if (std::abs(c7[5] - g7v) > tolOf(c7[5], g7v)) continue;
                                    const std::vector<T> hc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7},
                                                                                {c0[6], c1[6], c2[6], c3[6], c4[6], c5[6], c6[6], c7[6]});
                                    if (hc.size() > 8) continue;
                                    const T b8 = c0[0] + slope * (y8 - y0);
                                    const T c8v = evalPoly(cc, y8);
                                    const T d8v = evalPoly(dc, y8);
                                    const T e8v = evalPoly(ec, y8);
                                    const T f8v = evalPoly(fc, y8);
                                    const T g8v = evalPoly(gc, y8);
                                    const T h8v = evalPoly(hc, y8);
                                    bool match = false;
                                    for (const auto& c8 : cands[8]) {
                                        if (std::abs(c8[0] - b8) > tolOf(c8[0], b8)) continue;
                                        if (std::abs(c8[1] - c8v) > tolOf(c8[1], c8v)) continue;
                                        if (std::abs(c8[2] - d8v) > tolOf(c8[2], d8v)) continue;
                                        if (std::abs(c8[3] - e8v) > tolOf(c8[3], e8v)) continue;
                                        if (std::abs(c8[4] - f8v) > tolOf(c8[4], f8v)) continue;
                                        if (std::abs(c8[5] - g8v) > tolOf(c8[5], g8v)) continue;
                                        if (std::abs(c8[6] - h8v) > tolOf(c8[6], h8v)) continue;
                                        match = true; break;
                                    }
                                    if (!match) continue;
                                    std::vector<std::vector<T>> q(8, std::vector<T>(8, T(0)));
                                    q[7][0] = T(1);
                                    q[6][0] = c0[0] - slope * y0;  // b(0)
                                    q[6][1] = slope;               // b(y) = b0 + slope*y
                                    if (!cc.empty()) q[5][0] = cc[0];
                                    if (cc.size() > 1) q[5][1] = cc[1];
                                    if (cc.size() > 2) q[5][2] = cc[2];
                                    if (!dc.empty()) q[4][0] = dc[0];
                                    if (dc.size() > 1) q[4][1] = dc[1];
                                    if (dc.size() > 2) q[4][2] = dc[2];
                                    if (dc.size() > 3) q[4][3] = dc[3];
                                    if (!ec.empty()) q[3][0] = ec[0];
                                    if (ec.size() > 1) q[3][1] = ec[1];
                                    if (ec.size() > 2) q[3][2] = ec[2];
                                    if (ec.size() > 3) q[3][3] = ec[3];
                                    if (ec.size() > 4) q[3][4] = ec[4];
                                    if (!fc.empty()) q[2][0] = fc[0];
                                    if (fc.size() > 1) q[2][1] = fc[1];
                                    if (fc.size() > 2) q[2][2] = fc[2];
                                    if (fc.size() > 3) q[2][3] = fc[3];
                                    if (fc.size() > 4) q[2][4] = fc[4];
                                    if (fc.size() > 5) q[2][5] = fc[5];
                                    if (!gc.empty()) q[1][0] = gc[0];
                                    if (gc.size() > 1) q[1][1] = gc[1];
                                    if (gc.size() > 2) q[1][2] = gc[2];
                                    if (gc.size() > 3) q[1][3] = gc[3];
                                    if (gc.size() > 4) q[1][4] = gc[4];
                                    if (gc.size() > 5) q[1][5] = gc[5];
                                    if (gc.size() > 6) q[1][6] = gc[6];
                                    if (!hc.empty()) q[0][0] = hc[0];
                                    if (hc.size() > 1) q[0][1] = hc[1];
                                    if (hc.size() > 2) q[0][2] = hc[2];
                                    if (hc.size() > 3) q[0][3] = hc[3];
                                    if (hc.size() > 4) q[0][4] = hc[4];
                                    if (hc.size() > 5) q[0][5] = hc[5];
                                    if (hc.size() > 6) q[0][6] = hc[6];
                                    if (hc.size() > 7) q[0][7] = hc[7];
                                    {   // zera o ruido da interpolacao (~1e-16): um
                                        // coeficiente espurio de 1e-16 em x^7 mudaria o
                                        // grau de Q e quebraria a divisao exata.
                                        T mx = T(0);
                                        for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                                        const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (parte 66) teto 0,5: sem ele, mx >= 1e12 => tol >= 1 e o 1 monico (e qualquer coef. genuino <= tol) era zerado
                                        for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                                    }
                                    ptrim2T<T>(q);
                                    std::vector<std::vector<T>> Qq, Rr;
                                    if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                                    // (parte 65) Mesmo teto em escala do divExact da parte 64:
                                    // o portao 1e-9*scR (= 1e13 p/ C=1e11) aceitava a primeira
                                    // cadeia espuria (Q[0][0] = 3,3e11, resto 2,0e12) e a
                                    // devolvia como fator; o divExact do factorSeptic2T
                                    // (teto 1e-13*pnorm = 1e9) a rejeitava e o loop quebrava
                                    // sem tentar a cadeia verdadeira (que passa todos os
                                    // portoes; resto genuino ~2e6 << 1e9). Com o teto, as
                                    // espurias sao rejeitadas aqui e a busca continua.
                                    if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;
                                    if (Qq.empty()) continue;
                                    Q = std::move(q);
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
    return false;
}
// Um fator septico de R, monico em x ou em y (via transposicao).
template <typename T> inline bool Engine::septicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                     std::vector<std::vector<T>>& Q) {
    if (septicFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!septicFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Fatora um polinomio em x, y com fatores septicos (parte 24):
// extrai os septicos um a um (com multiplicidade), desdobrando um
// septico redutivel em seus fatores (linear x sextico, quintico x
// quadratico, quartico x cubico, ou lineares/quadraticos) para nao
// contar L*Q ou Q1*Q2 como um so fator; o resto segue o mesmo
// tratamento do factorSextic2T (univariado / linear / quadratico /
// cubico / quartico / quintico / sextico / grau <= 3 como um unico
// fator irredutivel; grau >= 4 sem fatoracao devolve false). Devolve o
// escalar lc e os fatores.
template <typename T> inline bool Engine::factorSeptic2T(const std::vector<std::vector<T>>& c,
                                                 T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (parte 62) Cap absoluto no portao do split: com C grande o
        // portao relativo tolRel*pnorm(A) aceita resto estrutural O(1)
        // (o termo y^n, que a fatia y=0 nao ve) — resto espurio 1,0
        // contra genuino <= 0,052 (parte 61). Nas funcoes de grau menor
        // o cap vale tambem no sem-split: a cauda do decic/undecic
        // chama factorQuad2T(R) e o divExact sem-split aceita o mesmo
        // resto estrutural (decic C=1e10 seguia 5). No nonic/decic/
        // undecic o sem-split segue 1e-9*pnorm (parte 44: resto 1,007).
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        // (parte 64) Cap em escala, nao absoluto: o resto genuino do divExact
        // sem-split e ruido DK/interpolacao ~2e-16*pnorm(A) (medido: 2 em C=1e8,
        // 128 em C=1e9, 16384 em C=1e10 no produto 7x6, pnorm(A)=C^2) — o cap 0,5
        // absoluto rejeitava o fator certo quando 1e-16*C^2 > 0,5. O piso 0,5
        // segue valendo enquanto 1e-13*pnorm(A) < 0,5, i.e. pnorm(A) < 5e12:
        // o resto espurio estrutural (termo y^n, pnorm 1,0, parte 61/62) segue
        // rejeitado nas somas ate C=5e12 — muito alem de onde as cadeias chegam
        // (C=1e12 ja erra) — e num produto o resto espurio e O(C), aceito so se
        // C > 1e13. Coeficiente 1e-13: ~500x acima do ruido genuino medido.
        tolDiv = std::min(tolDiv, std::max(T(0.5), T(1e-13) * std::max(T(1), pnorm2T<T>(A))));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!septicFactorOnce2T<T>(R, Q)) break;
        // Q redutivel? Desdobra em seus fatores (senao a contagem
        // sai errada: L*Q ou Q1*Q2 contaria como um so fator).
        using SplitFn = bool (*)(const std::vector<std::vector<T>>&, T&,
                                std::vector<std::vector<std::vector<T>>>&);
        const SplitFn splits[6] = {&factorLin2T<T>, &factorQuad2T<T>, &factorCubic2T<T>, &factorQuartic2T<T>, &factorQuintic2T<T>, &factorSextic2T<T>};
        bool split = false;
        for (SplitFn sf : splits) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (!sf(Q, qlc, qfac) || qfac.size() < 2) continue;
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, T(5e-10))) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
                break;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorCubic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuartic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuintic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSextic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
template <typename T> inline bool Engine::octicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                 std::vector<std::array<T, 8>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<T> lin;                // c0 de cada linear (x + c0)
    std::vector<std::pair<T, T>> qu;   // (p, q) de cada quadratico x^2 + p*x + q
    std::vector<std::array<T, 3>> cu;  // (c2, c1, c0) de cada cubico x^3 + c2*x^2 + c1*x + c0
    std::vector<std::array<T, 4>> qa;  // (c3, c2, c1, c0) de cada quartico
    std::vector<std::array<T, 5>> qi;  // (c4, c3, c2, c1, c0) de cada quintico
    std::vector<std::array<T, 6>> sx;  // (c5, c4, c3, c2, c1, c0) de cada sextico
    std::vector<std::array<T, 7>> sp;  // (c6, c5, c4, c3, c2, c1, c0) de cada septico
    for (const auto& f : fac) {
        if (f.size() == 9) { const T s = f[8]; out.push_back({f[7] / s, f[6] / s, f[5] / s, f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 8) { const T s = f[7]; sp.push_back({f[6] / s, f[5] / s, f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 7) { const T s = f[6]; sx.push_back({f[5] / s, f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 6) { const T s = f[5]; qi.push_back({f[4] / s, f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 5) { const T s = f[4]; qa.push_back({f[3] / s, f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 4) { const T s = f[3]; cu.push_back({f[2] / s, f[1] / s, f[0] / s}); }
        else if (f.size() == 3) { const T s = f[2]; qu.emplace_back(f[1] / s, f[0] / s); }
        else if (f.size() == 2) lin.push_back(f[0] / f[1]);
    }
    auto emit = [&](const std::vector<std::vector<T>>& fs) {
        std::vector<T> p{T(1)};
        for (const auto& f : fs) p = pmul(p, f);
        if (p.size() != 9) return;
        out.push_back({p[7], p[6], p[5], p[4], p[3], p[2], p[1], p[0]});
    };
    auto linF = [&](T l) { return std::vector<T>{l, T(1)}; };
    auto quF = [&](const std::pair<T, T>& pq) { return std::vector<T>{pq.second, pq.first, T(1)}; };
    auto cuF = [&](const std::array<T, 3>& c) { return std::vector<T>{c[2], c[1], c[0], T(1)}; };
    auto qaF = [&](const std::array<T, 4>& q) { return std::vector<T>{q[3], q[2], q[1], q[0], T(1)}; };
    auto qiF = [&](const std::array<T, 5>& q) { return std::vector<T>{q[4], q[3], q[2], q[1], q[0], T(1)}; };
    auto sxF = [&](const std::array<T, 6>& s) { return std::vector<T>{s[5], s[4], s[3], s[2], s[1], s[0], T(1)}; };
    auto spF = [&](const std::array<T, 7>& s) { return std::vector<T>{s[6], s[5], s[4], s[3], s[2], s[1], s[0], T(1)}; };
    // casos mortos: septico x linear, sextico x quadratico,
    // sextico x 2 lineares, quintico x cubico, quintico x
    // quadratico x linear, quintico x 3 lineares, quartico x
    // quartico, quartico x cubico x linear, quartico x quadratico
    // x 2 lineares, quartico x 4 lineares, cubico x cubico x
    // quadratico, cubico x cubico x 2 lineares, cubico x quadratico
    // x 3 lineares, cubico x 5 lineares.
    for (const auto& s : sp)
        for (const T& l : lin) emit({spF(s), linF(l)});
    for (const auto& s : sx)
        for (const auto& pq : qu) emit({sxF(s), quF(pq)});
    for (const auto& s : sx)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                emit({sxF(s), linF(lin[i]), linF(lin[j])});
    for (const auto& q : qi)
        for (const auto& c : cu) emit({qiF(q), cuF(c)});
    for (const auto& q : qi)
        for (const auto& pq : qu)
            for (const T& l : lin) emit({qiF(q), quF(pq), linF(l)});
    for (const auto& q : qi)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    emit({qiF(q), linF(lin[i]), linF(lin[j]), linF(lin[k])});
    for (std::size_t i = 0; i < qa.size(); ++i)
        for (std::size_t j = i + 1; j < qa.size(); ++j)
            emit({qaF(qa[i]), qaF(qa[j])});
    for (const auto& q : qa)
        for (const auto& c : cu)
            for (const T& l : lin) emit({qaF(q), cuF(c), linF(l)});
    for (const auto& q : qa)
        for (const auto& pq : qu)
            for (std::size_t i = 0; i < lin.size(); ++i)
                for (std::size_t j = i + 1; j < lin.size(); ++j)
                    emit({qaF(q), quF(pq), linF(lin[i]), linF(lin[j])});
    for (const auto& q : qa)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    for (std::size_t m = k + 1; m < lin.size(); ++m)
                        emit({qaF(q), linF(lin[i]), linF(lin[j]), linF(lin[k]), linF(lin[m])});
    for (std::size_t i = 0; i < cu.size(); ++i)
        for (std::size_t j = i + 1; j < cu.size(); ++j)
            for (const auto& pq : qu) emit({cuF(cu[i]), cuF(cu[j]), quF(pq)});
    for (std::size_t i = 0; i < cu.size(); ++i)
        for (std::size_t j = i + 1; j < cu.size(); ++j)
            for (std::size_t k = 0; k < lin.size(); ++k)
                for (std::size_t m = k + 1; m < lin.size(); ++m)
                    emit({cuF(cu[i]), cuF(cu[j]), linF(lin[k]), linF(lin[m])});
    for (const auto& c : cu)
        for (const auto& pq : qu)
            for (std::size_t i = 0; i < lin.size(); ++i)
                for (std::size_t j = i + 1; j < lin.size(); ++j)
                    for (std::size_t k = j + 1; k < lin.size(); ++k)
                        emit({cuF(c), quF(pq), linF(lin[i]), linF(lin[j]), linF(lin[k])});
    for (const auto& c : cu)
        for (std::size_t i = 0; i < lin.size(); ++i)
            for (std::size_t j = i + 1; j < lin.size(); ++j)
                for (std::size_t k = j + 1; k < lin.size(); ++k)
                    for (std::size_t m = k + 1; m < lin.size(); ++m)
                        for (std::size_t n = m + 1; n < lin.size(); ++n)
                            emit({cuF(c), linF(lin[i]), linF(lin[j]), linF(lin[k]), linF(lin[m]), linF(lin[n])});
    // particoes vivas: 2 lineares x 3 quadraticos, 4 lineares x
    // 2 quadraticos, 6 lineares x 1 quadratico, 8 lineares,
    // 4 quadraticos.
    for (std::size_t i = 0; i < qu.size(); ++i)
        for (std::size_t j = i + 1; j < qu.size(); ++j)
            for (std::size_t k = j + 1; k < qu.size(); ++k)
                for (std::size_t m = k + 1; m < qu.size(); ++m)
                    emit({quF(qu[i]), quF(qu[j]), quF(qu[k]), quF(qu[m])});
    for (std::size_t i = 0; i < qu.size(); ++i)
        for (std::size_t j = i + 1; j < qu.size(); ++j)
            for (std::size_t k = j + 1; k < qu.size(); ++k)
                for (std::size_t a = 0; a < lin.size(); ++a)
                    for (std::size_t b = a + 1; b < lin.size(); ++b)
                        emit({quF(qu[i]), quF(qu[j]), quF(qu[k]), linF(lin[a]), linF(lin[b])});
    for (std::size_t i = 0; i < qu.size(); ++i)
        for (std::size_t j = i + 1; j < qu.size(); ++j)
            for (std::size_t a = 0; a < lin.size(); ++a)
                for (std::size_t b = a + 1; b < lin.size(); ++b)
                    for (std::size_t c = b + 1; c < lin.size(); ++c)
                        for (std::size_t d = c + 1; d < lin.size(); ++d)
                            emit({quF(qu[i]), quF(qu[j]), linF(lin[a]), linF(lin[b]), linF(lin[c]), linF(lin[d])});
    for (const auto& pq : qu)
        for (std::size_t a = 0; a < lin.size(); ++a)
            for (std::size_t b = a + 1; b < lin.size(); ++b)
                for (std::size_t c = b + 1; c < lin.size(); ++c)
                    for (std::size_t d = c + 1; d < lin.size(); ++d)
                        for (std::size_t e = d + 1; e < lin.size(); ++e)
                            for (std::size_t f = e + 1; f < lin.size(); ++f)
                                emit({quF(pq), linF(lin[a]), linF(lin[b]), linF(lin[c]), linF(lin[d]), linF(lin[e]), linF(lin[f])});
    for (std::size_t a = 0; a < lin.size(); ++a)
        for (std::size_t b = a + 1; b < lin.size(); ++b)
            for (std::size_t c = b + 1; c < lin.size(); ++c)
                for (std::size_t d = c + 1; d < lin.size(); ++d)
                    for (std::size_t e = d + 1; e < lin.size(); ++e)
                        for (std::size_t f = e + 1; f < lin.size(); ++f)
                            for (std::size_t g = f + 1; g < lin.size(); ++g)
                                for (std::size_t h = g + 1; h < lin.size(); ++h)
                                    emit({linF(lin[a]), linF(lin[b]), linF(lin[c]), linF(lin[d]), linF(lin[e]), linF(lin[f]), linF(lin[g]), linF(lin[h])});
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 8>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            const T sc = std::max(T(1), std::max(std::abs(u.back()[0]),
                                 std::max(std::abs(u.back()[1]),
                                 std::max(std::abs(u.back()[2]),
                                 std::max(std::abs(u.back()[3]),
                                 std::max(std::abs(u.back()[4]),
                                 std::max(std::abs(u.back()[5]),
                                 std::max(std::abs(u.back()[6]), std::abs(u.back()[7])))))))));
            if (std::abs(pr[0] - u.back()[0]) <= tol * sc &&
                std::abs(pr[1] - u.back()[1]) <= tol * sc &&
                std::abs(pr[2] - u.back()[2]) <= tol * sc &&
                std::abs(pr[3] - u.back()[3]) <= tol * sc &&
                std::abs(pr[4] - u.back()[4]) <= tol * sc &&
                std::abs(pr[5] - u.back()[5]) <= tol * sc &&
                std::abs(pr[6] - u.back()[6]) <= tol * sc &&
                std::abs(pr[7] - u.back()[7]) <= tol * sc) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
// Um fator octico monico em x de R, ou false. Usa as 10 primeiras
// sondas boas: b(y) linear por 2 pontos (confere no 3o..10o), c(y)
// quadratico por 3 pontos (confere no 4o..10o), d(y) cubico por 4
// pontos (confere no 5o..10o), e(y) quartico por 5 pontos (confere
// no 6o..10o), f(y) quintico por 6 pontos (confere no 7o..10o),
// g(y) sextico por 7 pontos (confere no 8o..10o), h(y) septico
// por 8 pontos (confere no 9o e 10o), i(y) octico por 9 pontos
// (confere no 10o); o candidato e confirmado por divisao exata de R.
template <typename T> inline bool Engine::octicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                     std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 8 || tot > 16 || degX < 8) return false;
    const T yv[14] = {T(0), T(1), T(-1), T(2), T(-2), T(3), T(-3), T(0.5),
                      T(-0.5), T(1.5), T(2.5), T(4), T(-4), T(0.25)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 8>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 8>> cc;
        if (!octicCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 10) break;
    }
    if (ys.size() < 10) return false;
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3], y4 = ys[4], y5 = ys[5], y6 = ys[6], y7 = ys[7], y8 = ys[8], y9 = ys[9];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (parte 40) Tolerancia relativa a escala de R: os coeficientes
    // pequenos do candidato (b..g ~ 0 de x^n+y^n+c) carregam ruido
    // ~1e-11 * escala vindo das raizes DK na sonda de raizes quase
    // coincidentes (y0=-1, gap ~2e-7), amplificado ~15-200x pela
    // interpolacao — acima do 1e-6 absoluto antigo, que podava a
    // cadeia verdadeira. 1e-9 * scR cobre o ruido com margem e fica
    // muito abaixo do gap (>= 1) entre candidatos distintos; a
    // divisao exata (1e-9 * scR no resto) continua sendo o portao.
    // (parte 63) Teto 5 no termo 1e-9*scR: num produto scR ~ C^2
    // (1e16 p/ C=1e8) e o termo virava 1e7, acima da escala dos
    // candidatos (~3e6) — os portoes da cadeia passavam tudo e a
    // busca aninhada explodia (quintic 15^7 no produto 7x6, hang
    // >40 s). O teto 5e-2 da parte 59 nao serve aqui: o ruido DK
    // nas sondas de raizes quase coincidentes desvia a cadeia
    // verdadeira em ~0,5 (C=1e8) e o 5e-2 a podava (sextic/septic
    // false); com 5 o caso fecha e a poda segue forte (gaps entre
    // candidatos distintos >> 5).
    auto tolOf = [&](T a, T b) { return std::max(T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), std::min(T(1e-9) * scR, T(5))); };
    auto evalPoly = [](const std::vector<T>& cf, T y) {
        T v = T(0);
        for (std::size_t i = cf.size(); i-- > 0;) v = v * y + cf[i];
        return v;
    };
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1[0] - c0[0]) / (y1 - y0);
                const T b2 = c0[0] + slope * (y2 - y0);
                if (std::abs(b2 - c2[0]) > tolOf(c0[0], c2[0])) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0[1], c1[1], c2[1]});
                if (cc.size() > 3) continue;
                const T b3 = c0[0] + slope * (y3 - y0);
                const T c3v = evalPoly(cc, y3);
                for (const auto& c3 : cands[3]) {
                    if (std::abs(c3[0] - b3) > tolOf(c3[0], b3)) continue;
                    if (std::abs(c3[1] - c3v) > tolOf(c3[1], c3v)) continue;
                    const std::vector<T> dc = interpNewtonT<T>({y0, y1, y2, y3}, {c0[2], c1[2], c2[2], c3[2]});
                    if (dc.size() > 4) continue;
                    const T b4 = c0[0] + slope * (y4 - y0);
                    const T c4v = evalPoly(cc, y4);
                    const T d4v = evalPoly(dc, y4);
                    for (const auto& c4 : cands[4]) {
                        if (std::abs(c4[0] - b4) > tolOf(c4[0], b4)) continue;
                        if (std::abs(c4[1] - c4v) > tolOf(c4[1], c4v)) continue;
                        if (std::abs(c4[2] - d4v) > tolOf(c4[2], d4v)) continue;
                        const std::vector<T> ec = interpNewtonT<T>({y0, y1, y2, y3, y4},
                                                                    {c0[3], c1[3], c2[3], c3[3], c4[3]});
                        if (ec.size() > 5) continue;
                        const T b5 = c0[0] + slope * (y5 - y0);
                        const T c5v = evalPoly(cc, y5);
                        const T d5v = evalPoly(dc, y5);
                        const T e5v = evalPoly(ec, y5);
                        for (const auto& c5 : cands[5]) {
                            if (std::abs(c5[0] - b5) > tolOf(c5[0], b5)) continue;
                            if (std::abs(c5[1] - c5v) > tolOf(c5[1], c5v)) continue;
                            if (std::abs(c5[2] - d5v) > tolOf(c5[2], d5v)) continue;
                            if (std::abs(c5[3] - e5v) > tolOf(c5[3], e5v)) continue;
                            const std::vector<T> fc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5},
                                                                        {c0[4], c1[4], c2[4], c3[4], c4[4], c5[4]});
                            if (fc.size() > 6) continue;
                            const T b6 = c0[0] + slope * (y6 - y0);
                            const T c6v = evalPoly(cc, y6);
                            const T d6v = evalPoly(dc, y6);
                            const T e6v = evalPoly(ec, y6);
                            const T f6v = evalPoly(fc, y6);
                            for (const auto& c6 : cands[6]) {
                                if (std::abs(c6[0] - b6) > tolOf(c6[0], b6)) continue;
                                if (std::abs(c6[1] - c6v) > tolOf(c6[1], c6v)) continue;
                                if (std::abs(c6[2] - d6v) > tolOf(c6[2], d6v)) continue;
                                if (std::abs(c6[3] - e6v) > tolOf(c6[3], e6v)) continue;
                                if (std::abs(c6[4] - f6v) > tolOf(c6[4], f6v)) continue;
                                const std::vector<T> gc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6},
                                                                            {c0[5], c1[5], c2[5], c3[5], c4[5], c5[5], c6[5]});
                                if (gc.size() > 7) continue;
                                const T b7 = c0[0] + slope * (y7 - y0);
                                const T c7v = evalPoly(cc, y7);
                                const T d7v = evalPoly(dc, y7);
                                const T e7v = evalPoly(ec, y7);
                                const T f7v = evalPoly(fc, y7);
                                const T g7v = evalPoly(gc, y7);
                                for (const auto& c7 : cands[7]) {
                                    if (std::abs(c7[0] - b7) > tolOf(c7[0], b7)) continue;
                                    if (std::abs(c7[1] - c7v) > tolOf(c7[1], c7v)) continue;
                                    if (std::abs(c7[2] - d7v) > tolOf(c7[2], d7v)) continue;
                                    if (std::abs(c7[3] - e7v) > tolOf(c7[3], e7v)) continue;
                                    if (std::abs(c7[4] - f7v) > tolOf(c7[4], f7v)) continue;
                                    if (std::abs(c7[5] - g7v) > tolOf(c7[5], g7v)) continue;
                                    const std::vector<T> hc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7},
                                                                                {c0[6], c1[6], c2[6], c3[6], c4[6], c5[6], c6[6], c7[6]});
                                    if (hc.size() > 8) continue;
                                    const T b8 = c0[0] + slope * (y8 - y0);
                                    const T c8v = evalPoly(cc, y8);
                                    const T d8v = evalPoly(dc, y8);
                                    const T e8v = evalPoly(ec, y8);
                                    const T f8v = evalPoly(fc, y8);
                                    const T g8v = evalPoly(gc, y8);
                                    const T h8v = evalPoly(hc, y8);
                                    for (const auto& c8 : cands[8]) {
                                        if (std::abs(c8[0] - b8) > tolOf(c8[0], b8)) continue;
                                        if (std::abs(c8[1] - c8v) > tolOf(c8[1], c8v)) continue;
                                        if (std::abs(c8[2] - d8v) > tolOf(c8[2], d8v)) continue;
                                        if (std::abs(c8[3] - e8v) > tolOf(c8[3], e8v)) continue;
                                        if (std::abs(c8[4] - f8v) > tolOf(c8[4], f8v)) continue;
                                        if (std::abs(c8[5] - g8v) > tolOf(c8[5], g8v)) continue;
                                        if (std::abs(c8[6] - h8v) > tolOf(c8[6], h8v)) continue;
                                        const std::vector<T> ic = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7, y8},
                                                                                    {c0[7], c1[7], c2[7], c3[7], c4[7], c5[7], c6[7], c7[7], c8[7]});
                                        if (ic.size() > 9) continue;
                                        const T b9 = c0[0] + slope * (y9 - y0);
                                        const T c9v = evalPoly(cc, y9);
                                        const T d9v = evalPoly(dc, y9);
                                        const T e9v = evalPoly(ec, y9);
                                        const T f9v = evalPoly(fc, y9);
                                        const T g9v = evalPoly(gc, y9);
                                        const T h9v = evalPoly(hc, y9);
                                        const T i9v = evalPoly(ic, y9);
                                        bool match = false;
                                        for (const auto& c9 : cands[9]) {
                                            if (std::abs(c9[0] - b9) > tolOf(c9[0], b9)) continue;
                                            if (std::abs(c9[1] - c9v) > tolOf(c9[1], c9v)) continue;
                                            if (std::abs(c9[2] - d9v) > tolOf(c9[2], d9v)) continue;
                                            if (std::abs(c9[3] - e9v) > tolOf(c9[3], e9v)) continue;
                                            if (std::abs(c9[4] - f9v) > tolOf(c9[4], f9v)) continue;
                                            if (std::abs(c9[5] - g9v) > tolOf(c9[5], g9v)) continue;
                                            if (std::abs(c9[6] - h9v) > tolOf(c9[6], h9v)) continue;
                                            if (std::abs(c9[7] - i9v) > tolOf(c9[7], i9v)) continue;
                                            match = true; break;
                                        }
                                        if (!match) continue;
                                        std::vector<std::vector<T>> q(9, std::vector<T>(9, T(0)));
                                        q[8][0] = T(1);
                                        q[7][0] = c0[0] - slope * y0;  // b(0)
                                        q[7][1] = slope;               // b(y) = b0 + slope*y
                                        if (!cc.empty()) q[6][0] = cc[0];
                                        if (cc.size() > 1) q[6][1] = cc[1];
                                        if (cc.size() > 2) q[6][2] = cc[2];
                                        if (!dc.empty()) q[5][0] = dc[0];
                                        if (dc.size() > 1) q[5][1] = dc[1];
                                        if (dc.size() > 2) q[5][2] = dc[2];
                                        if (dc.size() > 3) q[5][3] = dc[3];
                                        if (!ec.empty()) q[4][0] = ec[0];
                                        if (ec.size() > 1) q[4][1] = ec[1];
                                        if (ec.size() > 2) q[4][2] = ec[2];
                                        if (ec.size() > 3) q[4][3] = ec[3];
                                        if (ec.size() > 4) q[4][4] = ec[4];
                                        if (!fc.empty()) q[3][0] = fc[0];
                                        if (fc.size() > 1) q[3][1] = fc[1];
                                        if (fc.size() > 2) q[3][2] = fc[2];
                                        if (fc.size() > 3) q[3][3] = fc[3];
                                        if (fc.size() > 4) q[3][4] = fc[4];
                                        if (fc.size() > 5) q[3][5] = fc[5];
                                        if (!gc.empty()) q[2][0] = gc[0];
                                        if (gc.size() > 1) q[2][1] = gc[1];
                                        if (gc.size() > 2) q[2][2] = gc[2];
                                        if (gc.size() > 3) q[2][3] = gc[3];
                                        if (gc.size() > 4) q[2][4] = gc[4];
                                        if (gc.size() > 5) q[2][5] = gc[5];
                                        if (gc.size() > 6) q[2][6] = gc[6];
                                        if (!hc.empty()) q[1][0] = hc[0];
                                        if (hc.size() > 1) q[1][1] = hc[1];
                                        if (hc.size() > 2) q[1][2] = hc[2];
                                        if (hc.size() > 3) q[1][3] = hc[3];
                                        if (hc.size() > 4) q[1][4] = hc[4];
                                        if (hc.size() > 5) q[1][5] = hc[5];
                                        if (hc.size() > 6) q[1][6] = hc[6];
                                        if (hc.size() > 7) q[1][7] = hc[7];
                                        if (!ic.empty()) q[0][0] = ic[0];
                                        if (ic.size() > 1) q[0][1] = ic[1];
                                        if (ic.size() > 2) q[0][2] = ic[2];
                                        if (ic.size() > 3) q[0][3] = ic[3];
                                        if (ic.size() > 4) q[0][4] = ic[4];
                                        if (ic.size() > 5) q[0][5] = ic[5];
                                        if (ic.size() > 6) q[0][6] = ic[6];
                                        if (ic.size() > 7) q[0][7] = ic[7];
                                        if (ic.size() > 8) q[0][8] = ic[8];
                                        {   // zera o ruido da interpolacao (~1e-16): um
                                            // coeficiente espurio de 1e-16 em x^8 mudaria o
                                            // grau de Q e quebraria a divisao exata.
                                            T mx = T(0);
                                            for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                                            const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (parte 66) teto 0,5: sem ele, mx >= 1e12 => tol >= 1 e o 1 monico (e qualquer coef. genuino <= tol) era zerado
                                            for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                                        }
                                        ptrim2T<T>(q);
                                        std::vector<std::vector<T>> Qq, Rr;
                                        if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                                        if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;  // (parte 67) teto em escala: ver septic (parte 65)
                                        if (Qq.empty()) continue;
                                        Q = std::move(q);
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
    return false;
}
// Um fator octico de R, monico em x ou em y (via transposicao).
template <typename T> inline bool Engine::octicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                    std::vector<std::vector<T>>& Q) {
    if (octicFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!octicFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Fatora um polinomio em x, y com fatores octicos (parte 27):
// extrai os octicos um a um (com multiplicidade), desdobrando um
// octico redutivel em seus fatores (septico x linear, sextico x
// quadratico, quintico x cubico, quartico x quartico, ou
// lineares/quadraticos) para nao contar L*Q ou Q1*Q2 como um so
// fator; o resto segue o mesmo tratamento do factorSeptic2T
// (univariado / linear / quadratico / cubico / quartico / quintico
// / sextico / septico / grau <= 3 como um unico fator irredutivel;
// grau >= 4 sem fatoracao devolve false). Devolve o escalar lc e
// os fatores.
template <typename T> inline bool Engine::factorOctic2T(const std::vector<std::vector<T>>& c,
                                                T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (parte 62) Cap absoluto no portao do split: com C grande o
        // portao relativo tolRel*pnorm(A) aceita resto estrutural O(1)
        // (o termo y^n, que a fatia y=0 nao ve) — resto espurio 1,0
        // contra genuino <= 0,052 (parte 61). Nas funcoes de grau menor
        // o cap vale tambem no sem-split: a cauda do decic/undecic
        // chama factorQuad2T(R) e o divExact sem-split aceita o mesmo
        // resto estrutural (decic C=1e10 seguia 5). No nonic/decic/
        // undecic o sem-split segue 1e-9*pnorm (parte 44: resto 1,007).
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        // (parte 64) Cap em escala, nao absoluto: o resto genuino do divExact
        // sem-split e ruido DK/interpolacao ~2e-16*pnorm(A) (medido: 2 em C=1e8,
        // 128 em C=1e9, 16384 em C=1e10 no produto 7x6, pnorm(A)=C^2) — o cap 0,5
        // absoluto rejeitava o fator certo quando 1e-16*C^2 > 0,5. O piso 0,5
        // segue valendo enquanto 1e-13*pnorm(A) < 0,5, i.e. pnorm(A) < 5e12:
        // o resto espurio estrutural (termo y^n, pnorm 1,0, parte 61/62) segue
        // rejeitado nas somas ate C=5e12 — muito alem de onde as cadeias chegam
        // (C=1e12 ja erra) — e num produto o resto espurio e O(C), aceito so se
        // C > 1e13. Coeficiente 1e-13: ~500x acima do ruido genuino medido.
        tolDiv = std::min(tolDiv, std::max(T(0.5), T(1e-13) * std::max(T(1), pnorm2T<T>(A))));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!octicFactorOnce2T<T>(R, Q)) break;
        // Q redutivel? Desdobra em seus fatores (senao a contagem
        // sai errada: L*Q ou Q1*Q2 contaria como um so fator).
        using SplitFn = bool (*)(const std::vector<std::vector<T>>&, T&,
                                std::vector<std::vector<std::vector<T>>>&);
        const SplitFn splits[7] = {&factorLin2T<T>, &factorQuad2T<T>, &factorCubic2T<T>, &factorQuartic2T<T>, &factorQuintic2T<T>, &factorSextic2T<T>, &factorSeptic2T<T>};
        bool split = false;
        for (SplitFn sf : splits) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (!sf(Q, qlc, qfac) || qfac.size() < 2) continue;
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, T(5e-10))) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
                break;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorCubic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuartic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuintic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSextic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSeptic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// Candidatos a fator nonico monico em x de P(x, y0), como os
// coeficientes {b, c, d, e, f, g, h, i, j} de x^8..x^0 (parte 29):
// em y = y0, Q(x, y0) e um fator nonico monico de P(x, y0), e o
// factorPolyT devolve os fatores irredutiveis de P(x, y0) — cada
// candidato e um produto de um subconjunto deles cuja soma dos
// graus e 9. Sao exatamente as 30 particoes de 9 (9; 8+1; 7+2,
// 7+1+1; 6+3, 6+2+1, 6+1+1+1; 5+4, 5+3+1, 5+2+2, 5+2+1+1,
// 5+1+1+1+1; 4+4+1, 4+3+2, 4+3+1+1, 4+2+2+1, 4+2+1+1+1,
// 4+1+1+1+1+1; 3+3+3, 3+3+2+1, 3+3+1+1+1, 3+2+2+2, 3+2+2+1+1,
// 3+2+1+1+1+1, 3+1+1+1+1+1+1; 2+2+2+2+1, 2+2+2+1+1+1,
// 2+2+1+1+1+1+1, 2+1+1+1+1+1+1+1, 1x9) que os caminhos de grau
// menor enumeram a mao (quartico..octico); aqui a enumeracao e
// generica por DFS com poda (fatores ordenados por grau crescente;
// soma > 9 nao prossegue), porque 30 lacos aninhados a mao seriam
// propensos a erro de digitacao. As particoes vivas (so lineares e
// quadraticos) sao 9 lineares, 7 lineares x 1 quadratico, 5
// lineares x 2 quadraticos, 3 lineares x 3 quadraticos e 1 linear
// x 4 quadraticos; as demais sao os casos mortos (fator irredutivel
// de grau >= 3 no subconjunto).
template <typename T> inline bool Engine::nonicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                 std::vector<std::array<T, 9>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<std::vector<T>> fs;  // fatores irredutiveis monicos
    for (const auto& f : fac) {
        if (f.size() < 2 || f.size() > 10) return false;
        const T s = f.back();
        if (s == T(0)) return false;
        std::vector<T> g(f.size());
        for (std::size_t i = 0; i < f.size(); ++i) g[i] = f[i] / s;
        fs.push_back(std::move(g));
    }
    std::sort(fs.begin(), fs.end(), [](const std::vector<T>& a, const std::vector<T>& b) {
        if (a.size() != b.size()) return a.size() < b.size();
        return a < b;
    });
    auto emit = [&](const std::vector<std::vector<T>>& part) {
        std::vector<T> p{T(1)};
        for (const auto& f : part) p = pmul(p, f);
        if (p.size() != 10) return;
        out.push_back({p[8], p[7], p[6], p[5], p[4], p[3], p[2], p[1], p[0]});
    };
    std::vector<std::vector<T>> cur;
    auto dfs = [&](auto&& self, std::size_t idx, int sum) -> void {
        if (sum == 9) { emit(cur); return; }
        for (std::size_t i = idx; i < fs.size(); ++i) {
            const int d = static_cast<int>(fs[i].size()) - 1;
            if (sum + d > 9) break;  // graus crescentes: o resto so piora
            cur.push_back(fs[i]);
            self(self, i + 1, sum + d);
            cur.pop_back();
        }
    };
    dfs(dfs, 0, 0);
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 9>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            T sc = T(1);
            for (const T& v : u.back()) sc = std::max(sc, std::abs(v));
            bool dup = true;
            for (std::size_t k = 0; k < 9; ++k)
                if (std::abs(pr[k] - u.back()[k]) > tol * sc) { dup = false; break; }
            if (dup) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
template <typename T> inline bool Engine::decicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                 std::vector<std::array<T, 10>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<std::vector<T>> fs;  // fatores irredutiveis monicos
    for (const auto& f : fac) {
        if (f.size() < 2 || f.size() > 11) return false;
        const T s = f.back();
        if (s == T(0)) return false;
        std::vector<T> g(f.size());
        for (std::size_t i = 0; i < f.size(); ++i) g[i] = f[i] / s;
        fs.push_back(std::move(g));
    }
    std::sort(fs.begin(), fs.end(), [](const std::vector<T>& a, const std::vector<T>& b) {
        if (a.size() != b.size()) return a.size() < b.size();
        return a < b;
    });
    auto emit = [&](const std::vector<std::vector<T>>& part) {
        std::vector<T> p{T(1)};
        for (const auto& f : part) p = pmul(p, f);
        if (p.size() != 11) return;
        out.push_back({p[9], p[8], p[7], p[6], p[5], p[4], p[3], p[2], p[1], p[0]});
    };
    std::vector<std::vector<T>> cur;
    auto dfs = [&](auto&& self, std::size_t idx, int sum) -> void {
        if (sum == 10) { emit(cur); return; }
        for (std::size_t i = idx; i < fs.size(); ++i) {
            const int d = static_cast<int>(fs[i].size()) - 1;
            if (sum + d > 10) break;  // graus crescentes: o resto so piora
            cur.push_back(fs[i]);
            self(self, i + 1, sum + d);
            cur.pop_back();
        }
    };
    dfs(dfs, 0, 0);
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 10>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            T sc = T(1);
            for (const T& v : u.back()) sc = std::max(sc, std::abs(v));
            bool dup = true;
            for (std::size_t k = 0; k < 10; ++k)
                if (std::abs(pr[k] - u.back()[k]) > tol * sc) { dup = false; break; }
            if (dup) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
template <typename T> inline bool Engine::undecicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                 std::vector<std::array<T, 11>>& out) {
    out.clear();
    std::vector<T> px = evalY2T<T>(R, y0);
    if (static_cast<int>(px.size()) - 1 != degX) return false;
    T lc;
    std::vector<std::vector<T>> fac;
    if (!factorPolyT<T>(px, lc, fac)) return false;
    std::vector<std::vector<T>> fs;  // fatores irredutiveis monicos
    for (const auto& f : fac) {
        if (f.size() < 2 || f.size() > 12) return false;
        const T s = f.back();
        if (s == T(0)) return false;
        std::vector<T> g(f.size());
        for (std::size_t i = 0; i < f.size(); ++i) g[i] = f[i] / s;
        fs.push_back(std::move(g));
    }
    std::sort(fs.begin(), fs.end(), [](const std::vector<T>& a, const std::vector<T>& b) {
        if (a.size() != b.size()) return a.size() < b.size();
        return a < b;
    });
    auto emit = [&](const std::vector<std::vector<T>>& part) {
        std::vector<T> p{T(1)};
        for (const auto& f : part) p = pmul(p, f);
        if (p.size() != 12) return;
        out.push_back({p[10], p[9], p[8], p[7], p[6], p[5], p[4], p[3], p[2], p[1], p[0]});
    };
    std::vector<std::vector<T>> cur;
    auto dfs = [&](auto&& self, std::size_t idx, int sum) -> void {
        if (sum == 11) { emit(cur); return; }
        for (std::size_t i = idx; i < fs.size(); ++i) {
            const int d = static_cast<int>(fs[i].size()) - 1;
            if (sum + d > 11) break;  // graus crescentes: o resto so piora
            cur.push_back(fs[i]);
            self(self, i + 1, sum + d);
            cur.pop_back();
        }
    };
    dfs(dfs, 0, 0);
    std::sort(out.begin(), out.end());
    std::vector<std::array<T, 11>> u;
    const T tol = T(1e-7);
    for (const auto& pr : out) {
        if (!u.empty()) {
            T sc = T(1);
            for (const T& v : u.back()) sc = std::max(sc, std::abs(v));
            bool dup = true;
            for (std::size_t k = 0; k < 11; ++k)
                if (std::abs(pr[k] - u.back()[k]) > tol * sc) { dup = false; break; }
            if (dup) continue;
        }
        u.push_back(pr);
    }
    out = std::move(u);
    return !out.empty();
}
// Um fator nonico monico em x de R, ou false. Usa as 11 primeiras
// sondas boas: b(y) linear por 2 pontos (confere no 3o..11o), c(y)
// quadratico por 3 pontos (confere no 4o..11o), d(y) cubico por 4
// pontos (confere no 5o..11o), e(y) quartico por 5 pontos (confere
// no 6o..11o), f(y) quintico por 6 pontos (confere no 7o..11o),
// g(y) sextico por 7 pontos (confere no 8o..11o), h(y) septico
// por 8 pontos (confere no 9o..11o), i(y) octico por 9 pontos
// (confere no 10o e 11o), j(y) nonico por 10 pontos (confere no
// 11o); o candidato e confirmado por divisao exata de R. Guarda
// de grau total 18 (mesmo teto por variavel do polyCoef3T): um
// nonico com um septico cabe (9+7) e dois nonicos cabem (9+9)
// desde a parte 30 (teto 16->18 do polyCoef3T; 18->20 na parte 49).
template <typename T> inline bool Engine::nonicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                     std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 9 || tot > 20 || degX < 9) return false;
    // Sondas pequenas primeiro (|y| <= 2.5): em |y| >= 3 os dois
    // circulos de raizes de (x^9+A)(x^9+B) ficam tao proximos que o
    // Durand-Kerner os colapsa num circulo medio (em y=3 o
    // factorPolyT falha; em y=+-4 os dois fatores saem identicos) e
    // a cadeia nao fecha — so o caminho nonico usa 11 sondas e
    // alcanca y=+-4, por isso so ele muda de lista (parte 30).
    const T yv[17] = {T(0), T(1), T(-1), T(2), T(-2), T(0.5), T(-0.5),
                      T(1.5), T(-1.5), T(2.5), T(-2.5), T(0.25), T(-0.25),
                      T(3), T(-3), T(4), T(-4)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 9>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 9>> cc;
        if (!nonicCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 11) break;
    }
    if (ys.size() < 11) return false;
    // (parte 51) Escala por indice para o tolOf: maior |coeficiente|
    // entre todos os candidatos de todas as sondas, por indice.
    std::vector<T> scIdx(9, T(0));
    for (const auto& cl : cands) for (const auto& cc : cl)
        for (int m = 0; m < 9; ++m) scIdx[static_cast<std::size_t>(m)] = std::max(scIdx[static_cast<std::size_t>(m)], std::abs(cc[static_cast<std::size_t>(m)]));
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3], y4 = ys[4], y5 = ys[5], y6 = ys[6], y7 = ys[7], y8 = ys[8], y9 = ys[9], y10 = ys[10];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (parte 40) Tolerancia relativa a escala de R: os coeficientes
    // pequenos do candidato (b..g ~ 0 de x^n+y^n+c) carregam ruido
    // ~1e-11 * escala vindo das raizes DK na sonda de raizes quase
    // coincidentes (y0=-1, gap ~2e-7), amplificado ~15-200x pela
    // interpolacao — acima do 1e-6 absoluto antigo, que podava a
    // cadeia verdadeira. 1e-9 * scR cobre o ruido com margem e fica
    // muito abaixo do gap (>= 1) entre candidatos distintos; a
    // divisao exata (1e-9 * scR no resto) continua sendo o portao.
    // (parte 51) Tolerancia por indice: 1e-9*scR explode quando
    // pnorm(R) carrega C^2 (ex.: C=1048577 -> scR~1e12 -> tol~1100,
    // acima de qualquer variacao dos coeficientes entre sondas) e a
    // cadeia perde toda a poda (arvore 126^11, nunca termina). A escala
    // certa do ruido de cada coeficiente e a magnitude dos proprios
    // candidatos naquele indice (scIdx), nao a norma do produto R.
    // (parte 59) Termo hibrido 1e-9*scR capado em 5e-2, mesmo padrao da
    // parte 284 no decic: o ruido de interpolacao no coeficiente de
    // x (indice 7, valor verdadeiro 0) cresce com C — em C=1,1e8 a
    // predicao de Newton em 9 pontos erra 1,34e-6 contra o piso 1e-6
    // (em C=8e7 erra 8,2e-7 e passa por um fio) e a cadeia verdadeira
    // e podada no nivel 9. O termo capado cobre o ruido (~1e-16*C*100)
    // e o cap preserva a poda (gap >= 1 entre candidatos distintos);
    // a divisao exata (1e-9*scR) continua sendo o portao final.
    auto tolOf = [&](T a, T b, int m) { return std::max({T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), T(1e-7) * scIdx[static_cast<std::size_t>(m)], std::min(T(1e-9) * scR, T(5e-2))}); };
    auto evalPoly = [](const std::vector<T>& cf, T y) {
        T v = T(0);
        for (std::size_t i = cf.size(); i-- > 0;) v = v * y + cf[i];
        return v;
    };
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1[0] - c0[0]) / (y1 - y0);
                const T b2 = c0[0] + slope * (y2 - y0);
                if (std::abs(b2 - c2[0]) > tolOf(c0[0], c2[0], 0)) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0[1], c1[1], c2[1]});
                if (cc.size() > 3) continue;
                const T b3 = c0[0] + slope * (y3 - y0);
                const T c3v = evalPoly(cc, y3);
                for (const auto& c3 : cands[3]) {
                    if (std::abs(c3[0] - b3) > tolOf(c3[0], b3, 0)) continue;
                    if (std::abs(c3[1] - c3v) > tolOf(c3[1], c3v, 1)) continue;
                    const std::vector<T> dc = interpNewtonT<T>({y0, y1, y2, y3}, {c0[2], c1[2], c2[2], c3[2]});
                    if (dc.size() > 4) continue;
                    const T b4 = c0[0] + slope * (y4 - y0);
                    const T c4v = evalPoly(cc, y4);
                    const T d4v = evalPoly(dc, y4);
                    for (const auto& c4 : cands[4]) {
                        if (std::abs(c4[0] - b4) > tolOf(c4[0], b4, 0)) continue;
                        if (std::abs(c4[1] - c4v) > tolOf(c4[1], c4v, 1)) continue;
                        if (std::abs(c4[2] - d4v) > tolOf(c4[2], d4v, 2)) continue;
                        const std::vector<T> ec = interpNewtonT<T>({y0, y1, y2, y3, y4},
                                                                    {c0[3], c1[3], c2[3], c3[3], c4[3]});
                        if (ec.size() > 5) continue;
                        const T b5 = c0[0] + slope * (y5 - y0);
                        const T c5v = evalPoly(cc, y5);
                        const T d5v = evalPoly(dc, y5);
                        const T e5v = evalPoly(ec, y5);
                        for (const auto& c5 : cands[5]) {
                            if (std::abs(c5[0] - b5) > tolOf(c5[0], b5, 0)) continue;
                            if (std::abs(c5[1] - c5v) > tolOf(c5[1], c5v, 1)) continue;
                            if (std::abs(c5[2] - d5v) > tolOf(c5[2], d5v, 2)) continue;
                            if (std::abs(c5[3] - e5v) > tolOf(c5[3], e5v, 3)) continue;
                            const std::vector<T> fc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5},
                                                                        {c0[4], c1[4], c2[4], c3[4], c4[4], c5[4]});
                            if (fc.size() > 6) continue;
                            const T b6 = c0[0] + slope * (y6 - y0);
                            const T c6v = evalPoly(cc, y6);
                            const T d6v = evalPoly(dc, y6);
                            const T e6v = evalPoly(ec, y6);
                            const T f6v = evalPoly(fc, y6);
                            for (const auto& c6 : cands[6]) {
                                if (std::abs(c6[0] - b6) > tolOf(c6[0], b6, 0)) continue;
                                if (std::abs(c6[1] - c6v) > tolOf(c6[1], c6v, 1)) continue;
                                if (std::abs(c6[2] - d6v) > tolOf(c6[2], d6v, 2)) continue;
                                if (std::abs(c6[3] - e6v) > tolOf(c6[3], e6v, 3)) continue;
                                if (std::abs(c6[4] - f6v) > tolOf(c6[4], f6v, 4)) continue;
                                const std::vector<T> gc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6},
                                                                            {c0[5], c1[5], c2[5], c3[5], c4[5], c5[5], c6[5]});
                                if (gc.size() > 7) continue;
                                const T b7 = c0[0] + slope * (y7 - y0);
                                const T c7v = evalPoly(cc, y7);
                                const T d7v = evalPoly(dc, y7);
                                const T e7v = evalPoly(ec, y7);
                                const T f7v = evalPoly(fc, y7);
                                const T g7v = evalPoly(gc, y7);
                                for (const auto& c7 : cands[7]) {
                                    if (std::abs(c7[0] - b7) > tolOf(c7[0], b7, 0)) continue;
                                    if (std::abs(c7[1] - c7v) > tolOf(c7[1], c7v, 1)) continue;
                                    if (std::abs(c7[2] - d7v) > tolOf(c7[2], d7v, 2)) continue;
                                    if (std::abs(c7[3] - e7v) > tolOf(c7[3], e7v, 3)) continue;
                                    if (std::abs(c7[4] - f7v) > tolOf(c7[4], f7v, 4)) continue;
                                    if (std::abs(c7[5] - g7v) > tolOf(c7[5], g7v, 5)) continue;
                                    const std::vector<T> hc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7},
                                                                                {c0[6], c1[6], c2[6], c3[6], c4[6], c5[6], c6[6], c7[6]});
                                    if (hc.size() > 8) continue;
                                    const T b8 = c0[0] + slope * (y8 - y0);
                                    const T c8v = evalPoly(cc, y8);
                                    const T d8v = evalPoly(dc, y8);
                                    const T e8v = evalPoly(ec, y8);
                                    const T f8v = evalPoly(fc, y8);
                                    const T g8v = evalPoly(gc, y8);
                                    const T h8v = evalPoly(hc, y8);
                                    for (const auto& c8 : cands[8]) {
                                        if (std::abs(c8[0] - b8) > tolOf(c8[0], b8, 0)) continue;
                                        if (std::abs(c8[1] - c8v) > tolOf(c8[1], c8v, 1)) continue;
                                        if (std::abs(c8[2] - d8v) > tolOf(c8[2], d8v, 2)) continue;
                                        if (std::abs(c8[3] - e8v) > tolOf(c8[3], e8v, 3)) continue;
                                        if (std::abs(c8[4] - f8v) > tolOf(c8[4], f8v, 4)) continue;
                                        if (std::abs(c8[5] - g8v) > tolOf(c8[5], g8v, 5)) continue;
                                        if (std::abs(c8[6] - h8v) > tolOf(c8[6], h8v, 6)) continue;
                                        const std::vector<T> ic = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7, y8},
                                                                                    {c0[7], c1[7], c2[7], c3[7], c4[7], c5[7], c6[7], c7[7], c8[7]});
                                        if (ic.size() > 9) continue;
                                        const T b9 = c0[0] + slope * (y9 - y0);
                                        const T c9v = evalPoly(cc, y9);
                                        const T d9v = evalPoly(dc, y9);
                                        const T e9v = evalPoly(ec, y9);
                                        const T f9v = evalPoly(fc, y9);
                                        const T g9v = evalPoly(gc, y9);
                                        const T h9v = evalPoly(hc, y9);
                                        const T i9v = evalPoly(ic, y9);
                                        for (const auto& c9 : cands[9]) {
                                            if (std::abs(c9[0] - b9) > tolOf(c9[0], b9, 0)) continue;
                                            if (std::abs(c9[1] - c9v) > tolOf(c9[1], c9v, 1)) continue;
                                            if (std::abs(c9[2] - d9v) > tolOf(c9[2], d9v, 2)) continue;
                                            if (std::abs(c9[3] - e9v) > tolOf(c9[3], e9v, 3)) continue;
                                            if (std::abs(c9[4] - f9v) > tolOf(c9[4], f9v, 4)) continue;
                                            if (std::abs(c9[5] - g9v) > tolOf(c9[5], g9v, 5)) continue;
                                            if (std::abs(c9[6] - h9v) > tolOf(c9[6], h9v, 6)) continue;
                                            if (std::abs(c9[7] - i9v) > tolOf(c9[7], i9v, 7)) continue;
                                            const std::vector<T> jc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7, y8, y9},
                                                                                        {c0[8], c1[8], c2[8], c3[8], c4[8], c5[8], c6[8], c7[8], c8[8], c9[8]});
                                            if (jc.size() > 10) continue;
                                            const T b10 = c0[0] + slope * (y10 - y0);
                                            const T c10v = evalPoly(cc, y10);
                                            const T d10v = evalPoly(dc, y10);
                                            const T e10v = evalPoly(ec, y10);
                                            const T f10v = evalPoly(fc, y10);
                                            const T g10v = evalPoly(gc, y10);
                                            const T h10v = evalPoly(hc, y10);
                                            const T i10v = evalPoly(ic, y10);
                                            const T j10v = evalPoly(jc, y10);
                                            bool match = false;
                                            for (const auto& c10 : cands[10]) {
                                                if (std::abs(c10[0] - b10) > tolOf(c10[0], b10, 0)) continue;
                                                if (std::abs(c10[1] - c10v) > tolOf(c10[1], c10v, 1)) continue;
                                                if (std::abs(c10[2] - d10v) > tolOf(c10[2], d10v, 2)) continue;
                                                if (std::abs(c10[3] - e10v) > tolOf(c10[3], e10v, 3)) continue;
                                                if (std::abs(c10[4] - f10v) > tolOf(c10[4], f10v, 4)) continue;
                                                if (std::abs(c10[5] - g10v) > tolOf(c10[5], g10v, 5)) continue;
                                                if (std::abs(c10[6] - h10v) > tolOf(c10[6], h10v, 6)) continue;
                                                if (std::abs(c10[7] - i10v) > tolOf(c10[7], i10v, 7)) continue;
                                                if (std::abs(c10[8] - j10v) > tolOf(c10[8], j10v, 8)) continue;
                                                match = true; break;
                                            }
                                            if (!match) continue;
                                            std::vector<std::vector<T>> q(10, std::vector<T>(10, T(0)));
                                            q[9][0] = T(1);
                                            q[8][0] = c0[0] - slope * y0;  // b(0)
                                            q[8][1] = slope;               // b(y) = b0 + slope*y
                                            if (!cc.empty()) q[7][0] = cc[0];
                                            if (cc.size() > 1) q[7][1] = cc[1];
                                            if (cc.size() > 2) q[7][2] = cc[2];
                                            if (!dc.empty()) q[6][0] = dc[0];
                                            if (dc.size() > 1) q[6][1] = dc[1];
                                            if (dc.size() > 2) q[6][2] = dc[2];
                                            if (dc.size() > 3) q[6][3] = dc[3];
                                            if (!ec.empty()) q[5][0] = ec[0];
                                            if (ec.size() > 1) q[5][1] = ec[1];
                                            if (ec.size() > 2) q[5][2] = ec[2];
                                            if (ec.size() > 3) q[5][3] = ec[3];
                                            if (ec.size() > 4) q[5][4] = ec[4];
                                            if (!fc.empty()) q[4][0] = fc[0];
                                            if (fc.size() > 1) q[4][1] = fc[1];
                                            if (fc.size() > 2) q[4][2] = fc[2];
                                            if (fc.size() > 3) q[4][3] = fc[3];
                                            if (fc.size() > 4) q[4][4] = fc[4];
                                            if (fc.size() > 5) q[4][5] = fc[5];
                                            if (!gc.empty()) q[3][0] = gc[0];
                                            if (gc.size() > 1) q[3][1] = gc[1];
                                            if (gc.size() > 2) q[3][2] = gc[2];
                                            if (gc.size() > 3) q[3][3] = gc[3];
                                            if (gc.size() > 4) q[3][4] = gc[4];
                                            if (gc.size() > 5) q[3][5] = gc[5];
                                            if (gc.size() > 6) q[3][6] = gc[6];
                                            if (!hc.empty()) q[2][0] = hc[0];
                                            if (hc.size() > 1) q[2][1] = hc[1];
                                            if (hc.size() > 2) q[2][2] = hc[2];
                                            if (hc.size() > 3) q[2][3] = hc[3];
                                            if (hc.size() > 4) q[2][4] = hc[4];
                                            if (hc.size() > 5) q[2][5] = hc[5];
                                            if (hc.size() > 6) q[2][6] = hc[6];
                                            if (hc.size() > 7) q[2][7] = hc[7];
                                            if (!ic.empty()) q[1][0] = ic[0];
                                            if (ic.size() > 1) q[1][1] = ic[1];
                                            if (ic.size() > 2) q[1][2] = ic[2];
                                            if (ic.size() > 3) q[1][3] = ic[3];
                                            if (ic.size() > 4) q[1][4] = ic[4];
                                            if (ic.size() > 5) q[1][5] = ic[5];
                                            if (ic.size() > 6) q[1][6] = ic[6];
                                            if (ic.size() > 7) q[1][7] = ic[7];
                                            if (ic.size() > 8) q[1][8] = ic[8];
                                            if (!jc.empty()) q[0][0] = jc[0];
                                            if (jc.size() > 1) q[0][1] = jc[1];
                                            if (jc.size() > 2) q[0][2] = jc[2];
                                            if (jc.size() > 3) q[0][3] = jc[3];
                                            if (jc.size() > 4) q[0][4] = jc[4];
                                            if (jc.size() > 5) q[0][5] = jc[5];
                                            if (jc.size() > 6) q[0][6] = jc[6];
                                            if (jc.size() > 7) q[0][7] = jc[7];
                                            if (jc.size() > 8) q[0][8] = jc[8];
                                            if (jc.size() > 9) q[0][9] = jc[9];
                                            {   // zera o ruido da interpolacao (~1e-16): um
                                                // coeficiente espurio de 1e-16 em x^9 mudaria o
                                                // grau de Q e quebraria a divisao exata.
                                                T mx = T(0);
                                                for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                                                const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (parte 66) teto 0,5: sem ele, mx >= 1e12 => tol >= 1 e o 1 monico (e qualquer coef. genuino <= tol) era zerado
                                                for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                                            }
                                            ptrim2T<T>(q);
                                            std::vector<std::vector<T>> Qq, Rr;
                                            if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                                            if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(10), T(1e-12) * scR))) continue;  // (parte 69) teto calibrado do nonic: resto genuino medido 384 em C=1e9 (scR 1e18) e 2,1e6 em C=1e11 (scR 1e22) — ~4e-16*scR; espurio 4,4e8 em C=1e9 e 2,0e12 em C=1e11 — ~2-4e-10*scR. O teto 1e-12*scR fica ~2500x acima do genuino e ~200-400x abaixo do espurio; o piso 10 cobre o ruido absoluto (~1,08 no (9,1) C=1e9 da parte 67). Abaixo de scR 1e10 o portao e identico ao antigo 1e-9*scR.
                                            if (Qq.empty()) continue;
                                            Q = std::move(q);
                                            return true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
    return false;
}
// Um fator decico monico em x de R, ou false. Usa as 12 primeiras
// sondas boas: b(y) linear por 2 pontos (confere no 3o..12o), c(y)
// quadratico por 3 pontos (confere no 4o..12o), d(y) cubico por 4
// pontos (confere no 5o..12o), e(y) quartico por 5 pontos (confere
// no 6o..12o), f(y) quintico por 6 pontos (confere no 7o..12o),
// g(y) sextico por 7 pontos (confere no 8o..12o), h(y) septico
// por 8 pontos (confere no 9o..12o), i(y) octico por 9 pontos
// (confere no 10o..12o), j(y) nonico por 10 pontos (confere no
// 11o e 12o), k(y) decico por 11 pontos (confere no 12o); o
// candidato e confirmado por divisao exata de R. Guarda de grau
// total 20 (mesmo teto por variavel do polyCoef3T): um decico com
// um octico cabe (10+8); dois decicos cabem (10+10).
template <typename T> inline bool Engine::decicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                     std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 10 || tot > 20 || degX < 10) return false;
    // Sondas pequenas primeiro (|y| <= 2.5): em |y| >= 3 os dois
    // circulos de raizes de (x^10+A)(x^10+B) ficam tao proximos que
    // o Durand-Kerner os colapsa num circulo medio (em y=3 o
    // factorPolyT falha; em y=+-4 os dois fatores saem identicos) e
    // a cadeia nao fecha — so os caminhos nonico e decico usam 11
    // e 12 sondas e alcancam y=+-4 (parte 30).
    const T yv[17] = {T(0), T(1), T(-1), T(2), T(-2), T(0.5), T(-0.5),
                      T(1.5), T(-1.5), T(2.5), T(-2.5), T(0.25), T(-0.25),
                      T(3), T(-3), T(4), T(-4)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 10>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 10>> cc;
        if (!decicCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 12) break;
    }
    if (ys.size() < 12) return false;
    // (parte 51b) Hibrido no decico: o tolOf por indice puro da parte 51
    // podava a cadeia verdadeira nas fatias do 3D n=10 com C=60466176
    // (zj=+-6) e o 3D n=10 ia a erro no modo padrao (regressao da 283,
    // 09:35); o tolOf antigo (1e-9*scR) explode quando scR ~ C^2
    // (hang >30 s no decico x nonico com C=1048577 nos dois fatores).
    // O piso fica: por indice (1e-7*scIdx[m]) MAIS 1e-9*scR CAPADO em
    // 5e-2 — o cap mantem a poda (gap >= 1 entre candidatos distintos)
    // e cobre o ruido de interpolacao dos coeficientes altos.
    std::vector<T> scIdx(10, T(0));
    for (const auto& cl : cands) for (const auto& cc : cl)
        for (int m = 0; m < 10; ++m) scIdx[static_cast<std::size_t>(m)] = std::max(scIdx[static_cast<std::size_t>(m)], std::abs(cc[static_cast<std::size_t>(m)]));
    const T y0 = ys[0], y1 = ys[1], y2 = ys[2], y3 = ys[3], y4 = ys[4], y5 = ys[5], y6 = ys[6], y7 = ys[7], y8 = ys[8], y9 = ys[9], y10 = ys[10], y11 = ys[11];
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (parte 40) Tolerancia relativa a escala de R: os coeficientes
    // pequenos do candidato (b..g ~ 0 de x^n+y^n+c) carregam ruido
    // ~1e-11 * escala vindo das raizes DK na sonda de raizes quase
    // coincidentes (y0=-1, gap ~2e-7), amplificado ~15-200x pela
    // interpolacao — acima do 1e-6 absoluto antigo, que podava a
    // cadeia verdadeira. 1e-9 * scR cobre o ruido com margem e fica
    // muito abaixo do gap (>= 1) entre candidatos distintos; a
    // divisao exata (1e-9 * scR no resto) continua sendo o portao.
    // (parte 51) Tolerancia por indice: 1e-9*scR explode quando
    // pnorm(R) carrega C^2 (ex.: C=1048577 -> scR~1e12 -> tol~1100,
    // acima de qualquer variacao dos coeficientes entre sondas) e a
    // cadeia perde toda a poda (arvore 126^11, nunca termina). A escala
    // certa do ruido de cada coeficiente e a magnitude dos proprios
    // candidatos naquele indice (scIdx), nao a norma do produto R.
    auto tolOf = [&](T a, T b, int m) { return std::max({T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), T(1e-7) * scIdx[static_cast<std::size_t>(m)], std::min(T(1e-9) * scR, T(5e-2))}); };
    auto evalPoly = [](const std::vector<T>& cf, T y) {
        T v = T(0);
        for (std::size_t i = cf.size(); i-- > 0;) v = v * y + cf[i];
        return v;
    };
    for (const auto& c0 : cands[0])
        for (const auto& c1 : cands[1])
            for (const auto& c2 : cands[2]) {
                const T slope = (c1[0] - c0[0]) / (y1 - y0);
                const T b2 = c0[0] + slope * (y2 - y0);
                if (std::abs(b2 - c2[0]) > tolOf(c0[0], c2[0], 0)) continue;
                const std::vector<T> cc = interpNewtonT<T>({y0, y1, y2}, {c0[1], c1[1], c2[1]});
                if (cc.size() > 3) continue;
                const T b3 = c0[0] + slope * (y3 - y0);
                const T c3v = evalPoly(cc, y3);
                for (const auto& c3 : cands[3]) {
                    if (std::abs(c3[0] - b3) > tolOf(c3[0], b3, 0)) continue;
                    if (std::abs(c3[1] - c3v) > tolOf(c3[1], c3v, 1)) continue;
                    const std::vector<T> dc = interpNewtonT<T>({y0, y1, y2, y3}, {c0[2], c1[2], c2[2], c3[2]});
                    if (dc.size() > 4) continue;
                    const T b4 = c0[0] + slope * (y4 - y0);
                    const T c4v = evalPoly(cc, y4);
                    const T d4v = evalPoly(dc, y4);
                    for (const auto& c4 : cands[4]) {
                        if (std::abs(c4[0] - b4) > tolOf(c4[0], b4, 0)) continue;
                        if (std::abs(c4[1] - c4v) > tolOf(c4[1], c4v, 1)) continue;
                        if (std::abs(c4[2] - d4v) > tolOf(c4[2], d4v, 2)) continue;
                        const std::vector<T> ec = interpNewtonT<T>({y0, y1, y2, y3, y4},
                                                                    {c0[3], c1[3], c2[3], c3[3], c4[3]});
                        if (ec.size() > 5) continue;
                        const T b5 = c0[0] + slope * (y5 - y0);
                        const T c5v = evalPoly(cc, y5);
                        const T d5v = evalPoly(dc, y5);
                        const T e5v = evalPoly(ec, y5);
                        for (const auto& c5 : cands[5]) {
                            if (std::abs(c5[0] - b5) > tolOf(c5[0], b5, 0)) continue;
                            if (std::abs(c5[1] - c5v) > tolOf(c5[1], c5v, 1)) continue;
                            if (std::abs(c5[2] - d5v) > tolOf(c5[2], d5v, 2)) continue;
                            if (std::abs(c5[3] - e5v) > tolOf(c5[3], e5v, 3)) continue;
                            const std::vector<T> fc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5},
                                                                        {c0[4], c1[4], c2[4], c3[4], c4[4], c5[4]});
                            if (fc.size() > 6) continue;
                            const T b6 = c0[0] + slope * (y6 - y0);
                            const T c6v = evalPoly(cc, y6);
                            const T d6v = evalPoly(dc, y6);
                            const T e6v = evalPoly(ec, y6);
                            const T f6v = evalPoly(fc, y6);
                            for (const auto& c6 : cands[6]) {
                                if (std::abs(c6[0] - b6) > tolOf(c6[0], b6, 0)) continue;
                                if (std::abs(c6[1] - c6v) > tolOf(c6[1], c6v, 1)) continue;
                                if (std::abs(c6[2] - d6v) > tolOf(c6[2], d6v, 2)) continue;
                                if (std::abs(c6[3] - e6v) > tolOf(c6[3], e6v, 3)) continue;
                                if (std::abs(c6[4] - f6v) > tolOf(c6[4], f6v, 4)) continue;
                                const std::vector<T> gc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6},
                                                                            {c0[5], c1[5], c2[5], c3[5], c4[5], c5[5], c6[5]});
                                if (gc.size() > 7) continue;
                                const T b7 = c0[0] + slope * (y7 - y0);
                                const T c7v = evalPoly(cc, y7);
                                const T d7v = evalPoly(dc, y7);
                                const T e7v = evalPoly(ec, y7);
                                const T f7v = evalPoly(fc, y7);
                                const T g7v = evalPoly(gc, y7);
                                for (const auto& c7 : cands[7]) {
                                    if (std::abs(c7[0] - b7) > tolOf(c7[0], b7, 0)) continue;
                                    if (std::abs(c7[1] - c7v) > tolOf(c7[1], c7v, 1)) continue;
                                    if (std::abs(c7[2] - d7v) > tolOf(c7[2], d7v, 2)) continue;
                                    if (std::abs(c7[3] - e7v) > tolOf(c7[3], e7v, 3)) continue;
                                    if (std::abs(c7[4] - f7v) > tolOf(c7[4], f7v, 4)) continue;
                                    if (std::abs(c7[5] - g7v) > tolOf(c7[5], g7v, 5)) continue;
                                    const std::vector<T> hc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7},
                                                                                {c0[6], c1[6], c2[6], c3[6], c4[6], c5[6], c6[6], c7[6]});
                                    if (hc.size() > 8) continue;
                                    const T b8 = c0[0] + slope * (y8 - y0);
                                    const T c8v = evalPoly(cc, y8);
                                    const T d8v = evalPoly(dc, y8);
                                    const T e8v = evalPoly(ec, y8);
                                    const T f8v = evalPoly(fc, y8);
                                    const T g8v = evalPoly(gc, y8);
                                    const T h8v = evalPoly(hc, y8);
                                    for (const auto& c8 : cands[8]) {
                                        if (std::abs(c8[0] - b8) > tolOf(c8[0], b8, 0)) continue;
                                        if (std::abs(c8[1] - c8v) > tolOf(c8[1], c8v, 1)) continue;
                                        if (std::abs(c8[2] - d8v) > tolOf(c8[2], d8v, 2)) continue;
                                        if (std::abs(c8[3] - e8v) > tolOf(c8[3], e8v, 3)) continue;
                                        if (std::abs(c8[4] - f8v) > tolOf(c8[4], f8v, 4)) continue;
                                        if (std::abs(c8[5] - g8v) > tolOf(c8[5], g8v, 5)) continue;
                                        if (std::abs(c8[6] - h8v) > tolOf(c8[6], h8v, 6)) continue;
                                        const std::vector<T> ic = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7, y8},
                                                                                    {c0[7], c1[7], c2[7], c3[7], c4[7], c5[7], c6[7], c7[7], c8[7]});
                                        if (ic.size() > 9) continue;
                                        const T b9 = c0[0] + slope * (y9 - y0);
                                        const T c9v = evalPoly(cc, y9);
                                        const T d9v = evalPoly(dc, y9);
                                        const T e9v = evalPoly(ec, y9);
                                        const T f9v = evalPoly(fc, y9);
                                        const T g9v = evalPoly(gc, y9);
                                        const T h9v = evalPoly(hc, y9);
                                        const T i9v = evalPoly(ic, y9);
                                        for (const auto& c9 : cands[9]) {
                                            if (std::abs(c9[0] - b9) > tolOf(c9[0], b9, 0)) continue;
                                            if (std::abs(c9[1] - c9v) > tolOf(c9[1], c9v, 1)) continue;
                                            if (std::abs(c9[2] - d9v) > tolOf(c9[2], d9v, 2)) continue;
                                            if (std::abs(c9[3] - e9v) > tolOf(c9[3], e9v, 3)) continue;
                                            if (std::abs(c9[4] - f9v) > tolOf(c9[4], f9v, 4)) continue;
                                            if (std::abs(c9[5] - g9v) > tolOf(c9[5], g9v, 5)) continue;
                                            if (std::abs(c9[6] - h9v) > tolOf(c9[6], h9v, 6)) continue;
                                            if (std::abs(c9[7] - i9v) > tolOf(c9[7], i9v, 7)) continue;
                                            const std::vector<T> jc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7, y8, y9},
                                                                                        {c0[8], c1[8], c2[8], c3[8], c4[8], c5[8], c6[8], c7[8], c8[8], c9[8]});
                                            if (jc.size() > 10) continue;
                                            const T b10 = c0[0] + slope * (y10 - y0);
                                            const T c10v = evalPoly(cc, y10);
                                            const T d10v = evalPoly(dc, y10);
                                            const T e10v = evalPoly(ec, y10);
                                            const T f10v = evalPoly(fc, y10);
                                            const T g10v = evalPoly(gc, y10);
                                            const T h10v = evalPoly(hc, y10);
                                            const T i10v = evalPoly(ic, y10);
                                            const T j10v = evalPoly(jc, y10);
                                            for (const auto& c10 : cands[10]) {
                                                if (std::abs(c10[0] - b10) > tolOf(c10[0], b10, 0)) continue;
                                                if (std::abs(c10[1] - c10v) > tolOf(c10[1], c10v, 1)) continue;
                                                if (std::abs(c10[2] - d10v) > tolOf(c10[2], d10v, 2)) continue;
                                                if (std::abs(c10[3] - e10v) > tolOf(c10[3], e10v, 3)) continue;
                                                if (std::abs(c10[4] - f10v) > tolOf(c10[4], f10v, 4)) continue;
                                                if (std::abs(c10[5] - g10v) > tolOf(c10[5], g10v, 5)) continue;
                                                if (std::abs(c10[6] - h10v) > tolOf(c10[6], h10v, 6)) continue;
                                                if (std::abs(c10[7] - i10v) > tolOf(c10[7], i10v, 7)) continue;
                                                if (std::abs(c10[8] - j10v) > tolOf(c10[8], j10v, 8)) continue;
                                                const std::vector<T> kc = interpNewtonT<T>({y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10},
                                                                                           {c0[9], c1[9], c2[9], c3[9], c4[9], c5[9], c6[9], c7[9], c8[9], c9[9], c10[9]});
                                                if (kc.size() > 11) continue;
                                                const T b11 = c0[0] + slope * (y11 - y0);
                                                const T c11v = evalPoly(cc, y11);
                                                const T d11v = evalPoly(dc, y11);
                                                const T e11v = evalPoly(ec, y11);
                                                const T f11v = evalPoly(fc, y11);
                                                const T g11v = evalPoly(gc, y11);
                                                const T h11v = evalPoly(hc, y11);
                                                const T i11v = evalPoly(ic, y11);
                                                const T j11v = evalPoly(jc, y11);
                                                const T k11v = evalPoly(kc, y11);
                                                for (const auto& c11 : cands[11]) {
                                                    if (std::abs(c11[0] - b11) > tolOf(c11[0], b11, 0)) continue;
                                                    if (std::abs(c11[1] - c11v) > tolOf(c11[1], c11v, 1)) continue;
                                                    if (std::abs(c11[2] - d11v) > tolOf(c11[2], d11v, 2)) continue;
                                                    if (std::abs(c11[3] - e11v) > tolOf(c11[3], e11v, 3)) continue;
                                                    if (std::abs(c11[4] - f11v) > tolOf(c11[4], f11v, 4)) continue;
                                                    if (std::abs(c11[5] - g11v) > tolOf(c11[5], g11v, 5)) continue;
                                                    if (std::abs(c11[6] - h11v) > tolOf(c11[6], h11v, 6)) continue;
                                                    if (std::abs(c11[7] - i11v) > tolOf(c11[7], i11v, 7)) continue;
                                                    if (std::abs(c11[8] - j11v) > tolOf(c11[8], j11v, 8)) continue;
                                                    if (std::abs(c11[9] - k11v) > tolOf(c11[9], k11v, 9)) continue;
                                                    std::vector<std::vector<T>> q(11, std::vector<T>(11, T(0)));
                                                    q[10][0] = T(1);
                                                    q[9][0] = c0[0] - slope * y0;  // b(0)
                                                    q[9][1] = slope;               // b(y) = b0 + slope*y
                                                    if (!cc.empty()) q[8][0] = cc[0];
                                                    if (cc.size() > 1) q[8][1] = cc[1];
                                                    if (cc.size() > 2) q[8][2] = cc[2];
                                                    if (!dc.empty()) q[7][0] = dc[0];
                                                    if (dc.size() > 1) q[7][1] = dc[1];
                                                    if (dc.size() > 2) q[7][2] = dc[2];
                                                    if (dc.size() > 3) q[7][3] = dc[3];
                                                    if (!ec.empty()) q[6][0] = ec[0];
                                                    if (ec.size() > 1) q[6][1] = ec[1];
                                                    if (ec.size() > 2) q[6][2] = ec[2];
                                                    if (ec.size() > 3) q[6][3] = ec[3];
                                                    if (ec.size() > 4) q[6][4] = ec[4];
                                                    if (!fc.empty()) q[5][0] = fc[0];
                                                    if (fc.size() > 1) q[5][1] = fc[1];
                                                    if (fc.size() > 2) q[5][2] = fc[2];
                                                    if (fc.size() > 3) q[5][3] = fc[3];
                                                    if (fc.size() > 4) q[5][4] = fc[4];
                                                    if (fc.size() > 5) q[5][5] = fc[5];
                                                    if (!gc.empty()) q[4][0] = gc[0];
                                                    if (gc.size() > 1) q[4][1] = gc[1];
                                                    if (gc.size() > 2) q[4][2] = gc[2];
                                                    if (gc.size() > 3) q[4][3] = gc[3];
                                                    if (gc.size() > 4) q[4][4] = gc[4];
                                                    if (gc.size() > 5) q[4][5] = gc[5];
                                                    if (gc.size() > 6) q[4][6] = gc[6];
                                                    if (!hc.empty()) q[3][0] = hc[0];
                                                    if (hc.size() > 1) q[3][1] = hc[1];
                                                    if (hc.size() > 2) q[3][2] = hc[2];
                                                    if (hc.size() > 3) q[3][3] = hc[3];
                                                    if (hc.size() > 4) q[3][4] = hc[4];
                                                    if (hc.size() > 5) q[3][5] = hc[5];
                                                    if (hc.size() > 6) q[3][6] = hc[6];
                                                    if (hc.size() > 7) q[3][7] = hc[7];
                                                    if (!ic.empty()) q[2][0] = ic[0];
                                                    if (ic.size() > 1) q[2][1] = ic[1];
                                                    if (ic.size() > 2) q[2][2] = ic[2];
                                                    if (ic.size() > 3) q[2][3] = ic[3];
                                                    if (ic.size() > 4) q[2][4] = ic[4];
                                                    if (ic.size() > 5) q[2][5] = ic[5];
                                                    if (ic.size() > 6) q[2][6] = ic[6];
                                                    if (ic.size() > 7) q[2][7] = ic[7];
                                                    if (ic.size() > 8) q[2][8] = ic[8];
                                                    if (!jc.empty()) q[1][0] = jc[0];
                                                    if (jc.size() > 1) q[1][1] = jc[1];
                                                    if (jc.size() > 2) q[1][2] = jc[2];
                                                    if (jc.size() > 3) q[1][3] = jc[3];
                                                    if (jc.size() > 4) q[1][4] = jc[4];
                                                    if (jc.size() > 5) q[1][5] = jc[5];
                                                    if (jc.size() > 6) q[1][6] = jc[6];
                                                    if (jc.size() > 7) q[1][7] = jc[7];
                                                    if (jc.size() > 8) q[1][8] = jc[8];
                                                    if (jc.size() > 9) q[1][9] = jc[9];
                                                    if (!kc.empty()) q[0][0] = kc[0];
                                                    if (kc.size() > 1) q[0][1] = kc[1];
                                                    if (kc.size() > 2) q[0][2] = kc[2];
                                                    if (kc.size() > 3) q[0][3] = kc[3];
                                                    if (kc.size() > 4) q[0][4] = kc[4];
                                                    if (kc.size() > 5) q[0][5] = kc[5];
                                                    if (kc.size() > 6) q[0][6] = kc[6];
                                                    if (kc.size() > 7) q[0][7] = kc[7];
                                                    if (kc.size() > 8) q[0][8] = kc[8];
                                                    if (kc.size() > 9) q[0][9] = kc[9];
                                                    if (kc.size() > 10) q[0][10] = kc[10];
                                                    {   // zera o ruido da interpolacao (~1e-16): um
                                                        // coeficiente espurio de 1e-16 em x^10 mudaria o
                                                        // grau de Q e quebraria a divisao exata.
                                                        T mx = T(0);
                                                        for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                                                        const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (parte 66) teto 0,5: sem ele, mx >= 1e12 => tol >= 1 e o 1 monico (e qualquer coef. genuino <= tol) era zerado
                                                        for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                                                    }
                                                    ptrim2T<T>(q);
                                                    std::vector<std::vector<T>> Qq, Rr;
                                                    if (!polyDivMod2XT<T>(R, q, Qq, Rr)) continue;
                                                    if (!Rr.empty() && pnorm2T<T>(Rr) > std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) continue;  // (parte 67) teto em escala: ver septic (parte 65)
                                                    if (Qq.empty()) continue;
                                                    Q = std::move(q);
                                                    return true;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
    return false;
}
// Um fator undecico monico em x de R, ou false. Usa as 13 primeiras
// sondas boas: b(y) linear por 2 pontos (confere na 3a..13a), c(y)
// quadratico por 3 pontos (confere na 4a..13a), d(y) cubico por 4
// pontos (confere na 5a..13a), e(y) quartico por 5 pontos (confere
// na 6a..13a), f(y) quintico por 6 pontos (confere na 7a..13a),
// g(y) sextico por 7 pontos (confere na 8a..13a), h(y) septico
// por 8 pontos (confere na 9a..13a), i(y) octico por 9 pontos
// (confere na 10a..13a), j(y) nonico por 10 pontos (confere na
// 11a..13a), k(y) decico por 11 pontos (confere na 12a e 13a),
// l(y) undecico por 12 pontos (confere na 13a); o candidato e
// confirmado por divisao exata de R. Guarda de grau total 20
// (mesmo teto por variavel do polyCoef3T): um undecico com um
// septico cabe (11+7). Ao contrario do nonic/decic — lacos
// aninhados escritos a mao — a cadeia aqui e recursiva, com a
// mesma poda (a interpolacao do coeficiente de indice m acontece
// na sonda m+1 e e conferida nas sondas seguintes); sem ela, 13
// niveis de aninhamento seriam impraticaveis de escrever a mao.
template <typename T> inline bool Engine::undecicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                       std::vector<std::vector<T>>& Q) {
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    const int degX = static_cast<int>(R.size()) - 1;
    if (tot < 11 || tot > 20 || degX < 11) return false;
    // Sondas pequenas primeiro (|y| <= 2.5): mesmo motivo do
    // nonic/decic (parte 30) — em |y| >= 3 os dois circulos de
    // raizes ficam tao proximos que o Durand-Kerner os colapsa.
    const T yv[25] = {T(0), T(1), T(-1), T(2), T(-2), T(0.5), T(-0.5),
                      T(1.5), T(-1.5), T(2.5), T(-2.5), T(0.25), T(-0.25),
                      T(3), T(-3), T(4), T(-4),
                      // (parte 53) Sondas de reserva em |y| pequeno:
                      // com C ~ 3e8 a sonda y0=3 falha (o DK do
                      // factorPolyT nao separa os dois circulos de
                      // raizes) e sobram so 12 sondas boas < 13 — o
                      // undecico devolve false sem nem tentar a
                      // cadeia. As reservas so sao alcancadas quando
                      // as 17 primeiras nao bastam (o loop para em
                      // 13 boas), entao nao mudam nenhum caso que ja
                      // fechava; |y| <= 2.25 mantem o DK longe da
                      // regiao de colapso (|y| >= 3).
                      T(0.75), T(-0.75), T(1.25), T(-1.25), T(1.75), T(-1.75), T(2.25), T(-2.25)};
    std::vector<T> ys;
    std::vector<std::vector<std::array<T, 11>>> cands;
    for (T y0 : yv) {
        std::vector<std::array<T, 11>> cc;
        if (!undecicCandsAt2T<T>(R, y0, degX, cc)) continue;
        ys.push_back(y0);
        cands.push_back(std::move(cc));
        if (ys.size() == 13) break;
    }
    if (ys.size() < 13) return false;
    // (parte 51) Escala por indice para o tolOf: maior |coeficiente|
    // entre todos os candidatos de todas as sondas, por indice.
    std::vector<T> scIdx(11, T(0));
    for (const auto& cl : cands) for (const auto& cc : cl)
        for (int m = 0; m < 11; ++m) scIdx[static_cast<std::size_t>(m)] = std::max(scIdx[static_cast<std::size_t>(m)], std::abs(cc[static_cast<std::size_t>(m)]));
    const T scR = std::max(T(1), pnorm2T<T>(R));
    // (parte 40) Mesma tolerancia relativa a escala do nonic/decic.
    // (parte 51) Tolerancia por indice: 1e-9*scR explode quando
    // pnorm(R) carrega C^2 (ex.: C=1048577 -> scR~1e12 -> tol~1100,
    // acima de qualquer variacao dos coeficientes entre sondas) e a
    // cadeia perde toda a poda (arvore 126^11, nunca termina). A escala
    // certa do ruido de cada coeficiente e a magnitude dos proprios
    // candidatos naquele indice (scIdx), nao a norma do produto R.
    // (parte 59) Termo hibrido 1e-9*scR capado em 5e-2, mesmo padrao da
    // parte 284 no decic: o ruido de interpolacao no coeficiente de
    // x (indice 7, valor verdadeiro 0) cresce com C — em C=1,1e8 a
    // predicao de Newton em 9 pontos erra 1,34e-6 contra o piso 1e-6
    // (em C=8e7 erra 8,2e-7 e passa por um fio) e a cadeia verdadeira
    // e podada no nivel 9. O termo capado cobre o ruido (~1e-16*C*100)
    // e o cap preserva a poda (gap >= 1 entre candidatos distintos);
    // a divisao exata (1e-9*scR) continua sendo o portao final.
    auto tolOf = [&](T a, T b, int m) { return std::max({T(1e-6) * std::max(T(1), std::max(std::abs(a), std::abs(b))), T(1e-7) * scIdx[static_cast<std::size_t>(m)], std::min(T(1e-9) * scR, T(5e-2))}); };
    auto evalPoly = [](const std::vector<T>& cf, T y) {
        T v = T(0);
        for (std::size_t i = cf.size(); i-- > 0;) v = v * y + cf[i];
        return v;
    };
    // chosen[k] = candidato da sonda k; polys[p] = polinomio do
    // coeficiente de indice p+1 (grau p+2 em y), interpolado quando
    // a sonda p+2 e escolhida e conferido nas sondas seguintes.
    std::vector<std::array<T, 11>> chosen(13);
    std::vector<std::vector<T>> polys(10);
    std::vector<char> hasPoly(10, 0);
    auto step = [&](auto&& self, int k) -> bool {
        for (const auto& c : cands[static_cast<std::size_t>(k)]) {
            const T slope = (chosen[1][0] - chosen[0][0]) / (ys[1] - ys[0]);
            if (k >= 2) {
                const T bpred = chosen[0][0] + slope * (ys[static_cast<std::size_t>(k)] - ys[0]);
                if (std::abs(bpred - c[0]) > tolOf(c[0], bpred, 0)) continue;
            }
            bool ok = true;
            for (int p = 0; p < 10; ++p) {
                if (!hasPoly[static_cast<std::size_t>(p)]) continue;
                const T v = evalPoly(polys[static_cast<std::size_t>(p)], ys[static_cast<std::size_t>(k)]);
                if (std::abs(c[static_cast<std::size_t>(p) + 1] - v) > tolOf(c[static_cast<std::size_t>(p) + 1], v, p + 1)) { ok = false; break; }
            }
            if (!ok) continue;
            chosen[static_cast<std::size_t>(k)] = c;
            // Interpola o polinomio do coeficiente de indice k-1
            // (polys[k-2]) com as sondas 0..k; o tamanho em base de
            // potencias tem de ser <= k+1, como no nonic/decic.
            // So ate k=11: o ultimo polinomio (l(y), indice 10) e
            // interpolado na sonda 11; na sonda 12 so ha a
            // conferencia final, sem interpolar nada novo.
            bool made = false;
            if (k >= 2 && k <= 11) {
                const int p = k - 2;
                std::vector<T> nodes(ys.begin(), ys.begin() + k + 1);
                std::vector<T> vals;
                vals.reserve(static_cast<std::size_t>(k) + 1);
                for (int t = 0; t <= k; ++t) vals.push_back(chosen[static_cast<std::size_t>(t)][static_cast<std::size_t>(p) + 1]);
                std::vector<T> ip = interpNewtonT<T>(nodes, vals);
                if (ip.size() > static_cast<std::size_t>(k) + 1) continue;
                polys[static_cast<std::size_t>(p)] = std::move(ip);
                hasPoly[static_cast<std::size_t>(p)] = 1;
                made = true;
            }
            if (k == 12) {
                // Ultima sonda: constroi Q e confirma por divisao exata.
                std::vector<std::vector<T>> q(12, std::vector<T>(12, T(0)));
                q[11][0] = T(1);
                q[10][0] = chosen[0][0] - slope * ys[0];  // b(0)
                q[10][1] = slope;                         // b(y) = b0 + slope*y
                for (int p = 0; p < 10; ++p) {
                    const auto& cf = polys[static_cast<std::size_t>(p)];
                    for (std::size_t t = 0; t < cf.size(); ++t)
                        q[static_cast<std::size_t>(9 - p)][t] = cf[t];
                }
                {   // zera o ruido da interpolacao (~1e-16): mesmo
                    // padrao do nonic/decic (1e-12 relativo).
                    T mx = T(0);
                    for (const auto& row : q) for (const T& v : row) mx = std::max(mx, std::abs(v));
                    const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (parte 66) teto 0,5: sem ele, mx >= 1e12 => tol >= 1 e o 1 monico (e qualquer coef. genuino <= tol) era zerado
                    for (auto& row : q) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
                }
                ptrim2T<T>(q);
                std::vector<std::vector<T>> Qq, Rr;
                if (polyDivMod2XT<T>(R, q, Qq, Rr) && (Rr.empty() || pnorm2T<T>(Rr) <= std::min(T(1e-9) * scR, std::max(T(0.5), T(1e-13) * scR))) && !Qq.empty()) {  // (parte 67) teto em escala: ver septic (parte 65)
                    Q = std::move(q);
                    return true;
                }
            } else if (self(self, k + 1)) {
                return true;
            }
            if (made) hasPoly[static_cast<std::size_t>(k) - 2] = 0;
        }
        return false;
    };
    return step(step, 0);
}
// Um fator nonico de R, monico em x ou em y (via transposicao).
template <typename T> inline bool Engine::nonicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                    std::vector<std::vector<T>>& Q) {
    if (nonicFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!nonicFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Um fator decico de R, monico em x ou em y (via transposicao).
template <typename T> inline bool Engine::decicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                    std::vector<std::vector<T>>& Q) {
    if (decicFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!decicFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Um fator undecico de R, monico em x ou em y (via transposicao).
template <typename T> inline bool Engine::undecicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                      std::vector<std::vector<T>>& Q) {
    if (undecicFactorOnceX2T<T>(R, Q)) return true;
    std::vector<std::vector<T>> Rt = transpose2T<T>(R), Qt;
    if (!undecicFactorOnceX2T<T>(Rt, Qt)) return false;
    Q = transpose2T<T>(Qt);
    return true;
}
// Fatora um polinomio em x, y com fatores nonicos (parte 29):
// extrai os nonicos um a um (com multiplicidade), desdobrando um
// nonico redutivel em seus fatores (octico x linear, septico x
// quadratico, sextico x cubico, quintico x quartico, ou
// lineares/quadraticos) para nao contar L*Q ou Q1*Q2 como um so
// fator; o resto segue o mesmo tratamento do factorOctic2T
// (univariado / linear / quadratico / cubico / quartico / quintico
// / sextico / septico / octico / grau <= 3 como um unico fator
// irredutivel; grau >= 4 sem fatoracao devolve false). Devolve o
// escalar lc e os fatores.
template <typename T> inline bool Engine::factorNonic2T(const std::vector<std::vector<T>>& c,
                                                T& lc, std::vector<std::vector<std::vector<T>>>& fac,
                                                T splitTol) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (parte 62) Cap absoluto no portao do split: com C grande o
        // portao relativo tolRel*pnorm(A) aceita resto estrutural O(1)
        // (o termo y^n, que a fatia y=0 nao ve) — resto espurio 1,0
        // contra genuino <= 0,052 (parte 61). O cap so vale no split
        // (tolRel < 1e-9); o caminho sem split segue 1e-9*pnorm.
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        if (tolRel < T(1e-9)) tolDiv = std::min(tolDiv, T(0.5));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        {   // zera o ruido da divisao (~1e-15): um coeficiente espurio
            // no quociente quebra o factorQuad2T do resto (parte 29:
            // fator nonico monico em y, extraido via transposicao).
            // Mesmo padrao da limpeza de interpolacao (1e-12 relativo).
            T mx = T(0);
            for (const auto& row : Qout) for (const T& v : row) mx = std::max(mx, std::abs(v));
            const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (parte 66) teto 0,5: sem ele, mx >= 1e12 => tol >= 1 e o 1 monico (e qualquer coef. genuino <= tol) era zerado
            for (auto& row : Qout) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
        }
        ptrim2T<T>(Qout);
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!nonicFactorOnce2T<T>(R, Q)) break;
        // Q redutivel? Desdobra em seus fatores (senao a contagem
        // sai errada: L*Q ou Q1*Q2 contaria como um so fator).
        using SplitFn = bool (*)(const std::vector<std::vector<T>>&, T&,
                                std::vector<std::vector<std::vector<T>>>&);
        const SplitFn splits[8] = {&factorLin2T<T>, &factorQuad2T<T>, &factorCubic2T<T>, &factorQuartic2T<T>, &factorQuintic2T<T>, &factorSextic2T<T>, &factorSeptic2T<T>, &factorOctic2T<T>};
        bool split = false;
        for (SplitFn sf : splits) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (!sf(Q, qlc, qfac) || qfac.size() < 2) continue;
            std::vector<std::vector<T>> RR = R;
            bool ok = true;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                // Portao do split mais apertado que o do caminho sem
                // split (1e-9, default do divExact): o split espurio
                // da parte 44 — (x^9+y^9-1e9) desdobrado nas 5
                // quadraticas da fatia y=0 — deixa resto de pnorm 9,0
                // contra a tolerancia 1e-9*pnorm(R) = 9,0, ou seja,
                // passa EXATAMENTE na fronteira (no +1e9 e 11,0 vs
                // 11,0, e so escapa por um fio de arredondamento).
                // Com 5e-10 (metade) o split espurio e rejeitado e Q
                // fica inteiro, e R/Q devolve o linear correto. O
                // caminho sem split segue em 1e-9: a divisao R/Q tem
                // resto ~0,1*tol (1,007 vs 9) e nao precisa do aperto.
                // Nao voltar a 1e-9 aqui: reintroduz o falso positivo
                // de contagem 6 no -1e9. As fatias do caminho 3D usam
                // 1e-9 (ver factorNonHom3T) — la o split espurio so
                // desqualifica a fatia, e o aperto mudava o conjunto
                // de fatias boas e quebrava o 3D n=9.
                if (!divExact(RR, g, Qq, splitTol)) { ok = false; break; }
                RR = std::move(Qq);
            }
            if (ok) {
                for (auto& g : qfac) fac.push_back(std::move(g));
                R = std::move(RR);
                split = true;
                break;
            }
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorCubic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuartic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuintic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSextic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSeptic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorOctic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// Fatora um polinomio em x, y com fatores decicos (parte 36):
// extrai os decicos um a um (com multiplicidade), desdobrando um
// decico redutivel em seus fatores (nonico x linear, octico x
// quadratico, septico x cubico, sextico x quartico, quintico x
// quintico, ou lineares/quadraticos) para nao contar L*Q ou
// Q1*Q2 como um so fator; o resto segue o mesmo tratamento do
// factorNonic2T (univariado / linear / quadratico / cubico /
// quartico / quintico / sextico / septico / octico / nonico /
// grau <= 3 como um unico fator irredutivel; grau >= 4 sem
// fatoracao devolve false). Devolve o escalar lc e os fatores.
template <typename T> inline bool Engine::factorDecic2T(const std::vector<std::vector<T>>& c,
                                                T& lc, std::vector<std::vector<std::vector<T>>>& fac,
                                                T splitTol) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (parte 62) Cap absoluto no portao do split: com C grande o
        // portao relativo tolRel*pnorm(A) aceita resto estrutural O(1)
        // (o termo y^n, que a fatia y=0 nao ve) — resto espurio 1,0
        // contra genuino <= 0,052 (parte 61). O cap so vale no split
        // (tolRel < 1e-9); o caminho sem split segue 1e-9*pnorm.
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        if (tolRel < T(1e-9)) tolDiv = std::min(tolDiv, T(0.5));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        {   // zera o ruido da divisao (~1e-15): um coeficiente espurio
            // no quociente quebra o factorQuad2T do resto (parte 36:
            // fator decico monico em y, extraido via transposicao).
            // Mesmo padrao da limpeza de interpolacao (1e-12 relativo).
            T mx = T(0);
            for (const auto& row : Qout) for (const T& v : row) mx = std::max(mx, std::abs(v));
            const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (parte 66) teto 0,5: sem ele, mx >= 1e12 => tol >= 1 e o 1 monico (e qualquer coef. genuino <= tol) era zerado
            for (auto& row : Qout) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
        }
        ptrim2T<T>(Qout);
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!decicFactorOnce2T<T>(R, Q)) break;
        // Q redutivel? Desdobra em seus fatores (senao a contagem
        // sai errada: L*Q ou Q1*Q2 contaria como um so fator).
        using SplitFn = bool (*)(const std::vector<std::vector<T>>&, T&,
                                std::vector<std::vector<std::vector<T>>>&);
        const SplitFn splits[8] = {&factorLin2T<T>, &factorQuad2T<T>, &factorCubic2T<T>, &factorQuartic2T<T>, &factorQuintic2T<T>, &factorSextic2T<T>, &factorSeptic2T<T>, &factorOctic2T<T>};
        bool split = false;
        // Mesmo portao do split do factorNonic2T (ver o comentario
        // la): o split espurio nas quadraticas da fatia y=0 passa
        // exatamente na fronteira do portao 1e-9 do caminho sem
        // split. As fatias do caminho 3D usam 1e-9 (ver
        // factorNonHom3T).
        auto trySplit = [&](std::vector<std::vector<std::vector<T>>> qfac) {
            std::vector<std::vector<T>> RR = R;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, splitTol)) return false;
                RR = std::move(Qq);
            }
            for (auto& g : qfac) fac.push_back(std::move(g));
            R = std::move(RR);
            return true;
        };
        for (SplitFn sf : splits) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (!sf(Q, qlc, qfac) || qfac.size() < 2) continue;
            if (trySplit(std::move(qfac))) { split = true; break; }
        }
        if (!split) {
            // Nonico fora da tabela de ponteiros (o portao do split
            // e parametro): mesma ordem de antes (por ultimo).
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (factorNonic2T<T>(Q, qlc, qfac, splitTol) && qfac.size() >= 2 && trySplit(std::move(qfac))) split = true;
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorCubic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuartic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuintic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSextic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSeptic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorOctic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorNonic2T<T>(R, lcQ, fac2, splitTol)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// Fatora um polinomio em x, y com fatores undecicos (parte 46):
// extrai os undecicos um a um (com multiplicidade), desdobrando um
// undecico redutivel em seus fatores (decico x linear, nonico x
// quadratico, octico x cubico, septico x quartico, sextico x
// quintico, ou lineares/quadraticos) para nao contar L*Q ou Q1*Q2
// como um so fator; o resto segue o mesmo tratamento do
// factorUndecic2T (univariado / linear / quadratico / cubico /
// quartico / quintico / sextico / septico / octico / nonico /
// decico / grau <= 3 como um unico fator irredutivel; grau >= 4
// sem fatoracao devolve false). Devolve o escalar lc e os fatores.
// A cadeia de sondas do undecico e recursiva (ver
// undecicFactorOnceX2T) — mesma poda do nonic/decic, sem 13
// niveis de lacos aninhados.
template <typename T> inline bool Engine::factorUndecic2T(const std::vector<std::vector<T>>& c,
                                                T& lc, std::vector<std::vector<std::vector<T>>>& fac,
                                                T splitTol) {
    std::vector<std::vector<T>> R = c;
    ptrim2T<T>(R);
    if (R.empty()) return false;
    fac.clear();
    auto divExact = [&](const std::vector<std::vector<T>>& A, const std::vector<std::vector<T>>& B,
                        std::vector<std::vector<T>>& Qout, T tolRel = T(1e-9)) {
        std::vector<std::vector<T>> Rr;
        if (!polyDivMod2XT<T>(A, B, Qout, Rr)) return false;
        // (parte 62) Cap absoluto no portao do split: com C grande o
        // portao relativo tolRel*pnorm(A) aceita resto estrutural O(1)
        // (o termo y^n, que a fatia y=0 nao ve) — resto espurio 1,0
        // contra genuino <= 0,052 (parte 61). O cap so vale no split
        // (tolRel < 1e-9); o caminho sem split segue 1e-9*pnorm.
        T tolDiv = tolRel * std::max(T(1), pnorm2T<T>(A));
        if (tolRel < T(1e-9)) tolDiv = std::min(tolDiv, T(0.5));
        if (!Rr.empty() && pnorm2T<T>(Rr) > tolDiv) return false;
        if (Qout.empty()) return false;
        {   // zera o ruido da divisao (~1e-15): um coeficiente espurio
            // no quociente quebra o factorQuad2T do resto (parte 46:
            // fator undecico monico em y, extraido via transposicao).
            // Mesmo padrao da limpeza de interpolacao (1e-12 relativo).
            T mx = T(0);
            for (const auto& row : Qout) for (const T& v : row) mx = std::max(mx, std::abs(v));
            const T tol = std::min(T(1e-12) * std::max(T(1), mx), T(0.5));  // (parte 66) teto 0,5: sem ele, mx >= 1e12 => tol >= 1 e o 1 monico (e qualquer coef. genuino <= tol) era zerado
            for (auto& row : Qout) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
        }
        ptrim2T<T>(Qout);
        if (Qout.empty()) return false;
        return true;
    };
    while (true) {
        std::vector<std::vector<T>> Q;
        if (!undecicFactorOnce2T<T>(R, Q)) break;
        // Q redutivel? Desdobra em seus fatores (senao a contagem
        // sai errada: L*Q ou Q1*Q2 contaria como um so fator).
        using SplitFn = bool (*)(const std::vector<std::vector<T>>&, T&,
                                std::vector<std::vector<std::vector<T>>>&);
        const SplitFn splits[8] = {&factorLin2T<T>, &factorQuad2T<T>, &factorCubic2T<T>, &factorQuartic2T<T>, &factorQuintic2T<T>, &factorSextic2T<T>, &factorSeptic2T<T>, &factorOctic2T<T>};
        bool split = false;
        // Mesmo portao do split do factorNonic2T (ver o comentario
        // la): o split espurio nas quadraticas da fatia y=0 passa
        // exatamente na fronteira do portao 1e-9 do caminho sem
        // split. As fatias do caminho 3D usam 1e-9 (ver
        // factorNonHom3T).
        auto trySplit = [&](std::vector<std::vector<std::vector<T>>> qfac) {
            std::vector<std::vector<T>> RR = R;
            for (auto& g : qfac) {
                std::vector<std::vector<T>> Qq;
                if (!divExact(RR, g, Qq, splitTol)) return false;
                RR = std::move(Qq);
            }
            for (auto& g : qfac) fac.push_back(std::move(g));
            R = std::move(RR);
            return true;
        };
        for (SplitFn sf : splits) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (!sf(Q, qlc, qfac) || qfac.size() < 2) continue;
            if (trySplit(std::move(qfac))) { split = true; break; }
        }
        if (!split) {
            // Nonico/decico fora da tabela de ponteiros (o portao
            // do split e parametro): mesma ordem de antes (o nonico
            // por ultimo no decic; aqui nonico e depois decico).
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (factorNonic2T<T>(Q, qlc, qfac, splitTol) && qfac.size() >= 2 && trySplit(std::move(qfac))) split = true;
        }
        if (!split) {
            std::vector<std::vector<std::vector<T>>> qfac;
            T qlc;
            if (factorDecic2T<T>(Q, qlc, qfac, splitTol) && qfac.size() >= 2 && trySplit(std::move(qfac))) split = true;
        }
        if (!split) {
            std::vector<std::vector<T>> Qq;
            if (!divExact(R, Q, Qq)) break;
            fac.push_back(Q);
            R = std::move(Qq);
        }
        ptrim2T<T>(R);
        if (R.empty()) return false;
    }
    if (fac.empty()) return false;
    if (R.size() == 1 && R[0].size() == 1) { lc = R[0][0]; return true; }
    bool onlyX = true, onlyY = true;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j) {
            if (R[i][j] == T(0)) continue;
            if (j > 0) onlyX = false;
            if (i > 0) onlyY = false;
        }
    if (onlyX) {
        std::vector<T> px;
        for (const auto& row : R) px.push_back(row.empty() ? T(0) : row[0]);
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(px, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(qf.size(), std::vector<T>(1, T(0)));
            for (std::size_t i = 0; i < qf.size(); ++i) g[i][0] = qf[i];
            fac.push_back(std::move(g));
        }
        return true;
    }
    if (onlyY) {
        std::vector<T> py = R[0];
        T lcQ;
        std::vector<std::vector<T>> qfac;
        if (!factorPolyT<T>(py, lcQ, qfac)) return false;
        lc = lcQ;
        for (const auto& qf : qfac) {
            std::vector<std::vector<T>> g(1, std::vector<T>(qf.size(), T(0)));
            for (std::size_t j = 0; j < qf.size(); ++j) g[0][j] = qf[j];
            fac.push_back(std::move(g));
        }
        return true;
    }
    std::vector<std::vector<std::vector<T>>> fac2;
    T lcQ;
    if (factorLin2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuad2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorCubic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuartic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorQuintic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSextic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorSeptic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorOctic2T<T>(R, lcQ, fac2)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorNonic2T<T>(R, lcQ, fac2, splitTol)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    if (factorDecic2T<T>(R, lcQ, fac2, splitTol)) {
        lc = lcQ;
        for (auto& g : fac2) fac.push_back(std::move(g));
        return true;
    }
    int tot = 0;
    for (std::size_t i = 0; i < R.size(); ++i)
        for (std::size_t j = 0; j < R[i].size(); ++j)
            if (R[i][j] != T(0)) tot = std::max(tot, static_cast<int>(i + j));
    if (tot > 3) return false;
    const auto [li, lj] = lm2T<T>(R);
    lc = R[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0)) return false;
    for (auto& row : R) for (T& v : row) v /= lc;
    fac.push_back(std::move(R));
    return true;
}
// (parte 72) Eisenstein: a*x^n + b*y^m + C com a, b, C != 0 e n, m >= 2
// e irredutivel sobre C (logo sobre R): como polinomio em x sobre
// C[y], e Eisenstein no primo (y - s), s^m = -C/b — a raiz s de
// b*y^m + C e simples (a derivada m*b*y^(m-1) so se anula em y = 0,
// onde b*y^m + C = C != 0), entao o termo constante em x entra no
// primo exatamente uma vez, os demais coeficientes (0) entram, e o
// lider (a != 0) nao entra. Vale com quaisquer sinais/coeficientes
// nao-nulos e trocando x por y. Cobre x^n + y^n + C com n >= 12,
// que o maquinario de grau <= 11 nao alcanca (ex.: x^19 + y^19 + 1,
// e o corte z = 1 de x^19 + y^19 + z^19 no factorHom3T). Devolve o
// proprio polinomio como unico fator; a validacao do tryAccept
// confere lc * produto == c.
template <typename T> inline bool Engine::factorSumPow2T(const std::vector<std::vector<T>>& c,
                                                 T& lc, std::vector<std::vector<std::vector<T>>>& fac) {
    int nx = -1, ny = -1, nTerms = 0;
    T cx = T(0), cy = T(0), cc = T(0);
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j) {
            if (c[i][j] == T(0)) continue;
            ++nTerms;
            if (j == 0 && i > 0) { if (nx >= 0) return false; nx = static_cast<int>(i); cx = c[i][j]; }
            else if (i == 0 && j > 0) { if (ny >= 0) return false; ny = static_cast<int>(j); cy = c[i][j]; }
            else if (i == 0 && j == 0) { cc = c[i][j]; }
            else return false;
        }
    if (nTerms != 3 || nx < 2 || ny < 2 || cx == T(0) || cy == T(0) || cc == T(0)) return false;
    fac.clear();
    fac.push_back(c);
    lc = T(1);
    return true;
}
// Fatora um polinomio em x, y (grade 3D com z ausente): tenta o caso
// homogeneo, a substituicao monomial, os fatores lineares, os
// fatores quadraticos, os fatores cubicos, os fatores quarticos e
// os fatores quinticos e os fatores sexticos e os fatores septicos e os fatores octicos e os fatores nonicos e os fatores decicos e os
// fatores undecicos, e por fim a soma de potencias + constante (parte 72, irredutivel por Eisenstein);
// devolve o escalar lc e os fatores como grades 3D. Validacao: lc * produto dos fatores ==
// grade original, coeficiente a coeficiente (1e-6 da escala).
template <typename T> inline bool Engine::factorMul2T(const std::vector<std::vector<std::vector<T>>>& c3,
                                              T& lc, std::vector<std::vector<std::vector<std::vector<T>>>>& fac,
                                              T splitTol) {
    std::vector<std::vector<T>> c;
    c.assign(c3.size(), std::vector<T>());
    for (std::size_t i = 0; i < c3.size(); ++i) {
        std::size_t ny = 0;
        for (const auto& row : c3[i]) ny = std::max(ny, row.size());
        if (ny > 1) return false;  // z presente: fora desta parte
        c[i].assign(c3[i].size(), T(0));
        for (std::size_t j = 0; j < c3[i].size(); ++j) {
            if (c3[i][j].size() > 1) return false;
            if (!c3[i][j].empty()) c[i][j] = c3[i][j][0];
        }
    }
    ptrim2T(c);
    if (c.empty()) return false;
    // (parte 43b) Fallback com validacao final (regressao da parte 43):
    // a cadeia antiga aceitava o primeiro caminho que retornasse true
    // e so validava no fim — se a validacao falhasse, o factorMul2T
    // retornava false sem tentar os caminhos seguintes. Com a parte 43
    // o factorQuad2T passou a extrair uma quadratica espuria em
    // (x^9+y^9+1e9)*(x+y+11) e nas fatias 2D de (x^9+y^9+z^9)*(x+y+z+1)
    // (o DK em long double / polimento longo mudou as raizes da sonda
    // e a divisao exata 1e-9 aceita a quadratica), e a nonic — que
    // fatora esses casos — nunca era tentada. Agora cada caminho e
    // aceito so se passar na validacao final (lc * produto == c3);
    // senao cai-se para o proximo caminho. A ordem dos caminhos nao
    // muda, e um caminho que validava antes continua sendo o primeiro
    // aceito (a validacao e a mesma de antes, so que por tentativa).
    auto tryAccept = [&](T lcTry, std::vector<std::vector<std::vector<T>>> fac2) -> bool {
        if (fac2.empty()) return false;
    // Ordem canonica dos fatores (parte 28): o ponto exato do flip
    // padrao/preciso localizado. A ordem em que os fatores sao
    // descobertos depende da ordem dos candidatos nas sondas, e
    // cada caminho *CandsAt2T ordena seus candidatos com
    // std::sort sobre os coeficientes brutos (ex.: quarticCandsAt2T
    // ordena std::array<T,4> {b,c,d,e} por < exato). Coeficientes
    // verdadeiramente iguais — ex.: b = 0 em x^4+y^4+1 e em
    // x^4+y^4+2, ou c = q1+q2+p1*p2 = 2-2 com fl(sqrt(2)^2) =
    // 2.0000000000000004 em double — carregam ruido de
    // interpolacao/raiz (~1e-16 em double, ~1e-19 em long double),
    // e a comparacao estrita decide a ordem pelo ruido: o primeiro
    // candidato da lista vence a cadeia de sondas e vira o fator
    // k=1, que flipava nos caminhos pares (quartico 4, sextico 6,
    // octico 8 coeficientes interpolados; 6, 8 e 10 sondas) e nao
    // nos impares (bilinear 3, quintico 5, septico 7). Os valores
    // estavam certos nos dois modos — so a ordem trocava. Fix:
    // ordenar a lista final por uma chave canonica quantizada a
    // 1e-9 relativo (muito acima do ruido ~1e-15, muito abaixo de
    // qualquer diferenca real entre fatores distintos), com
    // desempate exato so para fatores iguais ate 1e-9 (na pratica,
    // multiplicidade — mesmo valor). A ordem do k-esimo fator fica
    // independente do modo em todos os caminhos, presentes e
    // futuros, sem tocar na cadeia de sondas.
    {
        auto coefAt = [](const std::vector<std::vector<T>>& g, std::size_t i, std::size_t j) {
            if (i >= g.size() || j >= g[i].size()) return T(0);
            return g[i][j];
        };
        auto quantKey = [&](const std::vector<std::vector<T>>& g, T sc) {
            std::vector<long long> key;
            for (std::size_t i = 0; i < g.size(); ++i)
                for (std::size_t j = 0; j < g[i].size(); ++j) {
                    const long double q = (long double)g[i][j] / (1e-9L * (long double)sc);
                    long long v = q > 4.0e18L ? (long long)4e18 : (q < -4.0e18L ? -(long long)4e18 : llround(q));
                    key.push_back(v);
                }
            return key;
        };
        // Escala COMUM a lista (nao uma por fator: normalizar cada
        // fator pela sua propria escala igualaria os termos
        // constantes 1 e 2 de x^4+y^4+1 e x^4+y^4+2 — o primeiro
        // prototipo deste fix ordenou +2 antes de +1 por isso).
        T scAll = T(1);
        for (const auto& g : fac2)
            for (const auto& row : g) for (const T& v : row) scAll = std::max(scAll, std::abs(v));
        std::vector<std::vector<long long>> keys;
        keys.reserve(fac2.size());
        for (const auto& g : fac2) keys.push_back(quantKey(g, scAll));
        std::vector<std::size_t> idx(fac2.size());
        for (std::size_t i = 0; i < idx.size(); ++i) idx[i] = i;
        std::sort(idx.begin(), idx.end(), [&](std::size_t a, std::size_t b) {
            if (keys[a] != keys[b]) return keys[a] < keys[b];
            const std::size_t nR = std::max(fac2[a].size(), fac2[b].size());
            std::size_t nC = 0;
            for (const auto& g : {fac2[a], fac2[b]})
                for (const auto& row : g) nC = std::max(nC, row.size());
            for (std::size_t i = 0; i < nR; ++i)
                for (std::size_t j = 0; j < nC; ++j) {
                    const T va = coefAt(fac2[a], i, j), vb = coefAt(fac2[b], i, j);
                    if (va != vb) return va < vb;
                }
            return false;
        });
        std::vector<std::vector<std::vector<T>>> sorted;
        sorted.reserve(fac2.size());
        for (std::size_t i : idx) sorted.push_back(std::move(fac2[i]));
        fac2 = std::move(sorted);
    }
    std::vector<std::vector<std::vector<std::vector<T>>>> facTry;
    for (const auto& g : fac2) {
        std::vector<std::vector<std::vector<T>>> g3;
        g3.assign(g.size(), std::vector<std::vector<T>>());
        for (std::size_t i = 0; i < g.size(); ++i) {
            g3[i].assign(g[i].size(), std::vector<T>(1, T(0)));
            for (std::size_t j = 0; j < g[i].size(); ++j) g3[i][j][0] = g[i][j];
        }
        facTry.push_back(g3);
    }
    // Validacao: lc * produto dos fatores == c3.
    std::vector<std::vector<std::vector<T>>> prod{{{T(1)}}}, tmp;
    for (const auto& g : facTry) {
        if (!pmulGrid3T<T>(prod, g, tmp)) return false;
        prod = std::move(tmp);
    }
    std::vector<std::vector<std::vector<T>>> cc = c3;
    ptrim3T<T>(cc);
    ptrim3T<T>(prod);
    if (prod.size() != cc.size()) return false;
    const T sc = std::max(T(1), pnorm3T<T>(cc));
    for (std::size_t i = 0; i < cc.size(); ++i) {
        if (prod[i].size() != cc[i].size()) return false;
        for (std::size_t j = 0; j < cc[i].size(); ++j) {
            if (prod[i][j].size() != cc[i][j].size()) return false;
            for (std::size_t k = 0; k < cc[i][j].size(); ++k)
                if (std::abs(lcTry * prod[i][j][k] - cc[i][j][k]) > T(1e-6) * sc) return false;
        }
    }
    lc = lcTry;
    fac = std::move(facTry);
    return true;
    };
    using PathFn = bool (*)(const std::vector<std::vector<T>>&, T&, std::vector<std::vector<std::vector<T>>>&);
    static const PathFn paths[] = { &factorHom2T<T>, &factorMono2T<T>, &factorLin2T<T>, &factorQuad2T<T>, &factorBilinear2T<T>, &factorCubic2T<T>, &factorQuartic2T<T>, &factorQuintic2T<T>, &factorSextic2T<T>, &factorSeptic2T<T>, &factorOctic2T<T> };
    for (PathFn p : paths) {
        std::vector<std::vector<std::vector<T>>> try2;
        T tryLc;
        if (!p(c, tryLc, try2)) continue;
        if (tryAccept(tryLc, std::move(try2))) return true;
    }
    // Nonico/decico fora da tabela de ponteiros (o portao do split
    // e parametro, nao cabe no tipo PathFn): mesma ordem de antes
    // (nonico, depois decico), com a tolerancia recebida.
    {
        std::vector<std::vector<std::vector<T>>> try2;
        T tryLc;
        if (factorNonic2T<T>(c, tryLc, try2, splitTol) && tryAccept(tryLc, std::move(try2))) return true;
    }
    {
        std::vector<std::vector<std::vector<T>>> try2;
        T tryLc;
        if (factorDecic2T<T>(c, tryLc, try2, splitTol) && tryAccept(tryLc, std::move(try2))) return true;
    }
    // Undecico (parte 46): mesma ordem — depois do decico.
    {
        std::vector<std::vector<std::vector<T>>> try2;
        T tryLc;
        if (factorUndecic2T<T>(c, tryLc, try2, splitTol) && tryAccept(tryLc, std::move(try2))) return true;
    }
    // (parte 72) Soma de potencias + constante: irredutivel por
    // Eisenstein; so dispara quando nenhum caminho acima fatorou, entao
    // nunca sombreia uma fatoracao existente — so converte erro em 1.
    {
        std::vector<std::vector<std::vector<T>>> try2;
        T tryLc;
        if (factorSumPow2T<T>(c, tryLc, try2) && tryAccept(tryLc, std::move(try2))) return true;
    }
    return false;
}
// Numero de fatores irredutiveis de um polinomio multivariado em x,
// y (contando multiplicidade); -1 quando nao fatora por esta parte.
template <typename T> inline int Engine::factorCountMul2T(Id f) const {
    std::vector<std::vector<std::vector<T>>> c;
    if (!polyCoef3T<T>(f, c)) return -1;
    T lc;
    std::vector<std::vector<std::vector<std::vector<T>>>> fac;
    if (!factorMul2T<T>(c, lc, fac)) return -1;
    return static_cast<int>(fac.size());
}
// factor(f[,k]) para polinomio multivariado em x, y: tenta primeiro
// o separavel (parte 15) e depois o homogeneo/monomial desta parte;
// em 3 variaveis, tenta ainda o homogeneo (parte 31).
// Mesma semantica do factorRatSep3T.
template <typename T> inline Id Engine::factorRatMulT(Id f, int k) {
    Id r = factorRatSep3T<T>(f, k);
    if (k >= 0) { if (r != NIL) return r; }
    else if (r != f) return r;
    std::vector<std::vector<std::vector<T>>> c;
    if (!polyCoef3T<T>(f, c)) return k < 0 ? f : NIL;
    T lc;
    std::vector<std::vector<std::vector<std::vector<T>>>> fac;
    if (!factorMul2T<T>(c, lc, fac) && !factorHom3T<T>(c, lc, fac) && !factorNonHom3T<T>(c, lc, fac)) return k < 0 ? f : NIL;
    if (k == 0) return cst(T(fac.size()));
    if (k >= 1) {
        if (k > static_cast<int>(fac.size())) return NIL;
        return fromCoef3T<T>(fac[static_cast<std::size_t>(k) - 1]);
    }
    Id rr = cst(lc);
    for (const auto& g : fac) rr = mul(rr, fromCoef3T<T>(g));
    return rr;
}
template <typename T> inline int Engine::factorCountMulT(Id f) const {
    int n = factorCountSep3T<T>(f);
    if (n >= 0) return n;
    n = factorCountMul2T<T>(f);
    if (n >= 0) return n;
    n = factorCountHom3T<T>(f);
    if (n >= 0) return n;
    return factorCountNonHom3T<T>(f);
}
// ======== item 11 (nucleo algebrico), parte 31: fatoracao em 3 variaveis — polinomios homogeneos ========
// factor(f[,k]) para polinomios homogeneos em x, y, z: P homogeneo de
// grau total d (1 <= d <= 20). Extrai o prefator monomial x^a*y^b*z^c
// (menores expoentes); o resto S e homogeneo de grau d' e tem termo com
// k = 0, entao S(x,y,1) tem grau total exato d' e fatora pelo maquinario
// 2D (factorMul2T, que devolve o proprio polinomio como um unico fator
// quando irredutivel); cada fator Q(x,y) e re-homogeneizado ao seu
// proprio grau total (Q~(x,y,z) = sum q_ij x^i y^j z^(d_Q-i-j)) e
// lc * x^a*y^b*z^c * prod Q~ == P, pois um polinomio homogeneo e
// determinado pelo seu corte z = 1 e nenhum fator de S e divisivel por
// z (o menor k de S e 0). Casos: (x+y+z)(x-y+z), (x+y+z)^3,
// x^3+y^3+z^3-3xyz = (x+y+z)(x^2+y^2+z^2-xy-yz-zx), x(x+z)^2,
// z(x+y+z), x^2-z^2 = (x-z)(x+z), xyz, (x^2-y^2)(y^2-z^2),
// x^3+y^3+z^3 e x^2+y^2+z^2 irredutiveis (1 fator). Nao cobre
// homogeneos cujo corte S(x,y,1) tenha fator de grau > 10 em x/y
// (ex.: x^10+y^10+z^10) nem polinomios nao-homogeneos em 3 variaveis
// (proxima parte). Validacao: lc * produto dos fatores == grade
// original, coeficiente a coeficiente (tolerancia 1e-6 da escala).
// Nao e a regra de partes polinomial proibida (rodadas 7/8) — e algebra
// de polinomios, sem expansao que cancele. Guardas: grau total <= 20.
template <typename T> inline bool Engine::factorHom3T(const std::vector<std::vector<std::vector<T>>>& c3,
                                              T& lc, std::vector<std::vector<std::vector<std::vector<T>>>>& fac) {
    std::vector<std::vector<std::vector<T>>> c = c3;
    ptrim3T<T>(c);
    if (c.empty()) return false;
    int d = -1;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k)
                if (c[i][j][k] != T(0)) d = std::max(d, static_cast<int>(i + j + k));
    if (d < 1 || d > 20) return false;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k)
                if (c[i][j][k] != T(0) && static_cast<int>(i + j + k) != d) return false;
    int a = 1 << 28, b = 1 << 28, cz = 1 << 28;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k)
                if (c[i][j][k] != T(0)) {
                    a = std::min(a, static_cast<int>(i));
                    b = std::min(b, static_cast<int>(j));
                    cz = std::min(cz, static_cast<int>(k));
                }
    // S = P / (x^a y^b z^cz), homogeneo de grau d' = d-a-b-cz.
    const int dp = d - a - b - cz;
    std::size_t ny = 0, nz = 0;
    for (const auto& pl : c) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
    std::vector<std::vector<std::vector<T>>> s(c.size() - static_cast<std::size_t>(a),
        std::vector<std::vector<T>>(ny - static_cast<std::size_t>(b), std::vector<T>(nz - static_cast<std::size_t>(cz), T(0))));
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k)
                if (c[i][j][k] != T(0))
                    s[i - static_cast<std::size_t>(a)][j - static_cast<std::size_t>(b)][k - static_cast<std::size_t>(cz)] = c[i][j][k];
    ptrim3T<T>(s);
    fac.clear();
    if (dp == 0) {  // P = lc * x^a y^b z^cz
        lc = s[0][0][0];
    } else {
        // Corte z = 1 de S como grade 3D de dimensao z 1, para o
        // maquinario 2D (factorMul2T recusa z presente, mas aceita
        // z-dim 1: e o corte). O corte SOMA sobre k (z = 1), nao
        // fatia k = 0: o termo 2*x*z de (x+y+z)(x-y+z) = x^2+2xz+z^2-y^2
        // vira 2*x no corte x^2+2x+1-y^2.
        std::vector<std::vector<std::vector<T>>> g3;
        g3.assign(s.size(), std::vector<std::vector<T>>());
        for (std::size_t i = 0; i < s.size(); ++i) {
            g3[i].assign(s[i].size(), std::vector<T>(1, T(0)));
            for (std::size_t j = 0; j < s[i].size(); ++j)
                for (const T& v : s[i][j]) g3[i][j][0] += v;
        }
        std::vector<std::vector<std::vector<std::vector<T>>>> fac3;
        if (!factorMul2T<T>(g3, lc, fac3)) return false;
        for (const auto& g : fac3) {
            int dq = -1;
            for (std::size_t i = 0; i < g.size(); ++i)
                for (std::size_t j = 0; j < g[i].size(); ++j)
                    for (std::size_t k = 0; k < g[i][j].size(); ++k)
                        if (g[i][j][k] != T(0)) dq = std::max(dq, static_cast<int>(i + j));
            if (dq < 0) return false;
            std::vector<std::vector<std::vector<T>>> h(static_cast<std::size_t>(dq) + 1,
                std::vector<std::vector<T>>(static_cast<std::size_t>(dq) + 1,
                    std::vector<T>(static_cast<std::size_t>(dq) + 1, T(0))));
            for (std::size_t i = 0; i < g.size(); ++i)
                for (std::size_t j = 0; j < g[i].size(); ++j)
                    for (std::size_t k = 0; k < g[i][j].size(); ++k)
                        if (g[i][j][k] != T(0))
                            h[i][j][static_cast<std::size_t>(dq) - i - j] = g[i][j][k];
            ptrim3T<T>(h);
            fac.push_back(std::move(h));
        }
    }
    // Prefator monomial como fatores x, y, z.
    const std::vector<std::vector<std::vector<T>>> fx{{{T(0)}}, {{T(1)}}};
    const std::vector<std::vector<std::vector<T>>> fy{{{T(0)}, {T(1)}}};
    const std::vector<std::vector<std::vector<T>>> fz{{{T(0), T(1)}}};
    for (int t = 0; t < a; ++t) fac.push_back(fx);
    for (int t = 0; t < b; ++t) fac.push_back(fy);
    for (int t = 0; t < cz; ++t) fac.push_back(fz);
    if (fac.empty()) return false;
    // Ordem canonica dos fatores (parte 28, adaptada a 3D): mesma
    // chave quantizada a 1e-9 relativo sobre a grade 3D, com desempate
    // exato — a ordem do k-esimo fator fica independente do modo.
    {
        auto coefAt = [](const std::vector<std::vector<std::vector<T>>>& g, std::size_t i, std::size_t j, std::size_t k) {
            if (i >= g.size() || j >= g[i].size() || k >= g[i][j].size()) return T(0);
            return g[i][j][k];
        };
        auto quantKey = [&](const std::vector<std::vector<std::vector<T>>>& g, T sc) {
            std::vector<long long> key;
            for (std::size_t i = 0; i < g.size(); ++i)
                for (std::size_t j = 0; j < g[i].size(); ++j)
                    for (std::size_t k = 0; k < g[i][j].size(); ++k) {
                        const long double q = (long double)g[i][j][k] / (1e-9L * (long double)sc);
                        long long v = q > 4.0e18L ? (long long)4e18 : (q < -4.0e18L ? -(long long)4e18 : llround(q));
                        key.push_back(v);
                    }
            return key;
        };
        T scAll = T(1);
        for (const auto& g : fac)
            for (const auto& pl : g) for (const auto& row : pl) for (const T& v : row) scAll = std::max(scAll, std::abs(v));
        std::vector<std::vector<long long>> keys;
        keys.reserve(fac.size());
        for (const auto& g : fac) keys.push_back(quantKey(g, scAll));
        std::vector<std::size_t> idx(fac.size());
        for (std::size_t i = 0; i < idx.size(); ++i) idx[i] = i;
        std::sort(idx.begin(), idx.end(), [&](std::size_t p, std::size_t q) {
            if (keys[p] != keys[q]) return keys[p] < keys[q];
            const std::size_t nX = std::max(fac[p].size(), fac[q].size());
            std::size_t nY = 0, nZ = 0;
            for (const auto& g : {fac[p], fac[q]})
                for (const auto& pl : g) { nY = std::max(nY, pl.size()); for (const auto& row : pl) nZ = std::max(nZ, row.size()); }
            for (std::size_t i = 0; i < nX; ++i)
                for (std::size_t j = 0; j < nY; ++j)
                    for (std::size_t k = 0; k < nZ; ++k) {
                        const T va = coefAt(fac[p], i, j, k), vb = coefAt(fac[q], i, j, k);
                        if (va != vb) return va < vb;
                    }
            return false;
        });
        std::vector<std::vector<std::vector<std::vector<T>>>> sorted;
        sorted.reserve(fac.size());
        for (std::size_t i : idx) sorted.push_back(std::move(fac[i]));
        fac = std::move(sorted);
    }
    // Validacao: lc * produto dos fatores == c3.
    std::vector<std::vector<std::vector<T>>> prod{{{T(1)}}}, tmp;
    for (const auto& g : fac) {
        if (!pmulGrid3T<T>(prod, g, tmp)) return false;
        prod = std::move(tmp);
    }
    std::vector<std::vector<std::vector<T>>> cc = c3;
    ptrim3T<T>(cc);
    ptrim3T<T>(prod);
    if (prod.size() != cc.size()) return false;
    const T sc = std::max(T(1), pnorm3T<T>(cc));
    for (std::size_t i = 0; i < cc.size(); ++i) {
        if (prod[i].size() != cc[i].size()) return false;
        for (std::size_t j = 0; j < cc[i].size(); ++j) {
            if (prod[i][j].size() != cc[i][j].size()) return false;
            for (std::size_t k = 0; k < cc[i][j].size(); ++k)
                if (std::abs(lc * prod[i][j][k] - cc[i][j][k]) > T(1e-6) * sc) return false;
        }
    }
    return true;
}
// Numero de fatores irredutiveis de um polinomio homogeneo em x, y, z
// (contando multiplicidade); -1 quando nao fatora por esta parte.
template <typename T> inline int Engine::factorCountHom3T(Id f) const {
    std::vector<std::vector<std::vector<T>>> c;
    if (!polyCoef3T<T>(f, c)) return -1;
    T lc;
    std::vector<std::vector<std::vector<std::vector<T>>>> fac;
    if (!factorHom3T<T>(c, lc, fac)) return -1;
    return static_cast<int>(fac.size());
}
// ======== item 11 (nucleo algebrico), parte 32: fatoracao em 3 variaveis — polinomios nao-homogeneos ========
// factor(f[,k]) para polinomios nao-homogeneos em x, y, z, por
// fatiamento em z + interpolacao: P de grau total d (1 <= d <= 18).
// Extrai o prefator monomial x^a*y^b*z^c (menores expoentes) como na
// parte 31; o resto S tem grau em z dz <= d. Para fatias z = zj
// (inteiros 0, 1, 2, ...), S(x,y,zj) fatora pelo maquinario 2D
// (factorMul2T); cada fator de fatia e renormalizado pelo seu
// coeficiente-lider em x (slot (dx, j0): maior i com coeficiente
// nao-nulo, menor j nele) e os fatores sao casados entre fatias por
// permutacao de menor distancia entre os vetores de coeficientes
// normalizados; cada coeficiente e interpolado em z por
// interpNewtonT (dz+1 fatias) e o escalar m(zj) = lc_j * prod s_jt
// interpola o fator M(z) em z puro (fatorado pelo factorPolyT quando
// nao-constante — ex.: (z^2+1)(x+y+z)). Casos: (x+y+z+1)(x-y+z+2),
// (x+y+z+1)^2, (x^2+y+z)(x^2-y+z+1), (x+y+1)(x+y+z), (z^2+1)(x+y+z),
// (x+y+z+1)(x+2y+3z+4), x^2+y^2+z^2+x+1 irredutivel (1 fator),
// (z+1)*x+y irredutivel (1 fator — o slot constante e o (0,1) = 1).
// Limite: cada fator precisa ter ao menos um coeficiente constante
// em z (quase sempre verdade — ex.: o coeficiente de y em
// (z+1)x+y); a escolha do slot e arbitrada pela validacao do
// produto, tentando os candidatos em ordem ate 256 combinacoes.
// Tambem fora: fatias 2D que o maquinario 2D nao fatora (ex.:
// (x^2+y+1)(x+y+1), gap do caminho cubico 2D) e grau total > 18.
// Validacao: lc * produto dos fatores == grade original,
// coeficiente a coeficiente (tolerancia 1e-6 da escala). Nao e a
// regra de partes polinomial proibida (rodadas 7/8) — e algebra de
// polinomios, sem expansao que cancele. Guardas: grau total <= 18.
// (parte 73) Soma de potencias 3D + constante: a*x^n + b*y^m + c*z^p + C,
// a,b,c,C != 0, n,m,p >= 2, exatamente 4 termos — IRREDUTIVEL sobre C por
// Eisenstein em duas etapas: Q = b*y^m + c*z^p + C e irredutivel em
// C[y,z] (Eisenstein em y sobre C[z] no primo (z-gamma), gamma^p = -C/c
// != 0: o termo constante c*z^p + C entra no primo exatamente uma vez,
// pois c*z^p + C = c*(z^p - gamma^p) e o cofator em z = gamma vale
// c*p*gamma^(p-1) != 0), logo Q e primo em C[y,z]; e P = a*x^n + Q e
// Eisenstein em x sobre C[y,z] no primo (Q). Vale com quaisquer
// sinais/coeficientes nao-nulos. Cobre x^19 + y^19 + z^19 + 1, que o
// factorNonHom3T nao fecha: as 13 fatias 2D fatoram em 1 cada
// (irredutiveis, parte 72), mas o teto refinado nRef = 20 exige 20
// fatias. Devolve o proprio polinomio como unico fator (lc = 1); o
// produto e exatamente a grade de entrada. Analogo 3D do factorSumPow2T
// (parte 72).
template <typename T> inline bool Engine::factorSumPow3T(const std::vector<std::vector<std::vector<T>>>& c3,
                                                 T& lc, std::vector<std::vector<std::vector<std::vector<T>>>>& fac) {
    int nx = -1, ny = -1, nz = -1, nTerms = 0;
    T cx = T(0), cy = T(0), cz = T(0), cc = T(0);
    for (std::size_t i = 0; i < c3.size(); ++i)
        for (std::size_t j = 0; j < c3[i].size(); ++j)
            for (std::size_t k = 0; k < c3[i][j].size(); ++k) {
                if (c3[i][j][k] == T(0)) continue;
                ++nTerms;
                if (j == 0 && k == 0 && i > 0) { if (nx >= 0) return false; nx = static_cast<int>(i); cx = c3[i][j][k]; }
                else if (i == 0 && k == 0 && j > 0) { if (ny >= 0) return false; ny = static_cast<int>(j); cy = c3[i][j][k]; }
                else if (i == 0 && j == 0 && k > 0) { if (nz >= 0) return false; nz = static_cast<int>(k); cz = c3[i][j][k]; }
                else if (i == 0 && j == 0 && k == 0) { cc = c3[i][j][k]; }
                else return false;
            }
    if (nTerms != 4 || nx < 2 || ny < 2 || nz < 2 || cx == T(0) || cy == T(0) || cz == T(0) || cc == T(0)) return false;
    fac.clear();
    fac.push_back(c3);
    lc = T(1);
    return true;
}
template <typename T> inline bool Engine::factorNonHom3T(const std::vector<std::vector<std::vector<T>>>& c3,
                                                 T& lc, std::vector<std::vector<std::vector<std::vector<T>>>>& fac) {
    std::vector<std::vector<std::vector<T>>> c = c3;
    ptrim3T<T>(c);
    if (c.empty()) return false;
    int d = -1, dz = -1;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k)
                if (c[i][j][k] != T(0)) {
                    d = std::max(d, static_cast<int>(i + j + k));
                    dz = std::max(dz, static_cast<int>(k));
                }
    if (d < 1 || d > 20 || dz < 1) return false;
    // (parte 73) Soma de potencias 3D + constante, irredutivel por
    // Eisenstein (ver factorSumPow3T): tenta antes da varredura de
    // fatias — as fatias fatoram em 1 cada mas nunca bastam (nRef = 20
    // exige 20, so ha 13), e o caminho custaria ~5 s de erro. So
    // converte erro em 1: o polinomio e irredutivel, entao nenhum
    // caminho anterior poderia fatora-lo de verdade.
    if (factorSumPow3T<T>(c, lc, fac)) return true;
    // (parte 50) Orcamento para d >= 19: o teto 18->20 destrava o 3D
    // nao-homogeneo de grau 19-20, mas as fatias 2D com constante
    // grande travam o CLI: a fatia zj=+-3 de
    // (x^10+y^10+z^10+1)*(x^9+y^9+z^9+1) (constante da fatia
    // ~1,2e9) leva >90 s no factorMul2T, e a de zj=+-4 (~1,1e12)
    // tambem; ja as fatias com um so fator de constante grande
    // (ex.: (x^10+y^10+59050)*(x^9+y^9+1), constante 59050) fecham
    // em ~0,3 s. Duas protecoes, ambas medidas nesta rodada:
    // (a) fatias com d >= 19 e |constante| > 1e9 sao puladas — as
    // fatias seguras medidas ficam <= 3,6e8 e as que travam >=
    // 1,2e9; os casos de d <= 18 nao sao tocados (o 3D n=11 tem
    // fatias com constante ~2,5e9 e funciona). Sem fatias boas o
    // bastante o caminho devolve false (erro limpo), nunca trava.
    // (b) prazo por chamada, checado antes de cada fatia,
    // para limitar a varredura quando as fatias falham devagar
    // (10 s no padrao; 60 s no preciso — ver parte 54 no local
    // da checagem).
    const auto t0 = std::chrono::steady_clock::now();
    const bool bigD = d >= 19;
    int a = 1 << 28, b = 1 << 28, cz = 1 << 28;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k)
                if (c[i][j][k] != T(0)) {
                    a = std::min(a, static_cast<int>(i));
                    b = std::min(b, static_cast<int>(j));
                    cz = std::min(cz, static_cast<int>(k));
                }
    std::size_t ny = 0, nz = 0;
    for (const auto& pl : c) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
    std::vector<std::vector<std::vector<T>>> s(c.size() - static_cast<std::size_t>(a),
        std::vector<std::vector<T>>(ny - static_cast<std::size_t>(b), std::vector<T>(nz - static_cast<std::size_t>(cz), T(0))));
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k)
                if (c[i][j][k] != T(0))
                    s[i - static_cast<std::size_t>(a)][j - static_cast<std::size_t>(b)][k - static_cast<std::size_t>(cz)] = c[i][j][k];
    ptrim3T<T>(s);
    // S constante: P = lc * x^a y^b z^cz.
    if (s.size() == 1 && s[0].size() == 1 && s[0][0].size() == 1) {
        if (a == 0 && b == 0 && cz == 0) return false;
        lc = s[0][0][0];
        fac.clear();
        const std::vector<std::vector<std::vector<T>>> fx{{{T(0)}}, {{T(1)}}};
        const std::vector<std::vector<std::vector<T>>> fy{{{T(0)}, {T(1)}}};
        const std::vector<std::vector<std::vector<T>>> fz{{{T(0), T(1)}}};
        for (int t = 0; t < a; ++t) fac.push_back(fx);
        for (int t = 0; t < b; ++t) fac.push_back(fy);
        for (int t = 0; t < cz; ++t) fac.push_back(fz);
        return true;
    }
    const int nNeed = dz + 1;  // fatias boas com a mesma contagem
    struct Slice { T z; T lc; std::vector<std::vector<std::vector<T>>> fac; };
    // (parte 71) Memo de fatias: a fatia 2D em zj depende so do
    // polinomio avaliado g3, nao de zj em si — quando g3 se repete
    // (ex.: polinomio par em z, onde as fatias em +k e -k sao
    // identicas bit a bit), reutiliza-se a fatoracao em vez de
    // refatorar. Comparacao exata da grade: so reusa quando o
    // polinomio avaliado e identico; a validacao do trySlots nao
    // muda. Corta ~metade do custo nos 3D pares em z.
    struct SliceMemo { std::vector<std::vector<std::vector<T>>> g3; T lc; std::vector<std::vector<std::vector<std::vector<T>>>> fac; };
    std::vector<SliceMemo> sliceMemo;
    std::vector<Slice> slices;
    std::vector<int> cntHist;
    // Fatias em z NEGATIVO tambem (parte 42): para n=9/n=10 as fatias
    // 2D de constante grande falham (z>=7/z>=6) ou desdobram (decic
    // em z>=9), entao as fatias z>=0 com contagem 2 sao so 8 — menos
    // que nNeed = dz+1 (10/11). Em z<0 o nonico/decico tem constante
    // (-k)^n e o linear (x+y+1-k), e as fatias fatoram em 2 (n=9:
    // -1,-2,-3,-4,-7,-8,-9,-10; n=10: -1..-7) — com elas ha fatias
    // de sobra. A interpolacao de Newton aceita nos negativos (nos
    // distintos); o casamento em cadeia e a validacao em dois niveis
    // do trySlots nao assumem zj >= 0.
    // (parte 48) Ordem das fatias por |zj| crescente (0, -1, 1, -2, 2,
    // ...): as fatias boas do 3D n=11 estao em |zj| pequeno (-7..6) e
    // as de |zj| grande alem de falharem sao cada vez mais caras
    // (zj=-13: 4,3 s; zj=16: 25 s — a constante zj^11 explode e a
    // cadeia undecica sofre). Na ordem antiga (-13..26) o loop
    // precisava de 13 fatias boas mas so achava 12 antes de entrar
    // na regiao cara, e nao terminava em 150 s. Com |zj| crescente
    // as 13 boas chegam em ~1,5 s e as caras nem sao tentadas. Os
    // conjuntos de fatias boas dos casos antigos mudam de ordem (e,
    // no n=10, de composicao: {+-1..+-6} em vez de {-7..-1,1..5}),
    // mas os nos ficam menores em modulo, o que reduz o ruido da
    // interpolacao em z; a validacao do trySlots continua guardando.
    std::vector<int> zord;
    for (int zj = -(dz + 1); zj <= 2 * dz + 2; ++zj) zord.push_back(zj);
    std::sort(zord.begin(), zord.end(), [](int u, int v) {
        const int au = u < 0 ? -u : u, av = v < 0 ? -v : v;
        if (au != av) return au < av;
        return u < v;
    });
    for (int zj : zord) {
        const T z = T(zj);
        std::vector<std::vector<std::vector<T>>> g3;
        g3.assign(s.size(), std::vector<std::vector<T>>());
        for (std::size_t i = 0; i < s.size(); ++i) {
            g3[i].assign(s[i].size(), std::vector<T>(1, T(0)));
            for (std::size_t j = 0; j < s[i].size(); ++j) {
                T v = T(0), pw = T(1);
                for (const T& cf : s[i][j]) { v += cf * pw; pw *= z; }
                g3[i][j][0] = v;
            }
        }
        // (parte 50) Orcamento: prazo por chamada e guarda de
        // constante da fatia (so d >= 19; ver o comentario no teto).
        // (parte 54) Prazo escalado pelo tipo: no modo preciso (long
        // double) cada fatia undecica custa ~4,5x a do padrao
        // (medido: fatia 2D C=362797057 leva 5,3 s no preciso vs
        // 1,2 s no padrao; o 3D undecico x nonico fecha em 32,3 s
        // no preciso vs 8,4 s no padrao), entao o prazo de 10 s
        // disparava antes da 12a fatia boa. 60 s no preciso
        // (margem ~85% sobre o medido, com a maquina quieta); 10 s
        // no padrao, inalterado. A guarda de constante do bigD
        // continua pulando as fatias patologicas conhecidas.
        // (parte 71) Orcamento 10 s -> 30 s no padrao e 60 s -> 120 s no
        // preciso: o 3D (x^10+y^10+z^10+1)*(x^10+y^10+z^10+2) precisa
        // de 11 fatias e as fatias decico x decico custam 0,1-12 s
        // cada (a cadeia decica explode quando C1 ~= C2: ~240
        // candidatos por sonda e sondas em |y| <= 2,5 onde y^10 << C,
        // entao os testes iniciais da cadeia quase nao podam); com a
        // memoizacao de fatias abaixo sao 6 fatias distintas, ~17 s
        // no padrao (~75 s no preciso, 4,5x). A guarda de constante
        // (1e15) continua pulando as fatias patologicas conhecidas.
        const double budget = std::is_same_v<T, long double> ? 120.0 : 30.0;
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() > budget) return false;
        // (parte 55) Guarda de constante afrouxada de 1e9 para 1e15:
        // o 1e9 da parte 50 protegia contra as fatias que travavam
        // (>90 s) antes dos consertos do DK (partes 51-55); com o
        // raio inicial apertado e a parada na escala das raizes, as
        // fatias decico x nonico com constante grande ficaram rapidas
        // (medido: zj=+-6, C1=6e7/C2=1e7, ~0,5 s). O caso 3D com z
        // nos dois fatores precisa das fatias ate |zj|=6 (constante
        // do produto 6,1e14) para juntar 11 fatias boas de contagem
        // 2 (zj=-1 desdobra em 6); 1e15 cobre |zj|<=6 e segue pulando
        // |zj|>=7 (1,1e16). O prazo por chamada continua protegendo
        // o CLI de fatias patologicas.
        if (bigD && !g3.empty() && !g3[0].empty() && !g3[0][0].empty()
            && std::abs(g3[0][0][0]) > T(1e15)) continue;
        T lcs;
        std::vector<std::vector<std::vector<std::vector<T>>>> facs;
        bool memoHit = false;
        for (const auto& mm : sliceMemo) {
            if (mm.g3 == g3) { lcs = mm.lc; facs = mm.fac; memoHit = true; break; }
        }
        if (memoHit) {
            Slice sl;
            sl.z = z; sl.lc = lcs;
            bool ok = true;
            for (const auto& g : facs) {
                std::vector<std::vector<T>> gg(g.size());
                for (std::size_t i = 0; i < g.size(); ++i) {
                    gg[i].assign(g[i].size(), T(0));
                    for (std::size_t j = 0; j < g[i].size(); ++j)
                        if (!g[i][j].empty()) gg[i][j] = g[i][j][0];
                }
                bool any = false;
                for (const auto& row : gg) for (const T& v : row) if (v != T(0)) any = true;
                if (!any) { ok = false; break; }
                sl.fac.push_back(std::move(gg));
            }
            if (ok) {
                slices.push_back(std::move(sl));
                const int nn = static_cast<int>(slices.back().fac.size());
                if (static_cast<int>(cntHist.size()) <= nn) cntHist.resize(static_cast<std::size_t>(nn) + 1, 0);
                if (++cntHist[static_cast<std::size_t>(nn)] >= nNeed) break;
            }
            continue;
        }
        // Fatias com o portao do split em 1e-9 (nao 5e-10): no uso
        // como fatia, o split espurio do -1e9 so desqualifica a
        // fatia (contagem 6, nao 2 — ela e descartada), e o que
        // importa e o conjunto de fatias boas. Com 5e-10 a fatia
        // z=-10 do 3D n=9 passava a contar 2 — com o fator nonico
        // ruidoso (~0,01-0,1 nos coeficientes espurios) — e entrava
        // no conjunto bom no lugar de z=2; a interpolacao em z
        // amplificava o ruido e a validacao do trySlots falhava, e
        // o 3D n=9 ia a erro (regressao da parte 44). Com 1e-9 o
        // conjunto bom volta a ser o de antes do aperto (-9..-1, 1,
        // 2). A validacao final do trySlots continua guardando a
        // correcao, por isso o portao mais frouxo aqui e seguro.
        // (parte 48) Retry com o portao do split em 5e-10 quando a
        // fatia falha em 1e-9: a fatia zj=-7 do 3D n=11 so fatora em
        // 5e-10 (em 1e-9 o factorMul2T falha) e ela e a 13a fatia boa
        // — sem ela o loop nunca fecha. O 1e-9 continua sendo a
        // primeira tentativa (preserva o 3D n=9 da parte 45, onde o
        // 5e-10 admite a fatia ruidosa z=-10); o retry so dispara
        // onde o 1e-9 falha, entao nao muda nenhum conjunto bom
        // atual. As fatias zj=-13..-8 do n=11 falham nos dois
        // portoes e seguem descartadas.
        if (!factorMul2T<T>(g3, lcs, facs, T(1e-9))) {
            if (!factorMul2T<T>(g3, lcs, facs, T(5e-10)) || facs.empty()) continue;
        } else if (facs.empty()) continue;
        sliceMemo.push_back(SliceMemo{g3, lcs, facs});  // (parte 71)
        Slice sl;
        sl.z = z; sl.lc = lcs;
        bool ok = true;
        for (const auto& g : facs) {
            std::vector<std::vector<T>> gg(g.size());
            for (std::size_t i = 0; i < g.size(); ++i) {
                gg[i].assign(g[i].size(), T(0));
                for (std::size_t j = 0; j < g[i].size(); ++j)
                    if (!g[i][j].empty()) gg[i][j] = g[i][j][0];
            }
            bool any = false;
            for (const auto& row : gg) for (const T& v : row) if (v != T(0)) any = true;
            if (!any) { ok = false; break; }
            sl.fac.push_back(std::move(gg));
        }
        if (!ok) continue;
        slices.push_back(std::move(sl));
        const int nn = static_cast<int>(slices.back().fac.size());
        if (static_cast<int>(cntHist.size()) <= nn) cntHist.resize(static_cast<std::size_t>(nn) + 1, 0);
        if (++cntHist[static_cast<std::size_t>(nn)] >= nNeed) break;
    }
    if (slices.empty()) return false;
    int nFac = -1, nBest = 0;
    for (int n = 0; n < static_cast<int>(cntHist.size()); ++n)
        if (cntHist[static_cast<std::size_t>(n)] > nBest) { nBest = cntHist[static_cast<std::size_t>(n)]; nFac = n; }
    if (nFac < 1 || nBest < 1) return false;
    std::vector<Slice> good;
    for (const auto& sl : slices)
        if (static_cast<int>(sl.fac.size()) == nFac) good.push_back(sl);
    if (good.empty()) return false;
    // (parte 56) O corte para nNeed acontece depois do casamento
    // (ver abaixo): quando ha menos fatias boas que nNeed, o teto
    // refinado pode bastar — o casamento em cadeia e prefixo-estavel,
    // entao casa-se com todas as fatias boas e corta-se depois.
    // Casamento entre fatias: permutacao de menor distancia total
    // entre os vetores de coeficientes BRUTOS (sem renormalizar
    // pela forma: o maquinario 2D devolve os fatores monicos em x,
    // entao a escala ja e comparavel entre fatias, e dividir pelo
    // maior coeficiente — que e o termo constante, o que mais deriva
    // com z — fazia (x+y+1) casar com (x+2y+2) em vez de (x+y+2)).
    // Distancia ponderada por (i+j+1)^2: os coeficientes de grau
    // alto em (x,y) — os mais estaveis em z — pesam mais que o
    // termo constante, que deriva ate dz por fatia. Em CADEIA — cada
    // fatia casa com a anterior, nao com a referencia. Forca bruta
    // ate 7 fatores, guloso acima.
    std::size_t nx = 0, nyy = 0;
    for (const auto& sl : good)
        for (const auto& g : sl.fac) { nx = std::max(nx, g.size()); for (const auto& row : g) nyy = std::max(nyy, row.size()); }
    auto flat = [&](const std::vector<std::vector<T>>& g) {
        std::vector<T> v(nx * nyy, T(0));
        for (std::size_t i = 0; i < g.size(); ++i)
            for (std::size_t j = 0; j < g[i].size(); ++j) v[i * nyy + j] = g[i][j];
        return v;
    };
    auto dist2 = [&](const std::vector<T>& u, const std::vector<T>& w) {
        long double num = 0, den = 1;
        for (std::size_t p = 0; p < u.size(); ++p) {
            const std::size_t i = nyy ? p / nyy : 0, j = nyy ? p % nyy : 0;
            const long double wt = (long double)(i + j + 1) * (long double)(i + j + 1);
            const long double du = (long double)u[p] - (long double)w[p];
            num += wt * du * du; den += wt * (long double)u[p] * (long double)u[p];
        }
        return num / den;
    };
    std::vector<std::vector<T>> prev;
    for (const auto& g : good[0].fac) prev.push_back(flat(g));
    // perm[m][t] = indice do fator da fatia m que casa com o fator t da referencia.
    std::vector<std::vector<int>> perm(good.size(), std::vector<int>(static_cast<std::size_t>(nFac), 0));
    for (int t = 0; t < nFac; ++t) perm[0][static_cast<std::size_t>(t)] = t;
    for (std::size_t m = 1; m < good.size(); ++m) {
        std::vector<std::vector<T>> cur;
        for (const auto& g : good[m].fac) cur.push_back(flat(g));
        std::vector<int> best(static_cast<std::size_t>(nFac), 0);
        long double bestCost = 1e300L;
        if (nFac <= 7) {
            std::vector<int> p(static_cast<std::size_t>(nFac));
            for (int t = 0; t < nFac; ++t) p[static_cast<std::size_t>(t)] = t;
            do {
                long double cost = 0;
                for (int t = 0; t < nFac; ++t) cost += dist2(prev[static_cast<std::size_t>(t)], cur[static_cast<std::size_t>(p[static_cast<std::size_t>(t)])]);
                if (cost < bestCost) { bestCost = cost; best = p; }
            } while (std::next_permutation(p.begin(), p.end()));
        } else {
            std::vector<char> used(static_cast<std::size_t>(nFac), 0);
            for (int t = 0; t < nFac; ++t) {
                long double bd = 1e300L; int bi = -1;
                for (int u = 0; u < nFac; ++u) if (!used[static_cast<std::size_t>(u)]) {
                    const long double dd = dist2(prev[static_cast<std::size_t>(t)], cur[static_cast<std::size_t>(u)]);
                    if (dd < bd) { bd = dd; bi = u; }
                }
                best[static_cast<std::size_t>(t)] = bi; used[static_cast<std::size_t>(bi)] = 1;
            }
        }
        perm[m] = best;
        std::vector<std::vector<T>> nprev(static_cast<std::size_t>(nFac));
        for (int t = 0; t < nFac; ++t) nprev[static_cast<std::size_t>(t)] = cur[static_cast<std::size_t>(best[static_cast<std::size_t>(t)])];
        prev = std::move(nprev);
    }
    // (parte 56) nNeed refinado: nNeed = dz+1 conta o grau em z do
    // PRODUTO, mas a interpolacao em z so precisa de (grau em z do
    // maior fator)+1 nos — e o grau em z de um fator e <= o seu grau
    // total, que e d menos a soma dos graus totais dos demais fatores.
    // Cada grau total e >= o grau (x,y) das suas fatias (fatiar so
    // apaga termos em z), entao com m_t = moda do grau (x,y) do fator
    // t nas fatias boas vale grau-z(F_t) <= d - soma_{u!=t} m_u. No
    // caso (x^10+y^10+z^10+1)*(x^9+y^9+z^9+1): dz = 19 (z^19 no
    // produto) pedia 20 fatias, mas so existem 11 boas (|zj| <= 6,
    // a guarda bigD pula o resto) — e o teto refinado e
    // max(19-9, 19-10)+1 = 11, exatamente as 11 que ha. A moda com
    // limiar 1e-9 relativo protege contra coeficiente espurio isolado
    // (que inflaria m_t e encolheria o teto); errar o teto para menos
    // so faz a validacao do trySlots falhar — nunca devolve fator
    // errado. Quando ja ha >= nNeed fatias, o comportamento antigo e
    // preservado bit a bit (corte em nNeed).
    if (static_cast<int>(good.size()) >= nNeed) {
        good.resize(static_cast<std::size_t>(nNeed));
    } else {
        std::vector<int> mt(static_cast<std::size_t>(nFac), 0);
        for (int t = 0; t < nFac; ++t) {
            int freq[32] = {0};
            for (std::size_t m = 0; m < good.size(); ++m) {
                const auto& g = good[m].fac[static_cast<std::size_t>(perm[m][static_cast<std::size_t>(t)])];
                T mx = T(0);
                for (const auto& row : g) for (const T& v : row) mx = std::max(mx, std::abs(v));
                const T thr = T(1e-9) * std::max(T(1), mx);
                int dg = 0;
                for (std::size_t i = 0; i < g.size(); ++i)
                    for (std::size_t j = 0; j < g[i].size(); ++j)
                        if (std::abs(g[i][j]) > thr) dg = std::max(dg, static_cast<int>(i + j));
                if (dg < 32) ++freq[dg];
            }
            int bestD = 0, bestC = -1;
            for (int dg2 = 0; dg2 < 32; ++dg2)
                if (freq[dg2] > bestC) { bestC = freq[dg2]; bestD = dg2; }
            mt[static_cast<std::size_t>(t)] = bestD;
        }
        int nRef = 1;
        for (int t = 0; t < nFac; ++t) {
            int ssum = 0;
            for (int u = 0; u < nFac; ++u) if (u != t) ssum += mt[static_cast<std::size_t>(u)];
            nRef = std::max(nRef, d - ssum + 1);
        }
        if (static_cast<int>(good.size()) < nRef) return false;
        good.resize(static_cast<std::size_t>(nRef));
    }
    // Normalizacao por slot: cada fator de fatia vem do maquinario
    // 2D ja normalizado (ex.: monico em x), entao um slot pode ser
    // 1 em todas as fatias por artefato da normalizacao — e esconder
    // que o coeficiente-lider verdadeiro varia com z (ex.: (z+1)x+y:
    // as fatias (x+y) e (x+y/2) sao monicas em x, mas o fator
    // verdadeiro tem coeficiente (1+z)). O slot certo e aquele cujo
    // coeficiente e constante no FATOR VERDADEIRO, o que nao se ve
    // nas fatias — por isso tenta-se cada slot candidato (posicoes
    // nao-nulas da fatia 0, i decrescente, j crescente, ate 4 por
    // fator, 256 combinacoes no maximo) e fica-se com a primeira
    // combinacao cuja validacao do produto passa. Sem combinacao
    // valida, a parte devolve false (erro claro, nunca valor errado).
    std::vector<std::vector<std::pair<int, int>>> cands(static_cast<std::size_t>(nFac));
    for (int t = 0; t < nFac; ++t) {
        const auto& g0 = good[0].fac[static_cast<std::size_t>(perm[0][static_cast<std::size_t>(t)])];
        for (int ii = static_cast<int>(g0.size()) - 1; ii >= 0 && cands[static_cast<std::size_t>(t)].size() < 4; --ii)
            for (std::size_t jj = 0; jj < g0[static_cast<std::size_t>(ii)].size() && cands[static_cast<std::size_t>(t)].size() < 4; ++jj)
                if (g0[static_cast<std::size_t>(ii)][jj] != T(0))
                    cands[static_cast<std::size_t>(t)].push_back({ii, static_cast<int>(jj)});
        if (cands[static_cast<std::size_t>(t)].empty()) return false;
    }
    std::vector<T> zs;
    for (const auto& sl : good) zs.push_back(sl.z);
    const T scS = std::max(T(1), pnorm3T<T>(s));
    // Tenta uma combinacao de slots: normaliza, interpola em z,
    // inclui M(z) e o prefator monomial, ordena e valida o produto.
    auto trySlots = [&](const std::vector<std::pair<int, int>>& slots,
                        std::vector<std::vector<std::vector<std::vector<T>>>>& outFac, T& outLc) -> bool {
        std::vector<std::vector<std::vector<std::vector<T>>>> nrmF(good.size());
        std::vector<std::vector<T>> svv(good.size(), std::vector<T>(static_cast<std::size_t>(nFac), T(0)));
        for (int t = 0; t < nFac; ++t) {
            const int si = slots[static_cast<std::size_t>(t)].first;
            const int sj = slots[static_cast<std::size_t>(t)].second;
            for (std::size_t m = 0; m < good.size(); ++m) {
                const auto& gg = good[m].fac[static_cast<std::size_t>(perm[m][static_cast<std::size_t>(t)])];
                if (static_cast<std::size_t>(si) >= gg.size() || static_cast<std::size_t>(sj) >= gg[static_cast<std::size_t>(si)].size()) return false;
                const T v = gg[static_cast<std::size_t>(si)][static_cast<std::size_t>(sj)];
                if (v == T(0)) return false;
                std::vector<std::vector<T>> g2 = gg;
                for (auto& row : g2) for (T& x : row) x /= v;
                nrmF[m].push_back(std::move(g2));
                svv[m][static_cast<std::size_t>(t)] = v;
            }
        }
        std::vector<std::vector<std::vector<std::vector<T>>>> facL;
        for (int t = 0; t < nFac; ++t) {
            std::vector<std::vector<std::vector<T>>> g(nx, std::vector<std::vector<T>>(nyy, std::vector<T>(static_cast<std::size_t>(nNeed), T(0))));
            for (std::size_t i = 0; i < nx; ++i)
                for (std::size_t j = 0; j < nyy; ++j) {
                    std::vector<T> vals;
                    for (std::size_t m = 0; m < good.size(); ++m) {
                        const auto& gg = nrmF[m][static_cast<std::size_t>(t)];
                        vals.push_back(i < gg.size() && j < gg[i].size() ? gg[i][j] : T(0));
                    }
                    const std::vector<T> cf = interpNewtonT<T>(zs, vals);
                    for (std::size_t k = 0; k < cf.size() && k < g[i][j].size(); ++k) g[i][j][k] = cf[k];
                }
            ptrimTol3T<T>(g, T(1e-12) * scS);
            if (g.empty()) return false;
            facL.push_back(std::move(g));
        }
        // Fator M(z) em z puro, a partir de m(zj) = lc_j * prod s_jt.
        {
            std::vector<T> mvals;
            for (std::size_t m = 0; m < good.size(); ++m) {
                T mv = good[m].lc;
                for (int t = 0; t < nFac; ++t) mv *= svv[m][static_cast<std::size_t>(t)];
                mvals.push_back(mv);
            }
            std::vector<T> mc = interpNewtonT<T>(zs, mvals);
            T scM = T(0);
            for (const T& v : mc) scM = std::max(scM, std::abs(v));
            for (T& v : mc) if (std::abs(v) <= T(1e-12) * std::max(T(1), scM)) v = T(0);
            while (!mc.empty() && mc.back() == T(0)) mc.pop_back();
            if (mc.empty()) return false;
            if (mc.size() > 1) {
                T lcM;
                std::vector<std::vector<T>> mfac;
                if (!factorPolyT<T>(mc, lcM, mfac)) return false;
                for (const auto& f1 : mfac) {
                    std::vector<std::vector<std::vector<T>>> g(1, std::vector<std::vector<T>>(1, f1));
                    facL.push_back(std::move(g));
                }
                (void)lcM;  // absorvido no lc global da validacao abaixo
            }
        }
        // Prefator monomial como fatores x, y, z.
        const std::vector<std::vector<std::vector<T>>> fx{{{T(0)}}, {{T(1)}}};
        const std::vector<std::vector<std::vector<T>>> fy{{{T(0)}, {T(1)}}};
        const std::vector<std::vector<std::vector<T>>> fz{{{T(0), T(1)}}};
        for (int t = 0; t < a; ++t) facL.push_back(fx);
        for (int t = 0; t < b; ++t) facL.push_back(fy);
        for (int t = 0; t < cz; ++t) facL.push_back(fz);
        if (facL.empty()) return false;
        // Ordem canonica dos fatores (parte 28, adaptada a 3D): mesma
        // chave quantizada a 1e-9 relativo sobre a grade 3D, com desempate
        // exato — a ordem do k-esimo fator fica independente do modo.
        {
            auto coefAt = [](const std::vector<std::vector<std::vector<T>>>& g, std::size_t i, std::size_t j, std::size_t k) {
                if (i >= g.size() || j >= g[i].size() || k >= g[i][j].size()) return T(0);
                return g[i][j][k];
            };
            auto quantKey = [&](const std::vector<std::vector<std::vector<T>>>& g, T sc) {
                std::vector<long long> key;
                for (std::size_t i = 0; i < g.size(); ++i)
                    for (std::size_t j = 0; j < g[i].size(); ++j)
                        for (std::size_t k = 0; k < g[i][j].size(); ++k) {
                            const long double q = (long double)g[i][j][k] / (1e-9L * (long double)sc);
                            long long v = q > 4.0e18L ? (long long)4e18 : (q < -4.0e18L ? -(long long)4e18 : llround(q));
                            key.push_back(v);
                        }
                return key;
            };
            T scAll = T(1);
            for (const auto& g : facL)
                for (const auto& pl : g) for (const auto& row : pl) for (const T& v : row) scAll = std::max(scAll, std::abs(v));
            std::vector<std::vector<long long>> keys;
            keys.reserve(facL.size());
            for (const auto& g : facL) keys.push_back(quantKey(g, scAll));
            std::vector<std::size_t> idx(facL.size());
            for (std::size_t i = 0; i < idx.size(); ++i) idx[i] = i;
            std::sort(idx.begin(), idx.end(), [&](std::size_t p, std::size_t q) {
                if (keys[p] != keys[q]) return keys[p] < keys[q];
                const std::size_t nX = std::max(facL[p].size(), facL[q].size());
                std::size_t nY = 0, nZ = 0;
                for (const auto& g : {facL[p], facL[q]})
                    for (const auto& pl : g) { nY = std::max(nY, pl.size()); for (const auto& row : pl) nZ = std::max(nZ, row.size()); }
                for (std::size_t i = 0; i < nX; ++i)
                    for (std::size_t j = 0; j < nY; ++j)
                        for (std::size_t k = 0; k < nZ; ++k) {
                            const T va = coefAt(facL[p], i, j, k), vb = coefAt(facL[q], i, j, k);
                            if (va != vb) return va < vb;
                        }
                return false;
            });
            std::vector<std::vector<std::vector<std::vector<T>>>> sorted;
            sorted.reserve(facL.size());
            for (std::size_t i : idx) sorted.push_back(std::move(facL[i]));
            facL = std::move(sorted);
        }
        // Validacao: outLc * produto dos fatores == c3.
        // checkProd calcula o produto, o lc (razao no maior |cc| com
        // produto nao-nulo) e o residuo maximo; aceita quando o
        // residuo fica abaixo de tolRel * sc. No tier 1 (estrito,
        // 1e-6, comportamento antigo) exige tamanhos exatos iguais;
        // no tier 2 a comparacao e indice a indice (ausente = 0).
        std::vector<std::vector<std::vector<T>>> cc = c3;
        ptrim3T<T>(cc);
        const T sc = std::max(T(1), pnorm3T<T>(cc));
        auto checkProd = [&](const std::vector<std::vector<std::vector<std::vector<T>>>>& fl,
                             T tolRel, bool strictSize, T& lcOut, T& resOut) -> bool {
            std::vector<std::vector<std::vector<T>>> pr{{{T(1)}}}, tp;
            for (const auto& g : fl) {
                if (g.empty()) return false;
                if (!pmulGrid3T<T>(pr, g, tp)) return false;
                pr = std::move(tp);
            }
            ptrim3T<T>(pr);
            T bestCc = T(0);
            bool haveLc = false;
            for (std::size_t i = 0; i < cc.size(); ++i)
                for (std::size_t j = 0; j < cc[i].size(); ++j)
                    for (std::size_t k = 0; k < cc[i][j].size(); ++k) {
                        const T pv = (i < pr.size() && j < pr[i].size() && k < pr[i][j].size()) ? pr[i][j][k] : T(0);
                        if (pv != T(0) && std::abs(cc[i][j][k]) > bestCc) { bestCc = std::abs(cc[i][j][k]); lcOut = cc[i][j][k] / pv; haveLc = true; }
                    }
            if (!haveLc) return false;
            resOut = T(0);
            const std::size_t nX = std::max(cc.size(), pr.size());
            for (std::size_t i = 0; i < nX; ++i) {
                const std::size_t nY = std::max(i < cc.size() ? cc[i].size() : std::size_t(0),
                                                i < pr.size() ? pr[i].size() : std::size_t(0));
                for (std::size_t j = 0; j < nY; ++j) {
                    const std::size_t nZ = std::max((i < cc.size() && j < cc[i].size()) ? cc[i][j].size() : std::size_t(0),
                                                    (i < pr.size() && j < pr[i].size()) ? pr[i][j].size() : std::size_t(0));
                    for (std::size_t k = 0; k < nZ; ++k) {
                        const T cv = (i < cc.size() && j < cc[i].size() && k < cc[i][j].size()) ? cc[i][j][k] : T(0);
                        const T pv = (i < pr.size() && j < pr[i].size() && k < pr[i][j].size()) ? pr[i][j][k] : T(0);
                        resOut = std::max(resOut, std::abs(lcOut * pv - cv));
                    }
                }
            }
            if (strictSize) {
                if (pr.size() != cc.size()) return false;
                for (std::size_t i = 0; i < cc.size(); ++i) {
                    if (pr[i].size() != cc[i].size()) return false;
                    for (std::size_t j = 0; j < cc[i].size(); ++j)
                        if (pr[i][j].size() != cc[i][j].size()) return false;
                }
            }
            return resOut <= tolRel * sc;
        };
        T lcL = T(0), resL = T(0);
        if (checkProd(facL, T(1e-6), true, lcL, resL)) { outFac = std::move(facL); outLc = lcL; return true; }
        // Tier 2 (parte 41): validacao relaxada + limpeza do ruido
        // herdado das fatias 2D. Quando a sonda y0=-1 tem raizes quase
        // coincidentes, o fator 2D de cada fatia carrega coeficientes
        // espurios ~1e-5 (medido: [x^0 y^1] = 1,57e-5 na fatia z=7 do
        // septico) e a interpolacao em z amplifica para ~1e-4..4e-4
        // no fator 3D — acima do portao estrito 1e-6*sc (residuo do
        // produto 6,4e-3 em (x^7+y^7+z^7)*(x+y+z+1), com dz=8 e 9
        // fatias). O tier 2 so tenta quando o residuo pre-limpeza e
        // <= 2e-2*sc (uma combinacao errada de slots difere por O(1),
        // nao por 1e-2) e zera, em cada fator, os coeficientes ate o
        // limiar min(3*eta, 10% da escala do fator), onde eta = resL /
        // escala do produto dos demais fatores estima o ruido nos
        // coefs deste fator: o limiar e a escala do ruido, nao da
        // magnitude — por isso nao zera coeficientes genuinos 1 quando
        // a escala e grande (a armadilha da limpeza 1e-9 revertida na
        // parte 40). Medido em (x^7+y^7+z^7)*(x+y+z+1): espurio maior
        // 5,3e-3 com eta = 3,2e-3, e o erro genuino maior (y^7) e
        // 3,7e-5 — ha um vao limpo entre ruido e sinal. O produto
        // limpo tem que passar no portao relaxado 1e-3*sc; senao a
        // combinacao e rejeitada como antes.
        // (parte 43b) Portao de entrada 2e-2 -> 5e-2: as mudancas da
        // parte 43 no DK (avaliacao em long double, polimento de
        // Newton de 60 passos) elevaram o ruido das grades 2D das
        // fatias — os fatores nonicos passam a carregar coeficientes
        // espurios ~1e-3 absolutos (antes ~1e-5, parte 41), e a
        // interpolacao em z os amplia para residuo do produto 0,032
        // em (x^9+y^9+z^9)*(x+y+z+1) (medido) — acima do portao
        // antigo, mas ainda 30x abaixo de O(1), que e o quanto uma
        // combinacao errada de slots difere. A limpeza abaixo (que
        // zera ate min(3*eta, 10% da escala)) remove esses espurios
        // e o produto limpo continua tendo de passar no portao
        // relaxado 1e-3*sc — o portao de entrada so decide tentar.
        if (resL > T(5e-2) * sc) return false;
        auto facS = facL;
        std::vector<T> mxF;
        for (const auto& g : facS) {
            T mx = T(0);
            for (const auto& pl : g) for (const auto& row : pl) for (const T& v : row) mx = std::max(mx, std::abs(v));
            mxF.push_back(mx);
        }
        std::vector<T> thrs;
        for (std::size_t t = 0; t < facS.size(); ++t) {
            T cof = T(1);
            for (std::size_t u = 0; u < facS.size(); ++u) if (u != t) cof *= std::max(T(1), mxF[u]);
            const T eta = resL / cof;
            // Limiar = 3x a escala do ruido (o espurio maior medido
            // foi 5,3e-3 com eta = 3,2e-3), limitado a 10% da escala
            // do fator — um coeficiente acima de 10% do maximo e
            // estrutural, nunca ruido.
            const T thr = std::min(T(3) * eta, T(0.1) * std::max(T(1), mxF[t]));
            thrs.push_back(thr);
            ptrimTol3T<T>(facS[t], thr);
            if (facS[t].empty()) return false;
        }
        T lcS = T(0), resS = T(0);
        const bool okS = checkProd(facS, T(1e-3), false, lcS, resS);
        // (parte 47) Snap para inteiros próximos: a zeragem acima
        // só remove coeficientes PEQUENOS, mas o ruído do 3D n=9
        // mora num coeficiente ~1 — o y^9 do fator nonico sai
        // 1,0005 em vez de 1, e a 2,1^9 ≈ 794 isso vira +0,41 no
        // ponto (0.3,2.1,-0.7), erro relativo 5,2e-4 no produto,
        // acima da meta 1e-4 do harness (o modo preciso dá o mesmo
        // 794,65 — não é só ruído double). Os fatores verdadeiros
        // aqui têm coeficientes inteiros, então arredonda cada
        // coeficiente para o inteiro mais próximo quando a distância
        // é <= thr (a mesma escala do ruído) — e só aceita a versão
        // "snapped" se o resíduo do produto for MENOR que o da
        // versão só-zerada (ou se só ela passar no portão 1e-3*sc):
        // se o coeficiente verdadeiro não for inteiro, o resíduo
        // cresce e a versão original é mantida. Nunca piora a
        // aceitação — só troca o fator quando o produto fica mais
        // exato.
        auto facN = facS;
        bool snapOk = true;
        for (std::size_t t = 0; t < facN.size(); ++t) {
            for (auto& pl : facN[t]) for (auto& row : pl) for (T& v : row) {
                if (v == T(0)) continue;
                const T r = std::round(v);
                if (std::abs(v - r) <= thrs[t]) v = r;
            }
            ptrimTol3T<T>(facN[t], T(0));
            if (facN[t].empty()) { snapOk = false; break; }
        }
        if (snapOk) {
            T lcN = T(0), resN = T(0);
            if (checkProd(facN, T(1e-3), false, lcN, resN) && (!okS || resN < resS)) {
                outFac = std::move(facN); outLc = lcN; return true;
            }
        }
        if (okS) { outFac = std::move(facS); outLc = lcS; return true; }
        return false;
    };
    // Itera as combinacoes de slots (odometro; a primeira e a preferida).
    std::vector<int> pick(static_cast<std::size_t>(nFac), 0);
    for (int combo = 0; combo < 256; ++combo) {
        std::vector<std::pair<int, int>> slots;
        for (int t = 0; t < nFac; ++t) slots.push_back(cands[static_cast<std::size_t>(t)][static_cast<std::size_t>(pick[static_cast<std::size_t>(t)])]);
        std::vector<std::vector<std::vector<std::vector<T>>>> outFac;
        T outLc = T(0);
        if (trySlots(slots, outFac, outLc)) { fac = std::move(outFac); lc = outLc; return true; }
        int t = 0;
        while (t < nFac) {
            if (++pick[static_cast<std::size_t>(t)] < static_cast<int>(cands[static_cast<std::size_t>(t)].size())) break;
            pick[static_cast<std::size_t>(t)] = 0; ++t;
        }
        if (t >= nFac) break;
    }
    return false;
}
// Numero de fatores irredutiveis de um polinomio nao-homogeneo em
// x, y, z (contando multiplicidade); -1 quando nao fatora por esta parte.
template <typename T> inline int Engine::factorCountNonHom3T(Id f) const {
    std::vector<std::vector<std::vector<T>>> c;
    if (!polyCoef3T<T>(f, c)) return -1;
    T lc;
    std::vector<std::vector<std::vector<std::vector<T>>>> fac;
    if (!factorNonHom3T<T>(c, lc, fac)) return -1;
    return static_cast<int>(fac.size());
}
