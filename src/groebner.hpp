// groebner.hpp -- inline definitions of struct Engine members declared
// in symbolic.hpp (split phase 2, round 521).
// 2D/3D GCD, Groebner bases, gsolve/gcsolve.
// Included by symbolic.hpp after the class definition; not a standalone header.
// simplify(f) para funcao racional separavel em x, y, z: cancela, em
// cada variavel, o MDC das partes monicas de N e D (polyGCDT) e
// devolve N'/D' reconstruido (D' com escalar 1). Sem cancelamento,
// ou f nao-separavel, devolve f inalterado (sem reconstruir o no).
// Validacao: N' * D == N * D' em 8 pontos (eval3T, 1e-6 da escala).
template <typename T> inline Id Engine::simplifyRatSep3T(Id f) {
    std::vector<std::vector<std::vector<T>>> N, D;
    if (!ratCoef3T<T>(f, N, D)) return f;
    ptrim3T<T>(N);
    ptrim3T<T>(D);
    if (N.empty() || D.empty() || pnorm3T<T>(N) == T(0) || pnorm3T<T>(D) == T(0)) return f;
    if (D.size() == 1 && D[0].size() == 1 && D[0][0].size() == 1) return f;  // polinomio: nada a cancelar
    T sN, sD;
    std::vector<T> Nx, Ny, Nz, Dx, Dy, Dz;
    if (!separable3T<T>(N, sN, Nx, Ny, Nz)) return f;
    if (!separable3T<T>(D, sD, Dx, Dy, Dz)) return f;
    bool changed = false;
    std::vector<T>* nps[3] = {&Nx, &Ny, &Nz};
    std::vector<T>* dps[3] = {&Dx, &Dy, &Dz};
    for (int v = 0; v < 3; ++v) {
        std::vector<T>& np = *nps[static_cast<std::size_t>(v)];
        std::vector<T>& dp = *dps[static_cast<std::size_t>(v)];
        if (np.size() <= 1 || dp.size() <= 1) continue;
        std::vector<T> G = polyGCDT<T>(np, dp);
        if (G.empty()) return f;  // falha do Euclides
        if (G.size() <= 1) continue;  // MDC trivial nesta variavel
        const T scn = polyNormT<T>(np), scd = polyNormT<T>(dp);
        auto qN = polyDivModT<T>(np, G);
        auto qD = polyDivModT<T>(dp, G);
        if (!qN.second.empty() && !pzero(qN.second) && polyNormT<T>(qN.second) > T(1e-9) * scn) return f;
        if (!qD.second.empty() && !pzero(qD.second) && polyNormT<T>(qD.second) > T(1e-9) * scd) return f;
        np = qN.first;
        dp = qD.first;
        ptrim(np);
        ptrim(dp);
        changed = true;
    }
    if (!changed) return f;
    // N' com escalar sN/sD, D' com escalar 1 (D' monico em escalar).
    if (sD == T(0) || !std::isfinite(sD)) return f;
    std::vector<std::vector<std::vector<T>>> Np = outer3T<T>(sN / sD, Nx, Ny, Nz);
    std::vector<std::vector<std::vector<T>>> Dp = outer3T<T>(T(1), Dx, Dy, Dz);
    static const T pts[8][3] = {{T(0.3), T(1.7), T(-0.9)}, {T(1), T(2), T(3)}, {T(2), T(-1), T(0.5)},
                                {T(-1.5), T(0.25), T(2)}, {T(0), T(1), T(1)}, {T(3), T(3), T(3)},
                                {T(0.5), T(0.5), T(0.5)}, {T(2), T(2), T(-2)}};
    for (const auto& pt : pts) {
        T s1 = T(0), s2 = T(0), s3 = T(0), s4 = T(0);
        const T v1 = eval3T<T>(Np, pt[0], pt[1], pt[2], s1) * eval3T<T>(D, pt[0], pt[1], pt[2], s2);
        const T v2 = eval3T<T>(N, pt[0], pt[1], pt[2], s3) * eval3T<T>(Dp, pt[0], pt[1], pt[2], s4);
        if (std::abs(v1 - v2) > T(1e-6) * (s1 * s2 + s3 * s4 + T(1))) return f;
    }
    if (Dp.size() == 1 && Dp[0].size() == 1 && Dp[0][0].size() == 1) return fromCoef3T<T>(Np);
    return dv(fromCoef3T<T>(Np), fromCoef3T<T>(Dp));
}

// ======== item 11 (nucleo algebrico), parte 16: MDC multivariado em 2 variaveis ========
// MDC de dois polinomios em x e y por avaliacao-interpolacao (Brown):
// avalia-se em y = y0 e toma-se o MDC univariado em x (polyGCDT);
// o grau em x do MDC e a moda dos graus das imagens (pontos ruins
// dao grau maior ou menor, raramente o mesmo); cada coeficiente de
// x^i do MDC monico e uma funcao racional em y, que vira polinomio
// ao multiplicar pelo coeficiente lider em x de A (lc_x(A) =
// lc_x(G) * lc_x(A'), pois A = G * A') — interpola-se entao
// H = G * lc_x(A') em pontos suficientes e divide-se H pelo seu
// conteudo em x (MDC em y dos coeficientes) para recuperar G
// primitivo em x. Validacao: G divide A e B exatamente (resto
// desprezivel, 1e-9 da escala). Se G divide A e B e tem o grau em x
// do MDC, entao G = MDC a menos de constante (qualquer divisor comum
// divide o MDC; o fator em y some no conteudo). Falha de qualquer
// passo -> {} e o chamador deixa f inalterado: nunca um MDC errado.
// Nao e a regra de partes polinomial proibida (rodadas 7/8) — e
// algebra de polinomios, sem expansao que cancele. Guardas: grau
// <= 12 em cada variavel e grau total <= 20 (como o groebner 2D).
template <typename T> inline T Engine::eval2T(const std::vector<std::vector<T>>& c, T x, T y, T& sc) {
    T v = T(0); sc = T(0);
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j) {
            T xp = T(1), yp = T(1);
            for (std::size_t q = 0; q < i; ++q) xp *= x;
            for (std::size_t q = 0; q < j; ++q) yp *= y;
            const T term = c[i][j] * xp * yp;
            v += term; sc += std::abs(term);
        }
    return v;
}
// Avalia a grade 2D em y = y0: coeficientes do polinomio em x.
template <typename T> inline std::vector<T> Engine::evalY2T(const std::vector<std::vector<T>>& p, T y0) {
    std::vector<T> r(p.size(), T(0));
    for (std::size_t i = 0; i < p.size(); ++i) {
        T acc = T(0);
        for (int j = static_cast<int>(p[i].size()) - 1; j >= 0; --j) acc = acc * y0 + p[i][static_cast<std::size_t>(j)];
        r[i] = acc;
    }
    ptrim(r);
    return r;
}
// Interpolacao de Newton (diferencas divididas) com conversao para
// a base de potencias de y.
template <typename T> inline std::vector<T> Engine::interpNewtonT(const std::vector<T>& ys, const std::vector<T>& vs) {
    const std::size_t n = ys.size();
    std::vector<T> d = vs;
    for (std::size_t j = 1; j < n; ++j)
        for (std::size_t i = n - 1; i >= j; --i)
            d[i] = (d[i] - d[i - 1]) / (ys[i] - ys[i - j]);
    std::vector<T> r{T(0)};
    std::vector<T> basis{T(1)};
    for (std::size_t i = 0; i < n; ++i) {
        if (r.size() < basis.size()) r.resize(basis.size(), T(0));
        for (std::size_t k = 0; k < basis.size(); ++k) r[k] += d[i] * basis[k];
        std::vector<T> nb(basis.size() + 1, T(0));
        for (std::size_t k = 0; k < basis.size(); ++k) {
            nb[k] += -ys[i] * basis[k];
            nb[k + 1] += basis[k];
        }
        basis = std::move(nb);
    }
    ptrim(r);
    return r;
}
// Divide A por B como polinomios em x com coeficientes em R[y]:
// cada passo divide o coeficiente lider em y (polyDivModT) e exige
// resto desprezivel (1e-9 da escala) — false quando a divisao nao e
// exata. Devolve {Q, R} por parametro.
template <typename T> inline bool Engine::polyDivMod2XT(const std::vector<std::vector<T>>& A,
                                                const std::vector<std::vector<T>>& B,
                                                std::vector<std::vector<T>>& Q,
                                                std::vector<std::vector<T>>& R) {
    Q.clear(); R.clear();
    std::vector<std::vector<T>> b = B;
    ptrim2T(b);
    if (b.empty()) return false;
    const int db = static_cast<int>(b.size()) - 1;
    std::vector<T> lc = b[static_cast<std::size_t>(db)];
    ptrim(lc);
    if (lc.empty()) return false;
    const T scL = polyNormT<T>(lc);
    if (scL == T(0) || !std::isfinite(scL)) return false;
    std::vector<std::vector<T>> r = A;
    ptrim2T(r);
    const int da = static_cast<int>(r.size()) - 1;
    if (da < db) { Q = {{T(0)}}; R = r; return true; }
    Q.assign(static_cast<std::size_t>(da - db + 1), std::vector<T>());
    for (int k = da - db; k >= 0; --k) {
        if (static_cast<int>(r.size()) - 1 < k + db) continue;
        std::vector<T> rc = r[static_cast<std::size_t>(k + db)];
        ptrim(rc);
        if (rc.empty()) continue;
        auto qr = polyDivModT<T>(rc, lc);
        if (!qr.second.empty() && !pzero(qr.second) &&
            polyNormT<T>(qr.second) > T(1e-9) * std::max(polyNormT<T>(rc), scL)) return false;
        std::vector<T> q = qr.first;
        ptrim(q);
        Q[static_cast<std::size_t>(k)] = q;
        for (int i = 0; i <= db; ++i) {
            const std::vector<T> term = pmul<T>(q, b[static_cast<std::size_t>(i)]);
            std::vector<T>& row = r[static_cast<std::size_t>(k + i)];
            if (row.size() < term.size()) row.resize(term.size(), T(0));
            for (std::size_t j = 0; j < term.size(); ++j) row[j] -= term[j];
        }
        for (T& v : r[static_cast<std::size_t>(k + db)]) v = T(0);
        ptrim2T(r);
    }
    ptrim2T(Q);
    R = r;
    return true;
}
// ======== item 11 (nucleo algebrico), parte 35: passo 4b no MDC em
// 2 variaveis — o MDC interpolado e so a parte primitiva em x; o
// MDC verdadeiro multiplica-o por c = mdc(cont_x(A), cont_x(B)),
// onde cont_x e o MDC em y de todos os coeficientes em x (mesma
// correcao da parte 34 no 3D; sem ela, um MDC imprimitivo em x,
// ex.: (y-1)(x+1), saia so como (x+1) e o simplify deixava 0/0
// no ponto removivel). A validacao (passo 5, divisao exata) segue
// como rede de seguranca: qualquer erro aqui devolve {}.
template <typename T> inline std::vector<std::vector<T>> Engine::polyGCD2TImpl(const std::vector<std::vector<T>>& Ain,
                                                                       const std::vector<std::vector<T>>& Bin) {
    std::vector<std::vector<T>> A = Ain, B = Bin;
    ptrim2T(A); ptrim2T(B);
    if (A.empty() || B.empty()) return {};
    auto degX = [](const std::vector<std::vector<T>>& p) { return static_cast<int>(p.size()) - 1; };
    auto degY = [](const std::vector<std::vector<T>>& p) {
        std::size_t m = 0;
        for (const auto& row : p) m = std::max(m, row.size());
        return static_cast<int>(m) - 1;
    };
    const int dax = degX(A), day = degY(A), dbx = degX(B), dby = degY(B);
    if (dax > 12 || day > 12 || dbx > 12 || dby > 12) return {};
    if (dax + day > 20 || dbx + dby > 20) return {};
    if ((dax == 0 && day == 0) || (dbx == 0 && dby == 0)) return {{T(1)}};  // um deles constante: MDC trivial
    // 1) grau em x do MDC: moda dos graus das imagens em 5 pontos.
    const T yprobe[5] = {T(0.7), T(1.3), T(-0.9), T(2.1), T(0.31)};
    int votes[13] = {};
    for (T y0 : yprobe) {
        const std::vector<T> ax = evalY2T<T>(A, y0), bx = evalY2T<T>(B, y0);
        if (ax.empty() || bx.empty()) continue;
        const std::vector<T> g = polyGCDT<T>(ax, bx);
        if (g.empty()) continue;
        const int d = static_cast<int>(g.size()) - 1;
        if (d >= 0 && d <= 12) votes[d]++;
    }
    int m = -1, best = 0;
    for (int d = 0; d <= 12; ++d) if (votes[d] > best) { best = votes[d]; m = d; }
    if (m < 0 || best < 3) return {};  // sem consenso
    if (m == 0) return {{T(1)}};  // MDC trivial
    // 2) pontos de interpolacao: N = min(day,dby) + day + 1 (cota do
    // grau em y de H = G * lc_x(A')); candidatos y_j = 0.31 + 0.83*j,
    // equidistantes no intervalo — pontos de Chebyshev foram tentados
    // e REVERTIDOS: eles se aglomeram numa ponta do intervalo e a
    // recuperacao dos coeficientes na base de potencias de y exige
    // cancelamento catastrofico (o erro em x^6-y^6 subiu de 2,2e-12
    // para 1,5e-10 e o preciso de x^4-y^4 de 3,3e-18 para 1,3e-13).
    const int N = std::min(day, dby) + day + 1;
    const std::vector<T> lcA = A[static_cast<std::size_t>(dax)];
    std::vector<T> ys;
    std::vector<std::vector<T>> hs;
    ys.reserve(static_cast<std::size_t>(N));
    hs.reserve(static_cast<std::size_t>(N));
    for (int j = 0; static_cast<int>(ys.size()) < N && j < N + 10; ++j) {
        const T y0 = T(0.31) + T(0.83) * T(j);
        const std::vector<T> ax = evalY2T<T>(A, y0), bx = evalY2T<T>(B, y0);
        if (ax.empty() || bx.empty()) continue;
        std::vector<T> g = polyGCDT<T>(ax, bx);
        if (g.empty() || static_cast<int>(g.size()) - 1 != m) continue;  // ponto ruim
        T lcv = T(0);
        for (int k = static_cast<int>(lcA.size()) - 1; k >= 0; --k) lcv = lcv * y0 + lcA[static_cast<std::size_t>(k)];
        if (lcv == T(0)) continue;
        for (T& v : g) v *= lcv;
        ys.push_back(y0);
        hs.push_back(g);
    }
    if (static_cast<int>(ys.size()) < N) return {};
    // 3) interpola cada coeficiente h_i(y), i = 0..m.
    std::vector<std::vector<T>> H(static_cast<std::size_t>(m) + 1);
    for (int i = 0; i <= m; ++i) {
        std::vector<T> vs(static_cast<std::size_t>(N));
        for (int j = 0; j < N; ++j) vs[static_cast<std::size_t>(j)] = hs[static_cast<std::size_t>(j)][static_cast<std::size_t>(i)];
        std::vector<T> coef = interpNewtonT<T>(ys, vs);
        T mx = T(0);
        for (T v : coef) mx = std::max(mx, std::abs(v));
        for (T& v : coef) if (std::abs(v) <= T(1e-9) * mx) v = T(0);
        ptrim(coef);
        H[static_cast<std::size_t>(i)] = coef;
    }
    ptrim2T(H);
    if (H.empty() || static_cast<int>(H.size()) - 1 != m) return {};
    // 4) conteudo em x: MDC em y de todos os coeficientes h_i.
    // (Um coeficiente pode ser o polinomio nulo {0} — ptrim mantem
    // 1 elemento — e polyGCDT recusa entrada nula: pular com pzero,
    // nao so com empty; sem isso, todo MDC com potencia de x
    // ausente, ex.: x^2-y^2, falhava aqui.)
    std::vector<T> cont;
    bool first = true;
    for (int i = 0; i <= m; ++i) {
        std::vector<T> c = H[static_cast<std::size_t>(i)];
        ptrim(c);
        if (c.empty() || pzero(c)) continue;
        if (first) { cont = c; first = false; }
        else {
            cont = polyGCDT<T>(cont, c);
            if (cont.empty()) return {};
        }
    }
    if (first) return {};  // H nulo
    std::vector<std::vector<T>> G = H;
    const T scH = pnorm2T<T>(H);
    for (int i = 0; i <= m; ++i) {
        std::vector<T> c = H[static_cast<std::size_t>(i)];
        if (c.empty() || pzero(c)) { G[static_cast<std::size_t>(i)].clear(); continue; }
        auto qr = polyDivModT<T>(c, cont);
        if (!qr.second.empty() && !pzero(qr.second) && polyNormT<T>(qr.second) > T(1e-9) * scH) return {};
        G[static_cast<std::size_t>(i)] = qr.first;
        ptrim(G[static_cast<std::size_t>(i)]);
    }
    ptrim2T(G);
    if (G.empty()) return {};
    // 4b) conteudo em x de A e B: o G acima e o MDC das partes
    // primitivas em x; o MDC verdadeiro multiplica-o por
    // c = mdc(cont_x(A), cont_x(B)), onde cont_x e o MDC em y
    // de todos os coeficientes em x (mesmo bug da parte 34, que
    // corrigiu o 3D: um MDC imprimitivo em x, ex.: (y-1)(x+1),
    // saia so como (x+1) e o simplify deixava 0/0 no ponto
    // removivel).
    {
        std::vector<T> cA, cB;
        bool fA = true, fB = true;
        for (int i = 0; i <= dax; ++i) {
            std::vector<T> c = A[static_cast<std::size_t>(i)];
            ptrim(c);
            if (c.empty() || pzero(c)) continue;
            if (fA) { cA = c; fA = false; }
            else { cA = polyGCDT<T>(cA, c); if (cA.empty()) return {}; }
        }
        for (int i = 0; i <= dbx; ++i) {
            std::vector<T> c = B[static_cast<std::size_t>(i)];
            ptrim(c);
            if (c.empty() || pzero(c)) continue;
            if (fB) { cB = c; fB = false; }
            else { cB = polyGCDT<T>(cB, c); if (cB.empty()) return {}; }
        }
        if (fA || fB) return {};
        const std::vector<T> c = polyGCDT<T>(cA, cB);
        if (c.empty()) return {};
        if (c.size() > 1) {
            for (int i = 0; i <= m; ++i) {
                const std::vector<T>& r = G[static_cast<std::size_t>(i)];
                if (r.empty() || pzero(r)) { G[static_cast<std::size_t>(i)].clear(); continue; }
                std::vector<T> prod(r.size() + c.size() - 1, T(0));
                for (std::size_t a = 0; a < r.size(); ++a)
                    for (std::size_t b = 0; b < c.size(); ++b)
                        prod[a + b] += r[a] * c[b];
                G[static_cast<std::size_t>(i)] = prod;
                ptrim(G[static_cast<std::size_t>(i)]);
            }
            ptrim2T(G);
            if (G.empty()) return {};
        }
    }
    // 5) validacao: G divide A e B exatamente.
    std::vector<std::vector<T>> Q, R;
    const T scA = pnorm2T<T>(A), scB = pnorm2T<T>(B);
    if (!polyDivMod2XT<T>(A, G, Q, R)) return {};
    if (!R.empty() && pnorm2T<T>(R) > T(1e-9) * scA) return {};
    if (!polyDivMod2XT<T>(B, G, Q, R)) return {};
    if (!R.empty() && pnorm2T<T>(R) > T(1e-9) * scB) return {};
    return G;
}
// MDC em 2 variaveis: calcula em long double e converte de volta.
// A interpolacao de Newton amplifica o ruido de arredondamento e,
// em double, o erro chegava a ~1e-12 nos coeficientes (ex.:
// simplify((x^6-y^6)/(x^3-y^3)) avaliava com 2,2e-12 de erro vs
// mpmath); em long double o erro cai para o piso de 1 ulp do double
// apos o arredondamento. A validacao (divisao exata) do Impl ja roda
// em long double; o chamador revalida em T.
template <typename T> inline std::vector<std::vector<T>> Engine::polyGCD2T(const std::vector<std::vector<T>>& Ain,
                                                                    const std::vector<std::vector<T>>& Bin) {
    std::vector<std::vector<long double>> Al, Bl;
    Al.assign(Ain.size(), std::vector<long double>());
    for (std::size_t i = 0; i < Ain.size(); ++i) {
        Al[i].assign(Ain[i].size(), 0.0L);
        for (std::size_t j = 0; j < Ain[i].size(); ++j) Al[i][j] = static_cast<long double>(Ain[i][j]);
    }
    Bl.assign(Bin.size(), std::vector<long double>());
    for (std::size_t i = 0; i < Bin.size(); ++i) {
        Bl[i].assign(Bin[i].size(), 0.0L);
        for (std::size_t j = 0; j < Bin[i].size(); ++j) Bl[i][j] = static_cast<long double>(Bin[i][j]);
    }
    const std::vector<std::vector<long double>> Gl = polyGCD2TImpl<long double>(Al, Bl);
    if (Gl.empty()) return {};
    std::vector<std::vector<T>> G;
    G.assign(Gl.size(), std::vector<T>());
    for (std::size_t i = 0; i < Gl.size(); ++i) {
        G[i].assign(Gl[i].size(), T(0));
        for (std::size_t j = 0; j < Gl[i].size(); ++j) G[i][j] = static_cast<T>(Gl[i][j]);
    }
    ptrim2T(G);
    return G;
}
// simplify(f) para funcao racional em x e y (sem z): cancela o MDC
// multivariado de N e D (polyGCD2T) e devolve N'/D' reconstruido
// (D' com coeficiente lider lex 1). Sem cancelamento, ou f nao
// racional em x, y, devolve f inalterado (sem reconstruir o no).
// Validacao: N' * D == N * D' em 8 pontos (eval2T, 1e-6 da escala).
template <typename T> inline Id Engine::simplifyRat2T(Id f) {
    std::vector<std::vector<std::vector<T>>> N3, D3;
    if (!ratCoef3T<T>(f, N3, D3)) return f;
    auto zdeg = [](const std::vector<std::vector<std::vector<T>>>& p) {
        std::size_t m = 0;
        for (const auto& pl : p) for (const auto& row : pl) m = std::max(m, row.size());
        return static_cast<int>(m) - 1;
    };
    if (zdeg(N3) > 0 || zdeg(D3) > 0) return f;  // tem z: nao e 2 variaveis
    std::vector<std::vector<T>> N, D;
    N.assign(N3.size(), std::vector<T>());
    for (std::size_t i = 0; i < N3.size(); ++i) {
        N[i].assign(N3[i].size(), T(0));
        for (std::size_t j = 0; j < N3[i].size(); ++j) N[i][j] = N3[i][j][0];
    }
    D.assign(D3.size(), std::vector<T>());
    for (std::size_t i = 0; i < D3.size(); ++i) {
        D[i].assign(D3[i].size(), T(0));
        for (std::size_t j = 0; j < D3[i].size(); ++j) D[i][j] = D3[i][j][0];
    }
    ptrim2T(N); ptrim2T(D);
    if (N.empty() || D.empty()) return f;
    if (pnorm2T<T>(N) == T(0)) return cst(T(0));
    if (D.size() == 1 && D[0].size() == 1) return f;  // polinomio: nada a cancelar
    const std::vector<std::vector<T>> G = polyGCD2T<T>(N, D);
    if (G.empty()) return f;
    if (G.size() == 1 && G[0].size() == 1) return f;  // MDC constante
    const T scN = pnorm2T<T>(N), scD = pnorm2T<T>(D);
    std::vector<std::vector<T>> QN, RN, QD, RD;
    if (!polyDivMod2XT<T>(N, G, QN, RN)) return f;
    if (!polyDivMod2XT<T>(D, G, QD, RD)) return f;
    if (!RN.empty() && pnorm2T<T>(RN) > T(1e-9) * scN) return f;
    if (!RD.empty() && pnorm2T<T>(RD) > T(1e-9) * scD) return f;
    std::vector<std::vector<T>> Np = QN, Dp = QD;
    ptrim2T(Np); ptrim2T(Dp);
    if (Dp.empty()) return f;
    const auto [li, lj] = lm2T<T>(Dp);
    if (li < 0) return f;
    const T lc = Dp[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
    if (lc == T(0) || !std::isfinite(lc)) return f;
    for (auto& row : Np) for (T& v : row) v /= lc;
    for (auto& row : Dp) for (T& v : row) v /= lc;
    ptrim2T(Np); ptrim2T(Dp);
    static const T pts[8][2] = {{T(0.3), T(1.7)}, {T(1), T(2)}, {T(2), T(-1)}, {T(-1.5), T(0.25)},
                                {T(0), T(1)}, {T(3), T(3)}, {T(0.5), T(0.5)}, {T(2), T(-2)}};
    for (const auto& pt : pts) {
        T s1 = T(0), s2 = T(0), s3 = T(0), s4 = T(0);
        const T v1 = eval2T<T>(Np, pt[0], pt[1], s1) * eval2T<T>(D, pt[0], pt[1], s2);
        const T v2 = eval2T<T>(N, pt[0], pt[1], s3) * eval2T<T>(Dp, pt[0], pt[1], s4);
        if (std::abs(v1 - v2) > T(1e-6) * (s1 * s2 + s3 * s4 + T(1))) return f;
    }
    if (Dp.size() == 1 && Dp[0].size() == 1) return fromCoef2T<T>(Np);
    return dv(fromCoef2T<T>(Np), fromCoef2T<T>(Dp));
}

// ======== item 11 (nucleo algebrico), parte 34: MDC em 3 variaveis e simplify geral em 3 variaveis ========
// MDC de polinomios em x, y, z (polyGCD3T) e simplify(f) para funcao
// racional genuinamente multivariada em 3 variaveis (simplifyRat3T):
// antes desta parte, simplify so cancelava fatores comuns em 1
// variavel (polyGCDT), em 2 variaveis (polyGCD2T, parte 16) ou em 3
// variaveis separaveis (parte 15) — um racional como
// (x^2-y^2)(x+y+z)/((x-y)(x+y+z)) voltava inalterado e avaliava 0/0
// no ponto de singularidade removivel. O MDC segue o mesmo desenho
// do polyGCD2T (parte 16): grau em x por voto em 5 sondas (y0,z0),
// MDCs univariados numa grade tensorial (y_j, z_l) normalizados por
// lc_x(A)(y_j,z_l), interpolacao tensorial de Newton dos
// coeficientes h_i(y,z), remocao do conteudo em x (MDC em (y,z) dos
// h_i, via polyGCD2T) e validacao por divisao exata em 3 variaveis
// (polyDivMod3XT, resto 1e-9 da escala). Como no polyGCD2T, o calculo
// roda em long double e volta convertido (a interpolacao de Newton
// amplifica o ruido). Guardas: grau em x <= 12, em y e z <= 6, grau
// total <= 20; qualquer falha devolve {} / f inalterado, nunca um
// valor errado. Nao e a regra de partes polinomial proibida
// (rodadas 7/8) — e algebra de polinomios, sem expansao que cancele.
// Avalia a grade 3D em y = y0, z = z0: coeficientes do polinomio em x.
template <typename T> inline std::vector<T> Engine::evalYZ3T(const std::vector<std::vector<std::vector<T>>>& p, T y0, T z0) {
    std::vector<T> r(p.size(), T(0));
    for (std::size_t i = 0; i < p.size(); ++i) {
        T acc = T(0);
        for (int j = static_cast<int>(p[i].size()) - 1; j >= 0; --j) {
            T az = T(0);
            for (int k = static_cast<int>(p[i][static_cast<std::size_t>(j)].size()) - 1; k >= 0; --k)
                az = az * z0 + p[i][static_cast<std::size_t>(j)][static_cast<std::size_t>(k)];
            acc = acc * y0 + az;
        }
        r[i] = acc;
    }
    ptrim(r);
    return r;
}
// Produto de duas grades 2D (convolucao em y e z).
template <typename T> inline std::vector<std::vector<T>> Engine::mul2DT(const std::vector<std::vector<T>>& a,
                                                                 const std::vector<std::vector<T>>& b) {
    if (a.empty() || b.empty()) return {};
    std::vector<std::vector<T>> r(a.size() + b.size() - 1);
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < a[i].size(); ++j) {
            if (a[i][j] == T(0)) continue;
            for (std::size_t u = 0; u < b.size(); ++u)
                for (std::size_t v = 0; v < b[u].size(); ++v) {
                    if (r[i + u].size() < j + v + 1) r[i + u].resize(j + v + 1, T(0));
                    r[i + u][j + v] += a[i][j] * b[u][v];
                }
        }
    ptrim2T(r);
    return r;
}
// Divide A por B como polinomios em x com coeficientes em R[y,z]:
// cada passo divide o coeficiente lider em (y,z) (polyDivMod2XT,
// que aqui divide em y com coeficientes em R[z]) e exige resto
// desprezivel (1e-9 da escala) — false quando a divisao nao e exata.
template <typename T> inline bool Engine::polyDivMod3XT(const std::vector<std::vector<std::vector<T>>>& A,
                                                const std::vector<std::vector<std::vector<T>>>& B,
                                                std::vector<std::vector<std::vector<T>>>& Q,
                                                std::vector<std::vector<std::vector<T>>>& R) {
    Q.clear(); R.clear();
    std::vector<std::vector<std::vector<T>>> b = B;
    ptrim3T(b);
    if (b.empty()) return false;
    const int db = static_cast<int>(b.size()) - 1;
    std::vector<std::vector<T>> lc = b[static_cast<std::size_t>(db)];
    ptrim2T(lc);
    if (lc.empty()) return false;
    const T scL = pnorm2T<T>(lc);
    if (scL == T(0) || !std::isfinite(scL)) return false;
    std::vector<std::vector<std::vector<T>>> r = A;
    ptrim3T(r);
    const int da = static_cast<int>(r.size()) - 1;
    if (da < db) { Q = {{{T(0)}}}; R = r; return true; }
    Q.assign(static_cast<std::size_t>(da - db + 1), std::vector<std::vector<T>>());
    for (int k = da - db; k >= 0; --k) {
        if (static_cast<int>(r.size()) - 1 < k + db) continue;
        std::vector<std::vector<T>> rc = r[static_cast<std::size_t>(k + db)];
        ptrim2T(rc);
        if (rc.empty()) continue;
        std::vector<std::vector<T>> qq, rr;
        if (!polyDivMod2XT<T>(rc, lc, qq, rr)) return false;
        const T scR = pnorm2T<T>(rc);
        if (!rr.empty() && pnorm2T<T>(rr) > T(1e-9) * std::max(scR, scL)) return false;
        ptrim2T(qq);
        Q[static_cast<std::size_t>(k)] = qq;
        for (int i = 0; i <= db; ++i) {
            const std::vector<std::vector<T>> term = mul2DT<T>(qq, b[static_cast<std::size_t>(i)]);
            std::vector<std::vector<T>>& row = r[static_cast<std::size_t>(k + i)];
            if (row.size() < term.size()) row.resize(term.size());
            for (std::size_t j = 0; j < term.size(); ++j) {
                if (row[j].size() < term[j].size()) row[j].resize(term[j].size(), T(0));
                for (std::size_t v = 0; v < term[j].size(); ++v) row[j][v] -= term[j][v];
            }
        }
        for (auto& row : r[static_cast<std::size_t>(k + db)]) for (T& v : row) v = T(0);
        ptrim3T(r);
    }
    ptrim3T(Q);
    R = r;
    return true;
}
template <typename T> inline std::vector<std::vector<std::vector<T>>> Engine::polyGCD3TImpl(const std::vector<std::vector<std::vector<T>>>& Ain,
                                                                                     const std::vector<std::vector<std::vector<T>>>& Bin) {
    std::vector<std::vector<std::vector<T>>> A = Ain, B = Bin;
    ptrim3T(A); ptrim3T(B);
    if (A.empty() || B.empty()) return {};
    auto degX = [](const std::vector<std::vector<std::vector<T>>>& p) { return static_cast<int>(p.size()) - 1; };
    auto degY = [](const std::vector<std::vector<std::vector<T>>>& p) {
        std::size_t m = 0;
        for (const auto& pl : p) m = std::max(m, pl.size());
        return static_cast<int>(m) - 1;
    };
    auto degZ = [](const std::vector<std::vector<std::vector<T>>>& p) {
        std::size_t m = 0;
        for (const auto& pl : p) for (const auto& row : pl) m = std::max(m, row.size());
        return static_cast<int>(m) - 1;
    };
    const int dax = degX(A), day = degY(A), daz = degZ(A), dbx = degX(B), dby = degY(B), dbz = degZ(B);
    if (dax > 12 || dbx > 12 || day > 6 || dby > 6 || daz > 6 || dbz > 6) return {};
    if (dax + day + daz > 20 || dbx + dby + dbz > 20) return {};
    if ((dax == 0 && day == 0 && daz == 0) || (dbx == 0 && dby == 0 && dbz == 0)) return {{{T(1)}}};
    // 1) grau em x do MDC: moda dos graus das imagens em 5 pontos.
    const T yprobe[5] = {T(0.7), T(1.3), T(-0.9), T(2.1), T(0.31)};
    const T zprobe[5] = {T(0.5), T(-0.8), T(1.1), T(0.31), T(2.3)};
    int votes[13] = {};
    for (int q = 0; q < 5; ++q) {
        const std::vector<T> ax = evalYZ3T<T>(A, yprobe[q], zprobe[q]), bx = evalYZ3T<T>(B, yprobe[q], zprobe[q]);
        if (ax.empty() || bx.empty()) continue;
        const std::vector<T> g = polyGCDT<T>(ax, bx);
        if (g.empty()) continue;
        const int d = static_cast<int>(g.size()) - 1;
        if (d >= 0 && d <= 12) votes[d]++;
    }
    int m = -1, best = 0;
    for (int d = 0; d <= 12; ++d) if (votes[d] > best) { best = votes[d]; m = d; }
    if (m < 0 || best < 3) return {};
    if (m == 0) {
        // MDC puramente em (y, z) (parte 36): o voto do grau em x
        // deu 0, entao o MDC e c = mdc(cont_x(A), cont_x(B)) — o
        // mesmo conteudo do passo 4b, mas aqui ele E o MDC (as
        // partes primitivas em x tem MDC constante, pois sao
        // primitivas). Antes, o retorno {{{1}}} descartava-o e o
        // simplify deixava 0/0 no ponto removivel, ex.:
        // simplify(((x+y+z)^2-(x-y-z)^2)/((x+y+z)-(x-y-z))) = 2x
        // dava -nan em y+z=0.
        std::vector<std::vector<T>> cA, cB;
        bool fA = true, fB = true;
        for (int i = 0; i <= dax; ++i) {
            std::vector<std::vector<T>> c = A[static_cast<std::size_t>(i)];
            ptrim2T(c);
            if (c.empty() || pnorm2T<T>(c) == T(0)) continue;
            if (fA) { cA = c; fA = false; }
            else { cA = polyGCD2T<T>(cA, c); if (cA.empty()) return {}; }
        }
        for (int i = 0; i <= dbx; ++i) {
            std::vector<std::vector<T>> c = B[static_cast<std::size_t>(i)];
            ptrim2T(c);
            if (c.empty() || pnorm2T<T>(c) == T(0)) continue;
            if (fB) { cB = c; fB = false; }
            else { cB = polyGCD2T<T>(cB, c); if (cB.empty()) return {}; }
        }
        if (fA || fB) return {};
        const std::vector<std::vector<T>> c = polyGCD2T<T>(cA, cB);
        if (c.empty()) return {};
        if (c.size() == 1 && c[0].size() == 1) return {{{T(1)}}};  // conteudo constante
        std::vector<std::vector<std::vector<T>>> G(1, c);
        ptrim3T(G);
        if (G.empty()) return {};
        // Validacao (mesma do passo 5): G divide A e B exatamente.
        std::vector<std::vector<std::vector<T>>> Q, R;
        const T scA = pnorm3T<T>(A), scB = pnorm3T<T>(B);
        if (!polyDivMod3XT<T>(A, G, Q, R)) return {};
        if (!R.empty() && pnorm3T<T>(R) > T(1e-9) * scA) return {};
        if (!polyDivMod3XT<T>(B, G, Q, R)) return {};
        if (!R.empty() && pnorm3T<T>(R) > T(1e-9) * scB) return {};
        return G;
    }
    // 2) grade tensorial de MDCs univariados, normalizados por
    // lc_x(A)(y_j, z_l). Tres tentativas com deslocamentos diferentes
    // (um ponto ruim — lc nulo ou grau que cai — invalida a grade).
    const int Ny = std::min(day, dby) + day + 1;
    const int Nz = std::min(daz, dbz) + daz + 1;
    const std::vector<std::vector<T>> lcA = A[static_cast<std::size_t>(dax)];
    std::vector<T> ys, zs;
    std::vector<std::vector<std::vector<T>>> hs;  // hs[j][l] = g(x) no ponto (y_j, z_l)
    const T offs[3][4] = {{T(0.31), T(0.83), T(0.53), T(0.67)},
                          {T(0.47), T(0.79), T(0.29), T(0.73)},
                          {T(0.19), T(0.91), T(0.61), T(0.59)}};
    bool okGrid = false;
    for (int att = 0; att < 3 && !okGrid; ++att) {
        ys.assign(static_cast<std::size_t>(Ny), T(0));
        zs.assign(static_cast<std::size_t>(Nz), T(0));
        for (int j = 0; j < Ny; ++j) ys[static_cast<std::size_t>(j)] = offs[att][0] + offs[att][1] * T(j);
        for (int l = 0; l < Nz; ++l) zs[static_cast<std::size_t>(l)] = offs[att][2] + offs[att][3] * T(l);
        hs.assign(static_cast<std::size_t>(Ny), std::vector<std::vector<T>>(static_cast<std::size_t>(Nz)));
        okGrid = true;
        for (int j = 0; j < Ny && okGrid; ++j)
            for (int l = 0; l < Nz && okGrid; ++l) {
                const std::vector<T> ax = evalYZ3T<T>(A, ys[static_cast<std::size_t>(j)], zs[static_cast<std::size_t>(l)]);
                const std::vector<T> bx = evalYZ3T<T>(B, ys[static_cast<std::size_t>(j)], zs[static_cast<std::size_t>(l)]);
                if (ax.empty() || bx.empty()) { okGrid = false; break; }
                std::vector<T> g = polyGCDT<T>(ax, bx);
                if (g.empty() || static_cast<int>(g.size()) - 1 != m) { okGrid = false; break; }
                T sc0 = T(0);
                const T lcv = eval2T<T>(lcA, ys[static_cast<std::size_t>(j)], zs[static_cast<std::size_t>(l)], sc0);
                if (lcv == T(0)) { okGrid = false; break; }
                for (T& v : g) v *= lcv;
                hs[static_cast<std::size_t>(j)][static_cast<std::size_t>(l)] = g;
            }
    }
    if (!okGrid) return {};
    // 3) interpola cada coeficiente h_i(y, z): Newton em y para cada
    // z_l, depois Newton em z para cada potencia de y.
    std::vector<std::vector<std::vector<T>>> H(static_cast<std::size_t>(m) + 1);
    for (int i = 0; i <= m; ++i) {
        std::vector<std::vector<T>> cy(static_cast<std::size_t>(Nz));  // cy[l][p]: coef de y^p em z = z_l
        for (int l = 0; l < Nz; ++l) {
            std::vector<T> vs(static_cast<std::size_t>(Ny));
            for (int j = 0; j < Ny; ++j) vs[static_cast<std::size_t>(j)] = hs[static_cast<std::size_t>(j)][static_cast<std::size_t>(l)][static_cast<std::size_t>(i)];
            std::vector<T> coef = interpNewtonT<T>(ys, vs);
            T mx = T(0);
            for (T v : coef) mx = std::max(mx, std::abs(v));
            for (T& v : coef) if (std::abs(v) <= T(1e-9) * mx) v = T(0);
            ptrim(coef);
            cy[static_cast<std::size_t>(l)] = coef;
        }
        std::vector<std::vector<T>> Hi;  // Hi[p][q]: coef de z^q na potencia y^p
        for (int p = 0; p < Ny; ++p) {
            std::vector<T> ws(static_cast<std::size_t>(Nz), T(0));
            for (int l = 0; l < Nz; ++l)
                if (p < static_cast<int>(cy[static_cast<std::size_t>(l)].size())) ws[static_cast<std::size_t>(l)] = cy[static_cast<std::size_t>(l)][static_cast<std::size_t>(p)];
            std::vector<T> coef = interpNewtonT<T>(zs, ws);
            T mx = T(0);
            for (T v : coef) mx = std::max(mx, std::abs(v));
            for (T& v : coef) if (std::abs(v) <= T(1e-9) * mx) v = T(0);
            ptrim(coef);
            if (static_cast<int>(Hi.size()) <= p) Hi.resize(static_cast<std::size_t>(p) + 1);
            Hi[static_cast<std::size_t>(p)] = coef;
        }
        ptrim2T(Hi);
        H[static_cast<std::size_t>(i)] = Hi;
    }
    ptrim3T(H);
    if (H.empty() || static_cast<int>(H.size()) - 1 != m) return {};
    // 4) conteudo em x: MDC em (y, z) de todos os coeficientes h_i.
    std::vector<std::vector<T>> cont;
    bool first = true;
    for (int i = 0; i <= m; ++i) {
        std::vector<std::vector<T>> c = H[static_cast<std::size_t>(i)];
        ptrim2T(c);
        if (c.empty() || pnorm2T<T>(c) == T(0)) continue;
        if (first) { cont = c; first = false; }
        else {
            cont = polyGCD2T<T>(cont, c);
            if (cont.empty()) return {};
        }
    }
    if (first) return {};
    std::vector<std::vector<std::vector<T>>> G = H;
    const T scH = pnorm3T<T>(H);
    for (int i = 0; i <= m; ++i) {
        std::vector<std::vector<T>> c = H[static_cast<std::size_t>(i)];
        if (c.empty() || pnorm2T<T>(c) == T(0)) { G[static_cast<std::size_t>(i)].clear(); continue; }
        std::vector<std::vector<T>> qq, rr;
        if (!polyDivMod2XT<T>(c, cont, qq, rr)) return {};
        if (!rr.empty() && pnorm2T<T>(rr) > T(1e-9) * scH) return {};
        G[static_cast<std::size_t>(i)] = qq;
        ptrim2T(G[static_cast<std::size_t>(i)]);
    }
    ptrim3T(G);
    if (G.empty()) return {};
    // 4b) conteudo em x de A e B: o G acima e o MDC das partes
    // primitivas em x; o MDC verdadeiro multiplica-o por
    // c = mdc(cont_x(A), cont_x(B)), onde cont_x e o MDC em (y,z)
    // de todos os coeficientes em x (sem isso, um MDC imprimitivo
    // em x, ex.: (y-z)(x+1), saia so como (x+1) e o simplify deixava
    // 0/0 no ponto removivel).
    {
        std::vector<std::vector<T>> cA, cB;
        bool fA = true, fB = true;
        for (int i = 0; i <= dax; ++i) {
            std::vector<std::vector<T>> c = A[static_cast<std::size_t>(i)];
            ptrim2T(c);
            if (c.empty() || pnorm2T<T>(c) == T(0)) continue;
            if (fA) { cA = c; fA = false; }
            else { cA = polyGCD2T<T>(cA, c); if (cA.empty()) return {}; }
        }
        for (int i = 0; i <= dbx; ++i) {
            std::vector<std::vector<T>> c = B[static_cast<std::size_t>(i)];
            ptrim2T(c);
            if (c.empty() || pnorm2T<T>(c) == T(0)) continue;
            if (fB) { cB = c; fB = false; }
            else { cB = polyGCD2T<T>(cB, c); if (cB.empty()) return {}; }
        }
        if (fA || fB) return {};
        const std::vector<std::vector<T>> c = polyGCD2T<T>(cA, cB);
        if (c.empty()) return {};
        if (!(c.size() == 1 && c[0].size() == 1)) {
            for (int i = 0; i <= m; ++i) {
                G[static_cast<std::size_t>(i)] = mul2DT<T>(G[static_cast<std::size_t>(i)], c);
                ptrim2T(G[static_cast<std::size_t>(i)]);
            }
            ptrim3T(G);
            if (G.empty()) return {};
        }
    }
    // 5) validacao: G divide A e B exatamente.
    std::vector<std::vector<std::vector<T>>> Q, R;
    const T scA = pnorm3T<T>(A), scB = pnorm3T<T>(B);
    if (!polyDivMod3XT<T>(A, G, Q, R)) return {};
    if (!R.empty() && pnorm3T<T>(R) > T(1e-9) * scA) return {};
    if (!polyDivMod3XT<T>(B, G, Q, R)) return {};
    if (!R.empty() && pnorm3T<T>(R) > T(1e-9) * scB) return {};
    return G;
}
// MDC em 3 variaveis: calcula em long double e converte de volta
// (mesmo motivo do polyGCD2T: a interpolacao de Newton amplifica o
// ruido; a validacao do Impl ja roda em long double e o chamador
// revalida em T).
template <typename T> inline std::vector<std::vector<std::vector<T>>> Engine::polyGCD3T(const std::vector<std::vector<std::vector<T>>>& Ain,
                                                                                 const std::vector<std::vector<std::vector<T>>>& Bin) {
    auto conv = [](const std::vector<std::vector<std::vector<T>>>& p) {
        std::vector<std::vector<std::vector<long double>>> q(p.size());
        for (std::size_t i = 0; i < p.size(); ++i) {
            q[i].assign(p[i].size(), std::vector<long double>());
            for (std::size_t j = 0; j < p[i].size(); ++j) {
                q[i][j].assign(p[i][j].size(), 0.0L);
                for (std::size_t k = 0; k < p[i][j].size(); ++k) q[i][j][k] = static_cast<long double>(p[i][j][k]);
            }
        }
        return q;
    };
    const std::vector<std::vector<std::vector<long double>>> Al = conv(Ain), Bl = conv(Bin);
    const std::vector<std::vector<std::vector<long double>>> Gl = polyGCD3TImpl<long double>(Al, Bl);
    if (Gl.empty()) return {};
    std::vector<std::vector<std::vector<T>>> G(Gl.size());
    for (std::size_t i = 0; i < Gl.size(); ++i) {
        G[i].assign(Gl[i].size(), std::vector<T>());
        for (std::size_t j = 0; j < Gl[i].size(); ++j) {
            G[i][j].assign(Gl[i][j].size(), T(0));
            for (std::size_t k = 0; k < Gl[i][j].size(); ++k) G[i][j][k] = static_cast<T>(Gl[i][j][k]);
        }
    }
    ptrim3T(G);
    return G;
}
// simplify(f) para funcao racional genuinamente multivariada em
// x, y, z: cancela o MDC 3D de N e D (polyGCD3T) e devolve N'/D'
// reconstruido (D' com coeficiente lider lex 1). Sem cancelamento,
// ou f nao racional em 3 variaveis, devolve f inalterado (sem
// reconstruir o no). Validacao: N' * D == N * D' em 8 pontos
// (eval3T, 1e-6 da escala).
template <typename T> inline Id Engine::simplifyRat3T(Id f) {
    std::vector<std::vector<std::vector<T>>> N, D;
    if (!ratCoef3T<T>(f, N, D)) return f;
    ptrim3T<T>(N); ptrim3T<T>(D);
    if (N.empty() || D.empty() || pnorm3T<T>(N) == T(0) || pnorm3T<T>(D) == T(0)) return f;
    auto zdeg = [](const std::vector<std::vector<std::vector<T>>>& p) {
        std::size_t m = 0;
        for (const auto& pl : p) for (const auto& row : pl) m = std::max(m, row.size());
        return static_cast<int>(m) - 1;
    };
    if (zdeg(N) == 0 && zdeg(D) == 0) return f;  // sem z: dominio do simplifyRat2T
    if (D.size() == 1 && D[0].size() == 1 && D[0][0].size() == 1) return f;  // polinomio: nada a cancelar
    const std::vector<std::vector<std::vector<T>>> G = polyGCD3T<T>(N, D);
    if (G.empty()) return f;
    if (G.size() == 1 && G[0].size() == 1 && G[0][0].size() == 1) return f;  // MDC constante
    const T scN = pnorm3T<T>(N), scD = pnorm3T<T>(D);
    std::vector<std::vector<std::vector<T>>> QN, RN, QD, RD;
    if (!polyDivMod3XT<T>(N, G, QN, RN)) return f;
    if (!polyDivMod3XT<T>(D, G, QD, RD)) return f;
    if (!RN.empty() && pnorm3T<T>(RN) > T(1e-9) * scN) return f;
    if (!RD.empty() && pnorm3T<T>(RD) > T(1e-9) * scD) return f;
    std::vector<std::vector<std::vector<T>>> Np = QN, Dp = QD;
    ptrim3T(Np); ptrim3T(Dp);
    if (Dp.empty()) return f;
    const auto [li, lj, lk] = lm3T<T>(Dp);
    if (li < 0) return f;
    const T lc = Dp[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)][static_cast<std::size_t>(lk)];
    if (lc == T(0) || !std::isfinite(lc)) return f;
    for (auto& pl : Np) for (auto& row : pl) for (T& v : row) v /= lc;
    for (auto& pl : Dp) for (auto& row : pl) for (T& v : row) v /= lc;
    ptrim3T(Np); ptrim3T(Dp);
    static const T pts[8][3] = {{T(0.3), T(1.7), T(-0.9)}, {T(1), T(2), T(3)}, {T(2), T(-1), T(0.5)},
                                {T(-1.5), T(0.25), T(2)}, {T(0), T(1), T(1)}, {T(3), T(3), T(3)},
                                {T(0.5), T(0.5), T(0.5)}, {T(2), T(2), T(-2)}};
    for (const auto& pt : pts) {
        T s1 = T(0), s2 = T(0), s3 = T(0), s4 = T(0);
        const T v1 = eval3T<T>(Np, pt[0], pt[1], pt[2], s1) * eval3T<T>(D, pt[0], pt[1], pt[2], s2);
        const T v2 = eval3T<T>(N, pt[0], pt[1], pt[2], s3) * eval3T<T>(Dp, pt[0], pt[1], pt[2], s4);
        if (std::abs(v1 - v2) > T(1e-6) * (s1 * s2 + s3 * s4 + T(1))) return f;
    }
    if (Dp.size() == 1 && Dp[0].size() == 1 && Dp[0][0].size() == 1) return fromCoef3T<T>(Np);
    return dv(fromCoef3T<T>(Np), fromCoef3T<T>(Dp));
}

// ======== item 11 (nucleo algebrico), parte 7: bases de Groebner ========
// Base de Groebner do ideal <f1, f2> em 2 variaveis (ordem lex x>y),
// pelo algoritmo de Buchberger com coeficientes em ponto flutuante
// (long double no modo preciso). Polinomio em 2 variaveis: c[i][j] e o
// coeficiente de x^i y^j (linhas = grau em x, colunas = grau em y,
// sempre com o mesmo comprimento por linha apos ptrim2T). Guardas:
// grau em cada variavel <= 18 na entrada, grau total <= 20 e base
// <= 16 no Buchberger; qualquer falha — ou a validacao final (todo
// S-par da base reduz a 0 e os geradores reduzem a 0) — devolve
// false e o chamador da erro claro, nunca uma base errada. Nao e a
// regra de partes polinomial proibida (rodadas 7/8) — e algebra de
// polinomios, sem expansao que cancele.
template <typename T> inline void Engine::ptrim2T(std::vector<std::vector<T>>& p) {
    while (!p.empty()) {
        bool allz = true;
        for (const T& v : p.back()) if (v != T(0)) { allz = false; break; }
        if (!allz) break;
        p.pop_back();
    }
    std::size_t my = 0;
    for (const auto& row : p) my = std::max(my, row.size());
    while (my > 0) {
        bool allz = true;
        for (const auto& row : p) if (row.size() > my - 1 && row[my - 1] != T(0)) { allz = false; break; }
        if (!allz) break;
        --my;
    }
    for (auto& row : p) row.resize(my);
    while (!p.empty() && p.back().empty()) p.pop_back();
}
template <typename T> inline T Engine::pnorm2T(const std::vector<std::vector<T>>& p) {
    T m = T(0);
    for (const auto& row : p) for (const T& v : row) m = std::max(m, std::abs(v));
    return m;
}
template <typename T> inline void Engine::ptrimTol2T(std::vector<std::vector<T>>& p, T tol) {
    for (auto& row : p) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
    ptrim2T(p);
}
// Monomio lider na ordem lex x>y: maior i, depois maior j.
template <typename T> inline std::pair<int, int> Engine::lm2T(const std::vector<std::vector<T>>& p) {
    for (int i = static_cast<int>(p.size()) - 1; i >= 0; --i)
        for (int j = static_cast<int>(p[static_cast<std::size_t>(i)].size()) - 1; j >= 0; --j)
            if (p[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)] != T(0)) return {i, j};
    return {-1, -1};
}
template <typename T> inline std::vector<std::vector<T>> Engine::padd2T(const std::vector<std::vector<T>>& a,
                                                                 const std::vector<std::vector<T>>& b) {
    const std::size_t nx = std::max(a.size(), b.size());
    std::size_t ny = 0;
    for (const auto& r : a) ny = std::max(ny, r.size());
    for (const auto& r : b) ny = std::max(ny, r.size());
    std::vector<std::vector<T>> c(nx, std::vector<T>(ny, T(0)));
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < a[i].size(); ++j) c[i][j] += a[i][j];
    for (std::size_t i = 0; i < b.size(); ++i)
        for (std::size_t j = 0; j < b[i].size(); ++j) c[i][j] += b[i][j];
    ptrim2T(c);
    return c;
}
template <typename T> inline std::vector<std::vector<T>> Engine::psub2T(const std::vector<std::vector<T>>& a,
                                                                 const std::vector<std::vector<T>>& b) {
    const std::size_t nx = std::max(a.size(), b.size());
    std::size_t ny = 0;
    for (const auto& r : a) ny = std::max(ny, r.size());
    for (const auto& r : b) ny = std::max(ny, r.size());
    std::vector<std::vector<T>> c(nx, std::vector<T>(ny, T(0)));
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < a[i].size(); ++j) c[i][j] += a[i][j];
    for (std::size_t i = 0; i < b.size(); ++i)
        for (std::size_t j = 0; j < b[i].size(); ++j) c[i][j] -= b[i][j];
    ptrim2T(c);
    return c;
}
template <typename T> inline std::vector<std::vector<T>> Engine::pmulMono2T(const std::vector<std::vector<T>>& p,
                                                                     int di, int dj, T s) {
    if (p.empty() || s == T(0)) return {};
    const std::size_t ny = p[0].size();
    std::vector<std::vector<T>> c(p.size() + static_cast<std::size_t>(di),
                                   std::vector<T>(ny + static_cast<std::size_t>(dj), T(0)));
    for (std::size_t i = 0; i < p.size(); ++i)
        for (std::size_t j = 0; j < p[i].size(); ++j) c[i + static_cast<std::size_t>(di)][j + static_cast<std::size_t>(dj)] = s * p[i][j];
    ptrim2T(c);
    return c;
}
// S-polinomio: L = mmc dos monomios lideres; S = (L/lt f) f - (L/lt g) g.
template <typename T> inline std::vector<std::vector<T>> Engine::sPoly2T(const std::vector<std::vector<T>>& f,
                                                                  const std::vector<std::vector<T>>& g) {
    const auto [fi, fj] = lm2T<T>(f);
    const auto [gi, gj] = lm2T<T>(g);
    const int li = std::max(fi, gi), lj = std::max(fj, gj);
    return psub2T<T>(pmulMono2T<T>(f, li - fi, lj - fj, T(1) / f[static_cast<std::size_t>(fi)][static_cast<std::size_t>(fj)]),
                     pmulMono2T<T>(g, li - gi, lj - gj, T(1) / g[static_cast<std::size_t>(gi)][static_cast<std::size_t>(gj)]));
}
// Divisao multivariada de h por G (resto em r); false se nao convergir
// dentro do guarda (2000 passos). Coeficientes <= 1e-12 da escala sao
// tratados como zero (mesma pratica do polyGCDT, la com 1e-9).
template <typename T> inline bool Engine::reduce2T(std::vector<std::vector<T>> h,
                                           const std::vector<std::vector<std::vector<T>>>& G,
                                           std::vector<std::vector<T>>& r) {
    r.clear();
    int guard = 0;
    while (true) {
        const T sc = std::max(T(1), pnorm2T<T>(h));
        ptrimTol2T<T>(h, T(1e-12) * sc);
        if (h.empty()) return true;
        if (++guard > 2000) return false;
        const auto [li, lj] = lm2T<T>(h);
        const T hc = h[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
        bool done = false;
        for (const auto& g : G) {
            const auto [gi, gj] = lm2T<T>(g);
            if (gi < 0 || gi > li || gj > lj) continue;
            h = psub2T<T>(h, pmulMono2T<T>(g, li - gi, lj - gj,
                                           hc / g[static_cast<std::size_t>(gi)][static_cast<std::size_t>(gj)]));
            done = true;
            break;
        }
        if (!done) {  // termo lider nao divisivel: vai para o resto
            if (r.size() < static_cast<std::size_t>(li) + 1) r.resize(static_cast<std::size_t>(li) + 1);
            if (r[static_cast<std::size_t>(li)].size() < static_cast<std::size_t>(lj) + 1)
                r[static_cast<std::size_t>(li)].resize(static_cast<std::size_t>(lj) + 1, T(0));
            r[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)] += hc;
            h[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)] = T(0);
            ptrim2T<T>(h);
        }
    }
}
// ---------- Groebner em 3 variaveis (item 11, parte 11) ----------
// Mesma maquinaria da parte 7, em grades 3D c[i][j][k] = coef. de
// x^i y^j z^k, ordem lex x>y>z. Guardas iguais: grau <= 18 em cada
// variavel na entrada, grau total <= 20 e base <= 16 no Buchberger;
// qualquer falha — ou a validacao final — devolve false e o
// chamador da erro claro, nunca uma base errada. Nao e a regra de
// partes polinomial proibida (rodadas 7/8) — e algebra de
// polinomios, sem expansao que cancele.
template <typename T> inline void Engine::ptrim3T(std::vector<std::vector<std::vector<T>>>& p) {
    while (!p.empty()) {
        bool allz = true;
        for (const auto& row : p.back()) {
            if (!allz) break;
            for (const T& v : row) if (v != T(0)) { allz = false; break; }
        }
        if (!allz) break;
        p.pop_back();
    }
    std::size_t my = 0, mz = 0;
    for (const auto& pl : p) {
        my = std::max(my, pl.size());
        for (const auto& row : pl) mz = std::max(mz, row.size());
    }
    while (my > 0) {
        bool allz = true;
        for (const auto& pl : p) {
            if (pl.size() > my - 1) {
                for (const T& v : pl[my - 1]) if (v != T(0)) { allz = false; break; }
                if (!allz) break;
            }
        }
        if (!allz) break;
        --my;
    }
    while (mz > 0) {
        bool allz = true;
        for (const auto& pl : p) {
            for (const auto& row : pl) {
                if (row.size() > mz - 1 && row[mz - 1] != T(0)) { allz = false; break; }
                if (!allz) break;
            }
            if (!allz) break;
        }
        if (!allz) break;
        --mz;
    }
    for (auto& pl : p) { pl.resize(my); for (auto& row : pl) row.resize(mz); }
    while (!p.empty() && p.back().empty()) p.pop_back();
}
template <typename T> inline T Engine::pnorm3T(const std::vector<std::vector<std::vector<T>>>& p) {
    T m = T(0);
    for (const auto& pl : p) for (const auto& row : pl) for (const T& v : row) m = std::max(m, std::abs(v));
    return m;
}
template <typename T> inline void Engine::ptrimTol3T(std::vector<std::vector<std::vector<T>>>& p, T tol) {
    for (auto& pl : p) for (auto& row : pl) for (T& v : row) if (std::abs(v) <= tol) v = T(0);
    ptrim3T(p);
}
// Monomio lider na ordem lex x>y>z: maior i, depois maior j, depois maior k.
template <typename T> inline std::tuple<int, int, int> Engine::lm3T(const std::vector<std::vector<std::vector<T>>>& p) {
    for (int i = static_cast<int>(p.size()) - 1; i >= 0; --i)
        for (int j = static_cast<int>(p[static_cast<std::size_t>(i)].size()) - 1; j >= 0; --j)
            for (int k = static_cast<int>(p[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)].size()) - 1; k >= 0; --k)
                if (p[static_cast<std::size_t>(i)][static_cast<std::size_t>(j)][static_cast<std::size_t>(k)] != T(0)) return {i, j, k};
    return {-1, -1, -1};
}
template <typename T> inline std::vector<std::vector<std::vector<T>>> Engine::padd3T(const std::vector<std::vector<std::vector<T>>>& a,
                                                                              const std::vector<std::vector<std::vector<T>>>& b) {
    const std::size_t nx = std::max(a.size(), b.size());
    std::size_t ny = 0, nz = 0;
    for (const auto& pl : a) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
    for (const auto& pl : b) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
    std::vector<std::vector<std::vector<T>>> c(nx, std::vector<std::vector<T>>(ny, std::vector<T>(nz, T(0))));
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < a[i].size(); ++j)
            for (std::size_t k = 0; k < a[i][j].size(); ++k) c[i][j][k] += a[i][j][k];
    for (std::size_t i = 0; i < b.size(); ++i)
        for (std::size_t j = 0; j < b[i].size(); ++j)
            for (std::size_t k = 0; k < b[i][j].size(); ++k) c[i][j][k] += b[i][j][k];
    ptrim3T(c);
    return c;
}
template <typename T> inline std::vector<std::vector<std::vector<T>>> Engine::psub3T(const std::vector<std::vector<std::vector<T>>>& a,
                                                                              const std::vector<std::vector<std::vector<T>>>& b) {
    const std::size_t nx = std::max(a.size(), b.size());
    std::size_t ny = 0, nz = 0;
    for (const auto& pl : a) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
    for (const auto& pl : b) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
    std::vector<std::vector<std::vector<T>>> c(nx, std::vector<std::vector<T>>(ny, std::vector<T>(nz, T(0))));
    for (std::size_t i = 0; i < a.size(); ++i)
        for (std::size_t j = 0; j < a[i].size(); ++j)
            for (std::size_t k = 0; k < a[i][j].size(); ++k) c[i][j][k] += a[i][j][k];
    for (std::size_t i = 0; i < b.size(); ++i)
        for (std::size_t j = 0; j < b[i].size(); ++j)
            for (std::size_t k = 0; k < b[i][j].size(); ++k) c[i][j][k] -= b[i][j][k];
    ptrim3T(c);
    return c;
}
template <typename T> inline std::vector<std::vector<std::vector<T>>> Engine::pmulMono3T(const std::vector<std::vector<std::vector<T>>>& p,
                                                                                  int di, int dj, int dk, T s) {
    if (p.empty() || s == T(0)) return {};
    const std::size_t ny = p[0].size();
    const std::size_t nz = p[0].empty() ? 0 : p[0][0].size();
    std::vector<std::vector<std::vector<T>>> c(p.size() + static_cast<std::size_t>(di),
        std::vector<std::vector<T>>(ny + static_cast<std::size_t>(dj), std::vector<T>(nz + static_cast<std::size_t>(dk), T(0))));
    for (std::size_t i = 0; i < p.size(); ++i)
        for (std::size_t j = 0; j < p[i].size(); ++j)
            for (std::size_t k = 0; k < p[i][j].size(); ++k)
                c[i + static_cast<std::size_t>(di)][j + static_cast<std::size_t>(dj)][k + static_cast<std::size_t>(dk)] = s * p[i][j][k];
    ptrim3T(c);
    return c;
}
// S-polinomio: L = mmc dos monomios lideres; S = (L/lt f) f - (L/lt g) g.
template <typename T> inline std::vector<std::vector<std::vector<T>>> Engine::sPoly3T(const std::vector<std::vector<std::vector<T>>>& f,
                                                                               const std::vector<std::vector<std::vector<T>>>& g) {
    const auto [fi, fj, fk] = lm3T<T>(f);
    const auto [gi, gj, gk] = lm3T<T>(g);
    const int li = std::max(fi, gi), lj = std::max(fj, gj), lk = std::max(fk, gk);
    return psub3T<T>(pmulMono3T<T>(f, li - fi, lj - fj, lk - fk, T(1) / f[static_cast<std::size_t>(fi)][static_cast<std::size_t>(fj)][static_cast<std::size_t>(fk)]),
                     pmulMono3T<T>(g, li - gi, lj - gj, lk - gk, T(1) / g[static_cast<std::size_t>(gi)][static_cast<std::size_t>(gj)][static_cast<std::size_t>(gk)]));
}
// Divisao multivariada de h por G (resto em r); false se nao convergir
// dentro do guarda (2000 passos). Coeficientes <= 1e-12 da escala sao
// tratados como zero (mesma pratica do reduce2T).
template <typename T> inline bool Engine::reduce3T(std::vector<std::vector<std::vector<T>>> h,
                                           const std::vector<std::vector<std::vector<std::vector<T>>>>& G,
                                           std::vector<std::vector<std::vector<T>>>& r) {
    r.clear();
    int guard = 0;
    while (true) {
        const T sc = std::max(T(1), pnorm3T<T>(h));
        ptrimTol3T<T>(h, T(1e-12) * sc);
        if (h.empty()) return true;
        if (++guard > 2000) return false;
        const auto [li, lj, lk] = lm3T<T>(h);
        const T hc = h[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)][static_cast<std::size_t>(lk)];
        bool done = false;
        for (const auto& g : G) {
            const auto [gi, gj, gk] = lm3T<T>(g);
            if (gi < 0 || gi > li || gj > lj || gk > lk) continue;
            h = psub3T<T>(h, pmulMono3T<T>(g, li - gi, lj - gj, lk - gk,
                                           hc / g[static_cast<std::size_t>(gi)][static_cast<std::size_t>(gj)][static_cast<std::size_t>(gk)]));
            done = true;
            break;
        }
        if (!done) {  // termo lider nao divisivel: vai para o resto
            if (r.size() < static_cast<std::size_t>(li) + 1) r.resize(static_cast<std::size_t>(li) + 1);
            if (r[static_cast<std::size_t>(li)].size() < static_cast<std::size_t>(lj) + 1)
                r[static_cast<std::size_t>(li)].resize(static_cast<std::size_t>(lj) + 1);
            if (r[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)].size() < static_cast<std::size_t>(lk) + 1)
                r[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)].resize(static_cast<std::size_t>(lk) + 1, T(0));
            r[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)][static_cast<std::size_t>(lk)] += hc;
            h[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)][static_cast<std::size_t>(lk)] = T(0);
            ptrim3T<T>(h);
        }
    }
}
// Buchberger em 3 variaveis: G e a base de Groebner reduzida (monica,
// ordenada por monomio lider lex x>y>z decrescente); false em qualquer
// falha de guarda ou de validacao.
template <typename T> inline bool Engine::groebnerBasis3T(const std::vector<std::vector<std::vector<std::vector<T>>>>& gensIn,
                                                  std::vector<std::vector<std::vector<std::vector<T>>>>& G) {
    G.clear();
    std::vector<std::vector<std::vector<std::vector<T>>>> gens;
    for (const auto& f : gensIn) {
        std::vector<std::vector<std::vector<T>>> p = f;
        ptrimTol3T<T>(p, T(1e-12) * std::max(T(1), pnorm3T<T>(p)));
        if (p.empty()) continue;
        const auto [li, lj, lk] = lm3T<T>(p);
        const T lc = p[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)][static_cast<std::size_t>(lk)];
        for (auto& pl : p) for (auto& row : pl) for (T& v : row) v /= lc;
        gens.push_back(std::move(p));
    }
    if (gens.empty()) return false;  // ideal nulo: sem base
    if (gens.size() == 1) { G = gens; return true; }  // um so gerador monico ja e base reduzida
    G = gens;
    std::vector<std::pair<int, int>> pairs;
    for (int i = 0; i < static_cast<int>(G.size()); ++i)
        for (int j = i + 1; j < static_cast<int>(G.size()); ++j) pairs.emplace_back(i, j);
    int iter = 0;
    while (!pairs.empty()) {
        if (++iter > 1000) return false;
        const auto [i, j] = pairs.back();
        pairs.pop_back();
        const auto [ai, aj, ak] = lm3T<T>(G[static_cast<std::size_t>(i)]);
        const auto [bi, bj, bk] = lm3T<T>(G[static_cast<std::size_t>(j)]);
        // criterio do produto: monomios lideres coprimos => S reduz a 0
        if (std::min(ai, bi) == 0 && std::min(aj, bj) == 0 && std::min(ak, bk) == 0) continue;
        std::vector<std::vector<std::vector<T>>> r;
        if (!reduce3T<T>(sPoly3T<T>(G[static_cast<std::size_t>(i)], G[static_cast<std::size_t>(j)]), G, r)) return false;
        ptrimTol3T<T>(r, T(1e-12) * std::max(T(1), pnorm3T<T>(r)));
        if (r.empty()) continue;
        int deg = 0;
        for (int a = 0; a < static_cast<int>(r.size()); ++a)
            for (int b = 0; b < static_cast<int>(r[static_cast<std::size_t>(a)].size()); ++b)
                for (int c = 0; c < static_cast<int>(r[static_cast<std::size_t>(a)][static_cast<std::size_t>(b)].size()); ++c)
                    if (r[static_cast<std::size_t>(a)][static_cast<std::size_t>(b)][static_cast<std::size_t>(c)] != T(0))
                        deg = std::max(deg, a + b + c);
        if (deg > 20 || static_cast<int>(G.size()) >= 16) return false;
        const auto [li, lj, lk] = lm3T<T>(r);
        const T lc = r[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)][static_cast<std::size_t>(lk)];
        for (auto& pl : r) for (auto& row : pl) for (T& v : row) v /= lc;
        const int ni = static_cast<int>(G.size());
        G.push_back(r);
        for (int k = 0; k < ni; ++k) pairs.emplace_back(k, ni);
    }
    // base minimal: tira g cujo LM e divisivel pelo LM de outro
    // (em LM igual, fica o de menor indice)
    std::vector<std::vector<std::vector<std::vector<T>>>> min;
    for (int i = 0; i < static_cast<int>(G.size()); ++i) {
        const auto [li, lj, lk] = lm3T<T>(G[static_cast<std::size_t>(i)]);
        bool drop = false;
        for (int j = 0; j < static_cast<int>(G.size()) && !drop; ++j) {
            if (i == j) continue;
            const auto [mi, mj, mk] = lm3T<T>(G[static_cast<std::size_t>(j)]);
            if (mi <= li && mj <= lj && mk <= lk && (mi < li || mj < lj || mk < lk || j < i)) drop = true;
        }
        if (!drop) min.push_back(G[static_cast<std::size_t>(i)]);
    }
    G = std::move(min);
    // base reduzida: cada g reduzido pelos demais, monico
    for (int i = 0; i < static_cast<int>(G.size()); ++i) {
        std::vector<std::vector<std::vector<std::vector<T>>>> others;
        for (int j = 0; j < static_cast<int>(G.size()); ++j)
            if (j != i) others.push_back(G[static_cast<std::size_t>(j)]);
        std::vector<std::vector<std::vector<T>>> r;
        if (!reduce3T<T>(G[static_cast<std::size_t>(i)], others, r)) return false;
        ptrimTol3T<T>(r, T(1e-12) * std::max(T(1), pnorm3T<T>(r)));
        if (r.empty()) return false;
        const auto [li, lj, lk] = lm3T<T>(r);
        const T lc = r[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)][static_cast<std::size_t>(lk)];
        for (auto& pl : r) for (auto& row : pl) for (T& v : row) v /= lc;
        G[static_cast<std::size_t>(i)] = std::move(r);
    }
    std::sort(G.begin(), G.end(), [](const std::vector<std::vector<std::vector<T>>>& a, const std::vector<std::vector<std::vector<T>>>& b) {
        const auto [ai, aj, ak] = lm3T<T>(a);
        const auto [bi, bj, bk] = lm3T<T>(b);
        if (ai != bi) return ai > bi;
        if (aj != bj) return aj > bj;
        return ak > bk;
    });
    // validacao: todo S-par da base reduz a 0 e os geradores reduzem a 0
    for (int i = 0; i < static_cast<int>(G.size()); ++i)
        for (int j = i + 1; j < static_cast<int>(G.size()); ++j) {
            const std::vector<std::vector<std::vector<T>>> s = sPoly3T<T>(G[static_cast<std::size_t>(i)], G[static_cast<std::size_t>(j)]);
            std::vector<std::vector<std::vector<T>>> r;
            if (!reduce3T<T>(s, G, r)) return false;
            if (pnorm3T<T>(r) > T(1e-9) * std::max(T(1), pnorm3T<T>(s))) return false;
        }
    for (const auto& f : gensIn) {
        std::vector<std::vector<std::vector<T>>> r;
        if (!reduce3T<T>(f, G, r)) return false;
        if (pnorm3T<T>(r) > T(1e-9) * std::max(T(1), pnorm3T<T>(f))) return false;
    }
    return true;
}
// Buchberger: G e a base de Groebner reduzida (monica, ordenada por
// monomio lider lex decrescente); false em qualquer falha de guarda
// ou de validacao. gensIn sao os geradores do ideal (item 11,
// parte 9: 2..4 geradores; antes so 2).
template <typename T> inline bool Engine::groebnerBasisT(const std::vector<std::vector<std::vector<T>>>& gensIn,
                                                 std::vector<std::vector<std::vector<T>>>& G) {
    G.clear();
    std::vector<std::vector<std::vector<T>>> gens;
    for (const auto& f : gensIn) {
        std::vector<std::vector<T>> p = f;
        ptrimTol2T<T>(p, T(1e-12) * std::max(T(1), pnorm2T<T>(p)));
        if (p.empty()) continue;
        const auto [li, lj] = lm2T<T>(p);
        const T lc = p[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
        for (auto& row : p) for (T& v : row) v /= lc;
        gens.push_back(std::move(p));
    }
    if (gens.empty()) return false;  // ideal nulo: sem base
    if (gens.size() == 1) { G = gens; return true; }  // um so gerador monico ja e base reduzida
    G = gens;
    std::vector<std::pair<int, int>> pairs;
    for (int i = 0; i < static_cast<int>(G.size()); ++i)
        for (int j = i + 1; j < static_cast<int>(G.size()); ++j) pairs.emplace_back(i, j);
    int iter = 0;
    while (!pairs.empty()) {
        if (++iter > 1000) return false;
        const auto [i, j] = pairs.back();
        pairs.pop_back();
        const auto [ai, aj] = lm2T<T>(G[static_cast<std::size_t>(i)]);
        const auto [bi, bj] = lm2T<T>(G[static_cast<std::size_t>(j)]);
        // criterio do produto: monomios lideres coprimos => S reduz a 0
        if (std::min(ai, bi) == 0 && std::min(aj, bj) == 0) continue;
        std::vector<std::vector<T>> r;
        if (!reduce2T<T>(sPoly2T<T>(G[static_cast<std::size_t>(i)], G[static_cast<std::size_t>(j)]), G, r)) return false;
        ptrimTol2T<T>(r, T(1e-12) * std::max(T(1), pnorm2T<T>(r)));
        if (r.empty()) continue;
        int deg = 0;
        for (int a = 0; a < static_cast<int>(r.size()); ++a)
            for (int b = 0; b < static_cast<int>(r[static_cast<std::size_t>(a)].size()); ++b)
                if (r[static_cast<std::size_t>(a)][static_cast<std::size_t>(b)] != T(0)) deg = std::max(deg, a + b);
        if (deg > 20 || static_cast<int>(G.size()) >= 16) return false;
        const auto [li, lj] = lm2T<T>(r);
        const T lc = r[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
        for (auto& row : r) for (T& v : row) v /= lc;
        const int ni = static_cast<int>(G.size());
        G.push_back(r);
        for (int k = 0; k < ni; ++k) pairs.emplace_back(k, ni);
    }
    // base minimal: tira g cujo LM e divisivel pelo LM de outro
    // (em LM igual, fica o de menor indice)
    std::vector<std::vector<std::vector<T>>> min;
    for (int i = 0; i < static_cast<int>(G.size()); ++i) {
        const auto [li, lj] = lm2T<T>(G[static_cast<std::size_t>(i)]);
        bool drop = false;
        for (int j = 0; j < static_cast<int>(G.size()) && !drop; ++j) {
            if (i == j) continue;
            const auto [mi, mj] = lm2T<T>(G[static_cast<std::size_t>(j)]);
            if (mi <= li && mj <= lj && (mi < li || mj < lj || j < i)) drop = true;
        }
        if (!drop) min.push_back(G[static_cast<std::size_t>(i)]);
    }
    G = std::move(min);
    // base reduzida: cada g reduzido pelos demais, monico
    for (int i = 0; i < static_cast<int>(G.size()); ++i) {
        std::vector<std::vector<std::vector<T>>> others;
        for (int j = 0; j < static_cast<int>(G.size()); ++j)
            if (j != i) others.push_back(G[static_cast<std::size_t>(j)]);
        std::vector<std::vector<T>> r;
        if (!reduce2T<T>(G[static_cast<std::size_t>(i)], others, r)) return false;
        ptrimTol2T<T>(r, T(1e-12) * std::max(T(1), pnorm2T<T>(r)));
        if (r.empty()) return false;
        const auto [li, lj] = lm2T<T>(r);
        const T lc = r[static_cast<std::size_t>(li)][static_cast<std::size_t>(lj)];
        for (auto& row : r) for (T& v : row) v /= lc;
        G[static_cast<std::size_t>(i)] = std::move(r);
    }
    std::sort(G.begin(), G.end(), [](const std::vector<std::vector<T>>& a, const std::vector<std::vector<T>>& b) {
        const auto [ai, aj] = lm2T<T>(a);
        const auto [bi, bj] = lm2T<T>(b);
        if (ai != bi) return ai > bi;
        return aj > bj;
    });
    // validacao: todo S-par da base reduz a 0 e os geradores reduzem a 0
    for (int i = 0; i < static_cast<int>(G.size()); ++i)
        for (int j = i + 1; j < static_cast<int>(G.size()); ++j) {
            const std::vector<std::vector<T>> s = sPoly2T<T>(G[static_cast<std::size_t>(i)], G[static_cast<std::size_t>(j)]);
            std::vector<std::vector<T>> r;
            if (!reduce2T<T>(s, G, r)) return false;
            if (pnorm2T<T>(r) > T(1e-9) * std::max(T(1), pnorm2T<T>(s))) return false;
        }
    for (const auto& f : gensIn) {
        std::vector<std::vector<T>> r;
        if (!reduce2T<T>(f, G, r)) return false;
        if (pnorm2T<T>(r) > T(1e-9) * std::max(T(1), pnorm2T<T>(f))) return false;
    }
    return true;
}
// coeficientes de polinomio em x e y: c[i][j] = coef. de x^i y^j.
// Template em T (item 9, parte 3): como polyCoefT, mas em 2 variaveis
// (item 11, parte 7). Grau em cada variavel <= 18.
template <typename T> inline bool Engine::polyCoef2T(Id i, std::vector<std::vector<T>>& c, int depth) const {
    if (depth > 40) return false;
    const Node nd = t[i];
    std::vector<std::vector<T>> p, q;
    switch (nd.op) {
        case Op::Const: c = {{static_cast<T>(nd.v)}}; return true;
        case Op::Var: c = {{T(0)}, {T(1)}}; return true;
        case Op::VarY: c = {{T(0), T(1)}}; return true;
        case Op::Neg:
            if (!polyCoef2T<T>(nd.a, c, depth + 1)) return false;
            for (auto& row : c) for (T& v : row) v = -v;
            return true;
        case Op::Add: case Op::Sub: {
            if (!polyCoef2T<T>(nd.a, p, depth + 1) || !polyCoef2T<T>(nd.b, q, depth + 1)) return false;
            const std::size_t nx = std::max(p.size(), q.size());
            std::size_t ny = 0;
            for (const auto& r : p) ny = std::max(ny, r.size());
            for (const auto& r : q) ny = std::max(ny, r.size());
            c.assign(nx, std::vector<T>(ny, T(0)));
            for (std::size_t a = 0; a < p.size(); ++a)
                for (std::size_t b = 0; b < p[a].size(); ++b) c[a][b] += p[a][b];
            for (std::size_t a = 0; a < q.size(); ++a)
                for (std::size_t b = 0; b < q[a].size(); ++b) c[a][b] += nd.op == Op::Add ? q[a][b] : -q[a][b];
            ptrim2T<T>(c);
            return true;
        }
        case Op::Mul: {
            if (!polyCoef2T<T>(nd.a, p, depth + 1) || !polyCoef2T<T>(nd.b, q, depth + 1)) return false;
            if (p.size() + q.size() > 20) return false;  // grau em x <= 18
            std::size_t py = 0, qy = 0;
            for (const auto& r : p) py = std::max(py, r.size());
            for (const auto& r : q) qy = std::max(qy, r.size());
            if (py + qy > 20) return false;  // grau em y <= 18
            c.assign(p.size() + q.size() - 1, std::vector<T>(py + qy - 1, T(0)));
            for (std::size_t a = 0; a < p.size(); ++a)
                for (std::size_t b = 0; b < p[a].size(); ++b)
                    for (std::size_t d = 0; d < q.size(); ++d)
                        for (std::size_t e = 0; e < q[d].size(); ++e) c[a + d][b + e] += p[a][b] * q[d][e];
            ptrim2T<T>(c);
            return true;
        }
        case Op::PowI: {
            if (nd.n < 0 || nd.n > 32 || !polyCoef2T<T>(nd.a, p, depth + 1)) return false;
            c = {{T(1)}};
            for (int k = 0; k < nd.n; ++k) {
                std::size_t py = 0, cy = 0;
                for (const auto& r : p) py = std::max(py, r.size());
                for (const auto& r : c) cy = std::max(cy, r.size());
                if (c.size() + p.size() > 20 || cy + py > 20) return false;
                std::vector<std::vector<T>> r(c.size() + p.size() - 1, std::vector<T>(cy + py - 1, T(0)));
                for (std::size_t a = 0; a < c.size(); ++a)
                    for (std::size_t b = 0; b < c[a].size(); ++b)
                        for (std::size_t d = 0; d < p.size(); ++d)
                            for (std::size_t e = 0; e < p[d].size(); ++e) r[a + d][b + e] += c[a][b] * p[d][e];
                c = std::move(r);
            }
            ptrim2T<T>(c);
            return true;
        }
        case Op::Div:
            if (!t[nd.b].hasX && !t[nd.b].hasY && polyCoef2T<T>(nd.a, c, depth + 1)) {
                for (auto& row : c) for (T& v : row) v /= t[nd.b].v;
                return true;
            }
            return false;
        default: return false;
    }
}
inline bool Engine::polyCoef2(Id i, std::vector<std::vector<double>>& c, int depth) const { return polyCoef2T<double>(i, c, depth); }

inline bool Engine::polyCoef2L(Id i, std::vector<std::vector<long double>>& c, int depth) const { return polyCoef2T<long double>(i, c, depth); }

// Reconstrói o nó de um polinômio em x e y a partir de c[i][j]
// (soma de termos c*x^i*y^j, como fromCoefT para 1 variável).
template <typename T> inline Id Engine::fromCoef2T(const std::vector<std::vector<T>>& c) {
    Id r = NIL;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j) {
            if (c[i][j] == 0) continue;
            Id term = cst(c[i][j]);
            if (i > 0) term = mul(term, ipw(X, static_cast<int>(i)));
            if (j > 0) term = mul(term, ipw(Y, static_cast<int>(j)));
            r = r == NIL ? term : add(r, term);
        }
    return r == NIL ? cst(0) : r;
}
// Coeficientes de polinomio em x, y e z: c[i][j][k] = coef. de
// x^i y^j z^k (item 11, parte 11). Grau em cada variavel <= 18.
template <typename T> inline bool Engine::polyCoef3T(Id i, std::vector<std::vector<std::vector<T>>>& c, int depth) const {
    if (depth > 40) return false;
    const Node nd = t[i];
    std::vector<std::vector<std::vector<T>>> p, q;
    switch (nd.op) {
        case Op::Const: c = {{{static_cast<T>(nd.v)}}}; return true;
        case Op::Var: c = {{{T(0)}}, {{T(1)}}}; return true;
        case Op::VarY: c = {{{T(0)}, {T(1)}}}; return true;
        case Op::VarZ: c = {{{T(0), T(1)}}}; return true;
        case Op::Neg:
            if (!polyCoef3T<T>(nd.a, c, depth + 1)) return false;
            for (auto& pl : c) for (auto& row : pl) for (T& v : row) v = -v;
            return true;
        case Op::Add: case Op::Sub: {
            if (!polyCoef3T<T>(nd.a, p, depth + 1) || !polyCoef3T<T>(nd.b, q, depth + 1)) return false;
            const std::size_t nx = std::max(p.size(), q.size());
            std::size_t ny = 0, nz = 0;
            for (const auto& pl : p) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
            for (const auto& pl : q) { ny = std::max(ny, pl.size()); for (const auto& row : pl) nz = std::max(nz, row.size()); }
            c.assign(nx, std::vector<std::vector<T>>(ny, std::vector<T>(nz, T(0))));
            for (std::size_t a = 0; a < p.size(); ++a)
                for (std::size_t b = 0; b < p[a].size(); ++b)
                    for (std::size_t d = 0; d < p[a][b].size(); ++d) c[a][b][d] += p[a][b][d];
            for (std::size_t a = 0; a < q.size(); ++a)
                for (std::size_t b = 0; b < q[a].size(); ++b)
                    for (std::size_t d = 0; d < q[a][b].size(); ++d) c[a][b][d] += nd.op == Op::Add ? q[a][b][d] : -q[a][b][d];
            ptrim3T<T>(c);
            return true;
        }
        case Op::Mul: {
            if (!polyCoef3T<T>(nd.a, p, depth + 1) || !polyCoef3T<T>(nd.b, q, depth + 1)) return false;
            if (p.size() + q.size() > 22) return false;  // grau em x <= 20
            std::size_t py = 0, qy = 0, pz = 0, qz = 0;
            for (const auto& pl : p) { py = std::max(py, pl.size()); for (const auto& row : pl) pz = std::max(pz, row.size()); }
            for (const auto& pl : q) { qy = std::max(qy, pl.size()); for (const auto& row : pl) qz = std::max(qz, row.size()); }
            if (py + qy > 22 || pz + qz > 22) return false;  // grau em y, z <= 20
            c.assign(p.size() + q.size() - 1, std::vector<std::vector<T>>(py + qy - 1, std::vector<T>(pz + qz - 1, T(0))));
            for (std::size_t a = 0; a < p.size(); ++a)
                for (std::size_t b = 0; b < p[a].size(); ++b)
                    for (std::size_t d = 0; d < p[a][b].size(); ++d)
                        for (std::size_t e = 0; e < q.size(); ++e)
                            for (std::size_t f = 0; f < q[e].size(); ++f)
                                for (std::size_t g = 0; g < q[e][f].size(); ++g)
                                    c[a + e][b + f][d + g] += p[a][b][d] * q[e][f][g];
            ptrim3T<T>(c);
            return true;
        }
        case Op::PowI: {
            if (nd.n < 0 || nd.n > 32 || !polyCoef3T<T>(nd.a, p, depth + 1)) return false;
            c = {{{T(1)}}};
            for (int k = 0; k < nd.n; ++k) {
                std::size_t py = 0, cy = 0, pz = 0, cz = 0;
                for (const auto& pl : p) { py = std::max(py, pl.size()); for (const auto& row : pl) pz = std::max(pz, row.size()); }
                for (const auto& pl : c) { cy = std::max(cy, pl.size()); for (const auto& row : pl) cz = std::max(cz, row.size()); }
                if (c.size() + p.size() > 22 || cy + py > 22 || cz + pz > 22) return false;
                std::vector<std::vector<std::vector<T>>> r(c.size() + p.size() - 1,
                    std::vector<std::vector<T>>(cy + py - 1, std::vector<T>(cz + pz - 1, T(0))));
                for (std::size_t a = 0; a < c.size(); ++a)
                    for (std::size_t b = 0; b < c[a].size(); ++b)
                        for (std::size_t d = 0; d < c[a][b].size(); ++d)
                            for (std::size_t e = 0; e < p.size(); ++e)
                                for (std::size_t f = 0; f < p[e].size(); ++f)
                                    for (std::size_t g = 0; g < p[e][f].size(); ++g)
                                        r[a + e][b + f][d + g] += c[a][b][d] * p[e][f][g];
                c = std::move(r);
            }
            ptrim3T<T>(c);
            return true;
        }
        case Op::Div:
            // hasY cobre z (VarZ poe hy = true), entao divisor com
            // z e rejeitado como antes; divisor constante ok.
            if (!t[nd.b].hasX && !t[nd.b].hasY && polyCoef3T<T>(nd.a, c, depth + 1)) {
                for (auto& pl : c) for (auto& row : pl) for (T& v : row) v /= t[nd.b].v;
                return true;
            }
            return false;
        default: return false;
    }
}
// Reconstrói o nó de um polinômio em x, y e z a partir de c[i][j][k]
// (soma de termos c*x^i*y^j*z^k, como fromCoef2T).
template <typename T> inline Id Engine::fromCoef3T(const std::vector<std::vector<std::vector<T>>>& c) {
    Id r = NIL;
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k) {
                if (c[i][j][k] == 0) continue;
                Id term = cst(c[i][j][k]);
                if (i > 0) term = mul(term, ipw(X, static_cast<int>(i)));
                if (j > 0) term = mul(term, ipw(Y, static_cast<int>(j)));
                if (k > 0) term = mul(term, ipw(Z, static_cast<int>(k)));
                r = r == NIL ? term : add(r, term);
            }
    return r == NIL ? cst(0) : r;
}
// Algum no da arvore usa z? (VarZ; o hasY nao distingue y de z.)
// Despacha o groebner entre o caminho 2D e o 3D.
inline bool Engine::hasVarZ(Id i, int depth) const {
    if (depth > 64) return false;
    const Node nd = t[i];
    if (nd.op == Op::VarZ) return true;
    if (nd.op == Op::Const || nd.op == Op::Var || nd.op == Op::VarY || nd.op == Op::VarYp || nd.op == Op::VarU) return false;
    return hasVarZ(nd.a, depth + 1) || hasVarZ(nd.b, depth + 1) || hasVarZ(nd.c, depth + 1);
}
// Numero de polinomios da base de Groebner de <fs>; -1 quando
// algum fi nao e polinomio em x e y (grau <= 18 em cada variavel)
// ou o Buchberger nao converge nos guardas. (item 11, parte 9:
// fs tem 2..4 geradores.)
template <typename T> inline int Engine::groebnerCountT(const std::vector<Id>& fs) const {
    for (const Id& f : fs) if (hasVarZ(f)) return groebnerCount3T<T>(fs);
    std::vector<std::vector<std::vector<T>>> ps;
    std::vector<std::vector<std::vector<T>>> G;
    for (const Id& f : fs) {
        std::vector<std::vector<T>> p;
        if (!polyCoef2T<T>(f, p)) return -1;
        ps.push_back(std::move(p));
    }
    if (!groebnerBasisT<T>(ps, G)) return -1;
    return static_cast<int>(G.size());
}
// Contagem no caminho 3D (algum gerador usa z): base lex x>y>z.
// Se o Buchberger em double falhar por ruido (validacao), refaz
// em long double — a base volta validada; falhas de guarda (grau
// total > 20, base > 16) falham igual nos dois. O caminho 2D nao
// muda (comportamento bit-identico preservado).
template <typename T> inline int Engine::groebnerCount3T(const std::vector<Id>& fs) const {
    std::vector<std::vector<std::vector<std::vector<T>>>> ps;
    std::vector<std::vector<std::vector<std::vector<T>>>> G;
    for (const Id& f : fs) {
        std::vector<std::vector<std::vector<T>>> p;
        if (!polyCoef3T<T>(f, p)) return -1;
        ps.push_back(std::move(p));
    }
    if (groebnerBasis3T<T>(ps, G)) return static_cast<int>(G.size());
    if constexpr (std::is_same_v<T, double>) return groebnerCount3T<long double>(fs);
    if (groebnerBasis3TAnyT<T>(ps, G)) return static_cast<int>(G.size());  // parte 14: ordens lex alternadas
    return -1;
}
inline int Engine::groebnerCount(Id f1, Id f2) const { return groebnerCountT<double>({f1, f2}); }

inline int Engine::groebnerCountL(Id f1, Id f2) const { return groebnerCountT<long double>({f1, f2}); }

inline int Engine::groebnerCountV(const std::vector<Id>& fs) const { return groebnerCountT<double>(fs); }

inline int Engine::groebnerCountVL(const std::vector<Id>& fs) const { return groebnerCountT<long double>(fs); }

// groebner(fs): o 1o polinomio da base; groebner(fs,0): o numero
// de polinomios da base; groebner(fs,k): o k-esimo polinomio monico
// (k >= 1, na ordem de monomio lider lex decrescente do
// groebnerBasisT). NIL quando nao ha base (o parser da erro claro).
template <typename T> inline Id Engine::groebnerRatT(const std::vector<Id>& fs, int k) {
    for (const Id& f : fs) if (hasVarZ(f)) return groebnerRat3T<T>(fs, k);
    std::vector<std::vector<std::vector<T>>> ps;
    std::vector<std::vector<std::vector<T>>> G;
    for (const Id& f : fs) {
        std::vector<std::vector<T>> p;
        if (!polyCoef2T<T>(f, p)) return NIL;
        ps.push_back(std::move(p));
    }
    if (!groebnerBasisT<T>(ps, G)) return NIL;
    if (k == 0) return cst(T(G.size()));
    if (k >= 1) {
        if (k > static_cast<int>(G.size())) return NIL;
        return fromCoef2T<T>(G[static_cast<std::size_t>(k) - 1]);
    }
    return fromCoef2T<T>(G[0]);
}
// groebner no caminho 3D (algum gerador usa z): mesma semantica,
// com a base lex x>y>z do groebnerBasis3T e fromCoef3T. Se o
// Buchberger em double falhar por ruido (validacao), refaz em long
// double e devolve o no com esses coeficientes (o no guarda long
// double desde o item 9) — mesma regra da contagem acima. Se
// x>y>z falhar nas duas precisoes, tenta as outras 5 ordens lex
// (groebnerBasis3TAnyT, parte 14) e devolve a primeira base que
// valida, ainda reduzida e do mesmo ideal — so a ordem lex (e a
// ordem dos polinomios por k) muda.
template <typename T> inline Id Engine::groebnerRat3T(const std::vector<Id>& fs, int k) {
    std::vector<std::vector<std::vector<std::vector<T>>>> ps;
    std::vector<std::vector<std::vector<std::vector<T>>>> G;
    for (const Id& f : fs) {
        std::vector<std::vector<std::vector<T>>> p;
        if (!polyCoef3T<T>(f, p)) return NIL;
        ps.push_back(std::move(p));
    }
    if (!groebnerBasis3T<T>(ps, G)) {
        if constexpr (std::is_same_v<T, double>) return groebnerRat3T<long double>(fs, k);
        if (!groebnerBasis3TAnyT<T>(ps, G)) return NIL;  // parte 14: ordens lex alternadas
    }
    if (k == 0) return cst(T(G.size()));
    if (k >= 1) {
        if (k > static_cast<int>(G.size())) return NIL;
        return fromCoef3T<T>(G[static_cast<std::size_t>(k) - 1]);
    }
    return fromCoef3T<T>(G[0]);
}
inline Id Engine::groebnerRat(Id f1, Id f2, int k) { return groebnerRatT<double>({f1, f2}, k); }

inline Id Engine::groebnerRatL(Id f1, Id f2, int k) { return groebnerRatT<long double>({f1, f2}, k); }

inline Id Engine::groebnerRatV(const std::vector<Id>& fs, int k) { return groebnerRatT<double>(fs, k); }

inline Id Engine::groebnerRatVL(const std::vector<Id>& fs, int k) { return groebnerRatT<long double>(fs, k); }


// ---------- raizes reais distintas de um polinomio univariado ----------
// (item 11, parte 8: gsolve). Recebe os coeficientes c[j] de x^j e
// devolve as raizes reais distintas em ordem crescente. Parte livre
// de quadrados de Yun (polySqfreeT) para nao perder raiz de
// multiplicidade par (sem troca de sinal); grau <= 2 pela formula
// estavel (mesma de solvePoly, com limiar de raiz dupla em ~100 eps
// da escala); grau >= 3 por varredura fina (4096 subintervalos
// dentro do limite de Lagrange 2*max|a_i/a_n|^{1/(n-i)}) + Newton
// salvaguardado por bissecao sobre os coeficientes (Horner). Se o
// Yun falhar, usa os coeficientes originais (perde so raiz de
// multiplicidade par — mesma limitacao do caminho numerico de
// solve). false so em coeficiente nao-finito ou limite invalido.
template <typename T> inline bool Engine::polyRealRootsT(const std::vector<T>& cin, std::vector<T>& roots) {
    roots.clear();
    std::vector<T> c = cin;
    ptrim(c);
    if (c.empty()) return true;  // polinomio nulo: sem raiz isolada
    for (const T& v : c) if (!std::isfinite(v)) return false;
    const int deg = static_cast<int>(c.size()) - 1;
    if (deg < 1) return true;  // constante nao-nula: sem raiz
    // parte livre de quadrados: mesmas raizes distintas, todas simples
    std::vector<T> sq = c;
    if (deg >= 2) {
        std::vector<std::pair<std::vector<T>, int>> fac;
        if (polySqfreeT<T>(c, fac)) {
            sq = {T(1)};
            for (const auto& fv : fac) {
                std::vector<T> r(sq.size() + fv.first.size() - 1, T(0));
                for (std::size_t i = 0; i < sq.size(); ++i)
                    for (std::size_t j = 0; j < fv.first.size(); ++j) r[i + j] += sq[i] * fv.first[j];
                sq = std::move(r);
            }
            ptrim(sq);
        }
    }
    const int d = static_cast<int>(sq.size()) - 1;
    if (d < 1) return true;
    if (d == 1) {
        T r = -sq[0] / sq[1];
        if (r == T(0)) r = T(0);
        roots.push_back(r);
        return true;
    }
    if (d == 2) {
        const T c0 = sq[0], c1 = sq[1], c2 = sq[2];
        const T sc = c1 * c1 + T(4) * std::abs(c2 * c0);
        const T D = c1 * c1 - T(4) * c2 * c0;
        if (D < T(0) || !std::isfinite(D)) return true;
        if (D <= T(100) * std::numeric_limits<T>::epsilon() * std::max(T(1), sc)) {
            T rd = -c1 / (T(2) * c2);
            if (rd == T(0)) rd = T(0);
            roots.push_back(rd);
            return true;
        }
        const T s = std::sqrt(D);
        const T q = T(-0.5) * (c1 + std::copysign(s, c1));
        T r1 = q / c2;
        T r2 = q == T(0) ? -c1 / c2 - r1 : c0 / q;
        if (r1 == T(0)) r1 = T(0);
        if (r2 == T(0)) r2 = T(0);
        if (r1 > r2) std::swap(r1, r2);
        roots.push_back(r1);
        roots.push_back(r2);
        return true;
    }
    // grau >= 3: limite de Lagrange B = 2*max|a_i/a_n|^{1/(n-i)}
    T B = T(0);
    for (int i = 0; i < d; ++i)
        B = std::max(B, std::pow(std::abs(sq[static_cast<std::size_t>(i)] / sq[static_cast<std::size_t>(d)]),
                                 T(1) / T(d - i)));
    B = T(2.02) * B;
    if (!std::isfinite(B) || B <= T(0)) return false;
    auto F = [&](T x) {
        T v = T(0);
        for (int i = d; i >= 0; --i) v = v * x + sq[static_cast<std::size_t>(i)];
        return v;
    };
    std::vector<T> dv(static_cast<std::size_t>(d));
    for (int i = 1; i <= d; ++i) dv[static_cast<std::size_t>(i) - 1] = sq[static_cast<std::size_t>(i)] * T(i);
    auto Dv = [&](T x) {
        T v = T(0);
        for (int i = d - 1; i >= 0; --i) v = v * x + dv[static_cast<std::size_t>(i)];
        return v;
    };
    constexpr int kScan = 4096;
    std::vector<T> found;
    T u = -B, fu = F(u);
    if (fu == T(0)) found.push_back(u);
    for (int i = 1; i <= kScan; ++i) {
        const T v = -B + T(2) * B * T(i) / T(kScan);
        const T fv = F(v);
        if (fv == T(0)) {
            found.push_back(v);
        } else if (std::isfinite(fv) && std::isfinite(fu) && fu * fv < T(0)) {
            T lo = u, hi = v, flo = fu;
            T x = T(0.5) * (lo + hi);
            for (int it = 0; it < 100; ++it) {
                const T fx = F(x);
                if (fx == T(0)) break;
                if (flo * fx < T(0)) hi = x; else { lo = x; flo = fx; }
                if (hi - lo <= T(4) * std::numeric_limits<T>::epsilon() * (T(1) + std::abs(x))) break;
                T xn = T(0.5) * (lo + hi);
                const T dd = Dv(x);
                if (std::isfinite(dd) && dd != T(0)) {
                    const T cand = x - fx / dd;
                    if (cand > lo && cand < hi) xn = cand;
                }
                x = xn;
            }
            found.push_back(x);
        }
        if (std::isfinite(fv)) { u = v; fu = fv; }
    }
    // tira duplicatas vizinhas (mesma raiz em dois colchetes vizinhos
    // quando cai perto da grade)
    for (const T& r : found) {
        if (!roots.empty() && std::abs(r - roots.back()) <= T(1e-9) * std::max(T(1), std::abs(r))) continue;
        roots.push_back(r);
    }
    return true;
}
// ---------- gsolve: resolve sistema polinomial 2x2 via Groebner ----------
// (item 11, parte 8; parte 9: fs tem 2..4 equacoes). Base lex x>y (groebnerBasisT): o ultimo
// polinomio e univariado em y (ideal zero-dimensional); suas raizes
// reais sao os y das solucoes; para cada y, substitui nos demais
// polinomios da base e resolve em x (polyRealRootsT), verificando o
// residuo em todas as equacoes. Devolve false quando algum fi nao e
// polinomio, o Buchberger falha ou o ideal nao e zero-dimensional
// (infinitas solucoes) — o parser da erro claro. sols sai vazia quando nao ha
// solucao real. Nao e a regra de partes polinomial proibida
// (rodadas 7/8) — e algebra de polinomios, sem expansao que cancele.
template <typename T> inline bool Engine::gsolveSolT(const std::vector<Id>& fs, std::vector<std::pair<T, T>>& sols) const {
    sols.clear();
    std::vector<std::vector<std::vector<T>>> ps;
    std::vector<std::vector<std::vector<T>>> G;
    for (const Id& f : fs) {
        std::vector<std::vector<T>> p;
        if (!polyCoef2T<T>(f, p)) return false;
        ps.push_back(std::move(p));
    }
    if (!groebnerBasisT<T>(ps, G)) return false;
    // zero-dimensional: o ultimo polinomio da base (menor monomio
    // lider lex) e univariado em y — so a linha i=0 sobrevive
    const std::vector<std::vector<T>>& h2 = G.back();
    if (h2.size() != 1) return false;
    const std::vector<T>& h = h2[0];
    if (h.size() <= 1) return true;  // constante nao-nula: ideal todo, 0 solucoes
    std::vector<T> yroots;
    if (!polyRealRootsT<T>(h, yroots)) return false;
    auto eval2 = [&](const std::vector<std::vector<T>>& c, T x, T y, T& sc) {
        T v = T(0); sc = T(0);
        for (std::size_t i = 0; i < c.size(); ++i)
            for (std::size_t j = 0; j < c[i].size(); ++j) {
                T xp = T(1), yp = T(1);
                for (std::size_t k = 0; k < i; ++k) xp *= x;
                for (std::size_t k = 0; k < j; ++k) yp *= y;
                const T term = c[i][j] * xp * yp;
                v += term; sc += std::abs(term);
            }
        return v;
    };
    for (const T& y0 : yroots) {
        // substitui y=y0 em cada polinomio da base (menos o
        // univariado) e fica com o de menor grau >= 1 em x
        std::vector<T> best;
        for (std::size_t gi = 0; gi + 1 < G.size(); ++gi) {
            const auto& g = G[gi];
            std::vector<T> gx(g.size(), T(0));
            for (std::size_t i = 0; i < g.size(); ++i) {
                T s = T(0);
                for (std::size_t j = 0; j < g[i].size(); ++j) {
                    T yp = T(1);
                    for (std::size_t k = 0; k < j; ++k) yp *= y0;
                    s += g[i][j] * yp;
                }
                gx[i] = s;
            }
            ptrim(gx);
            if (gx.size() <= 1) continue;  // some em x (ou constante)
            if (best.empty() || gx.size() < best.size()) best = std::move(gx);
        }
        if (best.empty()) continue;  // fibra infinita em y0 — nao devia ocorrer
        std::vector<T> xroots;
        if (!polyRealRootsT<T>(best, xroots)) return false;
        const T tol = T(1e-9);
        for (const T& x0 : xroots) {
            // residuo em TODAS as equacoes (parte 9: nao so f1/f2)
            bool ok = true;
            for (const auto& p : ps) {
                T sc;
                const T r = eval2(p, x0, y0, sc);
                if (std::abs(r) > tol * std::max(T(1), sc)) { ok = false; break; }
            }
            if (ok) sols.emplace_back(x0, y0);
        }
    }
    std::sort(sols.begin(), sols.end(), [](const std::pair<T, T>& a, const std::pair<T, T>& b) {
        if (a.first != b.first) return a.first < b.first;
        return a.second < b.second;
    });
    std::vector<std::pair<T, T>> uniq;
    for (const auto& s : sols) {
        if (!uniq.empty()) {
            const auto& p = uniq.back();
            if (std::abs(s.first - p.first) <= T(1e-9) * std::max(T(1), std::abs(s.first)) &&
                std::abs(s.second - p.second) <= T(1e-9) * std::max(T(1), std::abs(s.second))) continue;
        }
        uniq.push_back(s);
    }
    sols = std::move(uniq);
    return true;
}
// Numero de solucoes reais do sistema <fs>; -1 quando algum fi nao
// e polinomio, o Buchberger nao converge ou o ideal nao e
// zero-dimensional (infinitas solucoes). (item 11, parte 9:
// fs tem 2..4 equacoes.)
template <typename T> inline int Engine::gsolveCountT(const std::vector<Id>& fs) const {
    for (const Id& f : fs) if (hasVarZ(f)) return gsolveCount3T<T>(fs);
    std::vector<std::pair<T, T>> sols;
    if (!gsolveSolT<T>(fs, sols)) return -1;
    return static_cast<int>(sols.size());
}
inline int Engine::gsolveCount(Id f1, Id f2) const { return gsolveCountT<double>({f1, f2}); }

inline int Engine::gsolveCountL(Id f1, Id f2) const { return gsolveCountT<long double>({f1, f2}); }

inline int Engine::gsolveCountV(const std::vector<Id>& fs) const { return gsolveCountT<double>(fs); }

inline int Engine::gsolveCountVL(const std::vector<Id>& fs) const { return gsolveCountT<long double>(fs); }

// gsolve(fs): x da 1a solucao real; gsolve(fs,0): o numero de
// solucoes reais; gsolve(fs,s[,c]): componente c (1=x, 2=y) da
// s-esima solucao (s >= 1, ordem por x crescente, depois y). NIL
// quando nao ha solucao (o parser da erro claro).
template <typename T> inline Id Engine::gsolveRatT(const std::vector<Id>& fs, int s, int c) {
    for (const Id& f : fs) if (hasVarZ(f)) return gsolveRat3T<T>(fs, s, c);
    std::vector<std::pair<T, T>> sols;
    if (!gsolveSolT<T>(fs, sols)) return NIL;
    if (s == 0) return cst(T(sols.size()));
    if (s < 0) { s = 1; c = 1; }
    if (s > static_cast<int>(sols.size())) return NIL;
    const auto& p = sols[static_cast<std::size_t>(s) - 1];
    return cst(c == 2 ? p.second : p.first);
}
inline Id Engine::gsolveRat(Id f1, Id f2, int s, int c) { return gsolveRatT<double>({f1, f2}, s, c); }

inline Id Engine::gsolveRatL(Id f1, Id f2, int s, int c) { return gsolveRatT<long double>({f1, f2}, s, c); }

inline Id Engine::gsolveRatV(const std::vector<Id>& fs, int s, int c) { return gsolveRatT<double>(fs, s, c); }

inline Id Engine::gsolveRatVL(const std::vector<Id>& fs, int s, int c) { return gsolveRatT<long double>(fs, s, c); }


// ======== item 11 (nucleo algebrico), parte 10: gcsolve — TODAS as solucoes (reais e complexas) de um sistema polinomial em 2 variaveis ========
// Raizes complexas distintas de um polinomio univariado real: grau 1
// direto; grau >= 2 pela parte livre de quadrados de Yun (polySqfreeT
// — sem ela o Durand-Kerner falha em raiz multipla, pois dois pontos
// de partida convergem para a mesma raiz e o denominador zera) +
// Durand-Kerner (polyRootsDKT); se o Yun falhar, DK no polinomio
// original. false quando o grau sai de 1..16 ou o DK nao converge.
template <typename T> inline bool Engine::polyComplexRootsT(const std::vector<T>& pin, std::vector<std::complex<T>>& roots) {
    roots.clear();
    std::vector<T> p = pin;
    ptrim(p);
    const int d = static_cast<int>(p.size()) - 1;
    if (d < 1 || d > 16) return false;
    if (d == 1) {
        roots.push_back(std::complex<T>(-p[0] / p[1], T(0)));
        return true;
    }
    std::vector<T> q = p;
    std::vector<std::pair<std::vector<T>, int>> fac;
    if (polySqfreeT<T>(p, fac)) {
        std::vector<T> sq{T(1)};
        for (const auto& pr : fac) sq = pmul(sq, pr.first);
        ptrim(sq);
        const int ds = static_cast<int>(sq.size()) - 1;
        if (ds == 1) {
            roots.push_back(std::complex<T>(-sq[0] / sq[1], T(0)));
            return true;
        }
        if (ds >= 2) q = sq;
    }
    return polyRootsDKT<T>(q, roots);
}
// gcsolveSolT: todas as solucoes (reais e complexas, distintas) do
// sistema <fs> (item 11, parte 10). Duas bases de Groebner: lex x>y
// (a univariada final da y as raizes y) e lex y>x (transpondo os
// coeficientes c[i][j] -> c[j][i] — a univariada final da as raizes
// x); o produto cartesiano e filtrado pelo residuo em TODAS as
// equacoes. Evita Durand-Kerner com coeficientes complexos (que
// exigiria MDC complexo) e trata raiz multipla nas duas univariadas
// pelo Yun (polyComplexRootsT). Devolve false quando algum fi nao e
// polinomio, alguma base falha ou o ideal nao e zero-dimensional
// (infinitas solucoes) — o parser da erro claro. sols sai vazia
// quando nao ha solucao. Ordenacao: por Re(x), Im(x), Re(y), Im(y).
// Nao e a regra de partes polinomial proibida (rodadas 7/8) — e
// algebra de polinomios, sem expansao que cancele.
template <typename T> inline bool Engine::gcsolveSolT(const std::vector<Id>& fs, std::vector<std::pair<std::complex<T>, std::complex<T>>>& sols) const {
    sols.clear();
    std::vector<std::vector<std::vector<T>>> ps;
    for (const Id& f : fs) {
        std::vector<std::vector<T>> p;
        if (!polyCoef2T<T>(f, p)) return false;
        ps.push_back(std::move(p));
    }
    std::vector<std::vector<std::vector<T>>> G;
    if (!groebnerBasisT<T>(ps, G)) return false;
    const std::vector<std::vector<T>>& h2 = G.back();
    if (h2.size() != 1) return false;
    const std::vector<T>& h = h2[0];
    if (h.size() <= 1) return true;  // constante nao-nula: ideal todo, 0 solucoes
    std::vector<std::complex<T>> yroots;
    if (!polyComplexRootsT<T>(h, yroots)) return false;
    // base lex y>x: transpõe os coeficientes de cada gerador
    std::vector<std::vector<std::vector<T>>> psS;
    for (const auto& p : ps) {
        std::size_t nx = p.size(), ny = 0;
        for (const auto& row : p) ny = std::max(ny, row.size());
        std::vector<std::vector<T>> q(ny, std::vector<T>(nx, T(0)));
        for (std::size_t i = 0; i < nx; ++i)
            for (std::size_t j = 0; j < p[i].size(); ++j) q[j][i] = p[i][j];
        ptrim2T<T>(q);
        psS.push_back(std::move(q));
    }
    std::vector<std::vector<std::vector<T>>> GS;
    if (!groebnerBasisT<T>(psS, GS)) return false;
    const std::vector<std::vector<T>>& hx2 = GS.back();
    if (hx2.size() != 1) return false;
    const std::vector<T>& hx = hx2[0];
    if (hx.size() <= 1) return true;
    std::vector<std::complex<T>> xroots;
    if (!polyComplexRootsT<T>(hx, xroots)) return false;
    auto eval2C = [&](const std::vector<std::vector<T>>& c, std::complex<T> x, std::complex<T> y, T& sc) {
        std::complex<T> v(0, 0);
        sc = T(0);
        for (std::size_t i = 0; i < c.size(); ++i)
            for (std::size_t j = 0; j < c[i].size(); ++j) {
                std::complex<T> xp(1, 0), yp(1, 0);
                for (std::size_t k = 0; k < i; ++k) xp *= x;
                for (std::size_t k = 0; k < j; ++k) yp *= y;
                const std::complex<T> term = std::complex<T>(c[i][j], T(0)) * xp * yp;
                v += term;
                sc += std::abs(term);
            }
        return v;
    };
    const T tol = T(1e-9);
    for (const auto& x0 : xroots)
        for (const auto& y0 : yroots) {
            bool ok = true;
            for (const auto& p : ps) {
                T sc;
                const std::complex<T> r = eval2C(p, x0, y0, sc);
                if (std::abs(r) > tol * std::max(T(1), sc)) { ok = false; break; }
            }
            if (ok) sols.emplace_back(x0, y0);
        }
    std::sort(sols.begin(), sols.end(), [](const std::pair<std::complex<T>, std::complex<T>>& a,
                                           const std::pair<std::complex<T>, std::complex<T>>& b) {
        if (a.first.real() != b.first.real()) return a.first.real() < b.first.real();
        if (a.first.imag() != b.first.imag()) return a.first.imag() < b.first.imag();
        if (a.second.real() != b.second.real()) return a.second.real() < b.second.real();
        return a.second.imag() < b.second.imag();
    });
    std::vector<std::pair<std::complex<T>, std::complex<T>>> uniq;
    for (const auto& s : sols) {
        if (!uniq.empty()) {
            const auto& p = uniq.back();
            if (std::abs(s.first - p.first) <= tol * std::max(T(1), std::abs(s.first)) &&
                std::abs(s.second - p.second) <= tol * std::max(T(1), std::abs(s.second))) continue;
        }
        uniq.push_back(s);
    }
    sols = std::move(uniq);
    return true;
}
// Numero de solucoes (reais + complexas, distintas) do sistema <fs>;
// -1 quando algum fi nao e polinomio, alguma base nao converge ou o
// ideal nao e zero-dimensional (infinitas solucoes).
template <typename T> inline int Engine::gcsolveCountT(const std::vector<Id>& fs) const {
    for (const Id& f : fs) if (hasVarZ(f)) return gcsolveCount3T<T>(fs);
    std::vector<std::pair<std::complex<T>, std::complex<T>>> sols;
    if (!gcsolveSolT<T>(fs, sols)) return -1;
    return static_cast<int>(sols.size());
}
inline int Engine::gcsolveCountV(const std::vector<Id>& fs) const { return gcsolveCountT<double>(fs); }

inline int Engine::gcsolveCountVL(const std::vector<Id>& fs) const { return gcsolveCountT<long double>(fs); }

// gcsolve(fs): Re(x) da 1a solucao; gcsolve(fs,0): o numero de
// solucoes (reais + complexas); gcsolve(fs,s[,k]): componente k da
// s-esima solucao — 1=Re(x), 2=Im(x), 3=Re(y), 4=Im(y) (molde do
// csolve, item 6); s >= 1, ordem por Re(x), Im(x), Re(y), Im(y). NIL
// quando nao ha solucao (o parser da erro claro).
template <typename T> inline Id Engine::gcsolveRatT(const std::vector<Id>& fs, int s, int k) {
    for (const Id& f : fs) if (hasVarZ(f)) return gcsolveRat3T<T>(fs, s, k);
    std::vector<std::pair<std::complex<T>, std::complex<T>>> sols;
    if (!gcsolveSolT<T>(fs, sols)) return NIL;
    if (s == 0) return cst(T(sols.size()));
    if (s < 0) { s = 1; k = 1; }
    if (s > static_cast<int>(sols.size())) return NIL;
    const auto& p = sols[static_cast<std::size_t>(s) - 1];
    const T out = k == 2 ? p.first.imag() : k == 3 ? p.second.real() : k == 4 ? p.second.imag() : p.first.real();
    return cst(out);
}
inline Id Engine::gcsolveRatV(const std::vector<Id>& fs, int s, int k) { return gcsolveRatT<double>(fs, s, k); }

inline Id Engine::gcsolveRatVL(const std::vector<Id>& fs, int s, int k) { return gcsolveRatT<long double>(fs, s, k); }


// ======== item 11 (nucleo algebrico), parte 12: gsolve/gcsolve em 3 variaveis ========
// Tres bases lex (uma por ordem de variaveis) + produto cartesiano
// filtrado pelo residuo — o mesmo padrao do gcsolve 2D (parte 10),
// que evita Durand-Kerner com coeficientes complexos. A ordem
// (x,y,z) da as raizes z, (y,z,x) as raizes x e (z,x,y) as raizes y:
// cada base lex termina na univariada da ultima variavel da ordem,
// e exigir as tres univariadas e exatamente exigir o ideal
// zero-dimensional (se alguma coordenada assume infinitos valores,
// o ideal de eliminacao nessa variavel e {0} e a base nao termina
// em univariada). Raiz multipla tratada pelo Yun em polyRealRootsT /
// polyComplexRootsT; o retry em long double segue o molde da parte
// 11 (groebner 3D). Nao e a regra de partes polinomial proibida
// (rodadas 7/8) — e algebra de polinomios, sem expansao que cancele.
template <typename T> inline std::vector<std::vector<std::vector<T>>> Engine::relabel3T(
        const std::vector<std::vector<std::vector<T>>>& p, int p0, int p1, int p2) {
    std::size_t n[3] = {p.size(), 0, 0};
    for (const auto& pl : p) {
        n[1] = std::max(n[1], pl.size());
        for (const auto& row : pl) n[2] = std::max(n[2], row.size());
    }
    std::vector<std::vector<std::vector<T>>> d(n[static_cast<std::size_t>(p0)],
            std::vector<std::vector<T>>(n[static_cast<std::size_t>(p1)],
            std::vector<T>(n[static_cast<std::size_t>(p2)], T(0))));
    for (std::size_t i = 0; i < n[0]; ++i)
        for (std::size_t j = 0; j < n[1]; ++j)
            for (std::size_t k = 0; k < n[2]; ++k) {
                if (i >= p.size() || j >= p[i].size() || k >= p[i][j].size()) continue;
                const T v = p[i][j][k];
                if (v == T(0)) continue;
                std::size_t ix[3] = {i, j, k};
                d[ix[static_cast<std::size_t>(p0)]][ix[static_cast<std::size_t>(p1)]][ix[static_cast<std::size_t>(p2)]] = v;
            }
    ptrim3T<T>(d);
    return d;
}
// Base de Groebner 3D com uma dada variavel por ultimo: tenta a
// ordem lex primaria (p0>p1>p2) e, se o Buchberger falhar por ruido
// na validacao (ou por guarda), a ordem lex alternada com a mesma
// variavel por ultimo (troca p0 e p1) — o conjunto de solucoes nao
// depende da ordem, so a base intermediaria. (item 11, parte 13:
// o sistema x^2+yz-1/y^2+xz-2/z^2+xy-3 nao validava a base da
// ordem z>x>y nem em long double; a ordem x>z>y valida.)
template <typename T> inline bool Engine::groebnerBasis3TLastT(
        const std::vector<std::vector<std::vector<std::vector<T>>>>& ps,
        int p0, int p1, int p2,
        std::vector<std::vector<std::vector<std::vector<T>>>>& G) {
    std::vector<std::vector<std::vector<std::vector<T>>>> qs;
    for (const auto& p : ps) qs.push_back(relabel3T<T>(p, p0, p1, p2));
    if (groebnerBasis3T<T>(qs, G)) return true;
    qs.clear();
    for (const auto& p : ps) qs.push_back(relabel3T<T>(p, p1, p0, p2));
    return groebnerBasis3T<T>(qs, G);
}
// Base de Groebner 3D em qualquer ordem lex: tenta as 5 ordens lex
// alem de x>y>z (x>z>y, y>x>z, y>z>x, z>x>y, z>y>x), cada uma por
// re-etiquetagem (relabel3T) + groebnerBasis3T, e devolve a primeira
// base que valida, re-etiquetada de volta para as coordenadas
// originais (a inversa da permutacao: inv[o[i]] = i). A base
// devolvida continua sendo uma base de Groebner reduzida do mesmo
// ideal — so a ordem lex muda, e com ela a ordem dos polinomios
// (k segue o monomio lider decrescente dessa ordem). (item 11,
// parte 14: o sistema y^2+zx-1/z^2+xy-2/x^2+yz-3 nao valida a base
// lex x>y>z nem em long double, mas outras ordens validam.)
// A ordem x>y>z nao e tentada aqui: quem chama ja a tentou.
template <typename T> inline bool Engine::groebnerBasis3TAnyT(
        const std::vector<std::vector<std::vector<std::vector<T>>>>& ps,
        std::vector<std::vector<std::vector<std::vector<T>>>>& G) {
    static const int ords[5][3] = {{0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
    for (const auto& o : ords) {
        std::vector<std::vector<std::vector<std::vector<T>>>> qs;
        for (const auto& p : ps) qs.push_back(relabel3T<T>(p, o[0], o[1], o[2]));
        std::vector<std::vector<std::vector<std::vector<T>>>> Gr;
        if (!groebnerBasis3T<T>(qs, Gr)) continue;
        int inv[3];
        for (int i = 0; i < 3; ++i) inv[o[i]] = i;
        G.clear();
        for (const auto& g : Gr) G.push_back(relabel3T<T>(g, inv[0], inv[1], inv[2]));
        return true;
    }
    return false;
}
// Ultimo polinomio da base 3D como univariado na ultima variavel:
// 2 = constante nao-nula (ideal todo, 0 solucoes); 1 = univariado
// de grau >= 1 (uni sai com os coeficientes); 0 = nao e univariado
// (ideal nao zero-dimensional).
template <typename T> inline int Engine::univarLast3T(const std::vector<std::vector<std::vector<std::vector<T>>>>& G,
                                              std::vector<T>& uni) {
    uni.clear();
    if (G.empty()) return 0;
    const auto& h = G.back();
    if (h.size() != 1 || h[0].size() != 1) return 0;
    uni = h[0][0];
    ptrim(uni);
    return uni.size() <= 1 ? 2 : 1;
}
template <typename T> inline T Engine::eval3T(const std::vector<std::vector<std::vector<T>>>& c, T x, T y, T z, T& sc) {
    T v = T(0); sc = T(0);
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k) {
                T xp = T(1), yp = T(1), zp = T(1);
                for (std::size_t q = 0; q < i; ++q) xp *= x;
                for (std::size_t q = 0; q < j; ++q) yp *= y;
                for (std::size_t q = 0; q < k; ++q) zp *= z;
                const T term = c[i][j][k] * xp * yp * zp;
                v += term; sc += std::abs(term);
            }
    return v;
}
template <typename T> inline std::complex<T> Engine::eval3CT(const std::vector<std::vector<std::vector<T>>>& c,
        std::complex<T> x, std::complex<T> y, std::complex<T> z, T& sc) {
    std::complex<T> v(0, 0); sc = T(0);
    for (std::size_t i = 0; i < c.size(); ++i)
        for (std::size_t j = 0; j < c[i].size(); ++j)
            for (std::size_t k = 0; k < c[i][j].size(); ++k) {
                std::complex<T> xp(1, 0), yp(1, 0), zp(1, 0);
                for (std::size_t q = 0; q < i; ++q) xp *= x;
                for (std::size_t q = 0; q < j; ++q) yp *= y;
                for (std::size_t q = 0; q < k; ++q) zp *= z;
                const std::complex<T> term = std::complex<T>(c[i][j][k], T(0)) * xp * yp * zp;
                v += term; sc += std::abs(term);
            }
    return v;
}
// Solucoes reais distintas do sistema <fs> em x, y e z. false
// quando algum fi nao e polinomio, alguma base falha ou o ideal nao
// e zero-dimensional (infinitas solucoes) — o parser da erro claro.
// sols sai vazia quando nao ha solucao real. Ordem: por x, depois y,
// depois z.
template <typename T> inline bool Engine::gsolveSol3T(const std::vector<Id>& fs, std::vector<std::array<T, 3>>& sols) const {
    sols.clear();
    std::vector<std::vector<std::vector<std::vector<T>>>> ps;
    for (const Id& f : fs) {
        std::vector<std::vector<std::vector<T>>> p;
        if (!polyCoef3T<T>(f, p)) return false;
        ps.push_back(std::move(p));
    }
    static const int ord[3][3] = {{0, 1, 2}, {1, 2, 0}, {2, 0, 1}};  // ultima variavel: z, x, y
    static const int tgt[3] = {2, 0, 1};
    std::vector<T> roots[3];
    for (int o = 0; o < 3; ++o) {
        std::vector<std::vector<std::vector<std::vector<T>>>> G;
        if (!groebnerBasis3TLastT<T>(ps, ord[o][0], ord[o][1], ord[o][2], G)) return false;
        std::vector<T> uni;
        const int u = univarLast3T<T>(G, uni);
        if (u == 0) return false;  // nao zero-dimensional
        if (u == 2) return true;   // ideal todo: 0 solucoes
        std::vector<T> r;
        if (!polyRealRootsT<T>(uni, r)) return false;
        roots[tgt[o]] = std::move(r);
    }
    if (roots[0].size() * roots[1].size() * roots[2].size() > 4096) return false;  // guarda de seguranca
    const T tol = T(1e-9);
    for (const T& x0 : roots[0])
        for (const T& y0 : roots[1])
            for (const T& z0 : roots[2]) {
                bool ok = true;
                for (const auto& p : ps) {
                    T sc;
                    const T r = eval3T<T>(p, x0, y0, z0, sc);
                    if (std::abs(r) > tol * std::max(T(1), sc)) { ok = false; break; }
                }
                if (ok) sols.push_back({x0, y0, z0});
            }
    std::sort(sols.begin(), sols.end(), [](const std::array<T, 3>& a, const std::array<T, 3>& b) {
        if (a[0] != b[0]) return a[0] < b[0];
        if (a[1] != b[1]) return a[1] < b[1];
        return a[2] < b[2];
    });
    std::vector<std::array<T, 3>> uniq;
    for (const auto& s : sols) {
        if (!uniq.empty()) {
            const auto& p = uniq.back();
            if (std::abs(s[0] - p[0]) <= tol * std::max(T(1), std::abs(s[0])) &&
                std::abs(s[1] - p[1]) <= tol * std::max(T(1), std::abs(s[1])) &&
                std::abs(s[2] - p[2]) <= tol * std::max(T(1), std::abs(s[2]))) continue;
        }
        uniq.push_back(s);
    }
    sols = std::move(uniq);
    return true;
}
template <typename T> inline int Engine::gsolveCount3T(const std::vector<Id>& fs) const {
    std::vector<std::array<T, 3>> sols;
    if (gsolveSol3T<T>(fs, sols)) return static_cast<int>(sols.size());
    if constexpr (std::is_same_v<T, double>) return gsolveCount3T<long double>(fs);
    return -1;
}
template <typename T> inline Id Engine::gsolveRat3T(const std::vector<Id>& fs, int s, int c) {
    std::vector<std::array<T, 3>> sols;
    if (gsolveSol3T<T>(fs, sols)) {
        if (s == 0) return cst(T(sols.size()));
        if (s < 0) { s = 1; c = 1; }
        if (s > static_cast<int>(sols.size())) return NIL;
        return cst(sols[static_cast<std::size_t>(s) - 1][static_cast<std::size_t>(c) - 1]);
    }
    if constexpr (std::is_same_v<T, double>) return gsolveRat3T<long double>(fs, s, c);
    return NIL;
}
// Solucoes (reais e complexas, distintas) do sistema <fs> em x, y
// e z — mesmo padrao do gsolveSol3T, com polyComplexRootsT.
// Ordem: por Re(x), Im(x), Re(y), Im(y), Re(z), Im(z).
template <typename T> inline bool Engine::gcsolveSol3T(const std::vector<Id>& fs,
        std::vector<std::array<std::complex<T>, 3>>& sols) const {
    sols.clear();
    std::vector<std::vector<std::vector<std::vector<T>>>> ps;
    for (const Id& f : fs) {
        std::vector<std::vector<std::vector<T>>> p;
        if (!polyCoef3T<T>(f, p)) return false;
        ps.push_back(std::move(p));
    }
    static const int ord[3][3] = {{0, 1, 2}, {1, 2, 0}, {2, 0, 1}};  // ultima variavel: z, x, y
    static const int tgt[3] = {2, 0, 1};
    std::vector<std::complex<T>> roots[3];
    for (int o = 0; o < 3; ++o) {
        std::vector<std::vector<std::vector<std::vector<T>>>> G;
        if (!groebnerBasis3TLastT<T>(ps, ord[o][0], ord[o][1], ord[o][2], G)) return false;
        std::vector<T> uni;
        const int u = univarLast3T<T>(G, uni);
        if (u == 0) return false;  // nao zero-dimensional
        if (u == 2) return true;   // ideal todo: 0 solucoes
        std::vector<std::complex<T>> r;
        if (!polyComplexRootsT<T>(uni, r)) return false;
        roots[tgt[o]] = std::move(r);
    }
    if (roots[0].size() * roots[1].size() * roots[2].size() > 4096) return false;  // guarda de seguranca
    const T tol = T(1e-9);
    for (const auto& x0 : roots[0])
        for (const auto& y0 : roots[1])
            for (const auto& z0 : roots[2]) {
                bool ok = true;
                for (const auto& p : ps) {
                    T sc;
                    const std::complex<T> r = eval3CT<T>(p, x0, y0, z0, sc);
                    if (std::abs(r) > tol * std::max(T(1), sc)) { ok = false; break; }
                }
                if (ok) sols.push_back({x0, y0, z0});
            }
    std::sort(sols.begin(), sols.end(), [](const std::array<std::complex<T>, 3>& a,
                                           const std::array<std::complex<T>, 3>& b) {
        for (int i = 0; i < 3; ++i) {
            if (a[static_cast<std::size_t>(i)].real() != b[static_cast<std::size_t>(i)].real())
                return a[static_cast<std::size_t>(i)].real() < b[static_cast<std::size_t>(i)].real();
            if (a[static_cast<std::size_t>(i)].imag() != b[static_cast<std::size_t>(i)].imag())
                return a[static_cast<std::size_t>(i)].imag() < b[static_cast<std::size_t>(i)].imag();
        }
        return false;
    });
    std::vector<std::array<std::complex<T>, 3>> uniq;
    for (const auto& s : sols) {
        if (!uniq.empty()) {
            const auto& p = uniq.back();
            if (std::abs(s[0] - p[0]) <= tol * std::max(T(1), std::abs(s[0])) &&
                std::abs(s[1] - p[1]) <= tol * std::max(T(1), std::abs(s[1])) &&
                std::abs(s[2] - p[2]) <= tol * std::max(T(1), std::abs(s[2]))) continue;
        }
        uniq.push_back(s);
    }
    sols = std::move(uniq);
    return true;
}
template <typename T> inline int Engine::gcsolveCount3T(const std::vector<Id>& fs) const {
    std::vector<std::array<std::complex<T>, 3>> sols;
    if (gcsolveSol3T<T>(fs, sols)) return static_cast<int>(sols.size());
    if constexpr (std::is_same_v<T, double>) return gcsolveCount3T<long double>(fs);
    return -1;
}
template <typename T> inline Id Engine::gcsolveRat3T(const std::vector<Id>& fs, int s, int k) {
    std::vector<std::array<std::complex<T>, 3>> sols;
    if (gcsolveSol3T<T>(fs, sols)) {
        if (s == 0) return cst(T(sols.size()));
        if (s < 0) { s = 1; k = 1; }
        if (s > static_cast<int>(sols.size())) return NIL;
        const auto& p = sols[static_cast<std::size_t>(s) - 1];
        const T out = k == 2 ? p[0].imag() : k == 3 ? p[1].real() : k == 4 ? p[1].imag()
                    : k == 5 ? p[2].real() : k == 6 ? p[2].imag() : p[0].real();
        return cst(out);
    }
    if constexpr (std::is_same_v<T, double>) return gcsolveRat3T<long double>(fs, s, k);
    return NIL;
}
template <typename T> inline T Engine::cubicRealRootT(T a2, T a1, T a0) {  // x^3 + a2 x^2 + a1 x + a0
    const T p = a1 - a2 * a2 / T(3), q = T(2) * a2 * a2 * a2 / T(27) - a2 * a1 / T(3) + a0;
    const T disc = q * q / T(4) + p * p * p / T(27);
    T y;
    if (disc >= 0) {
        const T sq = std::sqrt(disc);
        y = std::cbrt(-q / T(2) + sq) + std::cbrt(-q / T(2) - sq);
    } else {
        const T m = T(2) * std::sqrt(-p / T(3));
        y = m * std::cos(std::acos(std::clamp(T(3) * q / (p * m), T(-1), T(1))) / T(3));
    }
    T x = y - a2 / T(3);
    for (int it = 0; it < 3; ++it) {
        const T f = ((x + a2) * x + a1) * x + a0, df = (T(3) * x + T(2) * a2) * x + a1;
        if (df != 0) x -= f / df;
    }
    return x;
}
inline double Engine::cubicRealRoot(double a2, double a1, double a0) { return cubicRealRootT<double>(a2, a1, a0); }
