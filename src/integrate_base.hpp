// integrate_base.hpp -- inline definitions of struct Engine members
// declared in symbolic.hpp (split phase 2, round 520).
// Rational integration, basic trig/exp rules, substitution and collectors.
// Included by symbolic.hpp after the class definition; not a standalone header.

// Speed item 3 (round 516): antider session bookkeeping; see
// the state comment in symbolic.hpp. antiderEnter returns
// false when the call must refuse outright (budget exhausted
// or memoised failure); antiderLeave must run on every path.
inline bool Engine::antiderEnter(Id i, int depth, int kind, bool& top,
                  Engine::AntiderFailKey& key) {
    top = antiderActive == 0;
    if (top) {
        antiderCalls = 0;
        antiderArena0 = t.size();
        antiderBudgetHit = false;
        antiderMemoHits = 0;
        antiderFailMemo.clear();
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
    if (antiderBudgetHit || antiderCalls > antiderCallCap ||
        t.size() - antiderArena0 > antiderArenaCap) {
        antiderBudgetHit = true;
        return false;
    }
    key = AntiderFailKey {i, depth, kind, paramForce, conds.size()};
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
    if (top && std::getenv("CALC_ANTIDER_STATS"))
        std::fprintf(stderr,
                     "antider stats: calls=%lld arena=%zu "
                     "memo_hits=%lld budget_hit=%d ok=%d\n",
                     antiderCalls, t.size() - antiderArena0,
                     antiderMemoHits, antiderBudgetHit ? 1 : 0,
                     r != NIL ? 1 : 0);
}

// ∫ (r1 x + r0)/(x² + b x + c) dx. Template em T (item 9, parte 3):
// a instanciação double reproduz exatamente o comportamento antigo
// (no padrão, cst(k) com k double; a parte 2 já não é mais necessária
// aqui — o modo preciso chama quadFracL com coeficientes long double
// desde a origem, em vez de recalcular kL a partir de doubles).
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

// ∫ N/D dx para D de grau 1..3, ou (quadratica)^n com n <= 110 (grau ate 220).
// Template em T (item 9, parte 3): a instanciação double reproduz
// exatamente o comportamento antigo; a long double extrai e calcula os
// coeficientes racionais em ~19 dígitos no modo preciso.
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
        if (std::abs(qr) < T(1e-9) * (T(1) + std::abs(r))) return NIL;  // raiz repetida: nao tratado
        std::vector<T> Rr = R;
        Rr.resize(3, T(0));
        const T A = peval(Rr, r) / qr;
        const T S0 = Rr[0] - A * q0, S1 = Rr[1] - A * q1, S2 = Rr[2] - A;
        const T B = S2, C = S1 + r * B;
        (void)S0;
        frac = plus(A != 0 ? mul(cst(A), lnAbs(linNodeT<T>(T(1), -r))) : NIL, quadFracT<T>(B, C, q1, q0));
    } else if (dd % 2 == 0 && dd >= 4) {  // denominador = (x^2 + b x + c)^n, n = dd/2 (fracoes parciais + reducao)
        // generaliza os ramos Q^2/Q^3/Q^4: I_n arbitrario via
        // d/dx[(2x+b)/Q^(n-1)] = (6-4n)/Q^(n-1) + (n-1)Delta/Q^n, Delta = 4c-b^2
        const int n = dd / 2;
        const T b = D[static_cast<std::size_t>(dd - 1)] / T(n);
        T c = (D[static_cast<std::size_t>(dd - 2)] - T(n) * T(n - 1) / T(2) * b * b) / T(n);
        // Item 11, parte 1 (MDC): D = Q^n tem fatores repetidos, logo
        // MDC(D, D') e nao-constante. A formula de c acima sofre
        // cancelamento catastrofico quando o c verdadeiro e 0 (ex.:
        // D = x^2(5-6x)^2: c sai -5,55e-17 em vez de 0) e o Q(0) != 0
        // espurio faz F(0) sair finito e enorme (~1e14) em vez de
        // singular — o integral() subtrai essa constante espuria da
        // primitiva (bug #162 do Timofeev: int(1/(x^2*(5-6*x)^2),1)
        // devolvia a constante ~7,72e14). Se |c| ja esta no nivel do
        // ruido de arredondamento, o MDC confirma os fatores repetidos
        // e c e zerado; a verificacao Q^n == D abaixo valida o valor
        // zerado. O MDC so roda nesse caso-limite (c saudavel nao paga
        // o custo e nao muda de comportamento).
        {
            const T csc = b * b + std::abs(D[static_cast<std::size_t>(dd - 2)]) + T(1);
            if (std::abs(c) <= T(1e-12) * csc) {
                const std::vector<T> Dp = polyDerivT<T>(D);
                const std::vector<T> G = polyGCDT<T>(D, Dp);
                if (!G.empty() && G.size() >= 2) c = T(0);
            }
        }
        // verifica D == Q^n por multiplicacao polinomial
        std::vector<T> qn {T(1)};
        const std::vector<T> qv {c, b, T(1)};
        for (int k = 0; k < n; ++k) qn = pmul(qn, qv);
        const T sc = std::max(T(1), std::abs(D[static_cast<std::size_t>(dd - 2)]));
        bool ok = qn.size() == D.size();
        for (std::size_t k = 0; ok && k < D.size(); ++k)
            if (std::abs(qn[k] - D[k]) > T(1e-9) * sc) ok = false;
        if (!ok) return NIL;
        const T disc = b * b - T(4) * c;
        if (std::abs(disc) < T(1e-12) * (b * b + std::abs(c) + T(1e-300))) return NIL;  // Q com raiz dupla: nao tratado
        // discriminador (rodada 102): se Q > 0 em [0,1] e Qmin^n > 1e12,
        // a integral em [0,1] e <= 1/Qmin^n < 1e-12 e fica abaixo do piso
        // absoluto da forma fechada (termos O(1) cancelando): recusar o
        // ramo Q^n e deixar a quadratura, mais rapida e mais precisa
        // nessa familia (ex.: x^2+2x+2, Qmin=2: em n=48 o valor ~7,4e-17
        // saia 0 em x=1 e com sinal trocado em x=1,3; a soma do lote
        // marcava ~1,9e-12 de ruido). Q com raiz em [0,1] (Qmin <= 0)
        // mantem o comportamento anterior.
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
        // potencias Q^0..Q^(n-1) como nos e como coeficientes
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
        // fracoes parciais: R = Σ (A_m x + B_m) Q^m, de m = n-1 ate 0 (triangular)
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
        return NIL;  // grau 5, 7 ou outro denominador nao tratado
    }
    return plus(polyPart, frac);
}
// ======== item 11 (nucleo algebrico), parte 3: fracoes parciais gerais ========
// Raizes (complexas) de um polinomio monico por Durand-Kerner, com
// polimento de Newton e verificacao do residuo. false se nao convergir
// (o chamador volta para a quadratura). Nao e a regra de partes
// polinomial proibida (rodadas 7/8) — e algebra de polinomios, sem
// expansao que cancele.
template <typename T> inline bool Engine::polyRootsDKT(const std::vector<T>& D, std::vector<std::complex<T>>& roots) {
    const int d = static_cast<int>(D.size()) - 1;
    if (d < 2 || d > 20) return false;
    T mx = T(0);
    for (int i = 0; i < d; ++i) mx = std::max(mx, std::abs(D[static_cast<std::size_t>(i)]));
    const T R = T(1) + mx;  // raio de Cauchy: todas as raizes tem |z| < R
    // (parte 55) Raio inicial apertado: o raio de Cauchy 1+max|coef|
    // explode quando o termo constante domina — ex.: (x^10+C)(x^9+C)
    // com C=4e6 tem R ~ 1,6e13 para raizes de raio ~5 — e o DK,
    // espiralando de longe, colapsa duas iteradas na mesma raiz
    // (medido: (0, 4,57i) duas vezes; falta (-0,94, +5,33i)) — o
    // factorPolyT falha em TODAS as sondas e o 2D/3D vai a erro
    // (C=2e6 passa; C=4e6 falha em 17/17 sondas). O raio
    // 2*max_k |a_ {d-k}|^ {1/k} tambem contem todas as raizes
    // (|z| >= 2M -> |z|^d > soma |a||z|^ {d-k}, pois cada termo e
    // <= (|z|/2)^k |z|^ {d-k} e soma 2^-k < 1) e fica ~2x o maior
    // modulo de raiz. So o chute inicial muda (o criterio de parada
    // e o polimento seguem com R); se M for 0 ou nao-finito, cai
    // para o raio antigo.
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
    // (parte 43) Avaliacao em long double: com T == double, o Horner
    // sobre os coeficientes expandidos (escala ~1e8, ex.: x^10 + 7x^9
    // + 40353606x + 282475242) tem ruido absoluto ~1e-7, e duas raizes
    // reais separadas por ~2e-8 (ex.: -7 e -6,99999998 em
    // (x^9+40353606)(x+7)) saem da bissecao de separacao com erro
    // ~2e-7 — o bastante para a cadeia nonica falhar (o erro amplifica
    // por 7^8 no coeficiente j e ~120x na interpolacao nonica, acima
    // do tolOf). Em long double o ruido cai para ~1e-10 e a bissecao
    // localiza as raizes a ~1e-10. So a avaliacao muda de precisao
    // (o resto da iteracao DK/Newton segue em T); com T == long double
    // e a mesma aritmetica de antes.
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
    // (parte 55) Parada na escala das raizes: o criterio antigo
    // 1e-13*(1+R) usa o raio de Cauchy, que explode com o termo
    // constante (C=4e6 -> tol 1,6) e para o DK com as raizes so ~0,5
    // exatas — o polimento de Newton diverge dai (medido: uma raiz
    // vai para z~24, |P|~2e26, e o residuo reprova). A parada certa
    // e 1e-13*(1+Rinit), com piso 1e-16*(1+R) para nao exigir abaixo
    // do piso de ruido dos pares de raizes proximas (parte 43: as
    // correcoes pairam em ~1e-9 e o piso 3e-5 mantem a parada de
    // antes; sem o piso o DK bateria 400 iteracoes e voltaria false).
    // (parte 58) Teto do piso na escala das raizes: o piso 1e-16*(1+R)
    // usa a escala dos COEFICIENTES (R = 1+max|coef|); quando o termo
    // constante domina (C=1e8 -> R~1e16) o piso vira 1,0 e o DK para
    // com as raizes ~1 erradas — o Newton nao as recupera (residuo
    // ~1e18, reprovado) e o factorPolyT falha em TODAS as sondas
    // (decico x nonico 2D com C>=9e7 ia a erro limpo em 0,03 s).
    // O piso existe para os pares de raizes quase coincidentes da
    // parte 43 (correcoes pairam em ~1e-9); o teto 1e-9*(1+Rinit)
    // mantem o DK acima desse patamar e abaixo do erro que o Newton
    // nao conserta (~0,5).
    const T dkTol55 = std::min(T(0.5), std::max(T(1e-13) * (T(1) + Rinit), std::min(T(1e-16) * (T(1) + R), T(1e-9) * (T(1) + Rinit))));  // (parte 68) teto 0,5: o teto 1e-9*(1+Rinit) da parte 58 vira 200 quando Rinit ~ 2e11 (uma raiz em -1e11) e o DK para com as raizes pequenas (~17) erradas em ~200 — o Newton nao as recupera e o factorPolyT falha em TODAS as sondas; o teto 0,5 e o proprio limite da parte 58 ("abaixo do erro que o Newton nao conserta (~0,5)") e so morde quando Rinit > 5e8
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
    for (int i = 0; i < d; ++i) {  // polimento de Newton (ate 60 passos)
        // (parte 43) Eram 5 passos: bastam para raizes isoladas
        // (convergencia quadratica), mas perto de um par de raizes
        // reais separadas por ~2e-8 (ex.: -7 e -6,99999998 em
        // (x^9+40353606)(x+7)) Newton converge so linearmente
        // (fator ~1/2 por passo, como numa raiz dupla) — 5 passos
        // deixam erro ~2e-7, que a cadeia nonica amplifica ate
        // falhar. Com 60 passos o erro cai ate o piso de ruido da
        // avaliacao em long double (~1e-10); raizes isoladas saem
        // cedo pelo criterio de parada. A bissecao de separacao
        // abaixo nao resgata este caso: a media m dos dois DK cai
        // fora do par (erros assimetricos), logo nenhum [m-delta,m]
        // ou [m,m+delta] contem uma so raiz e todos os delta sao
        // pulados — o polimento longo e o mecanismo que resolve.
        for (int s = 0; s < 60; ++s) {
            std::complex<T> dp(0, 0);
            for (int k = d; k >= 1; --k) dp = dp * roots[static_cast<std::size_t>(i)] + D[static_cast<std::size_t>(k)] * T(k);
            if (std::abs(dp) == T(0)) break;
            const std::complex<T> corr = pevalC(roots[static_cast<std::size_t>(i)]) / dp;
            roots[static_cast<std::size_t>(i)] -= corr;
            if (std::abs(corr) <= T(1e-15) * (T(1) + std::abs(roots[static_cast<std::size_t>(i)]))) break;
        }
    }
    // Separacao de raizes duplicadas pelo DK (parte 37): o DK colapsa
    // duas raizes reais simples muito proximas (ex.: -4 e -3,99996512,
    // separadas por 3,5e-5) na media das duas, devolvida duas vezes —
    // Newton a partir de m+-delta nao as separa (o passo atravessa a
    // raiz de cima e desliza para a de baixo, pois p' ~ 0 entre elas),
    // e o factorPolyT devolve dois lineares identicos; a geracao de
    // candidatos 2D perde o candidato verdadeiro e a fatoracao 2D/3D
    // falha (ex.: (x^7+y^7+16384)*(x+y+5) em 2D e
    // (x^7+y^7+z^7)*(x+y+z+1) em 3D). Para cada par (quase-)real com
    // |zi-zj| <= 1e-7*(1+R), usa-se bissecao: m (a media) esta entre
    // as duas raizes, logo p(m) tem o sinal "de dentro" e p(m+-delta)
    // tem o sinal "de fora" quando delta ultrapassa a meia-separacao;
    // bissecta-se [m-delta, m] e [m, m+delta] (delta na escada
    // 1e-6..1e-3, do menor para o maior). Aceita-se quando as duas
    // raizes sao distintas, com residuo pequeno e sem colidir com as
    // demais raizes. Sem aceitacao, o par fica como esta (fail-soft).
    // A verificacao do residuo abaixo revalida tudo.
    {
        const T dupTol = T(1e-7) * (T(1) + R);
        auto pevalR = [&](long double x) {  // (parte 43) long double: ver pevalCL acima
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
    for (int i = 0; i < d; ++i) {  // verificacao do residuo
        T sc = T(1), az = T(1);
        for (int k = 0; k <= d; ++k) { sc += std::abs(D[static_cast<std::size_t>(k)]) * az; az *= std::abs(roots[static_cast<std::size_t>(i)]); }
        if (std::abs(pevalC(roots[static_cast<std::size_t>(i)])) > T(1e-7) * sc) return false;
    }
    return true;
}

// ∫ N/D dx por fracoes parciais gerais, para D livre de quadrados de
// grau 4..16: raizes por Durand-Kerner -> fatores lineares (raiz real)
// e quadraticos (par conjugado) -> coeficientes por sistema linear ->
// cada termo cai no lnAbs/quadFrac existente. So roda quando o caminho
// normal (dd <= 3 ou Q^n) e a Hermite ja recusaram; o MDC(D, D')
// trivial garante D livre de quadrados (fatores repetidos sao da
// Hermite). Cada passo e validado (produto dos fatores == D,
// residuo do sistema linear); qualquer falha devolve NIL.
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
    {   // D tem que ser livre de quadrados (MDC com a derivada trivial)
        const std::vector<T> G = polyGCDT<T>(D, polyDerivT<T>(D));
        if (G.empty() || G.size() >= 2) return NIL;
    }
    std::vector<std::complex<T>> z;
    if (!polyRootsDKT<T>(D, z)) return NIL;
    const T rtol = T(1e-8);  // tolerancia relativa p/ parte imaginaria
    T rmax = T(1);
    for (const auto& zi : z) rmax = std::max(rmax, std::abs(zi));
    for (int i = 0; i < dd; ++i)  // raizes quase coincidentes: mal condicionado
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
            if (j < 0) return NIL;  // raiz complexa sem conjugado: nao confiar
            const T a = zi.real(), b = std::abs(zi.imag());
            fac.push_back( {false, T(0), T(-2) * a, a * a + b * b});
            used[static_cast<std::size_t>(i)] = 1;
            used[static_cast<std::size_t>(j)] = 1;
        }
    }
    {   // validacao: o produto dos fatores tem que reproduzir D
        std::vector<T> prod {T(1)};
        for (const Fac& f : fac)
            prod = pmul(prod, f.lin ? std::vector<T> {-f.r, T(1)} : std::vector<T> {f.q, f.p, T(1)});
        if (prod.size() != D.size()) return NIL;
        const T sc = std::max(T(1), polyNormT<T>(D));
        for (std::size_t k = 0; k < D.size(); ++k)
            if (std::abs(prod[k] - D[k]) > T(1e-6) * sc) return NIL;
    }
    // Sistema linear: R = soma dos termos (A_i ou B_j x + C_j) * (D / fator).
    // Colunas: para fator linear, o cofator; para quadratico, x*cofator e cofator.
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
    {   // eliminacao de Gauss com pivoteamento parcial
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
    {   // validacao do residuo: os coeficientes tem que reproduzir R
        const T sc = std::max(T(1), polyNormT<T>(R));
        for (int k = 0; k < dd; ++k) {
            T s = T(0);
            // reconstroi a linha k a partir dos fatores (mesma base do sistema)
            // usando os cofatores ja implicitos: soma direta por fator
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
// Caminho normal (dd <= 3 ou Q^n); se falhar, a reducao de Hermite
// (item 11, parte 2) tenta denominadores com fatores repetidos gerais;
// se falhar, as fracoes parciais gerais (parte 3) tentam D livre de
// quadrados de grau 4..16.
template <typename T> inline Id Engine::ratIntegrateT(std::vector<T> N, std::vector<T> D) {
    Id r = ratIntegrateBaseT<T>(N, D);
    if (r != NIL) return r;
    r = ratIntegrateHermiteT<T>(N, D);
    if (r != NIL) return r;
    return ratIntegratePFT<T>(std::move(N), std::move(D));
}
inline Id Engine::ratIntegrate(std::vector<double> N, std::vector<double> D) { return ratIntegrateT<double>(std::move(N), std::move(D)); }
inline Id Engine::ratIntegrateL(std::vector<long double> N, std::vector<long double> D) { return ratIntegrateT<long double>(std::move(N), std::move(D)); }

// ∫ 1/sqrt(a x² + b x + c) dx, a != 0. Template em T (item 9, parte 8):
// no modo preciso a, b, c e os coeficientes da primitiva saem em long
// double; no padrão, a instanciação double reproduz exatamente o antigo
// (a parte 2 já usava cstP/linNodeP aqui; o que faltava era a, b, c em
// long double, que vinham de polyCoef em double via sqrtOfQuad/divSpecial).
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
// ∫ sqrt(P), P de grau 2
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
// c / sqrt(P) e c / (1 + exp(L))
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

// ∫ sin^n, cos^n, tan^n (n>=2) de L = a x + b
// Template em T (item 9, parte 10): a inclinação e os coeficientes
// inteiros da recorrência em long double no modo preciso; no padrão,
// a instanciação double reproduz o antigo (bit-idêntico).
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

// ∫ sin(L)^-n, cos(L)^-n, tan(L)^-n (n>=1) de L = a x + b
// (integracao — madrugada 11/12, parte 7): reducao de potencias
// negativas. csc: I_1 = ln|tan(L/2)|, I_2 = -cot L,
//   I_m = -cos L * sin(L)^(1-m)/(m-1) + (m-2)/(m-1) * I_ {m-2};
// sec: I_1 = ln|tan(L/2+pi/4)|, I_2 = tan L,
//   I_m = sin L * cos(L)^(1-m)/(m-1) + (m-2)/(m-1) * I_ {m-2};
// cot: I_1 = ln|sin L|, I_2 = -cot L - L,
//   I_m = -cot(L)^(m-1)/(m-1) - I_ {m-2}. (I_0 = L; divide por a.)
// Template em T como trigPowT (item 9, parte 10).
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
// ∫ sin^m(L)/cos^n(L) e ∫ cos^m(L)/sin^n(L) (m impar >=1, n>=1, nao
// ambos 1) de L = a x + b (integracao — madrugada 11/12, parte 14):
// substituicao u = cos L (numerador sin) ou u = sin L (numerador cos):
// sin^m(L) = sin(L)*(1-u^2)^k, k=(m-1)/2; expande (1-u^2)^k * u^-n e
// integra termo a termo (ln|u| se o expoente for -1). Sinal: -1/a no
// caso sin (du = -a sin dx), +1/a no caso cos. Template em T.
template <typename T> inline Id Engine::trigMixDivT(Op numOp, Id L, T a, int m, int n) {
    const Id u = mk(numOp == Op::Sin ? Op::Cos : Op::Sin, L);
    const int k = (m - 1) / 2;
    Id sum = NIL;
    long long bin = 1;  // C(k,0); recursao inteira exata abaixo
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
// ∫ cf·sin^S(L)·cos^C(L) dx com L linear, a partir de qualquer produto/
// quociente/potencia de sin/cos/tan do MESMO L (integracao — rodada 345):
// (1/cos)·tan, (1/sin)·(1/tan), (1/sin)^7, (1/tan)^3·(1/sin) etc. nao
// casavam nas regras existentes (que esperam Div(sin^m, cos^n) ou
// PowI(trig) puros). Normaliza os expoentes (tan = sin/cos; Div/PowI
// somam/subtraem) e despacha: S ou C zero -> potencia pura
// (trigPow/trigPowNeg); numerador impar e denominador -> trigMixDiv;
// numerador par >= 2 e denominador -> expande sin^S=(1-cos^2)^(S/2)
// (ou cos^C=(1-sin^2)^(C/2)) em potencias puras do outro trig.
// Coeficientes binomiais inteiros pequenos — sem expansao polinomial
// em x, nao e a regra de partes proibida (7/8).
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

// sin/cos × sin/cos (produto -> soma)
// Template em T (item 9, parte 10): coeficientes lineares e o fator
// 1/2 em long double no modo preciso; no padrão, a instanciação
// double reproduz o antigo (bit-idêntico).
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
// exp(L1) × sin/cos(L2) × sin/cos(L3) — produto -> soma; cada termo cai
// no expTrig de um só fator trig (ou no exp sozinho). Sem expansão
// polinomial — não é a regra de partes proibida (rodadas 7/8).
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
// exp(L1) × sin/cos(L2) — e, com meio-ângulo, exp(L1) × sin²/cos²(L2):
// sin²L = (1−cos 2L)/2, cos²L = (1+cos 2L)/2; os dois termos caem nas
// regras existentes (exp sozinho e expTrig com cos 2L). Com n=3,
// sin³L = (3 sin L − sin 3L)/4, cos³L = (3 cos L + cos 3L)/4; os dois
// termos caem no expTrig de um só fator trig. Com n ≥ 4, redução
// binomial/múltiplo-ângulo geral: n ímpar, sinⁿL = 2^(1−n)Σ(−1)^k·C(n,k)·
// sin((n−2k)L) e cosⁿL = 2^(1−n)ΣC(n,k)·cos((n−2k)L); n par, sinⁿL e
// cosⁿL = C(n,n/2)/2ⁿ + 2^(1−n)Σ(±)C(n,k)·cos((n−2k)L), com o sinal
// (−1)^(n/2−k) só no seno. Cada termo cai no expTrig de um só fator
// (ou no exp sozinho). Sem expansão polinomial — não é a regra de
// partes proibida (rodadas 7/8).
template <typename TT> inline Id Engine::expTrigT(Node nd, int depth) {
    Id E, T;
    int pw = 0;  // 0 = sin/cos simples, 2 = quadrado, 3 = cubo, 4..318 = geral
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
        const TT sc = powiT<TT>(TT(2), 1 - n);  // 2^(1-n), exato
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
            // seno ímpar: sinⁿL = 2^(1−n)·(−1)^((n−1)/2)·Σ(−1)^k·C(n,k)·sin((n−2k)L);
            // o fator (−1)^((n−1)/2) vem de i^(1−n) na expansão de
            // ((e^ {iL}−e^ {−iL})/(2i))ⁿ — sem ele, n ≡ 3 (mod 4) (7, 11, ...)
            // sai com o sinal trocado. Cosseno ímpar não tem esse fator.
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

// sin^m(L1) * cos^n(L2) (m,n >= 1) de L1 = a1 x + b1, L2 = a2 x + b2
// (integracao — madrugada 11/12, parte 8: L1 == L2, m,n >= 2;
// parte 9: L1 != L2 e expoente 1 admitido — o fator nu sin/cos conta
// como potencia 1; o caso mesmo-op/mesmo-L segue NIL porque o
// trigPow cobre sin^(m+n)/cos^(m+n) num so no PowI, nao o produto).
// Cada potencia vira soma de multiplo-angulo (binomial, como no
// expTrig n >= 4) e cada par de termos cai no trigProduct (produto ->
// soma) ou na regra basica de sin/cos; o termo constante integra para
// c*x. Sem expansao polinomial — nao e a regra de partes proibida
// (rodadas 7/8).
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
    if (op1 == op2 && a1 == a2 && b1 == b2) return NIL;  // mesmo-op, mesmo L: trigPow ja cobre
    if (m == 1 && n == 1) return NIL;  // sin(L1)*cos(L2): trigProduct ja cobre
    // mesmo L, ops diferentes, um expoente 1: substituicao u = sin/cos L
    // ∫ sin^p(L)*cos(L) dx = sin^(p+1)(L)/((p+1)*a); ∫ cos^p(L)*sin(L) dx = -cos^(p+1)(L)/((p+1)*a)
    if (op1 != op2 && a1 == a2 && b1 == b2 && (m == 1 || n == 1)) {
        const int p = m == 1 ? n : m;
        const Op pwOp = m == 1 ? op2 : op1;
        const Id r = dv(ipw(mk(pwOp, L1), p + 1), cst((long double)(p + 1) * (long double)a1));
        return pwOp == Op::Sin ? r : ng(r);
    }
    struct Tm { T cf; Op op; int k; };  // op == Op::Const -> termo constante
    auto expand = [&](Op op, int p) {
        std::vector<Tm> v;
        T c[9] = {T(1)};
        for (int k = 1; k <= p; ++k) c[k] = c[k - 1] * T(p - k + 1) / T(k);
        const T sc = powiT<T>(T(2), 1 - p);  // 2^(1-p), exato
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
            // o termo nao-constante usa a inclinacao do seu proprio lado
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

// substituição: produto = H(g(x)) * k * g'(x)  ->  k * G(g(x)),  G' = H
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
                              n.v == 2.0L ? 2 : 1);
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
        // Fator constante k da substituição, medido numericamente em
        // 4 pontos (rest/dg deve ser constante). Modo preciso (item 9,
        // parte 3): a sonda é em long double (evalAtL) — sem isso, k
        // saía double (ex.: 1/3) e limitava a primitiva a ~1e-16; no
        // padrão, a sonda double é idêntica à antiga.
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

// ∫ x^m exp(-s x^2) dx por recorrência (E = nó exp(-s x^2))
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

// (a x + b)^r com r fracionário ? (Pow de expoente não-inteiro, Sqrt, Cbrt)
// Template em T (item 9, parte 8): r e os coeficientes lineares em long
// double no modo preciso; no padrão, a instanciação double reproduz o antigo.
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
// ∫ P(x)·(a x+b)^r dx, r fracionário, por u = a x + b (rsgn = -1: P/(a x+b)^r)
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
    std::vector<T> q(static_cast<std::size_t>(deg) + 1, T(0));  // P em u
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
