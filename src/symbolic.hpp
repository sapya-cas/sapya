#pragma once
#include "engine.hpp"

namespace {

thread_local bool kSymbolicDefault = true;  // CALC_SYMBOLIC=0 turns symbolic integration off (quadrature only)

struct Engine : EngineBase {
    bool symbolic = kSymbolicDefault;
    // Heavy pass, item 2 part 2: while set, antiderParam() runs its
    // parametric families even on a purely numeric integrand (the
    // numeric integral() fallback in antiderParamFallback below).
    // Several families only exist on the parametric side, and some
    // numeric guards (cancellation) refuse forms the parametric side
    // produces accurately; the fallback verifies dF/dx = f at sample
    // points before accepting, so a wrong or branch-broken form
    // falls back to quadrature instead of closing wrongly.
    bool paramForce = false;
    // Speed item 3 (round 516): global antider budget + failure
    // memo, the safety net for the whole branching-explosion class
    // (the Apostol hang reached ~18k antider calls / 3.6M arena
    // nodes in 10 s; the depth guard bounds depth, not branching).
    // One session spans a top-level antider()/antiderParam() call
    // tree (nested depth-0 calls from dsolve/fallback share it;
    // sequential sessions each get a fresh budget, so the total per
    // integral is bounded by sessions x cap). Calibration, probe
    // build on the round-515 binary: Timofeev 705 max 20 calls /
    // 7,480 arena nodes per session, generalisation suite max
    // 8 / 1,518, standard table max 5 / 393 -- the caps below sit
    // ~500x / ~67x above the measured maxima, so no measured
    // closing is anywhere near them, while an explosion hits the
    // arena cap in about a second and unwinds to quadrature / the
    // Int node instead of hanging. Hitting the budget only ever
    // loses a closing, never correctness: the caller falls back
    // exactly as on any NIL. CALC_ANTIDER_BUDGET / CALC_ANTIDER_ARENA
    // override the caps (positive values); CALC_ANTIDER_STATS=1
    // prints one line per session to stderr.
    // The failure memo key is described at AntiderFailKey below
    // (round 618: structural + context hash, persistent across
    // sessions): a subproblem that failed under the same
    // conditions is not retried.
    // Successes are not memoised (explicit conditions registered
    // along the way are a side effect a replay would skip), and
    // failures caused by the budget itself are not memoised.
    // Session helpers live at the top of integrate_base.hpp.
    // Round 618 (heavy pass, item 4 part 56): the failure memo is
    // keyed by a structural hash of the integrand tree plus a
    // context hash (explicit conditions + bound parameter values),
    // and it is NOT cleared between sessions. The id-keyed,
    // per-session memo measured memo_hits = 0 on the dsolve
    // refusal pools: every block rebuilds equal trees under fresh
    // ids and opens a fresh session, so one dsolve2var refusal
    // ran 650-790 antider sessions (millions of arena nodes,
    // 1.6-7.8 s, some > 20 s) re-refusing the same subproblems.
    // A structural key makes those repeats O(tree) hash lookups.
    // Soundness: a memoised failure only ever loses a closing,
    // never correctness (the caller falls back exactly as on any
    // NIL); budget-caused failures are still not memoised, and
    // the context hash keeps failures recorded under different
    // conditions / parameter bindings apart. Side-table indices
    // (Node::n of the symbolic special functions) are append-only,
    // so hashing n can miss a repeat but never alias two different
    // parameter sets. Domain/branch: unchanged -- conditions are
    // part of the key, so a form refused under one sign regime is
    // retried under another.
    struct AntiderFailKey {
        std::uint64_t tree;
        std::uint64_t ctx;
        int depth;
        int kind;  // 0 = antider, 1 = antiderParam
        bool paramForce;
        bool operator==(const AntiderFailKey&) const = default;
    };
    struct AntiderFailHash {
        std::size_t operator()(const AntiderFailKey& k) const noexcept {
            std::uint64_t h = k.tree * 0x9e3779b97f4a7c15ull;
            h ^= k.ctx + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2);
            h ^= static_cast<std::uint64_t>(k.depth * 4 + k.kind +
                                            (k.paramForce ? 2 : 0));
            h ^= h >> 29;
            h *= 0xbf58476d1ce4e5b9ull;
            h ^= h >> 32;
            return static_cast<std::size_t>(h);
        }
    };
    std::vector<std::uint64_t> structHashCache;  // per arena id, 0 = unknown
    static constexpr long long kAntiderCallBudget = 10000;
    static constexpr std::size_t kAntiderArenaBudget = 500000;
    // Round 638: arena nodes one top-level dsolve1 route may
    // grow before it refuses cheaply (measured: monomialGauge1
    // successes grow ~0.58M in-route, pathological refusals
    // grow 0.6M-2.7M in a single route; a global 300k dispatch
    // cap lost 3 of 552 counted successes, the per-route cap
    // preserves them). CALC_DSOLVE_ARENA overrides.
    static constexpr std::size_t kDsolveArenaBudget = 400000;
    // Round 638: simplify/lean node visits per top-level route.
    // CALC_DSOLVE_WORK overrides.
    static constexpr long long kDsolveWorkBudget = 1000000;
    long long antiderCalls = 0;
    long long antiderCallCap = kAntiderCallBudget;
    std::size_t antiderArenaCap = kAntiderArenaBudget;
    std::size_t antiderArena0 = 0;
    int antiderActive = 0;
    bool antiderBudgetHit = false;
    long long antiderMemoHits = 0;
    std::unordered_set<AntiderFailKey, AntiderFailHash> antiderFailMemo;
    bool loDefault = false;  // int(f)/int(f,n) with no explicit lower limit (the parser sets it before calling integral)
    // dmap/dnode live in EngineBase since round 1212 (the evaluators
    // route registered derivative nodes through derivValue).
    // Symbolic.hpp split: phase 1 (round 509) cut the file into modules
    // included inside the class body in the original order; phase 2
    // (round 510+) moves one module at a time to declarations here plus
    // inline definitions included after the class. Dispatch order in
    // the remaining in-class modules is semantic.
    // sym_core module (split phase 2, round 510): declarations here,
    // inline definitions in sym_core.hpp, included after the class.
    template <typename T> bool linT(Id i, T& a, T& b) const;
    bool lin(Id i, double& a, double& b) const;
    bool linL(Id i, long double& a, long double& b) const;
    template <typename T> bool affineInT(Id i, Id var, T& a, T& b) const;
    template <typename T> bool monoT(Id i, T& c, int& k) const;
    bool mono(Id i, double& c, int& k) const;
    bool monoL(Id i, long double& c, int& k) const;
    template <typename T> bool polyCoefT(Id i, std::vector<T>& c, int depth = 0) const;
    bool polyCoef(Id i, std::vector<double>& c, int depth = 0) const;
    bool polyCoefL(Id i, std::vector<long double>& c, int depth = 0) const;
    template <typename T> Id fromCoefT(const std::vector<T>& c, int shift);
    Id fromCoef(const std::vector<double>& c, int shift);
    Id fromCoefL(const std::vector<long double>& c, int shift);
    bool solvePoly(Id f, double a, double b, double& r, int k = 1) const;
    bool isPolyLE2(Id f) const;
    int countPolyRoots(Id f, double a, double b) const;
    bool solvePolyL(Id f, long double a, long double b, long double& r, int k = 1) const;
    bool isPolyLE2L(Id f) const;
    int countPolyRootsL(Id f, long double a, long double b) const;
    bool polyCoefExpr(Id f, std::vector<Id>& c);
    Id solveParamPoly(Id f, int k);
    Id detExpr(const std::vector<Id>& A, int n);
    Id cramerParam(const std::vector<Id>& A, const std::vector<Id>& b, int n, int k,
                   bool regCond = true);
    // ode_lin module (split phase 2, round 511): declarations here,
    // inline definitions in ode_lin.hpp, included after the class.
    static bool solveSmallLD(std::vector<std::vector<long double>> A, std::vector<long double> p,
                             std::vector<long double>& q);
    std::pair<long double, long double> odeLinSolve(Id f, long double a, long double b,
                                                     long double x0, long double y0, long double v0,
                                                     long double x1);
    std::vector<long double> odeSysLinFSolve(const std::vector<double>& A, int n,
                                             const std::vector<Id>& fs,
                                             long double x0,
                                             const std::vector<long double>& y0,
                                             long double x1);
    // poly_algebra module (split phase 2, round 512): declarations here,
    // inline definitions in poly_algebra.hpp, included after the class.
    bool isTrig(Id i) const;
    bool noX(Id i) const;
    Id linNode(double a, double b);
    template <typename T> Id linNodeT(T a, T b);
    Id cstP(double d, long double l);
    Id linNodeP(double a, double b, long double aL, long double bL);
    Id lnAbs(Id L);
    Id plus(Id a, Id b);
    template <typename T> static void ptrim(std::vector<T>& p);
    template <typename T> static std::vector<T> pmul(const std::vector<T>& a, const std::vector<T>& b);
    template <typename T> static std::vector<T> paddsub(const std::vector<T>& a, const std::vector<T>& b, T sb);
    template <typename T> static T peval(const std::vector<T>& p, T x);
    template <typename T> static bool pzero(const std::vector<T>& p);
    template <typename T> static std::pair<std::vector<T>, std::vector<T>> polyDivModT(std::vector<T> a, const std::vector<T>& b);
    template <typename T> static std::vector<T> polyDerivT(const std::vector<T>& p);
    template <typename T> static T polyNormT(const std::vector<T>& p);
    template <typename T> static std::vector<T> polyGCDT(std::vector<T> a, std::vector<T> b);
    template <typename T> static bool polyGCDXT(std::vector<T> a, std::vector<T> b,
                                                std::vector<T>& g, std::vector<T>& s, std::vector<T>& t);
    template <typename T> static std::vector<T> polyModInvT(const std::vector<T>& a, const std::vector<T>& m);
    template <typename T> static bool polySqfreeT(std::vector<T> D, std::vector<std::pair<std::vector<T>, int>>& fac);
    template <typename T> static bool hermiteStepT(const std::vector<T>& P, const std::vector<T>& U,
                                                   const std::vector<T>& V, int k,
                                                   std::vector<T>& A, std::vector<T>& B);
    template <typename T> Id ratIntegrateHermiteT(std::vector<T> N, std::vector<T> D);
    template <typename T> bool ratCoefT(Id i, std::vector<T>& N, std::vector<T>& D, int depth = 0) const;
    bool ratCoef(Id i, std::vector<double>& N, std::vector<double>& D, int depth = 0) const;
    bool ratCoefL(Id i, std::vector<long double>& N, std::vector<long double>& D, int depth = 0) const;
    template <typename T> Id simplifyRatParamT(Id f, bool cancelOnly = false);
    template <typename T> Id cancelSubRatT(Id f);
    Id paritySimplify(Id f);  // round 708: odd/even parity in simplify()
    Id inverseSimplify(Id f);  // round 712: inverse-function pairs in simplify()
    Id powerSimplify(Id f);  // round 715: power/abs identities in simplify()
    Id identicalTermSimplify(Id f);  // round 1023: identical-term cancel in simplify()
    Id identicalThenFold(Id f);      // rounds 1026/1028: identical-term cancel + refold at entries
    Id pythagSimplify(Id f);  // round 705: sin^2+cos^2 / cosh^2-sinh^2 in simplify()
    Id expProdSimplify(Id f, bool fuseAll = false);  // rounds 706/707/710
    template <typename T> Id simplifyRatT(Id f, bool cancelOnly = false);
    Id exactRadicalConst(Id f);  // round 694: exact multiquadratic constant equality
    Id foldConstTree(Id f);      // round 694: refold a noFoldConst parse
    Id simplifyRat(Id f);
    Id simplifyRatL(Id f);
    // maxDeg (item 3, part 32): the univariate CLI factor passes 64;
    // integration and multivariate slice callers keep the default 40,
    // so their dispatch is unchanged.
    template <typename T> static bool factorPolyT(const std::vector<T>& P, T& lc,
                                                  std::vector<std::vector<T>>& fac,
                                                  int maxDeg = 40);
    template <typename T> static bool factorPolyCoreT(const std::vector<T>& P, T& lc,
                                                      std::vector<std::vector<T>>& fac,
                                                      int maxDeg = 40);
    template <typename T> static bool factorExactYunT(const std::vector<T>& P, T& lc,
                                                      std::vector<std::vector<T>>& fac,
                                                      int maxDeg = 40);
    template <typename T> bool factorExactTreeT(Id f, const std::vector<T>& P, T& lc,
                                                std::vector<std::vector<T>>& fac) const;
    template <typename T> bool factorStructTreeT(Id f, const std::vector<T>& P, T& lc,
                                                 std::vector<std::vector<T>>& fac,
                                                 bool requirePow = true) const;
    template <typename T> Id factorParamT(Id f, int k);  // round 699
    template <typename T> Id factorCommonT(Id f, int k);  // round 716
    template <typename T> Id factorQuad4T(Id f, int k);   // round 718
    template <typename T> Id factorLin4T(Id f, int k);    // round 719
    template <typename T> Id factorQuadQuadT(Id f, int k);  // round 725
    template <typename T> Id factorGroupT(Id f, int k);   // round 720
    bool factorLinearProduct(Id r) const;                 // round 718
    template <typename T> int factorCountT(Id f);
    int factorCount(Id f);
    int factorCountL(Id f);
    template <typename T> Id factorRatT(Id f, int k);
    Id factorRat(Id f, int k);
    Id factorRatL(Id f, int k);
    // dsolve_sym module (split phase 2, round 513): declarations here,
    // inline definitions in dsolve_sym.hpp, included after the class.
    bool structZero(Id i, int depth = 0) const;
    bool hasNonFiniteConst(Id i, std::unordered_map<Id, char>& seen) const;
    bool boundNonFinite(Id e);
    bool hasZeroBoundDenom(Id i, std::unordered_map<Id, char>& seen);
    Id simplifyTree(Id i, std::unordered_map<Id, Id>& memo);
    Id simplifyTree(Id i);
    // Round 557 (grade-A hunt): lean final forms -- collect like
    // terms, cancel exact pairs, drop residue coefficients.
    bool sameLean(Id a, Id b, int depth = 0) const;
    Id leanSum(Id i, bool pairs);
    Id leanTree(Id i, std::unordered_map<Id, Id>& memo, bool pairs);
    Id leanTree(Id i);
    bool scanOp(Id root, Op want) const;
    bool hasVarY(Id root) const;
    bool splitLinearY(Id f, Id& A, Id& g, int depth = 0);
    bool polyCoefExprUpTo(Id f, std::vector<Id>& c, int maxDeg);
    double boundVal(Id i);
    Id substAt(Id f, Id x0);
    Id particular1(Id A, Id g);
    // Round 563 (heavy pass, item 4 part 1): elementary forcing
    // in dsolve2 -- closed antiderivative, first-order particular
    // with the full integrator as fallback, residual verification
    // (generic parameter bindings), second-order particular by
    // operator factorisation / variation of parameters.
    Id antiderClosed(Id f);
    Id particular1General(Id A, Id g);
    // Round 634: piecewise/Dirac forcing in y' = A*y + g, A x-free.
    Id particular1Pw(Id A, Id g);
    bool verifyParticular2(Id a, Id b, Id g, Id yp);
    Id particular2UC(Id a, Id b, Id g);
    void homogBasis2(Id a, Id b, Id& phi1, Id& phi2);
    Id particular2Pw(Id a, Id b, Id g);
    bool diracCoeff(Id term, Id& coeff, Id& th);
    Id diracAntider(Id f, int depth, bool param);
    Id particular2(Id a, Id b, Id g);
    // Round 569 (heavy pass, item 4 part 7): first-order nonlinear
    // opening -- variable-coefficient linear y' = A(x)*y + g(x) and
    // Bernoulli y' = P(x)*y + Q(x)*y^n (n numeric, n != 0, 1) via
    // v = y^(1-n), both residual-verified before acceptance.
    bool verifyDsolve1(Id f, Id sol);
    bool linear1Var(Id A, Id g, Id& homog, Id& yp);
    Id bernoulli1(Id f, bool hasIC, Id x0, Id y0);
    // Round 571 (heavy pass, item 4 part 9): general separable
    // y' = g(x)*h(y) by base-point separation + explicit inversion
    // of Phi(y) = int dy/h(y), and homogeneous y' = F(y/x) reduced
    // to separable in v = y/x; both residual-verified.
    Id invertPhi(Id phi, Id R, int depth);
    // Round 997: Lambert W branch selector for invertPhi's
    // W inversions: 0 = principal as before (s > 0, W_0),
    // 1 = (s < 0, W_0), 2 = (s > 0, W_{-1}), 3 = (s < 0,
    // W_{-1}) -- at most three are real for a given sign of
    // the W coefficient. separable1 retries 1..3 only when
    // the principal candidate fails residual verification
    // or misses the initial condition, so every earlier
    // form stays byte-identical.
    int wBranchMode = 0;
    Id separable1(Id f, bool hasIC, Id x0, Id y0);
    Id homogeneous1(Id f, bool hasIC, Id x0, Id y0);
    // Round 573 (heavy pass, item 4 part 11): exact first-order
    // M + N*y' = 0 with integrating factors mu(x) / mu(y),
    // potential inverted for y, residual-verified. Round 583
    // (part 21): muZOnly restricts to integrating factors
    // mu(z), z in {x*y, y/x, x+y, x-y}, tried last in dsolve1.
    Id exact1(Id f, bool hasIC, Id x0, Id y0, bool muZOnly = false);
    // Round 575 (heavy pass, item 4 part 13): Riccati
    // y' = a(x)*y^2 + b(x)*y + c(x) with a guessable particular
    // solution, linearised by y = yp + 1/v, residual-verified.
    Id riccati1(Id f, bool hasIC, Id x0, Id y0);
    // Round 577 (heavy pass, item 4 part 15): affine argument
    // y' = F(a*x + b*y + c) via v = y + (a/b)*x, autonomous in
    // v, residual-verified.
    Id affineArg1(Id f, bool hasIC, Id x0, Id y0);
    // Round 579 (heavy pass, item 4 part 17): weighted-
    // homogeneous y' = x^(k-1)*F(y/x^k) via v = y/x^k,
    // k from Euler's theorem, residual-verified.
    Id weightedHomog1(Id f, bool hasIC, Id x0, Id y0);
    // Round 581 (heavy pass, item 4 part 19): Riccati without a
    // guessable particular, linearised by y = -u'/(a*u) into a
    // second-order linear equation for u (dsolve2Var),
    // residual-verified.
    Id riccatiLin1(Id f, bool hasIC, Id x0, Id y0);
    // Round 585 (heavy pass, item 4 part 23): inverse
    // equation dx/dy = 1/f(x,y) linear / Bernoulli / Riccati
    // in x as a function of y, inverted explicitly when
    // x = Phi(y) is elementarily invertible, residual-
    // verified against f.
    Id inverse1(Id f, bool hasIC, Id x0, Id y0);
    // Round 587 (heavy pass, item 4 part 25): exponential
    // substitution u = exp(y) for f depending on y only
    // through exp(a*y+b), numeric a; u' = u*f(x,ln u) goes
    // through the dsolve1 dispatch, y = ln(u(x)) with
    // u(x) > 0 stated, residual-verified against f.
    Id expSubst1(Id f, bool hasIC, Id x0, Id y0);
    // Round 595 (heavy pass, item 4 part 33): monomial gauge
    // v = x^k*y, k in {1,2,-2,-1}; v' = k*v/x + x^k*f(x,v/x^k)
    // goes through the dsolve1 dispatch (recursion-guarded),
    // y = v(x)/x^k with x != 0 stated, residual-verified.
    Id monomialGauge1(Id f, bool hasIC, Id x0, Id y0);
    // Round 597 (heavy pass, item 4 part 35): shifted
    // homogeneous linear-fractional y' = (a*x+b*y+e)/(c*x+d*y+f)
    // with x/y-free coefficients and det = a*d-b*c != 0, by
    // translation to the intersection point of the two lines
    // and homogeneous1 on (a*X+b*Y)/(c*X+d*Y); the explicit
    // cases are those whose separable Phi in v = Y/X inverts,
    // including the integer-weighted log-sum Phi of this round.
    Id shiftedHomog1(Id f, bool hasIC, Id x0, Id y0);
    Id dsolve1(Id f, bool hasIC, Id x0, Id y0);
    // Round 629 (heavy pass, item 4 part 64): implicit first-order
    // F(x, y, z) = 0 with z = y', affine (degree 1) in z:
    // F = A(x,y)*z + B(x,y), A != 0 stated, isolated to
    // y' = -B/A and solved by the dsolve1 dispatch, residual-
    // verified against both the explicit form and F itself.
    // Degree >= 2 in z refuses (next slice).
    Id dsolveImp1(Id F, int branch = 0);
    Id dsolve2(Id a, Id b, Id g, bool hasIC, Id x0, Id y0, Id dy0);
    // Round 570 (heavy pass, item 4 part 8): Euler equation
    // a*x^2*y'' + b*x*y' + c*y = g(x), numeric a,b,c (a != 0),
    // indicial basis on x > 0 + variation of parameters,
    // residual-verified. Extraction opening: Abbasi sections
    // 4.26/4.29 (variable-coefficient 2nd order, not extracted
    // before) are 671/3,997 Euler-shaped.
    Id dsolve2Euler(Id a, Id b, Id c, Id g);
    // Round 572 (heavy pass, item 4 part 10): general interface
    // A(x)*y'' + B(x)*y' + C(x)*y = g(x) for the variable-
    // coefficient sections extracted in round 570; closes the
    // reducible C = 0 family (p = y' is first-order linear),
    // constant-coefficient and Euler shapes by delegation.
    Id dsolve2Var(Id A, Id B, Id C, Id g);
    // Round 576 (heavy pass, item 4 part 14): second-order
    // non-linear y'' = f(x, y, z), z = y' (Abbasi section 4.6
    // extraction); reducible missing-y and autonomous families
    // through dsolve1, residual-verified.
    Id dsolve2Nl(Id f);
    // Round 582 (heavy pass, item 4 part 20): third-order
    // non-linear y''' = f(x, y, z, w), z = y', w = y'' (Abbasi
    // section 4.13 extraction); affine delegation to dsolve3var,
    // missing-y / missing-(y,z) / autonomous reductions through
    // dsolve2Nl/dsolve1, residual-verified.
    Id dsolve3Nl(Id f);
    // Round 584 (heavy pass, item 4 part 22): fourth-order
    // non-linear y'''' = f(x, y, z, w, v), z = y', w = y'',
    // v = y''' (Abbasi 4.13/4.22/4.28 order-4 extraction);
    // affine delegation to dsolve4var, missing-y / missing-(y,z)
    // / missing-(y,z,w) / autonomous reductions through
    // dsolve3Nl/dsolve2Nl/dsolve1, residual-verified.
    Id dsolve4Nl(Id f);
    // Round 567 (heavy pass, item 4 part 5): symbolic linear
    // systems y' = A*y + g(x), A numeric n x n (n = 2..4), g
    // elementary; component k (1-based) of the general solution.
    Id dsolveSys(const std::vector<Id>& A, const std::vector<Id>& g,
                 int n, int k);
    // Round 568 (heavy pass, item 4 part 6): order 3/4 linear CC
    // y^(n) + c[n-1] y^(n-1) + ... + c[0] y = g(x), numeric
    // coefficients, via the companion system in dsolveSys.
    Id dsolveN(const std::vector<Id>& c, Id g, int n);
    // Round 578 (heavy pass, item 4 part 16): order 3/4 linear
    // variable-coefficient c[n] y^(n) + ... + c[0] y = g(x)
    // (Abbasi 4.22/4.28/4.13 extraction); Euler indicial basis,
    // reducible c[0] = 0 and CC delegation, residual-verified.
    Id dsolveNVar(const std::vector<Id>& c, Id g, int n);
    Id swapVarX(Id root, int var);
    bool definiteInteriorSuspect(Id f, Id lo, Id hi, double& cOut);
    void registerParamPoleConds(Id f, Id lo, Id hi);
    Id partialIntegral(Id f, int var, Id lo, Id hi);
    bool centreLobeOk(Id f, Id F, int var, long double lo, long double hi,
                      bool allowSignFlip = false);
    Id antiderParamFallback(Id g);
    Id integral(Id f, int n, Id lo, Id hi);
    // integrate_base module (split phase 2, round 520): declarations
    // here, inline definitions in integrate_base.hpp, included after
    // the class.
    std::uint64_t structHash(Id i);
    std::uint64_t antiderCtxHash();
    bool antiderEnter(Id i, int depth, int kind, bool& top,
                      AntiderFailKey& key);
    void antiderLeave(bool top, bool entered, const AntiderFailKey& key,
                      Id r);
    template <typename T> Id quadFracT(T r1, T r0, T b, T c);
    Id quadFrac(double r1, double r0, double b, double c);
    Id quadFracL(long double r1, long double r0, long double b, long double c);
    template <typename T> Id ratIntegrateBaseT(std::vector<T> N, std::vector<T> D);
    template <typename T> static bool polyRootsDKT(const std::vector<T>& D, std::vector<std::complex<T>>& roots, int maxDeg = 20);
    template <typename T> Id ratIntegratePFT(std::vector<T> N, std::vector<T> D);
    template <typename T> Id ratIntegrateT(std::vector<T> N, std::vector<T> D);
    Id ratIntegrate(std::vector<double> N, std::vector<double> D);
    Id ratIntegrateL(std::vector<long double> N, std::vector<long double> D);
    template <typename T> Id invSqrtQuadT(T a, T b, T c, Id P);
    Id invSqrtQuad(double a, double b, double c, Id P);
    Id invSqrtQuadL(long double a, long double b, long double c, Id P);
    Id sqrtOfQuad(Id sq, Node nd);
    Id divSpecial(Node nd);
    template <typename T> Id trigPowT(Op op, Id L, T a, int n);
    Id trigPow(Op op, Id L, double a, int n);
    Id trigPowL(Op op, Id L, long double a, int n);
    template <typename T> Id trigPowNegT(Op op, Id L, T a, int n);
    Id trigPowNeg(Op op, Id L, double a, int n);
    Id trigPowNegL(Op op, Id L, long double a, int n);
    template <typename T> Id trigMixDivT(Op numOp, Id L, T a, int m, int n);
    Id trigMixDiv(Op numOp, Id L, double a, int m, int n);
    Id trigMixDivL(Op numOp, Id L, long double a, int m, int n);
    template <typename T> Id trigRatT(Id root);
    Id trigRat(Id root);
    Id trigRatL(Id root);
    template <typename T> Id lnPowT(Id L, T a, int n);
    Id lnPow(Id L, double a, int n);
    Id lnPowL(Id L, long double a, int n);
    template <typename T> Id trigProductT(Node nd, int depth);
    Id trigProduct(Node nd, int depth);
    Id trigProductL(Node nd, int depth);
    template <typename T> Id expTrigProdT(Node nd, int depth);
    Id expTrigProd(Node nd, int depth);
    Id expTrigProdL(Node nd, int depth);
    template <typename TT> Id expTrigT(Node nd, int depth);
    Id expTrig(Node nd, int depth);
    Id expTrigL(Node nd, int depth);
    template <typename T> Id trigPowMixT(Node nd, int depth);
    Id trigPowMix(Node nd, int depth);
    Id trigPowMixL(Node nd, int depth);
    void flatten(Id i, std::vector<Id>& out) const;
    Id substX(Id f, Id g, std::unordered_map<Id, Id>& memo);
    Id substRule(Node nd, int depth);
    Id gaussMono(int m, double s, Id E);
    template <typename T> bool linPowT(Id i, T& a, T& b, T& r) const;
    bool linPow(Id i, double& a, double& b, double& r) const;
    template <typename T> static T powiT(T x, int n);
    template <typename T> Id linPowPolyT(Id f, Id g, T rsgn = T(1));
    Id linPowPoly(Id f, Id g, double rsgn = 1.0);
    Id linPowPolyL(Id f, Id g, long double rsgn = 1.0L);
    // factor_mv module (split phase 2, round 528): declarations here,
    // inline definitions in factor_mv.hpp, included after the class.
    template <typename T> static bool separable3T(const std::vector<std::vector<std::vector<T>>>& cin,
                                                  T& s, std::vector<T>& ax, std::vector<T>& ay, std::vector<T>& az);
    template <typename T> static std::vector<std::vector<std::vector<T>>> outer3T(T s, const std::vector<T>& ax,
                                                                                   const std::vector<T>& ay, const std::vector<T>& az);
    // maxDeg (item 3, part 37): per-variable degree cap of the 3D
    // grid; the multivariate CLI factor passes 64 (matching the
    // univariate ceiling of part 32), every other caller keeps 20.
    template <typename T> static bool pmulGrid3T(
            const std::vector<std::vector<std::vector<T>>>& a, const std::vector<std::vector<std::vector<T>>>& b,
            std::vector<std::vector<std::vector<T>>>& c, int maxDeg = 20);
    // maxDeg (r697): per-variable extraction cap; simplifyRat2T/3T
    // pass 32 to match the raised multivariate GCD caps, every
    // other caller keeps the old 20.
    template <typename T> bool ratCoef3T(Id i, std::vector<std::vector<std::vector<T>>>& N,
                                         std::vector<std::vector<std::vector<T>>>& D, int depth = 0,
                                         int maxDeg = 20) const;
    template <typename T> Id fromCoefVar3T(int var, const std::vector<T>& coef);
    template <typename T> static bool factorSep3T(const std::vector<std::vector<std::vector<T>>>& c,
                                                  T& lc, std::vector<std::pair<int, std::vector<T>>>& fac);
    template <typename T> int factorCountSep3T(Id f) const;
    template <typename T> Id factorRatSep3T(Id f, int k);
    template <typename T> static bool factorHom2T(const std::vector<std::vector<T>>& c,
                                                  T& lc, std::vector<std::vector<std::vector<T>>>& fac);
    template <typename T> static bool factorMono2T(const std::vector<std::vector<T>>& c,
                                                   T& lc, std::vector<std::vector<std::vector<T>>>& fac);
    template <typename T> static std::vector<T> pmulLinYT(const std::vector<T>& p, T a, T b);
    template <typename T> static std::vector<T> psubYT(const std::vector<T>& a, const std::vector<T>& b);
    template <typename T> static bool divLinX2T(const std::vector<std::vector<T>>& c, T a, T b,
                                                std::vector<std::vector<T>>& q, T tol);
    template <typename T> static bool divLinY2T(const std::vector<std::vector<T>>& c, T b,
                                                std::vector<std::vector<T>>& q, T tol);
    template <typename T> static void linFactors2T(const std::vector<std::vector<T>>& c,
                                                   std::vector<std::pair<T, T>>& linX, std::vector<T>& linY);
    template <typename T> static bool factorLin2T(const std::vector<std::vector<T>>& c,
                                                  T& lc, std::vector<std::vector<std::vector<T>>>& fac);
    template <typename T> static bool bilinCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                     std::vector<T>& out);
    template <typename T> static bool bilinFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                         std::vector<std::vector<T>>& Q);
    template <typename T> static bool bilinFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                        std::vector<std::vector<T>>& Q);
    template <typename T> static bool factorBilinear2T(const std::vector<std::vector<T>>& c,
                                                       T& lc, std::vector<std::vector<std::vector<T>>>& fac);
    template <typename T> static std::vector<std::vector<T>> transpose2T(const std::vector<std::vector<T>>& c);
    template <typename T> static bool quadCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                    std::vector<std::pair<T, T>>& out);
    template <typename T> static bool quadFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                        std::vector<std::vector<T>>& Q);
    template <typename T> static bool quadFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                       std::vector<std::vector<T>>& Q);
    template <typename T> static bool factorQuad2T(const std::vector<std::vector<T>>& c,
                                                   T& lc, std::vector<std::vector<std::vector<T>>>& fac);
    template <typename T> static bool cubicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                     std::vector<std::array<T, 3>>& out);
    template <typename T> static bool cubicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                         std::vector<std::vector<T>>& Q);
    template <typename T> static bool cubicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                        std::vector<std::vector<T>>& Q);
    template <typename T> static bool factorCubic2T(const std::vector<std::vector<T>>& c,
                                                    T& lc, std::vector<std::vector<std::vector<T>>>& fac);
    template <typename T> static bool quarticCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                       std::vector<std::array<T, 4>>& out);
    template <typename T> static bool quarticFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                           std::vector<std::vector<T>>& Q);
    template <typename T> static bool quarticFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                          std::vector<std::vector<T>>& Q);
    template <typename T> static bool factorQuartic2T(const std::vector<std::vector<T>>& c,
                                                      T& lc, std::vector<std::vector<std::vector<T>>>& fac);
    template <typename T> static bool quinticCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                       std::vector<std::array<T, 5>>& out);
    template <typename T> static bool quinticFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                           std::vector<std::vector<T>>& Q);
    template <typename T> static bool quinticFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                          std::vector<std::vector<T>>& Q);
    template <typename T> static bool factorQuintic2T(const std::vector<std::vector<T>>& c,
                                                      T& lc, std::vector<std::vector<std::vector<T>>>& fac);
    template <typename T> static bool sexticCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                      std::vector<std::array<T, 6>>& out);
    template <typename T> static bool sexticFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                          std::vector<std::vector<T>>& Q);
    template <typename T> static bool sexticFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                         std::vector<std::vector<T>>& Q);
    template <typename T> static bool factorSextic2T(const std::vector<std::vector<T>>& c,
                                                     T& lc, std::vector<std::vector<std::vector<T>>>& fac);
    template <typename T> static bool septicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                      std::vector<std::array<T, 7>>& out);
    template <typename T> static bool septicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                          std::vector<std::vector<T>>& Q);
    template <typename T> static bool septicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                         std::vector<std::vector<T>>& Q);
    template <typename T> static bool factorSeptic2T(const std::vector<std::vector<T>>& c,
                                                     T& lc, std::vector<std::vector<std::vector<T>>>& fac);
    template <typename T> static bool octicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                     std::vector<std::array<T, 8>>& out);
    template <typename T> static bool octicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                         std::vector<std::vector<T>>& Q);
    template <typename T> static bool octicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                        std::vector<std::vector<T>>& Q);
    template <typename T> static bool factorOctic2T(const std::vector<std::vector<T>>& c,
                                                    T& lc, std::vector<std::vector<std::vector<T>>>& fac);
    template <typename T> static bool nonicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                     std::vector<std::array<T, 9>>& out);
    template <typename T> static bool decicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                     std::vector<std::array<T, 10>>& out);
    template <typename T> static bool undecicCandsAt2T(const std::vector<std::vector<T>>& R, T y0, int degX,
                                                     std::vector<std::array<T, 11>>& out);
    template <typename T> static bool nonicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                         std::vector<std::vector<T>>& Q);
    template <typename T> static bool decicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                         std::vector<std::vector<T>>& Q);
    template <typename T> static bool undecicFactorOnceX2T(const std::vector<std::vector<T>>& R,
                                                           std::vector<std::vector<T>>& Q);
    template <typename T> static bool nonicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                        std::vector<std::vector<T>>& Q);
    template <typename T> static bool decicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                        std::vector<std::vector<T>>& Q);
    template <typename T> static bool undecicFactorOnce2T(const std::vector<std::vector<T>>& R,
                                                          std::vector<std::vector<T>>& Q);
    template <typename T> static bool factorNonic2T(const std::vector<std::vector<T>>& c,
                                                    T& lc, std::vector<std::vector<std::vector<T>>>& fac,
                                                    T splitTol = T(5e-10));
    template <typename T> static bool factorDecic2T(const std::vector<std::vector<T>>& c,
                                                    T& lc, std::vector<std::vector<std::vector<T>>>& fac,
                                                    T splitTol = T(5e-10));
    template <typename T> static bool factorUndecic2T(const std::vector<std::vector<T>>& c,
                                                    T& lc, std::vector<std::vector<std::vector<T>>>& fac,
                                                    T splitTol = T(5e-10));
    template <typename T> static bool factorSumPow2T(const std::vector<std::vector<T>>& c,
                                                     T& lc, std::vector<std::vector<std::vector<T>>>& fac);
    template <typename T> static bool factorMul2T(const std::vector<std::vector<std::vector<T>>>& c3,
                                                  T& lc, std::vector<std::vector<std::vector<std::vector<T>>>>& fac,
                                                  T splitTol = T(5e-10));
    template <typename T> int factorCountMul2T(Id f) const;
    template <typename T> Id factorRatMulT(Id f, int k);
    template <typename T> int factorCountMulT(Id f) const;
    template <typename T> bool factorStructMulT(Id f, T& lc,
        std::vector<std::vector<std::vector<std::vector<T>>>>& fac) const;
    template <typename T> static bool factorHom3T(const std::vector<std::vector<std::vector<T>>>& c3,
                                                  T& lc, std::vector<std::vector<std::vector<std::vector<T>>>>& fac);
    template <typename T> int factorCountHom3T(Id f) const;
    template <typename T> static bool factorSumPow3T(const std::vector<std::vector<std::vector<T>>>& c3,
                                                     T& lc, std::vector<std::vector<std::vector<std::vector<T>>>>& fac);
    template <typename T> static bool factorNonHom3T(const std::vector<std::vector<std::vector<T>>>& c3,
                                                     T& lc, std::vector<std::vector<std::vector<std::vector<T>>>>& fac);
    template <typename T> int factorCountNonHom3T(Id f) const;
    // groebner module (split phase 2, round 521): declarations here,
    // inline definitions in groebner.hpp, included after the class.
    template <typename T> Id simplifyRatSep3T(Id f);
    template <typename T> static T eval2T(const std::vector<std::vector<T>>& c, T x, T y, T& sc);
    template <typename T> static std::vector<T> evalY2T(const std::vector<std::vector<T>>& p, T y0);
    template <typename T> static std::vector<T> interpNewtonT(const std::vector<T>& ys, const std::vector<T>& vs);
    template <typename T> static bool polyDivMod2XT(const std::vector<std::vector<T>>& A,
                                                    const std::vector<std::vector<T>>& B,
                                                    std::vector<std::vector<T>>& Q,
                                                    std::vector<std::vector<T>>& R);
    template <typename T> static std::vector<std::vector<T>> polyGCD2TImpl(const std::vector<std::vector<T>>& Ain,
                                                                           const std::vector<std::vector<T>>& Bin);
    template <typename T> static std::vector<std::vector<T>> polyGCD2T(const std::vector<std::vector<T>>& Ain,
                                                                        const std::vector<std::vector<T>>& Bin);
    template <typename T> Id simplifyRat2T(Id f);
    template <typename T> static std::vector<T> evalYZ3T(const std::vector<std::vector<std::vector<T>>>& p, T y0, T z0);
    template <typename T> static std::vector<std::vector<T>> mul2DT(const std::vector<std::vector<T>>& a,
                                                                     const std::vector<std::vector<T>>& b);
    template <typename T> static bool polyDivMod3XT(const std::vector<std::vector<std::vector<T>>>& A,
                                                    const std::vector<std::vector<std::vector<T>>>& B,
                                                    std::vector<std::vector<std::vector<T>>>& Q,
                                                    std::vector<std::vector<std::vector<T>>>& R);
    template <typename T> static std::vector<std::vector<std::vector<T>>> polyGCD3TImpl(const std::vector<std::vector<std::vector<T>>>& Ain,
                                                                                         const std::vector<std::vector<std::vector<T>>>& Bin);
    template <typename T> static std::vector<std::vector<std::vector<T>>> polyGCD3T(const std::vector<std::vector<std::vector<T>>>& Ain,
                                                                                     const std::vector<std::vector<std::vector<T>>>& Bin);
    template <typename T> Id simplifyRat3T(Id f);
    template <typename T> static void ptrim2T(std::vector<std::vector<T>>& p);
    template <typename T> static T pnorm2T(const std::vector<std::vector<T>>& p);
    template <typename T> static void ptrimTol2T(std::vector<std::vector<T>>& p, T tol);
    template <typename T> static std::pair<int, int> lm2T(const std::vector<std::vector<T>>& p);
    template <typename T> static std::vector<std::vector<T>> padd2T(const std::vector<std::vector<T>>& a,
                                                                     const std::vector<std::vector<T>>& b);
    template <typename T> static std::vector<std::vector<T>> psub2T(const std::vector<std::vector<T>>& a,
                                                                     const std::vector<std::vector<T>>& b);
    template <typename T> static std::vector<std::vector<T>> pmulMono2T(const std::vector<std::vector<T>>& p,
                                                                         int di, int dj, T s);
    template <typename T> static std::vector<std::vector<T>> sPoly2T(const std::vector<std::vector<T>>& f,
                                                                      const std::vector<std::vector<T>>& g);
    template <typename T> static bool reduce2T(std::vector<std::vector<T>> h,
                                               const std::vector<std::vector<std::vector<T>>>& G,
                                               std::vector<std::vector<T>>& r, T* peak = nullptr);
    template <typename T> static void ptrim3T(std::vector<std::vector<std::vector<T>>>& p);
    template <typename T> static T pnorm3T(const std::vector<std::vector<std::vector<T>>>& p);
    template <typename T> static void ptrimTol3T(std::vector<std::vector<std::vector<T>>>& p, T tol);
    template <typename T> static std::tuple<int, int, int> lm3T(const std::vector<std::vector<std::vector<T>>>& p);
    template <typename T> static std::vector<std::vector<std::vector<T>>> padd3T(const std::vector<std::vector<std::vector<T>>>& a,
                                                                                  const std::vector<std::vector<std::vector<T>>>& b);
    template <typename T> static std::vector<std::vector<std::vector<T>>> psub3T(const std::vector<std::vector<std::vector<T>>>& a,
                                                                                  const std::vector<std::vector<std::vector<T>>>& b);
    template <typename T> static std::vector<std::vector<std::vector<T>>> pmulMono3T(const std::vector<std::vector<std::vector<T>>>& p,
                                                                                      int di, int dj, int dk, T s);
    template <typename T> static std::vector<std::vector<std::vector<T>>> sPoly3T(const std::vector<std::vector<std::vector<T>>>& f,
                                                                                   const std::vector<std::vector<std::vector<T>>>& g);
    template <typename T> static bool reduce3T(std::vector<std::vector<std::vector<T>>> h,
                                               const std::vector<std::vector<std::vector<std::vector<T>>>>& G,
                                               std::vector<std::vector<std::vector<T>>>& r, T* peak = nullptr);
    template <typename T> static bool groebnerBasis3T(const std::vector<std::vector<std::vector<std::vector<T>>>>& gensIn,
                                                      std::vector<std::vector<std::vector<std::vector<T>>>>& G,
                                                      int maxTotalDeg = 20, int maxBasis = 16);
    template <typename T> static bool groebnerBasisT(const std::vector<std::vector<std::vector<T>>>& gensIn,
                                                     std::vector<std::vector<std::vector<T>>>& G,
                                                     int maxTotalDeg = 20, int maxBasis = 16);
    template <typename T> bool polyCoef2T(Id i, std::vector<std::vector<T>>& c, int depth = 0, int maxDeg = 18) const;
    bool polyCoef2(Id i, std::vector<std::vector<double>>& c, int depth = 0) const;
    bool polyCoef2L(Id i, std::vector<std::vector<long double>>& c, int depth = 0) const;
    template <typename T> Id fromCoef2T(const std::vector<std::vector<T>>& c);
    template <typename T> bool polyCoef3T(Id i, std::vector<std::vector<std::vector<T>>>& c, int depth = 0, int maxDeg = 20) const;
    template <typename T> Id fromCoef3T(const std::vector<std::vector<std::vector<T>>>& c);
    bool hasVarZ(Id i, int depth = 0) const;
    template <typename T> int groebnerCountT(const std::vector<Id>& fs);
    template <typename T> Id groebnerParamT(const std::vector<Id>& fs, int k);  // round 700
    template <typename T> Id groebner4T(const std::vector<Id>& fs, int k,
                                        const std::vector<int>& keys, const std::vector<Id>& ids);  // round 717
    template <typename T> int groebnerCount3T(const std::vector<Id>& fs) const;
    int groebnerCount(Id f1, Id f2);
    int groebnerCountL(Id f1, Id f2);
    int groebnerCountV(const std::vector<Id>& fs);
    int groebnerCountVL(const std::vector<Id>& fs);
    template <typename T> Id groebnerRatT(const std::vector<Id>& fs, int k);
    template <typename T> Id groebnerRat3T(const std::vector<Id>& fs, int k);
    Id groebnerRat(Id f1, Id f2, int k);
    Id groebnerRatL(Id f1, Id f2, int k);
    Id groebnerRatV(const std::vector<Id>& fs, int k);
    Id groebnerRatVL(const std::vector<Id>& fs, int k);
    template <typename T> static bool polyRealRootsT(const std::vector<T>& cin, std::vector<T>& roots);
    template <typename T> bool gsolveSolT(const std::vector<Id>& fs, std::vector<std::pair<T, T>>& sols) const;
    template <typename T> int gsolveCountT(const std::vector<Id>& fs) const;
    int gsolveCount(Id f1, Id f2) const;
    int gsolveCountL(Id f1, Id f2) const;
    int gsolveCountV(const std::vector<Id>& fs) const;
    int gsolveCountVL(const std::vector<Id>& fs) const;
    template <typename T> Id gsolveRatT(const std::vector<Id>& fs, int s, int c);
    Id gsolveRat(Id f1, Id f2, int s, int c);
    Id gsolveRatL(Id f1, Id f2, int s, int c);
    Id gsolveRatV(const std::vector<Id>& fs, int s, int c);
    Id gsolveRatVL(const std::vector<Id>& fs, int s, int c);
    // r744: all real solutions in x,y at once (box extrema must
    // enumerate every face candidate); false = outside the gsolve
    // guards / not zero-dimensional. VL = long double path.
    bool gsolveSols2V(const std::vector<Id>& fs,
                      std::vector<std::pair<long double, long double>>& sols) const;
    bool gsolveSols2VL(const std::vector<Id>& fs,
                       std::vector<std::pair<long double, long double>>& sols) const;
    template <typename T> static bool polyComplexRootsT(const std::vector<T>& pin, std::vector<std::complex<T>>& roots);
    template <typename T> bool gcsolveSolT(const std::vector<Id>& fs, std::vector<std::pair<std::complex<T>, std::complex<T>>>& sols) const;
    template <typename T> int gcsolveCountT(const std::vector<Id>& fs) const;
    int gcsolveCountV(const std::vector<Id>& fs) const;
    int gcsolveCountVL(const std::vector<Id>& fs) const;
    template <typename T> Id gcsolveRatT(const std::vector<Id>& fs, int s, int k);
    Id gcsolveRatV(const std::vector<Id>& fs, int s, int k);
    Id gcsolveRatVL(const std::vector<Id>& fs, int s, int k);
    template <typename T> static std::vector<std::vector<std::vector<T>>> relabel3T(
            const std::vector<std::vector<std::vector<T>>>& p, int p0, int p1, int p2);
    template <typename T> static bool groebnerBasis3TLastT(
            const std::vector<std::vector<std::vector<std::vector<T>>>>& ps,
            int p0, int p1, int p2,
            std::vector<std::vector<std::vector<std::vector<T>>>>& G,
            int maxTotalDeg = 20, int maxBasis = 16);
    template <typename T> static bool groebnerBasis3TAnyT(
            const std::vector<std::vector<std::vector<std::vector<T>>>>& ps,
            std::vector<std::vector<std::vector<std::vector<T>>>>& G,
            int maxTotalDeg = 20, int maxBasis = 16);
    template <typename T> static int univarLast3T(const std::vector<std::vector<std::vector<std::vector<T>>>>& G,
                                                  std::vector<T>& uni);
    template <typename T> static T eval3T(const std::vector<std::vector<std::vector<T>>>& c, T x, T y, T z, T& sc);
    template <typename T> static std::complex<T> eval3CT(const std::vector<std::vector<std::vector<T>>>& c,
            std::complex<T> x, std::complex<T> y, std::complex<T> z, T& sc);
    template <typename T> bool gsolveSol3T(const std::vector<Id>& fs, std::vector<std::array<T, 3>>& sols,
            int maxTotalDeg = 36, int maxBasis = 24) const;
    template <typename T> int gsolveCount3T(const std::vector<Id>& fs) const;
    template <typename T> Id gsolveRat3T(const std::vector<Id>& fs, int s, int c);
    // r732: all real solutions in x,y,z at once (for lagr in 3
    // variables, which must filter the list); false = outside the
    // gsolve guards / not zero-dimensional. VL = long double path.
    bool gsolveSols3V(const std::vector<Id>& fs,
                      std::vector<std::array<long double, 3>>& sols) const;
    bool gsolveSols3VL(const std::vector<Id>& fs,
                       std::vector<std::array<long double, 3>>& sols) const;
    // r807: same enumeration with raised Buchberger caps
    // (total degree 54, basis 80), long double only; for the
    // crit fallback on dense 3-variable gradients whose lex
    // basis passes the standard basis <= 24 guard. Callers
    // must still scan-guard the list (numeric Buchberger).
    bool gsolveSols3VBigL(const std::vector<Id>& fs,
                          std::vector<std::array<long double, 3>>& sols) const;
    template <typename T> bool gcsolveSol3T(const std::vector<Id>& fs,
            std::vector<std::array<std::complex<T>, 3>>& sols) const;
    template <typename T> int gcsolveCount3T(const std::vector<Id>& fs) const;
    template <typename T> Id gcsolveRat3T(const std::vector<Id>& fs, int s, int k);
    template <typename T> static T cubicRealRootT(T a2, T a1, T a0);
    static double cubicRealRoot(double a2, double a1, double a0);
    // integrate_families_a module (split phase 2, round 525):
    // declarations here, inline definitions in
    // integrate_families_a.hpp, included after the class.
    Id antiderMul(Node nd, int depth);
    template <typename TT> Id expDivAntiderT(Id i);
    template <typename TT> Id lnDivAntider(Id den, TT cf);
    template <typename TT> Id lnSqrtDivAntider(Id den, TT cf);
    template <typename TT> Id sin2DivAntider(Id num, Id den);
    template <typename TT> bool cxOfT(Id w, TT& d) const;
    template <typename TT> Id lnTrigAntiderT(Op trigOp, Id U, TT cf, int m);
    template <typename TT> Id lnTrigMulT(Id i);
    template <typename TT> Id polySqTrigAntiderT(Id i);
    template <typename TT> Id secCscSqLnTrigAntiderT(Id i);
    template <typename TT> Id lnDerivRatioAntiderT(Id i);
    template <typename TT> Id oddPowLnPartnerAntiderT(Id i);
    template <typename TT> Id lnTanPowAntiderT(Id i);
    template <typename TT> Id funcSqrtQuadAntiderT(Id i);
    template <typename TT> Id trigPowFracPowAntiderT(Id i);
    template <typename TT> Id polyHypTrigDenAntiderT(Id i);
    template <typename TT> Id lnHalfAngleDenAntiderT(Id i);
    template <typename TT> Id expLnPartnerAntiderT(Id i);
    template <typename TT> Id polySechCschSqAntiderT(Id i);
    template <typename TT> Id invTrigSqrtArgAntiderT(Id i);
    template <typename TT> Id cosLnSinHalfAngleAntiderT(Id i);
    template <typename TT> Id expSumLnExpQuadAntiderT(Id i);
    template <typename TT> Id polyExpQuadAntiderT(Id i);
    template <typename TT> Id antiRecipQuarticSqrtAntiderT(Id i, int depth);
    template <typename TT> Id doubleRootCubicPowAntiderT(Id i, int depth);
    template <typename TT> Id invTrigSubstT(Id i);
    template <typename TT> Id invSqrtMonoAntiderT(int n, Id L, TT a, TT b);
    template <typename TT> Id invTrigPolyAntiderT(Id i);
    template <typename TT> Id invTrigSqPolyAntiderT(Id i);
    template <typename TT> Id invTrigSqrtPolyAntiderT(Id i);
    template <typename TT> Id invTrigPowSqrtPolyAntiderT(Id i);
    bool lnPowOf(Id f, Id& U, Id& w, int& k) const;
    Id findLnNode(Id i) const;
    template <typename TT> Id polySqrtQuadAntiderT(Id i);
    template <typename TT> Id polyInvSqrtQuadAntiderT(Id i);
    template <typename TT> Id evenRatSqrtQuadAntiderT(Id i);
    template <typename TT> Id distinctQuadEulerAntiderT(Id i);
    template <typename TT> Id expRatAntiderT(Id i);
    template <typename TT> Id mobiusFracPowAntiderT(Id i);
    template <typename TT> Id eulerSqrtQuadAntiderT(Id i);
    template <typename TT> Id sinCosFracPowAntiderT(Id i);
    template <typename TT> Id sinCosOddFracPowAntiderT(Id i);
    template <typename TT> Id sinhCoshOddFracPowAntiderT(Id i);
    // integrate_families_b module (split phase 2, round 526):
    // declarations here, inline definitions in
    // integrate_families_b.hpp, included after the class.
    template <typename TT> Id fracPowRatAntiderT(Id i);
    template <typename TT> Id expTrigRatAntiderT(Id i);
    template <typename TT> Id expSqrtQuadAntiderT(Id i);
    template <typename TT> Id expFracPowAntiderT(Id i);
    template <typename TT> Id binomDiffAntiderT(Id i);
    template <typename TT> Id halfTrigPowAntiderT(Id i);
    template <typename TT> Id tanQuadFracPowAntiderT(Id i);
    template <typename TT> Id sinCosQuadFracPowAntiderT(Id i);
    template <typename TT> Id oddPolyQuarticSqrtAntiderT(Id i);
    template <typename TT> Id trigQuadPowAntiderT(Id i);
    template <typename TT> Id hypQuadPowAntiderT(Id i);
    bool atanJumpCoef(Id g, long double& S);
    Id atanBranchCorr(Id res, Id g, Id floorArg);
    template <typename TT> Id tanRatAntiderT(Id i);
    template <typename TT> Id thetaTrigClausenAntiderT(Id i, int depth);
    template <typename TT> Id invTrigDirectAntiderT(Id i, int depth);
    template <typename TT> Id invTrigRecipAntiderT(Id i, int depth);
    Id invTrigPartsAntider(Id i, int depth);
    template <typename TT> Id tanFracPowAntiderT(Id i, int depth);
    template <typename TT> Id tanAlgAntiderT(Id i, int depth);
    template <typename TT> Id trigDerivSubstAntiderT(Id i, int depth);
    template <typename TT> Id trigWeierAntiderT(Id i);
    // integrate_families_c module (split phase 2, round 527):
    // declarations here, inline definitions in
    // integrate_families_c.hpp, included after the class.
    template <typename TT> Id hypPowAntiderT(Id i, int depth);
    Id hypPowAntider(Id i, int depth);
    Id hypPowAntiderL(Id i, int depth);
    template <typename TT> Id polyExpTrigAntiderT(Id i, int depth);
    Id polyExpTrigAntider(Id i, int depth);
    Id polyExpTrigAntiderL(Id i, int depth);
    template <typename TT> Id expLnEiAntiderT(Id i);
    template <typename TT> Id affineOddTrigPowAntiderT(Id i);
    template <typename TT> Id trigPolyFourierAntiderT(Id i);
    template <typename TT> Id trigMonomialRatAntiderT(Id i);
    template <typename TT> Id trigRatDecompAntiderT(Id i, int depth);
    template <typename TT> Id trigEvenRatAntiderT(Id i, bool wOnly);
    template <typename TT> Id fracPowSubstAntiderT(Id i, int depth);
    template <typename TT> Id lateSubstAntiderT(Id i, int depth);
    template <typename TT> Id specialComposeAntiderT(Id i, int depth);
    template <typename TT> Id rischExpAntiderT(Id i, int depth);
    template <typename TT> Id exactBasisAntiderT(Id i, int depth);
    template <typename TT> Id gammaPowAntiderT(Id i, int depth);
    template <typename TT> Id lnRootAntiderT(Id i, int depth);
    template <typename TT> Id lnAsinhNormAntiderT(Id i, int depth);
    template <typename TT> Id sqrtSpellDistAntiderT(Id i, int depth, bool top);
    template <typename TT> Id expAtanHalfPowAntiderT(Id i, int depth);
    template <typename TT> Id asinAcosLnPropAntiderT(Id i, int depth);
    template <typename TT> Id expAsinAcosPolyAntiderT(Id i, int depth);
    template <typename TT> Id invTrigHalfQuadAntiderT(Id i, int depth);
    template <typename TT> Id lnQuadInvSqAntiderT(Id i, int depth);
    template <typename TT> Id atanQuadAntiderT(Id i, int depth);
    template <typename TT> Id atanRootDiffAntiderT(Id i, int depth);
    template <typename TT> Id invTrigRatioQuadAntiderT(Id i, int depth);
    template <typename TT> Id lnRootQuadAntiderT(Id i, int depth);
    template <typename TT> Id lnProdRootQuadAntiderT(Id i, int depth);
    template <typename TT> Id lnRootQuadHalfPowAntiderT(Id i, int depth);
    template <typename TT> Id asinAcosRootDiffAntiderT(Id i, int depth);
    template <typename TT> Id invTrigPolyOverAntiderT(Id i, int depth);
    template <typename TT> Id lnTrigOverOnePlusTrigAntiderT(Id i, int depth);
    long long exactBasisAttempts = 0;
    // Round 534: stack of integrand ids currently being rewritten
    // by lateSubstAntiderT (cycle guard) + its attempt budget.
    std::vector<Id> lateSubstStack;
    long long lateSubstAttempts = 0;
    template <typename TT> Id shiftedPowRootAntiderT(Id i);
    template <typename TT> Id chebyshevBinomAntiderT(Id i);
    template <typename TT> Id atanPowRatAntiderT(Id i);
    template <typename TT> Id expTrigExactDerivT(Id i);
    Id expTrigHyp2F1Antider(Id i);
    Id atanLinOverLinAntider(Id i);
    Id formalHypAntider(Id i);
    Id binomialHyp2F1Antider(Id i);
    Id appellBinomAntider(Id i);
    Id hypRatHalfPowAntider(Id i, int depth);
    template <typename TT> Id exactDerivAnsatzAntiderT(Id i);
    template <typename TT> Id algRationalizeAntiderT(Id i, int depth);
    template <typename TT> Id invTrigAtanRatAntiderT(Id i);
    template <typename TT> Id lnLinPowRatAntiderT(Id i);
    template <typename TT> Id polyLnRatioAntiderT(Id i);
    template <typename TT> Id xTrigMonoAntiderT(Id i);
    template <typename TT> Id invTrigSqrtRatioAntiderT(Id i);
    template <typename TT> Id atanLinPowRatAntiderT(Id i);
    template <typename TT> bool xPowExpT(Id f, TT& m) const;
    template <typename TT> Id monoLnPowAntider(TT cf, TT m, Id w, TT d, Id U, int k);
    template <typename TT> bool polyInNodeT(Id i, Id var, std::vector<TT>& c, int depth = 0) const;
    template <typename TT> Id monoLnPowMulT(Node nd);
    template <typename TT> Id monoLnPowDivT(Node nd);
    bool hasExpNode(Id i, int depth) const;
    bool hasExpBasePow(Id i, int depth) const;
    Id mkExpM(Id arg);
    void collectMul(Id i, std::vector<Id>& fac, int depth, bool& neg);
    Id expMerge(Id i, bool& changed, int depth = 0);
    Id expBaseNorm(Id i, int depth, bool& changed);
    template <typename TT> Id nestedRootAsinAntiderT(Id i);
    template <typename TT> Id perfectSquarePowAntiderT(Id i, int depth);
    // integrate_dispatch module (split phase 2, round 522):
    // declarations here, inline definitions in
    // integrate_dispatch.hpp, included after the class.
    Id antider(Id i, int depth);
    Id antiderImpl(Id i, int depth);
    // integrate_param_a module (split phase 2, round 524):
    // declarations here (nested struct ExpBaseFactor defined here),
    // inline definitions in integrate_param_a.hpp, included
    // after the class.
    double evalAt(Id F, double a);
    long double evalAtL(Id F, long double a);
    bool linParam(Id i, Id& A, Id& B, int depth = 0);
    Id antiderParamPoly(Id f);
    bool polyParamCoeffs(Id f, int maxDeg, std::vector<Id>& coef, int& deg);
    bool quadParam(Id den, Id& A, Id& B, Id& C);
    int signOf(Id e, int depth = 0);
    Id antiderParamQuadDiv(const std::vector<Id>& nc, int ndeg,
                           Id A, Id B, Id C, Id den);
    Id antiderParamQuad(Id num, Id den);
    Id antiderParamShiftedPow(const std::vector<Id>& nc, int ndeg,
                              Id alpha, Id r, int m);
    Id antiderParamQuadPow(Id num, Id base, int k);
    Id antiderParamPolyTimesSqrtQuad(Id f);
    bool powIntExp(Id f, int& e);
    Id antiderParamBinomial(Id num, Id den);
    bool boundVal(Id e, long double& v);
    Id antiderParamSqrtQuadCore(Id A, Id B, Id C, Id den);
    Id antiderParamPolyOverSqrtQuad(const std::vector<Id>& nc, int ndeg,
                                    Id A, Id B, Id C, Id den);
    Id antiderParamAffineOverSqrtQuad(Id num, Id den);
    Id antiderParamSqrtQuad(Id den);
    Id antiderParamExpQuad(Id f);
    Id antiderParamTrigQuad(Id f);
    Id polyFromCoeffs(const std::vector<Id>& r);
    Id antiderParamPolyTimesConst(const std::vector<Id>& pc, int pdeg, Id k);
    Id antiderParamPolyExpTrig(Id f);
    Id antiderParamPolyTrigTrig(Id f);
    Id antiderParamPolyLnPowRec(const std::vector<Id>& pc, int pdeg,
                                Id A, Id B, Id lnNode, int k);
    Id antiderParamPolyLn(Id f);
    bool sameExpr(Id a, Id b, int depth = 0) const;
    std::vector<Id> shiftCoeffs(const std::vector<Id>& rc, int rdeg,
                                Id shift, Id scale);
    Id powSeriesIntegral(const std::vector<Id>& r, int rdeg, Id base,
                         Id c, Id factor);
    Id antiderParamSymPow(Id f);
    Id antiderParamTrigPow(Id f);
    struct ExpBaseFactor {
        Id node = 0, base = 0, L = 0, A = 0, B = 0;
        bool expFn = false;
    };
    bool parseExpBaseFactor(Id q, ExpBaseFactor& e);
    Id expBaseLogSlope(const ExpBaseFactor& e);
    Id expBaseArg(const ExpBaseFactor& e);
    Id expBaseScaled(const ExpBaseFactor& e, int j);
    bool expBaseCheck(const ExpBaseFactor& e);
    bool sameExpBaseFactor(const ExpBaseFactor& u, const ExpBaseFactor& v);
    bool parseExpMonomial(Id f, Id& coeff, std::vector<ExpBaseFactor>& ex);
    Id antiderParamExpBase(Id f);
    Id antiderParamExpPowSum(Id f, int depth);
    bool parseExpAffineSum(Id den, bool squared, Id& ec, Id& ct,
                           ExpBaseFactor& E);
    Id antiderParamExpRat(Id num, Id den, int depth);
    Id antiderParamExpShiftPow(Id f, int depth);
    Id antiderParamPolyInv(Id f);
    Id antiderParamTrigRat(Id f, int depth);
    void splitFactors443(Id e, int pol, std::vector<Id>& num,
                         std::vector<Id>& den);
    bool hasBad443(Id root);
    Id antiderParamMonoQuadPowRec(std::vector<Id> pc, int pdeg,
                                  int s, int k, Id A, Id B, Id C,
                                  Id base);
    Id antiderParamMonoQuadPow(Id f);
    Id antiderParamDerivSubst(Id f, int depth);
    Id antiderParamInvAffineSqrtQuad(Id f);
    Id antiderParamLnOverAffinePow(Id f, int depth);
    Id antiderParamOddSqrtQuad(Id f, int depth);
    // integrate_param_b module (split phase 2, round 523):
    // declarations here (nested struct Rat448 defined here),
    // inline definitions in integrate_param_b.hpp, included
    // after the class.
    Id antiderParamInvTrigSqrtRatio(Id f);
    Id antiderParamEvenQuartic(Id f);
    Id antiderParamHomogeneous(Id f, int depth);
    Id antiderParamDivCoeff(Id f, int depth);
    bool coeffZero448(Id e);
    bool groupedSums448(Id e, std::map<std::string, long double>& sums,
                        long double& scale);
    long double coeffAbsScale448(Id e);
    bool remainderZero448(Id rem, long double refScale);
    struct Rat448 {
        std::vector<Id> n, d;  // coefficients, low to high
        bool ok = false;
    };
    void trimRat448(std::vector<Id>& v);
    bool mulPoly448(const std::vector<Id>& a, const std::vector<Id>& b,
                    std::vector<Id>& out);
    bool addPoly448(const std::vector<Id>& a, const std::vector<Id>& b,
                    int sign, std::vector<Id>& out);
    bool readRat448(Id f, Rat448& out, int depth,
                    std::unordered_map<Id, Rat448>& memo);
    Id antiderParamRatNumDen(Id f, int depth);
    bool divLinear448(const std::vector<Id>& p, Id root,
                      std::vector<Id>& q);
    bool divQuad448(const std::vector<Id>& p, Id pp, Id qq,
                    std::vector<Id>& q);
    Id simplifyDummy448(Id dummy, Id cancelRoot, Id cancelP,
                        Id cancelQ);
    Id antiderParamSubstClose(Id dummy, Id uNode, int depth,
                              Id cancelRoot = NIL, Id cancelP = NIL,
                              Id cancelQ = NIL);
    bool hasSqrtX448(Id root);
    Id rewrite448(Id f, Id varNode,
                  const std::function<Id(Id)>& leaf, int depth,
                  std::unordered_map<Id, Id>& memo);
    Id antiderParamExpSubst(Id f, int depth);
    Id antiderParamSqrtRatio(Id f, int depth);
    Id antiderParamEulerSqrtQuad(Id f, int depth);
    Id substParams449(Id f, const std::unordered_map<Id, Id>& sub,
                      int depth, std::unordered_map<Id, Id>& memo);
    Id antiderParamLinearParams(Id f, int depth);
    Id antiderParamPart19(Id f, int depth);
    Id antiderParamLogDeriv(Id f);
    Id antiderParamBinomialHyp(Id f);
    Id antiderParamExpBinomialHyp(Id f);
    Id antiderParamQuadPowHyp(Id f);
    Id antiderParamTrigPowHyp(Id f);
    Id antiderParamAtanLinOverLin(Id f);
    Id antiderParamTrigBinomialHyp(Id f);
    Id antiderParamPalindromicQuartic(Id f);
    Id antiderParamLogPowGamma(Id f);
    Id antiderParamAtanBinomialRoot(Id f);
    Id antiderParamExpTrigHyp(Id f);
    Id antiderParam(Id f, int depth);
    Id antiderParamImpl(Id f, int depth);
    // transforms_pde module (split phase 2, round 519): declarations
    // here (nested structs defined here), inline definitions in
    // transforms_pde.hpp, included after the class.
    struct TrKern {
        long double cf = 1;
        int n = 0;              // integer power of x (0 when hasP)
        long double p = 0;      // non-integer power of x (hasP)
        bool hasP = false;
        long double a = 0;      // exp(a x) shift (Laplace)
        long double r = 1;      // r^n base (Z)
        bool hasR = false;
        bool negBase = false;   // (-c)^x seen: Z only
        int trig = 0;           // 0 none, 1 cos, 2 sin, 3 cosh, 4 sinh
        long double b = 0, phi = 0;
        int base = 0;           // 0 none, 5 ln(x), 6 exp(-decay|x|),
                                // 7 exp(-decay x^2), 8 1/(x^2+ratA^2)
        long double decay = 0, ratA = 0;
        int absN = 0;           // |x| factors (Laplace/Z: = x on domain)
    };
    static long double trFact(int n);
    bool trConst(Id f, long double& v);
    bool trAbsCoef(Id f, long double& coef);
    bool trFactor(Id f, std::vector<TrKern>& cur, int depth);
    bool trPolyDist(const std::vector<long double>& pc,
                    std::vector<TrKern>& cur);
    bool trTerms(Id f, long double sign, std::vector<TrKern>& out,
                 int depth = 0);
    Id trPolyShift(const std::vector<long double>& c, long double shift);
    Id trSum(std::vector<Id>& terms);
    Id trExpTerm(long double cf, int n, long double a);
    Id laplaceT(Id f);

    // Complex partial fractions of N/D (D nonconstant, deg N < deg D
    // <= 13): roots with multiplicity and coefficients c[k-1] for
    // c/(x-r)^k. Residual of the coefficient identity is verified.
    struct TrPF {
        std::complex<long double> r;
        std::vector<std::complex<long double>> c;
    };
    bool trPartialFrac(std::vector<long double> N, std::vector<long double> D,
                       std::vector<TrPF>& out);
    static bool trIsRealRoot(std::complex<long double> r);
    Id ilaplaceT(Id f);
    std::pair<Id, Id> fourierT(Id f, bool inverse);
    Id ztransT(Id f);
    Id iztransT(Id f);
    long double pdeEval(Id f, long double x);
    struct PdeQuad {
        Id f;
        long double k = 0;
        int trig = 1;  // 1 sin(kx), 2 cos(kx), 0 |f|, 3 f
        long long budget = 4000000;
        bool bad = false;
    };
    long double pdeIntegrand(PdeQuad& q, long double x);
    long double pdeGK(PdeQuad& q, long double a, long double b,
                      long double tol, int depth);
    bool pdeIntegral(Id f, long double L, int n, int trig,
                     long double tolInt, long double& out);
    bool pdeIntegralAB(Id f, long double a, long double b,
                       long double tolInt, long double& out);
    bool pdeScale(Id f, long double L, long double& S);
    bool pdeCoef(Id f, long double L, int n, int trig, long double tolCoef,
                 long double& coef);
    Id pdeLin(long double a, Id v, long double b);  // a*v + b
    Id pdeSeries(int kind, Id f, Id g, long double L, long double par,
                 long double u0, long double u1, int N);
    long double pdePoint(int kind, Id f, Id g, long double L, long double par,
                         long double u0, long double u1, long double x0,
                         long double y0, bool& ok);

};

#include "sym_core.hpp"  // inline definitions (split phase 2)
#include "ode_lin.hpp"
#include "poly_algebra.hpp"
#include "integrate_base.hpp"
#include "dsolve_sym.hpp"
#include "transforms_pde.hpp"
#include "groebner.hpp"
#include "factor_mv.hpp"
#include "integrate_families_a.hpp"
#include "integrate_families_b.hpp"
#include "integrate_families_c.hpp"
#include "integrate_dispatch.hpp"
#include "integrate_param_a.hpp"
#include "integrate_param_b.hpp"

}  // namespace
