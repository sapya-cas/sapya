// dsolve_sym.hpp -- inline definitions of struct Engine members declared
// in symbolic.hpp (split phase 2, round 513).
// simplifyTree, symbolic dsolve1/dsolve2, iterated integrals, integral().
// Included by symbolic.hpp after the class definition; not a standalone header.
inline bool Engine::structZero(Id i, int depth) const {
    if (depth > 64) return false;
    const Node nd = t[i];
    switch (nd.op) {
        case Op::Const: return nd.v == 0.0L;
        case Op::Mul: return structZero(nd.a, depth + 1) || structZero(nd.b, depth + 1);
        case Op::Div: return structZero(nd.a, depth + 1);
        case Op::Neg: return structZero(nd.a, depth + 1);
        case Op::Add: case Op::Sub:
            return structZero(nd.a, depth + 1) && structZero(nd.b, depth + 1);
        case Op::PowI: return nd.n > 0 && structZero(nd.a, depth + 1);
        default: return false;
    }
}
inline bool Engine::hasNonFiniteConst(Id i, std::unordered_map<Id, char>& seen) const {
    if (!seen.emplace(i, 1).second) return false;
    const Node nd = t[i];
    if (nd.op == Op::Const) return !std::isfinite(static_cast<double>(nd.v));
    if (nd.op == Op::Param || nd.op == Op::Var || nd.op == Op::VarY ||
        nd.op == Op::VarYp || nd.op == Op::VarZ || nd.op == Op::VarU) return false;
    if (hasNonFiniteConst(nd.a, seen)) return true;
    if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
        nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
        nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min ||
        nd.op == Op::CGammaInc || nd.op == Op::SCHyp2F1)
        return hasNonFiniteConst(nd.b, seen);
    if (nd.op == Op::Int || nd.op == Op::Pw)
        return hasNonFiniteConst(nd.b, seen) || hasNonFiniteConst(nd.c, seen);
    return false;
}
// Fully bound (no x, no unbound parameter, no free y/z) yet
// non-finite at the bound values: e.g. F(lo) with ln|Q(lo)| when
// Q(lo) = 0 at a bound c = 0, where the integrand itself is
// removable ((x^3+2x)/(x^2+x) at 0). The closed form would give
// inf-inf = NaN; integral() falls back to quadrature instead.
inline bool Engine::boundNonFinite(Id e) {
    return !t[e].hasX && !hasUnboundParam(e) && !hasFreeYZ(e) &&
           !std::isfinite(evalL(e));
}
// A bound parameter value that breaks a rule's condition shows up
// as an x-free denominator evaluating to 0 (exp(a*x)/a at a=0,
// x^(a+1)/(a+1) at a=-1, a^x/ln(a) at a=1): fall back then.
inline bool Engine::hasZeroBoundDenom(Id i, std::unordered_map<Id, char>& seen) {
    if (!seen.emplace(i, 1).second) return false;
    const Node nd = t[i];
    if (nd.op == Op::Div && !t[nd.b].hasX && hasParam(nd.b) &&
        !hasUnboundParam(nd.b) && evalL(nd.b) == 0.0L)
        return true;
    if (nd.op == Op::Const || nd.op == Op::Param || nd.op == Op::Var ||
        nd.op == Op::VarY || nd.op == Op::VarYp || nd.op == Op::VarZ ||
        nd.op == Op::VarU) return false;
    if (hasZeroBoundDenom(nd.a, seen)) return true;
    if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
        nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
        nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min ||
        nd.op == Op::CGammaInc || nd.op == Op::SCHyp2F1)
        return hasZeroBoundDenom(nd.b, seen);
    if (nd.op == Op::Int || nd.op == Op::Pw)
        return hasZeroBoundDenom(nd.b, seen) || hasZeroBoundDenom(nd.c, seen);
    return false;
}

// Round 557 (grade-A hunt, dispatch frozen by Cat 15/12/2026):
// lean final forms. Antiderivatives assembled from partial
// fractions / product-to-sum expansions carry exact cancelling
// pairs (+c*F - c*F), duplicated terms (-x/8 - x/8), nested
// constant factors (0.25*(exp(2x)/2)) and residue coefficients
// (~1e-17*ln(...), from roots that are exactly symmetric in exact
// arithmetic). leanSum flattens a sum (distributing a constant
// factor over a parenthesised sum), extracts each term's numeric
// coefficient, groups structurally identical rests, and rebuilds
// only when the node count does not grow -- so a form can never
// get fatter (the anti-A->B guard). Exact identities, except the
// residue drop: a grouped coefficient with |c| <= 1e-13 and
// |c| <= 1e-12 * (largest coefficient in the same sum) is dropped
// when other terms remain; a uniformly tiny sum (integrand scaled
// by 1e-17) keeps every term by the relative test. Domain/branch:
// unchanged wherever the original form is defined; dropping a
// residue term can only remove a removable singularity of that
// term itself. leanTree applies this to every additive node in a
// final result (including inside ln/atan/... arguments, where
// residues like ln(x^2 + 1e-49*x + 1) live), but never enters
// Floor/Max/Min/Pw/Int or the special-kernel nodes, whose
// arguments are not plain sums to rewrite.
inline bool Engine::sameLean(Id a, Id b, int depth) const {
    if (a == b) return true;
    if (depth > 96) return false;
    const Node na = t[a], nb = t[b];
    if (na.op != nb.op || na.n != nb.n || na.v != nb.v) return false;
    switch (na.op) {
        case Op::Const: case Op::Var: case Op::VarY: case Op::VarYp:
        case Op::VarZ: case Op::VarU: case Op::Param:
            return true;
        case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
        case Op::Pow: case Op::Hypot: case Op::Atan2: case Op::Max:
        case Op::Min: case Op::Hyp2F1: case Op::CDilog:
        case Op::AppellF1: case Op::CGammaInc: case Op::SCHyp2F1:
            return sameLean(na.a, nb.a, depth + 1) &&
                   sameLean(na.b, nb.b, depth + 1);
        case Op::Int: case Op::Pw:
            return sameLean(na.a, nb.a, depth + 1) &&
                   sameLean(na.b, nb.b, depth + 1) &&
                   sameLean(na.c, nb.c, depth + 1);
        default:
            return sameLean(na.a, nb.a, depth + 1);
    }
}
inline Id Engine::leanSum(Id root, bool pairs) {
    // Node count of the printed tree (shared subtrees counted per
    // use, as they print), capped.
    auto countNodes = [&](Id r) {
        long long cnt = 0;
        std::vector<Id> st{r};
        while (!st.empty() && cnt < 200000) {
            const Id i = st.back(); st.pop_back();
            ++cnt;
            const Node nd = t[i];
            switch (nd.op) {
                case Op::Const: case Op::Var: case Op::VarY:
                case Op::VarYp: case Op::VarZ: case Op::VarU:
                case Op::Param:
                    break;
                case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
                case Op::Pow: case Op::Hypot: case Op::Atan2:
                case Op::Max: case Op::Min: case Op::Hyp2F1:
                case Op::CDilog: case Op::AppellF1: case Op::CGammaInc:
                case Op::SCHyp2F1:
                    st.push_back(nd.a); st.push_back(nd.b); break;
                case Op::Int: case Op::Pw:
                    st.push_back(nd.a); st.push_back(nd.b);
                    st.push_back(nd.c); break;
                default:
                    st.push_back(nd.a); break;
            }
        }
        return cnt;
    };
    // Split a term into numeric coefficient x rest (rest == NIL
    // for a pure constant). Only Const factors move; parameters
    // stay inside the rest, so symbolic forms are untouched.
    std::function<std::pair<long double, Id>(Id, int)> extract =
        [&](Id i, int depth) -> std::pair<long double, Id> {
        const Node nd = t[i];
        if (depth > 32) return {1.0L, i};
        switch (nd.op) {
            case Op::Const: return {nd.v, NIL};
            case Op::Neg: {
                auto e = extract(nd.a, depth + 1);
                return {-e.first, e.second};
            }
            case Op::Mul: {
                auto ea = extract(nd.a, depth + 1);
                auto eb = extract(nd.b, depth + 1);
                if (ea.second == NIL && eb.second == NIL)
                    return {ea.first * eb.first, NIL};
                if (ea.second == NIL) return {ea.first * eb.first, eb.second};
                if (eb.second == NIL) return {ea.first * eb.first, ea.second};
                if (ea.first == 1.0L && eb.first == 1.0L) return {1.0L, i};
                return {ea.first * eb.first, mul(ea.second, eb.second)};
            }
            case Op::Div: {
                if (t[nd.b].op == Op::Const && t[nd.b].v != 0.0L) {
                    auto ea = extract(nd.a, depth + 1);
                    return {ea.first / t[nd.b].v, ea.second};
                }
                auto ea = extract(nd.a, depth + 1);
                if (ea.second == NIL || ea.first == 1.0L) return {1.0L, i};
                return {ea.first, dv(ea.second, nd.b)};
            }
            case Op::PowI: {
                auto eb = extract(nd.a, depth + 1);
                if (eb.first == 1.0L) return {1.0L, i};
                long double c = 1.0L;
                const int m = nd.n < 0 ? -nd.n : nd.n;
                for (int j = 0; j < m; ++j) c *= eb.first;
                if (nd.n < 0) c = 1.0L / c;
                if (eb.second == NIL) return {c, NIL};
                return {c, ipw(eb.second, nd.n)};
            }
            default: return {1.0L, i};
        }
    };
    std::vector<std::pair<long double, Id>> terms;
    std::function<void(Id, long double, int)> flatten =
        [&](Id i, long double scale, int depth) {
        const Node nd = t[i];
        if (depth <= 64) {
            if (nd.op == Op::Add) {
                flatten(nd.a, scale, depth + 1);
                flatten(nd.b, scale, depth + 1);
                return;
            }
            if (nd.op == Op::Sub) {
                flatten(nd.a, scale, depth + 1);
                flatten(nd.b, -scale, depth + 1);
                return;
            }
            if (nd.op == Op::Neg &&
                (t[nd.a].op == Op::Add || t[nd.a].op == Op::Sub)) {
                flatten(nd.a, -scale, depth + 1);
                return;
            }
            if (nd.op == Op::Mul) {
                const Id ca = t[nd.a].op == Op::Const ? nd.a : NIL;
                const Id cb = t[nd.b].op == Op::Const ? nd.b : NIL;
                const Id other = ca != NIL ? nd.b : nd.a;
                if ((ca != NIL || cb != NIL) &&
                    (t[other].op == Op::Add || t[other].op == Op::Sub ||
                     t[other].op == Op::Neg)) {
                    flatten(other, scale * t[ca != NIL ? ca : cb].v,
                            depth + 1);
                    return;
                }
            }
            if (nd.op == Op::Div && t[nd.b].op == Op::Const &&
                t[nd.b].v != 0.0L &&
                (t[nd.a].op == Op::Add || t[nd.a].op == Op::Sub ||
                 t[nd.a].op == Op::Neg)) {
                flatten(nd.a, scale / t[nd.b].v, depth + 1);
                return;
            }
        }
        auto e = extract(i, 0);
        terms.emplace_back(scale * e.first, e.second);
    };
    flatten(root, 1.0L, 0);
    std::vector<std::pair<long double, Id>> groups;
    for (const auto& tm : terms) {
        bool found = false;
        for (auto& g : groups) {
            if ((g.second == NIL && tm.second == NIL) ||
                (g.second != NIL && tm.second != NIL &&
                 sameLean(g.second, tm.second))) {
                g.first += tm.first;
                found = true;
                break;
            }
        }
        if (!found) groups.push_back(tm);
    }
    long double maxAbs = 0.0L;
    for (const auto& g : groups)
        maxAbs = std::max(maxAbs, std::fabs(g.first));
    std::vector<std::pair<long double, Id>> kept;
    for (const auto& g : groups) {
        if (g.first == 0.0L) continue;
        if (groups.size() > 1 && std::fabs(g.first) <= 1e-13L &&
            std::fabs(g.first) <= 1e-12L * maxAbs)
            continue;  // residue coefficient (see header comment)
        long double c = g.first;
        Id rest = g.second;
        // Round 559: fold a constant numerator left inside the
        // rest into the coefficient (2*(-0.5/tan(u)) -> -(1/tan(u))
        // instead of printing both constants).
        if (rest != NIL && t[rest].op == Op::Neg &&
            t[t[rest].a].op == Op::Div) {
            c = -c;
            rest = t[rest].a;
        }
        if (rest != NIL && t[rest].op == Op::Div &&
            t[t[rest].a].op == Op::Const) {
            c *= t[t[rest].a].v;
            rest = dv(cst(1.0L), t[rest].b);
        }
        const long double k = std::round(c);
        if (k != 0.0L && std::fabs(c - k) <= 1e-12L * std::max(1.0L, std::fabs(c)))
            c = k;  // residue off an exact integer coefficient
        kept.emplace_back(c, rest);
    }

    // Round 560 (grade-A hunt part 3): exact log/branch pair folds,
    // second lean pass only (pairs=true; see leanTree wrapper).
    // (a) c*ln|a| +- c*ln|b| -> c*ln|a*b| resp. c*ln|a/b| (plain
    // ln likewise; a mixed pair lands in ln|.|, valid since the
    // plain side is positive wherever it is defined). Coefficients
    // must match to 1e-12 absolute: partial-fraction roots that are
    // exactly symmetric in exact arithmetic print coefficients
    // differing in the last digits, and merging at that tolerance
    // moves F by at most ~1e-12*|ln term|.
    // (b) ca*atan(tan(u)) + ca*pi*floor((u+pi/2)/pi) -> ca*u for
    // u affine in x: atan(tan(u)) = u - pi*floor((u+pi/2)/pi)
    // wherever tan(u) is defined, so the pair is exactly ca*u and
    // the fold only fills the removable poles of tan (the
    // continuous value the branch correction was built to give).
    // The floor argument is matched as an affine form, so both
    // floor((x+pi/2)/pi) (u=x) and floor((x+pi)/(2*pi)) (u=x/2)
    // spellings are recognised. Parameters never match (affine
    // extraction is numeric-only), keeping symbolic forms intact.
    {
        auto lnArg = [&](Id rest, Id& arg, bool& hasAbs) -> bool {
            if (rest == NIL || t[rest].op != Op::Ln) return false;
            arg = t[rest].a;
            hasAbs = t[arg].op == Op::Abs;
            if (hasAbs) arg = t[arg].a;
            return true;
        };
        std::function<bool(Id, long double&, long double&, int)> affine =
            [&](Id i, long double& p, long double& q, int depth) -> bool {
            if (depth > 16) return false;
            const Node nd = t[i];
            long double p1, q1, p2, q2;
            switch (nd.op) {
                case Op::Const: p = 0.0L; q = nd.v; return true;
                case Op::Var: p = 1.0L; q = 0.0L; return true;
                case Op::Neg:
                    if (!affine(nd.a, p, q, depth + 1)) return false;
                    p = -p; q = -q; return true;
                case Op::Add: case Op::Sub:
                    if (!affine(nd.a, p1, q1, depth + 1) ||
                        !affine(nd.b, p2, q2, depth + 1)) return false;
                    if (nd.op == Op::Sub) { p2 = -p2; q2 = -q2; }
                    p = p1 + p2; q = q1 + q2; return true;
                case Op::Mul:
                    if (t[nd.a].op == Op::Const &&
                        affine(nd.b, p, q, depth + 1)) {
                        p *= t[nd.a].v; q *= t[nd.a].v; return true;
                    }
                    if (t[nd.b].op == Op::Const &&
                        affine(nd.a, p, q, depth + 1)) {
                        p *= t[nd.b].v; q *= t[nd.b].v; return true;
                    }
                    return false;
                case Op::Div:
                    if (t[nd.b].op == Op::Const && t[nd.b].v != 0.0L &&
                        affine(nd.a, p, q, depth + 1)) {
                        p /= t[nd.b].v; q /= t[nd.b].v; return true;
                    }
                    return false;
                default: return false;
            }
        };
        const long double PI = std::acos(-1.0L);
        bool merged = pairs;
        while (merged) {
            merged = false;
            for (std::size_t i = 0; i < kept.size() && !merged; ++i) {
                for (std::size_t j = i + 1; j < kept.size() && !merged; ++j) {
                    const long double ci = kept[i].first, cj = kept[j].first;
                    Id ai, aj; bool abi, abj;
                    if (lnArg(kept[i].second, ai, abi) &&
                        lnArg(kept[j].second, aj, abj)) {
                        const bool same = std::fabs(ci - cj) <= 1e-12L;
                        const bool opp = std::fabs(ci + cj) <= 1e-12L;
                        if (!same && !opp) continue;
                        Id arg = same ? mul(ai, aj) : dv(ai, aj);
                        if (abi || abj) arg = mk(Op::Abs, arg);
                        kept[i] = {ci, mk(Op::Ln, arg)};
                        kept.erase(kept.begin() + j);
                        merged = true;
                        break;
                    }
                    // atan(tan(u)) + floor branch pair, either order.
                    for (int swap = 0; swap < 2 && !merged; ++swap) {
                        const std::size_t ia = swap ? j : i;
                        const std::size_t jf = swap ? i : j;
                        const Id ra = kept[ia].second, rf = kept[jf].second;
                        if (ra == NIL || rf == NIL) continue;
                        if (t[ra].op != Op::Atan ||
                            t[t[ra].a].op != Op::Tan ||
                            t[rf].op != Op::Floor) continue;
                        const long double ca = kept[ia].first;
                        const long double cf = kept[jf].first;
                        if (std::fabs(cf - ca * PI) >
                            1e-12L * std::max(1.0L, std::fabs(cf)))
                            continue;
                        const Id u = t[t[ra].a].a;
                        long double pu, qu, pf, qf;
                        if (!affine(u, pu, qu, 0) || pu == 0.0L ||
                            !affine(t[rf].a, pf, qf, 0)) continue;
                        if (std::fabs(pf - pu / PI) >
                                1e-12L * std::max(1.0L, std::fabs(pf)) ||
                            std::fabs(qf - (qu + PI / 2.0L) / PI) >
                                1e-12L * std::max(1.0L, std::fabs(qf)))
                            continue;
                        auto e = extract(u, 0);
                        kept[ia] = {ca * e.first, e.second};
                        kept.erase(kept.begin() + jf);
                        merged = true;
                    }
                }
            }
        }
    }

    if (kept.empty()) return cst(0.0L);
    auto build = [&](long double c, Id rest) {
        if (rest == NIL) return cst(c);
        if (c == 1.0L) return rest;
        if (c == -1.0L) return ng(rest);
        // c*(1/den) prints as c/den (round 559).
        if (t[rest].op == Op::Div && t[t[rest].a].op == Op::Const &&
            t[t[rest].a].v == 1.0L)
            return dv(cst(c), t[rest].b);
        return mul(cst(c), rest);
    };
    Id r = build(kept[0].first, kept[0].second);
    for (std::size_t j = 1; j < kept.size(); ++j) {
        const long double c = kept[j].first;
        r = c < 0.0L ? sub(r, build(-c, kept[j].second))
                     : add(r, build(c, kept[j].second));
    }
    return countNodes(r) <= countNodes(root) ? r : root;
}
// Two passes (round 560): pass 1 (pairs=false) is the 557-559
// lean -- group identical rests, cancel pairs, drop residues --
// and pass 2 (pairs=true) adds the ln/atan pair folds of
// leanSum on the already-grouped form. Combining in a single
// pass let a sub-sum ln-merge a pair whose terms would have
// cancelled against siblings in the parent sum (264*ln|x+3| -
// 263*ln|x+4| fattened to -16/+17/+280*ln|(x+3)/(x+4)|, and a
// cancelling pair in #311 left an orphan ln(X/X)); after pass 1
// identical rests are already merged across the whole chain, so
// pass 2 has nothing left to steal.
inline Id Engine::leanTree(Id i, std::unordered_map<Id, Id>& memo,
                           bool pairs) {
    if (auto it = memo.find(i); it != memo.end()) return it->second;
    if (dsolveWorkLeft >= 0 && --dsolveWorkLeft < 0) {
        dsolveBudgetHit = true;  // round 638 work budget spent
        memo[i] = i;
        return i;
    }
    const Node nd = t[i];
    Id r = i;
    // Round 561 (grade-A hunt part 4): exact power/inverse folds.
    // A factor read as base^exp with a real exponent: Pow with a
    // constant exponent, PowI, Sqrt (= ^1/2), or a plain factor
    // (= ^1). Products/quotients of the same base fold to one
    // power when at least one exponent is non-integer (integer
    // pairs were folded in round 559): a non-integer power is
    // real only for base >= 0, where u^a*u^b = u^(a+b) exactly;
    // the folded form may extend past base < 0 (like the atan
    // branch fill of round 560), never changes a value where the
    // original is defined.
    auto isIntVal = [](long double v) {
        return std::fabs(v - std::round(v)) <= 1e-12L;
    };
    auto powParts = [&](Id f, Id& base, long double& e, bool& frac) {
        const Node fn = t[f];
        if (fn.op == Op::Const) return false;
        if (fn.op == Op::Pow && t[fn.b].op == Op::Const) {
            base = fn.a; e = t[fn.b].v; frac = !isIntVal(e);
        } else if (fn.op == Op::PowI) {
            base = fn.a; e = fn.n; frac = false;
        } else if (fn.op == Op::Sqrt) {
            base = fn.a; e = 0.5L; frac = true;
        } else {
            base = f; e = 1.0L; frac = false;
        }
        return true;
    };
    std::function<Id(Id, long double)> makePow =
        [&](Id base, long double e) -> Id {
        if (e == 0.0L) return cst(1.0L);
        if (e == 1.0L) return base;
        if (e == 0.5L) return mk(Op::Sqrt, base);
        if (isIntVal(e) && std::fabs(e) <= 10000.0L)
            return ipw(base, static_cast<int>(std::round(e)));
        return pw(base, cst(e));
    };
    // Expanded perfect power: a polynomial in one atom with
    // numeric coefficients that is c*(atom+b)^n expanded
    // (partial fractions print (x-1)^11 as 12 terms). Verified
    // coefficient by coefficient against the binomial expansion
    // (1e-9 relative to the largest coefficient); parameters in
    // a coefficient make the parse fail, so symbolic forms are
    // untouched. Exact algebra, domain unchanged.
    std::function<Id(Id)> tryPolyPower = [&](Id root) -> Id {
        std::vector<std::pair<long double, Id>> flat;
        std::function<bool(Id, long double, int)> fl =
            [&](Id f, long double s, int depth) -> bool {
            if (depth > 64) return false;
            const Node fn = t[f];
            if (fn.op == Op::Add)
                return fl(fn.a, s, depth + 1) && fl(fn.b, s, depth + 1);
            if (fn.op == Op::Sub)
                return fl(fn.a, s, depth + 1) && fl(fn.b, -s, depth + 1);
            if (fn.op == Op::Neg) return fl(fn.a, -s, depth + 1);
            flat.emplace_back(s, f);
            return true;
        };
        if (!fl(root, 1.0L, 0) || flat.size() < 3) return NIL;
        Id atom = NIL;
        std::map<int, long double> coeff;
        for (const auto& [sign, term] : flat) {
            long double c = sign;
            Id f = term;
            int exp = -1;
            for (int guard = 0; guard < 8 && exp < 0; ++guard) {
                const Node fn = t[f];
                if (fn.op == Op::Const) {
                    c *= fn.v; exp = 0;
                } else if (fn.op == Op::Neg) {
                    c = -c; f = fn.a;
                } else if (fn.op == Op::Mul &&
                           t[fn.a].op == Op::Const) {
                    c *= t[fn.a].v; f = fn.b;
                } else if (fn.op == Op::Mul &&
                           t[fn.b].op == Op::Const) {
                    c *= t[fn.b].v; f = fn.a;
                } else if (fn.op == Op::Div &&
                           t[fn.b].op == Op::Const && t[fn.b].v != 0.0L) {
                    c /= t[fn.b].v; f = fn.a;
                } else if (fn.op == Op::PowI && fn.n >= 0) {
                    if (atom == NIL) atom = fn.a;
                    if (!sameLean(atom, fn.a)) return NIL;
                    exp = fn.n;
                } else if (fn.op == Op::Add || fn.op == Op::Sub ||
                           fn.op == Op::Mul || fn.op == Op::Div) {
                    return NIL;
                } else {
                    if (atom == NIL) atom = f;
                    if (!sameLean(atom, f)) return NIL;
                    exp = 1;
                }
            }
            if (exp < 0) return NIL;
            coeff[exp] += c;
        }
        if (atom == NIL || coeff.empty()) return NIL;
        const int n = coeff.rbegin()->first;
        if (n < 2 || static_cast<int>(coeff.size()) != n + 1) return NIL;
        long double maxAbs = 0.0L;
        for (const auto& [k, c] : coeff)
            maxAbs = std::max(maxAbs, std::fabs(c));
        const long double cn = coeff[n];
        if (cn == 0.0L || coeff[0] == 0.0L) return NIL;
        long double b = coeff[n - 1] / (n * cn);
        if (b == 0.0L) return NIL;
        long double binom = 1.0L;  // C(n,k), k ascending
        for (int k = 0; k <= n; ++k) {
            if (k > 0) binom = binom * (n - k + 1) / k;
            long double bp = 1.0L;
            for (int j = 0; j < n - k; ++j) bp *= b;
            const long double pred = cn * binom * bp;
            if (std::fabs(coeff[k] - pred) > 1e-9L * maxAbs)
                return NIL;
        }
        const long double bk = std::round(b);
        if (std::fabs(b - bk) <= 1e-12L) b = bk;
        const Id base = b > 0.0L ? add(atom, cst(b)) : sub(atom, cst(-b));
        const Id p = ipw(base, n);
        const long double ck = std::round(cn);
        const long double c = std::fabs(cn - ck) <= 1e-12L ? ck : cn;
        if (c == 1.0L) return p;
        if (c == -1.0L) return ng(p);
        return mul(cst(c), p);
    };
    switch (nd.op) {
        case Op::Add: {
            r = leanSum(add(leanTree(nd.a, memo, pairs),
                            leanTree(nd.b, memo, pairs)), pairs);
            if (const Id p = tryPolyPower(r); p != NIL) r = p;
            break;
        }
        case Op::Sub: {
            r = leanSum(sub(leanTree(nd.a, memo, pairs),
                            leanTree(nd.b, memo, pairs)), pairs);
            if (const Id p = tryPolyPower(r); p != NIL) r = p;
            break;
        }
        case Op::Neg: {
            const Id a = leanTree(nd.a, memo, pairs);
            r = t[a].op == Op::Neg ? t[a].a
                : t[a].op == Op::Const ? cst(-t[a].v) : ng(a);
            break;
        }
        case Op::Mul: {
            const Id a = leanTree(nd.a, memo, pairs);
            const Id b = leanTree(nd.b, memo, pairs);
            // Round 559 (grade-A hunt part 2): exact factor folds
            // that only shrink the printed form. u*(+-1/v) and
            // u*(-(1/v)) become +-(u/v) (asin(x)*--(1/sqrt(...))
            // was the visible wart); u*u and u^n*u^m become a
            // single integer power ((exp(x)^2+1) cubed printed as
            // three factors). Integer exponents only, so domain
            // and branch are unchanged wherever the original is
            // defined (a negative exponent still excludes u = 0).
            // Sign of a +-1 numerator, Const or Neg(Const 1)
            // (both print as 1 / -1); 0 when not a unit numerator.
            auto unitSign = [&](Id i) -> int {
                if (t[i].op == Op::Const && t[i].v == 1.0L) return 1;
                if (t[i].op == Op::Const && t[i].v == -1.0L) return -1;
                if (t[i].op == Op::Neg && t[t[i].a].op == Op::Const &&
                    t[t[i].a].v == 1.0L)
                    return -1;
                return 0;
            };
            auto recip = [&](Id f, Id other) -> Id {
                if (t[f].op == Op::Div) {
                    if (const int s = unitSign(t[f].a)) {
                        const Id q = dv(other, t[f].b);
                        return s < 0 ? ng(q) : q;
                    }
                }
                if (t[f].op == Op::Neg && t[t[f].a].op == Op::Div) {
                    if (const int s = unitSign(t[t[f].a].a)) {
                        const Id q = dv(other, t[t[f].a].b);
                        return s < 0 ? q : ng(q);
                    }
                }
                return NIL;
            };
            Id baseA, baseB;
            long double expA, expB;
            bool fracA, fracB;
            const bool powFold =
                powParts(a, baseA, expA, fracA) &&
                powParts(b, baseB, expB, fracB) && (fracA || fracB) &&
                sameLean(baseA, baseB);
            if (const Id q = recip(b, a); q != NIL)
                r = q;
            else if (const Id q = recip(a, b); q != NIL)
                r = q;
            else if (powFold)
                r = makePow(baseA, expA + expB);  // round 561
            else if (t[a].op != Op::Const && sameLean(a, b))
                r = ipw(a, 2);
            else if (t[a].op == Op::PowI && sameLean(t[a].a, b))
                r = ipw(b, t[a].n + 1);
            else if (t[b].op == Op::PowI && sameLean(t[b].a, a))
                r = ipw(a, t[b].n + 1);
            else if (t[a].op == Op::PowI && t[b].op == Op::PowI &&
                     sameLean(t[a].a, t[b].a))
                r = ipw(t[a].a, t[a].n + t[b].n);
            else if (t[a].op == Op::Const && t[a].v == -1.0L &&
                     t[b].op != Op::Const)
                r = ng(b);
            else if (t[b].op == Op::Const && t[b].v == -1.0L &&
                     t[a].op != Op::Const)
                r = ng(a);
            else
                r = leanSum(mul(a, b), pairs);
            break;
        }
        case Op::Div: {
            const Id a = leanTree(nd.a, memo, pairs);
            const Id b = leanTree(nd.b, memo, pairs);
            // a/(1/v) = a*v (round 559, same exact-fold family).
            Id baseA, baseB;
            long double expA, expB;
            bool fracA, fracB;
            if (t[b].op == Op::Div && t[t[b].a].op == Op::Const &&
                t[t[b].a].v == 1.0L)
                r = leanSum(mul(a, t[b].b), pairs);
            else if (powParts(a, baseA, expA, fracA) &&
                     powParts(b, baseB, expB, fracB) &&
                     (fracA || fracB) && sameLean(baseA, baseB))
                r = makePow(baseA, expA - expB);  // round 561
            else
                r = leanSum(dv(a, b), pairs);
            break;
        }
        case Op::PowI: {
            const Id a = leanTree(nd.a, memo, pairs);
            // (u^m)^n = u^(m*n), integer exponents (round 559):
            // (x^2)^2 printed twice per ln term becomes x^4.
            // Round 561: (u^a)^n = u^(a*n) for constant a (the
            // (R^0.2)^3 of a fractional-power substitution), and
            // sqrt(u)^n = u^(n/2), cbrt(u)^(3k) = u^k.
            if (t[a].op == Op::PowI &&
                std::abs(static_cast<long long>(t[a].n) * nd.n) <= 10000)
                r = ipw(t[a].a, t[a].n * nd.n);
            else if (t[a].op == Op::Pow &&
                     t[t[a].b].op == Op::Const)
                r = makePow(t[a].a, t[t[a].b].v * nd.n);
            else if (t[a].op == Op::Sqrt)
                r = makePow(t[a].a, 0.5L * nd.n);
            else if (t[a].op == Op::Cbrt && nd.n % 3 == 0)
                r = ipw(t[a].a, nd.n / 3);
            else
                r = ipw(a, nd.n);
            break;
        }
        case Op::Pow: {
            const Id a = leanTree(nd.a, memo, pairs);
            const Id b = leanTree(nd.b, memo, pairs);
            // Round 561: (u^a)^b = u^(a*b) when a is non-integer
            // (then u >= 0 wherever the inner power is real) or
            // b is an integer; sqrt(u)^b = u^(b/2). The guard
            // excludes (u^2)^(1/2) = |u|, handled under Sqrt.
            if (t[b].op == Op::Const && t[a].op == Op::Pow &&
                t[t[a].b].op == Op::Const &&
                (!isIntVal(t[t[a].b].v) || isIntVal(t[b].v)))
                r = makePow(t[a].a, t[t[a].b].v * t[b].v);
            else if (t[b].op == Op::Const && t[a].op == Op::Sqrt)
                r = makePow(t[a].a, 0.5L * t[b].v);
            else
                r = pw(a, b);
            break;
        }
        case Op::Hypot: case Op::Atan2:
            r = mk(nd.op, leanTree(nd.a, memo, pairs),
                   leanTree(nd.b, memo, pairs));
            break;
        case Op::Ln: {
            // Round 560: ln(exp(u)) = u and (via Abs below)
            // ln(abs(exp(u))) = u, exact on the whole real line
            // (exp(u) > 0); the e^x/(cosh+sinh) form printed the
            // unfolded ln(abs(exp(x))).
            const Id a = leanTree(nd.a, memo, pairs);
            r = t[a].op == Op::Exp ? t[a].a : mk(Op::Ln, a);
            break;
        }
        case Op::Abs: {
            const Id a = leanTree(nd.a, memo, pairs);
            r = t[a].op == Op::Exp ? a : mk(Op::Abs, a);
            break;
        }
        case Op::Sin: case Op::Cos: case Op::Tan: case Op::Exp:
        case Op::Sqrt: case Op::Atan:
        case Op::Sinh: case Op::Cosh: case Op::Tanh: case Op::Asin:
        case Op::Acos: case Op::Erf: case Op::Cbrt: case Op::Erfi:
        case Op::Ei: case Op::Li: case Op::Si: case Op::Ci:
        case Op::Dilog: case Op::Clausen: case Op::FresnelC:
        case Op::FresnelS: case Op::Asinh: case Op::Acosh:
        case Op::Atanh: case Op::Log1p: case Op::Expm1: {
            const Id a = leanTree(nd.a, memo, pairs);
            // Round 561: inverse compositions that are the
            // identity on the whole domain of the inner function
            // (sin(asin u) = u, exp(ln u) = u, asinh(sinh u) = u;
            // not asin(sin u) or acosh(cosh u) = |u|, whose
            // branch folds would change values). Also
            // sqrt(u^(2k)) = |u|^k, sqrt(u^a) = u^(a/2) for a > 0
            // non-integer or odd integer (sqrt(u^3) is real only
            // for u >= 0), and cbrt(u^(3k)) = u^k.
            const Op inner = t[a].op;
            const bool inverse =
                (nd.op == Op::Sin && inner == Op::Asin) ||
                (nd.op == Op::Cos && inner == Op::Acos) ||
                (nd.op == Op::Tan && inner == Op::Atan) ||
                (nd.op == Op::Sinh && inner == Op::Asinh) ||
                (nd.op == Op::Cosh && inner == Op::Acosh) ||
                (nd.op == Op::Tanh && inner == Op::Atanh) ||
                (nd.op == Op::Asinh && inner == Op::Sinh) ||
                (nd.op == Op::Atanh && inner == Op::Tanh) ||
                (nd.op == Op::Exp && inner == Op::Ln);
            if (inverse)
                r = t[a].a;
            else if (nd.op == Op::Sqrt && inner == Op::PowI &&
                     t[a].n % 2 == 0)
                r = makePow(mk(Op::Abs, t[a].a), t[a].n / 2.0L);
            else if (nd.op == Op::Sqrt && inner == Op::Pow &&
                     t[t[a].b].op == Op::Const && t[t[a].b].v > 0.0L &&
                     (!isIntVal(t[t[a].b].v) ||
                      static_cast<long long>(std::round(t[t[a].b].v)) % 2 != 0))
                r = makePow(t[a].a, t[t[a].b].v / 2.0L);
            else if (nd.op == Op::Cbrt && inner == Op::PowI &&
                     t[a].n % 3 == 0)
                r = ipw(t[a].a, t[a].n / 3);
            else
                r = mk(nd.op, a);
            break;
        }
        default:
            r = i;  // leaves, Floor/Max/Min/Pw/Int, special kernels
            break;
    }
    memo[i] = r;
    return r;
}
inline Id Engine::leanTree(Id i) {
    if (dsolveBudgetHit) return i;  // round 638 budget cut
    std::unordered_map<Id, Id> memo1;
    const Id once = leanTree(i, memo1, false);
    std::unordered_map<Id, Id> memo2;
    return leanTree(once, memo2, true);
}

// Structural cleanup of a parameter-path result: rebuild through
// the folding constructors so substituted limits read cleanly
// (exp(a*0)/a -> 1/a, a*0+b -> b, -cos(b)/a subtracted -> +cos(b)/a,
// 0.5*b^2 -> b^2/2). Exact identities only; memoized for shared
// subtrees. Only used on antiderParam() results, never on the
// numeric antider() path.
inline Id Engine::simplifyTree(Id i, std::unordered_map<Id, Id>& memo) {
    if (auto it = memo.find(i); it != memo.end()) return it->second;
    if (dsolveWorkLeft >= 0 && --dsolveWorkLeft < 0) {
        dsolveBudgetHit = true;  // round 638 work budget spent
        memo[i] = i;
        return i;
    }
    const Node nd = t[i];
    Id r;
    switch (nd.op) {
        case Op::Const: case Op::Var: case Op::VarY: case Op::VarYp:
        case Op::VarZ: case Op::VarU: case Op::Param:
            r = i; break;
        case Op::Neg: {
            const Id a = simplifyTree(nd.a, memo);
            r = t[a].op == Op::Neg ? t[a].a : ng(a);
            break;
        }
        case Op::Add: {
            const Id a = simplifyTree(nd.a, memo), b = simplifyTree(nd.b, memo);
            if (t[b].op == Op::Neg) r = sub(a, t[b].a);
            else if (t[a].op == Op::Neg) r = sub(b, t[a].a);
            else r = add(a, b);
            break;
        }
        case Op::Sub: {
            const Id a = simplifyTree(nd.a, memo), b = simplifyTree(nd.b, memo);
            r = t[b].op == Op::Neg ? add(a, t[b].a) : sub(a, b);
            break;
        }
        case Op::Mul: {
            const Id a = simplifyTree(nd.a, memo), b = simplifyTree(nd.b, memo);
            if (t[a].op == Op::Const && t[a].v != 0.0L) {
                const long double inv = 1.0L / t[a].v;
                if (inv == std::floor(inv) && std::fabs(inv) > 1.0L && std::fabs(inv) <= 1e6L) {
                    r = dv(b, cst(inv));
                    break;
                }
                if (t[a].v == -1.0L) { r = ng(b); break; }
            }
            if (t[b].op == Op::Const && t[b].v == -1.0L) { r = ng(a); break; }
            // 4*(a*b) -> 4*a*b (reassociate constant into product)
            if (t[a].op == Op::Const && t[b].op == Op::Mul && t[t[b].a].op != Op::Const) {
                r = simplifyTree(mul(mul(a, t[b].a), t[b].b), memo);
                break;
            }
            // a*4 -> 4*a (constant first, part 4 Cramer forms)
            if (t[b].op == Op::Const && t[a].op != Op::Const && t[a].op != Op::Mul &&
                t[a].op != Op::Div && t[a].op != Op::Add && t[a].op != Op::Sub) {
                r = simplifyTree(mul(b, a), memo);
                break;
            }
            // (2*x)*(2*y) -> 4*x*y and a*(2*y) -> 2*a*y (partial
            // derivatives, multivariable part 1): pull constant
            // factors out of both sides / the right side. The
            // reassociation above then canonicalises const-first;
            // (2*x)*y is already canonical and is left alone, so
            // this cannot loop.
            if (t[a].op == Op::Mul && t[t[a].a].op == Op::Const &&
                t[b].op == Op::Mul && t[t[b].a].op == Op::Const) {
                r = simplifyTree(mul(cst(t[t[a].a].v * t[t[b].a].v),
                                     mul(t[a].b, t[b].b)), memo);
                break;
            }
            if (t[b].op == Op::Mul && t[t[b].a].op == Op::Const &&
                t[a].op != Op::Const &&
                !(t[a].op == Op::Mul && t[t[a].a].op == Op::Const)) {
                r = simplifyTree(mul(t[t[b].a].v == 1.0L ? cst(1.0L) : cst(t[t[b].a].v),
                                     mul(a, t[b].b)), memo);
                break;
            }
            if (t[b].op == Op::PowI && t[b].n == -1) { r = dv(a, t[b].a); break; }
            if (t[a].op == Op::PowI && t[a].n == -1) { r = dv(b, t[a].a); break; }
            if (t[a].op == Op::Neg && t[b].op == Op::Neg) r = mul(t[a].a, t[b].a);
            else if (t[a].op == Op::Neg) r = ng(mul(t[a].a, b));
            else if (t[b].op == Op::Neg) r = ng(mul(a, t[b].a));
            else r = mul(a, b);
            break;
        }
        case Op::Div: {
            const Id a = simplifyTree(nd.a, memo), b = simplifyTree(nd.b, memo);
            if (t[b].op == Op::Const && t[b].v == -1.0L) r = ng(a);
            else if (t[b].op == Op::Const && t[a].op == Op::Mul &&
                t[t[a].a].op == Op::Const)  // (2*x)/2 -> x, (2*a*x^2)/2 -> a*x^2
                r = simplifyTree(mul(cst(t[t[a].a].v / t[b].v), t[a].b), memo);
            else if (t[a].op == Op::Neg && t[b].op == Op::Neg) r = dv(t[a].a, t[b].a);
            else if (t[a].op == Op::Neg) r = ng(dv(t[a].a, b));
            else if (t[b].op == Op::Neg) r = ng(dv(a, t[b].a));
            else r = dv(a, b);
            break;
        }
        case Op::PowI: {
            const Id a = simplifyTree(nd.a, memo);
            // |u|^(even) = u^(even)
            r = t[a].op == Op::Abs && nd.n != 0 && nd.n % 2 == 0
                    ? ipw(t[a].a, nd.n) : ipw(a, nd.n);
            break;
        }
        case Op::Pow: {
            const Id a = simplifyTree(nd.a, memo), b = simplifyTree(nd.b, memo);
            // (u^2)^(1/2) = |u|
            r = t[b].op == Op::Const && t[b].v == 0.5L &&
                        t[a].op == Op::PowI && t[a].n == 2
                    ? simplifyTree(mk(Op::Abs, t[a].a), memo) : pw(a, b);
            break;
        }
        // Sign identities (part 22), exact wherever the original
        // is defined: sqrt(u^(2k)) = |u|^k, sqrt(u*u) = |u|,
        // sqrt(exp(u)) = exp(u/2), |-|u|| = |u|, |-u| = |u|,
        // |u^(even)| = u^(even), |exp/cosh/sqrt| drops the abs,
        // ln(exp(u)) = u, ln(u^(2k)) = 2k*ln|u| (domain u != 0
        // on both sides), cbrt(u^(3k)) = u^k.
        case Op::Sqrt: {
            const Id a = simplifyTree(nd.a, memo);
            if (t[a].op == Op::PowI && t[a].n != 0 && t[a].n % 2 == 0)
                r = simplifyTree(ipw(mk(Op::Abs, t[a].a), t[a].n / 2), memo);
            else if (t[a].op == Op::Mul && sameExpr(t[a].a, t[a].b))
                r = mk(Op::Abs, t[a].a);
            else if (t[a].op == Op::Exp)
                r = mk(Op::Exp, mul(cst(0.5L), t[a].a));
            else r = mk(Op::Sqrt, a);
            break;
        }
        case Op::Abs: {
            const Id a = simplifyTree(nd.a, memo);
            if (t[a].op == Op::Neg || t[a].op == Op::Abs)
                r = simplifyTree(mk(Op::Abs, t[a].a), memo);
            else if ((t[a].op == Op::PowI && t[a].n != 0 && t[a].n % 2 == 0) ||
                     t[a].op == Op::Exp || t[a].op == Op::Cosh ||
                     t[a].op == Op::Sqrt)
                r = a;
            // Part 24: a provable sign (structural or declared
            // with --assume) drops/flips the abs exactly:
            // |a| = a under --assume a>=0, |a| = -a under a<=0,
            // |x^2+1| = x^2+1 with no assumption at all.
            else if (signClass(a) == 1 || signClass(a) == 2) r = a;
            else if (signClass(a) == -1 || signClass(a) == -2) r = ng(a);
            else if (signClass(a) == 0) r = cst(0.0L);
            else r = mk(Op::Abs, a);
            break;
        }
        case Op::Ln: {
            const Id a = simplifyTree(nd.a, memo);
            if (t[a].op == Op::Exp) r = t[a].a;
            else if (t[a].op == Op::Abs && signClass(t[a].a) == 2)
                r = mk(Op::Ln, t[a].a);  // ln|a| = ln(a) under --assume a>0
            else if (t[a].op == Op::Abs && signClass(t[a].a) == -2)
                r = mk(Op::Ln, ng(t[a].a));  // ln|a| = ln(-a) under a<0
            else if (t[a].op == Op::PowI && t[a].n != 0 && t[a].n % 2 == 0)
                r = mul(cst(static_cast<long double>(t[a].n)),
                        simplifyTree(mk(Op::Ln, mk(Op::Abs, t[a].a)), memo));
            else r = mk(Op::Ln, a);
            break;
        }
        case Op::Cbrt: {
            const Id a = simplifyTree(nd.a, memo);
            r = t[a].op == Op::PowI && t[a].n != 0 && t[a].n % 3 == 0
                    ? ipw(t[a].a, t[a].n / 3) : mk(Op::Cbrt, a);
            break;
        }
        case Op::Hypot: case Op::Atan2: case Op::Max: case Op::Min:
            r = mk(nd.op, simplifyTree(nd.a, memo), simplifyTree(nd.b, memo));
            break;
        case Op::SHyp2F1: {
            const auto p = symHypParams[static_cast<std::size_t>(nd.n)];
            r = shypNode(simplifyTree(p[0], memo),
                         simplifyTree(p[1], memo),
                         simplifyTree(p[2], memo),
                         simplifyTree(nd.a, memo));
            break;
        }
        case Op::SHyp1F1: {
            const auto p = symHyp1Params[static_cast<std::size_t>(nd.n)];
            r = shyp1Node(simplifyTree(p[0], memo),
                          simplifyTree(p[1], memo),
                          simplifyTree(nd.a, memo));
            break;
        }
        case Op::SBessel: {
            r = sbesselNode(static_cast<int>(nd.v),
                            simplifyTree(symBesselParams[static_cast<std::size_t>(nd.n)], memo),
                            simplifyTree(nd.a, memo));
            break;
        }
        case Op::SCHyp2F1: {
            const auto p = symCHypParams[static_cast<std::size_t>(nd.n)];
            std::array<Id, 6> q;
            for (int j = 0; j < 6; ++j)
                q[static_cast<std::size_t>(j)] =
                    simplifyTree(p[static_cast<std::size_t>(j)], memo);
            r = schypNode(q, simplifyTree(nd.a, memo),
                          simplifyTree(nd.b, memo),
                          nd.v == 2.0L ? 2 : 1);
            break;
        }
        // Binary special-function nodes (round 503: CDilog with
        // symbolic children reaches simplifyTree for the first
        // time; the unary default below would drop zi and k).
        case Op::CDilog:
            r = cdilogNode(simplifyTree(nd.a, memo),
                           simplifyTree(nd.b, memo),
                           nd.v == 2.0L ? 2 : 1);
            break;
        case Op::CGammaInc:
            r = cgammaincNode(simplifyTree(nd.a, memo),
                              simplifyTree(nd.b, memo),
                              static_cast<int>(nd.v));
            break;
        case Op::Hyp2F1:
            r = hypNode(hypParams[static_cast<std::size_t>(nd.n)],
                        simplifyTree(nd.a, memo),
                        simplifyTree(nd.b, memo),
                        nd.v == 2.0L ? 2 : 1);
            break;
        case Op::AppellF1:
            r = appellNode(appellParams[static_cast<std::size_t>(nd.n)],
                           simplifyTree(nd.a, memo),
                           simplifyTree(nd.b, memo));
            break;
        case Op::Pw:
            r = piecewiseNode(simplifyTree(nd.a, memo),
                              simplifyTree(nd.b, memo),
                              simplifyTree(nd.c, memo));
            break;
        case Op::Int: r = i; break;
        default: r = mk(nd.op, simplifyTree(nd.a, memo)); break;
    }
    memo[i] = r;
    return r;
}
inline Id Engine::simplifyTree(Id i) {
    if (dsolveBudgetHit) return i;  // round 638 budget cut
    std::unordered_map<Id, Id> memo;
    return simplifyTree(i, memo);
}

// ---------- symbolic parameters, part 5: general ODE solution ----------
// dsolve(f[, x0, y0]): y' = f(x, y) with f = A*y + g(x), A x-free
// (constant or parameter expression), returns the general solution
// as an expression in x with arbitrary constant C1 (a Param, so
// --set C1=... binds it), or the particular solution through
// y(x0) = y0 (x0, y0 may be parameters) when the IC is given.
// dsolve2(a, b, g[, x0, y0, dy0]): y'' + a*y' + b*y = g(x), a, b
// x-free, g = 0, x-free, polynomial in x of degree <= 12 with
// x-free coefficients, or (round 563) elementary forcing whose
// particular solution closes by factorisation / variation of
// parameters and passes residual verification; general solution
// with C1, C2, or the IC
// solution. Conditions (documented here; conditional results are
// part 6): A != 0 in the poly-particular formula, b != 0 for an
// x-free g (resp. a != 0 when b = 0), D = a^2 - 4*b != 0 and
// D >= 0 for the symbolic distinct-real-root basis (when a, b are
// fully bound the branch -- distinct / repeated / trig -- is chosen
// from the bound values instead), Wronskian != 0 for the IC solve.
// Outside the scope: NIL, and the parser raises a clear error --
// never a silently wrong closed form.
inline bool Engine::scanOp(Id root, Op want) const {
    std::vector<Id> st{root};
    std::vector<char> seen(t.size(), 0);
    while (!st.empty()) {
        const Id i = st.back(); st.pop_back();
        if (i >= t.size() || seen[i]) continue;
        seen[i] = 1;
        const Node nd = t[i];
        if (nd.op == want) return true;
        if (nd.op == Op::Const || nd.op == Op::Var || nd.op == Op::VarY ||
            nd.op == Op::VarYp || nd.op == Op::VarZ || nd.op == Op::VarU ||
            nd.op == Op::Param) continue;
        st.push_back(nd.a);
        if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
            nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
            nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min ||
            nd.op == Op::CGammaInc)
            st.push_back(nd.b);
        if (nd.op == Op::Int || nd.op == Op::Pw) { st.push_back(nd.b); st.push_back(nd.c); }
    }
    return false;
}
inline bool Engine::hasVarY(Id root) const { return scanOp(root, Op::VarY); }
// f = A*y + g with A, g y-free; false when f is nonlinear in y.
inline bool Engine::splitLinearY(Id f, Id& A, Id& g, int depth) {
    if (depth > 64) return false;
    if (!hasVarY(f)) { A = cst(0); g = f; return true; }
    const Node nd = t[f];
    Id A1, g1, A2, g2;
    switch (nd.op) {
        case Op::VarY: A = cst(1); g = cst(0); return true;
        case Op::Neg:
            if (!splitLinearY(nd.a, A1, g1, depth + 1)) return false;
            A = ng(A1); g = ng(g1); return true;
        case Op::Add: case Op::Sub:
            if (!splitLinearY(nd.a, A1, g1, depth + 1) ||
                !splitLinearY(nd.b, A2, g2, depth + 1)) return false;
            A = nd.op == Op::Add ? add(A1, A2) : sub(A1, A2);
            g = nd.op == Op::Add ? add(g1, g2) : sub(g1, g2);
            return true;
        case Op::Mul:
            if (!hasVarY(nd.a) && splitLinearY(nd.b, A1, g1, depth + 1)) {
                A = mul(nd.a, A1); g = mul(nd.a, g1); return true;
            }
            if (!hasVarY(nd.b) && splitLinearY(nd.a, A1, g1, depth + 1)) {
                A = mul(nd.b, A1); g = mul(nd.b, g1); return true;
            }
            return false;
        case Op::Div:
            if (hasVarY(nd.b) || !splitLinearY(nd.a, A1, g1, depth + 1)) return false;
            A = dv(A1, nd.b); g = dv(g1, nd.b); return true;
        case Op::PowI:
            if (nd.n != 1) return false;
            return splitLinearY(nd.a, A, g, depth + 1);
        default: return false;
    }
}
// Coefficients of f as a polynomial in x of degree <= maxDeg with
// x-free coefficients (degree 0 allowed, unlike polyCoefExpr).
inline bool Engine::polyCoefExprUpTo(Id f, std::vector<Id>& c, int maxDeg) {
    PolyMap p;
    std::unordered_map<std::string, Id> atoms;
    atoms.emplace("x", X);
    if (!polyOf(f, p, atoms)) return false;
    std::map<int, Id> byDeg;
    for (const auto& [m, cf] : p) {
        MonoKey rest = m;
        int xe = 0;
        for (const auto& [key, e] : m) {
            if (key == "x") { xe = e; continue; }
            auto it = atoms.find(key);
            if (it == atoms.end() || t[it->second].hasX) return false;
        }
        if (xe < 0 || xe > maxDeg) return false;
        rest.erase("x");
        bool neg = false;
        const Id mn = monoNode(rest, cf, atoms, neg);
        const Id term = neg ? ng(mn) : mn;
        auto it = byDeg.find(xe);
        byDeg[xe] = it == byDeg.end() ? term : add(it->second, term);
    }
    const int deg = byDeg.empty() ? 0 : byDeg.rbegin()->first;
    c.assign(static_cast<std::size_t>(deg) + 1, cst(0));
    for (const auto& [xe, id] : byDeg) c[static_cast<std::size_t>(xe)] = id;
    return true;
}
// Value of an x/y-free expression when fully bound, else NaN.
inline double Engine::boundVal(Id i) {
    if (t[i].hasX || hasVarY(i) || hasUnboundParam(i)) return std::numeric_limits<double>::quiet_NaN();
    return eval(i);
}
inline Id Engine::substAt(Id f, Id x0) {
    std::unordered_map<Id, Id> memo;
    const Id r = substX(f, x0, memo);
    if (r == NIL) return NIL;
    std::unordered_map<Id, char> seen;
    if (hasNonFiniteConst(r, seen)) return NIL;
    return simplifyTree(r);
}
// Particular solution of y' = A*y + g, A x-free nonzero (symbolic
// condition A != 0), g y-free. NIL outside the scope.
inline Id Engine::particular1(Id A, Id g) {
    if (isC(g, 0)) return cst(0);
    if (!t[g].hasX) return simplifyTree(dv(ng(g), A));
    std::vector<Id> c;
    if (polyCoefExprUpTo(g, c, 6)) {
        // y_p = -sum_k g^(k) / A^(k+1); terminates for polynomial g.
        Id term = g, sum = dv(g, A);
        for (std::size_t k = 1; k < c.size(); ++k) {
            term = diff(term);
            if (isC(term, 0)) break;
            sum = add(sum, dv(term, ipw(A, static_cast<int>(k) + 1)));
        }
        return simplifyTree(ng(sum));
    }
    // g = c*exp(B*x+D) / c*sin(B*x+D) / c*cos(B*x+D), B, D, c
    // x-free: undetermined coefficients (conditions B != A for
    // exp -- resonance B = A falls through to the integrating
    // factor when bound -- and A^2 + B^2 != 0 for sin/cos).
    {
        Id coeff = cst(1), core = g;
        // Round 563: also strip x-free denominators and negation,
        // so exp(x)/(1-r) and -sin(x)/w reach the same formulas
        // (the second factorisation step of dsolve2 produces the
        // divided form).
        for (;;) {
            const Node nd = t[core];
            if (nd.op == Op::Mul && !t[nd.a].hasX) {
                coeff = mul(coeff, nd.a); core = nd.b;
            } else if (nd.op == Op::Mul && !t[nd.b].hasX) {
                coeff = mul(coeff, nd.b); core = nd.a;
            } else if (nd.op == Op::Div && !t[nd.b].hasX) {
                coeff = dv(coeff, nd.b); core = nd.a;
            } else if (nd.op == Op::Neg) {
                coeff = ng(coeff); core = nd.a;
            } else break;
        }
        const Op op = t[core].op;
        if (op == Op::Exp || op == Op::Sin || op == Op::Cos) {
            Id B, D;
            if (linParam(t[core].a, B, D) && !isC(B, 0)) {
                const Id arg = t[core].a;
                if (op == Op::Exp) {
                    if (boundVal(sub(B, A)) != 0.0)
                        return simplifyTree(mul(coeff, dv(mk(Op::Exp, arg), sub(B, A))));
                } else {
                    const Id den = add(ipw(A, 2), ipw(B, 2));
                    const Id num = op == Op::Sin
                        ? ng(add(mul(A, mk(Op::Sin, arg)), mul(B, mk(Op::Cos, arg))))
                        : sub(mul(B, mk(Op::Sin, arg)), mul(A, mk(Op::Cos, arg)));
                    return simplifyTree(mul(coeff, dv(num, den)));
                }
            }
        }
    }
    // Integrating factor: y_p = exp(A*x) * int exp(-A*x)*g dx,
    // when the antiderivative closes in the part-3 scope (numeric
    // A with elementary g, or g = c*exp(B*x) with symbolic A, B).
    const Id H = antiderParam(mul(mk(Op::Exp, ng(mul(A, X))), g), 0);
    if (H == NIL || scanOp(H, Op::Int)) return NIL;
    return simplifyTree(mul(mk(Op::Exp, mul(A, X)), H));
}
// ---------- heavy pass, item 4 part 1: elementary forcing ----------
// Closed antiderivative of f: the parametric families first (lean
// forms, conditions registered), then -- numeric f only -- the
// verified parametric fallback and the full antider() engine.
// NIL (conditions rolled back) when no route closes; an Int
// (quadrature) node never counts as closed here.
inline Id Engine::antiderClosed(Id f) {
    const std::size_t condMark = conds.size();
    Id F = antiderParam(f, 0);
    if (F != NIL && !scanOp(F, Op::Int)) return F;
    conds.resize(condMark);
    // Round 613 (heavy pass, item 4 part 51): series pool --
    // int(c*x^m*exp(a*x^n + const)) via hyp1f1 as a last resort
    // inside antiderClosed (the round 608 exact-form block had
    // this shape locally; reduction-of-order integrals
    // E/y1^2 = x^m*exp(a*x^n) with monomial y1 need it in every
    // dsolve route). Formula, m != -1, n > 1:
    //   c*x^(m+1)/(m+1) * hyp1f1((m+1)/n, (m+1)/n+1, a*x^n)
    // times exp(const). c and a may carry parameters (a = 0 is
    // fine: hyp1f1(.,.,0) = 1); m and n are numeric. Skipped
    // when (m+1)/n+1 is a nonpositive integer (hyp1f1 pole in
    // b; the limit exists but the node would be NaN). Runs only
    // where antiderParam refused, and for numeric f only after
    // antider() refused too, so earlier forms stay byte-
    // identical. Domain/branch: principal branches as printed;
    // non-integer m or n needs x > 0 for the real form, which
    // the caller's residual verification enforces on its sample
    // points and the printed conditions declare.
    auto hypExpInt = [&](Id ff) -> Id {
        std::vector<std::pair<Id, int>> fac;
        std::function<bool(Id, int)> flat =
            [&](Id e, int inv) -> bool {
            const Node nd = t[e];
            if (nd.op == Op::Mul)
                return flat(nd.a, inv) && flat(nd.b, inv);
            if (nd.op == Op::Div)
                return flat(nd.a, inv) &&
                       flat(nd.b, inv ^ 1);
            if (nd.op == Op::Neg) {
                fac.push_back({cst(-1), inv});
                return flat(nd.a, inv);
            }
            fac.push_back({e, inv});
            return fac.size() <= 6;
        };
        if (!flat(ff, 0)) return NIL;
        Id coeff = cst(1);
        long double m = 0;
        bool haveExp = false;
        Id expArg = NIL;
        for (auto [fc, inv] : fac) {
            if (!t[fc].hasX) {
                coeff = inv ? dv(coeff, fc) : mul(coeff, fc);
                continue;
            }
            const Node nd = t[fc];
            if (fc == X) { m += inv ? -1 : 1; continue; }
            if (nd.op == Op::PowI && nd.a == X) {
                m += inv ? -nd.n : nd.n;
                continue;
            }
            if (nd.op == Op::Pow && nd.a == X &&
                t[nd.b].op == Op::Const) {
                m += inv ? -t[nd.b].v : t[nd.b].v;
                continue;
            }
            if (nd.op == Op::Sqrt && nd.a == X) {
                m += inv ? -0.5L : 0.5L;
                continue;
            }
            if (nd.op == Op::Exp && !inv && !haveExp) {
                haveExp = true;
                expArg = nd.a;
                continue;
            }
            return NIL;
        }
        if (!haveExp || m == -1.0L) return NIL;
        std::vector<std::pair<Id, int>> terms;
        std::function<bool(Id, int)> split =
            [&](Id e, int sign) -> bool {
            const Node nd = t[e];
            if (nd.op == Op::Add)
                return split(nd.a, sign) && split(nd.b, sign);
            if (nd.op == Op::Sub)
                return split(nd.a, sign) && split(nd.b, -sign);
            if (nd.op == Op::Neg) return split(nd.a, -sign);
            terms.push_back({e, sign});
            return terms.size() <= 3;
        };
        if (!split(expArg, 1)) return NIL;
        Id acoef = NIL;
        long double n = 0;
        for (auto [term, sign] : terms) {
            if (!t[term].hasX) {
                const Id c = sign > 0 ? term : ng(term);
                coeff = mul(coeff, mk(Op::Exp, c));
                continue;
            }
            std::vector<std::pair<Id, int>> tf;
            std::function<bool(Id, int)> tflat =
                [&](Id e, int inv) -> bool {
                const Node nd = t[e];
                if (nd.op == Op::Mul)
                    return tflat(nd.a, inv) && tflat(nd.b, inv);
                if (nd.op == Op::Div)
                    return tflat(nd.a, inv) &&
                           tflat(nd.b, inv ^ 1);
                if (nd.op == Op::Neg) {
                    tf.push_back({cst(-1), inv});
                    return tflat(nd.a, inv);
                }
                tf.push_back({e, inv});
                return tf.size() <= 5;
            };
            if (!tflat(term, 0) || acoef != NIL) return NIL;
            acoef = cst(sign);
            for (auto [fc, inv] : tf) {
                if (!t[fc].hasX) {
                    acoef = inv ? dv(acoef, fc)
                                : mul(acoef, fc);
                    continue;
                }
                const Node nd = t[fc];
                if (n == 0 && !inv && nd.op == Op::PowI &&
                    nd.a == X) { n = nd.n; continue; }
                if (n == 0 && !inv && fc == X) {
                    n = 1;
                    continue;
                }
                if (n == 0 && !inv && nd.op == Op::Pow &&
                    nd.a == X && t[nd.b].op == Op::Const) {
                    n = t[nd.b].v;
                    continue;
                }
                if (n == 0 && !inv && nd.op == Op::Sqrt &&
                    nd.a == X) { n = 0.5L; continue; }
                return NIL;
            }
        }
        if (acoef == NIL || n <= 1.0L) return NIL;
        const long double sv = m + 1.0L;
        const long double bpar = sv / n + 1.0L;
        if (bpar <= 0.0L &&
            std::fabs(bpar - std::round(bpar)) < 1e-12L)
            return NIL;  // hyp1f1 pole in b
        const Id z = mul(
            acoef,
            n == std::floor(n) && std::fabs(n) <= 12.0L
                ? ipw(X, static_cast<int>(n))
                : pw(X, cst(static_cast<double>(n))));
        const Id hyp = shyp1Node(
            cst(static_cast<double>(sv / n)),
            cst(static_cast<double>(bpar)), z);
        const Id xpow = sv == std::floor(sv) &&
                                std::fabs(sv) <= 12.0L
                            ? ipw(X, static_cast<int>(sv))
                            : pw(X, cst(static_cast<double>(sv)));
        if (sv != std::floor(sv) || n != std::floor(n))
            addCond(2, X);  // x > 0
        return mul(dv(coeff, cst(static_cast<double>(sv))),
                   mul(xpow, hyp));
    };

    // Round 615 (heavy pass, item 4 part 53): method/integral
    // fallback -- two more last-resort antiderivatives inside
    // antiderClosed, only where antiderParam (and, for numeric
    // f, antider) already refused, so earlier forms stay
    // byte-identical. (1) int(c*exp(a*x^2+b*x+d)) by completing
    // the square: a numeric nonzero, b/d/c x-free (parameters
    // allowed); erf for a < 0, erfi for a > 0. The exact-form
    // block (round 608) reduces e.g. y''-4x*y'-4y=exp(x) to
    // y'-4x*y=exp(x)+C1, whose integrating-factor integral
    // int(exp(-2x^2+x)) refused although exp(-x^2) closes.
    // (2) Binomial int(c*x^m*(alpha+beta*x^n)^p) via hyp2f1,
    // m != -1, n/m/p numeric, alpha/beta/c x-free:
    //   c*x^(m+1)/(m+1) * alpha^p *
    //   hyp2f1(-p, (m+1)/n, (m+1)/n+1, -beta*x^n/alpha).
    // The |alpha+beta*x^n|^p spelling the exp(c*ln|u|) fold
    // produces is accepted too, with the base >= 0 condition
    // printed (there |u|^p = u^p; on u < 0 the printed form
    // would be the principal branch, not |u|^p). Skipped at
    // the hyp2f1 pole (m+1)/n+1 in Z<=0. Domain/branch: the
    // printed conditions (alpha > 0 for non-integer p, base
    // sign, x > 0 for non-integer m, 1-z >= 0 off the hyp2f1
    // cut); every caller residual-verifies the full solution.
    auto flatFac = [&](Id ff, std::vector<std::pair<Id, int>>& fac) {
        std::function<bool(Id, int)> flat = [&](Id e, int inv) -> bool {
            const Node nd = t[e];
            if (nd.op == Op::Mul) return flat(nd.a, inv) && flat(nd.b, inv);
            if (nd.op == Op::Div) return flat(nd.a, inv) && flat(nd.b, inv ^ 1);
            if (nd.op == Op::Neg) {
                fac.push_back({cst(-1), inv});
                return flat(nd.a, inv);
            }
            fac.push_back({e, inv});
            return fac.size() <= 8;
        };
        return flat(ff, 0);
    };
    auto splitSum = [&](Id ff, std::vector<std::pair<Id, int>>& terms) {
        std::function<bool(Id, int)> split = [&](Id e, int sign) -> bool {
            if (t[e].op == Op::Add) return split(t[e].a, sign) && split(t[e].b, sign);
            if (t[e].op == Op::Sub) return split(t[e].a, sign) && split(t[e].b, -sign);
            if (t[e].op == Op::Neg) return split(t[e].a, -sign);
            terms.push_back({e, sign});
            return terms.size() <= 4;
        };
        return split(ff, 1);
    };
    // Term = coeff * x^power (coeff x-free, power numeric).
    auto termPow = [&](Id e, Id& coeff, long double& power) -> bool {
        std::vector<std::pair<Id, int>> fac;
        if (!flatFac(e, fac)) return false;
        coeff = cst(1);
        power = 0;
        for (auto [fc, inv] : fac) {
            if (!t[fc].hasX) {
                coeff = inv ? dv(coeff, fc) : mul(coeff, fc);
                continue;
            }
            const Node nd = t[fc];
            long double k;
            if (fc == X) k = 1;
            else if (nd.op == Op::PowI && nd.a == X) k = nd.n;
            else if (nd.op == Op::Pow && nd.a == X &&
                     t[nd.b].op == Op::Const) k = t[nd.b].v;
            else if (nd.op == Op::Sqrt && nd.a == X) k = 0.5L;
            else if (nd.op == Op::Cbrt && nd.a == X) k = 1.0L / 3.0L;
            else return false;
            power += inv ? -k : k;
        }
        return true;
    };
    auto xPow = [&](long double k) -> Id {
        return k == std::floor(k) && std::fabs(k) <= 12.0L
                   ? ipw(X, static_cast<int>(k))
                   : pw(X, cst(static_cast<double>(k)));
    };
    std::function<Id(Id)> expQuadInt = [&](Id ff) -> Id {
        std::vector<std::pair<Id, int>> fac;
        if (!flatFac(ff, fac)) return NIL;
        Id coeff = cst(1);
        std::vector<Id> args;
        for (auto [fc, inv] : fac) {
            if (!t[fc].hasX) {
                coeff = inv ? dv(coeff, fc) : mul(coeff, fc);
                continue;
            }
            // simplifyTree splits exp(u+v) into exp(u)*exp(v),
            // so several Exp factors combine into one argument.
            if (t[fc].op == Op::Exp && !inv) {
                args.push_back(t[fc].a);
                continue;
            }
            return NIL;
        }
        if (args.empty()) return NIL;
        std::vector<std::pair<Id, int>> terms;
        for (const Id arg : args) {
            std::vector<std::pair<Id, int>> at;
            if (!splitSum(arg, at)) return NIL;
            terms.insert(terms.end(), at.begin(), at.end());
            if (terms.size() > 6) return NIL;
        }
        Id bcoef = cst(0), dcoef = cst(0);
        long double acoef = 0;
        bool haveA = false, haveB = false;
        for (auto [term, sign] : terms) {
            Id tc;
            long double pw2;
            if (!termPow(term, tc, pw2)) return NIL;
            if (sign < 0) tc = ng(tc);
            if (pw2 == 2.0L) {
                const double av = boundVal(tc);
                if (!std::isfinite(av) || av == 0.0 || haveA) return NIL;
                acoef = av;
                haveA = true;
            } else if (pw2 == 1.0L) {
                if (haveB) return NIL;
                bcoef = tc;
                haveB = true;
            } else if (pw2 == 0.0L) {
                dcoef = add(dcoef, tc);
            } else return NIL;
        }
        if (!haveA || !haveB) return NIL;  // b = 0 already closes
        const long double k = std::fabs(acoef);
        const Id shift = dv(bcoef, cst(static_cast<double>(2.0L * acoef)));
        const Id u = mul(cst(static_cast<double>(std::sqrt(k))),
                         add(X, shift));
        const Id expo = sub(dcoef, dv(ipw(bcoef, 2),
                                      cst(static_cast<double>(4.0L * acoef))));
        const double pre = std::sqrt(3.14159265358979323846 / k) / 2.0;
        return mul(mul(coeff, cst(pre)),
                   mul(mk(Op::Exp, expo),
                       mk(acoef < 0 ? Op::Erf : Op::Erfi, u)));
    };
    std::function<Id(Id)> binomHypInt = [&](Id ff) -> Id {
        std::vector<std::pair<Id, int>> fac;
        if (!flatFac(ff, fac)) return NIL;
        Id coeff = cst(1), base = NIL;
        long double m = 0, pexp = 0;
        bool absBase = false;
        for (auto [fc, inv] : fac) {
            if (!t[fc].hasX) {
                coeff = inv ? dv(coeff, fc) : mul(coeff, fc);
                continue;
            }
            const Node nd = t[fc];
            if (fc == X || (nd.op == Op::PowI && nd.a == X) ||
                (nd.op == Op::Pow && nd.a == X &&
                 t[nd.b].op == Op::Const) ||
                (nd.op == Op::Sqrt && nd.a == X) ||
                (nd.op == Op::Cbrt && nd.a == X)) {
                Id tc;
                long double pw2;
                if (!termPow(fc, tc, pw2)) return NIL;
                m += inv ? -pw2 : pw2;
                continue;
            }
            Id u = NIL;
            long double pe = 0;
            bool ab = false;
            if (nd.op == Op::Pow && t[nd.b].op == Op::Const) {
                u = nd.a;
                pe = t[nd.b].v;
            } else if (nd.op == Op::PowI) {
                u = nd.a;
                pe = nd.n;
            } else if (nd.op == Op::Sqrt) {
                u = nd.a;
                pe = 0.5L;
            } else if (nd.op == Op::Cbrt) {
                u = nd.a;
                pe = 1.0L / 3.0L;
            } else if (nd.op == Op::Abs) {
                u = nd.a;
                pe = 1;
                ab = true;
            } else return NIL;
            if (t[u].op == Op::Abs) {
                u = t[u].a;
                ab = true;
            }
            if (base == NIL) {
                base = u;
                absBase = ab;
            } else if (!sameTree(base, u)) return NIL;
            else absBase = absBase || ab;
            pexp += inv ? -pe : pe;
        }
        if (base == NIL || pexp == 0.0L || m == -1.0L) return NIL;
        if (pexp == std::floor(pexp) && pexp > 0) return NIL;
        std::vector<std::pair<Id, int>> terms;
        if (!splitSum(base, terms) || terms.size() != 2) return NIL;
        Id alpha = NIL, beta = NIL;
        long double n = 0;
        for (auto [term, sign] : terms) {
            Id tc;
            long double pw2;
            if (!termPow(term, tc, pw2)) return NIL;
            if (sign < 0) tc = ng(tc);
            if (pw2 == 0.0L) {
                if (alpha != NIL) return NIL;
                alpha = tc;
            } else {
                if (beta != NIL) return NIL;
                beta = tc;
                n = pw2;
            }
        }
        if (alpha == NIL || beta == NIL || n == 0.0L) return NIL;
        if (boundVal(alpha) == 0.0 || boundVal(beta) == 0.0) return NIL;
        const long double sv = m + 1.0L;
        const long double spar = sv / n;
        if (spar + 1.0L <= 0.0L &&
            std::fabs(spar + 1.0L - std::round(spar + 1.0L)) < 1e-12L)
            return NIL;  // hyp2f1 pole in c
        const Id z = mul(dv(ng(beta), alpha), xPow(n));
        const Id alphaPow =
            pexp == std::floor(pexp) && std::fabs(pexp) <= 12.0L
                ? ipw(alpha, static_cast<int>(pexp))
                : pw(alpha, cst(static_cast<double>(pexp)));
        const bool pInt = pexp == std::floor(pexp);
        if (!pInt && !(boundVal(alpha) > 0.0)) addCond(2, alpha);
        if (!pInt || absBase)
            addCond(pexp < 0 ? 2 : 1, base);
        if (sv != std::floor(sv) || n != std::floor(n))
            addCond(2, X);  // x > 0
        addCond(1, sub(cst(1), z));  // off the hyp2f1 cut
        const Id hyp = shypNode(cst(static_cast<double>(-pexp)),
                                cst(static_cast<double>(spar)),
                                cst(static_cast<double>(spar + 1.0L)), z);
        return mul(dv(coeff, cst(static_cast<double>(sv))),
                   mul(xPow(sv), mul(alphaPow, hyp)));
    };
    std::function<Id(Id)> lastResortInt = [&](Id ff) -> Id {
        const std::size_t mark = conds.size();
        Id F = expQuadInt(ff);
        if (F != NIL) return F;
        conds.resize(mark);
        F = binomHypInt(ff);
        if (F != NIL) return F;
        conds.resize(mark);
        // Sum of two/three such terms (integrating-factor
        // integrands arrive as mu*(G + C1)/p sums).
        std::vector<std::pair<Id, int>> terms;
        if (!splitSum(ff, terms) || terms.size() < 2) return NIL;
        Id total = cst(0);
        for (auto [term, sign] : terms) {
            Id Ft = expQuadInt(term);
            if (Ft == NIL) Ft = binomHypInt(term);
            if (Ft == NIL) Ft = hypExpInt(term);
            if (Ft == NIL) {
                conds.resize(mark);
                return NIL;
            }
            total = sign > 0 ? add(total, Ft) : sub(total, Ft);
        }
        return total;
    };
    if (hasFreeYZ(f)) return NIL;
    if (hasParam(f)) {
        F = hypExpInt(simplifyTree(f));
        if (F != NIL) return F;
        conds.resize(condMark);
        F = lastResortInt(simplifyTree(f));
        if (F != NIL) return F;
        conds.resize(condMark);
        return NIL;
    }
    F = antiderParamFallback(f);
    if (F != NIL) return F;
    F = antider(f, 0);
    if (F != NIL && !scanOp(F, Op::Int)) return F;
    conds.resize(condMark);
    F = hypExpInt(simplifyTree(f));
    if (F != NIL) return F;
    conds.resize(condMark);
    F = lastResortInt(simplifyTree(f));
    if (F != NIL) return F;
    conds.resize(condMark);
    return NIL;
}
// Round 634 (heavy pass, item 4 part 69): piecewise (Heaviside)
// and DiracDelta forcing in the first-order linear equation
// y' = A*y + g with A x-free (symbolic A allowed), the analogue
// of particular2Pw (round 565/566), which only dsolve2 had: a
// first-order piecewise forcing (the Abbasi cases pool) refused
// in dsolve. g splits into signed terms; a term whose Pw nodes
// share one threshold t reads L(x) for x < t and R(x) after, and
// its particular is ypL + Pw(0, t, adj) with adj a particular of
// R - L adjusted to adj(t) = 0, so y stays continuous across the
// step and the ODE holds a.e. (the jump of g at t is the only
// singularity). A Dirac term coeff*delta(x-t) gives
// Pw(0, t, coeff*exp(A*(x-t))): the jump of y at t is exactly
// coeff, by construction (the a.e. residual check cannot see
// it). Branch forcings recurse through particular1General, so
// nested thresholds close one at a time. Acceptance only via the
// residual check below, sampling both sides of every threshold
// under generic parameter bindings.
inline Id Engine::particular1Pw(Id A, Id g) {
    const std::size_t condMark = conds.size();
    std::vector<std::pair<Id, int>> terms;
    std::function<bool(Id, int)> splitTerms = [&](Id f, int sign) -> bool {
        if (t[f].op == Op::Add)
            return splitTerms(t[f].a, sign) && splitTerms(t[f].b, sign);
        if (t[f].op == Op::Sub)
            return splitTerms(t[f].a, sign) && splitTerms(t[f].b, -sign);
        if (t[f].op == Op::Neg) return splitTerms(t[f].a, -sign);
        terms.push_back({f, sign});
        return terms.size() <= 12;
    };
    if (!splitTerms(g, 1)) return NIL;
    Id total = cst(0);
    for (const auto& [term, sign] : terms) {
        Id yp = NIL;
        Id dCoeff, dTh;
        if (diracCoeff(term, dCoeff, dTh)) {
            yp = piecewiseNode(
                cst(0), dTh,
                simplifyTree(mul(dCoeff,
                                 mk(Op::Exp, mul(A, sub(X, dTh))))));
        } else if (scanOp(term, Op::Dirac) && !scanOp(term, Op::Pw)) {
            conds.resize(condMark);
            return NIL;
        } else if (!scanOp(term, Op::Pw)) {
            yp = isC(term, 0) ? cst(0) : particular1General(A, term);
        } else {
            Id th = NIL;
            bool ok = true;
            std::vector<Id> st{term};
            std::unordered_map<Id, int> seen;
            while (!st.empty() && ok) {
                const Id i = st.back(); st.pop_back();
                if (!seen.emplace(i, 1).second) continue;
                const Node nd = t[i];
                if (nd.op == Op::Pw) {
                    if (th == NIL) th = nd.b;
                    else if (!sameTree(th, nd.b)) ok = false;
                }
                if (nd.a) st.push_back(nd.a);
                if (nd.b) st.push_back(nd.b);
                if (nd.c) st.push_back(nd.c);
            }
            if (!ok || th == NIL) { conds.resize(condMark); return NIL; }
            std::function<Id(Id, int)> substPw = [&](Id i, int side) -> Id {
                const Node nd = t[i];
                if (nd.op == Op::Pw && sameTree(nd.b, th))
                    return substPw(side == 0 ? nd.a : nd.c, side);
                if (!nd.a && !nd.b && !nd.c) return i;
                return mk(nd.op, nd.a ? substPw(nd.a, side) : Id{0},
                          nd.b ? substPw(nd.b, side) : Id{0},
                          nd.c ? substPw(nd.c, side) : Id{0}, nd.n);
            };
            const Id left = substPw(term, 0), right = substPw(term, 1);
            const Id ypL = isC(left, 0) ? cst(0)
                                        : particular1General(A, left);
            const Id d = sub(right, left);
            const Id ypD = ypL == NIL ? NIL
                           : isC(d, 0) ? cst(0)
                                       : particular1General(A, d);
            if (ypD != NIL) {
                const Id y0 = substAt(ypD, th);
                if (y0 != NIL) {
                    const Id adj = sub(
                        ypD, mul(y0, mk(Op::Exp, mul(A, sub(X, th)))));
                    yp = add(ypL, piecewiseNode(cst(0), th,
                                                simplifyTree(adj)));
                }
            }
        }
        if (yp == NIL) { conds.resize(condMark); return NIL; }
        total = sign > 0 ? add(total, yp) : sub(total, yp);
    }
    total = simplifyTree(total);
    // Residual yp' - A*yp - g a.e., both sides of every threshold.
    if (scanOp(total, Op::Int) || hasVarY(total)) {
        conds.resize(condMark);
        return NIL;
    }
    const Id dyp = diff(total);
    std::vector<Id> thresholds;
    {
        std::vector<Id> st{g, total};
        std::unordered_map<Id, int> seen;
        while (!st.empty()) {
            const Id i = st.back(); st.pop_back();
            if (i == NIL || !seen.emplace(i, 1).second) continue;
            const Node nd = t[i];
            if (nd.op == Op::Pw) thresholds.push_back(nd.b);
            if (nd.op == Op::Dirac) thresholds.push_back(nd.a);
            if (nd.a) st.push_back(nd.a);
            if (nd.b) st.push_back(nd.b);
            if (nd.c) st.push_back(nd.c);
        }
    }
    std::vector<std::size_t> unbound;
    for (std::size_t i = 0; i < paramVals.size(); ++i)
        if (std::isnan(static_cast<double>(paramVals[i])))
            unbound.push_back(i);
    static const long double sets[][8] = {
        {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
        {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L, 1.07L, 0.37L},
        {0.71L, 0.23L, 2.11L, 1.43L, 0.53L, 1.71L, 0.89L, 2.29L},
        {-2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
        {1.37L, -0.59L, 0.71L, 2.03L, 1.19L, 0.67L, 1.61L, 0.43L},
        {4.13L, 2.71L, 1.03L, 0.31L, 2.23L, 1.79L, 0.57L, 1.23L},
    };
    static const long double basePts[] = {0.3L, 0.7L, 1.1L,
                                          1.7L, 2.63L, -0.43L};
    const int nSets = unbound.empty() ? 1 : 6;
    for (int s = 0; s < nSets; ++s) {
        for (std::size_t k = 0; k < unbound.size(); ++k)
            paramVals[unbound[k]] =
                sets[s][k % 8] * (1.0L + 0.17L * static_cast<long double>(k / 8));
        std::vector<long double> pts(basePts, basePts + 6);
        for (Id th : thresholds) {
            const long double tv = evalAtL(th, 0.0L);
            if (std::isfinite(tv))
                for (long double dd : {-1.13L, -0.37L, 0.37L, 1.13L})
                    pts.push_back(tv + dd);
        }
        int good = 0;
        bool bad = false;
        for (long double xv : pts) {
            const long double gv = evalAtL(g, xv);
            const long double y0 = evalAtL(total, xv);
            const long double y1 = evalAtL(dyp, xv);
            const long double av = evalAtL(A, xv);
            if (!std::isfinite(gv) || !std::isfinite(y0) ||
                !std::isfinite(y1) || !std::isfinite(av))
                continue;
            const long double resid = y1 - av * y0 - gv;
            const long double scale =
                std::max({1.0L, std::fabs(gv), std::fabs(y1),
                          std::fabs(av * y0)});
            if (std::fabs(resid) > 1e-7L * scale) { bad = true; break; }
            ++good;
        }
        for (std::size_t k : unbound)
            paramVals[k] = std::numeric_limits<long double>::quiet_NaN();
        if (!bad && good >= 3) return total;
    }
    conds.resize(condMark);
    return NIL;
}
// Particular solution of y' = A*y + g, A x-free (A = 0 allowed:
// plain quadrature). particular1 first; when it refuses, the
// integrating factor with antiderClosed, so the full integrator
// backs the first-order step too. Conditions are the formulas'
// own (denominators such as B - A or A^2 + B^2 surface through
// conditionsOf; resonance with bound values takes the
// integrating-factor branch inside particular1, never a 1/0).
inline Id Engine::particular1General(Id A, Id g) {
    if (isC(g, 0)) return cst(0);
    // Round 634: piecewise forcing goes to particular1Pw (the
    // integrating-factor path below cannot cross a step); Dirac-
    // only forcing keeps its earlier form byte-identical.
    if (scanOp(g, Op::Pw)) return particular1Pw(A, g);
    if (isC(A, 0) || boundVal(A) == 0.0) return antiderClosed(g);
    // Sum split: each term through the lean formulas instead of
    // one fat integrating-factor form for the whole sum; if a
    // term refuses, roll back and try the sum as a whole.
    if (t[g].op == Op::Add || t[g].op == Op::Sub) {
        const std::size_t condMark = conds.size();
        const Id y1 = particular1General(A, t[g].a);
        const Id y2 = y1 == NIL ? NIL : particular1General(A, t[g].b);
        if (y2 != NIL)
            return simplifyTree(t[g].op == Op::Add ? add(y1, y2)
                                                   : sub(y1, y2));
        conds.resize(condMark);
    }
    const std::size_t condMark = conds.size();
    Id yp = particular1(A, g);
    if (yp != NIL && !scanOp(yp, Op::Int)) return yp;
    conds.resize(condMark);
    const Id H = antiderClosed(mul(mk(Op::Exp, ng(mul(A, X))), g));
    if (H == NIL) return NIL;
    return simplifyTree(mul(mk(Op::Exp, mul(A, X)), H));
}
// Residual verification of a candidate particular solution:
// yp'' + a*yp' + b*yp - g must vanish (1e-7 relative to the
// largest term) at >= 3 sample points where every term is
// finite, and at every such point. With unbound parameters the
// check runs under generic temporary bindings (restored after):
// one fully passing generic instantiation proves the identity on
// an open set, while the printed conditions carry the excluded
// loci (resonance denominators, D = 0, sqrt domain). A binding
// that lands outside the domain (sqrt(D) with D < 0, a pole)
// simply yields no finite points and the next binding is tried.
inline bool Engine::verifyParticular2(Id a, Id b, Id g, Id yp) {
    if (yp == NIL || scanOp(yp, Op::Int) || hasVarY(yp)) return false;
    const Id dyp = diff(yp), ddyp = diff(dyp);
    std::vector<std::size_t> unbound;
    for (std::size_t i = 0; i < paramVals.size(); ++i)
        if (std::isnan(static_cast<double>(paramVals[i])))
            unbound.push_back(i);
    // Generic bindings: mostly positive (sqrt/log domains), first
    // two spread so a^2 - 4*b > 0 when a, b are the first
    // parameters; later sets rotate magnitudes and signs.
    static const long double sets[][8] = {
        {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
        {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L, 1.07L, 0.37L},
        {0.71L, 0.23L, 2.11L, 1.43L, 0.53L, 1.71L, 0.89L, 2.29L},
        {-2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
        {1.37L, -0.59L, 0.71L, 2.03L, 1.19L, 0.67L, 1.61L, 0.43L},
        {4.13L, 2.71L, 1.03L, 0.31L, 2.23L, 1.79L, 0.57L, 1.23L},
    };
    static const long double basePts[] = {0.3L, 0.7L, 1.1L, 1.7L, 2.63L, -0.43L};
    // Round 565: piecewise forcing/solutions must be sampled on
    // BOTH sides of every threshold (a step at pi or 10 is
    // invisible to the fixed points above).
    std::vector<Id> thresholds;
    {
        std::vector<Id> st{g, yp};
        std::unordered_map<Id, int> seen;
        while (!st.empty()) {
            const Id i = st.back(); st.pop_back();
            if (i == NIL || !seen.emplace(i, 1).second) continue;
            const Node nd = t[i];
            if (nd.op == Op::Pw) thresholds.push_back(nd.b);
            if (nd.op == Op::Dirac) thresholds.push_back(nd.a);
            if (nd.a) st.push_back(nd.a);
            if (nd.b) st.push_back(nd.b);
            if (nd.c) st.push_back(nd.c);
        }
    }
    const int nSets = unbound.empty() ? 1 : 6;
    for (int s = 0; s < nSets; ++s) {
        for (std::size_t k = 0; k < unbound.size(); ++k)
            paramVals[unbound[k]] =
                sets[s][k % 8] * (1.0L + 0.17L * static_cast<long double>(k / 8));
        std::vector<long double> pts(basePts, basePts + 6);
        for (Id th : thresholds) {
            const long double tv = evalAtL(th, 0.0L);
            if (std::isfinite(tv))
                for (long double d : {-1.13L, -0.37L, 0.37L, 1.13L})
                    pts.push_back(tv + d);
        }
        int good = 0;
        bool bad = false;
        for (long double x : pts) {
            const long double gv = evalAtL(g, x);
            const long double y0 = evalAtL(yp, x);
            const long double y1 = evalAtL(dyp, x);
            const long double y2 = evalAtL(ddyp, x);
            const long double av = evalAtL(a, x);
            const long double bv = evalAtL(b, x);
            if (!std::isfinite(gv) || !std::isfinite(y0) ||
                !std::isfinite(y1) || !std::isfinite(y2) ||
                !std::isfinite(av) || !std::isfinite(bv))
                continue;
            const long double resid = y2 + av * y1 + bv * y0 - gv;
            const long double scale =
                std::max({1.0L, std::fabs(gv), std::fabs(y2),
                          std::fabs(av * y1), std::fabs(bv * y0)});
            if (std::fabs(resid) > 1e-7L * scale) { bad = true; break; }
            ++good;
        }
        for (std::size_t k : unbound)
            paramVals[k] = std::numeric_limits<long double>::quiet_NaN();
        if (!bad && good >= 3) return true;
    }
    return false;
}
// Round 564 (heavy pass, item 4 part 2): undetermined coefficients
// for exponential-polynomial-trig forcing, as a fallback inside
// particular2 (never shadowing the factorisation / variation-of-
// parameters forms). Scope: g a sum of terms
//   c * x^k * exp(mu*x) * {cos, sin}(om*x)   (k <= 6)
// with c, mu, om x-free (numeric or symbolic), hyperbolic factors
// expanded to exponentials, phase shifts expanded by angle
// addition. Per (mu, om) group the ansatz is
//   y = exp(mu*x) * (P(x) cos(om*x) + Q(x) sin(om*x)),
// and with al = mu^2 - om^2 + a*mu + b, be = om*(2*mu + a),
// c1 = 2*mu + a the operator acts as
//   L y / exp(mu*x) = [al*P + be*Q + c1*P' + 2*om*Q' + P''] cos
//                   + [-be*P + al*Q - 2*om*P' + c1*Q' + Q''] sin,
// so coefficients solve top-down in 2x2 blocks. Generic case
// (al, be not both identically zero): det = al^2 + be^2 in the
// denominator, i.e. the printed condition is exactly the
// non-resonance locus char(mu + i*om) != 0. Identical resonance
// al = be = 0 (bound, or symbolic folding to 0, e.g.
// dsolve2(0, omega^2, cos(omega*x))): the ansatz gains a factor x
// (simple root, block matrix [[c1, 2*om], [-2*om, c1]], condition
// c1^2 + 4*om^2 != 0), or x^2 at a double root (om = c1 = 0).
// The candidate still passes verifyParticular2 in particular2.
inline Id Engine::particular2UC(Id a, Id b, Id g) {
    struct Atom { Id coeff; int k; Id mu; Id om; int kind; };  // kind 1 cos, 2 sin
    std::vector<Atom> atoms;
    // Flatten g into signed terms.
    std::vector<std::pair<Id, int>> terms;
    std::function<bool(Id, int)> splitTerms = [&](Id f, int sign) -> bool {
        if (t[f].op == Op::Add)
            return splitTerms(t[f].a, sign) && splitTerms(t[f].b, sign);
        if (t[f].op == Op::Sub)
            return splitTerms(t[f].a, sign) && splitTerms(t[f].b, -sign);
        if (t[f].op == Op::Neg) return splitTerms(t[f].a, -sign);
        terms.push_back({f, sign});
        return terms.size() <= 12;
    };
    if (!splitTerms(g, 1)) return NIL;
    for (const auto& [term, sign] : terms) {
        // Flatten multiplicative factors; x-free parts into coeff.
        std::vector<Id> fac;
        Id coeff = cst(sign);
        std::function<bool(Id)> collect = [&](Id f) -> bool {
            const Node nd = t[f];
            if (!nd.hasX) { coeff = mul(coeff, f); return true; }
            switch (nd.op) {
                case Op::Mul: return collect(nd.a) && collect(nd.b);
                case Op::Div:
                    if (t[nd.b].hasX) return false;
                    coeff = dv(coeff, nd.b);
                    return collect(nd.a);
                case Op::Neg: coeff = ng(coeff); return collect(nd.a);
                default: fac.push_back(f); return fac.size() <= 6;
            }
        };
        if (!collect(term)) return NIL;
        int k = 0;
        Id mu = cst(0), om = cst(0), phase = cst(0);
        int trig = 0;                       // 0 none, 1 cos, 2 sin
        bool haveHyp = false, hypCosh = false;
        Id hypA = cst(0), hypD = cst(0);
        for (Id f : fac) {
            const Node nd = t[f];
            Id A, D;
            if (f == X) { ++k; continue; }
            if (nd.op == Op::PowI && nd.a == X && nd.n >= 0) { k += nd.n; continue; }
            if (nd.op == Op::Exp && linParam(nd.a, A, D)) {
                mu = add(mu, A);
                coeff = mul(coeff, mk(Op::Exp, D));
                continue;
            }
            if ((nd.op == Op::Sin || nd.op == Op::Cos) && trig == 0 &&
                linParam(nd.a, A, D)) {
                trig = nd.op == Op::Cos ? 1 : 2;
                om = A; phase = D;
                continue;
            }
            if ((nd.op == Op::Sinh || nd.op == Op::Cosh) && !haveHyp &&
                linParam(nd.a, A, D)) {
                haveHyp = true; hypCosh = nd.op == Op::Cosh;
                hypA = A; hypD = D;
                continue;
            }
            return NIL;
        }
        if (k > 6) return NIL;
        // Base atoms before the hyperbolic split: angle addition
        // cos(om*x+ph) = cos(ph) cos(om*x) - sin(ph) sin(om*x),
        // sin(om*x+ph) = sin(ph) cos(om*x) + cos(ph) sin(om*x).
        std::vector<Atom> base;
        if (trig == 0) {
            base.push_back({coeff, k, mu, cst(0), 1});
        } else if (isC(phase, 0)) {
            base.push_back({coeff, k, mu, om, trig});
        } else if (trig == 1) {
            base.push_back({mul(coeff, mk(Op::Cos, phase)), k, mu, om, 1});
            base.push_back({ng(mul(coeff, mk(Op::Sin, phase))), k, mu, om, 2});
        } else {
            base.push_back({mul(coeff, mk(Op::Sin, phase)), k, mu, om, 1});
            base.push_back({mul(coeff, mk(Op::Cos, phase)), k, mu, om, 2});
        }
        for (Atom at : base) {
            if (!haveHyp) { atoms.push_back(at); continue; }
            // cosh(u) = (e^u + e^-u)/2, sinh(u) = (e^u - e^-u)/2.
            Atom up = at, dn = at;
            up.mu = add(at.mu, hypA);
            up.coeff = dv(mul(at.coeff, mk(Op::Exp, hypD)), cst(2));
            dn.mu = sub(at.mu, hypA);
            dn.coeff = dv(mul(at.coeff, mk(Op::Exp, ng(hypD))), cst(2));
            if (!hypCosh) dn.coeff = ng(dn.coeff);
            atoms.push_back(up);
            atoms.push_back(dn);
        }
        if (atoms.size() > 24) return NIL;
    }
    // Group by (mu, om); rhs[k] = {cos coeff, sin coeff}.
    struct Group { Id mu, om; std::map<int, std::pair<Id, Id>> rhs; int kmax = 0; };
    std::map<std::string, Group> groups;
    for (Atom at : atoms) {
        at.mu = simplifyTree(at.mu);
        at.om = simplifyTree(at.om);
        if (boundVal(at.om) == 0.0) {          // cos(0)=1, sin(0)=0
            if (at.kind == 2) continue;
            at.om = cst(0);
        } else if (boundVal(at.om) < 0.0) {     // cos even, sin odd
            at.om = ng(at.om);
            if (at.kind == 2) at.coeff = ng(at.coeff);
        }
        Group& gr = groups[toString(at.mu) + "|" + toString(at.om)];
        gr.mu = at.mu; gr.om = at.om;
        auto& slot = gr.rhs.try_emplace(at.k, cst(0), cst(0)).first->second;
        if (at.kind == 1) slot.first = add(slot.first, at.coeff);
        else slot.second = add(slot.second, at.coeff);
        gr.kmax = std::max(gr.kmax, at.k);
    }
    if (groups.empty()) return NIL;
    auto isZero = [&](Id e) { return isC(e, 0) || boundVal(e) == 0.0; };
    Id yp = cst(0);
    for (auto& [key, gr] : groups) {
        const Id mu = gr.mu, om = gr.om;
        // Build al/be/c1 without literal zero terms: PowI(0, 2)
        // inside a sum can block simplifyTree from folding an
        // identically-zero resonance (al = -omega^2 + omega^2).
        auto sq = [&](Id e) { return isC(e, 0) ? cst(0) : ipw(e, 2); };
        Id al = b;
        if (!isC(mu, 0)) al = add(al, add(sq(mu), mul(a, mu)));
        if (!isC(om, 0)) al = sub(al, sq(om));
        // expandPoly collects like terms (simplifyTree alone does
        // not fold omega^2 - omega^2), so identical resonance
        // al = be = 0 is recognised symbolically.
        al = simplifyTree(expandPoly(al));
        const Id c1 = simplifyTree(expandPoly(
            isC(mu, 0) ? a : add(mul(cst(2), mu), a)));
        const Id be = simplifyTree(isC(om, 0) || isC(c1, 0)
                                       ? cst(0)
                                       : expandPoly(mul(om, c1)));
        const int K = gr.kmax;
        // Unknowns p[m..K+m], q[m..K+m]; equations at levels 0..K.
        const bool resonant = isZero(al) && isZero(be);
        const bool dbl = resonant && isZero(c1) && isZero(om);
        const int m = dbl ? 2 : (resonant ? 1 : 0);
        std::vector<Id> p(static_cast<std::size_t>(K + m + 3), cst(0));
        std::vector<Id> q(static_cast<std::size_t>(K + m + 3), cst(0));
        auto rhsAt = [&](int j, int which) -> Id {
            auto it = gr.rhs.find(j);
            if (it == gr.rhs.end()) return cst(0);
            return which == 0 ? it->second.first : it->second.second;
        };
        if (m == 0) {
            const Id det = simplifyTree(add(sq(al), sq(be)));
            if (isZero(det)) return NIL;
            for (int j = K; j >= 0; --j) {
                const Id rc = sub(rhsAt(j, 0),
                    add(add(mul(mul(c1, cst(j + 1)), p[static_cast<std::size_t>(j + 1)]),
                            mul(mul(mul(cst(2), om), cst(j + 1)), q[static_cast<std::size_t>(j + 1)])),
                        mul(cst((j + 2) * (j + 1)), p[static_cast<std::size_t>(j + 2)])));
                const Id rs = sub(rhsAt(j, 1),
                    add(add(ng(mul(mul(mul(cst(2), om), cst(j + 1)), p[static_cast<std::size_t>(j + 1)])),
                            mul(mul(c1, cst(j + 1)), q[static_cast<std::size_t>(j + 1)])),
                        mul(cst((j + 2) * (j + 1)), q[static_cast<std::size_t>(j + 2)])));
                p[static_cast<std::size_t>(j)] =
                    simplifyTree(dv(sub(mul(al, rc), mul(be, rs)), det));
                q[static_cast<std::size_t>(j)] =
                    simplifyTree(dv(add(mul(be, rc), mul(al, rs)), det));
            }
        } else if (m == 1) {
            const Id det = simplifyTree(add(sq(c1),
                                            mul(cst(4), sq(om))));
            if (isZero(det)) return NIL;
            for (int j = K; j >= 0; --j) {
                const Id rc = sub(rhsAt(j, 0),
                    mul(cst((j + 2) * (j + 1)), p[static_cast<std::size_t>(j + 2)]));
                const Id rs = sub(rhsAt(j, 1),
                    mul(cst((j + 2) * (j + 1)), q[static_cast<std::size_t>(j + 2)]));
                const Id den = mul(cst(j + 1), det);
                p[static_cast<std::size_t>(j + 1)] = simplifyTree(
                    dv(sub(mul(c1, rc), mul(mul(cst(2), om), rs)), den));
                q[static_cast<std::size_t>(j + 1)] = simplifyTree(
                    dv(add(mul(mul(cst(2), om), rc), mul(c1, rs)), den));
            }
        } else {
            for (int j = K; j >= 0; --j) {
                p[static_cast<std::size_t>(j + 2)] =
                    simplifyTree(dv(rhsAt(j, 0), cst((j + 2) * (j + 1))));
                q[static_cast<std::size_t>(j + 2)] =
                    simplifyTree(dv(rhsAt(j, 1), cst((j + 2) * (j + 1))));
            }
        }
        Id P = cst(0), Q = cst(0);
        for (int j = m; j <= K + m; ++j) {
            if (!isC(p[static_cast<std::size_t>(j)], 0))
                P = add(P, mul(p[static_cast<std::size_t>(j)], ipw(X, j)));
            if (!isC(q[static_cast<std::size_t>(j)], 0))
                Q = add(Q, mul(q[static_cast<std::size_t>(j)], ipw(X, j)));
        }
        Id term = mul(P, mk(Op::Cos, mul(om, X)));
        if (!isC(Q, 0)) term = add(term, mul(Q, mk(Op::Sin, mul(om, X))));
        if (!isC(mu, 0)) term = mul(mk(Op::Exp, mul(mu, X)), term);
        yp = add(yp, term);
    }
    return simplifyTree(yp);
}
// Particular solution of y'' + a*y' + b*y = g for elementary g
// beyond the polynomial scope. Bound a, b: real roots factor the
// operator, (D - r1)(D - r2) y = g, solved as two first-order
// steps (resonance is automatic: g = exp(r*x) gains the x
// factor in the integrating-factor step); complex roots use
// variation of parameters on the real basis e^{al x} cos/sin(be x),
// Wronskian be*e^{2 al x}. Symbolic a, b: the same factorisation
// with r1, r2 = (-a -+ sqrt(a^2 - 4b))/2, then variation of
// parameters on exp(r1 x), exp(r2 x) (Wronskian (r2 - r1)
// e^{-a x}); conditions D != 0 (registered with the homogeneous
// basis) and the step denominators (resonance loci) apply, and
// sqrt(D) carries D >= 0 for the real form. The candidate is
// accepted only after residual verification; on refusal every
// condition registered along the way rolls back.
// Homogeneous basis of y'' + a*y' + b*y = 0 (shared by dsolve2
// and the piecewise particular below). Symbolic a, b: distinct-
// root basis, D != 0 registered, D >= 0 inferred from sqrt(D).
inline void Engine::homogBasis2(Id a, Id b, Id& phi1, Id& phi2) {
    const double av = boundVal(a), bv = boundVal(b);
    if (std::isfinite(av) && std::isfinite(bv)) {
        const double D = av * av - 4.0 * bv;
        if (D > 0.0) {
            const double sq = std::sqrt(D);
            phi1 = mk(Op::Exp, mul(cst((-av - sq) / 2.0), X));
            phi2 = mk(Op::Exp, mul(cst((-av + sq) / 2.0), X));
        } else if (D == 0.0) {
            phi1 = mk(Op::Exp, mul(cst(-av / 2.0), X));
            phi2 = mul(X, phi1);
        } else {
            const double al = -av / 2.0, be = std::sqrt(-D) / 2.0;
            const Id e = mk(Op::Exp, mul(cst(al), X));
            phi1 = mul(e, mk(Op::Cos, mul(cst(be), X)));
            phi2 = mul(e, mk(Op::Sin, mul(cst(be), X)));
        }
    } else {
        const Id D = sub(ipw(a, 2), mul(cst(4), b));
        addCond(0, D);
        const Id sq = mk(Op::Sqrt, D);
        const Id r1 = dv(sub(ng(a), sq), cst(2));
        const Id r2 = dv(sub(sq, a), cst(2));
        phi1 = mk(Op::Exp, mul(r1, X));
        phi2 = mk(Op::Exp, mul(r2, X));
    }
}
// Round 565 (heavy pass, item 4 part 3): piecewise (Heaviside)
// forcing in dsolve2. g splits into signed terms; a term whose
// Pw nodes share one threshold t reads A(x) for x < t and B(x)
// after, and its particular is ypA + H(x-t)*adj, where adj is a
// particular of B-A adjusted to zero initial data at t (so y and
// y' stay continuous across the step; the ODE holds a.e., the
// jump of g at t being the only singularity). Terms without Pw
// and the branch forcings recurse into particular2 (Pw-free or
// nested thresholds). This also keeps antiderClosed away from
// Pw sums, which segfaulted (dsolve2(0,4,H(x-3)+H(x-1))).
// Acceptance only via verifyParticular2, now sampling both
// sides of every threshold.
// Round 566 (heavy pass, item 4 part 4): DiracDelta forcing.
// diracCoeff reads a term as coeff * delta(x-th): products and
// quotients with a factor f(x) use f(x)*delta(x-th) = f(th)*
// delta(x-th) (f continuous at th, checked by a finite substAt;
// a piecewise factor refuses, its value at th being a convention,
// not a limit). Anything else containing a delta (delta^2,
// sin(delta), two deltas multiplied) refuses.
inline bool Engine::diracCoeff(Id term, Id& coeff, Id& th) {
    std::function<bool(Id, Id&)> rec = [&](Id i, Id& c) -> bool {
        const Node nd = t[i];
        if (nd.op == Op::Dirac) { c = cst(1); th = nd.a; return true; }
        if (nd.op == Op::Neg) {
            if (!rec(nd.a, c)) return false;
            c = ng(c);
            return true;
        }
        if (nd.op == Op::Mul) {
            const bool da = scanOp(nd.a, Op::Dirac);
            const bool db = scanOp(nd.b, Op::Dirac);
            if (da == db) return false;
            const Id f = da ? nd.b : nd.a;
            if (scanOp(f, Op::Pw) || hasVarY(f)) return false;
            if (!rec(da ? nd.a : nd.b, c)) return false;
            const Id fv = t[f].hasX ? substAt(f, th) : f;
            if (fv == NIL) return false;
            c = mul(c, fv);
            return true;
        }
        if (nd.op == Op::Div) {
            if (!scanOp(nd.a, Op::Dirac) || scanOp(nd.b, Op::Dirac) ||
                scanOp(nd.b, Op::Pw) || hasVarY(nd.b)) return false;
            if (!rec(nd.a, c)) return false;
            const Id fv = t[nd.b].hasX ? substAt(nd.b, th) : nd.b;
            if (fv == NIL || isC(fv, 0)) return false;
            c = dv(c, fv);
            return true;
        }
        return false;
    };
    if (!rec(term, coeff)) return false;
    coeff = simplifyTree(coeff);
    return true;
}
// Antiderivative of a sum containing delta terms: each
// coeff*delta(x-th) integrates to coeff*H(x-th) (the step; the
// value at th is the right limit, a convention), other terms go
// through the usual antiderivative route (param selects
// antiderParam). A term with a delta in a non-coefficient
// position refuses (NIL) rather than falling to quadrature,
// which would silently drop the mass (delta evaluates to 0
// a.e.). Piecewise terms delegate, so a delta inside a branch
// is reached through the branch antiderivative.
inline Id Engine::diracAntider(Id f, int depth, bool param) {
    std::vector<std::pair<Id, int>> terms;
    std::function<bool(Id, int)> splitTerms = [&](Id g, int sign) -> bool {
        if (t[g].op == Op::Add)
            return splitTerms(t[g].a, sign) && splitTerms(t[g].b, sign);
        if (t[g].op == Op::Sub)
            return splitTerms(t[g].a, sign) && splitTerms(t[g].b, -sign);
        if (t[g].op == Op::Neg) return splitTerms(t[g].a, -sign);
        terms.push_back({g, sign});
        return terms.size() <= 12;
    };
    if (!splitTerms(f, 1)) return NIL;
    Id total = cst(0);
    for (const auto& [term, sign] : terms) {
        Id F = NIL, coeff, th;
        if (diracCoeff(term, coeff, th)) {
            F = mul(coeff, piecewiseNode(cst(0), th, cst(1)));
        } else if (scanOp(term, Op::Dirac) && !scanOp(term, Op::Pw)) {
            return NIL;
        } else {
            F = param ? antiderParam(term, depth + 1)
                      : antider(term, depth + 1);
        }
        if (F == NIL) return NIL;
        total = sign > 0 ? add(total, F) : sub(total, F);
    }
    return simplifyTree(total);
}
inline Id Engine::particular2Pw(Id a, Id b, Id g) {
    const std::size_t condMark = conds.size();
    std::vector<std::pair<Id, int>> terms;
    std::function<bool(Id, int)> splitTerms = [&](Id f, int sign) -> bool {
        if (t[f].op == Op::Add)
            return splitTerms(t[f].a, sign) && splitTerms(t[f].b, sign);
        if (t[f].op == Op::Sub)
            return splitTerms(t[f].a, sign) && splitTerms(t[f].b, -sign);
        if (t[f].op == Op::Neg) return splitTerms(t[f].a, -sign);
        terms.push_back({f, sign});
        return terms.size() <= 12;
    };
    if (!splitTerms(g, 1)) return NIL;
    Id total = cst(0);
    for (const auto& [term, sign] : terms) {
        Id yp = NIL;
        Id dCoeff, dTh;
        if (diracCoeff(term, dCoeff, dTh)) {
            // Impulse response: yp = H(x-th)*adj with adj a
            // homogeneous combination, adj(th) = 0 (y continuous)
            // and adj'(th) = coeff (the y' jump that puts
            // coeff*delta(x-th) into y''). The a.e. residual
            // check cannot see the jump, so when everything is
            // bound it is also checked numerically here; the
            // symbolic case is the exact Cramer identity.
            Id phi1, phi2;
            homogBasis2(a, b, phi1, phi2);
            const Id p10 = substAt(phi1, dTh), p20 = substAt(phi2, dTh);
            const Id d10 = substAt(diff(phi1), dTh);
            const Id d20 = substAt(diff(phi2), dTh);
            if (p10 != NIL && p20 != NIL && d10 != NIL && d20 != NIL) {
                const std::vector<Id> M{p10, p20, d10, d20};
                const std::vector<Id> rhs{cst(0), dCoeff};
                const Id adj = simplifyTree(add(
                    mul(cramerParam(M, rhs, 2, 1, false), phi1),
                    mul(cramerParam(M, rhs, 2, 2, false), phi2)));
                const double thv = boundVal(dTh), cv = boundVal(dCoeff);
                bool jumpOk = true;
                if (std::isfinite(thv) && std::isfinite(cv)) {
                    const long double yv = evalAtL(adj, thv);
                    const long double dyv = evalAtL(diff(adj), thv);
                    const long double tol =
                        1e-7L * std::max(1.0L, std::abs((long double)cv));
                    jumpOk = std::isfinite(yv) && std::isfinite(dyv) &&
                             std::abs(yv) <= tol &&
                             std::abs(dyv - (long double)cv) <= tol;
                }
                if (jumpOk) yp = piecewiseNode(cst(0), dTh, adj);
            }
        } else if (scanOp(term, Op::Dirac) && !scanOp(term, Op::Pw)) {
            conds.resize(condMark);
            return NIL;
        } else if (!scanOp(term, Op::Pw)) {
            yp = isC(term, 0) ? cst(0) : particular2(a, b, term);
        } else {
            // Single shared threshold?
            Id th = NIL;
            bool ok = true;
            std::vector<Id> st{term};
            std::unordered_map<Id, int> seen;
            while (!st.empty() && ok) {
                const Id i = st.back(); st.pop_back();
                if (!seen.emplace(i, 1).second) continue;
                const Node nd = t[i];
                if (nd.op == Op::Pw) {
                    if (th == NIL) th = nd.b;
                    else if (!sameTree(th, nd.b)) ok = false;
                }
                if (nd.a) st.push_back(nd.a);
                if (nd.b) st.push_back(nd.b);
                if (nd.c) st.push_back(nd.c);
            }
            if (!ok || th == NIL) { conds.resize(condMark); return NIL; }
            std::function<Id(Id, int)> substPw = [&](Id i, int side) -> Id {
                const Node nd = t[i];
                if (nd.op == Op::Pw && sameTree(nd.b, th))
                    return substPw(side == 0 ? nd.a : nd.c, side);
                if (!nd.a && !nd.b && !nd.c) return i;
                return mk(nd.op, nd.a ? substPw(nd.a, side) : Id{0},
                          nd.b ? substPw(nd.b, side) : Id{0},
                          nd.c ? substPw(nd.c, side) : Id{0}, nd.n);
            };
            const Id left = substPw(term, 0), right = substPw(term, 1);
            const Id ypL = isC(left, 0) ? cst(0) : particular2(a, b, left);
            const Id d = sub(right, left);
            const Id ypD = ypL == NIL ? NIL
                         : isC(d, 0) ? cst(0) : particular2(a, b, d);
            if (ypD != NIL) {
                Id phi1, phi2;
                homogBasis2(a, b, phi1, phi2);
                const Id p10 = substAt(phi1, th), p20 = substAt(phi2, th);
                const Id d10 = substAt(diff(phi1), th);
                const Id d20 = substAt(diff(phi2), th);
                const Id y0 = substAt(ypD, th), dy0 = substAt(diff(ypD), th);
                if (p10 != NIL && p20 != NIL && d10 != NIL && d20 != NIL &&
                    y0 != NIL && dy0 != NIL) {
                    const std::vector<Id> M{p10, p20, d10, d20};
                    const std::vector<Id> rhs{y0, dy0};
                    const Id adj = sub(sub(ypD, mul(cramerParam(M, rhs, 2, 1, false), phi1)),
                                       mul(cramerParam(M, rhs, 2, 2, false), phi2));
                    yp = add(ypL, piecewiseNode(cst(0), th, simplifyTree(adj)));
                }
            }
        }
        if (yp == NIL) { conds.resize(condMark); return NIL; }
        total = sign > 0 ? add(total, yp) : sub(total, yp);
    }
    total = simplifyTree(total);
    if (verifyParticular2(a, b, g, total)) return total;
    conds.resize(condMark);
    return NIL;
}
inline Id Engine::particular2(Id a, Id b, Id g) {
    if (scanOp(g, Op::Pw) || scanOp(g, Op::Dirac))
        return particular2Pw(a, b, g);
    const std::size_t condMark = conds.size();
    const double av = boundVal(a), bv = boundVal(b);
    Id yp = NIL;
    if (std::isfinite(av) && std::isfinite(bv)) {
        const double D = av * av - 4.0 * bv;
        if (D >= 0.0) {
            const double sq = std::sqrt(D);
            const Id u = particular1General(cst((-av - sq) / 2.0), g);
            if (u != NIL)
                yp = particular1General(cst((-av + sq) / 2.0), u);
        } else {
            const double al = -av / 2.0, be = std::sqrt(-D) / 2.0;
            const Id decay = mk(Op::Exp, mul(cst(-al), X));
            const Id I1 = antiderClosed(
                mul(decay, mul(mk(Op::Sin, mul(cst(be), X)), g)));
            const Id I2 = I1 == NIL ? NIL : antiderClosed(
                mul(decay, mul(mk(Op::Cos, mul(cst(be), X)), g)));
            if (I2 != NIL) {
                const Id grow = mk(Op::Exp, mul(cst(al), X));
                yp = dv(mul(grow,
                            sub(mul(mk(Op::Sin, mul(cst(be), X)), I2),
                                mul(mk(Op::Cos, mul(cst(be), X)), I1))),
                        cst(be));
            }
        }
    } else {
        const Id D = sub(ipw(a, 2), mul(cst(4), b));
        const Id sq = mk(Op::Sqrt, D);
        const Id r1 = dv(sub(ng(a), sq), cst(2));
        const Id r2 = dv(sub(sq, a), cst(2));
        const Id u = particular1General(r1, g);
        if (u != NIL) yp = particular1General(r2, u);
        if (yp == NIL) {
            conds.resize(condMark);
            const Id I1 = antiderClosed(
                mul(mk(Op::Exp, ng(mul(r1, X))), g));
            const Id I2 = I1 == NIL ? NIL : antiderClosed(
                mul(mk(Op::Exp, ng(mul(r2, X))), g));
            if (I2 != NIL)
                yp = dv(sub(mul(mk(Op::Exp, mul(r2, X)), I2),
                            mul(mk(Op::Exp, mul(r1, X)), I1)),
                        sub(r2, r1));
        }
    }
    // Round 564: undetermined coefficients for
    // exponential-polynomial-trig forcing (parametric frequency /
    // hyperbolic / symbolic resonance) as a second candidate,
    // only after the routes above refused or produced a form the
    // residual check cannot verify (e.g. sqrt(D) with D < 0 under
    // every generic binding).
    for (int attempt = 0; attempt < 2; ++attempt) {
        if (attempt == 1) {
            conds.resize(condMark);
            yp = particular2UC(a, b, g);
        }
        if (yp == NIL) continue;
        yp = simplifyTree(yp);
        const Id lean = leanTree(yp);
        if (verifyParticular2(a, b, g, lean)) return lean;
        if (verifyParticular2(a, b, g, yp)) return yp;
    }
    conds.resize(condMark);
    return NIL;
}

// Round 569 (heavy pass, item 4 part 7): opening of the nonlinear
// first-order block (8,508 Abbasi cases, where the 80% target
// lives). Two explicit families, both accepted only after numeric
// residual verification of the returned general solution:
//  (a) variable-coefficient linear y' = A(x)*y + g(x): integrating
//      factor exp(-int A) with antiderClosed on both integrals;
//  (b) Bernoulli y' = P(x)*y + Q(x)*y^n, n numeric constant,
//      n != 0, 1: v = y^(1-n) is linear with A = (1-n)*P,
//      g = (1-n)*Q, solved by (a); y = v^(1/(1-n)) is the principal
//      real branch (defined where that power is; the equilibrium
//      y = 0 for n > 0 and sign branches of even roots are not in
//      the printed form). P = 0 (separable power y' = Q(x)*y^n)
//      included. Coefficients may carry parameters; the integrals
//      must close in antiderClosed's scope.
// Residual check y' - f(x, y) = 0 at sample points, under generic
// parameter bindings when parameters are unbound (C1 included),
// same pattern as verifyParticular2: one fully passing generic
// instantiation proves the identity on an open set; points where
// either side is not finite (branch/domain) are skipped, at least
// 3 finite points must pass in one binding set.
inline bool Engine::verifyDsolve1(Id f, Id sol) {
    if (sol == NIL || scanOp(sol, Op::Int) || hasVarY(sol)) return false;
    const Id dsol = diff(sol);
    const Id fval = substVar(f, 1, sol);
    std::vector<std::size_t> unbound;
    for (std::size_t i = 0; i < paramVals.size(); ++i)
        if (std::isnan(static_cast<double>(paramVals[i])))
            unbound.push_back(i);
    static const long double sets[][8] = {
        {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
        {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L, 1.07L, 0.37L},
        {0.71L, 0.23L, 2.11L, 1.43L, 0.53L, 1.71L, 0.89L, 2.29L},
        {-2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
        {1.37L, -0.59L, 0.71L, 2.03L, 1.19L, 0.67L, 1.61L, 0.43L},
        {4.13L, 2.71L, 1.03L, 0.31L, 2.23L, 1.79L, 0.57L, 1.23L},
        // Round 653: appended last, so every earlier
        // acceptance is byte-identical. In all sets above
        // |first parameter| > |second|, so a stated branch
        // condition relating the two the other way (the
        // q^2 > p^2 of a*cos(y) - b, where a registers
        // before b) had no in-domain binding at all and
        // the condition-aware retry skipped every point.
        {0.73L, 2.31L, 0.41L, 1.87L, 0.97L, 2.63L, 1.53L, 1.31L},
    };
    static const long double pts[] = {0.3L, 0.7L, 1.1L, 1.7L,
                                      2.63L, -0.43L, 0.13L, 3.1L};
    const int nSets = unbound.empty() ? 1 : 7;
    // Round 589: strict pass first (every earlier acceptance is
    // byte-identical), then a condition-aware retry. Principal-
    // branch inversions (asin Phi, sqrt Phi, ln|U+sqrt(U^2+k)|,
    // the x > 0 homogeneous branch) state their domain in conds,
    // but the strict grid also samples outside that domain,
    // where the printed form is not claimed to solve f, and one
    // such point used to reject the whole solution. The retry
    // skips grid points violating the current explicit
    // conditions; conditions mentioning VarY are ignored here
    // because inner dispatches reuse the VarY slot for their own
    // unknown (v = y/x and friends), so their meaning at this
    // level is not the printed y. At least 3 finite, in-domain
    // points must still pass under one generic binding.
    const auto condSnap = conds;
    // Round 656 (heavy pass, item 4 part 90): third pass on an
    // extended x-grid, only after both passes above fail, so
    // every earlier acceptance is byte-identical. Equations
    // whose real domain excludes the standard grid (the
    // x/(2*y*sqrt(x^2-16)) shape, |x| > 4) produced correct
    // candidates that could not gather 3 finite points and
    // refused. The third pass samples only new |x| > 4 points
    // under the same condition-aware rule and requires
    // >= 5 finite passing points, all of them new (more
    // than the standard passes: the extended grid is wider
    // and branch-local forms can pass a whole sign side --
    // the grid has only 4 negative points, so >= 5 forces
    // both signs). A first version that also counted
    // standard-grid points let a branch-local form (valid
    // only near x = -0.9, garbage elsewhere, Abbasi idx
    // 5132) gather its 3 points across the two grids, and
    // on the extended grid alone it passes all 4 negative
    // points (long double does not overflow where double
    // does), so the >= 5 bar is what keeps it refused;
    // external verification rejected it either way.
    static const long double ptsExt[] = {
        5.31L, -5.73L, 9.17L, 4.37L, -4.61L, 6.83L, -7.29L,
        12.7L, -12.3L};
    for (int aware = 0; aware < 3; ++aware) {
        if (aware == 1 && condSnap.empty()) continue;
        const long double* grid = aware < 2 ? pts : ptsExt;
        const std::size_t nGrid =
            aware < 2 ? sizeof(pts) / sizeof(pts[0])
                      : sizeof(ptsExt) / sizeof(ptsExt[0]);
        for (int s = 0; s < nSets; ++s) {
            for (std::size_t k = 0; k < unbound.size(); ++k)
                paramVals[unbound[k]] =
                    sets[s][k % 8] *
                    (1.0L + 0.17L * static_cast<long double>(k / 8));
            int good = 0;
            bool bad = false;
            for (std::size_t gi = 0; gi < nGrid; ++gi) {
                const long double x = grid[gi];
                if (aware) {
                    bool inDomain = true;
                    for (const auto& c : condSnap) {
                        if (hasVarY(c.e) ||
                            (c.lo && hasVarY(c.lo)) ||
                            (c.hi && hasVarY(c.hi)))
                            continue;
                        const long double v = evalAtL(c.e, x);
                        if (!std::isfinite(v)) {
                            inDomain = false;
                            break;
                        }
                        if (c.kind == 0 && v == 0.0L)
                            inDomain = false;
                        else if (c.kind == 1 && v < -1e-9L)
                            inDomain = false;
                        else if (c.kind == 2 && v <= 0.0L)
                            inDomain = false;
                        else if (c.kind == 3) {
                            const long double lo =
                                c.lo ? evalAtL(c.lo, x) : -1e300L;
                            const long double hi =
                                c.hi ? evalAtL(c.hi, x) : 1e300L;
                            if (!std::isfinite(lo) ||
                                !std::isfinite(hi) ||
                                v < lo - 1e-9L || v > hi + 1e-9L)
                                inDomain = false;
                        }
                        if (!inDomain) break;
                    }
                    if (!inDomain) continue;
                }
                const long double dv = evalAtL(dsol, x);
                const long double fv = evalAtL(fval, x);
                if (!std::isfinite(dv) || !std::isfinite(fv))
                    continue;
                const long double scale =
                    std::max({1.0L, std::fabs(dv), std::fabs(fv)});
                if (std::fabs(dv - fv) > 1e-7L * scale) {
                    bad = true;
                    break;
                }
                ++good;
            }
            for (std::size_t k : unbound)
                paramVals[k] =
                    std::numeric_limits<long double>::quiet_NaN();
            if (!bad && good >= (aware == 2 ? 5 : 3))
                return true;
        }
    }
    return false;
}
// Homogeneous factor exp(int A) and a particular solution of
// y' = A*y + g (A, g y-free, A may depend on x) by integrating
// factor; false (conditions rolled back by caller) when either
// integral does not close.
// Round 609 (heavy pass, item 4 part 47): series pool -- when
// F = int A carries a ln term (A = -1/x gives F = -ln|x|), the
// integrating-factor integrand exp(-F)*g arrives spelled
// exp(ln|x|)*g and antiderClosed refuses it, although the
// folded spelling (x*g, here tan x) closes elementarily: 7 of
// the 13 first-order refusals left in the Abbasi 4.7 pool are
// this shape (y' = (-y + tan x)/x, (-x^3 y + 1)/x^4, ...).
// Fold exp(c*ln|u| + rest) -> u^c*exp(rest) in the integrand
// (same fold dsolve2Var applies in its antiderTry; u^c is the
// branch whose integral is the general solution on each side
// of u = 0, and every caller residual-verifies the returned
// solution against the original equation). Only when F
// actually contains a ln node, with the unfolded integrand as
// fallback, so earlier forms stay byte-identical.
inline bool Engine::linear1Var(Id A, Id g, Id& homog, Id& yp) {
    const Id F = antiderClosed(A);
    if (F == NIL) return false;
    homog = mk(Op::Exp, F);
    if (isC(g, 0)) { yp = cst(0); return true; }
    // exp(c*ln|u|) is |u|^c, not u^c: for odd integer c the
    // folded integrand differs by sign(u), so its integral H
    // needs the same sign factor back (d/dx[sign(u)*H] =
    // sign(u)*H' away from u = 0); without it residual
    // verification rightly rejects the x < 0 branch.
    std::vector<Id> signBases;
    std::function<Id(Id)> foldExpLn = [&](Id e) -> Id {
        const Node nd = t[e];
        if (nd.op == Op::Exp) {
            std::vector<std::pair<Id, int>> terms;
            std::function<bool(Id, int)> split =
                [&](Id f, int sign) -> bool {
                if (t[f].op == Op::Add)
                    return split(t[f].a, sign) && split(t[f].b, sign);
                if (t[f].op == Op::Sub)
                    return split(t[f].a, sign) && split(t[f].b, -sign);
                if (t[f].op == Op::Neg) return split(t[f].a, -sign);
                terms.push_back({f, sign});
                return terms.size() <= 8;
            };
            if (split(nd.a, 1)) {
                Id rest = cst(0), prod = cst(1);
                bool folded = false;
                for (auto [term, sign] : terms) {
                    Id coeff = cst(sign), base = NIL;
                    bool ok = true;
                    std::function<void(Id, int)> walk =
                        [&](Id f, int inv) {
                        if (!ok) return;
                        if (!t[f].hasX) {
                            coeff = inv ? dv(coeff, f)
                                        : mul(coeff, f);
                            return;
                        }
                        const Node fn = t[f];
                        if (fn.op == Op::Ln && base == NIL && !inv) {
                            base = t[fn.a].op == Op::Abs
                                       ? t[fn.a].a : fn.a;
                            return;
                        }
                        if (fn.op == Op::Mul) {
                            walk(fn.a, inv); walk(fn.b, inv);
                            return;
                        }
                        if (fn.op == Op::Div) {
                            walk(fn.a, inv); walk(fn.b, inv ^ 1);
                            return;
                        }
                        if (fn.op == Op::Neg) {
                            coeff = ng(coeff); walk(fn.a, inv);
                            return;
                        }
                        ok = false;
                    };
                    walk(term, 0);
                    if (ok && base != NIL) {
                        const double cv = boundVal(coeff);
                        if (std::isfinite(cv) &&
                            cv == std::floor(cv) &&
                            std::fmod(std::fabs(cv), 2.0) == 1.0)
                            signBases.push_back(base);
                        prod = mul(prod,
                                   isC(coeff, 1) ? base
                                   : isC(coeff, -1) ? dv(cst(1), base)
                                   : std::isfinite(cv) &&
                                             cv == std::floor(cv) &&
                                             std::fabs(cv) <= 12.0
                                       ? ipw(base, static_cast<int>(cv))
                                       : pw(base, coeff));
                        folded = true;
                    } else {
                        rest = sign > 0 ? add(rest, term)
                                        : sub(rest, term);
                    }
                }
                if (folded)
                    return isC(rest, 0)
                               ? prod
                               : mul(prod, mk(Op::Exp, rest));
            }
            return e;
        }
        switch (nd.op) {
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
            case Op::Pow:
                return mk(nd.op, foldExpLn(nd.a), foldExpLn(nd.b));
            case Op::PowI: return ipw(foldExpLn(nd.a), nd.n);
            case Op::Neg: case Op::Sin: case Op::Cos: case Op::Tan:
            case Op::Ln: case Op::Sqrt: case Op::Abs: case Op::Atan:
            case Op::Sinh: case Op::Cosh: case Op::Tanh:
            case Op::Asin: case Op::Acos: case Op::Erf:
            case Op::Cbrt:
                return mk(nd.op, foldExpLn(nd.a));
            default: return e;
        }
    };
    // Cancel structurally identical numerator/denominator
    // factors (x*tan(x)/x -> tan(x), x^2*sin(x)/x -> x*sin(x)):
    // simplifyTree leaves those spellings, and antiderClosed
    // refuses them although the cancelled form closes.
    std::function<Id(Id)> cancelFactors = [&](Id e) -> Id {
        std::vector<std::pair<Id, int>> fac;
        std::function<bool(Id, int)> collect = [&](Id f, int s) {
            const Node nd = t[f];
            if (nd.op == Op::Mul)
                return collect(nd.a, s) && collect(nd.b, s);
            if (nd.op == Op::Div)
                return collect(nd.a, s) && collect(nd.b, -s);
            if (nd.op == Op::PowI && nd.n != 0)
                return collect(nd.a, s * nd.n);
            if (nd.op == Op::Neg) {
                fac.push_back({cst(-1), 1});
                return collect(nd.a, s);
            }
            fac.push_back({f, s});
            return fac.size() <= 24;
        };
        if (!collect(e, 1)) return e;
        Id num = cst(1), den = cst(1);
        std::vector<char> used(fac.size(), 0);
        for (std::size_t i = 0; i < fac.size(); ++i) {
            if (used[i]) continue;
            int expo = fac[i].second;
            for (std::size_t j = i + 1; j < fac.size(); ++j)
                if (!used[j] && fac[j].first == fac[i].first) {
                    expo += fac[j].second;
                    used[j] = 1;
                }
            if (expo > 0)
                num = mul(num, expo == 1 ? fac[i].first
                                         : ipw(fac[i].first, expo));
            else if (expo < 0)
                den = mul(den, expo == -1 ? fac[i].first
                                          : ipw(fac[i].first, -expo));
        }
        return isC(den, 1) ? num : dv(num, den);
    };
    // Unfolded integrand first, so every earlier success keeps
    // its exact spelling; the fold only rescues refusals.
    Id H = antiderClosed(mul(mk(Op::Exp, ng(F)), g));
    if (H == NIL && scanOp(F, Op::Ln)) {
        const std::size_t mark = conds.size();
        H = antiderClosed(cancelFactors(simplifyTree(
            foldExpLn(mul(mk(Op::Exp, ng(F)), g)))));
        if (H == NIL) {
            conds.resize(mark);
            signBases.clear();
        } else
            for (const Id base : signBases)
                H = mul(dv(base, mk(Op::Abs, base)), H);
    }
    if (H == NIL) return false;
    // Fold exp(u)*exp(-u) pairs (the integrating factor against
    // its own inverse inside H) so the printed particular stays
    // lean; exponents must cancel structurally after simplifyTree.
    std::function<Id(Id)> fold = [&](Id e) -> Id {
        const Node nd = t[e];
        switch (nd.op) {
            case Op::Mul: {
                std::vector<Id> fac;
                std::function<void(Id)> flat = [&](Id u) {
                    if (t[u].op == Op::Mul) {
                        flat(t[u].a); flat(t[u].b);
                    } else fac.push_back(fold(u));
                };
                flat(e);
                // Strip Neg factors into a sign so -exp(-u) pairs
                // with exp(u).
                Id r = cst(1);
                for (Id& fc : fac)
                    if (t[fc].op == Op::Neg) {
                        r = ng(r);
                        fc = t[fc].a;
                    }
                std::vector<char> drop(fac.size(), 0);
                for (std::size_t i = 0; i < fac.size(); ++i) {
                    if (drop[i] || t[fac[i]].op != Op::Exp) continue;
                    for (std::size_t j = i + 1; j < fac.size(); ++j) {
                        if (drop[j] || t[fac[j]].op != Op::Exp) continue;
                        if (isC(leanTree(simplifyTree(add(
                                t[fac[i]].a, t[fac[j]].a))), 0)) {
                            drop[i] = drop[j] = 1;
                            break;
                        }
                    }
                }
                for (std::size_t i = 0; i < fac.size(); ++i)
                    if (!drop[i]) r = mul(r, fac[i]);
                return r;
            }
            case Op::Add: case Op::Sub: case Op::Div: case Op::Pow:
                return mk(nd.op, fold(nd.a), fold(nd.b));
            case Op::PowI: return ipw(fold(nd.a), nd.n);
            case Op::Neg: case Op::Sin: case Op::Cos: case Op::Tan:
            case Op::Exp: case Op::Ln: case Op::Sqrt: case Op::Abs:
            case Op::Atan: case Op::Sinh: case Op::Cosh: case Op::Tanh:
            case Op::Asin: case Op::Acos: case Op::Erf: case Op::Cbrt:
                return mk(nd.op, fold(nd.a));
            default: return e;
        }
    };
    yp = leanTree(simplifyTree(fold(mul(homog, H))));
    return true;
}
// Bernoulli y' = P(x)*y + Q(x)*y^n as described above; NIL
// outside that scope (including a y-free term, which would be
// Riccati/generalised Bernoulli). Symbolic exponents: r622.
inline Id Engine::bernoulli1(Id f, bool hasIC, Id x0, Id y0) {
    // Flatten f into signed terms.
    std::vector<std::pair<Id, int>> terms;
    std::function<bool(Id, int)> splitTerms = [&](Id e, int sign) -> bool {
        if (t[e].op == Op::Add)
            return splitTerms(t[e].a, sign) && splitTerms(t[e].b, sign);
        if (t[e].op == Op::Sub)
            return splitTerms(t[e].a, sign) && splitTerms(t[e].b, -sign);
        if (t[e].op == Op::Neg) return splitTerms(t[e].a, -sign);
        // Round 571: distribute a common denominator / factor over
        // a sum numerator/factor -- Abbasi f often arrives as one
        // fraction (P*y + Q*y^n)/den, which is still Bernoulli.
        if (t[e].op == Op::Div &&
            (t[t[e].a].op == Op::Add || t[t[e].a].op == Op::Sub)) {
            const std::size_t start = terms.size();
            if (!splitTerms(t[e].a, sign)) return false;
            for (std::size_t i = start; i < terms.size(); ++i)
                terms[i].first = dv(terms[i].first, t[e].b);
            return terms.size() <= 8;
        }
        if (t[e].op == Op::Mul &&
            (t[t[e].a].op == Op::Add || t[t[e].a].op == Op::Sub ||
             t[t[e].b].op == Op::Add || t[t[e].b].op == Op::Sub)) {
            const bool aSum = t[t[e].a].op == Op::Add ||
                              t[t[e].a].op == Op::Sub;
            const std::size_t start = terms.size();
            if (!splitTerms(aSum ? t[e].a : t[e].b, sign)) return false;
            for (std::size_t i = start; i < terms.size(); ++i)
                terms[i].first =
                    mul(terms[i].first, aSum ? t[e].b : t[e].a);
            return terms.size() <= 8;
        }
        terms.push_back({e, sign});
        return terms.size() <= 8;
    };
    if (!splitTerms(f, 1)) return NIL;
    // Each term: coeff (y-free) * y^expo. Round 622: expo may
    // be a symbolic x/y-free expression (parameters), not only
    // numeric -- Bernoulli y' = P*y + Q*y^n with n a parameter
    // expression (n != 1) linearises the same way, v = y^(1-n),
    // on the principal branch y > 0 (v > 0 printed as a
    // condition). The numeric path below is unchanged.
    struct ExpoTerm { Id expo; double num; Id coeff; };
    std::vector<ExpoTerm> byExpo;
    for (const auto& [term, sign] : terms) {
        Id coeff = cst(sign);
        Id expoT = cst(0);
        bool ok = true;
        std::function<void(Id, double)> walk = [&](Id e, double sgn) {
            if (!ok) return;
            if (!hasVarY(e)) {
                coeff = sgn > 0 ? mul(coeff, e) : dv(coeff, e);
                return;
            }
            const Node nd = t[e];
            switch (nd.op) {
                case Op::VarY:
                    expoT = sgn > 0 ? add(expoT, cst(1))
                                    : sub(expoT, cst(1));
                    return;
                case Op::Neg: coeff = ng(coeff); walk(nd.a, sgn); return;
                case Op::Mul: walk(nd.a, sgn); walk(nd.b, sgn); return;
                case Op::Div: walk(nd.a, sgn); walk(nd.b, -sgn); return;
                case Op::PowI:
                    if (t[nd.a].op == Op::VarY) {
                        expoT = add(expoT, cst(sgn * nd.n)); return;
                    }
                    ok = false; return;
                case Op::Pow: {
                    if (t[nd.a].op == Op::VarY && !hasVarY(nd.b) &&
                        !t[nd.b].hasX) {
                        expoT = sgn > 0 ? add(expoT, nd.b)
                                        : sub(expoT, nd.b);
                        return;
                    }
                    ok = false; return;
                }
                case Op::Sqrt:
                    if (t[nd.a].op == Op::VarY) {
                        expoT = add(expoT, cst(sgn * 0.5)); return;
                    }
                    ok = false; return;
                case Op::Cbrt:
                    if (t[nd.a].op == Op::VarY) {
                        expoT = add(expoT, cst(sgn / 3.0)); return;
                    }
                    ok = false; return;
                default: ok = false; return;
            }
        };
        walk(term, 1.0);
        if (!ok) return NIL;
        expoT = leanTree(simplifyTree(expoT));
        const double expo = boundVal(expoT);
        if (std::isfinite(expo) && std::fabs(expo) > 12.0)
            return NIL;
        bool merged = false;
        for (auto& et : byExpo) {
            const bool same =
                (std::isfinite(et.num) && std::isfinite(expo) &&
                 std::fabs(et.num - expo) < 1e-12) ||
                et.expo == expoT ||
                isC(leanTree(simplifyTree(sub(et.expo, expoT))), 0);
            if (same) {
                et.coeff = add(et.coeff, coeff); merged = true; break;
            }
        }
        if (!merged) byExpo.push_back({expoT, expo, coeff});
    }
    Id P = cst(0), Q = cst(0);
    Id nT = NIL;
    double n = 0.0;
    bool haveN = false, symN = false;
    for (const auto& et : byExpo) {
        if (isC(et.coeff, 0)) continue;
        if (std::isfinite(et.num) &&
            std::fabs(et.num - 1.0) < 1e-12) { P = et.coeff; continue; }
        if (std::isfinite(et.num) &&
            std::fabs(et.num) < 1e-12) return NIL;  // y-free: Riccati
        if (haveN) return NIL;                    // two nonlinear powers
        haveN = true; n = et.num; nT = et.expo; Q = et.coeff;
        symN = !std::isfinite(et.num);
    }
    if (!haveN) return NIL;  // purely linear: handled by caller
    const double m = 1.0 - n;
    const Id mT = symN ? leanTree(simplifyTree(sub(cst(1), nT)))
                       : cst(m);
    const std::size_t condMark = conds.size();
    Id homog, yp;
    if (!linear1Var(mul(mT, P), mul(mT, Q), homog, yp)) {
        conds.resize(condMark);
        return NIL;
    }
    Id v;
    if (!hasIC) {
        v = add(mul(param("C1"), homog), yp);
    } else {
        const Id h0 = substAt(homog, x0), yp0 = substAt(yp, x0);
        if (h0 == NIL || yp0 == NIL) { conds.resize(condMark); return NIL; }
        const Id C1 = dv(sub(pw(y0, mT), yp0), h0);
        v = add(mul(C1, homog), yp);
    }
    const Id invT = symN ? dv(cst(1), mT) : cst(1.0 / m);
    const Id sol = leanTree(simplifyTree(pw(leanTree(v), invT)));
    if (symN) {
        // Principal branch: y^n with symbolic n needs y > 0,
        // i.e. v = y^(1-n) > 0; and n != 1 for the linearisation.
        addCond(0, mT);
        addCond(2, leanTree(v));
    }
    if (!verifyDsolve1(f, sol)) { conds.resize(condMark); return NIL; }
    // When 1/m is an even integer (n = 1/2, 3/2, ...), y = v^(1/m)
    // is defined for v < 0 too but y^n picks up |v| there
    // (sqrt(y) = |v|, not v): the printed branch needs v >= 0,
    // registered as an explicit condition.
    const double inv = 1.0 / m;
    if (!symN && inv == std::floor(inv) && std::fmod(std::fabs(inv), 2.0) == 0.0)
        addCond(1, leanTree(v));
    return sol;
}
// Round 571 (heavy pass, item 4 part 9): general separable
// first-order y' = g(x)*h(y) and homogeneous y' = F(y/x), the
// next slice of the nonlinear block after Bernoulli (round 569);
// classification of the Abbasi nonlinear pool measured this round:
// ~1,564 separable, ~1,176 homogeneous (overlap), of 5,935
// extractable as y' = f(x, y). Separation by base point: for a
// candidate (x0, y0), G(x) = f(x, y0), H(y) = f(x0, y),
// c = f(x0, y0), and f = G*H/c exactly when f is separable --
// checked numerically on a grid under generic parameter bindings,
// so sums that factor (x*y + x) and exp(x + y) separate too, while
// the final residual verification (verifyDsolve1) is what accepts:
// a grid coincidence can never print a wrong solution. Then
// Phi(y) = int dy/H(y) (integrated in the dummy variable through
// swapVarX, conditions from that integral swapped back to y) and
// Psi(x) = int G(x)/c dx, both closed by antiderClosed, and
// Phi(y) = Psi(x) + C1 is inverted explicitly when Phi is affine /
// quadratic / Moebius in y or a composition of elementary
// invertible outer functions (ln|.|, exp, powers, trig and
// hyperbolic and their inverses, sqrt/cbrt/abs principal
// branches). Implicit-only Phi (y + ln y, atan y + y/(1+y^2), ...)
// refuses for now: whether an implicit form counts is Cat's call.
// Equilibria h(y) = 0 and sign branches of even roots / abs are
// not in the printed form (principal branch, as in Bernoulli).
// Homogeneous: v = y/x gives v' = (F(v) - v)/x with
// F(v) = f(1, v), separable in v; y = x*v(x), residual-verified
// against the original f (homogeneity itself is only a numeric
// pre-check, the verification decides).
inline Id Engine::invertPhi(Id phi, Id R, int depth) {
    // VarY may ride along as a coefficient: exact1 inverts
    // Psi(x,y) = C1 on the x<->y swap, where the original x is
    // a y-coefficient. Separable Phi never carries VarY.
    if (depth > 12 || !t[phi].hasX) return NIL;
    if (phi == X) return R;
    std::vector<Id> pc;
    if (polyCoefExprUpTo(phi, pc, 4) && pc.size() >= 2 &&
        !structZero(pc.back())) {
        if (pc.size() == 2)  // affine a*y + b
            return dv(sub(R, pc[0]), pc[1]);
        if (pc.size() == 3) {
            // quadratic a*y^2 + b*y + c, principal (+) root
            const Id disc = sub(mul(pc[1], pc[1]),
                                mul(cst(4), mul(pc[2], sub(pc[0], R))));
            return dv(add(ng(pc[1]), mk(Op::Sqrt, disc)),
                      mul(cst(2), pc[2]));
        }
        if (pc.size() == 4) {
        // Round 591 (heavy pass, item 4 part 29): cubic Phi in
        // expanded form a*y^3 + b*y^2 + c*y + d = R, by Cardano
        // on the depressed cubic t^3 + p*t + q = 0 (y = t - B/3,
        // B = b/a, C = c/a, p = C - B^2/3,
        // q = 2*B^3/27 - B*C/3 + (d - R)/a). This is the Phi the
        // separable / homogeneous / exact / affine families
        // refused when int dy/h(y) is a cubic polynomial (e.g.
        // y' = (6*x^2+4)/(3*y^2-4*y), Phi = y^3 - 2*y^2). Only
        // the expanded Add/Sub/Neg form takes this path, so a
        // composed (y+1)^3 keeps its leaner cbrt inversion
        // below. Real Cardano branch: the discriminant
        // D = (q/2)^2 + (p/3)^3 >= 0 is stated as a condition
        // (always true when p >= 0, i.e. Phi monotone; for
        // p < 0 it selects the outer real root outside the
        // local-extremum interval, the casus irreducibilis
        // middle roots being outside the printed form, as with
        // the principal branches above). Acceptance still
        // requires the caller's residual verification.
        {
            const Id B = dv(pc[2], pc[3]);
            const Id C = dv(pc[1], pc[3]);
            const Id p = sub(C, dv(mul(B, B), cst(3)));
            const Id q = add(
                sub(dv(mul(cst(2), mul(mul(B, B), B)), cst(27)),
                    dv(mul(B, C), cst(3))),
                dv(sub(pc[0], R), pc[3]));
            // Round 655 (heavy pass, item 4 part 89): the
            // perfect-cube cubic Phi, p = 0 exactly (Phi =
            // (y - a)^3/3 + const, e.g. separable y' =
            // g(x)/(y - 1)^2), in either spelling. The Cardano
            // form below degenerates to cbrt(-q/2 + sqrt((q/2)^2))
            // + cbrt(-q/2 - sqrt((q/2)^2)), whose sqrt-of-square
            // does not verify, so those separables refused
            // although Phi is a pure cube. Lean form
            // y = cbrt(-q) - B/3, real for every R (no
            // discriminant condition). Acceptance still
            // requires the caller's residual verification.
            if (structZero(leanTree(simplifyTree(p))))
                return sub(mk(Op::Cbrt, ng(leanTree(
                               simplifyTree(q)))),
                           dv(B, cst(3)));
        }
        const Op top = t[phi].op;
        if (top == Op::Add || top == Op::Sub || top == Op::Neg) {
            const Id B = dv(pc[2], pc[3]);
            const Id C = dv(pc[1], pc[3]);
            const Id p = sub(C, dv(mul(B, B), cst(3)));
            const Id q = add(
                sub(dv(mul(cst(2), mul(mul(B, B), B)), cst(27)),
                    dv(mul(B, C), cst(3))),
                dv(sub(pc[0], R), pc[3]));
            const Id half = dv(q, cst(2));
            const Id third = dv(p, cst(3));
            const Id disc = leanTree(simplifyTree(add(
                mul(half, half), mul(mul(third, third), third))));
            addCond(1, disc);  // D >= 0, real Cardano branch
            const Id sq = mk(Op::Sqrt, disc);
            const Id tt = add(mk(Op::Cbrt, add(ng(half), sq)),
                              mk(Op::Cbrt, sub(ng(half), sq)));
            return sub(tt, dv(B, cst(3)));
        }
        }
        if (pc.size() == 5) {
            // Round 593 (heavy pass, item 4 part 31): quartic
            // Phi in expanded form a*y^4 + b*y^3 + c*y^2 + d*y
            // + e = R, by Ferrari on the depressed quartic
            // t^4 + p*t^2 + q*t + r = 0 (y = t - B/4, B = b/a,
            // C = c/a, D = d/a, E = (e - R)/a,
            // p = C - 3*B^2/8, q = D - B*C/2 + B^3/8,
            // r = E - B*D/4 + B^2*C/16 - 3*B^4/256). This is
            // the Phi the separable / homogeneous / exact /
            // affine families refused when int dy/h(y) is a
            // quartic polynomial (e.g. y' = 1/(y^3 + 1),
            // Phi = y^4/4 + y). Only the expanded Add/Sub/Neg
            // form takes this path, so a composed (y+1)^4
            // keeps its leaner PowI inversion below. The
            // resolvent cubic m^3 + p*m^2 + (p^2/4 - r)*m
            // - q^2/8 = 0 is solved by the real Cardano
            // branch (its discriminant >= 0 stated as a
            // condition); for q != 0 that cubic always has a
            // positive root and the stated m > 0 selects the
            // branch where sqrt(2*m) is real, and the inner
            // discriminant -2*p - 2*m + 2*|q|/sqrt(2*m) >= 0
            // selects the real root pair, as with the
            // principal branches above. q = 0 (biquadratic)
            // takes the leaner quadratic-in-t^2 form.
            // Acceptance still requires the caller's
            // residual verification.
            const Op top = t[phi].op;
            if (top == Op::Add || top == Op::Sub ||
                top == Op::Neg) {
                const Id B = dv(pc[3], pc[4]);
                const Id C = dv(pc[2], pc[4]);
                const Id D = dv(pc[1], pc[4]);
                const Id E = dv(sub(pc[0], R), pc[4]);
                const Id B2 = mul(B, B);
                const Id pp = leanTree(simplifyTree(sub(
                    C, dv(mul(cst(3), B2), cst(8)))));
                const Id qq = leanTree(simplifyTree(add(
                    sub(D, dv(mul(B, C), cst(2))),
                    dv(mul(B2, B), cst(8)))));
                const Id rr = leanTree(simplifyTree(add(
                    sub(E, dv(mul(B, D), cst(4))),
                    sub(dv(mul(B2, C), cst(16)),
                        dv(mul(cst(3), mul(B2, B2)),
                           cst(256))))));
                if (structZero(qq)) {
                    const Id disc = leanTree(simplifyTree(
                        sub(mul(pp, pp), mul(cst(4), rr))));
                    addCond(1, disc);
                    const Id t2 = dv(add(ng(pp),
                                         mk(Op::Sqrt, disc)),
                                     cst(2));
                    addCond(1, t2);
                    return sub(mk(Op::Sqrt, t2),
                               dv(B, cst(4)));
                }
                // Resolvent cubic depressed: m = s - p/3,
                // s^3 + P*s + Q = 0 with P = -p^2/12 - r,
                // Q = -p^3/108 + p*r/3 - q^2/8.
                const Id P = leanTree(simplifyTree(sub(
                    ng(dv(mul(pp, pp), cst(12))), rr)));
                const Id Q = leanTree(simplifyTree(add(
                    sub(dv(mul(pp, rr), cst(3)),
                        dv(mul(mul(pp, pp), pp), cst(108))),
                    ng(dv(mul(qq, qq), cst(8))))));
                const Id half = dv(Q, cst(2));
                const Id third = dv(P, cst(3));
                const Id disc = leanTree(simplifyTree(add(
                    mul(half, half),
                    mul(mul(third, third), third))));
                addCond(1, disc);  // real Cardano branch
                const Id sq = mk(Op::Sqrt, disc);
                const Id ss = add(
                    mk(Op::Cbrt, add(ng(half), sq)),
                    mk(Op::Cbrt, sub(ng(half), sq)));
                const Id m = leanTree(simplifyTree(
                    sub(ss, dv(pp, cst(3)))));
                addCond(2, m);  // m > 0, sqrt(2*m) real
                addCond(0, qq);
                const Id w = mk(Op::Sqrt, mul(cst(2), m));
                // The two root pairs are
                // t = (w +- sqrt(-2*p-2*m-2*q/w))/2 and
                // t = (-w +- sqrt(-2*p-2*m+2*q/w))/2; the
                // pair with +2*|q|/w inside is the one that
                // can be real for the m > 0 resolvent root
                // (for q > 0 the other pair is complex
                // whenever m is the small positive root, e.g.
                // Phi = y^4/4 + y). q is x-free (Phi
                // coefficients), so sign(q) is a constant
                // factor for diff/eval; a bound q takes the
                // lean constant sign.
                const double qv = boundVal(qq);
                Id sigma, absq;
                if (qv == qv && qv != 0.0) {
                    sigma = cst(qv > 0 ? -1 : 1);
                    absq = qv > 0 ? qq : ng(qq);
                } else {
                    absq = mk(Op::Abs, qq);
                    sigma = ng(dv(qq, absq));
                }
                const Id inner = leanTree(simplifyTree(add(
                    sub(mul(cst(-2), pp), mul(cst(2), m)),
                    dv(mul(cst(2), absq), w))));
                addCond(1, inner);
                const Id tt = dv(add(mul(sigma, w),
                                     mk(Op::Sqrt, inner)),
                                 cst(2));
                return sub(tt, dv(B, cst(4)));
            }
        }
    }
    const Node nd = t[phi];
    switch (nd.op) {
        case Op::Add: case Op::Sub: {
            std::vector<std::pair<Id, int>> terms;
            std::function<void(Id, int)> split = [&](Id e, int s) {
                if (t[e].op == Op::Add) { split(t[e].a, s); split(t[e].b, s); }
                else if (t[e].op == Op::Sub) { split(t[e].a, s); split(t[e].b, -s); }
                else if (t[e].op == Op::Neg) split(t[e].a, -s);
                else terms.push_back({e, s});
            };
            split(phi, 1);
            // Round 639 (heavy pass, item 4 part 74): drop
            // branch-counting floor terms coeff*floor(...) from
            // Phi and invert the rest on the principal branch.
            // The Weierstrass antiderivative of a rational trig
            // integrand (1/(a + b*cos y) with |a| > |b|, say)
            // returns k*atan(c*tan(y/2)) + K*floor((y+pi)/(2pi));
            // the floor term only counts which period y sits in,
            // so dropping it selects the principal period
            // -pi < y < pi, exactly as the principal branches
            // above (Asin/Acos/Abs) select theirs. Without this
            // every |a| > |b| a + b*cos(y) / a + b*sin(y)
            // separable (and affine-argument) shape refused,
            // while the |a| < |b| log form already solved.
            // Acceptance still requires the caller's residual
            // verification.
            {
                std::vector<std::pair<Id, int>> kept;
                bool dropped = false;
                for (const auto& [term, s] : terms) {
                    bool isFloorTerm = false;
                    if (scanOp(term, Op::Floor)) {
                        // coeff * floor(...) with coeff x-free:
                        // exactly one x-carrying factor, the
                        // Floor node itself.
                        std::vector<Id> fac;
                        std::function<void(Id)> flat =
                            [&](Id e) {
                                if (t[e].op == Op::Mul) {
                                    flat(t[e].a); flat(t[e].b);
                                } else fac.push_back(e);
                            };
                        if (t[term].op == Op::Mul) flat(term);
                        else fac.push_back(term);
                        int xfac = 0;
                        for (Id fc : fac)
                            if (t[fc].hasX) {
                                ++xfac;
                                if (t[fc].op == Op::Floor)
                                    isFloorTerm = true;
                            }
                        if (xfac != 1) isFloorTerm = false;
                    }
                    if (isFloorTerm) dropped = true;
                    else kept.push_back({term, s});
                }
                if (dropped && !kept.empty()) {
                    Id rest = cst(0);
                    bool hasX = false;
                    for (const auto& [term, s] : kept) {
                        rest = add(rest, s > 0 ? term : ng(term));
                        hasX = hasX || t[term].hasX;
                    }
                    if (hasX)
                        return invertPhi(
                            leanTree(simplifyTree(rest)), R,
                            depth + 1);
                }
            }
            // Round 597 (heavy pass, item 4 part 35): integer-
            // weighted log-sum Phi = c + sum_i A_i*ln|U_i| with
            // U_i polynomial in the Phi variable of degree
            // <= 2 and numeric A_i proportional to small
            // integers p_i (|p_i| <= 4, total degree
            // sum |p_i|*deg U_i <= 4): the partial-fraction
            // Phi of homogeneous / shifted-homogeneous /
            // separable equations, e.g. Phi = -ln|v-1| +
            // 2*ln|v+2| from y' = (-2*x+5*y)/(4*x-y).
            // Exponentiating, prod U_i^{p_i} = exp((R-c)/s)
            // (A_i = s*p_i) is a polynomial equation of degree
            // <= 4, solved by the polynomial branch above via
            // a placeholder parameter for exp((R-c)/s) (R
            // carries the real x, which shares the Phi
            // variable's slot, so it cannot ride in the
            // coefficients directly); the placeholder is
            // substituted back in the root and in any stated
            // conditions. The sign branch prod U_i^{p_i} > 0
            // is the one the equation itself selects, as with
            // the principal branches above. Acceptance still
            // requires the caller's residual verification.
            {
                struct LogTerm { double A; Id U; int deg; };
                std::vector<LogTerm> lts;
                Id c0 = cst(0);
                bool ok = true;
                for (const auto& [term, s] : terms) {
                    if (!t[term].hasX) {
                        c0 = add(c0, s > 0 ? term : ng(term));
                        continue;
                    }
                    // term = coeff * ln|U|, coeff x-free.
                    Id coeff = cst(1), lnNode = NIL;
                    if (t[term].op == Op::Ln) lnNode = term;
                    else if (t[term].op == Op::Mul) {
                        std::vector<Id> fac;
                        std::function<void(Id)> flat = [&](Id e) {
                            if (t[e].op == Op::Mul) {
                                flat(t[e].a); flat(t[e].b);
                            } else fac.push_back(e);
                        };
                        flat(term);
                        for (Id fc : fac) {
                            if (t[fc].op == Op::Ln &&
                                lnNode == NIL)
                                lnNode = fc;
                            else if (!t[fc].hasX)
                                coeff = mul(coeff, fc);
                            else ok = false;
                        }
                    } else if (t[term].op == Op::Div &&
                               !t[t[term].b].hasX) {
                        coeff = dv(cst(1), t[term].b);
                        const Id num = t[term].a;
                        if (t[num].op == Op::Ln) lnNode = num;
                        else if (t[num].op == Op::Mul) {
                            std::vector<Id> fac;
                            std::function<void(Id)> flat =
                                [&](Id e) {
                                    if (t[e].op == Op::Mul) {
                                        flat(t[e].a);
                                        flat(t[e].b);
                                    } else fac.push_back(e);
                                };
                            flat(num);
                            for (Id fc : fac) {
                                if (t[fc].op == Op::Ln &&
                                    lnNode == NIL)
                                    lnNode = fc;
                                else if (!t[fc].hasX)
                                    coeff = mul(coeff, fc);
                                else ok = false;
                            }
                        } else ok = false;
                    } else ok = false;
                    if (!ok || lnNode == NIL) { ok = false; break; }
                    Id U = t[lnNode].a;
                    if (t[U].op == Op::Abs) U = t[U].a;
                    if (!t[U].hasX) { ok = false; break; }
                    std::vector<Id> uc;
                    if (!polyCoefExprUpTo(U, uc, 4) ||
                        uc.size() < 2 ||
                        structZero(uc.back())) {
                        ok = false; break;
                    }
                    const double cv = boundVal(coeff);
                    if (!(cv == cv) || cv == 0.0) {
                        ok = false; break;
                    }
                    lts.push_back({s * cv, U,
                                   static_cast<int>(uc.size()) - 1});
                }
                if (ok && lts.size() >= 2) {
                    // Small integer weights A_i = s*p_i.
                    std::vector<int> ps;
                    double sc = 0.0;
                    for (int p0 : {1, -1, 2, -2, 3, -3, 4, -4}) {
                        const double s = lts[0].A / p0;
                        std::vector<int> cand;
                        int totDeg = 0;
                        bool good = true;
                        for (const auto& lt : lts) {
                            const double q = lt.A / s;
                            const long p = std::lround(q);
                            if (p == 0 || std::labs(p) > 4 ||
                                std::fabs(q - static_cast<double>(p)) >
                                    1e-9 * std::max(1.0, std::fabs(q))) {
                                good = false; break;
                            }
                            cand.push_back(static_cast<int>(p));
                            totDeg += static_cast<int>(std::labs(p)) *
                                      lt.deg;
                        }
                        if (good && totDeg >= 1 && totDeg <= 4) {
                            ps = cand; sc = s; break;
                        }
                    }
                    if (!ps.empty()) {
                        const Id ph = param("logsum597");
                        Id pos = cst(1), neg = cst(1);
                        bool hasNeg = false;
                        for (std::size_t i = 0; i < lts.size(); ++i) {
                            if (ps[i] > 0)
                                pos = mul(pos, ipw(lts[i].U, ps[i]));
                            else {
                                hasNeg = true;
                                neg = mul(neg, ipw(lts[i].U, -ps[i]));
                            }
                        }
                        const Id tree = leanTree(simplifyTree(
                            expandPoly(sub(pos,
                                           mul(ph, neg)))));
                        const std::size_t condMark = conds.size();
                        const Id root = hasNeg || true
                            ? invertPhi(tree, cst(0), depth + 1)
                            : NIL;
                        if (root == NIL) {
                            conds.resize(condMark);
                        } else {
                            const Id E = mk(Op::Exp,
                                dv(sub(R, c0),
                                   cst(static_cast<long double>(sc))));
                            std::unordered_map<Id, Id> memo;
                            std::function<Id(Id)> repl =
                                [&](Id i) -> Id {
                                if (i == ph) return E;
                                auto it = memo.find(i);
                                if (it != memo.end()) return it->second;
                                const Node nd2 = t[i];
                                if (!nd2.a && !nd2.b && !nd2.c)
                                    return i;
                                const Id r = mk(nd2.op,
                                    nd2.a ? repl(nd2.a) : 0,
                                    nd2.b ? repl(nd2.b) : 0,
                                    nd2.c ? repl(nd2.c) : 0,
                                    nd2.n);
                                memo[i] = r;
                                return r;
                            };
                            for (std::size_t i = condMark;
                                 i < conds.size(); ++i) {
                                conds[i].e = repl(conds[i].e);
                                if (conds[i].kind == 3) {
                                    conds[i].lo = repl(conds[i].lo);
                                    conds[i].hi = repl(conds[i].hi);
                                }
                            }
                            return repl(root);
                        }
                    }
                }
            }
            // Round 642 (heavy pass, item 4 part 76): Lambert W
            // inversion of Phi = alpha*U + beta*ln|p*U + q| + c0
            // (alpha, beta, p, q, c0 free of the Phi variable, U
            // any subexpression carrying it; several log terms
            // with the same argument combine). This is the Phi
            // of the linear-fractional separable / homogeneous
            // families (y' = y/(1+y) gives Phi = y + ln|y|;
            // y' = x/(x+y) gives a linear-plus-log Phi in v=y/x)
            // that refused until now -- the largest named pool
            // left (degree-1 numerator, ~734 Abbasi cases).
            // With s = p*U + q and k = alpha/(p*beta):
            //   k*s + ln|s| = (R-c0)/beta + alpha*q/(p*beta) =: T
            //   s = W_0(k*e^T)/k   on the branch s > 0,
            // stated as conditions (W argument >= -1/e and
            // s > 0); the s < 0 branch (W_{-1} when k < 0) is
            // not represented yet, as with the principal
            // branches above. U then inverts recursively.
            // Acceptance still requires the caller's residual
            // verification.
            {
                Id c0 = cst(0);
                Id alpha = NIL, U = NIL, beta = cst(0), A = NIL;
                bool ok = true, hasLog = false, recip = false;
                // Round 643: coeffCore recurses through Mul/Div/
                // Neg so a parametric Phi spelled with the
                // coefficient distributed inside, e.g.
                // ((d-c*b/a)*ln|a*x+b|)/a + (c/a*(a*x+b))/a
                // (the Phi of y' = (a*y+b)/(c*y+d)), still
                // splits as beta*ln|A| and alpha*U. A quotient
                // of two x-carrying parts is not this shape.
                // Round 644: every false path sets coeff/core,
                // and a Mul with an x-carrying factor that is
                // not of this shape refuses outright -- the
                // round-643 version left the factor's coeff/core
                // uninitialized there and segfaulted on
                // dsolve(0.5*(y+b)/(y+d)).
                std::function<bool(Id, Id&, Id&)> coeffCore =
                    [&](Id term, Id& coeff, Id& core) -> bool {
                    const Node nd = t[term];
                    if (!nd.hasX) {
                        coeff = term;
                        core = cst(1);
                        return false;
                    }
                    if (nd.op == Op::Neg) {
                        if (!coeffCore(nd.a, coeff, core)) {
                            coeff = cst(1);
                            core = term;
                            return false;
                        }
                        coeff = ng(coeff);
                        return true;
                    }
                    if (nd.op == Op::Mul) {
                        Id ca = cst(1), ka = cst(1);
                        Id cb = cst(1), kb = cst(1);
                        const bool ha = coeffCore(nd.a, ca, ka);
                        const bool hb = coeffCore(nd.b, cb, kb);
                        if ((t[nd.a].hasX && !ha) ||
                            (t[nd.b].hasX && !hb)) {
                            coeff = cst(1);
                            core = term;
                            return false;
                        }
                        coeff = mul(ca, cb);
                        core = ha && hb ? mul(ka, kb)
                               : ha     ? ka
                                        : kb;
                        return ha || hb;
                    }
                    if (nd.op == Op::Div) {
                        if (!t[nd.b].hasX) {
                            if (!coeffCore(nd.a, coeff, core)) {
                                coeff = cst(1);
                                core = term;
                                return false;
                            }
                            coeff = dv(coeff, nd.b);
                            return true;
                        }
                        if (!t[nd.a].hasX) {
                            Id cd = cst(1), kd = cst(1);
                            if (!coeffCore(nd.b, cd, kd)) {
                                coeff = cst(1);
                                core = term;
                                return false;
                            }
                            coeff = dv(nd.a, cd);
                            core = dv(cst(1), kd);
                            return true;
                        }
                        coeff = cst(1);
                        core = term;
                        return false;
                    }
                    coeff = cst(1);
                    core = term;
                    return true;
                };
                for (const auto& [term, sgn] : terms) {
                    if (!t[term].hasX) {
                        c0 = add(c0, sgn > 0 ? term : ng(term));
                        continue;
                    }
                    Id coeff, core;
                    if (!coeffCore(term, coeff, core)) {
                        ok = false; break;
                    }
                    if (sgn < 0) coeff = ng(coeff);
                    if (t[core].op == Op::Ln) {
                        Id arg = t[core].a;
                        if (t[arg].op == Op::Abs) arg = t[arg].a;
                        if (!t[arg].hasX) { ok = false; break; }
                        if (A == NIL) A = arg;
                        else if (!sameTree(A, arg)) {
                            ok = false; break;
                        }
                        beta = add(beta, coeff);
                        hasLog = true;
                    } else {
                        if (U != NIL) { ok = false; break; }
                        // Reciprocal term gamma/U (Phi = 1/v -
                        // ln|v| from y' = y/(x+y), say): with
                        // t = 1/U it is the same linear-plus-log
                        // shape in t, handled below when the log
                        // argument is proportional to U.
                        if (t[core].op == Op::Div &&
                            !t[t[core].a].hasX &&
                            t[t[core].b].hasX) {
                            alpha = mul(coeff, t[core].a);
                            U = t[core].b;
                            recip = true;
                        } else {
                            alpha = coeff;
                            U = core;
                        }
                    }
                }
                if (ok && hasLog && U != NIL &&
                    !structZero(alpha) && !structZero(beta)) {
                    // A = p*U + q, p and q free of the variable.
                    Id pp = NIL, qq = cst(0);
                    bool affine = true;
                    std::vector<std::pair<Id, int>> aterms;
                    std::function<void(Id, int)> asplit =
                        [&](Id e, int s2) {
                            if (t[e].op == Op::Add) {
                                asplit(t[e].a, s2);
                                asplit(t[e].b, s2);
                            } else if (t[e].op == Op::Sub) {
                                asplit(t[e].a, s2);
                                asplit(t[e].b, -s2);
                            } else if (t[e].op == Op::Neg)
                                asplit(t[e].a, -s2);
                            else aterms.push_back({e, s2});
                        };
                    // Round 643: U itself may be the whole log
                    // argument (U = a*x+b, A = a*x+b from the
                    // parametric Phi above); then p = 1, q = 0
                    // directly, the monomial split below would
                    // wrongly reject it.
                    const bool sameAU = sameTree(A, U);
                    if (sameAU) {
                        pp = cst(1);
                        qq = cst(0);
                    }
                    asplit(A, 1);
                    for (const auto& [term, sgn] : aterms) {
                        if (sameAU) break;
                        if (!t[term].hasX) {
                            qq = add(qq, sgn > 0 ? term : ng(term));
                            continue;
                        }
                        Id coeff, core;
                        if (!coeffCore(term, coeff, core) ||
                            !sameTree(core, U) || pp != NIL) {
                            affine = false; break;
                        }
                        pp = sgn > 0 ? coeff : ng(coeff);
                    }
                    if (!affine || pp == NIL) {
                        // Round 644: fallback affine split for a
                        // log argument spelled with an x-free
                        // factor outside the sum, A = m*(p*U+q)
                        // (the Phi of y' = 2*(y+b)/(y+d) carries
                        // ln|2*(x+b)|, and exp(x)*(y+b)/(y+d)
                        // puts the numeric factor exp(1) in H the
                        // same way; both refused while the
                        // symbolic-factor spellings solved).
                        // Recursive p*U+q decomposition through
                        // Add/Sub/Neg and coeffCore scaling;
                        // fallback only, so earlier forms stay
                        // byte-identical.
                        std::function<bool(Id, Id&, Id&, int)>
                            decomp = [&](Id e, Id& p, Id& q,
                                         int depth) -> bool {
                            if (depth > 8) return false;
                            if (!t[e].hasX) {
                                p = cst(0);
                                q = e;
                                return true;
                            }
                            if (sameTree(e, U)) {
                                p = cst(1);
                                q = cst(0);
                                return true;
                            }
                            const Node nd = t[e];
                            if (nd.op == Op::Add ||
                                nd.op == Op::Sub) {
                                Id pa, qa, pb, qb;
                                if (!decomp(nd.a, pa, qa,
                                            depth + 1) ||
                                    !decomp(nd.b, pb, qb,
                                            depth + 1))
                                    return false;
                                if (nd.op == Op::Add) {
                                    p = add(pa, pb);
                                    q = add(qa, qb);
                                } else {
                                    p = sub(pa, pb);
                                    q = sub(qa, qb);
                                }
                                return true;
                            }
                            if (nd.op == Op::Neg) {
                                if (!decomp(nd.a, p, q,
                                            depth + 1))
                                    return false;
                                p = ng(p);
                                q = ng(q);
                                return true;
                            }
                            if (nd.op == Op::Mul ||
                                nd.op == Op::Div) {
                                Id coeff, core;
                                if (!coeffCore(e, coeff, core) ||
                                    sameTree(core, e))
                                    return false;
                                Id pc, qc;
                                if (!decomp(core, pc, qc,
                                            depth + 1))
                                    return false;
                                p = mul(coeff, pc);
                                q = mul(coeff, qc);
                                return true;
                            }
                            return false;
                        };
                        Id p2, q2;
                        if (decomp(A, p2, q2, 0)) {
                            pp = p2;
                            qq = q2;
                            affine = true;
                        }
                    }
                    if (recip && affine && pp != NIL &&
                        !structZero(pp) && structZero(qq)) {
                        // t = 1/U: alpha*t - beta*ln|t/p| + c0,
                        // i.e. log coefficient -beta and log
                        // argument t/p in the formula below.
                        beta = ng(beta);
                        pp = dv(cst(1), pp);
                    } else if (recip) {
                        affine = false;
                    }
                    if (affine && pp != NIL && !structZero(pp)) {
                        const Id k = dv(alpha, mul(pp, beta));
                        const Id T = add(
                            dv(sub(R, c0), beta),
                            dv(mul(alpha, qq), mul(pp, beta)));
                        // Round 997: the other real roots of
                        // k*s + ln|s| = T. s > 0 gives
                        // k*s*exp(k*s) = k*exp(T) (W_0, and
                        // W_{-1} as the second s > 0 root when
                        // k < 0); s < 0 flips the argument sign
                        // (W_0, and W_{-1} when k > 0).
                        // wBranchMode 1/3 flip the sign, 2/3
                        // take W_{-1}. These are the branches
                        // an initial condition past the log
                        // pole needs: y' = y/(1-y) has Phi =
                        // ln|y| - y, y(0) = 2 is the W_{-1}
                        // root and y(0) = -2 the s < 0 root,
                        // while the principal candidate
                        // silently missed the first and
                        // refused the second.
                        const Id warg = leanTree(simplifyTree(
                            mul(wBranchMode % 2 ? ng(k) : k,
                                mk(Op::Exp, T))));
                        const Id sval = dv(
                            mk(wBranchMode >= 2
                                   ? Op::LambertWm1
                                   : Op::LambertW,
                               warg),
                            k);
                        Id Uval = dv(sub(sval, qq), pp);
                        if (recip) Uval = dv(cst(1), Uval);
                        const std::size_t condMark = conds.size();
                        addCond(1, add(warg,
                                       cst(std::exp(-1.0L))));
                        // branch s = p*U+q > 0 (modes 0/2),
                        // < 0 (modes 1/3)
                        addCond(2, wBranchMode % 2 ? ng(sval)
                                                   : sval);
                        if (U == X) return Uval;
                        const Id sol = invertPhi(U, Uval,
                                                 depth + 1);
                        if (sol != NIL) return sol;
                        conds.resize(condMark);
                    }
                }
            }
            // Round 645 (heavy pass, item 4 part 79): Lambert W
            // inversion of Phi = alpha*U + beta*exp(k*U + d) + c0
            // (alpha, beta, k, d, c0 free of the Phi variable, U
            // any subexpression carrying it; several exp terms
            // with the same argument and several linear terms in
            // the same U combine). This is the Phi of the
            // separable family y' = g(x)/(c*exp(k*y) + b), whose
            // Phi = (c/k)*exp(k*y) + b*y refused for |k| > 1 and
            // for parametric k (y' = 1/(exp(2*y)+1),
            // y' = 1/(exp(a*y)+b)): the expSubst1 route turns
            // those into u' = u/(u^2+1)-type equations whose
            // Phi = u^2/2 + ln|u| does not invert, while the
            // |k| <= 1 spellings it already solved keep their
            // form below. With W = W_0(z),
            // z = (k*beta/alpha)*exp(k*(R-c0)/alpha + d):
            //   beta*exp(k*U+d) = alpha*W/k, so
            //   U = (ln(alpha*W/(k*beta)) - d)/k,
            // the principal branch, stated as conditions (W
            // argument >= -1/e and alpha*W/(k*beta) > 0, which
            // is exp(k*U+d) itself); the W_{-1} branch is not
            // represented, as with the principal branches
            // above. U then inverts recursively. Acceptance
            // still requires the caller's residual verification.
            {
                Id c0 = cst(0);
                Id alpha = cst(0), U = NIL;
                Id beta = cst(0), E = NIL;
                bool ok = true, hasLin = false, hasExp = false;
                std::function<bool(Id, Id&, Id&)> coeffCore =
                    [&](Id term, Id& coeff, Id& core) -> bool {
                    const Node nd = t[term];
                    if (!nd.hasX) {
                        coeff = term;
                        core = cst(1);
                        return false;
                    }
                    if (nd.op == Op::Neg) {
                        if (!coeffCore(nd.a, coeff, core)) {
                            coeff = cst(1);
                            core = term;
                            return false;
                        }
                        coeff = ng(coeff);
                        return true;
                    }
                    if (nd.op == Op::Mul) {
                        Id ca = cst(1), ka = cst(1);
                        Id cb = cst(1), kb = cst(1);
                        const bool ha = coeffCore(nd.a, ca, ka);
                        const bool hb = coeffCore(nd.b, cb, kb);
                        if ((t[nd.a].hasX && !ha) ||
                            (t[nd.b].hasX && !hb)) {
                            coeff = cst(1);
                            core = term;
                            return false;
                        }
                        coeff = mul(ca, cb);
                        core = ha && hb ? mul(ka, kb)
                               : ha     ? ka
                                        : kb;
                        return ha || hb;
                    }
                    if (nd.op == Op::Div) {
                        if (!t[nd.b].hasX) {
                            if (!coeffCore(nd.a, coeff, core)) {
                                coeff = cst(1);
                                core = term;
                                return false;
                            }
                            coeff = dv(coeff, nd.b);
                            return true;
                        }
                        if (!t[nd.a].hasX) {
                            Id cd = cst(1), kd = cst(1);
                            if (!coeffCore(nd.b, cd, kd)) {
                                coeff = cst(1);
                                core = term;
                                return false;
                            }
                            coeff = dv(nd.a, cd);
                            core = dv(cst(1), kd);
                            return true;
                        }
                        coeff = cst(1);
                        core = term;
                        return false;
                    }
                    coeff = cst(1);
                    core = term;
                    return true;
                };
                for (const auto& [term, sgn] : terms) {
                    if (!t[term].hasX) {
                        c0 = add(c0, sgn > 0 ? term : ng(term));
                        continue;
                    }
                    Id coeff, core;
                    if (!coeffCore(term, coeff, core)) {
                        ok = false; break;
                    }
                    if (sgn < 0) coeff = ng(coeff);
                    if (t[core].op == Op::Exp) {
                        const Id arg = t[core].a;
                        if (!t[arg].hasX) { ok = false; break; }
                        if (E == NIL) E = arg;
                        else if (!sameTree(E, arg)) {
                            ok = false; break;
                        }
                        beta = add(beta, coeff);
                        hasExp = true;
                    } else {
                        if (U == NIL) U = core;
                        else if (!sameTree(U, core)) {
                            ok = false; break;
                        }
                        alpha = add(alpha, coeff);
                        hasLin = true;
                    }
                }
                if (ok && hasLin && hasExp &&
                    !structZero(alpha) && !structZero(beta)) {
                    // E = k*U + d, k and d free of the variable:
                    // recursive affine decomposition through
                    // Add/Sub/Neg and coeffCore scaling (the
                    // round-644 fallback shape).
                    std::function<bool(Id, Id&, Id&, int)>
                        decomp = [&](Id e, Id& p, Id& q,
                                     int depth) -> bool {
                        if (depth > 8) return false;
                        if (!t[e].hasX) {
                            p = cst(0);
                            q = e;
                            return true;
                        }
                        if (sameTree(e, U)) {
                            p = cst(1);
                            q = cst(0);
                            return true;
                        }
                        const Node nd = t[e];
                        if (nd.op == Op::Add ||
                            nd.op == Op::Sub) {
                            Id pa, qa, pb, qb;
                            if (!decomp(nd.a, pa, qa, depth + 1) ||
                                !decomp(nd.b, pb, qb, depth + 1))
                                return false;
                            if (nd.op == Op::Add) {
                                p = add(pa, pb);
                                q = add(qa, qb);
                            } else {
                                p = sub(pa, pb);
                                q = sub(qa, qb);
                            }
                            return true;
                        }
                        if (nd.op == Op::Neg) {
                            if (!decomp(nd.a, p, q, depth + 1))
                                return false;
                            p = ng(p);
                            q = ng(q);
                            return true;
                        }
                        if (nd.op == Op::Mul ||
                            nd.op == Op::Div) {
                            Id coeff, core;
                            if (!coeffCore(e, coeff, core) ||
                                sameTree(core, e))
                                return false;
                            Id pc, qc;
                            if (!decomp(core, pc, qc, depth + 1))
                                return false;
                            p = mul(coeff, pc);
                            q = mul(coeff, qc);
                            return true;
                        }
                        return false;
                    };
                    Id k, d;
                    if (decomp(E, k, d, 0) && !structZero(k)) {
                        const Id zarg = leanTree(simplifyTree(
                            mul(dv(mul(k, beta), alpha),
                                mk(Op::Exp,
                                   add(dv(mul(k, sub(R, c0)),
                                          alpha),
                                       d)))));
                        // Round 997: modes 2/3 take W_{-1},
                        // the second real root when zarg < 0.
                        const Id W = mk(wBranchMode >= 2
                                            ? Op::LambertWm1
                                            : Op::LambertW,
                                        zarg);
                        const Id earg =
                            dv(mul(alpha, W), mul(k, beta));
                        const Id Uval = dv(
                            sub(mk(Op::Ln, earg), d), k);
                        const std::size_t condMark = conds.size();
                        addCond(1, add(zarg,
                                       cst(std::exp(-1.0L))));
                        addCond(2, earg);  // = exp(k*U+d) > 0
                        if (U == X) return Uval;
                        const Id sol = invertPhi(U, Uval,
                                                 depth + 1);
                        if (sol != NIL) return sol;
                        conds.resize(condMark);
                    }
                }
            }
            // Round 647 (heavy pass, item 4 part 81): Lambert W
            // inversion of the remaining power/log Phi shapes
            // the round-642 linear-plus-log case cannot see:
            //   (a) Phi = alpha*U^k + beta*ln|p*U| + c0, k in
            //       {2,3,4} (the Phi of y' = y/(y^2+1), Phi =
            //       y^2/2 + ln|y|; of (y+1)/((y+1)^2+1) with
            //       U = y+1): with s = p*U and V = s^k > 0 on
            //       the branch s > 0, ln|s| = ln(V)/k, so Phi
            //       is linear-plus-log in V and W gives V,
            //       s = V^(1/k) principal root.
            //   (b) Phi = alpha*U*ln|p*U| + gamma*U + c0 (the
            //       Phi of y' = 1/ln(y), Phi = y*ln(y) - y):
            //       with s = p*U, s*(alpha*ln|s| + gamma) =
            //       p*(R-c0) =: Q, and t = ln|s| + gamma/alpha
            //       gives t*exp(t) = (Q/alpha)*exp(gamma/alpha),
            //       s = Q/(alpha*W_0(...)) on the branch s > 0.
            //   (c) a factored linear-plus-log Phi,
            //       coeff*(alpha*U + beta*ln|p*U+q|) as the
            //       integrator spells int dy/(1+sqrt(y)) =
            //       2*(sqrt(y) - ln|1+sqrt(y)|) (y' = 1+sqrt(y),
            //       and sqrt(x+y) through the affine route):
            //       distributing the x-free coefficient over the
            //       sum exposes the round-642 shape in
            //       U = sqrt(y). Only when distribution actually
            //       happened, so earlier forms stay byte-identical.
            // alpha, beta, gamma, p, q, c0 are free of the Phi
            // variable; U is any subexpression carrying it and
            // inverts recursively. Principal W_0 branch stated
            // as conditions (argument >= -1/e, s > 0); W_{-1}
            // is not represented. Acceptance still requires
            // the caller's residual verification.
            {
                std::function<bool(Id, Id&, Id&)> coeffCore =
                    [&](Id term, Id& coeff, Id& core) -> bool {
                    const Node nd = t[term];
                    if (!nd.hasX) {
                        coeff = term; core = cst(1);
                        return false;
                    }
                    if (nd.op == Op::Neg) {
                        if (!coeffCore(nd.a, coeff, core)) {
                            coeff = cst(1); core = term;
                            return false;
                        }
                        coeff = ng(coeff);
                        return true;
                    }
                    if (nd.op == Op::Mul) {
                        Id ca = cst(1), ka = cst(1);
                        Id cb = cst(1), kb = cst(1);
                        const bool ha = coeffCore(nd.a, ca, ka);
                        const bool hb = coeffCore(nd.b, cb, kb);
                        if ((t[nd.a].hasX && !ha) ||
                            (t[nd.b].hasX && !hb)) {
                            coeff = cst(1); core = term;
                            return false;
                        }
                        coeff = mul(ca, cb);
                        core = ha && hb ? mul(ka, kb)
                               : ha     ? ka : kb;
                        return ha || hb;
                    }
                    if (nd.op == Op::Div) {
                        if (!t[nd.b].hasX) {
                            if (!coeffCore(nd.a, coeff, core)) {
                                coeff = cst(1); core = term;
                                return false;
                            }
                            coeff = dv(coeff, nd.b);
                            return true;
                        }
                        if (!t[nd.a].hasX) {
                            Id cd = cst(1), kd = cst(1);
                            if (!coeffCore(nd.b, cd, kd)) {
                                coeff = cst(1); core = term;
                                return false;
                            }
                            coeff = dv(nd.a, cd);
                            core = dv(cst(1), kd);
                            return true;
                        }
                        coeff = cst(1); core = term;
                        return false;
                    }
                    coeff = cst(1); core = term;
                    return true;
                };
                // Distribute an x-free coefficient over a sum.
                std::vector<std::pair<Id, int>> terms2;
                bool factored = false;
                for (const auto& [term, sgn] : terms) {
                    Id coeff, core;
                    if (t[term].hasX &&
                        coeffCore(term, coeff, core) &&
                        (t[core].op == Op::Add ||
                         t[core].op == Op::Sub)) {
                        factored = true;
                        std::vector<std::pair<Id, int>> sub;
                        std::function<void(Id, int)> sp =
                            [&](Id e, int s2) {
                                if (t[e].op == Op::Add) {
                                    sp(t[e].a, s2);
                                    sp(t[e].b, s2);
                                } else if (t[e].op == Op::Sub) {
                                    sp(t[e].a, s2);
                                    sp(t[e].b, -s2);
                                } else if (t[e].op == Op::Neg)
                                    sp(t[e].a, -s2);
                                else sub.push_back({e, s2});
                            };
                        sp(core, sgn);
                        for (const auto& [st, ss] : sub)
                            terms2.push_back(
                                {mul(coeff, st), ss});
                    } else
                        terms2.push_back({term, sgn});
                }
                Id c0 = cst(0), beta = cst(0), A = NIL;
                Id alphaPow = NIL, powBase = NIL;
                int powK = 0;
                Id alphaProd = NIL, prodBase = NIL, prodA = NIL;
                Id alphaLin = cst(0), linBase = NIL;
                bool ok = true, hasLog = false;
                for (const auto& [term, sgn] : terms2) {
                    if (!t[term].hasX) {
                        c0 = add(c0, sgn > 0 ? term : ng(term));
                        continue;
                    }
                    Id coeff, core;
                    if (!coeffCore(term, coeff, core)) {
                        ok = false; break;
                    }
                    if (sgn < 0) coeff = ng(coeff);
                    if (t[core].op == Op::Ln) {
                        Id arg = t[core].a;
                        if (t[arg].op == Op::Abs) arg = t[arg].a;
                        if (!t[arg].hasX) { ok = false; break; }
                        if (A == NIL) A = arg;
                        else if (!sameTree(A, arg)) {
                            ok = false; break;
                        }
                        beta = add(beta, coeff);
                        hasLog = true;
                    } else if (t[core].op == Op::PowI &&
                               t[core].n >= 2 && t[core].n <= 4 &&
                               alphaPow == NIL) {
                        alphaPow = coeff;
                        powBase = t[core].a;
                        powK = t[core].n;
                    } else if (t[core].op == Op::Mul &&
                               alphaProd == NIL &&
                               ((t[t[core].a].op == Op::Ln) !=
                                (t[t[core].b].op == Op::Ln))) {
                        const Id lnNode =
                            t[t[core].a].op == Op::Ln
                                ? t[core].a : t[core].b;
                        const Id other =
                            t[t[core].a].op == Op::Ln
                                ? t[core].b : t[core].a;
                        Id arg = t[lnNode].a;
                        if (t[arg].op == Op::Abs) arg = t[arg].a;
                        if (!t[arg].hasX || !t[other].hasX) {
                            ok = false; break;
                        }
                        alphaProd = coeff;
                        prodBase = other;
                        prodA = arg;
                    } else if (linBase == NIL ||
                               sameTree(linBase, core)) {
                        linBase = core;
                        alphaLin = add(alphaLin, coeff);
                    } else { ok = false; break; }
                }
                // A = p*base (q = 0) for cases (a)/(b).
                auto propTo = [&](Id arg, Id base, Id& p) -> bool {
                    if (sameTree(arg, base)) {
                        p = cst(1);
                        return true;
                    }
                    Id coeff, core;
                    if (!coeffCore(arg, coeff, core) ||
                        !sameTree(core, base))
                        return false;
                    p = coeff;
                    return true;
                };
                if (ok && alphaPow != NIL && alphaProd == NIL &&
                    (linBase == NIL ||
                     (powK == 2 && sameTree(linBase, powBase))) &&
                    hasLog &&
                    !structZero(alphaPow) && !structZero(beta)) {
                    // k = 2 with a linear term in the same base
                    // completes the square: alpha*(U+h)^2 +
                    // beta*ln|p*(U+h)| + (c0 - alpha*h^2),
                    // h = alphaLin/(2*alpha) (the expanded Phi
                    // of (y+1)/((y+1)^2+1)); the log argument
                    // must be proportional to U+h.
                    Id effBase = powBase, effC0 = c0;
                    if (linBase != NIL) {
                        const Id h = leanTree(simplifyTree(
                            dv(alphaLin,
                               mul(cst(2), alphaPow))));
                        effBase = add(powBase, h);
                        effC0 = sub(c0, mul(alphaPow,
                                            mul(h, h)));
                    }
                    Id p;
                    if (propTo(A, effBase, p) && !structZero(p)) {
                        const Id alphaV = dv(alphaPow,
                            ipw(p, powK));
                        const Id betaV = dv(beta, cst(powK));
                        const Id k = dv(alphaV, betaV);
                        const Id T = dv(sub(R, effC0), betaV);
                        // Round 997: other real roots. Even k:
                        // V = s^k > 0 keeps the sign of the W
                        // argument, modes 2/3 take the W_{-1}
                        // value of V and modes 1/3 the negative
                        // root s = -V^(1/k). Odd k: V = s^k
                        // carries the sign of s, so modes 1/3
                        // flip the argument sign as in the
                        // linear-plus-log case.
                        const bool oddK = powK % 2 == 1;
                        const Id warg = leanTree(simplifyTree(
                            mul(oddK && wBranchMode % 2
                                    ? ng(k) : k,
                                mk(Op::Exp, T))));
                        const Id Vval = dv(
                            mk(wBranchMode >= 2
                                   ? Op::LambertWm1
                                   : Op::LambertW,
                               warg),
                            k);
                        Id sval = powK == 2
                            ? mk(Op::Sqrt, Vval)
                            : powK == 3
                                ? mk(Op::Cbrt, Vval)
                                : mk(Op::Sqrt,
                                     mk(Op::Sqrt, Vval));
                        if (!oddK && wBranchMode % 2)
                            sval = ng(sval);
                        const Id Uval = dv(sval, p);
                        const std::size_t condMark = conds.size();
                        addCond(1, add(warg,
                                       cst(std::exp(-1.0L))));
                        // V = s^k: > 0 for even k and for the
                        // s > 0 odd branch, < 0 for s < 0 odd
                        addCond(2, oddK && wBranchMode % 2
                                       ? ng(Vval) : Vval);
                        if (effBase == X) return Uval;
                        const Id sol = invertPhi(effBase, Uval,
                                                 depth + 1);
                        if (sol != NIL) return sol;
                        conds.resize(condMark);
                    }
                }
                if (ok && alphaProd != NIL && alphaPow == NIL &&
                    !hasLog && !structZero(alphaProd) &&
                    (linBase == NIL ||
                     sameTree(linBase, prodBase))) {
                    Id p;
                    if (propTo(prodA, prodBase, p) &&
                        !structZero(p)) {
                        const Id gamma = alphaLin;
                        const Id Q = mul(p, sub(R, c0));
                        // Round 997: s < 0 flips the W
                        // argument sign (modes 1/3), modes
                        // 2/3 take W_{-1}, as above.
                        const Id warg = leanTree(simplifyTree(
                            mul(wBranchMode % 2
                                    ? ng(dv(Q, alphaProd))
                                    : dv(Q, alphaProd),
                                mk(Op::Exp,
                                   dv(gamma, alphaProd)))));
                        const Id W = mk(wBranchMode >= 2
                                            ? Op::LambertWm1
                                            : Op::LambertW,
                                        warg);
                        const Id sval = dv(Q, mul(alphaProd, W));
                        const Id Uval = dv(sval, p);
                        const std::size_t condMark = conds.size();
                        addCond(1, add(warg,
                                       cst(std::exp(-1.0L))));
                        // branch s = p*U > 0 (modes 0/2), < 0 else
                        addCond(2, wBranchMode % 2 ? ng(sval)
                                                   : sval);
                        addCond(0, W);
                        if (prodBase == X) return Uval;
                        const Id sol = invertPhi(prodBase, Uval,
                                                 depth + 1);
                        if (sol != NIL) return sol;
                        conds.resize(condMark);
                    }
                }
                if (ok && factored && alphaPow == NIL &&
                    alphaProd == NIL && linBase != NIL &&
                    hasLog && !structZero(alphaLin) &&
                    !structZero(beta)) {
                    // A = p*linBase + q by recursive affine
                    // decomposition (round-644 form).
                    std::function<bool(Id, Id&, Id&, int)>
                        decomp = [&](Id e, Id& p, Id& q,
                                     int depth2) -> bool {
                        if (depth2 > 8) return false;
                        if (!t[e].hasX) {
                            p = cst(0); q = e;
                            return true;
                        }
                        if (sameTree(e, linBase)) {
                            p = cst(1); q = cst(0);
                            return true;
                        }
                        const Node nd = t[e];
                        if (nd.op == Op::Add ||
                            nd.op == Op::Sub) {
                            Id pa, qa, pb, qb;
                            if (!decomp(nd.a, pa, qa, depth2 + 1) ||
                                !decomp(nd.b, pb, qb, depth2 + 1))
                                return false;
                            if (nd.op == Op::Add) {
                                p = add(pa, pb); q = add(qa, qb);
                            } else {
                                p = sub(pa, pb); q = sub(qa, qb);
                            }
                            return true;
                        }
                        if (nd.op == Op::Neg) {
                            if (!decomp(nd.a, p, q, depth2 + 1))
                                return false;
                            p = ng(p); q = ng(q);
                            return true;
                        }
                        if (nd.op == Op::Mul ||
                            nd.op == Op::Div) {
                            Id coeff, core;
                            if (!coeffCore(e, coeff, core) ||
                                sameTree(core, e))
                                return false;
                            Id pc, qc;
                            if (!decomp(core, pc, qc, depth2 + 1))
                                return false;
                            p = mul(coeff, pc);
                            q = mul(coeff, qc);
                            return true;
                        }
                        return false;
                    };
                    Id pp, qq;
                    if (decomp(A, pp, qq, 0) &&
                        !structZero(pp)) {
                        const Id k = dv(alphaLin,
                                        mul(pp, beta));
                        const Id T = add(
                            dv(sub(R, c0), beta),
                            dv(mul(alphaLin, qq),
                               mul(pp, beta)));
                        // Round 997: branch modes as in the
                        // round-642 case above.
                        const Id warg = leanTree(simplifyTree(
                            mul(wBranchMode % 2 ? ng(k) : k,
                                mk(Op::Exp, T))));
                        const Id sval = dv(
                            mk(wBranchMode >= 2
                                   ? Op::LambertWm1
                                   : Op::LambertW,
                               warg),
                            k);
                        const Id Uval = dv(sub(sval, qq), pp);
                        const std::size_t condMark = conds.size();
                        addCond(1, add(warg,
                                       cst(std::exp(-1.0L))));
                        // branch s > 0 (modes 0/2), < 0 else
                        addCond(2, wBranchMode % 2 ? ng(sval)
                                                   : sval);
                        if (linBase == X) return Uval;
                        const Id sol = invertPhi(linBase, Uval,
                                                 depth + 1);
                        if (sol != NIL) return sol;
                        conds.resize(condMark);
                    }
                }
            }
            // Round 589: a*U + b*sqrt(U^2 + k) + c with |a| = |b|
            // (the acosh/asinh form the integrator returns as
            // ln|2*y + 2*sqrt(y^2 - 9)|, say). With a = s*b,
            // T := (R - c)/b = s*U + sqrt(U^2 + k) gives
            // U = (T^2 - k)/(2*s*T) on the branch
            // T - s*U = sqrt(U^2 + k) >= 0, stated as a
            // condition so the condition-aware residual check
            // (verifyDsolve1) samples only that branch. U may
            // be affine in the Phi variable; k and c are free
            // of it. Other |a| != |b| shapes keep refusing.
            {
                Id c0 = cst(0);
                std::vector<std::pair<Id, int>> xt;
                for (const auto& [term, s] : terms) {
                    if (t[term].hasX) xt.push_back({term, s});
                    else c0 = add(c0, s > 0 ? term : ng(term));
                }
                auto coeffOf = [&](Id term, Id& coeff,
                                   Id& core) -> bool {
                    if (t[term].op == Op::Mul) {
                        coeff = cst(1);
                        core = cst(1);
                        std::vector<Id> fac;
                        std::function<void(Id)> flat = [&](Id e) {
                            if (t[e].op == Op::Mul) {
                                flat(t[e].a);
                                flat(t[e].b);
                            } else fac.push_back(e);
                        };
                        flat(term);
                        for (Id fc : fac)
                            if (t[fc].hasX) core = mul(core, fc);
                            else coeff = mul(coeff, fc);
                        return t[core].hasX;
                    }
                    if (t[term].op == Op::Div && t[t[term].a].hasX &&
                        !t[t[term].b].hasX) {
                        coeff = dv(cst(1), t[term].b);
                        core = t[term].a;
                        return true;
                    }
                    coeff = cst(1);
                    core = term;
                    return t[core].hasX;
                };
                if (xt.size() == 2) {
                    for (int sw = 0; sw < 2; ++sw) {
                        const auto [sterm, ss] = xt[sw];
                        const auto [lterm, ls] = xt[1 - sw];
                        Id b, score;
                        if (!coeffOf(sterm, b, score)) continue;
                        if (ss < 0) b = ng(b);
                        Id arg = NIL;
                        if (t[score].op == Op::Sqrt)
                            arg = t[score].a;
                        else if (t[score].op == Op::Pow &&
                                 isC(t[score].b, 0.5L))
                            arg = t[score].a;
                        if (arg == NIL) continue;
                        // Candidates (a, U, cAdj): the linear
                        // term is a*U + cAdj, cAdj x-free. The
                        // third family covers the distributed
                        // affine form 2*y - 2 + 2*sqrt((y-1)^2-9)
                        // (integrator output for a shifted
                        // centre): U is the square's base W and
                        // lterm - a*W must be x-free.
                        std::vector<std::tuple<Id, Id, Id>> lcands;
                        Id a0, U0;
                        if (coeffOf(lterm, a0, U0))
                            lcands.push_back(
                                {ls > 0 ? a0 : ng(a0), U0, cst(0)});
                        lcands.push_back({cst(ls), lterm, cst(0)});
                        {
                            Id W = NIL;
                            std::function<void(Id, int)> wsplit =
                                [&](Id e, int s) {
                                    if (t[e].op == Op::Add) {
                                        wsplit(t[e].a, s);
                                        wsplit(t[e].b, s);
                                    } else if (t[e].op == Op::Sub) {
                                        wsplit(t[e].a, s);
                                        wsplit(t[e].b, -s);
                                    } else if (t[e].op == Op::Neg)
                                        wsplit(t[e].a, -s);
                                    else if (s > 0 && W == NIL) {
                                        if (t[e].op == Op::PowI &&
                                            t[e].n == 2)
                                            W = t[e].a;
                                        else if (t[e].op == Op::Pow &&
                                                 isC(t[e].b, 2))
                                            W = t[e].a;
                                        else if (t[e].op == Op::Mul &&
                                                 t[e].a == t[e].b)
                                            W = t[e].a;
                                    }
                                };
                            wsplit(arg, 1);
                            if (W != NIL && t[W].hasX)
                                for (int sg = -1; sg <= 1; sg += 2) {
                                    const Id a =
                                        sg > 0 ? b : ng(b);
                                    const Id diff = simplifyTree(
                                        expandPoly(sub(
                                            ls > 0 ? lterm
                                                   : ng(lterm),
                                            mul(a, W))));
                                    if (!t[diff].hasX)
                                        lcands.push_back(
                                            {a, W, diff});
                                }
                        }
                        for (const auto& [a, U, cAdj] : lcands) {
                            if (!t[U].hasX || structZero(a) ||
                                structZero(b))
                                continue;
                            int sgn = 0;
                            if (structZero(sub(a, b))) sgn = 1;
                            else if (structZero(add(a, b)))
                                sgn = -1;
                            else continue;
                            std::vector<std::pair<Id, int>> at;
                            std::function<void(Id, int)> asplit =
                                [&](Id e, int s) {
                                    if (t[e].op == Op::Add) {
                                        asplit(t[e].a, s);
                                        asplit(t[e].b, s);
                                    } else if (t[e].op == Op::Sub) {
                                        asplit(t[e].a, s);
                                        asplit(t[e].b, -s);
                                    } else if (t[e].op == Op::Neg)
                                        asplit(t[e].a, -s);
                                    else at.push_back({e, s});
                                };
                            asplit(arg, 1);
                            Id k = cst(0);
                            bool sq = false, okk = true;
                            for (const auto& [term, s] : at) {
                                const bool isSq =
                                    (t[term].op == Op::PowI &&
                                     t[term].n == 2 &&
                                     t[term].a == U) ||
                                    (t[term].op == Op::Pow &&
                                     isC(t[term].b, 2) &&
                                     t[term].a == U) ||
                                    (t[term].op == Op::Mul &&
                                     t[term].a == U &&
                                     t[term].b == U);
                                if (isSq && s > 0 && !sq) sq = true;
                                else if (!t[term].hasX)
                                    k = add(k, s > 0 ? term
                                                      : ng(term));
                                else okk = false;
                            }
                            if (!sq || !okk) continue;
                            const Id T =
                                dv(sub(R, add(c0, cAdj)), b);
                            const Id Uval = dv(
                                sub(mul(T, T), k),
                                mul(cst(2 * sgn), T));
                            addCond(0, T);
                            addCond(1, sub(T, mul(cst(sgn), Uval)));
                            return invertPhi(U, Uval, depth + 1);
                        }
                    }
                }
            }
            // Round 599 (heavy pass, item 4 part 37): Phi a
            // polynomial (span <= 4, negative powers allowed)
            // in a common core u = X^(1/d), d in {2,3,4,6},
            // extended in round 636 to d = 1 with negative
            // powers: a Laurent Phi in X itself (y + 1/y,
            // y^2 - 1/y^2, ...), which no earlier branch read
            // (the polynomial branch needs nonnegative powers,
            // the rational branch a single Div spelling; the
            // integrator returns the expanded Add form).
            // Clearing X^(-minK) gives a polynomial equation
            // of degree span <= 4 in X, X != 0 stated.
            // u = ln|X| or u = exp(X): the Phi of separable /
            // homogeneous / exact shapes like Phi = (2/3)*y^(3/2)
            // + y (y' = (sqrt(x)+1)/(sqrt(y)+1)), Phi = y +
            // sqrt(y), Phi = (ln y)^2 + ln y or Phi = exp(2y) -
            // exp(y), which no earlier branch reads (the
            // polynomial branch needs integer powers of X
            // itself, composition needs a single outer
            // function). The u-polynomial is inverted by this
            // same function on the X slot (u = X there, R
            // riding as a coefficient expression, the log-sum
            // pattern; negative powers clear denominators
            // against R), then X = u^d (u >= 0 stated for even
            // d, the principal root), X = exp(u) (positive
            // branch of ln|X|) or X = ln(u) (u > 0 stated).
            // Acceptance still requires the caller's residual
            // verification.
            {
                struct PT { Id coeff; int base; double expo; };
                std::vector<PT> pts;
                bool okAll = true;
                for (const auto& [term, sgn] : terms) {
                    if (!t[term].hasX) {
                        pts.push_back({sgn > 0 ? term : ng(term),
                                       -1, 0.0});
                        continue;
                    }
                    Id coeff = cst(sgn);
                    int base = -1;
                    double expo = 0.0;
                    bool ok = true;
                    std::function<void(Id, int)> walk =
                        [&](Id e, int inv) {
                        if (!ok) return;
                        if (!t[e].hasX) {
                            coeff = inv > 0 ? mul(coeff, e)
                                            : dv(coeff, e);
                            return;
                        }
                        const Node en = t[e];
                        auto setBase = [&](int b, double ex) {
                            if (base != -1 && base != b) {
                                ok = false; return;
                            }
                            base = b; expo += inv * ex;
                        };
                        if (e == X) { setBase(0, 1.0); return; }
                        switch (en.op) {
                            case Op::Mul:
                                walk(en.a, inv); walk(en.b, inv);
                                return;
                            case Op::Div:
                                walk(en.a, inv); walk(en.b, -inv);
                                return;
                            case Op::Neg:
                                coeff = ng(coeff);
                                walk(en.a, inv);
                                return;
                            case Op::Sqrt:
                                if (en.a == X) setBase(0, 0.5);
                                else ok = false;
                                return;
                            case Op::Cbrt:
                                if (en.a == X) setBase(0, 1.0 / 3.0);
                                else ok = false;
                                return;
                            case Op::PowI: {
                                const Id a = en.a;
                                if (a == X) setBase(0, en.n);
                                else if (t[a].op == Op::Ln &&
                                         (t[a].a == X ||
                                          (t[t[a].a].op == Op::Abs &&
                                           t[t[a].a].a == X)))
                                    setBase(1, en.n);
                                else if (t[a].op == Op::Exp &&
                                         t[a].a == X)
                                    setBase(2, en.n);
                                else ok = false;
                                return;
                            }
                            case Op::Pow: {
                                const double ev = boundVal(en.b);
                                if (!(ev == ev)) { ok = false; return; }
                                if (en.a == X) setBase(0, ev);
                                else if (t[en.a].op == Op::Ln &&
                                         (t[en.a].a == X ||
                                          (t[t[en.a].a].op == Op::Abs &&
                                           t[t[en.a].a].a == X)))
                                    setBase(1, ev);
                                else if (t[en.a].op == Op::Exp &&
                                         t[en.a].a == X)
                                    setBase(2, ev);
                                else ok = false;
                                return;
                            }
                            case Op::Ln:
                                if (en.a == X ||
                                    (t[en.a].op == Op::Abs &&
                                     t[en.a].a == X))
                                    setBase(1, 1.0);
                                else ok = false;
                                return;
                            case Op::Exp: {
                                if (en.a == X) { setBase(2, 1.0); return; }
                                const Id ratio = leanTree(
                                    simplifyTree(dv(en.a, X)));
                                const double cv = boundVal(ratio);
                                if (cv == cv && cv != 0.0 &&
                                    !t[ratio].hasX)
                                    setBase(2, cv);
                                else ok = false;
                                return;
                            }
                            default: ok = false; return;
                        }
                    };
                    walk(term, 1);
                    if (!ok || base == -1) { okAll = false; break; }
                    pts.push_back({coeff, base, expo});
                }
                if (okAll && pts.size() >= 2) {
                    int theBase = -1;
                    for (const auto& pt : pts)
                        if (pt.base != -1) {
                            if (theBase != -1 &&
                                theBase != pt.base)
                                theBase = -2;
                            else theBase = pt.base;
                        }
                    const int ds[] = {1, 2, 3, 4, 6};
                    const int nD = theBase == 0 ? 5 : 1;
                    for (int di = 0; di < nD && theBase >= 0; ++di) {
                        const int d = theBase == 0 ? ds[di] : 1;
                        std::vector<std::pair<Id, int>> ks;
                        int minK = 99, maxK = -99;
                        bool good = true, novel = false;
                        for (const auto& pt : pts) {
                            const double kd = pt.expo * d;
                            const long k = std::lround(kd);
                            if (std::fabs(kd - k) > 1e-9 ||
                                k < -4 || k > 4) {
                                good = false; break;
                            }
                            ks.push_back({pt.coeff,
                                          static_cast<int>(k)});
                            minK = std::min(minK, (int)k);
                            maxK = std::max(maxK, (int)k);
                            if (theBase == 0 &&
                                (k % d != 0 ||
                                 (d == 1 && k < 0)))
                                novel = true;
                            if (theBase != 0 &&
                                (k >= 2 || k < 0))
                                novel = true;
                        }
                        if (!good || !novel || maxK - minK > 4 ||
                            (maxK < 1 && minK >= 0))
                            continue;
                        Id tree = cst(0);
                        for (const auto& [cf, k] : ks) {
                            const int kk = minK < 0 ? k - minK : k;
                            tree = add(tree, kk == 0
                                ? cf
                                : mul(cf, ipw(X, kk)));
                        }
                        Id target = R;
                        if (minK < 0) {
                            tree = sub(tree,
                                       mul(R, ipw(X, -minK)));
                            target = cst(0);
                        }
                        tree = leanTree(simplifyTree(
                            expandPoly(tree)));
                        const std::size_t condMark = conds.size();
                        const Id u = invertPhi(tree, target,
                                               depth + 1);
                        if (u == NIL) {
                            conds.resize(condMark);
                            continue;
                        }
                        if (theBase == 0) {
                            if (d % 2 == 0) addCond(1, u);
                            if (minK < 0) addCond(0, u);
                            return ipw(u, d);
                        }
                        if (theBase == 1) {
                            if (minK < 0) addCond(0, u);
                            return mk(Op::Exp, u);
                        }
                        addCond(2, u);
                        return mk(Op::Ln, u);
                    }
                }
            }
            Id xPart = cst(0), cPart = cst(0);
            for (const auto& [term, s] : terms) {
                const Id st = s > 0 ? term : ng(term);
                if (t[term].hasX) xPart = add(xPart, st);
                else cPart = add(cPart, st);
            }
            if (structZero(cPart) || !t[xPart].hasX) return NIL;
            return invertPhi(xPart, sub(R, cPart), depth + 1);
        }
        case Op::Mul: {
            std::vector<Id> fac;
            std::function<void(Id)> flat = [&](Id e) {
                if (t[e].op == Op::Mul) { flat(t[e].a); flat(t[e].b); }
                else fac.push_back(e);
            };
            flat(phi);
            Id coeff = cst(1), rest = cst(1);
            for (Id fc : fac)
                if (t[fc].hasX) rest = mul(rest, fc);
                else coeff = mul(coeff, fc);
            if (structZero(coeff) || !t[rest].hasX) return NIL;
            if (isC(coeff, 1)) return NIL;  // product of x-factors
            return invertPhi(rest, dv(R, coeff), depth + 1);
        }
        case Op::Div: {
            if (!t[nd.b].hasX)
                return invertPhi(nd.a, mul(R, nd.b), depth + 1);
            if (!t[nd.a].hasX)
                return invertPhi(nd.b, dv(nd.a, R), depth + 1);
            std::vector<Id> nc, dc;  // Moebius (a*y+b)/(c*y+d)
            if (polyCoefExprUpTo(nd.a, nc, 1) &&
                polyCoefExprUpTo(nd.b, dc, 1)) {
                const Id a = nc.size() > 1 ? nc[1] : cst(0);
                const Id b = nc[0];
                const Id c = dc.size() > 1 ? dc[1] : cst(0);
                const Id d = dc[0];
                if (!structZero(a) || !structZero(c))
                    return dv(sub(b, mul(d, R)), sub(mul(c, R), a));
            }
            // Round 589: Moebius in a common subexpression,
            // (a*U + b)/(c*U + d) with U carrying the Phi
            // variable (U = tan(y/2) in Phi = k*ln|(tan(y/2) -
            // c)/(tan(y/2) + c)| from 1/(a + b*cos y), say):
            // solve for U, then invert U itself.
            {
                auto affineU = [&](Id e, Id& a, Id& b,
                                   Id& U) -> bool {
                    std::vector<std::pair<Id, int>> terms;
                    std::function<void(Id, int)> split =
                        [&](Id u, int s) {
                            if (t[u].op == Op::Add) {
                                split(t[u].a, s);
                                split(t[u].b, s);
                            } else if (t[u].op == Op::Sub) {
                                split(t[u].a, s);
                                split(t[u].b, -s);
                            } else if (t[u].op == Op::Neg)
                                split(t[u].a, -s);
                            else terms.push_back({u, s});
                        };
                    split(e, 1);
                    a = cst(0);
                    b = cst(0);
                    U = NIL;
                    for (const auto& [term, s] : terms) {
                        if (!t[term].hasX) {
                            b = add(b, s > 0 ? term : ng(term));
                            continue;
                        }
                        if (U != NIL) return false;
                        // term = coeff*U, coeff x-free.
                        if (t[term].op == Op::Mul) {
                            Id coeff = cst(1), core = cst(1);
                            std::vector<Id> fac;
                            std::function<void(Id)> flat =
                                [&](Id u) {
                                    if (t[u].op == Op::Mul) {
                                        flat(t[u].a);
                                        flat(t[u].b);
                                    } else fac.push_back(u);
                                };
                            flat(term);
                            for (Id fc : fac)
                                if (t[fc].hasX)
                                    core = mul(core, fc);
                                else coeff = mul(coeff, fc);
                            if (!t[core].hasX) return false;
                            a = s > 0 ? coeff : ng(coeff);
                            U = core;
                        } else if (t[term].op == Op::Div &&
                                   t[t[term].a].hasX &&
                                   !t[t[term].b].hasX) {
                            a = dv(cst(s), t[term].b);
                            U = t[term].a;
                        } else {
                            a = cst(s);
                            U = term;
                        }
                    }
                    return true;
                };
                Id a, b, U1, c, d, U2;
                if (affineU(nd.a, a, b, U1) &&
                    affineU(nd.b, c, d, U2) && U1 != NIL &&
                    U1 == U2 &&
                    !structZero(sub(mul(a, d), mul(b, c))))
                    return invertPhi(
                        U1,
                        dv(sub(b, mul(d, R)), sub(mul(c, R), a)),
                        depth + 1);
            }
            // Round 593/599 (heavy pass, item 4 parts 31/37):
            // rational Phi P(y)/Q(y) with P, Q polynomials of
            // degree <= 4 (the Moebius degree-1 case above
            // keeps its leaner form): P(y) - R*Q(y) = 0 is a
            // polynomial equation of degree <= 3 whose
            // coefficients carry R, solved by the quadratic
            // formula / real Cardano branch with the
            // discriminant >= 0 and leading coefficient != 0
            // stated as conditions, as with the polynomial
            // Phi above. This is the Phi = ln(P/Q) shape
            // after the Ln case exponentiates, and the
            // rational potential of exact / homogeneous
            // families. Acceptance still requires the
            // caller's residual verification.
            {
                std::vector<Id> nc3, dc3;
                if (polyCoefExprUpTo(nd.a, nc3, 4) &&
                    polyCoefExprUpTo(nd.b, dc3, 4)) {
                    Id cf[5];
                    int deg = -1;
                    for (int i = 0; i < 5; ++i) {
                        const Id nv = i < static_cast<int>(
                                              nc3.size())
                                          ? nc3[i] : cst(0);
                        const Id dvv = i < static_cast<int>(
                                               dc3.size())
                                           ? dc3[i] : cst(0);
                        cf[i] = leanTree(simplifyTree(
                            sub(nv, mul(R, dvv))));
                        if (!structZero(cf[i])) deg = i;
                    }
                    if (deg == 2) {
                        addCond(0, cf[2]);
                        const Id disc = leanTree(simplifyTree(
                            sub(mul(cf[1], cf[1]),
                                mul(cst(4),
                                    mul(cf[2], cf[0])))));
                        addCond(1, disc);
                        return dv(add(ng(cf[1]),
                                      mk(Op::Sqrt, disc)),
                                  mul(cst(2), cf[2]));
                    }
                    if (deg == 3) {
                        addCond(0, cf[3]);
                        const Id B = dv(cf[2], cf[3]);
                        const Id C = dv(cf[1], cf[3]);
                        const Id pp = sub(
                            C, dv(mul(B, B), cst(3)));
                        const Id qq = add(
                            sub(dv(mul(cst(2),
                                       mul(mul(B, B), B)),
                                   cst(27)),
                                dv(mul(B, C), cst(3))),
                            dv(cf[0], cf[3]));
                        const Id half = dv(qq, cst(2));
                        const Id third = dv(pp, cst(3));
                        const Id disc = leanTree(
                            simplifyTree(add(
                                mul(half, half),
                                mul(mul(third, third),
                                    third))));
                        addCond(1, disc);
                        const Id sq = mk(Op::Sqrt, disc);
                        const Id tt = add(
                            mk(Op::Cbrt, add(ng(half), sq)),
                            mk(Op::Cbrt, sub(ng(half), sq)));
                        return sub(tt, dv(B, cst(3)));
                    }
                    if (deg == 4) {
                        // Round 599: quartic numerator-minus-R-
                        // denominator by Ferrari, the polynomial
                        // quartic branch above with R-carrying
                        // coefficients (leading != 0 and the
                        // branch conditions stated, as there).
                        addCond(0, cf[4]);
                        const Id B = dv(cf[3], cf[4]);
                        const Id C = dv(cf[2], cf[4]);
                        const Id D = dv(cf[1], cf[4]);
                        const Id E = dv(cf[0], cf[4]);
                        const Id B2 = mul(B, B);
                        const Id pp = leanTree(simplifyTree(sub(
                            C, dv(mul(cst(3), B2), cst(8)))));
                        const Id qq = leanTree(simplifyTree(add(
                            sub(D, dv(mul(B, C), cst(2))),
                            dv(mul(B2, B), cst(8)))));
                        const Id rr = leanTree(simplifyTree(add(
                            sub(E, dv(mul(B, D), cst(4))),
                            sub(dv(mul(B2, C), cst(16)),
                                dv(mul(cst(3), mul(B2, B2)),
                                   cst(256))))));
                        if (structZero(qq)) {
                            const Id disc = leanTree(
                                simplifyTree(sub(
                                    mul(pp, pp),
                                    mul(cst(4), rr))));
                            addCond(1, disc);
                            const Id t2 = dv(add(
                                ng(pp), mk(Op::Sqrt, disc)),
                                cst(2));
                            addCond(1, t2);
                            return sub(mk(Op::Sqrt, t2),
                                       dv(B, cst(4)));
                        }
                        const Id P = leanTree(simplifyTree(sub(
                            ng(dv(mul(pp, pp), cst(12))), rr)));
                        const Id Q = leanTree(simplifyTree(add(
                            sub(dv(mul(pp, rr), cst(3)),
                                dv(mul(mul(pp, pp), pp),
                                   cst(108))),
                            ng(dv(mul(qq, qq), cst(8))))));
                        const Id half = dv(Q, cst(2));
                        const Id third = dv(P, cst(3));
                        const Id disc = leanTree(
                            simplifyTree(add(
                                mul(half, half),
                                mul(mul(third, third),
                                    third))));
                        addCond(1, disc);
                        const Id sq = mk(Op::Sqrt, disc);
                        const Id ss = add(
                            mk(Op::Cbrt, add(ng(half), sq)),
                            mk(Op::Cbrt, sub(ng(half), sq)));
                        const Id m = leanTree(simplifyTree(
                            sub(ss, dv(pp, cst(3)))));
                        addCond(2, m);
                        addCond(0, qq);
                        const Id w = mk(Op::Sqrt, mul(cst(2), m));
                        const double qv = boundVal(qq);
                        Id sigma, absq;
                        if (qv == qv && qv != 0.0) {
                            sigma = cst(qv > 0 ? -1 : 1);
                            absq = qv > 0 ? qq : ng(qq);
                        } else {
                            absq = mk(Op::Abs, qq);
                            sigma = ng(dv(qq, absq));
                        }
                        const Id inner = leanTree(
                            simplifyTree(add(
                                sub(mul(cst(-2), pp),
                                    mul(cst(2), m)),
                                dv(mul(cst(2), absq), w))));
                        addCond(1, inner);
                        const Id tt = dv(add(
                            mul(sigma, w),
                            mk(Op::Sqrt, inner)), cst(2));
                        return sub(tt, dv(B, cst(4)));
                    }
                }
            }
            // Round 640 (heavy pass, item 4 part 75): ratio of
            // affine trig forms in one argument,
            // (a0 + a1*sin W + a2*cos W) /
            // (b0 + b1*sin W + b2*cos W) = R, with x-free
            // coefficients and both sin and cos present (a
            // single one is the Moebius-in-U case above). This
            // is the Phi the separable family refused for
            // y' = cos y and kin: int dy/cos y returns
            // ln|(1 + sin y)/cos y| at numeric coefficient
            // (the parametric spelling goes through tan(y/2)
            // and already inverted), and no branch read the
            // ratio of two different trig functions. With
            // t = tan(W/2), sin W = 2t/(1+t^2) and
            // cos W = (1-t^2)/(1+t^2), the ratio is a
            // quadratic over a quadratic in t; clearing gives
            // a quadratic in t (discriminant >= 0 and leading
            // coefficient != 0 stated), W = 2*atan(t) on the
            // principal period -pi < W < pi, then W itself
            // inverts. The eight classical half-angle patterns
            // ((1+sin W)/cos W = tan(W/2+pi/4),
            // (1-cos W)/sin W = tan(W/2), and kin, numeric
            // coefficients up to a common scale) take the lean
            // closed form instead of the quadratic root.
            // Acceptance still requires the caller's residual
            // verification.
            {
                auto trigAffine = [&](Id e, Id cf[3],
                                      Id& W) -> bool {
                    std::vector<std::pair<Id, int>> terms;
                    std::function<void(Id, int)> split =
                        [&](Id u, int s) {
                            if (t[u].op == Op::Add) {
                                split(t[u].a, s);
                                split(t[u].b, s);
                            } else if (t[u].op == Op::Sub) {
                                split(t[u].a, s);
                                split(t[u].b, -s);
                            } else if (t[u].op == Op::Neg)
                                split(t[u].a, -s);
                            else terms.push_back({u, s});
                        };
                    split(e, 1);
                    cf[0] = cf[1] = cf[2] = cst(0);
                    W = NIL;
                    for (const auto& [term, s] : terms) {
                        if (!t[term].hasX) {
                            cf[0] = add(cf[0],
                                        s > 0 ? term : ng(term));
                            continue;
                        }
                        Id coeff = cst(s), core = term;
                        if (t[term].op == Op::Mul) {
                            coeff = cst(s);
                            core = NIL;
                            std::vector<Id> fac;
                            std::function<void(Id)> flat =
                                [&](Id u) {
                                    if (t[u].op == Op::Mul) {
                                        flat(t[u].a);
                                        flat(t[u].b);
                                    } else fac.push_back(u);
                                };
                            flat(term);
                            for (Id fc : fac) {
                                if (t[fc].hasX) {
                                    if (core != NIL)
                                        return false;
                                    core = fc;
                                } else coeff = mul(coeff, fc);
                            }
                            if (core == NIL) return false;
                        } else if (t[term].op == Op::Div &&
                                   t[t[term].a].hasX &&
                                   !t[t[term].b].hasX) {
                            coeff = dv(cst(s), t[term].b);
                            core = t[term].a;
                        }
                        if (t[core].op != Op::Sin &&
                            t[core].op != Op::Cos)
                            return false;
                        const Id arg = t[core].a;
                        if (!t[arg].hasX) return false;
                        if (W == NIL) W = arg;
                        else if (W != arg) return false;
                        const int k =
                            t[core].op == Op::Sin ? 1 : 2;
                        cf[k] = add(cf[k], coeff);
                    }
                    return W != NIL;
                };
                Id A[3], B[3], W1, W2;
                if (trigAffine(nd.a, A, W1) &&
                    trigAffine(nd.b, B, W2) && W1 == W2) {
                    const bool hasSin =
                        !structZero(A[1]) || !structZero(B[1]);
                    const bool hasCos =
                        !structZero(A[2]) || !structZero(B[2]);
                    if (hasSin && hasCos) {
                        const std::size_t condMark = conds.size();
                        Id Wval = NIL;
                        // Lean half-angle patterns, numeric
                        // coefficients up to scale.
                        double av[3], bv[3];
                        bool numeric = true;
                        for (int i = 0; i < 3; ++i) {
                            av[i] = boundVal(A[i]);
                            bv[i] = boundVal(B[i]);
                            if (!(av[i] == av[i]) ||
                                !(bv[i] == bv[i]))
                                numeric = false;
                        }
                        if (numeric) {
                            // kind: 0 tan(W/2+pi/4),
                            // 1 tan(pi/4-W/2), 2 tan(W/2),
                            // 3 cot(W/2)
                            static const double pat[8][6] = {
                                {1, 1, 0, 0, 0, 1},
                                {1, -1, 0, 0, 0, 1},
                                {0, 0, 1, 1, 1, 0},
                                {0, 0, 1, 1, -1, 0},
                                {1, 0, -1, 0, 1, 0},
                                {0, 1, 0, 1, 0, 1},
                                {1, 0, 1, 0, 1, 0},
                                {0, 1, 0, 1, 0, -1}};
                            static const int kind[8] = {
                                0, 1, 1, 0, 2, 2, 3, 3};
                            for (int p = 0; p < 8 && Wval == NIL;
                                 ++p) {
                                double alpha = 0, beta = 0;
                                bool okp = true;
                                for (int i = 0; i < 3; ++i) {
                                    const double pa = pat[p][i];
                                    const double pb =
                                        pat[p][i + 3];
                                    if (pa == 0) {
                                        if (std::fabs(av[i]) >
                                            1e-12)
                                            okp = false;
                                    } else if (alpha == 0)
                                        alpha = av[i] / pa;
                                    else if (std::fabs(
                                                 av[i] -
                                                 alpha * pa) >
                                             1e-12 *
                                                 std::max(
                                                     1.0,
                                                     std::fabs(
                                                         av[i])))
                                        okp = false;
                                    if (pb == 0) {
                                        if (std::fabs(bv[i]) >
                                            1e-12)
                                            okp = false;
                                    } else if (beta == 0)
                                        beta = bv[i] / pb;
                                    else if (std::fabs(
                                                 bv[i] -
                                                 beta * pb) >
                                             1e-12 *
                                                 std::max(
                                                     1.0,
                                                     std::fabs(
                                                         bv[i])))
                                        okp = false;
                                }
                                if (!okp || alpha == 0 ||
                                    beta == 0)
                                    continue;
                                const Id al = cst(
                                    static_cast<long double>(
                                        alpha / beta));
                                const Id q = dv(R, al);
                                const Id halfPi = cst(
                                    1.5707963267948966L);
                                switch (kind[p]) {
                                    case 0:
                                        Wval = sub(
                                            mul(cst(2),
                                                mk(Op::Atan, q)),
                                            halfPi);
                                        break;
                                    case 1:
                                        Wval = sub(
                                            halfPi,
                                            mul(cst(2),
                                                mk(Op::Atan, q)));
                                        break;
                                    case 2:
                                        Wval = mul(
                                            cst(2),
                                            mk(Op::Atan, q));
                                        break;
                                    default:
                                        Wval = mul(
                                            cst(2),
                                            mk(Op::Atan,
                                               dv(al, R)));
                                        break;
                                }
                            }
                        }
                        if (Wval == NIL) {
                            // General quadratic in t=tan(W/2).
                            Id cf[3];
                            for (int i = 0; i < 3; ++i) {
                                const Id nv =
                                    i == 0 ? add(A[0], A[2])
                                    : i == 1
                                        ? mul(cst(2), A[1])
                                        : sub(A[0], A[2]);
                                const Id dvv =
                                    i == 0 ? add(B[0], B[2])
                                    : i == 1
                                        ? mul(cst(2), B[1])
                                        : sub(B[0], B[2]);
                                cf[i] = leanTree(simplifyTree(
                                    sub(nv, mul(R, dvv))));
                            }
                            Id tt = NIL;
                            if (structZero(cf[2])) {
                                if (!structZero(cf[1])) {
                                    addCond(0, cf[1]);
                                    tt = dv(ng(cf[0]), cf[1]);
                                }
                            } else {
                                addCond(0, cf[2]);
                                const Id disc =
                                    leanTree(simplifyTree(sub(
                                        mul(cf[1], cf[1]),
                                        mul(cst(4),
                                            mul(cf[2],
                                                cf[0])))));
                                addCond(1, disc);
                                tt = dv(add(ng(cf[1]),
                                            mk(Op::Sqrt, disc)),
                                        mul(cst(2), cf[2]));
                            }
                            if (tt != NIL)
                                Wval = mul(cst(2),
                                           mk(Op::Atan, tt));
                        }
                        if (Wval != NIL) {
                            const Id sol = invertPhi(
                                W1, Wval, depth + 1);
                            if (sol != NIL) return sol;
                        }
                        conds.resize(condMark);
                    }
                }
            }
            return NIL;
        }
        case Op::Neg: return invertPhi(nd.a, ng(R), depth + 1);
        case Op::PowI: {
            if (nd.n == 0) return NIL;
            if (nd.n % 2 == 0) addCond(1, R);  // R = U^n >= 0
            return invertPhi(nd.a, pw(R, cst(1.0L / nd.n)), depth + 1);
        }
        case Op::Pow: {
            if (!t[nd.b].hasX && !structZero(nd.b))
                return invertPhi(nd.a, pw(R, dv(cst(1), nd.b)), depth + 1);
            if (!t[nd.a].hasX)
                return invertPhi(nd.b,
                                 dv(mk(Op::Ln, R), mk(Op::Ln, nd.a)),
                                 depth + 1);
            return NIL;
        }
        case Op::Sqrt:
            addCond(1, R);
            return invertPhi(nd.a, ipw(R, 2), depth + 1);
        case Op::Cbrt: return invertPhi(nd.a, ipw(R, 3), depth + 1);
        case Op::Abs:
            addCond(1, R);  // principal branch U = R >= 0
            return invertPhi(nd.a, R, depth + 1);
        case Op::Exp: return invertPhi(nd.a, mk(Op::Ln, R), depth + 1);
        case Op::Ln: {
            const Id u = t[nd.a].op == Op::Abs ? t[nd.a].a : nd.a;
            return invertPhi(u, mk(Op::Exp, R), depth + 1);
        }
        case Op::Sin:
            addCond(3, R, cst(-1), cst(1));
            return invertPhi(nd.a, mk(Op::Asin, R), depth + 1);
        case Op::Cos:
            addCond(3, R, cst(-1), cst(1));
            return invertPhi(nd.a, mk(Op::Acos, R), depth + 1);
        case Op::Tan: return invertPhi(nd.a, mk(Op::Atan, R), depth + 1);
        case Op::Asin:  // principal branch: R in [-pi/2, pi/2]
            addCond(3, R, cst(-1.5707963267948966L),
                    cst(1.5707963267948966L));
            return invertPhi(nd.a, mk(Op::Sin, R), depth + 1);
        case Op::Acos:  // principal branch: R in [0, pi]
            addCond(3, R, cst(0), cst(3.141592653589793L));
            return invertPhi(nd.a, mk(Op::Cos, R), depth + 1);
        case Op::Atan: return invertPhi(nd.a, mk(Op::Tan, R), depth + 1);
        case Op::Sinh: return invertPhi(nd.a, mk(Op::Asinh, R), depth + 1);
        case Op::Cosh: return invertPhi(nd.a, mk(Op::Acosh, R), depth + 1);
        case Op::Tanh: return invertPhi(nd.a, mk(Op::Atanh, R), depth + 1);
        case Op::Asinh: return invertPhi(nd.a, mk(Op::Sinh, R), depth + 1);
        case Op::Acosh: return invertPhi(nd.a, mk(Op::Cosh, R), depth + 1);
        case Op::Atanh: return invertPhi(nd.a, mk(Op::Tanh, R), depth + 1);
        default: return NIL;
    }
}
inline Id Engine::separable1(Id f, bool hasIC, Id x0, Id y0) {
    if (!hasVarY(f) || scanOp(f, Op::VarZ) || scanOp(f, Op::VarU) ||
        scanOp(f, Op::VarYp) || scanOp(f, Op::Pw) ||
        scanOp(f, Op::Dirac) || scanOp(f, Op::Int))
        return NIL;
    // Round 589: trailing base points with |y0| > 3 / |y0| < 1
    // appended (existing order first, so earlier forms stay
    // byte-identical): sqrt(y^2 - 9) is NaN at every old y0 and
    // sqrt(1 - y^2) vanishes or is NaN there, so separable
    // shapes on those domains never got a base point.
    static const double cand[][2] = {{1, 1}, {2, 1}, {1, 2}, {-1, 1},
                                     {1, -1}, {0.7, 1.3}, {3, 2}, {1, 0},
                                     {1, 4}, {1, -4}, {0.5, 0.5},
                                     {2, 0.5}};
    static const long double sets[][8] = {
        {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
        {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L, 1.07L, 0.37L},
        {0.71L, 0.23L, 2.11L, 1.43L, 0.53L, 1.71L, 0.89L, 2.29L},
    };
    std::vector<std::size_t> unbound;
    for (std::size_t i = 0; i < paramVals.size(); ++i)
        if (std::isnan(static_cast<double>(paramVals[i])))
            unbound.push_back(i);
    for (const auto& cd : cand) {
        const Id G = simplifyTree(substVar(f, 1, cst(cd[1])));
        const Id H = simplifyTree(substVar(f, 0, cst(cd[0])));
        const Id c = simplifyTree(substVar(G, 0, cst(cd[0])));
        if (structZero(G) || structZero(H) || structZero(c) ||
            hasVarY(G) || t[H].hasX || t[c].hasX || hasVarY(c))
            continue;
        // Numeric separability: f(x,y)*c == G(x)*H(y) on a grid.
        bool separable = false;
        const int nSets = unbound.empty() ? 1 : 3;
        for (int s = 0; s < nSets && !separable; ++s) {
            for (std::size_t k = 0; k < unbound.size(); ++k)
                paramVals[unbound[k]] =
                    sets[s][k % 8] *
                    (1.0L + 0.17L * static_cast<long double>(k / 8));
            const long double cv = evalL(c);
            int good = 0;
            bool bad = false;
            if (std::isfinite(cv) && cv != 0.0L) {
                static const long double xs[] = {0.3L, 0.7L, 1.3L,
                                                 2.1L, -0.6L, 3.1L};
                static const long double ys[] = {0.4L, 0.9L, 1.6L,
                                                 2.4L, -0.8L};
                auto grid = [&](const long double* gxs, int nx,
                                const long double* gys, int ny,
                                int& ggood, bool& gbad) {
                    for (int j = 0; j < ny && !gbad; ++j) {
                        const long double yv = gys[j];
                        const Id fy = substVar(f, 1, cst(yv));
                        const long double hv =
                            evalL(substVar(H, 1, cst(yv)));
                        for (int i = 0; i < nx; ++i) {
                            const long double xv = gxs[i];
                            const long double fv =
                                evalAtL(fy, xv);
                            const long double gv =
                                evalAtL(G, xv);
                            if (!std::isfinite(fv) ||
                                !std::isfinite(gv) ||
                                !std::isfinite(hv))
                                continue;
                            const long double lhs = fv * cv;
                            const long double rhs = gv * hv;
                            const long double scale =
                                std::max({1.0L, std::fabs(lhs),
                                          std::fabs(rhs)});
                            if (std::fabs(lhs - rhs) >
                                1e-8L * scale) {
                                gbad = true;
                                break;
                            }
                            ++ggood;
                        }
                    }
                };
                grid(xs, 6, ys, 5, good, bad);
                // Round 589: only when the original grid had too
                // few finite points (domain shapes like
                // sqrt(y^2 - 9), sqrt(1 - y^2)/sqrt(1 - x^2)),
                // retry on a wider grid; old detections are
                // untouched.
                if (!bad && good < 10) {
                    static const long double xs2[] = {
                        0.5L, -0.5L, 4.1L, -4.1L, 0.3L, 1.3L};
                    static const long double ys2[] = {
                        4.1L, -4.1L, 0.5L, -0.5L, 0.4L, 1.6L};
                    good = 0;
                    grid(xs2, 6, ys2, 6, good, bad);
                }
                // Round 652: when both x and y are domain-
                // restricted (sqrt(1 - y^2)/sqrt(1 - x^2)),
                // each grid above still finds only 9 finite
                // points (3 in-domain x values times 3
                // in-domain y values), one short of the
                // detection threshold. A third grid inside
                // (-1, 1) on both axes, tried only when the
                // first two grids were inconclusive and never
                // contradicted separability, so every earlier
                // detection is untouched. Acceptance still
                // requires verifyDsolve1.
                if (!bad && good < 10) {
                    static const long double xs3[] = {
                        0.1L, -0.1L, 0.9L, -0.9L, 0.5L, -0.5L};
                    static const long double ys3[] = {
                        0.1L, -0.1L, 0.9L, -0.9L, 0.5L, -0.5L};
                    good = 0;
                    grid(xs3, 6, ys3, 6, good, bad);
                }
            }
            for (std::size_t k : unbound)
                paramVals[k] =
                    std::numeric_limits<long double>::quiet_NaN();
            separable = !bad && good >= 10;
        }
        if (!separable) continue;
        const std::size_t condMark = conds.size();
        const Id psi = antiderClosed(simplifyTree(dv(G, c)));
        if (psi == NIL) { conds.resize(condMark); continue; }
        std::size_t mark2 = conds.size();
        Id phiX = antiderClosed(dv(cst(1), swapVarX(H, 1)));
        if (phiX == NIL) {
            // Round 643 (heavy pass, item 4 part 77): when H
            // is a quotient p/q (the parametric linear-
            // fractional separable family y' = (a*y+b)/
            // (c*y+d) and kin), 1/H arrives spelled
            // 1/(p/q), which the integrator does not fold,
            // although int q/p closes and invertPhi's
            // Lambert W case (round 642) inverts its Phi.
            // Retry with the folded reciprocal q/p (also
            // under a sign or an x-free factor); fallback
            // only, so earlier forms stay byte-identical.
            // Acceptance still requires verifyDsolve1.
            conds.resize(mark2);
            const Id Hx = swapVarX(H, 1);
            Id folded = NIL;
            std::function<Id(Id)> foldRecip = [&](Id e) -> Id {
                const Node nd = t[e];
                if (nd.op == Op::Div)
                    return dv(nd.b, nd.a);
                if (nd.op == Op::Neg) {
                    if (t[nd.a].op == Op::Div)
                        return dv(ng(t[nd.a].b), t[nd.a].a);
                    const Id r = foldRecip(nd.a);
                    return r == NIL ? NIL : ng(r);
                }
                if (nd.op == Op::Mul) {
                    if (!t[nd.a].hasX) {
                        const Id r = foldRecip(nd.b);
                        return r == NIL ? NIL : dv(r, nd.a);
                    }
                    if (!t[nd.b].hasX) {
                        const Id r = foldRecip(nd.a);
                        return r == NIL ? NIL : dv(r, nd.b);
                    }
                }
                return NIL;
            };
            folded = foldRecip(Hx);
            if (folded != NIL) {
                mark2 = conds.size();
                phiX = antiderClosed(folded);
            }
        }
        // Round 651: a missing Phi no longer skips the
        // elementary fallbacks below (rounds 649/651 build
        // their own Phi); R is then a placeholder the
        // fallbacks recompute under an initial condition.
        const bool phiMissing = phiX == NIL;
        if (phiMissing) conds.resize(mark2);
        // Conditions from the Phi integral name the dummy variable;
        // swap them back to y.
        for (std::size_t i = mark2; i < conds.size(); ++i) {
            conds[i].e = swapVarX(conds[i].e, 1);
            if (conds[i].kind == 3) {
                conds[i].lo = swapVarX(conds[i].lo, 1);
                conds[i].hi = swapVarX(conds[i].hi, 1);
            }
        }
        Id R;
        if (!hasIC || phiMissing) {
            R = add(psi, param("C1"));
        } else {
            const Id phiY = swapVarX(phiX, 1);
            const Id phi0 = simplifyTree(substVar(phiY, 1, y0));
            const Id psi0 = substAt(psi, x0);
            std::unordered_map<Id, char> seen;
            if (psi0 == NIL || hasVarY(phi0) || t[phi0].hasX ||
                hasNonFiniteConst(phi0, seen)) {
                conds.resize(condMark);
                continue;
            }
            R = add(psi, sub(phi0, psi0));
        }
        const Id phiInv = phiMissing
            ? NIL : leanTree(simplifyTree(phiX));
        const std::size_t condPhi = conds.size();
        Id sol0 = phiMissing ? NIL
            : invertPhi(phiInv, R, 0);
        bool rootInH = scanOp(H, Op::Sqrt);
        if (!rootInH) {  // y^(1/2) spelling of the same root
            std::vector<Id> st{H};
            std::vector<char> seen(t.size(), 0);
            while (!st.empty() && !rootInH) {
                const Id i = st.back(); st.pop_back();
                if (i >= t.size() || seen[i]) continue;
                seen[i] = 1;
                const Node nd = t[i];
                if (nd.op == Op::Pow && t[nd.b].op == Op::Const &&
                    std::fabs(static_cast<double>(t[nd.b].v) -
                              0.5) < 1e-12)
                    rootInH = true;
                if (nd.op == Op::Const || nd.op == Op::Var ||
                    nd.op == Op::VarY || nd.op == Op::Param)
                    continue;
                st.push_back(nd.a);
                if (nd.op == Op::Add || nd.op == Op::Sub ||
                    nd.op == Op::Mul || nd.op == Op::Div ||
                    nd.op == Op::Pow)
                    st.push_back(nd.b);
            }
        }
        if (sol0 != NIL && rootInH) {
            // Round 649: for numeric a, b the Phi integral comes
            // back in a form invertPhi answers but that does not
            // verify (the parametric spelling refuses in
            // invertPhi and reaches the fallback below). Probe
            // the candidate first when H carries a square root,
            // so a failed inversion still falls through to the
            // elementary a + b*sqrt(d*y + e) form; verified
            // candidates keep their exact previous path.
            const Id chk = leanTree(simplifyTree(sol0));
            if (hasVarY(chk) || scanOp(chk, Op::Int) ||
                !verifyDsolve1(f, chk)) {
                sol0 = NIL;
                conds.resize(mark2);
            }
        }
        if (sol0 == NIL) {
            // Round 649 (heavy pass, item 4 part 83): separable
            // H(y) = a + b*sqrt(d*y + e) (a, b, d, e y-free,
            // a*b*d != 0), the Phi of y' = 1 + sqrt(y) and, via
            // affineArg1, of y' = sqrt(x + y). The integrator
            // returns Phi = int dy/H as a hyp2f1 form that
            // invertPhi cannot see, although with u =
            // sqrt(d*y + e) >= 0 it is elementary:
            //   Phi = (2/(b*d))*u - (2*a/(b^2*d))*ln|a + b*u|.
            // With s = a + b*u, Phi = R reduces to
            //   -s/a + ln|s| = -(b^2*d/(2*a))*R - 1 =: T,
            //   s = -a*W(-exp(T)/a),
            // where the branch is W_{-1} when a > 0, b > 0
            // (s > a, u > 0; W_0 would give the extraneous
            // u < 0 root) and W_0 when a > 0, b < 0 (0 < s < a)
            // or a < 0, b > 0 (s > 0). Round 650: a < 0, b < 0
            // puts s <= a < 0, so w = -s/a <= -1 and, from
            // w + ln|a*w| = T, w*exp(w) = exp(T)/a (< 0):
            // s = -a*W_{-1}(exp(T)/a). Unknown signs are stated as
            // conditions on the chosen branch (a > 0, and b > 0
            // for W_{-1} / b < 0 for W_0 when b's sign is not
            // numeric). Fallback only, after the ordinary Phi
            // inversion failed, so earlier forms stay
            // byte-identical; acceptance still requires
            // verifyDsolve1 below.
            Id aC = cst(0), bC = NIL, rootArg = NIL;
            bool shape = true;
            {
                Id e = H;
                Id coeffF = cst(1);
                // Peel a y-free factor: H = coeff*(a + b*sqrt(..))
                // or (a + b*sqrt(..))/coeff scales a and b alike,
                // which the formula absorbs (T carries b^2/a).
                for (;;) {
                    const Node nd = t[e];
                    if (nd.op == Op::Mul && !hasVarY(nd.a) &&
                        hasVarY(nd.b)) {
                        coeffF = mul(coeffF, nd.a); e = nd.b;
                    } else if (nd.op == Op::Mul && !hasVarY(nd.b) &&
                               hasVarY(nd.a)) {
                        coeffF = mul(coeffF, nd.b); e = nd.a;
                    } else if (nd.op == Op::Div && !hasVarY(nd.b) &&
                               hasVarY(nd.a)) {
                        coeffF = dv(coeffF, nd.b); e = nd.a;
                    } else if (nd.op == Op::Neg && hasVarY(nd.a)) {
                        coeffF = ng(coeffF); e = nd.a;
                    } else break;
                }
                std::vector<std::pair<Id, int>> terms;
                std::function<void(Id, int)> split =
                    [&](Id t2, int s2) {
                        if (t[t2].op == Op::Add) {
                            split(t[t2].a, s2);
                            split(t[t2].b, s2);
                        } else if (t[t2].op == Op::Sub) {
                            split(t[t2].a, s2);
                            split(t[t2].b, -s2);
                        } else if (t[t2].op == Op::Neg)
                            split(t[t2].a, -s2);
                        else terms.push_back({t2, s2});
                    };
                split(e, 1);
                for (const auto& [term, sgn] : terms) {
                    if (!hasVarY(term)) {
                        aC = add(aC, sgn > 0 ? term : ng(term));
                        continue;
                    }
                    Id coeff = cst(1), core = term;
                    for (;;) {
                        const Node nd = t[core];
                        if (nd.op == Op::Neg) {
                            coeff = ng(coeff); core = nd.a;
                        } else if (nd.op == Op::Mul &&
                                   !hasVarY(nd.a)) {
                            coeff = mul(coeff, nd.a);
                            core = nd.b;
                        } else if (nd.op == Op::Mul &&
                                   !hasVarY(nd.b)) {
                            coeff = mul(coeff, nd.b);
                            core = nd.a;
                        } else if (nd.op == Op::Div &&
                                   !hasVarY(nd.b)) {
                            coeff = dv(coeff, nd.b);
                            core = nd.a;
                        } else break;
                    }
                    Id arg = NIL;
                    if (t[core].op == Op::Sqrt) arg = t[core].a;
                    else if (t[core].op == Op::Pow &&
                             t[t[core].b].op == Op::Const &&
                             std::fabs(static_cast<double>(
                                           t[t[core].b].v) -
                                       0.5) < 1e-12)
                        arg = t[core].a;
                    if (arg == NIL || bC != NIL) {
                        shape = false; break;
                    }
                    bC = sgn > 0 ? coeff : ng(coeff);
                    rootArg = arg;
                }
                aC = mul(coeffF, aC);
                if (bC != NIL) bC = mul(coeffF, bC);
            }
            Id dC = NIL, eC = cst(0);
            if (shape && bC != NIL && !structZero(aC) &&
                !structZero(bC)) {
                std::vector<std::pair<Id, int>> terms;
                std::function<void(Id, int)> split =
                    [&](Id t2, int s2) {
                        if (t[t2].op == Op::Add) {
                            split(t[t2].a, s2);
                            split(t[t2].b, s2);
                        } else if (t[t2].op == Op::Sub) {
                            split(t[t2].a, s2);
                            split(t[t2].b, -s2);
                        } else if (t[t2].op == Op::Neg)
                            split(t[t2].a, -s2);
                        else terms.push_back({t2, s2});
                    };
                split(rootArg, 1);
                for (const auto& [term, sgn] : terms) {
                    if (!hasVarY(term)) {
                        eC = add(eC, sgn > 0 ? term : ng(term));
                        continue;
                    }
                    Id coeff = NIL;
                    if (t[term].op == Op::VarY) coeff = cst(1);
                    else if (t[term].op == Op::Mul &&
                             t[term].b == Y &&
                             !hasVarY(t[term].a))
                        coeff = t[term].a;
                    else if (t[term].op == Op::Mul &&
                             t[term].a == Y &&
                             !hasVarY(t[term].b))
                        coeff = t[term].b;
                    else if (t[term].op == Op::Div &&
                             t[term].a == Y &&
                             !hasVarY(t[term].b))
                        coeff = dv(cst(1), t[term].b);
                    if (coeff == NIL || dC != NIL) {
                        shape = false; break;
                    }
                    dC = sgn > 0 ? coeff : ng(coeff);
                }
            } else shape = false;
            if (shape && dC != NIL && !structZero(dC)) {
                auto constSign = [&](Id e2) -> int {
                    const Id v = simplifyTree(e2);
                    if (t[v].op == Op::Const)
                        return t[v].v > 0 ? 1 : t[v].v < 0 ? -1 : 0;
                    if (t[v].op == Op::Neg) {
                        const Id w = t[v].a;
                        if (t[w].op == Op::Const)
                            return t[w].v > 0 ? -1 : 1;
                    }
                    return 0;  // unknown
                };
                const int sa = constSign(aC), sb = constSign(bC);
                // Unknown signs are assumed positive for a bare
                // parameter and negative under a leading Neg
                // (sqrt(y) - a assumes a > 0, i.e. aC = -a < 0,
                // which selects W_0); the assumption is stated
                // as a condition below.
                const int ea = sa != 0 ? sa
                    : t[simplifyTree(aC)].op == Op::Neg ? -1 : 1;
                const int eb = sb != 0 ? sb
                    : t[simplifyTree(bC)].op == Op::Neg ? -1 : 1;
                bool useM1 = false;
                // a, b < 0 (round 650): s < 0 branch, W_{-1}
                // with the flipped argument sign below.
                const bool negBranch = ea < 0 && eb < 0;
                if (ea > 0 && eb > 0) useM1 = true;
                else if (negBranch) useM1 = true;
                {

                    conds.resize(mark2);  // drop hyp2f1 Phi conds
                    Id Ralt = R;
                    bool okAlt = true;
                    if (hasIC) {
                        const Id u0 = mk(Op::Sqrt,
                            add(mul(dC, y0), eC));
                        const Id phi0 = simplifyTree(sub(
                            dv(mul(cst(2), u0), mul(bC, dC)),
                            dv(mul(mul(cst(2), aC),
                                   mk(Op::Ln, mk(Op::Abs,
                                       add(aC, mul(bC, u0))))),
                               mul(mul(bC, bC), dC))));
                        const Id psi0 = substAt(psi, x0);
                        std::unordered_map<Id, char> seen;
                        if (psi0 == NIL || hasVarY(phi0) ||
                            t[phi0].hasX ||
                            hasNonFiniteConst(phi0, seen))
                            okAlt = false;
                        else
                            Ralt = add(psi, sub(phi0, psi0));
                    }
                    if (okAlt) {
                        const Id T = sub(
                            ng(dv(mul(mul(bC, bC), dC),
                                  mul(cst(2), aC))),
                            cst(0));
                        const Id Tfull = sub(
                            mul(T, Ralt), cst(1));
                        const Id zarg = leanTree(simplifyTree(
                            negBranch
                                ? dv(mk(Op::Exp, Tfull), aC)
                                : ng(dv(mk(Op::Exp, Tfull),
                                        aC))));
                        const Id W = mk(useM1 ? Op::LambertWm1
                                              : Op::LambertW,
                                        zarg);
                        const Id sVal = mul(ng(aC), W);
                        const Id uVal = dv(sub(sVal, aC), bC);
                        sol0 = dv(sub(mul(uVal, uVal), eC), dC);
                        addCond(1, add(zarg,
                                       cst(std::exp(-1.0L))));
                        if (sa == 0)
                            addCond(2, ea > 0 ? aC : ng(aC));
                        if (sb == 0)
                            addCond(2, eb > 0 ? bC : ng(bC));
                        addCond(0, dC);
                    }
                }
            }
        }
        if (sol0 == NIL) {
            // Round 651 (heavy pass, item 4 part 85): separable
            // H(y) = c*sqrt(A*y^2 + B*y + C) with c, A, B, C
            // y-free and A != 0 (the parametric spellings
            // a*sqrt(y^2+1) and sqrt(a+b*y^2) refused: the
            // integrator returns a hyp2f1 / log-of-sqrt Phi
            // that invertPhi cannot see, while the numeric
            // spellings already closed as sinh). Completing
            // the square, A*y^2+B*y+C = A*(y-h)^2 + D with
            // h = -B/(2A), D = C - B^2/(4A), Phi is elementary
            // and inverts in closed form:
            //   A > 0, D > 0: Phi = asinh(sqrt(A)*(y-h)/sqrt(D))
            //       / (c*sqrt(A)),
            //       y = h + sqrt(D/A)*sinh(c*sqrt(A)*R);
            //   A > 0, D < 0: Phi = acosh(sqrt(A)*(y-h)/sqrt(-D))
            //       / (c*sqrt(A)) on y > h,
            //       y = h + sqrt(-D/A)*cosh(c*sqrt(A)*R),
            //       valid where c*R >= 0 (acosh(cosh(z)) = |z|);
            //   A < 0, D > 0: Phi = asin(sqrt(-A)*(y-h)/sqrt(D))
            //       / (c*sqrt(-A)) (printed branch condition
            //       cos(z) >= 0, the exact sign condition),
            //       y = h + sqrt(D/(-A))*sin(c*sqrt(-A)*R),
            //       valid where |c*sqrt(-A)*R| <= pi/2.
            // Unknown signs take the A > 0, D > 0 branch and
            // state it as conditions. Fallback only, after the
            // ordinary Phi inversion and the round-649 form
            // failed, so earlier forms stay byte-identical;
            // acceptance still requires verifyDsolve1 below.
            Id cC = cst(1), e = H;
            for (;;) {
                const Node nd = t[e];
                if (nd.op == Op::Mul && !hasVarY(nd.a) &&
                    hasVarY(nd.b)) {
                    cC = mul(cC, nd.a); e = nd.b;
                } else if (nd.op == Op::Mul && !hasVarY(nd.b) &&
                           hasVarY(nd.a)) {
                    cC = mul(cC, nd.b); e = nd.a;
                } else if (nd.op == Op::Div && !hasVarY(nd.b) &&
                           hasVarY(nd.a)) {
                    cC = dv(cC, nd.b); e = nd.a;
                } else if (nd.op == Op::Neg && hasVarY(nd.a)) {
                    cC = ng(cC); e = nd.a;
                } else break;
            }
            Id arg = NIL;
            if (t[e].op == Op::Sqrt) arg = t[e].a;
            else if (t[e].op == Op::Pow &&
                     t[t[e].b].op == Op::Const &&
                     std::fabs(static_cast<double>(t[t[e].b].v) -
                               0.5) < 1e-12)
                arg = t[e].a;
            Id Aq = cst(0), Bq = cst(0), Cq = cst(0);
            bool shape = arg != NIL && !structZero(cC);
            if (shape) {
                std::vector<std::pair<Id, int>> terms;
                std::function<void(Id, int)> split =
                    [&](Id t2, int s2) {
                        if (t[t2].op == Op::Add) {
                            split(t[t2].a, s2);
                            split(t[t2].b, s2);
                        } else if (t[t2].op == Op::Sub) {
                            split(t[t2].a, s2);
                            split(t[t2].b, -s2);
                        } else if (t[t2].op == Op::Neg)
                            split(t[t2].a, -s2);
                        else terms.push_back({t2, s2});
                    };
                split(arg, 1);
                for (const auto& [term, sgn] : terms) {
                    if (!hasVarY(term)) {
                        Cq = add(Cq, sgn > 0 ? term : ng(term));
                        continue;
                    }
                    Id coeff = cst(1), core = term;
                    for (;;) {
                        const Node nd = t[core];
                        if (nd.op == Op::Neg) {
                            coeff = ng(coeff); core = nd.a;
                        } else if (nd.op == Op::Mul &&
                                   !hasVarY(nd.a)) {
                            coeff = mul(coeff, nd.a);
                            core = nd.b;
                        } else if (nd.op == Op::Mul &&
                                   !hasVarY(nd.b)) {
                            coeff = mul(coeff, nd.b);
                            core = nd.a;
                        } else if (nd.op == Op::Div &&
                                   !hasVarY(nd.b)) {
                            coeff = dv(coeff, nd.b);
                            core = nd.a;
                        } else break;
                    }
                    if (sgn < 0) coeff = ng(coeff);
                    const bool isY = core == Y;
                    const bool isY2 =
                        (t[core].op == Op::PowI && t[core].a == Y &&
                         t[core].n == 2) ||
                        (t[core].op == Op::Pow && t[core].a == Y &&
                         t[t[core].b].op == Op::Const &&
                         std::fabs(static_cast<double>(
                                       t[t[core].b].v) -
                                   2.0) < 1e-12) ||
                        (t[core].op == Op::Mul && t[core].a == Y &&
                         t[core].b == Y);
                    if (isY) Bq = add(Bq, coeff);
                    else if (isY2) Aq = add(Aq, coeff);
                    else { shape = false; break; }
                }
            }
            if (shape && !structZero(Aq)) {
                auto constSign = [&](Id e2) -> int {
                    const Id v = simplifyTree(e2);
                    if (t[v].op == Op::Const)
                        return t[v].v > 0 ? 1 : t[v].v < 0 ? -1 : 0;
                    if (t[v].op == Op::Neg &&
                        t[t[v].a].op == Op::Const)
                        return t[t[v].a].v > 0 ? -1 : 1;
                    return 0;  // unknown
                };
                const Id hC = ng(dv(Bq, mul(cst(2), Aq)));
                const Id DC = sub(Cq, dv(mul(Bq, Bq),
                                         mul(cst(4), Aq)));
                const int sA = constSign(Aq), sD = constSign(DC);
                // Branch: 0 sinh (A>0,D>0 assumed when unknown),
                // 1 cosh (A>0,D<0), 2 sin (A<0,D>0). A<0,D<=0
                // and D == 0 keep refusing.
                int branch = -1;
                if (sA >= 0 && sD >= 0) branch = 0;
                else if (sA >= 0 && sD < 0) branch = 1;
                else if (sA < 0 && sD >= 0) branch = 2;
                if (branch >= 0 && !structZero(DC)) {
                    conds.resize(mark2);  // drop Phi conds
                    const Id absA = branch == 2 ? ng(Aq) : Aq;
                    const Id absD = branch == 1 ? ng(DC) : DC;
                    const Id sqA = mk(Op::Sqrt, absA);
                    Id Ralt = R;
                    bool okAlt = true;
                    if (hasIC) {
                        const Op inv = branch == 0 ? Op::Asinh
                                       : branch == 1 ? Op::Acosh
                                                     : Op::Asin;
                        const Id phi0 = simplifyTree(dv(
                            mk(inv, dv(mul(sqA, sub(y0, hC)),
                                       mk(Op::Sqrt, absD))),
                            mul(cC, sqA)));
                        const Id psi0 = substAt(psi, x0);
                        std::unordered_map<Id, char> seen;
                        if (psi0 == NIL || hasVarY(phi0) ||
                            t[phi0].hasX ||
                            hasNonFiniteConst(phi0, seen))
                            okAlt = false;
                        else
                            Ralt = add(psi, sub(phi0, psi0));
                    }
                    if (okAlt) {
                        // Sin branch without an initial condition
                        // keeps C1 unscaled (z = c*sqrt(-A)*psi
                        // + C1): the same general solution, and
                        // the |z| <= pi/2 condition then has
                        // in-domain points on the verification
                        // grid even when |c*sqrt(-A)| is large.
                        const Id z = simplifyTree(
                            (branch == 2 && !hasIC)
                                ? add(mul(cC, mul(sqA, psi)),
                                      param("C1"))
                                : mul(cC, mul(sqA, Ralt)));
                        const Op fwd = branch == 0 ? Op::Sinh
                                       : branch == 1 ? Op::Cosh
                                                     : Op::Sin;
                        sol0 = add(hC, mul(mk(Op::Sqrt,
                                              dv(absD, absA)),
                                           mk(fwd, z)));
                        if (sA == 0)
                            addCond(2, branch == 2 ? ng(Aq) : Aq);
                        if (sD == 0)
                            addCond(2, branch == 1 ? ng(DC) : DC);
                        addCond(0, cC);
                        if (branch == 1)
                            addCond(1, z);  // sinh(z) >= 0
                        if (branch == 2)
                            // Exact branch condition (wider than
                            // the principal |z| <= pi/2, and the
                            // verification grid samples it):
                            // y' carries cos(z), the right side
                            // |cos(z)|.
                            addCond(1, mk(Op::Cos, z));
                    }
                }
            }
        }
        if (sol0 == NIL) { conds.resize(condMark); continue; }
        // Round 997: acceptance also requires the initial
        // condition, judged numerically under generic
        // parameter bindings (no finite judgement = no
        // rejection). A Lambert W principal candidate can
        // solve the equation on the wrong root and miss the
        // IC silently (y' = y/(1-y), y(0) = 2 returned the
        // y(0) = 0.406 root), or be undefined on the whole
        // verification grid while another real W branch
        // works (y(0) = -2 refused). On failure of a W
        // candidate, retry invertPhi's other branch modes
        // (wBranchMode 1..3), each residual- and IC-verified;
        // principal successes keep their exact previous path.
        auto icOk = [&](Id cand) -> bool {
            if (!hasIC) return true;
            const Id at = substAt(cand, x0);
            // substAt refuses when substitution folds to a
            // non-finite constant: the candidate is then
            // undefined at x0, which is a failed IC, not an
            // unjudgeable one.
            if (at == NIL) return false;
            if (hasVarY(at)) return true;
            std::vector<std::size_t> unb;
            for (std::size_t i = 0; i < paramVals.size(); ++i)
                if (std::isnan(
                        static_cast<double>(paramVals[i])))
                    unb.push_back(i);
            static const long double bsets[][4] = {
                {2.31L, 0.73L, 1.31L, 0.97L},
                {0.71L, 2.11L, 0.53L, 1.71L},
                {-1.37L, 0.59L, 2.03L, 1.19L},
            };
            const int nb = unb.empty() ? 1 : 3;
            for (int b = 0; b < nb; ++b) {
                for (std::size_t k2 = 0; k2 < unb.size(); ++k2)
                    paramVals[unb[k2]] = bsets[b][k2 % 4];
                const long double v = evalL(at);
                const long double w = evalL(y0);
                for (std::size_t k2 : unb)
                    paramVals[k2] =
                        std::numeric_limits<long double>::
                            quiet_NaN();
                if (!std::isfinite(w)) continue;
                // Undefined at the initial point itself is
                // a judgement, not a skip: the principal W
                // branch can verify on grid points away
                // from x0 while being NaN at x0 (the
                // (y+1)/(y-1), y(0) = -3 shape).
                if (!std::isfinite(v)) return false;
                const long double scale =
                    std::max({1.0L, std::fabs(v),
                              std::fabs(w)});
                if (std::fabs(v - w) > 1e-7L * scale)
                    return false;
            }
            return true;
        };
        // Round 999: an initial condition can confine the
        // solution to a maximal interval too narrow for
        // verifyDsolve1's fixed grid (y' = y/(1-y), y(0) = 0.5
        // lives on x < 0.193, where the grid has only two
        // finite points and demands three), so a correct
        // candidate refused. With a numeric IC and no free
        // parameters, residual verification anchored at x0 --
        // geometric offsets on both sides, no finite bad
        // point, at least six good points reaching 0.03 away
        // on some side -- is the same evidence on the
        // interval the IC actually selects. icOk stays
        // mandatory, so a wrong W branch that solves the
        // equation but misses the IC is still rejected;
        // candidates the fixed grid already accepts keep
        // their exact previous path.
        auto localVerify = [&](Id cand) -> bool {
            if (!hasIC || t[x0].hasX || hasVarY(x0) ||
                t[y0].hasX || hasVarY(y0) ||
                scanOp(cand, Op::Param) || scanOp(f, Op::Param))
                return false;
            const long double xv = evalL(x0);
            if (!std::isfinite(xv) || !std::isfinite(evalL(y0)))
                return false;
            const Id dsol = diff(cand);
            const Id fval = substVar(f, 1, cand);
            static const long double offs[] = {
                0.0L, 1e-4L, -1e-4L, 3e-4L, -3e-4L, 1e-3L,
                -1e-3L, 3e-3L, -3e-3L, 1e-2L, -1e-2L, 3e-2L,
                -3e-2L, 0.1L, -0.1L, 0.3L, -0.3L, 1.0L, -1.0L};
            int good = 0, goodNeg = 0, goodPos = 0;
            long double reach = 0.0L;
            for (const long double off : offs) {
                const long double dv = evalAtL(dsol, xv + off);
                const long double fv = evalAtL(fval, xv + off);
                if (!std::isfinite(dv) || !std::isfinite(fv))
                    continue;
                const long double scale =
                    std::max({1.0L, std::fabs(dv), std::fabs(fv)});
                if (std::fabs(dv - fv) > 1e-7L * scale)
                    return false;
                ++good;
                if (off < 0.0L) ++goodNeg;
                if (off > 0.0L) ++goodPos;
                reach = std::max(reach, std::fabs(off));
            }
            return good >= 6 &&
                   (goodNeg >= 2 || goodPos >= 2) &&
                   reach >= 0.03L;
        };
        auto accept = [&](Id cand) -> bool {
            return !hasVarY(cand) &&
                   !scanOp(cand, Op::Int) && icOk(cand) &&
                   (verifyDsolve1(f, cand) || localVerify(cand));
        };
        const Id sol = leanTree(simplifyTree(sol0));
        if (accept(sol)) return sol;
        if (phiInv != NIL &&
            (scanOp(sol, Op::LambertW) ||
             scanOp(sol, Op::LambertWm1))) {
            for (int mode = 1; mode <= 3; ++mode) {
                conds.resize(condPhi);
                wBranchMode = mode;
                const Id cand0 = invertPhi(phiInv, R, 0);
                wBranchMode = 0;
                if (cand0 == NIL) continue;
                const Id cand =
                    leanTree(simplifyTree(cand0));
                if (accept(cand)) return cand;
            }
        }
        conds.resize(condMark);
        continue;
    }
    return NIL;
}
inline Id Engine::homogeneous1(Id f, bool hasIC, Id x0, Id y0) {
    if (!hasVarY(f) || !t[f].hasX || scanOp(f, Op::VarZ) ||
        scanOp(f, Op::VarU) || scanOp(f, Op::VarYp) ||
        scanOp(f, Op::Pw) || scanOp(f, Op::Dirac) ||
        scanOp(f, Op::Int))
        return NIL;
    // Numeric homogeneity pre-check f(2x, 2y) == f(x, y); the
    // residual verification against f decides acceptance.
    std::vector<std::size_t> unbound;
    for (std::size_t i = 0; i < paramVals.size(); ++i)
        if (std::isnan(static_cast<double>(paramVals[i])))
            unbound.push_back(i);
    static const long double sets[][8] = {
        {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
        {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L, 1.07L, 0.37L},
    };
    bool homog = false;
    const int nSets = unbound.empty() ? 1 : 2;
    for (int s = 0; s < nSets && !homog; ++s) {
        for (std::size_t k = 0; k < unbound.size(); ++k)
            paramVals[unbound[k]] =
                sets[s][k % 8] *
                (1.0L + 0.17L * static_cast<long double>(k / 8));
        int good = 0;
        bool bad = false;
        static const long double pts[][2] = {{0.7L, 0.6L}, {1.3L, 1.4L},
                                             {2.1L, -0.9L}, {-1.1L, 0.8L}};
        for (const auto& p : pts) {
            const long double v1 =
                evalAtL(substVar(f, 1, cst(p[1])), p[0]);
            const long double v2 =
                evalAtL(substVar(f, 1, cst(2 * p[1])), 2 * p[0]);
            if (!std::isfinite(v1) || !std::isfinite(v2)) continue;
            if (std::fabs(v1 - v2) >
                1e-8L * std::max({1.0L, std::fabs(v1), std::fabs(v2)})) {
                bad = true;
                break;
            }
            ++good;
        }
        for (std::size_t k : unbound)
            paramVals[k] = std::numeric_limits<long double>::quiet_NaN();
        homog = !bad && good >= 3;
    }
    if (!homog) return NIL;
    // v = y/x: v' = (F(v) - v)/x, F(v) = f(1, v), separable in v.
    const Id F = simplifyTree(substVar(f, 0, cst(1)));
    if (t[F].hasX) return NIL;
    // Round 589: simplify F - v before handing fv to
    // separable1: (v + sqrt(1-v^2)) - v must cancel to
    // sqrt(1-v^2) or the separable extraction integrates
    // 1/((v+sqrt(1-v^2))-v) and refuses.
    const Id fv = dv(simplifyTree(expandPoly(sub(F, Y))), X);
    const std::size_t condMark = conds.size();
    Id v;
    if (!hasIC) {
        v = separable1(fv, false, x0, y0);
    } else {
        // v(x0) = y0/x0 (x0 != 0 needed).
        if (structZero(x0)) return NIL;
        v = separable1(fv, true, x0, dv(y0, x0));
    }
    if (v == NIL) { conds.resize(condMark); return NIL; }
    const Id sol = leanTree(simplifyTree(mul(X, v)));
    if (hasVarY(sol) || scanOp(sol, Op::Int)) {
        conds.resize(condMark);
        return NIL;
    }
    if (verifyDsolve1(f, sol)) return sol;
    // Round 589: x > 0 branch. F(v) = f(1, v) represents f only
    // for x > 0 when f carries sqrt(x^2 + y^2)-type terms
    // (they scale with |x|, flipping sign for x < 0), so the
    // general solution through v = y/x can be right on x > 0
    // and wrong on x < 0 -- the weightedHomog1 situation, which
    // homogeneous1 lacked. Encode the branch in the printed
    // form (ln|x| -> ln x, as weightedHomog1 does; only accept
    // when such a ln(x)-type node actually appears, so the
    // printed conditions state x > 0) and verify with a
    // temporary explicit x > 0 condition feeding the
    // condition-aware retry in verifyDsolve1.
    {
        std::unordered_map<Id, Id> memo;
        std::function<Id(Id)> pos = [&](Id i) -> Id {
            const Node nd = t[i];
            if (nd.op == Op::Abs && nd.a == X) return X;
            if (nd.op == Op::Const || nd.op == Op::Var ||
                nd.op == Op::Param)
                return i;
            if (auto it = memo.find(i); it != memo.end())
                return it->second;
            Id r;
            if (nd.op == Op::PowI)
                r = mk(Op::PowI, pos(nd.a), 0, 0, nd.n);
            else if (nd.op == Op::Add || nd.op == Op::Sub ||
                     nd.op == Op::Mul || nd.op == Op::Div ||
                     nd.op == Op::Pow)
                r = mk(nd.op, pos(nd.a), pos(nd.b));
            else if (!nd.b && !nd.c)
                r = mk(nd.op, pos(nd.a));
            else
                r = i;
            memo[i] = r;
            return r;
        };
        const Id posSol = pos(sol);
        bool encodes = false;
        {
            std::unordered_map<Id, char> seen;
            std::vector<Id> st{posSol};
            while (!st.empty() && !encodes) {
                const Id i = st.back();
                st.pop_back();
                if (!i || !seen.emplace(i, 1).second) continue;
                const Node nd = t[i];
                if (nd.op == Op::Ln && t[nd.a].hasX) encodes = true;
                if (nd.a) st.push_back(nd.a);
                if (nd.b) st.push_back(nd.b);
                if (nd.c) st.push_back(nd.c);
            }
        }
        if (posSol != sol && encodes) {
            addCond(2, X);
            const bool ok = verifyDsolve1(f, posSol);
            conds.pop_back();
            if (ok) {
                for (std::size_t i = condMark; i < conds.size();
                     ++i) {
                    conds[i].e = pos(conds[i].e);
                    if (conds[i].kind == 3) {
                        conds[i].lo = pos(conds[i].lo);
                        conds[i].hi = pos(conds[i].hi);
                    }
                }
                return posSol;
            }
        }
    }
    conds.resize(condMark);
    return NIL;
}
// Round 573 (heavy pass, item 4 part 11): exact first-order
// M(x,y) + N(x,y)*y' = 0 and integrating factors mu(x) / mu(y),
// the next 1st-order method slice in the 15/12 alternation
// (round 572 was extraction/interface). Classification of the
// 4,131 Abbasi nonlinear refusals after round 571 (num/den of
// f = -M/N, sympy): 515 exact as written, 246 with mu(x), 719
// with mu(y) (overlaps; many mu(y) are separable shapes whose
// Phi did not invert, so the potential route may still close
// some through a different inversion). Candidates: f flattened
// to num/den through Mul/Div/Neg gives (M,N) = (-num,den), and
// (-f,1) as a second shape. Exactness M_y = N_x and the
// integrating-factor quotients (M_y-N_x)/N (x-only for mu(x))
// and (N_x-M_y)/M (y-only for mu(y)) are detected structurally
// when simplify/lean cancels, else numerically on a grid under
// generic parameter bindings with a base-point extraction
// (h(x) := quotient at y = y0), the separable1 pattern: a grid
// coincidence can never print a wrong solution because the
// final residual verification (verifyDsolve1) decides. The
// potential Psi with Psi_x = mu*M, Psi_y = mu*N is built by
// integrating one side with antiderClosed (the other variable
// as an x-free coefficient, resp. swapped) and the remainder
// (checked independent of the first variable) in the other;
// both orientations are tried. Psi(x,y) = C1 is inverted for y
// by invertPhi on the x<->y swap, where the original x rides
// along as a y-coefficient (invertPhi generalised in this round
// to allow VarY coefficients; conditions swap back). Implicit-
// only potentials (Psi not invertible in y by affine/quadratic/
// Moebius/composition) refuse, as in separable1: whether an
// implicit form counts is Cat's call. Domain/branch: wherever
// f and the printed form are defined, mu != 0, N != 0, and the
// printed conditions (log/abs/power branches from the integrals
// and the inversion) hold; principal branches as before.
// Round 583 (heavy pass, item 4 part 21): integrating factor
// mu(z) for the exact first-order M + N*y' = 0, z in
// {x*y, y/x, x+y, x-y}, the next 1st-order method slice in the
// 15/12 alternation (round 582 was extraction/interface).
// Classification of the 3,491 Abbasi nonlinear refusals after
// round 581 (numeric level-set test on
// Q = (N_x-M_y)/(M*z_y-N*z_x), which must be a function of z
// alone for mu(z) to exist): Q is z-only for 579 (z = y/x,
// mostly homogeneous shapes whose separable Phi did not
// invert), 99 (x*y), 69 (x+y) and 48 (x-y), overlaps included.
// Here muZOnly reuses the whole round-573 exact machinery
// (potential, inversion, residual verification) with only the
// mu(z) options enabled, and runs last in the dsolve1
// dispatch, so every earlier form stays byte-identical.
// h(z) = mu'/mu = Q is extracted on a base curve x = b
// (y = z/b, z*b, z-b, b-z respectively), confirmed by
// Q(x,y) = h(z(x,y)) on a grid under generic parameter
// bindings (the separable1/exact1 pattern), then
// mu = exp(int h(z) dz) with the integral done in a dummy
// variable and its conditions rewritten on z. Acceptance only
// after residual verification of the full solution
// (verifyDsolve1), so a grid coincidence can never print a
// wrong solution. Domain/branch: wherever f and the printed
// form are defined, mu != 0, N != 0, z in the domain of h
// (x != 0 for z = y/x) and the printed conditions hold;
// principal branches as in round 573.
inline Id Engine::exact1(Id f, bool hasIC, Id x0, Id y0,
                         bool muZOnly) {
    if (!hasVarY(f) || scanOp(f, Op::VarZ) || scanOp(f, Op::VarU) ||
        scanOp(f, Op::VarYp) || scanOp(f, Op::Pw) ||
        scanOp(f, Op::Dirac) || scanOp(f, Op::Int))
        return NIL;
    // Size guard: exactness differentiates and simplifies M and
    // N; huge trees refuse instead of burning the slot.
    {
        std::unordered_map<Id, char> seen;
        std::vector<Id> st{f};
        std::size_t cnt = 0;
        while (!st.empty()) {
            const Id i = st.back();
            st.pop_back();
            if (!seen.emplace(i, 1).second) continue;
            if (++cnt > 500) return NIL;
            const Node nd = t[i];
            if (nd.a) st.push_back(nd.a);
            if (nd.b) st.push_back(nd.b);
            if (nd.c) st.push_back(nd.c);
        }
    }
    std::vector<std::size_t> unbound;
    for (std::size_t i = 0; i < paramVals.size(); ++i)
        if (std::isnan(static_cast<double>(paramVals[i])))
            unbound.push_back(i);
    static const long double sets[][8] = {
        {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
        {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L, 1.07L, 0.37L},
        {0.71L, 0.23L, 2.11L, 1.43L, 0.53L, 1.71L, 0.89L, 2.29L},
    };
    auto evalXY = [&](Id e, long double xv, long double yv) {
        return evalAtL(substVar(e, 1, cst(yv)), xv);
    };
    // a == b on a grid (generic bindings when parameters are
    // unbound); at least 8 finite points must agree in one set.
    std::function<bool(Id, Id)> numericEq = [&](Id a, Id b) {
        static const long double xs[] = {0.3L, 0.7L, 1.3L, 2.1L, -0.6L};
        static const long double ys[] = {0.4L, 0.9L, 1.6L, -0.8L};
        const int nSets = unbound.empty() ? 1 : 3;
        for (int s = 0; s < nSets; ++s) {
            for (std::size_t k = 0; k < unbound.size(); ++k)
                paramVals[unbound[k]] =
                    sets[s][k % 8] *
                    (1.0L + 0.17L * static_cast<long double>(k / 8));
            int good = 0;
            bool bad = false;
            for (long double yv : ys) {
                for (long double xv : xs) {
                    const long double av = evalXY(a, xv, yv);
                    const long double bv = evalXY(b, xv, yv);
                    if (!std::isfinite(av) || !std::isfinite(bv))
                        continue;
                    const long double scale =
                        std::max({1.0L, std::fabs(av), std::fabs(bv)});
                    if (std::fabs(av - bv) > 1e-8L * scale) {
                        bad = true;
                        break;
                    }
                    ++good;
                }
                if (bad) break;
            }
            for (std::size_t k : unbound)
                paramVals[k] =
                    std::numeric_limits<long double>::quiet_NaN();
            if (bad) return false;
            if (good >= 8) return true;
        }
        return false;
    };
    auto swapConds = [&](std::size_t mark) {
        for (std::size_t i = mark; i < conds.size(); ++i) {
            conds[i].e = swapVarX(conds[i].e, 1);
            if (conds[i].kind == 3) {
                conds[i].lo = swapVarX(conds[i].lo, 1);
                conds[i].hi = swapVarX(conds[i].hi, 1);
            }
        }
    };
    // Fold exp(c*ln|u| + rest) to u^c*exp(rest) at the top node
    // (mu = exp(int h) often lands there; antiderClosed refuses
    // exp(-ln(abs(x))) but closes 1/x). Same fold as dsolve2Var.
    std::function<Id(Id)> foldExp = [&](Id e) -> Id {
        if (t[e].op != Op::Exp) return e;
        std::vector<std::pair<Id, int>> terms;
        std::function<bool(Id, int)> split = [&](Id g, int sign) {
            if (t[g].op == Op::Add)
                return split(t[g].a, sign) && split(t[g].b, sign);
            if (t[g].op == Op::Sub)
                return split(t[g].a, sign) && split(t[g].b, -sign);
            if (t[g].op == Op::Neg) return split(t[g].a, -sign);
            terms.push_back({g, sign});
            return terms.size() <= 8;
        };
        if (!split(t[e].a, 1)) return e;
        Id rest = cst(0), prod = cst(1);
        bool folded = false;
        for (auto [term, sign] : terms) {
            Id coeff = cst(sign), base = NIL;
            bool ok = true;
            std::function<void(Id, int)> walk = [&](Id g, int inv) {
                if (!ok) return;
                if (!t[g].hasX && !hasVarY(g)) {
                    coeff = inv ? dv(coeff, g) : mul(coeff, g);
                    return;
                }
                const Node gn = t[g];
                if (gn.op == Op::Ln && base == NIL && !inv) {
                    base = t[gn.a].op == Op::Abs ? t[gn.a].a : gn.a;
                    return;
                }
                if (gn.op == Op::Mul) {
                    walk(gn.a, inv); walk(gn.b, inv); return;
                }
                if (gn.op == Op::Div) {
                    walk(gn.a, inv); walk(gn.b, inv ^ 1); return;
                }
                if (gn.op == Op::Neg) {
                    coeff = ng(coeff); walk(gn.a, inv); return;
                }
                ok = false;
            };
            walk(term, 0);
            if (ok && base != NIL) {
                const double cv = boundVal(coeff);
                prod = mul(prod,
                           isC(coeff, 1) ? base
                           : isC(coeff, -1) ? dv(cst(1), base)
                           : std::isfinite(cv) &&
                                     cv == std::floor(cv) &&
                                     std::fabs(cv) <= 12.0
                               ? ipw(base, static_cast<int>(cv))
                               : pw(base, coeff));
                folded = true;
            } else {
                rest = sign > 0 ? add(rest, term) : sub(rest, term);
            }
        }
        if (!folded) return e;
        return isC(rest, 0) ? prod : mul(prod, mk(Op::Exp, rest));
    };
    // Fold exp(u)*exp(-u) pairs (mu against a matching factor
    // in M/N; simplifyTree does not cancel exp(y)*exp(-y), and
    // antiderClosed then refuses the potential integral).
    std::function<Id(Id)> foldExpPairs = [&](Id e) -> Id {
        const Node nd = t[e];
        switch (nd.op) {
            case Op::Mul: {
                std::vector<Id> fac;
                std::function<void(Id)> flat = [&](Id u) {
                    if (t[u].op == Op::Mul) {
                        flat(t[u].a); flat(t[u].b);
                    } else fac.push_back(foldExpPairs(u));
                };
                flat(e);
                Id r = cst(1);
                for (Id& fc : fac)
                    if (t[fc].op == Op::Neg) {
                        r = ng(r);
                        fc = t[fc].a;
                    }
                std::vector<char> drop(fac.size(), 0);
                for (std::size_t i = 0; i < fac.size(); ++i) {
                    if (drop[i] || t[fac[i]].op != Op::Exp) continue;
                    for (std::size_t j = i + 1; j < fac.size(); ++j) {
                        if (drop[j] || t[fac[j]].op != Op::Exp)
                            continue;
                        // Round 583: exp(x+y)*exp(-(x+y)) does
                        // not cancel structurally (the negation
                        // distributes), so in mu(z) mode also
                        // accept a numeric grid proof that the
                        // exponents sum to zero; the final
                        // residual verification still gates.
                        if (structZero(leanTree(simplifyTree(add(
                                t[fac[i]].a, t[fac[j]].a)))) ||
                            (muZOnly &&
                             numericEq(add(t[fac[i]].a, t[fac[j]].a),
                                       cst(0)))) {
                            drop[i] = drop[j] = 1;
                            break;
                        }
                    }
                }
                for (std::size_t i = 0; i < fac.size(); ++i)
                    if (!drop[i]) r = mul(r, fac[i]);
                return r;
            }
            case Op::Add: case Op::Sub: case Op::Div: case Op::Pow:
                return mk(nd.op, foldExpPairs(nd.a),
                          foldExpPairs(nd.b));
            case Op::PowI: return ipw(foldExpPairs(nd.a), nd.n);
            case Op::Neg: case Op::Sin: case Op::Cos: case Op::Tan:
            case Op::Exp: case Op::Ln: case Op::Sqrt: case Op::Abs:
            case Op::Atan: case Op::Sinh: case Op::Cosh:
            case Op::Tanh: case Op::Asin: case Op::Acos:
            case Op::Erf: case Op::Cbrt:
                return mk(nd.op, foldExpPairs(nd.a));
            default: return e;
        }
    };
    // Potential Psi for an exact pair (M2,N2); NIL with conditions
    // rolled back when neither orientation closes.
    auto potential = [&](Id M2, Id N2) -> Id {
        for (int orient = 0; orient < 2; ++orient) {
            const std::size_t mark = conds.size();
            Id psi1 = NIL;  // round 587: was uninitialised when the swapped integral refused (UB, segfault on a*exp(y)+2 in fast build)
            if (orient == 0) {
                psi1 = antiderClosed(M2);
            } else {
                const std::size_t m2 = conds.size();
                const Id s = antiderClosed(swapVarX(N2, 1));
                if (s != NIL) {
                    swapConds(m2);
                    psi1 = swapVarX(s, 1);
                }
            }
            if (psi1 == NIL || scanOp(psi1, Op::Int)) {
                conds.resize(mark);
                continue;
            }
            const Id R = leanTree(simplifyTree(sub(
                orient == 0 ? N2 : M2,
                orient == 0 ? diffWrt(psi1, 1) : diff(psi1))));
            if (structZero(R)) return psi1;
            // Remainder must not depend on the first variable.
            Id R0 = NIL;
            if (orient == 0 ? !t[R].hasX : !hasVarY(R)) {
                R0 = R;
            } else {
                for (double base : {1.0, 2.0, 0.5, -1.0}) {
                    const Id cand = simplifyTree(substVar(
                        R, orient == 0 ? 0 : 1, cst(base)));
                    if (orient == 0 ? t[cand].hasX : hasVarY(cand))
                        continue;
                    if (numericEq(R, cand)) { R0 = cand; break; }
                }
            }
            if (R0 == NIL) { conds.resize(mark); continue; }
            Id psi2 = NIL;  // round 587: same uninitialised read as psi1 above
            if (orient == 0) {
                const std::size_t m2 = conds.size();
                const Id s = antiderClosed(swapVarX(R0, 1));
                if (s != NIL) {
                    swapConds(m2);
                    psi2 = swapVarX(s, 1);
                }
            } else {
                psi2 = antiderClosed(R0);
            }
            if (psi2 == NIL || scanOp(psi2, Op::Int)) {
                conds.resize(mark);
                continue;
            }
            return add(psi1, psi2);
        }
        return NIL;
    };
    // Logarithmic derivative that is a plain constant but does
    // not simplify to one (e.g. -D/M = M/M for mu = exp(y)):
    // detect numerically, else NIL.
    auto constH = [&](Id hE) -> Id {
        for (double k : {1.0, -1.0, 2.0, -2.0, 0.5, -0.5})
            if (numericEq(hE, cst(k))) return cst(k);
        return NIL;
    };
    // Candidate (M,N) shapes.
    std::vector<std::pair<Id, Id>> cands;
    {
        Id num = cst(1), den = cst(1);
        std::function<void(Id, bool)> collect = [&](Id e, bool inv) {
            const Node nd = t[e];
            if (nd.op == Op::Mul) {
                collect(nd.a, inv); collect(nd.b, inv);
            } else if (nd.op == Op::Div) {
                collect(nd.a, inv); collect(nd.b, !inv);
            } else if (nd.op == Op::Neg) {
                num = ng(num); collect(nd.a, inv);
            } else if (inv) {
                den = mul(den, e);
            } else {
                num = mul(num, e);
            }
        };
        collect(f, false);
        if (!isC(den, 1)) cands.push_back({ng(num), den});
    }
    cands.push_back({ng(f), cst(1)});
    for (const auto& [M, N] : cands) {
        const Id My = diffWrt(M, 1), Nx = diff(N);
        const Id D = leanTree(simplifyTree(sub(My, Nx)));
        // Integrating-factor options: kind 0 exact, 1 mu(x),
        // 2 mu(y), 3 mu(z) (round 583, muZOnly only; h is the
        // logarithmic derivative in the dummy variable, z the
        // argument expression). For kinds 0-2, z is unused.
        struct Opt { int kind; Id h; Id z; };
        std::vector<Opt> opts;
        if (muZOnly) {
            // h(z) = (N_x - M_y)/(M*z_y - N*z_x) must depend
            // only on z; extract on x = b and confirm on a grid.
            struct ZShape { Id z, zx, zy; int shape; };
            const ZShape shapes[] = {
                {mul(X, Y), Y, X, 0},                    // x*y
                {dv(Y, X), ng(dv(Y, ipw(X, 2))), dv(cst(1), X), 1},
                {add(X, Y), cst(1), cst(1), 2},          // x+y
                {sub(X, Y), cst(1), cst(-1), 3},         // x-y
            };
            for (const ZShape& zs : shapes) {
                const Id Q = leanTree(simplifyTree(dv(
                    ng(D), sub(mul(M, zs.zy), mul(N, zs.zx)))));
                if (structZero(Q)) continue;
                for (double b : {1.0, 2.0, 0.5, -1.0, 0.0}) {
                    if (b == 0.0 && zs.shape <= 1) continue;
                    // y on the base curve x = b, as a function
                    // of the dummy variable (x slot): z/b, z*b,
                    // z-b, b-z.
                    Id yOfZ;
                    switch (zs.shape) {
                        case 0: yOfZ = dv(X, cst(b)); break;
                        case 1: yOfZ = mul(X, cst(b)); break;
                        case 2: yOfZ = sub(X, cst(b)); break;
                        default: yOfZ = sub(cst(b), X); break;
                    }
                    Id h = substVar(Q, 0, cst(b));
                    h = substVar(h, 1, swapVarX(yOfZ, 1));
                    h = leanTree(simplifyTree(swapVarX(h, 1)));
                    if (hasVarY(h)) continue;
                    // h may be a constant in disguise (a ratio
                    // that does not simplify, e.g. z = x+y with
                    // mu = exp(x+y)); antiderClosed then refuses
                    // int h dz, so collapse it first (constH).
                    if (constH(h) != NIL) h = constH(h);
                    if (numericEq(Q, substVar(h, 0, zs.z))) {
                        opts.push_back({3, h, zs.z});
                        break;
                    }
                }
            }
        } else if (structZero(D) || numericEq(My, Nx)) {
            opts.push_back({0, cst(0), NIL});
        } else {
            const Id hxE = leanTree(simplifyTree(dv(D, N)));
            if (constH(hxE) != NIL) {
                opts.push_back({1, constH(hxE), NIL});
            } else if (!hasVarY(hxE)) {
                opts.push_back({1, hxE, NIL});
            } else {
                for (double base : {1.0, 2.0, 0.5, -1.0}) {
                    const Id cand =
                        simplifyTree(substVar(hxE, 1, cst(base)));
                    if (hasVarY(cand)) continue;
                    if (numericEq(hxE, cand)) {
                        opts.push_back({1, cand, NIL});
                        break;
                    }
                }
            }
            const Id hyE = leanTree(simplifyTree(dv(ng(D), M)));
            if (constH(hyE) != NIL) {
                opts.push_back({2, constH(hyE), NIL});
            } else if (!t[hyE].hasX) {
                opts.push_back({2, hyE, NIL});
            } else {
                for (double base : {1.0, 2.0, 0.5, -1.0}) {
                    const Id cand =
                        simplifyTree(substVar(hyE, 0, cst(base)));
                    if (t[cand].hasX) continue;
                    if (numericEq(hyE, cand)) {
                        opts.push_back({2, cand, NIL});
                        break;
                    }
                }
            }
        }
        for (const Opt& opt : opts) {
            const std::size_t mark = conds.size();
            Id mu = cst(1);
            bool ok = true;
            if (opt.kind == 1) {
                const Id F = antiderClosed(opt.h);
                if (F == NIL) ok = false;
                else mu = foldExp(mk(Op::Exp, F));
            } else if (opt.kind == 2) {
                const std::size_t m2 = conds.size();
                const Id s = antiderClosed(swapVarX(opt.h, 1));
                if (s == NIL) ok = false;
                else {
                    swapConds(m2);
                    mu = foldExp(mk(Op::Exp, swapVarX(s, 1)));
                }
            } else if (opt.kind == 3) {
                // Round 583: mu = exp(int h(z) dz); integrate in
                // the dummy variable, rewrite its conditions
                // and the result on z(x, y).
                const std::size_t m2 = conds.size();
                const Id F = antiderClosed(opt.h);
                if (F == NIL) ok = false;
                else {
                    for (std::size_t i = m2; i < conds.size(); ++i) {
                        conds[i].e = substVar(conds[i].e, 0, opt.z);
                        if (conds[i].kind == 3) {
                            conds[i].lo =
                                substVar(conds[i].lo, 0, opt.z);
                            conds[i].hi =
                                substVar(conds[i].hi, 0, opt.z);
                        }
                    }
                    mu = foldExp(
                        mk(Op::Exp, substVar(F, 0, opt.z)));
                }
            }
            Id psi = NIL;
            if (ok) {
                const Id M2 = foldExpPairs(
                    leanTree(simplifyTree(mul(mu, M))));
                const Id N2 = foldExpPairs(
                    leanTree(simplifyTree(mul(mu, N))));
                psi = potential(M2, N2);
            }
            if (psi == NIL || !hasVarY(psi)) {
                conds.resize(mark);
                continue;
            }
            Id rhs;
            if (!hasIC) {
                rhs = param("C1");
            } else {
                rhs = simplifyTree(
                    substVar(substVar(psi, 0, x0), 1, y0));
                std::unordered_map<Id, char> seen;
                if (t[rhs].hasX || hasVarY(rhs) ||
                    hasNonFiniteConst(rhs, seen)) {
                    conds.resize(mark);
                    continue;
                }
            }
            const std::size_t mInv = conds.size();
            const Id solSwap = invertPhi(
                swapVarX(leanTree(simplifyTree(psi)), 1),
                swapVarX(rhs, 1), 0);
            if (solSwap == NIL) {
                conds.resize(mark);
                continue;
            }
            swapConds(mInv);
            const Id sol =
                leanTree(simplifyTree(swapVarX(solSwap, 1)));
            if (hasVarY(sol) || scanOp(sol, Op::Int) ||
                !verifyDsolve1(f, sol)) {
                conds.resize(mark);
                continue;
            }
            return sol;
        }
    }
    return NIL;
}
// Round 575 (heavy pass, item 4 part 13): Riccati first-order
// y' = a(x)*y^2 + b(x)*y + c(x), a != 0, the next 1st-order
// method slice in the 15/12 alternation (round 574 was
// extraction/interface). Classification of the 3,870 Abbasi
// nonlinear refusals after round 573: 1,179 are Riccati-shaped
// (quadratic polynomial in y after clearing denominators), and
// a numeric scan found a simple particular solution yp in a
// fixed guess list for 157 of them (x, 1/x, 1, x^2, exp(x),
// tan(x), scaled variants, ...). With one particular solution
// the equation linearises: y = yp + 1/v gives
// v' = -(b + 2*a*yp)*v - a, solved by linear1Var (integrating
// factor, parameters allowed); the general solution is
// y = yp + 1/(C1*homog + vp). Candidates: the guess list with
// numeric scalings, parameter-scaled variants, expressions
// built from the coefficients (sqrt(-c/a), -b/(2a), 1/a, ...),
// and, when a, b, c are x-free, the constant roots
// (-b +- sqrt(b^2 - 4*a*c))/(2*a) (that case is separable in
// principle, but separable1 refuses when Phi does not invert
// elementarily; here the linear v-equation always closes).
// Each candidate is filtered numerically (yp' = a*yp^2 + b*yp
// + c at sample points under two generic parameter bindings
// with distinct values per parameter, the round-574 pattern),
// and acceptance is only after residual verification of the
// full general solution (verifyDsolve1), so a grid coincidence
// can never print a wrong solution. Runs last in the dispatch,
// after exact1, so every earlier form stays byte-identical.
// Domain/branch: an interval where a != 0, the printed form is
// defined (C1*homog + vp != 0) and the printed conditions
// hold; yp itself is the missing singular branch (C1 = inf),
// principal branches as before.
inline Id Engine::riccati1(Id f, bool hasIC, Id x0, Id y0) {
    if (!hasVarY(f) || scanOp(f, Op::VarZ) || scanOp(f, Op::VarU) ||
        scanOp(f, Op::VarYp) || scanOp(f, Op::Pw) ||
        scanOp(f, Op::Dirac) || scanOp(f, Op::Int))
        return NIL;
    {
        std::unordered_map<Id, char> seen;
        std::vector<Id> st{f};
        std::size_t cnt = 0;
        while (!st.empty()) {
            const Id i = st.back();
            st.pop_back();
            if (!seen.emplace(i, 1).second) continue;
            if (++cnt > 500) return NIL;
            const Node nd = t[i];
            if (nd.a) st.push_back(nd.a);
            if (nd.b) st.push_back(nd.b);
            if (nd.c) st.push_back(nd.c);
        }
    }
    // Expand (y - x)^2-style spellings into a polynomial in y.
    const Id fE = expandPoly(f);
    // Flatten into signed terms (the bernoulli1 splitter).
    std::vector<std::pair<Id, int>> terms;
    std::function<bool(Id, int)> splitTerms = [&](Id e, int sign) -> bool {
        if (t[e].op == Op::Add)
            return splitTerms(t[e].a, sign) && splitTerms(t[e].b, sign);
        if (t[e].op == Op::Sub)
            return splitTerms(t[e].a, sign) && splitTerms(t[e].b, -sign);
        if (t[e].op == Op::Neg) return splitTerms(t[e].a, -sign);
        if (t[e].op == Op::Div &&
            (t[t[e].a].op == Op::Add || t[t[e].a].op == Op::Sub)) {
            const std::size_t start = terms.size();
            if (!splitTerms(t[e].a, sign)) return false;
            for (std::size_t i = start; i < terms.size(); ++i)
                terms[i].first = dv(terms[i].first, t[e].b);
            return terms.size() <= 12;
        }
        if (t[e].op == Op::Mul &&
            (t[t[e].a].op == Op::Add || t[t[e].a].op == Op::Sub ||
             t[t[e].b].op == Op::Add || t[t[e].b].op == Op::Sub)) {
            const bool aSum = t[t[e].a].op == Op::Add ||
                              t[t[e].a].op == Op::Sub;
            const std::size_t start = terms.size();
            if (!splitTerms(aSum ? t[e].a : t[e].b, sign)) return false;
            for (std::size_t i = start; i < terms.size(); ++i)
                terms[i].first =
                    mul(terms[i].first, aSum ? t[e].b : t[e].a);
            return terms.size() <= 12;
        }
        terms.push_back({e, sign});
        return terms.size() <= 12;
    };
    if (!splitTerms(fE, 1)) return NIL;
    Id coef[3] = {cst(0), cst(0), cst(0)};  // c, b, a
    for (const auto& [term, sign] : terms) {
        Id cf = cst(sign);
        double expo = 0.0;
        bool ok = true;
        std::function<void(Id, double)> walk = [&](Id e, double sgn) {
            if (!ok) return;
            if (!hasVarY(e)) {
                cf = sgn > 0 ? mul(cf, e) : dv(cf, e);
                return;
            }
            const Node nd = t[e];
            switch (nd.op) {
                case Op::VarY: expo += sgn; return;
                case Op::Neg: cf = ng(cf); walk(nd.a, sgn); return;
                case Op::Mul: walk(nd.a, sgn); walk(nd.b, sgn); return;
                case Op::Div: walk(nd.a, sgn); walk(nd.b, -sgn); return;
                case Op::PowI:
                    if (t[nd.a].op == Op::VarY) {
                        expo += sgn * nd.n; return;
                    }
                    ok = false; return;
                case Op::Pow: {
                    const double ev = boundVal(nd.b);
                    if (t[nd.a].op == Op::VarY && std::isfinite(ev)) {
                        expo += sgn * ev; return;
                    }
                    ok = false; return;
                }
                default: ok = false; return;
            }
        };
        walk(term, 1.0);
        if (!ok) return NIL;
        const int k = static_cast<int>(std::llround(expo));
        if (std::fabs(expo - k) > 1e-12 || k < 0 || k > 2) return NIL;
        coef[k] = add(coef[k], cf);
    }
    const Id c0 = leanTree(simplifyTree(coef[0]));
    const Id b0 = leanTree(simplifyTree(coef[1]));
    const Id a0 = leanTree(simplifyTree(coef[2]));
    if (isC(a0, 0) || boundVal(a0) == 0.0) return NIL;
    // Candidate particular solutions.
    const Id x2 = ipw(X, 2);
    auto expx = [&](double k) { return mk(Op::Exp, mul(cst(k), X)); };
    const std::vector<Id> bases = {
        cst(1), X, dv(cst(1), X), x2, expx(1), expx(-1),
        dv(cst(1), add(cst(1), X)), dv(cst(1), sub(cst(1), X)),
        mk(Op::Tan, X), mk(Op::Tanh, X), mk(Op::Sqrt, X),
        mk(Op::Sin, X), mk(Op::Cos, X), expx(2), expx(-2),
        dv(cst(1), x2), mk(Op::Ln, X), mk(Op::Atan, X),
        dv(X, add(cst(1), X)), dv(cst(1), mk(Op::Sqrt, X)),
        mk(Op::Sinh, X), mk(Op::Cosh, X), ipw(X, 3),
        dv(expx(1), X), dv(expx(-1), X), dv(cst(1), add(cst(1), x2)),
        dv(X, add(cst(1), x2)), mk(Op::Sqrt, add(cst(1), X)),
        dv(cst(1), mk(Op::Tan, X)),
    };
    std::vector<Id> cands;
    for (Id g : bases) {
        cands.push_back(g);
        cands.push_back(ng(g));
    }
    for (std::size_t i = 0; i < 16 && i < bases.size(); ++i)
        for (double s : {2.0, -2.0, 3.0, -3.0, 0.5, -0.5, 4.0, -4.0})
            cands.push_back(mul(cst(s), bases[i]));
    // Parameter-scaled variants (yp = p, p*x, p/x, ...).
    {
        std::unordered_map<Id, char> seen;
        std::vector<Id> st{f};
        std::vector<Id> ps;
        while (!st.empty()) {
            const Id i = st.back();
            st.pop_back();
            if (!seen.emplace(i, 1).second) continue;
            if (t[i].op == Op::Param) ps.push_back(i);
            const Node nd = t[i];
            if (nd.a) st.push_back(nd.a);
            if (nd.b) st.push_back(nd.b);
            if (nd.c) st.push_back(nd.c);
        }
        for (Id p : ps) {
            cands.push_back(p);
            cands.push_back(ng(p));
            cands.push_back(mul(p, X));
            cands.push_back(ng(mul(p, X)));
            cands.push_back(dv(p, X));
            cands.push_back(dv(X, p));
            cands.push_back(dv(cst(1), p));
            cands.push_back(mul(p, expx(1)));
            cands.push_back(mul(p, expx(-1)));
        }
    }
    // Expressions built from the coefficients.
    if (!isC(c0, 0)) {
        const Id s1 = mk(Op::Sqrt, dv(ng(c0), a0));
        cands.push_back(s1);
        cands.push_back(ng(s1));
        const Id s2 = mk(Op::Sqrt, dv(c0, a0));
        cands.push_back(s2);
        cands.push_back(ng(s2));
    }
    cands.push_back(dv(ng(b0), mul(cst(2), a0)));
    cands.push_back(dv(cst(1), a0));
    cands.push_back(dv(cst(-1), a0));
    if (!isC(b0, 0)) {
        cands.push_back(dv(c0, b0));
        cands.push_back(dv(ng(c0), b0));
        cands.push_back(dv(b0, a0));
        cands.push_back(dv(ng(b0), a0));
    }
    // x-free coefficients: constant roots of a*k^2 + b*k + c = 0.
    if (!t[a0].hasX && !t[b0].hasX && !t[c0].hasX) {
        const Id disc = mk(Op::Sqrt, sub(mul(b0, b0),
                                         mul(cst(4), mul(a0, c0))));
        const Id den = mul(cst(2), a0);
        cands.push_back(dv(add(ng(b0), disc), den));
        cands.push_back(dv(sub(ng(b0), disc), den));
    }
    // Numeric filter data: a, b, c at sample points under two
    // generic bindings (distinct value per parameter).
    std::vector<std::size_t> unbound;
    for (std::size_t i = 0; i < paramVals.size(); ++i)
        if (std::isnan(static_cast<double>(paramVals[i])))
            unbound.push_back(i);
    static const long double sets[][8] = {
        {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
        {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L, 1.07L, 0.37L},
    };
    static const long double pts[] = {0.3L, 0.7L, 1.1L,
                                      1.7L, 2.63L, -0.43L};
    const int nSets = unbound.empty() ? 1 : 2;
    auto bindSet = [&](int s) {
        for (std::size_t k = 0; k < unbound.size(); ++k)
            paramVals[unbound[k]] =
                sets[s][k % 8] *
                (1.0L + 0.17L * static_cast<long double>(k / 8));
    };
    auto unbind = [&]() {
        for (std::size_t k : unbound)
            paramVals[k] =
                std::numeric_limits<long double>::quiet_NaN();
    };
    // av[set][point] = {a, b, c}
    long double abc[2][6][3];
    for (int s = 0; s < nSets; ++s) {
        bindSet(s);
        for (int i = 0; i < 6; ++i) {
            abc[s][i][0] = evalAtL(a0, pts[i]);
            abc[s][i][1] = evalAtL(b0, pts[i]);
            abc[s][i][2] = evalAtL(c0, pts[i]);
        }
    }
    unbind();
    auto isParticular = [&](Id yp) -> bool {
        if (hasVarY(yp) || scanOp(yp, Op::Int)) return false;
        const Id dyp = diff(yp);
        for (int s = 0; s < nSets; ++s) {
            bindSet(s);
            int good = 0;
            bool bad = false;
            for (int i = 0; i < 6; ++i) {
                const long double yv = evalAtL(yp, pts[i]);
                const long double dvv = evalAtL(dyp, pts[i]);
                const long double av = abc[s][i][0];
                const long double bv = abc[s][i][1];
                const long double cv = abc[s][i][2];
                if (!std::isfinite(yv) || !std::isfinite(dvv) ||
                    !std::isfinite(av) || !std::isfinite(bv) ||
                    !std::isfinite(cv))
                    continue;
                const long double rhs = av * yv * yv + bv * yv + cv;
                const long double scale =
                    std::max({1.0L, std::fabs(dvv), std::fabs(rhs)});
                if (std::fabs(dvv - rhs) > 1e-7L * scale) {
                    bad = true;
                    break;
                }
                ++good;
            }
            unbind();
            if (bad || good < 3) return false;
        }
        return true;
    };
    for (Id yp0 : cands) {
        if (!isParticular(yp0)) continue;
        const Id yp = leanTree(simplifyTree(yp0));
        const std::size_t condMark = conds.size();
        Id homog, vp;
        Id Acoef = leanTree(simplifyTree(
            ng(add(b0, mul(cst(2), mul(a0, yp))))));
        // Fraction spellings can leave b + 2*a*yp as a nonzero
        // spelling of zero (-2*x/(x+2) + 2*x/(x+2) after lean);
        // detect that numerically -- the residual verification
        // below still decides, so this can only help close.
        if (!isC(Acoef, 0)) {
            bool allZero = true;
            int good = 0;
            for (int s2 = 0; s2 < nSets && allZero; ++s2) {
                bindSet(s2);
                for (int i = 0; i < 6; ++i) {
                    const long double v = evalAtL(Acoef, pts[i]);
                    if (!std::isfinite(v)) continue;
                    if (std::fabs(v) > 1e-9L) { allZero = false; break; }
                    ++good;
                }
                unbind();
            }
            if (allZero && good >= 3) Acoef = cst(0);
        }
        if (!linear1Var(Acoef, ng(a0), homog, vp)) {
            conds.resize(condMark);
            continue;
        }
        Id v;
        if (!hasIC) {
            v = add(mul(param("C1"), homog), vp);
        } else {
            const Id h0 = substAt(homog, x0);
            const Id vp0 = substAt(vp, x0);
            const Id ypp0 = substAt(yp, x0);
            if (h0 == NIL || vp0 == NIL || ypp0 == NIL) {
                conds.resize(condMark);
                continue;
            }
            const Id C1 =
                dv(sub(dv(cst(1), sub(y0, ypp0)), vp0), h0);
            v = add(mul(C1, homog), vp);
        }
        const Id sol = add(yp, dv(cst(1), v));
        for (Id cand : {leanTree(simplifyTree(sol)), sol}) {
            if (!hasVarY(cand) && !scanOp(cand, Op::Int) &&
                verifyDsolve1(f, cand))
                return cand;
        }
        conds.resize(condMark);
    }
    return NIL;
}
// Round 577 (heavy pass, item 4 part 15): affine-argument
// first-order y' = F(a*x + b*y + c), b != 0, the next 1st-order
// method slice in the 15/12 alternation (round 576 was
// extraction/interface). Classification of the 3,626 Abbasi
// nonlinear refusals after round 575 (numeric gradient-ratio
// constancy, sympy): 263 have f depending only on an affine
// argument a*x + b*y + c (sqrt(x-y), sin(x-y), 1/(x+y),
// (4*x+y)^2, ...), against 985 Riccati without a guessable
// particular and 163 autonomous whose Phi does not invert.
// With r = a/b = f_x/f_y (x- and y-free; extracted symbolically
// when simplify/lean cancels the ratio, else at a base point and
// confirmed by f_x = r*f_y on a grid under generic parameter
// bindings, the separable1/exact1 pattern) and v = y + r*x, the
// equation is v' = r + G(v) with G(v) = f(0, v): autonomous,
// solved by separable1 (Phi(v) = int dv/(r+G(v)) inverted
// explicitly; implicit-only Phi refuses, as before). Shifts
// G_s(v) = f(s, v - r*s), s = 1, -1, 2, are fallbacks when the
// s = 0 form is singular or its integral does not close
// (sqrt(x-y) gives G(v) = sqrt(-v) at s = 0). The degenerate
// r + G(v) = 0 gives v = C1, i.e. y = C1 - r*x. Conditions
// separable1 states on its y (which is v here) are rewritten on
// v = y + r*x. Acceptance only after residual verification of
// the full solution against f (verifyDsolve1), so a grid
// coincidence can never print a wrong solution. Domain/branch:
// wherever f and the printed form are defined and the printed
// conditions hold; equilibria r + G(v) = 0 and sign branches of
// the Phi inversion are outside the printed form, as in
// Bernoulli/separable. Runs last in the dsolve1 dispatch, so
// every earlier form stays byte-identical.
inline Id Engine::affineArg1(Id f, bool hasIC, Id x0, Id y0) {
    if (!hasVarY(f) || !t[f].hasX || scanOp(f, Op::VarZ) ||
        scanOp(f, Op::VarU) || scanOp(f, Op::VarYp) ||
        scanOp(f, Op::Pw) || scanOp(f, Op::Dirac) ||
        scanOp(f, Op::Int))
        return NIL;
    {
        std::unordered_map<Id, char> seen;
        std::vector<Id> st{f};
        std::size_t cnt = 0;
        while (!st.empty()) {
            const Id i = st.back();
            st.pop_back();
            if (!seen.emplace(i, 1).second) continue;
            if (++cnt > 500) return NIL;
            const Node nd = t[i];
            if (nd.a) st.push_back(nd.a);
            if (nd.b) st.push_back(nd.b);
            if (nd.c) st.push_back(nd.c);
        }
    }
    const Id fx = diff(f);
    const Id fy = diffWrt(f, 1);
    if (structZero(fy) || structZero(fx)) return NIL;
    std::vector<std::size_t> unbound;
    for (std::size_t i = 0; i < paramVals.size(); ++i)
        if (std::isnan(static_cast<double>(paramVals[i])))
            unbound.push_back(i);
    static const long double sets[][8] = {
        {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
        {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L, 1.07L, 0.37L},
        {0.71L, 0.23L, 2.11L, 1.43L, 0.53L, 1.71L, 0.89L, 2.29L},
    };
    auto evalXY = [&](Id e, long double xv, long double yv) {
        return evalAtL(substVar(e, 1, cst(yv)), xv);
    };
    // a == b on a grid under generic bindings; at least 8 finite
    // points must agree in one set, none may disagree.
    std::function<bool(Id, Id)> numericEq = [&](Id a, Id b) {
        static const long double xs[] = {0.3L, 0.7L, 1.3L, 2.1L, -0.6L};
        static const long double ys[] = {0.4L, 0.9L, 1.6L, -0.8L};
        const int nSets = unbound.empty() ? 1 : 3;
        for (int s = 0; s < nSets; ++s) {
            for (std::size_t k = 0; k < unbound.size(); ++k)
                paramVals[unbound[k]] =
                    sets[s][k % 8] *
                    (1.0L + 0.17L * static_cast<long double>(k / 8));
            int good = 0;
            bool bad = false;
            for (long double yv : ys) {
                for (long double xv : xs) {
                    const long double av = evalXY(a, xv, yv);
                    const long double bv = evalXY(b, xv, yv);
                    if (!std::isfinite(av) || !std::isfinite(bv))
                        continue;
                    const long double scale =
                        std::max({1.0L, std::fabs(av), std::fabs(bv)});
                    if (std::fabs(av - bv) > 1e-8L * scale) {
                        bad = true;
                        break;
                    }
                    ++good;
                }
                if (bad) break;
            }
            for (std::size_t k : unbound)
                paramVals[k] =
                    std::numeric_limits<long double>::quiet_NaN();
            if (bad) return false;
            if (good >= 8) return true;
        }
        return false;
    };
    // r = f_x/f_y must be x- and y-free (parameters allowed).
    Id r = leanTree(simplifyTree(dv(fx, fy)));
    if (t[r].hasX || hasVarY(r)) {
        r = NIL;
        static const double base[][2] = {{1, 1}, {2, 1}, {1, 2},
                                         {0.7, 1.3}, {-1, 1}, {3, 2}};
        for (const auto& bp : base) {
            const Id cand = leanTree(simplifyTree(substVar(
                substVar(dv(fx, fy), 0, cst(bp[0])), 1, cst(bp[1]))));
            if (t[cand].hasX || hasVarY(cand) || structZero(cand))
                continue;
            if (numericEq(fx, mul(cand, fy))) { r = cand; break; }
        }
        if (r == NIL) return NIL;
    }
    if (structZero(r)) return NIL;  // autonomous: separable tried
    for (double s : {0.0, 1.0, -1.0, 2.0}) {
        // G(v) = f(s, v - r*s), v = y + r*x, as an expression in
        // the y slot; v' = r + G(v).
        Id G = substVar(f, 0, cst(s));
        if (s != 0.0)
            G = substVar(G, 1, sub(Y, mul(r, cst(s))));
        G = simplifyTree(G);
        if (t[G].hasX || !hasVarY(G)) continue;
        // Confirm f(x,y) = G(y + r*x) before spending the
        // separable machinery (the s = 0 check also validates a
        // symbolically extracted r).
        const Id Gshift = substVar(G, 1, add(Y, mul(r, X)));
        if (!numericEq(f, Gshift)) {
            if (s == 0.0) return NIL;  // not affine-argument
            continue;
        }
        const std::size_t condMark = conds.size();
        Id v;
        const Id h = simplifyTree(add(r, G));
        if (structZero(h)) {
            // v' = 0: v = C1 (or the IC value).
            v = hasIC ? add(y0, mul(r, x0)) : param("C1");
        } else if (!hasIC) {
            v = separable1(h, false, x0, y0);
        } else {
            v = separable1(h, true, x0, add(y0, mul(r, x0)));
        }
        if (v == NIL) { conds.resize(condMark); continue; }
        // Conditions separable1 stated on its y are on v here;
        // rewrite them on v = y + r*x.
        for (std::size_t i = condMark; i < conds.size(); ++i) {
            conds[i].e =
                substVar(conds[i].e, 1, add(Y, mul(r, X)));
            if (conds[i].kind == 3) {
                conds[i].lo =
                    substVar(conds[i].lo, 1, add(Y, mul(r, X)));
                conds[i].hi =
                    substVar(conds[i].hi, 1, add(Y, mul(r, X)));
            }
        }
        const Id sol = leanTree(simplifyTree(sub(v, mul(r, X))));
        if (!hasVarY(sol) && !scanOp(sol, Op::Int) &&
            verifyDsolve1(f, sol))
            return sol;
        conds.resize(condMark);
    }
    return NIL;
}
// Round 579 (heavy pass, item 4 part 17): weighted-homogeneous
// first-order y' = x^(k-1)*F(y/x^k), k != 0,1 (k = 1 is the
// homogeneous F(y/x) of round 571, k = 0 is separable
// F(y)/x), the next 1st-order method slice in the 15/12
// alternation (round 578 was extraction/interface).
// Classification of the 3,555 Abbasi nonlinear refusals after
// round 577 (numeric scaling test): 328 are weighted-
// homogeneous for a numeric k in {-3,-2,-3/2,-1,-1/2,1/3,1/2,
// 2/3,3/2,2,3,4}, and the v-equation below already closes for
// 53 of them through Bernoulli/separable. Euler's theorem for
// this scaling, x*f_x + k*y*f_y = (k-1)*f, gives
// k = (f + x*f_x)/(f - y*f_y), extracted symbolically when
// simplify/lean cancels the ratio (k may then be a parameter
// expression, generalising beyond the numeric list), else at
// a base point and confirmed by reconstructing
// f(x,y) = x^(k-1)*F(y/x^k), F(v) = f(1,v), on a grid under
// generic parameter bindings (the separable1/exact1 pattern),
// so a grid coincidence can never print a wrong solution:
// acceptance is only after residual verification of the full
// solution (verifyDsolve1). With v = y/x^k the equation is
// v' = (F(v) - k*v)/x, separable (Bernoulli tried first for
// leaner forms, as in the dsolve1 dispatch); shifts
// F_s(v) = s^(1-k)*f(s, v*s^k), s = 2, 1/2, are fallbacks
// when the s = 1 form is singular or does not close. The
// degenerate F(v) - k*v = 0 gives v = C1, i.e. y = C1*x^k.
// Conditions Bernoulli/separable state on their y (which is
// v here) are rewritten on v = y/x^k. Domain/branch: wherever
// f and the printed form are defined (x != 0, and x > 0 for
// fractional or parameter k on the principal branch) and the
// printed conditions hold; equilibria F(v) = k*v and sign
// branches of the Phi inversion are outside the printed
// form, as in Bernoulli/separable. Runs last in the dsolve1
// dispatch, so every earlier form stays byte-identical.
inline Id Engine::weightedHomog1(Id f, bool hasIC, Id x0, Id y0) {
    if (!hasVarY(f) || !t[f].hasX || scanOp(f, Op::VarZ) ||
        scanOp(f, Op::VarU) || scanOp(f, Op::VarYp) ||
        scanOp(f, Op::Pw) || scanOp(f, Op::Dirac) ||
        scanOp(f, Op::Int))
        return NIL;
    {
        std::unordered_map<Id, char> seen;
        std::vector<Id> st{f};
        std::size_t cnt = 0;
        while (!st.empty()) {
            const Id i = st.back();
            st.pop_back();
            if (!seen.emplace(i, 1).second) continue;
            if (++cnt > 500) return NIL;
            const Node nd = t[i];
            if (nd.a) st.push_back(nd.a);
            if (nd.b) st.push_back(nd.b);
            if (nd.c) st.push_back(nd.c);
        }
    }
    if (hasIC && structZero(x0)) return NIL;
    const Id fx = diff(f);
    const Id fy = diffWrt(f, 1);
    const Id num = add(f, mul(X, fx));
    const Id den = sub(f, mul(Y, fy));
    if (structZero(den)) return NIL;
    std::vector<std::size_t> unbound;
    for (std::size_t i = 0; i < paramVals.size(); ++i)
        if (std::isnan(static_cast<double>(paramVals[i])))
            unbound.push_back(i);
    static const long double sets[][8] = {
        {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
        {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L, 1.07L, 0.37L},
        {0.71L, 0.23L, 2.11L, 1.43L, 0.53L, 1.71L, 0.89L, 2.29L},
    };
    auto evalXY = [&](Id e, long double xv, long double yv) {
        return evalAtL(substVar(e, 1, cst(yv)), xv);
    };
    std::function<bool(Id, Id)> numericEq = [&](Id a, Id b) {
        static const long double xs[] = {0.3L, 0.7L, 1.3L, 2.1L, 3.1L};  // x > 0 branch
        static const long double ys[] = {0.4L, 0.9L, 1.6L, -0.8L};
        const int nSets = unbound.empty() ? 1 : 3;
        for (int s = 0; s < nSets; ++s) {
            for (std::size_t k = 0; k < unbound.size(); ++k)
                paramVals[unbound[k]] =
                    sets[s][k % 8] *
                    (1.0L + 0.17L * static_cast<long double>(k / 8));
            int good = 0;
            bool bad = false;
            for (long double yv : ys) {
                for (long double xv : xs) {
                    const long double av = evalXY(a, xv, yv);
                    const long double bv = evalXY(b, xv, yv);
                    if (!std::isfinite(av) || !std::isfinite(bv))
                        continue;
                    const long double scale =
                        std::max({1.0L, std::fabs(av), std::fabs(bv)});
                    if (std::fabs(av - bv) > 1e-8L * scale) {
                        bad = true;
                        break;
                    }
                    ++good;
                }
                if (bad) break;
            }
            for (std::size_t k : unbound)
                paramVals[k] =
                    std::numeric_limits<long double>::quiet_NaN();
            if (bad) return false;
            if (good >= 8) return true;
        }
        return false;
    };
    // k candidates: symbolic ratio first, else base points.
    std::vector<Id> kCands;
    {
        const Id k = leanTree(simplifyTree(dv(num, den)));
        if (!t[k].hasX && !hasVarY(k)) {
            kCands.push_back(k);
        } else {
            static const double base[][2] = {{1, 1}, {2, 1}, {1, 2},
                                             {0.7, 1.3}, {-1, 1}, {3, 2}};
            for (const auto& bp : base) {
                const Id cand = leanTree(simplifyTree(substVar(
                    substVar(dv(num, den), 0, cst(bp[0])), 1,
                    cst(bp[1]))));
                if (!t[cand].hasX && !hasVarY(cand))
                    kCands.push_back(cand);
            }
        }
    }
    // A base-point k often arrives as an unsimplified
    // expression that is constantly 2 (say) but not literally
    // 2, which then poisons F(v) - k*v. If k evaluates to the
    // same value under three generic parameter bindings and
    // that value is near a rational with denominator <= 12,
    // snap to it; a genuinely parametric k varies across the
    // bindings and is kept symbolic. Reconstruction and
    // residual verification still decide acceptance.
    auto snapK = [&](Id k) {
        long double vals[3];
        const int nSets = unbound.empty() ? 1 : 3;
        for (int s = 0; s < nSets; ++s) {
            for (std::size_t j = 0; j < unbound.size(); ++j)
                paramVals[unbound[j]] =
                    sets[s][j % 8] *
                    (1.0L + 0.17L * static_cast<long double>(j / 8));
            vals[s] = evalAtL(k, 1.3L);
        }
        for (std::size_t j : unbound)
            paramVals[j] =
                std::numeric_limits<long double>::quiet_NaN();
        if (!std::isfinite(vals[0])) return k;
        for (int s = 1; s < nSets; ++s)
            if (!std::isfinite(vals[s]) ||
                std::fabs(vals[s] - vals[0]) >
                    1e-9L * std::max(1.0L, std::fabs(vals[0])))
                return k;
        for (int q = 1; q <= 12; ++q) {
            const long double r =
                std::round(vals[0] * q) / q;
            if (std::fabs(r - vals[0]) <=
                1e-6L * std::max(1.0L, std::fabs(vals[0])))
                return cst(static_cast<double>(r));
        }
        return k;
    };
    for (const Id kRaw : kCands) {
        const Id k = snapK(kRaw);
        if (structZero(k) || structZero(sub(k, cst(1)))) continue;
        const Id xk = pw(X, k);
        bool confirmed = false;
        for (double s : {1.0, 2.0, 0.5}) {
            // F_s(v) = s^(1-k) * f(s, v*s^k), v in the y slot.
            Id F = substVar(f, 0, cst(s));
            if (s != 1.0)
                F = substVar(F, 1, mul(Y, pw(cst(s), k)));
            F = leanTree(simplifyTree(mul(pw(cst(s), sub(cst(1), k)), F)));
            if (t[F].hasX || !hasVarY(F)) continue;
            if (!confirmed) {
                // Confirm f(x,y) = x^(k-1)*F(y/x^k) before
                // spending the separable machinery.
                const Id recon = mul(pw(X, sub(k, cst(1))),
                                     substVar(F, 1, dv(Y, xk)));
                if (!numericEq(f, recon)) break;
                confirmed = true;
            }
            const std::size_t condMark = conds.size();
            Id v;
            const Id hnum = leanTree(simplifyTree(sub(F, mul(k, Y))));
            if (structZero(hnum)) {
                v = hasIC ? dv(y0, pw(x0, k)) : param("C1");
            } else {
                const Id h = leanTree(simplifyTree(dv(hnum, X)));
                const Id v0 = hasIC ? dv(y0, pw(x0, k)) : y0;
                // Both routes can close with very different
                // leanness (Bernoulli with P = 0 degenerates
                // where separable is lean, and vice versa);
                // keep the smaller tree.
                auto treeSize = [&](Id root) {
                    std::unordered_map<Id, char> seen;
                    std::vector<Id> st{root};
                    std::size_t cnt = 0;
                    while (!st.empty()) {
                        const Id i = st.back();
                        st.pop_back();
                        if (!i || !seen.emplace(i, 1).second)
                            continue;
                        ++cnt;
                        const Node nd = t[i];
                        if (nd.a) st.push_back(nd.a);
                        if (nd.b) st.push_back(nd.b);
                        if (nd.c) st.push_back(nd.c);
                    }
                    return cnt;
                };
                v = separable1(h, hasIC, x0, v0);
                const auto condsSep = conds;
                conds.resize(condMark);
                const Id vB = bernoulli1(h, hasIC, x0, v0);
                if (vB != NIL &&
                    (v == NIL || treeSize(vB) < treeSize(v))) {
                    v = vB;  // Bernoulli conditions already in place
                } else if (v != NIL) {
                    conds = condsSep;
                }
            }
            if (v == NIL) { conds.resize(condMark); continue; }
            // Conditions stated on v are rewritten on y/x^k.
            for (std::size_t i = condMark; i < conds.size(); ++i) {
                conds[i].e = substVar(conds[i].e, 1, dv(Y, xk));
                if (conds[i].kind == 3) {
                    conds[i].lo =
                        substVar(conds[i].lo, 1, dv(Y, xk));
                    conds[i].hi =
                        substVar(conds[i].hi, 1, dv(Y, xk));
                }
            }
            const Id sol = leanTree(simplifyTree(mul(xk, v)));
            if (!hasVarY(sol) && !scanOp(sol, Op::Int)) {
                if (verifyDsolve1(f, sol)) return sol;
                // Some forms are valid only for x > 0 (e.g.
                // F(v) = sqrt(v) + 5v, k = 2: sqrt(y) =
                // |x|*sqrt(v) flips sign for x < 0, and the
                // reconstruction above is confirmed on x > 0).
                // Accept those with an explicit x > 0
                // condition after a positive-grid residual
                // check under the same generic bindings.
                const Id dsol = diff(sol);
                const Id fval = substVar(f, 1, sol);
                static const long double pts[] = {0.3L, 0.7L, 1.1L,
                                                  1.7L, 2.63L, 0.13L,
                                                  3.1L};
                const int nSets = unbound.empty() ? 1 : 3;
                for (int si = 0; si < nSets; ++si) {
                    for (std::size_t j = 0; j < unbound.size(); ++j)
                        paramVals[unbound[j]] =
                            sets[si][j % 8] *
                            (1.0L + 0.17L *
                                        static_cast<long double>(j / 8));
                    int good = 0;
                    bool bad = false;
                    for (long double xv : pts) {
                        const long double dv = evalAtL(dsol, xv);
                        const long double fv = evalAtL(fval, xv);
                        if (!std::isfinite(dv) || !std::isfinite(fv))
                            continue;
                        const long double scale = std::max(
                            {1.0L, std::fabs(dv), std::fabs(fv)});
                        if (std::fabs(dv - fv) > 1e-7L * scale) {
                            bad = true;
                            break;
                        }
                        ++good;
                    }
                    for (std::size_t j : unbound)
                        paramVals[j] = std::numeric_limits<
                            long double>::quiet_NaN();
                    if (!bad && good >= 3) {
                        // Encode the x > 0 domain in the printed
                        // form (ln|x| -> ln x): explicit x-only
                        // conditions are not displayed by
                        // conditionsOf (and would prune the
                        // inferred one), inferred ln(x) -> x > 0
                        // is. Exotic nodes keep the form as is.
                        std::unordered_map<Id, Id> memo;
                        std::function<Id(Id)> pos = [&](Id i) -> Id {
                            const Node nd = t[i];
                            if (nd.op == Op::Abs && nd.a == X) return X;
                            if (nd.op == Op::Const ||
                                nd.op == Op::Var ||
                                nd.op == Op::Param)
                                return i;
                            if (auto it = memo.find(i);
                                it != memo.end())
                                return it->second;
                            Id r;
                            if (nd.op == Op::PowI)
                                r = mk(Op::PowI, pos(nd.a), 0, 0, nd.n);
                            else if (nd.op == Op::Add ||
                                     nd.op == Op::Sub ||
                                     nd.op == Op::Mul ||
                                     nd.op == Op::Div ||
                                     nd.op == Op::Pow)
                                r = mk(nd.op, pos(nd.a), pos(nd.b));
                            else if (!nd.b && !nd.c)
                                r = mk(nd.op, pos(nd.a));
                            else
                                r = i;
                            memo[i] = r;
                            return r;
                        };
                        for (std::size_t i = condMark;
                             i < conds.size(); ++i) {
                            conds[i].e = pos(conds[i].e);
                            if (conds[i].kind == 3) {
                                conds[i].lo = pos(conds[i].lo);
                                conds[i].hi = pos(conds[i].hi);
                            }
                        }
                        return pos(sol);
                    }
                }
            }
            conds.resize(condMark);
        }
        if (confirmed) return NIL;  // k right, Phi did not close
    }
    return NIL;
}
// Round 581 (heavy pass, item 4 part 19): Riccati without a
// guessable particular solution, via the classical linearisation
// y = -u'/(a*u), which turns y' = a*y^2 + b*y + c into the
// second-order linear u'' - (b + a'/a)*u' + a*c*u = 0, handed to
// dsolve2Var (constant-coefficient / Euler / C=0 / reduction of
// order with a guessed homogeneous solution). The basis u1, u2 is
// read off the dsolve2Var output by setting (C1,C2) = (1,0) and
// (0,1) (the equation is homogeneous, so the output is linear in
// the constants), and the printed general solution is the ratio
// form y = -(u1' + C1*u2')/(a*(u1 + C1*u2)); the u2-only branch
// is C1 = inf, outside the printed form like the singular yp of
// riccati1. Three spellings of the u-equation are tried (monic,
// depressed z = y + b/(2a) with no u' term, and multiplied
// through by a). Coefficient extraction mirrors
// riccati1. Acceptance only after residual verification of the
// full solution (verifyDsolve1). Runs last in the dispatch, after
// weightedHomog1, so every earlier form stays byte-identical.
// Domain/branch: an interval where a != 0, u1 + C1*u2 != 0, the
// printed form is defined and the printed conditions hold;
// principal branches as before.
inline Id Engine::riccatiLin1(Id f, bool hasIC, Id x0, Id y0) {
    if (!hasVarY(f) || scanOp(f, Op::VarZ) || scanOp(f, Op::VarU) ||
        scanOp(f, Op::VarYp) || scanOp(f, Op::Pw) ||
        scanOp(f, Op::Dirac) || scanOp(f, Op::Int))
        return NIL;
    {
        std::unordered_map<Id, char> seen;
        std::vector<Id> st{f};
        std::size_t cnt = 0;
        while (!st.empty()) {
            const Id i = st.back();
            st.pop_back();
            if (!seen.emplace(i, 1).second) continue;
            if (++cnt > 300) return NIL;
            const Node nd = t[i];
            if (nd.a) st.push_back(nd.a);
            if (nd.b) st.push_back(nd.b);
            if (nd.c) st.push_back(nd.c);
        }
    }
    const Id fE = expandPoly(f);
    std::vector<std::pair<Id, int>> terms;
    std::function<bool(Id, int)> splitTerms = [&](Id e, int sign) -> bool {
        if (t[e].op == Op::Add)
            return splitTerms(t[e].a, sign) && splitTerms(t[e].b, sign);
        if (t[e].op == Op::Sub)
            return splitTerms(t[e].a, sign) && splitTerms(t[e].b, -sign);
        if (t[e].op == Op::Neg) return splitTerms(t[e].a, -sign);
        if (t[e].op == Op::Div &&
            (t[t[e].a].op == Op::Add || t[t[e].a].op == Op::Sub)) {
            const std::size_t start = terms.size();
            if (!splitTerms(t[e].a, sign)) return false;
            for (std::size_t i = start; i < terms.size(); ++i)
                terms[i].first = dv(terms[i].first, t[e].b);
            return terms.size() <= 12;
        }
        if (t[e].op == Op::Mul &&
            (t[t[e].a].op == Op::Add || t[t[e].a].op == Op::Sub ||
             t[t[e].b].op == Op::Add || t[t[e].b].op == Op::Sub)) {
            const bool aSum = t[t[e].a].op == Op::Add ||
                              t[t[e].a].op == Op::Sub;
            const std::size_t start = terms.size();
            if (!splitTerms(aSum ? t[e].a : t[e].b, sign)) return false;
            for (std::size_t i = start; i < terms.size(); ++i)
                terms[i].first =
                    mul(terms[i].first, aSum ? t[e].b : t[e].a);
            return terms.size() <= 12;
        }
        terms.push_back({e, sign});
        return terms.size() <= 12;
    };
    if (!splitTerms(fE, 1)) return NIL;
    Id coef[3] = {cst(0), cst(0), cst(0)};  // c, b, a
    for (const auto& [term, sign] : terms) {
        Id cf = cst(sign);
        double expo = 0.0;
        bool ok = true;
        std::function<void(Id, double)> walk = [&](Id e, double sgn) {
            if (!ok) return;
            if (!hasVarY(e)) {
                cf = sgn > 0 ? mul(cf, e) : dv(cf, e);
                return;
            }
            const Node nd = t[e];
            switch (nd.op) {
                case Op::VarY: expo += sgn; return;
                case Op::Neg: cf = ng(cf); walk(nd.a, sgn); return;
                case Op::Mul: walk(nd.a, sgn); walk(nd.b, sgn); return;
                case Op::Div: walk(nd.a, sgn); walk(nd.b, -sgn); return;
                case Op::PowI:
                    if (t[nd.a].op == Op::VarY) {
                        expo += sgn * nd.n; return;
                    }
                    ok = false; return;
                case Op::Pow: {
                    const double ev = boundVal(nd.b);
                    if (t[nd.a].op == Op::VarY && std::isfinite(ev)) {
                        expo += sgn * ev; return;
                    }
                    ok = false; return;
                }
                default: ok = false; return;
            }
        };
        walk(term, 1.0);
        if (!ok) return NIL;
        const int k = static_cast<int>(std::llround(expo));
        if (std::fabs(expo - k) > 1e-12 || k < 0 || k > 2) return NIL;
        coef[k] = add(coef[k], cf);
    }
    const Id c0 = leanTree(simplifyTree(coef[0]));
    const Id b0 = leanTree(simplifyTree(coef[1]));
    const Id a0 = leanTree(simplifyTree(coef[2]));
    if (isC(a0, 0) || boundVal(a0) == 0.0) return NIL;
    const Id da = diff(a0);
    struct Spelling { Id A, B, C, shift; };
    std::vector<Spelling> spellings;
    spellings.push_back({cst(1),
                         leanTree(simplifyTree(
                             ng(add(b0, dv(da, a0))))),
                         leanTree(simplifyTree(mul(a0, c0))),
                         cst(0)});
    // Depressed form: z = y + b/(2a) kills the linear term,
    // z' = a*z^2 + ct with ct = c - b^2/(4a) + (b/(2a))', so
    // u'' + a*ct*u = 0 (no u' term: CC/Euler/guess shapes the
    // monic spelling may miss), y = -u'/(a*u) - b/(2a).
    if (!isC(b0, 0)) {
        const Id half = dv(b0, mul(cst(2), a0));
        const Id ct = leanTree(simplifyTree(add(
            sub(c0, dv(mul(b0, b0), mul(cst(4), a0))),
            diff(half))));
        spellings.push_back({cst(1), cst(0),
                             leanTree(simplifyTree(mul(a0, ct))),
                             ng(half)});
    }
    if (t[a0].hasX)
        spellings.push_back({a0,
                             leanTree(simplifyTree(
                                 ng(add(mul(a0, b0), da)))),
                             leanTree(simplifyTree(
                                 mul(mul(a0, a0), c0))),
                             cst(0)});
    // Substitute a parameter id by a constant (basis extraction),
    // preserving the special-function nodes (kind in Node::v, side
    // parameter trees), as substVar does for variables. Round 617:
    // the plain mk(nd.op, ...) rebuild dropped Node::v, turning
    // bessely/besseli/besselk basis functions into besselj, so the
    // extracted u2 equalled u1 (degenerate one-parameter family,
    // still residual-verified as a particular solution) and the
    // I/K spellings refused outright (dsolve(x-y^2)).
    std::function<Id(Id, Id, Id)> substId =
        [&](Id e, Id from, Id to) -> Id {
        std::unordered_map<Id, Id> memo;
        std::function<Id(Id)> rec = [&](Id i) -> Id {
            if (i == from) return to;
            const Node nd = t[i];
            if (nd.op == Op::Const || nd.op == Op::Var ||
                nd.op == Op::VarY || nd.op == Op::VarYp ||
                nd.op == Op::VarZ || nd.op == Op::VarU ||
                nd.op == Op::Param)
                return i;
            if (auto it = memo.find(i); it != memo.end())
                return it->second;
            Id r;
            if (nd.op == Op::Hyp2F1) {
                r = hypNode(hypParams[static_cast<std::size_t>(nd.n)],
                            rec(nd.a), rec(nd.b),
                            nd.v == 2.0L ? 2 : 1);
            } else if (nd.op == Op::CDilog) {
                r = cdilogNode(rec(nd.a), rec(nd.b),
                               nd.v == 2.0L ? 2 : 1);
            } else if (nd.op == Op::CGammaInc) {
                r = cgammaincNode(rec(nd.a), rec(nd.b),
                                  static_cast<int>(nd.v));
            } else if (nd.op == Op::AppellF1) {
                r = appellNode(
                    appellParams[static_cast<std::size_t>(nd.n)],
                    rec(nd.a), rec(nd.b));
            } else if (nd.op == Op::SHyp2F1) {
                const auto p =
                    symHypParams[static_cast<std::size_t>(nd.n)];
                r = shypNode(rec(p[0]), rec(p[1]), rec(p[2]),
                             rec(nd.a));
            } else if (nd.op == Op::SBessel) {
                r = sbesselNode(
                    static_cast<int>(nd.v),
                    rec(symBesselParams
                            [static_cast<std::size_t>(nd.n)]),
                    rec(nd.a));
            } else if (nd.op == Op::SHyp1F1) {
                const auto p =
                    symHyp1Params[static_cast<std::size_t>(nd.n)];
                r = shyp1Node(rec(p[0]), rec(p[1]), rec(nd.a));
            } else if (nd.op == Op::SCHyp2F1) {
                const auto p =
                    symCHypParams[static_cast<std::size_t>(nd.n)];
                std::array<Id, 6> q;
                for (int j = 0; j < 6; ++j)
                    q[static_cast<std::size_t>(j)] =
                        rec(p[static_cast<std::size_t>(j)]);
                r = schypNode(q, rec(nd.a), rec(nd.b),
                              nd.v == 2.0L ? 2 : 1);
            } else if (nd.op == Op::Add || nd.op == Op::Sub ||
                       nd.op == Op::Mul || nd.op == Op::Div ||
                       nd.op == Op::Pow || nd.op == Op::Hypot ||
                       nd.op == Op::Atan2 || nd.op == Op::Max ||
                       nd.op == Op::Min) {
                r = mk(nd.op, rec(nd.a), rec(nd.b));
            } else if (nd.op == Op::Pw) {
                r = piecewiseNode(rec(nd.a), rec(nd.b), rec(nd.c));
            } else if (nd.op == Op::PowI) {
                r = ipw(rec(nd.a), nd.n);
            } else {
                r = mk(nd.op, rec(nd.a));
            }
            memo[i] = r;
            return r;
        };
        return rec(e);
    };
    const Id C1id = param("C1"), C2id = param("C2");
    for (const Spelling& sp : spellings) {
        const std::size_t condMark = conds.size();
        const Id u = dsolve2Var(sp.A, sp.B, sp.C, cst(0));
        if (u == NIL || scanOp(u, Op::Int) || hasVarY(u)) {
            conds.resize(condMark);
            continue;
        }
        // Basis extraction; u2 via u(1,1)-u(1,0) because
        // simplifyTree turns some u(0,1) spellings into NaN
        // (sin(x)*(cos(x)/sin(x)) from reduction of order),
        // while the difference simplifies cleanly. Any
        // non-finite constant falls back to the raw spelling.
        auto clean = [&](Id e) -> Id {
            const Id c = leanTree(simplifyTree(e));
            std::unordered_map<Id, char> seen;
            return hasNonFiniteConst(c, seen) ? e : c;
        };
        const Id u10 = substId(substId(u, C1id, cst(1)), C2id, cst(0));
        const Id u11 = substId(substId(u, C1id, cst(1)), C2id, cst(1));
        const Id u1 = clean(u10);
        Id u2 = clean(sub(u11, u10));
        if (isC(u2, 0))
            u2 = clean(substId(substId(u, C1id, cst(0)), C2id, cst(1)));
        Id sol = NIL;
        if (!isC(u1, 0) && !isC(u2, 0) &&
            !scanOp(u1, Op::Int) && !scanOp(u2, Op::Int)) {
            Id k = C1id;
            if (hasIC) {
                const Id u10 = substAt(u1, x0), u20 = substAt(u2, x0);
                const Id d10 = substAt(diff(u1), x0);
                const Id d20 = substAt(diff(u2), x0);
                const Id ax0 = substAt(a0, x0);
                if (u10 == NIL || u20 == NIL || d10 == NIL ||
                    d20 == NIL || ax0 == NIL ||
                    boundNonFinite(u10) || boundNonFinite(u20) ||
                    boundNonFinite(d10) || boundNonFinite(d20) ||
                    boundNonFinite(ax0)) {
                    conds.resize(condMark);
                    continue;
                }
                // y0 - shift(x0) = -(d10 + k*d20)/(ax0*(u10 + k*u20))
                const Id sh0 = substAt(sp.shift, x0);
                if (sh0 == NIL) {
                    conds.resize(condMark);
                    continue;
                }
                const Id y0s = sub(y0, sh0);
                k = dv(ng(add(d10, mul(mul(ax0, y0s), u10))),
                       add(d20, mul(mul(ax0, y0s), u20)));
                if (boundNonFinite(k)) {
                    conds.resize(condMark);
                    continue;
                }
            }
            sol = add(dv(ng(add(diff(u1), mul(k, diff(u2)))),
                         mul(a0, add(u1, mul(k, u2)))),
                      sp.shift);
        } else if (!hasIC) {
            sol = add(dv(ng(diff(u)), mul(a0, u)), sp.shift);
        }
        if (sol == NIL) {
            conds.resize(condMark);
            continue;
        }
        for (Id cand : {leanTree(simplifyTree(sol)), sol}) {
            std::unordered_map<Id, char> seen;
            if (!hasVarY(cand) && !scanOp(cand, Op::Int) &&
                !hasNonFiniteConst(cand, seen) &&
                verifyDsolve1(f, cand))
                return cand;
        }
        conds.resize(condMark);
    }
    return NIL;
}
// Round 585 (heavy pass, item 4 part 23): inverse first-order
// equation. Where y' = f(x,y) matches no earlier family, the
// reciprocal equation for x as a function of y,
// dx/dy = 1/f(x,y), may be linear / Bernoulli / Riccati in x
// with coefficients in y (e.g. y' = y/(x+y^2) gives
// dx/dy = x/y + y). In engine variables the swapped equation
// is g = swapVarX(1/f, 1): its X is the original y and its
// VarY is the original x, so the existing solvers run on g
// with the initial condition swapped. Only the families that
// are genuinely new under the swap are tried (linear via the
// dsolve1 linear branch, Bernoulli, Riccati with a guessable
// particular, Riccati linearised): separable / homogeneous /
// exact / affine-argument are symmetric under the swap and
// already refused f, and restricting the inner call also
// keeps the refusal path fast (no second full dispatch).
// The inner solution x = Phi(y) (Phi in the swapped X) is
// inverted explicitly by invertPhi(Phi, X) -- the dummy X of
// Phi is y, the right-hand side X is the original x -- so
// only elementarily invertible Phi prints (affine / quadratic
// / Moebius / elementary composition, principal branches as
// in separable1); implicit-only Phi (x = C1*exp(y)-y-1 from
// y' = 1/(x+y), Lambert-W territory) refuses. Conditions the
// inner solve stated on the swapped variables are swapped
// back to y; conditions invertPhi adds are on the original x.
// Acceptance only after residual verification of the inverted
// solution against the original f (verifyDsolve1). Domain:
// an interval where f != 0 (so x(y) exists), Phi is defined
// and invertible on the printed principal branch, and the
// printed conditions hold. Runs last in the dsolve1 dispatch,
// so every earlier form stays byte-identical.
inline Id Engine::inverse1(Id f, bool hasIC, Id x0, Id y0) {
    if (!hasVarY(f) || !t[f].hasX || scanOp(f, Op::VarZ) ||
        scanOp(f, Op::VarU) || scanOp(f, Op::VarYp) ||
        scanOp(f, Op::Pw) || scanOp(f, Op::Dirac) ||
        scanOp(f, Op::Int))
        return NIL;
    // Reciprocal by flipping a top Div (simplifyTree does
    // not flip 1/(y/(x+y^2)), and the nested form matches no
    // inner family); products/powers recurse so a factored
    // f still lands as a plain quotient.
    std::function<Id(Id)> recip = [&](Id e) -> Id {
        const Node nd = t[e];
        if (nd.op == Op::Div) return dv(nd.b, nd.a);
        if (nd.op == Op::Mul)
            return mul(recip(nd.a), recip(nd.b));
        if (nd.op == Op::Neg) return ng(recip(nd.a));
        if (nd.op == Op::PowI) return ipw(nd.a, -nd.n);
        return dv(cst(1), e);
    };
    const Id g = leanTree(simplifyTree(
        swapVarX(recip(f), 1)));
    if (g == NIL || !hasVarY(g) || !t[g].hasX) return NIL;
    // Inner solvers, leanest first; each rolls its own
    // conditions back on refusal, and the mark here covers
    // the inversion/verification stage.
    for (int route = 0; route < 4; ++route) {
        const std::size_t condMark = conds.size();
        Id phi = NIL;
        if (route == 0) {
            Id A, gg;
            if (!splitLinearY(g, A, gg)) continue;
            phi = dsolve1(g, hasIC, y0, x0);
        } else if (route == 1) {
            phi = bernoulli1(g, hasIC, y0, x0);
        } else if (route == 2) {
            phi = riccati1(g, hasIC, y0, x0);
        } else {
            phi = riccatiLin1(g, hasIC, y0, x0);
        }
        if (phi == NIL || hasVarY(phi) || scanOp(phi, Op::Int)) {
            conds.resize(condMark);
            continue;
        }
        // Inner conditions name the swapped variables
        // (X = original y, VarY = original x); swap back.
        for (std::size_t i = condMark; i < conds.size(); ++i) {
            conds[i].e = swapVarX(conds[i].e, 1);
            if (conds[i].kind == 3) {
                conds[i].lo = swapVarX(conds[i].lo, 1);
                conds[i].hi = swapVarX(conds[i].hi, 1);
            }
        }
        // The inner integrating factor also prints homog as
        // exp(k*ln|u|) (k = 2 gives exp(2*ln|x|), not x^2);
        // fold exp(ln u) -> u, exp(ln|u|) -> |u| and
        // exp(k*ln|u|) -> |u|^k for integer k so the
        // polynomial inversion below can read Phi.
        std::function<Id(Id)> normPhi = [&](Id e) -> Id {
            const Node nd = t[e];
            if (nd.op == Op::Exp) {
                const Node a = t[nd.a];
                if (a.op == Op::Ln) return normPhi(a.a);
                if (a.op == Op::Mul) {
                    for (int side = 0; side < 2; ++side) {
                        const Id cId = side ? a.b : a.a;
                        const Id lId = side ? a.a : a.b;
                        if (t[lId].op == Op::Ln &&
                            t[cId].op == Op::Const &&
                            t[cId].v == std::floor(t[cId].v) &&
                            std::fabs(t[cId].v) <= 8)
                            return ipw(normPhi(t[lId].a),
                                       static_cast<int>(t[cId].v));
                    }
                }
                return mk(Op::Exp, normPhi(nd.a));
            }
            if (nd.op == Op::Const || nd.op == Op::Var ||
                nd.op == Op::VarY || nd.op == Op::VarZ ||
                nd.op == Op::VarYp || nd.op == Op::VarU ||
                nd.op == Op::Param)
                return e;
            if (nd.op == Op::PowI)
                return mk(Op::PowI, normPhi(nd.a), 0, 0, nd.n);
            if (nd.op == Op::Add || nd.op == Op::Sub ||
                nd.op == Op::Mul || nd.op == Op::Div ||
                nd.op == Op::Pow || nd.op == Op::Hypot ||
                nd.op == Op::Atan2 || nd.op == Op::Max ||
                nd.op == Op::Min)
                return mk(nd.op, normPhi(nd.a), normPhi(nd.b));
            return mk(nd.op, normPhi(nd.a));
        };
        phi = normPhi(phi);
        // The inner integrating factor often prints Phi with
        // abs(X) (exp(ln|X|), X = original y), which invertPhi
        // cannot read as a polynomial/composition. Try Phi as
        // printed and both sign branches abs(u) -> +-u: with
        // C1 free the family is the same (C1 -> -C1 absorbs
        // the sign where abs rides on C1), and the residual
        // verification against f decides acceptance.
        std::function<Id(Id, int)> absBranch = [&](Id e, int sign) -> Id {
            const Node nd = t[e];
            if (nd.op == Op::Abs) {
                const Id u = absBranch(nd.a, sign);
                return sign > 0 ? u : ng(u);
            }
            if (nd.op == Op::Const || nd.op == Op::Var ||
                nd.op == Op::VarY || nd.op == Op::VarZ ||
                nd.op == Op::VarYp || nd.op == Op::VarU ||
                nd.op == Op::Param)
                return e;
            if (nd.op == Op::PowI)
                return mk(Op::PowI, absBranch(nd.a, sign), 0, 0, nd.n);
            if (nd.op == Op::Add || nd.op == Op::Sub ||
                nd.op == Op::Mul || nd.op == Op::Div ||
                nd.op == Op::Pow || nd.op == Op::Hypot ||
                nd.op == Op::Atan2 || nd.op == Op::Max ||
                nd.op == Op::Min)
                return mk(nd.op, absBranch(nd.a, sign),
                          absBranch(nd.b, sign));
            return mk(nd.op, absBranch(nd.a, sign));
        };
        const std::size_t condMark2 = conds.size();
        for (int variant = 0; variant < 3; ++variant) {
            conds.resize(condMark2);
            const Id phiV = variant == 0
                ? phi
                : absBranch(phi, variant == 1 ? 1 : -1);
            if (variant > 0 && phiV == phi) continue;
            // Phi often carries C1 as a polynomial coefficient
            // (C1*X + X^2 from the inverse-linear route), which
            // invertPhi's polyCoefExprUpTo refuses (parameters
            // are not x-free atoms there) and its Add split
            // then demands a constant term. Invert an affine /
            // quadratic Phi with x-free coefficients (C1
            // included) directly, principal root as invertPhi.
            Id sol0 = NIL;
            {
                std::vector<std::pair<Id, int>> terms;
                std::function<void(Id, int)> split =
                    [&](Id e, int sg) {
                        if (t[e].op == Op::Add) {
                            split(t[e].a, sg); split(t[e].b, sg);
                        } else if (t[e].op == Op::Sub) {
                            split(t[e].a, sg); split(t[e].b, -sg);
                        } else if (t[e].op == Op::Neg)
                            split(t[e].a, -sg);
                        else terms.push_back({e, sg});
                    };
                split(phiV, 1);
                Id pc[3] = {cst(0), cst(0), cst(0)};
                bool okPoly = true;
                for (const auto& [term, sg] : terms) {
                    Id coeff = cst(sg), xpart = cst(1);
                    std::function<bool(Id, bool)> flat =
                        [&](Id e, bool denom) -> bool {
                            const Node nd = t[e];
                            if (nd.op == Op::Mul)
                                return flat(nd.a, denom) &&
                                       flat(nd.b, denom);
                            if (nd.op == Op::Div && !denom)
                                return flat(nd.a, false) &&
                                       flat(nd.b, true);
                            if (nd.op == Op::Neg) {
                                coeff = ng(coeff);
                                return flat(nd.a, denom);
                            }
                            if (!t[e].hasX) {
                                coeff = denom ? dv(coeff, e)
                                              : mul(coeff, e);
                                return true;
                            }
                            if (denom) return false;
                            xpart = mul(xpart, e);
                            return true;
                        };
                    if (!flat(term, false)) { okPoly = false; break; }
                    int k = -1;
                    if (isC(xpart, 1)) k = 0;
                    else if (xpart == X) k = 1;
                    else if (t[xpart].op == Op::PowI &&
                             t[xpart].a == X && t[xpart].n == 2)
                        k = 2;
                    if (k < 0) { okPoly = false; break; }
                    pc[k] = add(pc[k], coeff);
                }
                if (okPoly && !structZero(pc[2])) {
                    const Id disc = sub(
                        mul(pc[1], pc[1]),
                        mul(cst(4), mul(pc[2], sub(pc[0], X))));
                    sol0 = dv(add(ng(pc[1]), mk(Op::Sqrt, disc)),
                              mul(cst(2), pc[2]));
                } else if (okPoly && !structZero(pc[1])) {
                    sol0 = dv(sub(X, pc[0]), pc[1]);
                }
            }
            // leanTree would factor C1*X + X^2 to X*(C1+X),
            // which invertPhi cannot read; try Phi raw and
            // simplified (not leaned) as inversion input.
            if (sol0 == NIL) sol0 = invertPhi(phiV, X, 0);
            if (sol0 == NIL)
                sol0 = invertPhi(simplifyTree(phiV), X, 0);
            if (sol0 == NIL) continue;
            const Id sol = leanTree(simplifyTree(sol0));
            std::unordered_map<Id, char> seen;
            if (hasVarY(sol) || scanOp(sol, Op::Int) ||
                hasNonFiniteConst(sol, seen) ||
                !verifyDsolve1(f, sol))
                continue;
            return sol;
        }
        conds.resize(condMark);
    }
    return NIL;
}
// Round 587 (heavy pass, item 4 part 25): exponential
// substitution u = exp(y), the next 1st-order method slice in
// the 15/12 alternation (round 586 was extraction/interface).
// Classification of the 3,417 Abbasi nonlinear refusals after
// round 585: 109 mention exp(y)/exp(-y), 34 depend on y only
// through exp(a*y+b) with numeric a (x + exp(y), exp(y) - 1,
// 1/(x + exp(y)), (2*x*exp(y) - 2*x)*exp(-y), ...), which no
// earlier family reads (not separable/linear/Riccati in y).
// With u = exp(y) > 0, exp(a*y+b) = exp(b)*u^a and
// u' = u*f(x, ln u) =: G(x,u), an equation in u (the VarY slot)
// for the existing dsolve1 dispatch (linear / Bernoulli /
// separable / homogeneous / exact / Riccati / affine /
// weighted / inverse); a recursion guard keeps the inner
// dispatch from re-entering this substitution. Then
// y = ln(u(x)) with the explicit condition u(x) > 0; inner
// conditions stated on u are rewritten on exp(y). Acceptance
// only after residual verification of the full solution
// against f (verifyDsolve1), so a misread transform can never
// print a wrong solution. Domain/branch: wherever f and the
// printed form are defined, u(x) > 0 and the printed
// conditions hold; equilibria of the u-equation and sign
// branches of its Phi inversion are outside the printed form,
// as in separable. Runs last in the dsolve1 dispatch, after
// inverse1, so every earlier form stays byte-identical.
inline Id Engine::expSubst1(Id f, bool hasIC, Id x0, Id y0) {
    static thread_local int depth = 0;
    if (depth > 0) return NIL;
    if (!hasVarY(f) || scanOp(f, Op::VarZ) || scanOp(f, Op::VarU) ||
        scanOp(f, Op::VarYp) || scanOp(f, Op::Pw) ||
        scanOp(f, Op::Dirac) || scanOp(f, Op::Int))
        return NIL;
    bool ok = true, found = false;
    std::function<Id(Id)> tr = [&](Id e) -> Id {
        if (!ok || !hasVarY(e)) return e;
        const Node nd = t[e];
        if (nd.op == Op::VarY) { ok = false; return e; }
        if (nd.op == Op::Exp) {
            // Argument must be a*y + b, a numeric, b y-free.
            std::vector<std::pair<Id, int>> terms;
            std::function<void(Id, int)> split = [&](Id u, int s) {
                if (t[u].op == Op::Add) { split(t[u].a, s); split(t[u].b, s); }
                else if (t[u].op == Op::Sub) { split(t[u].a, s); split(t[u].b, -s); }
                else if (t[u].op == Op::Neg) split(t[u].a, -s);
                else terms.push_back({u, s});
            };
            split(nd.a, 1);
            long double a = 0;
            Id b = cst(0);
            for (const auto& [term, s] : terms) {
                if (!hasVarY(term)) {
                    b = s > 0 ? add(b, term) : sub(b, term);
                    continue;
                }
                // term = coeff*y, coeff numeric constant.
                long double coeff = 0;
                if (term == Y) coeff = 1;
                else if (t[term].op == Op::Mul &&
                         t[t[term].a].op == Op::Const &&
                         t[term].b == Y)
                    coeff = t[t[term].a].v;
                else if (t[term].op == Op::Mul &&
                         t[t[term].b].op == Op::Const &&
                         t[term].a == Y)
                    coeff = t[t[term].b].v;
                else if (t[term].op == Op::Div && t[term].a == Y &&
                         t[t[term].b].op == Op::Const &&
                         t[t[term].b].v != 0)
                    coeff = 1.0L / t[t[term].b].v;
                else { ok = false; return e; }
                a += s * coeff;
            }
            if (a == 0) { ok = false; return e; }
            found = true;
            Id r = (a == std::floor(a) && std::fabs(a) <= 8)
                       ? ipw(Y, static_cast<int>(a))
                       : pw(Y, cst(a));
            if (!isC(b, 0)) r = mul(mk(Op::Exp, b), r);
            return r;
        }
        if (nd.op == Op::PowI)
            return mk(Op::PowI, tr(nd.a), 0, 0, nd.n);
        if (nd.op == Op::Add || nd.op == Op::Sub ||
            nd.op == Op::Mul || nd.op == Op::Div ||
            nd.op == Op::Pow || nd.op == Op::Hypot ||
            nd.op == Op::Atan2 || nd.op == Op::Max ||
            nd.op == Op::Min)
            return mk(nd.op, tr(nd.a), tr(nd.b));
        if (nd.b || nd.c) { ok = false; return e; }
        return mk(nd.op, tr(nd.a));
    };
       const Id F = tr(f);
    if (!ok || !found) return NIL;
    const Id g = leanTree(simplifyTree(mul(Y, F)));
       if (!hasVarY(g)) return NIL;
    const std::size_t condMark = conds.size();
    ++depth;
    const Id u = dsolve1(g, hasIC, x0,
                         hasIC ? mk(Op::Exp, y0) : y0);
    --depth;
    if (u == NIL || hasVarY(u) || scanOp(u, Op::Int)) {
        conds.resize(condMark);
        return NIL;
    }
    // Inner conditions name u (the VarY slot); rewrite on
    // u = exp(y), and state u(x) > 0 for the logarithm.
    for (std::size_t i = condMark; i < conds.size(); ++i) {
        conds[i].e = substVar(conds[i].e, 1, mk(Op::Exp, Y));
        if (conds[i].kind == 3) {
            conds[i].lo = substVar(conds[i].lo, 1, mk(Op::Exp, Y));
            conds[i].hi = substVar(conds[i].hi, 1, mk(Op::Exp, Y));
        }
    }
    addCond(2, u);
       const Id sol = leanTree(simplifyTree(mk(Op::Ln, u)));
       std::unordered_map<Id, char> seen;
    if (hasVarY(sol) || scanOp(sol, Op::Int) ||
        hasNonFiniteConst(sol, seen) || !verifyDsolve1(f, sol)) {
        conds.resize(condMark);
        return NIL;
    }
    return sol;
}

// Round 595 (heavy pass, item 4 part 33): monomial gauge
// v = x^k*y for k in {1, 2, -2, -1}, a first-order method
// for equations no earlier family reads. With y = v/x^k,
//   v' = k*v/x + x^k*f(x, v/x^k) =: G_k(x, v),
// an equation in v (the VarY slot) for the existing dsolve1
// dispatch (linear / Bernoulli / separable / homogeneous /
// exact / Riccati / affine / weighted / inverse / exp
// substitution); a recursion guard keeps the inner dispatch
// from re-entering this gauge. This is the integrating-
// factor / similarity gauge behind shapes like
// y' = (y + 2*sqrt(x*y))/x (v = x*y gives v' = 2*sqrt(v) +
// 2*v/x, Bernoulli) and y' = (x^5 + x^3*y^2 + y)/x
// (v = x*y gives a Riccati in v). Then y = v(x)/x^k with
// the explicit condition x != 0; inner conditions stated
// on v are rewritten on v = x^k*y. Acceptance only after
// residual verification of the full solution against f
// (verifyDsolve1), so a misread transform can never print
// a wrong solution. Domain/branch: an interval not
// containing x = 0 where f and the printed form are
// defined and the printed conditions hold; equilibria and
// sign branches of the inner Phi inversion are outside the
// printed form, as in separable. Runs last in the dsolve1
// dispatch, after expSubst1, so every earlier form stays
// byte-identical.
inline Id Engine::monomialGauge1(Id f, bool hasIC, Id x0, Id y0) {
    static thread_local int depth = 0;
    if (depth > 0) return NIL;
    if (!hasVarY(f) || !t[f].hasX || scanOp(f, Op::VarZ) ||
        scanOp(f, Op::VarU) || scanOp(f, Op::VarYp) ||
        scanOp(f, Op::Pw) || scanOp(f, Op::Dirac) ||
        scanOp(f, Op::Int))
        return NIL;
    // Size guard (exact1 pattern): each gauge runs a full
    // inner dispatch; huge trees refuse instead of burning
    // the slot on the refusal path.
    {
        std::unordered_map<Id, char> seen;
        std::vector<Id> st{f};
        std::size_t cnt = 0;
        while (!st.empty()) {
            const Id i = st.back();
            st.pop_back();
            if (!seen.emplace(i, 1).second) continue;
            if (++cnt > 500) return NIL;
            const Node nd = t[i];
            if (nd.a) st.push_back(nd.a);
            if (nd.b) st.push_back(nd.b);
            if (nd.c) st.push_back(nd.c);
        }
    }
    if (hasIC && isC(x0, 0)) return NIL;  // gauge singular at 0
    for (const int k : {1, 2, -2, -1}) {
        const Id xk = ipw(X, k);
        const Id g = leanTree(simplifyTree(add(
            dv(mul(cst(k), Y), X),
            mul(xk, substVar(f, 1, dv(Y, xk))))));
        if (g == NIL || scanOp(g, Op::Int)) continue;
        const std::size_t condMark = conds.size();
        ++depth;
        const Id v = dsolve1(g, hasIC, x0,
                             hasIC ? mul(ipw(x0, k), y0) : y0);
        --depth;
        if (v == NIL || hasVarY(v) || scanOp(v, Op::Int)) {
            conds.resize(condMark);
            continue;
        }
        // Inner conditions name v (the VarY slot); rewrite
        // on v = x^k*y, and state x != 0 for the gauge.
        const Id vOfY = mul(xk, Y);
        for (std::size_t i = condMark; i < conds.size(); ++i) {
            conds[i].e = substVar(conds[i].e, 1, vOfY);
            if (conds[i].kind == 3) {
                conds[i].lo = substVar(conds[i].lo, 1, vOfY);
                conds[i].hi = substVar(conds[i].hi, 1, vOfY);
            }
        }
        addCond(0, X);
        const Id sol = leanTree(simplifyTree(dv(v, xk)));
        // An IC solution still carrying a free C1..C4 means
        // the inner solver did not enforce the condition
        // (it would print as -nan once C1 is unbound).
        if (hasIC) {
            bool freeC = false;
            std::unordered_map<Id, char> seenC;
            std::vector<Id> st{sol};
            while (!st.empty() && !freeC) {
                const Id i = st.back();
                st.pop_back();
                if (!seenC.emplace(i, 1).second) continue;
                const Node nd = t[i];
                if (nd.op == Op::Param &&
                    nd.n >= 0 &&
                    static_cast<std::size_t>(nd.n) <
                        paramNames.size()) {
                    const std::string& nm =
                        paramNames[static_cast<std::size_t>(nd.n)];
                    if (nm.size() == 2 && nm[0] == 'C' &&
                        nm[1] >= '1' && nm[1] <= '4')
                        freeC = true;
                }
                if (nd.a) st.push_back(nd.a);
                if (nd.b) st.push_back(nd.b);
                if (nd.c) st.push_back(nd.c);
            }
            if (freeC) {
                conds.resize(condMark);
                continue;
            }
            // Numeric IC check when x0/y0 are constants: the
            // printed form must be finite at x0 and meet y0
            // (inner IC routes have returned collapsed
            // constants / -nan on neighbouring families).
            if (t[x0].op == Op::Const && t[y0].op == Op::Const) {
                const long double at0 = evalAtL(sol, t[x0].v);
                if (!std::isfinite(at0) ||
                    std::fabs(at0 - t[y0].v) >
                        1e-6L * std::max(1.0L, std::fabs(t[y0].v))) {
                    conds.resize(condMark);
                    continue;
                }
            }
        }
        std::unordered_map<Id, char> seen;
        if (hasVarY(sol) || scanOp(sol, Op::Int) ||
            hasNonFiniteConst(sol, seen) ||
            !verifyDsolve1(f, sol)) {
            conds.resize(condMark);
            continue;
        }
        return sol;
    }
    return NIL;
}
// Round 597 (heavy pass, item 4 part 35): shifted homogeneous
// linear-fractional y' = (a*x + b*y + e)/(c*x + d*y + f) with
// x/y-free coefficients (numeric or parametric) and
// det = a*d - b*c != 0, the textbook family no earlier slice
// reads (classification of the 2,791 first-order nonlinear
// refusals after round 595: 347 numeric linear-fractional, of
// which the det != 0 explicit-Phi subset -- integer-weighted
// log-sum weights of total degree <= 4 -- is ~36, plus
// parametric shapes). Translating to the intersection point
// (xs, ys) of the two lines, X = x - xs, Y = y - ys gives the
// homogeneous dY/dX = (a*X + b*Y)/(c*X + d*Y), solved by
// homogeneous1 directly (no full inner dispatch, so the
// implicit-Phi majority -- arctan+log, log weights of degree
// > 4 -- refuses cheaply); then y = Y(x - xs) + ys, inner
// conditions rewritten on (x - xs, y - ys) and the denominator
// c*x + d*y + f != 0 stated. The det = 0 parallel-lines case
// stays with affineArg1. Acceptance only after residual
// verification of the full solution against f (verifyDsolve1).
// Domain/branch: where f and the printed form are defined and
// the printed conditions hold; equilibria and sign branches of
// the inner Phi inversion are outside the printed form, as in
// separable. Runs after expSubst1, before monomialGauge1, so
// every earlier form stays byte-identical and these shapes do
// not pay the gauge's inner dispatches.
inline Id Engine::shiftedHomog1(Id f, bool hasIC, Id x0, Id y0) {
    if (!hasVarY(f) || !t[f].hasX || scanOp(f, Op::VarZ) ||
        scanOp(f, Op::VarU) || scanOp(f, Op::VarYp) ||
        scanOp(f, Op::Pw) || scanOp(f, Op::Dirac) ||
        scanOp(f, Op::Int))
        return NIL;
    Id num = NIL, den = NIL;
    int sgn = 1;
    if (t[f].op == Op::Div) { num = t[f].a; den = t[f].b; }
    else if (t[f].op == Op::Neg && t[t[f].a].op == Op::Div) {
        num = t[t[f].a].a; den = t[t[f].a].b; sgn = -1;
    } else return NIL;
    // Affine coefficients: e = p*x + q*y + r, p/q/r x/y-free.
    auto affine = [&](Id e, Id& p, Id& q, Id& r) -> bool {
        p = cst(0); q = cst(0); r = cst(0);
        std::vector<std::pair<Id, int>> terms;
        std::function<void(Id, int)> split = [&](Id u, int s) {
            if (t[u].op == Op::Add) { split(t[u].a, s); split(t[u].b, s); }
            else if (t[u].op == Op::Sub) { split(t[u].a, s); split(t[u].b, -s); }
            else if (t[u].op == Op::Neg) split(t[u].a, -s);
            else terms.push_back({u, s});
        };
        split(e, 1);
        for (const auto& [term, s] : terms) {
            const Id st = s > 0 ? term : ng(term);
            if (!t[term].hasX && !hasVarY(term)) {
                r = add(r, st); continue;
            }
            // term = coeff * X or coeff * Y, coeff x/y-free.
            Id coeff = cst(s), var = NIL;
            if (term == X || term == Y) var = term;
            else if (t[term].op == Op::Mul) {
                std::vector<Id> fac;
                std::function<void(Id)> flat = [&](Id u) {
                    if (t[u].op == Op::Mul) { flat(t[u].a); flat(t[u].b); }
                    else fac.push_back(u);
                };
                flat(term);
                for (Id fc : fac) {
                    if ((fc == X || fc == Y) && var == NIL) var = fc;
                    else if (!t[fc].hasX && !hasVarY(fc))
                        coeff = mul(coeff, fc);
                    else return false;
                }
            } else if (t[term].op == Op::Div &&
                       (t[term].a == X || t[term].a == Y) &&
                       !t[t[term].b].hasX && !hasVarY(t[term].b)) {
                var = t[term].a;
                coeff = dv(coeff, t[term].b);
            } else return false;
            if (var == X) p = add(p, coeff);
            else if (var == Y) q = add(q, coeff);
            else return false;
        }
        p = leanTree(simplifyTree(p));
        q = leanTree(simplifyTree(q));
        r = leanTree(simplifyTree(r));
        return true;
    };
    Id a, b, e, c, d, ff;
    if (!affine(num, a, b, e) || !affine(den, c, d, ff))
        return NIL;
    if (sgn < 0) { a = ng(a); b = ng(b); e = ng(e); }
    if (structZero(e) && structZero(ff)) return NIL;  // homogeneous1
    const Id det = leanTree(simplifyTree(sub(mul(a, d), mul(b, c))));
    if (structZero(det) || boundVal(det) == 0.0) {
        // Round 996 (heavy pass, ODE resumed): parallel lines,
        // det = 0. The header above left this case to
        // affineArg1, but its h = r + G(v) spelling refuses
        // some of these shapes ((x+y+4)/(2*x+2*y-1) among
        // them: 6 of the 1,154 nonlinear refusals left after
        // round 995 are affine-fractional with det = 0, 5
        // numeric and 1 parametric). With r = a/b (or c/d when
        // b = 0) and v = y + r*x, det = 0 makes the numerator
        // b*v + e and the denominator d*v + ff, so
        // v' = r + (b*v + e)/(d*v + ff)
        //    = ((r*d + b)*v + (r*ff + e))/(d*v + ff),
        // an autonomous linear-fractional equation in v whose
        // Phi is linear + log (Lambert W) or quadratic; the
        // combined-fraction spelling is handed to separable1
        // directly, then y = v - r*x. Conditions separable1
        // states on its y (which is v here) are rewritten on
        // v = y + r*x, and the original denominator is stated
        // nonzero. Acceptance only after residual verification
        // of the full solution against f (verifyDsolve1), so a
        // wrong r (symbolic det that is not identically zero
        // under the printed conditions) can never print.
        // Domain/branch: where f and the printed form are
        // defined and the printed conditions hold; equilibria
        // and sign branches of the Phi inversion are outside
        // the printed form, as in separable1.
        const bool bZero = structZero(b) || boundVal(b) == 0.0;
        const bool dZero = structZero(d) || boundVal(d) == 0.0;
        if (bZero && dZero) return NIL;  // y' a function of x only
        const Id divisor = bZero ? d : b;
        const Id r = leanTree(simplifyTree(
            dv(bZero ? c : a, divisor)));
        const Id P = leanTree(simplifyTree(add(mul(r, d), b)));
        const Id Q = leanTree(simplifyTree(add(mul(r, ff), e)));
        // Analytic candidates first. separable1/invertPhi only
        // tries the s = P*v + Q > 0 principal-W branch of
        // Phi = alpha*v + beta*ln|s|; when that branch's real
        // domain misses the verification grid (the
        // (-x-3*y+3)/(x+3*y-4) shape, where the W argument is
        // below -1/e at every grid point under the generic C1
        // bindings) the correct s < 0 branch is never tried.
        // Here both signs and both real W branches are built
        // and each is residual-verified; the first that passes
        // is printed with its branch conditions. The P = 0
        // (quadratic Phi), d = 0 (linear v) and beta = 0
        // (linear Phi) degenerations are closed directly.
        {
            const Id v0 = hasIC
                ? leanTree(simplifyTree(add(y0, mul(r, x0))))
                : NIL;
            auto trySol = [&](Id sol,
                              std::vector<std::pair<int, Id>> extra)
                -> Id {
                sol = leanTree(simplifyTree(sol));
                if (hasVarY(sol) || scanOp(sol, Op::Int))
                    return NIL;
                const std::size_t condMark = conds.size();
                addCond(0, den);
                if (!std::isfinite(boundVal(divisor)))
                    addCond(0, divisor);
                for (const auto& [kind, expr] : extra)
                    addCond(kind, expr);
                bool ok = verifyDsolve1(f, sol);
                if (ok && hasIC &&
                    t[x0].op == Op::Const &&
                    t[y0].op == Op::Const) {
                    const long double at0 = evalAtL(sol, t[x0].v);
                    ok = std::isfinite(at0) &&
                         std::fabs(at0 - t[y0].v) <=
                             1e-6L * std::max(
                                 1.0L, std::fabs(t[y0].v));
                }
                if (envFlagOn("CALC_DSOLVE_PROFILE"))
                    std::fprintf(stderr,
                                 "dsolve1 parallel996 analytic "
                                 "ok=%d\n",
                                 ok ? 1 : 0);
                if (ok) return sol;
                conds.resize(condMark);
                return NIL;
            };
            auto symCond = [&](Id expr) {
                return std::isfinite(boundVal(expr))
                    ? std::vector<std::pair<int, Id>>{}
                    : std::vector<std::pair<int, Id>>{{0, expr}};
            };
            const bool pZero = structZero(P) || boundVal(P) == 0.0;
            if (pZero && !dZero) {
                // d*v^2/2 + ff*v = Q*x + C1.
                const Id C1 = hasIC
                    ? sub(add(dv(mul(d, ipw(v0, 2)), cst(2)),
                              mul(ff, v0)),
                          mul(Q, x0))
                    : param("C1");
                const Id disc = add(
                    ipw(ff, 2),
                    mul(mul(cst(2), d), add(mul(Q, X), C1)));
                for (int sgn = 1; sgn >= -1; sgn -= 2) {
                    const Id v = dv(
                        add(ng(ff),
                            mul(cst(sgn), mk(Op::Sqrt, disc))),
                        d);
                    std::vector<std::pair<int, Id>> extra{
                        {1, disc}};
                    const auto sc = symCond(d);
                    extra.insert(extra.end(), sc.begin(), sc.end());
                    const Id sol =
                        trySol(sub(v, mul(r, X)), extra);
                    if (sol != NIL) return sol;
                }
            } else if (!pZero && dZero) {
                // v' = (P*v + Q)/ff: linear in v.
                const Id C1 = hasIC
                    ? mul(add(v0, dv(Q, P)),
                          mk(Op::Exp,
                             ng(dv(mul(P, x0), ff))))
                    : param("C1");
                const Id v = sub(
                    mul(C1, mk(Op::Exp, dv(mul(P, X), ff))),
                    dv(Q, P));
                std::vector<std::pair<int, Id>> extra;
                for (Id expr : {P, ff}) {
                    const auto sc = symCond(expr);
                    extra.insert(extra.end(), sc.begin(), sc.end());
                }
                const Id sol = trySol(sub(v, mul(r, X)), extra);
                if (sol != NIL) return sol;
            } else if (!pZero && !dZero) {
                const Id alpha = leanTree(simplifyTree(dv(d, P)));
                const Id beta = leanTree(simplifyTree(
                    dv(sub(mul(ff, P), mul(d, Q)), ipw(P, 2))));
                if (structZero(beta) || boundVal(beta) == 0.0) {
                    const Id C1 = hasIC
                        ? sub(mul(alpha, v0), x0)
                        : param("C1");
                    const Id v = dv(add(X, C1), alpha);
                    std::vector<std::pair<int, Id>> extra;
                    for (Id expr : {P, alpha}) {
                        const auto sc = symCond(expr);
                        extra.insert(extra.end(), sc.begin(),
                                     sc.end());
                    }
                    const Id sol =
                        trySol(sub(v, mul(r, X)), extra);
                    if (sol != NIL) return sol;
                } else {
                    // k*s + ln|s| = T, s = P*v + Q,
                    // k = alpha/(beta*P),
                    // T = (x + C1)/beta + alpha*Q/(beta*P);
                    // s = W(sigma*k*e^T)/k, sigma = +1 for
                    // s > 0 and -1 for s < 0.
                    const Id C1 = hasIC
                        ? sub(add(mul(alpha, v0),
                                  mul(beta,
                                      mk(Op::Ln,
                                         mk(Op::Abs,
                                            add(mul(P, v0), Q))))),
                              x0)
                        : param("C1");
                    const Id k = dv(alpha, mul(beta, P));
                    const Id T = add(
                        dv(add(X, C1), beta),
                        dv(mul(alpha, Q), mul(beta, P)));
                    const Id wBase = mul(k, mk(Op::Exp, T));
                    const Op wops[2] = {Op::LambertW,
                                        Op::LambertWm1};
                    for (int wi = 0; wi < 2; ++wi) {
                        for (int sigma = 1; sigma >= -1;
                             sigma -= 2) {
                            const Id warg =
                                sigma > 0 ? wBase : ng(wBase);
                            const Id s = dv(mk(wops[wi], warg), k);
                            const Id v = dv(sub(s, Q), P);
                            std::vector<std::pair<int, Id>> extra{
                                {1, add(warg,
                                        cst(std::exp(-1.0L)))},
                                {2, sigma > 0 ? s : ng(s)}};
                            if (wi == 1)
                                extra.push_back({2, ng(warg)});
                            for (Id expr : {P, beta, k}) {
                                const auto sc = symCond(expr);
                                extra.insert(extra.end(),
                                             sc.begin(), sc.end());
                            }
                            const Id sol = trySol(
                                sub(v, mul(r, X)), extra);
                            if (sol != NIL) return sol;
                        }
                    }
                }
            }
        }
        const Id hCombined = dv(add(mul(P, Y), Q),
                                add(mul(d, Y), ff));
        const Id hSplit = add(r, dv(add(mul(b, Y), e),
                                    add(mul(d, Y), ff)));
        const Id cands[3] = {leanTree(simplifyTree(hCombined)),
                             hCombined,
                             leanTree(simplifyTree(hSplit))};
        for (int ci = 0; ci < 3; ++ci) {
            const Id h = cands[ci];
            if (!hasVarY(h)) continue;
            bool dup = false;
            for (int cj = 0; cj < ci; ++cj)
                if (cands[cj] == h) dup = true;
            if (dup) continue;
            const std::size_t condMark = conds.size();
            const Id v0 = hasIC
                ? leanTree(simplifyTree(add(y0, mul(r, x0))))
                : y0;
            const Id v = separable1(h, hasIC, x0, v0);
            if (v == NIL || hasVarY(v) || scanOp(v, Op::Int)) {
                conds.resize(condMark);
                continue;
            }
            for (std::size_t i = condMark; i < conds.size(); ++i) {
                conds[i].e =
                    substVar(conds[i].e, 1, add(Y, mul(r, X)));
                if (conds[i].kind == 3) {
                    conds[i].lo = substVar(conds[i].lo, 1,
                                           add(Y, mul(r, X)));
                    conds[i].hi = substVar(conds[i].hi, 1,
                                           add(Y, mul(r, X)));
                }
            }
            addCond(0, den);
            if (!std::isfinite(boundVal(divisor)))
                addCond(0, divisor);
            const Id sol = leanTree(simplifyTree(sub(v, mul(r, X))));
            bool ok = !hasVarY(sol) && !scanOp(sol, Op::Int) &&
                      verifyDsolve1(f, sol);
            if (ok && hasIC &&
                t[x0].op == Op::Const && t[y0].op == Op::Const) {
                const long double at0 = evalAtL(sol, t[x0].v);
                ok = std::isfinite(at0) &&
                     std::fabs(at0 - t[y0].v) <=
                         1e-6L * std::max(1.0L, std::fabs(t[y0].v));
            }
            if (envFlagOn("CALC_DSOLVE_PROFILE"))
                std::fprintf(stderr,
                             "dsolve1 parallel996 cand=%d ok=%d\n",
                             ci, ok ? 1 : 0);
            if (ok) return sol;
            conds.resize(condMark);
        }
        return NIL;
    }
    const Id xs = leanTree(simplifyTree(
        dv(sub(mul(b, ff), mul(d, e)), det)));
    const Id ys = leanTree(simplifyTree(
        dv(sub(mul(c, e), mul(a, ff)), det)));
    const Id g = dv(add(mul(a, X), mul(b, Y)),
                    add(mul(c, X), mul(d, Y)));
    Id X0 = x0, Y0 = y0;
    if (hasIC) {
        X0 = leanTree(simplifyTree(sub(x0, xs)));
        Y0 = leanTree(simplifyTree(sub(y0, ys)));
        if (structZero(X0) || boundVal(X0) == 0.0) return NIL;
    }
    const std::size_t condMark = conds.size();
    const Id Ysol = homogeneous1(g, hasIC, X0, Y0);
    if (Ysol == NIL || hasVarY(Ysol) || scanOp(Ysol, Op::Int)) {
        conds.resize(condMark);
        return NIL;
    }
    // Inner conditions name (X, Y); rewrite on the shift.
    for (std::size_t i = condMark; i < conds.size(); ++i) {
        conds[i].e = substVar(substVar(conds[i].e, 0, sub(X, xs)),
                              1, sub(Y, ys));
        if (conds[i].kind == 3) {
            conds[i].lo = substVar(substVar(conds[i].lo, 0, sub(X, xs)),
                                   1, sub(Y, ys));
            conds[i].hi = substVar(substVar(conds[i].hi, 0, sub(X, xs)),
                                   1, sub(Y, ys));
        }
    }
    addCond(0, den);
    const Id sol = leanTree(simplifyTree(
        add(substVar(Ysol, 0, sub(X, xs)), ys)));
    if (hasIC) {
        // Free C1..C4 or a missed numeric IC: refuse (the
        // monomialGauge1 pattern).
        bool freeC = false;
        std::unordered_map<Id, char> seenC;
        std::vector<Id> st{sol};
        while (!st.empty() && !freeC) {
            const Id i = st.back(); st.pop_back();
            if (!seenC.emplace(i, 1).second) continue;
            const Node nd = t[i];
            if (nd.op == Op::Param && nd.n >= 0 &&
                static_cast<std::size_t>(nd.n) < paramNames.size()) {
                const std::string& nm =
                    paramNames[static_cast<std::size_t>(nd.n)];
                if (nm.size() == 2 && nm[0] == 'C' &&
                    nm[1] >= '1' && nm[1] <= '4')
                    freeC = true;
            }
            if (nd.a) st.push_back(nd.a);
            if (nd.b) st.push_back(nd.b);
            if (nd.c) st.push_back(nd.c);
        }
        if (freeC) { conds.resize(condMark); return NIL; }
        if (t[x0].op == Op::Const && t[y0].op == Op::Const) {
            const long double at0 = evalAtL(sol, t[x0].v);
            if (!std::isfinite(at0) ||
                std::fabs(at0 - t[y0].v) >
                    1e-6L * std::max(1.0L, std::fabs(t[y0].v))) {
                conds.resize(condMark);
                return NIL;
            }
        }
    }
    std::unordered_map<Id, char> seen;
    if (hasVarY(sol) || scanOp(sol, Op::Int) ||
        hasNonFiniteConst(sol, seen) || !verifyDsolve1(f, sol)) {
        conds.resize(condMark);
        return NIL;
    }
    return sol;
}
// Round 629 (heavy pass, item 4 part 64): implicit first-order
// interface, degree 1 in y'. The Abbasi nonlinear pool that never
// became y' = f(x,y) (~3,051 cases outside the r571 explicit
// cache) is largely affine in y' as written (y^3*y' = (1+y^4)*cos x
// and friends): the engine already solves the isolated form, the
// door was missing. F(x,y,z), z = y', must split as
// A(x,y)*z + B(x,y) with A not identically zero; z inside a
// function, a power != 1, a product of two z-bearing factors or a
// denominator refuses. y' = -B/A goes through the whole dsolve1
// dispatch; acceptance needs residual verification against the
// explicit form (inside dsolve1) and against F itself here, so a
// splitting mistake can never print a wrong solution.
// Domain/branch: wherever A(x,y) != 0 (stated as a condition, in
// (x,y) as the shifted-homogeneous denominator already prints), F
// and the printed form are defined and the printed conditions
// hold; branches lost where A = 0 (singular solutions of the
// implicit form) are not in the printed form, as with every
// division in the dsolve1 dispatch.
//
// Round 630 (item 4 part 65): degree 2 in y', the second half of
// the implicit pool (986 Abbasi cases). F splits as
// A(x,y)*z^2 + B(x,y)*z + C(x,y); each explicit branch
// z = (-B +- sqrt(B^2-4AC))/(2A) goes through the whole dsolve1
// dispatch and acceptance needs residual verification against
// the branch form and against F itself. The printed form is one
// branch family (the +sqrt branch first, the -sqrt branch when
// only it closes; dsolveimp(F,1) / dsolveimp(F,2) select a branch
// explicitly), the same principal-branch convention as
// Bernoulli/separable sign branches, with A != 0 and
// discriminant >= 0 stated as conditions. Clairaut
// y = x*z + g(z) is recognised before the branches (its branches
// carry sqrt(x^2+y)-style terms dsolve1 refuses): the general
// solution y = C1*x + g(C1) is residual-verified against F; the
// singular envelope is not in the printed form. Lagrange
// y = x*phi(z) + psi(z) with phi != z stays refused (parametric
// family, not an explicit y(x)).
inline Id Engine::dsolveImp1(Id F, int branch) {
    if (!scanOp(F, Op::VarZ)) return NIL;
    // Residual check F(x, sol, sol') = 0 on the verifyDsolve1 grid
    // pattern: one fully passing generic binding proves the
    // identity on an open set; non-finite points are skipped, at
    // least 3 finite points must pass in one binding set.
    auto verifyImp = [&](Id sol) -> bool {
        if (sol == NIL || scanOp(sol, Op::Int) || hasVarY(sol) ||
            scanOp(sol, Op::VarZ))
            return false;
        const Id dsol = diff(sol);
        const Id res = substVar(substVar(F, 1, sol), 2, dsol);
        std::vector<std::size_t> unbound;
        for (std::size_t i = 0; i < paramVals.size(); ++i)
            if (std::isnan(static_cast<double>(paramVals[i])))
                unbound.push_back(i);
        static const long double sets[][8] = {
            {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
            {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L, 1.07L, 0.37L},
            {0.71L, 0.23L, 2.11L, 1.43L, 0.53L, 1.71L, 0.89L, 2.29L},
            {-2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
            {1.37L, -0.59L, 0.71L, 2.03L, 1.19L, 0.67L, 1.61L, 0.43L},
            {4.13L, 2.71L, 1.03L, 0.31L, 2.23L, 1.79L, 0.57L, 1.23L},
        };
        static const long double pts[] = {0.3L, 0.7L, 1.1L, 1.7L,
                                          2.63L, -0.43L, 0.13L, 3.1L};
        const int nSets = unbound.empty() ? 1 : 6;
        for (int s = 0; s < nSets; ++s) {
            for (std::size_t k = 0; k < unbound.size(); ++k)
                paramVals[unbound[k]] =
                    sets[s][k % 8] *
                    (1.0L + 0.17L * static_cast<long double>(k / 8));
            int good = 0;
            bool bad = false;
            for (long double x : pts) {
                const long double rv = evalAtL(res, x);
                const long double sv = evalAtL(sol, x);
                const long double dv = evalAtL(dsol, x);
                if (!std::isfinite(rv) || !std::isfinite(sv) ||
                    !std::isfinite(dv))
                    continue;
                const long double scale =
                    std::max({1.0L, std::fabs(sv), std::fabs(dv)});
                if (std::fabs(rv) > 1e-6L * scale) {
                    bad = true;
                    break;
                }
                ++good;
            }
            for (std::size_t k : unbound)
                paramVals[k] =
                    std::numeric_limits<long double>::quiet_NaN();
            if (!bad && good >= 3) return true;
        }
        return false;
    };
    // Clairaut y = x*z + g(z): F - y + x*z = -g(z) must be free of
    // x and y (parameters allowed). General solution
    // y = C1*x + g(C1); singular envelope not printed.
    if (branch != 2) {
        const std::size_t condMark = conds.size();
        const Id R = leanTree(simplifyTree(
            add(sub(F, Y), mul(X, Z))));
        if (!t[R].hasX && !hasVarY(R) && !scanOp(R, Op::Int)) {
            const Id C1 = param("C1");
            const Id sol = leanTree(simplifyTree(
                sub(mul(C1, X), substVar(R, 2, C1))));
            if (verifyImp(sol)) return sol;
            conds.resize(condMark);
        }
    }
    // Quadratic split in z, recursive; depth-guarded.
    // F = A*z^2 + B*z + C with A, B, C z-free.
    std::function<bool(Id, int, Id&, Id&, Id&)> split =
        [&](Id i, int depth, Id& A, Id& B, Id& C) -> bool {
        if (depth > 200) return false;
        if (!scanOp(i, Op::VarZ)) { A = cst(0); B = cst(0); C = i; return true; }
        const Node nd = t[i];
        if (nd.op == Op::VarZ) { A = cst(0); B = cst(1); C = cst(0); return true; }
        if (nd.op == Op::Neg) {
            if (!split(nd.a, depth + 1, A, B, C)) return false;
            A = ng(A); B = ng(B); C = ng(C); return true;
        }
        if (nd.op == Op::Add || nd.op == Op::Sub) {
            Id A1, B1, C1, A2, B2, C2;
            if (!split(nd.a, depth + 1, A1, B1, C1) ||
                !split(nd.b, depth + 1, A2, B2, C2)) return false;
            if (nd.op == Op::Add) {
                A = add(A1, A2); B = add(B1, B2); C = add(C1, C2);
            } else {
                A = sub(A1, A2); B = sub(B1, B2); C = sub(C1, C2);
            }
            return true;
        }
        if (nd.op == Op::Mul) {
            Id A1, B1, C1, A2, B2, C2;
            if (!split(nd.a, depth + 1, A1, B1, C1) ||
                !split(nd.b, depth + 1, A2, B2, C2)) return false;
            const bool za = scanOp(nd.a, Op::VarZ);
            const bool zb = scanOp(nd.b, Op::VarZ);
            if (!za || !zb) {  // z-free factor scales the split
                const Id k = za ? nd.b : nd.a;
                if (za) { A = mul(k, A1); B = mul(k, B1); C = mul(k, C1); }
                else { A = mul(k, A2); B = mul(k, B2); C = mul(k, C2); }
                return true;
            }
            // Product of two affine factors; degree > 2 refuses.
            if (!isC(A1, 0) || !isC(A2, 0)) return false;
            A = mul(B1, B2);
            B = add(mul(B1, C2), mul(C1, B2));
            C = mul(C1, C2);
            return true;
        }
        if (nd.op == Op::Div) {
            if (scanOp(nd.b, Op::VarZ)) return false;
            Id A1, B1, C1;
            if (!split(nd.a, depth + 1, A1, B1, C1)) return false;
            A = dv(A1, nd.b); B = dv(B1, nd.b); C = dv(C1, nd.b);
            return true;
        }
        if (nd.op == Op::PowI && nd.n == 1)
            return split(nd.a, depth + 1, A, B, C);
        if (nd.op == Op::PowI && nd.n == 2) {
            Id A1, B1, C1;
            if (!split(nd.a, depth + 1, A1, B1, C1)) return false;
            if (!isC(A1, 0)) return false;  // degree 4 in z
            A = mul(B1, B1);
            B = mul(mul(cst(2), B1), C1);
            C = mul(C1, C1);
            return true;
        }
        return false;  // z inside a function/power: not quadratic
    };
    Id A, B, C;
    if (!split(F, 0, A, B, C)) {
        // Round 631 (item 4 part 66): implicit branches beyond the
        // quadratic split -- the remaining implicit pool (441 Abbasi
        // cases: degree >= 3 in z, or z inside a function). One
        // branch family is printed, the same convention as the
        // +-sqrt branches above; other branches (including z = 0
        // when a factor z is divided out, and the non-principal
        // roots of an even binomial) are not in the printed form.
        // Families, in order: product/quotient/power as written
        // (each z-bearing factor recurses), a factor z divided out
        // of a polynomial in z, a binomial A*z^n + C = 0 (n >= 3,
        // principal real root), a single invertible term
        // A*h(z) + C = 0 (h = ln/exp/sin/cos/tan/asin/acos/atan/
        // sqrt/cbrt/z^n/z^e, principal inverse), and a guessed
        // explicit root branch z = r(x,y) (r in a small list:
        // +-x, +-y, +-2x, ..., constants last) whose identity
        // F(x,y,r) = 0 is checked numerically before dsolve1(r).
        // Every acceptance is residual-verified against the
        // explicit branch and against F itself, so a wrong branch
        // guess can never print. Lagrange y = x*phi(z) + psi(z)
        // stays refused (parametric family). The branch selector
        // k = 2 keeps its +-sqrt meaning and refuses here.
        if (branch == 2) return NIL;
        const std::size_t mark0 = conds.size();
        auto tryExplicit = [&](Id f) -> Id {
            if (f == NIL || scanOp(f, Op::VarZ)) return NIL;
            const std::size_t m = conds.size();
            const Id sol = dsolve1(f, false, cst(0), cst(0));
            if (sol == NIL || hasVarY(sol) || scanOp(sol, Op::Int) ||
                !verifyDsolve1(f, sol) || !verifyImp(sol)) {
                conds.resize(m);
                return NIL;
            }
            return sol;
        };
        // Round 632 (item 4 part 67): root-spelling variants for a
        // principal n-th root branch z = u^(1/n), n >= 3. The
        // dsolve1 dispatch is spelling-sensitive: z^3 = y^2/x
        // times out as (y^2/x)^(1/3) but closes at once as
        // cbrt(y^2/x), while a*z^3 = 27*y closes only as the
        // power; z^3 = a*x^4 closes only distributed as
        // cbrt(a)*x^(4/3), and z^4 = 1/(x*y^3) only as
        // x^(-1/4)*y^(-3/4). So try, in order: cbrt(u) for n = 3
        // (exact on the whole line, and faster where both close),
        // the power u^(1/n) for n != 3, the root distributed over
        // the factors of u as written (a PowI factor g^k becomes
        // g^(k/n), other factors take cbrt for n = 3 and
        // factor^(1/n) otherwise), the plain distributed root,
        // nested sqrt/cbrt for n = 4/6, and finally u^(1/3).
        // Domain/branch: principal real root throughout; a
        // distributed spelling is only defined where each
        // power-spelled factor/base is >= 0, stated as extra
        // conditions (cbrt factors need none); acceptance is
        // still residual-verified against F, so a spelling that
        // is wrong on the verification grid can never print.
        auto rootSpellings = [&](Id u, int n)
            -> std::vector<std::pair<Id, std::vector<Id>>> {
            std::vector<std::pair<Id, std::vector<Id>>> out;
            auto push = [&](Id f, std::vector<Id> extra) {
                f = leanTree(simplifyTree(f));
                for (auto& e : out)
                    if (e.first == f) return;
                out.push_back({f, extra});
            };
            if (n == 3) push(mk(Op::Cbrt, u), {});
            else push(pw(u, cst(1.0 / n)), {});
            // Factors of u as written, with exponent +1/-1.
            std::vector<std::pair<Id, int>> fac;
            std::function<void(Id, int, int)> collect =
                [&](Id i, int e, int depth) {
                if (depth > 100) { fac.push_back({i, e}); return; }
                const Node nd = t[i];
                if (nd.op == Op::Mul) {
                    collect(nd.a, e, depth + 1);
                    collect(nd.b, e, depth + 1);
                } else if (nd.op == Op::Div) {
                    collect(nd.a, e, depth + 1);
                    collect(nd.b, -e, depth + 1);
                } else if (nd.op == Op::Neg) {
                    fac.push_back({cst(-1), e});
                    collect(nd.a, e, depth + 1);
                } else {
                    fac.push_back({i, e});
                }
            };
            collect(u, 1, 0);
            // Distributed spellings only for a small u: on a big
            // polynomial u they turn a quick refusal into a
            // multi-second one (measured on the r631 pool).
            std::size_t uSize = 0;
            {
                std::vector<Id> stack{u};
                std::unordered_set<Id> seen;
                while (!stack.empty() && uSize <= 40) {
                    const Id i = stack.back();
                    stack.pop_back();
                    if (!seen.insert(i).second) continue;
                    ++uSize;
                    if (t[i].a != NIL) stack.push_back(t[i].a);
                    if (t[i].b != NIL) stack.push_back(t[i].b);
                }
            }
            if (fac.size() >= 2 && fac.size() <= 5 && uSize <= 40) {
                for (int variant = 0; variant < 2; ++variant) {
                    Id f = cst(1);
                    std::vector<Id> extra;
                    for (auto& [g, e] : fac) {
                        Id term;
                        if (variant == 0 && t[g].op == Op::PowI &&
                            t[g].n != 0) {
                            term = pw(t[g].a,
                                      cst(static_cast<double>(t[g].n) /
                                          n));
                            extra.push_back(t[g].a);
                        } else if (n == 3) {
                            term = mk(Op::Cbrt, g);
                        } else {
                            term = pw(g, cst(1.0 / n));
                            extra.push_back(g);
                        }
                        f = e > 0 ? mul(f, term) : dv(f, term);
                    }
                    push(f, extra);
                }
            }
            if (n == 4) push(mk(Op::Sqrt, mk(Op::Sqrt, u)), {});
            if (n == 6) {
                push(mk(Op::Cbrt, mk(Op::Sqrt, u)), {});
                push(mk(Op::Sqrt, mk(Op::Cbrt, u)), {});
            }
            if (n == 3) push(pw(u, cst(1.0 / 3)), {});
            return out;
        };
        // Product / quotient / power as written.
        {
            const Node nd = t[F];
            std::vector<Id> parts;
            if (nd.op == Op::Mul) {
                if (scanOp(nd.a, Op::VarZ)) parts.push_back(nd.a);
                if (scanOp(nd.b, Op::VarZ)) parts.push_back(nd.b);
            } else if (nd.op == Op::Div && scanOp(nd.a, Op::VarZ)) {
                parts.push_back(nd.a);
            } else if (nd.op == Op::PowI && nd.n > 0 &&
                       scanOp(nd.a, Op::VarZ)) {
                parts.push_back(nd.a);
            } else if (nd.op == Op::Neg && scanOp(nd.a, Op::VarZ)) {
                parts.push_back(nd.a);
            }
            for (Id part : parts) {
                const std::size_t m = conds.size();
                const Id sol = dsolveImp1(part, 0);
                if (sol != NIL && verifyImp(sol)) return sol;
                conds.resize(m);
            }
        }
        // Polynomial in z, coefficients low to high, degree <= 8.
        std::function<bool(Id, int, std::vector<Id>&)> polySplit =
            [&](Id i, int depth, std::vector<Id>& cf) -> bool {
            if (depth > 200) return false;
            if (!scanOp(i, Op::VarZ)) { cf = {i}; return true; }
            const Node nd = t[i];
            if (nd.op == Op::VarZ) { cf = {cst(0), cst(1)}; return true; }
            if (nd.op == Op::Neg) {
                if (!polySplit(nd.a, depth + 1, cf)) return false;
                for (Id& c : cf) c = ng(c);
                return true;
            }
            if (nd.op == Op::Add || nd.op == Op::Sub) {
                std::vector<Id> u, v;
                if (!polySplit(nd.a, depth + 1, u) ||
                    !polySplit(nd.b, depth + 1, v)) return false;
                cf.assign(std::max(u.size(), v.size()), cst(0));
                for (std::size_t k = 0; k < u.size(); ++k) cf[k] = u[k];
                for (std::size_t k = 0; k < v.size(); ++k)
                    cf[k] = nd.op == Op::Add ? add(cf[k], v[k])
                                             : sub(cf[k], v[k]);
                return true;
            }
            if (nd.op == Op::Mul) {
                std::vector<Id> u, v;
                if (!polySplit(nd.a, depth + 1, u) ||
                    !polySplit(nd.b, depth + 1, v)) return false;
                if (u.size() + v.size() - 1 > 9) return false;
                cf.assign(u.size() + v.size() - 1, cst(0));
                for (std::size_t a = 0; a < u.size(); ++a)
                    for (std::size_t b = 0; b < v.size(); ++b)
                        cf[a + b] = add(cf[a + b], mul(u[a], v[b]));
                return true;
            }
            if (nd.op == Op::Div) {
                if (scanOp(nd.b, Op::VarZ)) return false;
                if (!polySplit(nd.a, depth + 1, cf)) return false;
                for (Id& c : cf) c = dv(c, nd.b);
                return true;
            }
            if (nd.op == Op::PowI && nd.n >= 0 && nd.n <= 8) {
                std::vector<Id> u;
                if (!polySplit(nd.a, depth + 1, u)) return false;
                cf = {cst(1)};
                for (int k = 0; k < nd.n; ++k) {
                    if (cf.size() + u.size() - 1 > 9) return false;
                    std::vector<Id> w(cf.size() + u.size() - 1, cst(0));
                    for (std::size_t a = 0; a < cf.size(); ++a)
                        for (std::size_t b = 0; b < u.size(); ++b)
                            w[a + b] = add(w[a + b], mul(cf[a], u[b]));
                    cf = w;
                }
                return true;
            }
            return false;
        };
        std::vector<Id> cf;
        if (polySplit(F, 0, cf)) {
            for (Id& c : cf) c = leanTree(simplifyTree(c));
            while (cf.size() > 1 &&
                   (isC(cf.back(), 0) || boundVal(cf.back()) == 0.0))
                cf.pop_back();
            const int deg = static_cast<int>(cf.size()) - 1;
            if (deg >= 3) {
                // Factor z divided out: recurse on the reduced
                // polynomial (the z = 0 branch is not printed).
                if (isC(cf[0], 0) || boundVal(cf[0]) == 0.0) {
                    Id F2 = cst(0);
                    for (int k = deg; k >= 1; --k)
                        F2 = add(F2, mul(cf[k], ipw(Z, k - 1)));
                    const std::size_t m = conds.size();
                    const Id sol = dsolveImp1(leanTree(simplifyTree(F2)), 0);
                    if (sol != NIL && verifyImp(sol)) return sol;
                    conds.resize(m);
                }
                // Binomial A*z^n + C = 0, principal real root.
                int nz = 0;
                for (Id c : cf)
                    if (!isC(c, 0) && boundVal(c) != 0.0) ++nz;
                if (nz == 2 && !isC(cf[0], 0) && boundVal(cf[0]) != 0.0) {
                    const Id u = leanTree(simplifyTree(
                        dv(ng(cf[0]), cf[deg])));
                    for (auto& [f, extra] : rootSpellings(u, deg)) {
                        const std::size_t m = conds.size();
                        const Id sol = tryExplicit(f);
                        if (sol != NIL) {
                            addCond(0, cf[deg]);
                            if (deg % 2 == 0) addCond(1, u);
                            for (Id e : extra) addCond(1, e);
                            return sol;
                        }
                        conds.resize(m);
                    }
                }
            }
        }
        // Single invertible term A*h(z) + C = 0 or A/h(z) + C = 0.
        {
            std::vector<std::pair<Id, int>> terms;
            std::function<void(Id, int, int)> flatten =
                [&](Id i, int sign, int depth) {
                if (depth > 100) { terms.push_back({i, sign}); return; }
                const Node nd = t[i];
                if (nd.op == Op::Add) {
                    flatten(nd.a, sign, depth + 1);
                    flatten(nd.b, sign, depth + 1);
                } else if (nd.op == Op::Sub) {
                    flatten(nd.a, sign, depth + 1);
                    flatten(nd.b, -sign, depth + 1);
                } else if (nd.op == Op::Neg) {
                    flatten(nd.a, -sign, depth + 1);
                } else {
                    terms.push_back({i, sign});
                }
            };
            flatten(F, 1, 0);
            Id zTerm = NIL;
            int zSign = 1, zCount = 0;
            Id Csum = cst(0);
            for (auto& [term, sign] : terms) {
                if (scanOp(term, Op::VarZ)) {
                    zTerm = term; zSign = sign; ++zCount;
                } else {
                    Csum = sign > 0 ? add(Csum, term) : sub(Csum, term);
                }
            }
            if (zCount == 1) {
                // Factor the z-term as A*h(z) or A/h(z).
                Id Acoef = cst(zSign), h = NIL;
                bool recip = false, ok = true;
                std::function<void(Id, int)> factor =
                    [&](Id i, int depth) {
                    if (!ok || depth > 100) { ok = false; return; }
                    if (!scanOp(i, Op::VarZ)) {
                        Acoef = mul(Acoef, i);
                        return;
                    }
                    const Node nd = t[i];
                    if (nd.op == Op::Mul) {
                        factor(nd.a, depth + 1);
                        factor(nd.b, depth + 1);
                    } else if (nd.op == Op::Div &&
                               !scanOp(nd.b, Op::VarZ)) {
                        factor(nd.a, depth + 1);
                        Acoef = dv(Acoef, nd.b);
                    } else if (nd.op == Op::Div &&
                               !scanOp(nd.a, Op::VarZ) && h == NIL) {
                        Acoef = mul(Acoef, nd.a);
                        h = nd.b;
                        recip = true;
                    } else if (nd.op == Op::Neg) {
                        Acoef = ng(Acoef);
                        factor(nd.a, depth + 1);
                    } else if (h == NIL) {
                        h = i;
                    } else {
                        ok = false;
                    }
                };
                factor(zTerm, 0);
                if (ok && h != NIL) {
                    Acoef = leanTree(simplifyTree(Acoef));
                    Csum = leanTree(simplifyTree(Csum));
                    // h(z) = u, principal inverse below.
                    const Id u = recip
                        ? leanTree(simplifyTree(dv(ng(Acoef), Csum)))
                        : leanTree(simplifyTree(dv(ng(Csum), Acoef)));
                    Id f = NIL;
                    std::vector<std::pair<int, Id>> extra;
                    // Round 632: PowI |n| >= 3 tries every root
                    // spelling (see rootSpellings above).
                    std::vector<std::pair<
                        Id, std::vector<std::pair<int, Id>>>> cands;
                    const Node hd = t[h];
                    auto argZ = [&]() {
                        return hd.a == Z ||
                               (t[hd.a].op == Op::VarZ);
                    };
                    if (hd.op == Op::Ln && argZ()) {
                        f = mk(Op::Exp, u);
                    } else if (hd.op == Op::Exp && argZ()) {
                        f = mk(Op::Ln, u);
                        extra.push_back({2, u});
                    } else if (hd.op == Op::Sin && argZ()) {
                        f = mk(Op::Asin, u);
                        extra.push_back({1, sub(cst(1), u)});
                        extra.push_back({1, add(cst(1), u)});
                    } else if (hd.op == Op::Cos && argZ()) {
                        f = mk(Op::Acos, u);
                        extra.push_back({1, sub(cst(1), u)});
                        extra.push_back({1, add(cst(1), u)});
                    } else if (hd.op == Op::Tan && argZ()) {
                        f = mk(Op::Atan, u);
                    } else if (hd.op == Op::Asin && argZ()) {
                        f = mk(Op::Sin, u);
                    } else if (hd.op == Op::Acos && argZ()) {
                        f = mk(Op::Cos, u);
                    } else if (hd.op == Op::Atan && argZ()) {
                        f = mk(Op::Tan, u);
                    } else if (hd.op == Op::Sqrt && argZ()) {
                        f = ipw(u, 2);
                        extra.push_back({1, u});
                    } else if (hd.op == Op::Cbrt && argZ()) {
                        f = ipw(u, 3);
                    } else if (hd.op == Op::PowI && argZ() && hd.n >= 3) {
                        for (auto& [rf, rex] : rootSpellings(u, hd.n)) {
                            std::vector<std::pair<int, Id>> ex;
                            if (hd.n % 2 == 0) ex.push_back({1, u});
                            for (Id e : rex) ex.push_back({1, e});
                            cands.push_back({rf, ex});
                        }
                    } else if (hd.op == Op::PowI && argZ() && hd.n > 0) {
                        f = pw(u, cst(1.0 / hd.n));
                        if (hd.n % 2 == 0) extra.push_back({1, u});
                    } else if (hd.op == Op::PowI && argZ() && hd.n <= -3) {
                        // A*z^(-k) + C = 0: z^k = -A/C.
                        const int k = -hd.n;
                        const Id w = leanTree(simplifyTree(
                            dv(ng(Acoef), Csum)));
                        for (auto& [rf, rex] : rootSpellings(w, k)) {
                            std::vector<std::pair<int, Id>> ex;
                            if (k % 2 == 0) ex.push_back({1, w});
                            ex.push_back({0, Csum});
                            for (Id e : rex) ex.push_back({1, e});
                            cands.push_back({rf, ex});
                        }
                    } else if (hd.op == Op::PowI && argZ() && hd.n < 0) {
                        // A*z^(-k) + C = 0: z^k = -A/C.
                        const int k = -hd.n;
                        const Id w = leanTree(simplifyTree(
                            dv(ng(Acoef), Csum)));
                        f = pw(w, cst(1.0 / k));
                        if (k % 2 == 0) extra.push_back({1, w});
                        extra.push_back({0, Csum});
                    } else if (hd.op == Op::Pow && argZ() &&
                               t[hd.b].op == Op::Const &&
                               t[hd.b].v != 0.0) {
                        f = pw(u, cst(1.0 / t[hd.b].v));
                        extra.push_back({2, u});
                    }
                    if (f != NIL)
                        cands.push_back(
                            {leanTree(simplifyTree(f)), extra});
                    for (auto& [cf2, cextra] : cands) {
                        const std::size_t m = conds.size();
                        const Id sol = tryExplicit(cf2);
                        if (sol != NIL) {
                            addCond(0, Acoef);
                            if (recip) addCond(0, Csum);
                            for (auto& [kind, e] : cextra)
                                addCond(kind, e);
                            return sol;
                        }
                        conds.resize(m);
                    }
                }
            }
        }
        // Guessed explicit root branch z = r(x,y): numeric identity
        // pre-check F(x,y,r) = 0 on a small grid (parameters bound
        // generically, as in verifyImp); acceptance still needs
        // the full residual verification in tryExplicit.
        {
            std::vector<Id> guesses = {
                X, ng(X), Y, ng(Y),
                mul(cst(2), X), ng(mul(cst(2), X)),
                mul(cst(2), Y), ng(mul(cst(2), Y)),
                dv(X, cst(2)), dv(Y, cst(2)),
                dv(cst(1), X), ng(dv(cst(1), X)),
                dv(cst(1), Y), ng(dv(cst(1), Y)),
                dv(X, Y), dv(Y, X), ng(dv(X, Y)), ng(dv(Y, X)),
                mk(Op::Sqrt, Y), ng(mk(Op::Sqrt, Y)),
                mk(Op::Sqrt, X), ng(mk(Op::Sqrt, X)),
                add(cst(1), X), sub(cst(1), X),
                add(cst(1), Y), sub(cst(1), Y),
                cst(1), cst(-1), cst(2), cst(-2),
                cst(3), cst(-3), cst(0),
                // Round 632: quadratic root branches, last so
                // earlier guesses keep their forms.
                ipw(X, 2), ng(ipw(X, 2)),
                ipw(Y, 2), ng(ipw(Y, 2)),
                mul(X, Y), ng(mul(X, Y)),
            };
            std::vector<std::size_t> unbound;
            for (std::size_t i = 0; i < paramVals.size(); ++i)
                if (std::isnan(static_cast<double>(paramVals[i])))
                    unbound.push_back(i);
            static const long double sets[][8] = {
                {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
                {0.71L, 1.93L, 2.11L, 0.53L, 1.37L, 2.71L, 0.89L, 1.13L},
            };
            static const long double grid[][2] = {
                {0.7L, 1.3L}, {1.7L, 0.4L}, {2.3L, 2.9L}, {0.31L, 2.17L},
            };
            for (Id r : guesses) {
                const Id G = substVar(F, 2, r);
                bool identity = true;
                int good = 0;
                for (int s = 0; s < 2 && identity; ++s) {
                    for (std::size_t k = 0; k < unbound.size(); ++k)
                        paramVals[unbound[k]] =
                            sets[s][k % 8] *
                            (1.0L + 0.17L * static_cast<long double>(k / 8));
                    for (auto& pt : grid) {
                        const Id Gy = substVar(G, 1, cst(
                            static_cast<double>(pt[1])));
                        const long double v = evalAtL(Gy, pt[0]);
                        if (!std::isfinite(v)) continue;
                        const Id Fy = substVar(substVar(F, 2, cst(1.31)),
                                               1, cst(static_cast<double>(pt[1])));
                        const long double ref = evalAtL(Fy, pt[0]);
                        const long double scale = std::isfinite(ref)
                            ? 1.0L + std::fabs(ref) : 1.0L;
                        if (std::fabs(v) > 1e-6L * scale) {
                            identity = false; break;
                        }
                        ++good;
                    }
                    for (std::size_t k : unbound)
                        paramVals[k] = std::numeric_limits<long double>::
                            quiet_NaN();
                }
                if (!identity || good < 4) continue;
                const std::size_t m = conds.size();
                const Id sol = tryExplicit(leanTree(simplifyTree(r)));
                if (sol != NIL) return sol;
                conds.resize(m);
            }
        }
        conds.resize(mark0);
        return NIL;
    }
    const std::size_t condMark = conds.size();
    A = leanTree(simplifyTree(A));
    B = leanTree(simplifyTree(B));
    C = leanTree(simplifyTree(C));
    if (isC(A, 0) || boundVal(A) == 0.0) {
        // Degree 1 (round 629 path, unchanged): y' = -C/B.
        if (isC(B, 0) || boundVal(B) == 0.0) {
            conds.resize(condMark);
            return NIL;
        }
        const Id f = leanTree(simplifyTree(dv(ng(C), B)));
        if (scanOp(f, Op::VarZ)) { conds.resize(condMark); return NIL; }
        const Id sol = dsolve1(f, false, cst(0), cst(0));
        if (sol == NIL || hasVarY(sol) || scanOp(sol, Op::Int)) {
            conds.resize(condMark);
            return NIL;
        }
        // F = B*(z - f) identically by construction of the split,
        // so the explicit residual verification is verification
        // against F itself wherever B != 0, stated below.
        if (!verifyDsolve1(f, sol)) { conds.resize(condMark); return NIL; }
        addCond(0, B);
        return sol;
    }
    // Degree 2: explicit branches through the whole dsolve1
    // dispatch, +sqrt first unless a branch was selected.
    const Id disc = leanTree(simplifyTree(
        sub(mul(B, B), mul(mul(cst(4), A), C))));
    if (scanOp(disc, Op::VarZ)) { conds.resize(condMark); return NIL; }
    const Id sq = leanTree(simplifyTree(mk(Op::Sqrt, disc)));
    const int signs[2] = {1, -1};
    const int first = branch == 2 ? 1 : 0;
    const int last = branch == 0 ? 1 : first;
    for (int s = first; s <= last; ++s) {
        const std::size_t branchMark = conds.size();
        const Id num = signs[s] > 0 ? sub(sq, B) : sub(ng(B), sq);
        const Id f = leanTree(simplifyTree(
            dv(num, mul(cst(2), A))));
        if (scanOp(f, Op::VarZ)) continue;
        const Id sol = dsolve1(f, false, cst(0), cst(0));
        if (sol == NIL || hasVarY(sol) || scanOp(sol, Op::Int) ||
            !verifyDsolve1(f, sol) || !verifyImp(sol)) {
            conds.resize(branchMark);
            continue;
        }
        addCond(0, A);
        addCond(1, disc);
        return sol;
    }
    conds.resize(condMark);
    return NIL;
}
inline Id Engine::dsolve1(Id f, bool hasIC, Id x0, Id y0) {
    // Round 638: optional per-route refusal-cost profile
    // (CALC_DSOLVE_PROFILE=1 prints each route's wall time to
    // stderr, indented by dsolve1 recursion depth).
    static thread_local int profDepth = 0;
    const bool prof = envFlagOn("CALC_DSOLVE_PROFILE");
    // Round 638: arm the arena budget on the outermost dsolve1
    // only (inner dispatches from gauge/inverse share it), and
    // disarm on every exit path.
    struct BudgetGuard {
        Engine& e;
        bool armed;
        ~BudgetGuard() {
            if (armed) {
                e.dsolveArenaCap = 0;
                e.dsolveBudgetHit = false;
                e.dsolveWorkLeft = -1;
            }
        }
    } guard{*this, dsolveArenaCap == 0};
    // Round 638 (rescue): the budget is per top-level route,
    // not per dispatch. A single global cap lost counted
    // successes whose early routes burn arena before a later
    // route solves (exact1mu grows ~1.0M nodes then refuses,
    // expSubst1 then solves; monomialGauge1 successes grow
    // ~0.58M). Resetting at each outermost route bounds every
    // pathological route while preserving those successes;
    // inner dispatches (gauge/inverse) share their route's
    // budget. CALC_DSOLVE_ARENA / CALC_DSOLVE_WORK override.
    std::size_t arenaBudget = kDsolveArenaBudget;
    long long workBudget = kDsolveWorkBudget;
    if (guard.armed) {
        if (const char* env = std::getenv("CALC_DSOLVE_ARENA")) {
            const long long v = std::strtoll(env, nullptr, 10);
            if (v > 0) arenaBudget = static_cast<std::size_t>(v);
        }
        if (const char* env = std::getenv("CALC_DSOLVE_WORK")) {
            const long long v = std::strtoll(env, nullptr, 10);
            if (v > 0) workBudget = v;
        }
        dsolveArenaCap = t.size() + arenaBudget;
        dsolveBudgetHit = false;
        dsolveWorkLeft = workBudget;
    }
    auto route = [&](const char* name, auto&& fn) -> Id {
        if (guard.armed) {
            // monomialGauge1 successes legitimately grow ~0.58M
            // in-route (inner dispatches); other routes cap at
            // the default budget.
            const std::size_t cap =
                std::strcmp(name, "monomialGauge1") == 0
                    ? std::max(arenaBudget, std::size_t{700000})
                    : arenaBudget;
            dsolveArenaCap = t.size() + cap;
            dsolveBudgetHit = false;
            dsolveWorkLeft = workBudget;
        } else if (dsolveBudgetHit) {
            return NIL;  // inner budget spent: refuse
        }
        if (!prof) return fn();
        const auto t0 = std::chrono::steady_clock::now();
        const std::size_t arena0 = t.size();
        ++profDepth;
        const Id r = fn();
        --profDepth;
        std::fprintf(stderr, "dsolve1 route %*s%s %.3f s arena=%zu ok=%d\n",
                     profDepth * 2, "", name,
                     std::chrono::duration<double>(
                         std::chrono::steady_clock::now() - t0).count(),
                     t.size() - arena0, r != NIL ? 1 : 0);
        return r;
    };
    Id A, g;
    if (!splitLinearY(f, A, g)) {
        // Round 571: Bernoulli first (leaner forms), then general
        // separable and homogeneous, each residual-verified.
        Id r = route("bernoulli1", [&] { return bernoulli1(f, hasIC, x0, y0); });
        if (r != NIL) return r;
        r = route("separable1", [&] { return separable1(f, hasIC, x0, y0); });
        if (r != NIL) return r;
        r = route("homogeneous1", [&] { return homogeneous1(f, hasIC, x0, y0); });
        if (r != NIL) return r;
        // Round 573: exact / integrating factor mu(x), mu(y),
        // last so earlier leaner forms stay byte-identical.
        r = route("exact1", [&] { return exact1(f, hasIC, x0, y0); });
        if (r != NIL) return r;
        // Round 575: Riccati with a guessable particular
        // solution, after exact1 for the same reason.
        r = route("riccati1", [&] { return riccati1(f, hasIC, x0, y0); });
        if (r != NIL) return r;
        // Round 577: affine argument F(a*x + b*y + c) via
        // v = y + (a/b)*x, after Riccati for the same reason.
        r = route("affineArg1", [&] { return affineArg1(f, hasIC, x0, y0); });
        if (r != NIL) return r;
        // Round 579: weighted-homogeneous x^(k-1)*F(y/x^k)
        // via v = y/x^k, after affineArg1 for the same reason.
        r = route("weightedHomog1", [&] { return weightedHomog1(f, hasIC, x0, y0); });
        if (r != NIL) return r;
        // Round 581: Riccati without a guessable particular,
        // linearised by y = -u'/(a*u), last for the same reason.
        r = route("riccatiLin1", [&] { return riccatiLin1(f, hasIC, x0, y0); });
        if (r != NIL) return r;
        // Round 583: exact with integrating factor mu(z),
        // z in {x*y, y/x, x+y, x-y}, last for the same reason.
        r = route("exact1mu", [&] { return exact1(f, hasIC, x0, y0, true); });
        if (r != NIL) return r;
        // Round 585: inverse equation dx/dy = 1/f linear /
        // Bernoulli / Riccati in x(y), inverted explicitly,
        // last for the same reason.
        r = route("inverse1", [&] { return inverse1(f, hasIC, x0, y0); });
        if (r != NIL) return r;
        // Round 587: exponential substitution u = exp(y),
        // last for the same reason.
        r = route("expSubst1", [&] { return expSubst1(f, hasIC, x0, y0); });
        if (r != NIL) return r;
        // Round 597: shifted homogeneous linear-fractional,
        // before the gauge so these shapes do not pay its
        // inner dispatches.
        r = route("shiftedHomog1", [&] { return shiftedHomog1(f, hasIC, x0, y0); });
        if (r != NIL) return r;
        // Round 595: monomial gauge v = x^k*y, last for the
        // same reason.
        return route("monomialGauge1", [&] { return monomialGauge1(f, hasIC, x0, y0); });
    }
    if (t[A].hasX) {
        // Round 569: variable-coefficient linear by integrating
        // factor, residual-verified; Bernoulli never reaches here
        // (splitLinearY already matched the linear form).
        const std::size_t condMark = conds.size();
        Id homog, yp;
        if (!linear1Var(A, g, homog, yp)) {
            conds.resize(condMark);
            return NIL;
        }
        Id sol;
        if (!hasIC) {
            sol = leanTree(simplifyTree(add(mul(param("C1"), homog), yp)));
        } else {
            const Id h0 = substAt(homog, x0), yp0 = substAt(yp, x0);
            if (h0 == NIL || yp0 == NIL) {
                conds.resize(condMark);
                return NIL;
            }
            sol = leanTree(simplifyTree(add(
                yp, mul(dv(sub(y0, yp0), h0), homog))));
        }
        if (!verifyDsolve1(f, sol)) {
            conds.resize(condMark);
            return NIL;
        }
        return sol;
    }
    if (boundVal(A) == 0.0) A = cst(0);  // bound A = 0: quadrature form
    if (isC(A, 0)) {
        // Round 615: pure quadrature falls back to antiderClosed
        // (last-resort exp-quadratic/binomial antiderivatives)
        // where antiderParam refused, residual-verified; earlier
        // forms stay byte-identical.
        Id F = antiderParam(g, 0);
        if (F == NIL || scanOp(F, Op::Int)) {
            const std::size_t condMark = conds.size();
            F = antiderClosed(g);
            if (F == NIL || scanOp(F, Op::Int) ||
                !verifyDsolve1(f, add(F, param("C1")))) {
                conds.resize(condMark);
                return NIL;
            }
        }
        if (!hasIC) return simplifyTree(add(F, param("C1")));
        const Id F0 = substAt(F, x0);
        if (F0 == NIL) return NIL;
        return simplifyTree(add(sub(F, F0), y0));
    }
    Id yp = particular1(A, g);
    if (yp == NIL) {
        // Round 569: elementary g outside particular1's formulas
        // (e.g. ln x) through the integrating factor, verified.
        const std::size_t condMark = conds.size();
        yp = particular1General(A, g);
        if (yp == NIL) { conds.resize(condMark); return NIL; }
        Id sol;
        if (!hasIC) {
            sol = simplifyTree(add(mul(param("C1"),
                                       mk(Op::Exp, mul(A, X))), yp));
        } else {
            const Id yp0 = substAt(yp, x0);
            if (yp0 == NIL) { conds.resize(condMark); return NIL; }
            sol = simplifyTree(add(yp, mul(sub(y0, yp0),
                mk(Op::Exp, mul(A, sub(X, x0))))));
        }
        if (!verifyDsolve1(f, sol)) {
            conds.resize(condMark);
            return NIL;
        }
        return sol;
    }
    if (!hasIC)
        return simplifyTree(add(mul(param("C1"), mk(Op::Exp, mul(A, X))), yp));
    const Id yp0 = substAt(yp, x0);
    if (yp0 == NIL) return NIL;
    return simplifyTree(add(yp, mul(sub(y0, yp0),
                                    mk(Op::Exp, mul(A, sub(X, x0))))));
}
inline Id Engine::dsolve2(Id a, Id b, Id g, bool hasIC, Id x0, Id y0, Id dy0) {
    if (t[a].hasX || t[b].hasX || hasVarY(a) || hasVarY(b) || hasVarY(g))
        return NIL;
    const double av = boundVal(a), bv = boundVal(b);
    // Particular solution.
    Id yp = cst(0);
    if (!isC(g, 0)) {
        if (!t[g].hasX) {
            if (bv == 0.0)
                yp = av == 0.0 ? dv(mul(g, ipw(X, 2)), cst(2))
                               : dv(mul(g, X), a);
            else
                yp = dv(g, b);  // condition b != 0 when symbolic
        } else {
            std::vector<Id> c;
            // Round 563: polynomial forcing to degree 12 through
            // the same Cramer path (leaner than variation of
            // parameters); b = 0 with degree > 6 goes to
            // particular2, whose first-order steps close it.
            if (!polyCoefExprUpTo(g, c, 12) ||
                (bv == 0.0 && c.size() > 7)) {
                // Round 563 (item 4 part 1): elementary forcing
                // (exp/trig/hyperbolic/rational/log/root, sums and
                // products) by factorisation / variation of
                // parameters, residual-verified; NIL outside.
                yp = particular2(a, b, g);
                if (yp == NIL) return NIL;
            } else if (bv == 0.0) {
                // u = y': u' + a*u = g, then integrate u_p.
                const Id up = boundVal(a) == 0.0 ? antiderParam(g, 0)
                                                  : particular1(ng(a), g);
                if (up == NIL || scanOp(up, Op::Int)) return NIL;
                yp = antiderParam(up, 0);
                if (yp == NIL || scanOp(yp, Op::Int)) return NIL;
            } else {
                // Undetermined coefficients p_0..p_d by Cramer:
                // b*p_k + a*(k+1)*p_{k+1} + (k+2)(k+1)*p_{k+2} = g_k.
                const int n = static_cast<int>(c.size());
                std::vector<Id> M(static_cast<std::size_t>(n) * n, cst(0));
                for (int k = 0; k < n; ++k) {
                    M[static_cast<std::size_t>(k) * n + k] = b;
                    if (k + 1 < n)
                        M[static_cast<std::size_t>(k) * n + k + 1] =
                            mul(a, cst(k + 1));
                    if (k + 2 < n)
                        M[static_cast<std::size_t>(k) * n + k + 2] =
                            cst((k + 2) * (k + 1));
                }
                yp = cst(0);
                for (int j = 0; j < n; ++j)
                    yp = add(yp, mul(cramerParam(M, c, n, j + 1, false), ipw(X, j)));
            }
        }
        yp = simplifyTree(yp);
    }
    // Homogeneous basis.
    Id phi1, phi2;
    if (std::isfinite(av) && std::isfinite(bv)) {
        const double D = av * av - 4.0 * bv;
        if (D > 0.0) {
            const double sq = std::sqrt(D);
            phi1 = mk(Op::Exp, mul(cst((-av - sq) / 2.0), X));
            phi2 = mk(Op::Exp, mul(cst((-av + sq) / 2.0), X));
        } else if (D == 0.0) {
            phi1 = mk(Op::Exp, mul(cst(-av / 2.0), X));
            phi2 = mul(X, phi1);
        } else {
            const double al = -av / 2.0, be = std::sqrt(-D) / 2.0;
            const Id e = mk(Op::Exp, mul(cst(al), X));
            phi1 = mul(e, mk(Op::Cos, mul(cst(be), X)));
            phi2 = mul(e, mk(Op::Sin, mul(cst(be), X)));
        }
    } else {
        // Symbolic: distinct-root basis. D != 0 is registered
        // explicitly (part 6; at D = 0 the basis collapses to one
        // exponential); D >= 0 for real roots is inferred from
        // the sqrt(D) in the result.
        const Id D = sub(ipw(a, 2), mul(cst(4), b));
        addCond(0, D);
        const Id sq = mk(Op::Sqrt, D);
        const Id r1 = dv(sub(ng(a), sq), cst(2));
        const Id r2 = dv(sub(sq, a), cst(2));
        phi1 = mk(Op::Exp, mul(r1, X));
        phi2 = mk(Op::Exp, mul(r2, X));
    }
    if (!hasIC)
        return simplifyTree(add(add(mul(param("C1"), phi1),
                                    mul(param("C2"), phi2)), yp));
    const Id p10 = substAt(phi1, x0), p20 = substAt(phi2, x0);
    const Id d10 = substAt(diff(phi1), x0), d20 = substAt(diff(phi2), x0);
    const Id yp0 = substAt(yp, x0), dyp0 = substAt(diff(yp), x0);
    if (p10 == NIL || p20 == NIL || d10 == NIL || d20 == NIL ||
        yp0 == NIL || dyp0 == NIL) return NIL;
    const std::vector<Id> M{p10, p20, d10, d20};
    const std::vector<Id> rhs{sub(y0, yp0), sub(dy0, dyp0)};
    const Id C1 = cramerParam(M, rhs, 2, 1, false);
    const Id C2 = cramerParam(M, rhs, 2, 2, false);
    return simplifyTree(add(add(mul(C1, phi1), mul(C2, phi2)), yp));
}


// Round 570 (heavy pass, item 4 part 8): Euler (equidimensional)
// equation a*x^2*y'' + b*x*y' + c*y = g(x), a,b,c numeric, a != 0.
// Extraction opening for the 8,238 unextracted Abbasi cases:
// sections 4.26 + 4.29 (2nd order linear, non-constant
// coefficients; 3,997 cases, none in the 19,838 extracted before)
// classify as 671 Euler-shaped (654 with numeric coefficients),
// the rest mostly general variable-coefficient / reducible /
// not-single. Indicial equation a*r*(r-1) + b*r + c = 0; basis on
// the x > 0 branch (x^r, x^r*ln(x) at a double root,
// x^alpha*{cos,sin}(beta*ln(x)) for a complex pair -- the printed
// ln(x)/non-integer powers carry the x > 0 domain in conditions).
// Particular by variation of parameters with the analytic
// Wronskian, both integrals closed by antiderClosed (power/log/
// trig-of-ln forcing closes; anything else refuses). Acceptance
// only after numeric residual verification of the full general
// solution (C1, C2 and any parameters in g under generic
// bindings) at positive sample points.
inline Id Engine::dsolve2Euler(Id a, Id b, Id c, Id g) {
    if (t[a].hasX || t[b].hasX || t[c].hasX || hasVarY(a) ||
        hasVarY(b) || hasVarY(c) || hasVarY(g) ||
        scanOp(g, Op::Pw) || scanOp(g, Op::Dirac))
        return NIL;
    const double av = boundVal(a), bv = boundVal(b), cv = boundVal(c);
    if (!std::isfinite(av) || !std::isfinite(bv) ||
        !std::isfinite(cv) || av == 0.0)
        return NIL;
    const std::size_t condMark = conds.size();
    const double B = bv - av;              // a r^2 + B r + c = 0
    const double D = B * B - 4.0 * av * cv;
    const Id lnx = mk(Op::Ln, X);
    auto xpow = [&](double r) {
        return r == 0.0 ? cst(1)
               : r == 1.0 ? X
                          : mk(Op::Pow, X, cst(r));
    };
    // Fallback particular for power/log forcing g = sum of
    // coeff * x^q * ln(x)^j (j <= 3, q x-free): ansatz
    // x^q * u(ln x), u polynomial, since
    // L[x^q u] = x^q [a u'' + (2aq+B) u' + char(q) u].
    // Resonance (numeric q equal to an indicial root) raises
    // the degree by the multiplicity; symbolic q divides by
    // char(q), whose non-vanishing is the printed condition.
    // This closes the complex/irrational-root cases where
    // antiderClosed cannot integrate x^p*{cos,sin}(beta ln x).
    auto eulerPower = [&](Id gg) -> Id {
        std::vector<std::pair<Id, int>> terms;
        std::function<bool(Id, int)> split = [&](Id f, int sign) -> bool {
            const Node nd = t[f];
            if (nd.op == Op::Add)
                return split(nd.a, sign) && split(nd.b, sign);
            if (nd.op == Op::Sub)
                return split(nd.a, sign) && split(nd.b, -sign);
            if (nd.op == Op::Neg) return split(nd.a, -sign);
            terms.push_back({f, sign});
            return true;
        };
        if (!split(gg, 1) || terms.empty() || terms.size() > 12)
            return NIL;
        Id total = cst(0);
        for (auto [term, sign] : terms) {
            Id coeff = cst(sign), q = cst(0);
            int j = 0;
            bool ok = true, haveQ = false;
            std::function<void(Id, int)> fac = [&](Id f, int inv) {
                if (!ok) return;
                const Node nd = t[f];
                if (!nd.hasX) {
                    coeff = inv ? dv(coeff, f) : mul(coeff, f);
                    return;
                }
                if (f == X) {
                    q = add(q, cst(inv ? -1 : 1)); haveQ = true; return;
                }
                if (nd.op == Op::Mul) { fac(nd.a, inv); fac(nd.b, inv); return; }
                if (nd.op == Op::Div) { fac(nd.a, inv); fac(nd.b, inv ^ 1); return; }
                if (nd.op == Op::Neg) { coeff = ng(coeff); fac(nd.a, inv); return; }
                if (nd.op == Op::Sqrt && nd.a == X) {
                    q = add(q, cst(inv ? -0.5 : 0.5)); haveQ = true; return;
                }
                if (nd.op == Op::Ln && nd.a == X) {
                    j += inv ? -1 : 1; return;
                }
                if (nd.op == Op::Pow && nd.a == X && !t[nd.b].hasX) {
                    q = inv ? sub(q, nd.b) : add(q, nd.b);
                    haveQ = true; return;
                }
                if (nd.op == Op::PowI && nd.a == X) {
                    q = add(q, cst(inv ? -nd.n : nd.n));
                    haveQ = true; return;
                }
                if (nd.op == Op::PowI && t[nd.a].op == Op::Ln &&
                    t[nd.a].a == X) {
                    j += inv ? -nd.n : nd.n; return;
                }
                ok = false;
            };
            fac(term, 0);
            if (!ok || j < 0 || j > 3) return NIL;
            (void)haveQ;
            const double qv = boundVal(q);
            const Id charq = add(add(mul(cst(av), mul(q, sub(q, cst(1)))),
                                     mul(cst(bv), q)), cst(cv));
            const Id linq = add(mul(cst(2.0 * av), q), cst(B));
            int mult = 0;
            if (std::isfinite(qv)) {
                const double ch = av * qv * (qv - 1.0) + bv * qv + cv;
                if (ch == 0.0)
                    mult = (2.0 * av * qv + B == 0.0) ? 2 : 1;
            }
            const int deg = j + mult;
            std::vector<Id> u(static_cast<std::size_t>(deg) + 3, cst(0));
            if (mult == 0) {
                for (int k = j; k >= 0; --k) {
                    Id rhs = k == j ? coeff : cst(0);
                    rhs = sub(rhs, mul(mul(linq, cst(k + 1)),
                                       u[static_cast<std::size_t>(k) + 1]));
                    rhs = sub(rhs, mul(cst(av * (k + 2) * (k + 1)),
                                       u[static_cast<std::size_t>(k) + 2]));
                    u[static_cast<std::size_t>(k)] = dv(rhs, charq);
                }
            } else if (mult == 1) {
                for (int k = j; k >= 0; --k) {
                    Id rhs = k == j ? coeff : cst(0);
                    rhs = sub(rhs, mul(cst(av * (k + 2) * (k + 1)),
                                       u[static_cast<std::size_t>(k) + 2]));
                    u[static_cast<std::size_t>(k) + 1] =
                        dv(rhs, mul(linq, cst(k + 1)));
                }
            } else {
                for (int k = j; k >= 0; --k) {
                    const Id rhs = k == j ? coeff : cst(0);
                    u[static_cast<std::size_t>(k) + 2] =
                        dv(rhs, cst(av * (k + 2) * (k + 1)));
                }
            }
            Id poly = cst(0);
            for (int k = 0; k <= deg; ++k)
                if (!isC(u[static_cast<std::size_t>(k)], 0))
                    poly = add(poly, mul(u[static_cast<std::size_t>(k)],
                                         k == 0 ? cst(1)
                                         : k == 1 ? lnx
                                                  : ipw(lnx, k)));
            const Id xq = isC(q, 0) ? cst(1)
                          : mk(Op::Pow, X, q);
            total = add(total, mul(xq, poly));
        }
        return simplifyTree(total);
    };
    Id phi1, phi2, yp = cst(0);
    const bool homog = isC(g, 0) || boundVal(g) == 0.0;
    if (D > 0.0) {
        const double sq = std::sqrt(D);
        const double r1 = (-B - sq) / (2.0 * av);
        const double r2 = (-B + sq) / (2.0 * av);
        phi1 = xpow(r1); phi2 = xpow(r2);
        if (!homog) {
            const Id I1 = antiderClosed(mul(xpow(-r1 - 1.0), g));
            const Id I2 = I1 == NIL ? NIL
                          : antiderClosed(mul(xpow(-r2 - 1.0), g));
            if (I2 == NIL) { yp = eulerPower(g); if (yp == NIL) { conds.resize(condMark); return NIL; } } else
            yp = dv(sub(mul(phi2, I2), mul(phi1, I1)),
                    cst(av * (r2 - r1)));
        }
    } else if (D == 0.0) {
        const double r = -B / (2.0 * av);
        phi1 = xpow(r); phi2 = mul(phi1, lnx);
        if (!homog) {
            const Id base = mul(xpow(-r - 1.0), g);
            const Id I1 = antiderClosed(base);
            const Id I2 = I1 == NIL ? NIL
                          : antiderClosed(mul(lnx, base));
            if (I2 == NIL) { yp = eulerPower(g); if (yp == NIL) { conds.resize(condMark); return NIL; } } else
            yp = dv(mul(phi1, sub(mul(lnx, I1), I2)), cst(av));
        }
    } else {
        const double al = -B / (2.0 * av);
        const double be = std::sqrt(-D) / (2.0 * std::fabs(av));
        const Id xa = xpow(al);
        const Id co = mk(Op::Cos, mul(cst(be), lnx));
        const Id si = mk(Op::Sin, mul(cst(be), lnx));
        phi1 = mul(xa, co); phi2 = mul(xa, si);
        if (!homog) {
            const Id base = mul(xpow(-al - 1.0), g);
            const Id I1 = antiderClosed(mul(co, base));
            const Id I2 = I1 == NIL ? NIL
                          : antiderClosed(mul(si, base));
            if (I2 == NIL) { yp = eulerPower(g); if (yp == NIL) { conds.resize(condMark); return NIL; } } else
            yp = dv(sub(mul(phi2, I1), mul(phi1, I2)),
                    cst(av * be));
        }
    }
    Id sol = simplifyTree(add(add(mul(param("C1"), phi1),
                                  mul(param("C2"), phi2)), yp));
    const Id lean = leanTree(sol);
    for (Id cand : {lean, sol}) {
        if (cand == NIL || scanOp(cand, Op::Int) || hasVarY(cand))
            continue;
        const Id d1 = diff(cand), d2 = diff(d1);
        std::vector<std::size_t> unbound;
        for (std::size_t i = 0; i < paramVals.size(); ++i)
            if (std::isnan(static_cast<double>(paramVals[i])))
                unbound.push_back(i);
        static const long double sets[][6] = {
            {1.31L, -0.73L, 2.17L, 0.97L, 1.53L, 0.61L},
            {-0.83L, 1.97L, 0.71L, 2.63L, 0.43L, 1.19L},
            {2.71L, 0.37L, 1.13L, 0.53L, 2.23L, 0.89L},
        };
        bool ok = false;
        for (int s = 0; s < 3 && !ok; ++s) {
            for (std::size_t k = 0; k < unbound.size(); ++k)
                paramVals[unbound[k]] = sets[s][k % 6];
            int good = 0; bool bad = false;
            for (long double x : {0.3L, 0.7L, 1.1L, 1.7L, 2.63L}) {
                const long double gv = evalAtL(g, x);
                const long double y0 = evalAtL(cand, x);
                const long double y1 = evalAtL(d1, x);
                const long double y2 = evalAtL(d2, x);
                if (!std::isfinite(gv) || !std::isfinite(y0) ||
                    !std::isfinite(y1) || !std::isfinite(y2))
                    continue;
                const long double t2 = av * x * x * y2;
                const long double t1 = bv * x * y1;
                const long double t0 = cv * y0;
                const long double resid = t2 + t1 + t0 - gv;
                const long double scale = std::max(
                    {1.0L, std::fabs(gv), std::fabs(t2),
                     std::fabs(t1), std::fabs(t0)});
                if (std::fabs(resid) > 1e-7L * scale) {
                    bad = true; break;
                }
                ++good;
            }
            for (std::size_t k : unbound)
                paramVals[k] =
                    std::numeric_limits<long double>::quiet_NaN();
            ok = !bad && good >= 3;
        }
        if (ok) return cand;
    }
    conds.resize(condMark);
    return NIL;
}

// Round 572 (heavy pass, item 4 part 10): general second-order
// linear interface A(x)*y'' + B(x)*y' + C(x)*y = g(x), the shape
// of Abbasi sections 4.26/4.29 extracted in round 570 (3,997
// cases; 671 Euler closed then, 2,663 general variable
// coefficient and 208 classified missing-y remained). This round
// closes the reducible family C = 0 (161 of the 208 truly have no
// y term; the other 47 carry a y term the round-570 classifier
// folded into g, and they refuse here because g contains y):
// p = y' satisfies the first-order linear p' = -(B/A)*p + g/A,
// solved by linear1Var (integrating factor, parameters allowed),
// then y = C2 + C1*int(homog_p) + int(yp_p), both integrals
// closed by antiderClosed. Domain: an interval where A != 0 and
// the printed conditions (log/abs branches from the integrals)
// hold; C1/C2 arbitrary. Constant-coefficient (A, B, C x-free)
// and Euler (A = a*x^2, B = b*x, C = c numeric) shapes delegate
// to dsolve2 / dsolve2Euler, so one entry point covers every
// family closed so far. Acceptance of the reducible form only
// after numeric residual verification of the full general
// solution (C1, C2 and parameters under generic bindings, sample
// points on both sides of 0 where finite); anything else refuses
// cleanly -- never a silently wrong closed form.
inline Id Engine::dsolve2Var(Id A, Id B, Id C, Id g) {
    if (hasVarY(A) || hasVarY(B) || hasVarY(C) || hasVarY(g) ||
        scanOp(A, Op::Pw) || scanOp(B, Op::Pw) ||
        scanOp(C, Op::Pw) || scanOp(g, Op::Pw) ||
        scanOp(g, Op::Dirac) || isC(A, 0) || boundVal(A) == 0.0)
        return NIL;
    const std::size_t condMark = conds.size();
    auto verify = [&](Id cand) -> bool {
        if (cand == NIL || scanOp(cand, Op::Int) || hasVarY(cand))
            return false;
        const Id d1 = diff(cand), d2 = diff(d1);
        std::vector<std::size_t> unbound;
        for (std::size_t i = 0; i < paramVals.size(); ++i)
            if (std::isnan(static_cast<double>(paramVals[i])))
                unbound.push_back(i);
        static const long double sets[][8] = {
            {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
            {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L, 1.07L, 0.37L},
            {0.71L, 0.23L, 2.11L, 1.43L, 0.53L, 1.71L, 0.89L, 2.29L},
            {-2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
            {1.37L, -0.59L, 0.71L, 2.03L, 1.19L, 0.67L, 1.61L, 0.43L},
            {4.13L, 2.71L, 1.03L, 0.31L, 2.23L, 1.79L, 0.57L, 1.23L},
        };
        static const long double pts[] = {0.3L, 0.7L, 1.1L, 1.7L,
                                          2.63L, -0.43L, 0.13L, 3.1L};
        const int nSets = unbound.empty() ? 1 : 6;
        for (int s = 0; s < nSets; ++s) {
            for (std::size_t k = 0; k < unbound.size(); ++k)
                paramVals[unbound[k]] =
                    sets[s][k % 8] *
                    (1.0L + 0.17L * static_cast<long double>(k / 8));
            int good = 0;
            bool bad = false;
            for (long double x : pts) {
                const long double Av = evalAtL(A, x);
                const long double Bv = evalAtL(B, x);
                const long double Cv = evalAtL(C, x);
                const long double gv = evalAtL(g, x);
                const long double y0 = evalAtL(cand, x);
                const long double y1 = evalAtL(d1, x);
                const long double y2 = evalAtL(d2, x);
                if (!std::isfinite(Av) || !std::isfinite(Bv) ||
                    !std::isfinite(Cv) || !std::isfinite(gv) ||
                    !std::isfinite(y0) || !std::isfinite(y1) ||
                    !std::isfinite(y2) || Av == 0.0L)
                    continue;
                const long double t2 = Av * y2, t1 = Bv * y1,
                                  t0 = Cv * y0;
                const long double resid = t2 + t1 + t0 - gv;
                const long double scale = std::max(
                    {1.0L, std::fabs(gv), std::fabs(t2),
                     std::fabs(t1), std::fabs(t0)});
                if (std::fabs(resid) > 1e-7L * scale) {
                    bad = true;
                    break;
                }
                ++good;
            }
            for (std::size_t k : unbound)
                paramVals[k] =
                    std::numeric_limits<long double>::quiet_NaN();
            if (!bad && good >= 3) return true;
        }
        return false;
    };
    // Fold exp(c*ln|u| + rest) to u^c*exp(rest) before integrating
    // p: antiderClosed refuses exp(-ln(abs(x))) but closes 1/x,
    // and the u^c branch is the one whose integral is the general
    // solution on each side of u = 0 (residual-verified below;
    // non-integer c carries its power domain in conditions).
    std::function<Id(Id)> foldExpLn = [&](Id e) -> Id {
        const Node nd = t[e];
        if (nd.op == Op::Exp) {
            std::vector<std::pair<Id, int>> terms;
            std::function<bool(Id, int)> split =
                [&](Id f, int sign) -> bool {
                if (t[f].op == Op::Add)
                    return split(t[f].a, sign) && split(t[f].b, sign);
                if (t[f].op == Op::Sub)
                    return split(t[f].a, sign) && split(t[f].b, -sign);
                if (t[f].op == Op::Neg) return split(t[f].a, -sign);
                terms.push_back({f, sign});
                return terms.size() <= 8;
            };
            if (split(nd.a, 1)) {
                Id rest = cst(0), prod = cst(1);
                bool folded = false;
                for (auto [term, sign] : terms) {
                    Id coeff = cst(sign), base = NIL;
                    bool ok = true;
                    std::function<void(Id, int)> walk =
                        [&](Id f, int inv) {
                        if (!ok) return;
                        if (!t[f].hasX) {
                            coeff = inv ? dv(coeff, f)
                                        : mul(coeff, f);
                            return;
                        }
                        const Node fn = t[f];
                        if (fn.op == Op::Ln && base == NIL && !inv) {
                            base = t[fn.a].op == Op::Abs
                                       ? t[fn.a].a : fn.a;
                            return;
                        }
                        if (fn.op == Op::Mul) {
                            walk(fn.a, inv); walk(fn.b, inv);
                            return;
                        }
                        if (fn.op == Op::Div) {
                            walk(fn.a, inv); walk(fn.b, inv ^ 1);
                            return;
                        }
                        if (fn.op == Op::Neg) {
                            coeff = ng(coeff); walk(fn.a, inv);
                            return;
                        }
                        ok = false;
                    };
                    walk(term, 0);
                    if (ok && base != NIL) {
                        const double cv = boundVal(coeff);
                        prod = mul(prod,
                                   isC(coeff, 1) ? base
                                   : isC(coeff, -1) ? dv(cst(1), base)
                                   : std::isfinite(cv) &&
                                             cv == std::floor(cv) &&
                                             std::fabs(cv) <= 12.0
                                       ? ipw(base, static_cast<int>(cv))
                                       : pw(base, coeff));
                        folded = true;
                    } else {
                        rest = sign > 0 ? add(rest, term)
                                        : sub(rest, term);
                    }
                }
                if (folded)
                    return isC(rest, 0)
                               ? prod
                               : mul(prod, mk(Op::Exp, rest));
            }
            return e;
        }
        switch (nd.op) {
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
            case Op::Pow:
                return mk(nd.op, foldExpLn(nd.a), foldExpLn(nd.b));
            case Op::PowI: return ipw(foldExpLn(nd.a), nd.n);
            case Op::Neg: case Op::Sin: case Op::Cos: case Op::Tan:
            case Op::Ln: case Op::Sqrt: case Op::Abs: case Op::Atan:
            case Op::Sinh: case Op::Cosh: case Op::Tanh:
            case Op::Asin: case Op::Acos: case Op::Erf:
            case Op::Cbrt:
                return mk(nd.op, foldExpLn(nd.a));
            default: return e;
        }
    };
    auto antiderTry = [&](Id f) -> Id {
        const std::size_t mark = conds.size();
        Id r = antiderClosed(foldExpLn(f));
        if (r == NIL) {
            conds.resize(mark);
            r = antiderClosed(f);
        }
        return r;
    };
    if (isC(C, 0) || boundVal(C) == 0.0) {
        Id homogP, ypP;
        if (linear1Var(simplifyTree(dv(ng(B), A)),
                       simplifyTree(dv(g, A)), homogP, ypP)) {
            const Id I1 = antiderTry(homogP);
            const Id I2 = isC(ypP, 0) ? cst(0) : antiderTry(ypP);
            if (I1 != NIL && I2 != NIL) {
                const Id sol = simplifyTree(add(
                    add(param("C2"), mul(param("C1"), I1)), I2));
                for (Id cand : {leanTree(sol), sol})
                    if (verify(cand)) return cand;
            }
        }
        conds.resize(condMark);
        // Fall through: constant-coefficient / Euler delegation
        // may still close a C = 0 shape the integrals refused.
    }
    if (!t[A].hasX && !t[B].hasX && !t[C].hasX) {
        const Id r = dsolve2(simplifyTree(dv(B, A)),
                             simplifyTree(dv(C, A)),
                             simplifyTree(dv(g, A)),
                             false, cst(0), cst(0), cst(0));
        if (r != NIL) {
            if (hasUnboundParam(A)) addCond(0, A);  // A != 0
            return r;
        }
        conds.resize(condMark);
        return NIL;
    }
    std::vector<Id> ca, cb, cc;
    if (polyCoefExprUpTo(A, ca, 2) && polyCoefExprUpTo(B, cb, 1) &&
        polyCoefExprUpTo(C, cc, 0)) {
        auto coef = [&](const std::vector<Id>& c, std::size_t k) {
            return k < c.size() ? c[k] : cst(0);
        };
        const Id a2 = coef(ca, 2), b1 = coef(cb, 1), c0 = coef(cc, 0);
        const bool euler = !isC(a2, 0) && isC(coef(ca, 0), 0) &&
                           isC(coef(ca, 1), 0) &&
                           isC(coef(cb, 0), 0);
        if (euler) {
            const Id r = dsolve2Euler(a2, b1, c0, g);
            if (r != NIL) return r;
            conds.resize(condMark);
        }
    }
    // Round 574 (heavy pass, item 4 part 12): reduction of order
    // for the general variable-coefficient family. A numeric
    // scan of the 2,663 linvar_other Abbasi cases (sections
    // 4.26/4.29) found ~600 with a simple homogeneous solution
    // y1 in a fixed guess list (x^n, exp(kx), exp(+-x^2/2),
    // sqrt(x), 1/(1+-x), exp(+-x)/x, trig/hyperbolic, ln x,
    // atan x, ...). Each guess is filtered numerically:
    // A*y1'' + B*y1' + C*y1 = 0 at sample points under two
    // generic parameter bindings (distinct values per
    // parameter, so equal-parameter coincidences cannot pass).
    // With E = exp(-int(B/A)) (Wronskian), y2 = y1*int(E/y1^2)
    // and the particular by variation of parameters,
    // yp = y2*int(y1*g/(A*E)) - y1*int(y2*g/(A*E)); every
    // integral must close in antiderClosed (exp/ln folds via
    // antiderTry). Acceptance only after residual verification
    // of the full general solution, as above; domain is an
    // interval where A != 0, y1 != 0 and the printed conditions
    // hold (sqrt/ln guesses carry x > 0 there).
    {
        const Id F = antiderClosed(simplifyTree(dv(B, A)));
        if (F != NIL) {
            const Id E = simplifyTree(foldExpLn(mk(Op::Exp, ng(F))));
            const std::size_t markF = conds.size();
            const Id x2 = ipw(X, 2);
            auto expx = [&](double k) {
                return mk(Op::Exp, mul(cst(k), X));
            };
            const std::vector<Id> guesses = {
                X, expx(1), dv(cst(1), X), expx(-1), expx(2), x2,
                mk(Op::Exp, ng(x2)), mk(Op::Sqrt, X),
                mk(Op::Exp, x2), dv(expx(1), X),
                mk(Op::Exp, mul(cst(0.5), x2)),
                mk(Op::Exp, mul(cst(-0.5), x2)),
                ipw(X, 3), dv(cst(1), add(cst(1), X)), cst(1),
                dv(cst(1), mk(Op::Sqrt, X)), ipw(X, -2),
                dv(expx(-1), X), expx(-2), expx(3),
                dv(cst(1), sub(cst(1), X)), expx(-0.5), ipw(X, 4),
                ipw(X, 5), ipw(X, -3), expx(0.5), expx(-3),
                mk(Op::Sin, X), mk(Op::Cos, X),
                mk(Op::Sin, mul(cst(2), X)),
                mk(Op::Cos, mul(cst(2), X)),
                mk(Op::Ln, X), mul(X, mk(Op::Ln, X)),
                mk(Op::Atan, X), mk(Op::Sinh, X), mk(Op::Cosh, X),
                ipw(X, 6), ipw(X, -4),
                dv(mk(Op::Sin, X), X), dv(mk(Op::Cos, X), X),
            };
            auto homogGuess = [&](Id y1) -> bool {
                const Id d1 = diff(y1), d2 = diff(d1);
                std::vector<std::size_t> unbound;
                for (std::size_t i = 0; i < paramVals.size(); ++i)
                    if (std::isnan(
                            static_cast<double>(paramVals[i])))
                        unbound.push_back(i);
                static const long double sets[][8] = {
                    {2.31L, 0.73L, 1.31L, 0.97L,
                     1.87L, 0.41L, 2.63L, 1.53L},
                    {3.17L, 1.13L, 0.61L, 1.97L,
                     0.83L, 2.41L, 1.07L, 0.37L},
                };
                const int nSets = unbound.empty() ? 1 : 2;
                bool allOk = true;
                for (int s = 0; s < nSets && allOk; ++s) {
                    for (std::size_t k = 0; k < unbound.size(); ++k)
                        paramVals[unbound[k]] =
                            sets[s][k % 8] *
                            (1.0L + 0.17L *
                                        static_cast<long double>(
                                            k / 8));
                    int good = 0;
                    bool bad = false;
                    for (long double x :
                         {0.3L, 0.7L, 1.1L, 1.7L, 2.63L}) {
                        const long double Av = evalAtL(A, x);
                        const long double Bv = evalAtL(B, x);
                        const long double Cv = evalAtL(C, x);
                        const long double y0 = evalAtL(y1, x);
                        const long double y1v = evalAtL(d1, x);
                        const long double y2v = evalAtL(d2, x);
                        if (!std::isfinite(Av) ||
                            !std::isfinite(Bv) ||
                            !std::isfinite(Cv) ||
                            !std::isfinite(y0) ||
                            !std::isfinite(y1v) ||
                            !std::isfinite(y2v))
                            continue;
                        const long double t2 = Av * y2v;
                        const long double t1 = Bv * y1v;
                        const long double t0 = Cv * y0;
                        const long double scale = std::max(
                            {1.0L, std::fabs(t2), std::fabs(t1),
                             std::fabs(t0)});
                        if (std::fabs(t2 + t1 + t0) >
                            1e-7L * scale) {
                            bad = true;
                            break;
                        }
                        ++good;
                    }
                    allOk = !bad && good >= 3;
                }
                for (std::size_t k : unbound)
                    paramVals[k] =
                        std::numeric_limits<long double>::
                            quiet_NaN();
                return allOk;
            };
            // Fold exp(u)*exp(v) -> exp(u+v) and quotients
            // before integrating: E/y1^2 often is such a
            // quotient (exp(-3x^2/2)/exp(-x^2) = exp(-x^2/2),
            // an erf integral antiderClosed closes only in
            // the folded spelling).
            std::function<Id(Id)> combineExp = [&](Id e) -> Id {
                const Node nd = t[e];
                auto expArg = [&](Id f, Id& arg) -> bool {
                    if (t[f].op == Op::Exp) { arg = t[f].a; return true; }
                    return false;
                };
                Id u, v;
                switch (nd.op) {
                    case Op::Add: case Op::Sub: case Op::Mul:
                    case Op::Div: case Op::Pow: {
                        const Id a = combineExp(nd.a);
                        const Id b = combineExp(nd.b);
                        if (nd.op == Op::Mul && expArg(a, u) &&
                            expArg(b, v))
                            return mk(Op::Exp, add(u, v));
                        if (nd.op == Op::Div && expArg(a, u) &&
                            expArg(b, v))
                            return mk(Op::Exp, sub(u, v));
                        if (nd.op == Op::Div && isC(a, 1) &&
                            expArg(b, v))
                            return mk(Op::Exp, ng(v));
                        return mk(nd.op, a, b);
                    }
                    case Op::PowI: {
                        const Id a = combineExp(nd.a);
                        if (expArg(a, u))
                            return mk(Op::Exp,
                                      mul(cst(nd.n), u));
                        return ipw(a, nd.n);
                    }
                    case Op::Neg: case Op::Sin: case Op::Cos:
                    case Op::Tan: case Op::Ln: case Op::Sqrt:
                    case Op::Abs: case Op::Atan: case Op::Sinh:
                    case Op::Cosh: case Op::Tanh: case Op::Asin:
                    case Op::Acos: case Op::Erf: case Op::Cbrt:
                    case Op::Exp:
                        return mk(nd.op, combineExp(nd.a));
                    default: return e;
                }
            };
            auto antiderRed = [&](Id f) -> Id {
                const std::size_t mark = conds.size();
                Id r = antiderTry(combineExp(simplifyTree(f)));
                if (r == NIL) {
                    conds.resize(mark);
                    r = antiderTry(f);
                }
                return r;
            };
            const bool homog = isC(g, 0) || boundVal(g) == 0.0;
            for (Id y1 : guesses) {
                if (!homogGuess(y1)) continue;
                const Id I = antiderRed(dv(E, mul(y1, y1)));
                if (I == NIL) { conds.resize(markF); continue; }
                const Id y2 = simplifyTree(mul(y1, I));
                Id yp = cst(0);
                if (!homog) {
                    const Id AE = mul(A, E);
                    const Id J1 =
                        antiderRed(dv(mul(y2, g), AE));
                    const Id J2 = J1 == NIL ? NIL
                        : antiderRed(dv(mul(y1, g), AE));
                    if (J2 == NIL) {
                        conds.resize(markF);
                        continue;
                    }
                    yp = sub(mul(y2, J2), mul(y1, J1));
                }
                const Id sol = simplifyTree(add(
                    add(mul(param("C1"), y1),
                        mul(param("C2"), y2)), yp));
                for (Id cand : {leanTree(sol), sol})
                    if (verify(cand)) return cand;
                conds.resize(markF);
            }
        }
    }
    // Round 588 (heavy pass, item 4 part 26): extraction/interface
    // -- gauge (depression) transform for the general
    // variable-coefficient family, the 2,073 refusals of the
    // 2,663 linvar_other Abbasi cases left after round 574. With
    // P = B/A, Q = C/A and y = u*exp(-Phi), Phi' = P/2, the
    // equation depresses to u'' + I*u = (g/A)*exp(Phi) with the
    // invariant I = Q - P^2/4 - P'/2; that normal form goes back
    // through this same dispatch (C = 0 reducible, constant
    // coefficient, Euler, reduction of order). A numeric scan of
    // the refusals found 247 homogeneous cases whose invariant
    // already closes there (Bessel-shaped x^2 y'' + x y' +
    // (x^2 - 1/4) y = 0 depresses to u'' + u = 0, y = u/sqrt(x)).
    // B = 0 is skipped (P = 0 is the identity, and the inner
    // call has B = 0, so there is no recursion into this block).
    // Phi must close in antiderClosed; exp(+-Phi) is folded
    // exp(c*ln|u|) -> u^c as above. Acceptance only after
    // residual verification of the full general solution, as
    // above; domain is an interval where A != 0 and the printed
    // conditions (log/abs branches from Phi and the inner solve)
    // hold. Runs only where every earlier path refused, so
    // earlier forms stay byte-identical.
    if (!isC(B, 0) && boundVal(B) != 0.0) {
        conds.resize(condMark);
        const Id P = simplifyTree(dv(B, A));
        const Id Phi = antiderClosed(
            simplifyTree(mul(cst(0.5), P)));
        if (Phi != NIL) {
            const Id I = leanTree(simplifyTree(sub(
                sub(dv(C, A),
                    mul(cst(0.25), mul(P, P))),
                mul(cst(0.5), diff(P)))));
            const Id gauge = simplifyTree(
                foldExpLn(mk(Op::Exp, ng(Phi))));
            const Id rhs = (isC(g, 0) || boundVal(g) == 0.0)
                ? cst(0)
                : leanTree(simplifyTree(mul(
                      dv(g, A),
                      foldExpLn(mk(Op::Exp, Phi)))));
            // u'' + s^2 u = 0 / u'' - s^2 u = 0 with x-free s
            // (parametric invariant, e.g. I = b^2) is built
            // directly: the constant-coefficient delegation
            // spells it with sqrt(-4*b^2) and an impossible
            // real condition, which residual verification
            // rightly rejects, while cos(s*x)/sin(s*x) (resp.
            // exp(+-s*x)) is the general solution for every s.
            std::function<Id(Id)> squareRootOf = [&](Id e) -> Id {
                if (t[e].hasX) return NIL;
                const double ev = boundVal(e);
                if (std::isfinite(ev) && ev > 0)
                    return cst(std::sqrt(ev));
                const Node nd = t[e];
                if (nd.op == Op::PowI && nd.n == 2) return nd.a;
                if (nd.op == Op::Mul) {
                    if (nd.a == nd.b) return nd.a;
                    const double cv = boundVal(nd.a);
                    if (std::isfinite(cv) && cv > 0) {
                        const Id r = squareRootOf(nd.b);
                        if (r != NIL)
                            return mul(cst(std::sqrt(cv)), r);
                    }
                    const double cw = boundVal(nd.b);
                    if (std::isfinite(cw) && cw > 0) {
                        const Id r = squareRootOf(nd.a);
                        if (r != NIL)
                            return mul(cst(std::sqrt(cw)), r);
                    }
                }
                if (nd.op == Op::Div) {
                    const Id ra = squareRootOf(nd.a);
                    const Id rb = squareRootOf(nd.b);
                    if (ra != NIL && rb != NIL) return dv(ra, rb);
                }
                return NIL;
            };
            std::vector<Id> uCands;
            if (isC(rhs, 0)) {
                if (const Id s = squareRootOf(I); s != NIL)
                    uCands.push_back(add(
                        mul(param("C1"), mk(Op::Cos, mul(s, X))),
                        mul(param("C2"), mk(Op::Sin, mul(s, X)))));
                else if (const Id s = squareRootOf(ng(I));
                         s != NIL)
                    uCands.push_back(add(
                        mul(param("C1"),
                            mk(Op::Exp, mul(s, X))),
                        mul(param("C2"),
                            mk(Op::Exp, ng(mul(s, X))))));
            }
            ++ratClearSuppress;  // round 603: see clearing block
            uCands.push_back(dsolve2Var(cst(1), cst(0), I, rhs));
            --ratClearSuppress;
            for (const Id U : uCands) {
                if (U == NIL || hasVarY(U) ||
                    scanOp(U, Op::Int))
                    continue;
                const Id sol0 = mul(gauge, U);
                const Id sol = simplifyTree(sol0);
                for (Id cand :
                     {leanTree(sol0), sol0, leanTree(sol), sol})
                    if (verify(cand)) return cand;
                conds.resize(condMark);
            }
        }
    }
    // Round 590 (heavy pass, item 4 part 28): extraction/interface
    // -- change of independent variable t = phi(x) for the general
    // variable-coefficient family, the 1,840 linvar_other Abbasi
    // refusals left after round 588. With y(x) = Y(phi(x)),
    // y' = phi' Y', y'' = phi'' Y' + phi'^2 Y'', so the equation
    // becomes Y'' + P1 Y' + P0 Y = g/(A phi'^2) with
    // P1 = (A phi'' + B phi')/(A phi'^2), P0 = C/(A phi'^2).
    // For a fixed list of elementary phi (x^2, sqrt(x), exp(+-x),
    // ln x, atan x, 1/x, shifted variants, ...; a numeric scan of
    // the refusals found ~100 whose P1/P0 are x-free for one of
    // them, e.g. x y'' - y' + 36 x^3 y = 0 with t = x^2, and
    // y'' + (5/x^2) y = 0 with t = ln x), P1/P0 constancy is
    // filtered numerically under two generic parameter bindings
    // (distinct values per parameter), the constant-coefficient
    // equation in t is solved by dsolve2 with the forcing
    // rewritten through x = phi^{-1}(t), conditions it registers
    // in t are rewritten in phi(x), and t = phi(x) is substituted
    // back. Acceptance only after residual verification of the
    // full general solution, as above, so a numeric coincidence
    // in the constancy filter can never print a wrong solution.
    // Domain/branch: an interval where A != 0, phi' != 0, phi is
    // invertible with the printed inverse branch (x > 0 for
    // sqrt/ln/power spellings, as their conditions declare), and
    // the printed conditions hold. Runs only where every earlier
    // path refused, so earlier forms stay byte-identical; the
    // inner dsolve2 call cannot recurse into this block.
    {
        conds.resize(condMark);
        const Id lnX = mk(Op::Ln, X);
        struct PhiCand { Id phi, inv; };
        const std::vector<PhiCand> cands = {
            {ipw(X, 2), mk(Op::Sqrt, X)},
            {mk(Op::Sqrt, X), ipw(X, 2)},
            {ipw(X, 3), mk(Op::Cbrt, X)},
            {dv(cst(1), X), dv(cst(1), X)},
            {dv(cst(1), ipw(X, 2)), dv(cst(1), mk(Op::Sqrt, X))},
            {mk(Op::Exp, X), lnX},
            {mk(Op::Exp, ng(X)), ng(lnX)},
            {mk(Op::Exp, mul(cst(2), X)), mul(cst(0.5), lnX)},
            {mk(Op::Exp, mul(cst(-2), X)), mul(cst(-0.5), lnX)},
            {lnX, mk(Op::Exp, X)},
            {mk(Op::Ln, add(cst(1), X)), sub(mk(Op::Exp, X), cst(1))},
            {mk(Op::Ln, sub(X, cst(1))), add(mk(Op::Exp, X), cst(1))},
            {mk(Op::Atan, X), mk(Op::Tan, X)},
            {mk(Op::Tan, X), mk(Op::Atan, X)},
            {mk(Op::Asin, X), mk(Op::Sin, X)},
            {mk(Op::Sinh, X),
             mk(Op::Ln, add(X, mk(Op::Sqrt, add(ipw(X, 2), cst(1)))))},
            {ipw(add(X, cst(1)), 2), sub(mk(Op::Sqrt, X), cst(1))},
            {mk(Op::Sqrt, add(X, cst(1))), sub(ipw(X, 2), cst(1))},
            {dv(cst(1), add(cst(1), X)), sub(dv(cst(1), X), cst(1))},
            {mul(X, mk(Op::Sqrt, X)), pw(X, cst(2.0 / 3.0))},
            {mk(Op::Cbrt, X), ipw(X, 3)},
        };
        auto constRatios = [&](Id phi1, Id phi2) -> bool {
            std::vector<std::size_t> unbound;
            for (std::size_t i = 0; i < paramVals.size(); ++i)
                if (std::isnan(static_cast<double>(paramVals[i])))
                    unbound.push_back(i);
            static const long double sets[][8] = {
                {2.31L, 0.73L, 1.31L, 0.97L,
                 1.87L, 0.41L, 2.63L, 1.53L},
                {3.17L, 1.13L, 0.61L, 1.97L,
                 0.83L, 2.41L, 1.07L, 0.37L},
            };
            const int nSets = unbound.empty() ? 1 : 2;
            bool allOk = true;
            for (int s = 0; s < nSets && allOk; ++s) {
                for (std::size_t k = 0; k < unbound.size(); ++k)
                    paramVals[unbound[k]] =
                        sets[s][k % 8] *
                        (1.0L + 0.17L *
                                    static_cast<long double>(k / 8));
                long double r1ref = 0, r0ref = 0;
                int good = 0;
                bool bad = false;
                for (long double x :
                     {0.13L, 0.3L, 0.7L, 1.1L, 1.7L, 2.63L}) {
                    const long double Av = evalAtL(A, x);
                    const long double Bv = evalAtL(B, x);
                    const long double Cv = evalAtL(C, x);
                    const long double p1 = evalAtL(phi1, x);
                    const long double p2 = evalAtL(phi2, x);
                    if (!std::isfinite(Av) || !std::isfinite(Bv) ||
                        !std::isfinite(Cv) || !std::isfinite(p1) ||
                        !std::isfinite(p2) || Av == 0.0L ||
                        p1 == 0.0L)
                        continue;
                    const long double den = Av * p1 * p1;
                    const long double r1 = (Av * p2 + Bv * p1) / den;
                    const long double r0 = Cv / den;
                    if (!std::isfinite(r1) || !std::isfinite(r0))
                        continue;
                    if (good == 0) {
                        r1ref = r1; r0ref = r0;
                    } else if (std::fabs(r1 - r1ref) >
                                   1e-7L * std::max(1.0L,
                                                    std::fabs(r1ref)) ||
                               std::fabs(r0 - r0ref) >
                                   1e-7L * std::max(1.0L,
                                                    std::fabs(r0ref))) {
                        bad = true;
                        break;
                    }
                    ++good;
                }
                allOk = !bad && good >= 3;
            }
            for (std::size_t k : unbound)
                paramVals[k] =
                    std::numeric_limits<long double>::quiet_NaN();
            return allOk;
        };
        for (const PhiCand& pc : cands) {
            const Id phi1 = diff(pc.phi);
            const Id phi2 = diff(phi1);
            if (!constRatios(phi1, phi2)) continue;
            const Id den = mul(A, mul(phi1, phi1));
            const Id r1e = dv(add(mul(A, phi2), mul(B, phi1)), den);
            const Id r0e = dv(C, den);
            // P1/P0 as x-free expressions: simplify, else read
            // the (constant) ratio off at a sample abscissa.
            auto xFree = [&](Id e) -> Id {
                // Snap a numeric ratio to 0 / a nearby rational
                // (denominator <= 12): the read-off spelling can
                // carry 2e-16 for an exact 0, which would print
                // exp(2e-16/x) factors; residual verification
                // below refuses a wrong snap.
                auto snap = [&](Id v) -> Id {
                    const double bv = boundVal(v);
                    if (!std::isfinite(bv)) return v;
                    if (std::fabs(bv) < 1e-12) return cst(0);
                    for (int den = 1; den <= 12; ++den) {
                        const double num = std::round(bv * den);
                        if (std::fabs(bv - num / den) <=
                            1e-9 * (1.0 + std::fabs(bv)))
                            return dv(cst(num), cst(den));
                    }
                    return v;
                };
                Id s = leanTree(simplifyTree(e));
                if (!t[s].hasX) return snap(s);
                for (double x0 : {1.31, 0.71, 1.97, 0.43}) {
                    Id v = leanTree(simplifyTree(
                        substVar(e, 0, cst(x0))));
                    std::unordered_map<Id, char> seen;
                    if (!t[v].hasX && !hasNonFiniteConst(v, seen))
                        return snap(v);
                }
                return NIL;
            };
            const Id P1 = xFree(r1e), P0 = xFree(r0e);
            if (P1 == NIL || P0 == NIL) continue;
            const bool homog = isC(g, 0) || boundVal(g) == 0.0;
            Id rhs = cst(0);
            if (!homog) {
                rhs = leanTree(simplifyTree(foldExpLn(
                    simplifyTree(substVar(dv(g, den), 0, pc.inv)))));
                if (scanOp(rhs, Op::Int) || hasVarY(rhs)) continue;
            }
            const std::size_t mark = conds.size();
            const Id Y = dsolve2(P1, P0, rhs, false,
                                 cst(0), cst(0), cst(0));
            if (Y == NIL || scanOp(Y, Op::Int) || hasVarY(Y)) {
                conds.resize(mark);
                continue;
            }
            // Conditions dsolve2 registered in t become
            // conditions on phi(x).
            for (std::size_t i = mark; i < conds.size(); ++i) {
                conds[i].e = substVar(conds[i].e, 0, pc.phi);
                if (conds[i].lo)
                    conds[i].lo = substVar(conds[i].lo, 0, pc.phi);
                if (conds[i].hi)
                    conds[i].hi = substVar(conds[i].hi, 0, pc.phi);
            }
            const Id sol0 = substVar(Y, 0, pc.phi);
            const Id sol = simplifyTree(foldExpLn(sol0));
            for (Id cand : {leanTree(sol), sol, leanTree(sol0), sol0})
                if (verify(cand)) return cand;
            conds.resize(mark);
        }
    }
    // Round 592 (heavy pass, item 4 part 30): extraction/interface
    // -- the hypergeometric (Riemann P) family in dsolve2Var:
    // A quadratic, B linear, C x-free, g = 0 (253 of the 1,729
    // linvar_other Abbasi refusals left after round 590; Legendre/
    // Jacobi/Chebyshev/Gegenbauer shapes). With r1, r2 the roots
    // of A and z = (x - r1)/(r2 - r1), the equation is the Gauss
    // hypergeometric equation z(1-z)Y'' + [c - (a+b+1)z]Y' - abY
    // = 0 with c = -(b1*r1 + b0)/(a2*(r2 - r1)), a + b = b1/a2 - 1
    // and ab = c0/a2, solved by the existing real symbolic-
    // parameter 2F1 node (round 499). Three Frobenius bases are
    // tried, each only where its exponent difference is not an
    // integer (otherwise the pair can degenerate to one solution,
    // e.g. Legendre c = 1, and residual verification alone cannot
    // see the missing independence): at z = 0 (c not integer), at
    // z = 1 paired with the z = 0 solution (c - a - b not
    // integer), and at infinity (a - b not integer). Real roots
    // of A and real a, b only: bound discriminants are checked,
    // parametric ones are printed as conditions (discA > 0,
    // disc2 >= 0, sin(pi*e) != 0 for the exponent difference e).
    // Domain/branch: the printed interval for z (between the
    // roots for the z = 0/1 bases, |1/z| <= 1 at infinity), where
    // the real 2F1 node and the real powers are defined.
    // Acceptance only after residual verification of the full
    // general solution. Runs only where every earlier path
    // refused, so earlier forms stay byte-identical.
    if (isC(g, 0) || boundVal(g) == 0.0) {
        std::vector<Id> ha, hb, hc;
        if (polyCoefExprUpTo(A, ha, 2) &&
            polyCoefExprUpTo(B, hb, 1) &&
            polyCoefExprUpTo(C, hc, 0)) {
            auto coef = [&](const std::vector<Id>& c, std::size_t k) {
                return k < c.size() ? c[k] : cst(0);
            };
            const Id a2 = coef(ha, 2), a1 = coef(ha, 1),
                     a0 = coef(ha, 0), b1 = coef(hb, 1),
                     b0 = coef(hb, 0), c0 = coef(hc, 0);
            auto lean = [&](Id e) {
                return leanTree(simplifyTree(e));
            };
            const Id discA = lean(sub(mul(a1, a1),
                                      mul(cst(4), mul(a2, a0))));
            const Id S = lean(sub(dv(b1, a2), cst(1)));
            const Id disc2 = lean(sub(mul(S, S),
                                      mul(cst(4), dv(c0, a2))));
            const double dAv = boundVal(discA),
                         d2v = boundVal(disc2);
            if (!isC(a2, 0) &&
                !(std::isfinite(dAv) && dAv <= 0.0) &&
                !(std::isfinite(d2v) && d2v < 0.0)) {
                const Id sqrtA = lean(mk(Op::Sqrt, discA));
                const Id r1 = lean(dv(sub(ng(a1), sqrtA),
                                      mul(cst(2), a2)));
                const Id Dd = lean(dv(sqrtA, a2));  // r2 - r1
                const Id z = lean(dv(sub(X, r1), Dd));
                const Id ch = lean(ng(dv(add(mul(b1, r1), b0),
                                         mul(a2, Dd))));
                const Id sqrt2 = lean(mk(Op::Sqrt, disc2));
                const Id ah = lean(mul(cst(0.5), add(S, sqrt2)));
                const Id bh = lean(mul(cst(0.5), sub(S, sqrt2)));
                // 1 = bound integer, 0 = bound non-integer,
                // -1 = parametric (condition printed instead).
                auto intState = [&](Id e) {
                    const double v = boundVal(e);
                    if (!std::isfinite(v)) return -1;
                    return std::fabs(v - std::round(v)) < 1e-9
                               ? 1 : 0;
                };
                auto nonposInt = [&](Id e) {
                    const double v = boundVal(e);
                    return std::isfinite(v) && v <= 0.0 &&
                           std::fabs(v - std::round(v)) < 1e-9;
                };
                struct Basis { Id y1, y2, e; int dom; };
                std::vector<Basis> bases;
                const Id F0 = shypNode(ah, bh, ch, z);
                if (intState(ch) != 1 && !nonposInt(ch) &&
                    !nonposInt(sub(cst(2), ch))) {
                    const Id F2 = shypNode(
                        lean(add(sub(ah, ch), cst(1))),
                        lean(add(sub(bh, ch), cst(1))),
                        lean(sub(cst(2), ch)), z);
                    const Id e0 = lean(sub(cst(1), ch));
                    bases.push_back({F0, mul(pw(z, e0), F2), ch, 0});
                    // (-z)^(1-c) spelling: same solution up to the
                    // constant phase absorbed in C2, real for z < 0.
                    bases.push_back(
                        {F0, mul(pw(ng(z), e0), F2), ch, 2});
                }
                const Id e1 = lean(sub(ch, S));  // c - a - b
                if (intState(e1) != 1 && !nonposInt(ch) &&
                    !nonposInt(add(e1, cst(1)))) {
                    const Id F1 = shypNode(lean(sub(ch, ah)),
                                           lean(sub(ch, bh)),
                                           lean(add(e1, cst(1))),
                                           sub(cst(1), z));
                    bases.push_back(
                        {F0, mul(pw(sub(cst(1), z), e1), F1),
                         e1, 0});
                    // (z-1)^(c-a-b) spelling, real for z > 1
                    // (helps when F0 terminates across the cut).
                    bases.push_back(
                        {F0, mul(pw(sub(z, cst(1)), e1), F1),
                         e1, 3});
                }
                const Id eInf = lean(sub(ah, bh));  // a - b
                if (intState(eInf) != 1 &&
                    !nonposInt(add(eInf, cst(1))) &&
                    !nonposInt(sub(cst(1), eInf))) {
                    const Id iz = dv(cst(1), z);
                    const Id Fa = shypNode(
                        ah, lean(add(sub(ah, ch), cst(1))),
                        lean(add(eInf, cst(1))), iz);
                    const Id Fb = shypNode(
                        bh, lean(add(sub(bh, ch), cst(1))),
                        lean(sub(cst(1), eInf)), iz);
                    bases.push_back({mul(pw(z, ng(ah)), Fa),
                                     mul(pw(z, ng(bh)), Fb),
                                     eInf, 1});
                    // (-z)^(-a) spelling, real for z < -1 (the
                    // parametric Legendre shape lands here).
                    bases.push_back({mul(pw(ng(z), ng(ah)), Fa),
                                     mul(pw(ng(z), ng(bh)), Fb),
                                     eInf, 4});
                }
                for (const Basis& bs : bases) {
                    conds.resize(condMark);
                    if (!std::isfinite(dAv)) addCond(2, discA);
                    if (!std::isfinite(d2v)) addCond(1, disc2);
                    if (intState(bs.e) < 0)
                        addCond(0, mk(Op::Sin,
                                      mul(cst(3.141592653589793L),
                                          bs.e)));
                    if (bs.dom == 0)
                        addCond(3, z, cst(0), cst(1));
                    else if (bs.dom == 2)
                        addCond(1, ng(z));
                    else if (bs.dom == 3)
                        addCond(1, sub(z, cst(1)));
                    else {
                        addCond(3, dv(cst(1), z), cst(-1), cst(1));
                        addCond(1, bs.dom == 1 ? z : ng(z));
                    }
                    const Id sol = simplifyTree(add(
                        mul(param("C1"), bs.y1),
                        mul(param("C2"), bs.y2)));
                    for (Id cand : {leanTree(sol), sol})
                        if (verify(cand)) return cand;
                }
            }
        }
    }
    // Round 594 (heavy pass, item 4 part 32): extraction/interface
    // -- the generalized Bessel family in dsolve2Var: A, B, C
    // monomials (A = am*x^m, B = b*x^(m-1) or 0, C = ck*x^k +
    // cslot*x^(m-2), g = 0), the largest named remainder of the
    // linvar_other Abbasi refusals after round 592 (Bessel-shaped
    // ~283, Airy ~181 in the round-592 scan). Dividing by
    // am*x^(m-2) gives the standard form
    //   x^2 y'' + (1-2*alpha) x y'
    //     + [s*beta^2*gamma^2*x^(2*gamma) + alpha^2 - nu^2*gamma^2] y = 0
    // with alpha = (1 - b/am)/2, gamma = (k-m+2)/2, s*beta^2*gamma^2
    // = ck/am and nu^2 = (alpha^2 - cslot/am)/gamma^2, solved by
    // y = x^alpha [C1 J_nu(beta*x^gamma) + C2 Y_nu(beta*x^gamma)]
    // for s = +1 and the modified pair I_nu/K_nu for s = -1, via
    // the new symbolic-order Bessel node (Op::SBessel). This also
    // closes Airy y'' - x*y = 0 (m = 0, gamma = 3/2, nu = 1/3,
    // I/K pair) and y'' + x^2*y = 0 (gamma = 2, nu = 1/4).
    // Parametric ck/am tries both signs with the sign printed as
    // a condition; parametric nu^2 prints nu^2 >= 0 (imaginary
    // order is out of scope). Domain/branch: x > 0 printed, where
    // the real powers and the real Bessel node are defined.
    // Acceptance only after residual verification of the full
    // general solution. Runs only where every earlier path
    // refused, so earlier forms stay byte-identical.
    if (isC(g, 0) || boundVal(g) == 0.0) {
        std::vector<Id> ba, bb, bc;
        if (polyCoefExprUpTo(A, ba, 6) &&
            polyCoefExprUpTo(B, bb, 5) &&
            polyCoefExprUpTo(C, bc, 8)) {
            auto coef = [&](const std::vector<Id>& c, int k) {
                return k >= 0 &&
                               static_cast<std::size_t>(k) < c.size()
                           ? c[static_cast<std::size_t>(k)]
                           : cst(0);
            };
            auto isZero = [&](Id e) {
                return isC(e, 0) || boundVal(e) == 0.0;
            };
            auto lean = [&](Id e) {
                return leanTree(simplifyTree(e));
            };
            int m = -1;
            Id am = cst(0);
            bool ok = true;
            for (int k = 0; k <= 6; ++k) {
                const Id e = coef(ba, k);
                if (isZero(e)) continue;
                if (m >= 0) ok = false;
                m = k;
                am = e;
            }
            Id bcoef = cst(0);
            if (ok && m >= 0)
                for (int k = 0; k <= 5; ++k) {
                    const Id e = coef(bb, k);
                    if (isZero(e)) continue;
                    if (k != m - 1) ok = false;
                    else bcoef = e;
                }
            Id cslot = cst(0), ck = cst(0);
            int kk = -1;
            if (ok && m >= 0)
                for (int k = 0; k <= 8; ++k) {
                    const Id e = coef(bc, k);
                    if (isZero(e)) continue;
                    if (k == m - 2) cslot = e;
                    else if (kk >= 0) ok = false;
                    else { kk = k; ck = e; }
                }
            const double gamma =
                kk >= 0 ? (kk - m + 2) / 2.0 : 0.0;
            if (ok && m >= 0 && kk >= 0 && gamma != 0.0) {
                const Id alpha = lean(dv(
                    sub(cst(1), dv(bcoef, am)), cst(2)));
                const Id q = lean(dv(ck, am));
                const Id c0p = lean(dv(cslot, am));
                const Id nu2 = lean(dv(
                    sub(mul(alpha, alpha), c0p),
                    cst(gamma * gamma)));
                const double nu2v = boundVal(nu2);
                const double qv = boundVal(q);
                if (!(std::isfinite(nu2v) && nu2v < 0.0) &&
                    !(std::isfinite(qv) && qv == 0.0)) {
                    const Id nu = std::isfinite(nu2v)
                                      ? cst(std::sqrt(nu2v))
                                      : lean(mk(Op::Sqrt, nu2));
                    std::vector<int> signs;
                    if (std::isfinite(qv))
                        signs.push_back(qv > 0.0 ? 1 : -1);
                    else
                        signs = {1, -1};
                    for (int sgn : signs) {
                        conds.resize(condMark);
                        if (!std::isfinite(boundVal(am)))
                            addCond(0, am);
                        if (!std::isfinite(qv))
                            addCond(2, sgn > 0 ? q : ng(q));
                        if (!std::isfinite(nu2v))
                            addCond(1, nu2);
                        addCond(2, X);  // x > 0
                        const Id beta = lean(dv(
                            mk(Op::Sqrt, sgn > 0 ? q : ng(q)),
                            cst(std::fabs(gamma))));
                        const Id z = lean(mul(
                            beta, pw(X, cst(gamma))));
                        const Id pref =
                            boundVal(alpha) == 0.0
                                ? cst(1)
                                : pw(X, alpha);
                        const Id sol = simplifyTree(mul(
                            pref,
                            add(mul(param("C1"),
                                    sbesselNode(sgn > 0 ? 0 : 2,
                                                nu, z)),
                                mul(param("C2"),
                                    sbesselNode(sgn > 0 ? 1 : 3,
                                                nu, z)))));
                        for (Id cand : {leanTree(sol), sol})
                            if (verify(cand)) return cand;
                    }
                }
            }
        }
    }
    // Round 596 (heavy pass, item 4 part 34): extraction/interface
    // -- the confluent hypergeometric (Kummer/Hermite) family in
    // dsolve2Var: A, B, C at most linear, g = 0 (the Kummer/
    // Hermite remainder of the linvar_other Abbasi refusals after
    // round 594: (deg A, deg B, deg C) = (0,1,0) 73, (1,1,0) 64,
    // (0,1,1) 36, (1,1,1) 14). An exponential gauge y = e^(mu x) u
    // first kills the linear term of C: for A linear, mu is a root
    // of a1 mu^2 + b1 mu + c1 = 0 (real root only: bound
    // discriminant <= 0 refuses -- the double-root case leaves
    // B' constant and is not Kummer -- parametric discriminant
    // prints disc > 0); for A constant, mu = -c1/b1. Then:
    //  - A = a1 x + a0 (a1 != 0): shifting t = x + a0/a1 and
    //    scaling z = -(b1'/a1) t gives Kummer's equation
    //    z Y'' + (b - z) Y' - a Y = 0 with b = (b1' r + b0')/a1
    //    (r = -a0/a1) and a = C'/b1', solved by the new real
    //    symbolic-parameter 1F1 node (Op::SHyp1F1): the Frobenius
    //    pair M(a;b;z), z^(1-b) M(a-b+1;2-b;z), only where b is
    //    not an integer (otherwise the pair can degenerate to one
    //    solution, which residual verification cannot see;
    //    parametric b prints sin(pi b) != 0), with the (-z)^(1-b)
    //    spelling for z < 0.
    //  - A = a0 constant, B = b1 x + b0' (b1 != 0): shifting
    //    t = x + b0'/b1 gives a0 y'' + b1 t y' + C' y = 0
    //    (Hermite/parabolic-cylinder shape), solved by the
    //    even/odd pair M(p;1/2;alpha t^2),
    //    t M(p+1/2;3/2;alpha t^2) with alpha = -b1/(2 a0) and
    //    p = C'/(2 b1) -- entire, no domain restriction, the pair
    //    is always independent.
    // Domain/branch: the printed sign condition on z (Kummer);
    // parametric denominators print as != 0 conditions.
    // Acceptance only after residual verification of the full
    // general solution. Runs only where every earlier path
    // refused, so earlier forms stay byte-identical.
    if (isC(g, 0) || boundVal(g) == 0.0) {
        std::vector<Id> ka, kb, kc;
        if (polyCoefExprUpTo(A, ka, 1) &&
            polyCoefExprUpTo(B, kb, 1) &&
            polyCoefExprUpTo(C, kc, 1)) {
            auto coef = [&](const std::vector<Id>& c, std::size_t k) {
                return k < c.size() ? c[k] : cst(0);
            };
            auto isZero = [&](Id e) {
                return isC(e, 0) || boundVal(e) == 0.0;
            };
            auto lean = [&](Id e) {
                return leanTree(simplifyTree(e));
            };
            const Id a1 = coef(ka, 1), a0 = coef(ka, 0),
                     b1 = coef(kb, 1), b0 = coef(kb, 0),
                     c1 = coef(kc, 1), c0 = coef(kc, 0);
            if (isZero(a1) && !isZero(b1)) {
                // Hermite shape after the gauge mu = -c1/b1.
                const Id mu = isZero(c1) ? cst(0)
                                         : lean(dv(ng(c1), b1));
                const Id b0p = lean(add(b0, mul(cst(2),
                                                mul(a0, mu))));
                const Id Cp = lean(add(
                    add(mul(a0, mul(mu, mu)), mul(b0, mu)), c0));
                const Id t = lean(add(X, dv(b0p, b1)));
                const Id alpha = lean(dv(ng(b1),
                                         mul(cst(2), a0)));
                const Id p = lean(dv(Cp, mul(cst(2), b1)));
                const Id s = lean(mul(alpha, ipw(t, 2)));
                const Id y1 = shyp1Node(p, cst(0.5L), s);
                const Id y2 = mul(t, shyp1Node(
                    lean(add(p, cst(0.5L))), cst(1.5L), s));
                Id sol = add(mul(param("C1"), y1),
                             mul(param("C2"), y2));
                if (!isZero(mu))
                    sol = mul(mk(Op::Exp, mul(mu, X)), sol);
                sol = simplifyTree(sol);
                conds.resize(condMark);
                if (!std::isfinite(boundVal(a0))) addCond(0, a0);
                if (!std::isfinite(boundVal(b1))) addCond(0, b1);
                for (Id cand : {leanTree(sol), sol})
                    if (verify(cand)) return cand;
                conds.resize(condMark);
            } else if (!isZero(a1)) {
                // Kummer shape after the gauge root mu.
                Id mu = cst(0), b1p = b1, disc = cst(0);
                bool ok = true;
                if (isZero(c1)) {
                    if (isZero(b1)) ok = false;
                } else {
                    disc = lean(sub(mul(b1, b1),
                                    mul(cst(4), mul(a1, c1))));
                    const double dvv = boundVal(disc);
                    if (std::isfinite(dvv) && dvv <= 0.0) {
                        ok = false;
                    } else {
                        const Id sq = lean(mk(Op::Sqrt, disc));
                        mu = lean(dv(add(ng(b1), sq),
                                     mul(cst(2), a1)));
                        b1p = sq;  // b1 + 2 a1 mu
                    }
                }
                if (ok) {
                    const Id b0p = lean(add(
                        b0, mul(cst(2), mul(a0, mu))));
                    const Id Cp = lean(add(
                        add(mul(a0, mul(mu, mu)), mul(b0, mu)),
                        c0));
                    const Id r = lean(dv(ng(a0), a1));
                    const Id bpar = lean(dv(
                        add(mul(b1p, r), b0p), a1));
                    const Id apar = lean(dv(Cp, b1p));
                    const Id z = lean(mul(dv(ng(b1p), a1),
                                          sub(X, r)));
                    const double bv = boundVal(bpar);
                    const bool bInt = std::isfinite(bv) &&
                        std::fabs(bv - std::round(bv)) < 1e-9;
                    if (!bInt) {
                        const Id y1 = shyp1Node(apar, bpar, z);
                        const Id y2base = shyp1Node(
                            lean(add(sub(apar, bpar), cst(1))),
                            lean(sub(cst(2), bpar)), z);
                        const Id e = lean(sub(cst(1), bpar));
                        for (int sgn = 0; sgn < 2; ++sgn) {
                            const Id y2 = mul(
                                pw(sgn ? ng(z) : z, e), y2base);
                            Id sol = add(mul(param("C1"), y1),
                                         mul(param("C2"), y2));
                            if (!isZero(mu))
                                sol = mul(mk(Op::Exp, mul(mu, X)),
                                          sol);
                            sol = simplifyTree(sol);
                            conds.resize(condMark);
                            if (!std::isfinite(boundVal(a1)))
                                addCond(0, a1);
                            if (isZero(c1) &&
                                !std::isfinite(boundVal(b1)))
                                addCond(0, b1);
                            if (!isZero(c1) &&
                                !std::isfinite(boundVal(disc)))
                                addCond(2, disc);
                            if (!std::isfinite(bv))
                                addCond(0, mk(Op::Sin, mul(
                                    cst(3.141592653589793L),
                                    bpar)));
                            addCond(2, sgn ? ng(z) : z);
                            for (Id cand : {leanTree(sol), sol})
                                if (verify(cand)) return cand;
                        }
                        conds.resize(condMark);
                    }
                }
            }
        }
    }
    // Round 598 (heavy pass, item 4 part 36): extraction/interface
    // -- polynomial homogeneous solution + reduction of order in
    // dsolve2Var. A scan of the 1,228 linvar_other Abbasi refusals
    // left after round 596 found 179 numeric polynomial-coefficient
    // cases with a polynomial solution y1 of degree 1..6 (the
    // degenerate hypergeometric/Kummer shapes: Legendre/Chebyshev/
    // Jacobi with integer exponent differences, where the Frobenius
    // pair collapses, plus Kamke shapes of degree (3,2,1), (4,3,2)
    // etc.). For A, B, C polynomials with bound (numeric)
    // coefficients, y1 = sum c_i x^i of degree d <= 8 is found from
    // the exact coefficient system A y1'' + B y1' + C y1 = 0
    // (long-double Gauss-Jordan nullspace, coefficients rationalized
    // by continued fractions, denominators cleared, identity
    // rechecked coefficient-wise). Reduction of order as in round
    // 574: E = exp(-int(B/A)), y2 = y1*int(E/y1^2), particular by
    // variation of parameters when g != 0; every integral must
    // close in antiderClosed. y2 is independent of y1 wherever
    // E/y1^2 is defined and nonzero. Acceptance only after residual
    // verification of the full general solution. Domain/branch: an
    // interval where A != 0, y1 != 0, the printed form is defined
    // and the printed conditions hold. Parametric coefficients are
    // out of scope (the nullspace is numeric). Runs only where
    // every earlier path refused, so earlier forms stay
    // byte-identical.
    {
        std::vector<Id> pa, pb, pc;
        if (polyCoefExprUpTo(A, pa, 6) &&
            polyCoefExprUpTo(B, pb, 6) &&
            polyCoefExprUpTo(C, pc, 6)) {
            auto numCoef = [&](const std::vector<Id>& c,
                               std::vector<long double>& v) {
                v.assign(7, 0.0L);
                for (std::size_t k = 0; k < c.size() && k < 7; ++k) {
                    const double bv = boundVal(c[k]);
                    if (!std::isfinite(bv)) return false;
                    v[k] = bv;
                }
                return true;
            };
            std::vector<long double> av, bv, cv;
            if (numCoef(pa, av) && numCoef(pb, bv) &&
                numCoef(pc, cv)) {
                auto at = [&](const std::vector<long double>& v,
                              int k) -> long double {
                    return k >= 0 && k < 7 ? v[k] : 0.0L;
                };
                // Rationalize v ~ p/q, q <= 10000 (continued
                // fractions); false when no good approximation.
                auto rat = [&](long double v, long long& pn,
                               long long& qn) {
                    long double x = v;
                    long long p0 = 0, p1 = 1, q0 = 1, q1 = 0;
                    for (int it = 0; it < 40; ++it) {
                        const long double fl = std::floor(x);
                        if (std::fabs(fl) > 1e6L) return false;
                        const long long a = (long long)fl;
                        const long long p2 = a * p1 + p0;
                        const long long q2 = a * q1 + q0;
                        if (q2 > 10000 || q2 < 0) break;
                        p0 = p1; p1 = p2; q0 = q1; q1 = q2;
                        if (q1 > 0 &&
                            std::fabs(v - (long double)p1 / q1) <=
                                1e-12L * std::max(1.0L, std::fabs(v))) {
                            pn = p1; qn = q1; return true;
                        }
                        const long double frac = x - fl;
                        if (std::fabs(frac) < 1e-15L) break;
                        x = 1.0L / frac;
                    }
                    return false;
                };
                for (int d = 1; d <= 8; ++d) {
                    // Coefficient system for c_0..c_d.
                    const int n = d + 1, rows = d + 7;
                    std::vector<std::vector<long double>> M(
                        rows, std::vector<long double>(n, 0.0L));
                    long double scale = 0.0L;
                    for (int k = 0; k < rows; ++k)
                        for (int i = 0; i < n; ++i) {
                            M[k][i] =
                                at(av, k - i + 2) * i * (i - 1) +
                                at(bv, k - i + 1) * i +
                                at(cv, k - i);
                            scale = std::max(
                                scale, std::fabs(M[k][i]));
                        }
                    if (scale == 0.0L) continue;
                    // Gauss-Jordan with partial pivoting.
                    std::vector<int> pivotCol;
                    std::vector<int> where(n, -1);
                    int r = 0;
                    for (int col = 0; col < n && r < rows; ++col) {
                        int sel = -1;
                        long double best = 1e-11L * scale;
                        for (int i = r; i < rows; ++i)
                            if (std::fabs(M[i][col]) > best) {
                                best = std::fabs(M[i][col]);
                                sel = i;
                            }
                        if (sel < 0) continue;
                        std::swap(M[sel], M[r]);
                        where[col] = r;
                        pivotCol.push_back(col);
                        const long double piv = M[r][col];
                        for (int j = 0; j < n; ++j) M[r][j] /= piv;
                        for (int i = 0; i < rows; ++i) {
                            if (i == r || M[i][col] == 0.0L)
                                continue;
                            const long double f = M[i][col];
                            for (int j = 0; j < n; ++j)
                                M[i][j] -= f * M[r][j];
                        }
                        ++r;
                    }
                    // Basis vector per free column; take one of
                    // exact degree d (c_d != 0).
                    std::vector<long double> sol;
                    for (int f = 0; f < n && sol.empty(); ++f) {
                        if (where[f] >= 0) continue;
                        std::vector<long double> v(n, 0.0L);
                        v[f] = 1.0L;
                        for (int col = 0; col < n; ++col)
                            if (where[col] >= 0)
                                v[col] = -M[where[col]][f];
                        if (std::fabs(v[d]) > 1e-9L) sol = v;
                    }
                    if (sol.empty()) continue;
                    // Rationalize and clear denominators.
                    std::vector<long long> pn(n), qn(n);
                    bool ok = true;
                    long long lcm = 1;
                    for (int i = 0; i < n && ok; ++i) {
                        if (!rat(sol[i], pn[i], qn[i])) ok = false;
                        else {
                            const long long g0 =
                                std::gcd(lcm, qn[i]);
                            lcm = lcm / g0 * qn[i];
                            if (lcm > 1000000) ok = false;
                        }
                    }
                    if (!ok) continue;
                    std::vector<long double> cf(n);
                    long long gAll = 0;
                    for (int i = 0; i < n; ++i) {
                        const long long iv = pn[i] * (lcm / qn[i]);
                        cf[i] = (long double)iv;
                        gAll = std::gcd(gAll, iv < 0 ? -iv : iv);
                    }
                    if (gAll > 1)
                        for (int i = 0; i < n; ++i) cf[i] /= gAll;
                    if (cf[d] == 0.0L) continue;
                    // Recheck the identity coefficient-wise with
                    // the rationalized coefficients.
                    long double worst = 0.0L, ref = 0.0L;
                    for (int k = 0; k < rows; ++k) {
                        long double ssum = 0.0L;
                        for (int i = 0; i < n; ++i) {
                            const long double term =
                                (at(av, k - i + 2) * i * (i - 1) +
                                 at(bv, k - i + 1) * i +
                                 at(cv, k - i)) * cf[i];
                            ssum += term;
                            ref = std::max(ref, std::fabs(term));
                        }
                        worst = std::max(worst, std::fabs(ssum));
                    }
                    if (worst > 1e-9L * std::max(1.0L, ref))
                        continue;
                    Id y1 = cst(0);
                    for (int i = 0; i < n; ++i) {
                        if (cf[i] == 0.0L) continue;
                        const Id term = i == 0 ? cst(cf[i])
                            : i == 1 ? mul(cst(cf[i]), X)
                                     : mul(cst(cf[i]), ipw(X, i));
                        y1 = add(y1, term);
                    }
                    y1 = simplifyTree(y1);
                    conds.resize(condMark);
                    const Id F = antiderClosed(
                        simplifyTree(dv(B, A)));
                    if (F == NIL) continue;
                    const Id E = simplifyTree(
                        foldExpLn(mk(Op::Exp, ng(F))));
                    const Id I = antiderTry(simplifyTree(
                        dv(E, mul(y1, y1))));
                    Id y2 = I == NIL ? NIL
                                     : simplifyTree(mul(y1, I));
                    // Round 613 (heavy pass, item 4 part 51):
                    // series pool -- ansatz second solution when
                    // the reduction integral E/y1^2 refuses.
                    // A scan of the 591 series refusals found 33
                    // numeric polynomial cases with a polynomial
                    // y1 (this block) whose integral does not
                    // close (E = x^k*exp(P), P polynomial, over
                    // y1^2). With A monomial, -B/A = P' + k/x
                    // exactly (no 1/x^j, j >= 2 terms), seek
                    //   y2 = x^k*exp(P)*T(x) + c*y1*J,
                    //   J = int(x^(k+s)*exp(P)) dx,
                    // T Laurent (powers -4..D, D <= 8), s in
                    // -3..6. W(y1,y2) = x^k*exp(P) is the
                    // polynomial identity
                    //   x*y1*T' + (x*P'+k)*y1*T - x*y1'*T
                    //     + c*x^(s+1)*y1^2 = x,
                    // solved as an exact coefficient system
                    // (long-double Gauss-Jordan, rationalized,
                    // identity rechecked coefficient-wise).
                    // J must close in antiderTry (the hyp1f1
                    // fallback above covers monomial P of
                    // degree > 1; erf/ei/elementary cover the
                    // rest). y2 is independent of y1 wherever
                    // x^k*exp(P) != 0. Acceptance only after
                    // residual verification below. Domain/
                    // branch: an interval where A != 0, y1 != 0,
                    // x != 0 (x > 0 when k is non-integer, as
                    // printed), the printed form is defined and
                    // the printed conditions hold. Runs only
                    // where the integral refused, so earlier
                    // forms stay byte-identical.
                    auto solveLin613 =
                        [](std::vector<std::vector<long double>> M,
                           std::vector<long double> rhs)
                        -> std::vector<long double> {
                        const int rows = (int)M.size();
                        const int cols = rows ? (int)M[0].size() : 0;
                        long double scale = 0;
                        for (auto& row : M)
                            for (long double v : row)
                                scale = std::max(scale,
                                                 std::fabs(v));
                        if (scale == 0) return {};
                        std::vector<int> where(cols, -1);
                        int r = 0;
                        for (int col = 0; col < cols && r < rows;
                             ++col) {
                            int sel = -1;
                            long double best = 1e-11L * scale;
                            for (int i = r; i < rows; ++i)
                                if (std::fabs(M[i][col]) > best) {
                                    best = std::fabs(M[i][col]);
                                    sel = i;
                                }
                            if (sel < 0) continue;
                            std::swap(M[sel], M[r]);
                            std::swap(rhs[sel], rhs[r]);
                            where[col] = r;
                            const long double piv = M[r][col];
                            for (int j = 0; j < cols; ++j)
                                M[r][j] /= piv;
                            rhs[r] /= piv;
                            for (int i = 0; i < rows; ++i) {
                                if (i == r || M[i][col] == 0)
                                    continue;
                                const long double f = M[i][col];
                                for (int j = 0; j < cols; ++j)
                                    M[i][j] -= f * M[r][j];
                                rhs[i] -= f * rhs[r];
                            }
                            ++r;
                        }
                        std::vector<long double> u(cols, 0.0L);
                        for (int col = 0; col < cols; ++col)
                            if (where[col] >= 0)
                                u[col] = rhs[where[col]];
                        for (int i = 0; i < rows; ++i) {
                            long double sum = 0, ref = 0;
                            for (int j = 0; j < cols; ++j) {
                                sum += M[i][j] * u[j];
                                ref = std::max(
                                    ref, std::fabs(M[i][j] * u[j]));
                            }
                            // Rows were row-reduced in place;
                            // consistency is rechecked by the
                            // caller on the original identity.
                            (void)sum; (void)ref;
                        }
                        return u;
                    };
                    if (y2 == NIL) {
                        conds.resize(condMark);
                        int am = -1;
                        bool aMono = true;
                        for (int j = 0; j < 7; ++j)
                            if (av[j] != 0.0L) {
                                if (am >= 0) aMono = false;
                                am = j;
                            }
                        if (aMono && am >= 0) {
                            // -B/A = Pp + k/x, Pp polynomial.
                            long double pp[7] = {};
                            long double kk = 0;
                            bool okQ = true;
                            for (int j = 0; j < 7; ++j) {
                                if (bv[j] == 0.0L) continue;
                                const int e = j - am;
                                if (e >= 0)
                                    pp[e] = -bv[j] / av[am];
                                else if (e == -1)
                                    kk = -bv[j] / av[am];
                                else
                                    okQ = false;
                            }
                            if (okQ) {
                                Id Ptree = cst(0);
                                for (int e = 0; e < 7; ++e) {
                                    if (pp[e] == 0.0L) continue;
                                    const long double c =
                                        pp[e] / (e + 1);
                                    Ptree = add(
                                        Ptree,
                                        e == 0
                                            ? mul(cst(c), X)
                                            : mul(cst(c),
                                                  ipw(X, e + 1)));
                                }
                                Ptree = simplifyTree(Ptree);
                                const Id expP =
                                    mk(Op::Exp, Ptree);
                                auto xpow613 =
                                    [&](long double e) -> Id {
                                    if (e == std::floor(e) &&
                                        std::fabs(e) <= 24.0L)
                                        return ipw(
                                            X, (int)e);
                                    addCond(2, X);  // x > 0
                                    return pw(
                                        X, cst((double)e));
                                };
                                for (int D = 0; D <= 8 &&
                                                y2 == NIL;
                                     ++D)
                                for (int ss = -3; ss <= 6 &&
                                                  y2 == NIL;
                                     ++ss) {
                                    const int nT = D + 5;
                                    const int cols = nT + 1;
                                    // Coefficient columns by
                                    // power, offset +8.
                                    std::vector<std::vector<
                                        long double>>
                                        colv(cols,
                                             std::vector<
                                                 long double>(
                                                 48, 0.0L));
                                    for (int ti = 0; ti < nT;
                                         ++ti) {
                                        const int i = ti - 4;
                                        for (int j = 0; j < n;
                                             ++j) {
                                            if (cf[j] == 0)
                                                continue;
                                            long double& cell =
                                                colv[ti]
                                                    [i + j + 8];
                                            cell += (i - j + kk) *
                                                    cf[j];
                                            for (int e = 0;
                                                 e < 7; ++e)
                                                if (pp[e] != 0)
                                                    colv[ti]
                                                        [i + j +
                                                         e + 1 +
                                                         8] +=
                                                        pp[e] *
                                                        cf[j];
                                        }
                                    }
                                    for (int j = 0; j < n; ++j)
                                        for (int l = 0; l < n;
                                             ++l)
                                            colv[nT][ss + 1 + j +
                                                      l + 8] +=
                                                cf[j] * cf[l];
                                    std::vector<std::vector<
                                        long double>>
                                        M;
                                    std::vector<long double>
                                        rhs;
                                    for (int pw2 = -4;
                                         pw2 < 40; ++pw2) {
                                        std::vector<long double>
                                            row(cols);
                                        bool any = pw2 == 1;
                                        for (int c2 = 0;
                                             c2 < cols; ++c2) {
                                            row[c2] =
                                                colv[c2][pw2 + 8];
                                            if (row[c2] != 0)
                                                any = true;
                                        }
                                        if (!any) continue;
                                        M.push_back(row);
                                        rhs.push_back(
                                            pw2 == 1 ? 1.0L
                                                     : 0.0L);
                                    }
                                    const std::vector<long double>
                                        u = solveLin613(M, rhs);
                                    if (u.empty()) continue;
                                    // Rationalize + recheck the
                                    // identity coefficient-wise.
                                    std::vector<long double>
                                        ur(cols, 0.0L);
                                    bool okR = true;
                                    for (int c2 = 0; c2 < cols;
                                         ++c2) {
                                        long long pn2, qn2;
                                        if (!rat(u[c2], pn2,
                                                 qn2)) {
                                            okR = false;
                                            break;
                                        }
                                        ur[c2] = (long double)pn2 /
                                                 (long double)qn2;
                                    }
                                    if (!okR) continue;
                                    long double worst = 0,
                                                ref = 0;
                                    for (std::size_t ri = 0;
                                         ri < M.size(); ++ri) {
                                        long double sum = 0;
                                        for (int c2 = 0;
                                             c2 < cols; ++c2) {
                                            sum += M[ri][c2] *
                                                   ur[c2];
                                            ref = std::max(
                                                ref,
                                                std::fabs(
                                                    M[ri][c2] *
                                                    ur[c2]));
                                        }
                                        worst = std::max(
                                            worst,
                                            std::fabs(sum -
                                                      rhs[ri]));
                                    }
                                    if (worst >
                                        1e-9L * std::max(1.0L,
                                                          ref))
                                        continue;
                                    const std::size_t markA =
                                        conds.size();
                                    Id Ttree = cst(0);
                                    for (int ti = 0; ti < nT;
                                         ++ti) {
                                        if (ur[ti] == 0)
                                            continue;
                                        const int i = ti - 4;
                                        Ttree = add(
                                            Ttree,
                                            mul(cst(ur[ti]),
                                                ipw(X, i)));
                                    }
                                    Id cand = mul(
                                        mul(xpow613(kk), expP),
                                        Ttree);
                                    if (ur[nT] != 0.0L) {
                                        const Id J =
                                            antiderTry(
                                                simplifyTree(mul(
                                                    xpow613(kk +
                                                            ss),
                                                    expP)));
                                        if (J == NIL) {
                                            conds.resize(markA);
                                            continue;
                                        }
                                        cand = add(
                                            cand,
                                            mul(cst(ur[nT]),
                                                mul(y1, J)));
                                    }
                                    y2 = simplifyTree(cand);
                                }
                            }
                        }
                    }
                    if (y2 == NIL) {
                        conds.resize(condMark);
                        continue;
                    }
                    Id yp = cst(0);
                    const bool homog =
                        isC(g, 0) || boundVal(g) == 0.0;
                    if (!homog) {
                        const std::size_t markY = conds.size();
                        const Id AE = mul(A, E);
                        const Id J1 = antiderTry(simplifyTree(
                            dv(mul(y2, g), AE)));
                        const Id J2 = J1 == NIL ? NIL
                            : antiderTry(simplifyTree(
                                  dv(mul(y1, g), AE)));
                        if (J2 != NIL) {
                            yp = sub(mul(y2, J2), mul(y1, J1));
                        } else {
                            conds.resize(markY);
                            yp = NIL;
                            // Round 613: polynomial particular
                            // by undetermined coefficients when
                            // variation of parameters refuses
                            // (g polynomial, yp degree <= 12,
                            // exact coefficient system as above).
                            std::vector<Id> pg;
                            if (polyCoefExprUpTo(g, pg, 8)) {
                                std::vector<long double> gv(
                                    9, 0.0L);
                                bool okG = true;
                                for (std::size_t j = 0;
                                     j < pg.size() && j < 9;
                                     ++j) {
                                    const double bvv =
                                        boundVal(pg[j]);
                                    if (!std::isfinite(bvv))
                                        okG = false;
                                    else
                                        gv[j] = bvv;
                                }
                                if (okG) {
                                    const int cols = 13;
                                    std::vector<std::vector<
                                        long double>>
                                        M;
                                    std::vector<long double>
                                        rhs;
                                    for (int k2 = 0; k2 < 20;
                                         ++k2) {
                                        std::vector<long double>
                                            row(cols);
                                        bool any =
                                            k2 < 9 && gv[k2] != 0;
                                        for (int i = 0;
                                             i < cols; ++i) {
                                            row[i] =
                                                at(av, k2 - i + 2) *
                                                    i * (i - 1) +
                                                at(bv, k2 - i + 1) *
                                                    i +
                                                at(cv, k2 - i);
                                            if (row[i] != 0)
                                                any = true;
                                        }
                                        if (!any) continue;
                                        M.push_back(row);
                                        rhs.push_back(
                                            k2 < 9 ? gv[k2]
                                                   : 0.0L);
                                    }
                                    const std::vector<long double>
                                        u = solveLin613(M, rhs);
                                    if (!u.empty()) {
                                        std::vector<long double>
                                            ur(cols, 0.0L);
                                        bool okR = true;
                                        for (int c2 = 0;
                                             c2 < cols; ++c2) {
                                            long long pn2, qn2;
                                            if (!rat(u[c2], pn2,
                                                     qn2)) {
                                                okR = false;
                                                break;
                                            }
                                            ur[c2] =
                                                (long double)pn2 /
                                                (long double)qn2;
                                        }
                                        long double worst = 0,
                                                    ref = 0;
                                        if (okR)
                                            for (std::size_t ri =
                                                     0;
                                                 ri < M.size();
                                                 ++ri) {
                                                long double sum =
                                                    0;
                                                for (int c2 = 0;
                                                     c2 < cols;
                                                     ++c2) {
                                                    sum +=
                                                        M[ri][c2] *
                                                        ur[c2];
                                                    ref = std::max(
                                                        ref,
                                                        std::fabs(
                                                            M[ri]
                                                             [c2] *
                                                            ur[c2]));
                                                }
                                                worst = std::max(
                                                    worst,
                                                    std::fabs(
                                                        sum -
                                                        rhs[ri]));
                                            }
                                        if (okR &&
                                            worst <=
                                                1e-9L *
                                                    std::max(1.0L,
                                                              ref)) {
                                            yp = cst(0);
                                            for (int i = 0;
                                                 i < cols; ++i) {
                                                if (ur[i] == 0)
                                                    continue;
                                                yp = add(
                                                    yp,
                                                    i == 0
                                                        ? cst(ur[i])
                                                        : mul(
                                                              cst(ur[i]),
                                                              ipw(X,
                                                                  i)));
                                            }
                                        }
                                    }
                                }
                            }
                            if (yp == NIL) {
                                // Round 613: reduction form
                                // yp = y1*int(E*U/y1^2),
                                // U = int(y1*g/(A*E)).
                                const Id U = antiderTry(
                                    simplifyTree(dv(
                                        mul(y1, g), AE)));
                                const Id V =
                                    U == NIL
                                        ? NIL
                                        : antiderTry(
                                              simplifyTree(dv(
                                                  mul(E, U),
                                                  mul(y1, y1))));
                                if (V != NIL)
                                    yp = mul(y1, V);
                                else
                                    conds.resize(markY);
                            }
                        }
                        if (yp == NIL) {
                            conds.resize(condMark);
                            continue;
                        }
                    }
                    const Id solTree = simplifyTree(add(
                        add(mul(param("C1"), y1),
                            mul(param("C2"), y2)), yp));
                    for (Id cand : {leanTree(solTree), solTree})
                        if (verify(cand)) return cand;
                    conds.resize(condMark);
                }
            }
        }
    }
    // Round 600 (heavy pass, item 4 part 38): extraction/interface
    // -- shift / exponential-gauge preprocessing in dsolve2Var.
    // The linvar_other refusals left after round 598 still contain
    // equations that are a known family in disguise: shifted Euler
    // ((x-2)^2 y'' + 5(x-2) y' + 4y = 0), Airy with a constant
    // first-derivative term (y'' - y' + x y = 0, gauge mu = 1/2
    // then shift), Kummer shapes whose other gauge root moves the
    // Frobenius parameter off an integer, and similar. For
    // polynomial A, B, C (degree <= 6) and g = 0, candidate
    // transforms are generated from the coefficients themselves:
    // shifts r that depress A, B or C (kill the subleading
    // coefficient) or sit at a root of A, and gauges y = e^(mu x) u
    // with mu killing the leading coefficient of B, a root of the
    // leading-coefficient quadratic a_top mu^2 + b_top mu + c_top
    // (kills the top coefficient of C'), a root of the constant
    // quadratic a0 mu^2 + b0 mu + c0 (kills the constant term of
    // C'), or mu = -b0/(2 a0) (kills the constant term of B');
    // gauge+shift and shift+gauge combinations are also tried.
    // Each transformed equation goes through dsolve2Var itself
    // (one recursion level only, at most 12 candidates, and only
    // where the nonzero-coefficient count does not grow by more
    // than one), the solution is mapped back (Y(x-r), e^(mu x) Y),
    // inner conditions are rewritten in x-r, and acceptance is
    // only after residual verification of the full general
    // solution against the original equation. Shift and gauge are
    // bijections on solutions, so generality is preserved.
    // Domain/branch: where the printed form is defined and the
    // printed (transformed) conditions hold; parametric
    // denominators print as != 0 and parametric discriminants as
    // >= 0. Runs only where every earlier path refused, so earlier
    // forms stay byte-identical.
    {
        static thread_local int transformDepth = 0;
        std::vector<Id> ta, tb, tc;
        if (transformDepth == 0 &&
            (isC(g, 0) || boundVal(g) == 0.0) &&
            polyCoefExprUpTo(A, ta, 6) &&
            polyCoefExprUpTo(B, tb, 6) &&
            polyCoefExprUpTo(C, tc, 6)) {
            auto isZero = [&](Id e) {
                return isC(e, 0) || boundVal(e) == 0.0;
            };
            auto lean = [&](Id e) {
                return leanTree(simplifyTree(e));
            };
            using Coefs = std::vector<Id>;
            auto coef = [&](const Coefs& c, int k) {
                return k >= 0 &&
                               static_cast<std::size_t>(k) < c.size()
                           ? c[static_cast<std::size_t>(k)]
                           : cst(0);
            };
            auto degree = [&](const Coefs& c) {
                int d = -1;
                for (int k = 0; k <= 6; ++k)
                    if (!isZero(coef(c, k))) d = k;
                return d;
            };
            auto nzCount = [&](const Coefs& a, const Coefs& b,
                               const Coefs& c) {
                int n = 0;
                for (const Coefs* v : {&a, &b, &c})
                    for (int k = 0; k <= 6; ++k)
                        if (!isZero(coef(*v, k))) ++n;
                return n;
            };
            const int baseNz = nzCount(ta, tb, tc);
            struct Cand {
                Id A2, B2, C2, r, mu;
                bool hasR, hasMu;
                std::vector<std::pair<int, Id>> extra;
            };
            std::vector<Cand> cands;
            auto addCand = [&](Id A2, Id B2, Id C2, Id r, Id mu,
                               bool hasR, bool hasMu,
                               std::vector<std::pair<int, Id>> extra) {
                if (cands.size() >= 12) return;
                A2 = simplifyTree(A2);
                B2 = simplifyTree(B2);
                C2 = simplifyTree(C2);
                if (isZero(A2)) return;
                if (sameTree(A2, A) && sameTree(B2, B) &&
                    sameTree(C2, C))
                    return;
                Coefs pa, pb, pc;
                if (!polyCoefExprUpTo(A2, pa, 6) ||
                    !polyCoefExprUpTo(B2, pb, 6) ||
                    !polyCoefExprUpTo(C2, pc, 6))
                    return;
                if (nzCount(pa, pb, pc) > baseNz + 1) return;
                for (const Cand& o : cands)
                    if (sameTree(o.A2, A2) && sameTree(o.B2, B2) &&
                        sameTree(o.C2, C2))
                        return;
                cands.push_back({A2, B2, C2, r, mu, hasR, hasMu,
                                 std::move(extra)});
            };
            // Candidate shifts / gauges for a coefficient triple.
            using ValList =
                std::vector<std::pair<Id,
                                      std::vector<std::pair<int, Id>>>>;
            auto shiftsOf = [&](const Coefs& a, const Coefs& b,
                                const Coefs& c) {
                ValList out;
                auto push = [&](Id r,
                                std::vector<std::pair<int, Id>> ex) {
                    r = simplifyTree(r);
                    if (isZero(r)) return;
                    for (auto& o : out)
                        if (sameTree(o.first, r)) return;
                    out.push_back({r, std::move(ex)});
                };
                for (const Coefs* v : {&a, &b, &c}) {
                    const int d = degree(*v);
                    if (d < 1) continue;
                    const Id lead = coef(*v, d);
                    std::vector<std::pair<int, Id>> ex;
                    if (!std::isfinite(boundVal(lead)))
                        ex.push_back({0, lead});
                    push(dv(ng(coef(*v, d - 1)),
                            mul(cst(d), lead)),
                         ex);
                }
                if (degree(a) == 2) {
                    const Id a2 = coef(a, 2), a1 = coef(a, 1),
                             a0 = coef(a, 0);
                    const Id disc = lean(sub(mul(a1, a1),
                                             mul(cst(4),
                                                 mul(a2, a0))));
                    const double dvv = boundVal(disc);
                    if (!(std::isfinite(dvv) && dvv < 0.0)) {
                        std::vector<std::pair<int, Id>> ex;
                        if (!std::isfinite(boundVal(a2)))
                            ex.push_back({0, a2});
                        if (!std::isfinite(dvv))
                            ex.push_back({1, disc});
                        const Id sq = lean(mk(Op::Sqrt, disc));
                        push(dv(add(ng(a1), sq),
                                mul(cst(2), a2)), ex);
                        push(dv(sub(ng(a1), sq),
                                mul(cst(2), a2)), ex);
                    }
                }
                return out;
            };
            auto gaugesOf = [&](const Coefs& a, const Coefs& b,
                                const Coefs& c) {
                ValList out;
                auto push = [&](Id mu,
                                std::vector<std::pair<int, Id>> ex) {
                    mu = simplifyTree(mu);
                    if (isZero(mu)) return;
                    for (auto& o : out)
                        if (sameTree(o.first, mu)) return;
                    out.push_back({mu, std::move(ex)});
                };
                auto quad = [&](Id qa, Id qb, Id qc) {
                    if (isZero(qa)) {
                        if (isZero(qb)) return;
                        std::vector<std::pair<int, Id>> ex;
                        if (!std::isfinite(boundVal(qb)))
                            ex.push_back({0, qb});
                        push(dv(ng(qc), qb), ex);
                        return;
                    }
                    const Id disc = lean(sub(mul(qb, qb),
                                             mul(cst(4),
                                                 mul(qa, qc))));
                    const double dvv = boundVal(disc);
                    if (std::isfinite(dvv) && dvv < 0.0) return;
                    std::vector<std::pair<int, Id>> ex;
                    if (!std::isfinite(boundVal(qa)))
                        ex.push_back({0, qa});
                    if (!std::isfinite(dvv))
                        ex.push_back({1, disc});
                    const Id sq = lean(mk(Op::Sqrt, disc));
                    push(dv(add(ng(qb), sq), mul(cst(2), qa)), ex);
                    push(dv(sub(ng(qb), sq), mul(cst(2), qa)), ex);
                };
                const int da = degree(a), db = degree(b),
                          dc = degree(c);
                if (da >= 0 && db == da) {
                    const Id lead = coef(a, da);
                    std::vector<std::pair<int, Id>> ex;
                    if (!std::isfinite(boundVal(lead)))
                        ex.push_back({0, lead});
                    push(dv(ng(coef(b, db)), mul(cst(2), lead)),
                         ex);
                }
                const int D = std::max({da, db, dc});
                if (D >= 0)
                    quad(coef(a, D), coef(b, D), coef(c, D));
                quad(coef(a, 0), coef(b, 0), coef(c, 0));
                if (!isZero(coef(a, 0))) {
                    std::vector<std::pair<int, Id>> ex;
                    if (!std::isfinite(boundVal(coef(a, 0))))
                        ex.push_back({0, coef(a, 0)});
                    push(dv(ng(coef(b, 0)),
                            mul(cst(2), coef(a, 0))),
                         ex);
                }
                return out;
            };
            auto shifted = [&](Id e, Id r) {
                return simplifyTree(substVar(e, 0, add(X, r)));
            };
            auto gauged = [&](Id A0, Id B0, Id C0, Id mu,
                              Id& A2, Id& B2, Id& C2) {
                A2 = A0;
                B2 = simplifyTree(add(B0, mul(mul(cst(2), mu),
                                              A0)));
                C2 = simplifyTree(add(
                    C0, add(mul(mul(mu, mu), A0), mul(mu, B0))));
            };
            const ValList shifts = shiftsOf(ta, tb, tc);
            const ValList gauges = gaugesOf(ta, tb, tc);
            for (auto& [r, ex] : shifts)
                addCand(shifted(A, r), shifted(B, r),
                        shifted(C, r), r, cst(0), true, false, ex);
            for (auto& [mu, ex] : gauges) {
                Id A2, B2, C2;
                gauged(A, B, C, mu, A2, B2, C2);
                addCand(A2, B2, C2, cst(0), mu, false, true, ex);
            }
            // Gauge then shift, and shift then gauge.
            for (auto& [mu, ex] : gauges) {
                Id A2, B2, C2;
                gauged(A, B, C, mu, A2, B2, C2);
                Coefs pa, pb, pc;
                if (!polyCoefExprUpTo(A2, pa, 6) ||
                    !polyCoefExprUpTo(B2, pb, 6) ||
                    !polyCoefExprUpTo(C2, pc, 6))
                    continue;
                for (auto& [r, ex2] : shiftsOf(pa, pb, pc)) {
                    auto all = ex;
                    all.insert(all.end(), ex2.begin(), ex2.end());
                    addCand(shifted(A2, r), shifted(B2, r),
                            shifted(C2, r), r, mu, true, true,
                            all);
                }
            }
            for (auto& [r, ex] : shifts) {
                const Id A2 = shifted(A, r), B2 = shifted(B, r),
                         C2 = shifted(C, r);
                Coefs pa, pb, pc;
                if (!polyCoefExprUpTo(A2, pa, 6) ||
                    !polyCoefExprUpTo(B2, pb, 6) ||
                    !polyCoefExprUpTo(C2, pc, 6))
                    continue;
                for (auto& [mu, ex2] : gaugesOf(pa, pb, pc)) {
                    Id A3, B3, C3;
                    gauged(A2, B2, C2, mu, A3, B3, C3);
                    auto all = ex;
                    all.insert(all.end(), ex2.begin(), ex2.end());
                    addCand(A3, B3, C3, r, mu, true, true, all);
                }
            }
            for (const Cand& cand : cands) {
                conds.resize(condMark);
                ++transformDepth;
                const Id inner =
                    dsolve2Var(cand.A2, cand.B2, cand.C2, g);
                --transformDepth;
                if (inner == NIL) continue;
                const double rv = boundVal(cand.r);
                const Id xm = cand.hasR && std::isfinite(rv) &&
                                      rv < 0.0
                                  ? add(X, cst(-rv))
                                  : sub(X, cand.r);
                if (cand.hasR) {
                    for (std::size_t i = condMark;
                         i < conds.size(); ++i) {
                        conds[i].e = substVar(conds[i].e, 0, xm);
                        if (conds[i].kind == 3) {
                            conds[i].lo =
                                substVar(conds[i].lo, 0, xm);
                            conds[i].hi =
                                substVar(conds[i].hi, 0, xm);
                        }
                    }
                }
                for (auto& [kind, e] : cand.extra)
                    addCond(kind, e);
                Id sol = cand.hasR ? substVar(inner, 0, xm)
                                   : inner;
                if (cand.hasMu)
                    sol = mul(mk(Op::Exp, mul(cand.mu, X)), sol);
                sol = simplifyTree(foldExpLn(sol));
                // The inner form may be real only on one side of
                // x = r (ln(x-r), (x-r)^alpha), leaving fewer than
                // three finite verify points; the ln|u| / |u|^e
                // spelling has the same logarithmic derivative and
                // is the real general form on each side. Both
                // spellings are residual-verified before printing.
                std::function<Id(Id, bool)> absForm =
                    [&](Id e, bool powAbs) -> Id {
                    const Node nd = t[e];
                    if (nd.op == Op::Ln &&
                        t[nd.a].op != Op::Abs)
                        return mk(Op::Ln,
                                  mk(Op::Abs, absForm(nd.a, powAbs)));
                    if (powAbs && nd.op == Op::Pow &&
                        t[nd.a].op != Op::Abs)
                        return pw(mk(Op::Abs, absForm(nd.a, powAbs)),
                                  nd.b);
                    switch (nd.op) {
                        case Op::Add: case Op::Sub: case Op::Mul:
                        case Op::Div: case Op::Pow:
                            return mk(nd.op, absForm(nd.a, powAbs),
                                      absForm(nd.b, powAbs));
                        case Op::PowI:
                            return ipw(absForm(nd.a, powAbs), nd.n);
                        case Op::Neg: case Op::Sin: case Op::Cos:
                        case Op::Tan: case Op::Ln: case Op::Sqrt:
                        case Op::Abs: case Op::Atan: case Op::Sinh:
                        case Op::Cosh: case Op::Tanh: case Op::Asin:
                        case Op::Acos: case Op::Erf: case Op::Cbrt:
                            return mk(nd.op, absForm(nd.a, powAbs));
                        default: return e;
                    }
                };
                const Id solLn = simplifyTree(absForm(sol, false));
                const Id solAbs = simplifyTree(absForm(sol, true));
                for (Id s : {sol, leanTree(sol), solLn,
                             leanTree(solLn), solAbs,
                             leanTree(solAbs)})
                    if (verify(s)) return s;
                conds.resize(condMark);
            }
        }
    }

    // Round 601 (heavy pass, item 4 part 39): series pool opening
    // (Abbasi 4.7, Cat decision 16/12/2026) -- parity family.
    // A, C, g even polynomials and B an odd polynomial (or zero):
    // the equation is invariant under x -> -x, so with t = x^2
    // and y(x) = u(t), y' = 2x u', y'' = 2u' + 4t u'' gives
    //   4t A(t) u'' + (2A(t) + 2t B1(t)) u' + C(t) u = g(t),
    // where A(t), C(t), g(t) collect the even coefficients and
    // B = x B1(x^2). The t-equation goes back through dsolve2Var
    // itself (its A is odd, so this block cannot re-enter; a
    // depth guard is kept anyway) and t = x^2 is substituted in
    // the solution and in every inner condition. On an interval
    // not containing 0 this is the general solution: the two
    // u-solutions compose to the even solution and |x| times an
    // even function (the sqrt(t) Frobenius branch), i.e. the
    // even/odd pair up to the sign of x, absorbed by C1/C2 on
    // each side. Acceptance only after residual verification of
    // the full general solution against the original equation.
    // Domain/branch: x != 0 and where the printed (substituted)
    // conditions hold. Runs only where every earlier path
    // refused, so earlier forms stay byte-identical.
    {
        static thread_local int parityDepth = 0;
        std::vector<Id> pa, pb, pc, pg;
        auto isZero = [&](Id e) {
            return isC(e, 0) || boundVal(e) == 0.0;
        };
        auto coef = [&](const std::vector<Id>& c, int k) {
            return k >= 0 &&
                           static_cast<std::size_t>(k) < c.size()
                       ? c[static_cast<std::size_t>(k)]
                       : cst(0);
        };
        if (parityDepth == 0 &&
            polyCoefExprUpTo(A, pa, 6) &&
            polyCoefExprUpTo(B, pb, 6) &&
            polyCoefExprUpTo(C, pc, 6) &&
            polyCoefExprUpTo(g, pg, 6)) {
            bool parity = true;
            for (int k = 1; k <= 6; k += 2)
                parity = parity && isZero(coef(pa, k)) &&
                         isZero(coef(pc, k)) &&
                         isZero(coef(pg, k));
            for (int k = 0; k <= 6; k += 2)
                parity = parity && isZero(coef(pb, k));
            // A genuinely depends on x (constant A is the
            // constant-coefficient / Kummer scope already tried).
            bool aDep = false;
            for (int k = 2; k <= 6; k += 2)
                aDep = aDep || !isZero(coef(pa, k));
            if (parity && aDep) {
                auto evenPoly = [&](const std::vector<Id>& c) {
                    Id s = cst(0);
                    for (int k = 0; k <= 6; k += 2)
                        if (!isZero(coef(c, k)))
                            s = add(s, k == 0 ? coef(c, 0)
                                              : mul(coef(c, k),
                                                    ipw(X, k / 2)));
                    return leanTree(simplifyTree(s));
                };
                Id b1 = cst(0);
                for (int k = 1; k <= 6; k += 2)
                    if (!isZero(coef(pb, k)))
                        b1 = add(b1, k == 1 ? coef(pb, 1)
                                            : mul(coef(pb, k),
                                                  ipw(X, (k - 1) / 2)));
                b1 = leanTree(simplifyTree(b1));
                const Id At = evenPoly(pa);
                const Id A2 = leanTree(simplifyTree(
                    mul(mul(cst(4), X), At)));
                const Id B2 = leanTree(simplifyTree(add(
                    mul(cst(2), At),
                    mul(mul(cst(2), X), b1))));
                conds.resize(condMark);
                ++parityDepth;
                const Id inner = dsolve2Var(A2, B2, evenPoly(pc),
                                            evenPoly(pg));
                --parityDepth;
                if (inner != NIL) {
                    const Id x2 = ipw(X, 2);
                    for (std::size_t i = condMark;
                         i < conds.size(); ++i) {
                        conds[i].e = substVar(conds[i].e, 0, x2);
                        if (conds[i].kind == 3) {
                            conds[i].lo =
                                substVar(conds[i].lo, 0, x2);
                            conds[i].hi =
                                substVar(conds[i].hi, 0, x2);
                        }
                    }
                    addCond(0, X);  // x != 0
                    const Id sol = simplifyTree(
                        foldExpLn(substVar(inner, 0, x2)));
                    for (Id cand : {leanTree(sol), sol})
                        if (verify(cand)) return cand;
                }
                conds.resize(condMark);
            }
        }
    }
    // Round 602 (heavy pass, item 4 part 40): series pool --
    // complex hypergeometric family in dsolve2Var. The round-592
    // Riemann P block refuses bound discA <= 0 (complex roots of
    // A) or bound disc2 < 0 (complex-conjugate a, b); in the
    // Abbasi 4.7 refusals after round 601 that is 18 + 27 direct
    // cases plus 17 parity-transformed ones (the parity block
    // above recurses into this dispatch). Same shape: A
    // quadratic, B linear, C x-free, g = 0, with bound
    // discriminants of opposite sign pattern. Two routes, both
    // through the symbolic complex 2F1 node (round 508):
    //  (i) discA > 0, disc2 < 0: real z = (x - r1)/(r2 - r1) and
    //      real c as in round 592, a/b = S/2 +- i*tau with
    //      tau = sqrt(-disc2)/2; F(a, conj(a); c; z) is real on
    //      the real z axis, so the Re node is the solution and
    //      the Frobenius pair at z = 0 / z = 1 is built exactly
    //      as in round 592 (same exponent-difference guards).
    //  (ii) discA < 0: roots alpha +- i*beta, and with
    //      delta = sqrt(-discA) the Riemann variable is
    //      z = 1/2 - i*(2*a2*x + a1)/(2*delta) (so 1 - z is the
    //      conjugate of z for real x) and
    //      c = b1/(2*a2) + i*(2*a2*b0 - a1*b1)/(2*a2*delta);
    //      a, b are real (disc2 >= 0) or conjugate (disc2 < 0).
    //      A complex Frobenius solution Y (at z = 0, or at
    //      z = 1 when c is an integer) gives the real pair
    //      Re Y, Im Y -- conj(Y) solves the same real-coefficient
    //      equation. The pair can degenerate (Y real up to a
    //      constant phase, e.g. terminating F), which residual
    //      verification cannot see, so independence is checked
    //      numerically: |Wronskian| must clear a scaled
    //      threshold at some sample point. Complex power factors
    //      z^(1-c) / (1-z)^(c-a-b) are spelled through
    //      exp((u+iv)(ln|w| + i*atan2)) with principal atan2;
    //      z stays on the line Re z = 1/2, off the 2F1 cut
    //      [1, +inf) and off w = 0, so no domain condition is
    //      needed in route (ii). Route (i) keeps the round-592
    //      z-interval conditions. Acceptance only after residual
    //      verification of the full general solution. Runs only
    //      where every earlier path refused, so earlier forms
    //      stay byte-identical.
    if (isC(g, 0) || boundVal(g) == 0.0) {
        std::vector<Id> ha, hb, hc;
        if (polyCoefExprUpTo(A, ha, 2) &&
            polyCoefExprUpTo(B, hb, 1) &&
            polyCoefExprUpTo(C, hc, 0)) {
            auto coef = [&](const std::vector<Id>& c, std::size_t k) {
                return k < c.size() ? c[k] : cst(0);
            };
            const Id a2 = coef(ha, 2), a1 = coef(ha, 1),
                     a0 = coef(ha, 0), b1 = coef(hb, 1),
                     b0 = coef(hb, 0), c0 = coef(hc, 0);
            auto lean = [&](Id e) {
                return leanTree(simplifyTree(e));
            };
            const Id discA = lean(sub(mul(a1, a1),
                                      mul(cst(4), mul(a2, a0))));
            const Id S = lean(sub(dv(b1, a2), cst(1)));
            const Id disc2 = lean(sub(mul(S, S),
                                      mul(cst(4), dv(c0, a2))));
            const double dAv = boundVal(discA),
                         d2v = boundVal(disc2),
                         a2v = boundVal(a2);
            auto intState = [&](Id e) {
                const double v = boundVal(e);
                if (!std::isfinite(v)) return -1;
                return std::fabs(v - std::round(v)) < 1e-9 ? 1 : 0;
            };
            auto nonposInt = [&](Id e) {
                const double v = boundVal(e);
                return std::isfinite(v) && v <= 0.0 &&
                       std::fabs(v - std::round(v)) < 1e-9;
            };
            // Complex Frobenius factor w^(er + i*ei), w = wr + i*wi
            // (x-dependent), exponent x-free: returns {Re, Im}.
            auto cpow = [&](Id wr, Id wi, Id er, Id ei) {
                const Id L = lean(mul(cst(0.5), mk(Op::Ln, lean(add(
                    mul(wr, wr), mul(wi, wi))))));
                const Id th = mk(Op::Atan2, wi, wr);
                const Id mag = mk(Op::Exp, lean(sub(mul(er, L),
                                                    mul(ei, th))));
                const Id ph = lean(add(mul(ei, L), mul(er, th)));
                return std::pair<Id, Id>{
                    lean(mul(mag, mk(Op::Cos, ph))),
                    lean(mul(mag, mk(Op::Sin, ph)))};
            };
            struct Pair { Id y1, y2; int dom; Id z; };
            std::vector<Pair> pairs;
            if (std::isfinite(a2v) && a2v != 0.0 &&
                std::isfinite(dAv) && std::isfinite(d2v) &&
                dAv > 0.0 && d2v < 0.0) {
                // Route (i): real roots, conjugate a/b.
                const Id sqrtA = lean(mk(Op::Sqrt, discA));
                const Id r1 = lean(dv(sub(ng(a1), sqrtA),
                                      mul(cst(2), a2)));
                const Id Dd = lean(dv(sqrtA, a2));
                const Id z = lean(dv(sub(X, r1), Dd));
                const Id ch = lean(ng(dv(add(mul(b1, r1), b0),
                                         mul(a2, Dd))));
                const Id sr = lean(mul(cst(0.5), S));
                const Id tau = lean(mul(cst(0.5),
                                        mk(Op::Sqrt, ng(disc2))));
                auto F = [&](Id ar, Id cr, Id zz) {
                    return schypNode({ar, tau, ar, ng(tau), cr,
                                      cst(0)},
                                     zz, cst(0), 1);
                };
                const Id F0 = F(sr, ch, z);
                if (intState(ch) != 1 && !nonposInt(ch) &&
                    !nonposInt(sub(cst(2), ch))) {
                    const Id F2 = F(lean(add(sub(sr, ch), cst(1))),
                                    lean(sub(cst(2), ch)), z);
                    const Id e0 = lean(sub(cst(1), ch));
                    pairs.push_back({F0, mul(pw(z, e0), F2), 0, z});
                    pairs.push_back(
                        {F0, mul(pw(ng(z), e0), F2), 2, z});
                }
                const Id e1 = lean(sub(ch, S));
                if (intState(e1) != 1 && !nonposInt(ch) &&
                    !nonposInt(add(e1, cst(1)))) {
                    const Id F1 = F(lean(sub(ch, sr)),
                                    lean(add(e1, cst(1))),
                                    sub(cst(1), z));
                    pairs.push_back(
                        {F0, mul(pw(sub(cst(1), z), e1), F1), 0, z});
                    pairs.push_back(
                        {F0, mul(pw(sub(z, cst(1)), e1), F1), 3, z});
                }
                // Infinity basis as last fallback (c and c-a-b
                // both integers, a-b = 2i*tau never integer):
                // Y = z^(-a) F(a, a-c+1; a-b+1; 1/z), real pair
                // Re Y, Im Y, domain |1/z| <= 1.
                {
                    const Id ar2 = sr, ai2 = tau;
                    const Id Fre = schypNode(
                        {ar2, ai2, lean(add(sub(sr, ch), cst(1))),
                         tau, cst(1), lean(mul(cst(2), tau))},
                        dv(cst(1), z), cst(0), 1);
                    const Id Fim = schypNode(
                        {ar2, ai2, lean(add(sub(sr, ch), cst(1))),
                         tau, cst(1), lean(mul(cst(2), tau))},
                        dv(cst(1), z), cst(0), 2);
                    const auto [pr, pi] =
                        cpow(z, cst(0), ng(sr), ng(tau));
                    pairs.push_back(
                        {lean(sub(mul(pr, Fre), mul(pi, Fim))),
                         lean(add(mul(pr, Fim), mul(pi, Fre))),
                         4, z});
                }
            } else if (std::isfinite(a2v) && a2v != 0.0 &&
                       std::isfinite(dAv) && std::isfinite(d2v) &&
                       dAv < 0.0) {
                // Route (ii): complex roots, z on Re z = 1/2.
                const Id delta = lean(mk(Op::Sqrt, ng(discA)));
                const Id zi = lean(ng(dv(
                    add(mul(mul(cst(2), a2), X), a1),
                    mul(cst(2), delta))));
                const Id zr = cst(0.5);
                const Id cr = lean(dv(b1, mul(cst(2), a2)));
                const Id ci = lean(dv(
                    sub(mul(mul(cst(2), a2), b0), mul(a1, b1)),
                    mul(mul(cst(2), a2), delta)));
                // a = ar + i*ai, b = br + i*bi.
                Id ar, ai, br, bi;
                if (d2v >= 0.0) {
                    const Id sq = lean(mk(Op::Sqrt, disc2));
                    ar = lean(mul(cst(0.5), add(S, sq)));
                    br = lean(mul(cst(0.5), sub(S, sq)));
                    ai = bi = cst(0);
                } else {
                    ar = br = lean(mul(cst(0.5), S));
                    ai = lean(mul(cst(0.5),
                                  mk(Op::Sqrt, ng(disc2))));
                    bi = ng(ai);
                }
                auto Ypair = [&](const std::array<Id, 6>& p,
                                 Id wr, Id wi, bool hasFactor,
                                 Id er, Id ei) {
                    const Id Fre = schypNode(p, wr, wi, 1);
                    const Id Fim = schypNode(p, wr, wi, 2);
                    if (!hasFactor) {
                        pairs.push_back({Fre, Fim, -1, cst(0)});
                        return;
                    }
                    const auto [pr, pi] = cpow(wr, wi, er, ei);
                    pairs.push_back(
                        {lean(sub(mul(pr, Fre), mul(pi, Fim))),
                         lean(add(mul(pr, Fim), mul(pi, Fre))),
                         -1, cst(0)});
                };
                // Frobenius at z = 0: Y = F(a,b;c;z) when c is
                // not a non-positive integer (c complex with
                // ci != 0 is never an integer), and the second
                // solution z^(1-c) F(a-c+1,b-c+1;2-c;z) when
                // 2-c is not a non-positive integer; either
                // one's Re/Im pair may be the independent one
                // (the Wronskian guard below decides). The
                // z = 1 Frobenius form (1-z)^(c-a-b) with
                // c-a-b = (cr - S) + i*ci, base conj(z), is the
                // last fallback.
                const double civ = boundVal(ci);
                const bool cReal = civ == 0.0;
                if (!cReal || !nonposInt(cr))
                    Ypair({ar, ai, br, bi, cr, ci}, zr, zi,
                          false, cst(0), cst(0));
                if (!cReal || !nonposInt(sub(cst(2), cr)))
                    Ypair({lean(add(sub(ar, cr), cst(1))),
                           lean(sub(ai, ci)),
                           lean(add(sub(br, cr), cst(1))),
                           lean(sub(bi, ci)),
                           lean(sub(cst(2), cr)), ng(ci)},
                          zr, zi, true, lean(sub(cst(1), cr)),
                          ng(ci));
                const Id e1r = lean(sub(cr, S));
                if (!cReal || !nonposInt(add(e1r, cst(1))))
                    Ypair({lean(sub(cr, ar)), lean(sub(ci, ai)),
                           lean(sub(cr, br)), lean(sub(ci, bi)),
                           lean(add(e1r, cst(1))), ci},
                          zr, ng(zi), true, e1r, ci);
            }
            for (const Pair& pr : pairs) {
                conds.resize(condMark);
                if (pr.dom == 0)
                    addCond(3, pr.z, cst(0), cst(1));
                else if (pr.dom == 2)
                    addCond(1, ng(pr.z));
                else if (pr.dom == 3)
                    addCond(1, sub(pr.z, cst(1)));
                else if (pr.dom == 4)
                    addCond(3, dv(cst(1), pr.z), cst(-1), cst(1));
                // Independence guard: scaled Wronskian at some
                // sample point (route (ii) Re/Im degeneracy and
                // any Frobenius collapse are invisible to the
                // residual check alone).
                const Id d1 = diff(pr.y1), d2 = diff(pr.y2);
                bool indep = false;
                for (long double xv :
                     {0.3L, 0.7L, 1.1L, 1.7L, -0.43L, 2.63L}) {
                    const long double y1v = evalAtL(pr.y1, xv),
                                      y2v = evalAtL(pr.y2, xv),
                                      d1v = evalAtL(d1, xv),
                                      d2v2 = evalAtL(d2, xv);
                    if (!std::isfinite(y1v) || !std::isfinite(y2v) ||
                        !std::isfinite(d1v) || !std::isfinite(d2v2))
                        continue;
                    const long double W = y1v * d2v2 - y2v * d1v;
                    const long double scale =
                        std::max({1.0L, std::fabs(y1v * d2v2),
                                  std::fabs(y2v * d1v)});
                    if (std::fabs(W) > 1e-6L * scale) {
                        indep = true;
                        break;
                    }
                }
                if (!indep) continue;
                const Id sol = simplifyTree(add(
                    mul(param("C1"), pr.y1),
                    mul(param("C2"), pr.y2)));
                for (Id cand : {leanTree(sol), sol})
                    if (verify(cand)) return cand;
            }
            conds.resize(condMark);
        }
    }
    // Round 603 (heavy pass, item 4 part 41): rational-function
    // coefficients in dsolve2Var. A scan of the 779 linear
    // refusals left in the Abbasi 4.7 series pool after round 602
    // found 57 with A, B, C (or g) rational in x -- e.g.
    // y'' - y'/(2x) + y/(4x) = 0, y'' + 3y'/x - 2y = 0 -- refused
    // only because every family below gates on polynomial
    // coefficients, while the denominator-cleared equation
    // (2x y'' - y' + y/2 = 0, x y'' + 3y' - 2x y = 0) is a known
    // Bessel/Kummer/hypergeometric shape. When A, B, C are
    // rational functions in x (polynomial numerator/denominator,
    // x-free coefficients, parameters allowed) and at least one
    // denominator is non-constant -- g rational too, or arbitrary
    // elementary g simply multiplied through -- clear the
    // distinct denominators (up to a constant factor), drop a
    // common monomial factor, and recurse once on the polynomial
    // equation; the cleared coefficients are polynomial, so the
    // recursion cannot re-trigger. Acceptance is the recursive
    // call's residual verification against the cleared equation,
    // which agrees with the original wherever the denominators
    // are nonzero; those print as != 0 conditions. This block
    // runs only where every earlier path refused, so earlier
    // forms stay byte-identical -- in particular the round-588
    // depression route, whose inner equation has a rational
    // invariant, suppresses clearing (ratClearSuppress) so it
    // cannot shadow a leaner family form (x y'' + y' + x y = 0
    // must stay C1*besselj(0,x) + C2*bessely(0,x), not the
    // depressed x^-0.5*(x^0.5*(...)) spelling).
    if (ratClearSuppress == 0) {
        using Poly = std::vector<Id>;
        auto isZeroC = [&](Id e) {
            return isC(e, 0) || boundVal(e) == 0.0;
        };
        auto trim = [&](Poly& p) {
            while (p.size() > 1 && isZeroC(p.back())) p.pop_back();
            if (p.empty()) p.push_back(cst(0));
        };
        auto padd = [&](const Poly& p, const Poly& q, int sign) {
            Poly r(std::max(p.size(), q.size()), cst(0));
            for (std::size_t i = 0; i < r.size(); ++i) {
                const Id a = i < p.size() ? p[i] : cst(0);
                const Id b = i < q.size() ? q[i] : cst(0);
                r[i] = simplifyTree(sign > 0 ? add(a, b) : sub(a, b));
            }
            trim(r);
            return r;
        };
        std::function<bool(const Poly&, const Poly&, Poly&)> pmul =
            [&](const Poly& p, const Poly& q, Poly& r) {
                if (p.size() + q.size() > 20) return false;
                r.assign(p.size() + q.size() - 1, cst(0));
                for (std::size_t i = 0; i < p.size(); ++i)
                    for (std::size_t j = 0; j < q.size(); ++j)
                        r[i + j] = simplifyTree(
                            add(r[i + j], mul(p[i], q[j])));
                trim(r);
                return true;
            };
        std::function<bool(Id, Poly&, Poly&, int)> ratParts =
            [&](Id e, Poly& num, Poly& den, int depth) -> bool {
            if (depth > 24) return false;
            if (!t[e].hasX) {
                num = {e};
                den = {cst(1)};
                return true;
            }
            Poly c;
            if (polyCoefExprUpTo(e, c, 12)) {
                num = c;
                trim(num);
                den = {cst(1)};
                return true;
            }
            const Node nd = t[e];
            Poly n1, d1, n2, d2;
            switch (nd.op) {
                case Op::Neg:
                    if (!ratParts(nd.a, num, den, depth + 1))
                        return false;
                    for (Id& cf : num) cf = ng(cf);
                    return true;
                case Op::Add: case Op::Sub:
                    if (!ratParts(nd.a, n1, d1, depth + 1) ||
                        !ratParts(nd.b, n2, d2, depth + 1))
                        return false;
                    {
                        Poly t1, t2;
                        if (!pmul(n1, d2, t1) || !pmul(n2, d1, t2) ||
                            !pmul(d1, d2, den))
                            return false;
                        num = padd(t1, t2, nd.op == Op::Add ? 1 : -1);
                    }
                    return true;
                case Op::Mul:
                    return ratParts(nd.a, n1, d1, depth + 1) &&
                           ratParts(nd.b, n2, d2, depth + 1) &&
                           pmul(n1, n2, num) && pmul(d1, d2, den);
                case Op::Div:
                    return ratParts(nd.a, n1, d1, depth + 1) &&
                           ratParts(nd.b, n2, d2, depth + 1) &&
                           pmul(n1, d2, num) && pmul(d1, n2, den);
                case Op::PowI: case Op::Pow: {
                    int n;
                    if (nd.op == Op::PowI) n = nd.n;
                    else {
                        if (t[nd.b].op != Op::Const ||
                            t[nd.b].v != std::floor(t[nd.b].v) ||
                            t[nd.b].v > 8.0L || t[nd.b].v < -8.0L)
                            return false;
                        n = static_cast<int>(t[nd.b].v);
                    }
                    if (!ratParts(nd.a, n1, d1, depth + 1))
                        return false;
                    Poly base = n >= 0 ? n1 : d1;
                    Poly baseD = n >= 0 ? d1 : n1;
                    num = {cst(1)};
                    den = {cst(1)};
                    for (int k = 0; k < (n >= 0 ? n : -n); ++k) {
                        Poly t1, t2;
                        if (!pmul(num, base, t1) ||
                            !pmul(den, baseD, t2))
                            return false;
                        num = t1;
                        den = t2;
                    }
                    return true;
                }
                default: return false;
            }
        };
        Poly nA, dA, nB, dB, nC, dC, nG, dG;
        const bool gRat = ratParts(g, nG, dG, 0);
        if (ratParts(A, nA, dA, 0) && ratParts(B, nB, dB, 0) &&
            ratParts(C, nC, dC, 0)) {
            // Distinct non-constant denominators, up to a constant
            // factor (den = k * listed, k x-free).
            std::vector<Poly> dens;
            auto matchDen = [&](const Poly& d, Id& k) {
                for (std::size_t i = 0; i < dens.size(); ++i) {
                    if (dens[i].size() != d.size()) continue;
                    Id ratio = NIL;
                    bool ok = true;
                    for (std::size_t j = 0; j < d.size(); ++j) {
                        if (isZeroC(dens[i][j]) != isZeroC(d[j])) {
                            ok = false;
                            break;
                        }
                        if (isZeroC(d[j])) continue;
                        // Round 621: identical parametric
                        // coefficients (a^4 vs a^4) do not
                        // simplify to a bound ratio, so the
                        // match failed and cleared() multiplied
                        // the numerator by its own denominator,
                        // solving a wrong equation whose residual
                        // verification still passed. Identical
                        // trees have ratio exactly 1, and ratio
                        // equality is tested up to simplification
                        // of r/ratio, not only bound values.
                        const Id r = sameTree(d[j], dens[i][j])
                                         ? cst(1)
                                         : simplifyTree(
                                               dv(d[j], dens[i][j]));
                        if (t[r].hasX) { ok = false; break; }
                        if (ratio == NIL) ratio = r;
                        else if (!sameTree(ratio, r) &&
                                 !(std::isfinite(boundVal(ratio)) &&
                                   boundVal(ratio) == boundVal(r)) &&
                                 !isC(simplifyTree(dv(r, ratio)),
                                      1)) {
                            ok = false;
                            break;
                        }
                    }
                    if (ok && ratio != NIL) {
                        k = ratio;
                        return static_cast<int>(i);
                    }
                }
                return -1;
            };
            for (const Poly* d : {&dA, &dB, &dC, gRat ? &dG : nullptr}) {
                if (!d || d->size() < 2) continue;
                Id k = NIL;
                if (matchDen(*d, k) < 0) dens.push_back(*d);
            }
            if (!dens.empty()) {
                auto cleared = [&](const Poly& num, const Poly& den,
                                   Poly& out) {
                    Id k = cst(1);
                    int m = -1;
                    if (den.size() >= 2) m = matchDen(den, k);
                    else k = den[0];
                    if (isZeroC(k)) return false;
                    Poly factor = {cst(1)};
                    for (std::size_t i = 0; i < dens.size(); ++i) {
                        if (static_cast<int>(i) == m) continue;
                        Poly t1;
                        if (!pmul(factor, dens[i], t1)) return false;
                        factor = t1;
                    }
                    Poly scaled = num;
                    for (Id& cf : scaled)
                        cf = simplifyTree(dv(cf, k));
                    return pmul(scaled, factor, out);
                };
                Poly cA, cB, cC, cG;
                bool ok = cleared(nA, dA, cA) && cleared(nB, dB, cB) &&
                          cleared(nC, dC, cC);
                Id g2 = NIL;
                if (ok && gRat) {
                    ok = cleared(nG, dG, cG);
                    if (ok) g2 = polyFromCoeffs(cG);
                } else if (ok) {
                    Poly D = {cst(1)};
                    for (const Poly& d : dens) {
                        Poly t1;
                        if (!pmul(D, d, t1)) { ok = false; break; }
                        D = t1;
                    }
                    if (ok)
                        g2 = simplifyTree(mul(g, polyFromCoeffs(D)));
                }
                if (ok && !(cA.size() == 1 && isZeroC(cA[0]))) {
                    // Drop a common monomial factor x^k.
                    auto trail = [&](const Poly& p) {
                        std::size_t k = 0;
                        while (k + 1 < p.size() && isZeroC(p[k])) ++k;
                        return k;
                    };
                    std::size_t k = std::min(
                        {trail(cA), trail(cB), trail(cC),
                         gRat ? trail(cG) : std::size_t(0)});
                    if (k > 0) {
                        auto shift = [&](Poly& p) {
                            p.erase(p.begin(),
                                    p.begin() + static_cast<long>(k));
                            trim(p);
                        };
                        shift(cA); shift(cB); shift(cC);
                        if (gRat) {
                            shift(cG);
                            g2 = polyFromCoeffs(cG);
                        }
                    }
                    const Id r = dsolve2Var(polyFromCoeffs(cA),
                                            polyFromCoeffs(cB),
                                            polyFromCoeffs(cC), g2);
                    // Round 621: also verify against the
                    // original (uncleared) equation, so any
                    // clearing mistake refuses instead of
                    // printing a solution of a wrong equation.
                    if (r != NIL && verify(r)) {
                        for (const Poly& d : dens)
                            addCond(0, polyFromCoeffs(d));
                        return r;
                    }
                    conds.resize(condMark);
                }
            }
        }
    }
    // Round 604 (heavy pass, item 4 part 42): series pool --
    // exponential change of independent variable in dsolve2Var.
    // Round 590's t = phi(x) block only closes when the
    // transformed equation has constant coefficients, so the
    // Abbasi 4.7 shapes with exp coefficients -- y'' + exp(-x) y
    // = 0, y'' + y' + exp(x) y = 0, y'' + x y' + exp(x) y = 0 --
    // still refused even though t = exp(+-x) turns them into
    // rational-coefficient equations in t (t Y'' + Y' + Y = 0,
    // Bessel; t^2 Y'' + ... Kummer/hypergeometric shapes) that
    // the families above already solve. For phi = exp(k x),
    // k in {1,-1,2,-2} (only when an Exp node is present in
    // A/B/C/g), form P1 = (A phi'' + B phi')/(A phi'^2),
    // P0 = C/(A phi'^2), rhs = g/(A phi'^2), rewrite x through
    // x = ln(t)/k, and require the results to be free of
    // transcendental nodes in t (rational/algebraic in t; the
    // exp(ln t) spellings are folded by foldExpLn/simplify).
    // The t-equation Y'' + P1 Y' + P0 Y = rhs goes back through
    // dsolve2Var once (static depth guard: the inner call cannot
    // re-enter this block), conditions it registers in t are
    // rewritten in phi(x), and t = phi(x) is substituted back.
    // Acceptance only after residual verification against the
    // original equation; phi is a bijection R -> (0,inf), so
    // generality is preserved on the whole line. Runs only
    // where every earlier path refused, so earlier forms stay
    // byte-identical. Domain/branch: where the printed form is
    // defined and the printed conditions (in exp(k x)) hold.
    {
        static thread_local int expPhiDepth = 0;
        const bool hasExp = scanOp(A, Op::Exp) || scanOp(B, Op::Exp) ||
                            scanOp(C, Op::Exp) || scanOp(g, Op::Exp);
        if (expPhiDepth == 0 && hasExp) {
            conds.resize(condMark);
            auto algebraicInT = [&](Id e) {
                for (Op op : {Op::Exp, Op::Ln, Op::Sin, Op::Cos,
                              Op::Tan, Op::Sinh, Op::Cosh, Op::Tanh,
                              Op::Asin, Op::Acos, Op::Atan, Op::Erf,
                              Op::Int, Op::Dirac, Op::Pw})
                    if (scanOp(e, op)) return false;
                return !hasVarY(e);
            };
            for (double k : {1.0, -1.0, 2.0, -2.0}) {
                const Id phi = mk(Op::Exp, mul(cst(k), X));
                const Id inv = dv(mk(Op::Ln, X), cst(k));
                const Id phi1 = diff(phi);
                const Id phi2 = diff(phi1);
                const Id den = mul(A, mul(phi1, phi1));
                auto rewrite = [&](Id e) {
                    return leanTree(simplifyTree(foldExpLn(
                        simplifyTree(substVar(e, 0, inv)))));
                };
                const Id P1 = rewrite(dv(add(mul(A, phi2),
                                             mul(B, phi1)), den));
                const Id P0 = rewrite(dv(C, den));
                const Id rhs = (isC(g, 0) || boundVal(g) == 0.0)
                                   ? cst(0)
                                   : rewrite(dv(g, den));
                if (!algebraicInT(P1) || !algebraicInT(P0) ||
                    !algebraicInT(rhs))
                    continue;
                const std::size_t mark = conds.size();
                ++expPhiDepth;
                const Id Y = dsolve2Var(cst(1), P1, P0, rhs);
                --expPhiDepth;
                if (Y == NIL || scanOp(Y, Op::Int) || hasVarY(Y)) {
                    conds.resize(mark);
                    continue;
                }
                for (std::size_t i = mark; i < conds.size(); ++i) {
                    conds[i].e = substVar(conds[i].e, 0, phi);
                    if (conds[i].lo)
                        conds[i].lo = substVar(conds[i].lo, 0, phi);
                    if (conds[i].hi)
                        conds[i].hi = substVar(conds[i].hi, 0, phi);
                }
                const Id sol0 = substVar(Y, 0, phi);
                const Id sol = simplifyTree(foldExpLn(sol0));
                for (Id cand :
                     {leanTree(sol), sol, leanTree(sol0), sol0})
                    if (verify(cand)) return cand;
                conds.resize(mark);
            }
        }
    }
    // Round 606 (heavy pass, item 4 part 44): series pool --
    // algebraic change of independent variable in dsolve2Var,
    // generalising round 604's exp(k x) block. Round 590's
    // t = phi(x) block only closes when the transformed equation
    // has constant coefficients, and round 601's parity block
    // needs A/C/g even and B odd with A depending on x; a scan
    // of the 739 Abbasi 4.7 refusals left after round 604 found
    // 53 whose transformed equation under t = 1/x (35), t = x^2
    // (16) or t = 1/(1+x) (4) is rational-coefficient in t and
    // closes through the families above (e.g. x^2 y'' + (3x-1) y'
    // + y = 0 becomes Y'' + (t-1)/t Y' + Y/t^2 = 0 in t = 1/x,
    // and y'' + 3x y' + (2x^2+4) y = 0 becomes rational in
    // t = x^2). For phi in {1/x, x^2, 1/(1+x), 1/(1-x)} with
    // polynomial/rational (transcendental-free) A/B/C/g, form
    // P1 = (A phi'' + B phi')/(A phi'^2), P0 = C/(A phi'^2),
    // rhs = g/(A phi'^2), rewrite x through the inverse branch,
    // and require the results rational in t (no transcendental,
    // sqrt/cbrt/abs or fractional-power nodes). The t-equation
    // Y'' + P1 Y' + P0 Y = rhs goes back through dsolve2Var once
    // (static depth guard: the inner call cannot re-enter this
    // block; round 603's denominator clearing inside it is how
    // most of these close), conditions it registers in t are
    // rewritten in phi(x), phi' != 0 prints as a condition, and
    // t = phi(x) is substituted back. Acceptance only after
    // residual verification against the original equation; phi
    // is a bijection on each interval where phi' != 0 (x > 0 or
    // x < 0 for t = x^2), so generality is preserved there.
    // Runs only where every earlier path refused, so earlier
    // forms stay byte-identical. Domain/branch: an interval
    // where phi' != 0 and the printed conditions (in phi(x))
    // hold.
    {
        static thread_local int algPhiDepth = 0;
        auto noTrans = [&](Id e) {
            for (Op op : {Op::Exp, Op::Ln, Op::Sin, Op::Cos,
                          Op::Tan, Op::Sinh, Op::Cosh, Op::Tanh,
                          Op::Asin, Op::Acos, Op::Atan, Op::Erf,
                          Op::Int, Op::Dirac, Op::Pw})
                if (scanOp(e, op)) return false;
            return !hasVarY(e);
        };
        if (algPhiDepth == 0 && noTrans(A) && noTrans(B) &&
            noTrans(C) && noTrans(g) &&
            (t[A].hasX || t[B].hasX || t[C].hasX || t[g].hasX)) {
            conds.resize(condMark);
            auto rationalInT = [&](Id e) {
                if (!noTrans(e)) return false;
                for (Op op : {Op::Sqrt, Op::Cbrt, Op::Abs})
                    if (scanOp(e, op)) return false;
                std::vector<Id> stack{e};
                std::unordered_set<Id> seen;
                while (!stack.empty()) {
                    const Id cur = stack.back();
                    stack.pop_back();
                    if (cur == NIL || !seen.insert(cur).second)
                        continue;
                    const Node nd = t[cur];
                    if (nd.op == Op::Pow &&
                        (t[nd.b].op != Op::Const ||
                         t[nd.b].v != std::floor(t[nd.b].v)))
                        return false;
                    if (nd.a != NIL) stack.push_back(nd.a);
                    if (nd.b != NIL) stack.push_back(nd.b);
                }
                return true;
            };
            // Fold sqrt(u)^2 -> u and sqrt(u)*sqrt(u) -> u, which
            // simplifyTree leaves spelled out; the t = x^2 rewrite
            // below needs them gone to see the result is rational.
            std::function<Id(Id)> foldSqrt = [&](Id e) -> Id {
                const Node nd = t[e];
                if ((nd.op == Op::PowI ||
                     (nd.op == Op::Pow && t[nd.b].op == Op::Const &&
                      t[nd.b].v == std::floor(t[nd.b].v) &&
                      std::fabs(t[nd.b].v) <= 12.0L)) &&
                    t[nd.a].op == Op::Sqrt) {
                    const int n = nd.op == Op::PowI
                                      ? nd.n
                                      : static_cast<int>(t[nd.b].v);
                    const Id u = t[nd.a].a;
                    if (n % 2 == 0) return ipw(u, n / 2);
                    return mul(ipw(u, (n - 1) / 2), nd.a);
                }
                if (nd.op == Op::Mul) {
                    // Distribute a sqrt factor over a sum, and
                    // pair up sqrt(u) factors in the flattened
                    // product: (6 sqrt(t) - 4t sqrt(t)) sqrt(t)
                    // and 8t sqrt(t) sqrt(t) both become rational.
                    const Id sum = (t[nd.a].op == Op::Add ||
                                    t[nd.a].op == Op::Sub)
                                       ? nd.a
                                       : (t[nd.b].op == Op::Add ||
                                                  t[nd.b].op ==
                                                      Op::Sub
                                              ? nd.b
                                              : NIL);
                    if (sum != NIL) {
                        const Id f = sum == nd.a ? nd.b : nd.a;
                        if (scanOp(f, Op::Sqrt))
                            return foldSqrt(mk(
                                t[sum].op,
                                mul(t[sum].a, f),
                                mul(t[sum].b, f)));
                    }
                    std::vector<Id> fac;
                    std::function<void(Id)> flat = [&](Id v) {
                        if (t[v].op == Op::Mul) {
                            flat(t[v].a);
                            flat(t[v].b);
                        } else
                            fac.push_back(foldSqrt(v));
                    };
                    flat(e);
                    bool paired = false;
                    for (std::size_t i = 0; i < fac.size(); ++i) {
                        if (t[fac[i]].op != Op::Sqrt) continue;
                        for (std::size_t j = i + 1; j < fac.size();
                             ++j)
                            if (t[fac[j]].op == Op::Sqrt &&
                                t[fac[j]].a == t[fac[i]].a) {
                                fac[i] = t[fac[i]].a;
                                fac.erase(fac.begin() +
                                          static_cast<long>(j));
                                paired = true;
                                break;
                            }
                    }
                    if (paired) {
                        Id r = fac[0];
                        for (std::size_t i = 1; i < fac.size(); ++i)
                            r = mul(r, fac[i]);
                        return foldSqrt(r);
                    }
                    return mul(foldSqrt(nd.a), foldSqrt(nd.b));
                }
                switch (nd.op) {
                    case Op::Add: case Op::Sub: case Op::Mul:
                    case Op::Div: case Op::Pow: case Op::Atan2:
                        return mk(nd.op, foldSqrt(nd.a),
                                  foldSqrt(nd.b));
                    case Op::PowI:
                        return ipw(foldSqrt(nd.a), nd.n);
                    case Op::Neg: case Op::Sin: case Op::Cos:
                    case Op::Tan: case Op::Ln: case Op::Sqrt:
                    case Op::Abs: case Op::Atan: case Op::Sinh:
                    case Op::Cosh: case Op::Tanh: case Op::Asin:
                    case Op::Acos: case Op::Erf: case Op::Cbrt:
                        return mk(nd.op, foldSqrt(nd.a));
                    default: return e;
                }
            };
            struct AlgPhi { Id phi, inv, sing; bool square;
                            bool extra = false;
                            double root = 0.0; };
            // Round 623 (heavy pass, item 4 part 61): series
            // pool -- Moebius changes of variable in the same
            // block. The four candidates above only move the
            // singular points 0, +-1; equations whose finite
            // singular points sit at +-2, +-3 or in a pair
            // (x-1)/(x+1) etc. stay Heun-shaped in every tried
            // variable even when a Moebius map sending those
            // points to 0/1/inf makes the t-equation a known
            // family (hypergeometric/Kummer/Bessel). Extra
            // candidates are tried only after the original
            // four (earlier forms byte-identical) and only
            // when the pole of phi is a root of A (the finite
            // singular point the map sends to infinity; a
            // Moebius map whose pole is an ordinary point
            // cannot simplify the singular structure) and the
            // transformed P1/P0/rhs are small trees
            // (<= 120 nodes each), so the refusal path does not
            // pay a full inner solve per candidate on shapes
            // that cannot close. Domain/branch: as above --
            // phi is a bijection on each interval where
            // phi' != 0 (the printed sing != 0 condition),
            // generality preserved there; acceptance only
            // after residual verification against the
            // original equation.
            const Id one = cst(1), two = cst(2), three = cst(3);
            const std::vector<AlgPhi> cands = {
                {dv(cst(1), X), dv(cst(1), X), X, false},
                {ipw(X, 2), mk(Op::Sqrt, X), X, true},
                {dv(cst(1), add(cst(1), X)),
                 sub(dv(cst(1), X), cst(1)), add(cst(1), X), false},
                {dv(cst(1), sub(cst(1), X)),
                 sub(cst(1), dv(cst(1), X)), sub(cst(1), X), false},
                {dv(one, add(two, X)),
                 sub(dv(one, X), two), add(two, X), false, true, -2.0},
                {dv(one, sub(two, X)),
                 sub(two, dv(one, X)), sub(two, X), false, true, 2.0},
                {dv(one, sub(X, one)),
                 add(one, dv(one, X)), sub(X, one), false, true, 1.0},
                {dv(one, add(three, X)),
                 sub(dv(one, X), three), add(three, X),
                 false, true, -3.0},
                {dv(one, sub(three, X)),
                 sub(three, dv(one, X)), sub(three, X),
                 false, true, 3.0},
                {dv(X, add(one, X)), dv(X, sub(one, X)),
                 add(one, X), false, true, -1.0},
                {dv(X, sub(one, X)), dv(X, add(one, X)),
                 sub(one, X), false, true, 1.0},
                {dv(sub(X, one), add(X, one)),
                 dv(add(one, X), sub(one, X)), add(X, one),
                 false, true, -1.0},
                {dv(add(X, one), sub(X, one)),
                 dv(add(X, one), sub(X, one)), sub(X, one),
                 false, true, 1.0},
                {dv(sub(one, X), add(one, X)),
                 dv(sub(one, X), add(one, X)), add(one, X),
                 false, true, -1.0},
                {dv(X, add(two, X)),
                 dv(mul(two, X), sub(one, X)), add(two, X),
                 false, true, -2.0},
                {dv(X, sub(two, X)),
                 dv(mul(two, X), add(one, X)), sub(two, X),
                 false, true, 2.0},
                {dv(sub(X, two), add(X, two)),
                 dv(mul(two, add(one, X)), sub(one, X)),
                 add(X, two), false, true, -2.0},
                {dv(sub(two, X), add(two, X)),
                 dv(mul(two, sub(one, X)), add(one, X)),
                 add(two, X), false, true, -2.0},
            };
            for (const AlgPhi& pc : cands) {
                if (pc.extra) {
                    const double ar = boundVal(simplifyTree(
                        substVar(A, 0, cst(pc.root))));
                    if (std::isfinite(ar)) {
                        const double sc =
                            std::fabs(boundVal(simplifyTree(
                                substVar(A, 0,
                                         cst(pc.root + 1))))) +
                            std::fabs(boundVal(simplifyTree(
                                substVar(A, 0,
                                         cst(pc.root - 1))))) +
                            1.0;
                        if (std::fabs(ar) > 1e-9 * sc) continue;
                    }
                }
                const Id phi1 = diff(pc.phi);
                const Id phi2 = diff(phi1);
                const Id den = mul(A, mul(phi1, phi1));
                auto rewrite = [&](Id e) {
                    if (!pc.square)
                        return leanTree(simplifyTree(foldSqrt(
                            foldExpLn(simplifyTree(
                                substVar(e, 0, pc.inv))))));
                    // t = x^2: P1/P0/rhs are even rational
                    // functions of x exactly when the parity
                    // pattern holds; rewrite x^(2k) -> t^k and
                    // x^(2k+1) -> t^k sqrt(t) on the simplified
                    // x-spelling, so no sqrt(t) survives then
                    // (substituting x = sqrt(t) first leaves
                    // sqrt(t) factors simplifyTree cannot cancel).
                    std::function<Id(Id)> halve = [&](Id v) -> Id {
                        const Node nd = t[v];
                        if (v == X) return mk(Op::Sqrt, X);
                        if ((nd.op == Op::PowI ||
                             (nd.op == Op::Pow &&
                              t[nd.b].op == Op::Const &&
                              t[nd.b].v == std::floor(t[nd.b].v) &&
                              std::fabs(t[nd.b].v) <= 12.0L)) &&
                            nd.a == X) {
                            const int n =
                                nd.op == Op::PowI
                                    ? nd.n
                                    : static_cast<int>(t[nd.b].v);
                            if (n % 2 == 0) return ipw(X, n / 2);
                            return mul(ipw(X, (n - 1) / 2),
                                       mk(Op::Sqrt, X));
                        }
                        switch (nd.op) {
                            case Op::Add: case Op::Sub:
                            case Op::Mul: case Op::Div:
                            case Op::Pow: case Op::Atan2:
                                return mk(nd.op, halve(nd.a),
                                          halve(nd.b));
                            case Op::PowI:
                                return ipw(halve(nd.a), nd.n);
                            case Op::Neg: case Op::Sin:
                            case Op::Cos: case Op::Tan:
                            case Op::Ln: case Op::Sqrt:
                            case Op::Abs: case Op::Atan:
                            case Op::Sinh: case Op::Cosh:
                            case Op::Tanh: case Op::Asin:
                            case Op::Acos: case Op::Erf:
                            case Op::Cbrt:
                                return mk(nd.op, halve(nd.a));
                            default: return v;
                        }
                    };
                    const Id base = halve(simplifyTree(e));
                    Id cand = leanTree(simplifyTree(
                        foldSqrt(base)));
                    if (rationalInT(cand)) return cand;
                    // Odd numerator over odd denominator (the
                    // parity pattern with A odd): multiply both
                    // by sqrt(t) so foldSqrt removes every
                    // sqrt(t) factor.
                    if (t[base].op == Op::Div) {
                        const Id sq = mk(Op::Sqrt, X);
                        cand = leanTree(simplifyTree(foldSqrt(
                            dv(mul(t[base].a, sq),
                               mul(t[base].b, sq)))));
                        if (rationalInT(cand)) return cand;
                    }
                    return cand;
                };
                const Id P1 = rewrite(dv(add(mul(A, phi2),
                                             mul(B, phi1)), den));
                const Id P0 = rewrite(dv(C, den));
                const Id rhs = (isC(g, 0) || boundVal(g) == 0.0)
                                   ? cst(0)
                                   : rewrite(dv(g, den));
                if (!rationalInT(P1) || !rationalInT(P0) ||
                    !rationalInT(rhs))
                    continue;
                if (pc.extra) {
                    auto treeSize = [&](Id e) {
                        int n = 0;
                        std::vector<Id> stack{e};
                        std::unordered_set<Id> seen;
                        while (!stack.empty()) {
                            const Id cur = stack.back();
                            stack.pop_back();
                            if (cur == NIL ||
                                !seen.insert(cur).second)
                                continue;
                            if (++n > 120) return n;
                            if (t[cur].a != NIL)
                                stack.push_back(t[cur].a);
                            if (t[cur].b != NIL)
                                stack.push_back(t[cur].b);
                        }
                        return n;
                    };
                    if (treeSize(P1) > 120 || treeSize(P0) > 120 ||
                        treeSize(rhs) > 120)
                        continue;
                }
                const std::size_t mark = conds.size();
                ++algPhiDepth;
                const Id Y = dsolve2Var(cst(1), P1, P0, rhs);
                --algPhiDepth;
                if (Y == NIL || scanOp(Y, Op::Int) || hasVarY(Y)) {
                    conds.resize(mark);
                    continue;
                }
                for (std::size_t i = mark; i < conds.size(); ++i) {
                    conds[i].e = substVar(conds[i].e, 0, pc.phi);
                    if (conds[i].lo)
                        conds[i].lo = substVar(conds[i].lo, 0, pc.phi);
                    if (conds[i].hi)
                        conds[i].hi = substVar(conds[i].hi, 0, pc.phi);
                }
                addCond(0, pc.sing);  // phi' != 0
                const Id sol0 = substVar(Y, 0, pc.phi);
                const Id sol = simplifyTree(foldExpLn(sol0));
                for (Id cand :
                     {leanTree(sol), sol, leanTree(sol0), sol0})
                    if (verify(cand)) return cand;
                conds.resize(mark);
            }
        }
    }
    // Round 607 (heavy pass, item 4 part 45): series pool --
    // particular solution + homogeneous in dsolve2Var. A scan of
    // the 643 Abbasi 4.7 refusals left after round 606 found 103
    // with g != 0, and in 86 of them the homogeneous equation
    // already closes through the families above while the
    // forcing blocks every path (most blocks require g = 0).
    // Here, only where every earlier path refused and g != 0,
    // the homogeneous general solution u is computed by
    // recursing with g = 0 (so this block cannot re-enter), and
    // a particular solution is sought two ways:
    //  (a) undetermined coefficients (numeric A/B/C/g only):
    //      ansatz families poly / exp(kx)*poly / trig(kx)*poly /
    //      poly+ln(x)*poly / sqrt(x)*poly / x^-2*poly / mixed,
    //      coefficients fitted by least squares (long double,
    //      sampled points, homogeneous ansatz directions dropped)
    //      and snapped to rationals (denominator <= 1440) -- a
    //      scan found 21 such particulars, 18 with closing
    //      homogeneous part;
    //  (b) variation of parameters: basis u1, u2 read off u at
    //      (C1,C2) = (1,0) and (1,1)-(1,0) as in riccatiLin1,
    //      yp = u2*int(u1*g/(A*W)) - u1*int(u2*g/(A*W)),
    //      W = u1*u2' - u2*u1', when both integrals close
    //      elementarily (antiderTry; only 1 of the 103, the
    //      special-function bases rarely integrate).
    // Acceptance only after residual verification of the full
    // general solution u + yp against the original equation,
    // which also guards the basis extraction (a spelling not
    // linear in C1/C2 fails there) and the rational snap.
    // Domain/branch: an interval where A != 0, W != 0 (route b),
    // the printed form is defined and the printed conditions
    // (from the homogeneous solve and the integrals) hold;
    // principal branches as before.
    if (!(isC(g, 0) || boundVal(g) == 0.0)) {
        conds.resize(condMark);
        const std::size_t mark = conds.size();
        const Id u = dsolve2Var(A, B, C, cst(0));
        auto treeSize = [&](Id e) {
            std::unordered_set<Id> seen;
            std::vector<Id> st{e};
            while (!st.empty()) {
                const Id i = st.back();
                st.pop_back();
                if (i == NIL || !seen.insert(i).second) continue;
                if (seen.size() > 600) break;
                const Node nd = t[i];
                if (nd.a) st.push_back(nd.a);
                if (nd.b) st.push_back(nd.b);
                if (nd.c) st.push_back(nd.c);
            }
            return seen.size();
        };
        if (u != NIL && !scanOp(u, Op::Int) && !hasVarY(u) &&
            treeSize(u) <= 600) {
            // (a) Undetermined coefficients, numeric A/B/C/g.
            if (!hasUnboundParam(A) && !hasUnboundParam(B) &&
                !hasUnboundParam(C) && !hasUnboundParam(g)) {
                std::vector<std::vector<Id>> fams;
                auto poly = [&](int deg, Id factor) {
                    std::vector<Id> v;
                    for (int k = 0; k <= deg; ++k)
                        v.push_back(k == 0 ? factor
                                           : mul(factor, ipw(X, k)));
                    return v;
                };
                for (int deg : {4, 6, 8})
                    fams.push_back(poly(deg, cst(1)));
                for (int k : {1, -1, 2, -2, 3})
                    fams.push_back(poly(
                        5, mk(Op::Exp, mul(cst(k), X))));
                for (int k : {1, 2}) {
                    std::vector<Id> v =
                        poly(5, mk(Op::Sin, mul(cst(k), X)));
                    std::vector<Id> w =
                        poly(5, mk(Op::Cos, mul(cst(k), X)));
                    v.insert(v.end(), w.begin(), w.end());
                    fams.push_back(v);
                }
                {
                    std::vector<Id> v = poly(6, cst(1));
                    std::vector<Id> w = poly(4, mk(Op::Ln, X));
                    v.insert(v.end(), w.begin(), w.end());
                    fams.push_back(v);
                    fams.push_back(poly(6, mk(Op::Sqrt, X)));
                    std::vector<Id> iv;
                    for (int k = -2; k <= 6; ++k)
                        iv.push_back(ipw(X, k));
                    fams.push_back(iv);
                    std::vector<Id> pe = poly(6, cst(1));
                    std::vector<Id> ew =
                        poly(4, mk(Op::Exp, X));
                    pe.insert(pe.end(), ew.begin(), ew.end());
                    fams.push_back(pe);
                    std::vector<Id> pt = poly(6, cst(1));
                    std::vector<Id> sw = poly(4, mk(Op::Sin, X));
                    std::vector<Id> cw = poly(4, mk(Op::Cos, X));
                    pt.insert(pt.end(), sw.begin(), sw.end());
                    pt.insert(pt.end(), cw.begin(), cw.end());
                    fams.push_back(pt);
                    fams.push_back(poly(5, pw(X, dv(cst(3),
                                                    cst(2)))));
                }
                std::vector<long double> pts;
                for (int i = 0; i < 90; ++i)
                    pts.push_back(0.19L + 2.68L * i / 89.0L);
                std::vector<long double> gv(pts.size());
                std::vector<char> rowOk(pts.size(), 1);
                long double gNorm = 0;
                for (std::size_t i = 0; i < pts.size(); ++i) {
                    gv[i] = evalAtL(g, pts[i]);
                    if (!std::isfinite(static_cast<double>(gv[i])))
                        rowOk[i] = 0;
                    else
                        gNorm += gv[i] * gv[i];
                }
                gNorm = std::sqrt(gNorm);
                for (const std::vector<Id>& basis : fams) {
                    const std::size_t m = basis.size();
                    // Columns L(phi_j) sampled; drop homogeneous
                    // directions (zero column) so the fit cannot
                    // hide an arbitrary multiple of them.
                    std::vector<std::vector<long double>> cols(m);
                    std::vector<long double> colNorm(m, 0);
                    long double maxNorm = 0;
                    bool finite = true;
                    for (std::size_t j = 0; j < m && finite; ++j) {
                        const Id d1 = diff(basis[j]);
                        const Id d2 = diff(d1);
                        cols[j].assign(pts.size(), 0);
                        for (std::size_t i = 0; i < pts.size();
                             ++i) {
                            if (!rowOk[i]) continue;
                            const long double v =
                                evalAtL(A, pts[i]) *
                                    evalAtL(d2, pts[i]) +
                                evalAtL(B, pts[i]) *
                                    evalAtL(d1, pts[i]) +
                                evalAtL(C, pts[i]) *
                                    evalAtL(basis[j], pts[i]);
                            if (!std::isfinite(
                                    static_cast<double>(v))) {
                                finite = false;
                                break;
                            }
                            cols[j][i] = v;
                            colNorm[j] += v * v;
                        }
                        colNorm[j] = std::sqrt(colNorm[j]);
                        maxNorm = std::max(maxNorm, colNorm[j]);
                    }
                    if (!finite || maxNorm == 0) continue;
                    std::vector<std::size_t> keep;
                    for (std::size_t j = 0; j < m; ++j)
                        if (colNorm[j] > 1e-11L * maxNorm)
                            keep.push_back(j);
                    const std::size_t n = keep.size();
                    if (n == 0) continue;
                    // Least squares by Householder QR on the
                    // column-scaled sampled system (normal
                    // equations lose the poly+ln family).
                    std::vector<std::size_t> rows;
                    for (std::size_t i = 0; i < pts.size(); ++i)
                        if (rowOk[i]) rows.push_back(i);
                    const std::size_t nr = rows.size();
                    if (nr < n) continue;
                    std::vector<std::vector<long double>> mat(
                        nr, std::vector<long double>(n));
                    std::vector<long double> rhs(nr);
                    for (std::size_t i = 0; i < nr; ++i) {
                        rhs[i] = gv[rows[i]];
                        for (std::size_t a = 0; a < n; ++a)
                            mat[i][a] = cols[keep[a]][rows[i]] /
                                        colNorm[keep[a]];
                    }
                    bool sing = false;
                    for (std::size_t c = 0; c < n && !sing; ++c) {
                        long double norm = 0;
                        for (std::size_t i = c; i < nr; ++i)
                            norm += mat[i][c] * mat[i][c];
                        norm = std::sqrt(norm);
                        if (norm < 1e-18L) {
                            sing = true;
                            break;
                        }
                        const long double alpha =
                            mat[c][c] >= 0 ? -norm : norm;
                        std::vector<long double> v(nr - c);
                        for (std::size_t i = c; i < nr; ++i)
                            v[i - c] = mat[i][c];
                        v[0] -= alpha;
                        long double vn = 0;
                        for (long double e : v) vn += e * e;
                        vn = std::sqrt(vn);
                        if (vn == 0) continue;
                        for (long double& e : v) e /= vn;
                        for (std::size_t a = c; a < n; ++a) {
                            long double dot = 0;
                            for (std::size_t i = c; i < nr; ++i)
                                dot += v[i - c] * mat[i][a];
                            for (std::size_t i = c; i < nr; ++i)
                                mat[i][a] -= 2 * dot * v[i - c];
                        }
                        long double dot = 0;
                        for (std::size_t i = c; i < nr; ++i)
                            dot += v[i - c] * rhs[i];
                        for (std::size_t i = c; i < nr; ++i)
                            rhs[i] -= 2 * dot * v[i - c];
                    }
                    if (sing) continue;
                    std::vector<long double> coef(m, 0);
                    for (std::size_t a = n; a-- > 0;) {
                        if (std::fabs(mat[a][a]) < 1e-18L) {
                            sing = true;
                            break;
                        }
                        long double s = rhs[a];
                        for (std::size_t b = a + 1; b < n; ++b)
                            s -= mat[a][b] *
                                 (coef[keep[b]] *
                                  colNorm[keep[b]]);
                        coef[keep[a]] =
                            s / mat[a][a] / colNorm[keep[a]];
                    }
                    if (sing) continue;
                    long double resid = 0;
                    for (std::size_t i = 0; i < pts.size(); ++i) {
                        if (!rowOk[i]) continue;
                        long double s = -gv[i];
                        for (std::size_t j = 0; j < m; ++j)
                            s += coef[j] * cols[j][i];
                        resid += s * s;
                    }
                    if (std::sqrt(resid) >
                        1e-10L * std::max(1.0L, gNorm))
                        continue;
                    // Snap to rationals, denominator <= 1440.
                    Id yp = cst(0);
                    bool snapOk = true;
                    for (std::size_t j = 0; j < m && snapOk; ++j) {
                        const long double v = coef[j];
                        if (std::fabs(v) < 1e-9L) continue;
                        long long bestNum = 0, bestDen = 1;
                        long double bestErr = 1e300L;
                        for (long long den = 1; den <= 1440;
                             ++den) {
                            const long long num = std::llround(
                                static_cast<double>(v * den));
                            const long double err = std::fabs(
                                v - static_cast<long double>(num) /
                                        den);
                            if (err < bestErr) {
                                bestErr = err;
                                bestNum = num;
                                bestDen = den;
                            }
                        }
                        if (bestErr > 1e-7L * (1 + std::fabs(v))) {
                            snapOk = false;
                            break;
                        }
                        if (bestNum == 0) continue;
                        const Id cf =
                            bestDen == 1
                                ? cst(static_cast<long double>(
                                      bestNum))
                                : dv(cst(static_cast<long double>(
                                         bestNum)),
                                     cst(static_cast<long double>(
                                         bestDen)));
                        yp = add(yp, mul(cf, basis[j]));
                    }
                    if (!snapOk || isC(yp, 0)) continue;
                    const Id sol =
                        simplifyTree(foldExpLn(add(u, yp)));
                    for (Id cand : {leanTree(sol), sol,
                                    leanTree(add(u, yp)),
                                    add(u, yp)})
                        if (verify(cand)) return cand;
                }
            }
            // (b) Variation of parameters.
            // Substitute a parameter id by a constant, preserving
            // the special-function nodes (kind in Node::v, side
            // parameter trees), as substVar does for variables.
            std::function<Id(Id, Id, Id)> substId =
                [&](Id e, Id from, Id to) -> Id {
                std::unordered_map<Id, Id> memo;
                std::function<Id(Id)> rec = [&](Id i) -> Id {
                    if (i == from) return to;
                    const Node nd = t[i];
                    if (nd.op == Op::Const || nd.op == Op::Var ||
                        nd.op == Op::VarY || nd.op == Op::VarYp ||
                        nd.op == Op::VarZ || nd.op == Op::VarU ||
                        nd.op == Op::Param)
                        return i;
                    if (auto it = memo.find(i); it != memo.end())
                        return it->second;
                    Id r;
                    if (nd.op == Op::Hyp2F1) {
                        r = hypNode(
                            hypParams[static_cast<std::size_t>(nd.n)],
                            rec(nd.a), rec(nd.b),
                            nd.v == 2.0L ? 2 : 1);
                    } else if (nd.op == Op::CDilog) {
                        r = cdilogNode(rec(nd.a), rec(nd.b),
                                       nd.v == 2.0L ? 2 : 1);
                    } else if (nd.op == Op::CGammaInc) {
                        r = cgammaincNode(rec(nd.a), rec(nd.b),
                                          static_cast<int>(nd.v));
                    } else if (nd.op == Op::AppellF1) {
                        r = appellNode(
                            appellParams[static_cast<std::size_t>(nd.n)],
                            rec(nd.a), rec(nd.b));
                    } else if (nd.op == Op::SHyp2F1) {
                        const auto p =
                            symHypParams[static_cast<std::size_t>(nd.n)];
                        r = shypNode(rec(p[0]), rec(p[1]), rec(p[2]),
                                     rec(nd.a));
                    } else if (nd.op == Op::SBessel) {
                        r = sbesselNode(
                            static_cast<int>(nd.v),
                            rec(symBesselParams
                                    [static_cast<std::size_t>(nd.n)]),
                            rec(nd.a));
                    } else if (nd.op == Op::SHyp1F1) {
                        const auto p =
                            symHyp1Params[static_cast<std::size_t>(nd.n)];
                        r = shyp1Node(rec(p[0]), rec(p[1]), rec(nd.a));
                    } else if (nd.op == Op::SCHyp2F1) {
                        const auto p =
                            symCHypParams[static_cast<std::size_t>(nd.n)];
                        std::array<Id, 6> q;
                        for (int j = 0; j < 6; ++j)
                            q[static_cast<std::size_t>(j)] =
                                rec(p[static_cast<std::size_t>(j)]);
                        r = schypNode(q, rec(nd.a), rec(nd.b),
                                      nd.v == 2.0L ? 2 : 1);
                    } else if (nd.op == Op::Add || nd.op == Op::Sub ||
                               nd.op == Op::Mul || nd.op == Op::Div ||
                               nd.op == Op::Pow || nd.op == Op::Hypot ||
                               nd.op == Op::Atan2 || nd.op == Op::Max ||
                               nd.op == Op::Min) {
                        r = mk(nd.op, rec(nd.a), rec(nd.b));
                    } else if (nd.op == Op::Pw) {
                        r = piecewiseNode(rec(nd.a), rec(nd.b),
                                          rec(nd.c));
                    } else if (nd.op == Op::PowI) {
                        r = ipw(rec(nd.a), nd.n);
                    } else {
                        r = mk(nd.op, rec(nd.a));
                    }
                    memo[i] = r;
                    return r;
                };
                return rec(e);
            };
            auto clean = [&](Id e) -> Id {
                const Id cl = leanTree(simplifyTree(e));
                std::unordered_map<Id, char> seen;
                return hasNonFiniteConst(cl, seen) ? e : cl;
            };
            const Id C1id = param("C1"), C2id = param("C2");
            const Id u10 = substId(substId(u, C1id, cst(1)), C2id,
                                   cst(0));
            const Id u11 = substId(substId(u, C1id, cst(1)), C2id,
                                   cst(1));
            const Id u1 = clean(u10);
            Id u2 = clean(sub(u11, u10));
            if (isC(u2, 0))
                u2 = clean(substId(substId(u, C1id, cst(0)), C2id,
                                   cst(1)));
            auto specialBasis = [&](Id e) {
                for (Op op : {Op::SBessel, Op::SHyp1F1,
                              Op::SHyp2F1, Op::SCHyp2F1,
                              Op::Hyp2F1, Op::AppellF1,
                              Op::CGammaInc, Op::CDilog})
                    if (scanOp(e, op)) return true;
                return false;
            };
            if (!isC(u1, 0) && !isC(u2, 0) &&
                !scanOp(u1, Op::Int) && !scanOp(u2, Op::Int) &&
                !specialBasis(u1) && !specialBasis(u2)) {
                const Id W = clean(sub(mul(u1, diff(u2)),
                                       mul(u2, diff(u1))));
                if (!isC(W, 0) && boundVal(W) != 0.0) {
                    const Id den = mul(A, W);
                    const Id f1 = leanTree(simplifyTree(
                        dv(mul(u2, g), den)));
                    const Id f2 = leanTree(simplifyTree(
                        dv(mul(u1, g), den)));
                    if (treeSize(f1) <= 600 && treeSize(f2) <= 600) {
                        const std::size_t imark = conds.size();
                        const Id I1 = antiderTry(f1);
                        const Id I2 =
                            I1 == NIL ? NIL : antiderTry(f2);
                        if (I1 != NIL && I2 != NIL &&
                            !scanOp(I1, Op::Int) &&
                            !scanOp(I2, Op::Int)) {
                            const Id yp = sub(mul(u2, I2),
                                              mul(u1, I1));
                            const Id sol = simplifyTree(
                                foldExpLn(add(u, yp)));
                            for (Id cand :
                                 {leanTree(sol), sol,
                                  leanTree(add(u, yp)), add(u, yp)})
                                if (verify(cand)) return cand;
                        }
                        conds.resize(imark);
                    }
                }
            }
        }
        conds.resize(mark);
    }
    // Round 608 (heavy pass, item 4 part 46): series pool --
    // exact second-order form with an integrating factor mu(x)
    // in dsolve2Var. A numeric scan of the 629 Abbasi 4.7
    // refusals/timeouts left after round 607 found 82 whose
    // equation is an exact derivative after multiplication by
    // a simple mu (38 already exact as written, mu = 1; then
    // mu = x, 1/x, x^-2, x^-1/2, x^-3, sqrt(x), exp(+-x^2/2),
    // ...): with p = mu*A and q = mu*B - p', exactness is
    // q' = mu*C, i.e. (B' - A'' - C) + (mu'/mu)*(B - 2*A')
    // - (mu''/mu)*A = 0, filtered numerically at sample points
    // under two generic parameter bindings (the homogGuess
    // pattern, so a parameter coincidence cannot pass; mu'/mu
    // and mu''/mu are closed-form numbers per mu kind, so the
    // filter costs no tree differentiation). Then
    // (p*y' + q*y)' = mu*g integrates once to the first-order
    // linear p*y' + q*y = G + C1 with G = int(mu*g) (0 when
    // g = 0), solved by integrating factor: homog =
    // exp(int(-q/p)), the C1 part is homog*int(exp(-int(-q/p))
    // /p) and the forcing part homog*int(exp(-int(-q/p))*G/p).
    // Integrals must close in antiderTry (exp/ln folds), with
    // one special-function fallback: int(c*x^m*exp(a*x^n)) =
    // c*x^(m+1)/(m+1) * hyp1f1((m+1)/n, (m+1)/n+1, a*x^n)
    // (m != -1, n > 1 rational; the cubic-exponent exact
    // shapes, y' + x^2*y = C1 and kin, need it; integer
    // n <= 2 tries the elementary antiderivative first). At most three exact
    // mu are tried and oversized integrands skip antiderTry,
    // so exact-but-unclosable shapes cannot eat the slot.
    // Acceptance only after residual verification of the full
    // general solution C2*homog + C1*ya + yb against the
    // original equation, which also guards the numeric
    // exactness filter and the hyp1f1 fallback. Domain/branch:
    // an interval where p = mu*A != 0 (printed), x > 0 for the
    // half-power mu (printed), the printed form is defined and
    // the printed conditions hold; principal branches as
    // before. Runs only where every earlier path refused, so
    // earlier forms stay byte-identical.
    {
        conds.resize(condMark);
        const Id A1 = diff(A), A2 = diff(A1), B1 = diff(B);
        // kind: 0 one, 1 x^k, 2 exp(a*x^2), 3 exp(k*x),
        // 4 (1+x)^k, 5 (1-x)^k, 6 exp(a/x), 7 sin, 8 cos.
        struct MuCand { Id mu; int kind; long double par; };
        std::vector<MuCand> mus;
        mus.push_back({cst(1), 0, 0});
        for (int k : {1, -1, -2, -3, 2, 3, -4, 4})
            mus.push_back({ipw(X, k), 1, (long double)k});
        mus.push_back({dv(cst(1), mk(Op::Sqrt, X)), 1, -0.5L});
        mus.push_back({mk(Op::Sqrt, X), 1, 0.5L});
        for (double a : {0.5, -0.5, 1.0, -1.0})
            mus.push_back({mk(Op::Exp, mul(cst(a), ipw(X, 2))),
                           2, (long double)a});
        for (int k : {1, -1, 2, -2})
            mus.push_back({mk(Op::Exp, mul(cst(k), X)), 3,
                           (long double)k});
        for (int k : {1, -1, 2, -2}) {
            mus.push_back({ipw(add(cst(1), X), k), 4,
                           (long double)k});
            mus.push_back({ipw(sub(cst(1), X), k), 5,
                           (long double)k});
        }
        mus.push_back({mk(Op::Exp, dv(cst(1), X)), 6, 1});
        mus.push_back({mk(Op::Exp, dv(cst(-1), X)), 6, -1});
        mus.push_back({mk(Op::Sin, X), 7, 0});
        mus.push_back({mk(Op::Cos, X), 8, 0});
        auto muRatios = [&](const MuCand& mc, long double x,
                            long double& r1, long double& r2) {
            const long double k = mc.par;
            switch (mc.kind) {
                case 0: r1 = 0; r2 = 0; break;
                case 1:
                    r1 = k / x; r2 = k * (k - 1) / (x * x);
                    break;
                case 2:
                    r1 = 2 * k * x;
                    r2 = 2 * k + 4 * k * k * x * x;
                    break;
                case 3: r1 = k; r2 = k * k; break;
                case 4:
                    r1 = k / (1 + x);
                    r2 = k * (k - 1) / ((1 + x) * (1 + x));
                    break;
                case 5:
                    r1 = -k / (1 - x);
                    r2 = k * (k - 1) / ((1 - x) * (1 - x));
                    break;
                case 6:
                    r1 = -k / (x * x);
                    r2 = 2 * k / (x * x * x) + k * k / (x * x * x * x);
                    break;
                case 7: r1 = std::cos(x) / std::sin(x); r2 = -1;
                    break;
                default: r1 = -std::sin(x) / std::cos(x);
                    r2 = -1; break;
            }
        };
        std::vector<char> exact(mus.size(), 1);
        {
            std::vector<std::size_t> unbound;
            for (std::size_t i = 0; i < paramVals.size(); ++i)
                if (std::isnan(
                        static_cast<double>(paramVals[i])))
                    unbound.push_back(i);
            static const long double sets[][8] = {
                {2.31L, 0.73L, 1.31L, 0.97L,
                 1.87L, 0.41L, 2.63L, 1.53L},
                {3.17L, 1.13L, 0.61L, 1.97L,
                 0.83L, 2.41L, 1.07L, 0.37L},
            };
            const int nSets = unbound.empty() ? 1 : 2;
            static const long double pts[] = {0.31L, 0.73L,
                                              1.19L, 1.71L,
                                              2.37L};
            for (int s = 0; s < nSets; ++s) {
                for (std::size_t k = 0; k < unbound.size(); ++k)
                    paramVals[unbound[k]] =
                        sets[s][k % 8] *
                        (1.0L + 0.17L *
                                    static_cast<long double>(
                                        k / 8));
                long double base[5], coef1[5], aval[5];
                bool ptOk[5];
                int good = 0;
                for (int i = 0; i < 5; ++i) {
                    const long double x = pts[i];
                    const long double Bv = evalAtL(B, x);
                    const long double Cv = evalAtL(C, x);
                    const long double a1 = evalAtL(A1, x);
                    const long double a2 = evalAtL(A2, x);
                    const long double b1 = evalAtL(B1, x);
                    aval[i] = evalAtL(A, x);
                    base[i] = b1 - a2 - Cv;
                    coef1[i] = Bv - 2.0L * a1;
                    ptOk[i] = std::isfinite(aval[i]) &&
                              std::isfinite(base[i]) &&
                              std::isfinite(coef1[i]);
                    if (ptOk[i]) ++good;
                }
                if (good < 3) {
                    std::fill(exact.begin(), exact.end(), 0);
                    break;
                }
                for (std::size_t m = 0; m < mus.size(); ++m) {
                    if (!exact[m]) continue;
                    for (int i = 0; i < 5; ++i) {
                        if (!ptOk[i]) continue;
                        long double r1, r2;
                        muRatios(mus[m], pts[i], r1, r2);
                        const long double t1 = r1 * coef1[i];
                        const long double t2 = r2 * aval[i];
                        const long double scale = std::max(
                            {1.0L, std::fabs(base[i]),
                             std::fabs(t1), std::fabs(t2)});
                        if (!std::isfinite(t1) ||
                            !std::isfinite(t2) ||
                            std::fabs(base[i] + t1 - t2) >
                                1e-8L * scale) {
                            exact[m] = 0;
                            break;
                        }
                    }
                }
            }
            for (std::size_t k : unbound)
                paramVals[k] =
                    std::numeric_limits<long double>::
                        quiet_NaN();
        }
        auto treeSize = [&](Id e) {
            std::unordered_set<Id> seen;
            std::vector<Id> st{e};
            while (!st.empty()) {
                const Id i = st.back();
                st.pop_back();
                if (i == NIL || !seen.insert(i).second) continue;
                if (seen.size() > 300) break;
                const Node nd = t[i];
                if (nd.a) st.push_back(nd.a);
                if (nd.b) st.push_back(nd.b);
                if (nd.c) st.push_back(nd.c);
            }
            return seen.size();
        };
        // int(c*x^m*exp(a*x^n)) via hyp1f1, NIL outside shape.
        auto hypExpInt = [&](Id f, bool hardOnly) -> Id {
            std::vector<std::pair<Id, int>> fac;
            std::function<bool(Id, int)> flat =
                [&](Id e, int inv) -> bool {
                const Node nd = t[e];
                if (nd.op == Op::Mul)
                    return flat(nd.a, inv) && flat(nd.b, inv);
                if (nd.op == Op::Div)
                    return flat(nd.a, inv) &&
                           flat(nd.b, inv ^ 1);
                if (nd.op == Op::Neg) {
                    fac.push_back({cst(-1), inv});
                    return flat(nd.a, inv);
                }
                fac.push_back({e, inv});
                return fac.size() <= 6;
            };
            if (!flat(f, 0)) return NIL;
            Id coeff = cst(1);
            long double m = 0;
            bool haveExp = false;
            Id expArg = NIL;
            for (auto [fc, inv] : fac) {
                if (!t[fc].hasX) {
                    coeff = inv ? dv(coeff, fc)
                                : mul(coeff, fc);
                    continue;
                }
                const Node nd = t[fc];
                if (fc == X) {
                    m += inv ? -1 : 1;
                    continue;
                }
                if (nd.op == Op::PowI && nd.a == X) {
                    m += inv ? -nd.n : nd.n;
                    continue;
                }
                if (nd.op == Op::Pow && nd.a == X &&
                    t[nd.b].op == Op::Const) {
                    m += inv ? -t[nd.b].v : t[nd.b].v;
                    continue;
                }
                if (nd.op == Op::Sqrt && nd.a == X) {
                    m += inv ? -0.5L : 0.5L;
                    continue;
                }
                if (nd.op == Op::Exp && !inv && !haveExp) {
                    haveExp = true;
                    expArg = nd.a;
                    continue;
                }
                return NIL;
            }
            if (!haveExp || m == -1.0L) return NIL;
            // expArg = a*x^n (+ optional constant term).
            std::vector<std::pair<Id, int>> terms;
            std::function<bool(Id, int)> split =
                [&](Id e, int sign) -> bool {
                const Node nd = t[e];
                if (nd.op == Op::Add)
                    return split(nd.a, sign) &&
                           split(nd.b, sign);
                if (nd.op == Op::Sub)
                    return split(nd.a, sign) &&
                           split(nd.b, -sign);
                if (nd.op == Op::Neg)
                    return split(nd.a, -sign);
                terms.push_back({e, sign});
                return terms.size() <= 3;
            };
            if (!split(expArg, 1)) return NIL;
            Id acoef = NIL;
            long double n = 0;
            for (auto [term, sign] : terms) {
                if (!t[term].hasX) {
                    const Id c = sign > 0 ? term : ng(term);
                    coeff = mul(coeff, mk(Op::Exp, c));
                    continue;
                }
                // term = a*x^n, a x-free.
                std::vector<std::pair<Id, int>> tf;
                std::function<bool(Id, int)> tflat =
                    [&](Id e, int inv) -> bool {
                    const Node nd = t[e];
                    if (nd.op == Op::Mul)
                        return tflat(nd.a, inv) &&
                               tflat(nd.b, inv);
                    if (nd.op == Op::Div)
                        return tflat(nd.a, inv) &&
                               tflat(nd.b, inv ^ 1);
                    if (nd.op == Op::Neg) {
                        tf.push_back({cst(-1), inv});
                        return tflat(nd.a, inv);
                    }
                    tf.push_back({e, inv});
                    return tf.size() <= 5;
                };
                if (!tflat(term, 0) || acoef != NIL) return NIL;
                acoef = cst(sign);
                for (auto [fc, inv] : tf) {
                    if (!t[fc].hasX) {
                        acoef = inv ? dv(acoef, fc)
                                    : mul(acoef, fc);
                        continue;
                    }
                    const Node nd = t[fc];
                    if (n == 0 && !inv && nd.op == Op::PowI &&
                        nd.a == X) {
                        n = nd.n;
                        continue;
                    }
                    if (n == 0 && !inv && fc == X) {
                        n = 1;
                        continue;
                    }
                    if (n == 0 && !inv && nd.op == Op::Pow &&
                        nd.a == X && t[nd.b].op == Op::Const) {
                        n = t[nd.b].v;
                        continue;
                    }
                    if (n == 0 && !inv && nd.op == Op::Sqrt &&
                        nd.a == X) {
                        n = 0.5L;
                        continue;
                    }
                    return NIL;
                }
            }
            if (acoef == NIL || n <= 1.0L) return NIL;
            const bool hard = n >= 3.0L ||
                              n != std::floor(n);
            if (hardOnly && !hard) return NIL;
            const long double s = m + 1.0L;
            const Id z = mul(
                acoef,
                n == std::floor(n) && std::fabs(n) <= 12.0L
                    ? ipw(X, static_cast<int>(n))
                    : pw(X, cst(static_cast<double>(n))));
            const Id hyp = shyp1Node(
                cst(static_cast<double>(s / n)),
                cst(static_cast<double>(s / n + 1.0L)), z);
            const Id xpow = s == std::floor(s) &&
                                    std::fabs(s) <= 12.0L
                                ? ipw(X, static_cast<int>(s))
                                : pw(X, cst(static_cast<double>(s)));
            return mul(dv(coeff, cst(static_cast<double>(s))),
                       mul(xpow, hyp));
        };
        auto antiderExact = [&](Id f) -> Id {
            const Id simp = leanTree(simplifyTree(f));
            if (const Id h = hypExpInt(simp, true); h != NIL)
                return h;
            if (treeSize(simp) <= 250) {
                if (const Id r = antiderTry(simp); r != NIL)
                    return r;
            }
            return hypExpInt(simp, false);
        };
        int tried = 0;
        for (std::size_t mi = 0; mi < mus.size() && tried < 3;
             ++mi) {
            if (!exact[mi]) continue;
            ++tried;
            const MuCand& mc = mus[mi];
            const std::size_t mark = conds.size();
            const Id p = leanTree(simplifyTree(mul(mc.mu, A)));
            const Id q = leanTree(simplifyTree(
                sub(mul(mc.mu, B), diff(p))));
            const bool homogEq =
                isC(g, 0) || boundVal(g) == 0.0;
            Id G = cst(0);
            if (!homogEq) {
                G = antiderExact(mul(mc.mu, g));
                if (G == NIL || scanOp(G, Op::Int)) {
                    conds.resize(mark);
                    continue;
                }
            }
            const Id F = antiderExact(dv(ng(q), p));
            if (F == NIL || scanOp(F, Op::Int)) {
                conds.resize(mark);
                continue;
            }
            const Id homog =
                simplifyTree(foldExpLn(mk(Op::Exp, F)));
            const Id einv =
                simplifyTree(foldExpLn(mk(Op::Exp, ng(F))));
            const Id Ia = antiderExact(dv(einv, p));
            if (Ia == NIL || scanOp(Ia, Op::Int)) {
                conds.resize(mark);
                continue;
            }
            Id yb = cst(0);
            if (!homogEq) {
                const Id Ib = antiderExact(dv(mul(einv, G), p));
                if (Ib == NIL || scanOp(Ib, Op::Int)) {
                    conds.resize(mark);
                    continue;
                }
                yb = mul(homog, Ib);
            }
            const Id ya = mul(homog, Ia);
            const Id sol0 = add(
                add(mul(param("C2"), homog),
                    mul(param("C1"), ya)),
                yb);
            const Id sol = simplifyTree(foldExpLn(sol0));
            addCond(0, p);  // p = mu*A != 0
            if (mc.kind == 1 &&
                (mc.par == 0.5L || mc.par == -0.5L))
                addCond(2, X);  // x > 0
            for (Id cand :
                 {leanTree(sol), sol, leanTree(sol0), sol0})
                if (verify(cand)) return cand;
            conds.resize(mark);
        }
    }
    // Round 610 (heavy pass, item 4 part 48): outside the series
    // pool -- common polynomial factor cancellation in
    // dsolve2Var, plus remeasuring the linvar_other pool. The
    // general blocks of rounds 601-609 were only measured on
    // the Abbasi 4.7 series refusals; rerunning the 1,027
    // linvar_other refusals left after round 600 against the
    // round-609 binary verified 316 symbolic_ok that were
    // never counted (coverage 16,089 -> 16,405 before this
    // block). Of the 711 still refusing, 9 have A/B/C/g
    // sharing a nonconstant polynomial factor (x, x^2-1) and
    // the divided equation closes in 6 -- e.g.
    // (x^4-1) y'' + (x^3-x) y' + (x^2-1) y = 0 is
    // (x^2+1) y'' + x y' + y = 0 after cancelling x^2-1, but
    // the degree-(4,3,2) spelling matches no family. For
    // A/B/C/g polynomials of degree <= 10 with bound (numeric)
    // coefficients, the gcd is computed by the Euclidean
    // algorithm in long double (monic, tolerance relative to
    // coefficient scale); when its degree is >= 1 each
    // coefficient is divided by it (quotient coefficients
    // rebuilt as constants, remainder rechecked) and the
    // divided equation recurses through dsolve2Var once
    // (static depth guard). Acceptance only after residual
    // verification against the original equation; the factor
    // != 0 prints as a condition, and on an interval where it
    // does not vanish the two equations coincide, so
    // generality is preserved. Parametric coefficients are
    // out of scope (the gcd is numeric). Runs only where
    // every earlier path refused, so earlier forms stay
    // byte-identical. Domain/branch: an interval where the
    // common factor != 0, the printed form is defined and
    // the printed conditions hold.
    {
        static thread_local int gcdDepth = 0;
        std::vector<Id> pa, pb, pc, pg;
        if (gcdDepth == 0 &&
            polyCoefExprUpTo(A, pa, 10) &&
            polyCoefExprUpTo(B, pb, 10) &&
            polyCoefExprUpTo(C, pc, 10) &&
            polyCoefExprUpTo(g, pg, 10)) {
            auto numCoef = [&](const std::vector<Id>& c,
                               std::vector<long double>& v) {
                v.clear();
                for (Id ci : c) {
                    const double bv = boundVal(ci);
                    if (!std::isfinite(bv)) return false;
                    v.push_back(bv);
                }
                while (v.size() > 1 && v.back() == 0.0L)
                    v.pop_back();
                return true;
            };
            std::vector<long double> av, bv, cv, gv;
            if (numCoef(pa, av) && numCoef(pb, bv) &&
                numCoef(pc, cv) && numCoef(pg, gv)) {
                auto deg = [](const std::vector<long double>& v) {
                    int d = (int)v.size() - 1;
                    while (d > 0 && v[d] == 0.0L) --d;
                    return d;
                };
                auto scaleOf =
                    [&](const std::vector<long double>& v) {
                        long double m = 0;
                        for (long double c : v)
                            m = std::max(m, std::fabs(c));
                        return m;
                    };
                // Remainder of p modulo q (q nonzero), with
                // near-zero coefficients trimmed relative to
                // the input scale.
                auto polyMod = [&](std::vector<long double> p,
                                   const std::vector<long double>& q) {
                    const long double tol =
                        1e-11L * std::max(1.0L, scaleOf(p));
                    const int dq = deg(q);
                    for (int d = deg(p); d >= dq; --d) {
                        if (std::fabs(p[d]) <= tol) continue;
                        const long double f = p[d] / q[dq];
                        for (int k = 0; k <= dq; ++k)
                            p[d - dq + k] -= f * q[k];
                    }
                    for (long double& c : p)
                        if (std::fabs(c) <= tol) c = 0.0L;
                    while (p.size() > 1 && p.back() == 0.0L)
                        p.pop_back();
                    return p;
                };
                auto polyGcd = [&](std::vector<long double> p,
                                   std::vector<long double> q) {
                    for (int it = 0; it < 24; ++it) {
                        if (scaleOf(q) == 0.0L) break;
                        std::vector<long double> r = polyMod(p, q);
                        p = q;
                        q = r;
                        if (scaleOf(q) == 0.0L) break;
                    }
                    return p;
                };
                std::vector<long double> gg = av;
                for (const auto* v : {&bv, &cv, &gv}) {
                    if (scaleOf(*v) == 0.0L) continue;
                    gg = polyGcd(gg, *v);
                }
                const int dg = deg(gg);
                if (dg >= 1 && scaleOf(gg) > 0.0L) {
                    const long double lead = gg[dg];
                    for (long double& c : gg) c /= lead;
                    auto divide = [&](const std::vector<long double>& p,
                                      Id& out) {
                        if (scaleOf(p) == 0.0L) {
                            out = cst(0);
                            return true;
                        }
                        const int dp = deg(p);
                        if (dp < dg) return false;
                        std::vector<long double> r = p;
                        std::vector<long double> quo(
                            dp - dg + 1, 0.0L);
                        const long double tol =
                            1e-9L * std::max(1.0L, scaleOf(p));
                        for (int d = dp; d >= dg; --d) {
                            const long double f = r[d] / gg[dg];
                            quo[d - dg] = f;
                            for (int k = 0; k <= dg; ++k)
                                r[d - dg + k] -= f * gg[k];
                        }
                        for (long double c : r)
                            if (std::fabs(c) > tol) return false;
                        out = cst(0);
                        for (int k = (int)quo.size() - 1; k >= 0; --k) {
                            if (std::fabs(quo[k]) <=
                                1e-12L * std::max(1.0L, scaleOf(quo)))
                                continue;
                            const Id term =
                                k == 0 ? cst((double)quo[k])
                                       : mul(cst((double)quo[k]),
                                             ipw(X, k));
                            out = add(out, term);
                        }
                        out = leanTree(simplifyTree(out));
                        return true;
                    };
                    Id A2, B2, C2, g2;
                    if (divide(av, A2) && divide(bv, B2) &&
                        divide(cv, C2) && divide(gv, g2)) {
                        Id fac = cst(0);
                        for (int k = dg; k >= 0; --k) {
                            if (gg[k] == 0.0L) continue;
                            const Id term =
                                k == 0 ? cst((double)gg[k])
                                       : mul(cst((double)gg[k]),
                                             ipw(X, k));
                            fac = add(fac, term);
                        }
                        fac = leanTree(simplifyTree(fac));
                        conds.resize(condMark);
                        const std::size_t mark = conds.size();
                        ++gcdDepth;
                        const Id Y = dsolve2Var(A2, B2, C2, g2);
                        --gcdDepth;
                        if (Y != NIL && !scanOp(Y, Op::Int) &&
                            !hasVarY(Y)) {
                            addCond(0, fac);  // common factor != 0
                            const Id sol =
                                simplifyTree(foldExpLn(Y));
                            for (Id cand : {leanTree(sol), sol,
                                            leanTree(Y), Y})
                                if (verify(cand)) return cand;
                        }
                        conds.resize(mark);
                    }
                }
            }
        }
    }
    // Round 614 (heavy pass, item 4 part 52): series pool --
    // root change of independent variable in dsolve2Var,
    // generalising round 606's algebraic phi block (which had
    // t = 1/x, x^2, 1/(1+-x)) to t = sqrt(x), cbrt(x) and
    // sqrt(1-x). A scan of the 572 Abbasi 4.7 refusals left
    // after round 613, filtered to transformed equations with
    // denominator degree <= 2 / numerator degree <= 4, found
    // 14 whose t-equation already closes through the families
    // above (e.g. 2x^2 y'' + (x^2+x) y' - (2x+1) y = 0 becomes
    // rational with denominator t^2 in t = sqrt(x)); every hit
    // has A a monomial of degree <= 2 and B, C polynomial of
    // degree <= 3, which is the gate here (it also bounds the
    // refusal cost: the inner call only runs inside that
    // shape). The transformed coefficients are built directly
    // in t -- x = t^2 (resp. t^3, 1-t^2), phi' and phi'' as
    // rational functions of t -- so no sqrt(t^2) spelling ever
    // appears; P1 = (A phi'' + B phi')/(A phi'^2),
    // P0 = C/(A phi'^2), rhs = g/(A phi'^2) must come out
    // rational in t (no transcendental, sqrt/cbrt/abs or
    // fractional-power nodes; g may be rational, e.g. 1/x).
    // The t-equation goes back through dsolve2Var once (static
    // depth guard), conditions it registers in t are rewritten
    // in phi(x), phi' != 0 and the root domain print as
    // conditions (x > 0 for sqrt(x), x < 1 for sqrt(1-x);
    // cbrt is a bijection on the whole line), and t = phi(x)
    // is substituted back. Acceptance only after residual
    // verification against the original equation; phi is a
    // bijection on the stated domain, so generality is
    // preserved there. Runs only where every earlier path
    // refused, so earlier forms stay byte-identical.
    // Domain/branch: the printed root domain, phi' != 0, where
    // the printed form is defined and the printed conditions
    // (in phi(x)) hold.
    {
        static thread_local int rootPhiDepth = 0;
        std::vector<Id> pa, pb, pc;
        auto noTrans614 = [&](Id e) {
            for (Op op : {Op::Exp, Op::Ln, Op::Sin, Op::Cos,
                          Op::Tan, Op::Sinh, Op::Cosh, Op::Tanh,
                          Op::Asin, Op::Acos, Op::Atan, Op::Erf,
                          Op::Int, Op::Dirac, Op::Pw, Op::Sqrt,
                          Op::Cbrt, Op::Abs})
                if (scanOp(e, op)) return false;
            return !hasVarY(e);
        };
        bool gate = false;
        if (rootPhiDepth == 0 && polyCoefExprUpTo(A, pa, 2) &&
            polyCoefExprUpTo(B, pb, 3) &&
            polyCoefExprUpTo(C, pc, 3) && noTrans614(g)) {
            int nz = 0;
            for (Id ci : pa)
                if (!(isC(ci, 0) || boundVal(ci) == 0.0)) ++nz;
            gate = nz <= 1;
        }
        if (gate) {
            conds.resize(condMark);
            auto rationalInT = [&](Id e) {
                if (!noTrans614(e)) return false;
                std::vector<Id> stack{e};
                std::unordered_set<Id> seen;
                while (!stack.empty()) {
                    const Id cur = stack.back();
                    stack.pop_back();
                    if (cur == NIL || !seen.insert(cur).second)
                        continue;
                    const Node nd = t[cur];
                    if (nd.op == Op::Pow &&
                        (t[nd.b].op != Op::Const ||
                         t[nd.b].v != std::floor(t[nd.b].v)))
                        return false;
                    if (nd.a != NIL) stack.push_back(nd.a);
                    if (nd.b != NIL) stack.push_back(nd.b);
                }
                return true;
            };
            struct RootPhi {
                Id phi;   // t = phi(x), for back-substitution
                Id xt;    // x as a function of t (t in the x slot)
                Id p1;    // phi'(x) as a rational function of t
                Id p2;    // phi''(x) as a rational function of t
                Id sing;  // phi' != 0 condition expression in x
                int domKind;  // 0 none, 2: domE > 0
                Id domE;
            };
            const std::vector<RootPhi> cands = {
                {mk(Op::Sqrt, X), ipw(X, 2),
                 dv(cst(1), mul(cst(2), X)),
                 dv(cst(-1), mul(cst(4), ipw(X, 3))), X, 2, X},
                {mk(Op::Cbrt, X), ipw(X, 3),
                 dv(cst(1), mul(cst(3), ipw(X, 2))),
                 dv(cst(-2), mul(cst(9), ipw(X, 5))), X, 0, NIL},
                {mk(Op::Sqrt, sub(cst(1), X)),
                 sub(cst(1), ipw(X, 2)),
                 dv(cst(-1), mul(cst(2), X)),
                 dv(cst(-1), mul(cst(4), ipw(X, 3))),
                 sub(cst(1), X), 2, sub(cst(1), X)},
            };
            for (const RootPhi& pcand : cands) {
                auto atT = [&](Id e) {
                    return leanTree(simplifyTree(
                        substVar(e, 0, pcand.xt)));
                };
                const Id At = atT(A), Bt = atT(B), Ct = atT(C);
                const Id den = mul(At, mul(pcand.p1, pcand.p1));
                auto rewrite = [&](Id e) {
                    return leanTree(simplifyTree(e));
                };
                const Id P1 = rewrite(dv(
                    add(mul(At, pcand.p2), mul(Bt, pcand.p1)),
                    den));
                const Id P0 = rewrite(dv(Ct, den));
                const Id rhs =
                    (isC(g, 0) || boundVal(g) == 0.0)
                        ? cst(0)
                        : rewrite(dv(atT(g), den));
                // Refusal-cost prefilter (same shape the scan
                // used): transformed coefficients must be a
                // single fraction with numerator degree <= 4
                // and denominator degree <= 2 (or a polynomial
                // of degree <= 4); without it the inner call
                // runs on ~186 pool refusals and timeouts at
                // 5 s jump from 40 to 177 on the fast build.
                std::function<bool(Id, int)> smallRat =
                    [&](Id e, int depth) -> bool {
                    if (depth > 6) return false;
                    std::vector<Id> cc;
                    if (polyCoefExprUpTo(e, cc, 4)) return true;
                    const Node nd = t[e];
                    if (nd.op == Op::Div)
                        return polyCoefExprUpTo(nd.a, cc, 4) &&
                               polyCoefExprUpTo(nd.b, cc, 2);
                    if (nd.op == Op::Add || nd.op == Op::Sub)
                        return smallRat(nd.a, depth + 1) &&
                               smallRat(nd.b, depth + 1);
                    if (nd.op == Op::Mul)
                        return (polyCoefExprUpTo(nd.a, cc, 0) &&
                                smallRat(nd.b, depth + 1)) ||
                               (polyCoefExprUpTo(nd.b, cc, 0) &&
                                smallRat(nd.a, depth + 1));
                    if (nd.op == Op::Neg)
                        return smallRat(nd.a, depth + 1);
                    if (nd.op == Op::PowI &&
                        t[nd.a].op == Op::Var)
                        return nd.n >= -2 && nd.n <= 4;
                    if (nd.op == Op::Pow &&
                        t[nd.a].op == Op::Var &&
                        t[nd.b].op == Op::Const)
                        return t[nd.b].v >= -2 && t[nd.b].v <= 4;
                    return false;
                };
                if (!rationalInT(P1) || !rationalInT(P0) ||
                    !rationalInT(rhs) || !smallRat(P1, 0) ||
                    !smallRat(P0, 0) || !smallRat(rhs, 0))
                    continue;
                const std::size_t mark = conds.size();
                ++rootPhiDepth;
                const Id Y = dsolve2Var(cst(1), P1, P0, rhs);
                --rootPhiDepth;
                if (Y == NIL || scanOp(Y, Op::Int) ||
                    hasVarY(Y)) {
                    conds.resize(mark);
                    continue;
                }
                for (std::size_t i = mark; i < conds.size();
                     ++i) {
                    conds[i].e =
                        substVar(conds[i].e, 0, pcand.phi);
                    if (conds[i].lo)
                        conds[i].lo =
                            substVar(conds[i].lo, 0, pcand.phi);
                    if (conds[i].hi)
                        conds[i].hi =
                            substVar(conds[i].hi, 0, pcand.phi);
                }
                addCond(0, pcand.sing);  // phi' != 0
                if (pcand.domKind == 2)
                    addCond(2, pcand.domE);  // root domain
                const Id sol0 = substVar(Y, 0, pcand.phi);
                const Id sol = simplifyTree(foldExpLn(sol0));
                for (Id cand :
                     {leanTree(sol), sol, leanTree(sol0), sol0})
                    if (verify(cand)) return cand;
                conds.resize(mark);
            }
        }
    }
    // Round 616 (heavy pass, item 4 part 54): series pool --
    // trigonometric/hyperbolic change of independent variable
    // in dsolve2Var, generalising rounds 606/614's algebraic
    // phi blocks to t = sin(kx), cos(kx), tan(kx), sinh(kx),
    // cosh(kx), tanh(kx). A scan of the 558 Abbasi 4.7
    // refusals left after round 615 found one (idx 1688,
    // y'' - tan(x) y' + y = 0) whose transformed equation is
    // rational in t = sin(x) or tan(x) and already closes
    // through the families above; the block is the general
    // form of that move (scaled k, hyperbolic analogues and
    // forcing included), not a fit to the one case. Gate: A/B/C/g built only from
    // constants/parameters and sin/cos/tan(kx) (resp.
    // sinh/cosh/tanh(kx)) with one common bound k != 0 -- no
    // bare x and no other transcendental. The transformed
    // coefficients are computed in the algebra
    // (p(t) + s q(t))/d(t), s^2 = R(t) (R = 1-t^2, 1+t^2 or
    // t^2-1 by candidate; s is cos/sin/sqrt(1+t^2)/cosh/sinh/
    // 1/cosh respectively), with p/q/d polynomials in t of
    // degree <= 16 whose coefficients may carry parameters;
    // division rationalises by the conjugate p - s q. P1 =
    // (A phi'' + B phi')/(A phi'^2), P0 = C/(A phi'^2),
    // rhs = g/(A phi'^2) must come out rational in t (the
    // s-coefficient identically zero) and small (numerator
    // and denominator degree <= 8, the refusal-cost
    // prefilter). The t-equation goes back through dsolve2Var
    // once (static depth guard), conditions it registers in t
    // are rewritten in phi(x), phi' != 0 prints as a condition
    // where it is not automatic, and t = phi(x) is
    // substituted back. Acceptance only after residual
    // verification against the original equation; on an
    // interval where phi' != 0 (and phi is defined) phi is a
    // local diffeomorphism, so generality is preserved there.
    // Runs only where every earlier path refused, so earlier
    // forms stay byte-identical. Domain/branch: an interval
    // where phi' != 0, the printed form is defined and the
    // printed conditions (in phi(x)) hold.
    {
        static thread_local int trigPhiDepth = 0;
        if (trigPhiDepth == 0) {
            // Scan for trig/hyperbolic nodes and their k.
            double kval = 0.0;
            int family = 0;  // 1 trig, 2 hyperbolic
            bool scanOk = true, anyTrig = false;
            std::function<void(Id, int)> scan =
                [&](Id e, int depth) {
                if (!scanOk || e == NIL || depth > 64) {
                    if (depth > 64) scanOk = false;
                    return;
                }
                const Node nd = t[e];
                const bool isTrig = nd.op == Op::Sin ||
                    nd.op == Op::Cos || nd.op == Op::Tan;
                const bool isHyp = nd.op == Op::Sinh ||
                    nd.op == Op::Cosh || nd.op == Op::Tanh;
                if (isTrig || isHyp) {
                    anyTrig = true;
                    const int fam = isTrig ? 1 : 2;
                    if (family == 0) family = fam;
                    else if (family != fam) scanOk = false;
                    std::vector<Id> ac;
                    if (!polyCoefExprUpTo(nd.a, ac, 1) ||
                        ac.size() < 2 ||
                        !(isC(ac[0], 0) || boundVal(ac[0]) == 0.0)) {
                        scanOk = false;
                        return;
                    }
                    const double kv = boundVal(ac[1]);
                    if (!std::isfinite(kv) || kv == 0.0)
                        scanOk = false;
                    else if (kval == 0.0)
                        kval = kv;
                    else if (std::fabs(kv - kval) >
                             1e-12 * std::max(1.0, std::fabs(kval)))
                        scanOk = false;
                    return;
                }
                // Const/Var/Param nodes carry a = 0 (the X
                // node itself), so only recurse into a for
                // genuine unary/binary ops.
                if (nd.op != Op::Const && nd.op != Op::Var &&
                    nd.op != Op::Param && nd.a != NIL)
                    scan(nd.a, depth + 1);
                if (nd.b != NIL &&
                    (nd.op == Op::Add || nd.op == Op::Sub ||
                     nd.op == Op::Mul || nd.op == Op::Div ||
                     nd.op == Op::Pow || nd.op == Op::Atan2))
                    scan(nd.b, depth + 1);
            };
            scan(A, 0); scan(B, 0); scan(C, 0); scan(g, 0);
            if (scanOk && anyTrig) {
                using Poly = std::vector<Id>;
                auto isZeroC = [&](Id e) {
                    return isC(e, 0) || boundVal(e) == 0.0;
                };
                std::function<Poly(Poly)> trim =
                    [&](Poly p) -> Poly {
                    for (Id& c : p) c = simplifyTree(c);
                    while (p.size() > 1 && isZeroC(p.back()))
                        p.pop_back();
                    if (p.empty()) p.push_back(cst(0));
                    return p;
                };
                auto polyZero = [&](const Poly& p) {
                    for (Id c : p)
                        if (!isZeroC(c)) return false;
                    return true;
                };
                std::function<Poly(const Poly&, const Poly&, int)>
                    polyAdd = [&](const Poly& p, const Poly& q,
                                  int sign) -> Poly {
                    Poly r(std::max(p.size(), q.size()), cst(0));
                    for (std::size_t i = 0; i < r.size(); ++i) {
                        Id a = i < p.size() ? p[i] : cst(0);
                        Id b = i < q.size() ? q[i] : cst(0);
                        r[i] = sign > 0 ? add(a, b) : sub(a, b);
                    }
                    return trim(r);
                };
                std::function<Poly(const Poly&, const Poly&)>
                    polyMul = [&](const Poly& p,
                                  const Poly& q) -> Poly {
                    if (polyZero(p) || polyZero(q))
                        return Poly{cst(0)};
                    Poly r(p.size() + q.size() - 1, cst(0));
                    for (std::size_t i = 0; i < p.size(); ++i)
                        for (std::size_t j = 0; j < q.size(); ++j)
                            r[i + j] = add(r[i + j],
                                           mul(p[i], q[j]));
                    return trim(r);
                };
                auto polyScale = [&](const Poly& p, Id f) {
                    Poly r = p;
                    for (Id& c : r) c = mul(c, f);
                    return trim(r);
                };
                // Value (p + s q)/d with s^2 = R (poly in t).
                struct RatS { Poly p, q, d; bool ok; };
                auto badRat = []() {
                    return RatS{Poly{}, Poly{}, Poly{}, false};
                };
                std::function<bool(const RatS&)> ratOk =
                    [&](const RatS& v) {
                    return v.ok && v.p.size() <= 17 &&
                           v.q.size() <= 17 && v.d.size() <= 17 &&
                           !polyZero(v.d);
                };
                // Candidate table. kind: 0 sin, 1 cos, 2 tan,
                // 3 sinh, 4 cosh, 5 tanh.
                for (int kind = 0; kind < 6; ++kind) {
                    if ((family == 1) != (kind < 3)) continue;
                    const Poly R = (kind == 0 || kind == 1 ||
                                    kind == 5)
                        ? Poly{cst(1), cst(0), cst(-1)}
                        : (kind == 4)
                              ? Poly{cst(-1), cst(0), cst(1)}
                              : Poly{cst(1), cst(0), cst(1)};
                    auto ratAdd = [&](const RatS& a,
                                      const RatS& b, int sign) {
                        if (!ratOk(a) || !ratOk(b))
                            return badRat();
                        RatS r;
                        r.p = polyAdd(polyMul(a.p, b.d),
                                      polyMul(b.p, a.d), sign);
                        r.q = polyAdd(polyMul(a.q, b.d),
                                      polyMul(b.q, a.d), sign);
                        r.d = polyMul(a.d, b.d);
                        r.ok = true;
                        return ratOk(r) ? r : badRat();
                    };
                    auto ratMul = [&](const RatS& a,
                                      const RatS& b) {
                        if (!ratOk(a) || !ratOk(b))
                            return badRat();
                        RatS r;
                        r.p = polyAdd(
                            polyMul(a.p, b.p),
                            polyMul(R, polyMul(a.q, b.q)), 1);
                        r.q = polyAdd(polyMul(a.p, b.q),
                                      polyMul(a.q, b.p), 1);
                        r.d = polyMul(a.d, b.d);
                        r.ok = true;
                        return ratOk(r) ? r : badRat();
                    };
                    auto ratDiv = [&](const RatS& a,
                                      const RatS& b) {
                        if (!ratOk(a) || !ratOk(b) ||
                            (polyZero(b.p) && polyZero(b.q)))
                            return badRat();
                        RatS r;
                        r.p = polyScale(
                            polyAdd(polyMul(a.p, b.p),
                                    polyMul(R,
                                            polyMul(a.q, b.q)),
                                    -1),
                            cst(1));
                        r.p = polyMul(r.p, b.d);
                        r.q = polyMul(
                            polyAdd(polyMul(a.q, b.p),
                                    polyMul(a.p, b.q), -1),
                            b.d);
                        r.d = polyMul(
                            a.d,
                            polyAdd(polyMul(b.p, b.p),
                                    polyMul(R,
                                            polyMul(b.q, b.q)),
                                    -1));
                        r.ok = true;
                        return ratOk(r) ? r : badRat();
                    };
                    std::function<RatS(Id, int)> evalRat =
                        [&](Id e, int depth) -> RatS {
                        if (e == NIL || depth > 64)
                            return badRat();
                        const Node nd = t[e];
                        auto leaf = [&](Poly p, Poly q, Poly d) {
                            RatS r{trim(p), trim(q), trim(d),
                                   true};
                            return ratOk(r) ? r : badRat();
                        };
                        const Poly zero{cst(0)}, one{cst(1)};
                        const Poly tpoly{cst(0), cst(1)};
                        switch (nd.op) {
                            case Op::Sin: case Op::Cos:
                            case Op::Tan: case Op::Sinh:
                            case Op::Cosh: case Op::Tanh: {
                                // sin/cos/tan (resp. sinh/cosh/
                                // tanh) in t and s, per kind.
                                const int which =
                                    (nd.op == Op::Sin ||
                                     nd.op == Op::Sinh) ? 0
                                    : (nd.op == Op::Cos ||
                                       nd.op == Op::Cosh) ? 1
                                                          : 2;
                                if (kind == 0 || kind == 3)
                                    // t = sin/sinh, s = cos/cosh
                                    return which == 0
                                        ? leaf(tpoly, zero, one)
                                        : which == 1
                                              ? leaf(zero, one,
                                                     one)
                                              : leaf(zero, tpoly,
                                                     R);  // t/s
                                if (kind == 1 || kind == 4)
                                    // t = cos/cosh, s = sin/sinh
                                    return which == 1
                                        ? leaf(tpoly, zero, one)
                                        : which == 0
                                              ? leaf(zero, one,
                                                     one)
                                              : leaf(zero, one,
                                                     tpoly);
                                // t = tan/tanh, s = 1/cos or
                                // 1/cosh: cos = 1/s, sin = t/s
                                return which == 2
                                    ? leaf(tpoly, zero, one)
                                    : which == 1
                                          ? leaf(zero, one,
                                                 R)  // 1/s
                                          : leaf(zero, tpoly,
                                                 R);  // t/s
                            }
                            case Op::Add:
                                return ratAdd(
                                    evalRat(nd.a, depth + 1),
                                    evalRat(nd.b, depth + 1), 1);
                            case Op::Sub:
                                return ratAdd(
                                    evalRat(nd.a, depth + 1),
                                    evalRat(nd.b, depth + 1), -1);
                            case Op::Mul:
                                return ratMul(
                                    evalRat(nd.a, depth + 1),
                                    evalRat(nd.b, depth + 1));
                            case Op::Div:
                                return ratDiv(
                                    evalRat(nd.a, depth + 1),
                                    evalRat(nd.b, depth + 1));
                            case Op::Neg: {
                                RatS v = evalRat(nd.a, depth + 1);
                                if (!v.ok) return v;
                                v.p = polyScale(v.p, cst(-1));
                                v.q = polyScale(v.q, cst(-1));
                                return v;
                            }
                            case Op::PowI: {
                                if (nd.n > 6 || nd.n < -6)
                                    return badRat();
                                RatS base =
                                    evalRat(nd.a, depth + 1);
                                RatS r = leaf(one, zero, one);
                                const int m = nd.n < 0 ? -nd.n
                                                       : nd.n;
                                for (int i = 0; i < m; ++i)
                                    r = ratMul(r, base);
                                return nd.n < 0
                                           ? ratDiv(leaf(one, zero,
                                                         one),
                                                    r)
                                           : r;
                            }
                            case Op::Pow: {
                                const double ev = boundVal(nd.b);
                                if (!std::isfinite(ev) ||
                                    ev != std::floor(ev) ||
                                    std::fabs(ev) > 6.0)
                                    return badRat();
                                RatS base =
                                    evalRat(nd.a, depth + 1);
                                RatS r = leaf(one, zero, one);
                                const int m =
                                    (int)std::fabs(ev);
                                for (int i = 0; i < m; ++i)
                                    r = ratMul(r, base);
                                return ev < 0
                                           ? ratDiv(leaf(one, zero,
                                                         one),
                                                    r)
                                           : r;
                            }
                            default:
                                if (!nd.hasX && !hasVarY(e))
                                    return leaf(Poly{e}, zero,
                                                one);
                                return badRat();
                        }
                    };
                    // tan in kind 0/3 is t/s = s*t/R and
                    // cos/sin in kind 2/5 are 1/s = s/R,
                    // t/s = s*t/R (s^2 = R).
                    const RatS At = evalRat(A, 0);
                    const RatS Bt = evalRat(B, 0);
                    const RatS Ct = evalRat(C, 0);
                    const RatS gt = evalRat(g, 0);
                    if (!At.ok || !Bt.ok || !Ct.ok || !gt.ok)
                        continue;
                    const Id kId = cst(kval);
                    const Id kx = mul(kId, X);
                    Id phi = NIL, sing = NIL;
                    RatS phi1, phi2;
                    const Poly zero{cst(0)}, one{cst(1)};
                    const Poly tpoly{cst(0), cst(1)};
                    auto mkRat = [&](Poly p, Poly q, Poly d) {
                        RatS r{trim(p), trim(q), trim(d), true};
                        return r;
                    };
                    switch (kind) {
                        case 0:
                            phi = mk(Op::Sin, kx);
                            sing = mk(Op::Cos, kx);
                            phi1 = mkRat(zero, Poly{kId}, one);
                            phi2 = mkRat(
                                Poly{cst(0),
                                     mul(cst(-kval * kval),
                                         cst(1))},
                                zero, one);
                            break;
                        case 1:
                            phi = mk(Op::Cos, kx);
                            sing = mk(Op::Sin, kx);
                            phi1 = mkRat(zero, Poly{ng(kId)},
                                         one);
                            phi2 = mkRat(
                                Poly{cst(0),
                                     cst(-kval * kval)},
                                zero, one);
                            break;
                        case 2: {
                            phi = mk(Op::Tan, kx);
                            sing = mk(Op::Cos, kx);
                            const Poly u{cst(kval), cst(0),
                                         cst(kval)};
                            phi1 = mkRat(u, zero, one);
                            phi2 = mkRat(
                                Poly{cst(0),
                                     cst(2 * kval * kval),
                                     cst(0),
                                     cst(2 * kval * kval)},
                                zero, one);
                            break;
                        }
                        case 3:
                            phi = mk(Op::Sinh, kx);
                            phi1 = mkRat(zero, Poly{kId}, one);
                            phi2 = mkRat(
                                Poly{cst(0), cst(kval * kval)},
                                zero, one);
                            break;
                        case 4:
                            phi = mk(Op::Cosh, kx);
                            sing = mk(Op::Sinh, kx);
                            phi1 = mkRat(zero, Poly{kId}, one);
                            phi2 = mkRat(
                                Poly{cst(0), cst(kval * kval)},
                                zero, one);
                            break;
                        default: {
                            phi = mk(Op::Tanh, kx);
                            const Poly u{cst(kval), cst(0),
                                         cst(-kval)};
                            phi1 = mkRat(u, zero, one);
                            phi2 = mkRat(
                                Poly{cst(0),
                                     cst(-2 * kval * kval),
                                     cst(0),
                                     cst(2 * kval * kval)},
                                zero, one);
                            break;
                        }
                    }
                    const RatS den =
                        ratMul(At, ratMul(phi1, phi1));
                    const RatS P1v = ratDiv(
                        ratAdd(ratMul(At, phi2),
                               ratMul(Bt, phi1), 1),
                        den);
                    const RatS P0v = ratDiv(Ct, den);
                    const RatS rhsv = ratDiv(gt, den);
                    auto rationalTree = [&](const RatS& v0,
                                            Id& out) {
                        if (!v0.ok || !polyZero(v0.q) ||
                            v0.p.size() > 13 || v0.d.size() > 13)
                            return false;
                        RatS v = v0;
                        // Cancel the common polynomial factor
                        // of numerator and denominator (numeric
                        // coefficients, Euclidean gcd as in
                        // round 610): the RatS division above
                        // leaves e.g. -2t(1-t^2)^2/(1-t^2)^3
                        // for 2t/(t^2-1), a spelling no inner
                        // family recognises.
                        {
                            auto numVec = [&](const Poly& p,
                                              std::vector<
                                                  long double>& w) {
                                w.clear();
                                for (Id c : p) {
                                    const double bv =
                                        boundVal(c);
                                    if (!std::isfinite(bv))
                                        return false;
                                    w.push_back(bv);
                                }
                                while (w.size() > 1 &&
                                       w.back() == 0.0L)
                                    w.pop_back();
                                return true;
                            };
                            std::vector<long double> pv, dvv;
                            if (numVec(v.p, pv) &&
                                numVec(v.d, dvv)) {
                                auto degOf =
                                    [](const std::vector<
                                           long double>& w) {
                                        int d = (int)w.size() - 1;
                                        while (d > 0 &&
                                               w[d] == 0.0L)
                                            --d;
                                        return d;
                                    };
                                auto scaleOf =
                                    [&](const std::vector<
                                            long double>& w) {
                                        long double m = 0;
                                        for (long double c : w)
                                            m = std::max(
                                                m, std::fabs(c));
                                        return m;
                                    };
                                std::function<
                                    std::vector<long double>(
                                        std::vector<long double>,
                                        const std::vector<
                                            long double>&)>
                                    polyMod =
                                        [&](std::vector<long double>
                                                p,
                                            const std::vector<
                                                long double>& q) {
                                            const long double tol =
                                                1e-10L *
                                                std::max(
                                                    1.0L,
                                                    scaleOf(p));
                                            const int dq =
                                                degOf(q);
                                            for (int d = degOf(p);
                                                 d >= dq; --d) {
                                                if (std::fabs(p[d]) <=
                                                    tol)
                                                    continue;
                                                const long double f =
                                                    p[d] / q[dq];
                                                for (int k = 0;
                                                     k <= dq; ++k)
                                                    p[d - dq + k] -=
                                                        f * q[k];
                                            }
                                            for (long double& c : p)
                                                if (std::fabs(c) <=
                                                    tol)
                                                    c = 0.0L;
                                            while (p.size() > 1 &&
                                                   p.back() ==
                                                       0.0L)
                                                p.pop_back();
                                            return p;
                                        };
                                std::vector<long double> ga = pv,
                                                         gb = dvv;
                                for (int it = 0; it < 24; ++it) {
                                    if (scaleOf(gb) == 0.0L)
                                        break;
                                    std::vector<long double> r =
                                        polyMod(ga, gb);
                                    ga = gb;
                                    gb = r;
                                    if (scaleOf(gb) == 0.0L)
                                        break;
                                }
                                const int dg = degOf(ga);
                                if (dg >= 1 &&
                                    scaleOf(ga) > 0.0L &&
                                    scaleOf(pv) > 0.0L) {
                                    auto divide =
                                        [&](const std::vector<
                                                long double>& p,
                                            Poly& outP) {
                                            const int dp =
                                                degOf(p);
                                            if (dp < dg)
                                                return false;
                                            std::vector<long double>
                                                r = p;
                                            std::vector<long double>
                                                quo(dp - dg + 1,
                                                    0.0L);
                                            const long double tol =
                                                1e-8L *
                                                std::max(
                                                    1.0L,
                                                    scaleOf(p));
                                            for (int d = dp;
                                                 d >= dg; --d) {
                                                const long double f =
                                                    r[d] / ga[dg];
                                                quo[d - dg] = f;
                                                for (int k = 0;
                                                     k <= dg; ++k)
                                                    r[d - dg + k] -=
                                                        f * ga[k];
                                            }
                                            for (long double c : r)
                                                if (std::fabs(c) >
                                                    tol)
                                                    return false;
                                            outP.clear();
                                            for (long double q :
                                                 quo) {
                                                const long double
                                                    rq =
                                                        std::round(
                                                            q);
                                                if (std::fabs(q - rq) <
                                                    1e-9L)
                                                    q = rq;
                                                outP.push_back(
                                                    cst((double)q));
                                            }
                                            outP = trim(outP);
                                            return true;
                                        };
                                    Poly np, nd;
                                    if (divide(pv, np) &&
                                        divide(dvv, nd)) {
                                        v.p = np;
                                        v.d = nd;
                                    }
                                }
                            }
                        }
                        if (v.p.size() > 9 || v.d.size() > 9)
                            return false;
                        auto treeOf = [&](const Poly& p) {
                            Id r = cst(0);
                            for (std::size_t i = 0; i < p.size();
                                 ++i) {
                                if (isZeroC(p[i])) continue;
                                const Id term =
                                    i == 0 ? p[i]
                                    : i == 1 ? mul(p[i], X)
                                             : mul(p[i],
                                                   ipw(X, (int)i));
                                r = add(r, term);
                            }
                            return simplifyTree(r);
                        };
                        out = leanTree(simplifyTree(
                            dv(treeOf(v.p), treeOf(v.d))));
                        return true;
                    };
                    Id P1, P0, rhs;
                    if (!rationalTree(P1v, P1) ||
                        !rationalTree(P0v, P0) ||
                        !rationalTree(rhsv, rhs))
                        continue;
                    conds.resize(condMark);
                    const std::size_t mark = conds.size();
                    ++trigPhiDepth;
                    const Id Y = dsolve2Var(cst(1), P1, P0, rhs);
                    --trigPhiDepth;
                    if (Y == NIL || scanOp(Y, Op::Int) ||
                        hasVarY(Y)) {
                        conds.resize(mark);
                        continue;
                    }
                    for (std::size_t i = mark; i < conds.size();
                         ++i) {
                        conds[i].e =
                            substVar(conds[i].e, 0, phi);
                        if (conds[i].lo)
                            conds[i].lo =
                                substVar(conds[i].lo, 0, phi);
                        if (conds[i].hi)
                            conds[i].hi =
                                substVar(conds[i].hi, 0, phi);
                    }
                    if (sing != NIL) addCond(0, sing);
                    // Reject a candidate whose rewritten
                    // conditions hold at no sample point (e.g.
                    // t=sinh(x) closing through schyp2f1 with
                    // 0 <= sinh(x)^2+1 <= 1): the residual check
                    // alone ignores conds, and a vacuous domain
                    // is not a solution. Conditions that do not
                    // evaluate (unbound parameters) never reject.
                    {
                        bool satisfiable = conds.size() == mark;
                        static const long double grid[] = {
                            0.03L, 0.13L, 0.3L, 0.53L, 0.7L,
                            0.91L, 1.1L, 1.4L, 1.9L, 2.6L,
                            -0.13L, -0.43L, -0.91L, -1.4L};
                        for (long double xv : grid) {
                            if (satisfiable) break;
                            bool okPt = true, undecided = false;
                            for (std::size_t i = mark;
                                 i < conds.size() && okPt; ++i) {
                                const auto& c = conds[i];
                                const long double v =
                                    evalAtL(c.e, xv);
                                if (!std::isfinite(v)) {
                                    undecided = true;
                                    continue;
                                }
                                if (c.kind == 0 && v == 0.0L)
                                    okPt = false;
                                else if (c.kind == 1 &&
                                         v < -1e-9L)
                                    okPt = false;
                                else if (c.kind == 2 && v <= 0.0L)
                                    okPt = false;
                                else if (c.kind == 3) {
                                    const long double lo =
                                        c.lo ? evalAtL(c.lo, xv)
                                             : -1e300L;
                                    const long double hi =
                                        c.hi ? evalAtL(c.hi, xv)
                                             : 1e300L;
                                    if (!std::isfinite(lo) ||
                                        !std::isfinite(hi))
                                        undecided = true;
                                    else if (v < lo - 1e-9L ||
                                             v > hi + 1e-9L)
                                        okPt = false;
                                }
                            }
                            if (okPt && !undecided)
                                satisfiable = true;
                            else if (okPt && undecided &&
                                     xv == grid[13])
                                satisfiable = true;
                        }
                        if (!satisfiable) {
                            conds.resize(mark);
                            continue;
                        }
                    }
                    const Id sol0 = substVar(Y, 0, phi);
                    const Id sol = simplifyTree(foldExpLn(sol0));
                    for (Id cand :
                         {leanTree(sol), sol, leanTree(sol0),
                          sol0})
                        if (verify(cand)) return cand;
                    conds.resize(mark);
                }
            }
        }
    }
    conds.resize(condMark);
    return NIL;
}

// Round 576 (heavy pass, item 4 part 14): extraction/interface --
// Abbasi section 4.6 (second-order non-linear, 1,223 rows never
// downloaded; extract_r576.py) classified 219 missing-y
// (y'' = f(x, y')), 534 autonomous (y'' = f(y, y'), x absent),
// 50 missing-y', 254 general, rest not-single/parse/degree>1 in
// y''. New interface dsolve2nl(f), f in x, y, z with z = y',
// closes the two reducible families through the first-order
// solver of rounds 569-575:
//  (a) missing y: p = y' satisfies p' = f(x, p), solved by
//      dsolve1 (C1), then y = int p dx + C2 (antiderClosed);
//  (b) autonomous: p dp/dy = f(y, p), so dp/dy = f(y, p)/p is
//      first-order for p as a function of y (dsolve1 on the
//      swapped variables, C1), then x = int dy/p(y) + C2 is
//      inverted for y by invertPhi (principal branch; equilibria
//      p = 0 / constant-y and sign branches of even roots are not
//      in the printed form, as in Bernoulli/separable).
// Acceptance only after numeric residual verification of the
// full general solution y'' - f(x, y, y') = 0 under generic
// parameter bindings (C1, C2 included); domain is where f and
// the printed form are defined and the printed conditions hold.
// General f(x, y, y') and missing-y' shapes refuse cleanly.
inline Id Engine::dsolve2Nl(Id f) {
    if (scanOp(f, Op::Pw) || scanOp(f, Op::Dirac) ||
        scanOp(f, Op::Int) || scanOp(f, Op::VarU) ||
        scanOp(f, Op::VarYp))
        return NIL;
    const std::size_t condMark = conds.size();
    auto verify = [&](Id cand) -> bool {
        if (cand == NIL || scanOp(cand, Op::Int) || hasVarY(cand) ||
            scanOp(cand, Op::VarZ))
            return false;
        const Id d1 = diff(cand), d2 = diff(d1);
        const Id fval = substVar(substVar(f, 2, d1), 1, cand);
        std::vector<std::size_t> unbound;
        for (std::size_t i = 0; i < paramVals.size(); ++i)
            if (std::isnan(static_cast<double>(paramVals[i])))
                unbound.push_back(i);
        static const long double sets[][8] = {
            {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
            {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L, 1.07L, 0.37L},
            {0.71L, 0.23L, 2.11L, 1.43L, 0.53L, 1.71L, 0.89L, 2.29L},
            {-2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
            {1.37L, -0.59L, 0.71L, 2.03L, 1.19L, 0.67L, 1.61L, 0.43L},
            {4.13L, 2.71L, 1.03L, 0.31L, 2.23L, 1.79L, 0.57L, 1.23L},
        };
        static const long double pts[] = {0.3L, 0.7L, 1.1L, 1.7L,
                                          2.63L, -0.43L, 0.13L, 3.1L};
        const int nSets = unbound.empty() ? 1 : 6;
        for (int s = 0; s < nSets; ++s) {
            for (std::size_t k = 0; k < unbound.size(); ++k)
                paramVals[unbound[k]] =
                    sets[s][k % 8] *
                    (1.0L + 0.17L * static_cast<long double>(k / 8));
            int good = 0;
            bool bad = false;
            for (long double x : pts) {
                const long double y2 = evalAtL(d2, x);
                const long double fv = evalAtL(fval, x);
                if (!std::isfinite(y2) || !std::isfinite(fv)) continue;
                const long double scale =
                    std::max({1.0L, std::fabs(y2), std::fabs(fv)});
                if (std::fabs(y2 - fv) > 1e-7L * scale) {
                    bad = true;
                    break;
                }
                ++good;
            }
            for (std::size_t k : unbound)
                paramVals[k] =
                    std::numeric_limits<long double>::quiet_NaN();
            if (!bad && good >= 3) return true;
        }
        return false;
    };
    // Fold exp(c*ln|u| + rest) to u^c*exp(rest) before integrating
    // (same fold as dsolve2Var: antiderClosed refuses
    // exp(-ln(abs(x))) but closes 1/x; residual check decides).
    std::function<Id(Id)> foldExpLn = [&](Id e) -> Id {
        const Node nd = t[e];
        if (nd.op == Op::Exp) {
            std::vector<std::pair<Id, int>> terms;
            std::function<bool(Id, int)> split =
                [&](Id g, int sign) -> bool {
                if (t[g].op == Op::Add)
                    return split(t[g].a, sign) && split(t[g].b, sign);
                if (t[g].op == Op::Sub)
                    return split(t[g].a, sign) && split(t[g].b, -sign);
                if (t[g].op == Op::Neg) return split(t[g].a, -sign);
                terms.push_back({g, sign});
                return terms.size() <= 8;
            };
            if (split(nd.a, 1)) {
                Id rest = cst(0), prod = cst(1);
                bool folded = false;
                for (auto [term, sign] : terms) {
                    Id coeff = cst(sign), base = NIL;
                    bool ok = true;
                    std::function<void(Id, int)> walk =
                        [&](Id g, int inv) {
                        if (!ok) return;
                        if (!t[g].hasX) {
                            coeff = inv ? dv(coeff, g)
                                        : mul(coeff, g);
                            return;
                        }
                        const Node fn = t[g];
                        if (fn.op == Op::Ln && base == NIL && !inv) {
                            base = t[fn.a].op == Op::Abs
                                       ? t[fn.a].a : fn.a;
                            return;
                        }
                        if (fn.op == Op::Mul) {
                            walk(fn.a, inv); walk(fn.b, inv);
                            return;
                        }
                        if (fn.op == Op::Div) {
                            walk(fn.a, inv); walk(fn.b, inv ^ 1);
                            return;
                        }
                        if (fn.op == Op::Neg) {
                            coeff = ng(coeff); walk(fn.a, inv);
                            return;
                        }
                        ok = false;
                    };
                    walk(term, 0);
                    if (ok && base != NIL) {
                        const double cv = boundVal(coeff);
                        prod = mul(prod,
                                   isC(coeff, 1) ? base
                                   : isC(coeff, -1) ? dv(cst(1), base)
                                   : std::isfinite(cv) &&
                                             cv == std::floor(cv) &&
                                             std::fabs(cv) <= 12.0
                                       ? ipw(base, static_cast<int>(cv))
                                       : pw(base, coeff));
                        folded = true;
                    } else {
                        rest = sign > 0 ? add(rest, term)
                                        : sub(rest, term);
                    }
                }
                if (folded)
                    return isC(rest, 0)
                               ? prod
                               : mul(prod, mk(Op::Exp, rest));
            }
            return e;
        }
        switch (nd.op) {
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
            case Op::Pow:
                return mk(nd.op, foldExpLn(nd.a), foldExpLn(nd.b));
            case Op::PowI: return ipw(foldExpLn(nd.a), nd.n);
            case Op::Neg: case Op::Sin: case Op::Cos: case Op::Tan:
            case Op::Ln: case Op::Sqrt: case Op::Abs: case Op::Atan:
            case Op::Sinh: case Op::Cosh: case Op::Tanh:
            case Op::Asin: case Op::Acos: case Op::Erf:
            case Op::Cbrt:
                return mk(nd.op, foldExpLn(nd.a));
            default: return e;
        }
    };
    auto antiderTry = [&](Id g) -> Id {
        const std::size_t mark = conds.size();
        Id r = antiderClosed(simplifyTree(foldExpLn(g)));
        if (r == NIL) {
            conds.resize(mark);
            r = antiderClosed(g);
        }
        return r;
    };
    if (hasVarY(f)) {
        // Affine in (y, z) with x-only coefficients is the linear
        // family already closed: y'' = alpha(x)*y + beta(x)*z +
        // gamma(x) delegates to dsolve2var(1, -beta, -alpha,
        // gamma). Coefficients read off at (y, z) = (0,0), (1,0),
        // (0,1); a wrong read (non-affine f) is caught by the
        // residual verification, then the reducible paths run.
        const Id gamma = simplifyTree(substVar(substVar(f, 1, cst(0)), 2, cst(0)));
        const Id alpha = simplifyTree(sub(
            substVar(substVar(f, 1, cst(1)), 2, cst(0)), gamma));
        const Id beta = simplifyTree(sub(
            substVar(substVar(f, 1, cst(0)), 2, cst(1)), gamma));
        if (!hasVarY(alpha) && !scanOp(alpha, Op::VarZ) &&
            !hasVarY(beta) && !scanOp(beta, Op::VarZ) &&
            !hasVarY(gamma) && !scanOp(gamma, Op::VarZ)) {
            const Id r = dsolve2Var(cst(1), ng(beta), ng(alpha), gamma);
            if (r != NIL && verify(r)) return r;
            conds.resize(condMark);
        }
    }
    if (!hasVarY(f)) {
        // (a) missing y: p' = f(x, p) with p in the y slot.
        const Id fp = simplifyTree(substVar(f, 2, Y));
        const Id p = dsolve1(fp, false, cst(0), cst(0));
        if (p != NIL && !hasVarY(p) && !scanOp(p, Op::Int)) {
            const Id I = antiderTry(p);
            if (I != NIL) {
                const Id sol = simplifyTree(add(I, param("C2")));
                for (Id cand : {leanTree(sol), sol})
                    if (verify(cand)) return cand;
            }
        }
        conds.resize(condMark);
        return NIL;
    }
    if (!t[f].hasX) {
        // (b) autonomous: dp/dy = f(y, p)/p. Swap y into the x
        // slot first, then put p in the y slot for dsolve1.
        const Id g = simplifyTree(dv(
            substVar(swapVarX(f, 1), 2, Y), Y));
        const Id P = dsolve1(g, false, cst(0), cst(0));
        if (P != NIL && !hasVarY(P) && !scanOp(P, Op::Int) &&
            t[P].hasX) {
            // x = Phi(y) + C2, Phi = int dy/P(y); the dummy x in
            // the integral stands for y, so its conditions swap
            // back to y (separable1 pattern).
            const std::size_t mark2 = conds.size();
            const Id phi = antiderTry(dv(cst(1), P));
            if (phi != NIL) {
                for (std::size_t i = mark2; i < conds.size(); ++i) {
                    conds[i].e = swapVarX(conds[i].e, 1);
                    if (conds[i].kind == 3) {
                        conds[i].lo = swapVarX(conds[i].lo, 1);
                        conds[i].hi = swapVarX(conds[i].hi, 1);
                    }
                }
                const Id sol0 = invertPhi(
                    leanTree(simplifyTree(phi)),
                    sub(X, param("C2")), 0);
                if (sol0 != NIL) {
                    const Id sol = leanTree(simplifyTree(sol0));
                    for (Id cand : {sol, sol0})
                        if (verify(cand)) return cand;
                }
            }
        }
        conds.resize(condMark);
        return NIL;
    }
    // Round 586 (heavy pass, item 4 part 24): extraction/interface
    // -- the general / missing-y' remainder of Abbasi section 4.6
    // (254 + 50 rows, all refusing after round 576; numeric
    // scaling classification found ~140 weighted-homogeneous).
    // Weighted-homogeneous second order:
    // f(l*x, l^k*y, l^(k-1)*z) = l^(k-2)*f(x, y, z). With
    // t = ln x and y = x^k*u(t) the equation becomes autonomous,
    // u_tt = F(u, u_t) - (2k-1)*u_t - k*(k-1)*u, where
    // F(u, w) = f(1, u, k*u + w); that autonomous equation is
    // handed back to dsolve2Nl itself (affine / missing-u /
    // p dp/du paths; it has no x, so no recursion into this
    // block), and y = x^k*u(ln x). Euler's theorem for the
    // scaling, x*f_x + k*y*f_y + (k-1)*z*f_z = (k-2)*f, gives
    // k = (-2f - x*f_x + z*f_z)/(y*f_y + z*f_z - f), extracted
    // symbolically when the ratio cancels, else at base points,
    // snapped to a
    // nearby rational when constant under generic bindings, and
    // always confirmed by reconstructing
    // f(x,y,z) = x^(k-2)*F(y/x^k, z/x^(k-1) - k*y/x^k) on a grid
    // under generic parameter bindings before any solver runs
    // (weightedHomog1 pattern), so a grid coincidence can never
    // print a wrong solution: acceptance is only after residual
    // verification of the full solution. Conditions the inner
    // solve states on (t, u, u_t) are rewritten on
    // (ln x, y/x^k, z/x^(k-1) - k*y/x^k). Domain/branch: x > 0
    // (t = ln x, principal branch; the printed form carries
    // ln(x)), wherever f and the printed form are defined and
    // the printed conditions hold; equilibria / sign branches
    // of the inner autonomous solve are outside the printed
    // form, as in that path. Runs only where the affine,
    // missing-y and autonomous paths above already refused, so
    // every earlier form stays byte-identical.
    {
        std::size_t nodeCnt = 0;
        {
            std::unordered_map<Id, char> seen;
            std::vector<Id> st{f};
            while (!st.empty()) {
                const Id i = st.back();
                st.pop_back();
                if (!seen.emplace(i, 1).second) continue;
                if (++nodeCnt > 500) break;
                const Node nd = t[i];
                if (nd.a) st.push_back(nd.a);
                if (nd.b) st.push_back(nd.b);
                if (nd.c) st.push_back(nd.c);
            }
        }
        if (nodeCnt <= 500) {
            const Id fx = diff(f);
            const Id fy = diffWrt(f, 1);
            const Id fz = diffWrt(f, 2);
            const Id num = add(sub(mul(cst(-2), f), mul(X, fx)),
                               mul(Z, fz));
            const Id den = sub(add(mul(Y, fy), mul(Z, fz)), f);
            if (!structZero(den)) {
                std::vector<std::size_t> unbound;
                for (std::size_t i = 0; i < paramVals.size(); ++i)
                    if (std::isnan(
                            static_cast<double>(paramVals[i])))
                        unbound.push_back(i);
                static const long double sets[][8] = {
                    {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L,
                     2.63L, 1.53L},
                    {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L,
                     1.07L, 0.37L},
                    {0.71L, 0.23L, 2.11L, 1.43L, 0.53L, 1.71L,
                     0.89L, 2.29L},
                };
                auto evalXYZ = [&](Id e, long double xv,
                                   long double yv, long double zv) {
                    return evalAtL(
                        substVar(substVar(e, 1, cst(yv)), 2,
                                 cst(zv)),
                        xv);
                };
                std::function<bool(Id, Id)> numericEq =
                    [&](Id a, Id b) {
                        static const long double xs[] = {0.3L, 0.7L,
                                                         1.3L, 2.1L};
                        static const long double ys[] = {0.4L, 0.9L,
                                                         1.6L};
                        static const long double zs[] = {0.5L, 1.1L,
                                                         -0.6L};
                        const int nSets = unbound.empty() ? 1 : 3;
                        for (int s = 0; s < nSets; ++s) {
                            for (std::size_t j = 0;
                                 j < unbound.size(); ++j)
                                paramVals[unbound[j]] =
                                    sets[s][j % 8] *
                                    (1.0L + 0.17L *
                                                static_cast<
                                                    long double>(
                                                    j / 8));
                            int good = 0;
                            bool bad = false;
                            for (long double xv : xs)
                                for (long double yv : ys)
                                    for (long double zv : zs) {
                                        const long double av =
                                            evalXYZ(a, xv, yv, zv);
                                        const long double bv =
                                            evalXYZ(b, xv, yv, zv);
                                        if (!std::isfinite(av) ||
                                            !std::isfinite(bv))
                                            continue;
                                        const long double scale =
                                            std::max(
                                                {1.0L, std::fabs(av),
                                                 std::fabs(bv)});
                                        if (std::fabs(av - bv) >
                                            1e-8L * scale) {
                                            bad = true;
                                            break;
                                        }
                                        ++good;
                                    }
                            for (std::size_t j : unbound)
                                paramVals[j] =
                                    std::numeric_limits<
                                        long double>::quiet_NaN();
                            if (bad) return false;
                            if (good >= 8) return true;
                        }
                        return false;
                    };
                std::vector<Id> kCands;
                {
                    const Id k =
                        leanTree(simplifyTree(dv(num, den)));
                    if (!t[k].hasX && !hasVarY(k) &&
                        !scanOp(k, Op::VarZ)) {
                        kCands.push_back(k);
                    } else {
                        static const double base[][3] = {
                            {1, 1, 1}, {2, 1, 1}, {1, 2, 1},
                            {1, 1, 2}, {0.7, 1.3, 0.9}, {3, 2, 1}};
                        for (const auto& bp : base) {
                            const Id cand = leanTree(simplifyTree(
                                substVar(
                                    substVar(
                                        substVar(dv(num, den), 0,
                                                 cst(bp[0])),
                                        1, cst(bp[1])),
                                    2, cst(bp[2]))));
                            if (!t[cand].hasX && !hasVarY(cand) &&
                                !scanOp(cand, Op::VarZ))
                                kCands.push_back(cand);
                        }
                    }
                }
                auto snapK = [&](Id k) {
                    long double vals[3];
                    const int nSets = unbound.empty() ? 1 : 3;
                    for (int s = 0; s < nSets; ++s) {
                        for (std::size_t j = 0; j < unbound.size();
                             ++j)
                            paramVals[unbound[j]] =
                                sets[s][j % 8] *
                                (1.0L + 0.17L *
                                            static_cast<long double>(
                                                j / 8));
                        vals[s] = evalAtL(k, 1.3L);
                    }
                    for (std::size_t j : unbound)
                        paramVals[j] = std::numeric_limits<
                            long double>::quiet_NaN();
                    if (!std::isfinite(vals[0])) return k;
                    for (int s = 1; s < nSets; ++s)
                        if (!std::isfinite(vals[s]) ||
                            std::fabs(vals[s] - vals[0]) >
                                1e-9L * std::max(1.0L,
                                                 std::fabs(vals[0])))
                            return k;
                    for (int q = 1; q <= 12; ++q) {
                        const long double r =
                            std::round(vals[0] * q) / q;
                        if (std::fabs(r - vals[0]) <=
                            1e-6L * std::max(1.0L,
                                             std::fabs(vals[0])))
                            return cst(static_cast<double>(r));
                    }
                    return k;
                };
                for (const Id kRaw : kCands) {
                    const Id k = snapK(kRaw);
                    // A parametric weight (e.g. A*z^c*x^a*y^b)
                    // makes the inner autonomous solve spin for
                    // ~14 s before refusing; only numeric k is
                    // tried in this round.
                    if (hasUnboundParam(k)) continue;
                    const Id xk = pw(X, k);
                    Id F = substVar(f, 0, cst(1));
                    F = substVar(F, 2, add(mul(k, Y), Z));
                    F = leanTree(simplifyTree(F));
                    if (t[F].hasX) continue;
                    const Id w = sub(
                        dv(Z, pw(X, sub(k, cst(1)))),
                        dv(mul(k, Y), xk));
                    const Id recon = mul(
                        pw(X, sub(k, cst(2))),
                        substVar(substVar(F, 1, dv(Y, xk)), 2, w));
                    if (!numericEq(f, recon)) continue;
                    const Id G = leanTree(simplifyTree(sub(
                        sub(F,
                            mul(sub(mul(cst(2), k), cst(1)), Z)),
                        mul(mul(k, sub(k, cst(1))), Y))));
                    const std::size_t mark = conds.size();
                    const Id U = dsolve2Nl(G);
                    if (U == NIL || hasVarY(U) ||
                        scanOp(U, Op::VarZ) ||
                        scanOp(U, Op::Int)) {
                        conds.resize(mark);
                        continue;
                    }
                    const Id lnx = mk(Op::Ln, X);
                    for (std::size_t i = mark; i < conds.size();
                         ++i) {
                        conds[i].e = substVar(
                            substVar(substVar(conds[i].e, 0, lnx),
                                     1, dv(Y, xk)),
                            2, w);
                        if (conds[i].kind == 3) {
                            conds[i].lo = substVar(
                                substVar(
                                    substVar(conds[i].lo, 0, lnx),
                                    1, dv(Y, xk)),
                                2, w);
                            conds[i].hi = substVar(
                                substVar(
                                    substVar(conds[i].hi, 0, lnx),
                                    1, dv(Y, xk)),
                                2, w);
                        }
                    }
                    const Id sol0 =
                        mul(xk, substVar(U, 0, lnx));
                    const Id sol = leanTree(simplifyTree(sol0));
                    for (Id cand : {sol, sol0})
                        if (verify(cand)) return cand;
                    conds.resize(mark);
                }
            }
        }
    }
    return NIL;
}

// Round 582 (heavy pass, item 4 part 20): extraction/interface --
// Abbasi section 4.13 (non-linear order >= 3, downloaded in round
// 578; extract_r582.py): order 3 rows split 39 missing-y,
// 21 autonomous, 20 general, rest degree > 1 in y'''/not-single.
// New interface dsolve3nl(f), f in x, y, z, w with z = y',
// w = y'' (w rides the VarU(0) slot, parser-only name), closing:
//  (a) affine in (y, z, w) with x-only coefficients: delegates to
//      dsolve3var (coefficients read at the corners; a wrong read
//      is caught by residual verification);
//  (b) missing y: p = y' satisfies p'' = f(x, p, p'), solved by
//      dsolve2Nl (C1, C2), then y = int p dx + C3;
//  (c) missing (y, z): q = y'' satisfies q' = f(x, q), solved by
//      dsolve1 (C1), then y = int int q dx dx + C2 x + C3;
//  (d) autonomous (x absent): p = y' as a function of y obeys
//      y'' = p p_y, y''' = p (p_y^2 + p p_yy), so
//      p_yy = (f(y, p, p p_y) - p p_y^2) / p^2 is second-order for
//      p(y), solved by dsolve2Nl on the swapped slots (C1, C2),
//      then x = int dy / p(y) + C3 is inverted for y by
//      invertPhi (principal branch; equilibria p = 0 and sign
//      branches are not in the printed form, as in dsolve2Nl).
// Acceptance only after numeric residual verification of the full
// general solution y''' - f(x, y, y', y'') = 0 under generic
// parameter bindings (C1, C2, C3 included); domain is where f and
// the printed form are defined and the printed conditions hold.
inline Id Engine::dsolve3Nl(Id f) {
    if (scanOp(f, Op::Pw) || scanOp(f, Op::Dirac) ||
        scanOp(f, Op::Int) || scanOp(f, Op::VarYp) ||
        scanOp(f, Op::Hyp2F1) || scanOp(f, Op::CDilog) ||
        scanOp(f, Op::AppellF1) || scanOp(f, Op::SHyp2F1) ||
        scanOp(f, Op::CGammaInc) || scanOp(f, Op::SCHyp2F1) ||
        scanOp(f, Op::SHyp1F1))
        return NIL;
    const std::size_t condMark = conds.size();
    // Simultaneous slot remap: Var/VarY/VarZ/VarU(0) -> given trees
    // (NIL keeps the leaf). Special nodes were refused above, so
    // every remaining node is unary, binary or PowI.
    std::function<Id(Id, Id, Id, Id, Id)> remap =
        [&](Id e, Id mx, Id my, Id mz, Id mw) -> Id {
        const Node nd = t[e];
        switch (nd.op) {
            case Op::Var: return mx == NIL ? e : mx;
            case Op::VarY: return my == NIL ? e : my;
            case Op::VarZ: return mz == NIL ? e : mz;
            case Op::VarU: return mw == NIL ? e : mw;
            case Op::Const: case Op::Param: return e;
            case Op::PowI:
                return ipw(remap(nd.a, mx, my, mz, mw), nd.n);
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
            case Op::Pow: case Op::Hypot: case Op::Atan2:
            case Op::Max: case Op::Min:
                return mk(nd.op, remap(nd.a, mx, my, mz, mw),
                          remap(nd.b, mx, my, mz, mw));
            default:
                return mk(nd.op, remap(nd.a, mx, my, mz, mw));
        }
    };
    auto verify = [&](Id cand) -> bool {
        if (cand == NIL || scanOp(cand, Op::Int) || hasVarY(cand) ||
            scanOp(cand, Op::VarZ) || scanOp(cand, Op::VarU))
            return false;
        const Id d1 = diff(cand), d2 = diff(d1), d3 = diff(d2);
        const Id fval = remap(f, NIL, cand, d1, d2);
        std::vector<std::size_t> unbound;
        for (std::size_t i = 0; i < paramVals.size(); ++i)
            if (std::isnan(static_cast<double>(paramVals[i])))
                unbound.push_back(i);
        static const long double sets[][8] = {
            {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
            {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L, 1.07L, 0.37L},
            {0.71L, 0.23L, 2.11L, 1.43L, 0.53L, 1.71L, 0.89L, 2.29L},
            {-2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
            {1.37L, -0.59L, 0.71L, 2.03L, 1.19L, 0.67L, 1.61L, 0.43L},
            {4.13L, 2.71L, 1.03L, 0.31L, 2.23L, 1.79L, 0.57L, 1.23L},
        };
        static const long double pts[] = {0.3L, 0.7L, 1.1L, 1.7L,
                                          2.63L, -0.43L, 0.13L, 3.1L};
        const int nSets = unbound.empty() ? 1 : 6;
        for (int s = 0; s < nSets; ++s) {
            for (std::size_t k = 0; k < unbound.size(); ++k)
                paramVals[unbound[k]] =
                    sets[s][k % 8] *
                    (1.0L + 0.17L * static_cast<long double>(k / 8));
            int good = 0;
            bool bad = false;
            for (long double x : pts) {
                const long double y3 = evalAtL(d3, x);
                const long double fv = evalAtL(fval, x);
                if (!std::isfinite(y3) || !std::isfinite(fv)) continue;
                const long double scale =
                    std::max({1.0L, std::fabs(y3), std::fabs(fv)});
                if (std::fabs(y3 - fv) > 1e-7L * scale) {
                    bad = true;
                    break;
                }
                ++good;
            }
            for (std::size_t k : unbound)
                paramVals[k] =
                    std::numeric_limits<long double>::quiet_NaN();
            if (!bad && good >= 3) return true;
        }
        return false;
    };
    auto antiderTry = [&](Id g) -> Id {
        // antiderClosed spins on Ei(exp(.)) shapes (p = C1 ei(e^x)
        // from dsolve2Nl); refuse those integrals up front.
        std::function<bool(Id)> eiExp = [&](Id e) -> bool {
            const Node nd = t[e];
            if (nd.op == Op::Ei && scanOp(nd.a, Op::Exp)) return true;
            if (nd.op == Op::Const || nd.op == Op::Var ||
                nd.op == Op::VarY || nd.op == Op::VarZ ||
                nd.op == Op::VarU || nd.op == Op::Param)
                return false;
            if (eiExp(nd.a)) return true;
            switch (nd.op) {
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min:
                    return eiExp(nd.b);
                default: return false;
            }
        };
        if (eiExp(g)) return NIL;
        const std::size_t mark = conds.size();
        Id r = antiderClosed(simplifyTree(g));
        if (r == NIL) {
            conds.resize(mark);
            r = antiderClosed(g);
        }
        return r;
    };
    const bool hasY = hasVarY(f), hasZ = scanOp(f, Op::VarZ);
    // (a) affine in (y, z, w): y''' = alpha y + beta z + gamma w +
    // delta, x-only coefficients, delegates to dsolve3var.
    {
        const Id delta = simplifyTree(remap(f, NIL, cst(0), cst(0), cst(0)));
        const Id alpha = simplifyTree(sub(
            remap(f, NIL, cst(1), cst(0), cst(0)), delta));
        const Id beta = simplifyTree(sub(
            remap(f, NIL, cst(0), cst(1), cst(0)), delta));
        const Id gamma = simplifyTree(sub(
            remap(f, NIL, cst(0), cst(0), cst(1)), delta));
        auto xOnly = [&](Id e) {
            return !hasVarY(e) && !scanOp(e, Op::VarZ) &&
                   !scanOp(e, Op::VarU);
        };
        if (xOnly(alpha) && xOnly(beta) && xOnly(gamma) &&
            xOnly(delta)) {
            const Id r = dsolveNVar(
                {ng(alpha), ng(beta), ng(gamma), cst(1)}, delta, 3);
            if (r != NIL && verify(r)) return r;
            conds.resize(condMark);
        }
    }
    if (!hasY) {
        // (b) missing y: p'' = f(x, p, p') via dsolve2Nl.
        const Id g = simplifyTree(remap(f, NIL, cst(0), Y, Z));
        const Id p = dsolve2Nl(g);
        if (p != NIL && !hasVarY(p) && !scanOp(p, Op::Int)) {
            const Id I = antiderTry(p);
            if (I != NIL) {
                const Id sol = simplifyTree(add(I, param("C3")));
                for (Id cand : {leanTree(sol), sol})
                    if (verify(cand)) return cand;
            }
        }
        conds.resize(condMark);
        if (!hasZ) {
            // (c) missing (y, z): q' = f(x, q) via dsolve1.
            const Id gq = simplifyTree(remap(f, NIL, cst(0), cst(0), Y));
            const Id q = dsolve1(gq, false, cst(0), cst(0));
            if (q != NIL && !hasVarY(q) && !scanOp(q, Op::Int)) {
                const Id I1 = antiderTry(q);
                const Id I2 = I1 == NIL ? NIL : antiderTry(I1);
                if (I2 != NIL) {
                    const Id sol = simplifyTree(add(
                        add(I2, mul(param("C2"), X)), param("C3")));
                    for (Id cand : {leanTree(sol), sol})
                        if (verify(cand)) return cand;
                }
            }
            conds.resize(condMark);
        }
        return NIL;
    }
    if (!t[f].hasX) {
        // (d) autonomous: p_yy = (f(y, p, p p_y) - p p_y^2) / p^2
        // for p(y); dsolve2Nl slots are (x := y, y := p, z := p_y).
        const Id g = simplifyTree(dv(
            sub(remap(f, NIL, X, Y, mul(Y, Z)), mul(Y, ipw(Z, 2))),
            ipw(Y, 2)));
        const Id P = dsolve2Nl(g);
        if (P != NIL && !hasVarY(P) && !scanOp(P, Op::Int) &&
            t[P].hasX) {
            // x = Phi(y) + C3, Phi = int dy / P(y); the dummy x in
            // the integral stands for y, so its conditions swap
            // back to y (dsolve2Nl autonomous pattern).
            const std::size_t mark2 = conds.size();
            const Id phi = antiderTry(dv(cst(1), P));
            if (phi != NIL) {
                for (std::size_t i = mark2; i < conds.size(); ++i) {
                    conds[i].e = swapVarX(conds[i].e, 1);
                    if (conds[i].kind == 3) {
                        conds[i].lo = swapVarX(conds[i].lo, 1);
                        conds[i].hi = swapVarX(conds[i].hi, 1);
                    }
                }
                const Id phiY = swapVarX(leanTree(simplifyTree(phi)), 1);
                const Id sol0 = invertPhi(phiY, sub(X, param("C3")), 0);
                if (sol0 != NIL) {
                    const Id sol = leanTree(simplifyTree(sol0));
                    for (Id cand : {sol, sol0})
                        if (verify(cand)) return cand;
                }
            }
        }
        conds.resize(condMark);
        return NIL;
    }
    return NIL;
}

// Round 584 (heavy pass, item 4 part 22): extraction/interface --
// order-4 non-linear rows of Abbasi 4.13/4.22/4.28 (extracted in
// round 582: 128 rows with y'''' = f(x, y, z, w, v) affine in
// y'''', z = y', w = y'', v = y'''; 40 missing-y, 8 autonomous,
// 80 general, many of the general ones already counted through
// the linear dsolve4var route). New interface dsolve4nl(f),
// v riding the VarU(1) slot (parser-only name, only inside
// dsolve4nl; v stays a parameter elsewhere), closing:
//  (a) affine in (y, z, w, v) with x-only coefficients: delegates
//      to dsolve4var (coefficients read at the corners; a wrong
//      read is caught by residual verification);
//  (b) missing y: p = y' satisfies p''' = f(x, p, p', p''),
//      solved by dsolve3Nl (C1, C2, C3), then y = int p dx + C4;
//  (c) missing (y, z): q = y'' satisfies q'' = f(x, q, q'),
//      solved by dsolve2Nl (C1, C2), then y = int int q + C3 x + C4;
//  (d) missing (y, z, w): r = y''' satisfies r' = f(x, r), solved
//      by dsolve1 (C1), then y = int int int r + C2 x^2/2 + C3 x + C4;
//  (e) autonomous (x absent): p = y' as a function of y obeys
//      y'' = p p_y, y''' = p (p_y^2 + p p_yy) and
//      y'''' = p_y^4 + 4 p p_y^2 p_yy + p^2 p_y p_yyy, so
//      p_yyy = (f(y, p, p p_y, p p_y^2 + p^2 p_yy)
//               - p_y^4 - 4 p p_y^2 p_yy) / (p^2 p_y)
//      is third-order for p(y), solved by dsolve3Nl on the
//      swapped slots (C1, C2, C3), then x = int dy / p(y) + C4
//      is inverted for y by invertPhi (principal branch;
//      equilibria p = 0 and sign branches are not in the printed
//      form, as in dsolve2Nl/dsolve3Nl).
// Acceptance only after numeric residual verification of the full
// general solution y'''' - f(x, y, y', y'', y''') = 0 under
// generic parameter bindings (C1..C4 included); domain is where
// f and the printed form are defined and the printed conditions
// hold.
inline Id Engine::dsolve4Nl(Id f) {
    if (scanOp(f, Op::Pw) || scanOp(f, Op::Dirac) ||
        scanOp(f, Op::Int) || scanOp(f, Op::VarYp) ||
        scanOp(f, Op::Hyp2F1) || scanOp(f, Op::CDilog) ||
        scanOp(f, Op::AppellF1) || scanOp(f, Op::SHyp2F1) ||
        scanOp(f, Op::CGammaInc) || scanOp(f, Op::SCHyp2F1) ||
        scanOp(f, Op::SHyp1F1))
        return NIL;
    const std::size_t condMark = conds.size();
    // Simultaneous slot remap: Var/VarY/VarZ/VarU(0)/VarU(1) ->
    // given trees (NIL keeps the leaf). Special nodes were
    // refused above, so every remaining node is unary, binary
    // or PowI.
    std::function<Id(Id, Id, Id, Id, Id, Id)> remap =
        [&](Id e, Id mx, Id my, Id mz, Id mw, Id mv) -> Id {
        const Node nd = t[e];
        switch (nd.op) {
            case Op::Var: return mx == NIL ? e : mx;
            case Op::VarY: return my == NIL ? e : my;
            case Op::VarZ: return mz == NIL ? e : mz;
            case Op::VarU:
                if (nd.n == 0) return mw == NIL ? e : mw;
                if (nd.n == 1) return mv == NIL ? e : mv;
                return e;
            case Op::Const: case Op::Param: return e;
            case Op::PowI:
                return ipw(remap(nd.a, mx, my, mz, mw, mv), nd.n);
            case Op::Add: case Op::Sub: case Op::Mul: case Op::Div:
            case Op::Pow: case Op::Hypot: case Op::Atan2:
            case Op::Max: case Op::Min:
                return mk(nd.op, remap(nd.a, mx, my, mz, mw, mv),
                          remap(nd.b, mx, my, mz, mw, mv));
            default:
                return mk(nd.op, remap(nd.a, mx, my, mz, mw, mv));
        }
    };
    auto hasV = [&](Id e) {
        std::function<bool(Id)> go = [&](Id g) -> bool {
            const Node nd = t[g];
            if (nd.op == Op::VarU) return nd.n == 1;
            if (nd.op == Op::Const || nd.op == Op::Var ||
                nd.op == Op::VarY || nd.op == Op::VarZ ||
                nd.op == Op::Param)
                return false;
            if (go(nd.a)) return true;
            switch (nd.op) {
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min:
                    return go(nd.b);
                default: return false;
            }
        };
        return go(e);
    };
    auto verify = [&](Id cand) -> bool {
        if (cand == NIL || scanOp(cand, Op::Int) || hasVarY(cand) ||
            scanOp(cand, Op::VarZ) || scanOp(cand, Op::VarU))
            return false;
        const Id d1 = diff(cand), d2 = diff(d1), d3 = diff(d2),
                 d4 = diff(d3);
        const Id fval = remap(f, NIL, cand, d1, d2, d3);
        std::vector<std::size_t> unbound;
        for (std::size_t i = 0; i < paramVals.size(); ++i)
            if (std::isnan(static_cast<double>(paramVals[i])))
                unbound.push_back(i);
        static const long double sets[][8] = {
            {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
            {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L, 1.07L, 0.37L},
            {0.71L, 0.23L, 2.11L, 1.43L, 0.53L, 1.71L, 0.89L, 2.29L},
            {-2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
            {1.37L, -0.59L, 0.71L, 2.03L, 1.19L, 0.67L, 1.61L, 0.43L},
            {4.13L, 2.71L, 1.03L, 0.31L, 2.23L, 1.79L, 0.57L, 1.23L},
        };
        static const long double pts[] = {0.3L, 0.7L, 1.1L, 1.7L,
                                          2.63L, -0.43L, 0.13L, 3.1L};
        const int nSets = unbound.empty() ? 1 : 6;
        for (int s = 0; s < nSets; ++s) {
            for (std::size_t k = 0; k < unbound.size(); ++k)
                paramVals[unbound[k]] =
                    sets[s][k % 8] *
                    (1.0L + 0.17L * static_cast<long double>(k / 8));
            int good = 0;
            bool bad = false;
            for (long double x : pts) {
                const long double y4 = evalAtL(d4, x);
                const long double fv = evalAtL(fval, x);
                if (!std::isfinite(y4) || !std::isfinite(fv)) continue;
                const long double scale =
                    std::max({1.0L, std::fabs(y4), std::fabs(fv)});
                if (std::fabs(y4 - fv) > 1e-7L * scale) {
                    bad = true;
                    break;
                }
                ++good;
            }
            for (std::size_t k : unbound)
                paramVals[k] =
                    std::numeric_limits<long double>::quiet_NaN();
            if (!bad && good >= 3) return true;
        }
        return false;
    };
    auto antiderTry = [&](Id g) -> Id {
        // antiderClosed spins on Ei(exp(.)) shapes (dsolve3Nl
        // pattern); refuse those integrals up front.
        std::function<bool(Id)> eiExp = [&](Id e) -> bool {
            const Node nd = t[e];
            if (nd.op == Op::Ei && scanOp(nd.a, Op::Exp)) return true;
            if (nd.op == Op::Const || nd.op == Op::Var ||
                nd.op == Op::VarY || nd.op == Op::VarZ ||
                nd.op == Op::VarU || nd.op == Op::Param)
                return false;
            if (eiExp(nd.a)) return true;
            switch (nd.op) {
                case Op::Add: case Op::Sub: case Op::Mul:
                case Op::Div: case Op::Pow: case Op::Hypot:
                case Op::Atan2: case Op::Max: case Op::Min:
                    return eiExp(nd.b);
                default: return false;
            }
        };
        if (eiExp(g)) return NIL;
        const std::size_t mark = conds.size();
        Id r = antiderClosed(simplifyTree(g));
        if (r == NIL) {
            conds.resize(mark);
            r = antiderClosed(g);
        }
        return r;
    };
    const bool hasY = hasVarY(f), hasZ = scanOp(f, Op::VarZ);
    const bool hasW = scanOp(f, Op::VarU) && !hasV(f) ||
                      (scanOp(f, Op::VarU) && [&] {
                          // w present iff some VarU(0) leaf exists:
                          // remap w -> 0, v -> 1 changes f only
                          // through w; compare structurally via a
                          // dedicated walk instead.
                          std::function<bool(Id)> go =
                              [&](Id g) -> bool {
                              const Node nd = t[g];
                              if (nd.op == Op::VarU) return nd.n == 0;
                              if (nd.op == Op::Const ||
                                  nd.op == Op::Var ||
                                  nd.op == Op::VarY ||
                                  nd.op == Op::VarZ ||
                                  nd.op == Op::Param)
                                  return false;
                              if (go(nd.a)) return true;
                              switch (nd.op) {
                                  case Op::Add: case Op::Sub:
                                  case Op::Mul: case Op::Div:
                                  case Op::Pow: case Op::Hypot:
                                  case Op::Atan2: case Op::Max:
                                  case Op::Min:
                                      return go(nd.b);
                                  default: return false;
                              }
                          };
                          return go(f);
                      }());
    // (a) affine in (y, z, w, v): y'''' = alpha y + beta z +
    // gamma w + deltaV v + delta, x-only coefficients, delegates
    // to dsolve4var.
    {
        const Id z0 = cst(0), o1 = cst(1);
        const Id delta = simplifyTree(
            remap(f, NIL, z0, z0, z0, z0));
        const Id alpha = simplifyTree(sub(
            remap(f, NIL, o1, z0, z0, z0), delta));
        const Id beta = simplifyTree(sub(
            remap(f, NIL, z0, o1, z0, z0), delta));
        const Id gamma = simplifyTree(sub(
            remap(f, NIL, z0, z0, o1, z0), delta));
        const Id deltaV = simplifyTree(sub(
            remap(f, NIL, z0, z0, z0, o1), delta));
        auto xOnly = [&](Id e) {
            return !hasVarY(e) && !scanOp(e, Op::VarZ) &&
                   !scanOp(e, Op::VarU);
        };
        if (xOnly(alpha) && xOnly(beta) && xOnly(gamma) &&
            xOnly(deltaV) && xOnly(delta)) {
            const Id r = dsolveNVar(
                {ng(alpha), ng(beta), ng(gamma), ng(deltaV),
                 cst(1)},
                delta, 4);
            if (r != NIL && verify(r)) return r;
            conds.resize(condMark);
        }
    }
    if (!hasY) {
        // (b) missing y: p''' = f(x, p, p', p'') via dsolve3Nl
        // (slots: y := p, z := p', w := p'').
        {
            const Id g = simplifyTree(
                remap(f, NIL, cst(0), Y, Z, varU(0)));
            const Id p = dsolve3Nl(g);
            if (p != NIL && !hasVarY(p) && !scanOp(p, Op::Int) &&
                !scanOp(p, Op::VarU)) {
                const Id I = antiderTry(p);
                if (I != NIL) {
                    const Id sol =
                        simplifyTree(add(I, param("C4")));
                    for (Id cand : {leanTree(sol), sol})
                        if (verify(cand)) return cand;
                }
            }
            conds.resize(condMark);
        }
        if (!hasZ) {
            // (c) missing (y, z): q'' = f(x, q, q') via dsolve2Nl.
            const Id g = simplifyTree(
                remap(f, NIL, cst(0), cst(0), Y, Z));
            const Id q = dsolve2Nl(g);
            if (q != NIL && !hasVarY(q) && !scanOp(q, Op::Int)) {
                const Id I1 = antiderTry(q);
                const Id I2 = I1 == NIL ? NIL : antiderTry(I1);
                if (I2 != NIL) {
                    const Id sol = simplifyTree(add(
                        add(I2, mul(param("C3"), X)), param("C4")));
                    for (Id cand : {leanTree(sol), sol})
                        if (verify(cand)) return cand;
                }
            }
            conds.resize(condMark);
            if (!hasW) {
                // (d) missing (y, z, w): r' = f(x, r) via dsolve1.
                const Id gr = simplifyTree(remap(
                    f, NIL, cst(0), cst(0), cst(0), Y));
                const Id r = dsolve1(gr, false, cst(0), cst(0));
                if (r != NIL && !hasVarY(r) &&
                    !scanOp(r, Op::Int)) {
                    const Id I1 = antiderTry(r);
                    const Id I2 =
                        I1 == NIL ? NIL : antiderTry(I1);
                    const Id I3 =
                        I2 == NIL ? NIL : antiderTry(I2);
                    if (I3 != NIL) {
                        const Id sol = simplifyTree(add(
                            add(I3,
                                mul(param("C2"),
                                    dv(ipw(X, 2), cst(2)))),
                            add(mul(param("C3"), X),
                                param("C4"))));
                        for (Id cand : {leanTree(sol), sol})
                            if (verify(cand)) return cand;
                    }
                }
                conds.resize(condMark);
            }
        }
        return NIL;
    }
    if (!t[f].hasX) {
        // (e) autonomous: p_yyy as above for p(y); dsolve3Nl
        // slots are (x := y, y := p, z := p_y, w := p_yy).
        const Id W = varU(0);
        const Id fval = remap(f, NIL, X, Y, mul(Y, Z),
                              add(mul(Y, ipw(Z, 2)),
                                  mul(ipw(Y, 2), W)));
        const Id g = simplifyTree(dv(
            sub(sub(fval, ipw(Z, 4)),
                mul(cst(4), mul(Y, mul(ipw(Z, 2), W)))),
            mul(ipw(Y, 2), Z)));
        const Id P = dsolve3Nl(g);
        if (P != NIL && !hasVarY(P) && !scanOp(P, Op::Int) &&
            !scanOp(P, Op::VarU) && t[P].hasX) {
            // x = Phi(y) + C4, Phi = int dy / P(y); the dummy x
            // in the integral stands for y, so its conditions
            // swap back to y (dsolve3Nl autonomous pattern).
            const std::size_t mark2 = conds.size();
            const Id phi = antiderTry(dv(cst(1), P));
            if (phi != NIL) {
                for (std::size_t i = mark2; i < conds.size(); ++i) {
                    conds[i].e = swapVarX(conds[i].e, 1);
                    if (conds[i].kind == 3) {
                        conds[i].lo = swapVarX(conds[i].lo, 1);
                        conds[i].hi = swapVarX(conds[i].hi, 1);
                    }
                }
                const Id phiY =
                    swapVarX(leanTree(simplifyTree(phi)), 1);
                const Id sol0 =
                    invertPhi(phiY, sub(X, param("C4")), 0);
                if (sol0 != NIL) {
                    const Id sol = leanTree(simplifyTree(sol0));
                    for (Id cand : {sol, sol0})
                        if (verify(cand)) return cand;
                }
            }
        }
        conds.resize(condMark);
        return NIL;
    }
    return NIL;
}

// Round 578 (heavy pass, item 4 part 16): extraction/interface --
// Abbasi sections 4.22/4.28 (higher-order linear, non-constant
// coefficients) and 4.13 (higher-order non-linear), never
// downloaded before; 617 rows extracted (extract_r578.py):
// 186 Euler order 3/4, 102 reducible (no y term), 185 general
// variable-coefficient, 112 non-linear, rest not-single/parse.
// New interface dsolve3var/dsolve4var for
// c[n] y^(n) + ... + c[0] y = g(x), n = 3, 4, closing:
//  (a) Euler c[i] = a[i] x^i, a[i] numeric: indicial polynomial
//      P(r) = sum a[i] r^{\underline i}, roots from the companion
//      matrix (eigMatC, clustered/snapped as in dsolveSys), basis
//      x^r (ln x)^k / x^alpha (ln x)^k {cos,sin}(beta ln x) on
//      x > 0; particular for power/log forcing
//      g = sum coeff x^q ln(x)^j by the ansatz x^q u(ln x) with
//      L[x^q u] = x^q sum_k P^{(k)}(q)/k! u^{(k)} (resonance
//      multiplicity raises the degree; symbolic q divides by
//      P(q), the non-resonance condition in the printed form);
//  (b) reducible c[0] = 0: p = y' is order n-1 (dsolve2var /
//      recursive dsolveNVar), y = int p dx + C_n;
//  (c) constant coefficients by delegation to dsolveN.
// Acceptance only after numeric residual verification of the
// full general solution under generic parameter bindings.
inline Id Engine::dsolveNVar(const std::vector<Id>& c, Id g, int n) {
    if (n != 3 && n != 4) return NIL;
    if (static_cast<int>(c.size()) != n + 1) return NIL;
    for (Id ci : c)
        if (hasVarY(ci) || scanOp(ci, Op::Pw) || scanOp(ci, Op::Dirac))
            return NIL;
    if (hasVarY(g) || scanOp(g, Op::Pw) || scanOp(g, Op::Dirac) ||
        scanOp(g, Op::Int) || isC(c[static_cast<std::size_t>(n)], 0) ||
        boundVal(c[static_cast<std::size_t>(n)]) == 0.0)
        return NIL;
    const std::size_t condMark = conds.size();
    auto verify = [&](Id cand) -> bool {
        if (cand == NIL || scanOp(cand, Op::Int) || hasVarY(cand))
            return false;
        std::vector<Id> d{ cand };
        for (int i = 1; i <= n; ++i) d.push_back(diff(d.back()));
        std::vector<std::size_t> unbound;
        for (std::size_t i = 0; i < paramVals.size(); ++i)
            if (std::isnan(static_cast<double>(paramVals[i])))
                unbound.push_back(i);
        static const long double sets[][8] = {
            {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
            {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L, 1.07L, 0.37L},
            {0.71L, 0.23L, 2.11L, 1.43L, 0.53L, 1.71L, 0.89L, 2.29L},
            {-2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
            {1.37L, -0.59L, 0.71L, 2.03L, 1.19L, 0.67L, 1.61L, 0.43L},
            {4.13L, 2.71L, 1.03L, 0.31L, 2.23L, 1.79L, 0.57L, 1.23L},
        };
        static const long double pts[] = {0.3L, 0.7L, 1.1L, 1.7L,
                                          2.63L, -0.43L, 0.13L, 3.1L};
        const int nSets = unbound.empty() ? 1 : 6;
        for (int s = 0; s < nSets; ++s) {
            for (std::size_t k = 0; k < unbound.size(); ++k)
                paramVals[unbound[k]] =
                    sets[s][k % 8] *
                    (1.0L + 0.17L * static_cast<long double>(k / 8));
            int good = 0;
            bool bad = false;
            for (long double x : pts) {
                long double resid = -evalAtL(g, x);
                long double scale = std::max(1.0L, std::fabs(resid));
                bool fin = std::isfinite(resid);
                for (int i = 0; i <= n && fin; ++i) {
                    const long double cv =
                        evalAtL(c[static_cast<std::size_t>(i)], x);
                    const long double dv =
                        evalAtL(d[static_cast<std::size_t>(i)], x);
                    if (!std::isfinite(cv) || !std::isfinite(dv)) {
                        fin = false;
                        break;
                    }
                    resid += cv * dv;
                    scale = std::max(scale, std::fabs(cv * dv));
                }
                if (!fin) continue;
                if (std::fabs(resid) > 1e-7L * scale) {
                    bad = true;
                    break;
                }
                ++good;
            }
            for (std::size_t k : unbound)
                paramVals[k] =
                    std::numeric_limits<long double>::quiet_NaN();
            if (!bad && good >= 3) return true;
        }
        return false;
    };
    // (a) Euler shape.
    {
        std::vector<double> a(static_cast<std::size_t>(n) + 1, 0.0);
        bool euler = true;
        for (int i = 0; i <= n && euler; ++i) {
            std::vector<Id> pc;
            if (!polyCoefExprUpTo(c[static_cast<std::size_t>(i)], pc, i)) {
                euler = false;
                break;
            }
            for (int k = 0; k < i; ++k)
                if (k < static_cast<int>(pc.size()) &&
                    !isC(pc[static_cast<std::size_t>(k)], 0) &&
                    boundVal(pc[static_cast<std::size_t>(k)]) != 0.0)
                    euler = false;
            const Id ai = i < static_cast<int>(pc.size())
                              ? pc[static_cast<std::size_t>(i)]
                              : cst(0);
            const double v = boundVal(ai);
            if (!std::isfinite(v)) euler = false;
            else a[static_cast<std::size_t>(i)] = v;
        }
        if (euler && a[static_cast<std::size_t>(n)] != 0.0) {
            // Indicial polynomial coefficients P(r) = sum_k pk r^k.
            std::vector<double> pk(static_cast<std::size_t>(n) + 1, 0.0);
            for (int i = 0; i <= n; ++i) {
                // r^{\underline i} coefficients, built iteratively.
                std::vector<double> fall{1.0};
                for (int j = 0; j < i; ++j) {
                    std::vector<double> nf(fall.size() + 1, 0.0);
                    for (std::size_t k = 0; k < fall.size(); ++k) {
                        nf[k] += fall[k] * (-static_cast<double>(j));
                        nf[k + 1] += fall[k];
                    }
                    fall = nf;
                }
                for (std::size_t k = 0; k < fall.size(); ++k)
                    pk[k] += a[static_cast<std::size_t>(i)] * fall[k];
            }
            auto pval = [&](std::complex<long double> r, int der) {
                std::complex<long double> s = 0;
                for (int k = der; k <= n; ++k) {
                    long double coef = pk[static_cast<std::size_t>(k)];
                    for (int j = 0; j < der; ++j)
                        coef *= static_cast<long double>(k - j);
                    s += coef * std::pow(r, k - der);
                }
                return s;
            };
            // Companion matrix roots.
            std::vector<double> Ad(static_cast<std::size_t>(n) * n, 0.0);
            for (int i = 0; i + 1 < n; ++i)
                Ad[static_cast<std::size_t>(i) * n + (i + 1)] = 1.0;
            for (int j = 0; j < n; ++j)
                Ad[static_cast<std::size_t>(n - 1) * n + j] =
                    -pk[static_cast<std::size_t>(j)] /
                    pk[static_cast<std::size_t>(n)];
            std::vector<std::complex<long double>> lam;
            if (eigMatC(Ad, n, lam) == 0 &&
                static_cast<int>(lam.size()) == n) {
                for (auto& l : lam)
                    if (std::abs(l.imag()) <=
                        1e-12L * (1.0L + std::abs(l)))
                        l = {l.real(), 0.0L};
                // Cluster near-coincident roots to their mean
                // (dsolveSys pattern); residual check refuses a
                // wrong snap.
                for (int i = 0; i < n; ++i) {
                    std::vector<int> grp{i};
                    for (int j = i + 1; j < n; ++j)
                        if (std::abs(lam[static_cast<std::size_t>(j)] -
                                     lam[static_cast<std::size_t>(i)]) <=
                            6e-5L * (1.0L + std::abs(
                                                 lam[static_cast<std::size_t>(i)])))
                            grp.push_back(j);
                    if (grp.size() > 1) {
                        std::complex<long double> sum = 0;
                        for (int j : grp)
                            sum += lam[static_cast<std::size_t>(j)];
                        const auto mean =
                            sum / static_cast<long double>(grp.size());
                        for (int j : grp)
                            lam[static_cast<std::size_t>(j)] = mean;
                    }
                }
                // Snap to a nearby rational (denominator <= 12)
                // only when P(snap) is numerically zero.
                auto snap = [&](long double v) -> long double {
                    for (int den = 1; den <= 12; ++den) {
                        const long double num =
                            std::round(v * den);
                        const long double cand = num / den;
                        if (std::abs(cand - v) <=
                            2e-5L * (1.0L + std::abs(v)) &&
                            std::abs(pval({cand, 0.0L}, 0)) <=
                                1e-7L * (1.0L + std::abs(cand)))
                            return cand;
                    }
                    return v;
                };
                for (auto& l : lam) {
                    if (l.imag() == 0.0L) l = {snap(l.real()), 0.0L};
                    if (std::abs(l.imag()) <=
                        1e-12L * (1.0L + std::abs(l)))
                        l = {l.real(), 0.0L};
                }
                // Basis, grouping equal roots / conjugate pairs.
                const Id lnx = mk(Op::Ln, X);
                auto xpow = [&](long double r) {
                    if (r == 0.0L) return cst(1);
                    if (r == 1.0L) return X;
                    return mk(Op::Pow, X, cst(static_cast<double>(r)));
                };
                std::vector<Id> basis;
                std::vector<char> used(static_cast<std::size_t>(n), 0);
                for (int i = 0; i < n; ++i) {
                    if (used[static_cast<std::size_t>(i)]) continue;
                    const auto li = lam[static_cast<std::size_t>(i)];
                    if (li.imag() == 0.0L) {
                        int mult = 0;
                        for (int j = i; j < n; ++j)
                            if (!used[static_cast<std::size_t>(j)] &&
                                lam[static_cast<std::size_t>(j)] == li) {
                                used[static_cast<std::size_t>(j)] = 1;
                                ++mult;
                            }
                        for (int k = 0; k < mult; ++k)
                            basis.push_back(mul(
                                xpow(li.real()),
                                k == 0 ? cst(1)
                                : k == 1 ? lnx
                                         : ipw(lnx, k)));
                    } else if (li.imag() > 0) {
                        int mult = 0;
                        for (int j = i; j < n; ++j) {
                            if (used[static_cast<std::size_t>(j)])
                                continue;
                            const auto lj =
                                lam[static_cast<std::size_t>(j)];
                            if (std::abs(lj - li) <=
                                1e-9L * (1.0L + std::abs(li))) {
                                used[static_cast<std::size_t>(j)] = 1;
                                ++mult;
                            }
                        }
                        for (int j = 0; j < n; ++j) {
                            if (used[static_cast<std::size_t>(j)])
                                continue;
                            const auto lj =
                                lam[static_cast<std::size_t>(j)];
                            if (std::abs(lj - std::conj(li)) <=
                                1e-6L * (1.0L + std::abs(li)))
                                used[static_cast<std::size_t>(j)] = 1;
                        }
                        const Id xa = xpow(li.real());
                        const Id co = mk(
                            Op::Cos,
                            mul(cst(static_cast<double>(li.imag())),
                                lnx));
                        const Id si = mk(
                            Op::Sin,
                            mul(cst(static_cast<double>(li.imag())),
                                lnx));
                        for (int k = 0; k < mult; ++k) {
                            const Id lk = k == 0 ? cst(1)
                                          : k == 1 ? lnx
                                                   : ipw(lnx, k);
                            basis.push_back(mul(mul(xa, lk), co));
                            basis.push_back(mul(mul(xa, lk), si));
                        }
                    } else {
                        used[static_cast<std::size_t>(i)] = 1;
                    }
                }
                if (static_cast<int>(basis.size()) == n) {
                    // Particular: power/log forcing ansatz.
                    Id yp = cst(0);
                    bool okP = true;
                    const bool homog =
                        isC(g, 0) || boundVal(g) == 0.0;
                    if (!homog) {
                        std::vector<std::pair<Id, int>> terms;
                        std::function<bool(Id, int)> split =
                            [&](Id f, int sign) -> bool {
                            if (t[f].op == Op::Add)
                                return split(t[f].a, sign) &&
                                       split(t[f].b, sign);
                            if (t[f].op == Op::Sub)
                                return split(t[f].a, sign) &&
                                       split(t[f].b, -sign);
                            if (t[f].op == Op::Neg)
                                return split(t[f].a, -sign);
                            terms.push_back({f, sign});
                            return terms.size() <= 12;
                        };
                        if (!split(g, 1) || terms.empty())
                            okP = false;
                        for (auto [term, sign] : terms) {
                            if (!okP) break;
                            Id coeff = cst(sign), q = cst(0);
                            int j = 0;
                            bool ok = true;
                            std::function<void(Id, int)> fac =
                                [&](Id f, int inv) {
                                if (!ok) return;
                                const Node nd = t[f];
                                if (!nd.hasX) {
                                    coeff = inv ? dv(coeff, f)
                                                : mul(coeff, f);
                                    return;
                                }
                                if (f == X) {
                                    q = add(q, cst(inv ? -1 : 1));
                                    return;
                                }
                                if (nd.op == Op::Mul) {
                                    fac(nd.a, inv); fac(nd.b, inv);
                                    return;
                                }
                                if (nd.op == Op::Div) {
                                    fac(nd.a, inv);
                                    fac(nd.b, inv ^ 1);
                                    return;
                                }
                                if (nd.op == Op::Neg) {
                                    coeff = ng(coeff);
                                    fac(nd.a, inv);
                                    return;
                                }
                                if (nd.op == Op::Sqrt && nd.a == X) {
                                    q = add(q, cst(inv ? -0.5 : 0.5));
                                    return;
                                }
                                if (nd.op == Op::Ln && nd.a == X) {
                                    j += inv ? -1 : 1;
                                    return;
                                }
                                if (nd.op == Op::Pow && nd.a == X &&
                                    !t[nd.b].hasX) {
                                    q = inv ? sub(q, nd.b)
                                            : add(q, nd.b);
                                    return;
                                }
                                if (nd.op == Op::PowI && nd.a == X) {
                                    q = add(q, cst(inv ? -nd.n : nd.n));
                                    return;
                                }
                                if (nd.op == Op::PowI &&
                                    t[nd.a].op == Op::Ln &&
                                    t[nd.a].a == X) {
                                    j += inv ? -nd.n : nd.n;
                                    return;
                                }
                                ok = false;
                            };
                            fac(term, 0);
                            if (!ok || j < 0 || j > 4) {
                                okP = false;
                                break;
                            }
                            const double qv = boundVal(q);
                            int mult = 0;
                            if (std::isfinite(qv)) {
                                while (mult < n &&
                                       std::abs(pval({qv, 0.0L},
                                                     mult)) <=
                                           1e-9L * (1.0L + std::abs(qv)))
                                    ++mult;
                            }
                            // P^{(k)}(q) as expressions in q.
                            std::vector<Id> pkq;
                            for (int der = 0; der <= n; ++der) {
                                Id s = cst(0);
                                for (int k = der; k <= n; ++k) {
                                    double coef =
                                        pk[static_cast<std::size_t>(k)];
                                    for (int m = 0; m < der; ++m)
                                        coef *= static_cast<double>(k - m);
                                    if (coef == 0.0) continue;
                                    s = add(s, mul(cst(coef),
                                                   k == der ? cst(1)
                                                   : k - der == 1 ? q
                                                   : mk(Op::Pow, q,
                                                        cst(k - der))));
                                }
                                pkq.push_back(s);
                            }
                            const int deg = j + mult;
                            std::vector<Id> u(
                                static_cast<std::size_t>(deg) + n + 2,
                                cst(0));
                            // Coeff of t^s, s = j..0:
                            // sum_k P^{(k)}(q)/k! (s+k)!/s! u_{s+k}
                            //   = coeff if s == j else 0,
                            // unknown u_{s+mult} (P^{(mult)}(q)
                            // is the first non-vanishing factor;
                            // symbolic q has mult = 0).
                            for (int s = j; s >= 0; --s) {
                                Id rhs = s == j ? coeff : cst(0);
                                for (int k = mult + 1; k <= n; ++k) {
                                    double fall = 1.0, fact = 1.0;
                                    for (int m = 1; m <= k; ++m) {
                                        fall *= static_cast<double>(s + m);
                                        fact *= static_cast<double>(m);
                                    }
                                    rhs = sub(rhs, mul(
                                        mul(cst(fall / fact),
                                            pkq[static_cast<std::size_t>(k)]),
                                        u[static_cast<std::size_t>(s + k)]));
                                }
                                double fall = 1.0, fact = 1.0;
                                for (int m = 1; m <= mult; ++m) {
                                    fall *= static_cast<double>(s + m);
                                    fact *= static_cast<double>(m);
                                }
                                u[static_cast<std::size_t>(s + mult)] =
                                    dv(rhs, mul(cst(fall / fact),
                                                pkq[static_cast<std::size_t>(mult)]));
                            }
                            Id poly = cst(0);
                            for (int k = 0; k <= deg; ++k)
                                if (!isC(u[static_cast<std::size_t>(k)], 0))
                                    poly = add(poly, mul(
                                        u[static_cast<std::size_t>(k)],
                                        k == 0 ? cst(1)
                                        : k == 1 ? lnx
                                                 : ipw(lnx, k)));
                            const Id xq = isC(q, 0) ? cst(1)
                                          : mk(Op::Pow, X, q);
                            yp = add(yp, mul(xq, poly));
                        }
                        if (okP) yp = simplifyTree(yp);
                    }
                    if (okP) {
                        Id sol = yp;
                        for (int i = 0; i < n; ++i)
                            sol = add(sol, mul(param("C" + std::to_string(i + 1)),
                                               basis[static_cast<std::size_t>(i)]));
                        sol = simplifyTree(sol);
                        for (Id cand : {leanTree(sol), sol})
                            if (verify(cand)) return cand;
                    }
                }
            }
            conds.resize(condMark);
        }
    }
    // (b) Reducible c[0] = 0: p = y'.
    if (isC(c[0], 0) || boundVal(c[0]) == 0.0) {
        Id p = NIL;
        if (n == 3) {
            p = dsolve2Var(c[3], c[2], c[1], g);
        } else {
            p = dsolveNVar({c[1], c[2], c[3], c[4]}, g, 3);
        }
        if (p != NIL && !hasVarY(p) && !scanOp(p, Op::Int)) {
            const std::size_t mark = conds.size();
            Id I = antiderClosed(simplifyTree(p));
            if (I == NIL) {
                conds.resize(mark);
                I = antiderClosed(p);
            }
            if (I != NIL) {
                const Id sol = simplifyTree(
                    add(I, param("C" + std::to_string(n))));
                for (Id cand : {leanTree(sol), sol})
                    if (verify(cand)) return cand;
            }
        }
        conds.resize(condMark);
    }
    // (c) Constant coefficients by delegation.
    {
        bool cc = true;
        for (Id ci : c)
            if (t[ci].hasX) cc = false;
        if (cc) {
            std::vector<Id> cn;
            for (int i = 0; i < n; ++i)
                cn.push_back(simplifyTree(
                    dv(c[static_cast<std::size_t>(i)],
                       c[static_cast<std::size_t>(n)])));
            const Id r = dsolveN(cn, simplifyTree(
                dv(g, c[static_cast<std::size_t>(n)])), n);
            if (r != NIL && verify(r)) return r;
            conds.resize(condMark);
        }
    }
    // (d) Round 580 (heavy pass, item 4 part 18): reduction of
    // order for the general variable-coefficient family, the
    // order-3/4 analogue of round 574. A numeric scan of the
    // 185 linvar_other Abbasi cases (sections 4.22/4.28) found
    // 56 with a simple homogeneous solution y1 in a fixed guess
    // list (x^n, exp(kx), exp(+-x^2/2), sqrt(x), 1/(1+-x),
    // exp(+-x)/x, trig/hyperbolic, ln x, atan x, ...); only 6
    // are shifted Euler, so reduction is the coherent slice.
    // Each guess is filtered numerically:
    // sum_i c[i] y1^(i) = 0 at sample points under two generic
    // parameter bindings (distinct values per parameter). With
    // y = y1*u and p = u', p satisfies the order-(n-1) linear
    // equation with coefficients
    // rc[k-1] = sum_{i>=k} C(i,k) c[i] y1^(i-k), k = 1..n,
    // solved by dsolve2Var (n = 3) or recursively by
    // dsolveNVar (n = 4, so a second guessed solution can
    // reduce again); y = y1*(int p dx + C_n), the integral
    // closing in antiderClosed. Acceptance only after residual
    // verification of the full general solution, as above;
    // domain is an interval where c[n] != 0, y1 != 0 and the
    // printed conditions hold (sqrt/ln guesses carry x > 0).
    {
        const Id x2 = ipw(X, 2);
        auto expx = [&](double k) {
            return mk(Op::Exp, mul(cst(k), X));
        };
        const std::vector<Id> guesses = {
            X, expx(1), dv(cst(1), X), expx(-1), expx(2), x2,
            mk(Op::Exp, ng(x2)), mk(Op::Sqrt, X),
            mk(Op::Exp, x2), dv(expx(1), X),
            mk(Op::Exp, mul(cst(0.5), x2)),
            mk(Op::Exp, mul(cst(-0.5), x2)),
            ipw(X, 3), dv(cst(1), add(cst(1), X)), cst(1),
            dv(cst(1), mk(Op::Sqrt, X)), ipw(X, -2),
            dv(expx(-1), X), expx(-2), expx(3),
            dv(cst(1), sub(cst(1), X)), expx(-0.5), ipw(X, 4),
            ipw(X, 5), ipw(X, -3), expx(0.5), expx(-3),
            mk(Op::Sin, X), mk(Op::Cos, X),
            mk(Op::Sin, mul(cst(2), X)),
            mk(Op::Cos, mul(cst(2), X)),
            mk(Op::Ln, X), mul(X, mk(Op::Ln, X)),
            mk(Op::Atan, X), mk(Op::Sinh, X), mk(Op::Cosh, X),
            ipw(X, 6), ipw(X, -4),
            add(cst(1), X), ipw(add(cst(1), X), 2),
            dv(cst(1), ipw(add(cst(1), X), 2)),
            mul(X, expx(1)), mul(X, expx(-1)),
            dv(mk(Op::Sin, X), X), dv(mk(Op::Cos, X), X),
        };
        auto homogGuess = [&](const std::vector<Id>& d) -> bool {
            std::vector<std::size_t> unbound;
            for (std::size_t i = 0; i < paramVals.size(); ++i)
                if (std::isnan(static_cast<double>(paramVals[i])))
                    unbound.push_back(i);
            static const long double sets[][8] = {
                {2.31L, 0.73L, 1.31L, 0.97L,
                 1.87L, 0.41L, 2.63L, 1.53L},
                {3.17L, 1.13L, 0.61L, 1.97L,
                 0.83L, 2.41L, 1.07L, 0.37L},
            };
            const int nSets = unbound.empty() ? 1 : 2;
            bool allOk = true;
            for (int s = 0; s < nSets && allOk; ++s) {
                for (std::size_t k = 0; k < unbound.size(); ++k)
                    paramVals[unbound[k]] =
                        sets[s][k % 8] *
                        (1.0L + 0.17L *
                                    static_cast<long double>(k / 8));
                int good = 0;
                bool bad = false;
                for (long double x :
                     {0.3L, 0.7L, 1.1L, 1.7L, 2.63L}) {
                    long double resid = 0.0L, scale = 1.0L;
                    bool fin = true;
                    for (int i = 0; i <= n && fin; ++i) {
                        const long double cv = evalAtL(
                            c[static_cast<std::size_t>(i)], x);
                        const long double dvv = evalAtL(
                            d[static_cast<std::size_t>(i)], x);
                        if (!std::isfinite(cv) ||
                            !std::isfinite(dvv)) {
                            fin = false;
                            break;
                        }
                        resid += cv * dvv;
                        scale = std::max(scale, std::fabs(cv * dvv));
                    }
                    if (!fin) continue;
                    if (std::fabs(resid) > 1e-7L * scale) {
                        bad = true;
                        break;
                    }
                    ++good;
                }
                allOk = !bad && good >= 3;
            }
            for (std::size_t k : unbound)
                paramVals[k] =
                    std::numeric_limits<long double>::quiet_NaN();
            return allOk;
        };
        static const int binom[5][5] = {
            {1, 0, 0, 0, 0}, {1, 1, 0, 0, 0}, {1, 2, 1, 0, 0},
            {1, 3, 3, 1, 0}, {1, 4, 6, 4, 1}};
        int attempts = 0;
        for (Id y1 : guesses) {
            if (attempts >= 6) break;
            std::vector<Id> d{y1};
            for (int i = 1; i <= n; ++i) d.push_back(diff(d.back()));
            if (!homogGuess(d)) continue;
            ++attempts;
            const std::size_t mark = conds.size();
            std::vector<Id> rc;
            for (int k = 1; k <= n; ++k) {
                Id s = cst(0);
                for (int i = k; i <= n; ++i)
                    s = add(s, mul(mul(cst(binom[i][k]),
                                       c[static_cast<std::size_t>(i)]),
                                   d[static_cast<std::size_t>(i - k)]));
                rc.push_back(simplifyTree(s));
            }
            // Normalisation variants: dividing the reduced
            // equation by a common factor (x^m, exp(+-x), or
            // the leading coefficient) often exposes the
            // Euler/CC shape dsolve2Var/dsolveNVar recognise
            // (e.g. rc = x^2*(18, 9x, x^2) is Euler only after
            // dividing by x^2; rc = exp(-x)*(3,-3,1) is CC).
            // Division is valid where the factor is nonzero;
            // the residual verification on the original
            // equation is what accepts.
            Id p = NIL;
            const std::vector<Id> divisors = {
                cst(1), X, ipw(X, 2), ipw(X, 3), ipw(X, 4),
                mk(Op::Exp, X), mk(Op::Exp, ng(X)),
                rc[static_cast<std::size_t>(n - 1)],
            };
            for (Id div : divisors) {
                if (p != NIL) break;
                const std::size_t markV = conds.size();
                std::vector<Id> rv;
                for (Id ri : rc)
                    rv.push_back(isC(div, 1) ? ri
                                             : simplifyTree(dv(ri, div)));
                const Id gv = isC(div, 1) ? g : simplifyTree(dv(g, div));
                if (n == 3) p = dsolve2Var(rv[2], rv[1], rv[0], gv);
                else p = dsolveNVar(rv, gv, 3);
                if (p == NIL) conds.resize(markV);
            }
            if (p != NIL && !hasVarY(p) && !scanOp(p, Op::Int)) {
                const std::size_t markI = conds.size();
                Id I = antiderClosed(simplifyTree(p));
                if (I == NIL) {
                    conds.resize(markI);
                    I = antiderClosed(p);
                }
                if (I != NIL) {
                    const Id sol = simplifyTree(mul(
                        y1, add(I, param("C" + std::to_string(n)))));
                    for (Id cand : {leanTree(sol), sol})
                        if (verify(cand)) return cand;
                }
            }
            conds.resize(mark);
        }
    }
    conds.resize(condMark);
    return NIL;
}

// Round 567 (heavy pass, item 4 part 5): symbolic linear systems
// y' = A*y + g(x), A numeric n x n (n = 2..4; entries bound to
// finite values, parameters in A refused for now), g elementary
// (parameters allowed). Fundamental matrix by Putzer's algorithm:
// with eigenvalues l_1..l_n (eigMatC, long double), r_1 = exp(l_1 x),
// r_k' = l_k r_k + r_{k-1}, r_k(0) = 0, and exp(Ax) =
// sum_k r_k(x) P_{k-1}, P_0 = I, P_k = (A - l_k I) P_{k-1}. Each
// r_k is a finite sum of terms c * x^m * exp(l x) in complex
// arithmetic, so defective matrices (repeated eigenvalues, no
// eigenbasis) need no special case: resonance in the r recursion
// is the x^(m+1) term. Conjugate term pairs are merged into real
// exp(a x) (u cos(b x) + v sin(b x)) form; a term whose conjugate
// partner is missing (or a real-eigenvalue coefficient with a
// non-negligible imaginary part after merging) refuses cleanly.
// Particular solution by variation of parameters,
// yp = Phi(x) * H(x), H' = Phi(-x) g(x), each entry of the
// integrand a sum of c * x^m * exp(mu x) * g_i(x) closed by
// antiderClosed (any antiderivative works: the constant part is
// a homogeneous solution). Piecewise/Dirac forcing is refused
// here (dsolve2 owns that scope). Acceptance only after numeric
// residual verification of every Phi column and of yp (generic
// parameter bindings when g carries parameters), so a numeric
// eigenvalue failure can never print a wrong "solution".
// Domain: wherever g and the printed form are defined; the
// eigenvalues are numeric (printed as decimals, like dsolve2
// with numeric a, b).
inline Id Engine::dsolveSys(const std::vector<Id>& Aids,
                            const std::vector<Id>& g, int n, int k) {
    using CL = std::complex<long double>;
    if (n < 2 || n > 4 || k < 1 || k > n) return NIL;
    if (static_cast<int>(Aids.size()) != n * n ||
        static_cast<int>(g.size()) != n)
        return NIL;
    std::vector<double> Ad(static_cast<std::size_t>(n) * n);
    for (int i = 0; i < n * n; ++i) {
        if (t[Aids[static_cast<std::size_t>(i)]].hasX ||
            hasVarY(Aids[static_cast<std::size_t>(i)]))
            return NIL;
        const double v = boundVal(Aids[static_cast<std::size_t>(i)]);
        if (!std::isfinite(v)) return NIL;  // symbolic A: later slice
        Ad[static_cast<std::size_t>(i)] = v;
    }
    for (int i = 0; i < n; ++i) {
        if (hasVarY(g[static_cast<std::size_t>(i)]) ||
            scanOp(g[static_cast<std::size_t>(i)], Op::Pw) ||
            scanOp(g[static_cast<std::size_t>(i)], Op::Dirac) ||
            scanOp(g[static_cast<std::size_t>(i)], Op::Int))
            return NIL;
    }
    std::vector<CL> lam;
    if (eigMatC(Ad, n, lam) != 0 ||
        static_cast<int>(lam.size()) != n)
        return NIL;
    // Snap negligible imaginary parts (QR residue on real roots).
    for (CL& l : lam)
        if (std::abs(l.imag()) <= 1e-12L * (1.0L + std::abs(l)))
            l = CL(l.real(), 0.0L);
    // Cluster near-coincident eigenvalues to their mean: QR
    // splits a triple root by ~eps^(1/3) ~ 5e-7 and a quadruple
    // root by ~2.5e-5 (long double, round 568), and Putzer
    // coefficients then cancel like 1/eps^(m-1). Distinct roots
    // closer than the cluster tolerance would be snapped too,
    // but the residual verification below refuses the result
    // if the snap was wrong -- never a wrong solution.
    for (int i = 0; i < n; ++i) {
        std::vector<int> grp{i};
        for (int j = i + 1; j < n; ++j)
            if (std::abs(lam[static_cast<std::size_t>(j)] -
                         lam[static_cast<std::size_t>(i)]) <=
                6e-5L *
                    (1.0L + std::abs(lam[static_cast<std::size_t>(i)])))
                grp.push_back(j);
        if (grp.size() > 1) {
            CL sum(0.0L, 0.0L);
            for (int j : grp) sum += lam[static_cast<std::size_t>(j)];
            const CL mean =
                sum / static_cast<long double>(grp.size());
            for (int j : grp) lam[static_cast<std::size_t>(j)] = mean;
        }
    }
    // Snap negligible imaginary parts again: a clustered real
    // root can carry a ~1e-20 mean imaginary part, which would
    // otherwise poison the particular (sin(beta x)/beta with
    // beta ~ 1e-20) and refuse resonant forcing (round 568).
    for (CL& l : lam) {
        if (std::abs(l.imag()) <= 1e-12L * (1.0L + std::abs(l)))
            l = CL(l.real(), 0.0L);
        // Same for a negligible real part (pure imaginary pair
        // carrying exp(6e-21 x) residue, round 568).
        if (std::abs(l.real()) <= 1e-12L * (1.0L + std::abs(l)))
            l = CL(0.0L, l.imag());
    }
    // Enforce exact conjugate pairs (QR gives near-conjugates;
    // a real matrix has exact conjugate pairs, repeated pairs
    // included -- round 568 pairs each positive root with its
    // nearest unpaired negative partner and symmetrises both):
    // printed real forms then share identical beta/coefficients
    // and leanTree can merge the duplicates.
    {
        std::vector<char> paired(static_cast<std::size_t>(n), 0);
        for (int i = 0; i < n; ++i) {
            if (paired[static_cast<std::size_t>(i)] ||
                lam[static_cast<std::size_t>(i)].imag() <= 0)
                continue;
            int best = -1;
            long double bestD = 0;
            for (int j = 0; j < n; ++j) {
                if (j == i || paired[static_cast<std::size_t>(j)] ||
                    lam[static_cast<std::size_t>(j)].imag() >= 0)
                    continue;
                const long double d =
                    std::abs(lam[static_cast<std::size_t>(j)] -
                             std::conj(
                                 lam[static_cast<std::size_t>(i)]));
                if (d <= 1e-6L * (1.0L + std::abs(
                                              lam[static_cast<
                                                  std::size_t>(i)])) &&
                    (best < 0 || d < bestD)) {
                    best = j;
                    bestD = d;
                }
            }
            if (best >= 0) {
                const CL avg =
                    (lam[static_cast<std::size_t>(i)] +
                     std::conj(lam[static_cast<std::size_t>(best)])) /
                    2.0L;
                lam[static_cast<std::size_t>(i)] = avg;
                lam[static_cast<std::size_t>(best)] = std::conj(avg);
                paired[static_cast<std::size_t>(i)] =
                    paired[static_cast<std::size_t>(best)] = 1;
            }
        }
    }
    struct Term {
        CL c;
        int m;
        CL l;
    };
    auto lamTol = [](CL a, CL b) {
        return std::abs(a - b) <=
               1e-10L * (1.0L + std::max(std::abs(a), std::abs(b)));
    };
    // Merge terms sharing (m, eigenvalue), drop residue coeffs.
    auto mergeTerms = [&](std::vector<Term> ts) {
        std::vector<Term> out;
        for (const Term& tm : ts) {
            bool merged = false;
            for (Term& o : out)
                if (o.m == tm.m && lamTol(o.l, tm.l)) {
                    o.c += tm.c;
                    merged = true;
                    break;
                }
            if (!merged) out.push_back(tm);
        }
        long double mx = 0;
        for (const Term& o : out) mx = std::max(mx, std::abs(o.c));
        std::vector<Term> keep;
        for (const Term& o : out)
            if (std::abs(o.c) > 1e-13L * std::max(1.0L, mx))
                keep.push_back(o);
        return keep;
    };
    // Putzer r_k term lists.
    std::vector<std::vector<Term>> r(static_cast<std::size_t>(n));
    r[0] = {{CL(1.0L, 0.0L), 0, lam[0]}};
    for (int kk = 1; kk < n; ++kk) {
        const CL L = lam[static_cast<std::size_t>(kk)];
        std::vector<Term> ts;
        CL h(0.0L, 0.0L);  // homogeneous coeff: r_k(0) = 0
        for (const Term& tm : r[static_cast<std::size_t>(kk - 1)]) {
            if (lamTol(tm.l, L)) {
                ts.push_back({tm.c / static_cast<long double>(tm.m + 1),
                              tm.m + 1, L});
            } else {
                // q' + (mu - L) q = c x^m, q polynomial degree m.
                const CL d = tm.l - L;
                std::vector<CL> q(static_cast<std::size_t>(tm.m) + 1);
                q[static_cast<std::size_t>(tm.m)] = tm.c / d;
                for (int j = tm.m - 1; j >= 0; --j)
                    q[static_cast<std::size_t>(j)] =
                        -static_cast<long double>(j + 1) *
                        q[static_cast<std::size_t>(j + 1)] / d;
                for (int j = 0; j <= tm.m; ++j)
                    ts.push_back({q[static_cast<std::size_t>(j)], j, tm.l});
                h -= q[0];
            }
        }
        ts.push_back({h, 0, L});
        r[static_cast<std::size_t>(kk)] = mergeTerms(ts);
    }
    // P_{k} matrices (complex), P_0 = I.
    using Mat = std::vector<CL>;
    std::vector<Mat> P(static_cast<std::size_t>(n));
    P[0].assign(static_cast<std::size_t>(n) * n, CL(0.0L, 0.0L));
    for (int i = 0; i < n; ++i)
        P[0][static_cast<std::size_t>(i) * n + i] = CL(1.0L, 0.0L);
    for (int kk = 1; kk < n; ++kk) {
        Mat M(static_cast<std::size_t>(n) * n);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                M[static_cast<std::size_t>(i) * n + j] =
                    CL(Ad[static_cast<std::size_t>(i) * n + j], 0.0L) -
                    (i == j ? lam[static_cast<std::size_t>(kk - 1)]
                            : CL(0.0L, 0.0L));
        Mat R(static_cast<std::size_t>(n) * n, CL(0.0L, 0.0L));
        for (int i = 0; i < n; ++i)
            for (int mid = 0; mid < n; ++mid)
                for (int j = 0; j < n; ++j)
                    R[static_cast<std::size_t>(i) * n + j] +=
                        M[static_cast<std::size_t>(i) * n + mid] *
                        P[static_cast<std::size_t>(kk - 1)]
                         [static_cast<std::size_t>(mid) * n + j];
        P[static_cast<std::size_t>(kk)] = R;
    }
    // Phi[i][j] term lists.
    std::vector<std::vector<Term>> phi(static_cast<std::size_t>(n) * n);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            std::vector<Term> ts;
            for (int kk = 0; kk < n; ++kk) {
                const CL pc = P[static_cast<std::size_t>(kk)]
                               [static_cast<std::size_t>(i) * n + j];
                if (std::abs(pc) == 0.0L) continue;
                for (const Term& tm : r[static_cast<std::size_t>(kk)])
                    ts.push_back({pc * tm.c, tm.m, tm.l});
            }
            phi[static_cast<std::size_t>(i) * n + j] = mergeTerms(ts);
        }
    // Real tree for a term list, optionally times a multiplier
    // tree (the H_j factor of the particular). NIL when a
    // conjugate partner is missing or reality fails.
    auto termsTree = [&](const std::vector<Term>& ts,
                         Id mult) -> Id {
        std::vector<char> used(ts.size(), 0);
        Id sum = cst(0);
        long double mx = 0;
        for (const Term& tm : ts) mx = std::max(mx, std::abs(tm.c));
        auto basis = [&](long double coef, int m, long double alpha,
                         Id trig) {
            Id term = cst(coef);
            if (m > 0) term = mul(term, ipw(X, m));
            if (alpha != 0.0L)
                term = mul(term, mk(Op::Exp, mul(cst(alpha), X)));
            if (trig != NIL) term = mul(term, trig);
            if (mult != NIL) term = mul(term, mult);
            return term;
        };
        for (std::size_t a = 0; a < ts.size(); ++a) {
            if (used[a]) continue;
            const Term& tm = ts[a];
            const long double imTol =
                1e-10L * (1.0L + std::abs(tm.l));
            if (std::abs(tm.l.imag()) > imTol) {
                // Conjugate pair, either order in the list
                // (round 568: a negative-imaginary term first
                // used to refuse repeated complex pairs).
                std::size_t partner = ts.size();
                for (std::size_t b = 0; b < ts.size(); ++b)
                    if (b != a && !used[b] && ts[b].m == tm.m &&
                        lamTol(ts[b].l, std::conj(tm.l))) {
                        partner = b;
                        break;
                    }
                if (partner == ts.size()) return NIL;
                used[a] = used[partner] = 1;
                const Term& tp =
                    tm.l.imag() > 0 ? tm : ts[partner];
                // c e^{(a+ib)x} + conj = e^{ax}(2 Re c cos bx
                //                              - 2 Im c sin bx)
                const long double u = 2.0L * tp.c.real();
                const long double v = -2.0L * tp.c.imag();
                const long double beta = tp.l.imag();
                Id trig = NIL;
                if (std::abs(u) > 1e-14L * std::max(1.0L, mx))
                    trig = mul(cst(u), mk(Op::Cos, mul(cst(beta), X)));
                if (std::abs(v) > 1e-14L * std::max(1.0L, mx)) {
                    const Id st =
                        mul(cst(v), mk(Op::Sin, mul(cst(beta), X)));
                    trig = trig == NIL ? st : add(trig, st);
                }
                if (trig == NIL) continue;
                sum = add(sum, basis(1.0L, tp.m, tp.l.real(), trig));
            } else {
                used[a] = 1;
                if (std::abs(tm.c.imag()) >
                    1e-9L * (1.0L + std::abs(tm.c)))
                    return NIL;
                sum = add(sum, basis(tm.c.real(), tm.m, tm.l.real(),
                                     NIL));
            }
        }
        return simplifyTree(sum);
    };
    // Phi trees + column residual verification.
    std::vector<Id> phiT(static_cast<std::size_t>(n) * n, NIL);
    for (int i = 0; i < n * n; ++i) {
        phiT[static_cast<std::size_t>(i)] =
            termsTree(phi[static_cast<std::size_t>(i)], NIL);
        if (phiT[static_cast<std::size_t>(i)] == NIL) return NIL;
    }
    {
        static const long double pts[] = {0.31L, 0.97L, 1.73L};
        for (long double x : pts)
            for (int j = 0; j < n; ++j)
                for (int i = 0; i < n; ++i) {
                    const Id fij =
                        phiT[static_cast<std::size_t>(i) * n + j];
                    const long double dv = evalAtL(diff(fij), x);
                    long double rhs = 0, scale = 1.0L;
                    for (int l = 0; l < n; ++l) {
                        const long double flj = evalAtL(
                            phiT[static_cast<std::size_t>(l) * n + j],
                            x);
                        const long double term =
                            static_cast<long double>(
                                Ad[static_cast<std::size_t>(i) * n +
                                   l]) *
                            flj;
                        rhs += term;
                        scale += std::fabs(term);
                    }
                    scale += std::fabs(dv);
                    if (!std::isfinite(dv) || !std::isfinite(rhs) ||
                        std::fabs(dv - rhs) > 1e-7L * scale)
                        return NIL;
                }
    }
    // Particular solution (zero forcing: none needed).
    std::vector<Id> yp(static_cast<std::size_t>(n), cst(0));
    bool anyG = false;
    for (int i = 0; i < n; ++i)
        if (!isC(g[static_cast<std::size_t>(i)], 0)) anyG = true;
    if (anyG) {
        const std::size_t condMark = conds.size();
        // H_j' = sum_i Phi[j][i](-x) g_i(x), grouped by
        // (i, mu = -lambda, m) with complex coefficient; H_j is
        // carried as a real/imaginary tree pair.
        std::vector<Id> Hre(static_cast<std::size_t>(n), cst(0));
        std::vector<Id> Him(static_cast<std::size_t>(n), cst(0));
        std::unordered_map<Id, Id> antiderCache;
        auto antiderCached = [&](Id f) -> Id {
            const auto it = antiderCache.find(f);
            if (it != antiderCache.end()) return it->second;
            const Id F = antiderClosed(f);
            antiderCache.emplace(f, F);
            return F;
        };
        for (int j = 0; j < n; ++j) {
            struct Group {
                int i, m;
                CL mu, c;
            };
            std::vector<Group> groups;
            for (int i = 0; i < n; ++i) {
                if (isC(g[static_cast<std::size_t>(i)], 0)) continue;
                for (const Term& tm :
                     phi[static_cast<std::size_t>(j) * n + i]) {
                    const CL cc =
                        tm.c * ((tm.m % 2) ? -1.0L : 1.0L);
                    const CL mu = -tm.l;
                    bool merged = false;
                    for (Group& gr : groups)
                        if (gr.i == i && gr.m == tm.m &&
                            lamTol(gr.mu, mu)) {
                            gr.c += cc;
                            merged = true;
                            break;
                        }
                    if (!merged)
                        groups.push_back({i, tm.m, mu, cc});
                }
            }
            Id hjRe = cst(0), hjIm = cst(0);
            for (const Group& gr : groups) {
                if (std::abs(gr.c) == 0.0L) continue;
                const long double alpha = gr.mu.real();
                const long double beta = gr.mu.imag();
                auto part = [&](long double coef, bool sine) -> Id {
                    if (coef == 0.0L) return NIL;
                    Id term = cst(coef);
                    if (gr.m > 0) term = mul(term, ipw(X, gr.m));
                    if (alpha != 0.0L)
                        term = mul(term,
                                   mk(Op::Exp, mul(cst(alpha), X)));
                    if (beta != 0.0L)
                        term = mul(term, mk(sine ? Op::Sin : Op::Cos,
                                            mul(cst(beta), X)));
                    return mul(term, g[static_cast<std::size_t>(gr.i)]);
                };
                Id re = NIL, im = NIL;
                if (beta == 0.0L) {
                    re = part(gr.c.real(), false);
                    im = part(gr.c.imag(), false);
                } else {
                    // c e^{(a+ib)x}: re = e^{ax}(Re c cos - Im c sin)
                    //                im = e^{ax}(Im c cos + Re c sin)
                    const Id rc = part(gr.c.real(), false);
                    const Id rs = part(-gr.c.imag(), true);
                    re = rc == NIL ? rs
                                   : (rs == NIL ? rc : add(rc, rs));
                    const Id ic = part(gr.c.imag(), false);
                    const Id is = part(gr.c.real(), true);
                    im = ic == NIL ? is
                                   : (is == NIL ? ic : add(ic, is));
                }
                if (re != NIL) {
                    const Id F = antiderCached(re);
                    if (F == NIL) {
                        conds.resize(condMark);
                        return NIL;
                    }
                    hjRe = add(hjRe, F);
                }
                if (im != NIL) {
                    const Id F = antiderCached(im);
                    if (F == NIL) {
                        conds.resize(condMark);
                        return NIL;
                    }
                    hjIm = add(hjIm, F);
                }
            }
            Hre[static_cast<std::size_t>(j)] = simplifyTree(hjRe);
            Him[static_cast<std::size_t>(j)] = simplifyTree(hjIm);
        }
        // yp_i = sum_j Phi[i][j](x) H_j(x) in complex pairs; the
        // imaginary part must cancel (checked numerically).
        std::vector<Id> ypIm(static_cast<std::size_t>(n), cst(0));
        for (int i = 0; i < n; ++i) {
            Id re = cst(0), im = cst(0);
            for (int j = 0; j < n; ++j) {
                const Id hr = Hre[static_cast<std::size_t>(j)];
                const Id hi = Him[static_cast<std::size_t>(j)];
                if (isC(hr, 0) && isC(hi, 0)) continue;
                for (const Term& tm :
                     phi[static_cast<std::size_t>(i) * n + j]) {
                    const long double alpha = tm.l.real();
                    const long double beta = tm.l.imag();
                    auto epart = [&](long double coef,
                                     bool sine) -> Id {
                        if (coef == 0.0L) return NIL;
                        Id term = cst(coef);
                        if (tm.m > 0)
                            term = mul(term, ipw(X, tm.m));
                        if (alpha != 0.0L)
                            term = mul(term, mk(Op::Exp,
                                                mul(cst(alpha), X)));
                        if (beta != 0.0L)
                            term = mul(term,
                                       mk(sine ? Op::Sin : Op::Cos,
                                          mul(cst(beta), X)));
                        return term;
                    };
                    Id ere = NIL, eim = NIL;
                    if (beta == 0.0L) {
                        ere = epart(tm.c.real(), false);
                        eim = epart(tm.c.imag(), false);
                    } else {
                        const Id rc = epart(tm.c.real(), false);
                        const Id rs = epart(-tm.c.imag(), true);
                        ere = rc == NIL ? rs
                                        : (rs == NIL ? rc
                                                     : add(rc, rs));
                        const Id ic = epart(tm.c.imag(), false);
                        const Id is = epart(tm.c.real(), true);
                        eim = ic == NIL ? is
                                        : (is == NIL ? ic
                                                     : add(ic, is));
                    }
                    if (ere != NIL && !isC(hr, 0))
                        re = add(re, mul(ere, hr));
                    if (eim != NIL && !isC(hi, 0))
                        re = sub(re, mul(eim, hi));
                    if (ere != NIL && !isC(hi, 0))
                        im = add(im, mul(ere, hi));
                    if (eim != NIL && !isC(hr, 0))
                        im = add(im, mul(eim, hr));
                }
            }
            yp[static_cast<std::size_t>(i)] = simplifyTree(re);
            ypIm[static_cast<std::size_t>(i)] = simplifyTree(im);
        }
        // Residual verification of yp (and Im yp ~ 0) under
        // generic parameter bindings when g carries parameters.
        std::vector<std::size_t> unbound;
        for (std::size_t i = 0; i < paramVals.size(); ++i)
            if (std::isnan(static_cast<double>(paramVals[i])))
                unbound.push_back(i);
        static const long double sets[][8] = {
            {2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
            {3.17L, 1.13L, 0.61L, 1.97L, 0.83L, 2.41L, 1.07L, 0.37L},
            {0.71L, 0.23L, 2.11L, 1.43L, 0.53L, 1.71L, 0.89L, 2.29L},
            {-2.31L, 0.73L, 1.31L, 0.97L, 1.87L, 0.41L, 2.63L, 1.53L},
        };
        static const long double pts[] = {0.3L, 0.7L, 1.1L, 1.7L,
                                          -0.43L};
        const int nSets = unbound.empty() ? 1 : 4;
        bool verified = false;
        for (int s = 0; s < nSets && !verified; ++s) {
            for (std::size_t q = 0; q < unbound.size(); ++q)
                paramVals[unbound[q]] =
                    sets[s][q % 8] *
                    (1.0L + 0.17L * static_cast<long double>(q / 8));
            int good = 0;
            bool bad = false;
            for (long double x : pts) {
                bool finite = true;
                std::vector<long double> yv(static_cast<std::size_t>(n)),
                    dyv(static_cast<std::size_t>(n)),
                    gv(static_cast<std::size_t>(n));
                for (int i = 0; i < n; ++i) {
                    yv[static_cast<std::size_t>(i)] =
                        evalAtL(yp[static_cast<std::size_t>(i)], x);
                    dyv[static_cast<std::size_t>(i)] = evalAtL(
                        diff(yp[static_cast<std::size_t>(i)]), x);
                    gv[static_cast<std::size_t>(i)] =
                        evalAtL(g[static_cast<std::size_t>(i)], x);
                    const long double imv = evalAtL(
                        ypIm[static_cast<std::size_t>(i)], x);
                    if (!std::isfinite(yv[static_cast<std::size_t>(i)]) ||
                        !std::isfinite(dyv[static_cast<std::size_t>(i)]) ||
                        !std::isfinite(gv[static_cast<std::size_t>(i)]) ||
                        !std::isfinite(imv))
                        finite = false;
                    else if (std::fabs(imv) >
                             1e-7L * std::max(
                                         1.0L,
                                         std::fabs(yv[static_cast<
                                             std::size_t>(i)])))
                        bad = true;
                }
                if (!finite || bad) continue;
                for (int i = 0; i < n && !bad; ++i) {
                    long double rhs = gv[static_cast<std::size_t>(i)];
                    long double scale =
                        1.0L + std::fabs(rhs) +
                        std::fabs(dyv[static_cast<std::size_t>(i)]);
                    for (int l = 0; l < n; ++l) {
                        const long double term =
                            static_cast<long double>(
                                Ad[static_cast<std::size_t>(i) * n +
                                   l]) *
                            yv[static_cast<std::size_t>(l)];
                        rhs += term;
                        scale += std::fabs(term);
                    }
                    // 1e-6 of the absolute term scale: yp is a
                    // product Phi(x) H(x) whose factors can cancel
                    // by orders of magnitude at the sample points
                    // (large eigenvalues), so the residual is
                    // judged against the terms, not the result.
                    if (std::fabs(dyv[static_cast<std::size_t>(i)] -
                                  rhs) > 1e-6L * scale)
                        bad = true;
                }
                if (!bad) ++good;
            }
            for (std::size_t q : unbound)
                paramVals[q] =
                    std::numeric_limits<long double>::quiet_NaN();
            if (!bad && good >= 3) verified = true;
        }
        if (!verified) {
            conds.resize(condMark);
            return NIL;
        }
    }
    Id sum = yp[static_cast<std::size_t>(k - 1)];
    for (int j = 0; j < n; ++j)
        sum = add(sum, mul(param("C" + std::to_string(j + 1)),
                           phiT[static_cast<std::size_t>(k - 1) * n +
                                j]));
    return leanTree(simplifyTree(sum));
}

// Round 568 (heavy pass, item 4 part 6): order 3/4 linear
// constant-coefficient ODEs y^(n) + c[n-1] y^(n-1) + ... +
// c[0] y = g(x) with numeric coefficients (bound to finite
// values; symbolic coefficients refuse for now) and elementary
// forcing g (parameters allowed). Solved through the companion
// system z' = A z + (0,...,0,g), z = (y, y', ..., y^(n-1)),
// reusing dsolveSys (Putzer fundamental matrix, variation of
// parameters, residual verification of every Phi column and of
// the particular), so defective/repeated characteristic roots
// and resonant forcing need no special case here either.
// Piecewise/Dirac forcing refuses in dsolveSys (dsolve2 owns
// that scope; the order-n impulse/step slice is later work).
// Domain: wherever g and the printed form are defined;
// characteristic roots are numeric (printed as decimals, like
// dsolve2/dsolvesys with numeric coefficients). C1..Cn are the
// arbitrary constants of the companion basis (Phi(0) = I, so
// C_{j+1} = y^(j)(0) - yp^(j)(0)).
inline Id Engine::dsolveN(const std::vector<Id>& c, Id g, int n) {
    if (n != 3 && n != 4) return NIL;
    if (static_cast<int>(c.size()) != n) return NIL;
    for (int i = 0; i < n; ++i) {
        if (t[c[static_cast<std::size_t>(i)]].hasX ||
            hasVarY(c[static_cast<std::size_t>(i)]))
            return NIL;
        if (!std::isfinite(boundVal(c[static_cast<std::size_t>(i)])))
            return NIL;  // symbolic coefficients: later slice
    }
    if (hasVarY(g)) return NIL;
    std::vector<Id> A(static_cast<std::size_t>(n) * n, cst(0));
    for (int i = 0; i + 1 < n; ++i)
        A[static_cast<std::size_t>(i) * n + (i + 1)] = cst(1);
    for (int j = 0; j < n; ++j)
        A[static_cast<std::size_t>(n - 1) * n + j] =
            ng(c[static_cast<std::size_t>(j)]);
    std::vector<Id> gv(static_cast<std::size_t>(n), cst(0));
    gv[static_cast<std::size_t>(n - 1)] = g;
    return dsolveSys(A, gv, n, 1);
}

// int(f, n, lo, hi): tries the closed form, otherwise leaves it to quadrature
// ---------- multivariable part 3: iterated integrals ----------
// partialIntegral(f, var, lo, hi): definite integral of f(x,y,z)
// wrt variable var (0/1/2 = x/y/z) from lo to hi; lo/hi are free of
// var (the parser enforces it) and may depend on the other
// variables and on parameters, +-inf included. Symbolic first:
// swap var with x, take the antiderivative through antiderParam()
// (which delegates to the full antider() when no other variable or
// parameter is present, and treats the other variables as
// x-free coefficients otherwise -- the lean scope of symbolic
// part 3), substitute the limits, swap back. Conditions are the
// antiderivative's own (exp(x*y) wrt x -> exp(x*y)/y needs y != 0,
// surfaced by conditionsOf; a bound value breaking one falls
// back, as in integral()). Outside that scope -- or when f/limits
// already contain an Int node (nested numeric inner integral) --
// the result is a pint node (Op::Int with n = -(var+1)) evaluated
// by the same adaptive quadrature as int(), varying var; nested
// pint nodes give reliable numeric double/triple integrals.
// Never a silently wrong closed form.
inline Id Engine::swapVarX(Id root, int var) {
    if (var == 0) return root;
    const Op vop = var == 1 ? Op::VarY : Op::VarZ;
    const Id vnode = var == 1 ? Y : Z;
    std::unordered_map<Id, Id> memo;
    std::function<Id(Id)> rec = [&](Id i) -> Id {
        const Node nd = t[i];
        if (nd.op == Op::Var) return vnode;
        if (nd.op == vop) return X;
        if (nd.op == Op::Const || nd.op == Op::VarY || nd.op == Op::VarZ ||
            nd.op == Op::VarYp || nd.op == Op::VarU || nd.op == Op::Param) return i;
        if (auto it = memo.find(i); it != memo.end()) return it->second;
        Id r;
        if (nd.op == Op::Pw)
            throw std::runtime_error(
                "piecewise: pint/int2/int3 wrt y/z not supported yet (selection in x)");
        if (nd.op == Op::Int) {  // bound variable swaps along (order 1)
            const int bound = nd.n > 0 ? 0 : -nd.n - 1;
            const int nb = bound == 0 ? var : bound == var ? 0 : bound;
            r = mk(Op::Int, rec(nd.a), rec(nd.b), rec(nd.c), -(nb + 1));
        } else if (nd.op == Op::PowI) {
            r = mk(Op::PowI, rec(nd.a), 0, 0, nd.n);
        } else if (nd.op == Op::Add || nd.op == Op::Sub || nd.op == Op::Mul ||
                   nd.op == Op::Div || nd.op == Op::Pow || nd.op == Op::Hypot ||
                   nd.op == Op::Atan2 || nd.op == Op::Max || nd.op == Op::Min) {
            r = mk(nd.op, rec(nd.a), rec(nd.b));
        } else {
            r = mk(nd.op, rec(nd.a));
        }
        memo[i] = r;
        return r;
    };
    return rec(root);
}
// Round 935 (robustness sweep): the symbolic definite paths
// evaluated F(hi) - F(lo) without looking inside the interval,
// so an interior pole returned a plausible wrong number:
// int(1/(x-0.5)^2,0,1) = -4, int(1/(x-0.5),0,1) = 0,
// int(tan(x),0,2) = 0.8767..., all divergent (the numeric path
// already refused them since round 934). When the limits and
// every parameter are bound to finite values and f depends only
// on x, probe f with the round-934 interior-singularity scan;
// on a suspect, the caller falls back to quadrature, which
// splits at the singularity and decides convergence, divergence
// or clean refusal at the endpoints. A convergent cusp
// (1/sqrt(abs(x-0.5))) therefore keeps its accurate value from
// quadrature instead of the closed form. The syntactic gate
// keeps smooth polynomial/trig integrands off the scan; an
// extremely narrow smooth peak (1/(1e-12+(x-c)^2)) is
// indistinguishable from a pole at scan scale and also falls
// back, where quadrature may refuse cleanly instead of the
// exact closed form -- declared. Unbound parameters keep the
// symbolic form: int(1/(x-a),0,1) still cannot express the
// a<0 or a>1 condition in the condition language -- declared.
// Round 939 (robustness sweep): a definite integral whose
// integrand has a simple affine denominator factor in x with a
// parameter-dependent root p (1/(x-a), 1/(x-a)^2, 1/((x-a)(x-b)),
// 1/(x-0.5) over symbolic limits) returned the closed form with
// only endpoint conditions (a != 0, 1-a != 0): for a inside the
// interval the integral diverges, and nothing said so -- the
// declared remainder of round 935. The condition language has
// no disjunction, but "p outside the closed interval" is the
// single inequality (p-lo)*(p-hi) > 0, which is exactly the
// missing domain. Registered only when p or a limit still
// mentions an unbound parameter (the all-bound case is decided
// by the round-934/935 scan, byte-identical), the limits are
// finite and free of x/y/z, and no affine factor with the same
// root occurs outside a denominator: sin(x-a)/(x-a) and
// (x-a)*(1/(x-a)) are removable and must not be excluded, and
// a stray (x-a) summand conservatively suppresses the
// condition rather than risk a false exclusion. Exponent < 1
// (1/sqrt(x-a), (x-a)^-0.5) is a convergent cusp/domain case
// and is not registered; quadratic denominators keep their
// old conditions -- declared. Domain/branch: the condition
// is necessary for the improper integral to exist; it does
// not change any value where it holds.
// Round 940 (robustness sweep): the same silent domain for
// trigonometric poles with an affine argument u = m*x + c:
// int(tan(x-a),0,1) and int(sec(x-a)^2,0,1) returned the
// closed form with no condition excluding a pole of tan/sec
// inside the interval (sec^2 even gave a negative value for
// a positive integrand when the pole sat at the midpoint).
// "No zero of cos(u) (resp. sin(u)) on the interval" is two
// single inequalities: the u-interval is shorter than pi
// (pi^2 - (u(hi)-u(lo))^2 > 0, dropped when provably true)
// and the endpoint values share a sign (cos(u(lo))*cos(u(hi))
// > 0); together they are also necessary, since zeros are
// pi apart. Pole order is tracked through Div/Pow/PowI/Sqrt
// (order < 1 is a convergent cusp, not registered) and is
// killed inside bounded/log outer functions (sin(tan(u)),
// ln(tan(u)), atan(tan(u)) are integrable); a matching
// cos(u)/sin(u) factor outside a denominator (cos(u)*tan(u),
// sin(u)*cot(u)) conservatively suppresses the condition, as
// in round 939. Only affine u, only when u or a limit still
// mentions an unbound parameter; all-bound scope stays with
// the round-934/935 scan, byte-identical.
// Round 941 (robustness sweep): quadratic denominator factor
// q(x) = A x^2 + B x + C with constant A != 0 and parameter-
// dependent B/C (or symbolic limits): int(1/(x^2-a^2),0,1),
// int(x/(x^2+a),0,1) and the expanded double pole
// int(1/(x^2-2a x+a^2),0,1) returned the closed form with no
// condition excluding a root of q inside the interval, where
// the integral diverges -- the declared remainder of round
// 939. "No root of q on [lo,hi]" is two single inequalities:
// q(lo)*q(hi) > 0 (no sign change / endpoint root) and
// q(lo)*q(clamp(xv,lo,hi)) > 0 with xv the vertex (inside the
// interval q(xv) has the endpoint sign iff the discriminant
// is negative; outside, the clamp is an endpoint and the
// product is a square). Together they are also necessary.
// Skipped when the discriminant is provably negative (no real
// root anywhere), when an affine factor outside a denominator
// has a root of q or a quadratic polynomial outside a
// denominator shares a root with q (resultant zero: removable
// cancellation, conservatively suppressed as in round 939),
// and when q vanishes at a limit identically (endpoint pole,
// old behaviour). Parametric leading coefficient A, degree
// > 2 denominator factors and exponent < 1 (convergent cusp
// at a simple root) keep their old conditions -- declared.
inline void Engine::registerParamPoleConds(Id f, Id lo, Id hi) {
    if (t[lo].hasX || t[hi].hasX || hasFreeYZ(lo) ||
        hasFreeYZ(hi) || scanOp(f, Op::Int))
        return;
    auto finiteLim = [&](Id i) {
        return !(t[i].op == Op::Const &&
                 !std::isfinite(static_cast<double>(t[i].v)));
    };
    if (!finiteLim(lo) || !finiteLim(hi)) return;
    auto affineRoot = [&](Id base, Id& p) {
        std::vector<Id> c;
        if (!t[base].hasX || !polyCoefExpr(base, c) ||
            c.size() != 2 || isC(c[1], 0))
            return false;
        p = simplifyTree(dv(ng(c[0]), c[1]));
        return !t[p].hasX && !hasFreeYZ(p);
    };
    std::vector<Id> cand, block;
    // Round 941: quadratic denominator candidates and
    // polynomial factors outside a denominator (cancellation
    // blockers).
    struct QuadPole { Id q, A, B, C; };
    std::vector<QuadPole> quadCand;
    std::vector<Id> polyBlock;
    auto quadInfo = [&](Id base, QuadPole& qp) {
        std::vector<Id> c;
        if (!t[base].hasX || hasFreeYZ(base) ||
            !polyCoefExpr(base, c) || c.size() != 3 ||
            t[c[2]].op != Op::Const || isC(c[2], 0) ||
            hasFreeYZ(c[0]) || hasFreeYZ(c[1]))
            return false;
        qp = {base, c[2], c[1], c[0]};
        return true;
    };
    // Round 940: trigonometric pole candidates/blockers,
    // family 0 = cos(u) zeros (tan/sec), 1 = sin(u) zeros
    // (cot/csc), u the affine argument.
    struct TrigPole { int fam; Id u; };
    std::vector<TrigPole> trigCand, trigBlock;
    auto affineArg = [&](Id u) {
        std::vector<Id> c;
        return t[u].hasX && !hasFreeYZ(u) &&
               polyCoefExpr(u, c) && c.size() == 2 &&
               !isC(c[1], 0) && !hasFreeYZ(c[0]) &&
               !hasFreeYZ(c[1]);
    };
    bool abort = false;
    long budget = 20000;
    std::function<void(Id, bool, int, double)> walk =
        [&](Id i, bool denom, int depth, double trigOrder) {
        if (abort || depth > 128 || --budget < 0) {
            abort = true;
            return;
        }
        if (i >= t.size()) return;
        const Node nd = t[i];
        if (nd.op == Op::Const || nd.op == Op::Param ||
            nd.op == Op::VarY || nd.op == Op::VarYp ||
            nd.op == Op::VarZ || nd.op == Op::VarU ||
            nd.op == Op::Int || nd.op == Op::Pw)
            return;
        if (nd.op == Op::Var) {
            if (!denom) block.push_back(cst(0));
            return;
        }
        if (!denom &&
            (nd.op == Op::Add ||
             nd.op == Op::Sub)) {
            Id p = 0;
            if (affineRoot(i, p)) block.push_back(p);
            if (t[i].hasX) polyBlock.push_back(i);
        }
        // Round 940: record trig pole candidates/blockers.
        if (trigOrder > 0 &&
            (nd.op == Op::Tan || nd.op == Op::Sin ||
             nd.op == Op::Cos) &&
            affineArg(nd.a)) {
            const Id u = nd.a;
            auto candFam = [&](int fam) {
                if (trigOrder >= 1.0) trigCand.push_back({fam, u});
            };
            auto blockFam = [&](int fam) {
                trigBlock.push_back({fam, u});
            };
            if (nd.op == Op::Tan) {
                if (!denom) { candFam(0); blockFam(1); }
                else { candFam(1); blockFam(0); }
            } else if (nd.op == Op::Sin) {
                if (!denom) blockFam(1); else candFam(1);
            } else {
                if (!denom) blockFam(0); else candFam(0);
            }
        }
        if (nd.op == Op::Div) {
            if (!denom) {
                // Denominator factors: affine base to a power
                // >= 1 is a non-integrable pole at its root.
                std::vector<Id> facs{nd.b};
                while (!facs.empty()) {
                    const Id q = facs.back();
                    facs.pop_back();
                    const Node qn = t[q];
                    if (qn.op == Op::Mul) {
                        facs.push_back(qn.a);
                        facs.push_back(qn.b);
                        continue;
                    }
                    Id base = q;
                    if (qn.op == Op::PowI && qn.n >= 1)
                        base = qn.a;
                    else if (qn.op == Op::Pow &&
                             t[qn.b].op == Op::Const &&
                             t[qn.b].v >= 1.0L)
                        base = qn.a;
                    Id p = 0;
                    if (affineRoot(base, p)) cand.push_back(p);
                    QuadPole qp;
                    if (quadInfo(base, qp)) quadCand.push_back(qp);
                }
            }
            walk(nd.a, denom, depth + 1, trigOrder);
            walk(nd.b, !denom, depth + 1, trigOrder);
            return;
        }
        if (nd.op == Op::PowI) {
            if (nd.n <= -1 && !denom) {
                Id p = 0;
                if (affineRoot(nd.a, p)) cand.push_back(p);
                QuadPole qp;
                if (quadInfo(nd.a, qp)) quadCand.push_back(qp);
            }
            if (nd.n != 0)
                walk(nd.a, nd.n < 0 ? !denom : denom, depth + 1,
                     trigOrder * std::abs(nd.n));
            return;
        }
        if (nd.op == Op::Pow && t[nd.b].op == Op::Const) {
            const long double e = t[nd.b].v;
            if (e <= -1.0L && !denom) {
                Id p = 0;
                if (affineRoot(nd.a, p)) cand.push_back(p);
                QuadPole qp;
                if (quadInfo(nd.a, qp)) quadCand.push_back(qp);
            }
            walk(nd.a, e < 0 ? !denom : denom, depth + 1,
                 trigOrder * static_cast<double>(std::fabs(e)));
            walk(nd.b, denom, depth + 1, trigOrder);
            return;
        }
        // Round 940: pole order survives Neg/Abs, halves under
        // Sqrt, passes through binary nodes, and dies inside
        // any other unary function (bounded or log outer).
        double childOrder = 0;
        if (nd.op == Op::Neg || nd.op == Op::Abs ||
            nd.op == Op::Add || nd.op == Op::Sub ||
            nd.op == Op::Mul || nd.op == Op::Pow ||
            nd.op == Op::Hypot || nd.op == Op::Atan2 ||
            nd.op == Op::Max || nd.op == Op::Min ||
            nd.op == Op::CGammaInc || nd.op == Op::SCHyp2F1 ||
            nd.op == Op::Hyp2F1 || nd.op == Op::AppellF1)
            childOrder = trigOrder;
        else if (nd.op == Op::Sqrt)
            childOrder = trigOrder * 0.5;
        walk(nd.a, denom, depth + 1, childOrder);
        if (nd.op == Op::Add || nd.op == Op::Sub ||
            nd.op == Op::Mul || nd.op == Op::Pow ||
            nd.op == Op::Hypot || nd.op == Op::Atan2 ||
            nd.op == Op::Max || nd.op == Op::Min ||
            nd.op == Op::CGammaInc || nd.op == Op::SCHyp2F1 ||
            nd.op == Op::Hyp2F1 || nd.op == Op::AppellF1)
            walk(nd.b, denom, depth + 1, childOrder);
    };
    walk(f, false, 0, 1.0);
    if (abort) return;
    for (Id p : cand) {
        if (sameTree(p, lo) || sameTree(p, hi)) continue;
        if (!hasUnboundParam(p) && !hasUnboundParam(lo) &&
            !hasUnboundParam(hi))
            continue;
        bool blocked = false;
        for (Id q : block)
            if (sameTree(p, q)) { blocked = true; break; }
        if (blocked) continue;
        const Id e = simplifyTree(mul(sub(p, lo), sub(p, hi)));
        if (t[e].op == Op::Const || signClass(e) == 2) continue;
        bool dup = false;
        for (const Cond& c : conds)
            if (c.kind == 2 && sameTree(c.e, e)) { dup = true; break; }
        if (!dup) addCond(2, e);
    }
    // Round 940: trigonometric pole conditions (see above).
    auto addPosCond = [&](Id e) {
        if ((t[e].op == Op::Const && t[e].v > 0) ||
            signClass(e) == 2)
            return;
        for (const Cond& c : conds)
            if (c.kind == 2 && sameTree(c.e, e)) return;
        addCond(2, e);
    };
    std::vector<TrigPole> done;
    for (const TrigPole& tp : trigCand) {
        bool seen = false;
        for (const TrigPole& q : done)
            if (q.fam == tp.fam &&
                (sameTree(q.u, tp.u) ||
                 sameTree(simplifyTree(ng(q.u)), tp.u)))
                seen = true;
        if (seen) continue;
        done.push_back(tp);
        if (!hasUnboundParam(tp.u) && !hasUnboundParam(lo) &&
            !hasUnboundParam(hi))
            continue;
        bool blocked = false;
        for (const TrigPole& q : trigBlock)
            if (q.fam == tp.fam &&
                (sameTree(q.u, tp.u) ||
                 sameTree(simplifyTree(ng(q.u)), tp.u)))
                blocked = true;
        if (blocked) continue;
        std::vector<Id> c;
        if (!polyCoefExpr(tp.u, c) || c.size() != 2) continue;
        const Id uLo = simplifyTree(add(mul(c[1], lo), c[0]));
        const Id uHi = simplifyTree(add(mul(c[1], hi), c[0]));
        const Op fop = tp.fam == 0 ? Op::Cos : Op::Sin;
        addPosCond(simplifyTree(
            mul(mk(fop, uLo), mk(fop, uHi))));
        const Id d = simplifyTree(mul(c[1], sub(hi, lo)));
        const long double pi = std::acos(-1.0L);
        addPosCond(simplifyTree(
            sub(cst(pi * pi), mul(d, d))));
    }
    // Round 941: quadratic denominator pole conditions.
    {
        Id loE = lo, hiE = hi;
        long double loV = 0, hiV = 0;
        if (boundVal(lo, loV) && boundVal(hi, hiV)) {
            if (loV > hiV) std::swap(loE, hiE);
        } else {
            loE = simplifyTree(mk(Op::Min, lo, hi));
            hiE = simplifyTree(mk(Op::Max, lo, hi));
        }
        std::vector<Id> quadDone;
        for (const QuadPole& qp : quadCand) {
            bool seen = false;
            for (Id q : quadDone)
                if (sameTree(q, qp.q)) seen = true;
            if (seen) continue;
            quadDone.push_back(qp.q);
            if (!hasUnboundParam(qp.q) &&
                !hasUnboundParam(lo) && !hasUnboundParam(hi))
                continue;
            const Id disc = simplifyTree(
                sub(mul(qp.B, qp.B),
                    mul(mul(cst(4), qp.A), qp.C)));
            if (signClass(disc) == -2) continue;
            // Lean simplifyTree does not cancel a^2 - a^2;
            // normalise squares to products before the zero
            // checks below.
            std::function<Id(Id, int)> normSq =
                [&](Id i, int depth) -> Id {
                if (depth > 64 || i >= t.size()) return i;
                const Node nd = t[i];
                if (nd.op == Op::PowI && nd.n == 2) {
                    const Id u = normSq(nd.a, depth + 1);
                    return mul(u, u);
                }
                if (nd.op == Op::Add || nd.op == Op::Sub ||
                    nd.op == Op::Mul || nd.op == Op::Div ||
                    nd.op == Op::Pow)
                    return mk(nd.op, normSq(nd.a, depth + 1),
                              normSq(nd.b, depth + 1));
                if (nd.op == Op::Neg)
                    return ng(normSq(nd.a, depth + 1));
                return i;
            };
            auto isZeroExpr = [&](Id v) {
                return v != NIL &&
                       isC(simplifyTree(normSq(v, 0)), 0);
            };
            bool blocked = false;
            for (Id p : block) {
                if (isZeroExpr(substAt(qp.q, p))) blocked = true;
            }
            for (Id n : polyBlock) {
                if (blocked) break;
                if (sameTree(n, qp.q)) { blocked = true; break; }
                std::vector<Id> c;
                if (!polyCoefExpr(n, c)) continue;
                if (c.size() > 3) { blocked = true; break; }
                if (c.size() != 3) continue;
                // Resultant of the two quadratics: zero iff
                // they share a root (removable cancellation).
                const Id res = simplifyTree(sub(
                    mul(sub(mul(qp.A, c[0]), mul(qp.C, c[2])),
                        sub(mul(qp.A, c[0]), mul(qp.C, c[2]))),
                    mul(sub(mul(qp.A, c[1]), mul(qp.B, c[2])),
                        sub(mul(qp.B, c[0]), mul(qp.C, c[1])))));
                if (isZeroExpr(res)) blocked = true;
            }
            if (blocked) continue;
            const Id qLo = substAt(qp.q, loE);
            const Id qHi = substAt(qp.q, hiE);
            if (qLo == NIL || qHi == NIL || isC(qLo, 0) ||
                isC(qHi, 0))
                continue;
            const Id xv = simplifyTree(
                dv(ng(qp.B), mul(cst(2), qp.A)));
            const Id clamp = simplifyTree(
                mk(Op::Min, mk(Op::Max, xv, loE), hiE));
            const Id qCl = substAt(qp.q, clamp);
            if (qCl == NIL) continue;
            addPosCond(simplifyTree(mul(qLo, qHi)));
            addPosCond(simplifyTree(mul(qLo, qCl)));
        }
    }
}
inline bool Engine::definiteInteriorSuspect(Id f, Id lo, Id hi,
                                            double& cOut) {
    if (t[lo].hasX || t[hi].hasX || hasFreeYZ(f) ||
        hasUnboundParam(f) || hasUnboundParam(lo) ||
        hasUnboundParam(hi) || scanOp(f, Op::Int))
        return false;
    long double loV = 0, hiV = 0;
    if (!boundVal(lo, loV) || !boundVal(hi, hiV) ||
        std::isnan(loV) || std::isnan(hiV) || loV == hiV ||
        loV > hiV)
        return false;
    bool risk = false;
    std::vector<Id> st{f};
    std::unordered_map<Id, char> seen;
    while (!st.empty() && !risk) {
        const Id i = st.back();
        st.pop_back();
        if (i >= t.size() || !seen.emplace(i, 1).second) continue;
        const Node nd = t[i];
        switch (nd.op) {
            case Op::Div: case Op::Pow: case Op::Tan: case Op::Ln:
            case Op::Sqrt: case Op::Asin: case Op::Acos:
            case Op::Ei: case Op::Li: case Op::Ci: case Op::Dilog:
            case Op::Acosh: case Op::Atanh: case Op::Log1p:
            case Op::Hyp2F1: case Op::CDilog: case Op::AppellF1:
            case Op::SHyp2F1: case Op::CGammaInc: case Op::SCHyp2F1:
            case Op::SBessel: case Op::SHyp1F1: case Op::LambertW:
            case Op::LambertWm1:
                risk = true;
                break;
            case Op::PowI:
                if (nd.n < 0) risk = true;
                break;
            default:
                break;
        }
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
            nd.op == Op::Min || nd.op == Op::CGammaInc ||
            nd.op == Op::SCHyp2F1 || nd.op == Op::Hyp2F1 ||
            nd.op == Op::AppellF1 || nd.op == Op::Pw)
            st.push_back(nd.b);
        if (nd.op == Op::Pw) st.push_back(nd.c);
    }
    if (!risk) return false;
    // Round 968 (robustness sweep): an infinite bound used to
    // skip this check entirely, so int(1/(x-0.5)^2,0,inf)
    // returned -2 (antiderivative across the pole) and the
    // quadrature returned ~5.8e6. Scan geometrically growing
    // finite windows instead (width 1, 4, ..., 4^10 from the
    // finite end, or symmetric when both ends are infinite);
    // a pole beyond the last window, or masked on every scan
    // grid, keeps the old behaviour -- declared. The caller
    // splits at cOut; each half then decides at its endpoint.
    const double savedXv = xv;
    auto sample = [&](double x) {
        try {
            return evalAt(f, x);
        } catch (...) {
            xv = savedXv;
            return std::numeric_limits<double>::quiet_NaN();
        }
    };
    bool suspect = false;
    if (std::isfinite(loV) && std::isfinite(hiV)) {
        suspect = interiorSingularity(
            sample, static_cast<double>(loV),
            static_cast<double>(hiV), cOut);
        // Round 1172: a bounded narrow peak at a written centre
        // is not an interior pole (same bypass as the tape
        // quadrature, round 1164). Without it the definite
        // Lorentzian int(1e-12/((x-0.6)^2+1e-24),1,0,1) was
        // diverted to double quadrature, whose nodes near x=0.6
        // cannot resolve width 1e-12 (error 2e-6, growing to
        // -9% at width 1e-16), instead of the exact closed form.
        // A true pole at the centre stays suspect: it is
        // non-finite or grows past the bound in quadNarrowNear.
        if (suspect &&
            quadNarrowNear(f, 0, static_cast<double>(loV),
                           static_cast<double>(hiV),
                           static_cast<double>(hiV - loV) / 256.0,
                           cOut, sample))
            suspect = false;
    } else {
        for (double w = 1.0; w <= 1048576.0 && !suspect; w *= 4.0) {
            double A, B;
            if (std::isfinite(loV)) {
                A = static_cast<double>(loV); B = A + w;
            } else if (std::isfinite(hiV)) {
                B = static_cast<double>(hiV); A = B - w;
            } else {
                A = -w; B = w;
            }
            suspect = interiorSingularity(sample, A, B, cOut);
        }
    }
    xv = savedXv;
    return suspect;
}
// Round 1168: twin-lobe acceptance probe. A spurious closed form
// can match f at every grid point and at the written centre itself
// when the integrand dips to its baseline at the centre and peaks
// in two lobes beside it (sqrt(1+fx^2) for a narrow ridge: F = x
// was accepted, surfarea returned 1 for 2.99999...). Probe f
// against F' at geometric offsets around each written centre and
// reject only on the twin-lobe signature: |f| at an offset far
// above |f| at the centre with a large relative mismatch. A valid
// form matches at the lobes too; branch/cancellation forms keep
// their old acceptance (the signature needs both conditions).
// Other variables sit at their first written centre, so a bump
// centred in y is probed at its y centre, not in its tail.
inline bool Engine::centreLobeOk(Id f, Id F, int var, long double lo,
                                 long double hi, bool allowSignFlip) {
    if (!(hi > lo) || !std::isfinite(lo) || !std::isfinite(hi))
        return true;
    if (scanOp(f, Op::Int) || scanOp(F, Op::Int)) return true;
    const Id dF = diffWrt(F, var);
    const long double savedX = xvl, savedY = yv, savedZ = zv;
    long double coord[3] = {0.0L, 0.0L, 0.0L};
    for (int v = 0; v < 3; ++v) {
        if (v == var) continue;
        const auto cs = quadCentres(f, v, -1.0e4L, 1.0e4L);
        if (!cs.empty()) coord[v] = cs.front();
    }
    auto evalAt = [&](Id i, long double at, long double& out) -> bool {
        coord[var] = at;
        xvl = coord[0]; yv = coord[1]; zv = coord[2];
        try { out = evalL(i); } catch (const std::exception&) {
            return false;
        }
        return std::isfinite(out);
    };
    bool ok = true;
    for (long double ctr : quadCentres(f, var, lo, hi)) {
        long double fc;
        if (!evalAt(f, ctr, fc)) continue;
        const long double span = hi - lo;
        for (int k = 4; k < 52 && ok; ++k) {
            const long double d = std::ldexp(span, -k);
            for (int s = -1; s <= 1; s += 2) {
                const long double at = ctr + s * d;
                if (!(at > lo && at < hi)) continue;
                long double fv, dvv;
                if (!evalAt(f, at, fv)) continue;
                if (!(std::fabs(fv) > 16.0L * std::fabs(fc) &&
                      std::fabs(fv) > 1e-6L))
                    continue;
                // Round 1173: the lobe must be concentrated --
                // f falls back toward the baseline 16 offsets
                // out on the same side. A smooth f vanishing
                // at the centre (x^2*(3+4x^4)^(5/4) at 0)
                // grows polynomially instead, and its F tree
                // cancels catastrophically near the centre
                // (terms in 1/x^4), so the gross-mismatch test
                // below rejected three valid Timofeev forms.
                {
                    const long double far = ctr + s * 16.0L * d;
                    long double fvFar;
                    if (far > lo && far < hi &&
                        evalAt(f, far, fvFar) &&
                        !(std::fabs(fv) > 16.0L * std::fabs(fvFar)))
                        continue;
                }
                // Round 1173: a non-finite F' at one offset is
                // a pole/branch endpoint of the derivative
                // tree (asin(x)^2 at x=1), which the grid scan
                // excuses; the twin-lobe signature is a finite
                // F' near the baseline against a large f, so
                // skip instead of rejecting (133 Timofeev cases
                // unclosed from rounds 1164/1168, found 1173).
                if (!evalAt(dF, at, dvv)) continue;
                long double err = std::fabs(fv - dvv);
                // Round 1173: branch forms have F' = -f on part
                // of the window (x^2*(3+4x^4)^(5/4) for x<0);
                // the grid scan excuses the sign flip for an
                // indefinite integral, and so does this probe.
                // Definite bounds keep the strict sign.
                if (allowSignFlip)
                    err = std::min(err, std::fabs(fv + dvv));
                // Round 1173: gross mismatch only. The
                // twin-lobe signature is F' near the baseline
                // against a large lobe f (err ~ |fv|); a valid
                // form whose derivative tree cancels near a
                // singularity can miss by >1e-3 relative and
                // must keep the grid scan's acceptance.
                if (err > 0.5L * std::max(std::fabs(fv),
                                          std::fabs(dvv)))
                    ok = false;
            }
        }
        if (!ok) break;
    }
    xvl = savedX; yv = savedY; zv = savedZ;
    return ok;
}
inline Id Engine::partialIntegral(Id f, int var, Id lo, Id hi) {
    // Round 935: reversed bound limits swap and negate, as in
    // integral() -- the quadrature split needs lo < hi, and a
    // reversed divergent integral used to return ~0.
    {
        long double loV = 0, hiV = 0;
        if (!t[lo].hasX && !t[hi].hasX && boundVal(lo, loV) &&
            boundVal(hi, hiV) && std::isfinite(loV) &&
            std::isfinite(hiV) && loV > hiV)
            return ng(partialIntegral(f, var, hi, lo));
    }
    // Round 935: interior pole in the symbolic definite path
    // (see definiteInteriorSuspect); the Int node quadrature
    // splits there and decides. Only when f is free of the
    // other variables after the swap: a pole depending on an
    // outer variable keeps the old behaviour -- declared.
    if (symbolic && !scanOp(f, Op::Int)) {
        const Id fs = swapVarX(f, var);
        registerParamPoleConds(fs, swapVarX(lo, var),
                               swapVarX(hi, var));
        double cPole = 0;
        if (definiteInteriorSuspect(fs, swapVarX(lo, var),
                                    swapVarX(hi, var), cPole))
            return add(partialIntegral(f, var, lo, cst(cPole)),
                       partialIntegral(f, var, cst(cPole), hi));
    }
    // Round 932 (robustness sweep): factor out the factors free
    // of the integration variable first. sph of a Gaussian
    // reaches this stage as exp(-x^2)*x^2*|sin(z)| over
    // x in [0,inf): antiderParam treats other variables as
    // coefficients but did not close with the |sin(z)| factor,
    // so three nested improper quadratures took ~27 s for
    // pi^1.5. The split is exact (C constant wrt var); it is
    // accepted only when the reduced integral closes without
    // an Int node, otherwise the original path below runs
    // unchanged, so previously numeric scope is byte-identical.
    if (symbolic && !scanOp(f, Op::Int) && !scanOp(lo, Op::Int) &&
        !scanOp(hi, Op::Int)) {
        const Op vop = var == 0 ? Op::Var : var == 1 ? Op::VarY : Op::VarZ;
        std::vector<std::pair<Id, bool>> facs;
        int sign = 1;
        std::function<void(Id, bool, int)> flat =
            [&](Id i, bool inv, int depth) {
            if (depth > 64) { facs.emplace_back(i, inv); return; }
            const Node nd = t[i];
            if (nd.op == Op::Mul) {
                flat(nd.a, inv, depth + 1);
                flat(nd.b, inv, depth + 1);
            } else if (nd.op == Op::Div) {
                flat(nd.a, inv, depth + 1);
                flat(nd.b, !inv, depth + 1);
            } else if (nd.op == Op::Neg) {
                sign = -sign;
                flat(nd.a, inv, depth + 1);
            } else facs.emplace_back(i, inv);
        };
        flat(f, false, 0);
        std::vector<Id> cNum, cDen, gNum, gDen;
        for (const auto& [fac, inv] : facs) {
            // Round 935: a constant 1 factor (the numerator of
            // 1/(x-2)) is not a split factor -- counting it made
            // the recursion rebuild the same g and split forever
            // (pint(1/(x-2),1,0,1) segfaulted).
            if (t[fac].op == Op::Const && t[fac].v == 1.0L) continue;
            const bool freeOfVar = !hasFreeVar(fac, vop);
            (freeOfVar ? (inv ? cDen : cNum) : (inv ? gDen : gNum))
                .push_back(fac);
        }
        if ((!cNum.empty() || !cDen.empty()) &&
            (!gNum.empty() || !gDen.empty())) {
            auto build = [&](const std::vector<Id>& num,
                             const std::vector<Id>& den) {
                Id p = cst(1.0L);
                for (Id q : num) p = mul(p, q);
                for (Id q : den) p = dv(p, q);
                return p;
            };
            const Id C = build(cNum, cDen);
            const Id g = build(gNum, gDen);
            const Id inner = partialIntegral(g, var, lo, hi);
            if (!scanOp(inner, Op::Int))
                return simplifyTree(sign < 0 ? ng(mul(C, inner))
                                             : mul(C, inner));
        }
    }
    if (symbolic && !scanOp(f, Op::Int) && !scanOp(lo, Op::Int) &&
        !scanOp(hi, Op::Int)) {
        const Id fs = swapVarX(f, var);
        const Id los = swapVarX(lo, var), his = swapVarX(hi, var);
        const Id F = antiderParam(fs, 0);
        // Round 1168: reject a spurious form that misses twin
        // lobes beside a written centre (see centreLobeOk);
        // rejection falls through to the Int node quadrature.
        bool lobeOk = true;
        if (F != NIL && !hasFreeVar(lo, Op::Var) &&
            !hasFreeVar(lo, Op::VarY) && !hasFreeVar(lo, Op::VarZ) &&
            !hasFreeVar(hi, Op::Var) && !hasFreeVar(hi, Op::VarY) &&
            !hasFreeVar(hi, Op::VarZ)) {
            long double loV = 0, hiV = 0;
            if (boundVal(lo, loV) && boundVal(hi, hiV))
                lobeOk = centreLobeOk(fs, F, 0, loV, hiV);
        }
        if (F != NIL && lobeOk) {
            std::unordered_map<Id, Id> m1, m2;
            const Id Fhi = substX(F, his, m1);
            const Id Flo = substX(F, los, m2);
            if (Fhi != NIL && Flo != NIL) {
                Id result = simplifyTree(structZero(Flo) ? Fhi : sub(Fhi, Flo));
                std::unordered_map<Id, char> seen;
                if (!hasNonFiniteConst(result, seen) &&
                    !hasZeroBoundDenom(result, seen))
                    return simplifyTree(swapVarX(result, var));
            }
        }
    }
    return mk(Op::Int, f, lo, hi, -(var + 1));
}
// Heavy pass, item 2 part 2: numeric fallback into the parametric
// families. antider() refused g; try antiderParam() with
// paramForce so its families run on numeric coefficients too
// (measured: 10 of the 102 Timofeev pendings close this way).
// The result is accepted only after a derivative check: dF/dx
// must match g at >= 3 sample points where both are finite, and
// at every such point (tolerance 1e-7 relative, long double).
// That rejects branch-broken forms (e.g. a real form for the
// purely imaginary (-cos^2-5*sin^2)^(3/2)*cos, where g is never
// finite on the real line) and cancellation-ruined ones; on
// rejection the conditions registered along the way roll back
// and the caller falls back to quadrature. Domain/branch: the
// accepted F is verified only where g is real and finite at the
// sample points; its printed conditions carry the domain.
inline Id Engine::antiderParamFallback(Id g) {
    if (hasFreeYZ(g) || hasParam(g)) return NIL;
    const std::size_t condMark = conds.size();
    paramForce = true;
    const Id F = antiderParam(g, 0);
    paramForce = false;
    if (F == NIL || scanOp(F, Op::Int) || hasParam(F)) {
        conds.resize(condMark);
        return NIL;
    }
    const Id dF = diff(F);
    static const long double pts[] = {-3.7L, -2.3L, -1.4L, -0.83L,
                                      -0.37L, -0.11L, 0.13L, 0.41L,
                                      0.73L, 1.19L, 1.87L, 2.63L,
                                      3.91L};
    // Round 925: relative scale, no absolute 1.0 floor -- a
    // narrow peak is ~0 at every sample point and a floored
    // scale accepted forms matching only in the underflow
    // tail (10*exp(-(x-0.3713)^2/1e-6) integrated to -0).
    // The 1e-6*fmax term only absorbs a zero crossing among
    // the sample points; fmax is itself sampled, so it
    // cannot hide a peak the samples missed.
    std::vector<std::pair<long double, long double>> gatePts;
    long double fmax = 0.0L;
    for (long double x : pts) {
        evalLMemoBegin();  // round 943: shared-subtree memo, exact
        const long double fv = evalAtL(g, x);
        const long double dv = evalAtL(dF, x);
        evalLMemoEnd();
        if (!std::isfinite(fv) || !std::isfinite(dv)) continue;
        gatePts.emplace_back(fv, dv);
        fmax = std::max(fmax, std::fabs(fv));
    }
    int good = 0;
    for (const auto& [fv, dv] : gatePts) {
        const long double scale =
            std::max({std::fabs(fv), std::fabs(dv), 1e-6L * fmax});
        if (std::fabs(dv - fv) > 1e-7L * scale) {
            conds.resize(condMark);
            return NIL;
        }
        ++good;
    }
    if (good < 3) {
        conds.resize(condMark);
        return NIL;
    }
    return F;
}
inline Id Engine::integral(Id f, int n, Id lo, Id hi) {
    const bool dl = loDefault;
    loDefault = false;
    // Round 935: reversed bound limits swap and negate (n = 1):
    // the quadrature interior/endpoint splits need lo < hi, and
    // int(1/(x-0.5),1,0) returned 0 instead of diverging, the
    // reversed cusp -2.8227 for -2.8284. Exact identity; unbound
    // limits keep the written order.
    if (n == 1 && t[hi].op != Op::Var && !t[lo].hasX &&
        !t[hi].hasX) {
        long double loV = 0, hiV = 0;
        if (boundVal(lo, loV) && boundVal(hi, hiV) && loV > hiV)
            return ng(integral(f, 1, hi, lo));
    }
    // Round 939: parameter-dependent affine pole root outside
    // the interval, as an explicit condition (see
    // registerParamPoleConds).
    if (symbolic && t[hi].op != Op::Var)
        registerParamPoleConds(f, lo, hi);
    // Round 935/968: interior pole in the definite path (see
    // definiteInteriorSuspect, now including infinite bounds)
    // -- split there; each half decides at its endpoint
    // (endpointNear via quadrature, or a singular F(lo)/F(hi)
    // falling back to it). Not gated on `symbolic`: the plain
    // quadrature returned ~5.8e6 for int(1/(x-0.5)^2,0,inf).
    if (n == 1 && t[hi].op != Op::Var && !t[lo].hasX &&
        !t[hi].hasX && !hasFreeYZ(f) && !hasUnboundParam(f)) {
        long double loV = 0, hiV = 0;
        const bool haveBounds = boundVal(lo, loV) && boundVal(hi, hiV) &&
                                !std::isnan(loV) && !std::isnan(hiV);
        // Sampled pole order at a point: |f| ~ d^-p over
        // d = 1e-6..1e-12 in direction dir. p >= 0.99 is a
        // non-integrable pole; a cusp/log endpoint has p < 0.99
        // and keeps the exact symbolic path byte-identical
        // (exp(-x)/sqrt(x), log(x)*exp(-x) on [0,inf)).
        auto poleOrder = [&](double at, double dir) {
            const double savedXv = xv;
            auto sample = [&](double d) {
                try { return evalAt(f, at + dir * d); }
                catch (...) {
                    xv = savedXv;
                    return std::numeric_limits<double>::quiet_NaN();
                }
            };
            const double a1 = std::fabs(sample(1e-6));
            const double a2 = std::fabs(sample(1e-12));
            xv = savedXv;
            if (!(a1 > 0) || !std::isfinite(a1) || !std::isfinite(a2))
                return 0.0;
            return std::log(a2 / a1) / std::log(1e6);
        };
        if (haveBounds && std::isfinite(loV) && std::isfinite(hiV) &&
            loV < hiV &&
            (poleOrder(static_cast<double>(loV), 1.0) >= 0.99 ||
             poleOrder(static_cast<double>(hiV), -1.0) >= 0.99))
            return integ(f, n, lo, hi);  // endpointNear decides
        double cPole = 0;
        if (definiteInteriorSuspect(f, lo, hi, cPole)) {
            // Finite bounds keep the round-935 quadrature route:
            // its interior split forces the singular endpoint on
            // both halves (forceSing), which an integral-level
            // split at a zoom-located c slightly off the pole
            // loses (1/(x^2-2) on [0,2] returned a number).
            if (haveBounds && std::isfinite(loV) && std::isfinite(hiV))
                return integ(f, n, lo, hi);
            const double pL = poleOrder(cPole, -1.0);
            const double pR = poleOrder(cPole, 1.0);
            if (pL >= 0.99 || pR >= 0.99) {
                static thread_local int splitDepth = 0;
                if (splitDepth >= 16)
                    throw std::runtime_error(
                        "int: interior singularity unresolved");
                ++splitDepth;
                Id r;
                try {
                    r = add(integral(f, 1, lo, cst(cPole)),
                            integral(f, 1, cst(cPole), hi));
                } catch (...) {
                    --splitDepth;
                    throw;
                }
                --splitDepth;
                return r;
            }
            // Integrable cusp: finite bounds keep the round-935
            // quadrature split; infinite bounds keep the old
            // symbolic path (exact for exp(-x)/sqrt(|x-0.5|)).
            if (haveBounds && std::isfinite(loV) && std::isfinite(hiV))
                return integ(f, n, lo, hi);
        }
        // Round 968: pole-like finite endpoint with an infinite
        // other end -- int(1/(x-0.5)^2,0.5,inf) returned
        // 1.45e16. Split one unit in: the finite half decides
        // at the endpoint, the rest is smooth.
        if (haveBounds &&
            ((std::isfinite(loV) &&
              hiV == std::numeric_limits<long double>::infinity()) ||
             (std::isfinite(hiV) &&
              loV == -std::numeric_limits<long double>::infinity()))) {
            const bool loFinite = std::isfinite(loV);
            const double end = static_cast<double>(loFinite ? loV : hiV);
            const double dir = loFinite ? 1.0 : -1.0;
            if (poleOrder(end, dir) >= 0.99) {
                const Id mid = cst(end + dir);
                return add(integral(f, 1, lo, mid),
                           integral(f, 1, mid, hi));
            }
        }
    }
    // Round 517 (speed item 4): 0/x guard for the 2F1 families,
    // done centrally instead of as a 0/x term in each family's
    // antiderivative (rounds 376/468/490 style).  Under the default
    // lower limit, if the integrand is non-finite at lo and F
    // contains a special-kernel node (Hyp2F1/AppellF1/SHyp2F1/
    // SCHyp2F1/CGammaInc), F(lo) is singular for the pole families
    // (z = e^{i*0} = 1 and kin) and evaluating it only burns kernel
    // time for a value the singular path discards -- keep the raw
    // antiderivative without evaluating F(lo) at all.  This is
    // exactly what a 0/x term would force (F(lo) = NaN), without
    // polluting the printed form.  Domain/branch: unchanged; the
    // raw F is the same antiderivative the singular path kept.
    auto hasKernelNode = [&](Id root) {
        std::vector<Id> st{root};
        std::unordered_map<Id, char> seen;
        while (!st.empty()) {
            const Id i = st.back(); st.pop_back();
            if (i >= t.size() || !seen.emplace(i, 1).second) continue;
            const Node nd = t[i];
            if (nd.op == Op::Hyp2F1 || nd.op == Op::AppellF1 ||
                nd.op == Op::SHyp2F1 || nd.op == Op::SCHyp2F1 ||
                nd.op == Op::CGammaInc)
                return true;
            if (nd.op == Op::Const || nd.op == Op::Var ||
                nd.op == Op::VarY || nd.op == Op::VarYp ||
                nd.op == Op::VarZ || nd.op == Op::VarU ||
                nd.op == Op::Param)
                continue;
            st.push_back(nd.a);
            if (nd.op == Op::Add || nd.op == Op::Sub ||
                nd.op == Op::Mul || nd.op == Op::Div ||
                nd.op == Op::Pow || nd.op == Op::Hypot ||
                nd.op == Op::Atan2 || nd.op == Op::Max ||
                nd.op == Op::Min || nd.op == Op::CGammaInc ||
                nd.op == Op::SCHyp2F1 || nd.op == Op::Hyp2F1 ||
                nd.op == Op::AppellF1)
                st.push_back(nd.b);
            if (nd.op == Op::Int || nd.op == Op::Pw) {
                st.push_back(nd.b);
                st.push_back(nd.c);
            }
        }
        return false;
    };
    if (n == 1 && t[f].op == Op::Pw && !t[lo].hasX && !t[hi].hasX &&
        t[hi].op != Op::Var) {
        // Definite piecewise (scope (e)): split at the clamped
        // threshold c = max(lo, min(t, hi)), exact for lo <= hi
        // (provable by sign or bound values; otherwise the
        // antiderivative path below decides). This keeps a
        // symbolic threshold symbolic instead of an Int node:
        // int(piecewise(x,a,2*x),1,0,2) splits at max(0,min(a,2)).
        const int sc = signClass(sub(hi, lo));
        const bool ordered = sc == 0 || sc == 1 || sc == 2 ||
            (!hasFreeYZ(lo) && !hasUnboundParam(lo) && !hasFreeYZ(hi) &&
             !hasUnboundParam(hi) && evalL(lo) <= evalL(hi));
        if (ordered) {
            const Id c = mk(Op::Max, lo, mk(Op::Min, t[f].b, hi));
            return add(integral(t[f].a, 1, lo, c),
                       integral(t[f].c, 1, c, hi));
        }
    }
    // Symbolic parameters (part 3): antider() would read a Param's
    // Node::v (= 0) as a numeric coefficient and silently close to a
    // wrong form, so a parameter in the integrand or the limits
    // goes through antiderParam() instead, with F(lo)/F(hi)
    // substituted symbolically (int(x,1,a,b) = b^2/2-a^2/2). Outside
    // its lean scope, or when a bound value breaks a rule condition
    // (zero x-free denominator), fall back to quadrature (exact
    // value when bound; the Int node prints symbolically when not).
    if (symbolic && (hasParam(f) || hasParam(lo) || hasParam(hi)) &&
        !t[lo].hasX && (t[hi].op == Op::Var || !t[hi].hasX)) {
        Id g = f;
        bool ok = true;
        const std::size_t condMark = conds.size();
        for (int j = 0; j < n; ++j) {
            const Id F = antiderParam(g, 0);
            if (F == NIL) { ok = false; break; }
            if (dl && t[hi].op == Op::Var && hasKernelNode(F) &&
                !hasUnboundParam(g) && !hasUnboundParam(lo) &&
                !hasFreeYZ(g) && !scanOp(g, Op::Int) &&
                !std::isfinite(evalAtL(g, evalL(lo)))) {
                g = F;  // 0/x guard, round 517: keep raw F
                continue;
            }
            std::unordered_map<Id, Id> memo;
            const Id Flo = substX(F, lo, memo);
            if (Flo == NIL) {
                // Undecidable selection at the default lower
                // limit (piecewise threshold symbolic): the plain
                // antiderivative is the indefinite answer.
                if (dl && t[hi].op == Op::Var) { g = F; continue; }
                ok = false;
                break;
            }
            std::unordered_map<Id, char> seen;
            if (hasNonFiniteConst(Flo, seen) || boundNonFinite(Flo)) {
                if (dl && t[hi].op == Op::Var) { g = F; continue; }
                ok = false;
                break;
            }
            g = simplifyTree(structZero(Flo) ? F : sub(F, Flo));
            {
                std::unordered_map<Id, char> seen2;
                if (hasNonFiniteConst(g, seen2)) {
                    // F(lo) folded to inf/NaN only in simplifyTree
                    // (ln|ln(0/a)+1|): same singular-lo handling.
                    if (dl && t[hi].op == Op::Var) { g = F; continue; }
                    ok = false;
                    break;
                }
            }
        }
        if (ok) {
            Id result = g;
            if (t[hi].op != Op::Var) {
                std::unordered_map<Id, Id> memo;
                result = substX(g, hi, memo);
                if (result != NIL) result = simplifyTree(result);
                std::unordered_map<Id, char> seen;
                if (result == NIL || hasNonFiniteConst(result, seen) ||
                    boundNonFinite(result)) ok = false;
            }
            if (ok) {
                result = leanTree(result);  // round 557
                std::unordered_map<Id, char> seen;
                if (!hasZeroBoundDenom(result, seen)) return result;
            }
        }
        conds.resize(condMark);  // fallback: no condition was used
        return integ(f, n, lo, hi);
    }
    if (symbolic && !hasParam(f) && !hasParam(lo) && !hasParam(hi) &&
        !t[lo].hasX && (t[hi].op == Op::Var || !t[hi].hasX)) {
        const std::size_t condMark = conds.size();
        // Round 925 (robustness sweep): dense derivative scan
        // before accepting a numeric closed form.  Sampled
        // gates inside the families use a handful of fixed
        // points; a narrow peak (10*exp(-(x-0.3713)^2/1e-6),
        // also on a background, 1 + that peak) is invisible
        // there and spurious forms matched only in the
        // underflow tail, integrating to -0 / 1 instead of
        // 0.0177 / 1.0177.  Scan f against F' on a 4096-point
        // grid over the definite interval (or [-8,8] /
        // a 16-wide window at a finite end for indefinite /
        // infinite limits; a peak narrower than the grid or
        // outside the window can still hide -- declared).
        // Relative scale with a 1e-6*fmax floor for zero
        // crossings.  Rejection falls back to quadrature /
        // the Int node, never to a wrong closed form.
        auto scanOk = [&](Id F) -> bool {
            if (n != 1 || hasFreeYZ(f) || scanOp(f, Op::Int) ||
                scanOp(F, Op::Int))
                return true;
            long double x0 = -8.0L, x1 = 8.0L;
            const long double loV = evalAtL(lo, 0.0L);
            if (t[hi].op != Op::Var) {
                const long double hiV = evalAtL(hi, 0.0L);
                if (std::isfinite(loV) && std::isfinite(hiV)) {
                    x0 = std::min(loV, hiV);
                    x1 = std::max(loV, hiV);
                } else if (std::isfinite(loV)) {
                    x0 = loV; x1 = loV + 16.0L;
                } else if (std::isfinite(hiV)) {
                    x0 = hiV - 16.0L; x1 = hiV;
                }
            }
            if (!(x1 > x0)) return true;
            const Id dF = diff(F);
            // Round 1164: the grid cannot see a peak narrower
            // than its spacing, and a spurious form can match
            // only in the flat tail (Gaussian width 1e-10 at
            // x=0.6: the erf coefficient came out e^2 too large
            // and the definite integral returned 1.31e-9 for
            // 1.77e-10). Probe f against F' at the written
            // centres themselves, where the peak actually is;
            // rejection falls back to quadrature, whose
            // geometric breakpoints now resolve the peak.
            for (long double ctr : quadCentres(f, 0, x0, x1)) {
                long double fv, dvv;
                try {
                    fv = evalAtL(f, ctr);
                    if (!std::isfinite(fv)) continue;
                    dvv = evalAtL(dF, ctr);
                } catch (const std::exception&) { continue; }
                // Round 1173: non-finite F' at the centre is a
                // pole/branch endpoint of the derivative tree,
                // excused by the grid scan; the narrow-peak
                // signature is a finite F' in the flat tail
                // against a large f. Skip, do not reject.
                if (!std::isfinite(dvv)) continue;
                long double err = std::fabs(fv - dvv);
                if (t[hi].op == Op::Var)
                    err = std::min(err, std::fabs(fv + dvv));
                // Round 1173: the centre probe had no scale
                // floor, so a centre where f crosses zero
                // (2.5 for (2x-5)/(3x^2+2)) rejected the valid
                // form on cancellation noise in the
                // unsimplified derivative tree: err ~1e-16
                // against a purely relative tolerance ~1e-22.
                // That silently unclosed 133 Timofeev cases
                // from round 1164 on (found by the round-1172
                // remeasurement: 572/705, grade A 519). Mirror
                // the grid scan's floor with a local scale:
                // |f| at ctr+-span/64 and ctr+-span/8. At a
                // narrow peak fv itself dominates the scale,
                // so a spurious tail-only form still fails.
                long double neighMax = 0.0L;
                const long double span = x1 - x0;
                for (long double d :
                     {span / 64.0L, span / 8.0L, span / 3.0L}) {
                    for (long double at : {ctr - d, ctr + d}) {
                        if (!(at > x0 && at < x1)) continue;
                        try {
                            const long double v = evalAtL(f, at);
                            if (std::isfinite(v))
                                neighMax = std::max(neighMax,
                                                    std::fabs(v));
                        } catch (const std::exception&) {}
                    }
                }
                // Reject only on the narrow-peak signature: f
                // concentrated at the centre against its
                // neighbourhood (the grid cannot see it) with
                // a strict mismatch, or a gross mismatch where
                // f is not negligible locally. A generic
                // mismatch at a smooth centre is the grid
                // scan's business, with its excuses; valid
                // forms with derivative-tree cancellation
                // (x^2*(3+4x^4)^(5/4) at 0) keep acceptance.
                const long double mag =
                    std::max(std::fabs(fv), std::fabs(dvv));
                const bool concentrated =
                    std::fabs(fv) > 16.0L * neighMax;
                if (concentrated && err > 1e-6L * mag)
                    return false;
                if (std::fabs(fv) > 1e-6L * neighMax &&
                    err > 0.5L * mag)
                    return false;
            }
            // Round 1168: twin lobes beside the centre, where f
            // dips to baseline at the centre itself (see
            // centreLobeOk).
            if (!centreLobeOk(f, F, 0, x0, x1, t[hi].op == Op::Var))
                return false;
            constexpr int NG = 4096;
            // Round 942: the round-925 scan rejected 23 valid
            // Timofeev forms (705 -> 682 numeric).  Diagnosis on
            // the 23: most are branch forms whose derivative is
            // -f on part of [-8,8] (sqrt(1+sin(2x)) and kin: the
            // missing abs/sign is the standard CAS branch form,
            // valid on an interval around the anchor); a few
            // disagree only in a small cluster next to a pole,
            // where evaluating the unsimplified derivative tree
            // cancels catastrophically (x^3/(x-1)^12 near x=1);
            // the rest miss the 1e-7 tolerance by a factor ~3
            // through the same cancellation.  For an INDEFINITE
            // integral a point therefore also passes when F'
            // matches -f (branch sign), and a small number of
            // bad points is excused when each sits within 16
            // grid steps of a non-finite sample or of a sample
            // at least 32x larger (growth toward a pole).  A
            // spurious narrow-peak form still fails: at the
            // peak F' is ~0 against a large f, the peak sample
            // has no 32x-larger neighbour and no non-finite
            // neighbour, so it is never excused.  Definite
            // integrals keep the strict sign test (a sign flip
            // inside the interval would corrupt F(hi)-F(lo);
            // round 925 quadrature there is correct), only the
            // tolerance relaxes 1e-7 -> 1e-6.
            const bool indef = (t[hi].op == Op::Var);
            struct ScanPt {
                bool proven = false;  // double filter proved pass
                bool exact = false;   // LD values below are exact
                bool skipped = false;
                double fvd = 0, dvd = 0, ef = 0, ed = 0;
                long double fv = 0, dvv = 0;
            };
            std::vector<ScanPt> grid(NG + 1);
            std::vector<long double> fall(NG + 1, 0.0L);
            // Round 944: compiled batch program for f/F' with
            // structural deduplication, plus a double filter
            // with propagated error bounds (see compileScanProg
            // / runScanProgD in engine.hpp; Cat's route (a),
            // 25/12 -- batch/filter without loosening the scan).
            // LD values are bit-identical to the evalL path;
            // grid, tolerance and excuse logic are unchanged.
            // Compilation refusal (Op::Int inside, size cap)
            // keeps the round-943 memo path; kernel ops keep
            // the compiled LD program without the double filter.
            ScanProg prog;
            const bool useProg = compileScanProg(f, dF, prog);
            const bool useFilter =
                useProg && !scanProgHasKernel(prog);
            std::vector<long double> regs;
            std::vector<double> regsD, ebD;
            const long double savedXvl = xvl;
            auto gridX = [&](int i2) {
                return x0 + (x1 - x0) * i2 / NG;
            };
            auto exactEval = [&](int i2) {
                ScanPt& pt = grid[static_cast<std::size_t>(i2)];
                if (pt.exact) return;
                const long double x = gridX(i2);
                long double fv, dvv;
                if (useProg) {
                    xvl = x;  // side-table ops read xvl via evalL
                    runScanProg(prog, x, regs);
                    fv = regs[static_cast<std::size_t>(prog.rootF)];
                    dvv = regs[static_cast<std::size_t>(prog.rootD)];
                } else {
                    // Round 943: per-point shared-subtree memo
                    // for f and F' (exact, bit-identical values).
                    evalLMemoBegin();
                    fv = evalAtL(f, x);
                    dvv = std::isfinite(fv) ? evalAtL(dF, x) : 0.0L;
                    evalLMemoEnd();
                }
                pt.exact = true;
                pt.fv = fv;
                pt.dvv = dvv;
                pt.skipped = !std::isfinite(fv) || !std::isfinite(dvv);
                if (!pt.skipped) fall[static_cast<std::size_t>(i2)] = fv;
            };
            // Round 945: an Appell F1 filter evaluation is
            // itself a quadrature, so when the bound proves
            // few points the filter can cost more than it
            // saves (measured: two Timofeev cases slower with
            // the filter than without).  If over 15% of the
            // first 512 points exact-evaluated, abandon the
            // filter for the remaining points; proven points
            // stay proven and the decision logic is unchanged
            // (only where each point's values come from).
            // Round 946: the same check repeats per 512-point
            // block at the break-even end -- a block that
            // exact-evaluates over 85% of its points proves
            // too few to pay for the double quadratures, so
            // abandon from there (the first-block rule above
            // is unchanged; this catches cases whose early
            // points prove well and later ones collapse into
            // cancellation, e.g. 418 proven / 3677 exact).
            bool filterOn = useFilter;
            bool hasAppell = false;
            for (const ScanIns& in2 : prog.ins)
                if (in2.op == Op::AppellF1) hasAppell = true;
            int nExactEarly = 0;
            int nExactBlock = 0;
            int nEval = 0;
            auto evalPoint = [&](int i2) {
                ScanPt& pt = grid[static_cast<std::size_t>(i2)];
                ++nEval;
                if (!filterOn) { exactEval(i2); }
                else {
                runScanProgD(prog, gridX(i2), regsD, ebD);
                pt.fvd = regsD[static_cast<std::size_t>(prog.rootF)];
                pt.dvd = regsD[static_cast<std::size_t>(prog.rootD)];
                pt.ef = ebD[static_cast<std::size_t>(prog.rootF)];
                pt.ed = ebD[static_cast<std::size_t>(prog.rootD)];
                double errD = std::fabs(pt.fvd - pt.dvd);
                if (indef)
                    errD = std::min(errD, std::fabs(pt.fvd + pt.dvd));
                const double scaleLB = std::max(
                    std::fabs(pt.fvd) - pt.ef,
                    std::fabs(pt.dvd) - pt.ed);
                // Proven pass: err_LD <= errD + ef + ed (bounds)
                // and scale_LD >= scaleLB, so the LD test passes.
                // Anything else is exact-evaluated and decided by
                // the unchanged logic below.
                pt.proven = std::isfinite(pt.fvd) &&
                            std::isfinite(pt.dvd) &&
                            std::isfinite(pt.ef) &&
                            std::isfinite(pt.ed) && scaleLB > 0.0 &&
                            errD + pt.ef + pt.ed <= 1e-6 * scaleLB;
                if (!pt.proven) exactEval(i2);
                }
                if (hasAppell) {
                    if (pt.exact) { ++nExactEarly; ++nExactBlock; }
                    if (nEval % 512 == 0) {
                        if ((nEval == 512 && nExactEarly > 76) ||
                            nExactBlock > 435)
                            filterOn = false;
                        nExactBlock = 0;
                    }
                }
            };
            // Round 948: staged acceptance scan (Cat, 25/12:
            // "test it in stages, reversible if it causes
            // trouble").  The dense scan's cost is F' at 4095
            // points (kernels / exact fallbacks); f itself is
            // usually elementary.  Stage 1 samples f alone on
            // the full grid (the f-only instruction prefix of
            // the compiled program, double with error bound
            // when possible).  Stage 2 evaluates f/F' with the
            // unchanged filter/exact logic only on a coarse
            // subset (every 16th point) plus every interval
            // where dense f surprises: a non-finite sample, an
            // uncertain (large error bound) sample, or a
            // deviation from cubic interpolation of the coarse
            // f samples above 1e-3 of the interval scale.
            // A narrow peak, kink, pole approach or fast
            // oscillation in f therefore forces the full dense
            // evaluation of its interval, and the tolerance /
            // excuse / rejection logic below is untouched for
            // every evaluated point.  Declared residual risk:
            // a narrow F'-only divergence (branch flip narrower
            // than the coarse spacing) with f smooth at cubic
            // scale between coarse points can hide -- the dense
            // scan could also miss features narrower than its
            // own grid.  CALC_SCAN_DENSE=1 forces the dense
            // scan (reversibility / A-B); CALC_SCAN_STRIDE
            // overrides the coarse stride.  Staging is off
            // when compilation was refused or f itself carries
            // an expensive kernel (2F1/Appell/side-table), so
            // dense f never costs what F' would.
            int stride = 16;
            if (const char* se = std::getenv("CALC_SCAN_STRIDE")) {
                const int v = std::atoi(se);
                if (v >= 1 && v <= 64) stride = v;
            }
            bool staged = useProg && stride > 1 &&
                          !envFlagOn("CALC_SCAN_DENSE");
            bool fKernel = false;
            if (staged) {
                for (std::size_t pc = 0; pc < prog.fIns; ++pc) {
                    switch (prog.ins[pc].op) {
                        case Op::Hyp2F1: case Op::AppellF1:
                        case Op::SHyp2F1: case Op::SBessel:
                        case Op::SHyp1F1: case Op::SCHyp2F1:
                        case Op::CDilog: case Op::CGammaInc:
                            staged = false; break;
                        case Op::Erfi: case Op::Ei:
                        case Op::LambertW: case Op::LambertWm1:
                        case Op::Li: case Op::Si: case Op::Ci:
                        case Op::Dilog: case Op::Clausen:
                        case Op::FresnelC: case Op::FresnelS:
                            fKernel = true; break;
                        default: break;
                    }
                }
            }
            std::vector<char> need(static_cast<std::size_t>(NG) + 1, 1);
            int nStaged = 0, nSusp = 0;
            if (staged) {
                std::vector<long double> denseF(
                    static_cast<std::size_t>(NG) + 1, 0.0L);
                std::vector<double> denseEf(
                    static_cast<std::size_t>(NG) + 1, 0.0);
                for (int i2 = 0; i2 <= NG; ++i2) {
                    if (fKernel) {
                        xvl = gridX(i2);
                        runScanProg(prog, gridX(i2), regs, prog.fIns);
                        denseF[static_cast<std::size_t>(i2)] =
                            regs[static_cast<std::size_t>(prog.rootF)];
                    } else {
                        runScanProgD(prog, gridX(i2), regsD, ebD,
                                     prog.fIns);
                        denseF[static_cast<std::size_t>(i2)] =
                            regsD[static_cast<std::size_t>(prog.rootF)];
                        denseEf[static_cast<std::size_t>(i2)] =
                            ebD[static_cast<std::size_t>(prog.rootF)];
                    }
                }
                for (int i2 = 1; i2 < NG; ++i2)
                    need[static_cast<std::size_t>(i2)] =
                        (i2 % stride == 0) ? 1 : 0;
                for (int a2 = 0; a2 < NG; a2 += stride) {
                    const int b2 = std::min(NG, a2 + stride);
                    long double localScale = 0.0L;
                    bool susp = false;
                    for (int i2 = a2; i2 <= b2; ++i2) {
                        const long double fv =
                            denseF[static_cast<std::size_t>(i2)];
                        if (!std::isfinite(fv)) susp = true;
                        else localScale = std::max(
                            localScale, std::fabs(fv));
                    }
                    if (!susp) {
                        // Cubic (edge: quadratic) interpolation
                        // nodes around [a2,b2] on the coarse grid.
                        int nodes[4];
                        int nNodes = 0;
                        if (a2 - stride >= 0)
                            nodes[nNodes++] = a2 - stride;
                        nodes[nNodes++] = a2;
                        nodes[nNodes++] = b2;
                        if (b2 + stride <= NG)
                            nodes[nNodes++] = b2 + stride;
                        for (int i2 = a2 + 1; i2 < b2 && !susp;
                             ++i2) {
                            long double pred = 0.0L;
                            for (int j = 0; j < nNodes; ++j) {
                                long double w = 1.0L;
                                for (int k = 0; k < nNodes; ++k)
                                    if (k != j)
                                        w *= static_cast<long double>(
                                                 i2 - nodes[k]) /
                                             static_cast<long double>(
                                                 nodes[j] - nodes[k]);
                                pred += w * denseF[static_cast<
                                    std::size_t>(nodes[j])];
                            }
                            const double ef =
                                denseEf[static_cast<std::size_t>(i2)];
                            const long double dev = std::fabs(
                                denseF[static_cast<std::size_t>(i2)] -
                                pred);
                            if (!std::isfinite(pred) ||
                                dev > 1e-3L * localScale +
                                          4.0L * static_cast<long double>(ef) ||
                                static_cast<long double>(ef) >
                                    1e-4L * localScale)
                                susp = true;
                        }
                    }
                    if (susp) {
                        ++nSusp;
                        for (int i2 = std::max(1, a2);
                             i2 < std::min(NG, b2 + 1); ++i2)
                            need[static_cast<std::size_t>(i2)] = 1;
                    }
                }
                for (int i2 = 1; i2 < NG; ++i2) {
                    if (need[static_cast<std::size_t>(i2)]) continue;
                    ScanPt& pt = grid[static_cast<std::size_t>(i2)];
                    // Accepted by staging: f value (with bound)
                    // feeds the fmax bracket exactly like a
                    // filter-proven point; F' was not evaluated.
                    pt.proven = true;
                    pt.fvd = static_cast<double>(
                        denseF[static_cast<std::size_t>(i2)]);
                    pt.ef = denseEf[static_cast<std::size_t>(i2)];
                    pt.dvd = pt.fvd;
                    pt.ed = pt.ef;
                    ++nStaged;
                }
            }
            for (int i2 = 1; i2 < NG; ++i2)
                if (need[static_cast<std::size_t>(i2)])
                    evalPoint(i2);
            int nPts = 0;
            for (int i2 = 1; i2 < NG; ++i2) {
                const ScanPt& pt = grid[static_cast<std::size_t>(i2)];
                if (pt.proven && !pt.exact) ++nPts;
                else if (pt.exact && !pt.skipped) ++nPts;
            }
            if (envFlagOn("CALC_SCAN_DEBUG")) {
                int nProv = 0, nExact = 0;
                for (int i2 = 1; i2 < NG; ++i2) {
                    const ScanPt& pt = grid[static_cast<std::size_t>(i2)];
                    if (pt.proven && !pt.exact) ++nProv;
                    if (pt.exact) ++nExact;
                }
                std::fprintf(stderr,
                    "scan944 ins=%zu filter=%d proven=%d exact=%d staged=%d susp=%d ops:",
                    prog.ins.size(), (int)useFilter, nProv, nExact,
                    nStaged, nSusp);
                {
                    int hist[256] = {};
                    for (const ScanIns& in2 : prog.ins)
                        ++hist[static_cast<int>(in2.op)];
                    for (int oi = 0; oi < 256; ++oi)
                        if (hist[oi] && oi >= 40)
                            std::fprintf(stderr, " %d:%d", oi, hist[oi]);
                    std::fprintf(stderr, "\n");
                }
            }
            if (nPts < 64) { xvl = savedXvl; return true; }
            // fmax bracket: exact points contribute exactly,
            // proven points within their error bound.  A point
            // whose pass/fail depends on fmax inside the bracket
            // forces exact resolution of the candidates.
            auto fmaxBracket = [&]() {
                long double lo = 0.0L, hi = 0.0L;
                for (int i2 = 1; i2 < NG; ++i2) {
                    const ScanPt& pt =
                        grid[static_cast<std::size_t>(i2)];
                    if (pt.exact) {
                        if (!pt.skipped) {
                            lo = std::max(lo, std::fabs(pt.fv));
                            hi = std::max(hi, std::fabs(pt.fv));
                        }
                    } else if (pt.proven) {
                        lo = std::max(lo, static_cast<long double>(
                            std::max(0.0, std::fabs(pt.fvd) - pt.ef)));
                        hi = std::max(hi, static_cast<long double>(
                            std::fabs(pt.fvd) + pt.ef));
                    }
                }
                return std::pair<long double, long double>(lo, hi);
            };
            auto ptErr = [&](const ScanPt& pt) {
                long double err = std::fabs(pt.fv - pt.dvv);
                if (indef)
                    err = std::min(err, std::fabs(pt.fv + pt.dvv));
                return err;
            };
            auto ptScale = [&](const ScanPt& pt, long double fm) {
                return std::max({std::fabs(pt.fv), std::fabs(pt.dvv),
                                 1e-6L * fm});
            };
            {
                auto [fmLo, fmHi] = fmaxBracket();
                bool ambiguous = false;
                for (int i2 = 1; i2 < NG && !ambiguous; ++i2) {
                    const ScanPt& pt =
                        grid[static_cast<std::size_t>(i2)];
                    if (!pt.exact || pt.skipped) continue;
                    const long double err = ptErr(pt);
                    if (err > 1e-6L * ptScale(pt, fmLo) &&
                        err <= 1e-6L * ptScale(pt, fmHi))
                        ambiguous = true;
                }
                if (ambiguous) {
                    // Exact-evaluate every proven candidate that
                    // could hold the maximum, until the bracket
                    // closes (remaining proven UB <= exact max).
                    for (;;) {
                        auto [lo, hi] = fmaxBracket();
                        bool progressed = false;
                        for (int i2 = 1; i2 < NG; ++i2) {
                            ScanPt& pt =
                                grid[static_cast<std::size_t>(i2)];
                            if (pt.proven && !pt.exact &&
                                static_cast<long double>(
                                    std::fabs(pt.fvd) + pt.ef) > lo) {
                                exactEval(i2);
                                progressed = true;
                            }
                        }
                        if (!progressed) break;
                    }
                }
            }
            const auto [fmLo, fmHi] = fmaxBracket();
            (void)fmHi;  // bracket closed or decision independent
            int excused = 0;
            for (int i2 = 1; i2 < NG; ++i2) {
                const ScanPt& pt = grid[static_cast<std::size_t>(i2)];
                if (!pt.exact || pt.skipped) continue;
                if (ptErr(pt) <= 1e-6L * ptScale(pt, fmLo)) continue;
                if (!indef || pt.fv == 0.0L || ++excused > 256) {
                    xvl = savedXvl;
                    return false;
                }
                const int a2 = std::max(1, i2 - 16);
                const int b2 = std::min(NG - 1, i2 + 16);
                for (int k = a2; k <= b2; ++k) exactEval(k);
                bool poleNear = false;
                for (int k = a2; k <= b2 && !poleNear; ++k) {
                    const ScanPt& nb =
                        grid[static_cast<std::size_t>(k)];
                    if (nb.skipped ||
                        std::fabs(fall[static_cast<std::size_t>(k)]) >=
                            32.0L * std::fabs(pt.fv))
                        poleNear = true;
                }
                if (!poleNear) { xvl = savedXvl; return false; }
            }
            xvl = savedXvl;
            return true;
        };
        if (kPrecise) {  // precise mode: F(hi) - F(lo) in long double
            const long double a = t[lo].v;
            Id g = f;
            bool ok = true;
            for (int j = 0; j < n; ++j) {
                Id F = antider(g, 0);
                // Item 2 parts 1-2: families that only exist on
                // the parametric side (ln(L)/M dilog first, now
                // all of them) via the verified fallback.
                if (F == NIL) F = antiderParamFallback(g);
                if (F == NIL) { ok = false; break; }
                if (j == 0 && !scanOk(F)) { ok = false; break; }
                if (dl && t[hi].op == Op::Var && hasKernelNode(F) &&
                    !scanOp(g, Op::Int) &&
                    !std::isfinite(evalAtL(g, a))) {
                    g = F;  // 0/x guard, round 517: keep raw F
                    continue;
                }
                const long double Fa = evalAtL(F, a);
                // Round 366: a pole at lo can give a huge finite Fa
                // instead of inf when a partial-fraction root lands
                // 1 ulp off the pole (e.g. u=1 for 1/(1-cosh x) in
                // long double: Fa ~ -2^64); treat |Fa| > 1e15 as
                // singular under the default lower limit, as inf.
                if (!std::isfinite(Fa) || (dl && t[hi].op == Op::Var && std::fabs(Fa) > 1e15L)) {
                    if (dl && t[hi].op == Op::Var) { g = F; continue; }  // F(0) singular: usa a primitiva simples
                    ok = false;
                    break;
                }
                g = sub(F, cst(Fa));
            }
            if (ok) {
                if (t[hi].op == Op::Var) return leanTree(g);  // round 557
                const long double r = evalAtL(g, t[hi].v);
                if (std::isfinite(r)) return cst(r);
            }
        } else {
            const double a = t[lo].v;
            Id g = f;
            bool ok = true;
            for (int j = 0; j < n; ++j) {
                Id F = antider(g, 0);
                // Item 2 parts 1-2: families that only exist on
                // the parametric side (ln(L)/M dilog first, now
                // all of them) via the verified fallback.
                if (F == NIL) F = antiderParamFallback(g);
                if (F == NIL) { ok = false; break; }
                if (j == 0 && !scanOk(F)) { ok = false; break; }
                if (dl && t[hi].op == Op::Var && hasKernelNode(F) &&
                    !scanOp(g, Op::Int) &&
                    !std::isfinite(evalAt(g, a))) {
                    g = F;  // 0/x guard, round 517: keep raw F
                    continue;
                }
                const double Fa = evalAt(F, a);
                if (!std::isfinite(Fa) || (dl && t[hi].op == Op::Var && std::fabs(Fa) > 1e15)) {
                    if (dl && t[hi].op == Op::Var) { g = F; continue; }  // F(0) singular: usa a primitiva simples
                    ok = false;
                    break;
                }
                g = sub(F, cst(Fa));
            }
            if (ok) {
                if (t[hi].op == Op::Var) return leanTree(g);  // round 557
                const double r = evalAt(g, t[hi].v);
                if (std::isfinite(r)) return cst(r);
            }
        }
        conds.resize(condMark);  // quadrature fallback: no cond used
    }
    return integ(f, n, lo, hi);
}

