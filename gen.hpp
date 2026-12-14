#pragma once
#include "common.hpp"

namespace {

// ---------------- gerador de expressões aleatórias ----------------
struct Rng {
    std::uint64_t s;
    std::uint64_t next() {  // splitmix64
        std::uint64_t z = (s += 0x9e3779b97f4a7c15ull);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
        return z ^ (z >> 31);
    }
    int range(int lo, int hi) { return lo + static_cast<int>(next() % static_cast<std::uint64_t>(hi - lo + 1)); }
    double unit() { return static_cast<double>(next() >> 11) * (1.0 / 9007199254740992.0); }
};

// Encadeia `terms` estágios, cada um embrulhando o anterior. Sempre bem-definida:
// divisões só por constantes >= 2; ln/sqrt só de (1+u^2); potências e integrais limitadas.
// ext=1 acrescenta estágios (tanh, erf, *x, +x); ext=0 reproduz a distribuição da v2.
std::string genExpr(Rng& r, int terms = 10, int maxInt = 2, int ext = 1) {
    std::string u = r.range(0, 1) ? "x" : "x+" + std::to_string(r.range(1, 9));
    int ints = 0, ds = 0, sq = 0;
    for (int i = 1; i < terms; ++i) {
        const std::string c = std::to_string(r.range(2, 9));
        const std::string w = "(" + u + ")";
        switch (r.range(0, ext ? 16 : 12)) {
            case 0: u = w + "+" + c; break;
            case 1: u = w + "-" + c; break;
            case 2: u = w + "*" + c; break;
            case 3: u = w + "/" + c; break;
            case 4: u = "sin(" + u + ")"; break;
            case 5: u = "cos(" + u + ")"; break;
            case 6: u = "atan(" + u + ")"; break;
            case 7: u = "sqrt(1+" + w + "^2)"; break;
            case 8: u = "ln(1+" + w + "^2)"; break;
            case 9:
                if (sq < 3) { u = w + "^2"; ++sq; } else u = w + "*" + c;
                break;
            case 10: u = "exp(atan(" + u + "))"; break;
            case 11:
                if (ints < maxInt) { u = "int(" + u + "," + std::to_string(r.range(1, 5)) + ")"; ++ints; }
                else u = w + "*" + c;
                break;
            case 13: u = "tanh(" + u + ")"; break;
            case 14: u = "erf(" + u + ")"; break;
            case 15: u = w + "*x"; break;
            case 16: u = w + "+x"; break;
            default:
                if (ds < 2) { u = "d(" + u + ")"; ++ds; } else u = w + "/" + c;
                break;
        }
    }
    return u;
}


}  // namespace
