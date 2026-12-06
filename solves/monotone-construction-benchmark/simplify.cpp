#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using Word = uint64_t;
struct Gate { int op, a, b; };
Word eval(Gate g, const Word* wires) {
    if (g.op == 2) return ~wires[g.a];
    return g.op ? (wires[g.a] | wires[g.b]) : (wires[g.a] & wires[g.b]);
}

// Bypass one internal gate and change at most one surviving gate. The caller
// removes the disconnected gate and checks the reconstructed truth table.
int simplify() {
    int count;
    Word target;
    if (!(std::cin >> count >> target) || count <= 0) return 2;
    std::vector<Gate> gates(count);
    for (int i = 0; i < count; ++i) {
        auto& g = gates[i];
        if (!(std::cin >> g.op >> g.a >> g.b) || g.op < 0 || g.op > 2 ||
            std::min(g.a, g.b) < 0 || std::max(g.a, g.b) >= 6+i) return 2;
    }
    std::vector<Word> original(6+count, 0);
    for (int pin = 0; pin < 6; ++pin)
        for (int row = 0; row < 64; ++row)
            original[pin] |= Word((row >> pin) & 1) << row;
    for (int i = 0; i < count; ++i) original[6+i] = eval(gates[i], original.data());
    if (original.back() != target) return 2;
    for (int drop = 0; drop < count-1; ++drop) {
        for (int source = 0; source < 6+drop; ++source) {
            auto bypass = gates;
            auto base = original;
            for (int j = drop+1; j < count; ++j) {
                if (bypass[j].a == 6+drop) bypass[j].a = source;
                if (bypass[j].b == 6+drop) bypass[j].b = source;
                base[6+j] = eval(bypass[j], base.data());
            }
            if (base.back() == target) {
                std::cout << drop << ' ' << source << " -1 0 0 0\n";
                return 0;
            }
            for (int i = 0; i < count; ++i) {
                if (i == drop) continue;
                auto wires = base;
                auto matches = [&](Gate replacement) {
                    wires[6+i] = eval(replacement, wires.data());
                    if (wires[6+i] == base[6+i]) return false;
                    for (int j = i+1; j < count; ++j)
                        wires[6+j] = eval(bypass[j], wires.data());
                    if (wires.back() != target) return false;
                    std::cout << drop << ' ' << source << ' ' << i << ' '
                              << replacement.op << ' ' << replacement.a << ' ' << replacement.b << '\n';
                    return true;
                };
                for (int b = 0; b < 6+i; ++b) {
                    if (b == 6+drop) continue;
                    if (matches({2,b,b})) return 0;
                    for (int a = 0; a < b; ++a)
                        if (a != 6+drop && (matches({0,a,b}) || matches({1,a,b}))) return 0;
                }
            }
        }
    }
    return 0;
}
int main() { return simplify(); }
