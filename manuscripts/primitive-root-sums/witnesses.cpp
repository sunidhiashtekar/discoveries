// Check every modulus in the remaining progressions. Only compositeness witnesses skip a modulus.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;

U multiply(U x, U y, U p) { return (Wide(x) * y) % p; }

U power(U x, U e, U p) {
    U y = 1;
    while (e) {
        if (e & 1) y = multiply(y, x, p);
        x = multiply(x, x, p);
        e >>= 1;
    }
    return y;
}

bool proved_composite(U p) {
    for (U a : {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}) {
        if (p % a == 0) return p != a;
    }
    // A failing strong probable-prime test certifies compositeness for each base on its own.
    U odd = p-1;
    unsigned twos = 0;
    while (odd % 2 == 0) { odd /= 2; ++twos; }
    for (U a : {2,3,5,7,11,13,17}) {
        U x = power(a, odd, p);
        if (x == 1 || x == p-1) continue;
        bool passed = false;
        for (unsigned i = 1; i < twos; ++i) {
            x = multiply(x,x,p);
            if (x == p-1) { passed = true; break; }
        }
        if (!passed) return true;
    }
    return false;
}

void factor(U n, std::vector<U>& factors) {
    for (U q = 2; q <= n/q; q += (q == 2 ? 1 : 2)) {
        if (n % q) continue;
        factors.push_back(q);
        while (n % q == 0) n /= q;
    }
    if (n > 1) factors.push_back(n);
}

bool primitive(U x, U p, const std::vector<U>& factors) {
    if (power(x,p-1,p) != 1) return false;
    for (U q : factors) if (power(x,(p-1)/q,p) == 1) return false;
    return true;
}

std::pair<U,U> witness(U p, const std::vector<U>& factors) {
    // Cache only the small values used repeatedly while testing sums.
    std::vector<int> small(1,0);
    auto is_good = [&](U k) {
        while (small.size() <= k) small.push_back(primitive(small.size(),p,factors));
        return small[k];
    };
    std::vector<U> roots;
    for (U b = 1; b < p; ++b) {
        if (!is_good(b)) continue;
        for (U a : roots) {
            if (a+b >= p) break;
            if (!is_good(a+b)) continue;
            U product = multiply(multiply(a,b,p),a+b,p);
            if (primitive(product,p,factors)) return std::make_pair(a,b);
        }
        roots.push_back(b);
    }
    throw std::runtime_error("no witness for modulus " + std::to_string(p));
}

int main(int argc, char** argv) {
    if (argc != 3 && argc != 4) return 1;
    const std::string residue = argc == 4 ? argv[3] : "3";
    if (residue != "1" && residue != "3") return 1;
    const U exponent_class = residue == "1" ? 0 : 2;
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]);
    if (!in || !out) return 2;
    std::unordered_set<U> visited;
    U low, high, divisor, receipts = 0, max_prime = 0, max_sum = 0;
    while (in >> low >> high >> divisor) {
        if (!divisor || high < low || high >= (U(1)<<60)) return 3;
        for (U n = ((low+divisor-1)/divisor)*divisor; n <= high; n += divisor) {
            if (n%4 != exponent_class || !visited.insert(n).second) continue;
            U p = n+1;
            if (proved_composite(p)) continue;
            std::vector<U> factors;
            factor(divisor, factors);
            factor(n/divisor, factors);
            std::sort(factors.begin(),factors.end());
            factors.erase(std::unique(factors.begin(),factors.end()),factors.end());
            auto [a,b] = witness(p,factors);
            out << p << ' ' << a << ' ' << b << '\n';
            ++receipts;
            max_prime = std::max(max_prime,p);
            max_sum = std::max(max_sum,a+b);
        }
    }
    if (!in.eof() || !out) return 4;
    std::cout << "Distinct moduli " << visited.size() << ", witnesses " << receipts
        << ", largest witnessed prime " << max_prime << ", largest sum " << max_sum << '\n';
}
