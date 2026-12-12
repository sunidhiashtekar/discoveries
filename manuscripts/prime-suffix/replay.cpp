// Compile with c++ -O2 -std=c++17 replay.cpp -o replay, then run ./replay.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

constexpr std::uint32_t index_n = 43046721;
constexpr std::uint32_t last_prime = 839001721;

template <typename Visit>
void visit_primes(Visit visit) {
    std::vector<std::uint32_t> divisors;
    for (std::uint32_t p = 3; std::uint64_t(p) * p <= last_prime; p += 2) {
        if (std::none_of(divisors.begin(), divisors.end(),
                         [p](auto q) { return p % q == 0; })) {
            divisors.push_back(p);
        }
    }

    visit(2);
    constexpr std::uint32_t block = 1u << 17;
    std::vector<char> prime(block);
    for (std::uint32_t lo = 3; lo <= last_prime; lo += 2 * block) {
        const auto hi = std::min(last_prime, lo + 2 * (block - 1));
        const auto count = (hi - lo) / 2 + 1;
        std::fill_n(prime.begin(), count, true);
        for (const auto p : divisors) {
            if (p * p > hi) break;
            auto start = std::max(p * p, ((lo + p - 1) / p) * p);
            if (start % 2 == 0) start += p;
            for (auto j = (start - lo) / 2; j < count; j += p) prime[j] = false;
        }
        for (std::uint32_t j = 0; j < count; ++j) {
            if (prime[j]) visit(lo + 2 * j);
        }
    }
}

int main() {
    std::uint32_t count = 0, last = 0;
    std::uint64_t target = 1;
    visit_primes([&](auto p) {
        ++count;
        last = p;
        target = target * p % index_n;
    });
    if (count != index_n || last != last_prime) return 1;
    std::uint64_t prefix = 1;
    std::uint32_t k = 0, positive_hits = 0, negative_hits = 0;
    visit_primes([&](auto p) {
        prefix = prefix * p % index_n;
        if (++k == index_n) return;
        if (prefix == target) ++positive_hits;
        if ((prefix + target) % index_n == 0) ++negative_hits;
    });
    std::cout << "primes " << count << ", final prime " << last
              << ", final primorial residue " << target << '\n'
              << "earlier positive matches " << positive_hits
              << ", earlier negative matches " << negative_hits << '\n';
    return positive_hits == 0 ? 0 : 1;
}
