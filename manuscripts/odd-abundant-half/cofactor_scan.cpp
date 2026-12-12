// Enumerate odd primitive abundant n = m*p^e by bounding the cofactor m.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Wide = __uint128_t;

struct Cofactor {
    Word rest;
    Word sigma = 1;
    Word largest_prime = 1;
    Word largest_geometric_sum = 1;
    unsigned support = 0;
};

static void add_prime_power(Cofactor& base, Word prime) {
    Word power = 1, geometric = 1;
    do {
        base.rest /= prime;
        power *= prime;
        geometric += power;
    } while (base.rest % prime == 0);
    base.sigma *= geometric;
    base.largest_prime = prime;
    base.largest_geometric_sum = std::max(base.largest_geometric_sum, geometric);
    ++base.support;
}

static bool is_primitive(Word m, const Cofactor& base, Wide power, Wide geometric) {
    const Wide sigma = base.sigma * geometric;
    const Wide excess = sigma - 2 * m * power;
    // A maximal proper divisor is nonabundant iff excess times its
    // omitted prime's full geometric sum is at most sigma.
    return excess * std::max<Wide>(geometric, base.largest_geometric_sum) <= sigma;
}

int main(int argc, char** argv) {
    if (argc != 4) return 1;
    Word first = std::stoull(argv[1]), last = std::stoull(argv[2]);
    const unsigned min_support = std::stoul(argv[3]);
    if (!first || first > last || last > 500000000) return 1;
    if (!(first & 1)) ++first;
    std::vector<bool> prime(2 * last + 1, true);
    prime[0] = prime[1] = false;
    std::vector<Word> primes;
    for (Word p = 3; p < prime.size(); p += 2) {
        if (!prime[p]) continue;
        primes.push_back(p);
        for (Word j = p * p; j < prime.size(); j += 2 * p) prime[j] = false;
    }

    Word linear = 0, higher = 0;
    constexpr Word block = 65536;
    for (Word lo = first; lo <= last; lo += 2 * block) {
        const Word hi = std::min(last, lo + 2 * (block - 1));
        std::vector<Cofactor> data;
        for (Word n = lo; n <= hi; n += 2) data.push_back({n});
        for (Word p : primes) {
            if (p * p > hi) break;
            Word start = ((lo + p - 1) / p) * p;
            if (!(start & 1)) start += p;
            for (Word j = start; j <= hi; j += 2 * p) add_prime_power(data[(j - lo) / 2], p);
        }
        for (Word m = lo; m <= hi; m += 2) {
            auto& base = data[(m - lo) / 2];
            if (base.rest > 1) add_prime_power(base, base.rest);
            if (base.support + 1 < min_support || base.sigma > 2 * m) continue;
            if (base.sigma == 2 * m) {
                std::cerr << "PERFECT COFACTOR " << m << '\n';
                continue;
            }
            // sigma(m*p) > 2*m*p is exactly (2*m-sigma(m))*p < sigma(m).
            const Word deficit = 2 * m - base.sigma;
            const Word top = (base.sigma - 1) / deficit;
            if (top > base.largest_prime) {
                for (auto it = std::upper_bound(primes.begin(), primes.end(), base.largest_prime);
                     it != primes.end() && *it <= top; ++it) {
                    const Word p = *it;
                    if (is_primitive(m, base, p, p + 1)) {
                        ++linear;
                        std::cout << m << ' ' << p << " 1\n";
                    }
                }
            }
            // A first strict abundance crossing after exponent one requires
            // 0 < 2*m-deficit*p <= deficit. It forces this single candidate p.
            const Word p = (2 * m - 1) / deficit;
            if (p <= base.largest_prime || p >= prime.size() || p % 2 == 0 || !prime[p]) continue;
            const Word coefficient = 2 * m - deficit * p;
            Wide power = p, geometric = p + 1;
            unsigned exponent = 1;
            do {
                power *= p;
                geometric += power;
                ++exponent;
            } while (coefficient * power <= base.sigma);
            if (is_primitive(m, base, power, geometric)) {
                ++higher;
                std::cout << m << ' ' << p << ' ' << exponent << '\n';
            }
        }
    }
    std::cerr << "cofactors " << first << ".." << last << ", min support " << min_support
              << ", first-power " << linear << ", higher-power " << higher << '\n';
}
