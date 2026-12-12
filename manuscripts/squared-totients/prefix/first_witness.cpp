#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>

// First pass: find the first witness in increasing order, stopping at the cap.
int main(int argc, char **argv) {
    if (argc != 5) return 2;
    const int start = std::atoi(argv[1]), end = std::atoi(argv[2]);
    const int cap = std::atoi(argv[3]);
    if (start < 1 || end < start || cap < end) return 2;
    std::vector<uint32_t> phi(cap + 1);
    std::iota(phi.begin(), phi.end(), 0);
    for (int p = 2; p <= cap; ++p) {
        if (phi[p] != static_cast<unsigned>(p)) continue;
        for (int j = p; j <= cap; j += p) phi[j] -= phi[j] / p;
    }
    std::ofstream result(argv[4]);
    if (!result) return 3;
    for (int n = start; n <= end; ++n) {
        const uint64_t a = uint64_t(phi[n]) * phi[n];
        int m = 1;
        for (; m <= cap; ++m) {
            if ((uint64_t(phi[m]) * phi[m] + a) % (m + n) == 0) break;
        }
        result << n << ' ' << (m <= cap ? m : 0) << '\n';
        if (n % 5000 == 0) result.flush();
    }
}
