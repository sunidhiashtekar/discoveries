#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Word = std::uint64_t;
using Wide = __uint128_t;
constexpr Word replayThreshold = 1'000'000'000'000'000'000ULL;

enum State : unsigned char { unseen, settled, onPath, deferred };

// Whether floor(phi*j + 1/sqrt(5)) is at least target. The two
// nonnegative quantities compared in the second case can be squared.
static bool expansionAtLeast(Word j, Word target) {
    Wide fiveJ = Wide(5) * j;
    Wide tenTarget = Wide(10) * target;
    if (fiveJ >= tenTarget) return true;
    Wide difference = tenTarget - fiveJ;
    Wide radicalFactor = fiveJ + 2;
    return difference * difference <= 5 * radicalFactor * radicalFactor;
}

static Word successor(Word k) {
    constexpr double phi = 1.6180339887498948482;
    constexpr double inverseSqrtFive = 0.4472135954999579393;
    Word j = Word((double(k) + 1.0 - inverseSqrtFive) * (phi - 1));
    // The estimate only seeds the search. Exact comparisons determine j.
    while (expansionAtLeast(j, k + 1)) --j;
    while (!expansionAtLeast(j + 1, k + 1)) ++j;
    return expansionAtLeast(j, k) ? j : 2 * k;
}

int main(int argc, char** argv) {
    Word limit = argc == 2 ? std::strtoull(argv[1], nullptr, 10) : 0;
    if (limit < 14 || limit > replayThreshold) return 2;

    std::vector<unsigned char> state(limit / 4 + 1);
    auto read = [&](Word k) {
        if (k > limit) return unseen;
        return State((state[k / 4] >> (2 * (k % 4))) & 3);
    };
    auto write = [&](Word k, State mark) {
        if (k > limit) return;
        unsigned shift = 2 * (k % 4);
        state[k / 4] = (state[k / 4] & ~(3 << shift)) | (mark << shift);
    };
    write(1, settled);
    write(14, settled);

    std::vector<Word> path;
    for (Word start = 2; start <= limit; ++start) {
        if (read(start) != unseen) continue;
        Word k = start;
        State outcome = unseen;
        while ((outcome = read(k)) == unseen) {
            if (k > replayThreshold || path.size() == 100'000) {
                std::cout << "DEFER " << start << ' ' << k << '\n';
                outcome = deferred;
                break;
            }
            if (k > limit && std::find(path.begin(), path.end(), k) != path.end()) {
                outcome = onPath;
                break;
            }
            write(k, onPath);
            path.push_back(k);
            k = successor(k);
        }
        if (outcome == onPath) {
            std::cout << "CYCLE " << start << '\n';
            for (auto p = std::find(path.begin(), path.end(), k); p != path.end(); ++p) {
                std::cout << *p << '\n';
            }
            return 1;
        }
        for (Word stateOnPath : path) write(stateOnPath, outcome);
        path.clear();
    }
    std::cout << "COMPLETE " << limit << '\n';
}
