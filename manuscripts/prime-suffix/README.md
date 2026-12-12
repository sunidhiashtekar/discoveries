# Reproduce the primorial counterexample

The [manuscript](primorial.pdf) describes the counterexample identified by zhoubobby. The standalone program checks Sun’s original congruences directly with a C++17 compiler.

```sh
c++ -O2 -std=c++17 replay.cpp -o replay
./replay
```

On December 7 the program counted 43,046,721 primes through 839,001,721 and returned 37,296,024 for the final primorial modulo 43,046,721. There were zero positive matches and three negative matches at earlier indices.

The [Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/220214) records an earlier checker pass. Its proof source has Git blob ID `01d4adfdd89ee2e80410d7e66953ae5d1be91234`. A fresh run on December 7 with the [archive’s pinned checker](../../solves/left-to-solve/README.md) reached the checker’s 30-minute Lean limit and returned a [timeout verdict](archive-replay.json). The direct arithmetic replay above completed. The upstream PR was open at this check.
