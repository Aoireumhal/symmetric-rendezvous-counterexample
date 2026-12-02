# A nine-slot counterexample to Anderson–Weber asymptotic optimality

[Chinese proof (PDF)](paper/proof-v1.1.zh-CN.pdf)

[简体中文](README.zh-CN.md) · [Full proof in English](paper/proof.en.md) · [中文完整证明](paper/proof.zh-CN.md)

In symmetric rendezvous on a complete graph with $`N`$ locations, both players use the same strategy with independent private randomness. A nine-slot strategy gives an all-sizes asymptotic upper bound of approximately $`0.828738491583`$ on the optimal expected meeting time divided by $`N`$. The optimized Anderson–Weber coefficient is approximately $`0.82888497`$. Lean checks the strict separation using exact inequalities.

- [`all_sizes_below_aw` and `all_sizes_limsup`](CellAllSizes.lean) compare the full sequence of game values with the classical coefficient and the nine-slot bound, respectively.
- [`anderson_weber_asymptotic_refuted`](CellRefutation.lean) states the negation directly.
- [`value`, `awConstant` and `asymptoticOptimality`](Target.lean) specify the fixed-label game and the classical limiting formula.
- [`finite_cost_tendsto` and `classical_probability_limit`](ClassicalFiniteBridge.lean) connect exact finite classical rounds to `awRatio` for every fixed waiting probability and to `awConstant` at its minimizing probability. The proof gives the history-dependent renewal argument. [Scope of the classical comparison](paper/proof.en.md#the-classical-comparison)
- [`optimized_error` and `optimized_cost_tendsto`](ClassicalOptimize.lean) allow the waiting probability to be optimized separately at every size. For $`N\ge 50`$ the normalized optimized cost differs from $`c_{\mathrm{AW}}`$ by at most $`129/N`$.

## Verification

With [elan](https://github.com/leanprover/elan), Git, and Bash installed, run:

```sh
./verify.sh --cache
```

The pinned toolchain is Lean 4.36.0. The manifest pins mathlib and its dependencies. Use `./verify.sh` if the dependencies are already cached, or to build them from source. The script builds the theorem's import closure, audits the axioms of the main statements, and independently checks each local Lean module with `leanchecker`.

Run `python3 -I -B check_protocol.py` for a short independent numerical check. It reconstructs the limiting coefficients from all 121 ordered pairs of the eleven words, bounds the exponentials with rational arithmetic and tests the single-site groups by exact enumeration. The uniform estimate for growing groups is proved in Lean. [Standalone protocol checker](check_protocol.py)

The proof development and exposition used AI assistance. The verification records describe machine checks. This repository is a public research manuscript.
