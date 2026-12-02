# A nine-slot counterexample to Anderson–Weber asymptotic optimality

**AI contribution.** OpenAI’s Codex did most of the proof development, Lean formalization, verification scripting, and drafting in English and Chinese. The project initiator directed the research and requested follow-up investigations.

[Chinese proof (PDF)](paper/proof-v1.2.zh-CN.pdf)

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

## Publication and verification history

CI builds the nine-slot bound for all sizes and the classical finite-to-asymptotic comparison, then audits 23 declarations. Run `./verify.sh --ci` to reproduce the hosted job. [GitHub Actions runs](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/actions/workflows/lean.yml)

The manuscript is public on GitHub. This repository lists no arXiv identifier or independent peer-review report for this manuscript. The commits below document public revisions. The first public snapshot sets the limit of what Git history can establish about earlier work.

- [Recompute the nine-slot numerical certificate independently](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commit/4070456ae1eda48691d93758cde2cbb54078dc33)
- [Connect the finite classical round to the Anderson–Weber coefficient](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commit/6102d142e925e505642245c7e6fdb5825eee8ba1)
- [Prove convergence after optimizing the classical strategy separately at each size](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commit/3c6fcf8cbe45ed2c6ef0d4fc961b40e58541c6d7)
- [Record all 70 module replays](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commit/d6e02ad343f9253cb849fcac9cf53507076f3e20)

[Full commit history](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commits/main/) · [License terms](LICENSE)

Project-authored software is available under Apache-2.0. Original manuscripts, figures, and documentation are available under CC BY 4.0.
