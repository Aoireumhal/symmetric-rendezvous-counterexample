# Symmetric rendezvous on complete graphs with an eighteen-slot strategy

**AI contribution.** OpenAI’s Codex did most of the proof development, Lean formalization, verification scripting, and drafting in English and Chinese. The project initiator directed the research and requested follow-up investigations.

[Chinese proof of the nine-slot counterexample (PDF)](paper/proof-v1.2.zh-CN.pdf)

[简体中文](README.zh-CN.md) · [Full proof in English](paper/proof.en.md) · [中文完整证明](paper/proof.zh-CN.md)

Two players with private location labels use the same randomized strategy independently on a complete graph with $`N`$ locations. Let $`V_N`$ denote the optimal expected meeting time. An eighteen-slot strategy gives

```math
\limsup_{N\to\infty}V_N/N < 0.82867653716.
```

The optimized Anderson–Weber coefficient is approximately 0.828884973795. The original nine-slot counterexample achieves approximately 0.828738491583. The new strategy draws from 123 routes each period. At each slot a player waits at home or tours a group of locations in a fresh random order. The bound holds along all three size classes. [English research note (PDF)](long-period/research-note.pdf) · [Route construction and proof in Chinese](long-period/long-period.zh-CN.md)

## Route certificates and finite-size results

- The specified eighteen-slot strategy has limiting coefficient in $`(0.82867653714,0.82867653716)`$. Lean proves the transfer from routes of any fixed length to the physical game, the slot integrals and the eighteen-slot polynomial inequality. An independent Python checker reconstructs the two integer coefficient tables from the 15,129 ordered route pairs and compares them entry by entry with the Lean input. [Route data](long-period/routes-18.tsv) · [Physical transfer](LongIntegral.lean) · [Exact table check](long-period/verify_routes.py)
- The eighteen-slot strategy strictly beats the classical strategy reoptimized separately at every $`N\ge229848`$. For $`N\ge441808`$ the improvement in normalized expected time is at least $`1/10000`$. The sufficient thresholds follow from the written prefix estimates and exact rational arithmetic. [Finite-size proof (PDF)](long-period/research-note.pdf) · [Same-size benchmark checker](long-period/classical_benchmark.py)
- For a fixed route strategy the additive correction depends on $`(N-1)\bmod3`$. For example, at $`N=3L+1`$ the eighteen-slot expectation is $`c_{18}N+1.0359577668\ldots+O(1/N)`$, where $`c_{18}`$ is its limiting coefficient. The analytical expansion and rational enclosures cover all three residue classes for the 9-, 12-, 15- and 18-slot menus. [Proof](long-period/finite-expansion.zh-CN.md) · [Coefficient checker](long-period/coefficients.py)
- On the original eleven-route nine-slot menu, global reweighting after merging equivalent words improves the coefficient by about $`1.9\times10^{-8}`$. [Fixed-menu optimality certificate](long-period/verify_menu.py)

## Nine-slot counterexample and the classical baseline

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

Run `bash long-period/verify.sh` from the repository root to reproduce the route certificates, same-size comparisons, first-order enclosures, finite-board checks and the worked second-order example with the Python 3 standard library.

## Publication and verification history

CI builds the nine-slot result, the classical comparison and the long-period transfer, audits 51 declarations and recomputes the 12-, 15- and 18-slot certificates. Run `./verify.sh --ci` to reproduce the hosted job. [GitHub Actions runs](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/actions/workflows/lean.yml)

The manuscript is public on GitHub. This repository lists no arXiv identifier or independent peer-review report for this manuscript. The commits below document public revisions. The first public snapshot sets the limit of what Git history can establish about earlier work.

- [Recompute the nine-slot numerical certificate independently](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commit/4070456ae1eda48691d93758cde2cbb54078dc33)
- [Connect the finite classical round to the Anderson–Weber coefficient](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commit/6102d142e925e505642245c7e6fdb5825eee8ba1)
- [Prove convergence after optimizing the classical strategy separately at each size](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commit/3c6fcf8cbe45ed2c6ef0d4fc961b40e58541c6d7)
- [Record all 70 module replays](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commit/d6e02ad343f9253cb849fcac9cf53507076f3e20)

[Full commit history](https://github.com/Aoireumhal/symmetric-rendezvous-counterexample/commits/main/) · [License terms](LICENSE)

Project-authored software is available under Apache-2.0. Original manuscripts, figures, and documentation are available under CC BY 4.0.
