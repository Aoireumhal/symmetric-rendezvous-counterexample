# Verification record

Lean 4.36.0 built `CellAllSizes` and its 68-module source closure from a copy of the release sources with an empty project build directory. The existing dependency checkout was reused. The dependency commits matched every entry in `lake-manifest.json`. Both Markdown strategy tables matched the source data, and the local Markdown links resolved.

Version 1.1 builds `ClassicalFiniteBridge` against that same source closure and the pinned mathlib. It adds six checked statements to the axiom audit. The bridge derives the exact conditional finite-round law and the fixed-probability coefficient independently of the nine-slot counterexample. Its verification script replayed all 69 local modules. A separate fresh-kernel replay of `ClassicalFiniteBridge` also passed, including its imports.

Version 1.2 adds `ClassicalOptimize` and retains those 69 modules. The updated verification script built and individually replayed all 70 local modules. A separate fresh-kernel replay of `ClassicalOptimize` also passed, including its imports. The expanded audit covers its four statements on conditional endpoint survival, the renewal sum, the uniform error bound, and the convergence of the per-size optimized cost.

The kernel reported the following 23 transitive axiom dependencies.

```text
'Rendezvous.value' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rendezvous.asymptoticOptimality' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousCampaign.periodic_survival' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousCampaign.periodic_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousCells.coefficients_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousCells.aw_above' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousCells.candidate_renewal_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousCells.nine_slot_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousCells.anderson_weber_asymptotic_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousCells.all_residues' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousCells.all_sizes_limsup' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousCells.all_sizes_below_aw' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousCells.five_million_sites' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousClassicalFinite.prefix_physical' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousClassicalFinite.first_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousClassicalFinite.cost_conditional_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousClassicalFinite.cost_eq_geometric_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousClassicalFinite.finite_cost_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousClassicalFinite.classical_probability_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousClassicalOptimize.conditional_end_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousClassicalOptimize.initial_cost_geometric' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousClassicalOptimize.optimized_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'RendezvousClassicalOptimize.optimized_cost_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For the replay procedure, see [the English instructions](README.md#verification) or [中文复验说明](README.zh-CN.md#复验). The [English proof](paper/proof.en.md#the-classical-comparison) and [中文证明](paper/proof.zh-CN.md#经典策略的系数) explain the formal finite-round and per-size optimization theorems and give the mathematical argument for histories with changing homes.
