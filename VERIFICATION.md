# Verification record

Lean 4.36.0 built `CellAllSizes` and its 68-module source closure from a copy of the release sources with an empty project build directory. The existing dependency checkout was reused. The dependency commits matched every entry in `lake-manifest.json`. Both Markdown strategy tables matched the source data, and the local Markdown links resolved.

The kernel reported the following transitive axiom dependencies.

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
```

For the replay procedure, see [the English instructions](README.md#verification) or [中文复验说明](README.zh-CN.md#复验). The [English proof](paper/proof.en.md#the-classical-comparison) and [中文证明](paper/proof.zh-CN.md#经典策略的系数) give the paper-and-pencil derivation identifying the original finite Anderson–Weber policy's limiting coefficient with Lean's `awConstant`.
