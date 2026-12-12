# Collapse and Separation in the System Fω Typability Hierarchy

[![Lean CI](https://github.com/Galuisss/fomega-typability-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Galuisss/fomega-typability-lean/actions/workflows/lean.yml)

Lean 4 proofs for *Collapse and Separation in the System Fω Typability Hierarchy*. The main results concern Curry-style type assignment to pure λ-terms. Order zero is ordinary System F.

- **Collapse.** Every term typable in System Fω is typable at order one. A single free ground variable suffices. Only binary operator variables need to be quantified. Instantiation uses a binary variable or a projection. All three options are necessary. This answers [Urzyczyn's Conjecture 2.3](https://doi.org/10.1017/S0960129597002302) and [TLCA problem 12](https://tlca.di.unito.it/opltlca/opltlcasu19.html).
- **Endomorphisms.** For each natural number r there is a closed β-normal term typable at order zero whose least order for a type A → A is r + 1.
- **Height.** Apply the nth Church numeral to the witness for r = 1. This term has 2n + 33 nodes and one redex. The least maximum height of normal judgment types stays bounded at order two and grows doubly exponentially at order one.

## Verification

The project uses Lean 4.36.0 with no external package dependencies. From the repository root, using Bash 4 or later, run

~~~sh
bash verify.sh
~~~

The script builds the library with warnings treated as errors, prints the statements and axiom dependencies in [Audit.lean](Audit.lean), exports all safe project declarations with their dependencies and replays the export with the Lean kernel and Nanoda. The [Nanoda configuration](nanoda.json) allows only `propext`, `Classical.choice` and `Quot.sound`.

For the build and statement audit alone, run

~~~sh
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean
~~~

## Statements

The library entry point is [FomegaCollapse.lean](FomegaCollapse.lean). The names below are relative to the namespace `FomegaCollapse`.

| Paper | Lean statements |
| --- | --- |
| Theorem 1.1 | `binary_collapse` gives a restricted derivation for the very same term with the same context length. `collapse` and `closed_collapse` give ordinary first-order typings. `typability_iff_at` and `collapse_at_order` compare the fragments at each context length. |
| Theorem 1.2 | [`endomorphism_separation` and `witness_exact_order`](FomegaCollapse/Hierarchy.lean) give the witnesses and their exact orders. [`witness_order_zero`](FomegaCollapse/NormalTerms.lean) gives their ordinary System F typings. [`endOmega_iff`](FomegaCollapse/FiniteOrders.lean) identifies the union of the finite levels. |
| Theorem 1.3 | [`example_shape` and `uniform_iteration`](FomegaCollapse/Iteration.lean) verify the term size, its normal children and the fixed-type iteration. [`exact_height_bounds`, `height_separation` and `height_loglog`](FomegaCollapse/Cost.lean) compare the minima and bound the double logarithm. |
| Corollary 8.7 | [`Ranked.active_prefix` and `Ranked.active_parameter`](FomegaCollapse/RankPrefix.lean) require an effective leading quantifier both at application and before specialization of the iterator declaration. |
| Appendix A | [`Matrix.threshold` and `Matrix.square_iff_one`](FomegaCollapse/Matrix.lean) verify the exact order of the three unknowns in the four equations and their packing into one equation. |
| Example 2.1 and Appendix B | `first_jump` combines [the positive typing](FomegaCollapse/TwoExample.lean) of Church two applied to itself and K with its exclusion from [System F](FomegaCollapse/Jump.lean) and the [projection-only fragment](FomegaCollapse/TwoRigid.lean). [`one_projection_iff`](FomegaCollapse/SingleProjection.lean) shows that allowing variables and one fixed projection yields exactly the simply typable terms. |

## Reading the development

[Terms](FomegaCollapse/Terms.lean) defines the common de Bruijn syntax. [Source](FomegaCollapse/Source.lean) gives kinds, constructors, β congruence and the source assignment rules. [Rank](FomegaCollapse/Rank.lean) adds the order restriction. [Types](FomegaCollapse/Types.lean) and [Curry](FomegaCollapse/Curry.lean) give the saturated first-order syntax. [TargetRules](FomegaCollapse/TargetRules.lean) defines the binary fragment.

1. **Collapse.** [World](FomegaCollapse/World.lean), [Tree](FomegaCollapse/Tree.lean) and [Target](FomegaCollapse/Target.lean) implement coordinate substitutions, observations and finite truncation. [Code](FomegaCollapse/Code.lean) supplies a graph model. [Family](FomegaCollapse/Family.lean), [Pack](FomegaCollapse/Pack.lean), [Pi](FomegaCollapse/Pi.lean) and [Sigma](FomegaCollapse/Sigma.lean) implement tracked families and dependent operations. [FormBlend](FomegaCollapse/FormBlend.lean) glues type interpretations. [Strategy](FomegaCollapse/Strategy.lean) states the invariant for the derivation induction. [Extract](FomegaCollapse/Extract.lean) specializes it to a finite derivation, and [TargetBridge](FomegaCollapse/TargetBridge.lean) checks the reverse translation.
2. **Separation.** [Witness](FomegaCollapse/Witness.lean) defines the normal terms. [Positive](FomegaCollapse/Positive.lean) constructs closed endomorphism types. [RankInversion](FomegaCollapse/RankInversion.lean) handles conversion and generation. [TermSteps](FomegaCollapse/TermSteps.lean) computes the witnesses' iterated reductions. [Negative](FomegaCollapse/Negative.lean) compares the resulting tower of abstractions with the [bound on constructor substitution](FomegaCollapse/SpineBound.lean).
3. **Height.** [Measured](FomegaCollapse/Measured.lean) records bounds on judgment types. [NormalHeight](FomegaCollapse/NormalHeight.lean) uses the unique normal form from [SpineNormal](FomegaCollapse/SpineNormal.lean). [FirstNorm](FomegaCollapse/FirstNorm.lean) relates the two first-order presentations with identical height bounds. [LowerExtract](FomegaCollapse/LowerExtract.lean) recovers a finite chain of typings from the calls of the iterator. [Upper](FomegaCollapse/Upper.lean) realizes a compatible chain by a family of finite first-order templates.
