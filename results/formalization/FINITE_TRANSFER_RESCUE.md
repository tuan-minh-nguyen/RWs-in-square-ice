# Coordinator rescue: finite-support L2 action transference

Source: the abandoned `smwro87ql` direction d8/m3. This is **not** a member
solution acceptance. The board has seven accepted directions; d8 ended without
a submission. The finite proof left in that direction was independently checked
as coordinator work.

## Proof and repair

`Analysis/ActionTransference.lean` implements the ordinary finite-window
Calderon--Coifman--Weiss averaging argument for a measure-preserving additive
action. The raw term is `K (n-m) * a m`; the action observable at `z` is sampled
at `(-z) +ᵥ x`. Finite input/output windows give the exact square-norm average,
and asymptotic cardinalities retain precisely the raw strong-`(2,2)` constant.

The original final AE-representative section had one orientation error:
`MemLp.ae_eq hfg.symm hf` was changed to `MemLp.ae_eq hfg hf`, where
`hfg : f =ᵐ[μ] g`. No mathematical statement was strengthened or weakened.
Both modules then compiled independently in the pinned Lean 4.33.1
environment. `InfiniteVolume/PhaseTwoIndexTransference.lean` instantiates the
actual checkerboard-phase `augTranslate` action through its ordinary
`TwoIndex ≃ Lattice` reindexing; it adds no stationarity or Gibbs-law premise.

The principal results are:

* `window_sq_transfer_bound`: the exact finite-window square-norm inequality;
* `eLpNorm_finiteActionConvolution_twoIndex_le`: explicit square/Foelner-window
  limiting transference for a finite-support kernel and a globally measurable
  L2 observable;
* `hasStrongType_finiteActionConvolution_twoIndex`: the same constant in
  `HasStrongType` form, including AE-defined `MemLp` representatives;
* `phase_twoIndex_finite_support_l2_transference`: the literal bounded-cylinder
  statement on every supplied phase-augmented `StationaryModel`, with an
  explicitly measurable-representative variant.

`PhaseTwoIndexTransferenceAudit.lean`, checked by separate import from the
rescued objects, prints all ten principal full signatures and ten axiom
reports. Every report uses only `propext`, `Classical.choice`, and `Quot.sound`.
The source scan finds no `sorry`, `admit`, custom axiom, `native_decide`, or
unsafe escape.

## Deliberate boundary

This is a precise **finite-support, L2-only** transference theorem. It is not
an estimate for the untruncated massive B1A2 phase convolution. To specialize
it one must supply a strong-`(2,2)` estimate for the finitely supported kernel
at the desired common constant. A full-kernel estimate does not automatically
furnish such truncations. One must also pass the truncated action observables
to the actual operator and identify its raw/AE representatives.

Accordingly this rescue does not close general-p Coifman--Weiss transference,
the strong raw/action B1A2 estimate, `eq:mul1`, vector assembly, `mul2`, `mul3`,
`thm:main`, or `qip`. The next honest step is to derive constant-controlled
finite-support approximants for a literal raw channel, then extend this window
argument to the actual action operator. For exponents other than 2, the square-
norm/Fubini calculation itself must first be generalized or replaced.
