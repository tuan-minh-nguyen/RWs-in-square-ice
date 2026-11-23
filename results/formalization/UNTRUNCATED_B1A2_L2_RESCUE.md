# Coordinator rescue: actual untruncated B1A2 phase L2 bound

The abandoned `smwrpadbj` d7/m5 direction left two finished source modules but
did not submit a solution. They were reviewed as coordinator work, not as an
additional board acceptance. No theorem statement was edited in this rescue.

## Literal result

For every supplied `InfiniteVolume.StationaryModel D` and every real `μ>0`:

```lean
SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedL2.
  norm_convolutionOperator_massiveB1A2_two_le_two D hμ
```

proves

```lean
‖convolutionOperator D 2 (massiveB1A2LatticeKernel μ)‖ ≤ 2
```

with the operator-norm application bound `... v ≤ 2 * ‖v‖` for every actual
`Lp ℂ 2 (law D)` observable. There is no bounded-cylinder, separately supplied
representative, extra convergence, symmetry, or new stationarity premise. This
is an actual untruncated phase-action estimate, not just raw convolution or a
finite-support prototype.

## Reflection and limiting argument

`RawConvolutionYoung.lean` identifies a summable raw convolution with an
absolutely convergent series of counting-measure translation isometries. It
proves raw Young's bound at exactly its `ℓ¹` coefficient sum and, from any full
raw strong estimate, finite cutoffs of that kernel at the explicit bound
`C + complementary_ℓ¹_tail`. Thus no unjustified uniform bound on arbitrary
cutoffs is assumed.

The phase module uses **plain spatial reflection**, not conjugate adjointness.
Let `Rk(z)=k(-z)`. Reindexing raw reflection shows that the raw strong-L2
constant `2` is preserved exactly. The finite phase cutoff is literally
`finiteActionConvolution` with `cutoffCoefficient s (ReflectedMassiveB1A2Kernel
μ)`, to which the previously checked L2 transference theorem applies at
`2 + reflectedTail μ s`.

`reflectedSeriesOperator_eq_actual` reindexes by `z ↦ -twoIndexLattice z`; this
is exactly the identified `convolutionOperator D 2` at the original B1A2
lattice kernel, with no dropped reflection. Its finite cutoffs converge in
operator norm because their translated-vector tail is bounded by the same
complementary `ℓ¹` sum. `Finset.atTop` sends that tail to zero, so the limiting
bound is the original two, not a mass-dependent `64/μ` surrogate.

## Independent validation

The coordinator compiled afresh, into a separate overlay with its own symlinked
baseline and no root writes, the three dependencies `ActionTransference`,
`PhaseTwoIndexTransference`, and `MassiveB1A2PhaseRepresentation`, followed by
both rescued sources. All five compilations passed on the pinned Lean 4.33.1.
A separate Lean process then elaborated the original separate-import audit:
all twelve principal full signatures and twelve axiom reports passed, with
`propext`, `Classical.choice`, and `Quot.sound` only. A separate forbidden-token
scan of both rescued sources was clean. Logs are under
`.scratch/review-smwrpadbj-m5/`. Public Mathlib dominated-convergence and Lp
infinite-series implementations inspected by the member are recorded in its
`BACKGROUND.md`; the proof itself uses only active pinned APIs.

Integration targets for the next global checkpoint are
`SquareIce/Analysis/RawConvolutionYoung.lean` (with the import updated to that
qualified module) and `SquareIce/InfiniteVolume/MassiveB1A2UntruncatedL2.lean`.
This memo is not a claim that those root paths or a new complete global build
already exist.

## Remaining gaps

This does not prove general-p untruncated transference, any other channel's
phase bound, the whole matrix/vector `eq:mul1`, `mul2`, `mul3`, `thm:main`, or
`qip`. It immediately suggests combining the new general finite-p window
mechanism with the same controlled-tail argument, then assembling the other
literal rows. Those are separate remaining tasks.
