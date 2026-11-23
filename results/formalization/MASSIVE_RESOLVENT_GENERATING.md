# Exact real-Laurent massive resolvent identities

## Proved declarations

`MassiveResolventGenerating.lean` works with the actual definitions
`massiveWalkKernel`, `massiveFirstDifferenceKernel`, and
`massiveSecondDifferenceKernel` from `SquareIce.Analysis.MassiveGreenCoefficients`.

Write
`H(r₁,r₂) = walkLaurentExponent r₁ r₂ = r₁+r₁⁻¹+r₂+r₂⁻¹-4`.

* `summable_and_tsum_massiveGeneratingCoefficient`: if `0<r₁`, `0<r₂`, and
  `H(r₁,r₂)<μ`, the coefficients `G_μ(z) r₁^z₁ r₂^z₂` are summable and their
  sum is exactly `(μ-H(r₁,r₂))⁻¹`.
* `summable_massiveWalkKernel`: for `0<μ`, the unweighted Green coefficients
  are summable.
* `tsum_massiveWalkKernel`: for `0<μ`, their sum is exactly `μ⁻¹`.
* `summable_and_tsum_massiveFirstDifferenceKernel_weighted`: under the same
  positive-frequency/convergence hypotheses, the weighted first-difference
  coefficients are summable, with sum
  `((r₁^a₁*r₂^a₂)⁻¹-1) * (μ-H)⁻¹`.
* `summable_and_tsum_massiveSecondDifferenceKernel_weighted`: the analogous
  second-difference identity has nested factors
  `(r^{-b}-1) * ((r^{-a}-1) * (μ-H)⁻¹)` and summability.
* `summable_and_tsum_weightedDifference` is the general exact lattice
  translation lemma used for both difference identities.

The inverse direction factors are necessary: `difference a f z = f(z+a)-f z`
and the generating weight is `r^z`.

## Proof ingredients and scope

The time-wise Laurent characteristic comes from
`tsum_twoDimHeatGeneratingTerm`. Time/series interchange uses
`hasSum_integral_of_dominated_convergence`; the dominating lattice sum is
computed exactly as `exp ((H-μ)s)`, whose time integrability follows from
`H<μ`. No complex point is substituted into the real Laurent theorem.

This is a positive-real-frequency resolvent generating identity, **not** a
claim of the full complex Fourier identity, Fourier inversion, a pointwise
lattice resolvent equation, or a Mikhlin theorem. There are no residual
probabilistic or operator-theoretic hypotheses. The exact remaining restriction
on the main generating identity is `0<r₁`, `0<r₂`, and `H(r₁,r₂)<μ`; the
unweighted corollaries need only `0<μ`.

## Rebuild and audit

From this member directory (`repo/.ultramath/smwq5xng9/m8`), run:

```bash
cd ../../..
export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"
lean -o .ultramath/smwq5xng9/m8/MassiveResolventGenerating.olean \
  .ultramath/smwq5xng9/m8/MassiveResolventGenerating.lean
export LEAN_PATH="$PWD/.ultramath/smwq5xng9/m8:$LEAN_PATH"
lean .ultramath/smwq5xng9/m8/MassiveResolventGeneratingAudit.lean
```

The source contains no `sorry`, `admit`, or custom `axiom`. Audited declarations
use only `propext`, `Classical.choice`, and `Quot.sound`.
