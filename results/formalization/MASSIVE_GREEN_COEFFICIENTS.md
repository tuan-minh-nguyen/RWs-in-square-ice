# Massive Green coefficient handoff (m6 / d4)

## Result

`MassiveGreenCoefficients.lean` adds a substantive coefficient-assembly step
for the paragraph after `eq:mul3` in `attachments/autoformalise-the-lean-code-rnuv/main.tex`
(lines 1688--1736 in the supplied source). It defines the actual kernel

`G_μ(z) = ∫ s in Ioi 0, exp (-(μ*s)) * productKernel (classicalWalkKernel s) z`.

Here `classicalWalkKernel` is the already formalized canonical
`exp (-2s) I_|k|(2s)` Bessel walk, and `productKernel` is its two-coordinate
product. No abstract resolvent-kernel class replaces this definition.

For every `μ > 0` and every `a b : CardinalDirection`, the file proves:

* `massiveFirstDifferenceKernel_eq_difference` and
  `massiveSecondDifferenceKernel_eq_difference`: integration in time commutes
  with the actual first and second lattice differences of `G_μ`.
* `summable_massiveWalkKernel_firstDifference` and
  `tsum_abs_massiveWalkKernel_firstDifference_le`: the first difference is in
  `ℓ¹` and its absolute `tsum` is at most `4 * √(Real.pi / μ)`.
* `summable_massiveWalkKernel_secondDifference` and
  `tsum_abs_massiveWalkKernel_secondDifference_le`: the second difference is
  in `ℓ¹` and its absolute `tsum` is at most `32 * μ⁻¹`.
* `norm_convolutionOperator_massiveFirstDifference_le` and
  `norm_convolutionOperator_massiveSecondDifference_le`: after the canonical
  real-to-complex coercion, the existing phase-augmented convolution operator
  has operator norm at most those same bounds. These statements take an
  existing `D : StationaryModel`, `p : ℝ≥0∞`, and `[Fact (1 ≤ p)]`.

The proof first establishes Bessel-series time measurability and fixed-site
integrability. The key lemma
`summable_integral_norm_and_tsum_le_of_time_bounds` bounds every finite
partial sum of norms of integrated coefficients by the time integral of the
pointwise `ℓ¹` envelope. Thus it proves summability rather than manipulating a
zero-by-default non-summable `tsum`. Its hypotheses are explicit. In the two
actual final theorems those hypotheses are discharged by the accepted
classical-walk first/second-difference and heat-weight estimates; the only
mass hypothesis remaining is `0 < μ`.

## Exact limitations

This is **not** a proof of all of `lem:mult`, discrete Mikhlin, or `thm:main`.
The source identifies each full matrix coefficient as a finite linear
combination, with fixed translations, of second-difference Green coefficients.
This file proves the concrete first/second-difference building blocks and their
scalar phase-action transfer. It does not yet package arbitrary fixed finite
linear combinations/translations, the four-entry matrix operator, vector `Lᵖ`
assembly, or the Fourier-symbol identification with
`b A_i / (μ+Λ)` and `√μ A_i / (μ+Λ)`. It supplies no full-plane measure or
`StationaryModel`; `D` remains a genuine argument. It makes no Mikhlin or
quantitative-mixing claim. Constants are the proved heat-layer constants, not
an optimality claim.

Only the new module in m6's directory was written. Coordinator-owned source,
root imports, and other members' files were not modified.

## Reproduction

Working directory:

`.ultramath/smwq2pgcv/m6/`

Command used with Lean 4.33.1:

```bash
export LEAN_PATH="../../../.lake/build/lib/lean:$LEAN_PATH"
lean MassiveGreenCoefficients.lean 2>&1 | tee MassiveGreenCoefficients.build.log
```

Final build exit status: `0`. The log contains six `#print axioms` audits, for
both integrated-difference estimates, both Green-difference summability
theorems, and both phase-action norm estimates. Every audit reports exactly
`[propext, Classical.choice, Quot.sound]`; there are no custom axioms. A scan of
the final source found no `sorry`, `admit`, or `axiom` declaration.

Final source SHA-256:

`e128f8339e9f9bf671fd18d4178db0d7111a724165c655c2187b8f7fd00b14ad`

## Dependencies, authorship, and licensing

The substantive dependencies are the existing
`SquareIce.Analysis.HeatFirstDifference`,
`SquareIce.Analysis.HeatSecondDifference`, and
`SquareIce.InfiniteVolume.PhaseAugmented` modules and their imports. Mikhlin is
not used; the heat-semigroup argument and the separate multiplier theorem must
remain distinct.

The new Lean proof code was authored for this task by swarm member m6 using
`moonshotai/kimi-k3.1-pro`; no external proof code was copied. The mathematical
normalization and coefficient strategy follow Nguyen's supplied `main.tex`,
with the heat estimates consumed through the repository API. The new file is
provided under Apache-2.0, consistently with `SquareIce/LICENSE-APACHE`.
Existing coordinator and third-party source retains its own authorship and
licensing; see `SquareIce/LICENSE-APACHE` and
`SquareIce/THIRD_PARTY_NOTICES.md`. This contribution does not relicense or
modify those sources.
