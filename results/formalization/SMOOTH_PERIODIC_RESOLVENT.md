# Smooth periodic resolvent kernel (direction 5)

## Files

- `SmoothPeriodicResolvent.lean` — self-contained proofs and five `#print axioms` audits.
- `SmoothPeriodicResolvent.out` — output of the successful final Lean run.

## Proved mathematical contents

1. `DiscreteMikhlin.partialX` and `partialY` are the genuine Fréchet partial
   derivatives. Their slices are proved to be the corresponding `HasDerivAt`
   derivatives. Joint `C∞` smoothness is preserved by every iterated partial,
   and separate 1-periodicity is preserved by differentiation and by taking a
   partial in the other coordinate.
2. `periodicMixedThird_of_contDiff` constructs the full `mx3`, `my3`, and
   `mxy3` tower required by `DiscreteMikhlin3`. The hypotheses are exactly:
   - `ContDiff ℝ ∞ (Function.uncurry m)`;
   - `∀ y, Function.Periodic (fun x => m x y) 1`;
   - `∀ x, Function.Periodic (m x) 1`.
3. `summable_periodicKernel2_contDiff` obtains the three period-rectangle
   bounds by compactness and concludes `Summable (periodicKernel2 m)`. No
   explicit derivative formulas or numerical derivative bounds remain as
   hypotheses. The finite truncated-convolution estimate is also derived.
4. For `μ > 0`, the concrete symbol is
   `massiveWalkPeriodicSymbol μ x y =
     ((μ + 4 - 2 cos (2πx) - 2 cos (2πy) : ℝ) : ℂ)⁻¹`.
   Its denominator is strictly positive, its inverse is jointly `C∞`, and both
   coordinate periods are proved. This is precisely
   `MassiveMultiplier.massiveDenominator μ (2πx) (2πy)` after unfolding the
   existing definition `massiveLambda x y = 4 - 2 cos x - 2 cos y`.
   Consequently `periodicKernel2 (massiveWalkPeriodicSymbol μ)` is summable.
5. `smoothPeriodicKernel2Lattice` reindexes a `(Fin 2 → ℤ)` kernel on the
   actual `InfiniteVolume.Lattice = ℤ × ℤ` using `finTwoArrowEquiv`.
   `norm_convolutionOperator_massiveWalkPeriodicSymbol_le` then proves
   ```lean
   ‖convolutionOperator D p
       (smoothPeriodicKernel2Lattice (massiveWalkPeriodicSymbol μ))‖
     ≤ ∑' n, ‖periodicKernel2 (massiveWalkPeriodicSymbol μ) n‖
   ```
   for a supplied `D : StationaryModel`, `p : ℝ≥0∞`, `[Fact (1 ≤ p)]`, and
   `μ > 0`. The proof uses the actual augmented-translation isometries and the
   existing deterministic `norm_convolutionOperator_le`; it includes `p = ∞`.

## Exact residual inputs / omissions

- The generic results require joint `C∞` smoothness and the two separate
  periodicity hypotheses above. The concrete symbol discharges smoothness and
  periodicity using only `μ > 0`.
- The environment `Lp` bound takes a `StationaryModel` and `1 ≤ p` as inputs,
  exactly as the established transference theorem does. It does not construct
  a stationary law or prove uniqueness.
- This module does **not** identify these periodic Fourier coefficients with
  `massiveWalkKernel`, does **not** treat a numerator/b-matrix symbol, and does
  **not** claim singular Calderón–Zygmund/Mikhlin theory, a general `Lp`
  multiplier theorem, `thm:main`, or any main moment bound. The `Lp` conclusion
  here follows from the proved coefficient `ℓ¹` summability only.

## Rebuild and checks

From the repository root (three directories above this member directory):

```bash
LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH" \
  lean .ultramath/smwq5xng9/m1/SmoothPeriodicResolvent.lean \
  | tee .ultramath/smwq5xng9/m1/SmoothPeriodicResolvent.out

rg -n '\b(sorry|admit|axiom)\b' \
  .ultramath/smwq5xng9/m1/SmoothPeriodicResolvent.lean
```

The final rebuild exited 0 with no diagnostics. The placeholder scan returned
no matches. The five audited declarations are
`periodicMixedThird_of_contDiff`, `summable_periodicKernel2_contDiff`,
`summable_periodicKernel2_massiveWalkPeriodicSymbol`,
`norm_finiteKernelConvolution_massiveWalkPeriodicSymbol_le`, and
`norm_convolutionOperator_massiveWalkPeriodicSymbol_le`. Every one uses only
`propext`, `Classical.choice`, and `Quot.sound`; none uses `sorryAx` or a custom
axiom.
