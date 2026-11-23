# Canonical phase action and the deterministic `ℓ¹` bound

## Scope proved

`PhaseAugmentedTransference.lean` is a standalone Lean 4.33.1 module. It imports
`SquareIce.InfiniteVolume.Basic` and works with the actual full-plane arrow
configuration space and its existing translation `translate z`.

The module proves:

1. **The exact augmented action.** `Phase = ZMod 2`,
   `phaseIncrement z = (z.1 : ZMod 2) + z.2`, and

   ```lean
   augTranslate z x = (translate z x.1, phaseIncrement z + x.2)
   ```

   `augTranslate_add` and the `AddAction Lattice Ω` instance prove the genuine
   additive `ℤ²`-action. `augTranslateEquiv` gives the measurable inverse by
   `-z`.
2. **The exact augmented law and invariance.** `phaseLaw` is
   `PMF.uniformOfFintype (ZMod 2)` viewed as a measure, and `law D` is
   `D.π.prod phaseLaw`. `measurePreserving_augTranslate` proves invariance from
   the existing `StationaryModel.stationary`; it is not an added hypothesis.
3. **Finite observables.** `IsCylinder` permits finitely many actual arrow
   evaluations together with the single checkerboard phase. Bounded cylinders
   are proved measurable and members of every `Lᵖ`; `toLp` is their explicit
   inclusion.
4. **The action on observables.** `translateLp` is composition with the actual
   augmented translation. It is norm-preserving, fixes `z = 0`, and obeys the
   additive composition law (with precomposition order made explicit).
5. **The deterministic transfer estimate.** For `K : Lattice → ℂ` with
   `Summable K`, `convolutionOperator` is the continuous-linear-map series

   ```lean
   ∑' z, K z • (translateLp D p z).toContinuousLinearMap
   ```

   `norm_convolutionOperator_le` proves the operator-norm bound

   ```lean
   ‖convolutionOperator D p K‖ ≤ ∑' z, ‖K z‖
   ```

   and `norm_convolutionOperator_apply_le` gives the corresponding bound for
   each observable. `convolutionOperator_apply` proves the exact evaluation

   ```lean
   convolutionOperator D p K v = ∑' z, K z • translateLp D p z v
   ```

   This is the same index convention as `∑ K(x) ψ∘τ̂_x` in `lem:mult`; there is
   no substitution of `K(-x)`. Entrywise application treats a matrix kernel.

## Source fidelity

The attached primary source `attachments/autoformalise-the-lean-code-rnuv/main.tex`
was checked directly:

- lines 420–423 define `(τ_z ω)_i(x) = ω_i(x+z)`, matching `Height.translate`;
- lines 1364–1368 define `π̂ = π ⊗ Unif{0,1}` and
  `τ̂_z(ω,σ) = (τ_zω, σ+z₁+z₂ mod 2)`, matching `law` and `augTranslate`;
- lines 1684–1688 set `T_xF = F∘τ̂_x`;
- lines 1699–1705 use `∑_x K_{μ,i}(x) ψ∘τ̂_x` and require the coefficients in
  `ℓ¹(ℤ²;ℝ⁴)`.

This is not the generic auxiliary action in
`SquareIce/InfiniteVolume/Auxiliary.lean`: that action leaves its auxiliary
coordinate fixed and therefore does not implement the checkerboard phase
formula above. No coordinator-owned source was edited.

## Verification

Run from `.ultramath/smwq1kjtr/m6/`:

```bash
export LEAN_PATH=.:../../../.lake/build/lib/lean:$LEAN_PATH
lean -o PhaseAugmentedTransference.olean PhaseAugmentedTransference.lean
lean PhaseAugmentedTransferenceAudit.lean
```

Both commands exit 0. The main log has only two style linter warnings about
`letI` in the local uniform-measure equivalence proof; there are no Lean
errors. The audit covers invariance, bounded-cylinder membership and coercion,
zero/additive translation, both convolution bounds, and evaluation. Every
reported declaration depends only on `propext`, `Classical.choice`, and
`Quot.sound`. There is no `sorry`, `admit`, custom axiom, or unsafe declaration.
The literal word `axiom` occurs only in a documentation sentence denying an
extra stationarity axiom.

## Remaining inputs and non-claims

- `D : StationaryModel` remains the explicit existing input: a probability law
  on actual full-plane ice environments, stationary under all translations.
  This module neither constructs the DKKLM weak limit nor assumes it exists.
- This proves only the direct deterministic `ℓ¹` convolution estimate. It does
  **not** prove the third-order symbol bounds, the discrete Mikhlin theorem, a
  general Calderón–Coifman–Weiss theorem, or the construction/summability of
  Nguyen's actual massive coefficients `K_{μ,i}`.
- The coefficient summability proof still needs the heat-kernel second
  difference and semigroup results described in `DEPENDENCIES.md`.
- Component-construction equivariance, the conditional-expectation identity
  `relcomm`, spectral measures, and the `Lᵖ` resolvent bounds in `lem:mult`
  remain to be connected separately.
- The unanchored/nonstationary height is deliberately not put into `L²` here.
  Proving the appropriate delocalization/non-square-integrability statement is
  not part of this deterministic module.

Suggested integration location, after coordinator review:
`SquareIce/InfiniteVolume/PhaseAugmented.lean`; the source itself has no
swarm-local imports and needs no path rewrite other than its audit import.
