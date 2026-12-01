/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ActualCellSecondMomentBaseClient

/-!
# Exact least-squares centering of actual cell observables

Centering a square-integrable real observable at its first moment is not merely
an upper-bound device: it is the exact deterministic least-squares projection.
The excess second moment at any other center `c` is `(c - m)^2`.  We prove this
for the literal actual-cell observable and then transport the accepted native
coarse centered-second-moment bound to every deterministic center.  The mean is
retained as an arbitrary real number; it is not asserted to vanish.
-/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ActualCellSecondMomentLeastSquares

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid
open O3ActualCellCentering O3ActualCellSecondMomentBase
open O3ActualCellSecondMomentBaseClient

noncomputable section

/-- If `m` is the integral of `X`, centering at `m` is the exact deterministic
least-squares projection.  Centered-square integrability is explicit. -/
theorem integral_sub_sq_eq_add_center_error_of_mean
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {X : α → ℝ} (m c : ℝ) (hX : Integrable X μ)
    (hXm : Integrable (fun a => (X a - m) ^ 2) μ)
    (hm : (∫ a, X a ∂μ) = m) :
    (∫ a, (X a - c) ^ 2 ∂μ) =
      (∫ a, (X a - m) ^ 2 ∂μ) + (c - m) ^ 2 := by
  have hlin : Integrable (fun a => X a - m) μ := hX.sub (integrable_const m)
  have hcross : Integrable (fun a => (2 * (m - c)) * (X a - m)) μ :=
    hlin.const_mul (2 * (m - c))
  have hdecomp : (fun a => (X a - c) ^ 2) = fun a =>
      ((X a - m) ^ 2 + (2 * (m - c)) * (X a - m)) + (m - c) ^ 2 := by
    funext a
    ring
  have hsum : (∫ a, ((X a - m) ^ 2 + (2 * (m - c)) * (X a - m)) +
      (m - c) ^ 2 ∂μ) =
      (∫ a, (X a - m) ^ 2 + (2 * (m - c)) * (X a - m) ∂μ) +
        ∫ _a, (m - c) ^ 2 ∂μ :=
    integral_add (hXm.add hcross) (integrable_const _)
  have hinner : (∫ a, (X a - m) ^ 2 + (2 * (m - c)) * (X a - m) ∂μ) =
      (∫ a, (X a - m) ^ 2 ∂μ) +
        ∫ a, (2 * (m - c)) * (X a - m) ∂μ :=
    integral_add hXm hcross
  rw [hdecomp, hsum, hinner, integral_const_mul, integral_const]
  have hmean : (∫ a, (X a - m) ∂μ) = 0 := by
    rw [integral_sub hX (integrable_const m), hm, integral_const]
    simp
  rw [hmean]
  simp
  ring

/-- The literal actual-cell observable has the exact canonical-mean
least-squares decomposition.  Finite range supplies first-moment integrability
and accepted pairwise centering supplies centered-square integrability. -/
theorem integral_cumulativeCellObservable_sub_sq_eq_canonicalMean_add_error
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x₀ : Lattice) (c : ℝ) :
    (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - c) ^ 2 ∂D.π) =
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω -
        ∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω ∂D.π) ^ 2 ∂D.π) +
      (c - ∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω ∂D.π) ^ 2 := by
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut
  let A := phaseCellDataFixedMapOfFiniteRange G hrange σ U θ x₀
  have hX : Integrable (cumulativeCellObservable D hfinite Ncut σ U θ F x₀) D.π := by
    change Integrable (fun ω => F (A.toFun ω)) D.π
    exact A.integrable_comp (μ := D.π) F
  let m₀ := ∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω ∂D.π
  have hXm : Integrable (fun ω =>
      (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2) D.π := by
    simpa only [pow_two] using
      integrable_cumulativeCellObservable_centered_mul
        D hfinite Ncut σ U θ F x₀ x₀ m₀ m₀
  exact integral_sub_sq_eq_add_center_error_of_mean D.π m₀ c hX hXm rfl

/-- Literal `actualOddFiniteField`/`cellCoarse` least-squares client.  For one
center-independent fourth-moment constant `C`, every deterministic center has
an exact quadratic excess, a quadratic lower bound, and the accepted explicit
upper bound.  In particular `c = m₀` minimizes the second moment. -/
theorem native_actualCoarse_canonicalMean_leastSquares_explicit_bounds
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CompatibleO1.E3PhysicalComponentSignInput D)
    (L : ℝ) (hL : 0 ≤ L)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x₀ : Lattice)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (P : Datum2)
    (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2)
    (hp : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹) (hq : ‖WithLp.snd P‖ ^ 2 ≤ s) :
    let X : Environment → ℝ := fun ω =>
      cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
          (by linarith) P)) x₀ ω
    let m₀ : ℝ := ∫ ω, X ω ∂D.π
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ,
      (∫ ω, (X ω - c) ^ 2 ∂D.π) =
          (∫ ω, (X ω - m₀) ^ 2 ∂D.π) + (c - m₀) ^ 2 ∧
        (c - m₀) ^ 2 ≤ ∫ ω, (X ω - c) ^ 2 ∂D.π ∧
        (∫ ω, (X ω - m₀) ^ 2 ∂D.π) ≤ ∫ ω, (X ω - c) ^ 2 ∂D.π ∧
        (∫ ω, (X ω - c) ^ 2 ∂D.π) ≤
          (18 + 128 * C * L ^ 2) * s ^ 2 + (c - m₀) ^ 2 := by
  let X : Environment → ℝ := fun ω =>
    cumulativeCellObservable D (actualOddFiniteField D E hradius)
      Ncut σ U θ (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν
        (by linarith) P)) x₀ ω
  let m₀ : ℝ := ∫ ω, X ω ∂D.π
  change ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ,
    (∫ ω, (X ω - c) ^ 2 ∂D.π) =
        (∫ ω, (X ω - m₀) ^ 2 ∂D.π) + (c - m₀) ^ 2 ∧
      (c - m₀) ^ 2 ≤ ∫ ω, (X ω - c) ^ 2 ∂D.π ∧
      (∫ ω, (X ω - m₀) ^ 2 ∂D.π) ≤ ∫ ω, (X ω - c) ^ 2 ∂D.π ∧
      (∫ ω, (X ω - c) ^ 2 ∂D.π) ≤
        (18 + 128 * C * L ^ 2) * s ^ 2 + (c - m₀) ^ 2
  obtain ⟨C, hC, hbase⟩ := native_actualCoarse_centeredAtMean_explicit_bound
    D E hradius hcross S L hL Ncut σ U θ x₀ ν s hν hνs P hscale hp hq
  refine ⟨C, hC, fun c => ?_⟩
  have hid : (∫ ω, (X ω - c) ^ 2 ∂D.π) =
      (∫ ω, (X ω - m₀) ^ 2 ∂D.π) + (c - m₀) ^ 2 :=
    integral_cumulativeCellObservable_sub_sq_eq_canonicalMean_add_error
      D (actualOddFiniteField D E hradius) Ncut σ U θ _ x₀ c
  have hvar : 0 ≤ ∫ ω, (X ω - m₀) ^ 2 ∂D.π :=
    integral_nonneg fun ω => sq_nonneg (X ω - m₀)
  refine ⟨hid, ?_, ?_, ?_⟩
  · rw [hid]
    exact le_add_of_nonneg_left hvar
  · rw [hid]
    exact le_add_of_nonneg_right (sq_nonneg (c - m₀))
  · rw [hid]
    exact add_le_add hbase (le_refl ((c - m₀) ^ 2))

end
end SquareIce.ComponentBandBridge.O3ActualCellSecondMomentLeastSquares
