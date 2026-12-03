/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3CanonicalMeanEvaluation
import SquareIce.Analysis.O3ActualCellCovariancePair
import SquareIce.Probability.RaySpinkaWholeRegionCovariance

/-!
# Normalized matrix moments on the actual contiguous cell grid

The older periodic-grid polarization centres every cell at one common mean.
That centre is invalid on the manuscript's contiguous odd grid: an odd cell
step changes the checkerboard phase.  This file uses the literal contiguous
anchors and each cell's own canonical mean. Near covariances are controlled
termwise by Cauchy--Schwarz, so no observation-cardinality factor is inserted.
The finite four-dimensional polarization is the already verified one.
-/

open scoped BigOperators InnerProductSpace ENNReal Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.O3ContiguousCellMatrixMoment

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ActualCellCovariancePair
open SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear
open SquareIce.ComponentBandBridge.O3ActualCellMixingAverage
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment
open SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing
open SquareIce.ComponentBandBridge.O3ContiguousCellCanonicalMean
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect
open SquareIce.CellAveraging

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- The literal normalized matrix average on contiguous cells. Unlike the
periodic-grid definition, the two steps are `U.m` and `U.n`, not their doubles. -/
noncomputable def normalizedCellCoarse_contiguousGridAverage
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (x₀ : Lattice) (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (ω : Environment) : Datum2 →L[ℝ] Datum2 :=
  (((N : ℝ) ^ 2)⁻¹) • ∑ q : Fin N × Fin N,
    normalizedCellCoarse U
      (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite Ncut)
        U ((ω, σ), θ) (cumulativeCellContiguousGrid U (N := N) x₀ q)) ν hν t

/-- Quadratic forms commute exactly with the contiguous matrix average. -/
theorem normalizedCellCoarse_contiguousGridAverage_quadratic
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (x₀ : Lattice) (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (Q : Datum2) (ω : Environment) :
    inner ℝ Q (normalizedCellCoarse_contiguousGridAverage
      D hfinite Ncut σ U θ (N := N) x₀ ν hν t ω Q) =
      (((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
        cumulativeCellObservable D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν t Q)
          (cumulativeCellContiguousGrid U (N := N) x₀ q) ω := by
  simp only [normalizedCellCoarse_contiguousGridAverage,
    smul_apply, sum_apply, real_inner_smul_right, inner_sum,
    cumulativeCellObservable, normalizedUnitCellQuadratic]

/-- The unit-datum matrix error is the exact scalar contiguous-cell error. -/
theorem normalizedCellCoarse_contiguousGridAverage_sub_id_quadratic
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (x₀ : Lattice) (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    {Q : Datum2} (hQ : ‖Q‖ = 1) (ω : Environment) :
    inner ℝ Q ((normalizedCellCoarse_contiguousGridAverage
      D hfinite Ncut σ U θ (N := N) x₀ ν hν t ω -
        ContinuousLinearMap.id ℝ Datum2) Q) =
      (((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
        (cumulativeCellObservable D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν t Q)
          (cumulativeCellContiguousGrid U (N := N) x₀ q) ω - 1) := by
  have hraw := normalizedCellCoarse_contiguousGridAverage_quadratic
    D hfinite Ncut σ U θ (N := N) x₀ ν hν t Q ω
  have herr : inner ℝ Q ((normalizedCellCoarse_contiguousGridAverage
      D hfinite Ncut σ U θ (N := N) x₀ ν hν t ω -
        ContinuousLinearMap.id ℝ Datum2) Q) =
      inner ℝ Q (normalizedCellCoarse_contiguousGridAverage
        D hfinite Ncut σ U θ (N := N) x₀ ν hν t ω Q) - 1 := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      real_inner_self_eq_norm_sq, hQ, one_pow]
  rw [herr, hraw, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fin]
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hn]
  push_cast
  ring

private theorem integrable_contiguousCellObservable_matrix_aux
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x : Lattice) :
    Integrable (cumulativeCellObservable D hfinite Ncut σ U θ F x) D.π := by
  let A := phaseCellDataFixedMapOfFiniteRange
    (cumulativeAugmentedFaceField D hfinite Ncut)
    (cumulativeNormalized_finiteRange D hfinite Ncut) σ U θ x
  have h := A.integrable_comp (μ := D.π) F
  change Integrable (fun ω => F (augmentedCellFaceData
    (cumulativeAugmentedFaceField D hfinite Ncut) U ((ω, σ), θ) x)) D.π
  exact h

/-- The mean matrix error is exactly the average of the phase-dependent
canonical means, minus one. -/
theorem integral_normalizedCellCoarse_contiguousGridAverage_sub_id_quadratic
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (x₀ : Lattice) (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    {Q : Datum2} (hQ : ‖Q‖ = 1) :
    (∫ ω, inner ℝ Q ((normalizedCellCoarse_contiguousGridAverage
      D hfinite Ncut σ U θ (N := N) x₀ ν hν t ω -
        ContinuousLinearMap.id ℝ Datum2) Q) ∂D.π) =
      (((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
        cumulativeCellObservableMean D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν t Q)
          (cumulativeCellContiguousGrid U (N := N) x₀ q) - 1 := by
  let F := normalizedUnitCellQuadratic U ν hν t Q
  let c := cumulativeCellContiguousGrid U (N := N) x₀
  have hInt (q : Fin N × Fin N) :=
    integrable_contiguousCellObservable_matrix_aux D hfinite Ncut σ U θ F (c q)
  simp_rw [normalizedCellCoarse_contiguousGridAverage_sub_id_quadratic
    D hfinite Ncut σ U θ hN x₀ ν hν t hQ]
  rw [integral_const_mul, integral_finsetSum Finset.univ]
  · calc
      (((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N, ∫ ω,
          (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - 1) ∂D.π =
        (((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
          (cumulativeCellObservableMean D hfinite Ncut σ U θ F (c q) - 1) := by
        congr 1
        apply Finset.sum_congr rfl
        intro q _hq
        rw [integral_sub (hInt q) (integrable_const 1)]
        simp only [cumulativeCellObservableMean, integral_const,
          probReal_univ, one_smul]
      _ = (((N : ℝ) ^ 2)⁻¹) *
          ((∑ q : Fin N × Fin N,
            cumulativeCellObservableMean D hfinite Ncut σ U θ F (c q)) -
            (N : ℝ) ^ 2) := by
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_prod, Fintype.card_fin]
        push_cast
        ring
      _ = (((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
          cumulativeCellObservableMean D hfinite Ncut σ U θ F (c q) - 1 := by
        have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        field_simp [hn]
  · intro q _hq
    exact (hInt q).sub (integrable_const 1)

/-- Optimized near/far averaging with a possibly different canonical mean at
each cell. A uniform local second-moment cap controls every near pair directly
by Cauchy--Schwarz; no total-grid second-moment budget is used. -/
theorem integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_uniform_power_far
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (c : Fin N × Fin N → Lattice)
    (F : (Rect.Face U → ℝ) → ℝ) (m : Fin N × Fin N → ℝ)
    (d : ℕ) {T p K : ℝ}
    (hbase : ∀ q, (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F
      (c q) ω - m q) ^ 2 ∂D.π) ≤ K)
    (hN₁ : 1 ≤ (N : ℝ)) (hT : 1 ≤ T) (hTN : T ≤ (N : ℝ)) (hp : 0 ≤ p)
    (hd : Real.sqrt ((N : ℝ) * T) ≤ (d : ℝ))
    (hd' : (d : ℝ) ≤ Real.sqrt ((N : ℝ) * T) + 1)
    (hfar : ∀ q q', q' ∉ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q) *
        (cumulativeCellObservable D hfinite Ncut σ U θ F (c q') ω - m q') ∂D.π) ≤
        K * (T / (d : ℝ)) ^ p) :
    (∫ ω, (((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N,
        (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q)) ^ 2 ∂D.π) ≤
      26 * K * (T / (N : ℝ)) ^ (min 1 (p / 2)) := by
  let qzero : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  have hvar (q : Fin N × Fin N) : 0 ≤ ∫ ω,
      (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q) ^ 2 ∂D.π :=
    integral_nonneg fun _ => sq_nonneg _
  have hK : 0 ≤ K := (hvar qzero).trans (hbase qzero)
  have hd0 : 0 ≤ T / (d : ℝ) := by
    have hdpos : 0 < (d : ℝ) := by
      have hprod : 1 ≤ (N : ℝ) * T := one_le_mul_of_one_le_of_one_le hN₁ hT
      have hs : 1 ≤ Real.sqrt ((N : ℝ) * T) := by
        have h := Real.sqrt_le_sqrt hprod
        simpa using h
      linarith
    exact div_nonneg (by linarith) hdpos.le
  have hnear : ∀ q q', q' ∈ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q) *
        (cumulativeCellObservable D hfinite Ncut σ U θ F (c q') ω - m q') ∂D.π) ≤ K := by
    intro q q' _hnear
    have hcs := abs_integral_cumulativeCellObservable_centered_mul_le
      D hfinite Ncut σ U θ F (c q) (c q') (m q) (m q')
    have hprod : Real.sqrt (∫ ω,
          (cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q) ^ 2 ∂D.π) *
        Real.sqrt (∫ ω,
          (cumulativeCellObservable D hfinite Ncut σ U θ F (c q') ω - m q') ^ 2 ∂D.π) ≤ K := by
      calc
        _ ≤ Real.sqrt K * Real.sqrt K := by
          apply mul_le_mul (Real.sqrt_le_sqrt (hbase q)) (Real.sqrt_le_sqrt (hbase q'))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = K := by rw [← Real.sqrt_mul hK, Real.sqrt_mul_self hK]
    exact (le_abs_self _).trans (hcs.trans hprod)
  have hmain := integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_covariance
    D hfinite Ncut σ U θ hN c F m d hK
    (mul_nonneg hK (Real.rpow_nonneg hd0 p)) hnear hfar
  have hrate := near_far_scale_bound hN₁ hT hTN hp hd hd'
  calc
    _ ≤ K * ((2 * (d : ℝ) + 1) / (N : ℝ)) ^ 2 + K * (T / (d : ℝ)) ^ p := hmain
    _ = K * (((2 * (d : ℝ) + 1) / (N : ℝ)) ^ 2 + (T / (d : ℝ)) ^ p) := by ring
    _ ≤ K * (26 * (T / (N : ℝ)) ^ (min 1 (p / 2))) :=
      mul_le_mul_of_nonneg_left hrate hK
    _ = _ := by ring

/-- Finite-matrix polarization on the literal contiguous grid. The mean input
is the fair-plus-checkerboard scalar mean, and every cell is centred at its own
mean in the covariance input. -/
theorem integral_normalizedCellCoarse_contiguousGridAverage_sub_id_sq_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (hN₁ : 1 ≤ (N : ℝ)) (x₀ : Lattice) (d : ℕ)
    {T p K η : ℝ} (hT : 1 ≤ T) (hTN : T ≤ (N : ℝ)) (hp : 0 ≤ p)
    (hd : Real.sqrt ((N : ℝ) * T) ≤ (d : ℝ))
    (hd' : (d : ℝ) ≤ Real.sqrt ((N : ℝ) * T) + 1)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (hη : 0 ≤ η)
    (hbase : ∀ Q : Datum2, ‖Q‖ = 1 → ∀ q : Fin N × Fin N,
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ
        (normalizedUnitCellQuadratic U ν hν t Q)
        (cumulativeCellContiguousGrid U (N := N) x₀ q) ω -
        cumulativeCellObservableMean D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν t Q)
          (cumulativeCellContiguousGrid U (N := N) x₀ q)) ^ 2 ∂D.π) ≤ K)
    (hmean : ∀ Q : Datum2, ‖Q‖ = 1 →
      |(((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
        cumulativeCellObservableMean D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν t Q)
          (cumulativeCellContiguousGrid U (N := N) x₀ q) - 1| ≤ η)
    (hfar : ∀ Q : Datum2, ‖Q‖ = 1 → ∀ q q', q' ∉ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν t Q)
          (cumulativeCellContiguousGrid U (N := N) x₀ q) ω -
          cumulativeCellObservableMean D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν t Q)
            (cumulativeCellContiguousGrid U (N := N) x₀ q)) *
        (cumulativeCellObservable D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν t Q)
          (cumulativeCellContiguousGrid U (N := N) x₀ q') ω -
          cumulativeCellObservableMean D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν t Q)
            (cumulativeCellContiguousGrid U (N := N) x₀ q')) ∂D.π) ≤
        K * (T / (d : ℝ)) ^ p) :
    (∫ ω, ‖normalizedCellCoarse_contiguousGridAverage
      D hfinite Ncut σ U θ (N := N) x₀ ν hν t ω -
        ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂D.π) ≤
      256 * (26 * K * (T / (N : ℝ)) ^ (min 1 (p / 2)) + η ^ 2) := by
  let A : Environment → Datum2 →L[ℝ] Datum2 := fun ω =>
    normalizedCellCoarse_contiguousGridAverage D hfinite Ncut σ U θ
      (N := N) x₀ ν hν t ω
  let c := cumulativeCellContiguousGrid U (N := N) x₀
  have hA (ω : Environment) :
      ((A ω : Datum2 →L[ℝ] Datum2) : Datum2 →ₗ[ℝ] Datum2).IsSymmetric := by
    apply LinearMap.IsSymmetric.smul (star_trivial _)
    rw [ContinuousLinearMap.toLinearMap_sum]
    apply LinearMap.isSymmetric_sum
    intro q _hq
    exact normalizedCellCoarse_isSymmetric U _ ν hν t
  have hmeanVal {Q : Datum2} (hQ : ‖Q‖ = 1) :
      (∫ ω, inner ℝ Q ((A ω - ContinuousLinearMap.id ℝ Datum2) Q) ∂D.π) =
        (((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
          cumulativeCellObservableMean D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν t Q) (c q) - 1 := by
    exact integral_normalizedCellCoarse_contiguousGridAverage_sub_id_quadratic
      D hfinite Ncut σ U θ hN x₀ ν hν t hQ
  have hcenterId {Q : Datum2} (hQ : ‖Q‖ = 1) (ω : Environment) :
      inner ℝ Q ((A ω - ContinuousLinearMap.id ℝ Datum2) Q) -
          ∫ a, inner ℝ Q ((A a - ContinuousLinearMap.id ℝ Datum2) Q) ∂D.π =
        (((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν t Q) (c q) ω -
            cumulativeCellObservableMean D hfinite Ncut σ U θ
              (normalizedUnitCellQuadratic U ν hν t Q) (c q)) := by
    rw [hmeanVal hQ]
    change inner ℝ Q ((normalizedCellCoarse_contiguousGridAverage
      D hfinite Ncut σ U θ (N := N) x₀ ν hν t ω -
        ContinuousLinearMap.id ℝ Datum2) Q) - (_ - 1) = _
    rw [normalizedCellCoarse_contiguousGridAverage_sub_id_quadratic
      D hfinite Ncut σ U θ hN x₀ ν hν t hQ]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_fin]
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hn]
    push_cast
    ring
  have hInt : ∀ Q : Datum2, ‖Q‖ = 1 →
      Integrable (fun ω => inner ℝ Q ((A ω - ContinuousLinearMap.id ℝ Datum2) Q)) D.π ∧
      Integrable (fun ω =>
        (inner ℝ Q ((A ω - ContinuousLinearMap.id ℝ Datum2) Q)) ^ 2) D.π := by
    intro Q hQ
    have heq : ∀ ω, inner ℝ Q ((A ω - ContinuousLinearMap.id ℝ Datum2) Q) =
        (((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν t Q) (c q) ω - 1) :=
      fun ω => normalizedCellCoarse_contiguousGridAverage_sub_id_quadratic
        D hfinite Ncut σ U θ hN x₀ ν hν t hQ ω
    constructor
    · simp_rw [heq]
      exact Integrable.const_mul (integrable_finsetSum _ fun q _hq =>
        (integrable_contiguousCellObservable_matrix_aux D hfinite Ncut σ U θ _
          (c q)).sub (integrable_const 1)) _
    · simp_rw [heq]
      rw [show (fun ω => ((((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν t Q) (c q) ω - 1)) ^ 2) =
        fun ω => (((N : ℝ) ^ 2)⁻¹) ^ 2 *
          ∑ q : Fin N × Fin N, ∑ q' : Fin N × Fin N,
            (cumulativeCellObservable D hfinite Ncut σ U θ
              (normalizedUnitCellQuadratic U ν hν t Q) (c q) ω - 1) *
            (cumulativeCellObservable D hfinite Ncut σ U θ
              (normalizedUnitCellQuadratic U ν hν t Q) (c q') ω - 1) from by
        funext ω
        rw [mul_pow, pow_two (∑ q : Fin N × Fin N, _), Finset.sum_mul_sum]]
      exact Integrable.const_mul (integrable_finsetSum _ fun q _hq =>
        integrable_finsetSum _ fun q' _hq' =>
          integrable_cumulativeCellObservable_centered_mul D hfinite Ncut σ U θ _
            (c q) (c q') 1 1) _
  have hcenter : ∀ Q : Datum2, ‖Q‖ = 1 →
      (∫ ω, (inner ℝ Q ((A ω - ContinuousLinearMap.id ℝ Datum2) Q) -
        ∫ a, inner ℝ Q ((A a - ContinuousLinearMap.id ℝ Datum2) Q) ∂D.π) ^ 2 ∂D.π) ≤
          26 * K * (T / (N : ℝ)) ^ (min 1 (p / 2)) := by
    intro Q hQ
    simp_rw [hcenterId hQ]
    exact integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_uniform_power_far
      D hfinite Ncut σ U θ hN c (normalizedUnitCellQuadratic U ν hν t Q)
      (fun q => cumulativeCellObservableMean D hfinite Ncut σ U θ
        (normalizedUnitCellQuadratic U ν hν t Q) (c q)) d
      (hbase Q hQ) hN₁ hT hTN hp hd hd' (hfar Q hQ)
  have hmeanMatrix : ∀ Q : Datum2, ‖Q‖ = 1 →
      |∫ ω, inner ℝ Q ((A ω - ContinuousLinearMap.id ℝ Datum2) Q) ∂D.π| ≤ η := by
    intro Q hQ
    rw [hmeanVal hQ]
    exact hmean Q hQ
  have hout := integral_clm_norm_sub_id_sq_le_of_unit_statistics
    D.π datum2Basis A hA hη hInt hcenter hmeanMatrix
  norm_num at hout
  exact hout

end
end SquareIce.ComponentBandBridge.O3ContiguousCellMatrixMoment


namespace SquareIce.ComponentBandBridge.O3ContiguousCellMatrixMoment

open scoped BigOperators InnerProductSpace ENNReal Matrix
open MeasureTheory ProbabilityTheory
open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ActualCellCovariancePair
open SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear
open SquareIce.ComponentBandBridge.O3ActualCellMixingAverage
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment
open SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing
open SquareIce.ComponentBandBridge.O3ContiguousCellCanonicalMean
open CumulativeFairResidual RawCumulativeMeanCellCorrection
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect
open SquareIce.CellAveraging
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.O3CanonicalMeanEvaluation
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open InfiniteVolume.NativeNormalizedCoarseFourth
open CumulativeSameField CumulativeFixedPhaseCeliso
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Uniform corrected-coherent second moments on every contiguous cell. The
translation returns to the base anchor with one of two checkerboard phases;
both phase bounds are retained rather than identifying their means. -/
theorem coherent_native_normalizedCellQuadratic_contiguous_centered_uniform_unit_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (hUm : Odd U.m) (hUn : Odd U.n) {N : ℕ} (x₀ : Lattice)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (t : ℝ) (hts : t ^ 2 = s⁻¹) (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : Datum2, ‖Q‖ = 1 → ∀ q : Fin N × Fin N,
      (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (normalizedUnitCellQuadratic U ν (by linarith) t Q)
        (cumulativeCellContiguousGrid U (N := N) x₀ q) ω -
        cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
          Ncut σ U θ (normalizedUnitCellQuadratic U ν (by linarith) t Q)
          (cumulativeCellContiguousGrid U (N := N) x₀ q)) ^ 2 ∂D.π) ≤
        (18 + 128 * C * L ^ 2) * s ^ 2 := by
  let hν0 : 0 < ν := by linarith
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨C₀, hC₀, hzero⟩ :=
    coherent_native_normalizedCellQuadratic_centeredAtMean_uniform_unit_bound
      D E hradius hcross S L hL Ncut 0 U θ x₀ ν s hν hνs t hts hscale
  obtain ⟨C₁, hC₁, hone⟩ :=
    coherent_native_normalizedCellQuadratic_centeredAtMean_uniform_unit_bound
      D E hradius hcross S L hL Ncut 1 U θ x₀ ν s hν hνs t hts hscale
  let C := max C₀ C₁
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  have hcoef₀ : (18 + 128 * C₀ * L ^ 2) * s ^ 2 ≤
      (18 + 128 * C * L ^ 2) * s ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
    have hΔ : 0 ≤ 128 * (C - C₀) * L ^ 2 := by
      have hle : C₀ ≤ C := le_max_left _ _
      exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) (sq_nonneg L)
    nlinarith
  have hcoef₁ : (18 + 128 * C₁ * L ^ 2) * s ^ 2 ≤
      (18 + 128 * C * L ^ 2) * s ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
    have hΔ : 0 ≤ 128 * (C - C₁) * L ^ 2 := by
      have hle : C₁ ≤ C := le_max_right _ _
      exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) (sq_nonneg L)
    nlinarith
  refine ⟨C, hC, ?_⟩
  intro Q hQ q
  let F := normalizedUnitCellQuadratic U ν hν0 t Q
  have hcomp := integral_cumulativeCellObservable_centered_sq_contiguousGrid
    D hfinite Ncut σ U θ hUm hUn x₀ F q
  change (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F
      (cumulativeCellContiguousGrid U (N := N) x₀ q) ω -
      cumulativeCellObservableMean D hfinite Ncut σ U θ F
        (cumulativeCellContiguousGrid U (N := N) x₀ q)) ^ 2 ∂D.π) ≤ _
  rw [hcomp]
  let τ : Phase := (q.1.val : Phase) + (q.2.val : Phase) + σ
  change (∫ ω, (cumulativeCellObservable D hfinite Ncut τ U θ F x₀ ω -
    cumulativeCellObservableMean D hfinite Ncut τ U θ F x₀) ^ 2 ∂D.π) ≤ _
  have hphase : ∀ τ : Phase, τ = 0 ∨ τ = 1 := by decide
  rcases hphase τ with hτ | hτ
  · rw [hτ]
    exact (hzero Q hQ).trans hcoef₀
  · rw [hτ]
    exact (hone Q hQ).trans hcoef₁

/-- Actual contiguous matrix estimate after the verified local moments and the
literal fair mean evaluation have been inserted.  Only the signed separated
cell covariance remains as an input to this intermediate theorem.  The next
native-coupling client addresses that input directly; no `M₀=M₁`, common
periodic mean, canonical defect, or generic mixing premise is used here. -/
theorem coherent_native_normalizedCellCoarse_contiguousGridAverage_sub_id_sq_of_far
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (L : ℝ) (hL : 0 ≤ L) (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (hcellOdd : Odd Ncell) (σ : Phase) (θ : GridOffset (squareRect Ncell hNcell))
    (x₀ : Lattice) {N : ℕ} (hN : Odd N) (d : ℕ)
    {T p K : ℝ} (hK : 0 ≤ K) (hT : 1 ≤ T) (hTN : T ≤ (N : ℝ)) (hp : 0 ≤ p)
    (hd : Real.sqrt ((N : ℝ) * T) ≤ (d : ℝ))
    (hd' : (d : ℝ) ≤ Real.sqrt ((N : ℝ) * T) + 1)
    (ν : ℝ) (hν : 1 ≤ ν) (t : ℝ)
    (hts : t ^ 2 = (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
      hNcell ν (by linarith)))⁻¹)
    (hscale : (Ncut + 1 : ℝ) ≤ L * (meanCellInverseFlux (fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
      hNcell ν (by linarith))) ^ 2) :
    let hν0 : 0 < ν := by linarith
    let fairM := fairPhaseMeanCellMatrix D
      (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) Ncut)
        hNcell ν hν0
    let s := meanCellInverseFlux fairM
    ∃ Cb Cm : ℝ, 0 < Cb ∧ 0 < Cm ∧
      ((∀ Q : Datum2, ‖Q‖ = 1 → ∀ q q', q' ∉ nearbyCells q d →
        (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
            Ncut σ (squareRect Ncell hNcell) θ
            (normalizedUnitCellQuadratic (squareRect Ncell hNcell) ν hν0 t Q)
            (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q) ω -
            cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
              Ncut σ (squareRect Ncell hNcell) θ
              (normalizedUnitCellQuadratic (squareRect Ncell hNcell) ν hν0 t Q)
              (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q)) *
          (cumulativeCellObservable D (actualOddFiniteField D E hradius)
            Ncut σ (squareRect Ncell hNcell) θ
            (normalizedUnitCellQuadratic (squareRect Ncell hNcell) ν hν0 t Q)
            (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q') ω -
            cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
              Ncut σ (squareRect Ncell hNcell) θ
              (normalizedUnitCellQuadratic (squareRect Ncell hNcell) ν hν0 t Q)
              (cumulativeCellContiguousGrid (squareRect Ncell hNcell) (N := N) x₀ q'))
          ∂D.π) ≤ K * (T / (d : ℝ)) ^ p) →
        (∫ ω, ‖normalizedCellCoarse_contiguousGridAverage
          D (actualOddFiniteField D E hradius) Ncut σ (squareRect Ncell hNcell)
            θ (N := N) x₀ ν hν0 t ω - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂D.π) ≤
          256 * (26 * (((18 + 128 * Cb * L ^ 2) * s ^ 2) + K) *
              (T / (N : ℝ)) ^ (min 1 (p / 2)) +
            (meanCellDefect fairM / 2 +
              (Real.sqrt (Real.sqrt (648 + 32768 * Cm * L ^ 4)) * s) /
                (N : ℝ) ^ 2) ^ 2)) := by
  dsimp only
  let hν0 : 0 < ν := by linarith
  let hfinite := actualOddFiniteField D E hradius
  let U := squareRect Ncell hNcell
  let fairM := fairPhaseMeanCellMatrix D
    (cumulativeAugmentedFaceField D hfinite Ncut) hNcell ν hν0
  let s := meanCellInverseFlux fairM
  obtain ⟨hd₀, _hq, hνs, _hM⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    D hfinite hreflect htrans hrev Ncut hNcell ν hν0
  have hNpos : 0 < N := hN.pos
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hNpos
  have hUm : Odd U.m := by change Odd Ncell; exact hcellOdd
  have hUn : Odd U.n := by change Odd Ncell; exact hcellOdd
  obtain ⟨Cb, hCb, hbase⟩ :=
    coherent_native_normalizedCellQuadratic_contiguous_centered_uniform_unit_bound
      D E hradius hcross S L hL Ncut σ U θ hUm hUn x₀ ν s hν hνs t hts hscale
  obtain ⟨Cm, hCm, hmean⟩ := coherent_abs_cumulativeNormalizedMean_contiguousGrid_sub_one_le
    D E hradius hcross S hreflect htrans hrev L hL Ncut hNcell hcellOdd σ θ x₀
    hN ν hν t hts hscale
  refine ⟨Cb, Cm, hCb, hCm, ?_⟩
  intro hfar
  let Kb := (18 + 128 * Cb * L ^ 2) * s ^ 2
  let η := meanCellDefect fairM / 2 +
    (Real.sqrt (Real.sqrt (648 + 32768 * Cm * L ^ 4)) * s) / (N : ℝ) ^ 2
  have hKb : 0 ≤ Kb := by dsimp only [Kb]; positivity
  have hη : 0 ≤ η := by
    dsimp only [η]
    have hs : 0 ≤ s := le_trans (by linarith : (0 : ℝ) ≤ ν) hνs
    positivity
  have hbase' : ∀ Q : Datum2, ‖Q‖ = 1 → ∀ q : Fin N × Fin N,
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ
        (normalizedUnitCellQuadratic U ν hν0 t Q)
        (cumulativeCellContiguousGrid U (N := N) x₀ q) ω -
        cumulativeCellObservableMean D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν0 t Q)
          (cumulativeCellContiguousGrid U (N := N) x₀ q)) ^ 2 ∂D.π) ≤ Kb + K := by
    intro Q hQ q
    exact (hbase Q hQ q).trans (le_add_of_nonneg_right hK)
  have hfar' : ∀ Q : Datum2, ‖Q‖ = 1 → ∀ q q', q' ∉ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν0 t Q)
          (cumulativeCellContiguousGrid U (N := N) x₀ q) ω -
          cumulativeCellObservableMean D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν0 t Q)
            (cumulativeCellContiguousGrid U (N := N) x₀ q)) *
        (cumulativeCellObservable D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν0 t Q)
          (cumulativeCellContiguousGrid U (N := N) x₀ q') ω -
          cumulativeCellObservableMean D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν0 t Q)
            (cumulativeCellContiguousGrid U (N := N) x₀ q')) ∂D.π) ≤
        (Kb + K) * (T / (d : ℝ)) ^ p := by
    intro Q hQ q q' hf
    have hd0 : 0 ≤ T / (d : ℝ) := by
      have hdpos : 0 < (d : ℝ) := by
        have hprod : 1 ≤ (N : ℝ) * T := one_le_mul_of_one_le_of_one_le hN₁ hT
        have hs : 1 ≤ Real.sqrt ((N : ℝ) * T) := by
          have h := Real.sqrt_le_sqrt hprod
          simpa using h
        linarith
      exact div_nonneg (by linarith) hdpos.le
    exact (hfar Q hQ q q' hf).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hKb)
        (Real.rpow_nonneg hd0 p))
  have hout := integral_normalizedCellCoarse_contiguousGridAverage_sub_id_sq_le
    D hfinite Ncut σ U θ hNpos hN₁ x₀ d hT hTN hp hd hd' ν hν0 t hη
    hbase' hmean hfar'
  exact hout

end
end SquareIce.ComponentBandBridge.O3ContiguousCellMatrixMoment
