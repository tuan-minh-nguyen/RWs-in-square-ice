/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ChangingCellSmallMixing

/-!
# Matrix polarization of normalized actual-cell small mixing

The scalar near/far estimate is applied to every unit datum of the literal
finite average of normalized cell matrices.  Symmetry and the existing finite
orthonormal-basis polarization then give the genuine continuous-linear-map
operator-norm second moment.  The base moment, far covariance and canonical
mean-defect bounds remain explicit hypotheses for every unit datum.

The changed-cutoff gauge/good-event errors and the full manuscript `celnewl2`
rate are not asserted here.
-/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ActualCellMixingAverage
open SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation
open SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment
open SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
open SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment
open SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect
open SquareIce.CellAveraging

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The literal normalized cell matrix averaged over the explicit cell-period
grid.  The scalar factor is outside the finite sum of continuous linear maps. -/
noncomputable def normalizedCellCoarse_periodicGridAverage
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (x₀ : Lattice) (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (ω : Environment) : Datum2 →L[ℝ] Datum2 :=
  (((N : ℝ) ^ 2)⁻¹) • ∑ q : Fin N × Fin N,
    normalizedCellCoarse U
      (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite Ncut)
        U ((ω, σ), θ) (cumulativeCellPeriodicGrid U (N := N) x₀ q)) ν hν t

/-- Quadratic forms commute exactly with the finite matrix average. -/
theorem normalizedCellCoarse_periodicGridAverage_quadratic
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (x₀ : Lattice) (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (Q : Datum2) (ω : Environment) :
    inner ℝ Q (normalizedCellCoarse_periodicGridAverage
      D hfinite Ncut σ U θ (N := N) x₀ ν hν t ω Q) =
      (((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
        cumulativeCellObservable D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν t Q)
          (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω := by
  simp only [normalizedCellCoarse_periodicGridAverage,
    smul_apply, sum_apply,
    real_inner_smul_right, inner_sum, cumulativeCellObservable,
    normalizedUnitCellQuadratic]

/-- The unit-datum quadratic error is exactly the scalar average of the cell
errors.  In particular the identity is not replaced by a desired zero mean. -/
theorem normalizedCellCoarse_periodicGridAverage_sub_id_quadratic
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (x₀ : Lattice) (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    {Q : Datum2} (hQ : ‖Q‖ = 1) (ω : Environment) :
    inner ℝ Q ((normalizedCellCoarse_periodicGridAverage
      D hfinite Ncut σ U θ (N := N) x₀ ν hν t ω -
        ContinuousLinearMap.id ℝ Datum2) Q) =
      (((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
        (cumulativeCellObservable D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν t Q)
          (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - 1) := by
  have hraw := normalizedCellCoarse_periodicGridAverage_quadratic
    D hfinite Ncut σ U θ (N := N) x₀ ν hν t Q ω
  have herr : inner ℝ Q ((normalizedCellCoarse_periodicGridAverage
      D hfinite Ncut σ U θ (N := N) x₀ ν hν t ω -
        ContinuousLinearMap.id ℝ Datum2) Q) =
      inner ℝ Q (normalizedCellCoarse_periodicGridAverage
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

private theorem integrable_cumulativeCellObservable_matrix_aux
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

/-- The mean of the averaged matrix error at a unit datum is the actual
canonical scalar mean defect. -/
theorem integral_normalizedCellCoarse_periodicGridAverage_sub_id_quadratic
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (x₀ : Lattice) (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    {Q : Datum2} (hQ : ‖Q‖ = 1) :
    (∫ ω, inner ℝ Q ((normalizedCellCoarse_periodicGridAverage
      D hfinite Ncut σ U θ (N := N) x₀ ν hν t ω -
        ContinuousLinearMap.id ℝ Datum2) Q) ∂D.π) =
      cumulativeCellObservableMean D hfinite Ncut σ U θ
        (normalizedUnitCellQuadratic U ν hν t Q) x₀ - 1 := by
  let F := normalizedUnitCellQuadratic U ν hν t Q
  let M := cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀
  have hrawInt (q : Fin N × Fin N) :=
    integrable_cumulativeCellObservable_matrix_aux D hfinite Ncut σ U θ F
      (cumulativeCellPeriodicGrid U (N := N) x₀ q)
  have hqmean (q : Fin N × Fin N) :
      (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F
        (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω ∂D.π) = M := by
    exact cumulativeCellObservableMean_periodicGrid
      D hfinite Ncut σ U θ x₀ F q
  simp_rw [normalizedCellCoarse_periodicGridAverage_sub_id_quadratic
    D hfinite Ncut σ U θ hN x₀ ν hν t hQ]
  rw [integral_const_mul, integral_finsetSum Finset.univ]
  · calc
      (((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
          ∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F
            (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - 1) ∂D.π =
          (((N : ℝ) ^ 2)⁻¹) * ∑ _q : Fin N × Fin N, (M - 1) := by
        congr 1
        apply Finset.sum_congr rfl
        intro q _hq
        rw [integral_sub (hrawInt q) (integrable_const 1), hqmean q]
        simp
      _ = M - 1 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_prod, Fintype.card_fin]
        have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        field_simp [hn]
        push_cast
        ring
  · intro q _hq
    exact (hrawInt q).sub (integrable_const 1)

/-- Matrix polarization of the accepted scalar sharp-mixing estimate.  Every
statistical premise is stated uniformly for all unit data, with one base
constant `K`; no matrix gauge, good event or far-covariance estimate is added. -/
theorem integral_normalizedCellCoarse_periodicGridAverage_sub_id_sq_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (hN₁ : 1 ≤ (N : ℝ)) (x₀ : Lattice) (d : ℕ)
    {T p K η : ℝ} (hT : 1 ≤ T) (hTN : T ≤ (N : ℝ)) (hp : 0 ≤ p)
    (hd : Real.sqrt ((N : ℝ) * T) ≤ (d : ℝ))
    (hd' : (d : ℝ) ≤ Real.sqrt ((N : ℝ) * T) + 1)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (hη : 0 ≤ η)
    (hbase : ∀ Q : Datum2, ‖Q‖ = 1 →
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ
        (normalizedUnitCellQuadratic U ν hν t Q) x₀ ω -
        cumulativeCellObservableMean D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν t Q) x₀) ^ 2 ∂D.π) ≤ K)
    (hmean : ∀ Q : Datum2, ‖Q‖ = 1 →
      |cumulativeCellObservableMean D hfinite Ncut σ U θ
        (normalizedUnitCellQuadratic U ν hν t Q) x₀ - 1| ≤ η)
    (hfar : ∀ Q : Datum2, ‖Q‖ = 1 → ∀ q q', q' ∉ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν t Q)
          (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω -
          cumulativeCellObservableMean D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν t Q) x₀) *
        (cumulativeCellObservable D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν t Q)
          (cumulativeCellPeriodicGrid U (N := N) x₀ q') ω -
          cumulativeCellObservableMean D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν t Q) x₀) ∂D.π) ≤
        K * (T / (d : ℝ)) ^ p) :
    (∫ ω, ‖normalizedCellCoarse_periodicGridAverage
      D hfinite Ncut σ U θ (N := N) x₀ ν hν t ω -
        ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂D.π) ≤
      256 * (26 * K * (T / (N : ℝ)) ^ (min 1 (p / 2)) + η ^ 2) := by
  let A : Environment → Datum2 →L[ℝ] Datum2 := fun ω =>
    normalizedCellCoarse_periodicGridAverage D hfinite Ncut σ U θ (N := N) x₀ ν hν t ω
  have hA (ω : Environment) :
      ((A ω : Datum2 →L[ℝ] Datum2) : Datum2 →ₗ[ℝ] Datum2).IsSymmetric := by
    apply LinearMap.IsSymmetric.smul (star_trivial _)
    rw [ContinuousLinearMap.toLinearMap_sum]
    apply LinearMap.isSymmetric_sum
    intro q _hq
    exact normalizedCellCoarse_isSymmetric U _ ν hν t
  have hmeanVal {Q : Datum2} (hQ : ‖Q‖ = 1) :
      (∫ ω, inner ℝ Q ((A ω - ContinuousLinearMap.id ℝ Datum2) Q) ∂D.π) =
        cumulativeCellObservableMean D hfinite Ncut σ U θ
          (normalizedUnitCellQuadratic U ν hν t Q) x₀ - 1 := by
    exact integral_normalizedCellCoarse_periodicGridAverage_sub_id_quadratic
      D hfinite Ncut σ U θ hN x₀ ν hν t hQ
  have hcenterId {Q : Datum2} (hQ : ‖Q‖ = 1) (ω : Environment) :
      inner ℝ Q ((A ω - ContinuousLinearMap.id ℝ Datum2) Q) -
          ∫ a, inner ℝ Q ((A a - ContinuousLinearMap.id ℝ Datum2) Q) ∂D.π =
        (((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν t Q)
            (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω -
            cumulativeCellObservableMean D hfinite Ncut σ U θ
              (normalizedUnitCellQuadratic U ν hν t Q) x₀) := by
    rw [hmeanVal hQ]
    change inner ℝ Q ((normalizedCellCoarse_periodicGridAverage
      D hfinite Ncut σ U θ (N := N) x₀ ν hν t ω -
        ContinuousLinearMap.id ℝ Datum2) Q) - (_ - 1) = _
    rw [normalizedCellCoarse_periodicGridAverage_sub_id_quadratic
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
    constructor
    · simp_rw [show ∀ ω, inner ℝ Q ((A ω - ContinuousLinearMap.id ℝ Datum2) Q) =
          (((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
            (cumulativeCellObservable D hfinite Ncut σ U θ
              (normalizedUnitCellQuadratic U ν hν t Q)
              (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - 1) from
        fun ω => normalizedCellCoarse_periodicGridAverage_sub_id_quadratic
          D hfinite Ncut σ U θ hN x₀ ν hν t hQ ω]
      exact Integrable.const_mul (integrable_finsetSum _ fun q _hq =>
        (integrable_cumulativeCellObservable_matrix_aux D hfinite Ncut σ U θ _
          (cumulativeCellPeriodicGrid U (N := N) x₀ q)).sub (integrable_const 1)) _
    · simp_rw [show ∀ ω, inner ℝ Q ((A ω - ContinuousLinearMap.id ℝ Datum2) Q) =
          (((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
            (cumulativeCellObservable D hfinite Ncut σ U θ
              (normalizedUnitCellQuadratic U ν hν t Q)
              (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - 1) from
        fun ω => normalizedCellCoarse_periodicGridAverage_sub_id_quadratic
          D hfinite Ncut σ U θ hN x₀ ν hν t hQ ω]
      rw [show (fun ω => ((((N : ℝ) ^ 2)⁻¹) * ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ
            (normalizedUnitCellQuadratic U ν hν t Q)
            (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - 1)) ^ 2) =
        fun ω => (((N : ℝ) ^ 2)⁻¹) ^ 2 *
          ∑ q : Fin N × Fin N, ∑ q' : Fin N × Fin N,
            (cumulativeCellObservable D hfinite Ncut σ U θ
              (normalizedUnitCellQuadratic U ν hν t Q)
              (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - 1) *
            (cumulativeCellObservable D hfinite Ncut σ U θ
              (normalizedUnitCellQuadratic U ν hν t Q)
              (cumulativeCellPeriodicGrid U (N := N) x₀ q') ω - 1) from by
        funext ω
        rw [mul_pow, pow_two (∑ q : Fin N × Fin N, _), Finset.sum_mul_sum]]
      exact Integrable.const_mul (integrable_finsetSum _ fun q _hq =>
        integrable_finsetSum _ fun q' _hq' =>
          integrable_cumulativeCellObservable_centered_mul D hfinite Ncut σ U θ _
            (cumulativeCellPeriodicGrid U (N := N) x₀ q)
            (cumulativeCellPeriodicGrid U (N := N) x₀ q') 1 1) _
  have hcenter : ∀ Q : Datum2, ‖Q‖ = 1 →
      (∫ ω, (inner ℝ Q ((A ω - ContinuousLinearMap.id ℝ Datum2) Q) -
        ∫ a, inner ℝ Q ((A a - ContinuousLinearMap.id ℝ Datum2) Q) ∂D.π) ^ 2 ∂D.π) ≤
          26 * K * (T / (N : ℝ)) ^ (min 1 (p / 2)) := by
    intro Q hQ
    simp_rw [hcenterId hQ]
    exact integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_power_far
      D hfinite Ncut σ U θ hN x₀ (normalizedUnitCellQuadratic U ν hν t Q)
      (cumulativeCellObservableMean D hfinite Ncut σ U θ
        (normalizedUnitCellQuadratic U ν hν t Q) x₀) d (hbase Q hQ)
      hN₁ hT hTN hp hd hd' (hfar Q hQ)
  have hmeanMatrix : ∀ Q : Datum2, ‖Q‖ = 1 →
      |∫ ω, inner ℝ Q ((A ω - ContinuousLinearMap.id ℝ Datum2) Q) ∂D.π| ≤ η := by
    intro Q hQ
    rw [hmeanVal hQ]
    exact hmean Q hQ
  have hout := integral_clm_norm_sub_id_sq_le_of_unit_statistics
    D.π datum2Basis A hA hη hInt hcenter hmeanMatrix
  norm_num at hout
  exact hout

/-- One corrected-coherent local moment constant works for every normalized
unit datum.  This uniformity is what permits the subsequent matrix polarization;
it does not make the rough local bound small. -/
theorem coherent_native_normalizedCellQuadratic_centeredAtMean_uniform_unit_bound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x₀ : Lattice) (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (t : ℝ) (hts : t ^ 2 = s⁻¹) (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : Datum2, ‖Q‖ = 1 →
      (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ (normalizedUnitCellQuadratic U ν (by linarith) t Q) x₀ ω -
        cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
          Ncut σ U θ (normalizedUnitCellQuadratic U ν (by linarith) t Q) x₀) ^ 2
        ∂D.π) ≤ (18 + 128 * C * L ^ 2) * s ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := coherent_exists_cumulativeOriginalNormalizedValue_even_bound
    D E hradius hcross S 2 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro Q hQ
  let hfinite := actualOddFiniteField D E hradius
  let hν0 : 0 < ν := by linarith
  let F : (Face U → ℝ) → ℝ := normalizedUnitCellQuadratic U ν hν0 t Q
  let P : Datum2 := datumDiagonalScale t Q
  let K : ℝ := (18 + 128 * C * L ^ 2) * s ^ 2
  have hs0 : 0 < s := by linarith
  have htinv : (t⁻¹) ^ 2 = s := by simp [inv_pow, hts]
  have hpiece : ‖WithLp.fst Q‖ ^ 2 ≤ 1 ∧ ‖WithLp.snd Q‖ ^ 2 ≤ 1 := by
    have hf := WithLp.norm_fst_le (EuclideanSpace ℝ (Fin 2)) Q
    have hq := WithLp.norm_snd_le (EuclideanSpace ℝ (Fin 2)) Q
    rw [hQ] at hf hq
    exact ⟨by simpa using (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hf,
      by simpa using (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hq⟩
  have hpP : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹ := by
    change ‖t • WithLp.fst Q‖ ^ 2 ≤ s⁻¹
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hts]
    calc
      s⁻¹ * ‖WithLp.fst Q‖ ^ 2 ≤ s⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hpiece.1 (inv_nonneg.mpr hs0.le)
      _ = s⁻¹ := mul_one _
  have hqP : ‖WithLp.snd P‖ ^ 2 ≤ s := by
    change ‖t⁻¹ • WithLp.snd Q‖ ^ 2 ≤ s
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, htinv]
    calc
      s * ‖WithLp.snd Q‖ ^ 2 ≤ s * 1 :=
        mul_le_mul_of_nonneg_left hpiece.2 hs0.le
      _ = s := mul_one _
  let G := cumulativeAugmentedFaceField D hfinite Ncut
  have hrange : ∀ σ x, (Set.range (fun ω => G.toFun (ω, σ) x)).Finite :=
    cumulativeNormalized_finiteRange D hfinite Ncut
  let A := phaseCellDataFixedMapOfFiniteRange G hrange σ U θ x₀
  have hface (z : Rect.Face U) : (∫ ω, A.toFun ω z ^ 4 ∂D.π) ≤
      C * (Ncut + 1 : ℝ) ^ 2 := by
    change (∫ ω, ((cumulativeNormalizedPhaseField D hfinite Ncut).toFun σ ω
      (cellAnchor U θ x₀ + ((z.1.val : ℤ), (z.2.val : ℤ)))) ^ (2 * 2) ∂D.π) ≤ _
    rw [integral_cumulativePhase_even_eq_original]
    exact hbound Ncut _
  have hraw := integral_normalizedCoarse_sq_le
    D.π U A ν s hν hνs P hpP hqP hface
  have hN2 : (Ncut + 1 : ℝ) ^ 2 ≤ (L * s ^ 2) ^ 2 :=
    (sq_le_sq₀ (by positivity) (mul_nonneg hL (sq_nonneg s))).mpr hscale
  have hrawBound :
      (∫ ω, (inner ℝ P (CelisoDuality.cellCoarse U
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite Ncut)
          U ((ω, σ), θ) x₀) ν hν0 P)) ^ 2 ∂D.π) ≤ K := by
    calc
      _ ≤ 18 * s ^ 2 + 128 * (s⁻¹) ^ 2 * (C * (Ncut + 1 : ℝ) ^ 2) := hraw
      _ ≤ 18 * s ^ 2 + 128 * (s⁻¹) ^ 2 * (C * (L * s ^ 2) ^ 2) := by
        exact add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hN2 hC.le) (by positivity))
      _ = K := by
        dsimp only [K]
        field_simp [hs0.ne']
  have hrawNormalized :
      (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω ^ 2 ∂D.π) ≤ K := by
    simpa only [cumulativeCellObservable, F, normalizedUnitCellQuadratic,
      normalizedCellCoarse_quadratic, P, K, hfinite] using hrawBound
  have hcenter := integral_cumulativeCellObservable_centered_sq_le_raw
    D hfinite Ncut σ U θ F x₀
    (cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀) rfl
  exact hcenter.trans hrawNormalized

/-- Corrected-coherent native matrix small-mixing estimate.  Far signed
covariance and the canonical mean defect are still inputs, now uniformly for
all unit data.  The conclusion is the actual continuous-linear-map operator
norm of the explicit periodic-grid averaged matrix error. -/
theorem coherent_native_normalizedCellCoarse_periodicGridAverage_smallMixing
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (hN₁ : 1 ≤ (N : ℝ)) (x₀ : Lattice) (d : ℕ)
    (T p : ℝ) (hT : 1 ≤ T) (hTN : T ≤ (N : ℝ)) (hp : 0 ≤ p)
    (hd : Real.sqrt ((N : ℝ) * T) ≤ (d : ℝ))
    (hd' : (d : ℝ) ≤ Real.sqrt ((N : ℝ) * T) + 1)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (t : ℝ) (hts : t ^ 2 = s⁻¹) (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2)
    (η : ℝ) (hη : 0 ≤ η) :
    let hν0 : 0 < ν := by linarith
    ∃ C : ℝ, 0 < C ∧
      ((∀ Q : Datum2, ‖Q‖ = 1 →
        |cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
          Ncut σ U θ (normalizedUnitCellQuadratic U ν hν0 t Q) x₀ - 1| ≤ η) →
      ((∀ Q : Datum2, ‖Q‖ = 1 → ∀ q q', q' ∉ nearbyCells q d →
        (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
            Ncut σ U θ (normalizedUnitCellQuadratic U ν hν0 t Q)
            (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω -
            cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
              Ncut σ U θ (normalizedUnitCellQuadratic U ν hν0 t Q) x₀) *
          (cumulativeCellObservable D (actualOddFiniteField D E hradius)
            Ncut σ U θ (normalizedUnitCellQuadratic U ν hν0 t Q)
            (cumulativeCellPeriodicGrid U (N := N) x₀ q') ω -
            cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
              Ncut σ U θ (normalizedUnitCellQuadratic U ν hν0 t Q) x₀) ∂D.π) ≤
          ((18 + 128 * C * L ^ 2) * s ^ 2) * (T / (d : ℝ)) ^ p) →
        (∫ ω, ‖normalizedCellCoarse_periodicGridAverage
          D (actualOddFiniteField D E hradius) Ncut σ U θ (N := N)
            x₀ ν hν0 t ω - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂D.π) ≤
          256 * (26 * ((18 + 128 * C * L ^ 2) * s ^ 2) *
            (T / (N : ℝ)) ^ (min 1 (p / 2)) + η ^ 2))) := by
  dsimp only
  let hν0 : 0 < ν := by linarith
  obtain ⟨C, hC, hbase⟩ :=
    coherent_native_normalizedCellQuadratic_centeredAtMean_uniform_unit_bound
      D E hradius hcross S L hL Ncut σ U θ x₀ ν s hν hνs t hts hscale
  refine ⟨C, hC, ?_⟩
  intro hmean hfar
  exact integral_normalizedCellCoarse_periodicGridAverage_sub_id_sq_le
    D (actualOddFiniteField D E hradius) Ncut σ U θ hN hN₁ x₀ d
    hT hTN hp hd hd' ν hν0 t hη hbase hmean hfar

end
end SquareIce.ComponentBandBridge.O3ChangingCellMatrixMixing
