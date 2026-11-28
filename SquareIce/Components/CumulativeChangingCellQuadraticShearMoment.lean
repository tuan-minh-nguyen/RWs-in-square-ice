/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeChangingCellAddedSignResampling

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Interval second moments for the changing-cell quadratic shear

The mixed linear shear has added-sign cancellation.  The remaining quadratic
term is nonnegative and involves the square of the complete cutoff interval.
This module identifies that interval with the existing arbitrary-radius
second-moment carrier and retains the exact old-cell response.  The resulting
estimate has an explicit finite-cylinder response constant and the logarithmic
`bandJ` factor.  It is not a contraction or a vanishing assertion.
-/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellQuadraticShearMoment

open SquareIce Components InfiniteVolume
open SquareIce.TorusLimit
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.NativeAbsoluteBandKhintchineRate
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativePhysicalComparison
open InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.ActualNormalizedArbitraryBandMoments
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellAddedSignResampling
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CellGrid SquareIce.FiniteCell
open FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- Every arbitrary-radius cylinder with upper endpoint `2^N` is contained in
the full native cylinder through level `N`; no hypothesis on the lower
endpoint beyond the standing `1 ≤ R` is needed. -/
theorem intervalCylinder_subset_cumulativeTailCylinder_of_upper
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {R : ℝ} (hR : 1 ≤ R) (N : ℕ) (x : Lattice) :
    intervalCylinder D hfinite R ((2 : ℝ) ^ N) x ⊆
      cumulativeTailCylinder D hfinite N x := by
  intro i hi
  obtain ⟨j, hj, hi⟩ := Finset.mem_biUnion.mp hi
  have hp := BandMoments.two_pow_lt_of_mem_bandIndices hR hj
  have hjN : j < N := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hp
  exact dyadicCandidates_subset_cumulativeTailCylinder D hfinite
    (N := N) (n := j + 1) (by omega) x hi

/-- The exact original interval has an integrable square and inherits the
first source-energy moment bound.  The sum retains precisely levels
`M+1,...,N`; level zero and the old response are not altered. -/
theorem integrable_and_integral_originalCumulativeInterval_sq_le_of_source_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (x : Lattice)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs) :
    let f := fun ω => (∑ n ∈ Finset.Ico (M + 1) (N + 1),
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2
    Integrable f D.π ∧ 0 ≤ (∫ ω, f ω ∂D.π) ∧
      (∫ ω, f ω ∂D.π) ≤
        (ComponentSigns.oddDF 1 : ℝ) * Cs * (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N)) := by
  classical
  dsimp only
  let R : ℝ := (2 : ℝ) ^ M
  let L : ℝ := (2 : ℝ) ^ N
  let sI := intervalCylinder D hfinite R L x
  let sN := cumulativeTailCylinder D hfinite N x
  have hR : 1 ≤ R := by
    dsimp only [R]
    exact one_le_pow₀ (by norm_num)
  have hsub : sI ⊆ sN := by
    exact intervalCylinder_subset_cumulativeTailCylinder_of_upper
      D hfinite hR N x
  have hfield (ω : Environment) :
      normalizedBandBetween R L sI x ω =
        ∑ n ∈ Finset.Ico (M + 1) (N + 1),
          AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω := by
    calc
      normalizedBandBetween R L sI x ω = normalizedBandBetween R L sN x ω := by
        exact normalizedBandBetween_eq_of_subset D hfinite hR x hsub ω
      _ = _ := by
        exact normalizedBandBetween_pow_pow_eq_cumulativeInterval_of_cover
          D hfinite hMN sN x ω (fun n hn =>
            dyadicCandidates_subset_cumulativeTailCylinder D hfinite
              (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) x)
  have hint : Integrable (fun ω => normalizedBandBetween R L sI x ω ^ 2) D.π := by
    simpa only [mul_one] using
      (integrable_normalizedBandBetween_pow_two_mul D R L sI x 1)
  refine ⟨hint.congr (ae_of_all _ (fun ω => congrArg (· ^ 2) (hfield ω))), ?_, ?_⟩
  · exact integral_nonneg (fun ω => sq_nonneg _)
  · have hm := integral_normalizedBandBetween_le_of_source_bound
      D E hcross S hfinite (R := R) (L := L) hR (p := 1) (by omega) x Cs hCs
        (fun y j => by simpa only [pow_one] using hsource y j)
    simp only [mul_one, pow_one] at hm
    have heq : (∫ ω, normalizedBandBetween R L sI x ω ^ 2 ∂D.π) =
        ∫ ω, (∑ n ∈ Finset.Ico (M + 1) (N + 1),
          AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => congrArg (· ^ 2) (hfield ω))
    rw [← heq]
    exact hm.2

/-- Phase translation preserves the exact interval second moment.  The
same source-energy bound therefore applies to `cumulativeIntervalPhaseValue`
at every checkerboard phase, without changing its normalization. -/
theorem integrable_and_integral_cumulativeIntervalPhaseValue_sq_le_of_source_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (x : Lattice)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs) :
    let f := fun ω => cumulativeIntervalPhaseValue D hfinite M N σ x ω ^ 2
    Integrable f D.π ∧ 0 ≤ (∫ ω, f ω ∂D.π) ∧
      (∫ ω, f ω ∂D.π) ≤
        (ComponentSigns.oddDF 1 : ℝ) * Cs * (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N)) := by
  classical
  dsimp only
  let z := phaseAnchor σ
  let f₀ := fun ω => (∑ n ∈ Finset.Ico (M + 1) (N + 1),
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) (x - z) ω) ^ 2
  have horig := integrable_and_integral_originalCumulativeInterval_sq_le_of_source_bound
    D E hcross S hfinite hMN (x - z) Cs hCs hsource
  have hpoint (ω : Environment) :
      cumulativeIntervalPhaseValue D hfinite M N σ x ω =
        ∑ n ∈ Finset.Ico (M + 1) (N + 1),
          AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
            (x - z) (SquareIce.translate z ω) := by
    rfl
  have hcomp := (D.stationary z).integrable_comp_of_integrable horig.1
  have hint : Integrable (fun ω => cumulativeIntervalPhaseValue D hfinite M N σ x ω ^ 2) D.π := by
    apply hcomp.congr
    filter_upwards [] with ω
    exact congrArg (· ^ 2) (hpoint ω).symm
  have htrans := MeasurePreserving.integral_comp'
    (f := translateEquiv z) (D.stationary z) f₀
  have heq : (∫ ω, cumulativeIntervalPhaseValue D hfinite M N σ x ω ^ 2 ∂D.π) =
      ∫ ω, f₀ ω ∂D.π := by
    calc
      _ = ∫ ω, f₀ (SquareIce.translate z ω) ∂D.π := by
        apply integral_congr_ae
        filter_upwards [] with ω
        exact congrArg (· ^ 2) (hpoint ω)
      _ = _ := htrans
  refine ⟨hint, ?_, ?_⟩
  · rw [heq]
    exact horig.2.1
  · rw [heq]
    exact horig.2.2

/-- The deterministic old-cell response envelope on the common candidate
cylinder through `N`.  This is the variational height estimate with datum
`J = potentialShearDatum P`; it is deliberately finite-cylinder dependent. -/
noncomputable def cumulativeOldCellResponseBound
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (θ : GridOffset U) (x : Lattice)
    (ν : ℝ) (P : Datum2) : ℝ :=
  let s := changingCellSignCylinder D hfinite N U θ x
  let J := potentialShearDatum P
  ((ν + ν⁻¹) * (2 + 8 * (2 * (s.card : ℝ)) ^ 2) *
    (‖J‖ ^ 2 + ‖J‖ ^ 2)) / 2

/-- On the AE good common cylinder, the complete old phase cell has the above
variational response bound.  Every face is included in
`changingCellSignCylinder`; no clipped or bounded-cell surrogate is used. -/
theorem ae_abs_cumulativeOldCellPotentialResponse_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∀ᵐ ω ∂D.π,
      |inner ℝ (potentialShearDatum P)
        (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
          U ν hν θ x ω (potentialShearDatum P))| ≤
        cumulativeOldCellResponseBound D hfinite N U
          (θ - offsetCast U (phaseAnchor σ)) (x - phaseAnchor σ) ν P := by
  classical
  let z := phaseAnchor σ
  let θ' := θ - offsetCast U z
  let x' := x - z
  let s := changingCellSignCylinder D hfinite N U θ' x'
  let J := potentialShearDatum P
  have hgoodT : ∀ᵐ ω ∂D.π, GoodSeeds s (SquareIce.translate z ω) :=
    (D.stationary z).quasiMeasurePreserving.tendsto_ae.eventually
      (ae_goodSeeds D hfinite s)
  filter_upwards [hgoodT] with ω hgood
  have hcond := conditionalLowerCellData_actualComponentSigns
    D hfinite hMN U θ' x' hgood
  have hdata := cellFaceData_cumulativeOriginal_translate_phase
    D hfinite M σ U θ x ω
  have hδ : ∀ f, |conditionalLowerCellData ((2 : ℝ) ^ M) s hgood U θ' x'
      (actualComponentSigns hgood) f| ≤ 2 * (s.card : ℝ) := by
    intro f
    exact abs_conditionalNormalizedBandBetween_le
      0 ((2 : ℝ) ^ M) s hgood _ (actualComponentSigns hgood)
  have hresp := cellCoarse_abs_inner_le_variational_height_bound U
    (conditionalLowerCellData ((2 : ℝ) ^ M) s hgood U θ' x'
      (actualComponentSigns hgood)) hδ ν hν J J
  change |inner ℝ J (CelisoDuality.cellCoarse U
    (cellFaceData U θ x (fun y => cumulativeNormalizedPhaseObservable D hfinite M σ y ω))
      ν hν J)| ≤ cumulativeOldCellResponseBound D hfinite N U θ' x' ν P
  rw [← hdata, ← hcond]
  exact hresp

/-- **Protected quadratic-shear expectation estimate.**  On the literal
cell-constant event, the nonnegative `c²` term is bounded by the explicit old
cell envelope times the complete phase interval's second moment.  The bound
contains no product-factorization assumption and no discarded cell face. -/
theorem integral_protective_cumulativeInterval_quadraticShear_bounds
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs) :
    let J := potentialShearDatum P
    let c := fun ω => cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω
    let q := fun ω => inner ℝ J
      (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
        U ν hν θ x ω J)
    (0 ≤ ∫ ω, {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
        (fun ω => c ω ^ 2 * q ω) ω ∂D.π) ∧
    (∫ ω, {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}.indicator
        (fun ω => c ω ^ 2 * q ω) ω ∂D.π) ≤
      cumulativeOldCellResponseBound D hfinite N U
          (θ - offsetCast U (phaseAnchor σ)) (x - phaseAnchor σ) ν P *
        ((ComponentSigns.oddDF 1 : ℝ) * Cs *
          (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))) := by
  classical
  dsimp only
  let J := potentialShearDatum P
  let c := fun ω => cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω
  let q := fun ω => inner ℝ J
    (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
      U ν hν θ x ω J)
  let A := {ω | CumulativeCellConstantBetween D hfinite M N σ U θ x ω}
  let K := cumulativeOldCellResponseBound D hfinite N U
    (θ - offsetCast U (phaseAnchor σ)) (x - phaseAnchor σ) ν P
  let C₂ := (ComponentSigns.oddDF 1 : ℝ) * Cs *
    (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N))
  change (0 ≤ ∫ ω, A.indicator (fun ω => c ω ^ 2 * q ω) ω ∂D.π) ∧
    (∫ ω, A.indicator (fun ω => c ω ^ 2 * q ω) ω ∂D.π) ≤ K * C₂
  have hc := integrable_and_integral_cumulativeIntervalPhaseValue_sq_le_of_source_bound
    D E hcross S hfinite hMN σ (cellAnchor U θ x) Cs hCs hsource
  have hcint : Integrable (fun ω => c ω ^ 2) D.π := hc.1
  have hK : 0 ≤ K := by
    dsimp only [K, cumulativeOldCellResponseBound]
    positivity
  have hq_nonneg (ω : Environment) : 0 ≤ q ω := by
    change 0 ≤ inner ℝ J (CelisoDuality.cellCoarse U
      (cellFaceData U θ x (fun y => cumulativeNormalizedPhaseObservable D hfinite M σ y ω))
        ν hν J)
    exact CelisoDuality.cellCoarse_quadratic_nonneg U _ ν hν J
  have hq_upper : ∀ᵐ ω ∂D.π, q ω ≤ K := by
    filter_upwards [ae_abs_cumulativeOldCellPotentialResponse_le
      D hfinite hMN σ U θ x ν hν P] with ω hω
    exact (le_abs_self (q ω)).trans hω
  have hleft_nonneg (ω : Environment) : 0 ≤ A.indicator (fun ω => c ω ^ 2 * q ω) ω := by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      exact mul_nonneg (sq_nonneg _) (hq_nonneg ω)
    · simp [Set.indicator_of_notMem hω]
  have hleft_le : A.indicator (fun ω => c ω ^ 2 * q ω) ≤ᵐ[D.π]
      fun ω => K * c ω ^ 2 := by
    filter_upwards [hq_upper] with ω hω
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA]
      calc
        c ω ^ 2 * q ω ≤ c ω ^ 2 * K := mul_le_mul_of_nonneg_left hω (sq_nonneg _)
        _ = K * c ω ^ 2 := by ring
    · rw [Set.indicator_of_notMem hωA]
      exact mul_nonneg hK (sq_nonneg _)
  refine ⟨integral_nonneg hleft_nonneg, ?_⟩
  calc
    (∫ ω, A.indicator (fun ω => c ω ^ 2 * q ω) ω ∂D.π) ≤
        ∫ ω, K * c ω ^ 2 ∂D.π := by
      exact integral_mono_of_nonneg (ae_of_all _ hleft_nonneg)
        (hcint.const_mul K) hleft_le
    _ = K * ∫ ω, c ω ^ 2 ∂D.π := by rw [integral_const_mul]
    _ ≤ K * C₂ := mul_le_mul_of_nonneg_left hc.2.2 hK

end
end SquareIce.ComponentBandBridge.CumulativeChangingCellQuadraticShearMoment
