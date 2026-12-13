import SquareIce.Components.CellSymmetry.AEFourfoldMeanCellAssembly

/-!
# Changing-cell transport from the fourfold law to the legacy law

The fourfold mean-cell response on one symmetrized environment law controls
all entries of the original, unsymmetrized response. The comparison uses the
same actual AE band, phase anchor, square and positive cell weight throughout.
It is an entrywise covariance estimate, not an identification of the two laws
and not a physical small-mass response estimate.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEFourfoldChangingCell

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoTranspose.DihedralObservable
open SquareIce.CelisoDuality.AEFourfoldMeanCell
open TorusLimit

noncomputable section

local instance changingCellNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance changingCellNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

local instance changingCellOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Positive-semidefinite Young bound for an actual finite-cell coarse form. -/
theorem cellCoarse_abs_inner_le_half (U : Rect) (h : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    |inner ℝ P (CelisoDuality.cellCoarse U h ν hν Q)| ≤
      (inner ℝ P (CelisoDuality.cellCoarse U h ν hν P) +
        inner ℝ Q (CelisoDuality.cellCoarse U h ν hν Q)) / 2 := by
  let C := CelisoDuality.cellCoarse U h ν hν
  have hsymm : inner ℝ P (C Q) = inner ℝ Q (C P) := by
    calc
      inner ℝ P (C Q) = inner ℝ (C Q) P := real_inner_comm _ _
      _ = inner ℝ Q (C P) :=
        Response.coarseOperator_isSymmetric ν hν (Rect.streamOperator U h)
          (datumConstant U) (Rect.potZero U) (Rect.solZero U) Q P
  have hm := CelisoDuality.cellCoarse_quadratic_nonneg U h ν hν (P - Q)
  have hp := CelisoDuality.cellCoarse_quadratic_nonneg U h ν hν (P + Q)
  change 0 ≤ inner ℝ (P - Q) (C (P - Q)) at hm
  change 0 ≤ inner ℝ (P + Q) (C (P + Q)) at hp
  simp only [map_sub, map_add, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right] at hm hp
  rw [← hsymm] at hm hp
  change |inner ℝ P (C Q)| ≤ _
  apply abs_le.mpr
  constructor <;> nlinarith

private lemma integrable_phase_observable_inner {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {μ : Measure Environment} [IsFiniteMeasure μ]
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice) (P Q : Datum2) :
    Integrable (fun ω => inner ℝ P
      (observableCoarse (phaseObservable B σ) U ν hν θ x ω Q)) μ := by
  exact (AEMeanCell.phaseCellDataFixedMap B σ U θ x).integrable_comp
    (fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν Q))

/-- The original response covariance is bounded by its two diagonal forms,
with no law-symmetry assumption. -/
theorem centreResponse_abs_le_half_quadratics {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (μ : Measure Environment) [IsFiniteMeasure μ]
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    |centreResponse μ (phaseObservable B σ) hN ν hν P Q| ≤
      (centreResponse μ (phaseObservable B σ) hN ν hν P P +
        centreResponse μ (phaseObservable B σ) hN ν hν Q Q) / 2 := by
  let U := squareRect N hN
  let H := phaseObservable B σ
  let e : GridOffset U → Environment → ℝ := fun θ ω =>
    inner ℝ P (observableCoarse H U ν hν θ 0 ω Q)
  let A : GridOffset U → Environment → ℝ := fun θ ω =>
    inner ℝ P (observableCoarse H U ν hν θ 0 ω P)
  let C : GridOffset U → Environment → ℝ := fun θ ω =>
    inner ℝ Q (observableCoarse H U ν hν θ 0 ω Q)
  have he (θ : GridOffset U) : Integrable (e θ) μ :=
    integrable_phase_observable_inner B σ U ν hν θ 0 P Q
  have hA (θ : GridOffset U) : Integrable (A θ) μ :=
    integrable_phase_observable_inner B σ U ν hν θ 0 P P
  have hC (θ : GridOffset U) : Integrable (C θ) μ :=
    integrable_phase_observable_inner B σ U ν hν θ 0 Q Q
  have hinner (θ : GridOffset U) :
      |∫ ω, e θ ω ∂μ| ≤ ((∫ ω, A θ ω ∂μ) + ∫ ω, C θ ω ∂μ) / 2 := by
    calc
      |∫ ω, e θ ω ∂μ| ≤ ∫ ω, |e θ ω| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (e θ)
      _ ≤ ∫ ω, (A θ ω + C θ ω) / 2 ∂μ := by
        apply integral_mono_ae (he θ).abs (((hA θ).add (hC θ)).div_const 2)
        exact ae_of_all _ (fun ω => cellCoarse_abs_inner_le_half U
          (cellFaceData U θ 0 (fun y => H y ω)) ν hν P Q)
      _ = ((∫ ω, A θ ω ∂μ) + ∫ ω, C θ ω ∂μ) / 2 := by
        rw [integral_div, integral_add (hA θ) (hC θ)]
  have hout : (∫ θ, |∫ ω, e θ ω ∂μ| ∂offsetLaw U) ≤
      ∫ θ, ((∫ ω, A θ ω ∂μ) + ∫ ω, C θ ω ∂μ) / 2 ∂offsetLaw U := by
    exact integral_mono_ae Integrable.of_finite Integrable.of_finite
      (ae_of_all _ hinner)
  calc
    |centreResponse μ H hN ν hν P Q| = |∫ θ, ∫ ω, e θ ω ∂μ ∂offsetLaw U| := rfl
    _ ≤ ∫ θ, |∫ ω, e θ ω ∂μ| ∂offsetLaw U := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun θ => ∫ ω, e θ ω ∂μ)
    _ ≤ ∫ θ, ((∫ ω, A θ ω ∂μ) + ∫ ω, C θ ω ∂μ) / 2 ∂offsetLaw U := hout
    _ = (centreResponse μ H hN ν hν P P +
        centreResponse μ H hN ν hν Q Q) / 2 := by
      rw [integral_div, integral_add Integrable.of_finite Integrable.of_finite]
      rfl

/-- One original diagonal response has the explicit sixteenfold loss when
passing to any law dominating one sixteenth of the original law. -/
theorem centreResponse_quadratic_le_sixteen {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {μ η : Measure Environment}
    [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hmeasure : (16 : ℝ≥0∞)⁻¹ • μ ≤ η)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    centreResponse μ (phaseObservable B σ) hN ν hν P P ≤
      16 * centreResponse η (phaseObservable B σ) hN ν hν P P := by
  let U := squareRect N hN
  let H := phaseObservable B σ
  let A : GridOffset U → Environment → ℝ := fun θ ω =>
    inner ℝ P (observableCoarse H U ν hν θ 0 ω P)
  have hη (θ : GridOffset U) : Integrable (A θ) η :=
    integrable_phase_observable_inner B σ U ν hν θ 0 P P
  have hinner (θ : GridOffset U) :
      (∫ ω, A θ ω ∂μ) ≤ 16 * ∫ ω, A θ ω ∂η := by
    have hm := integral_mono_measure hmeasure
      (ae_of_all _ (fun ω => CelisoDuality.cellCoarse_quadratic_nonneg U
        (cellFaceData U θ 0 (fun y => H y ω)) ν hν P)) (hη θ)
    rw [integral_smul_measure] at hm
    norm_num at hm
    change (1 / 16 : ℝ) * (∫ ω, A θ ω ∂μ) ≤ ∫ ω, A θ ω ∂η at hm
    nlinarith
  calc
    centreResponse μ H hN ν hν P P = ∫ θ, ∫ ω, A θ ω ∂μ ∂offsetLaw U := rfl
    _ ≤ ∫ θ, 16 * ∫ ω, A θ ω ∂η ∂offsetLaw U := by
      exact integral_mono_ae Integrable.of_finite Integrable.of_finite
        (ae_of_all _ hinner)
    _ = 16 * centreResponse η H hN ν hν P P := by
      rw [integral_const_mul]
      rfl

/-- A diagonal response is nonnegative for each of the four actual orbit
representatives, without imposing any invariance of the integrated law. -/
theorem centreResponse_orbit_quadratic_nonneg (μ : Measure Environment)
    (H : FaceObservable) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    0 ≤ centreResponse μ H hN ν hν P P ∧
    0 ≤ centreResponse μ (reflectObservable H) hN ν hν P P ∧
    0 ≤ centreResponse μ (transposeObservable H) hN ν hν P P ∧
    0 ≤ centreResponse μ (transposeObservable (reflectObservable H)) hN ν hν P P := by
  have hnonneg (K : FaceObservable) :
      0 ≤ centreResponse μ K hN ν hν P P := by
    unfold centreResponse
    apply integral_nonneg
    intro θ
    apply integral_nonneg
    intro ω
    exact CelisoDuality.cellCoarse_quadratic_nonneg (squareRect N hN)
      (cellFaceData (squareRect N hN) θ 0 (fun y => K y ω)) ν hν P
  exact ⟨hnonneg H, hnonneg _, hnonneg _, hnonneg _⟩

/-- Retaining only the original representative loses exactly a factor four
relative to the four-observable diagonal response. -/
theorem centreResponse_le_four_orbitMean (μ : Measure Environment)
    (H : FaceObservable) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    centreResponse μ H hN ν hν P P ≤
      4 * observableOrbitMean μ H hN ν hν P P := by
  obtain ⟨h0, hR, hT, hQ⟩ := centreResponse_orbit_quadratic_nonneg μ H hN ν hν P
  unfold observableOrbitMean
  linarith

/-- Uniform changing-cell covariance transport from the original law to the
fourfold response on the augmented law. The only measure premise is the
explicit one-sixteenth domination; no symmetry of the original law is used. -/
theorem legacy_covariance_le_thirtytwo_orbitMean {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {μ η : Measure Environment}
    [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hmeasure : (16 : ℝ≥0∞)⁻¹ • μ ≤ η)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    |centreResponse μ (phaseObservable B σ) hN ν hν P Q| ≤
      32 * (observableOrbitMean η (phaseObservable B σ) hN ν hν P P +
        observableOrbitMean η (phaseObservable B σ) hN ν hν Q Q) := by
  let H := phaseObservable B σ
  have hc := centreResponse_abs_le_half_quadratics B μ σ hN ν hν P Q
  have hp16 := centreResponse_quadratic_le_sixteen B hmeasure σ hN ν hν P
  have hq16 := centreResponse_quadratic_le_sixteen B hmeasure σ hN ν hν Q
  have hp4 := centreResponse_le_four_orbitMean η H hN ν hν P
  have hq4 := centreResponse_le_four_orbitMean η H hN ν hν Q
  change |centreResponse μ H hN ν hν P Q| ≤ _
  change |centreResponse μ H hN ν hν P Q| ≤
    (centreResponse μ H hN ν hν P P + centreResponse μ H hN ν hν Q Q) / 2 at hc
  change centreResponse μ H hN ν hν P P ≤ 16 * centreResponse η H hN ν hν P P at hp16
  change centreResponse μ H hN ν hν Q Q ≤ 16 * centreResponse η H hN ν hν Q Q at hq16
  change centreResponse η H hN ν hν P P ≤ 4 * observableOrbitMean η H hN ν hν P P at hp4
  change centreResponse η H hN ν hν Q Q ≤ 4 * observableOrbitMean η H hN ν hν Q Q at hq4
  nlinarith

/-- The diagonal version of changing-cell transport has a single factor
sixty-four, and does not need an absolute value. -/
theorem legacy_quadratic_le_sixtyfour_orbitMean {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {μ η : Measure Environment}
    [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hmeasure : (16 : ℝ≥0∞)⁻¹ • μ ≤ η)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    centreResponse μ (phaseObservable B σ) hN ν hν P P ≤
      64 * observableOrbitMean η (phaseObservable B σ) hN ν hν P P := by
  have h16 := centreResponse_quadratic_le_sixteen B hmeasure σ hN ν hν P
  have h4 := centreResponse_le_four_orbitMean η (phaseObservable B σ) hN ν hν P
  nlinarith

end
end SquareIce.CelisoDuality.AEFourfoldChangingCell
