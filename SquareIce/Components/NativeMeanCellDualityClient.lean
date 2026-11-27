import SquareIce.Components.NativeMeanCellDuality

/-!
# Checked actual-object client for mean-cell duality

The empty marked family is used only as a genuine `ActualBandData` smoke test:
its face stream is literally zero, so the new integral mechanics reduce to the
proved zero-stream finite-cell normalization.  This is not a model of the
intended full-plane component law.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.Client

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose.SquareOrbit
open TorusLimit
open SquareIce.CelisoDuality

noncomputable section

local instance celisoOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Every zero-index actual band has the literally zero value. -/
lemma emptyBand_value_zero (B : ActualBandData Empty) (x : Lattice)
    (ω : Environment) : B.value x ω = 0 := by
  have hc : B.components x ω = ∅ := by
    ext i
    exact i.elim
  rw [B.value_eq_sum, hc]
  simp

/-- Its face data on every square cell vanish at both phases. -/
lemma emptyBand_phaseCellFaceData_zero (B : ActualBandData Empty)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ω : Environment) :
    phaseCellFaceData B σ U θ x ω = fun _ => 0 := by
  funext f
  change B.phaseValue σ _ ω = 0
  exact emptyBand_value_zero B _ (translate _ ω)

/-- The actual coarse response of the empty marked family is exactly the
zero-stream cell response; no separate zero-stream replacement is made. -/
lemma emptyBand_phaseBandCoarse_apply (B : ActualBandData Empty)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (Q : Datum2) :
    phaseBandCoarse B σ U ν hν θ x ω Q =
      pair (ν • WithLp.fst Q) (ν⁻¹ • WithLp.snd Q) := by
  unfold phaseBandCoarse
  rw [emptyBand_phaseCellFaceData_zero]
  exact CellIsotropy.grid_coarseOperator_zero U ν hν Q

lemma emptyBand_phaseBandCoarse_quadratic (B : ActualBandData Empty)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (Q : Datum2) :
    inner ℝ Q (phaseBandCoarse B σ U ν hν θ x ω Q) =
      ν * ‖WithLp.fst Q‖ ^ 2 + ν⁻¹ * ‖WithLp.snd Q‖ ^ 2 := by
  rw [emptyBand_phaseBandCoarse_apply]
  change inner ℝ (WithLp.fst Q) (ν • WithLp.fst Q) +
    inner ℝ (WithLp.snd Q) (ν⁻¹ • WithLp.snd Q) = _
  simp [real_inner_smul_right]

/-- All coarse entries for an empty marked family are literally constant, so
the analytic premises of the native theorem are discharged rather than
assumed on this actual object. -/
theorem empty_phaseYoungIntegrable {μ : Measure Environment} [IsFiniteMeasure μ]
    (B : ActualBandData Empty) (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    PhaseYoungIntegrable μ B σ hN ν hν P Q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ
    simp_rw [emptyBand_phaseBandCoarse_quadratic]
    exact integrable_const _
  · intro θ
    simp_rw [emptyBand_phaseBandCoarse_quadratic]
    exact integrable_const _
  · simp_rw [emptyBand_phaseBandCoarse_quadratic]
    exact integrable_const _
  · simp_rw [emptyBand_phaseBandCoarse_quadratic]
    exact integrable_const _

/-- All four transported empty-family representatives pass the same genuine
finite-cell computation. -/
theorem empty_orbitYoungIntegrable {μ : Measure Environment} [IsFiniteMeasure μ]
    (B : ActualBandData Empty) (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    OrbitYoungIntegrable μ B σ hN ν hν P Q := by
  exact ⟨empty_phaseYoungIntegrable B σ hN ν hν P Q,
    empty_phaseYoungIntegrable _ σ hN ν hν P Q,
    empty_phaseYoungIntegrable _ σ hN ν hν P Q,
    empty_phaseYoungIntegrable _ σ hN ν hν P Q⟩

/-- The pp centre quadratic on the empty actual band has weight `ν`. -/
theorem empty_phaseCentre_pp (μ : Measure Environment) [IsProbabilityMeasure μ]
    (B : ActualBandData Empty)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (p : EuclideanSpace ℝ (Fin 2)) :
    phaseCentreResponse μ B σ hN ν hν (pair p 0) (pair p 0) = ν * ‖p‖ ^ 2 := by
  unfold phaseCentreResponse
  simp_rw [emptyBand_phaseBandCoarse_quadratic]
  simp

/-- The qq centre quadratic on the empty actual band has weight `ν⁻¹`. -/
theorem empty_phaseCentre_qq (μ : Measure Environment) [IsProbabilityMeasure μ]
    (B : ActualBandData Empty)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (q : EuclideanSpace ℝ (Fin 2)) :
    phaseCentreResponse μ B σ hN ν hν (pair 0 q) (pair 0 q) = ν⁻¹ * ‖q‖ ^ 2 := by
  unfold phaseCentreResponse
  simp_rw [emptyBand_phaseBandCoarse_quadratic]
  simp

/-- Explicit unit product and zero defect on the actual empty marked family,
with the new dual-product theorem used to supply the lower bound as well. -/
theorem empty_actualBand_unit_product_and_zero_defect
    (μ : Measure Environment) [IsProbabilityMeasure μ] (B : ActualBandData Empty)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    ppOrbitMatrix (μ := μ) B σ hN ν hν 0 0 = ν ∧
    qqOrbitMatrix (μ := μ) B σ hN ν hν 0 0 = ν⁻¹ ∧
    ppOrbitMatrix (μ := μ) B σ hN ν hν 0 0 *
      qqOrbitMatrix (μ := μ) B σ hN ν hν 0 0 = 1 ∧
    orbitCelisoDefect (μ := μ) B σ hN ν hν = 0 := by
  have hint (P Q : Datum2) : OrbitYoungIntegrable μ B σ hN ν hν P Q :=
    empty_orbitYoungIntegrable B σ hN ν hν P Q
  have hp := one_le_orbitMean_pp00_mul_qq00 μ B σ hN ν hν hint
  have happ : ppOrbitMatrix (μ := μ) B σ hN ν hν 0 0 = ν := by
    change (phaseCentreResponse μ B σ hN ν hν (pair e0 0) (pair e0 0) +
      phaseCentreResponse μ (orbitReflected B σ) σ hN ν hν (pair e0 0) (pair e0 0) +
      phaseCentreResponse μ (orbitTransposed B σ) σ hN ν hν (pair e0 0) (pair e0 0) +
      phaseCentreResponse μ (orbitQuarterTurned B σ) σ hN ν hν (pair e0 0) (pair e0 0)) / 4 = ν
    simp_rw [empty_phaseCentre_pp, norm_native_e0]
    ring
  have hqq : qqOrbitMatrix (μ := μ) B σ hN ν hν 0 0 = ν⁻¹ := by
    change (phaseCentreResponse μ B σ hN ν hν (pair 0 e0) (pair 0 e0) +
      phaseCentreResponse μ (orbitReflected B σ) σ hN ν hν (pair 0 e0) (pair 0 e0) +
      phaseCentreResponse μ (orbitTransposed B σ) σ hN ν hν (pair 0 e0) (pair 0 e0) +
      phaseCentreResponse μ (orbitQuarterTurned B σ) σ hN ν hν (pair 0 e0) (pair 0 e0)) / 4 = ν⁻¹
    simp_rw [empty_phaseCentre_qq, norm_native_e0]
    ring
  have hprod : ppOrbitMatrix (μ := μ) B σ hN ν hν 0 0 *
      qqOrbitMatrix (μ := μ) B σ hN ν hν 0 0 = 1 := by
    rw [happ, hqq]
    field_simp
  refine ⟨happ, hqq, hprod, ?_⟩
  unfold orbitCelisoDefect
  rw [hprod]
  ring

end
end SquareIce.CelisoDuality.Client

#print axioms SquareIce.CelisoDuality.cellCoarse_young
#print axioms SquareIce.CelisoDuality.phaseCentreResponse_zeroTrial_qq_le
#print axioms SquareIce.CelisoDuality.orbitMean_young
#print axioms SquareIce.CelisoDuality.one_le_orbitMean_pp00_mul_qq00
#print axioms SquareIce.CelisoDuality.orbitCelisoDefect_nonneg
#print axioms SquareIce.CelisoDuality.Client.empty_orbitYoungIntegrable
#print axioms SquareIce.CelisoDuality.Client.empty_actualBand_unit_product_and_zero_defect
#print axioms SquareIce.CelisoDuality.nu_le_orbitSbar
#print axioms SquareIce.CelisoDuality.orbitCeliso_diagonal_normalization
