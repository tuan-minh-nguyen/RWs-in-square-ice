/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AEFourfoldChangingCellTransport
import SquareIce.InfiniteVolume.CelenerLift
import SquareIce.InfiniteVolume.Celmass2LocalStatistics
import SquareIce.Analysis.FiniteCell.NormalizedFluxRateDerivative

set_option maxHeartbeats 800000

/-!
# Direct changing-cell response/local-residual dictionary

A finite-range map into one cell's face data is enough for the local cell
analysis.  In particular, no common period or finite range of the whole
`Lattice → ℝ` field is needed.  We construct this map for an AE actual band on
the product of the environment and the finite offset space.  The resulting
local potential and residual moments are therefore genuine integrable objects
on the same band, phase, offset and cell anchor as `centreResponse`.

The main transport bounds use only the exact coarse-energy identity.  They do
not assume `celiso`, scalarity of the original law, or a small-mass response.
The datum subtraction in the `F-R` estimate is retained.  A separate final
section derives the conventional `celener` bound when `celiso` is supplied.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality.AEChangingCellResidual

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoTranspose.DihedralObservable
open SquareIce.CelisoDuality.AEFourfoldMeanCell
open SquareIce.CelisoDuality.AEFourfoldChangingCell
open SquareIce.CelisoReversal.AEPhaseResponse
open TorusLimit

noncomputable section

local instance changingResidualNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance changingResidualNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance changingResidualEdgeFieldMeasurableSpace (U : Rect) :
    MeasurableSpace (Rect.EdgeField U) := borel _
local instance changingResidualEdgeFieldBorelSpace (U : Rect) :
    BorelSpace (Rect.EdgeField U) := ⟨rfl⟩

local instance changingResidualOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Joint environment/offset data for a fixed AE phase, cell and lattice
anchor.  The range is finite because it is contained in the union, over the
finite offset type, of the known finite fixed-offset ranges. -/
noncomputable def phaseJointCellDataMap {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (U : Rect) (x : Lattice) :
    FiniteRangeMap (Environment × GridOffset U) (Rect.Face U → ℝ) where
  toFun := fun a => phaseCellFaceData B σ U a.2 x a.1
  measurable_toFun := by
    apply measurable_from_prod_countable_left
    intro θ
    exact (AEMeanCell.phaseCellDataFixedMap B σ U θ x).measurable_toFun
  finite_range := by
    let t : GridOffset U → Set (Rect.Face U → ℝ) := fun θ =>
      Set.range (fun ω => phaseCellFaceData B σ U θ x ω)
    apply (Set.Finite.biUnion (s := Set.univ) Set.finite_univ (t := t)
      (fun θ _ => AEMeanCell.finite_range_phaseCellFaceData B σ U θ x)).subset
    rintro g ⟨⟨ω, θ⟩, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_univ, exists_const]
    exact ⟨θ, ω, rfl⟩

@[simp] lemma phaseJointCellDataMap_toFun {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (U : Rect) (x : Lattice) (a : Environment × GridOffset U) :
    (phaseJointCellDataMap B σ U x).toFun a =
      phaseCellFaceData B σ U a.2 x a.1 := rfl

/-- Full minimizing-potential second moment on a finite cell data map. -/
def localGradientMoment {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : ℝ :=
  ∫ a, ‖localGradient U ν hν (A.toFun a) P‖ ^ 2 ∂μ

/-- Full local physical residual second moment on the same cell data map. -/
def localResidualMoment {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : ℝ :=
  ∫ a, ‖localResidual U ν hν (A.toFun a) P‖ ^ 2 ∂μ

/-- Second moment of the dual-residual difference `F-R`, with no omitted
stream or boundary term discarded. -/
def localDifferenceMoment {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : ℝ :=
  ∫ a, ‖localGradient U ν hν (A.toFun a) P -
    localResidual U ν hν (A.toFun a) P‖ ^ 2 ∂μ

/-- Zero-boundary corrector-gradient second moment on the same data map. -/
def cellGradientMoment {α : Type*} [MeasurableSpace α] (U : Rect)
    (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : ℝ :=
  ∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
    (A.toFun a) P)‖ ^ 2 ∂μ

/-- The generic corrector-gradient moment is literally the existing scalar
`celmass2CellGradient` on the old finite-range field interface. -/
theorem cellGradientMoment_eq_celmass2CellGradient
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    cellGradientMoment U (fieldCellDataMap G U 0) (jointLaw D U) ν hν P =
      celmass2CellGradient D G U ν hν P := rfl

/-- Exact coarse-energy identity for the generic map.  No probability,
stationarity or `celiso` hypothesis is needed. -/
theorem localEnergy_eq_integral_cellCoarse {α : Type*} [MeasurableSpace α]
    (U : Rect) (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsFiniteMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ν * (localGradientMoment U A μ ν hν P +
      localResidualMoment U A μ ν hν P) =
      ∫ a, inner ℝ P (CelisoDuality.cellCoarse U (A.toFun a) ν hν P) ∂μ := by
  have hF : Integrable (fun a => ‖localGradient U ν hν (A.toFun a) P‖ ^ 2) μ :=
    A.integrable_comp (fun g => ‖localGradient U ν hν g P‖ ^ 2)
  have hR : Integrable (fun a => ‖localResidual U ν hν (A.toFun a) P‖ ^ 2) μ :=
    A.integrable_comp (fun g => ‖localResidual U ν hν g P‖ ^ 2)
  unfold localGradientMoment localResidualMoment
  rw [← integral_add hF hR, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun a =>
    (FiniteCell.Response.Grid.celmass_coarseEnergy U (A.toFun a) ν hν P).symm)

/-- Exact dual-residual difference identity.  The mean-datum term remains on
the right; it is not hidden in a new coefficient. -/
theorem localDifference_moment_eq {α : Type*} [MeasurableSpace α]
    (U : Rect) (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ν * localDifferenceMoment U A μ ν hν P =
      (∫ a, inner ℝ P (CelisoDuality.cellCoarse U (A.toFun a) ν hν P) ∂μ) -
        2 * inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  have hD : Integrable (fun a => ‖localGradient U ν hν (A.toFun a) P -
      localResidual U ν hν (A.toFun a) P‖ ^ 2) μ :=
    A.integrable_comp (fun g => ‖localGradient U ν hν g P -
      localResidual U ν hν g P‖ ^ 2)
  have hQ : Integrable (fun a => inner ℝ P
      (CelisoDuality.cellCoarse U (A.toFun a) ν hν P)) μ :=
    A.integrable_comp (fun g => inner ℝ P
      (CelisoDuality.cellCoarse U g ν hν P))
  unfold localDifferenceMoment
  rw [← integral_const_mul]
  calc
    (∫ a, ν * ‖localGradient U ν hν (A.toFun a) P -
        localResidual U ν hν (A.toFun a) P‖ ^ 2 ∂μ) =
        ∫ a, (inner ℝ P (CelisoDuality.cellCoarse U (A.toFun a) ν hν P) -
          2 * inner ℝ (WithLp.fst P) (WithLp.snd P)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a =>
        FiniteCell.Response.Grid.celmass_residual_sub_energy U (A.toFun a) ν hν P)
    _ = _ := by
      rw [integral_sub hQ (integrable_const _), integral_const]
      simp

/-- Nonnegativity of every local moment, used when discarding only a proved
nonnegative energy summand. -/
theorem localGradientMoment_nonneg {α : Type*} [MeasurableSpace α]
    (U : Rect) (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ localGradientMoment U A μ ν hν P := by
  unfold localGradientMoment
  exact integral_nonneg (fun a => sq_nonneg _)

theorem localResidualMoment_nonneg {α : Type*} [MeasurableSpace α]
    (U : Rect) (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ localResidualMoment U A μ ν hν P := by
  unfold localResidualMoment
  exact integral_nonneg (fun a => sq_nonneg _)

/-- `centreResponse` is exactly the quadratic of the joint phase cell-data
map.  Fubini is justified by that map's finite range. -/
theorem phaseCentreResponse_eq_jointCellQuadratic {D : StationaryModel}
    {ι : Type*} (B : AEActualBandData D ι) (μ : Measure Environment)
    [IsFiniteMeasure μ] (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    centreResponse μ (phaseObservable B σ) hN ν hν P Q =
      ∫ a, inner ℝ P (CelisoDuality.cellCoarse (squareRect N hN)
        ((phaseJointCellDataMap B σ (squareRect N hN) 0).toFun a) ν hν Q)
        ∂μ.prod (offsetLaw (squareRect N hN)) := by
  let A := phaseJointCellDataMap B σ (squareRect N hN) 0
  have hi : Integrable (fun a => inner ℝ P
      (CelisoDuality.cellCoarse (squareRect N hN) (A.toFun a) ν hν Q))
      (μ.prod (offsetLaw (squareRect N hN))) :=
    A.integrable_comp (fun g => inner ℝ P
      (CelisoDuality.cellCoarse (squareRect N hN) g ν hν Q))
  exact (integral_prod_symm _ hi).symm

/-- **Direct augmented-to-legacy local energy bound.**  The left side is the
actual minimizing potential plus physical residual on the original phase
cell.  No `celiso`, original-law scalarity, or normalized response identity is
assumed. -/
theorem legacy_phase_localEnergy_le_sixtyfour_orbitMean {D : StationaryModel}
    {ι : Type*} (B : AEActualBandData D ι) {μ η : Measure Environment}
    [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hmeasure : (16 : ℝ≥0∞)⁻¹ • μ ≤ η)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ν * (localGradientMoment (squareRect N hN)
        (phaseJointCellDataMap B σ (squareRect N hN) 0)
        (μ.prod (offsetLaw (squareRect N hN))) ν hν P +
      localResidualMoment (squareRect N hN)
        (phaseJointCellDataMap B σ (squareRect N hN) 0)
        (μ.prod (offsetLaw (squareRect N hN))) ν hν P) ≤
      64 * observableOrbitMean η (phaseObservable B σ) hN ν hν P P := by
  calc
    _ = ∫ a, inner ℝ P (CelisoDuality.cellCoarse (squareRect N hN)
        ((phaseJointCellDataMap B σ (squareRect N hN) 0).toFun a) ν hν P)
        ∂μ.prod (offsetLaw (squareRect N hN)) :=
      localEnergy_eq_integral_cellCoarse _ _ _ _ _ _
    _ = centreResponse μ (phaseObservable B σ) hN ν hν P P :=
      (phaseCentreResponse_eq_jointCellQuadratic B μ σ hN ν hν P P).symm
    _ ≤ _ := legacy_quadratic_le_sixtyfour_orbitMean B hmeasure σ hN ν hν P

/-- The same transport controls the physical `F-R` dual-residual moment,
retaining the exact datum subtraction. -/
theorem legacy_phase_localDifference_le_sixtyfour_orbitMean {D : StationaryModel}
    {ι : Type*} (B : AEActualBandData D ι) {μ η : Measure Environment}
    [IsProbabilityMeasure μ] [IsFiniteMeasure η]
    (hmeasure : (16 : ℝ≥0∞)⁻¹ • μ ≤ η)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ν * localDifferenceMoment (squareRect N hN)
      (phaseJointCellDataMap B σ (squareRect N hN) 0)
      (μ.prod (offsetLaw (squareRect N hN))) ν hν P ≤
      64 * observableOrbitMean η (phaseObservable B σ) hN ν hν P P -
        2 * inner ℝ (WithLp.fst P) (WithLp.snd P) := by
  rw [localDifference_moment_eq (μ := μ.prod (offsetLaw (squareRect N hN)))]
  rw [← phaseCentreResponse_eq_jointCellQuadratic B μ σ hN ν hν P P]
  exact sub_le_sub_right
    (legacy_quadratic_le_sixtyfour_orbitMean B hmeasure σ hN ν hν P) _

/-- Dropping only the nonnegative potential moment gives a standalone bound
on the local physical residual. -/
theorem legacy_phase_localResidual_le_sixtyfour_orbitMean {D : StationaryModel}
    {ι : Type*} (B : AEActualBandData D ι) {μ η : Measure Environment}
    [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hmeasure : (16 : ℝ≥0∞)⁻¹ • μ ≤ η)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ν * localResidualMoment (squareRect N hN)
      (phaseJointCellDataMap B σ (squareRect N hN) 0)
      (μ.prod (offsetLaw (squareRect N hN))) ν hν P ≤
      64 * observableOrbitMean η (phaseObservable B σ) hN ν hν P P := by
  have h := legacy_phase_localEnergy_le_sixtyfour_orbitMean B hmeasure σ hN ν hν P
  have hF := localGradientMoment_nonneg (squareRect N hN)
    (phaseJointCellDataMap B σ (squareRect N hN) 0)
    (μ.prod (offsetLaw (squareRect N hN))) ν hν P
  have hFν : 0 ≤ ν * localGradientMoment (squareRect N hN)
      (phaseJointCellDataMap B σ (squareRect N hN) 0)
      (μ.prod (offsetLaw (squareRect N hN))) ν hν P := mul_nonneg hν.le hF
  nlinarith


/-- Strict positivity of the averaged native coarse quadratic at a nonzero
 datum.  This is coercivity, not an isotropy or source-moment assumption. -/
theorem integral_cellCoarse_quadratic_pos {α : Type*} [MeasurableSpace α]
    (U : Rect) (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2) (hP : P ≠ 0) :
    0 < ∫ a, inner ℝ P (CelisoDuality.cellCoarse U (A.toFun a) ν hν P) ∂μ := by
  have hi : Integrable (fun a => inner ℝ P
      (CelisoDuality.cellCoarse U (A.toFun a) ν hν P)) μ :=
    A.integrable_comp (fun g => inner ℝ P
      (CelisoDuality.cellCoarse U g ν hν P))
  have hp (a : α) : 0 < inner ℝ P
      (CelisoDuality.cellCoarse U (A.toFun a) ν hν P) :=
    FiniteCell.NormalizedFluxRateDerivative.grid_coarseQuadratic_pos_of_ne_zero
      U (A.toFun a) hν P hP
  rw [integral_pos_iff_support_of_nonneg (fun a => (hp a).le) hi]
  have hs : Function.support (fun a => inner ℝ P
      (CelisoDuality.cellCoarse U (A.toFun a) ν hν P)) = Set.univ :=
    Set.eq_univ_of_forall (fun a => (hp a).ne')
  rw [hs]
  simp

/-- Consequently every nonzero datum has strictly positive actual local
potential-plus-residual energy. -/
theorem localEnergy_pos {α : Type*} [MeasurableSpace α]
    (U : Rect) (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : ℝ) (hν : 0 < ν) (P : Datum2) (hP : P ≠ 0) :
    0 < localGradientMoment U A μ ν hν P + localResidualMoment U A μ ν hν P := by
  have hq := integral_cellCoarse_quadratic_pos U A μ ν hν P hP
  rw [← localEnergy_eq_integral_cellCoarse U A μ ν hν P] at hq
  have hF := localGradientMoment_nonneg U A μ ν hν P
  have hR := localResidualMoment_nonneg U A μ ν hν P
  nlinarith

/-- Absolute `celener` estimate on any finite-range cell-data map. -/
theorem abs_cellGradientMoment_sub_celiso_le {α : Type*} [MeasurableSpace α]
    (U : Rect) (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsProbabilityMeasure μ]
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (CelisoDuality.cellCoarse U (A.toFun a) ν hν (FiniteCell.pair p (s • p)))
      ∂μ = 2 * s + s * d / 2) :
    |ν * cellGradientMoment U A μ ν hν (FiniteCell.pair p (s • p)) - (s - ν)| ≤
      s * Real.sqrt d := by
  let Q : Datum2 := FiniteCell.pair p (s • p)
  let f : (Rect.Face U → ℝ) → Rect.EdgeField U := fun g =>
    localGradient U ν hν g Q
  let r : (Rect.Face U → ℝ) → Rect.EdgeField U := fun g =>
    localResidual U ν hν g Q
  let g : (Rect.Face U → ℝ) → Rect.EdgeField U := fun g =>
    Rect.dirichletGradient U (localPotential U ν hν g Q)
  let p0 : Rect.EdgeField U := datumConstant U p
  have hfg : ∀ q, f q = p0 + g q := by
    intro q
    exact gradient_localPotential U ν hν q Q
  have hp0 : ‖p0‖ ^ 2 = 1 :=
    (FiniteCell.Response.Grid.datumConstant_norm_sq U p).trans hp
  have hgp : ∀ q, inner ℝ (g q) p0 = 0 := by
    intro q
    have hz : inner ℝ p0 (g q) = 0 := by
      change inner ℝ (datumConstant U p) (g q) = 0
      rw [datum_constant_inner]
      have hm : datumMean U (g q) = 0 := datum_mean_potZero U _ ⟨_, rfl⟩
      rw [hm, inner_zero_right]
    exact (real_inner_comm p0 (g q)).trans hz
  have hFi : Integrable (fun a => ‖f (A.toFun a)‖ ^ 2) μ :=
    A.integrable_comp (fun q => ‖f q‖ ^ 2)
  have hRi : Integrable (fun a => ‖r (A.toFun a)‖ ^ 2) μ :=
    A.integrable_comp (fun q => ‖r q‖ ^ 2)
  have hA : ν * (∫ a, (‖f (A.toFun a)‖ ^ 2 + ‖r (A.toFun a)‖ ^ 2) ∂μ) =
      2 * s + s * d / 2 := by
    calc
      _ = ν * (localGradientMoment U A μ ν hν Q +
          localResidualMoment U A μ ν hν Q) := by
        congr 1
        exact integral_add hFi hRi
      _ = ∫ a, inner ℝ Q (CelisoDuality.cellCoarse U (A.toFun a) ν hν Q) ∂μ :=
        localEnergy_eq_integral_cellCoarse U A μ ν hν Q
      _ = _ := hceliso
  have hD : ν * (∫ a, ‖f (A.toFun a) - r (A.toFun a)‖ ^ 2 ∂μ) = s * d / 2 := by
    rw [show (∫ a, ‖f (A.toFun a) - r (A.toFun a)‖ ^ 2 ∂μ) =
      localDifferenceMoment U A μ ν hν Q from rfl,
      localDifference_moment_eq U A μ ν hν Q, hceliso]
    have hpq : inner ℝ (WithLp.fst Q) (WithLp.snd Q) = s := by
      change inner ℝ p (s • p) = s
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
      ring
    rw [hpq]
    ring
  exact abs_integral_gradientEnergy_sub_celiso_le A f r g p0
    hν hνs hd hd1 hfg hp0 hgp hA hD

/-- The usual upper `celener` budget, exactly matching the scalar
`celmass2CellGradient_le_two_inv_nu_mul_of_celiso` conclusion after the proved
identification above. -/
theorem cellGradientMoment_le_two_inv_nu_mul_of_celiso
    {α : Type*} [MeasurableSpace α]
    (U : Rect) (A : FiniteRangeMap α (Rect.Face U → ℝ)) (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (hνs : ν ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (CelisoDuality.cellCoarse U (A.toFun a) ν hν (FiniteCell.pair p (s • p)))
      ∂μ = 2 * s + s * d / 2) :
    cellGradientMoment U A μ ν hν (FiniteCell.pair p (s • p)) ≤
      (2 * ν⁻¹) * s := by
  have he := abs_cellGradientMoment_sub_celiso_le U A μ ν hν hνs hd hd1 p hp hceliso
  have hsqrt : Real.sqrt d ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hd1
  have hupper : ν * cellGradientMoment U A μ ν hν
      (FiniteCell.pair p (s • p)) ≤ 2 * s := by
    have habs := (abs_le.mp he).2
    nlinarith [Real.sqrt_nonneg d]
  calc
    _ = ν⁻¹ * (ν * cellGradientMoment U A μ ν hν
        (FiniteCell.pair p (s • p))) := by field_simp
    _ ≤ ν⁻¹ * (2 * s) := mul_le_mul_of_nonneg_left hupper (inv_nonneg.mpr hν.le)
    _ = _ := by ring


/-- Source-faithful scalar specialization: the generic theorem is exactly the
old `celmass2` corrector-gradient estimate on a `FiniteRangeFaceField`. -/
theorem celmass2CellGradient_le_two_inv_nu_mul_of_celiso_via_dictionary
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s)
    (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    celmass2CellGradient D G U ν hν (FiniteCell.pair p (s • p)) ≤
      (2 * ν⁻¹) * s := by
  rw [← cellGradientMoment_eq_celmass2CellGradient D G U ν hν]
  exact cellGradientMoment_le_two_inv_nu_mul_of_celiso
    U (fieldCellDataMap G U 0) (jointLaw D U) ν hν hνs hd hd1 p hp hceliso

end
end SquareIce.CelisoDuality.AEChangingCellResidual
