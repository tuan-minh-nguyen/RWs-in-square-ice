import SquareIce.Components.CellSymmetry.PhaseSquareOrbitScalarity
import SquareIce.Components.CellSymmetry.AEPhaseSwitchedActualBand

set_option maxHeartbeats 400000

/-!
# Height-reversal cancellation for the almost-everywhere actual band

The strong-band reversal theorem in `PhaseCellReversal` cannot be applied to
`AEActualBandData` after the strong interface was shown uninhabitable.  This
module proves the corresponding pointwise component/potential identities for
the zero-on-infinite extension, then puts the same literal weighted cell
response through the offset and two-phase averages.

Only mixed `qp` and `pq` cancellation is established.  No diagonal scalarity,
nonempty marked realization, Gibbs identification, or `celiso` statement is
asserted.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.ComponentBandBridge

open Components InfiniteVolume InfiniteVolume.StationaryModel

noncomputable section

/-- Reversal preserves the literal finite-component event, including on
configurations where the component is infinite. -/
lemma finiteComponentAt_reverse_iff (seed : Lattice) (ω : Environment) :
    FiniteComponentAt seed (SquareIce.reverse ω) ↔ FiniteComponentAt seed ω := by
  unfold FiniteComponentAt
  rw [CelisoSymmetry.complementComponent_reverse]

/-- The zero-on-infinite potential is preserved by reversal.  In particular,
no finiteness case is hidden in a dependent-rewrite step. -/
lemma componentPotentialOrZero_reverse (h : Environment) (seed x : Lattice) :
    componentPotentialOrZero (normalizedHeight (SquareIce.reverse h)) seed x =
      componentPotentialOrZero (normalizedHeight h) seed x := by
  by_cases hC : FiniteComponentAt seed h
  · have hCr : FiniteComponentAt seed (SquareIce.reverse h) :=
      (finiteComponentAt_reverse_iff seed h).mpr hC
    rw [componentPotentialOrZero_of_finite hCr,
      componentPotentialOrZero_of_finite hC]
    exact CelisoSymmetry.componentPotential_reverse h seed hCr hC x
  · have hCr : ¬ FiniteComponentAt seed (SquareIce.reverse h) := fun hfin =>
      hC ((finiteComponentAt_reverse_iff seed h).mp hfin)
    rw [componentPotentialOrZero_of_infinite hCr,
      componentPotentialOrZero_of_infinite hC]

namespace AEActualBandData

variable {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)

/-- The active same-scale predicate is reversal invariant, with no AE upgrade
to pointwise finiteness. -/
lemma isActiveAt_reverse_iff (i : ι) (x : Lattice) (ω : Environment) :
    B.IsActiveAt i x (SquareIce.reverse ω) ↔ B.IsActiveAt i x ω := by
  constructor
  · rintro ⟨hCr, hp, hl, hu⟩
    have hC : FiniteComponentAt (B.seed i) ω :=
      (finiteComponentAt_reverse_iff (B.seed i) ω).mp hCr
    refine ⟨hC, ?_⟩
    rw [← CelisoSymmetry.componentPotential_reverse ω (B.seed i) hCr hC x,
      ← CelisoSymmetry.dualRadius_reverse ω (B.seed i) hCr hC]
    exact ⟨hp, hl, hu⟩
  · rintro ⟨hC, hp, hl, hu⟩
    have hCr : FiniteComponentAt (B.seed i) (SquareIce.reverse ω) :=
      (finiteComponentAt_reverse_iff (B.seed i) ω).mpr hC
    refine ⟨hCr, ?_⟩
    rw [CelisoSymmetry.componentPotential_reverse ω (B.seed i) hCr hC x,
      CelisoSymmetry.dualRadius_reverse ω (B.seed i) hCr hC]
    exact ⟨hp, hl, hu⟩

/-- The finite active-component representative is literally unchanged. -/
lemma components_reverse (x : Lattice) (ω : Environment) :
    B.components x (SquareIce.reverse ω) = B.components x ω := by
  ext i
  rw [B.mem_components, B.mem_components]
  exact B.isActiveAt_reverse_iff i x ω

/-- Height reversal negates the actual AE band value.  Infinite components
contribute zero on both sides through `componentPotentialOrZero`. -/
theorem value_reverse (x : Lattice) (ω : Environment) :
    B.value x (SquareIce.reverse ω) = -B.value x ω := by
  unfold value
  rw [B.components_reverse, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [CelisoSymmetry.oddSpin_reverse ω (B.oddSeed i),
    componentPotentialOrZero_reverse]
  push_cast
  ring

/-- Reversal commutes with every phase-anchor translation. -/
lemma translate_reverse (z : Lattice) (ω : Environment) :
    translate z (SquareIce.reverse ω) = SquareIce.reverse (translate z ω) := rfl

/-- Both checkerboard phase values negate under reversal for the actual AE
band, including the odd phase-one anchor. -/
theorem phaseValue_reverse
    (σ : InfiniteVolume.PhaseAugmented.Phase) (x : Lattice) (ω : Environment) :
    B.phaseValue σ x (SquareIce.reverse ω) = -B.phaseValue σ x ω := by
  unfold phaseValue
  rw [translate_reverse, B.value_reverse]

/-- The AE finiteness field holds at the reversed configuration with the
original measure; the two events are equal pointwise. -/
theorem ae_finiteComponent_reverse (i : ι) :
    ∀ᵐ ω ∂D.π, FiniteComponentAt (B.seed i) (SquareIce.reverse ω) := by
  filter_upwards [B.finiteComponent_ae i] with ω hω
  exact (finiteComponentAt_reverse_iff (B.seed i) ω).mpr hω

end AEActualBandData
end
end SquareIce.ComponentBandBridge

namespace SquareIce.TorusLimit

open InfiniteVolume CelisoSymmetry

/-- The actual periodic zero-winding finite-torus lift as a stationary model.
This packages only already-proved stationarity, not a weak-limit claim. -/
noncomputable def finiteVolumeStationaryModel (n : ℕ) [NeZero n] : StationaryModel where
  π := finiteVolumeMeasure n
  probability := inferInstance
  stationary := measurePreserving_translate_finiteVolume n

@[simp] lemma finiteVolumeStationaryModel_pi (n : ℕ) [NeZero n] :
    (finiteVolumeStationaryModel n).π = finiteVolumeMeasure n := rfl

end SquareIce.TorusLimit

namespace SquareIce.CelisoReversal.AEPhaseResponse

open InfiniteVolume _root_.SquareIce.ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.GridTranspose
open TorusLimit

noncomputable section

/-- Face data of the actual zero-on-infinite band on a literal offset cell. -/
def phaseCellFaceData {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (U : Rect) (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    Rect.Face U → ℝ :=
  cellFaceData U θ x (fun y => B.phaseValue σ y ω)

/-- The literal normalized coarse response of the actual AE band. -/
def phaseBandCoarse {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) : Datum2 →ₗ[ℝ] Datum2 :=
  coarseOperator ν hν
    (Rect.streamOperator U (phaseCellFaceData B σ U θ x ω))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U)

/-- Reversal negates every local face datum, with the same phase anchor. -/
@[simp] lemma phaseCellFaceData_reverse {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (U : Rect) (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    phaseCellFaceData B σ U θ x (SquareIce.reverse ω) =
      -phaseCellFaceData B σ U θ x ω := by
  funext f
  change B.phaseValue σ _ (SquareIce.reverse ω) = -B.phaseValue σ _ ω
  exact B.phaseValue_reverse σ _ ω

/-- The potential-row/flux-column (`qp`) block is odd under reversal. -/
lemma phaseBandCoarse_reverse_qp {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (q p : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair 0 q)
      (phaseBandCoarse B σ U ν hν θ x (SquareIce.reverse ω) (pair p 0)) =
    -inner ℝ (pair 0 q) (phaseBandCoarse B σ U ν hν θ x ω (pair p 0)) := by
  unfold phaseBandCoarse
  rw [phaseCellFaceData_reverse,
    FiniteCell.SignSymmetry.Grid.coarseOperator_streamNeg_qp]

/-- The flux-row/potential-column (`pq`) block is odd under reversal. -/
lemma phaseBandCoarse_reverse_pq {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair p 0)
      (phaseBandCoarse B σ U ν hν θ x (SquareIce.reverse ω) (pair 0 q)) =
    -inner ℝ (pair p 0) (phaseBandCoarse B σ U ν hν θ x ω (pair 0 q)) := by
  unfold phaseBandCoarse
  rw [phaseCellFaceData_reverse,
    FiniteCell.SignSymmetry.Grid.coarseOperator_streamNeg_pq]

/-- Fixed-offset `qp` cancellation under any reversal-invariant environment
law.  Integrability is not used as an extra hidden premise; this is the same
signed-involution argument as for the original coarse operator. -/
theorem integral_phaseBandCoarse_qp_reverse_eq_zero
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair 0 q)
      (phaseBandCoarse B σ U ν hν θ x ω (pair p 0)) ∂μ) = 0 := by
  apply CelisoSignSymmetry.integral_eq_zero_of_sign InfiniteVolume.reverseEquiv hrev
  intro ω
  rw [show InfiniteVolume.reverseEquiv ω = SquareIce.reverse ω from rfl]
  exact phaseBandCoarse_reverse_qp B σ U ν hν θ x ω q p

/-- Fixed-offset `pq` cancellation under any reversal-invariant law. -/
theorem integral_phaseBandCoarse_pq_reverse_eq_zero
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair p 0)
      (phaseBandCoarse B σ U ν hν θ x ω (pair 0 q)) ∂μ) = 0 := by
  apply CelisoSignSymmetry.integral_eq_zero_of_sign InfiniteVolume.reverseEquiv hrev
  intro ω
  rw [show InfiniteVolume.reverseEquiv ω = SquareIce.reverse ω from rfl]
  exact phaseBandCoarse_reverse_pq B σ U ν hν θ x ω p q

/-- The actual uniform-offset `qp` expectation vanishes. -/
theorem integral_offset_phaseBandCoarse_qp_reverse_eq_zero
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ, ∫ ω, inner ℝ (pair 0 q)
      (phaseBandCoarse B σ U ν hν θ x ω (pair p 0)) ∂μ ∂offsetLaw U) = 0 := by
  calc
    _ = ∫ _θ, (0 : ℝ) ∂offsetLaw U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun θ => integral_phaseBandCoarse_qp_reverse_eq_zero
        B hrev σ U ν hν θ x q p)
    _ = 0 := by simp

/-- The actual uniform-offset `pq` expectation vanishes. -/
theorem integral_offset_phaseBandCoarse_pq_reverse_eq_zero
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ, ∫ ω, inner ℝ (pair p 0)
      (phaseBandCoarse B σ U ν hν θ x ω (pair 0 q)) ∂μ ∂offsetLaw U) = 0 := by
  calc
    _ = ∫ _θ, (0 : ℝ) ∂offsetLaw U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun θ => integral_phaseBandCoarse_pq_reverse_eq_zero
        B hrev σ U ν hν θ x p q)
    _ = 0 := by simp

/-- Joint environment/uniform-offset response at the symmetry centre for the
actual AE band. -/
noncomputable def phaseCentreResponse {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) (B : AEActualBandData D ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) : ℝ :=
  ∫ θ, ∫ ω, inner ℝ P
    (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω Q)
    ∂μ ∂offsetLaw (squareRect N hN)

/-- Centre-response `qp` cancellation before phase averaging. -/
theorem phaseCentreResponse_qp_reverse_eq_zero
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (q p : EuclideanSpace ℝ (Fin 2)) :
    phaseCentreResponse μ B σ hN ν hν (pair 0 q) (pair p 0) = 0 := by
  unfold phaseCentreResponse
  exact integral_offset_phaseBandCoarse_qp_reverse_eq_zero B hrev σ
    (squareRect N hN) ν hν 0 q p

/-- Centre-response `pq` cancellation before phase averaging. -/
theorem phaseCentreResponse_pq_reverse_eq_zero
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (p q : EuclideanSpace ℝ (Fin 2)) :
    phaseCentreResponse μ B σ hN ν hν (pair p 0) (pair 0 q) = 0 := by
  unfold phaseCentreResponse
  exact integral_offset_phaseBandCoarse_pq_reverse_eq_zero B hrev σ
    (squareRect N hN) ν hν 0 p q

/-- The literal uniform two-phase average after the real offset/environment
expectations. -/
noncomputable def phaseUniformCentreResponse {D : StationaryModel} {ι : Type*}
    (μ : Measure Environment) (B : AEActualBandData D ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) : ℝ :=
  (phaseCentreResponse μ B 0 hN ν hν P Q +
    phaseCentreResponse μ B 1 hN ν hν P Q) / 2

/-- Mixed `qp` cancellation survives both offset and uniform-phase averaging. -/
theorem phaseUniformCentreResponse_qp_reverse_eq_zero
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    phaseUniformCentreResponse μ B hN ν hν (pair 0 q) (pair p 0) = 0 := by
  unfold phaseUniformCentreResponse
  rw [phaseCentreResponse_qp_reverse_eq_zero B hrev 0 hN ν hν q p,
    phaseCentreResponse_qp_reverse_eq_zero B hrev 1 hN ν hν q p]
  ring

/-- Mixed `pq` cancellation survives both offset and uniform-phase averaging. -/
theorem phaseUniformCentreResponse_pq_reverse_eq_zero
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    phaseUniformCentreResponse μ B hN ν hν (pair p 0) (pair 0 q) = 0 := by
  unfold phaseUniformCentreResponse
  rw [phaseCentreResponse_pq_reverse_eq_zero B hrev 0 hN ν hν p q,
    phaseCentreResponse_pq_reverse_eq_zero B hrev 1 hN ν hν p q]
  ring

/-- Actual finite-torus `qp` cancellation.  The AE finiteness field is indexed
by the same explicit stationary torus law as the expectation. -/
theorem phaseUniformCentreResponse_qp_zero_finiteVolume
    (n : ℕ) [NeZero n] {ι : Type*}
    (B : AEActualBandData (finiteVolumeStationaryModel n) ι)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    phaseUniformCentreResponse (finiteVolumeMeasure n) B hN ν hν
      (pair 0 q) (pair p 0) = 0 :=
  phaseUniformCentreResponse_qp_reverse_eq_zero B
    (CelisoSymmetry.measurePreserving_reverse_finiteVolume n) hN ν hν q p

/-- Actual finite-torus `pq` cancellation at the same torus law. -/
theorem phaseUniformCentreResponse_pq_zero_finiteVolume
    (n : ℕ) [NeZero n] {ι : Type*}
    (B : AEActualBandData (finiteVolumeStationaryModel n) ι)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    phaseUniformCentreResponse (finiteVolumeMeasure n) B hN ν hν
      (pair p 0) (pair 0 q) = 0 :=
  phaseUniformCentreResponse_pq_reverse_eq_zero B
    (CelisoSymmetry.measurePreserving_reverse_finiteVolume n) hN ν hν p q

end
end SquareIce.CelisoReversal.AEPhaseResponse
