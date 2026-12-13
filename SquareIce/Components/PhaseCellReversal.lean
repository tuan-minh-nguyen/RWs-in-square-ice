import SquareIce.Components.PhaseSquareOrbitScalarity
import SquareIce.Analysis.FiniteCell.CellSignSymmetry

set_option maxHeartbeats 400000

/-!
# Reversal cancellation for the literal checkerboard-phase cell response

Global arrow reversal commutes with the odd phase-anchor translation.  Thus
both labelled phase values negate, and the potential/flux blocks of the actual
weighted coarse response are odd observables.  Their expectations vanish under
any reversal-invariant law, including the finite torus and every supplied torus
cluster.  Offset and uniform two-phase averages are kept explicit.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce.CelisoReversal.PhaseResponse

open InfiniteVolume _root_.SquareIce.ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose.SquareOrbit
open TorusLimit

noncomputable section

/-- Reversal commutes with every spatial translation of an ice environment. -/
lemma translate_reverse (z : Lattice) (ω : Environment) :
    translate z (SquareIce.reverse ω) = SquareIce.reverse (translate z ω) := by
  rfl

/-- Both checkerboard-phase values are odd under genuine height reversal. -/
theorem _root_.SquareIce.ComponentBandBridge.ActualBandData.phaseValue_reverse
    {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (x : Lattice) (ω : Environment) :
    B.phaseValue σ x (SquareIce.reverse ω) = -B.phaseValue σ x ω := by
  unfold ActualBandData.phaseValue
  rw [translate_reverse, B.value_reverse]

/-- The local face data of each labelled phase therefore negate exactly. -/
@[simp] lemma phaseCellFaceData_reverse {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    phaseCellFaceData B σ U θ x (SquareIce.reverse ω) =
      -phaseCellFaceData B σ U θ x ω := by
  funext f
  change B.phaseValue σ _ (SquareIce.reverse ω) = -B.phaseValue σ _ ω
  exact B.phaseValue_reverse σ _ ω

/-- The flux-row/potential-column block of the weighted phase response is odd. -/
lemma phaseBandCoarse_reverse_qp {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (q p : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair 0 q)
      (phaseBandCoarse B σ U ν hν θ x (SquareIce.reverse ω) (pair p 0)) =
    -inner ℝ (pair 0 q) (phaseBandCoarse B σ U ν hν θ x ω (pair p 0)) := by
  unfold phaseBandCoarse
  rw [phaseCellFaceData_reverse,
    FiniteCell.SignSymmetry.Grid.coarseOperator_streamNeg_qp]

/-- The potential-row/flux-column block is odd for the same literal response. -/
lemma phaseBandCoarse_reverse_pq {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair p 0)
      (phaseBandCoarse B σ U ν hν θ x (SquareIce.reverse ω) (pair 0 q)) =
    -inner ℝ (pair p 0) (phaseBandCoarse B σ U ν hν θ x ω (pair 0 q)) := by
  unfold phaseBandCoarse
  rw [phaseCellFaceData_reverse,
    FiniteCell.SignSymmetry.Grid.coarseOperator_streamNeg_pq]

/-- Fixed-offset qp cancellation under any reversal-invariant environment law. -/
theorem integral_phaseBandCoarse_qp_reverse_eq_zero {ι : Type*}
    (B : ActualBandData ι) {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair 0 q)
      (phaseBandCoarse B σ U ν hν θ x ω (pair p 0)) ∂μ) = 0 := by
  apply CelisoSignSymmetry.integral_eq_zero_of_sign InfiniteVolume.reverseEquiv hrev
  intro ω
  rw [show InfiniteVolume.reverseEquiv ω = SquareIce.reverse ω from rfl]
  exact phaseBandCoarse_reverse_qp B σ U ν hν θ x ω q p

/-- Fixed-offset pq cancellation under the same hypothesis. -/
theorem integral_phaseBandCoarse_pq_reverse_eq_zero {ι : Type*}
    (B : ActualBandData ι) {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair p 0)
      (phaseBandCoarse B σ U ν hν θ x ω (pair 0 q)) ∂μ) = 0 := by
  apply CelisoSignSymmetry.integral_eq_zero_of_sign InfiniteVolume.reverseEquiv hrev
  intro ω
  rw [show InfiniteVolume.reverseEquiv ω = SquareIce.reverse ω from rfl]
  exact phaseBandCoarse_reverse_pq B σ U ν hν θ x ω p q

/-- The qp cancellation survives the actual uniform-offset average. -/
theorem integral_offset_phaseBandCoarse_qp_reverse_eq_zero {ι : Type*}
    (B : ActualBandData ι) {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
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

/-- The pq cancellation survives the actual uniform-offset average. -/
theorem integral_offset_phaseBandCoarse_pq_reverse_eq_zero {ι : Type*}
    (B : ActualBandData ι) {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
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

/-- The centre response of each literal labelled phase has zero qp block. -/
theorem phaseCentreResponse_qp_reverse_eq_zero {ι : Type*}
    (B : ActualBandData ι) {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (q p : EuclideanSpace ℝ (Fin 2)) :
    phaseCentreResponse μ B σ hN ν hν (pair 0 q) (pair p 0) = 0 := by
  unfold phaseCentreResponse
  exact integral_offset_phaseBandCoarse_qp_reverse_eq_zero B hrev σ
    (squareRect N hN) ν hν 0 q p

/-- The centre response of each literal labelled phase has zero pq block. -/
theorem phaseCentreResponse_pq_reverse_eq_zero {ι : Type*}
    (B : ActualBandData ι) {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (p q : EuclideanSpace ℝ (Fin 2)) :
    phaseCentreResponse μ B σ hN ν hν (pair p 0) (pair 0 q) = 0 := by
  unfold phaseCentreResponse
  exact integral_offset_phaseBandCoarse_pq_reverse_eq_zero B hrev σ
    (squareRect N hN) ν hν 0 p q

/-- Uniform average over the two literal checkerboard phases, after the real
uniform-offset and environment expectations. -/
noncomputable def phaseUniformCentreResponse {ι : Type*} (μ : Measure Environment)
    (B : ActualBandData ι) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) : ℝ :=
  (phaseCentreResponse μ B 0 hN ν hν P Q +
    phaseCentreResponse μ B 1 hN ν hν P Q) / 2

/-- Reversal removes qp after both the offset and uniform-phase averages. -/
theorem phaseUniformCentreResponse_qp_reverse_eq_zero {ι : Type*}
    (B : ActualBandData ι) {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    phaseUniformCentreResponse μ B hN ν hν (pair 0 q) (pair p 0) = 0 := by
  unfold phaseUniformCentreResponse
  rw [phaseCentreResponse_qp_reverse_eq_zero B hrev 0 hN ν hν q p,
    phaseCentreResponse_qp_reverse_eq_zero B hrev 1 hN ν hν q p]
  ring

/-- Reversal removes pq after both the offset and uniform-phase averages. -/
theorem phaseUniformCentreResponse_pq_reverse_eq_zero {ι : Type*}
    (B : ActualBandData ι) {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    phaseUniformCentreResponse μ B hN ν hν (pair p 0) (pair 0 q) = 0 := by
  unfold phaseUniformCentreResponse
  rw [phaseCentreResponse_pq_reverse_eq_zero B hrev 0 hN ν hν p q,
    phaseCentreResponse_pq_reverse_eq_zero B hrev 1 hN ν hν p q]
  ring

/-- Actual finite-torus qp cancellation with both phase and offset averaging. -/
theorem phaseUniformCentreResponse_qp_zero_finiteVolume {ι : Type*}
    (B : ActualBandData ι) (n : ℕ) [NeZero n] {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (q p : EuclideanSpace ℝ (Fin 2)) :
    phaseUniformCentreResponse (TorusLimit.finiteVolumeMeasure n) B hN ν hν
      (pair 0 q) (pair p 0) = 0 :=
  phaseUniformCentreResponse_qp_reverse_eq_zero B
    (CelisoSymmetry.measurePreserving_reverse_finiteVolume n) hN ν hν q p

/-- Actual finite-torus pq cancellation with both phase and offset averaging. -/
theorem phaseUniformCentreResponse_pq_zero_finiteVolume {ι : Type*}
    (B : ActualBandData ι) (n : ℕ) [NeZero n] {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (p q : EuclideanSpace ℝ (Fin 2)) :
    phaseUniformCentreResponse (TorusLimit.finiteVolumeMeasure n) B hN ν hν
      (pair p 0) (pair 0 q) = 0 :=
  phaseUniformCentreResponse_pq_reverse_eq_zero B
    (CelisoSymmetry.measurePreserving_reverse_finiteVolume n) hN ν hν p q

/-- Supplied torus-cluster qp cancellation with both phase and offset averages. -/
theorem phaseUniformCentreResponse_qp_zero_of_torus_cluster {ι : Type*}
    (B : ActualBandData ι) {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (TorusLimit.torusProbability ∘ φ)
      Filter.atTop (nhds π)) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (q p : EuclideanSpace ℝ (Fin 2)) :
    phaseUniformCentreResponse (π : Measure Environment) B hN ν hν
      (pair 0 q) (pair p 0) = 0 :=
  phaseUniformCentreResponse_qp_reverse_eq_zero B
    (TorusLimit.measurePreserving_reverse_of_torus_cluster hlim) hN ν hν q p

/-- Supplied torus-cluster pq cancellation with both phase and offset averages. -/
theorem phaseUniformCentreResponse_pq_zero_of_torus_cluster {ι : Type*}
    (B : ActualBandData ι) {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (TorusLimit.torusProbability ∘ φ)
      Filter.atTop (nhds π)) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (p q : EuclideanSpace ℝ (Fin 2)) :
    phaseUniformCentreResponse (π : Measure Environment) B hN ν hν
      (pair p 0) (pair 0 q) = 0 :=
  phaseUniformCentreResponse_pq_reverse_eq_zero B
    (TorusLimit.measurePreserving_reverse_of_torus_cluster hlim) hN ν hν p q

/-- Every mixed qp entry of the explicit four-orbit mean also vanishes. -/
theorem orbitMean_qp_reverse_eq_zero {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (q p : EuclideanSpace ℝ (Fin 2)) :
    orbitMean μ B σ hN ν hν (pair 0 q) (pair p 0) = 0 := by
  have h (D : ActualBandData ι) :
      phaseCentreResponse μ D σ hN ν hν (pair 0 q) (pair p 0) = 0 :=
    phaseCentreResponse_qp_reverse_eq_zero D hrev σ hN ν hν q p
  simp only [orbitMean, h, add_zero, zero_div]

/-- Every mixed pq entry of the explicit four-orbit mean also vanishes. -/
theorem orbitMean_pq_reverse_eq_zero {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment} (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (p q : EuclideanSpace ℝ (Fin 2)) :
    orbitMean μ B σ hN ν hν (pair p 0) (pair 0 q) = 0 := by
  have h (D : ActualBandData ι) :
      phaseCentreResponse μ D σ hN ν hν (pair p 0) (pair 0 q) = 0 :=
    phaseCentreResponse_pq_reverse_eq_zero D hrev σ hN ν hν p q
  simp only [orbitMean, h, add_zero, zero_div]

end
end SquareIce.CelisoReversal.PhaseResponse
