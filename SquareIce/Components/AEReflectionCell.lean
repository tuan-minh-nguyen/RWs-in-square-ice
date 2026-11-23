import SquareIce.Components.ActualFiniteOrbitBand
import SquareIce.Components.AEPhaseCellReversal
import SquareIce.Components.PhaseReflectedDataCell

/-!
# Reflection covariance of the actual AE weighted phase cell

This file works directly with real phase observables.  It does not manufacture
an `ActualBandData` instance (the strong marked interface is empty), and it
requires no all-environment finiteness field on the reflected representative.
The reflected observable is the literal checkerboard-phase AE band evaluated
at the reflected face and reflected environment.  Thus the existing oriented
finite-cell conjugation applies without changing the weighted variational cell.

The main conditional theorem is exact pp/qq reflection covariance after the
uniform grid-offset average.  A two-representative reflection average has zero
off-diagonal pp and qq entries under every reflection-invariant environment
law.  Equal-axis scalarity is not asserted: it would require transposition.
-/

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoReflection.AEObservableResponse

open InfiniteVolume _root_.SquareIce.ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open BandResponse SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReversal.AEPhaseResponse

noncomputable section

/-- A real observable on faces and environments, with no additional dynamics
or finiteness premise. -/
abbrev FaceObservable := Lattice → Environment → ℝ

/-- The literal phase observable of an almost-everywhere actual band. -/
def phaseObservable {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (σ : InfiniteVolume.PhaseAugmented.Phase) :
    FaceObservable := fun x ω => B.phaseValue σ x ω

/-- Reflect both the face coordinate and the oriented environment.  For the
AE phase observable this retains the true phase anchor and all seed shifts;
no equality in law of two marked bands is built into the definition. -/
def reflectObservable (H : FaceObservable) : FaceObservable :=
  fun x ω => H (reflectPoint x) (reflectEnvironment ω)

/-- The unchanged normalized weighted-cell coarse response of an arbitrary
phase observable. -/
def observableCoarse (H : FaceObservable) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) : Datum2 →ₗ[ℝ] Datum2 :=
  coarseOperator ν hν
    (Rect.streamOperator U (cellFaceData U θ x (fun y => H y ω)))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U)

/-- The same cell with the negative stream, needed by oriented reflection. -/
def observableCoarseNeg (H : FaceObservable) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) : Datum2 →ₗ[ℝ] Datum2 :=
  coarseOperator ν hν
    (Rect.streamOperator U (-cellFaceData U θ x (fun y => H y ω)))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U)

@[simp] lemma phaseBandCoarse_eq_observableCoarse {D : StationaryModel}
    {ι : Type*} (B : AEActualBandData D ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) :
    observableCoarse (phaseObservable B σ) U ν hν θ x ω =
      phaseBandCoarse B σ U ν hν θ x ω := rfl

/-- The reflected local data are exactly the existing oriented reflected face
restriction, including its one-sided endpoint conventions. -/
theorem cellFaceData_reflectObservable (H : FaceObservable) (U : Rect)
    (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    cellFaceData U (reflectOffset U θ) (reflectPoint x)
        (fun y => reflectObservable H y ω) =
      reflectFaceHeight U
        (cellFaceData U θ x (fun y => H y (reflectEnvironment ω))) := by
  exact cellFaceData_reflect U θ x (fun z => H z (reflectEnvironment ω))

/-- Exact matrix conjugation of every response entry.  In datum coordinates
this is conjugation by the signed reflection matrix, not scalar entrywise
multiplication. -/
theorem observableCoarseNeg_reflect_inner (H : FaceObservable) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (P Q : Datum2) :
    inner ℝ (pairEquiv GridReflection.reflectDatumAxis P)
      (observableCoarseNeg (reflectObservable H) U ν hν
        (reflectOffset U θ) (reflectPoint x) ω
        (pairEquiv GridReflection.reflectDatumAxis Q)) =
    inner ℝ P (observableCoarse H U ν hν θ x (reflectEnvironment ω) Q) := by
  unfold observableCoarseNeg observableCoarse
  rw [cellFaceData_reflectObservable]
  exact GridReflection.coarseOperator_reflect_inner U ν hν
    (cellFaceData U θ x (fun y => H y (reflectEnvironment ω))) P Q

lemma observableCoarse_neg_pp (H : FaceObservable) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair p 0) (observableCoarse H U ν hν θ x ω (pair q 0)) =
      inner ℝ (pair p 0) (observableCoarseNeg H U ν hν θ x ω (pair q 0)) := by
  unfold observableCoarse observableCoarseNeg
  rw [FiniteCell.SignSymmetry.Grid.streamOperator_neg]
  exact (FiniteCell.SignSymmetry.coarseOperator_neg_pp ν hν
    (Rect.streamOperator U (cellFaceData U θ x (fun y => H y ω)))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U) p q).symm

lemma observableCoarse_neg_qq (H : FaceObservable) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair 0 p) (observableCoarse H U ν hν θ x ω (pair 0 q)) =
      inner ℝ (pair 0 p) (observableCoarseNeg H U ν hν θ x ω (pair 0 q)) := by
  unfold observableCoarse observableCoarseNeg
  rw [FiniteCell.SignSymmetry.Grid.streamOperator_neg]
  exact (FiniteCell.SignSymmetry.coarseOperator_neg_qq ν hν
    (Rect.streamOperator U (cellFaceData U θ x (fun y => H y ω)))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U) p q).symm

/-- Pointwise pp reflection covariance on the positive literal stream. -/
theorem observableCoarse_reflect_pp (H : FaceObservable) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (observableCoarse (reflectObservable H) U ν hν
        (reflectOffset U θ) (reflectPoint x) ω
        (pair (GridReflection.reflectDatumAxis q) 0)) =
    inner ℝ (pair p 0)
      (observableCoarse H U ν hν θ x (reflectEnvironment ω) (pair q 0)) := by
  have hneg := observableCoarseNeg_reflect_inner H U ν hν θ x ω
    (pair p 0) (pair q 0)
  simp only [pairEquiv_reflectDatumAxis_pair_zero] at hneg
  exact (observableCoarse_neg_pp (reflectObservable H) U ν hν
    (reflectOffset U θ) (reflectPoint x) ω
    (GridReflection.reflectDatumAxis p) (GridReflection.reflectDatumAxis q)).trans hneg

/-- Pointwise qq reflection covariance on the positive literal stream. -/
theorem observableCoarse_reflect_qq (H : FaceObservable) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (observableCoarse (reflectObservable H) U ν hν
        (reflectOffset U θ) (reflectPoint x) ω
        (pair 0 (GridReflection.reflectDatumAxis q))) =
    inner ℝ (pair 0 p)
      (observableCoarse H U ν hν θ x (reflectEnvironment ω) (pair 0 q)) := by
  have hneg := observableCoarseNeg_reflect_inner H U ν hν θ x ω
    (pair 0 p) (pair 0 q)
  simp only [pairEquiv_reflectDatumAxis_zero_pair] at hneg
  exact (observableCoarse_neg_qq (reflectObservable H) U ν hν
    (reflectOffset U θ) (reflectPoint x) ω
    (GridReflection.reflectDatumAxis p) (GridReflection.reflectDatumAxis q)).trans hneg

/-- Fixed-offset pp covariance of the actual finite-cell response law. -/
theorem integral_observableCoarse_reflect_pp (H : FaceObservable)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (observableCoarse (reflectObservable H) U ν hν
        (reflectOffset U θ) (reflectPoint x) ω
        (pair (GridReflection.reflectDatumAxis q) 0)) ∂μ) =
    ∫ ω, inner ℝ (pair p 0)
      (observableCoarse H U ν hν θ x ω (pair q 0)) ∂μ := by
  have hcomp := MeasurePreserving.integral_comp'
    (f := reflectMeasurableEquiv) hreflect
    (fun ω => inner ℝ (pair p 0)
      (observableCoarse H U ν hν θ x ω (pair q 0)))
  change (∫ ω, inner ℝ (pair p 0)
    (observableCoarse H U ν hν θ x (reflectEnvironment ω) (pair q 0)) ∂μ) = _ at hcomp
  calc
    _ = ∫ ω, inner ℝ (pair p 0)
        (observableCoarse H U ν hν θ x (reflectEnvironment ω) (pair q 0)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => observableCoarse_reflect_pp H U ν hν θ x ω p q)
    _ = _ := hcomp

/-- Fixed-offset qq covariance of the actual finite-cell response law. -/
theorem integral_observableCoarse_reflect_qq (H : FaceObservable)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ ω, inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (observableCoarse (reflectObservable H) U ν hν
        (reflectOffset U θ) (reflectPoint x) ω
        (pair 0 (GridReflection.reflectDatumAxis q))) ∂μ) =
    ∫ ω, inner ℝ (pair 0 p)
      (observableCoarse H U ν hν θ x ω (pair 0 q)) ∂μ := by
  have hcomp := MeasurePreserving.integral_comp'
    (f := reflectMeasurableEquiv) hreflect
    (fun ω => inner ℝ (pair 0 p)
      (observableCoarse H U ν hν θ x ω (pair 0 q)))
  change (∫ ω, inner ℝ (pair 0 p)
    (observableCoarse H U ν hν θ x (reflectEnvironment ω) (pair 0 q)) ∂μ) = _ at hcomp
  calc
    _ = ∫ ω, inner ℝ (pair 0 p)
        (observableCoarse H U ν hν θ x (reflectEnvironment ω) (pair 0 q)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => observableCoarse_reflect_qq H U ν hν θ x ω p q)
    _ = _ := hcomp

/-- pp covariance after averaging over the literal uniform offset law. -/
theorem integral_offset_observableCoarse_reflect_pp (H : FaceObservable)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ, ∫ ω, inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (observableCoarse (reflectObservable H) U ν hν θ (reflectPoint x) ω
        (pair (GridReflection.reflectDatumAxis q) 0)) ∂μ ∂offsetLaw U) =
    ∫ θ, ∫ ω, inner ℝ (pair p 0)
      (observableCoarse H U ν hν θ x ω (pair q 0)) ∂μ ∂offsetLaw U := by
  let L : GridOffset U → ℝ := fun η => ∫ ω,
    inner ℝ (pair (GridReflection.reflectDatumAxis p) 0)
      (observableCoarse (reflectObservable H) U ν hν η (reflectPoint x) ω
        (pair (GridReflection.reflectDatumAxis q) 0)) ∂μ
  let F : GridOffset U → ℝ := fun η => ∫ ω,
    inner ℝ (pair p 0) (observableCoarse H U ν hν η x ω (pair q 0)) ∂μ
  have hcomp := MeasurePreserving.integral_comp'
    (f := reflectOffsetEquiv U) (measurePreserving_reflectOffset U) L
  change (∫ η, L (reflectOffset U η) ∂offsetLaw U) = ∫ η, L η ∂offsetLaw U at hcomp
  calc
    ∫ η, L η ∂offsetLaw U = ∫ η, L (reflectOffset U η) ∂offsetLaw U := hcomp.symm
    _ = ∫ η, F η ∂offsetLaw U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun η => integral_observableCoarse_reflect_pp
        H hreflect U ν hν η x p q)

/-- qq covariance after averaging over the literal uniform offset law. -/
theorem integral_offset_observableCoarse_reflect_qq (H : FaceObservable)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (∫ θ, ∫ ω, inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (observableCoarse (reflectObservable H) U ν hν θ (reflectPoint x) ω
        (pair 0 (GridReflection.reflectDatumAxis q))) ∂μ ∂offsetLaw U) =
    ∫ θ, ∫ ω, inner ℝ (pair 0 p)
      (observableCoarse H U ν hν θ x ω (pair 0 q)) ∂μ ∂offsetLaw U := by
  let L : GridOffset U → ℝ := fun η => ∫ ω,
    inner ℝ (pair 0 (GridReflection.reflectDatumAxis p))
      (observableCoarse (reflectObservable H) U ν hν η (reflectPoint x) ω
        (pair 0 (GridReflection.reflectDatumAxis q))) ∂μ
  let F : GridOffset U → ℝ := fun η => ∫ ω,
    inner ℝ (pair 0 p) (observableCoarse H U ν hν η x ω (pair 0 q)) ∂μ
  have hcomp := MeasurePreserving.integral_comp'
    (f := reflectOffsetEquiv U) (measurePreserving_reflectOffset U) L
  change (∫ η, L (reflectOffset U η) ∂offsetLaw U) = ∫ η, L η ∂offsetLaw U at hcomp
  calc
    ∫ η, L η ∂offsetLaw U = ∫ η, L (reflectOffset U η) ∂offsetLaw U := hcomp.symm
    _ = ∫ η, F η ∂offsetLaw U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun η => integral_observableCoarse_reflect_qq
        H hreflect U ν hν η x p q)

/-- Joint environment/uniform-offset response at the symmetry centre. -/
noncomputable def centreResponse (μ : Measure Environment) (H : FaceObservable)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) : ℝ :=
  ∫ θ, ∫ ω, inner ℝ P
    (observableCoarse H (squareRect N hN) ν hν θ 0 ω Q)
    ∂μ ∂offsetLaw (squareRect N hN)

lemma centreResponse_neg_left (μ : Measure Environment) (H : FaceObservable)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    centreResponse μ H hN ν hν (-P) Q = -centreResponse μ H hN ν hν P Q := by
  unfold centreResponse
  simp_rw [inner_neg_left, integral_neg]

/-- Reflection covariance of the centred pp response, with both reflected
vectors visible on the left. -/
theorem centreResponse_reflect_pp (H : FaceObservable) {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    centreResponse μ (reflectObservable H) hN ν hν
      (pair (GridReflection.reflectDatumAxis p) 0)
      (pair (GridReflection.reflectDatumAxis q) 0) =
    centreResponse μ H hN ν hν (pair p 0) (pair q 0) := by
  simpa only [centreResponse, reflectPoint_zero] using
    integral_offset_observableCoarse_reflect_pp H hreflect
      (squareRect N hN) ν hν 0 p q

/-- Reflection covariance of the centred qq response. -/
theorem centreResponse_reflect_qq (H : FaceObservable) {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    centreResponse μ (reflectObservable H) hN ν hν
      (pair 0 (GridReflection.reflectDatumAxis p))
      (pair 0 (GridReflection.reflectDatumAxis q)) =
    centreResponse μ H hN ν hν (pair 0 p) (pair 0 q) := by
  simpa only [centreResponse, reflectPoint_zero] using
    integral_offset_observableCoarse_reflect_qq H hreflect
      (squareRect N hN) ν hν 0 p q

/-- Standard datum-coordinate basis vectors. -/
def e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
def e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

@[simp] lemma reflect_e0 : GridReflection.reflectDatumAxis e0 = -e0 := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  fin_cases i <;> simp [e0, GridReflection.reflectDatumAxis]

@[simp] lemma reflect_e1 : GridReflection.reflectDatumAxis e1 = e1 := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  fin_cases i <;> simp [e1, GridReflection.reflectDatumAxis]

@[simp] lemma pair_neg_zero (p : EuclideanSpace ℝ (Fin 2)) :
    pair (-p) (0 : EuclideanSpace ℝ (Fin 2)) = -(pair p 0) := by
  apply pair_ext <;> simp

@[simp] lemma pair_zero_neg (q : EuclideanSpace ℝ (Fin 2)) :
    pair (0 : EuclideanSpace ℝ (Fin 2)) (-q) = -(pair 0 q) := by
  apply pair_ext <;> simp

/-- Average of the original observable and its independently defined reflected
representative.  No individual-cell scalarity premise is present. -/
noncomputable def reflectionMean (μ : Measure Environment) (H : FaceObservable)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) : ℝ :=
  (centreResponse μ H hN ν hν P Q +
    centreResponse μ (reflectObservable H) hN ν hν P Q) / 2

/-- Exact pp off-diagonal cancellation after genuine reflection averaging. -/
theorem reflectionMean_pp01_zero (H : FaceObservable) {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    reflectionMean μ H hN ν hν (pair e0 0) (pair e1 0) = 0 := by
  let A := centreResponse μ H hN ν hν (pair e0 0) (pair e1 0)
  have hR := centreResponse_reflect_pp H hreflect hN ν hν e0 e1
  rw [reflect_e0, reflect_e1, pair_neg_zero, centreResponse_neg_left] at hR
  have hR' : centreResponse μ (reflectObservable H) hN ν hν
      (pair e0 0) (pair e1 0) = -A := by linarith
  unfold reflectionMean
  change (A + _) / 2 = 0
  rw [hR']
  ring

/-- Exact qq off-diagonal cancellation after genuine reflection averaging. -/
theorem reflectionMean_qq01_zero (H : FaceObservable) {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    reflectionMean μ H hN ν hν (pair 0 e0) (pair 0 e1) = 0 := by
  let A := centreResponse μ H hN ν hν (pair 0 e0) (pair 0 e1)
  have hR := centreResponse_reflect_qq H hreflect hN ν hν e0 e1
  rw [reflect_e0, reflect_e1, pair_zero_neg, centreResponse_neg_left] at hR
  have hR' : centreResponse μ (reflectObservable H) hN ν hν
      (pair 0 e0) (pair 0 e1) = -A := by linarith
  unfold reflectionMean
  change (A + _) / 2 = 0
  rw [hR']
  ring

/-- The unchanged weighted-cell response is self-adjoint at every realization. -/
lemma centreResponse_symm (μ : Measure Environment) (H : FaceObservable)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    centreResponse μ H hN ν hν P Q = centreResponse μ H hN ν hν Q P := by
  unfold centreResponse
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  unfold observableCoarse
  simpa only [real_inner_comm] using
    (coarseOperator_isSymmetric ν hν
      (Rect.streamOperator (squareRect N hN)
        (cellFaceData (squareRect N hN) θ 0 (fun y => H y ω)))
      (datumConstant (squareRect N hN)) (Rect.potZero (squareRect N hN))
      (Rect.solZero (squareRect N hN)) P Q).symm

/-- The two-representative response remains symmetric. -/
lemma reflectionMean_symm (μ : Measure Environment) (H : FaceObservable)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    reflectionMean μ H hN ν hν P Q = reflectionMean μ H hN ν hν Q P := by
  unfold reflectionMean
  rw [centreResponse_symm μ H hN ν hν P Q,
    centreResponse_symm μ (reflectObservable H) hN ν hν P Q]

/-- The reverse pp off-diagonal entry vanishes as well. -/
theorem reflectionMean_pp10_zero (H : FaceObservable) {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    reflectionMean μ H hN ν hν (pair e1 0) (pair e0 0) = 0 := by
  rw [reflectionMean_symm]
  exact reflectionMean_pp01_zero H hreflect hN ν hν

/-- The reverse qq off-diagonal entry vanishes as well. -/
theorem reflectionMean_qq10_zero (H : FaceObservable) {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    reflectionMean μ H hN ν hν (pair 0 e1) (pair 0 e0) = 0 := by
  rw [reflectionMean_symm]
  exact reflectionMean_qq01_zero H hreflect hN ν hν

end
end SquareIce.CelisoReflection.AEObservableResponse


/-!
## The genuine sixteen-sample defect orbit

The single nonzero even defect lies on the vertical reflection axis.  Hence
reflection fixes the underlying four-torus height and permutes its sixteen
translates.  The proof below keeps this fact separate from the generic cell
argument; it is not inferred from finite-volume uniform-square-ice counts.
-/

namespace SquareIce.FiniteOrbitExample.AEReflection

open Components ComponentBandBridge ComponentTranslation InfiniteVolume TorusLimit
open Environment Environment.Torus CelisoReflection
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open CrossingFirstMoment.OrbitFiniteEnergy
open CrossingFirstMoment.OrbitFiniteEnergy.FourData
open MeasureTheory ProbabilityTheory
open SquareIce.CelisoReflection.AEObservableResponse

noncomputable section

/-- Normalized heights determine all arrows by their defining difference
relations. -/
lemma environment_eq_of_normalizedHeight_eq {ω η : Environment}
    (h : normalizedHeight ω = normalizedHeight η) : ω = η := by
  apply Environment.ext
  · funext x
    have hω := (normalizedHeight_rep ω x).1
    have hη := (normalizedHeight_rep η x).1
    calc
      ω.omega1 x = normalizedHeight ω x - normalizedHeight ω (x - (0, 1)) := hω
      _ = normalizedHeight η x - normalizedHeight η (x - (0, 1)) := by rw [h]
      _ = η.omega1 x := hη.symm
  · funext x
    have hω := (normalizedHeight_rep ω x).2
    have hη := (normalizedHeight_rep η x).2
    calc
      ω.omega2 x = normalizedHeight ω (x - (1, 0)) - normalizedHeight ω x := hω
      _ = normalizedHeight η (x - (1, 0)) - normalizedHeight η x := by rw [h]
      _ = η.omega2 x := hη.symm

/-- The defect at `(2,0)` is fixed by reflection modulo four. -/
lemma defectData_value_reflect (z : Vertex 4) :
    defectData.value (reflectVertex 4 z) = defectData.value z := by
  fin_cases z <;> decide +kernel

/-- The full periodic defect height is fixed by one-axis reflection. -/
lemma defectHeight_reflectPoint (x : Lattice) :
    defectHeight.1.1 (reflectPoint x) = defectHeight.1.1 x := by
  change defectData.value (vertexMod 4 (reflectPoint x)) =
    defectData.value (vertexMod 4 x)
  rw [vertexMod_reflectPoint]
  exact defectData_value_reflect _

/-- Reflection permutes the translated normalized heights, including the
normalization subtraction. -/
lemma sampleHeight_reflect (z : Vertex 4) (x : Lattice) :
    sampleHeight (reflectVertex 4 z) x = sampleHeight z (reflectPoint x) := by
  unfold sampleHeight translatedHeight
  have hmod₁ : vertexMod 4 (x + planeRepresentative (reflectVertex 4 z)) =
      vertexMod 4 (x + reflectPoint (planeRepresentative z)) := by
    rw [vertexMod_add, vertexMod_add, vertexMod_planeRepresentative,
      vertexMod_reflectPoint, vertexMod_planeRepresentative]
  have hmod₂ : vertexMod 4 (planeRepresentative (reflectVertex 4 z)) =
      vertexMod 4 (reflectPoint (planeRepresentative z)) := by
    rw [vertexMod_planeRepresentative, vertexMod_reflectPoint,
      vertexMod_planeRepresentative]
  rw [torusHeight_apply_of_vertexMod_eq (h := defectHeight) 4 hmod₁,
    torusHeight_apply_of_vertexMod_eq (h := defectHeight) 4 hmod₂]
  have hpoint : reflectPoint (reflectPoint x + planeRepresentative z) =
      x + reflectPoint (planeRepresentative z) := by
    apply Prod.ext <;> simp [reflectPoint, add_comm]
  calc
    defectHeight.1.1 (x + reflectPoint (planeRepresentative z)) -
        defectHeight.1.1 (reflectPoint (planeRepresentative z)) =
      defectHeight.1.1 (reflectPoint (reflectPoint x + planeRepresentative z)) -
        defectHeight.1.1 (reflectPoint (planeRepresentative z)) := by rw [hpoint]
    _ = defectHeight.1.1 (reflectPoint x + planeRepresentative z) -
        defectHeight.1.1 (planeRepresentative z) := by
      rw [defectHeight_reflectPoint, defectHeight_reflectPoint]

/-- The actual sampled normalized heights have the same reflection law. -/
lemma normalizedHeight_sampleEnv_reflect (z : Vertex 4) (x : Lattice) :
    normalizedHeight (reflectEnvironment (sampleEnv z)) x =
      normalizedHeight (sampleEnv (reflectVertex 4 z)) x := by
  rw [normalizedHeight_reflectEnvironment, normalizedHeight_sampleEnv,
    normalizedHeight_sampleEnv, sampleHeight_reflect]

/-- Reflection literally permutes the sixteen actual environments. -/
theorem reflect_sampleEnv (z : Vertex 4) :
    reflectEnvironment (sampleEnv z) = sampleEnv (reflectVertex 4 z) := by
  apply environment_eq_of_normalizedHeight_eq
  funext x
  exact normalizedHeight_sampleEnv_reflect z x

/-- The finite-orbit law is invariant under the oriented one-axis reflection. -/
theorem orbitMeasure_map_reflect :
    Measure.map reflectEnvironment orbitMeasure = orbitMeasure := by
  unfold orbitMeasure
  rw [Measure.map_map measurable_reflectEnvironment measurable_sampleEnv]
  simp only [Function.comp_def]
  simp_rw [reflect_sampleEnv]
  calc
    Measure.map (fun z => sampleEnv (reflectVertex 4 z)) orbitUniform =
        Measure.map sampleEnv (Measure.map (reflectVertex 4) orbitUniform) := by
      rw [Measure.map_map measurable_sampleEnv Measurable.of_discrete]
      rfl
    _ = Measure.map sampleEnv orbitUniform := by
      let e : Vertex 4 ≃ Vertex 4 :=
        { toFun := reflectVertex 4
          invFun := reflectVertex 4
          left_inv := reflectVertex_involutive 4
          right_inv := reflectVertex_involutive 4 }
      exact congrArg (Measure.map sampleEnv) (uniformPmfMeasure_map_equiv e)

/-- Reflection invariance as a `MeasurePreserving` field on the supplied model. -/
theorem measurePreserving_reflect_model :
    MeasurePreserving reflectEnvironment model.π model.π :=
  ⟨measurable_reflectEnvironment, orbitMeasure_map_reflect⟩

/-- The genuine Unit-indexed AE band has zero pp off-diagonal response after
averaging the original and reflected observables.  Both checkerboard phases,
all square sizes and all positive cell weights are included. -/
theorem actualBand_reflectionMean_pp01_zero
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    reflectionMean model.π (phaseObservable actualBand σ) hN ν hν
      (pair e0 0) (pair e1 0) = 0 :=
  reflectionMean_pp01_zero _ measurePreserving_reflect_model hN ν hν

/-- The corresponding exact qq off-diagonal cancellation on the same genuine
finite-orbit AE instance. -/
theorem actualBand_reflectionMean_qq01_zero
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    reflectionMean model.π (phaseObservable actualBand σ) hN ν hν
      (pair 0 e0) (pair 0 e1) = 0 :=
  reflectionMean_qq01_zero _ measurePreserving_reflect_model hN ν hν

/-- The reverse pp off-diagonal entry on the actual AE instance. -/
theorem actualBand_reflectionMean_pp10_zero
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    reflectionMean model.π (phaseObservable actualBand σ) hN ν hν
      (pair e1 0) (pair e0 0) = 0 :=
  reflectionMean_pp10_zero _ measurePreserving_reflect_model hN ν hν

/-- The reverse qq off-diagonal entry on the actual AE instance. -/
theorem actualBand_reflectionMean_qq10_zero
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    reflectionMean model.π (phaseObservable actualBand σ) hN ν hν
      (pair 0 e1) (pair 0 e0) = 0 :=
  reflectionMean_qq10_zero _ measurePreserving_reflect_model hN ν hν

end
end SquareIce.FiniteOrbitExample.AEReflection
