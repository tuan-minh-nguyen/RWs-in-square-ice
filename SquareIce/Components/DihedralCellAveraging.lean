import SquareIce.Components.AEReflectionCell
import SquareIce.Components.BandCoarseTranspose

/-!
# Dihedral law averaging and four-observable cell isotropy

The single-defect translation orbit is not assumed to be transpose invariant.
This file uses the full eight-word dihedral pushforward average of an arbitrary
environment law.  The average is invariant under the oriented reflection and
transposition.  On that law, four explicitly transported face observables have
scalar pp and qq centre-response blocks after the usual uniform-offset average.
No identification with the unaugmented original cell is made.
-/

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoTranspose.DihedralObservable

open InfiniteVolume ComponentBandBridge Components TorusLimit
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open CrossingFirstMoment.OrbitFiniteEnergy CrossingFirstMoment.OrbitFiniteEnergy.FourData
open Environment.Torus
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoTranspose.BandResponse
open SquareIce.CelisoReflection.GridTranspose

noncomputable section

local notation "R" => CelisoReflection.reflectEnvironment
local notation "T" => TorusLimit.transposeEnvironment

/-- The two order-two environment generators commute past one another after
four factors: both alternating length-four words are the same half-turn. -/
lemma reflect_transpose_half_turn (ω : Environment) :
    R (T (R (T ω))) = T (R (T (R ω))) := by
  apply Environment.ext <;> funext x <;> rcases x with ⟨x, y⟩ <;>
    simp [CelisoReflection.reflectEnvironment, TorusLimit.transposeEnvironment,
      CelisoReflection.reflectPoint, TorusLimit.swapPoint]

local notation "RT" => (R ∘ T)
local notation "TR" => (T ∘ R)
local notation "RTR" => ((R ∘ T) ∘ R)
local notation "TRT" => ((T ∘ R) ∘ T)
local notation "RTRT" => (((R ∘ T) ∘ R) ∘ T)

/-- All eight dihedral pushes of a law, with multiplicity retained. -/
noncomputable def dihedralAverage (μ : Measure Environment) : Measure Environment :=
  (8 : ℝ≥0∞)⁻¹ •
    (μ + Measure.map R μ + Measure.map T μ + Measure.map RT μ +
      Measure.map TR μ + Measure.map RTR μ + Measure.map TRT μ + Measure.map RTRT μ)

private lemma id_fun_eq : (fun ω : Environment => ω) = id := rfl
private lemma reflect_fun_eq : (fun ω : Environment => R ω) = R := rfl
private lemma transpose_fun_eq : (fun ω : Environment => T ω) = T := rfl

lemma map_reflect_dihedralAverage (μ : Measure Environment) :
    Measure.map R (dihedralAverage μ) = dihedralAverage μ := by
  unfold dihedralAverage
  rw [Measure.map_smul]
  simp only [Measure.map_add _ _ measurable_reflectEnvironment]
  rw [Measure.map_map measurable_reflectEnvironment measurable_reflectEnvironment]
  rw [Measure.map_map measurable_reflectEnvironment measurable_transposeEnvironment]
  rw [Measure.map_map measurable_reflectEnvironment
    (measurable_reflectEnvironment.comp measurable_transposeEnvironment)]
  rw [Measure.map_map measurable_reflectEnvironment
    (measurable_transposeEnvironment.comp measurable_reflectEnvironment)]
  rw [Measure.map_map measurable_reflectEnvironment
    ((measurable_reflectEnvironment.comp measurable_transposeEnvironment).comp
      measurable_reflectEnvironment)]
  rw [Measure.map_map measurable_reflectEnvironment
    ((measurable_transposeEnvironment.comp measurable_reflectEnvironment).comp
      measurable_transposeEnvironment)]
  rw [Measure.map_map measurable_reflectEnvironment
    (((measurable_reflectEnvironment.comp measurable_transposeEnvironment).comp
      measurable_reflectEnvironment).comp measurable_transposeEnvironment)]
  simp only [Function.comp_def, CelisoReflection.reflectEnvironment_involutive,
    id_fun_eq, reflect_fun_eq, transpose_fun_eq, Measure.map_id]
  congr 1
  ac_rfl

lemma map_transpose_dihedralAverage (μ : Measure Environment) :
    Measure.map T (dihedralAverage μ) = dihedralAverage μ := by
  unfold dihedralAverage
  rw [Measure.map_smul]
  simp only [Measure.map_add _ _ measurable_transposeEnvironment]
  rw [Measure.map_map measurable_transposeEnvironment measurable_reflectEnvironment]
  rw [Measure.map_map measurable_transposeEnvironment measurable_transposeEnvironment]
  rw [Measure.map_map measurable_transposeEnvironment
    (measurable_reflectEnvironment.comp measurable_transposeEnvironment)]
  rw [Measure.map_map measurable_transposeEnvironment
    (measurable_transposeEnvironment.comp measurable_reflectEnvironment)]
  rw [Measure.map_map measurable_transposeEnvironment
    ((measurable_reflectEnvironment.comp measurable_transposeEnvironment).comp
      measurable_reflectEnvironment)]
  rw [Measure.map_map measurable_transposeEnvironment
    ((measurable_transposeEnvironment.comp measurable_reflectEnvironment).comp
      measurable_transposeEnvironment)]
  rw [Measure.map_map measurable_transposeEnvironment
    (((measurable_reflectEnvironment.comp measurable_transposeEnvironment).comp
      measurable_reflectEnvironment).comp measurable_transposeEnvironment)]
  simp only [Function.comp_def, CelisoReflection.reflectEnvironment_involutive,
    CelisoTranspose.transposeEnvironment_involutive, reflect_transpose_half_turn,
    id_fun_eq, reflect_fun_eq, transpose_fun_eq, Measure.map_id]
  congr 1
  ac_rfl

lemma measurePreserving_reflect_dihedralAverage (μ : Measure Environment) :
    MeasurePreserving R (dihedralAverage μ) (dihedralAverage μ) :=
  ⟨measurable_reflectEnvironment, map_reflect_dihedralAverage μ⟩

lemma measurePreserving_transpose_dihedralAverage (μ : Measure Environment) :
    MeasurePreserving T (dihedralAverage μ) (dihedralAverage μ) :=
  ⟨measurable_transposeEnvironment, map_transpose_dihedralAverage μ⟩

/-- The oriented transposed observable.  For an AE phase observable this is
exactly `phaseValue_phaseTransposedData`; its seed-anchor correction is already
contained in that fixed-centre formula. -/
def transposeObservable (H : FaceObservable) : FaceObservable :=
  fun x ω => -H (swapPoint x) (transposeEnvironment ω)

lemma cellFaceData_transposeObservable (H : FaceObservable) {N : ℕ} (hN : 0 < N)
    (θ : GridOffset (squareRect N hN)) (x : Lattice) (ω : Environment) :
    cellFaceData (squareRect N hN) (transposeOffset hN θ) (swapPoint x)
        (fun y => transposeObservable H y ω) =
      -transposeFaceHeight hN
        (cellFaceData (squareRect N hN) θ x (fun y => H y (transposeEnvironment ω))) := by
  unfold transposeObservable
  let K : Lattice → ℝ := fun y => H y (transposeEnvironment ω)
  change -cellFaceData (squareRect N hN) (transposeOffset hN θ) (swapPoint x)
      (fun y => K (swapPoint y)) =
    -transposeFaceHeight hN (cellFaceData (squareRect N hN) θ x K)
  rw [cellFaceData_transpose]

/-- Pointwise oriented transposition covariance of every coarse-response
entry, before any averaging or law-invariance assumption. -/
theorem observableCoarse_transpose_inner (H : FaceObservable) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset (squareRect N hN))
    (x : Lattice) (ω : Environment) (P Q : Datum2) :
    inner ℝ (pairEquiv transposeDatumAxis P)
      (observableCoarse (transposeObservable H) (squareRect N hN) ν hν
        (transposeOffset hN θ) (swapPoint x) ω (pairEquiv transposeDatumAxis Q)) =
    inner ℝ P (observableCoarse H (squareRect N hN) ν hν θ x
      (transposeEnvironment ω) Q) := by
  unfold observableCoarse
  rw [cellFaceData_transposeObservable]
  exact SquareIce.CelisoReflection.GridTranspose.coarseOperator_transpose_inner hN ν hν
    (cellFaceData (squareRect N hN) θ x (fun y => H y (transposeEnvironment ω))) P Q

/-- Expected fixed-offset transposition covariance. -/
theorem integral_observableCoarse_transpose_inner (H : FaceObservable)
    {μ : Measure Environment} (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (θ : GridOffset (squareRect N hN)) (x : Lattice) (P Q : Datum2) :
    (∫ ω, inner ℝ (pairEquiv transposeDatumAxis P)
      (observableCoarse (transposeObservable H) (squareRect N hN) ν hν
        (transposeOffset hN θ) (swapPoint x) ω (pairEquiv transposeDatumAxis Q)) ∂μ) =
    ∫ ω, inner ℝ P (observableCoarse H (squareRect N hN) ν hν θ x ω Q) ∂μ := by
  have hcomp := MeasurePreserving.integral_comp'
    (f := CelisoSymmetry.transposeMeasurableEquiv) htrans
    (fun ω => inner ℝ P (observableCoarse H (squareRect N hN) ν hν θ x ω Q))
  change (∫ ω, inner ℝ P (observableCoarse H (squareRect N hN) ν hν θ x
      (transposeEnvironment ω) Q) ∂μ) = _ at hcomp
  calc
    _ = ∫ ω, inner ℝ P (observableCoarse H (squareRect N hN) ν hν θ x
        (transposeEnvironment ω) Q) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => observableCoarse_transpose_inner H hN ν hν θ x ω P Q)
    _ = _ := hcomp

/-- Uniform-offset transposition covariance at the symmetry centre. -/
theorem integral_offset_observableCoarse_transpose_inner (H : FaceObservable)
    {μ : Measure Environment} (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    (∫ θ, ∫ ω, inner ℝ (pairEquiv transposeDatumAxis P)
      (observableCoarse (transposeObservable H) (squareRect N hN) ν hν θ 0 ω
        (pairEquiv transposeDatumAxis Q)) ∂μ ∂offsetLaw (squareRect N hN)) =
    ∫ θ, ∫ ω, inner ℝ P
      (observableCoarse H (squareRect N hN) ν hν θ 0 ω Q)
      ∂μ ∂offsetLaw (squareRect N hN) := by
  letI : NeZero N := ⟨hN.ne'⟩
  letI : Fintype (GridOffset (squareRect N hN)) := by
    change Fintype (ZMod N × ZMod N)
    infer_instance
  let L : GridOffset (squareRect N hN) → ℝ := fun η => ∫ ω,
    inner ℝ (pairEquiv transposeDatumAxis P)
      (observableCoarse (transposeObservable H) (squareRect N hN) ν hν η 0 ω
        (pairEquiv transposeDatumAxis Q)) ∂μ
  let F : GridOffset (squareRect N hN) → ℝ := fun η => ∫ ω,
    inner ℝ P (observableCoarse H (squareRect N hN) ν hν η 0 ω Q) ∂μ
  have hcomp := MeasurePreserving.integral_comp'
    (f := transposeOffsetEquiv hN) (measurePreserving_transposeOffset hN) L
  change (∫ η, L (transposeOffset hN η) ∂offsetLaw (squareRect N hN)) =
    ∫ η, L η ∂offsetLaw (squareRect N hN) at hcomp
  calc
    ∫ η, L η ∂offsetLaw (squareRect N hN) =
        ∫ η, L (transposeOffset hN η) ∂offsetLaw (squareRect N hN) := hcomp.symm
    _ = ∫ η, F η ∂offsetLaw (squareRect N hN) := by
      apply integral_congr_ae
      apply ae_of_all
      intro η
      simpa only [L, F, show swapPoint (0 : Lattice) = 0 from rfl] using
        integral_observableCoarse_transpose_inner H htrans hN ν hν η 0 P Q

/-- Centre-response transposition covariance with the datum transformation
still visible. -/
theorem centreResponse_transpose_inner (H : FaceObservable)
    {μ : Measure Environment} (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    centreResponse μ (transposeObservable H) hN ν hν
      (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis Q) =
    centreResponse μ H hN ν hν P Q := by
  simpa only [centreResponse] using
    integral_offset_observableCoarse_transpose_inner H htrans hN ν hν P Q

lemma centreResponse_neg_right' (μ : Measure Environment) (H : FaceObservable)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    centreResponse μ H hN ν hν P (-Q) = -centreResponse μ H hN ν hν P Q := by
  unfold centreResponse
  simp_rw [map_neg, inner_neg_right, integral_neg]

@[simp] lemma pairEquiv_transpose_pair_zero (p : EuclideanSpace ℝ (Fin 2)) :
    pairEquiv transposeDatumAxis (pair p 0) = pair (transposeDatumAxis p) 0 := by
  apply pair_ext <;> simp [pairEquiv]

@[simp] lemma pairEquiv_transpose_zero_pair (q : EuclideanSpace ℝ (Fin 2)) :
    pairEquiv transposeDatumAxis (pair 0 q) = pair 0 (transposeDatumAxis q) := by
  apply pair_ext <;> simp [pairEquiv]

@[simp] lemma transpose_e0' : transposeDatumAxis e0 = e1 := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  fin_cases i <;> simp [e0, e1, transposeDatumAxis]

@[simp] lemma transpose_e1' : transposeDatumAxis e1 = e0 := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  fin_cases i <;> simp [e0, e1, transposeDatumAxis]

/-- Transposition covariance in pp coordinates. -/
theorem centreResponse_transpose_pp (H : FaceObservable)
    {μ : Measure Environment} (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    centreResponse μ (transposeObservable H) hN ν hν
      (pair (transposeDatumAxis p) 0) (pair (transposeDatumAxis q) 0) =
    centreResponse μ H hN ν hν (pair p 0) (pair q 0) := by
  simpa only [pairEquiv_transpose_pair_zero] using
    centreResponse_transpose_inner H htrans hN ν hν (pair p 0) (pair q 0)

/-- Transposition covariance in qq coordinates. -/
theorem centreResponse_transpose_qq (H : FaceObservable)
    {μ : Measure Environment} (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    centreResponse μ (transposeObservable H) hN ν hν
      (pair 0 (transposeDatumAxis p)) (pair 0 (transposeDatumAxis q)) =
    centreResponse μ H hN ν hν (pair 0 p) (pair 0 q) := by
  simpa only [pairEquiv_transpose_zero_pair] using
    centreResponse_transpose_inner H htrans hN ν hν (pair 0 p) (pair 0 q)

/-- The original, reflected, transposed, and reflected-then-transposed
observables, averaged as four distinct response laws. -/
noncomputable def observableOrbitMean (μ : Measure Environment) (H : FaceObservable)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) : ℝ :=
  (centreResponse μ H hN ν hν P Q +
    centreResponse μ (reflectObservable H) hN ν hν P Q +
    centreResponse μ (transposeObservable H) hN ν hν P Q +
    centreResponse μ (transposeObservable (reflectObservable H)) hN ν hν P Q) / 4

lemma observableOrbitMean_symm (μ : Measure Environment) (H : FaceObservable)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    observableOrbitMean μ H hN ν hν P Q = observableOrbitMean μ H hN ν hν Q P := by
  unfold observableOrbitMean
  rw [centreResponse_symm μ H hN ν hν P Q,
    centreResponse_symm μ (reflectObservable H) hN ν hν P Q,
    centreResponse_symm μ (transposeObservable H) hN ν hν P Q,
    centreResponse_symm μ (transposeObservable (reflectObservable H)) hN ν hν P Q]

/-- The pp cross-entry cancels in the actual four-observable average. -/
theorem observableOrbitMean_pp01_zero (H : FaceObservable)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    observableOrbitMean μ H hN ν hν (pair e0 0) (pair e1 0) = 0 := by
  let A := centreResponse μ H hN ν hν (pair e0 0) (pair e1 0)
  have hR := centreResponse_reflect_pp H hreflect hN ν hν e0 e1
  rw [reflect_e0, reflect_e1, pair_neg_zero, centreResponse_neg_left] at hR
  have hR' : centreResponse μ (reflectObservable H) hN ν hν
      (pair e0 0) (pair e1 0) = -A := by linarith
  have hT := centreResponse_transpose_pp H htrans hN ν hν e1 e0
  rw [transpose_e0', transpose_e1', centreResponse_symm μ H] at hT
  have hQ := centreResponse_transpose_pp (reflectObservable H) htrans hN ν hν e1 e0
  rw [transpose_e0', transpose_e1', centreResponse_symm μ (reflectObservable H)] at hQ
  have hQ' : centreResponse μ (transposeObservable (reflectObservable H)) hN ν hν
      (pair e0 0) (pair e1 0) = -A := hQ.trans hR'
  unfold observableOrbitMean
  change (A + _ + _ + _) / 4 = 0
  rw [hR', hT, hQ']
  ring

/-- Equal pp diagonal entries in the four-observable average. -/
theorem observableOrbitMean_pp00_eq_pp11 (H : FaceObservable)
    {μ : Measure Environment} (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    observableOrbitMean μ H hN ν hν (pair e0 0) (pair e0 0) =
      observableOrbitMean μ H hN ν hν (pair e1 0) (pair e1 0) := by
  have hT0 := centreResponse_transpose_pp H htrans hN ν hν e1 e1
  have hT1 := centreResponse_transpose_pp H htrans hN ν hν e0 e0
  have hQ0 := centreResponse_transpose_pp (reflectObservable H) htrans hN ν hν e1 e1
  have hQ1 := centreResponse_transpose_pp (reflectObservable H) htrans hN ν hν e0 e0
  simp only [transpose_e0', transpose_e1'] at hT0 hT1 hQ0 hQ1
  unfold observableOrbitMean
  linarith

/-- The qq cross-entry cancels in the actual four-observable average. -/
theorem observableOrbitMean_qq01_zero (H : FaceObservable)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    observableOrbitMean μ H hN ν hν (pair 0 e0) (pair 0 e1) = 0 := by
  let A := centreResponse μ H hN ν hν (pair 0 e0) (pair 0 e1)
  have hR := centreResponse_reflect_qq H hreflect hN ν hν e0 e1
  rw [reflect_e0, reflect_e1, pair_zero_neg, centreResponse_neg_left] at hR
  have hR' : centreResponse μ (reflectObservable H) hN ν hν
      (pair 0 e0) (pair 0 e1) = -A := by linarith
  have hT := centreResponse_transpose_qq H htrans hN ν hν e1 e0
  rw [transpose_e0', transpose_e1', centreResponse_symm μ H] at hT
  have hQ := centreResponse_transpose_qq (reflectObservable H) htrans hN ν hν e1 e0
  rw [transpose_e0', transpose_e1', centreResponse_symm μ (reflectObservable H)] at hQ
  have hQ' : centreResponse μ (transposeObservable (reflectObservable H)) hN ν hν
      (pair 0 e0) (pair 0 e1) = -A := hQ.trans hR'
  unfold observableOrbitMean
  change (A + _ + _ + _) / 4 = 0
  rw [hR', hT, hQ']
  ring

/-- Equal qq diagonal entries in the four-observable average. -/
theorem observableOrbitMean_qq00_eq_qq11 (H : FaceObservable)
    {μ : Measure Environment} (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    observableOrbitMean μ H hN ν hν (pair 0 e0) (pair 0 e0) =
      observableOrbitMean μ H hN ν hν (pair 0 e1) (pair 0 e1) := by
  have hT0 := centreResponse_transpose_qq H htrans hN ν hν e1 e1
  have hT1 := centreResponse_transpose_qq H htrans hN ν hν e0 e0
  have hQ0 := centreResponse_transpose_qq (reflectObservable H) htrans hN ν hν e1 e1
  have hQ1 := centreResponse_transpose_qq (reflectObservable H) htrans hN ν hν e0 e0
  simp only [transpose_e0', transpose_e1'] at hT0 hT1 hQ0 hQ1
  unfold observableOrbitMean
  linarith

lemma observableOrbitMean_pp10_zero (H : FaceObservable)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    observableOrbitMean μ H hN ν hν (pair e1 0) (pair e0 0) = 0 := by
  rw [observableOrbitMean_symm]
  exact observableOrbitMean_pp01_zero H hreflect htrans hN ν hν

lemma observableOrbitMean_qq10_zero (H : FaceObservable)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    observableOrbitMean μ H hN ν hν (pair 0 e1) (pair 0 e0) = 0 := by
  rw [observableOrbitMean_symm]
  exact observableOrbitMean_qq01_zero H hreflect htrans hN ν hν

/-- The pp block of the four-observable centre response. -/
noncomputable def ppObservableOrbitMatrix (μ : Measure Environment) (H : FaceObservable)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => observableOrbitMean μ H hN ν hν
    (pair (![e0, e1] i) 0) (pair (![e0, e1] j) 0)

/-- The qq block of the four-observable centre response. -/
noncomputable def qqObservableOrbitMatrix (μ : Measure Environment) (H : FaceObservable)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => observableOrbitMean μ H hN ν hν
    (pair 0 (![e0, e1] i)) (pair 0 (![e0, e1] j))

/-- The full pp block is scalar after reflection/transposition covariance. -/
theorem ppObservableOrbitMatrix_eq_scalar (H : FaceObservable)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    ppObservableOrbitMatrix μ H hN ν hν =
      ppObservableOrbitMatrix μ H hN ν hν 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ppObservableOrbitMatrix, observableOrbitMean_pp01_zero H hreflect htrans hN ν hν,
      observableOrbitMean_pp10_zero H hreflect htrans hN ν hν,
      observableOrbitMean_pp00_eq_pp11 H htrans hN ν hν]

/-- The full qq block is scalar after reflection/transposition covariance. -/
theorem qqObservableOrbitMatrix_eq_scalar (H : FaceObservable)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    qqObservableOrbitMatrix μ H hN ν hν =
      qqObservableOrbitMatrix μ H hN ν hν 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qqObservableOrbitMatrix, observableOrbitMean_qq01_zero H hreflect htrans hN ν hν,
      observableOrbitMean_qq10_zero H hreflect htrans hN ν hν,
      observableOrbitMean_qq00_eq_qq11 H htrans hN ν hν]

/-- The dihedral average of a probability law is again a probability law. -/
instance dihedralAverage_isProbability (μ : Measure Environment) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (dihedralAverage μ) := by
  have hm (f : Environment → Environment) (hf : Measurable f) :
      Measure.map f μ Set.univ = 1 := by
    rw [Measure.map_apply hf MeasurableSet.univ]
    simp
  have hR := hm R measurable_reflectEnvironment
  have hT := hm T measurable_transposeEnvironment
  have hRT := hm RT (measurable_reflectEnvironment.comp measurable_transposeEnvironment)
  have hTR := hm TR (measurable_transposeEnvironment.comp measurable_reflectEnvironment)
  have hRTR := hm RTR ((measurable_reflectEnvironment.comp
    measurable_transposeEnvironment).comp measurable_reflectEnvironment)
  have hTRT := hm TRT ((measurable_transposeEnvironment.comp
    measurable_reflectEnvironment).comp measurable_transposeEnvironment)
  have hRTRT := hm RTRT (((measurable_reflectEnvironment.comp
    measurable_transposeEnvironment).comp measurable_reflectEnvironment).comp
      measurable_transposeEnvironment)
  constructor
  simp [dihedralAverage, hR, hT, hRT, hTR, hRTR, hTRT, hRTRT]
  calc
    _ = 8 * (8 : ℝ≥0∞)⁻¹ := by ring
    _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- The concrete full dihedral augmentation of the genuine sixteen-sample
Unit-orbit law. -/
noncomputable def finiteOrbitDihedralLaw : Measure Environment :=
  dihedralAverage FiniteOrbitExample.model.π

instance finiteOrbitDihedralLaw_isProbability : IsProbabilityMeasure finiteOrbitDihedralLaw := by
  unfold finiteOrbitDihedralLaw
  infer_instance

/-- Concrete scalar pp block for the genuine AE band on the fully augmented
law, for every checkerboard phase, square size, and positive cell weight. -/
theorem actualBand_dihedral_ppMatrix_eq_scalar
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    ppObservableOrbitMatrix finiteOrbitDihedralLaw
      (phaseObservable FiniteOrbitExample.actualBand σ) hN ν hν =
    ppObservableOrbitMatrix finiteOrbitDihedralLaw
      (phaseObservable FiniteOrbitExample.actualBand σ) hN ν hν 0 0 •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  exact ppObservableOrbitMatrix_eq_scalar _
    (measurePreserving_reflect_dihedralAverage _)
    (measurePreserving_transpose_dihedralAverage _) hN ν hν

/-- Concrete scalar qq block on the same augmented law. -/
theorem actualBand_dihedral_qqMatrix_eq_scalar
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    qqObservableOrbitMatrix finiteOrbitDihedralLaw
      (phaseObservable FiniteOrbitExample.actualBand σ) hN ν hν =
    qqObservableOrbitMatrix finiteOrbitDihedralLaw
      (phaseObservable FiniteOrbitExample.actualBand σ) hN ν hν 0 0 •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  exact qqObservableOrbitMatrix_eq_scalar _
    (measurePreserving_reflect_dihedralAverage _)
    (measurePreserving_transpose_dihedralAverage _) hN ν hν

/-- Exact pointwise obstruction to identifying the transposed zero translate
with any original sixteen-sample environment. -/
theorem transpose_sampleEnv_zero_not_mem_range :
    transposeEnvironment (FiniteOrbitExample.sampleEnv 0) ∉
      Set.range FiniteOrbitExample.sampleEnv := by
  open FiniteOrbitExample in
    rintro ⟨w, hw⟩
  have hn : FiniteOrbitExample.sampleHeight w =
      fun x => -FiniteOrbitExample.sampleHeight 0 (swapPoint x) := by
    calc
      FiniteOrbitExample.sampleHeight w =
          normalizedHeight (FiniteOrbitExample.sampleEnv w) :=
        (FiniteOrbitExample.normalizedHeight_sampleEnv w).symm
      _ = normalizedHeight (transposeEnvironment (FiniteOrbitExample.sampleEnv 0)) :=
        congrArg normalizedHeight hw
      _ = _ := by
        funext x
        rw [CelisoSymmetry.normalizedHeight_transpose,
          FiniteOrbitExample.normalizedHeight_sampleEnv]
  have h02 := congrFun hn (0, 2)
  have h20 := congrFun hn (2, 0)
  fin_cases w <;>
    simp +decide [FiniteOrbitExample.sampleHeight, ComponentTranslation.translatedHeight,
      FiniteOrbitExample.defectHeight, height, preHeight,
      FiniteOrbitExample.defectData, value, vertexMod,
      planeRepresentative, swapPoint] at h02 h20

end
end SquareIce.CelisoTranspose.DihedralObservable
