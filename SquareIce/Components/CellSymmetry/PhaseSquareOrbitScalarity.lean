import SquareIce.Components.CellSymmetry.BandCoarseTranspose

/-!
# Scalar diagonal blocks for the explicit four-representative square orbit

The four marked representatives are the original, its odd-anchor-corrected
horizontal reflection, its transposition, and the transposition of its
reflection.  Averaging these literal coarse responses gives zero potential
and flux cross-terms and equal two-axis diagonal entries at the centre.  The
proof uses only reflection/transposition invariance of the environment law;
it does not posit equality in law of two different marked representatives.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory

namespace SquareIce.CelisoTranspose.SquareOrbit

open InfiniteVolume _root_.SquareIce.ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoTranspose SquareIce.CelisoReflection.GridTranspose FiniteCell.CelisoCorner
open TorusLimit
open SquareIce.CelisoReflection GridReflection
open SquareIce.CelisoReflection.BandResponse
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoTranspose.BandResponse

noncomputable section

/-- First coordinate unit vector in the datum space. -/
def e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
/-- Second coordinate unit vector in the datum space. -/
def e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

@[simp] lemma reflect_e0 : GridReflection.reflectDatumAxis e0 = -e0 := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  fin_cases i <;> simp [e0, GridReflection.reflectDatumAxis]

@[simp] lemma reflect_e1 : GridReflection.reflectDatumAxis e1 = e1 := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  fin_cases i <;> simp [e1, GridReflection.reflectDatumAxis]

@[simp] lemma transpose_e0 : transposeDatumAxis e0 = e1 := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  fin_cases i <;> simp [e0, e1, transposeDatumAxis]

@[simp] lemma transpose_e1 : transposeDatumAxis e1 = e0 := by
  apply (WithLp.ext_iff 2).mpr
  funext i
  fin_cases i <;> simp [e0, e1, transposeDatumAxis]

@[simp] lemma pairEquiv_transposeDatumAxis_pair_zero (p : EuclideanSpace ℝ (Fin 2)) :
    pairEquiv transposeDatumAxis (pair p 0) = pair (transposeDatumAxis p) 0 := by
  apply pair_ext <;> simp [pairEquiv]

@[simp] lemma pairEquiv_transposeDatumAxis_zero_pair (q : EuclideanSpace ℝ (Fin 2)) :
    pairEquiv transposeDatumAxis (pair 0 q) = pair 0 (transposeDatumAxis q) := by
  apply pair_ext <;> simp [pairEquiv]

@[simp] lemma pair_neg_zero (p : EuclideanSpace ℝ (Fin 2)) :
    pair (-p) (0 : EuclideanSpace ℝ (Fin 2)) = -(pair p 0) := by
  apply pair_ext <;> simp

@[simp] lemma pair_zero_neg (q : EuclideanSpace ℝ (Fin 2)) :
    pair (0 : EuclideanSpace ℝ (Fin 2)) (-q) = -(pair 0 q) := by
  apply pair_ext <;> simp

/-- Joint environment/uniform-offset coarse response of one literal marked
representative at the symmetry centre. -/
noncomputable def phaseCentreResponse {ι : Type*} (μ : Measure Environment)
    (D : ActualBandData ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) : ℝ :=
  ∫ θ, ∫ ω, inner ℝ P (phaseBandCoarse D σ (squareRect N hN) ν hν θ 0 ω Q)
    ∂μ ∂offsetLaw (squareRect N hN)

/-- The reflected representative used in the orbit. -/
abbrev orbitReflected {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) := phaseReflectedData B σ

/-- The transposed representative used in the orbit. -/
abbrev orbitTransposed {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) := phaseTransposedData B σ

/-- Reflection followed by transposition (at the level of representatives,
with both compensating phase translations). -/
abbrev orbitQuarterTurned {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) :=
  phaseTransposedData (phaseReflectedData B σ) σ

/-- The actual four-representative orbit average. -/
noncomputable def orbitMean {ι : Type*} (μ : Measure Environment)
    (B : ActualBandData ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) : ℝ :=
  (phaseCentreResponse μ B σ hN ν hν P Q +
    phaseCentreResponse μ (orbitReflected B σ) σ hN ν hν P Q +
    phaseCentreResponse μ (orbitTransposed B σ) σ hN ν hν P Q +
    phaseCentreResponse μ (orbitQuarterTurned B σ) σ hN ν hν P Q) / 4

lemma phaseCentreResponse_symm {ι : Type*} {μ : Measure Environment}
    (D : ActualBandData ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    phaseCentreResponse μ D σ hN ν hν P Q = phaseCentreResponse μ D σ hN ν hν Q P := by
  unfold phaseCentreResponse
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  unfold phaseBandCoarse
  simpa only [real_inner_comm] using
    (coarseOperator_isSymmetric ν hν
      (Rect.streamOperator (squareRect N hN) (phaseCellFaceData D σ (squareRect N hN) θ 0 ω))
      (datumConstant (squareRect N hN)) (Rect.potZero (squareRect N hN))
      (Rect.solZero (squareRect N hN)) P Q).symm

lemma phaseCentreResponse_neg_left {ι : Type*} {μ : Measure Environment}
    (D : ActualBandData ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    phaseCentreResponse μ D σ hN ν hν (-P) Q =
      -phaseCentreResponse μ D σ hN ν hν P Q := by
  unfold phaseCentreResponse
  simp_rw [inner_neg_left, integral_neg]

lemma phaseCentreResponse_neg_right {ι : Type*} {μ : Measure Environment}
    (D : ActualBandData ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    phaseCentreResponse μ D σ hN ν hν P (-Q) =
      -phaseCentreResponse μ D σ hN ν hν P Q := by
  unfold phaseCentreResponse
  simp_rw [map_neg, inner_neg_right, integral_neg]

/-- Reflection covariance of the response, written without any representative
identification. -/
theorem phaseCentreResponse_reflect_pp {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (p q : EuclideanSpace ℝ (Fin 2)) :
    phaseCentreResponse μ (orbitReflected B σ) σ hN ν hν
      (pair (GridReflection.reflectDatumAxis p) 0)
      (pair (GridReflection.reflectDatumAxis q) 0) =
      phaseCentreResponse μ B σ hN ν hν (pair p 0) (pair q 0) := by
  simpa only [phaseCentreResponse, orbitReflected, reflectPoint_zero] using
    integral_offset_phaseBandCoarse_phaseReflectedData_pp B hreflect σ
      (squareRect N hN) ν hν 0 p q

/-- Transposition covariance of the pp response. -/
theorem phaseCentreResponse_transpose_pp {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment} (htrans : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (p q : EuclideanSpace ℝ (Fin 2)) :
    phaseCentreResponse μ (orbitTransposed B σ) σ hN ν hν
      (pair (transposeDatumAxis p) 0) (pair (transposeDatumAxis q) 0) =
      phaseCentreResponse μ B σ hN ν hν (pair p 0) (pair q 0) := by
  simpa only [phaseCentreResponse, orbitTransposed,
    pairEquiv_transposeDatumAxis_pair_zero] using
    integral_offset_phaseBandCoarse_phaseTransposedData_inner B htrans σ hN ν hν
      (pair p 0) (pair q 0)

/-- Transposition covariance of the qq response. -/
theorem phaseCentreResponse_transpose_qq {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment} (htrans : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (p q : EuclideanSpace ℝ (Fin 2)) :
    phaseCentreResponse μ (orbitTransposed B σ) σ hN ν hν
      (pair 0 (transposeDatumAxis p)) (pair 0 (transposeDatumAxis q)) =
      phaseCentreResponse μ B σ hN ν hν (pair 0 p) (pair 0 q) := by
  simpa only [phaseCentreResponse, orbitTransposed,
    pairEquiv_transposeDatumAxis_zero_pair] using
    integral_offset_phaseBandCoarse_phaseTransposedData_inner B htrans σ hN ν hν
      (pair 0 p) (pair 0 q)

/-- Reflection covariance of the qq response. -/
theorem phaseCentreResponse_reflect_qq {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment} (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (p q : EuclideanSpace ℝ (Fin 2)) :
    phaseCentreResponse μ (orbitReflected B σ) σ hN ν hν
      (pair 0 (GridReflection.reflectDatumAxis p))
      (pair 0 (GridReflection.reflectDatumAxis q)) =
      phaseCentreResponse μ B σ hN ν hν (pair 0 p) (pair 0 q) := by
  simpa only [phaseCentreResponse, orbitReflected, reflectPoint_zero] using
    integral_offset_phaseBandCoarse_phaseReflectedData_qq B hreflect σ
      (squareRect N hN) ν hν 0 p q

/-- The potential/potential off-diagonal entry of the explicit orbit mean is
zero.  No scalarity premise on any individual cell is used. -/
theorem orbitMean_pp01_zero {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    orbitMean μ B σ hN ν hν (pair e0 0) (pair e1 0) = 0 := by
  let A := phaseCentreResponse μ B σ hN ν hν (pair e0 0) (pair e1 0)
  have hR := phaseCentreResponse_reflect_pp B hreflect σ hN ν hν e0 e1
  rw [reflect_e0, reflect_e1, pair_neg_zero, phaseCentreResponse_neg_left] at hR
  have hR' : phaseCentreResponse μ (orbitReflected B σ) σ hN ν hν
      (pair e0 0) (pair e1 0) = -A := by linarith
  have hT := phaseCentreResponse_transpose_pp B htrans σ hN ν hν e1 e0
  rw [transpose_e0, transpose_e1, phaseCentreResponse_symm B] at hT
  have hQ := phaseCentreResponse_transpose_pp (orbitReflected B σ) htrans σ hN ν hν e1 e0
  rw [transpose_e0, transpose_e1, phaseCentreResponse_symm (orbitReflected B σ)] at hQ
  have hQ' : phaseCentreResponse μ (orbitQuarterTurned B σ) σ hN ν hν
      (pair e0 0) (pair e1 0) = -A := hQ.trans hR'
  unfold orbitMean
  change (A + _ + _ + _) / 4 = 0
  rw [hR', hT, hQ']
  ring

/-- Equal diagonal entries of the averaged pp block. -/
theorem orbitMean_pp00_eq_pp11 {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment}
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    orbitMean μ B σ hN ν hν (pair e0 0) (pair e0 0) =
      orbitMean μ B σ hN ν hν (pair e1 0) (pair e1 0) := by
  have hT0 := phaseCentreResponse_transpose_pp B htrans σ hN ν hν e1 e1
  have hT1 := phaseCentreResponse_transpose_pp B htrans σ hN ν hν e0 e0
  have hQ0 := phaseCentreResponse_transpose_pp (orbitReflected B σ) htrans σ hN ν hν e1 e1
  have hQ1 := phaseCentreResponse_transpose_pp (orbitReflected B σ) htrans σ hN ν hν e0 e0
  simp only [transpose_e0, transpose_e1] at hT0 hT1 hQ0 hQ1
  unfold orbitMean
  linarith

/-- The flux/flux off-diagonal entry of the explicit orbit mean is zero. -/
theorem orbitMean_qq01_zero {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    orbitMean μ B σ hN ν hν (pair 0 e0) (pair 0 e1) = 0 := by
  let A := phaseCentreResponse μ B σ hN ν hν (pair 0 e0) (pair 0 e1)
  have hR := phaseCentreResponse_reflect_qq B hreflect σ hN ν hν e0 e1
  rw [reflect_e0, reflect_e1, pair_zero_neg, phaseCentreResponse_neg_left] at hR
  have hR' : phaseCentreResponse μ (orbitReflected B σ) σ hN ν hν
      (pair 0 e0) (pair 0 e1) = -A := by linarith
  have hT := phaseCentreResponse_transpose_qq B htrans σ hN ν hν e1 e0
  rw [transpose_e0, transpose_e1, phaseCentreResponse_symm B] at hT
  have hQ := phaseCentreResponse_transpose_qq (orbitReflected B σ) htrans σ hN ν hν e1 e0
  rw [transpose_e0, transpose_e1, phaseCentreResponse_symm (orbitReflected B σ)] at hQ
  have hQ' : phaseCentreResponse μ (orbitQuarterTurned B σ) σ hN ν hν
      (pair 0 e0) (pair 0 e1) = -A := hQ.trans hR'
  unfold orbitMean
  change (A + _ + _ + _) / 4 = 0
  rw [hR', hT, hQ']
  ring

/-- Equal diagonal entries of the averaged qq block. -/
theorem orbitMean_qq00_eq_qq11 {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment}
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    orbitMean μ B σ hN ν hν (pair 0 e0) (pair 0 e0) =
      orbitMean μ B σ hN ν hν (pair 0 e1) (pair 0 e1) := by
  have hT0 := phaseCentreResponse_transpose_qq B htrans σ hN ν hν e1 e1
  have hT1 := phaseCentreResponse_transpose_qq B htrans σ hN ν hν e0 e0
  have hQ0 := phaseCentreResponse_transpose_qq (orbitReflected B σ) htrans σ hN ν hν e1 e1
  have hQ1 := phaseCentreResponse_transpose_qq (orbitReflected B σ) htrans σ hN ν hν e0 e0
  simp only [transpose_e0, transpose_e1] at hT0 hT1 hQ0 hQ1
  unfold orbitMean
  linarith


/-- Symmetry of the actual orbit response, inherited from self-adjointness of
each literal coarse response. -/
theorem orbitMean_symm {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment}
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    orbitMean μ B σ hN ν hν P Q = orbitMean μ B σ hN ν hν Q P := by
  have hB := phaseCentreResponse_symm (μ := μ) B σ hN ν hν P Q
  have hR := phaseCentreResponse_symm (μ := μ) (orbitReflected B σ) σ hN ν hν P Q
  have hT := phaseCentreResponse_symm (μ := μ) (orbitTransposed B σ) σ hN ν hν P Q
  have hQ := phaseCentreResponse_symm (μ := μ) (orbitQuarterTurned B σ) σ hN ν hν P Q
  unfold orbitMean
  rw [hB, hR, hT, hQ]

/-- The reverse pp cross-entry also vanishes. -/
theorem orbitMean_pp10_zero {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    orbitMean μ B σ hN ν hν (pair e1 0) (pair e0 0) = 0 := by
  rw [orbitMean_symm]
  exact orbitMean_pp01_zero B hreflect htrans σ hN ν hν

/-- The reverse qq cross-entry also vanishes. -/
theorem orbitMean_qq10_zero {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    orbitMean μ B σ hN ν hν (pair 0 e1) (pair 0 e0) = 0 := by
  rw [orbitMean_symm]
  exact orbitMean_qq01_zero B hreflect htrans σ hN ν hν

/-- The literal two-by-two pp block of the four-representative orbit. -/
noncomputable def ppOrbitMatrix {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment} (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => orbitMean μ B σ hN ν hν
    (pair (![e0, e1] i) 0) (pair (![e0, e1] j) 0)

/-- The literal two-by-two qq block of the four-representative orbit. -/
noncomputable def qqOrbitMatrix {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment} (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => orbitMean μ B σ hN ν hν
    (pair 0 (![e0, e1] i)) (pair 0 (![e0, e1] j))

/-- The averaged pp block is exactly the scalar matrix with scalar entry
`ppOrbitMatrix 0 0`.  This is not asserted for an individual marked cell. -/
theorem ppOrbitMatrix_eq_scalar {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    ppOrbitMatrix (μ := μ) B σ hN ν hν = ppOrbitMatrix (μ := μ) B σ hN ν hν 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ppOrbitMatrix, orbitMean_pp01_zero B hreflect htrans σ hN ν hν,
      orbitMean_pp10_zero B hreflect htrans σ hN ν hν,
      orbitMean_pp00_eq_pp11 B htrans σ hN ν hν]

/-- The averaged qq block is exactly scalar. -/
theorem qqOrbitMatrix_eq_scalar {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment}
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    qqOrbitMatrix (μ := μ) B σ hN ν hν = qqOrbitMatrix (μ := μ) B σ hN ν hν 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qqOrbitMatrix, orbitMean_qq01_zero B hreflect htrans σ hN ν hν,
      orbitMean_qq10_zero B hreflect htrans σ hN ν hν,
      orbitMean_qq00_eq_qq11 B htrans σ hN ν hν]

/-- Conditional strong-interface specialization: the pp orbit block on every
unconditioned finite square-ice torus is scalar. No nonvacuous marked family is
supplied; `ActualBandDataInfiniteComponent` proves that none exists. -/
theorem ppOrbitMatrix_eq_scalar_finiteVolume {ι : Type*} (B : ActualBandData ι)
    (n : ℕ) [NeZero n] (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    ppOrbitMatrix (μ := TorusLimit.finiteVolumeMeasure n) B σ hN ν hν =
      ppOrbitMatrix (μ := TorusLimit.finiteVolumeMeasure n) B σ hN ν hν 0 0 •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  exact ppOrbitMatrix_eq_scalar B (measurePreserving_reflect_finiteVolume n)
    (CelisoSymmetry.measurePreserving_transpose_finiteVolume n) σ hN ν hν

/-- Conditional strong-interface specialization: the qq orbit block on every
unconditioned finite square-ice torus is scalar, with the same marked-band
vacuity boundary as the pp specialization above. -/
theorem qqOrbitMatrix_eq_scalar_finiteVolume {ι : Type*} (B : ActualBandData ι)
    (n : ℕ) [NeZero n] (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    qqOrbitMatrix (μ := TorusLimit.finiteVolumeMeasure n) B σ hN ν hν =
      qqOrbitMatrix (μ := TorusLimit.finiteVolumeMeasure n) B σ hN ν hν 0 0 •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  exact qqOrbitMatrix_eq_scalar B (measurePreserving_reflect_finiteVolume n)
    (CelisoSymmetry.measurePreserving_transpose_finiteVolume n) σ hN ν hν

/-- Every actual torus weak cluster point has scalar pp orbit blocks. -/
theorem ppOrbitMatrix_eq_scalar_of_torus_cluster {ι : Type*} (B : ActualBandData ι)
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (TorusLimit.torusProbability ∘ φ)
      Filter.atTop (nhds π))
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    ppOrbitMatrix (μ := (π : Measure Environment)) B σ hN ν hν =
      ppOrbitMatrix (μ := (π : Measure Environment)) B σ hN ν hν 0 0 •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  exact ppOrbitMatrix_eq_scalar B (measurePreserving_reflect_of_torus_cluster hlim)
    (TorusLimit.measurePreserving_transpose_of_torus_cluster hlim) σ hN ν hν

/-- Every actual torus weak cluster point has scalar qq orbit blocks. -/
theorem qqOrbitMatrix_eq_scalar_of_torus_cluster {ι : Type*} (B : ActualBandData ι)
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (TorusLimit.torusProbability ∘ φ)
      Filter.atTop (nhds π))
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    qqOrbitMatrix (μ := (π : Measure Environment)) B σ hN ν hν =
      qqOrbitMatrix (μ := (π : Measure Environment)) B σ hN ν hν 0 0 •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  exact qqOrbitMatrix_eq_scalar B (measurePreserving_reflect_of_torus_cluster hlim)
    (TorusLimit.measurePreserving_transpose_of_torus_cluster hlim) σ hN ν hν

end
end SquareIce.CelisoTranspose.SquareOrbit
