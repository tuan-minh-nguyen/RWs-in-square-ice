import SquareIce.Components.CellSymmetry.PhaseSquareOrbitScalarity
import SquareIce.Analysis.FiniteCell.CellIsotropicFiniteTrial

set_option maxHeartbeats 800000

/-!
# Mean-cell duality and the literal zero trial

This module adds the dual quadratic Young inequality and the zero-comparison
energy on the actual rectangular-grid cell operator. It also records their
pointwise specializations for the checkerboard-phase coarse response.

No isotropy, sign symmetry, positive defect, or full-plane law is assumed here.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.CelisoDuality

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoTranspose.SquareOrbit
open TorusLimit

noncomputable section

/-- The literal coarse operator of a face field on a weighted rectangle. -/
noncomputable abbrev cellCoarse (U : Rect) (h : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) : Datum2 →ₗ[ℝ] Datum2 :=
  coarseOperator ν hν (Rect.streamOperator U h) (datumConstant U)
    (Rect.potZero U) (Rect.solZero U)

/-- The actual exchanged inverse coarse operator `S A(U)⁻¹ S`. -/
noncomputable abbrev cellDual (U : Rect) (h : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) : Datum2 →ₗ[ℝ] Datum2 :=
  dualCoarseOperator ν hν (Rect.streamOperator U h) (datumConstant U)
    (datumMean U) (Rect.potZero U) (Rect.solZero U)
    (datum_mean_constant U) (datum_mean_potZero U) (datum_mean_solZero U)

/-- The zero primal variation is an admissible comparison at pure flux datum.
This is the literal `u=j=0`, `p=0` trial from the manuscript. -/
theorem cellCoarse_zeroTrial_qq_le (U : Rect) (h : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair 0 q) (cellCoarse U h ν hν (pair 0 q)) ≤ ν⁻¹ * ‖q‖ ^ 2 := by
  rw [FiniteCell.coarseOperator_energy]
  calc
    streamEnergy ν (Rect.streamOperator U h)
        (primalMinimizer ν hν (Rect.streamOperator U h) (datumConstant U)
          (Rect.potZero U) (Rect.solZero U) (pair 0 q)) ≤
      streamEnergy ν (Rect.streamOperator U h)
        (constantMap (datumConstant U) (pair 0 q) + 0) := by
      apply primalMinimizer_energy_le
      exact (pairSubspace (Rect.potZero U) (Rect.solZero U)).zero_mem
    _ = ν⁻¹ * ‖q‖ ^ 2 := by
      simp [streamEnergy, constantMap, CellIsotropy.datumConstant_norm_sq]

/-- Every coarse quadratic is nonnegative, including on the unmodified native
cell convention. -/
theorem cellCoarse_quadratic_nonneg (U : Rect) (h : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ inner ℝ P (cellCoarse U h ν hν P) := by
  exact coarseOperator_quadratic_nonneg ν hν _ _ _ _ P

/-- The pointwise dual-coarse order, with its normalization unchanged. -/
theorem cellDual_le_cellCoarse (U : Rect) (h : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    inner ℝ P (cellDual U h ν hν P) ≤ inner ℝ P (cellCoarse U h ν hν P) := by
  exact grid_dualCoarse_le_coarse U h ν hν P

/-- The dual quadratic is also nonnegative. This follows from surjectivity
of the coarse equivalence, not from an added positivity premise. -/
theorem cellDual_quadratic_nonneg (U : Rect) (h : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ inner ℝ P (cellDual U h ν hν P) := by
  let E := coarseEquiv ν hν (Rect.streamOperator U h) (datumConstant U)
    (datumMean U) (Rect.potZero U) (Rect.solZero U)
    (datum_mean_constant U) (datum_mean_potZero U) (datum_mean_solZero U)
  let R := E.symm (exchange (EuclideanSpace ℝ (Fin 2)) P)
  have hA : cellCoarse U h ν hν R = exchange (EuclideanSpace ℝ (Fin 2)) P := by
    change E R = exchange (EuclideanSpace ℝ (Fin 2)) P
    exact E.apply_symm_apply _
  have hP : P = exchange (EuclideanSpace ℝ (Fin 2)) (cellCoarse U h ν hν R) := by
    rw [hA, exchange_exchange]
  rw [hP]
  rw [dualCoarseOperator_quadratic_on_range]
  exact cellCoarse_quadratic_nonneg U h ν hν R

/-- **Cellwise inverse Young inequality.** It is obtained by expanding the
nonnegative coarse quadratic at `R-Q`, where `A R = S P`. -/
theorem cellDual_young (U : Rect) (h : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
      inner ℝ P (cellDual U h ν hν P) + inner ℝ Q (cellCoarse U h ν hν Q) := by
  let E := coarseEquiv ν hν (Rect.streamOperator U h) (datumConstant U)
    (datumMean U) (Rect.potZero U) (Rect.solZero U)
    (datum_mean_constant U) (datum_mean_potZero U) (datum_mean_solZero U)
  let R := E.symm (exchange (EuclideanSpace ℝ (Fin 2)) P)
  have hA : cellCoarse U h ν hν R = exchange (EuclideanSpace ℝ (Fin 2)) P := by
    change E R = exchange (EuclideanSpace ℝ (Fin 2)) P
    exact E.apply_symm_apply _
  have hP : P = exchange (EuclideanSpace ℝ (Fin 2)) (cellCoarse U h ν hν R) := by
    rw [hA, exchange_exchange]
  have hdual : inner ℝ P (cellDual U h ν hν P) =
      inner ℝ R (cellCoarse U h ν hν R) := by
    rw [hP]
    exact dualCoarseOperator_quadratic_on_range ν hν (Rect.streamOperator U h)
      (datumConstant U) (datumMean U) (Rect.potZero U) (Rect.solZero U)
      (datum_mean_constant U) (datum_mean_potZero U) (datum_mean_solZero U) R
  have hcross : inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) =
      inner ℝ R (cellCoarse U h ν hν Q) := by
    rw [hP, inner_exchange]
    exact coarseOperator_isSymmetric ν hν _ _ _ _ R Q
  have hsymm : inner ℝ Q (cellCoarse U h ν hν R) =
      inner ℝ R (cellCoarse U h ν hν Q) := by
    calc
      inner ℝ Q (cellCoarse U h ν hν R) =
          inner ℝ (cellCoarse U h ν hν R) Q := real_inner_comm _ _
      _ = inner ℝ R (cellCoarse U h ν hν Q) :=
        coarseOperator_isSymmetric ν hν _ _ _ _ R Q
  have hnonneg := cellCoarse_quadratic_nonneg U h ν hν (R - Q)
  simp only [map_sub, inner_sub_left, inner_sub_right] at hnonneg
  linarith

/-- The phase coarse response has the same nonnegative diagonal. -/
theorem phaseBandCoarse_quadratic_nonneg {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (P : Datum2) :
    0 ≤ inner ℝ P (phaseBandCoarse B σ U ν hν θ x ω P) := by
  exact cellCoarse_quadratic_nonneg U (phaseCellFaceData B σ U θ x ω) ν hν P

/-- The literal zero trial bounds the pure-flux entry of the native phase
coarse response, independently of the component geometry. -/
theorem phaseBandCoarse_zeroTrial_qq_le {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (ω : Environment) (q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair 0 q) (phaseBandCoarse B σ U ν hν θ x ω (pair 0 q)) ≤
      ν⁻¹ * ‖q‖ ^ 2 := by
  exact cellCoarse_zeroTrial_qq_le U (phaseCellFaceData B σ U θ x ω) ν hν q

end
end SquareIce.CelisoDuality


namespace SquareIce.CelisoDuality

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose.SquareOrbit
open TorusLimit

noncomputable section

local instance celisoOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Probability averaging preserves the dual/coarse order.  Only the coarse
majorant needs an integrability premise: the dual observable is nonnegative. -/
theorem integral_cellDual_le_cellCoarse {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (U : Rect) (h : α → Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (hP : Integrable (fun a => inner ℝ P (cellCoarse U (h a) ν hν P)) μ) :
    (∫ a, inner ℝ P (cellDual U (h a) ν hν P) ∂μ) ≤
      ∫ a, inner ℝ P (cellCoarse U (h a) ν hν P) ∂μ := by
  apply integral_mono_of_nonneg
  · exact ae_of_all _ (fun a => cellDual_quadratic_nonneg U (h a) ν hν P)
  · exact hP
  · exact ae_of_all _ (fun a => cellDual_le_cellCoarse U (h a) ν hν P)

/-- Integrated inverse Young inequality on a probability space.  The dual
integrability hypothesis is needed only to split the integral of a sum. -/
theorem integral_cellDual_young {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (U : Rect)
    (h : α → Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2)
    (hD : Integrable (fun a => inner ℝ P (cellDual U (h a) ν hν P)) μ)
    (hQ : Integrable (fun a => inner ℝ Q (cellCoarse U (h a) ν hν Q)) μ) :
    2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
      (∫ a, inner ℝ P (cellDual U (h a) ν hν P) ∂μ) +
        ∫ a, inner ℝ Q (cellCoarse U (h a) ν hν Q) ∂μ := by
  have hi := integral_mono_ae
    (f := fun _ : α => 2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q))
    (g := fun a => inner ℝ P (cellDual U (h a) ν hν P) +
      inner ℝ Q (cellCoarse U (h a) ν hν Q))
    (integrable_const _) (hD.add hQ)
    (ae_of_all _ (fun a => cellDual_young U (h a) ν hν P Q))
  rw [integral_add hD hQ] at hi
  simpa using hi

/-- The dual mean can be eliminated in favour of the two coarse means. -/
theorem integral_cellYoung_eliminate_dual {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (U : Rect)
    (h : α → Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2)
    (hP : Integrable (fun a => inner ℝ P (cellCoarse U (h a) ν hν P)) μ)
    (hQ : Integrable (fun a => inner ℝ Q (cellCoarse U (h a) ν hν Q)) μ)
    (hD : Integrable (fun a => inner ℝ P (cellDual U (h a) ν hν P)) μ) :
    2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
      (∫ a, inner ℝ P (cellCoarse U (h a) ν hν P) ∂μ) +
        ∫ a, inner ℝ Q (cellCoarse U (h a) ν hν Q) ∂μ := by
  have hle := integral_cellDual_le_cellCoarse U h ν hν P hP
  have hy := integral_cellDual_young U h ν hν P Q hD hQ
  linarith

/-- Every diagonal entry of a native phase centre response is nonnegative. -/
theorem phaseCentreResponse_quadratic_nonneg {ι : Type*}
    (μ : Measure Environment) (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ phaseCentreResponse μ B σ hN ν hν P P := by
  unfold phaseCentreResponse
  apply integral_nonneg
  intro θ
  apply integral_nonneg
  intro ω
  exact phaseBandCoarse_quadratic_nonneg B σ (squareRect N hN) ν hν θ 0 ω P

/-- The four-representative mean has nonnegative diagonal entries. -/
theorem orbitMean_quadratic_nonneg {ι : Type*}
    (μ : Measure Environment) (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ orbitMean μ B σ hN ν hν P P := by
  have h0 := phaseCentreResponse_quadratic_nonneg μ B σ hN ν hν P
  have h1 := phaseCentreResponse_quadratic_nonneg μ (orbitReflected B σ) σ hN ν hν P
  have h2 := phaseCentreResponse_quadratic_nonneg μ (orbitTransposed B σ) σ hN ν hν P
  have h3 := phaseCentreResponse_quadratic_nonneg μ (orbitQuarterTurned B σ) σ hN ν hν P
  unfold orbitMean
  linarith

/-- The exact zero trial survives environment and uniform-offset averaging.
No integrability of the potentially unbounded band response is required. -/
theorem phaseCentreResponse_zeroTrial_qq_le {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ] (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (q : EuclideanSpace ℝ (Fin 2)) :
    phaseCentreResponse μ B σ hN ν hν (pair 0 q) (pair 0 q) ≤ ν⁻¹ * ‖q‖ ^ 2 := by
  let U := squareRect N hN
  let f : GridOffset U → Environment → ℝ := fun θ ω =>
    inner ℝ (pair 0 q) (phaseBandCoarse B σ U ν hν θ 0 ω (pair 0 q))
  have hinner (θ : GridOffset U) : (∫ ω, f θ ω ∂μ) ≤ ν⁻¹ * ‖q‖ ^ 2 := by
    have hi := integral_mono_of_nonneg
      (f := f θ) (g := fun _ : Environment => ν⁻¹ * ‖q‖ ^ 2)
      (ae_of_all _ (fun ω => phaseBandCoarse_quadratic_nonneg B σ U ν hν θ 0 ω (pair 0 q)))
      (integrable_const (μ := μ) _)
      (ae_of_all _ (fun ω => phaseBandCoarse_zeroTrial_qq_le B σ U ν hν θ 0 ω q))
    simpa using hi
  unfold phaseCentreResponse
  change (∫ θ, ∫ ω, f θ ω ∂μ ∂offsetLaw U) ≤ ν⁻¹ * ‖q‖ ^ 2
  have hi := integral_mono_of_nonneg
    (f := fun θ => ∫ ω, f θ ω ∂μ) (g := fun _ : GridOffset U => ν⁻¹ * ‖q‖ ^ 2)
    (ae_of_all _ (fun θ => integral_nonneg (fun ω =>
      phaseBandCoarse_quadratic_nonneg B σ U ν hν θ 0 ω (pair 0 q))))
    (integrable_const (μ := offsetLaw U) _)
    (ae_of_all _ hinner)
  simpa using hi

/-- The zero-trial pure-flux bound for the full square orbit. -/
theorem orbitMean_zeroTrial_qq_le {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ] (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (q : EuclideanSpace ℝ (Fin 2)) :
    orbitMean μ B σ hN ν hν (pair 0 q) (pair 0 q) ≤ ν⁻¹ * ‖q‖ ^ 2 := by
  have h0 := phaseCentreResponse_zeroTrial_qq_le μ B σ hN ν hν q
  have h1 := phaseCentreResponse_zeroTrial_qq_le μ (orbitReflected B σ) σ hN ν hν q
  have h2 := phaseCentreResponse_zeroTrial_qq_le μ (orbitTransposed B σ) σ hN ν hν q
  have h3 := phaseCentreResponse_zeroTrial_qq_le μ (orbitQuarterTurned B σ) σ hN ν hν q
  unfold orbitMean
  linarith

/-- Algebraic consequence of the mean Young family.  The case `b=0` is
excluded by taking a sufficiently large test scalar; no strict positivity is
assumed. -/
theorem one_le_mul_of_nonneg_of_young_family {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hyoung : ∀ t : ℝ, 2 * t ≤ a + t ^ 2 * b) : 1 ≤ a * b := by
  rcases hb.eq_or_lt with hb0 | hbpos
  · have ht := hyoung ((a + 1) / 2)
    rw [← hb0] at ht
    norm_num at ht
    linarith
  · have ht := hyoung (1 / b)
    have hsq : (1 / b) ^ 2 * b = 1 / b := by
      field_simp
    rw [hsq] at ht
    have ha' : 1 / b ≤ a := by linarith
    calc
      1 = (1 / b) * b := by field_simp
      _ ≤ a * b := mul_le_mul_of_nonneg_right ha' hb

end
end SquareIce.CelisoDuality


namespace SquareIce.CelisoDuality

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose.SquareOrbit
open TorusLimit

noncomputable section

local instance celisoOffsetProbability' (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The inverse Young inequality after eliminating the dual quadratic by the
pointwise dual/coarse order. -/
theorem cellCoarse_young (U : Rect) (h : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
      inner ℝ P (cellCoarse U h ν hν P) + inner ℝ Q (cellCoarse U h ν hν Q) := by
  have hy := cellDual_young U h ν hν P Q
  have hd := cellDual_le_cellCoarse U h ν hν P
  linarith

/-- Probability averaging of the coarse-only Young inequality.  These are the
only two integrability inputs used by the product bound. -/
theorem integral_cellCoarse_young {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (U : Rect)
    (h : α → Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2)
    (hP : Integrable (fun a => inner ℝ P (cellCoarse U (h a) ν hν P)) μ)
    (hQ : Integrable (fun a => inner ℝ Q (cellCoarse U (h a) ν hν Q)) μ) :
    2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
      (∫ a, inner ℝ P (cellCoarse U (h a) ν hν P) ∂μ) +
        ∫ a, inner ℝ Q (cellCoarse U (h a) ν hν Q) ∂μ := by
  have hi := integral_mono_ae
    (f := fun _ : α => 2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q))
    (g := fun a => inner ℝ P (cellCoarse U (h a) ν hν P) +
      inner ℝ Q (cellCoarse U (h a) ν hν Q))
    (integrable_const _) (hP.add hQ)
    (ae_of_all _ (fun a => cellCoarse_young U (h a) ν hν P Q))
  rw [integral_add hP hQ] at hi
  simpa using hi

/-- Exact analytic well-posedness inputs for one labelled phase centre
response.  Nothing in this proposition asserts symmetry, isotropy, a positive
product, or an inverse-mean identity. -/
def PhaseYoungIntegrable {ι : Type*} (μ : Measure Environment)
    (B : ActualBandData ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) : Prop :=
  (∀ θ, Integrable (fun ω => inner ℝ P
      (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω P)) μ) ∧
  (∀ θ, Integrable (fun ω => inner ℝ Q
      (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω Q)) μ) ∧
  Integrable (fun θ => ∫ ω, inner ℝ P
      (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω P) ∂μ)
    (offsetLaw (squareRect N hN)) ∧
  Integrable (fun θ => ∫ ω, inner ℝ Q
      (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω Q) ∂μ)
    (offsetLaw (squareRect N hN))

/-- Mean inverse Young inequality for the literal environment/offset phase
response. -/
theorem phaseCentreResponse_young {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ] (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2)
    (hint : PhaseYoungIntegrable μ B σ hN ν hν P Q) :
    2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
      phaseCentreResponse μ B σ hN ν hν P P +
        phaseCentreResponse μ B σ hN ν hν Q Q := by
  rcases hint with ⟨hP, hQ, hPout, hQout⟩
  have hθ (θ : GridOffset (squareRect N hN)) :
      2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
        (∫ ω, inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω P) ∂μ) +
          ∫ ω, inner ℝ Q (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω Q) ∂μ := by
    exact integral_cellCoarse_young (squareRect N hN)
      (fun ω => phaseCellFaceData B σ (squareRect N hN) θ 0 ω)
      ν hν P Q (hP θ) (hQ θ)
  have hi := integral_mono_ae
    (f := fun _ : GridOffset (squareRect N hN) =>
      2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q))
    (g := fun θ =>
      (∫ ω, inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω P) ∂μ) +
        ∫ ω, inner ℝ Q (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω Q) ∂μ)
    (integrable_const _) (hPout.add hQout) (ae_of_all _ hθ)
  rw [integral_add hPout hQout] at hi
  simpa only [phaseCentreResponse, integral_const, IsProbabilityMeasure.measure_univ,
    Measure.real, ENNReal.toReal_one, one_smul] using hi

/-- The four integrability packages consumed by the square-orbit theorem. -/
def OrbitYoungIntegrable {ι : Type*} (μ : Measure Environment)
    (B : ActualBandData ι) (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) : Prop :=
  PhaseYoungIntegrable μ B σ hN ν hν P Q ∧
  PhaseYoungIntegrable μ (orbitReflected B σ) σ hN ν hν P Q ∧
  PhaseYoungIntegrable μ (orbitTransposed B σ) σ hN ν hν P Q ∧
  PhaseYoungIntegrable μ (orbitQuarterTurned B σ) σ hN ν hν P Q

/-- Inverse Young inequality for the actual four-representative mean, without
assuming that its diagonal blocks are scalar. -/
theorem orbitMean_young {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ] (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2)
    (hint : OrbitYoungIntegrable μ B σ hN ν hν P Q) :
    2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) Q) ≤
      orbitMean μ B σ hN ν hν P P + orbitMean μ B σ hN ν hν Q Q := by
  rcases hint with ⟨h0, h1, h2, h3⟩
  have y0 := phaseCentreResponse_young μ B σ hN ν hν P Q h0
  have y1 := phaseCentreResponse_young μ (orbitReflected B σ) σ hN ν hν P Q h1
  have y2 := phaseCentreResponse_young μ (orbitTransposed B σ) σ hN ν hν P Q h2
  have y3 := phaseCentreResponse_young μ (orbitQuarterTurned B σ) σ hN ν hν P Q h3
  unfold orbitMean
  linarith

@[simp] lemma inner_native_e0_e0 : inner ℝ (e0 : EuclideanSpace ℝ (Fin 2)) e0 = 1 := by
  change inner ℝ (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))
    (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) = 1
  simp
  left
  norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_two]

@[simp] lemma norm_native_e0 : ‖(e0 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [e0]

@[simp] lemma inner_purePotential_exchange_pureFlux :
    inner ℝ (pair e0 (0 : EuclideanSpace ℝ (Fin 2)))
      (exchange (EuclideanSpace ℝ (Fin 2)) (pair 0 e0)) = 1 := by
  change inner ℝ (pair e0 (0 : EuclideanSpace ℝ (Fin 2))) (pair e0 0) = 1
  simp

/-- The two aligned diagonal orbit coefficients have dual product at least
one.  This derives the celiso defect sign; it is not a premise. -/
theorem one_le_orbitMean_pp00_mul_qq00 {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ] (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν)
    (hint : ∀ P Q : Datum2, OrbitYoungIntegrable μ B σ hN ν hν P Q) :
    1 ≤ ppOrbitMatrix (μ := μ) B σ hN ν hν 0 0 * qqOrbitMatrix (μ := μ) B σ hN ν hν 0 0 := by
  let P : Datum2 := pair e0 0
  let Q : Datum2 := pair 0 e0
  let a := orbitMean μ B σ hN ν hν P P
  let b := orbitMean μ B σ hN ν hν Q Q
  have ha : 0 ≤ a := orbitMean_quadratic_nonneg μ B σ hN ν hν P
  have hb : 0 ≤ b := orbitMean_quadratic_nonneg μ B σ hN ν hν Q
  have hyoung (t : ℝ) : 2 * t ≤ a + t ^ 2 * b := by
    have hy := orbitMean_young μ B σ hN ν hν P (t • Q) (hint P (t • Q))
    have hleft : 2 * inner ℝ P (exchange (EuclideanSpace ℝ (Fin 2)) (t • Q)) = 2 * t := by
      change 2 * inner ℝ (pair e0 (0 : EuclideanSpace ℝ (Fin 2)))
        (exchange (EuclideanSpace ℝ (Fin 2)) (t • pair 0 e0)) = 2 * t
      rw [map_smul, real_inner_smul_right]
      simp
    have hscale : orbitMean μ B σ hN ν hν (t • Q) (t • Q) = t ^ 2 * b := by
      have hlinear_left (D : ActualBandData ι) (R S : Datum2) :
          phaseCentreResponse μ D σ hN ν hν (t • R) S =
            t * phaseCentreResponse μ D σ hN ν hν R S := by
        unfold phaseCentreResponse
        simp_rw [real_inner_smul_left, integral_const_mul]
      have hlinear_right (D : ActualBandData ι) (R S : Datum2) :
          phaseCentreResponse μ D σ hN ν hν R (t • S) =
            t * phaseCentreResponse μ D σ hN ν hν R S := by
        unfold phaseCentreResponse
        simp_rw [map_smul, real_inner_smul_right, integral_const_mul]
      dsimp only [Q, b]
      unfold orbitMean
      rw [hlinear_left B, hlinear_right B,
        hlinear_left (orbitReflected B σ), hlinear_right (orbitReflected B σ),
        hlinear_left (orbitTransposed B σ), hlinear_right (orbitTransposed B σ),
        hlinear_left (orbitQuarterTurned B σ), hlinear_right (orbitQuarterTurned B σ)]
      ring
    rw [hleft, hscale] at hy
    exact hy
  exact one_le_mul_of_nonneg_of_young_family ha hb hyoung

/-- The manuscript normalization `d = 2(ab-1)` on the two scalar orbit
coefficients. -/
noncomputable def orbitCelisoDefect {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment} (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) : ℝ :=
  2 * (ppOrbitMatrix (μ := μ) B σ hN ν hν 0 0 * qqOrbitMatrix (μ := μ) B σ hN ν hν 0 0 - 1)

/-- Nonnegativity of the actual orbit defect follows from cell duality. -/
theorem orbitCelisoDefect_nonneg {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ] (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν)
    (hint : ∀ P Q : Datum2, OrbitYoungIntegrable μ B σ hN ν hν P Q) :
    0 ≤ orbitCelisoDefect (μ := μ) B σ hN ν hν := by
  have hp := one_le_orbitMean_pp00_mul_qq00 μ B σ hN ν hν hint
  unfold orbitCelisoDefect
  linarith

end
end SquareIce.CelisoDuality


namespace SquareIce.CelisoDuality

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection GridReflection FiniteCell.CelisoCorner
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoTranspose.SquareOrbit
open TorusLimit

noncomputable section

/-- The manuscript scale `sbar = b⁻¹` on the actual square orbit. -/
noncomputable def orbitSbar {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment} (σ : InfiniteVolume.PhaseAugmented.Phase)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) : ℝ :=
  (qqOrbitMatrix (μ := μ) B σ hN ν hν 0 0)⁻¹

/-- The qq coefficient is strictly positive once the dual product and
nonnegativity of the two diagonal responses are available. -/
theorem qqOrbitMatrix_pos {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ] (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν)
    (hint : ∀ P Q : Datum2, OrbitYoungIntegrable μ B σ hN ν hν P Q) :
    0 < qqOrbitMatrix (μ := μ) B σ hN ν hν 0 0 := by
  have hp := one_le_orbitMean_pp00_mul_qq00 μ B σ hN ν hν hint
  have hn := orbitMean_quadratic_nonneg μ B σ hN ν hν (pair 0 e0)
  change 0 ≤ qqOrbitMatrix (μ := μ) B σ hN ν hν 0 0 at hn
  by_contra hnot
  have hz : qqOrbitMatrix (μ := μ) B σ hN ν hν 0 0 = 0 :=
    le_antisymm (not_lt.mp hnot) hn
  rw [hz, mul_zero] at hp
  linarith

/-- The zero trial becomes the manuscript lower bound `sbar ≥ ν`. -/
theorem nu_le_orbitSbar {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ] (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν)
    (hint : ∀ P Q : Datum2, OrbitYoungIntegrable μ B σ hN ν hν P Q) :
    ν ≤ orbitSbar (μ := μ) B σ hN ν hν := by
  have hbpos := qqOrbitMatrix_pos μ B σ hN ν hν hint
  have hb := orbitMean_zeroTrial_qq_le μ B σ hN ν hν e0
  have hb' : qqOrbitMatrix (μ := μ) B σ hN ν hν 0 0 ≤ ν⁻¹ := by
    simpa [qqOrbitMatrix] using hb
  unfold orbitSbar
  have hi := (inv_le_inv₀ (inv_pos.mpr hν) hbpos).mpr hb'
  simpa using hi

/-- **Native celiso diagonal-block normalization.**  Scalarity is discharged
by the previously proved actual reflection/transposition covariance.  The
new inputs are the dual product and the literal zero trial. -/
theorem orbitCeliso_diagonal_normalization {ι : Type*}
    (μ : Measure Environment) [IsProbabilityMeasure μ] (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν)
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (hint : ∀ P Q : Datum2, OrbitYoungIntegrable μ B σ hN ν hν P Q) :
    0 ≤ orbitCelisoDefect (μ := μ) B σ hN ν hν ∧
    ν ≤ orbitSbar (μ := μ) B σ hN ν hν ∧
    ppOrbitMatrix (μ := μ) B σ hN ν hν =
      (orbitSbar (μ := μ) B σ hN ν hν *
        (1 + orbitCelisoDefect (μ := μ) B σ hN ν hν / 2)) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    qqOrbitMatrix (μ := μ) B σ hN ν hν =
      (orbitSbar (μ := μ) B σ hN ν hν)⁻¹ •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hbpos := qqOrbitMatrix_pos μ B σ hN ν hν hint
  have hd := orbitCelisoDefect_nonneg μ B σ hN ν hν hint
  have hs := nu_le_orbitSbar μ B σ hN ν hν hint
  have hpScalar := ppOrbitMatrix_eq_scalar B hreflect htrans σ hN ν hν
  have hqScalar := qqOrbitMatrix_eq_scalar B hreflect htrans σ hN ν hν
  have hpCoeff : ppOrbitMatrix (μ := μ) B σ hN ν hν 0 0 =
      orbitSbar (μ := μ) B σ hN ν hν *
        (1 + orbitCelisoDefect (μ := μ) B σ hN ν hν / 2) := by
    unfold orbitSbar orbitCelisoDefect
    field_simp
    ring
  refine ⟨hd, hs, ?_, ?_⟩
  · rw [hpScalar, hpCoeff]
  · rw [hqScalar]
    unfold orbitSbar
    rw [inv_inv]

end
end SquareIce.CelisoDuality
