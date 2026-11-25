import SquareIce.Probability.ActualTiledCorrectorQequ
import SquareIce.InfiniteVolume.ProjectedTrialEnergy

/-!
# Actual positive-mass tiled residual at one axis

The environment-marginal tiled potential is a genuine arrow-only `D.H` trial.
At symmetric rate one and with the coordinate-unit cell datum, its scaled
stream residual is twice the residual consumed by `CellMassiveResidual` for
`D.phi i`. This module records that positive-mass identity, the exact
orthogonal-projection defect in the primal energy, and an explicit dual
residual budget. The budget retains the local residual current and all three
full-minus-cutoff coefficients, including the datum forcing.

A final scalar calculation gives the sharp residual cap in a nonzero
energy-two, relative-error-one-half client. It is a necessary comparison for
the optimized trial gate, not a small-mass or logarithmic response theorem.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

/-- The coordinate-unit vector as an actual Euclidean cell direction. -/
noncomputable def axisVector (i : Axis) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (Rect.unitVector i)

/-- A common cell datum: potential direction `eᵢ` and flux `s • eᵢ`. -/
noncomputable def axisDatum (i : Axis) (s : ℝ) : Datum2 :=
  FiniteCell.pair (axisVector i) (s • axisVector i)

@[simp] theorem axisDatum_forcing (i : Axis) (s : ℝ) :
    (fun j => (WithLp.fst (axisDatum i s)).ofLp j) = Rect.unitVector i := by
  rfl

@[simp] theorem axisVector_norm_sq (i : Axis) : ‖axisVector i‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  fin_cases i <;> simp [axisVector, Rect.unitVector]

/-- The literal offset-marginal tiled trial in the arrow-only full-plane
Hilbert space, at symmetric rate one. -/
noncomputable abbrev axisTiledTrial (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (i : Axis) (s : ℝ) : D.H :=
  (environmentMarginalBridge D G U 1 one_pos (axisDatum i s)).trial

/-- The local two-component residual current after arrow-only projection. -/
noncomputable def axisLocalCurrent (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (i : Axis) (s : ℝ) : D.H :=
  forwardDivergence D
    (environmentMarginalBridge D G U 1 one_pos (axisDatum i s)).residualZero
    (environmentMarginalBridge D G U 1 one_pos (axisDatum i s)).residualOne

/-- The exact nonlocal full-minus-cutoff residual, including its separately
weighted coordinate-unit forcing. -/
noncomputable def axisOmittedResidual (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (i : Axis) (s : ℝ) : D.H :=
  omittedResidual D (StationaryModel.cutoffFace D G) (Rect.unitVector i)
    (environmentMarginalTrialL4 D G U 1 one_pos (axisDatum i s))

/-- The `L²` norm controlling the two contributions to the omitted forcing at
one coordinate-unit source. -/
noncomputable def axisOmittedForcingNorm (D : StationaryModel)
    (G : FiniteRangeFaceField) : ℝ :=
  ‖(omittedNegYFace D (StationaryModel.cutoffFace D G)).toLp 2‖ +
    ‖(omittedNegXFace D (StationaryModel.cutoffFace D G)).toLp 2‖ +
    ‖(omittedNegDiagonalFace D (StationaryModel.cutoffFace D G)).toLp 2‖

/-- Unit symmetric scaling is the original dissipative-skew pair. -/
theorem scaleSymmetric_one (D : StationaryModel) :
    D.dissipativeSkewPair.scaleSymmetric 1 (by norm_num) =
      D.dissipativeSkewPair := by
  cases D.dissipativeSkewPair
  simp [Analysis.DissipativeSkewPair.scaleSymmetric]

/-- **Actual positive-mass residual decomposition.** The left side is exactly
twice the field consumed by `CellMassiveResidual` at source `D.phi i`.
The right side separates the mass term, the local projected-cell residual
current, and the nonlocal full-minus-cutoff residual. -/
theorem two_actualResidual_axisTiledTrial (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (i : Axis) (s : ℝ)
    {lambda : ℝ} :
    (2 : ℂ) • (D.dissipativeSkewPair.minus lambda
        (axisTiledTrial D G U i s) - D.phi i) =
      ((2 * lambda : ℝ) : ℂ) • axisTiledTrial D G U i s +
        (axisLocalCurrent D G U i s + axisOmittedResidual D G U i s) := by
  have hdecomp := environmentMarginalBridge_scaledStreamResidual_hdecomp_two_lambda
    D G U 1 one_pos (axisDatum i s) lambda
  have hdictionary := D.scaledStreamResidual_eq_two_actualResidual
    (nu := 1) (lambda := lambda) (by norm_num)
    (fun j => (WithLp.fst (axisDatum i s)).ofLp j)
    (axisTiledTrial D G U i s)
  rw [hdecomp, axisDatum_forcing, driftXi_unitVector, scaleSymmetric_one] at hdictionary
  simpa only [Nat.cast_one, Complex.ofReal_one, one_smul,
    axisLocalCurrent, axisOmittedResidual] using hdictionary.symm

/-- The exact projected primal energy: offset cell mass plus Dirichlet energy,
minus the orthogonal offset-fibre projection defect. -/
theorem two_hEnergy_axisTiledTrial (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (i : Axis) (s : ℝ) (lambda : ℝ) :
    2 * D.dissipativeSkewPair.hEnergy lambda (axisTiledTrial D G U i s) =
      (2 * lambda * (∫ a, (tiledPotentialValue G U 1 one_pos
          (axisDatum i s) a 0) ^ 2 ∂jointLaw D U) +
        (∫ a, ‖Rect.dirichletGradient U (localPotential U 1 one_pos
          (fieldCellFaceData G U a 0) (axisDatum i s))‖ ^ 2 ∂jointLaw D U)) -
      tiledTrialProjectionDefect D G U 1 one_pos (axisDatum i s) lambda := by
  have h := two_scaleSymmetric_hEnergy_environmentMarginalBridge_trial_eq_offset_sub_defect
    D G U 1 one_pos (axisDatum i s) lambda
  rw [scaleSymmetric_one] at h
  simpa only [Nat.cast_one, Complex.ofReal_one, one_smul, one_mul] using h

/-- The dual residual `h⁻¹`-energy bound used to define the explicit budget
below. No omitted-radius estimate is assumed. -/
def axisResidualBudget (D : StationaryModel) (G : FiniteRangeFaceField)
    (U : Rect) (i : Axis) (s : ℝ) (lambda : ℝ) : ℝ :=
  4 * lambda * (∫ a, (tiledPotentialValue G U 1 one_pos
      (axisDatum i s) a 0) ^ 2 ∂jointLaw D U) +
    8 * ((∫ a, (tiledResidualZValue G U 1 one_pos (axisDatum i s) 0 a 0) ^ 2
        ∂jointLaw D U) +
      ∫ a, (tiledResidualZValue G U 1 one_pos (axisDatum i s) 1 a 0) ^ 2
        ∂jointLaw D U) +
    8 * ((4 * Real.sqrt 2 * omittedStreamFaceNorm D
        (StationaryModel.cutoffFace D G) *
        ‖environmentMarginalTrialL4 D G U 1 one_pos (axisDatum i s)‖) ^ 2) +
    8 * ((2 * lambda)⁻¹ * axisOmittedForcingNorm D G ^ 2)

theorem axisResidualBudget_nonneg (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (i : Axis) (s : ℝ)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    0 ≤ axisResidualBudget D G U i s lambda := by
  unfold axisResidualBudget
  positivity

/-- **Full dual-residual certificate.** `axisResidualBudget` contains, in
order, the mass/current terms `4λU + 8Z`, the strong omitted-stream term, and
the exact inverse-mass forcing term. -/
theorem two_hMinusEnergy_actualResidual_axisTiledTrial_le_budget
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (i : Axis) (s : ℝ) {lambda : ℝ} (hlambda : 0 < lambda) :
    2 * D.dissipativeSkewPair.hMinusEnergy hlambda
      (D.dissipativeSkewPair.minus lambda (axisTiledTrial D G U i s) - D.phi i) ≤
      axisResidualBudget D G U i s lambda := by
  let B := environmentMarginalBridge D G U 1 one_pos (axisDatum i s)
  have hdecomp := environmentMarginalBridge_scaledStreamResidual_hdecomp_two_lambda
    D G U 1 one_pos (axisDatum i s) lambda
  have hbase := B.two_scaled_hMinusEnergy_actualResidual_le hlambda
    (fun j => (WithLp.fst (axisDatum i s)).ofLp j)
    (axisOmittedResidual D G U i s) hdecomp
  rw [scaleSymmetric_one, axisDatum_forcing, driftXi_unitVector] at hbase
  have htail := D.scaledStreamDualEnergy_omittedResidual_le
    (StationaryModel.cutoffFace D G) (Rect.unitVector i) one_pos
    (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda)
    (environmentMarginalTrialL4 D G U 1 one_pos (axisDatum i s))
  have hunit : |Rect.unitVector i 0 + Rect.unitVector i 1| *
        (‖(omittedNegYFace D (StationaryModel.cutoffFace D G)).toLp 2‖ +
          ‖(omittedNegXFace D (StationaryModel.cutoffFace D G)).toLp 2‖) +
      |Rect.unitVector i 0 - Rect.unitVector i 1| *
        ‖(omittedNegDiagonalFace D (StationaryModel.cutoffFace D G)).toLp 2‖ =
      axisOmittedForcingNorm D G := by
    fin_cases i <;> simp [Rect.unitVector, axisOmittedForcingNorm]
  rw [hunit] at htail
  change 2 * D.dissipativeSkewPair.hMinusEnergy hlambda
      (D.dissipativeSkewPair.minus lambda B.trial - D.phi i) ≤ _
  unfold axisResidualBudget
  unfold axisOmittedResidual at hbase
  norm_num only [Nat.cast_one, Complex.ofReal_one, one_smul] at hbase htail ⊢
  nlinarith [mul_le_mul_of_nonneg_left htail (show (0 : ℝ) ≤ 4 by norm_num)]

/-- A strictly positive exact cell energy rules out the degenerate zero tiled
trial. The hypothesis is intentionally quantitative, not a generic claim that
every environment-marginal tiled trial is nonzero. -/
theorem axisTiledTrial_ne_zero_of_energy_close (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (i : Axis) (s : ℝ)
    {lambda a e : ℝ} (ha : 0 < a) (hea : e < a)
    (hcell : |2 * D.dissipativeSkewPair.hEnergy lambda
      (axisTiledTrial D G U i s) - a| ≤ e) :
    axisTiledTrial D G U i s ≠ 0 := by
  intro hu
  rw [hu] at hcell
  have hae : a ≤ e := by
    simpa [Analysis.DissipativeSkewPair.hEnergy, abs_of_pos ha] using hcell
  linarith

/-- The unique critical dual budget for `2√(2δ)+δ ≤ 1`. -/
noncomputable def halfGateCriticalBudget : ℝ := 5 - 2 * Real.sqrt 6

/-- At energy two and relative error one half, every feasible nonnegative dual
budget is at most `5 - 2√6`. -/
theorem dualBudget_le_halfGateCritical {delta : ℝ} (hdelta : 0 ≤ delta)
    (hgate : 2 * Real.sqrt (2 * delta) + delta ≤ 1) :
    delta ≤ halfGateCriticalBudget := by
  let r := Real.sqrt 6
  let t := Real.sqrt (2 * delta)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have ht_sq : t ^ 2 = 2 * delta := Real.sq_sqrt (by positivity)
  have hr_two : 2 < r := by nlinarith
  have hcrit_sq : (r - 2) ^ 2 = 2 * halfGateCriticalBudget := by
    unfold halfGateCriticalBudget
    dsimp [r]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
  by_contra! hlarge
  have htt : r - 2 < t := by
    by_contra! hle
    have hsquare := (sq_le_sq₀ ht (sub_nonneg.mpr hr_two.le)).2 hle
    rw [ht_sq, hcrit_sq] at hsquare
    linarith
  have hone : 1 < 2 * t + delta := by
    dsimp [halfGateCriticalBudget] at hlarge
    nlinarith
  change 2 * t + delta ≤ 1 at hgate
  linarith

/-- Sharpness of the critical value: at `δ = 5 - 2√6`, the gate holds with
literal equality `2√(2δ)+δ = 1`. -/
theorem halfGateCriticalBudget_exact :
    2 * Real.sqrt (2 * halfGateCriticalBudget) + halfGateCriticalBudget = 1 := by
  let r := Real.sqrt 6
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hr_two : 2 < r := by nlinarith
  have hsq : (r - 2) ^ 2 = 2 * halfGateCriticalBudget := by
    unfold halfGateCriticalBudget
    dsimp [r]
    nlinarith
  have hsqrt : Real.sqrt (2 * halfGateCriticalBudget) = r - 2 := by
    rw [← hsq, Real.sqrt_sq (sub_nonneg.mpr hr_two.le)]
  rw [hsqrt]
  unfold halfGateCriticalBudget
  dsimp [r]
  ring

end

end SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual
