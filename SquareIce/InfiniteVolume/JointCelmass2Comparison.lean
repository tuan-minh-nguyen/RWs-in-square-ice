import SquareIce.InfiniteVolume.JointDualResidualBudget
import SquareIce.InfiniteVolume.JointArrowOnlyResolvent

/-!
# Organized fixed-mass `celmass2` response comparison

This module combines the checked joint response comparison, joint dual residual
budget, and arrow-only resolvent identification. Its numerical quantities are
the literal moments in those results. In particular, the full-minus-cutoff
`L⁴` stream norm and the retained two-axis `L²` forcing norm are not set to
zero and no probabilistic smallness assertion is made.

The common scale is `lambda * r² * s² = 1`. Since the actual residual has mass
`2 * lambda`, this is a convention for `lambda`, not an identification with the
source paper's unhalved mass. The return-to-rate-one theorem uses base mass
`lambda / nu` and the exact deterministic factors `nu⁻¹` and `nu`.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

/-- The actual three-face full-minus-cutoff coefficient in `L⁴`. -/
noncomputable def celmass2N4 (D : StationaryModel) (G : FiniteRangeFaceField) : ℝ :=
  omittedStreamFaceNorm D (StationaryModel.cutoffFace D G)

/-- The retained two-axis datum multiplier of the three omitted `L²` faces. -/
noncomputable def celmass2N2xi (D : StationaryModel) (G : FiniteRangeFaceField)
    (P : Datum2) : ℝ :=
  let xi := fun i => (WithLp.fst P).ofLp i
  |xi 0 + xi 1| *
      (‖(omittedNegYFace D (StationaryModel.cutoffFace D G)).toLp 2‖ +
        ‖(omittedNegXFace D (StationaryModel.cutoffFace D G)).toLp 2‖) +
    |xi 0 - xi 1| *
      ‖(omittedNegDiagonalFace D (StationaryModel.cutoffFace D G)).toLp 2‖

/-- The sum of the two physical residual-current `L²` energies. -/
noncomputable def celmass2CurrentSq (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) : ℝ :=
  ‖(tiledResidualZJointField G U ν hν P 0).l2 D 0‖ ^ 2 +
    ‖(tiledResidualZJointField G U ν hν P 1).l2 D 0‖ ^ 2

/-- The exact primal side of the response upper pair. -/
noncomputable def celmass2Primal (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (lambda : ℝ) : ℝ :=
  2 * ((jointDissipativeSkewPair D U).scaleSymmetric ν hν.le).hEnergy lambda
    (augmentedTiledTrial D G U ν hν P)

/-- The explicit dual upper endpoint. Its four summands are respectively mass,
physical residual current, omitted-stream `L⁴`, and datum-forcing `L²`. It is
an upper bound, not a newly defined residual. -/
noncomputable def celmass2DualUpper (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (lambda : ℝ) : ℝ :=
  4 * lambda * ‖augmentedTiledTrial D G U ν hν P‖ ^ 2 +
    8 * ν * celmass2CurrentSq D G U ν hν P +
    8 * (((4 * Real.sqrt 2 * celmass2N4 D G *
      ‖augmentedTiledTrialL4 D G U ν hν P‖) ^ 2) / ν) +
    8 * ((2 * lambda)⁻¹ * (celmass2N2xi D G P) ^ 2)

/-- The gradient moment in the existing accepted cell/Poincare error. -/
noncomputable def celmass2CellGradient (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) : ℝ :=
  ∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
    (fieldCellFaceData G U a 0) P)‖ ^ 2 ∂jointLaw D U

/-- The cell error with its `hceliso` normalization retained. -/
noncomputable def celmass2CellError (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (lambda s d : ℝ) : ℝ :=
  2 * lambda * (U.m : ℝ) ^ 2 * celmass2CellGradient D G U ν hν P +
    s * Real.sqrt d

/-- The verified joint dual budget, packaged with the literal `celmass2`
quantities and no change to any coefficient. -/
theorem two_jointScaled_hMinusEnergy_le_celmass2DualUpper
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) {lambda : ℝ} (hlambda : 0 < lambda) :
    2 * ((jointDissipativeSkewPair D U).scaleSymmetric ν hν.le).hMinusEnergy
      hlambda (((jointDissipativeSkewPair D U).scaleSymmetric ν hν.le).minus
        lambda (augmentedTiledTrial D G U ν hν P) -
        environmentInclusion D U (D.driftXi (fun i => (WithLp.fst P).ofLp i))) ≤
      celmass2DualUpper D G U ν hν P lambda := by
  simpa only [celmass2DualUpper, celmass2N4, celmass2N2xi, celmass2CurrentSq,
    show 2 * (2 * lambda) = 4 * lambda by ring] using
    two_jointScaled_hMinusEnergy_augmentedTiledTrial_le_omittedMoments
      D G U ν hν P hlambda

/-- **Actual response comparison by the explicit joint upper pair.** The
forcing is returned to the base environment with constant one. The only cell
input is the displayed `hceliso`; all residual moments remain in the dual
endpoint. -/
theorem abs_scaledMassiveResponse_sub_celiso_le_celmass2_upperPair
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s) (hd : 0 ≤ d)
    (hd1 : d ≤ 1) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    |D.scaledMassiveResponse hν.le hlambda
        (D.driftXi (fun i => (WithLp.fst (FiniteCell.pair p (s • p))).ofLp i)) -
      (s - ν)| ≤
      celmass2CellError D G U ν hν (FiniteCell.pair p (s • p)) lambda s d +
        2 * Real.sqrt (celmass2Primal D G U ν hν
          (FiniteCell.pair p (s • p)) lambda *
          celmass2DualUpper D G U ν hν (FiniteCell.pair p (s • p)) lambda) +
        celmass2DualUpper D G U ν hν (FiniteCell.pair p (s • p)) lambda := by
  let P := FiniteCell.pair p (s • p)
  let Q := (jointDissipativeSkewPair D U).scaleSymmetric ν hν.le
  let u := augmentedTiledTrial D G U ν hν P
  let Δ := 2 * Q.hMinusEnergy hlambda
    (Q.minus lambda u - environmentInclusion D U
      (D.driftXi (fun i => (WithLp.fst P).ofLp i)))
  let B := celmass2DualUpper D G U ν hν P lambda
  have hΔ : Δ ≤ B := two_jointScaled_hMinusEnergy_le_celmass2DualUpper
    D G U ν hν P hlambda
  have hM : 0 ≤ celmass2Primal D G U ν hν P lambda := by
    unfold celmass2Primal
    exact mul_nonneg (by norm_num) (Q.hEnergy_nonneg hlambda.le u)
  have hΔ0 : 0 ≤ Δ := by
    dsimp [Δ]
    exact mul_nonneg (by norm_num) (Q.hMinusEnergy_nonneg hlambda _)
  have hB : 0 ≤ B := hΔ0.trans hΔ
  have hsqrt : Real.sqrt (celmass2Primal D G U ν hν P lambda * Δ) ≤
      Real.sqrt (celmass2Primal D G U ν hν P lambda * B) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hΔ hM)
  have hresponse := abs_jointScaledMassiveResponse_sub_celiso_le_sqrt
    D G U ν hν hνs hd hd1 p hp hlambda hceliso
    (environmentInclusion D U (D.driftXi (fun i => (WithLp.fst P).ofLp i)))
  rw [jointScaledMassiveResponse_environmentInclusion] at hresponse
  change |D.scaledMassiveResponse hν.le hlambda
      (D.driftXi (fun i => (WithLp.fst P).ofLp i)) - (s - ν)| ≤
    celmass2CellError D G U ν hν P lambda s d +
      2 * Real.sqrt (celmass2Primal D G U ν hν P lambda * B) + B
  calc
    _ ≤ celmass2CellError D G U ν hν P lambda s d +
        2 * Real.sqrt (celmass2Primal D G U ν hν P lambda * Δ) + Δ := by
      simpa only [celmass2CellError, celmass2CellGradient, celmass2Primal, P, Q, u, Δ] using
        hresponse
    _ ≤ _ := by gcongr

/-- Scalar budget lemma for the optimized response estimate. The quantity
`T = s*d+s⁻¹` is deliberately retained: the square-root term needs `s*T`,
whereas the direct dual and cell errors need only `T`. -/
lemma celmass2_error_of_cell_primal_dual
    {R s ν d E M B CM CG K : ℝ} (hs : 1 ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (_hM0 : 0 ≤ M) (hB0 : 0 ≤ B) (hCM : 0 ≤ CM) (hCG : 0 ≤ CG) (hK : 0 ≤ K)
    (hpair : |R - (s - ν)| ≤ E + 2 * Real.sqrt (M * B) + B)
    (hE : E ≤ s * Real.sqrt d + 2 * CG * (s * d + s⁻¹))
    (hM : M ≤ CM * s) (hB : B ≤ K * (s * d + s⁻¹)) :
    |R - (s - ν)| ≤
      (1 + 2 * CG + K + 2 * Real.sqrt (CM * K)) * (s * Real.sqrt d + 1) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hsd : 0 ≤ s * d := mul_nonneg hs0.le hd
  have hsinv : 0 ≤ s⁻¹ := inv_nonneg.mpr hs0.le
  let T := s * d + s⁻¹
  let Y := s * Real.sqrt d + 1
  have hT0 : 0 ≤ T := add_nonneg hsd hsinv
  have hY0 : 0 ≤ Y := by dsimp [Y]; positivity
  have hsqrtd1 : Real.sqrt d ≤ 1 :=
    (Real.sqrt_le_iff).2 ⟨zero_le_one, by nlinarith⟩
  have hdsq : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd
  have hd_le_sqrt : d ≤ Real.sqrt d := by
    calc
      d = Real.sqrt d * Real.sqrt d := by nlinarith
      _ ≤ 1 * Real.sqrt d :=
        mul_le_mul_of_nonneg_right hsqrtd1 (Real.sqrt_nonneg d)
      _ = Real.sqrt d := one_mul _
  have hsinv1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hTY : T ≤ Y := by dsimp [T, Y]; nlinarith
  have hsT : s * T ≤ Y ^ 2 := by
    have heq : s * T = (s * Real.sqrt d) ^ 2 + 1 := by
      dsimp [T]
      field_simp [hs0.ne']
      linear_combination (-s ^ 2) * hdsq
    rw [heq]
    dsimp [Y]
    nlinarith [mul_nonneg hs0.le (Real.sqrt_nonneg d)]
  have hCMs : 0 ≤ CM * s := mul_nonneg hCM hs0.le
  have hprod : M * B ≤ (CM * K) * (s * T) := by
    calc
      M * B ≤ (CM * s) * (K * T) := mul_le_mul hM hB hB0 hCMs
      _ = (CM * K) * (s * T) := by ring
  have hprodY : M * B ≤ (CM * K) * Y ^ 2 :=
    hprod.trans (mul_le_mul_of_nonneg_left hsT (mul_nonneg hCM hK))
  have hsqrt : Real.sqrt (M * B) ≤ Real.sqrt (CM * K) * Y := by
    calc
      Real.sqrt (M * B) ≤ Real.sqrt ((CM * K) * Y ^ 2) :=
        Real.sqrt_le_sqrt hprodY
      _ = Real.sqrt (CM * K) * Real.sqrt (Y ^ 2) :=
        Real.sqrt_mul (mul_nonneg hCM hK) _
      _ = Real.sqrt (CM * K) * Y := by rw [Real.sqrt_sq hY0]
  have hEY : E ≤ s * Real.sqrt d + 2 * CG * Y := by
    apply hE.trans
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hTY (show 0 ≤ 2 * CG from mul_nonneg (by norm_num) hCG))
  have hBY : B ≤ K * Y :=
    hB.trans (mul_le_mul_of_nonneg_left hTY hK)
  calc
    |R - (s - ν)| ≤ E + 2 * Real.sqrt (M * B) + B := hpair
    _ ≤ (s * Real.sqrt d + 2 * CG * Y) +
        2 * (Real.sqrt (CM * K) * Y) + K * Y :=
      add_le_add (add_le_add hEY (mul_le_mul_of_nonneg_left hsqrt (by norm_num))) hBY
    _ ≤ (1 + 2 * CG + K + 2 * Real.sqrt (CM * K)) * Y := by
      dsimp [Y]
      ring_nf
      nlinarith
    _ = _ := rfl

/-- Exact common-scale conversion of the `L⁴` omitted-stream coefficient.
The normalized tail is `r*s*N4` and the normalized trial moment is
`u4²/(r²*s²)`. Unlike the `L²` forcing conversion below, this term can be
reduced by either factor. -/
theorem celmass2_L4_common_scale (ν r s N4 u4 : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    8 * (((4 * Real.sqrt 2 * N4 * u4) ^ 2) / ν) =
      (256 / ν) * (r * s * N4) ^ 2 * (u4 ^ 2 / (r ^ 2 * s ^ 2)) := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [hs2]
  ring

/-- Exact common-scale conversion of the datum-forcing coefficient. There is
no trial `L⁴` factor here: after inversion by mass, the required normalized
`L²` amplitude is exactly `r*s*N2xi`. -/
theorem celmass2_L2_common_scale {lambda r s N2 : ℝ}
    (hscale : lambda * r ^ 2 * s ^ 2 = 1) :
    8 * ((2 * lambda)⁻¹ * N2 ^ 2) = 4 * (r * s * N2) ^ 2 := by
  have hl : lambda ≠ 0 := by
    intro hl
    rw [hl] at hscale
    norm_num at hscale
  field_simp
  nlinarith [hscale]

/-- Exact mass-term conversion at the same scale. -/
theorem celmass2_mass_common_scale {lambda r s u2 : ℝ}
    (hscale : lambda * r ^ 2 * s ^ 2 = 1) :
    4 * lambda * u2 = 4 * (u2 / (r ^ 2 * s)) / s := by
  have hr : r ≠ 0 := by
    intro hr
    rw [hr] at hscale
    norm_num at hscale
  have hs : s ≠ 0 := by
    intro hs
    rw [hs] at hscale
    norm_num at hscale
  field_simp
  linear_combination u2 * hscale

/-- Cell/Poincare mass-term conversion at the common scale. -/
theorem celmass2_cell_common_scale {lambda r s g : ℝ}
    (hscale : lambda * r ^ 2 * s ^ 2 = 1) :
    2 * lambda * r ^ 2 * g = 2 * (g / s) / s := by
  have hr : r ≠ 0 := by
    intro hr
    rw [hr] at hscale
    norm_num at hscale
  have hs : s ≠ 0 := by
    intro hs
    rw [hs] at hscale
    norm_num at hscale
  have hden : r ^ 2 * s ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ hs)
  have hlam : lambda = 1 / (r ^ 2 * s ^ 2) := by
    apply (eq_div_iff hden).2
    calc
      lambda * (r ^ 2 * s ^ 2) = lambda * r ^ 2 * s ^ 2 := by ring
      _ = 1 := hscale
  rw [hlam]
  field_simp

/-- **Quantitative `celmass2` comparison at `lambda*r²*s²=1`.** All constants
are explicit nonnegative inputs. The `L⁴` hypothesis separates the normalized
trial moment from the normalized omitted tail; the `L²` hypothesis has no such
trial factor. With `T=s*d+s⁻¹`, these are exactly the budgets that the later
probabilistic estimates must dissipate. -/
theorem abs_scaledMassiveResponse_sub_celiso_le_celmass2_commonScale
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s) (hs : 1 ≤ s)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (p : EuclideanSpace ℝ (Fin 2))
    (hp : ‖p‖ ^ 2 = 1) {lambda r CU CM CZ CG CU4 B4 C2 : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hscale : lambda * r ^ 2 * s ^ 2 = 1)
    (hmr : (U.m : ℝ) = r)
    (hCU : 0 ≤ CU) (hCM : 0 ≤ CM) (hCZ : 0 ≤ CZ) (hCG : 0 ≤ CG)
    (hCU4 : 0 ≤ CU4) (hB4 : 0 ≤ B4) (hC2 : 0 ≤ C2)
    (hU : ‖augmentedTiledTrial D G U ν hν (FiniteCell.pair p (s • p))‖ ^ 2 ≤
      CU * r ^ 2 * s)
    (hM : celmass2Primal D G U ν hν (FiniteCell.pair p (s • p)) lambda ≤ CM * s)
    (hZ : 8 * ν * celmass2CurrentSq D G U ν hν (FiniteCell.pair p (s • p)) ≤
      CZ * s * d)
    (hG : celmass2CellGradient D G U ν hν (FiniteCell.pair p (s • p)) ≤ CG * s)
    (hU4 : ‖augmentedTiledTrialL4 D G U ν hν (FiniteCell.pair p (s • p))‖ ^ 2 /
      (r ^ 2 * s ^ 2) ≤ CU4)
    (hN4 : (256 / ν) * (r * s * celmass2N4 D G) ^ 2 ≤
      B4 * (s * d + s⁻¹))
    (hN2 : 4 * (r * s * celmass2N2xi D G (FiniteCell.pair p (s • p))) ^ 2 ≤
      C2 * (s * d + s⁻¹))
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    |D.scaledMassiveResponse hν.le hlambda
        (D.driftXi (fun i => (WithLp.fst (FiniteCell.pair p (s • p))).ofLp i)) -
      (s - ν)| ≤
      (1 + 2 * CG + (4 * CU + CZ + CU4 * B4 + C2) +
        2 * Real.sqrt (CM * (4 * CU + CZ + CU4 * B4 + C2))) *
        (s * Real.sqrt d + 1) := by
  let P := FiniteCell.pair p (s • p)
  let Q := (jointDissipativeSkewPair D U).scaleSymmetric ν hν.le
  let u := augmentedTiledTrial D G U ν hν P
  let u4 := augmentedTiledTrialL4 D G U ν hν P
  let T := s * d + s⁻¹
  let K := 4 * CU + CZ + CU4 * B4 + C2
  let M := celmass2Primal D G U ν hν P lambda
  let B := celmass2DualUpper D G U ν hν P lambda
  let E := celmass2CellError D G U ν hν P lambda s d
  let Δ := 2 * Q.hMinusEnergy hlambda
    (Q.minus lambda u - environmentInclusion D U
      (D.driftXi (fun i => (WithLp.fst P).ofLp i)))
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hsd : 0 ≤ s * d := mul_nonneg hs0.le hd
  have hsinv : 0 ≤ s⁻¹ := inv_nonneg.mpr hs0.le
  have hsinvT : s⁻¹ ≤ T := by dsimp [T]; linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hΔ : Δ ≤ B := two_jointScaled_hMinusEnergy_le_celmass2DualUpper
    D G U ν hν P hlambda
  have hΔ0 : 0 ≤ Δ := by
    dsimp [Δ]
    exact mul_nonneg (by norm_num) (Q.hMinusEnergy_nonneg hlambda _)
  have hB0 : 0 ≤ B := hΔ0.trans hΔ
  have hM0 : 0 ≤ M := by
    dsimp [M, celmass2Primal]
    exact mul_nonneg (by norm_num) (Q.hEnergy_nonneg hlambda.le u)
  have hmassRatio : ‖u‖ ^ 2 / (r ^ 2 * s) ≤ CU := by
    apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hr) hs0)).2
    simpa only [mul_assoc] using hU
  have hmass : 4 * lambda * ‖u‖ ^ 2 ≤ 4 * CU * T := by
    calc
      4 * lambda * ‖u‖ ^ 2 = 4 * (‖u‖ ^ 2 / (r ^ 2 * s)) / s :=
        celmass2_mass_common_scale hscale
      _ ≤ 4 * CU / s := by gcongr
      _ = 4 * CU * s⁻¹ := by ring
      _ ≤ 4 * CU * T :=
        mul_le_mul_of_nonneg_left hsinvT (mul_nonneg (by norm_num) hCU)
  have hZ' : 8 * ν * celmass2CurrentSq D G U ν hν P ≤ CZ * T := by
    apply hZ.trans
    dsimp [T]
    nlinarith [mul_nonneg hCZ hsinv]
  have hL4 : 8 * (((4 * Real.sqrt 2 * celmass2N4 D G * ‖u4‖) ^ 2) / ν) ≤
      (CU4 * B4) * T := by
    rw [celmass2_L4_common_scale ν r s (celmass2N4 D G) ‖u4‖ hr.ne' hs0.ne']
    have hcoef : 0 ≤ (256 / ν) * (r * s * celmass2N4 D G) ^ 2 := by positivity
    calc
      (256 / ν) * (r * s * celmass2N4 D G) ^ 2 *
          (‖u4‖ ^ 2 / (r ^ 2 * s ^ 2)) ≤
        (256 / ν) * (r * s * celmass2N4 D G) ^ 2 * CU4 :=
          mul_le_mul_of_nonneg_left hU4 hcoef
      _ = ((256 / ν) * (r * s * celmass2N4 D G) ^ 2) * CU4 := by ring
      _ ≤ (B4 * T) * CU4 := mul_le_mul_of_nonneg_right hN4 hCU4
      _ = (CU4 * B4) * T := by ring
  have hL2 : 8 * ((2 * lambda)⁻¹ * (celmass2N2xi D G P) ^ 2) ≤ C2 * T := by
    rw [celmass2_L2_common_scale hscale]
    exact hN2
  have hB : B ≤ K * T := by
    dsimp only [B, K]
    unfold celmass2DualUpper
    nlinarith
  have hcellMass : 2 * lambda * (U.m : ℝ) ^ 2 *
      celmass2CellGradient D G U ν hν P ≤ 2 * CG * T := by
    have hGratio : celmass2CellGradient D G U ν hν P / s ≤ CG :=
      (div_le_iff₀ hs0).2 hG
    calc
      2 * lambda * (U.m : ℝ) ^ 2 * celmass2CellGradient D G U ν hν P =
          2 * lambda * r ^ 2 * celmass2CellGradient D G U ν hν P := by rw [hmr]
      _ = 2 * (celmass2CellGradient D G U ν hν P / s) / s :=
        celmass2_cell_common_scale hscale
      _ ≤ 2 * CG / s := by gcongr
      _ = 2 * CG * s⁻¹ := by ring
      _ ≤ 2 * CG * T :=
        mul_le_mul_of_nonneg_left hsinvT (mul_nonneg (by norm_num) hCG)
  have hE : E ≤ s * Real.sqrt d + 2 * CG * T := by
    dsimp [E, celmass2CellError]
    linarith
  have hpair := abs_scaledMassiveResponse_sub_celiso_le_celmass2_upperPair
    D G U ν hν hνs hd hd1 p hp hlambda hceliso
  change |D.scaledMassiveResponse hν.le hlambda
      (D.driftXi (fun i => (WithLp.fst P).ofLp i)) - (s - ν)| ≤
    E + 2 * Real.sqrt (M * B) + B at hpair
  have hfinal := celmass2_error_of_cell_primal_dual
    (R := D.scaledMassiveResponse hν.le hlambda
      (D.driftXi (fun i => (WithLp.fst P).ofLp i)))
    (s := s) (ν := ν) (d := d) (E := E) (M := M) (B := B)
    (CM := CM) (CG := CG) (K := K) hs hd hd1 hM0 hB0 hCM hCG hK
    hpair hE hM hB
  simpa only [P, K, T] using hfinal

end
end SquareIce.InfiniteVolume.StationaryCellTrial

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis

noncomputable section

variable (D : StationaryModel)

/-- **Return to base forcing and unit symmetric rate.** At symmetric rate
`nu ≥ 1`, the fixed-mass response is sandwiched between the original responses
at base mass `lambda / nu`, with the exact deterministic factors. -/
theorem scaledMassiveResponse_base_sandwich {ν lambda : ℝ}
    (hν : 1 ≤ ν) (hlambda : 0 < lambda) (V : D.H) :
    ν⁻¹ * D.massiveResponse (div_pos hlambda (lt_of_lt_of_le zero_lt_one hν)) V ≤
        D.scaledMassiveResponse (lt_of_lt_of_le zero_lt_one hν).le hlambda V ∧
      D.scaledMassiveResponse (lt_of_lt_of_le zero_lt_one hν).le hlambda V ≤
        ν * D.massiveResponse (div_pos hlambda (lt_of_lt_of_le zero_lt_one hν)) V := by
  have hν0 : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have hμ : 0 < lambda / ν := div_pos hlambda hν0
  have h := D.dissipativeSkewPair.scaleSymmetric_resolventQuadratic_comparison
    (nu := ν) (lambda := lambda / ν) hν hμ V
  have hmass : ν * (lambda / ν) = lambda := by field_simp
  simp only [hmass] at h
  have hbase : D.massiveResponse hμ V =
      2 * D.dissipativeSkewPair.resolventQuadratic hμ V := by
    rw [D.massiveResponse_eq_two_schurResponse,
      D.dissipativeSkewPair.resolventQuadratic_eq_schurResponse]
  unfold scaledMassiveResponse
  rw [hbase]
  constructor <;> nlinarith [h.1, h.2]

end
end SquareIce.InfiniteVolume.StationaryModel
