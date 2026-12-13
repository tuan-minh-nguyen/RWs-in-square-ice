import SquareIce.InfiniteVolume.Celmass2LocalStatistics
import SquareIce.Analysis.FiniteCell.CellDirichletSobolevL4

/-!
# Explicit `hU4` for the actual tiled finite-cell trial

A scale-free two-dimensional discrete Sobolev estimate, followed by ordinary
zero-boundary Poincare and the constant-datum competitor, controls the literal
joint fourth moment. No independence, Gaussian model, omitted-stream estimate,
`celiso`, or changing-field comparison is used.
-/

open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate
open MeasureTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeTiledTrialU4

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid
open SquareIce.InfiniteVolume StationaryCellTrial
open SquareIce.CellGrid.Rect

noncomputable section

local instance nativeU4OffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Exact fourth-moment formula for an `L⁴` representative, written with the
library's real-power notation. -/
lemma memLp_norm_sq_eq_sqrt_integral_rpow_four {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℂ) (hf : MemLp f 4 μ) :
    ‖hf.toLp f‖ ^ 2 = Real.sqrt (∫ a, ‖f a‖ ^ (4 : ℝ) ∂μ) := by
  have hI : 0 ≤ ∫ a, ‖f a‖ ^ (4 : ℝ) ∂μ :=
    integral_nonneg (fun _ => by positivity)
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [show (4 : ℝ≥0∞).toReal = 4 by norm_num]
  have hR : 0 ≤ (∫ a, ‖f a‖ ^ (4 : ℝ) ∂μ) ^ (4 : ℝ)⁻¹ :=
    Real.rpow_nonneg hI _
  refine (congrArg (fun x : ℝ => x ^ 2) (ENNReal.toReal_ofReal hR)).trans ?_
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hI]
  rw [show ((4 : ℝ)⁻¹ * (2 : ℕ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

/-- The same formula with the ordinary natural fourth power. -/
lemma memLp_norm_sq_eq_sqrt_integral_four {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℂ) (hf : MemLp f 4 μ) :
    ‖hf.toLp f‖ ^ 2 = Real.sqrt (∫ a, ‖f a‖ ^ 4 ∂μ) := by
  rw [memLp_norm_sq_eq_sqrt_integral_rpow_four]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun a => Real.rpow_natCast ‖f a‖ 4)

/-- The literal `L⁴` tiled potential has the square root of its fourth
stationary moment as squared norm. -/
theorem augmentedTiledTrialL4_norm_sq (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ‖augmentedTiledTrialL4 D G U ν hν P‖ ^ 2 =
      Real.sqrt (∫ a, (tiledPotentialValue G U ν hν P a 0) ^ 4 ∂jointLaw D U) := by
  unfold augmentedTiledTrialL4 jointBoundedLp
  rw [memLp_norm_sq_eq_sqrt_integral_four]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun a => by
    dsimp only
    change ‖((tiledPotentialValue G U ν hν P a 0 : ℝ) : ℂ)‖ ^ 4 =
      (tiledPotentialValue G U ν hν P a 0) ^ 4
    rw [Complex.norm_real, Real.norm_eq_abs, ← abs_pow,
      abs_of_nonneg (by positivity)])

/-- The twice-squared covariant field samples the literal fourth vertex moment. -/
lemma cellVertexForm_sq_sq_tiledPotential (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (a : Environment × GridOffset U) :
    ((tiledPotentialJointField G U ν hν P).sq.sq.cellVertexForm a) =
      (area U)⁻¹ * vertexFourth U
        (localPotential U ν hν (fieldCellFaceData G U a 0) P).1 := by
  unfold FiniteRangeJointField.cellVertexForm vertexFourth
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  change vertexWeight U v * ((tiledPotentialValue G U ν hν P a
    (cellVertexPoint U a.2 v)) ^ 2) ^ 2 = _
  rw [tiledPotentialValue_cellVertexPoint]
  ring

/-- Uniform offset conversion for the fourth stationary moment. -/
theorem integral_tiledPotential_four (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, (tiledPotentialValue G U ν hν P a 0) ^ 4 ∂jointLaw D U) =
      ∫ a, (area U)⁻¹ * vertexFourth U
        (localPotential U ν hν (fieldCellFaceData G U a 0) P).1 ∂jointLaw D U := by
  calc
    _ = ∫ a, ((tiledPotentialJointField G U ν hν P).sq.sq.data.toFun a 0)
        ∂jointLaw D U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => by
        change (tiledPotentialValue G U ν hν P a 0) ^ 4 =
          ((tiledPotentialValue G U ν hν P a 0) ^ 2) ^ 2
        ring)
    _ = ∫ a, (tiledPotentialJointField G U ν hν P).sq.sq.cellVertexForm a
        ∂jointLaw D U :=
      (FiniteRangeJointField.integral_cellVertexForm D _).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (cellVertexForm_sq_sq_tiledPotential G U ν hν P)

/-- Fourth stationary moment controlled by the fourth local-gradient moment. -/
theorem integral_tiledPotential_four_le (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, (tiledPotentialValue G U ν hν P a 0) ^ 4 ∂jointLaw D U) ≤
      4 * (U.m : ℝ) ^ 2 * area U *
        ∫ a, ‖dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) P)‖ ^ 4 ∂jointLaw D U := by
  have hgrad2 := integrable_localPotential_gradientEnergy D G U ν hν P
  have hgrad4 : Integrable (fun a : Environment × GridOffset U =>
      ‖dirichletGradient U (localPotential U ν hν
        (fieldCellFaceData G U a 0) P)‖ ^ 4) (jointLaw D U) := by
    exact (fieldOffsetMap G U).integrable_comp (fun Hθ =>
      ‖dirichletGradient U (localPotential U ν hν
        (cellFaceData U Hθ.2 0 Hθ.1) P)‖ ^ 4)
  have hleft : Integrable (fun a : Environment × GridOffset U =>
      (area U)⁻¹ * vertexFourth U
        (localPotential U ν hν (fieldCellFaceData G U a 0) P).1) (jointLaw D U) := by
    apply (tiledPotentialJointField G U ν hν P).sq.sq.integrable_cellVertexForm.congr
    exact ae_of_all _ (cellVertexForm_sq_sq_tiledPotential G U ν hν P)
  rw [integral_tiledPotential_four, ← integral_const_mul]
  apply integral_mono hleft (hgrad4.const_mul _)
  intro a
  have h := vertexFourth_le_width_sq_area_sq_gradient_four U
    (localPotential U ν hν (fieldCellFaceData G U a 0) P)
  have ha := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (area_pos U).le)
  calc
    (area U)⁻¹ * vertexFourth U (localPotential U ν hν
        (fieldCellFaceData G U a 0) P).1 ≤
      (area U)⁻¹ * (4 * (U.m : ℝ) ^ 2 * (area U) ^ 2 *
        ‖dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) P)‖ ^ 4) := ha
    _ = 4 * (U.m : ℝ) ^ 2 * area U *
        ‖dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) P)‖ ^ 4 := by
      field_simp [ne_of_gt (area_pos U)]

/-- The corrector gradient is exactly the existing `celmassG`. -/
lemma dirichletGradient_localPotential_eq_celmassG (U : Rect)
    (g : Face U → ℝ) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    dirichletGradient U (localPotential U ν hν g P) = celmassG U g ν hν P := by
  have h := gradient_localPotential U ν hν g P
  change WithLp.fst (celmassX U g ν hν P) =
    datumConstant U (WithLp.fst P) + dirichletGradient U (localPotential U ν hν g P) at h
  change dirichletGradient U (localPotential U ν hν g P) =
    WithLp.fst (celmassX U g ν hν P) - datumConstant U (WithLp.fst P)
  rw [h]
  abel

/-- A uniform bound at the origin of every translate of a finite-range field. -/
noncomputable def finiteRangeFaceAmplitude (G : FiniteRangeFaceField) : ℝ :=
  Classical.choose (G.data.bound_comp (fun H : Lattice → ℝ => H 0))

lemma abs_finiteRangeFaceAmplitude_apply (G : FiniteRangeFaceField)
    (ω : Environment) (x : Lattice) :
    |G.data.toFun ω x| ≤ finiteRangeFaceAmplitude G := by
  have h := Classical.choose_spec (G.data.bound_comp (fun H : Lattice → ℝ => H 0))
    (translate x ω)
  rw [G.covariant x ω 0] at h
  unfold finiteRangeFaceAmplitude
  simpa only [Real.norm_eq_abs, zero_add] using h

lemma abs_fieldCellFaceData_le_amplitude (G : FiniteRangeFaceField) (U : Rect)
    (a : Environment × GridOffset U) (f : Face U) :
    |fieldCellFaceData G U a 0 f| ≤ finiteRangeFaceAmplitude G := by
  exact abs_finiteRangeFaceAmplitude_apply G a.1 _

/-- Deterministic fourth cell-gradient bound on the actual joint samples. -/
theorem localGradient_four_le (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 1 ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (a : Environment × GridOffset U) :
    ‖dirichletGradient U (localPotential U ν hν
      (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 4 ≤
      4 * (correctorGradientConstant ν (finiteRangeFaceAmplitude G)) ^ 2 * s ^ 4 := by
  rw [dirichletGradient_localPotential_eq_celmassG]
  exact celmassG_norm_four_le_four_const_sq_s_four U _
    (abs_fieldCellFaceData_le_amplitude G U a) ν hν hs p hp

/-- The actual joint fourth-gradient moment is bounded explicitly by `s⁴`. -/
theorem integral_localGradient_four_le (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    {s : ℝ} (hs : 1 ≤ s) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    (∫ a, ‖dirichletGradient U (localPotential U ν hν
      (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 4 ∂jointLaw D U) ≤
      4 * (correctorGradientConstant ν (finiteRangeFaceAmplitude G)) ^ 2 * s ^ 4 := by
  have hgrad2 := integrable_localPotential_gradientEnergy D G U ν hν
    (FiniteCell.pair p (s • p))
  have hgrad4 : Integrable (fun a : Environment × GridOffset U =>
      ‖dirichletGradient U (localPotential U ν hν
        (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 4) (jointLaw D U) := by
    exact (fieldOffsetMap G U).integrable_comp (fun Hθ =>
      ‖dirichletGradient U (localPotential U ν hν
        (cellFaceData U Hθ.2 0 Hθ.1) (FiniteCell.pair p (s • p)))‖ ^ 4)
  calc
    _ ≤ ∫ _a : Environment × GridOffset U,
        4 * (correctorGradientConstant ν (finiteRangeFaceAmplitude G)) ^ 2 * s ^ 4
        ∂jointLaw D U := by
      apply integral_mono hgrad4 (integrable_const _)
      exact localGradient_four_le G U ν hν hs p hp
    _ = _ := by simp


/-- Explicit scale bound for the literal joint `L⁴` tiled trial. -/
theorem augmentedTiledTrialL4_norm_sq_le (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    {s : ℝ} (hs : 1 ≤ s) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    ‖augmentedTiledTrialL4 D G U ν hν (FiniteCell.pair p (s • p))‖ ^ 2 ≤
      4 * (U.m : ℝ) * Real.sqrt (area U) *
        correctorGradientConstant ν (finiteRangeFaceAmplitude G) * s ^ 2 := by
  let C := correctorGradientConstant ν (finiteRangeFaceAmplitude G)
  let E := ∫ a, (tiledPotentialValue G U ν hν
    (FiniteCell.pair p (s • p)) a 0) ^ 4 ∂jointLaw D U
  let R := 4 * (U.m : ℝ) * Real.sqrt (area U) * C * s ^ 2
  have hfirst := integral_tiledPotential_four_le D G U ν hν (FiniteCell.pair p (s • p))
  have hsecond := integral_localGradient_four_le D G U ν hν hs p hp
  have hcoef : 0 ≤ 4 * (U.m : ℝ) ^ 2 * area U :=
    mul_nonneg (by positivity) (area_pos U).le
  have hE : E ≤ 4 * (U.m : ℝ) ^ 2 * area U * (4 * C ^ 2 * s ^ 4) := by
    exact hfirst.trans (mul_le_mul_of_nonneg_left hsecond hcoef)
  have hC : 0 ≤ C := correctorGradientConstant_nonneg _ _
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR2 : R ^ 2 = 4 * (U.m : ℝ) ^ 2 * area U * (4 * C ^ 2 * s ^ 4) := by
    dsimp [R]
    calc
      (4 * (U.m : ℝ) * Real.sqrt (area U) * C * s ^ 2) ^ 2 =
          16 * (U.m : ℝ) ^ 2 * (Real.sqrt (area U)) ^ 2 * C ^ 2 * s ^ 4 := by ring
      _ = 16 * (U.m : ℝ) ^ 2 * area U * C ^ 2 * s ^ 4 := by
        rw [Real.sq_sqrt (area_pos U).le]
      _ = 4 * (U.m : ℝ) ^ 2 * area U * (4 * C ^ 2 * s ^ 4) := by ring
  change ‖augmentedTiledTrialL4 D G U ν hν (FiniteCell.pair p (s • p))‖ ^ 2 ≤ R
  rw [augmentedTiledTrialL4_norm_sq]
  apply Real.sqrt_le_iff.mpr
  exact ⟨hR, hE.trans_eq hR2.symm⟩

/-- **The existing `hU4` premise, proved for square cells.** The only geometric
choice is equality of the two side lengths. -/
theorem augmentedTiledTrialL4_hU4_of_square (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ s)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    ‖augmentedTiledTrialL4 D G U ν hν (FiniteCell.pair p (s • p))‖ ^ 2 /
      (r ^ 2 * s ^ 2) ≤
      4 * correctorGradientConstant ν (finiteRangeFaceAmplitude G) := by
  have h := augmentedTiledTrialL4_norm_sq_le D G U ν hν hs p hp
  have harea : area U = r ^ 2 := by
    unfold area
    rw [hsquare, hmr]
    ring
  have hsqrt : Real.sqrt (area U) = r := by
    rw [harea, Real.sqrt_sq hr.le]
  rw [hmr, hsqrt] at h
  apply (div_le_iff₀ (by positivity : 0 < r ^ 2 * s ^ 2)).mpr
  calc
    _ ≤ 4 * r * r * correctorGradientConstant ν (finiteRangeFaceAmplitude G) * s ^ 2 := h
    _ = (4 * correctorGradientConstant ν (finiteRangeFaceAmplitude G)) *
        (r ^ 2 * s ^ 2) := by ring

/-- Real-client common-scale response comparison with the native `hU4`
supplied. `hN4`, `hN2`, and changing-field `celiso` remain exactly as premises. -/
theorem abs_scaledMassiveResponse_sub_celiso_le_celmass2_commonScale_nativeU4
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s) (hs : 1 ≤ s)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (p : EuclideanSpace ℝ (Fin 2))
    (hp : ‖p‖ ^ 2 = 1) {lambda r B4 C2 : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hscale : lambda * r ^ 2 * s ^ 2 = 1)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (hB4 : 0 ≤ B4) (hC2 : 0 ≤ C2)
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
      (1 + 2 * (2 * ν⁻¹) +
        (4 * (2 * ν⁻¹) + 8 +
          (4 * correctorGradientConstant ν (finiteRangeFaceAmplitude G)) * B4 + C2) +
        2 * Real.sqrt (((2 + ν) * (2 * ν⁻¹)) *
          (4 * (2 * ν⁻¹) + 8 +
            (4 * correctorGradientConstant ν (finiteRangeFaceAmplitude G)) * B4 + C2))) *
        (s * Real.sqrt d + 1) := by
  have hU4 := augmentedTiledTrialL4_hU4_of_square
    D G U ν hν hr hs hmr hsquare p hp
  exact Celmass2LocalStatistics.abs_scaledMassiveResponse_sub_celiso_le_celmass2_commonScale_localStatistics
    D G U ν hν hνs hs hd hd1 p hp hlambda hr hscale hmr
    (mul_nonneg (by norm_num) (correctorGradientConstant_nonneg _ _))
    hB4 hC2 hU4 hN4 hN2 hceliso

end

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeTiledTrialU4
