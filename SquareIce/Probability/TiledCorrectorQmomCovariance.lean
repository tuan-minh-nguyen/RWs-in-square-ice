import SquareIce.InfiniteVolume.TiledResidualAreaUniform
import Mathlib.Probability.Moments.Covariance

/-!
# Covariance of the actual tiled residual current

This module supplies a statistical estimate for the two coordinates of the
physical residual `Z = F - R_U`. It keeps the means and the off-diagonal
covariance explicitly rather than asserting isotropy. Real `L²`
Cauchy--Schwarz identifies the covariance determinant bound, and the existing
area-uniform `celiso` estimate controls both diagonal variances.

The conclusion is a fixed finite-cell second-moment estimate. It is not a
fourth-moment bound, a Moser estimate, or a proof of `thm:main` or `qip`.
-/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory ProbabilityTheory InnerProductSpace

namespace SquareIce

/-- Centered real `L²` Cauchy--Schwarz in covariance form. -/
theorem covariance_sq_le_variance_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
  let Xc : Ω → ℝ := fun a => X a - ∫ b, X b ∂μ
  let Yc : Ω → ℝ := fun a => Y a - ∫ b, Y b ∂μ
  have hXc : MemLp Xc 2 μ := hX.sub (memLp_const _)
  have hYc : MemLp Yc 2 μ := hY.sub (memLp_const _)
  let x : Lp ℝ 2 μ := hXc.toLp Xc
  let y : Lp ℝ 2 μ := hYc.toLp Yc
  have hx : x =ᵐ[μ] Xc := hXc.coeFn_toLp
  have hy : y =ᵐ[μ] Yc := hYc.coeFn_toLp
  have hinner : inner ℝ x y = cov[X, Y; μ] := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx, hy] with a hxa hya
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [hxa, hya]
    simp only [Xc, Yc]
    ring
  have hnorm (Z : Ω → ℝ) (Zc : Ω → ℝ) (z : Lp ℝ 2 μ)
      (hZmem : MemLp Z 2 μ) (hZc : Zc = fun a => Z a - ∫ b, Z b ∂μ)
      (hz : z =ᵐ[μ] Zc) : ‖z‖ ^ 2 = Var[Z; μ] := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def,
      variance_eq_integral hZmem.aemeasurable]
    apply integral_congr_ae
    filter_upwards [hz] with a hza
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [hza, hZc]
    ring
  have hxnorm : ‖x‖ ^ 2 = Var[X; μ] :=
    hnorm X Xc x hX (by rfl) hx
  have hynorm : ‖y‖ ^ 2 = Var[Y; μ] :=
    hnorm Y Yc y hY (by rfl) hy
  have hc := abs_real_inner_le_norm x y
  rw [hinner] at hc
  have hsq : cov[X, Y; μ] ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    have hsquare : |cov[X, Y; μ]| ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hc
    simpa only [sq_abs] using hsquare
  rw [mul_pow, hxnorm, hynorm] at hsq
  exact hsq

end SquareIce

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance qmomCovarianceOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The centered covariance of the two physical residual coordinates in the
same cell and under the original joint environment/offset law. -/
noncomputable def tiledResidualCovariance (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i j : Axis) (x : Lattice) : ℝ :=
  cov[fun a => tiledResidualZValue G U ν hν P i a x,
    fun a => tiledResidualZValue G U ν hν P j a x; jointLaw D U]

/-- Finite-range residual observables have all moments, in particular `L²`. -/
lemma memLp_tiledResidualZValue (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (x : Lattice) :
    MemLp (fun a => tiledResidualZValue G U ν hν P i a x) 2 (jointLaw D U) := by
  simpa only [tiledResidualZJointField_toFun] using
    (tiledResidualZJointField G U ν hν P i).data.memLp_comp
      (μ := jointLaw D U) 2 (fun H => H x)

/-- Every directional covariance is controlled by the product of the two
actual residual variances. -/
theorem tiledResidualCovariance_sq_le_variance_mul (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i j : Axis) (x : Lattice) :
    tiledResidualCovariance D G U ν hν P i j x ^ 2 ≤
      Var[fun a => tiledResidualZValue G U ν hν P i a x; jointLaw D U] *
        Var[fun a => tiledResidualZValue G U ν hν P j a x; jointLaw D U] := by
  exact covariance_sq_le_variance_mul
    (memLp_tiledResidualZValue D G U ν hν P i x)
    (memLp_tiledResidualZValue D G U ν hν P j x)

/-- **Actual residual cross-covariance from `celiso`.** The bound retains the
means and does not set the mixed coordinate covariance to zero. -/
theorem tiledResidualCovariance_sq_le_of_celiso_areaUniform
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (x : Lattice)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    tiledResidualCovariance D G U ν hν (FiniteCell.pair p (s • p)) 0 1 x ^ 2 ≤
      ((s * d / 2) / ν) ^ 2 := by
  let X : Environment × GridOffset U → ℝ := fun a =>
    tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p)) 0 a x
  let Y : Environment × GridOffset U → ℝ := fun a =>
    tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p)) 1 a x
  have hX : MemLp X 2 (jointLaw D U) :=
    memLp_tiledResidualZValue D G U ν hν (FiniteCell.pair p (s • p)) 0 x
  have hY : MemLp Y 2 (jointLaw D U) :=
    memLp_tiledResidualZValue D G U ν hν (FiniteCell.pair p (s • p)) 1 x
  have hm0 : ν * ∫ a, X a ^ 2 ∂jointLaw D U ≤ s * d / 2 :=
    integral_residualZ_zero_sq_le_of_celiso_areaUniform
      D G U ν hν p hp x hceliso
  have hm1 : ν * ∫ a, Y a ^ 2 ∂jointLaw D U ≤ s * d / 2 :=
    integral_residualZ_one_sq_le_of_celiso_areaUniform
      D G U ν hν p hp x hceliso
  have hv0 : Var[X; jointLaw D U] ≤ (s * d / 2) / ν := by
    apply le_trans (variance_le_expectation_sq hX.aestronglyMeasurable)
    apply (le_div_iff₀ hν).2
    calc
      (∫ a, (X ^ 2) a ∂jointLaw D U) * ν =
          ν * ∫ a, X a ^ 2 ∂jointLaw D U := by simp only [Pi.pow_apply]; ring
      _ ≤ s * d / 2 := hm0
  have hv1 : Var[Y; jointLaw D U] ≤ (s * d / 2) / ν := by
    apply le_trans (variance_le_expectation_sq hY.aestronglyMeasurable)
    apply (le_div_iff₀ hν).2
    calc
      (∫ a, (Y ^ 2) a ∂jointLaw D U) * ν =
          ν * ∫ a, Y a ^ 2 ∂jointLaw D U := by simp only [Pi.pow_apply]; ring
      _ ≤ s * d / 2 := hm1
  have hB : 0 ≤ (s * d / 2) / ν := (variance_nonneg X _).trans hv0
  have hc : cov[X, Y; jointLaw D U] ^ 2 ≤ Var[X; jointLaw D U] * Var[Y; jointLaw D U] :=
    covariance_sq_le_variance_mul hX hY
  calc
    tiledResidualCovariance D G U ν hν (FiniteCell.pair p (s • p)) 0 1 x ^ 2 =
        cov[X, Y; jointLaw D U] ^ 2 := rfl
    _ ≤ Var[X; jointLaw D U] * Var[Y; jointLaw D U] := hc
    _ ≤ ((s * d / 2) / ν) * ((s * d / 2) / ν) :=
      mul_le_mul hv0 hv1 (variance_nonneg Y _) hB
    _ = ((s * d / 2) / ν) ^ 2 := by ring

/-- Absolute form of the off-diagonal estimate, useful when a signed current
error is inserted into a bracket calculation. -/
theorem abs_tiledResidualCovariance_le_of_celiso_areaUniform
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (x : Lattice)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    |tiledResidualCovariance D G U ν hν (FiniteCell.pair p (s • p)) 0 1 x| ≤
      (s * d / 2) / ν := by
  let X : Environment × GridOffset U → ℝ := fun a =>
    tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p)) 0 a x
  have hX : MemLp X 2 (jointLaw D U) :=
    memLp_tiledResidualZValue D G U ν hν (FiniteCell.pair p (s • p)) 0 x
  have hv0 : Var[X; jointLaw D U] ≤ (s * d / 2) / ν := by
    apply le_trans (variance_le_expectation_sq hX.aestronglyMeasurable)
    apply (le_div_iff₀ hν).2
    have hm0 := integral_residualZ_zero_sq_le_of_celiso_areaUniform
      D G U ν hν p hp x hceliso
    calc
      (∫ a, (X ^ 2) a ∂jointLaw D U) * ν =
          ν * ∫ a, X a ^ 2 ∂jointLaw D U := by simp only [Pi.pow_apply]; ring
      _ ≤ s * d / 2 := hm0
  have hB : 0 ≤ (s * d / 2) / ν := (variance_nonneg X _).trans hv0
  have hsq := tiledResidualCovariance_sq_le_of_celiso_areaUniform
    D G U ν hν p hp x hceliso
  apply (sq_le_sq₀ (abs_nonneg _) hB).mp
  simpa only [sq_abs] using hsq

end

end SquareIce.InfiniteVolume.StationaryCellTrial

#print axioms SquareIce.covariance_sq_le_variance_mul
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.tiledResidualCovariance
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.memLp_tiledResidualZValue
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.tiledResidualCovariance_sq_le_variance_mul
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.tiledResidualCovariance_sq_le_of_celiso_areaUniform
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.abs_tiledResidualCovariance_le_of_celiso_areaUniform
