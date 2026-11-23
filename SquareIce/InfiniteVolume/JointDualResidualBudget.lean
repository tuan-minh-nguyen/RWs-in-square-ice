import SquareIce.InfiniteVolume.JointActualResidualHdecomp
import SquareIce.InfiniteVolume.JointDualResponseComparison
import SquareIce.InfiniteVolume.ActualOmittedStream

/-!
# Joint dual residual budget

The unprojected environment/offset trial has mass, physical residual-current,
and full-minus-cutoff terms. This module gives their inverse-`H` budget on the
actual joint Hilbert space. The omitted stream uses the literal three
remainder coefficients in `L⁴`, and its datum forcing retains the two `L²`
axes. No offset marginal or moment bound is introduced.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

local instance jointBudgetOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

local instance jointBudgetFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) :=
  ⟨by norm_num⟩
local instance jointBudgetFactOneLeInfty : Fact (1 ≤ (∞ : ℝ≥0∞)) :=
  ⟨by simp⟩
local instance jointBudgetHolderFourFourTwo : ENNReal.HolderTriple 4 4 2 := by
  have h : NNReal.HolderTriple 4 4 2 := by
    rw [NNReal.holderTriple_iff]
    norm_num
  exact h.coe_ennreal (by norm_num)

/-- The environment-only face observable, lifted isometrically to joint `Lᵖ`. -/
noncomputable def jointFaceLift (D : StationaryModel) (U : Rect)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (χ : StreamBoundedFace D) :
    Lp ℂ p (jointLaw D U) :=
  Auxiliary.arrowOnlyL D (offsetLaw U) p (χ.toLp p)

lemma coeFn_jointFaceLift (D : StationaryModel) (U : Rect)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (χ : StreamBoundedFace D) :
    jointFaceLift D U p χ =ᵐ[jointLaw D U] fun a => χ.complex a.1 := by
  filter_upwards [Auxiliary.coeFn_arrowOnly D (offsetLaw U) p (χ.toLp p),
    (Auxiliary.measurePreserving_fst D (offsetLaw U)).quasiMeasurePreserving.ae
      (χ.coeFn_toLp p)] with a hlift hface
  change (Auxiliary.arrowOnlyL D (offsetLaw U) p (χ.toLp p)) a = _
  rw [hlift, hface]

@[simp] lemma norm_jointFaceLift (D : StationaryModel) (U : Rect)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (χ : StreamBoundedFace D) :
    ‖jointFaceLift D U p χ‖ = ‖χ.toLp p‖ :=
  Auxiliary.norm_arrowOnly D (offsetLaw U) p (χ.toLp p)

/-- The bounded multiplier in `JointActualResidualHdecomp` is the same lift. -/
theorem jointFaceMultiplier_eq_lift (D : StationaryModel) (U : Rect)
    (χ : StreamBoundedFace D) :
    jointFaceMultiplier D U χ = jointFaceLift D U ∞ χ := by
  apply Lp.ext
  filter_upwards [coeFn_jointBoundedLp D U ∞
      (χ.measurable_complex.comp measurable_fst) χ.bound
      (fun a => χ.norm_complex_le a.1),
    coeFn_jointFaceLift D U ∞ χ] with a hmul hlift
  change (jointBoundedLp D U ∞ (χ.measurable_complex.comp measurable_fst)
    χ.bound (fun a => χ.norm_complex_le a.1)) a = _
  rw [hmul, hlift]
  rfl

lemma inner_jointFaceMultiplier_left (D : StationaryModel) (U : Rect)
    (χ : StreamBoundedFace D) (v w : Lp ℂ 2 (jointLaw D U)) :
    ⟪jointMulL D U (jointFaceMultiplier D U χ) v, w⟫_ℂ =
      ⟪v, jointMulL D U (jointFaceMultiplier D U χ) w⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_jointFaceMultiplier_mul D U χ v,
    coeFn_jointFaceMultiplier_mul D U χ w] with a hv hw
  simp only [RCLike.inner_apply, hv, hw, StreamBoundedFace.complex,
    map_mul, Complex.conj_ofReal]
  ring

theorem jointFaceMultiplier_selfAdjoint (D : StationaryModel) (U : Rect)
    (χ : StreamBoundedFace D) :
    IsSelfAdjoint (jointMulL D U (jointFaceMultiplier D U χ)) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [(jointMulL D U (jointFaceMultiplier D U χ)).adjoint_inner_right]
  exact inner_jointFaceMultiplier_left D U χ w v

/-- Product of two joint `L⁴` observables in joint `L²`. -/
noncomputable def jointStreamProductFour (D : StationaryModel) (U : Rect)
    (a b : Lp ℂ 4 (jointLaw D U)) : Lp ℂ 2 (jointLaw D U) :=
  (ContinuousLinearMap.mul ℂ ℂ).holder 2 a b

lemma coeFn_jointStreamProductFour (D : StationaryModel) (U : Rect)
    (a b : Lp ℂ 4 (jointLaw D U)) :
    jointStreamProductFour D U a b =ᵐ[jointLaw D U] fun x => a x * b x :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder a b

lemma joint_norm_continuousMultiplication_le_one :
    ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
  intro y
  change ‖x * y‖ ≤ ‖x‖ * ‖y‖
  exact (norm_mul x y).le

lemma norm_jointStreamProductFour_le (D : StationaryModel) (U : Rect)
    (a b : Lp ℂ 4 (jointLaw D U)) :
    ‖jointStreamProductFour D U a b‖ ≤ ‖a‖ * ‖b‖ := by
  calc
    _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖a‖ * ‖b‖ :=
      (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le a b
    _ ≤ 1 * ‖a‖ * ‖b‖ := by
      gcongr
      exact joint_norm_continuousMultiplication_le_one
    _ = ‖a‖ * ‖b‖ := by ring

lemma jointFourToTwo_mulFace (D : StationaryModel) (U : Rect)
    (χ : StreamBoundedFace D) (u : Lp ℂ 4 (jointLaw D U)) :
    jointMulL D U (jointFaceMultiplier D U χ) (jointFourToTwo D U u) =
      jointStreamProductFour D U (jointFaceLift D U 4 χ) u := by
  apply Lp.ext
  filter_upwards [coeFn_jointFaceMultiplier_mul D U χ (jointFourToTwo D U u),
    coeFn_jointFourToTwo D U u, coeFn_jointStreamProductFour D U
      (jointFaceLift D U 4 χ) u, coeFn_jointFaceLift D U 4 χ]
    with a hmul hu hprod hface
  rw [hmul, hu, hprod, hface]

/-- A lifted bounded coefficient followed by joint translation. -/
noncomputable def jointStreamCoefficientOperator (D : StationaryModel)
    (U : Rect) (χ : StreamBoundedFace D) (z : Lattice) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  (jointMulL D U (jointFaceMultiplier D U χ)).comp (jointTranslateL D U z)

lemma coeFn_jointStreamCoefficientOperator (D : StationaryModel) (U : Rect)
    (χ : StreamBoundedFace D) (z : Lattice) (v : Lp ℂ 2 (jointLaw D U)) :
    jointStreamCoefficientOperator D U χ z v =ᵐ[jointLaw D U] fun a =>
      χ.complex a.1 * v (jointTranslate U z a) := by
  filter_upwards [coeFn_jointFaceMultiplier_mul D U χ (jointTranslateL D U z v),
    coeFn_jointTranslateL D U z v] with a hmul htrans
  change jointMulL D U (jointFaceMultiplier D U χ) (jointTranslateL D U z v) a = _
  rw [hmul, htrans]

/-- One coefficient summand, with its exact environment `L⁴` moment. -/
lemma abs_re_inner_jointStreamCoefficientOperator_le (D : StationaryModel)
    (U : Rect) (χ : StreamBoundedFace D) (z : Lattice)
    (u : Lp ℂ 4 (jointLaw D U)) (v : Lp ℂ 2 (jointLaw D U)) :
    |re ⟪jointFourToTwo D U u, jointStreamCoefficientOperator D U χ z v⟫_ℂ| ≤
      ‖χ.toLp 4‖ * ‖u‖ * ‖v‖ := by
  have hself := inner_jointFaceMultiplier_left D U χ
    (jointFourToTwo D U u) (jointTranslateL D U z v)
  have heq : ⟪jointFourToTwo D U u, jointStreamCoefficientOperator D U χ z v⟫_ℂ =
      ⟪jointStreamProductFour D U (jointFaceLift D U 4 χ) u,
        jointTranslateL D U z v⟫_ℂ := by
    simp only [jointStreamCoefficientOperator, ContinuousLinearMap.comp_apply]
    rw [← hself, jointFourToTwo_mulFace]
  rw [heq]
  calc
    _ ≤ ‖⟪jointStreamProductFour D U (jointFaceLift D U 4 χ) u,
        jointTranslateL D U z v⟫_ℂ‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖jointStreamProductFour D U (jointFaceLift D U 4 χ) u‖ *
        ‖jointTranslateL D U z v‖ := norm_inner_le_norm _ _
    _ ≤ (‖jointFaceLift D U 4 χ‖ * ‖u‖) * ‖v‖ := by
      rw [norm_jointTranslateL]
      gcongr
      exact norm_jointStreamProductFour_le D U _ _
    _ = ‖χ.toLp 4‖ * ‖u‖ * ‖v‖ := by rw [norm_jointFaceLift]

/-- The full-minus-cutoff operator on the actual joint space. -/
noncomputable def jointOmittedStreamOperator (D : StationaryModel) (U : Rect)
    (ψ : StreamBoundedFace D) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  jointFullStream D U - jointStreamOperator D U ψ

/-- Its realization exactly by the three omitted increment coefficients. -/
noncomputable def jointOmittedStreamIncrementRealization (D : StationaryModel)
    (U : Rect) (ψ : StreamBoundedFace D) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  ((jointStreamCoefficientOperator D U (omittedNegYFace D ψ) (-step 1)).comp
      (jointStreamDplus D U)) -
    ((jointStreamCoefficientOperator D U (omittedNegXFace D ψ) (-step 0)).comp
      (jointStreamDplus D U)) -
    ((jointStreamCoefficientOperator D U (omittedNegDiagonalFace D ψ)
      (-(step 0 + step 1))).comp (jointStreamDminus D U))

lemma coeFn_jointOmittedStreamIncrementRealization (D : StationaryModel)
    (U : Rect) (ψ : StreamBoundedFace D) (v : Lp ℂ 2 (jointLaw D U)) :
    jointOmittedStreamIncrementRealization D U ψ v =ᵐ[jointLaw D U] fun a =>
      (omittedNegYFace D ψ).complex a.1 *
          (v (jointTranslate U (step 0) a) - v (jointTranslate U (-step 1) a)) -
        (omittedNegXFace D ψ).complex a.1 *
          (v (jointTranslate U (step 1) a) - v (jointTranslate U (-step 0) a)) -
        (omittedNegDiagonalFace D ψ).complex a.1 *
          (v (jointTranslate U (-step 0) a) - v (jointTranslate U (-step 1) a)) := by
  let A := jointStreamCoefficientOperator D U (omittedNegYFace D ψ) (-step 1)
      (jointStreamDplus D U v)
  let B := jointStreamCoefficientOperator D U (omittedNegXFace D ψ) (-step 0)
      (jointStreamDplus D U v)
  let C := jointStreamCoefficientOperator D U (omittedNegDiagonalFace D ψ)
      (-(step 0 + step 1)) (jointStreamDminus D U v)
  filter_upwards [Lp.coeFn_sub (A - B) C, Lp.coeFn_sub A B,
    coeFn_jointStreamCoefficientOperator D U (omittedNegYFace D ψ) (-step 1)
      (jointStreamDplus D U v),
    coeFn_jointStreamCoefficientOperator D U (omittedNegXFace D ψ) (-step 0)
      (jointStreamDplus D U v),
    coeFn_jointStreamCoefficientOperator D U (omittedNegDiagonalFace D ψ)
      (-(step 0 + step 1)) (jointStreamDminus D U v),
    (measurePreserving_jointTranslate D U (-step 1)).quasiMeasurePreserving.ae
      (coeFn_jointStreamDplus D U v),
    (measurePreserving_jointTranslate D U (-step 0)).quasiMeasurePreserving.ae
      (coeFn_jointStreamDplus D U v),
    (measurePreserving_jointTranslate D U (-(step 0 + step 1))).quasiMeasurePreserving.ae
      (coeFn_jointStreamDminus D U v)]
    with a hout hsub hA hB hC hdp1 hdp0 hdm
  change (A - B - C) a = _
  rw [hout]
  simp only [Pi.sub_apply]
  rw [hsub]
  simp only [Pi.sub_apply]
  change A a - B a - C a = _
  rw [hA, hB, hC, hdp1, hdp0, hdm]
  simp only [← jointTranslate_add]
  have hz1 : step 0 + step 1 + -step 1 = step 0 := by abel
  have hz0 : step 0 + step 1 + -step 0 = step 1 := by abel
  have hzm1 : step 1 + -(step 0 + step 1) = -step 0 := by abel
  have hzm0 : step 0 + -(step 0 + step 1) = -step 1 := by abel
  rw [hz1, hz0, hzm1, hzm0]

/-- Full-minus-cutoff is the strong stream of its three genuine increments. -/
theorem jointOmittedStreamOperator_eq_incrementRealization
    (D : StationaryModel) (U : Rect) (ψ : StreamBoundedFace D) :
    jointOmittedStreamOperator D U ψ =
      jointOmittedStreamIncrementRealization D U ψ := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (jointFullStream D U v) (jointStreamOperator D U ψ v),
    coeFn_jointFullStream_eq_rawDiagonalStreamC D U v,
    coeFn_jointStreamOperator D U ψ v,
    coeFn_jointOmittedStreamIncrementRealization D U ψ v]
    with a hsub hfull hcutoff hinc
  change (jointFullStream D U v - jointStreamOperator D U ψ v) a = _
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hfull, hcutoff, hinc]
  have hY := fullHeightNegYFace_eq_height D a.1
  have hX := fullHeightNegXFace_eq_height D a.1
  have hD := fullHeightNegDiagonalFace_eq_height D a.1
  simp only [omittedNegYFace, omittedNegXFace, omittedNegDiagonalFace,
    streamFaceSub_complex, hY, hX, hD, StreamBoundedFace.complex_increment]
  unfold rawDiagonalStreamC StreamBoundedFace.complex
  push_cast
  simp only [normalizedHeight_zero, Int.cast_zero, translate_zero]
  have hdiag : -(step 0 + step 1) = -step 0 - step 1 := by abel
  rw [hdiag]
  ring

lemma jointFullStream_skewAdjoint (D : StationaryModel) (U : Rect) :
    (jointFullStream D U)† = -jointFullStream D U := by
  unfold jointFullStream
  rw [map_smulₛₗ, skewAdjoint_jointSkewPart]
  change (starRingEnd ℂ) (-(2 : ℂ)) • (-jointSkewPart D U) =
    -(-(2 : ℂ) • jointSkewPart D U)
  rw [map_neg, Complex.conj_ofNat]
  module

lemma jointStreamOperator_skewAdjoint (D : StationaryModel) (U : Rect)
    (ψ : StreamBoundedFace D) :
    (jointStreamOperator D U ψ)† = -jointStreamOperator D U ψ := by
  have hM := jointFaceMultiplier_selfAdjoint D U ψ
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at hM
  simp only [jointStreamOperator, map_sub,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hM,
    ContinuousLinearMap.comp_assoc]
  abel

lemma jointOmittedStreamOperator_skewAdjoint (D : StationaryModel) (U : Rect)
    (ψ : StreamBoundedFace D) :
    (jointOmittedStreamOperator D U ψ)† = -jointOmittedStreamOperator D U ψ := by
  rw [jointOmittedStreamOperator, map_sub, jointFullStream_skewAdjoint,
    jointStreamOperator_skewAdjoint]
  abel

lemma jointOmittedStreamOperator_skew_inner (D : StationaryModel) (U : Rect)
    (ψ : StreamBoundedFace D) (g u : Lp ℂ 2 (jointLaw D U)) :
    ⟪g, jointOmittedStreamOperator D U ψ u⟫_ℂ =
      -⟪jointOmittedStreamOperator D U ψ g, u⟫_ℂ := by
  rw [← (jointOmittedStreamOperator D U ψ).adjoint_inner_left,
    jointOmittedStreamOperator_skewAdjoint]
  simp

/-- Exact three-summand weak estimate for the joint omitted stream. -/
theorem abs_re_inner_jointOmittedStream_le_raw (D : StationaryModel)
    (U : Rect) (ψ : StreamBoundedFace D) (u : Lp ℂ 4 (jointLaw D U))
    (g : Lp ℂ 2 (jointLaw D U)) :
    |re ⟪g, jointOmittedStreamOperator D U ψ (jointFourToTwo D U u)⟫_ℂ| ≤
      ‖(omittedNegYFace D ψ).toLp 4‖ * ‖u‖ * ‖jointStreamDplus D U g‖ +
      ‖(omittedNegXFace D ψ).toLp 4‖ * ‖u‖ * ‖jointStreamDplus D U g‖ +
      ‖(omittedNegDiagonalFace D ψ).toLp 4‖ * ‖u‖ * ‖jointStreamDminus D U g‖ := by
  have hskew := jointOmittedStreamOperator_skew_inner D U ψ g (jointFourToTwo D U u)
  have hsymm : re ⟪jointFourToTwo D U u, jointOmittedStreamOperator D U ψ g⟫_ℂ =
      re ⟪jointOmittedStreamOperator D U ψ g, jointFourToTwo D U u⟫_ℂ :=
    inner_re_symm _ _
  rw [hskew, map_neg, abs_neg, ← hsymm,
    jointOmittedStreamOperator_eq_incrementRealization]
  have h1 := abs_re_inner_jointStreamCoefficientOperator_le D U
    (omittedNegYFace D ψ) (-step 1) u (jointStreamDplus D U g)
  have h2 := abs_re_inner_jointStreamCoefficientOperator_le D U
    (omittedNegXFace D ψ) (-step 0) u (jointStreamDplus D U g)
  have h3 := abs_re_inner_jointStreamCoefficientOperator_le D U
    (omittedNegDiagonalFace D ψ) (-(step 0 + step 1)) u (jointStreamDminus D U g)
  simp only [jointOmittedStreamIncrementRealization, sub_apply,
    ContinuousLinearMap.comp_apply, inner_sub_right, map_sub]
  have htri (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [← Real.norm_eq_abs] using norm_sub_le x y
  calc
    _ ≤ |re ⟪jointFourToTwo D U u,
          jointStreamCoefficientOperator D U (omittedNegYFace D ψ) (-step 1)
            (jointStreamDplus D U g)⟫_ℂ -
        re ⟪jointFourToTwo D U u,
          jointStreamCoefficientOperator D U (omittedNegXFace D ψ) (-step 0)
            (jointStreamDplus D U g)⟫_ℂ| +
        |re ⟪jointFourToTwo D U u,
          jointStreamCoefficientOperator D U (omittedNegDiagonalFace D ψ)
            (-(step 0 + step 1)) (jointStreamDminus D U g)⟫_ℂ| := htri _ _
    _ ≤ (|re ⟪jointFourToTwo D U u,
          jointStreamCoefficientOperator D U (omittedNegYFace D ψ) (-step 1)
            (jointStreamDplus D U g)⟫_ℂ| +
        |re ⟪jointFourToTwo D U u,
          jointStreamCoefficientOperator D U (omittedNegXFace D ψ) (-step 0)
            (jointStreamDplus D U g)⟫_ℂ|) +
        |re ⟪jointFourToTwo D U u,
          jointStreamCoefficientOperator D U (omittedNegDiagonalFace D ψ)
            (-(step 0 + step 1)) (jointStreamDminus D U g)⟫_ℂ| :=
      add_le_add (htri _ _) le_rfl
    _ ≤ _ := by linarith


/-- The two diagonal differences are controlled by the joint face map. -/
lemma jointDiagonal_norm_bounds (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    ‖jointDifference D U (step 0) v‖ ≤ ‖jointFaceMap D U v‖ ∧
      ‖jointDifference D U (step 1) v‖ ≤ ‖jointFaceMap D U v‖ := by
  have hs := jointFaceMap_norm_sq D U v
  have h0sq : ‖jointDifference D U (step 0) v‖ ^ 2 ≤ ‖jointFaceMap D U v‖ ^ 2 := by
    nlinarith [sq_nonneg ‖jointDifference D U (step 1) v‖]
  have h1sq : ‖jointDifference D U (step 1) v‖ ^ 2 ≤ ‖jointFaceMap D U v‖ ^ 2 := by
    nlinarith [sq_nonneg ‖jointDifference D U (step 0) v‖]
  constructor
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h0sq
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1sq

lemma norm_jointStreamDplus_le (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    ‖jointStreamDplus D U v‖ ≤ 4 * Real.sqrt 2 * ‖jointFaceMap D U v‖ := by
  obtain ⟨h0, h1⟩ := jointDiagonal_norm_bounds D U v
  have hcomp : jointTranslateL D U (step 0) (jointTranslateL D U (step 1) v) =
      jointTranslateL D U (step 0 + step 1) v := by
    rw [← ContinuousLinearMap.comp_apply, jointTranslateL_comp]
  have hplus : jointStreamDplus D U v =
      jointTranslateL D U (step 0) (jointDifference D U (step 1) v) +
        jointDifference D U (step 0) v := by
    unfold jointStreamDplus jointDifference
    simp only [sub_apply, ContinuousLinearMap.id_apply]
    change jointTranslateL D U (step 0 + step 1) v - v =
      jointTranslateL D U (step 0) (jointTranslateL D U (step 1) v - v) +
        (jointTranslateL D U (step 0) v - v)
    rw [map_sub, hcomp]
    abel
  have hF : 0 ≤ ‖jointFaceMap D U v‖ := norm_nonneg _
  have hs : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    ‖jointStreamDplus D U v‖ ≤
        ‖jointTranslateL D U (step 0) (jointDifference D U (step 1) v)‖ +
          ‖jointDifference D U (step 0) v‖ := by rw [hplus]; exact norm_add_le _ _
    _ = ‖jointDifference D U (step 1) v‖ + ‖jointDifference D U (step 0) v‖ := by
      rw [norm_jointTranslateL]
    _ ≤ 2 * ‖jointFaceMap D U v‖ := by linarith
    _ ≤ 4 * Real.sqrt 2 * ‖jointFaceMap D U v‖ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) hF]

lemma norm_jointStreamDminus_le (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    ‖jointStreamDminus D U v‖ ≤ 4 * Real.sqrt 2 * ‖jointFaceMap D U v‖ := by
  obtain ⟨h0, h1⟩ := jointDiagonal_norm_bounds D U v
  have hminus : jointStreamDminus D U v =
      jointDifference D U (step 1) v - jointDifference D U (step 0) v := by
    unfold jointStreamDminus jointDifference
    simp only [sub_apply, ContinuousLinearMap.id_apply]
    abel
  have hF : 0 ≤ ‖jointFaceMap D U v‖ := norm_nonneg _
  have hs : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    ‖jointStreamDminus D U v‖ ≤ ‖jointDifference D U (step 1) v‖ +
        ‖jointDifference D U (step 0) v‖ := by
      rw [hminus]
      exact norm_sub_le _ _
    _ ≤ 2 * ‖jointFaceMap D U v‖ := by linarith
    _ ≤ 4 * Real.sqrt 2 * ‖jointFaceMap D U v‖ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) hF]

/-- The strong omitted-stream estimate, retaining the original face norm. -/
theorem abs_re_inner_jointOmittedStream_le (D : StationaryModel) (U : Rect)
    (ψ : StreamBoundedFace D) (u : Lp ℂ 4 (jointLaw D U))
    (g : Lp ℂ 2 (jointLaw D U)) :
    |re ⟪g, jointOmittedStreamOperator D U ψ (jointFourToTwo D U u)⟫_ℂ| ≤
      4 * Real.sqrt 2 * omittedStreamFaceNorm D ψ * ‖u‖ * ‖jointFaceMap D U g‖ := by
  have hraw := abs_re_inner_jointOmittedStream_le_raw D U ψ u g
  have hp := norm_jointStreamDplus_le D U g
  have hm := norm_jointStreamDminus_le D U g
  have hu : 0 ≤ ‖u‖ := norm_nonneg _
  have hf : 0 ≤ ‖jointFaceMap D U g‖ := norm_nonneg _
  have hY : 0 ≤ ‖(omittedNegYFace D ψ).toLp 4‖ := norm_nonneg _
  have hX : 0 ≤ ‖(omittedNegXFace D ψ).toLp 4‖ := norm_nonneg _
  have hD : 0 ≤ ‖(omittedNegDiagonalFace D ψ).toLp 4‖ := norm_nonneg _
  calc
    _ ≤ _ := hraw
    _ ≤ ‖(omittedNegYFace D ψ).toLp 4‖ * ‖u‖ *
          (4 * Real.sqrt 2 * ‖jointFaceMap D U g‖) +
        ‖(omittedNegXFace D ψ).toLp 4‖ * ‖u‖ *
          (4 * Real.sqrt 2 * ‖jointFaceMap D U g‖) +
        ‖(omittedNegDiagonalFace D ψ).toLp 4‖ * ‖u‖ *
          (4 * Real.sqrt 2 * ‖jointFaceMap D U g‖) := by gcongr
    _ = 4 * Real.sqrt 2 * omittedStreamFaceNorm D ψ * ‖u‖ *
        ‖jointFaceMap D U g‖ := by
      unfold omittedStreamFaceNorm
      ring

/-- Genuine dual energy of the joint operator `m I + ν D*D`. -/
noncomputable def jointScaledStreamDualEnergy (D : StationaryModel) (U : Rect)
    {ν : ℝ} (hν : 0 ≤ ν) {m : ℝ} (hm : 0 < m)
    (F : Lp ℂ 2 (jointLaw D U)) : ℝ :=
  (1 / 2 : ℝ) * ((jointDissipativeSkewPair D U).scaleSymmetric ν hν).hMinusEnergy
    (half_pos hm) F

lemma jointScaledStreamDualEnergy_nonneg (D : StationaryModel) (U : Rect)
    {ν m : ℝ} (hν : 0 ≤ ν) (hm : 0 < m) (F : Lp ℂ 2 (jointLaw D U)) :
    0 ≤ jointScaledStreamDualEnergy D U hν hm F := by
  unfold jointScaledStreamDualEnergy
  exact mul_nonneg (by norm_num)
    (((jointDissipativeSkewPair D U).scaleSymmetric ν hν).hMinusEnergy_nonneg
      (half_pos hm) F)

/-- Exact factor-two conversion for the actual joint residual. -/
theorem two_jointScaled_hMinusEnergy_actualResidual_eq_dualEnergy
    (D : StationaryModel) (U : Rect) {ν lambda : ℝ} (hν : 0 ≤ ν)
    (hlambda : 0 < lambda) (xi : Axis → ℝ) (u : Lp ℂ 2 (jointLaw D U)) :
    2 * ((jointDissipativeSkewPair D U).scaleSymmetric ν hν).hMinusEnergy hlambda
      (((jointDissipativeSkewPair D U).scaleSymmetric ν hν).minus lambda u -
        environmentInclusion D U (D.driftXi xi)) =
      jointScaledStreamDualEnergy D U hν
        (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda)
        (jointScaledStreamResidual D U (2 * lambda) ν xi u) := by
  let P := (jointDissipativeSkewPair D U).scaleSymmetric ν hν
  let r := P.minus lambda u - environmentInclusion D U (D.driftXi xi)
  have hm : 0 < 2 * lambda := mul_pos (by norm_num) hlambda
  have hs := P.hMinusEnergy_real_smul hlambda (2 : ℝ) r
  norm_num at hs
  have hmass : (2 * lambda) / 2 = lambda := by ring
  change 2 * P.hMinusEnergy hlambda r =
    jointScaledStreamDualEnergy D U hν hm
      (jointScaledStreamResidual D U (2 * lambda) ν xi u)
  rw [jointScaledStreamResidual_eq_two_actualResidual D U hν]
  unfold jointScaledStreamDualEnergy
  simp only [hmass]
  change 2 * P.hMinusEnergy hlambda r =
    (1 / 2 : ℝ) * P.hMinusEnergy hlambda ((2 : ℂ) • r)
  rw [hs]
  ring

/-- Mass-only dual upper bound on the joint space. -/
theorem jointScaledStreamDualEnergy_le_inv_mass_norm_sq
    (D : StationaryModel) (U : Rect) {ν m : ℝ} (hν : 0 ≤ ν) (hm : 0 < m)
    (F : Lp ℂ 2 (jointLaw D U)) :
    jointScaledStreamDualEnergy D U hν hm F ≤ m⁻¹ * ‖F‖ ^ 2 := by
  let P := (jointDissipativeSkewPair D U).scaleSymmetric ν hν
  have h := P.hMinusEnergy_le_inv_mass_norm_sq (half_pos hm) F
  unfold jointScaledStreamDualEnergy
  change (1 / 2 : ℝ) * P.hMinusEnergy (half_pos hm) F ≤ _
  calc
    (1 / 2 : ℝ) * P.hMinusEnergy (half_pos hm) F ≤
        (1 / 2 : ℝ) * ((m / 2)⁻¹ * ‖F‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = m⁻¹ * ‖F‖ ^ 2 := by field_simp [hm.ne']

/-- Optimizer-free dual estimate from a joint face-gradient weak bound. -/
theorem jointScaledStreamDualEnergy_le_of_face_weak
    (D : StationaryModel) (U : Rect) {ν m : ℝ} (hν : 0 < ν) (hm : 0 < m)
    (F : Lp ℂ 2 (jointLaw D U)) {K : ℝ} (_hK : 0 ≤ K)
    (hweak : ∀ g : Lp ℂ 2 (jointLaw D U),
      |re ⟪F, g⟫_ℂ| ≤ K * ‖jointFaceMap D U g‖) :
    jointScaledStreamDualEnergy D U hν.le hm F ≤ K ^ 2 / ν := by
  let P := (jointDissipativeSkewPair D U).scaleSymmetric ν hν.le
  let x : Lp ℂ 2 (jointLaw D U) := (P.hEquiv (half_pos hm)).symm F
  have hobj : P.hDualObjective (m / 2) F x = P.hMinusEnergy (half_pos hm) F :=
    P.hDualObjective_inverse (half_pos hm) F
  have hw := hweak x
  have hwre : re ⟪F, x⟫_ℂ ≤ K * ‖jointFaceMap D U x‖ := (le_abs_self _).trans hw
  have hE := two_jointScaleSymmetric_hEnergy_half_mass D U (m := m) hν.le x
  have hmass : 0 ≤ (m / 2) * ‖x‖ ^ 2 := by positivity
  have hgrad : ν * ‖jointFaceMap D U x‖ ^ 2 ≤ 2 * P.hEnergy (m / 2) x := by
    rw [hE]
    nlinarith [mul_nonneg hm.le (sq_nonneg ‖x‖)]
  have hdual : P.hMinusEnergy (half_pos hm) F =
      2 * jointScaledStreamDualEnergy D U hν.le hm F := by
    unfold jointScaledStreamDualEnergy
    ring
  rw [hdual] at hobj
  unfold SquareIce.Analysis.DissipativeSkewPair.hDualObjective at hobj
  change 2 * re ⟪F, x⟫_ℂ - P.hEnergy (m / 2) x =
    2 * jointScaledStreamDualEnergy D U hν.le hm F at hobj
  apply (le_div_iff₀ hν).2
  have hsquare := sq_nonneg (ν * ‖jointFaceMap D U x‖ - 2 * K)
  nlinarith

/-- Dual estimate for the actual joint omitted stream. -/
theorem jointScaledStreamDualEnergy_omittedStream_le
    (D : StationaryModel) (U : Rect) (ψ : StreamBoundedFace D)
    {ν m : ℝ} (hν : 0 < ν) (hm : 0 < m) (u : Lp ℂ 4 (jointLaw D U)) :
    jointScaledStreamDualEnergy D U hν.le hm
      (jointOmittedStreamOperator D U ψ (jointFourToTwo D U u)) ≤
      ((4 * Real.sqrt 2 * omittedStreamFaceNorm D ψ * ‖u‖) ^ 2) / ν := by
  apply jointScaledStreamDualEnergy_le_of_face_weak D U hν hm _
    (by have h := omittedStreamFaceNorm_nonneg D ψ; positivity)
  intro g
  rw [inner_re_symm]
  exact abs_re_inner_jointOmittedStream_le D U ψ u g

/-- The omitted joint residual is the omitted stream plus the isometric lift
of the retained two-axis datum forcing. -/
theorem jointOmittedResidual_eq_stream_add_forcing (D : StationaryModel)
    (U : Rect) (ψ : StreamBoundedFace D) (xi : Axis → ℝ)
    (u : Lp ℂ 4 (jointLaw D U)) :
    jointOmittedResidual D U ψ xi u =
      jointOmittedStreamOperator D U ψ (jointFourToTwo D U u) +
        environmentInclusion D U (omittedForcing D ψ xi) := by
  unfold jointOmittedResidual jointOmittedStreamOperator omittedForcing jointFullForcing
  rw [map_sub]
  rfl

/-- Real homogeneity of joint dual energy. -/
theorem jointScaledStreamDualEnergy_real_smul (D : StationaryModel) (U : Rect)
    {ν m : ℝ} (hν : 0 ≤ ν) (hm : 0 < m) (c : ℝ)
    (F : Lp ℂ 2 (jointLaw D U)) :
    jointScaledStreamDualEnergy D U hν hm ((c : ℂ) • F) =
      c ^ 2 * jointScaledStreamDualEnergy D U hν hm F := by
  unfold jointScaledStreamDualEnergy
  rw [((jointDissipativeSkewPair D U).scaleSymmetric ν hν).hMinusEnergy_real_smul]
  ring

/-- The local mass term has dual energy at most `m ‖u‖²`. -/
theorem jointScaledStreamDualEnergy_mass_smul_le (D : StationaryModel) (U : Rect)
    {ν m : ℝ} (hν : 0 ≤ ν) (hm : 0 < m) (u : Lp ℂ 2 (jointLaw D U)) :
    jointScaledStreamDualEnergy D U hν hm ((m : ℂ) • u) ≤ m * ‖u‖ ^ 2 := by
  rw [jointScaledStreamDualEnergy_real_smul D U hν hm]
  have h := jointScaledStreamDualEnergy_le_inv_mass_norm_sq D U hν hm u
  calc
    m ^ 2 * jointScaledStreamDualEnergy D U hν hm u ≤
        m ^ 2 * (m⁻¹ * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg m)
    _ = m * ‖u‖ ^ 2 := by field_simp [hm.ne']

/-- Parallelogram bound for joint dual energy. -/
lemma jointScaledStreamDualEnergy_add_le_two (D : StationaryModel) (U : Rect)
    {ν m : ℝ} (hν : 0 ≤ ν) (hm : 0 < m)
    (F G : Lp ℂ 2 (jointLaw D U)) :
    jointScaledStreamDualEnergy D U hν hm (F + G) ≤
      2 * jointScaledStreamDualEnergy D U hν hm F +
        2 * jointScaledStreamDualEnergy D U hν hm G := by
  let P := (jointDissipativeSkewPair D U).scaleSymmetric ν hν
  have h := P.hMinusEnergy_add_le_two (half_pos hm) F G
  unfold jointScaledStreamDualEnergy
  nlinarith

/-- Strong two-axis estimate for the retained joint datum forcing. -/
theorem jointScaledStreamDualEnergy_omittedForcing_le
    (D : StationaryModel) (U : Rect) (ψ : StreamBoundedFace D) (xi : Axis → ℝ)
    {ν m : ℝ} (hν : 0 ≤ ν) (hm : 0 < m) :
    jointScaledStreamDualEnergy D U hν hm
      (environmentInclusion D U (omittedForcing D ψ xi)) ≤
      m⁻¹ * (|xi 0 + xi 1| *
        (‖(omittedNegYFace D ψ).toLp 2‖ + ‖(omittedNegXFace D ψ).toLp 2‖) +
        |xi 0 - xi 1| * ‖(omittedNegDiagonalFace D ψ).toLp 2‖) ^ 2 := by
  have hnorm := norm_omittedForcing_le D ψ xi
  have hmass := jointScaledStreamDualEnergy_le_inv_mass_norm_sq D U hν hm
    (environmentInclusion D U (omittedForcing D ψ xi))
  rw [norm_environmentInclusion_apply] at hmass
  calc
    _ ≤ m⁻¹ * ‖omittedForcing D ψ xi‖ ^ 2 := hmass
    _ ≤ _ := by
      have hnn : 0 ≤ |xi 0 + xi 1| *
          (‖(omittedNegYFace D ψ).toLp 2‖ + ‖(omittedNegXFace D ψ).toLp 2‖) +
          |xi 0 - xi 1| * ‖(omittedNegDiagonalFace D ψ).toLp 2‖ := by positivity
      have hn0 : 0 ≤ ‖omittedForcing D ψ xi‖ := norm_nonneg _
      have hi : 0 ≤ m⁻¹ := inv_nonneg.mpr hm.le
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hn0 hnn).mpr hnorm) hi

/-- Full joint omitted-residual budget with no statistical moment premise. -/
theorem jointScaledStreamDualEnergy_omittedResidual_le
    (D : StationaryModel) (U : Rect) (ψ : StreamBoundedFace D) (xi : Axis → ℝ)
    {ν m : ℝ} (hν : 0 < ν) (hm : 0 < m) (u : Lp ℂ 4 (jointLaw D U)) :
    jointScaledStreamDualEnergy D U hν.le hm (jointOmittedResidual D U ψ xi u) ≤
      2 * (((4 * Real.sqrt 2 * omittedStreamFaceNorm D ψ * ‖u‖) ^ 2) / ν) +
        2 * (m⁻¹ * (|xi 0 + xi 1| *
          (‖(omittedNegYFace D ψ).toLp 2‖ + ‖(omittedNegXFace D ψ).toLp 2‖) +
          |xi 0 - xi 1| * ‖(omittedNegDiagonalFace D ψ).toLp 2‖) ^ 2) := by
  rw [jointOmittedResidual_eq_stream_add_forcing]
  have hadd := jointScaledStreamDualEnergy_add_le_two D U hν.le hm
    (jointOmittedStreamOperator D U ψ (jointFourToTwo D U u))
    (environmentInclusion D U (omittedForcing D ψ xi))
  have hstream := jointScaledStreamDualEnergy_omittedStream_le D U ψ hν hm u
  have hforcing := jointScaledStreamDualEnergy_omittedForcing_le D U ψ xi hν.le hm
  exact hadd.trans (add_le_add
    (mul_le_mul_of_nonneg_left hstream (by norm_num))
    (mul_le_mul_of_nonneg_left hforcing (by norm_num)))


@[simp] lemma adjoint_jointDifference (D : StationaryModel) (U : Rect)
    (z : Lattice) :
    (jointDifference D U z)† = jointDifference D U (-z) := by
  simp only [jointDifference, map_sub, adjoint_jointTranslateL,
    ContinuousLinearMap.adjoint_id]

/-- Weak two-forward-current bound, with the exact joint face norm. -/
theorem abs_re_inner_jointCurrentDivergence_le (D : StationaryModel) (U : Rect)
    (Z0 Z1 g : Lp ℂ 2 (jointLaw D U)) :
    |re ⟪jointCurrentDivergence D U Z0 Z1, g⟫_ℂ| ≤
      (‖Z0‖ + ‖Z1‖) * ‖jointFaceMap D U g‖ := by
  obtain ⟨h0, h1⟩ := jointDiagonal_norm_bounds D U g
  have heq : re ⟪jointCurrentDivergence D U Z0 Z1, g⟫_ℂ =
      re ⟪Z0, jointDifference D U (step 0) g⟫_ℂ +
        re ⟪Z1, jointDifference D U (step 1) g⟫_ℂ := by
    unfold jointCurrentDivergence
    rw [← adjoint_jointDifference D U (step 0),
      ← adjoint_jointDifference D U (step 1)]
    simp only [inner_add_left, ContinuousLinearMap.adjoint_inner_left, map_add]
  rw [heq]
  calc
    _ ≤ |re ⟪Z0, jointDifference D U (step 0) g⟫_ℂ| +
        |re ⟪Z1, jointDifference D U (step 1) g⟫_ℂ| := abs_add_le _ _
    _ ≤ ‖⟪Z0, jointDifference D U (step 0) g⟫_ℂ‖ +
        ‖⟪Z1, jointDifference D U (step 1) g⟫_ℂ‖ :=
      add_le_add (RCLike.abs_re_le_norm _) (RCLike.abs_re_le_norm _)
    _ ≤ ‖Z0‖ * ‖jointDifference D U (step 0) g‖ +
        ‖Z1‖ * ‖jointDifference D U (step 1) g‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ (‖Z0‖ + ‖Z1‖) * ‖jointFaceMap D U g‖ := by
      have hmul0 := mul_le_mul_of_nonneg_left h0 (norm_nonneg Z0)
      have hmul1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg Z1)
      nlinarith

/-- Dual bound for a physical two-forward current on joint `L²`. -/
theorem jointScaledStreamDualEnergy_currentDivergence_le
    (D : StationaryModel) (U : Rect) {ν m : ℝ} (hν : 0 < ν) (hm : 0 < m)
    (Z0 Z1 : Lp ℂ 2 (jointLaw D U)) :
    jointScaledStreamDualEnergy D U hν.le hm
      (jointCurrentDivergence D U Z0 Z1) ≤
      (2 * (‖Z0‖ ^ 2 + ‖Z1‖ ^ 2)) / ν := by
  have hK : 0 ≤ ‖Z0‖ + ‖Z1‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hdual := jointScaledStreamDualEnergy_le_of_face_weak D U hν hm
    (jointCurrentDivergence D U Z0 Z1) hK (fun g => by
      rw [inner_re_symm]
      calc
        |re ⟪g, jointCurrentDivergence D U Z0 Z1⟫_ℂ| =
            |re ⟪jointCurrentDivergence D U Z0 Z1, g⟫_ℂ| := by rw [inner_re_symm]
        _ ≤ _ := abs_re_inner_jointCurrentDivergence_le D U Z0 Z1 g)
  have hsq : (‖Z0‖ + ‖Z1‖) ^ 2 ≤ 2 * (‖Z0‖ ^ 2 + ‖Z1‖ ^ 2) := by
    nlinarith [sq_nonneg (‖Z0‖ - ‖Z1‖)]
  calc
    _ ≤ (‖Z0‖ + ‖Z1‖) ^ 2 / ν := hdual
    _ ≤ _ := div_le_div_of_nonneg_right hsq hν.le

/-- Parallelogram bound retaining mass, residual current, and omitted terms. -/
theorem jointScaledStreamDualEnergy_fluxGluing_le
    (D : StationaryModel) (U : Rect) {ν m : ℝ} (hν : 0 ≤ ν) (hm : 0 < m)
    (rho : ℝ) (r q z w : Lp ℂ 2 (jointLaw D U))
    (hr : r = q + ((rho : ℂ) • z + w)) :
    jointScaledStreamDualEnergy D U hν hm r ≤
      2 * jointScaledStreamDualEnergy D U hν hm q +
        4 * rho ^ 2 * jointScaledStreamDualEnergy D U hν hm z +
        4 * jointScaledStreamDualEnergy D U hν hm w := by
  let P := (jointDissipativeSkewPair D U).scaleSymmetric ν hν
  have h := P.hMinusEnergy_fluxGluing_le (half_pos hm) rho r q z w hr
  unfold jointScaledStreamDualEnergy
  nlinarith

/-- **Exact joint massive residual gate.** Its `2*hMinusEnergy` is the
response-comparison defect `Δ`, not a different dual normalization. -/
theorem two_jointScaled_hMinusEnergy_actualResidual_le_of_forwardCurrent
    (D : StationaryModel) (U : Rect) {ν lambda : ℝ} (hν : 0 < ν)
    (hlambda : 0 < lambda) (xi : Axis → ℝ)
    (u w Z0 Z1 : Lp ℂ 2 (jointLaw D U))
    (hdecomp : jointScaledStreamResidual D U (2 * lambda) ν xi u =
      ((2 * lambda : ℝ) : ℂ) • u +
        ((ν : ℂ) • jointCurrentDivergence D U Z0 Z1 + w)) :
    2 * ((jointDissipativeSkewPair D U).scaleSymmetric ν hν.le).hMinusEnergy
      hlambda (((jointDissipativeSkewPair D U).scaleSymmetric ν hν.le).minus
        lambda u - environmentInclusion D U (D.driftXi xi)) ≤
      2 * (2 * lambda) * ‖u‖ ^ 2 +
        8 * ν * (‖Z0‖ ^ 2 + ‖Z1‖ ^ 2) +
        4 * jointScaledStreamDualEnergy D U hν.le
          (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda) w := by
  let m := 2 * lambda
  have hm : 0 < m := mul_pos (by norm_num) hlambda
  rw [two_jointScaled_hMinusEnergy_actualResidual_eq_dualEnergy D U hν.le hlambda]
  have h := jointScaledStreamDualEnergy_fluxGluing_le D U hν.le hm ν
    (jointScaledStreamResidual D U m ν xi u) ((m : ℂ) • u)
    (jointCurrentDivergence D U Z0 Z1) w hdecomp
  have hq := jointScaledStreamDualEnergy_mass_smul_le D U hν.le hm u
  have hz := jointScaledStreamDualEnergy_currentDivergence_le D U hν hm Z0 Z1
  have hnu0 : 0 ≤ ν := hν.le
  have hz' : 4 * ν ^ 2 * jointScaledStreamDualEnergy D U hν.le hm
      (jointCurrentDivergence D U Z0 Z1) ≤
      8 * ν * (‖Z0‖ ^ 2 + ‖Z1‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hz (show 0 ≤ 4 * ν ^ 2 by positivity)
    calc
      _ ≤ 4 * ν ^ 2 * ((2 * (‖Z0‖ ^ 2 + ‖Z1‖ ^ 2)) / ν) := hmul
      _ = 8 * ν * (‖Z0‖ ^ 2 + ‖Z1‖ ^ 2) := by field_simp [hν.ne']; ring
  dsimp [m] at h hq hz' ⊢
  nlinarith

/-- **Joint dual budget for the actual augmented tiled trial.** This is the
exact `Δ` estimate used by `JointDualResponseComparison`. The only omitted
probabilistic factors are the three full-minus-cutoff coefficients in `L⁴`
(stream) and `L²` (forcing); the physical residual current is retained. -/
theorem two_jointScaled_hMinusEnergy_augmentedTiledTrial_le_omittedMoments
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) {lambda : ℝ} (hlambda : 0 < lambda) :
    let Q := (jointDissipativeSkewPair D U).scaleSymmetric ν hν.le
    let xi := fun i => (WithLp.fst P).ofLp i
    let u := augmentedTiledTrial D G U ν hν P
    let Z0 := (tiledResidualZJointField G U ν hν P 0).l2 D 0
    let Z1 := (tiledResidualZJointField G U ν hν P 1).l2 D 0
    let u4 := augmentedTiledTrialL4 D G U ν hν P
    2 * Q.hMinusEnergy hlambda
      (Q.minus lambda u - environmentInclusion D U (D.driftXi xi)) ≤
      2 * (2 * lambda) * ‖u‖ ^ 2 +
        8 * ν * (‖Z0‖ ^ 2 + ‖Z1‖ ^ 2) +
        8 * (((4 * Real.sqrt 2 *
          omittedStreamFaceNorm D (StationaryModel.cutoffFace D G) * ‖u4‖) ^ 2) / ν) +
        8 * ((2 * lambda)⁻¹ * (|xi 0 + xi 1| *
          (‖(omittedNegYFace D (StationaryModel.cutoffFace D G)).toLp 2‖ +
            ‖(omittedNegXFace D (StationaryModel.cutoffFace D G)).toLp 2‖) +
          |xi 0 - xi 1| *
            ‖(omittedNegDiagonalFace D (StationaryModel.cutoffFace D G)).toLp 2‖) ^ 2) := by
  dsimp only
  have hm : 0 < 2 * lambda := mul_pos (by norm_num) hlambda
  have hmain := two_jointScaled_hMinusEnergy_actualResidual_le_of_forwardCurrent
    D U hν hlambda (fun i => (WithLp.fst P).ofLp i)
    (augmentedTiledTrial D G U ν hν P)
    (jointOmittedResidual D U (StationaryModel.cutoffFace D G)
      (fun i => (WithLp.fst P).ofLp i) (augmentedTiledTrialL4 D G U ν hν P))
    ((tiledResidualZJointField G U ν hν P 0).l2 D 0)
    ((tiledResidualZJointField G U ν hν P 1).l2 D 0)
    (augmentedTiledTrial_jointScaledStreamResidual_hdecomp_two_lambda
      D G U ν hν P lambda)
  have hw := jointScaledStreamDualEnergy_omittedResidual_le D U
    (StationaryModel.cutoffFace D G) (fun i => (WithLp.fst P).ofLp i)
    hν hm (augmentedTiledTrialL4 D G U ν hν P)
  have hfour := mul_le_mul_of_nonneg_left hw (show (0 : ℝ) ≤ 4 by norm_num)
  exact hmain.trans (by nlinarith)

end
end SquareIce.InfiniteVolume.StationaryCellTrial
