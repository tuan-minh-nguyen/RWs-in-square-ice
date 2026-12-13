import SquareIce.InfiniteVolume.AugmentedTrialEnergy
import SquareIce.Analysis.MassiveResponse.MassiveResponseComparison

/-!
# Actual dissipative/skew generator on the environment/offset space

The independent grid offset is transported by `jointTranslate`.  We construct
the original nearest-neighbour jump generator on this larger Hilbert space,
its literal adjoint, and its dissipative/skew decomposition.  No new invariant
law or independence assumption is introduced: probability and stationarity are
exactly those of `jointLaw`.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel

noncomputable section

local instance jointDissipativeOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Bounded observables on the actual joint law. -/
noncomputable def jointBoundedLp (D : StationaryModel) (U : Rect)
    (p : ℝ≥0∞) {f : Environment × GridOffset U → ℂ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ a, ‖f a‖ ≤ C) :
    Lp ℂ p (jointLaw D U) :=
  (MemLp.of_bound (μ := jointLaw D U) hf.aestronglyMeasurable C
    (ae_of_all _ hC)).toLp f

lemma coeFn_jointBoundedLp (D : StationaryModel) (U : Rect)
    (p : ℝ≥0∞) {f : Environment × GridOffset U → ℂ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ a, ‖f a‖ ≤ C) :
    jointBoundedLp D U p hf C hC =ᵐ[jointLaw D U] f :=
  MemLp.coeFn_toLp _

/-- Bounded multiplication on joint `L²`. -/
noncomputable def jointMulLinear (D : StationaryModel) (U : Rect)
    (a : Lp ℂ ∞ (jointLaw D U)) :
    Lp ℂ 2 (jointLaw D U) →ₗ[ℂ] Lp ℂ 2 (jointLaw D U) where
  toFun f := a • f
  map_add' := Lp.add_smul a
  map_smul' c f := (Lp.smul_comm c a f).symm

noncomputable def jointMulL (D : StationaryModel) (U : Rect)
    (a : Lp ℂ ∞ (jointLaw D U)) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  (jointMulLinear D U a).mkContinuous ‖a‖ (fun f => Lp.norm_smul_le a f)

lemma coeFn_jointMulL (D : StationaryModel) (U : Rect)
    (a : Lp ℂ ∞ (jointLaw D U)) (v : Lp ℂ 2 (jointLaw D U)) :
    jointMulL D U a v =ᵐ[jointLaw D U] fun x => a x * v x := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) a v] with x hx
  simpa only [jointMulL, jointMulLinear, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply', smul_eq_mul] using hx

/-- A joint multiplier with a real representative is self-adjoint. -/
lemma jointMulL_selfAdjoint (D : StationaryModel) (U : Rect)
    (a : Lp ℂ ∞ (jointLaw D U))
    (ha : ∀ᵐ x ∂jointLaw D U, starRingEnd ℂ (a x) = a x) :
    IsSelfAdjoint (jointMulL D U a) := by
  rw [IsSelfAdjoint]
  change (jointMulL D U a)† = jointMulL D U a
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [(jointMulL D U a).adjoint_inner_right]
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_jointMulL D U a u, coeFn_jointMulL D U a v, ha]
    with x hu hv hx
  simp only [RCLike.inner_apply, hu, hv, map_mul, hx]
  ring

/-- The original forward rate, evaluated only in the ice environment. -/
noncomputable def jointForwardMultiplier (D : StationaryModel) (U : Rect)
    (i : Axis) : Lp ℂ ∞ (jointLaw D U) :=
  jointBoundedLp D U ∞ ((measurable_forwardRate i).comp measurable_fst) 1
    (fun a => norm_forwardRate i a.1)

/-- The original backward rate, evaluated only in the ice environment. -/
noncomputable def jointBackwardMultiplier (D : StationaryModel) (U : Rect)
    (i : Axis) : Lp ℂ ∞ (jointLaw D U) :=
  jointBoundedLp D U ∞ ((measurable_backwardRate i).comp measurable_fst) 1
    (fun a => norm_backwardRate i a.1)

lemma coeFn_jointForwardMultiplier (D : StationaryModel) (U : Rect)
    (i : Axis) (v : Lp ℂ 2 (jointLaw D U)) :
    jointMulL D U (jointForwardMultiplier D U i) v =ᵐ[jointLaw D U]
      fun a => forwardRate i a.1 * v a := by
  filter_upwards [coeFn_jointMulL D U (jointForwardMultiplier D U i) v,
    coeFn_jointBoundedLp D U ∞ ((measurable_forwardRate i).comp measurable_fst)
      1 (fun a => norm_forwardRate i a.1)] with a hmul hrate
  rw [hmul]
  rw [show jointForwardMultiplier D U i a = forwardRate i a.1 from hrate]

lemma coeFn_jointBackwardMultiplier (D : StationaryModel) (U : Rect)
    (i : Axis) (v : Lp ℂ 2 (jointLaw D U)) :
    jointMulL D U (jointBackwardMultiplier D U i) v =ᵐ[jointLaw D U]
      fun a => backwardRate i a.1 * v a := by
  filter_upwards [coeFn_jointMulL D U (jointBackwardMultiplier D U i) v,
    coeFn_jointBoundedLp D U ∞ ((measurable_backwardRate i).comp measurable_fst)
      1 (fun a => norm_backwardRate i a.1)] with a hmul hrate
  rw [hmul]
  rw [show jointBackwardMultiplier D U i a = backwardRate i a.1 from hrate]

lemma jointForwardMultiplier_selfAdjoint (D : StationaryModel) (U : Rect)
    (i : Axis) : IsSelfAdjoint (jointMulL D U (jointForwardMultiplier D U i)) := by
  apply jointMulL_selfAdjoint
  filter_upwards [coeFn_jointBoundedLp D U ∞
    ((measurable_forwardRate i).comp measurable_fst) 1
      (fun a => norm_forwardRate i a.1)] with a ha
  rw [show jointForwardMultiplier D U i a = forwardRate i a.1 from ha]
  unfold forwardRate
  rw [map_div₀, map_add, Complex.conj_ofNat, map_intCast]
  simp

lemma jointBackwardMultiplier_selfAdjoint (D : StationaryModel) (U : Rect)
    (i : Axis) : IsSelfAdjoint (jointMulL D U (jointBackwardMultiplier D U i)) := by
  apply jointMulL_selfAdjoint
  filter_upwards [coeFn_jointBoundedLp D U ∞
    ((measurable_backwardRate i).comp measurable_fst) 1
      (fun a => norm_backwardRate i a.1)] with a ha
  rw [show jointBackwardMultiplier D U i a = backwardRate i a.1 from ha]
  unfold backwardRate
  rw [map_div₀, map_sub, Complex.conj_ofNat, map_intCast]
  simp

/-- Actual forward jump on joint `L²`. -/
noncomputable def jointB (D : StationaryModel) (U : Rect) (i : Axis) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  (jointMulL D U (jointForwardMultiplier D U i)).comp
    (jointTranslateL D U (step i))

/-- Actual backward jump on joint `L²`. -/
noncomputable def jointC (D : StationaryModel) (U : Rect) (i : Axis) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  (jointMulL D U (jointBackwardMultiplier D U i)).comp
    (jointTranslateL D U (-step i))

/-- Literal adjoint forward jump, before collecting the diagonal terms. -/
noncomputable def jointAdjointB (D : StationaryModel) (U : Rect) (i : Axis) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  (jointTranslateL D U (-step i)).comp
    (jointMulL D U (jointForwardMultiplier D U i))

/-- Literal adjoint backward jump, before collecting the diagonal terms. -/
noncomputable def jointAdjointC (D : StationaryModel) (U : Rect) (i : Axis) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  (jointTranslateL D U (step i)).comp
    (jointMulL D U (jointBackwardMultiplier D U i))

/-- The full original environment generator on joint `L²`. -/
noncomputable def jointG (D : StationaryModel) (U : Rect) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  ∑ i : Axis,
    ((jointB D U i - jointMulL D U (jointForwardMultiplier D U i)) +
      (jointC D U i - jointMulL D U (jointBackwardMultiplier D U i)))

/-- The literal adjoint generator, with uncompensated diagonal terms. -/
noncomputable def jointGadjoint (D : StationaryModel) (U : Rect) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  ∑ i : Axis,
    ((jointAdjointB D U i - jointMulL D U (jointForwardMultiplier D U i)) +
      (jointAdjointC D U i - jointMulL D U (jointBackwardMultiplier D U i)))

lemma adjoint_jointB (D : StationaryModel) (U : Rect) (i : Axis) :
    (jointB D U i)† = jointAdjointB D U i := by
  rw [jointB, ContinuousLinearMap.adjoint_comp, adjoint_jointTranslateL,
    (jointForwardMultiplier_selfAdjoint D U i).adjoint_eq]
  rfl

lemma adjoint_jointC (D : StationaryModel) (U : Rect) (i : Axis) :
    (jointC D U i)† = jointAdjointC D U i := by
  rw [jointC, ContinuousLinearMap.adjoint_comp, adjoint_jointTranslateL,
    (jointBackwardMultiplier_selfAdjoint D U i).adjoint_eq]
  simp only [neg_neg]
  rfl

lemma adjoint_jointG (D : StationaryModel) (U : Rect) :
    (jointG D U)† = jointGadjoint D U := by
  unfold jointG jointGadjoint
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add, map_sub, map_sub, adjoint_jointB, adjoint_jointC,
    (jointForwardMultiplier_selfAdjoint D U i).adjoint_eq,
    (jointBackwardMultiplier_selfAdjoint D U i).adjoint_eq]

/-- Symmetric and skew parts are formed from the literal joint generator and
its proved Hilbert adjoint. -/
noncomputable def jointSymmetricPart (D : StationaryModel) (U : Rect) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  (2 : ℂ)⁻¹ • (jointG D U + jointGadjoint D U)

noncomputable def jointSkewPart (D : StationaryModel) (U : Rect) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  (2 : ℂ)⁻¹ • (jointG D U - jointGadjoint D U)

/-- The explicit nearest-neighbour symmetric generator on joint `L²`. -/
noncomputable def jointExplicitSymmetric (D : StationaryModel) (U : Rect) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  (2 : ℂ)⁻¹ • ∑ i : Axis,
    (jointTranslateL D U (step i) + jointTranslateL D U (-step i) -
      (2 : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 (jointLaw D U)))

@[simp] lemma jointSymmetricPart_add_jointSkewPart (D : StationaryModel)
    (U : Rect) : jointSymmetricPart D U + jointSkewPart D U = jointG D U := by
  unfold jointSymmetricPart jointSkewPart
  module

@[simp] lemma adjoint_jointGadjoint (D : StationaryModel) (U : Rect) :
    (jointGadjoint D U)† = jointG D U := by
  rw [← adjoint_jointG, ContinuousLinearMap.adjoint_adjoint]

lemma isSelfAdjoint_jointSymmetricPart (D : StationaryModel) (U : Rect) :
    IsSelfAdjoint (jointSymmetricPart D U) := by
  rw [IsSelfAdjoint]
  change (jointSymmetricPart D U)† = jointSymmetricPart D U
  simp only [jointSymmetricPart, map_smulₛₗ _, map_add, adjoint_jointG,
    adjoint_jointGadjoint, map_inv₀, starRingEnd_apply,
    star_ofNat]
  module

lemma skewAdjoint_jointSkewPart (D : StationaryModel) (U : Rect) :
    (jointSkewPart D U)† = -jointSkewPart D U := by
  simp only [jointSkewPart, map_smulₛₗ _, map_sub, adjoint_jointG,
    adjoint_jointGadjoint, map_inv₀, starRingEnd_apply,
    star_ofNat]
  module


lemma coeFn_jointB (D : StationaryModel) (U : Rect) (i : Axis)
    (v : Lp ℂ 2 (jointLaw D U)) :
    jointB D U i v =ᵐ[jointLaw D U] fun a =>
      forwardRate i a.1 * v (jointTranslate U (step i) a) := by
  filter_upwards [coeFn_jointMulL D U (jointForwardMultiplier D U i)
      (jointTranslateL D U (step i) v),
    coeFn_jointBoundedLp D U ∞ ((measurable_forwardRate i).comp measurable_fst)
      1 (fun a => norm_forwardRate i a.1),
    coeFn_jointTranslateL D U (step i) v] with a hmul hrate htrans
  change jointMulL D U (jointForwardMultiplier D U i)
    (jointTranslateL D U (step i) v) a = _
  rw [hmul, htrans]
  rw [show jointForwardMultiplier D U i a = forwardRate i a.1 from hrate]

lemma coeFn_jointC (D : StationaryModel) (U : Rect) (i : Axis)
    (v : Lp ℂ 2 (jointLaw D U)) :
    jointC D U i v =ᵐ[jointLaw D U] fun a =>
      backwardRate i a.1 * v (jointTranslate U (-step i) a) := by
  filter_upwards [coeFn_jointMulL D U (jointBackwardMultiplier D U i)
      (jointTranslateL D U (-step i) v),
    coeFn_jointBoundedLp D U ∞ ((measurable_backwardRate i).comp measurable_fst)
      1 (fun a => norm_backwardRate i a.1),
    coeFn_jointTranslateL D U (-step i) v] with a hmul hrate htrans
  change jointMulL D U (jointBackwardMultiplier D U i)
    (jointTranslateL D U (-step i) v) a = _
  rw [hmul, htrans]
  rw [show jointBackwardMultiplier D U i a = backwardRate i a.1 from hrate]

lemma coeFn_jointAdjointB (D : StationaryModel) (U : Rect) (i : Axis)
    (v : Lp ℂ 2 (jointLaw D U)) :
    jointAdjointB D U i v =ᵐ[jointLaw D U] fun a =>
      forwardRate i (translate (-step i) a.1) * v (jointTranslate U (-step i) a) := by
  filter_upwards [coeFn_jointTranslateL D U (-step i)
      (jointMulL D U (jointForwardMultiplier D U i) v),
    (measurePreserving_jointTranslate D U (-step i)).quasiMeasurePreserving.ae
      (coeFn_jointForwardMultiplier D U i v)] with a htrans hmul
  change jointTranslateL D U (-step i)
    (jointMulL D U (jointForwardMultiplier D U i) v) a = _
  rw [htrans, hmul]
  rfl

lemma coeFn_jointAdjointC (D : StationaryModel) (U : Rect) (i : Axis)
    (v : Lp ℂ 2 (jointLaw D U)) :
    jointAdjointC D U i v =ᵐ[jointLaw D U] fun a =>
      backwardRate i (translate (step i) a.1) * v (jointTranslate U (step i) a) := by
  filter_upwards [coeFn_jointTranslateL D U (step i)
      (jointMulL D U (jointBackwardMultiplier D U i) v),
    (measurePreserving_jointTranslate D U (step i)).quasiMeasurePreserving.ae
      (coeFn_jointBackwardMultiplier D U i v)] with a htrans hmul
  change jointTranslateL D U (step i)
    (jointMulL D U (jointBackwardMultiplier D U i) v) a = _
  rw [htrans, hmul]
  rfl

lemma coeFn_jointG_coordinate (D : StationaryModel) (U : Rect) (i : Axis)
    (v : Lp ℂ 2 (jointLaw D U)) :
    (((jointB D U i - jointMulL D U (jointForwardMultiplier D U i)) +
      (jointC D U i - jointMulL D U (jointBackwardMultiplier D U i))) v :
        Lp ℂ 2 (jointLaw D U)) =ᵐ[jointLaw D U] fun a =>
      forwardRate i a.1 * (v (jointTranslate U (step i) a) - v a) +
        backwardRate i a.1 * (v (jointTranslate U (-step i) a) - v a) := by
  filter_upwards [
    Lp.coeFn_add ((jointB D U i - jointMulL D U (jointForwardMultiplier D U i)) v)
      ((jointC D U i - jointMulL D U (jointBackwardMultiplier D U i)) v),
    Lp.coeFn_sub (jointB D U i v) (jointMulL D U (jointForwardMultiplier D U i) v),
    Lp.coeFn_sub (jointC D U i v) (jointMulL D U (jointBackwardMultiplier D U i) v),
    coeFn_jointB D U i v, coeFn_jointForwardMultiplier D U i v,
    coeFn_jointC D U i v, coeFn_jointBackwardMultiplier D U i v]
      with a hadd hfsub hcsub hb hf hc hbw
  change (((jointB D U i v - jointMulL D U (jointForwardMultiplier D U i) v) +
    (jointC D U i v - jointMulL D U (jointBackwardMultiplier D U i) v) :
      Lp ℂ 2 (jointLaw D U)) a) = _
  simp only [sub_apply] at hadd
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hfsub, hcsub]
  simp only [Pi.sub_apply]
  rw [hb, hf, hc, hbw]
  ring

lemma coeFn_jointG (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    jointG D U v =ᵐ[jointLaw D U] fun a => ∑ i : Axis,
      (forwardRate i a.1 * (v (jointTranslate U (step i) a) - v a) +
        backwardRate i a.1 * (v (jointTranslate U (-step i) a) - v a)) := by
  unfold jointG
  rw [Fin.sum_univ_two]
  simp only [add_apply]
  filter_upwards [Lp.coeFn_add
    (((jointB D U 0 - jointMulL D U (jointForwardMultiplier D U 0)) +
      (jointC D U 0 - jointMulL D U (jointBackwardMultiplier D U 0))) v)
    (((jointB D U 1 - jointMulL D U (jointForwardMultiplier D U 1)) +
      (jointC D U 1 - jointMulL D U (jointBackwardMultiplier D U 1))) v),
    coeFn_jointG_coordinate D U 0 v, coeFn_jointG_coordinate D U 1 v]
      with a hadd hzero hone
  change (((((jointB D U 0 - jointMulL D U (jointForwardMultiplier D U 0)) +
    (jointC D U 0 - jointMulL D U (jointBackwardMultiplier D U 0))) v) +
    (((jointB D U 1 - jointMulL D U (jointForwardMultiplier D U 1)) +
    (jointC D U 1 - jointMulL D U (jointBackwardMultiplier D U 1))) v) :
      Lp ℂ 2 (jointLaw D U)) a) = _
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hzero, hone, Fin.sum_univ_two]

lemma coeFn_jointGadjoint_coordinate (D : StationaryModel) (U : Rect) (i : Axis)
    (v : Lp ℂ 2 (jointLaw D U)) :
    (((jointAdjointB D U i - jointMulL D U (jointForwardMultiplier D U i)) +
      (jointAdjointC D U i - jointMulL D U (jointBackwardMultiplier D U i))) v :
        Lp ℂ 2 (jointLaw D U)) =ᵐ[jointLaw D U] fun a =>
      (forwardRate i (translate (-step i) a.1) * v (jointTranslate U (-step i) a) -
          forwardRate i a.1 * v a) +
        (backwardRate i (translate (step i) a.1) * v (jointTranslate U (step i) a) -
          backwardRate i a.1 * v a) := by
  filter_upwards [
    Lp.coeFn_add ((jointAdjointB D U i - jointMulL D U (jointForwardMultiplier D U i)) v)
      ((jointAdjointC D U i - jointMulL D U (jointBackwardMultiplier D U i)) v),
    Lp.coeFn_sub (jointAdjointB D U i v)
      (jointMulL D U (jointForwardMultiplier D U i) v),
    Lp.coeFn_sub (jointAdjointC D U i v)
      (jointMulL D U (jointBackwardMultiplier D U i) v),
    coeFn_jointAdjointB D U i v, coeFn_jointForwardMultiplier D U i v,
    coeFn_jointAdjointC D U i v, coeFn_jointBackwardMultiplier D U i v]
      with a hadd hfsub hcsub hb hf hc hbw
  change (((jointAdjointB D U i v - jointMulL D U (jointForwardMultiplier D U i) v) +
    (jointAdjointC D U i v - jointMulL D U (jointBackwardMultiplier D U i) v) :
      Lp ℂ 2 (jointLaw D U)) a) = _
  simp only [sub_apply] at hadd
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hfsub, hcsub]
  simp only [Pi.sub_apply]
  rw [hb, hf, hc, hbw]

lemma coeFn_jointGadjoint (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    jointGadjoint D U v =ᵐ[jointLaw D U] fun a => ∑ i : Axis,
      ((forwardRate i (translate (-step i) a.1) * v (jointTranslate U (-step i) a) -
          forwardRate i a.1 * v a) +
        (backwardRate i (translate (step i) a.1) * v (jointTranslate U (step i) a) -
          backwardRate i a.1 * v a)) := by
  unfold jointGadjoint
  rw [Fin.sum_univ_two]
  simp only [add_apply]
  filter_upwards [Lp.coeFn_add
    (((jointAdjointB D U 0 - jointMulL D U (jointForwardMultiplier D U 0)) +
      (jointAdjointC D U 0 - jointMulL D U (jointBackwardMultiplier D U 0))) v)
    (((jointAdjointB D U 1 - jointMulL D U (jointForwardMultiplier D U 1)) +
      (jointAdjointC D U 1 - jointMulL D U (jointBackwardMultiplier D U 1))) v),
    coeFn_jointGadjoint_coordinate D U 0 v, coeFn_jointGadjoint_coordinate D U 1 v]
      with a hadd hzero hone
  change (((((jointAdjointB D U 0 - jointMulL D U (jointForwardMultiplier D U 0)) +
    (jointAdjointC D U 0 - jointMulL D U (jointBackwardMultiplier D U 0))) v) +
    (((jointAdjointB D U 1 - jointMulL D U (jointForwardMultiplier D U 1)) +
    (jointAdjointC D U 1 - jointMulL D U (jointBackwardMultiplier D U 1))) v) :
      Lp ℂ 2 (jointLaw D U)) a) = _
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hzero, hone, Fin.sum_univ_two]

lemma coeFn_jointAxisSymmetric (D : StationaryModel) (U : Rect) (z : Lattice)
    (v : Lp ℂ 2 (jointLaw D U)) :
    (((jointTranslateL D U z + jointTranslateL D U (-z) -
      (2 : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 (jointLaw D U))) v :
        Lp ℂ 2 (jointLaw D U))) =ᵐ[jointLaw D U] fun a =>
        v (jointTranslate U z a) + v (jointTranslate U (-z) a) - (2 : ℂ) * v a := by
  filter_upwards [
    Lp.coeFn_sub ((jointTranslateL D U z + jointTranslateL D U (-z)) v)
      (((2 : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 (jointLaw D U))) v),
    Lp.coeFn_add (jointTranslateL D U z v) (jointTranslateL D U (-z) v),
    coeFn_jointTranslateL D U z v, coeFn_jointTranslateL D U (-z) v,
    Lp.coeFn_smul (2 : ℂ) v] with a hsub hadd hz hnz htwo
  change (((jointTranslateL D U z + jointTranslateL D U (-z)) v -
    ((2 : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 (jointLaw D U))) v :
      Lp ℂ 2 (jointLaw D U)) a) = _
  rw [hsub]
  simp only [Pi.sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply]
  rw [hadd, htwo]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hz, hnz]

lemma coeFn_jointExplicitSymmetric (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    jointExplicitSymmetric D U v =ᵐ[jointLaw D U] fun a =>
      (2 : ℂ)⁻¹ * ∑ i : Axis,
        (v (jointTranslate U (step i) a) + v (jointTranslate U (-step i) a) -
          (2 : ℂ) * v a) := by
  unfold jointExplicitSymmetric
  rw [Fin.sum_univ_two]
  filter_upwards [
    Lp.coeFn_smul (2 : ℂ)⁻¹
      (((jointTranslateL D U (step 0) + jointTranslateL D U (-step 0) -
        (2 : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 (jointLaw D U))) v) +
       ((jointTranslateL D U (step 1) + jointTranslateL D U (-step 1) -
        (2 : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 (jointLaw D U))) v)),
    Lp.coeFn_add
      ((jointTranslateL D U (step 0) + jointTranslateL D U (-step 0) -
        (2 : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 (jointLaw D U))) v)
      ((jointTranslateL D U (step 1) + jointTranslateL D U (-step 1) -
        (2 : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 (jointLaw D U))) v),
    coeFn_jointAxisSymmetric D U (step 0) v,
    coeFn_jointAxisSymmetric D U (step 1) v] with a hsmul hadd hzero hone
  change (((2 : ℂ)⁻¹ •
    (((jointTranslateL D U (step 0) + jointTranslateL D U (-step 0) -
      (2 : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 (jointLaw D U))) v) +
     ((jointTranslateL D U (step 1) + jointTranslateL D U (-step 1) -
      (2 : ℂ) • ContinuousLinearMap.id ℂ (Lp ℂ 2 (jointLaw D U))) v)) :
        Lp ℂ 2 (jointLaw D U)) a) = _
  rw [hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hzero, hone, Fin.sum_univ_two]

/-- The ice rule gives exactly the nearest-neighbour Laplacian for the actual
jump generator on the joint space; the transported offset cancels identically. -/
lemma jointSymmetricPart_eq_explicit (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    jointSymmetricPart D U v = jointExplicitSymmetric D U v := by
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_smul (2 : ℂ)⁻¹ (jointG D U v + jointGadjoint D U v),
    Lp.coeFn_add (jointG D U v) (jointGadjoint D U v),
    coeFn_jointG D U v, coeFn_jointGadjoint D U v,
    coeFn_jointExplicitSymmetric D U v] with a hsmul hadd hG hGa hS
  change (((2 : ℂ)⁻¹ • (jointG D U v + jointGadjoint D U v) :
    Lp ℂ 2 (jointLaw D U)) a) = jointExplicitSymmetric D U v a
  rw [hS, hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hG, hGa]
  rcases a with ⟨ω, θ⟩
  simp only [Fin.sum_univ_two, forwardRate, backwardRate, jointTranslate,
    arrow_translate, zero_add, neg_add_cancel]
  have h := sum_arrowDivergence ω
  simp only [Fin.sum_univ_two] at h
  linear_combination ((v (ω, θ) * h) / 2)


/-- Quadratic form of one symmetric two-direction joint translation. -/
lemma re_inner_jointAxisSymmetric (D : StationaryModel) (U : Rect)
    (z : Lattice) (v : Lp ℂ 2 (jointLaw D U)) :
    re ⟪jointTranslateL D U z v + jointTranslateL D U (-z) v -
      (2 : ℂ) • v, v⟫_ℂ =
      -(1 / 2 : ℝ) * (‖jointTranslateL D U z v - v‖ ^ 2 +
        ‖jointTranslateL D U (-z) v - v‖ ^ 2) := by
  have hp := norm_sub_sq (𝕜 := ℂ) (jointTranslateL D U z v) v
  have hm := norm_sub_sq (𝕜 := ℂ) (jointTranslateL D U (-z) v) v
  rw [norm_jointTranslateL D U z v] at hp
  rw [norm_jointTranslateL D U (-z) v] at hm
  simp only [inner_sub_left, inner_add_left, inner_smul_left, map_sub, map_add,
    Complex.conj_ofNat]
  have htwo : re ((2 : ℂ) * ⟪v, v⟫_ℂ) = 2 * ‖v‖ ^ 2 := by
    calc
      re ((2 : ℂ) * ⟪v, v⟫_ℂ) = 2 * re ⟪v, v⟫_ℂ := by
        norm_num [RCLike.mul_re]
      _ = 2 * ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq]
  rw [htwo]
  linarith

/-- The explicit joint symmetric generator has precisely the actual joint
nearest-neighbour Dirichlet form. -/
lemma re_inner_jointExplicitSymmetric (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    re ⟪jointExplicitSymmetric D U v, v⟫_ℂ = -jointDirichletEnergy D U v := by
  unfold jointExplicitSymmetric jointDirichletEnergy
  rw [Fin.sum_univ_two]
  simp only [smul_apply, add_apply, inner_smul_left, inner_add_left]
  norm_num [Complex.mul_re, Complex.add_re]
  have h0 := re_inner_jointAxisSymmetric D U (step 0) v
  have h1 := re_inner_jointAxisSymmetric D U (step 1) v
  simp [step] at h0 h1
  rw [h0, h1]
  ring

lemma re_inner_jointSymmetricPart (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    re ⟪jointSymmetricPart D U v, v⟫_ℂ = -jointDirichletEnergy D U v := by
  rw [jointSymmetricPart_eq_explicit, re_inner_jointExplicitSymmetric]

lemma nonpositive_jointSymmetricPart (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    re ⟪jointSymmetricPart D U v, v⟫_ℂ ≤ 0 := by
  rw [re_inner_jointSymmetricPart]
  apply neg_nonpos.mpr
  unfold jointDirichletEnergy
  positivity

/-- **The actual joint dissipative/skew pair.**  Its generator is `jointG`,
with exactly the original arrow jump rates and the offset-transporting spatial
action. -/
noncomputable def jointDissipativeSkewPair (D : StationaryModel) (U : Rect) :
    SquareIce.Analysis.DissipativeSkewPair (Lp ℂ 2 (jointLaw D U)) where
  S := jointSymmetricPart D U
  A := jointSkewPart D U
  selfAdjoint_S := isSelfAdjoint_jointSymmetricPart D U
  nonpositive_S := nonpositive_jointSymmetricPart D U
  skewAdjoint_A := skewAdjoint_jointSkewPart D U

@[simp] lemma jointDissipativeSkewPair_generator (D : StationaryModel)
    (U : Rect) : (jointDissipativeSkewPair D U).generator = jointG D U := by
  exact jointSymmetricPart_add_jointSkewPart D U

@[simp] lemma jointDissipativeSkewPair_S (D : StationaryModel) (U : Rect) :
    (jointDissipativeSkewPair D U).S = jointSymmetricPart D U := rfl

/-- Exact coefficient-`ν` massive energy of the actual joint pair. -/
theorem jointScaleSymmetric_hEnergy_explicit (D : StationaryModel) (U : Rect)
    {ν : ℝ} (hν : 0 ≤ ν) (lambda : ℝ) (v : Lp ℂ 2 (jointLaw D U)) :
    ((jointDissipativeSkewPair D U).scaleSymmetric ν hν).hEnergy lambda v =
      lambda * ‖v‖ ^ 2 + ν * jointDirichletEnergy D U v := by
  rw [SquareIce.Analysis.DissipativeSkewPair.hEnergy,
    SquareIce.Analysis.DissipativeSkewPair.re_inner_H_apply]
  change lambda * ‖v‖ ^ 2 - re ⟪(ν : ℂ) • jointSymmetricPart D U v, v⟫_ℂ = _
  simp only [inner_smul_left, Complex.conj_ofReal]
  rw [show re ((ν : ℂ) * ⟪jointSymmetricPart D U v, v⟫_ℂ) =
      ν * re ⟪jointSymmetricPart D U v, v⟫_ℂ by simp]
  rw [re_inner_jointSymmetricPart]
  ring

/-- At `m = 2*lambda`, twice the joint inverse-`H` primal energy is the literal
mass plus four-face energy, with exactly the base-model normalization. -/
theorem two_jointScaleSymmetric_hEnergy_half_mass (D : StationaryModel)
    (U : Rect) {ν m : ℝ} (hν : 0 ≤ ν) (v : Lp ℂ 2 (jointLaw D U)) :
    2 * ((jointDissipativeSkewPair D U).scaleSymmetric ν hν).hEnergy (m / 2) v =
      m * ‖v‖ ^ 2 + ν * ‖jointFaceMap D U v‖ ^ 2 := by
  rw [jointScaleSymmetric_hEnergy_explicit,
    jointFaceMap_norm_sq_eq_two_jointDirichletEnergy]
  ring

/-- The unprojected energy defined geometrically above is exactly twice the
`hEnergy` of the actual joint dissipative/skew pair at mass `lambda`. -/
theorem twoJointMassiveEnergy_eq_actual_joint_hEnergy (D : StationaryModel)
    (U : Rect) {ν : ℝ} (hν : 0 < ν) (lambda : ℝ)
    (v : Lp ℂ 2 (jointLaw D U)) :
    twoJointMassiveEnergy D U ν lambda v =
      2 * ((jointDissipativeSkewPair D U).scaleSymmetric ν hν.le).hEnergy
        lambda v := by
  have h := two_jointScaleSymmetric_hEnergy_half_mass D U (m := 2 * lambda)
    hν.le v
  rw [show 2 * lambda / 2 = lambda by ring] at h
  rw [twoJointMassiveEnergy_eq_faceEnergy, h]

/-- **`hcell` for the actual unprojected joint generator.**  This is the same
error bound as `abs_twoJointMassiveEnergy_augmentedTiledTrial_sub_celiso_le`,
now expressed by the genuine joint resolvent quadratic form rather than by an
ad hoc proxy energy. -/
theorem abs_two_jointScaleSymmetric_hEnergy_augmentedTiledTrial_sub_celiso_le
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ} (hνs : ν ≤ s) (hd : 0 ≤ d)
    (hd1 : d ≤ 1) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    |2 * ((jointDissipativeSkewPair D U).scaleSymmetric ν hν.le).hEnergy lambda
        (augmentedTiledTrial D G U ν hν (FiniteCell.pair p (s • p))) -
      (s - ν)| ≤
      2 * lambda * (U.m : ℝ) ^ 2 *
        (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
          (fieldCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 2
          ∂jointLaw D U) + s * Real.sqrt d := by
  rw [← twoJointMassiveEnergy_eq_actual_joint_hEnergy D U hν]
  exact abs_twoJointMassiveEnergy_augmentedTiledTrial_sub_celiso_le
    D G U ν hν hνs hd hd1 p hp hlambda hceliso

end
end SquareIce.InfiniteVolume.StationaryCellTrial
