import SquareIce.InfiniteVolume.JointDualResponseComparison
import SquareIce.InfiniteVolume.ActualMassiveResponse
import SquareIce.InfiniteVolume.ScaledResponseGate

/-!
# Exact arrow-only restriction of the joint coercive resolvent

The environment/offset law is the product `D.π.prod (offsetLaw U)`.  The jump
rates are pullbacks of the environment rates, and joint translation preserves
observables independent of the offset.  Consequently both the symmetric and
skew parts of the actual joint generator preserve the arrow-only image.  We
prove the resulting resolvent and response identities by coercive inverses,
without a probabilistic independence hypothesis beyond this product law.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

noncomputable section

/-- An isometry intertwining symmetric and skew parts intertwines the two
coercive `minus` operators. -/
theorem linearIsometry_minus_apply_of_intertwine
    (P : DissipativeSkewPair E) (Q : DissipativeSkewPair F)
    (ι : E →ₗᵢ[ℂ] F)
    (hS : ∀ v, Q.S (ι v) = ι (P.S v))
    (hA : ∀ v, Q.A (ι v) = ι (P.A v)) (lambda : ℝ) (v : E) :
    Q.minus lambda (ι v) = ι (P.minus lambda v) := by
  simp only [minus, H, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, hS, hA, map_sub, map_smul]

/-- Uniqueness of the coercive inverse gives the exact restriction of the
resolvent to an invariant isometric image. -/
theorem linearIsometry_minusEquiv_symm_apply_of_intertwine
    (P : DissipativeSkewPair E) (Q : DissipativeSkewPair F)
    (ι : E →ₗᵢ[ℂ] F)
    (hS : ∀ v, Q.S (ι v) = ι (P.S v))
    (hA : ∀ v, Q.A (ι v) = ι (P.A v))
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    (Q.minusEquiv hlambda).symm (ι V) =
      ι ((P.minusEquiv hlambda).symm V) := by
  apply (Q.minus_bijective hlambda).1
  rw [Q.minus_apply_inverse]
  rw [linearIsometry_minus_apply_of_intertwine P Q ι hS hA]
  rw [P.minus_apply_inverse]

/-- The fixed-frequency resolvent quadratic form is preserved with constant
one by an invariant isometric image. -/
theorem linearIsometry_resolventQuadratic_of_intertwine
    (P : DissipativeSkewPair E) (Q : DissipativeSkewPair F)
    (ι : E →ₗᵢ[ℂ] F)
    (hS : ∀ v, Q.S (ι v) = ι (P.S v))
    (hA : ∀ v, Q.A (ι v) = ι (P.A v))
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    Q.resolventQuadratic hlambda (ι V) = P.resolventQuadratic hlambda V := by
  unfold resolventQuadratic
  rw [linearIsometry_minusEquiv_symm_apply_of_intertwine P Q ι hS hA]
  rw [ι.inner_map_map]

end
end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.Auxiliary

noncomputable section

local instance jointArrowOnlyOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The joint forward rate is exactly the pullback of the original forward
multiplier under the first projection of the product law. -/
theorem jointForwardMultiplier_eq_arrowOnly (D : StationaryModel) (U : Rect)
    (i : Axis) :
    jointForwardMultiplier D U i =
      arrowOnlyL D (offsetLaw U) ∞ (D.forwardMultiplier i) := by
  apply Lp.ext
  filter_upwards [
    coeFn_jointBoundedLp D U ∞
      ((measurable_forwardRate i).comp measurable_fst) 1
      (fun a => norm_forwardRate i a.1),
    coeFn_arrowOnly D (offsetLaw U) ∞ (D.forwardMultiplier i),
    (measurePreserving_fst D (offsetLaw U)).quasiMeasurePreserving.ae
      (D.coeFn_boundedLp ∞ (measurable_forwardRate i) 1 (norm_forwardRate i))]
    with a hjoint hinclusion hbase
  change jointForwardMultiplier D U i a =
    arrowOnlyL D (offsetLaw U) ∞ (D.forwardMultiplier i) a
  rw [show jointForwardMultiplier D U i a = forwardRate i a.1 from hjoint,
    hinclusion, show D.forwardMultiplier i a.1 = forwardRate i a.1 from hbase]

/-- The joint backward rate is exactly the pullback of the original backward
multiplier under the first projection of the product law. -/
theorem jointBackwardMultiplier_eq_arrowOnly (D : StationaryModel) (U : Rect)
    (i : Axis) :
    jointBackwardMultiplier D U i =
      arrowOnlyL D (offsetLaw U) ∞ (D.backwardMultiplier i) := by
  apply Lp.ext
  filter_upwards [
    coeFn_jointBoundedLp D U ∞
      ((measurable_backwardRate i).comp measurable_fst) 1
      (fun a => norm_backwardRate i a.1),
    coeFn_arrowOnly D (offsetLaw U) ∞ (D.backwardMultiplier i),
    (measurePreserving_fst D (offsetLaw U)).quasiMeasurePreserving.ae
      (D.coeFn_boundedLp ∞ (measurable_backwardRate i) 1 (norm_backwardRate i))]
    with a hjoint hinclusion hbase
  change jointBackwardMultiplier D U i a =
    arrowOnlyL D (offsetLaw U) ∞ (D.backwardMultiplier i) a
  rw [show jointBackwardMultiplier D U i a = backwardRate i a.1 from hjoint,
    hinclusion, show D.backwardMultiplier i a.1 = backwardRate i a.1 from hbase]

/-- Environment-only multiplication and the joint multiplier agree on the
arrow-only image. -/
theorem jointMulL_environmentInclusion (D : StationaryModel) (U : Rect)
    (a : Lp ℂ ∞ D.π) (v : D.H) :
    jointMulL D U (arrowOnlyL D (offsetLaw U) ∞ a)
        (environmentInclusion D U v) =
      environmentInclusion D U (D.mulL a v) := by
  exact auxMulL_arrowOnly D (offsetLaw U) a v

/-- The actual forward jump preserves the arrow-only image. -/
theorem jointB_environmentInclusion (D : StationaryModel) (U : Rect)
    (i : Axis) (v : D.H) :
    jointB D U i (environmentInclusion D U v) =
      environmentInclusion D U (D.B i v) := by
  change jointMulL D U (jointForwardMultiplier D U i)
      (jointTranslateL D U (step i) (environmentInclusion D U v)) = _
  rw [jointTranslateL_environmentInclusion, jointForwardMultiplier_eq_arrowOnly,
    jointMulL_environmentInclusion]
  rfl

/-- The actual backward jump preserves the arrow-only image. -/
theorem jointC_environmentInclusion (D : StationaryModel) (U : Rect)
    (i : Axis) (v : D.H) :
    jointC D U i (environmentInclusion D U v) =
      environmentInclusion D U (D.C i v) := by
  change jointMulL D U (jointBackwardMultiplier D U i)
      (jointTranslateL D U (-step i) (environmentInclusion D U v)) = _
  rw [jointTranslateL_environmentInclusion, jointBackwardMultiplier_eq_arrowOnly,
    jointMulL_environmentInclusion]
  rfl

/-- **Arrow-only invariance of the actual joint generator.** -/
theorem jointG_environmentInclusion (D : StationaryModel) (U : Rect)
    (v : D.H) :
    jointG D U (environmentInclusion D U v) =
      environmentInclusion D U (D.G v) := by
  unfold jointG StationaryModel.G
  simp only [sum_apply, map_sum, add_apply, sub_apply, map_add, map_sub]
  apply Finset.sum_congr rfl
  intro i hi
  rw [jointB_environmentInclusion, jointC_environmentInclusion,
    jointForwardMultiplier_eq_arrowOnly, jointBackwardMultiplier_eq_arrowOnly,
    jointMulL_environmentInclusion, jointMulL_environmentInclusion]

/-- The explicit nearest-neighbour symmetric generator also preserves the
arrow-only image. -/
theorem jointExplicitSymmetric_environmentInclusion
    (D : StationaryModel) (U : Rect) (v : D.H) :
    jointExplicitSymmetric D U (environmentInclusion D U v) =
      environmentInclusion D U (D.explicitSymmetric v) := by
  unfold jointExplicitSymmetric StationaryModel.explicitSymmetric
  simp only [smul_apply, sum_apply, add_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_smul, map_sum, map_add, map_sub,
    jointTranslateL_environmentInclusion]

/-- The symmetric part of the actual joint generator preserves the arrow-only
image and restricts to the original symmetric part. -/
theorem jointSymmetricPart_environmentInclusion
    (D : StationaryModel) (U : Rect) (v : D.H) :
    jointSymmetricPart D U (environmentInclusion D U v) =
      environmentInclusion D U (D.symmetricPart v) := by
  rw [jointSymmetricPart_eq_explicit, D.symmetricPart_eq_explicit,
    jointExplicitSymmetric_environmentInclusion]

/-- The skew part preserves the same image; no additional invariant-subspace
assumption is needed. -/
theorem jointSkewPart_environmentInclusion
    (D : StationaryModel) (U : Rect) (v : D.H) :
    jointSkewPart D U (environmentInclusion D U v) =
      environmentInclusion D U (D.skewPart v) := by
  have hjoint : jointSkewPart D U (environmentInclusion D U v) =
      jointG D U (environmentInclusion D U v) -
        jointSymmetricPart D U (environmentInclusion D U v) := by
    have h := congrArg
      (fun T : Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) =>
        T (environmentInclusion D U v))
      (jointSymmetricPart_add_jointSkewPart D U)
    simp only [add_apply] at h
    rw [← h]
    abel
  have hbase : D.skewPart v = D.G v - D.symmetricPart v := by
    have h := congrArg (fun T : D.H →L[ℂ] D.H => T v)
      D.symmetricPart_add_skewPart
    simp only [add_apply] at h
    rw [← h]
    abel
  rw [hjoint, hbase, jointG_environmentInclusion,
    jointSymmetricPart_environmentInclusion, map_sub]

/-- The coercive joint resolvent, with symmetric rate `ν`, of an arrow-only
forcing is exactly the inclusion of the corresponding original resolvent. -/
theorem jointScaledMinusEquiv_symm_environmentInclusion
    (D : StationaryModel) (U : Rect) {ν : ℝ} (hν : 0 ≤ ν)
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    (((jointDissipativeSkewPair D U).scaleSymmetric ν hν).minusEquiv
        hlambda).symm (environmentInclusion D U V) =
      environmentInclusion D U
        (((D.dissipativeSkewPair.scaleSymmetric ν hν).minusEquiv
          hlambda).symm V) := by
  apply SquareIce.Analysis.DissipativeSkewPair.linearIsometry_minusEquiv_symm_apply_of_intertwine
    (P := D.dissipativeSkewPair.scaleSymmetric ν hν)
    (Q := (jointDissipativeSkewPair D U).scaleSymmetric ν hν)
    (ι := arrowOnly D (offsetLaw U) 2)
  · intro v
    change (ν : ℂ) • jointSymmetricPart D U (environmentInclusion D U v) =
      environmentInclusion D U ((ν : ℂ) • D.symmetricPart v)
    rw [jointSymmetricPart_environmentInclusion, map_smul]
  · intro v
    exact jointSkewPart_environmentInclusion D U v

/-- Applying the offset-marginal left inverse recovers the original coercive
resolvent with no norm loss or additional error term. -/
theorem offsetMarginal_jointScaledMinusEquiv_symm_environmentInclusion
    (D : StationaryModel) (U : Rect) {ν : ℝ} (hν : 0 ≤ ν)
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    offsetMarginal D U
      ((((jointDissipativeSkewPair D U).scaleSymmetric ν hν).minusEquiv
        hlambda).symm (environmentInclusion D U V)) =
      ((D.dissipativeSkewPair.scaleSymmetric ν hν).minusEquiv
        hlambda).symm V := by
  rw [jointScaledMinusEquiv_symm_environmentInclusion,
    offsetMarginal_environmentInclusion]

/-- **Constant-one identification of the scaled joint massive response on the
arrow-only image.** -/
theorem jointScaledMassiveResponse_environmentInclusion
    (D : StationaryModel) (U : Rect) {ν : ℝ} (hν : 0 ≤ ν)
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    jointScaledMassiveResponse D U hν hlambda (environmentInclusion D U V) =
      D.scaledMassiveResponse hν hlambda V := by
  unfold jointScaledMassiveResponse StationaryModel.scaledMassiveResponse
  congr 1
  exact SquareIce.Analysis.DissipativeSkewPair.linearIsometry_resolventQuadratic_of_intertwine
    (P := D.dissipativeSkewPair.scaleSymmetric ν hν)
    (Q := (jointDissipativeSkewPair D U).scaleSymmetric ν hν)
    (ι := arrowOnly D (offsetLaw U) 2)
    (fun v => by
      change (ν : ℂ) • jointSymmetricPart D U (environmentInclusion D U v) =
        environmentInclusion D U ((ν : ℂ) • D.symmetricPart v)
      rw [jointSymmetricPart_environmentInclusion, map_smul])
    (fun v => jointSkewPart_environmentInclusion D U v) hlambda V

/-- At unit symmetric rate, the identified scaled response is literally the
original full-plane massive response. -/
theorem jointScaledMassiveResponse_one_environmentInclusion
    (D : StationaryModel) (U : Rect) {lambda : ℝ} (hlambda : 0 < lambda)
    (V : D.H) :
    jointScaledMassiveResponse D U (show (0 : ℝ) ≤ 1 by norm_num) hlambda
        (environmentInclusion D U V) = D.massiveResponse hlambda V := by
  rw [jointScaledMassiveResponse_environmentInclusion,
    D.scaledMassiveResponse_one]

/-- At unit symmetric rate, the unscaled joint resolvent quadratic form on the
arrow-only image is exactly the original full-plane massive response. -/
theorem two_jointResolventQuadratic_environmentInclusion
    (D : StationaryModel) (U : Rect) {lambda : ℝ} (hlambda : 0 < lambda)
    (V : D.H) :
    2 * (jointDissipativeSkewPair D U).resolventQuadratic hlambda
        (environmentInclusion D U V) = D.massiveResponse hlambda V := by
  rw [D.massiveResponse_eq_two_re_inner]
  congr 1
  exact SquareIce.Analysis.DissipativeSkewPair.linearIsometry_resolventQuadratic_of_intertwine
    (P := D.dissipativeSkewPair)
    (Q := jointDissipativeSkewPair D U)
    (ι := arrowOnly D (offsetLaw U) 2)
    (fun v => jointSymmetricPart_environmentInclusion D U v)
    (fun v => jointSkewPart_environmentInclusion D U v) hlambda V

end
end SquareIce.InfiniteVolume.StationaryCellTrial
