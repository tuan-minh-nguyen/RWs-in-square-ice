import SquareIce.InfiniteVolume.JointOffsetDissipative
import SquareIce.InfiniteVolume.ActualTiledResidualHdecomp

/-!
# Actual residual equation on the unprojected environment/offset space

The full stream is the bounded skew operator of the actual joint jump
generator. The finite-cutoff stream uses the same joint translations and
bounded environment multipliers. The omitted residual is their literal
difference, together with the full-minus-cutoff datum forcing. No offset
marginal or conditional-expectation projection is used.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

local instance jointResidualOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Canonical `L²` representative of a joint `L⁴` observable. -/
noncomputable def jointFourToTwo (D : StationaryModel) (U : Rect)
    (u : Lp ℂ 4 (jointLaw D U)) : Lp ℂ 2 (jointLaw D U) :=
  ((Lp.memLp u).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).toLp u

lemma coeFn_jointFourToTwo (D : StationaryModel) (U : Rect)
    (u : Lp ℂ 4 (jointLaw D U)) :
    jointFourToTwo D U u =ᵐ[jointLaw D U] u :=
  MemLp.coeFn_toLp _

/-- The literal joint tiled potential has a constructed bounded `L⁴`
representative; no moment bound is assumed. -/
noncomputable def augmentedTiledTrialL4 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) : Lp ℂ 4 (jointLaw D U) :=
  jointBoundedLp D U 4
    ((fieldOffsetMap G U).measurable_comp (fun Hθ =>
      (((localPotential U ν hν (cellFaceData U Hθ.2 0 Hθ.1) P).1
        (gridVertex U Hθ.2 0) : ℝ) : ℂ)))
    (tiledPotentialJointBound G U ν hν P)
    (norm_tiledPotentialComplex_le_jointBound G U ν hν P)

lemma coeFn_augmentedTiledTrialL4 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    augmentedTiledTrialL4 D G U ν hν P =ᵐ[jointLaw D U]
      fun a => tiledPotentialComplex G U ν hν P a 0 := by
  exact coeFn_jointBoundedLp D U 4
    ((fieldOffsetMap G U).measurable_comp (fun Hθ =>
      (((localPotential U ν hν (cellFaceData U Hθ.2 0 Hθ.1) P).1
        (gridVertex U Hθ.2 0) : ℝ) : ℂ)))
    (tiledPotentialJointBound G U ν hν P)
    (norm_tiledPotentialComplex_le_jointBound G U ν hν P)

/-- The constructed joint `L⁴` representative has exactly the unprojected
augmented tiled trial as its canonical `L²` image. -/
theorem jointFourToTwo_augmentedTiledTrialL4 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    jointFourToTwo D U (augmentedTiledTrialL4 D G U ν hν P) =
      augmentedTiledTrial D G U ν hν P := by
  apply Lp.ext
  filter_upwards [coeFn_jointFourToTwo D U
      (augmentedTiledTrialL4 D G U ν hν P),
    coeFn_augmentedTiledTrialL4 D G U ν hν P,
    coeFn_tiledPotentialL2 D G U ν hν P 0] with a h42 h4 hu
  rw [h42, h4, hu]

/-- A bounded real face observable as a multiplier on the joint space. -/
noncomputable def jointFaceMultiplier (D : StationaryModel) (U : Rect)
    (ψ : StreamBoundedFace D) : Lp ℂ ∞ (jointLaw D U) :=
  jointBoundedLp D U ∞ (ψ.measurable_complex.comp measurable_fst) ψ.bound
    (fun a => ψ.norm_complex_le a.1)

lemma coeFn_jointFaceMultiplier_mul (D : StationaryModel) (U : Rect)
    (ψ : StreamBoundedFace D) (v : Lp ℂ 2 (jointLaw D U)) :
    jointMulL D U (jointFaceMultiplier D U ψ) v =ᵐ[jointLaw D U]
      fun a => ψ.complex a.1 * v a := by
  filter_upwards [coeFn_jointMulL D U (jointFaceMultiplier D U ψ) v,
    coeFn_jointBoundedLp D U ∞ (ψ.measurable_complex.comp measurable_fst)
      ψ.bound (fun a => ψ.norm_complex_le a.1)] with a hmul hface
  rw [hmul]
  rw [show jointFaceMultiplier D U ψ a = ψ.complex a.1 from hface]

/-- The two literal diagonal differences on joint `L²`. -/
noncomputable def jointStreamDplus (D : StationaryModel) (U : Rect) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  jointTranslateL D U (step 0 + step 1) - ContinuousLinearMap.id ℂ _

noncomputable def jointStreamDminus (D : StationaryModel) (U : Rect) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  jointTranslateL D U (step 1) - jointTranslateL D U (step 0)

lemma coeFn_jointStreamDplus (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    jointStreamDplus D U v =ᵐ[jointLaw D U] fun a =>
      v (jointTranslate U (step 0 + step 1) a) - v a := by
  change (jointTranslateL D U (step 0 + step 1) v - v) =ᵐ[jointLaw D U] _
  filter_upwards [Lp.coeFn_sub (jointTranslateL D U (step 0 + step 1) v) v,
    coeFn_jointTranslateL D U (step 0 + step 1) v] with a hsub htrans
  rw [hsub]
  simp only [Pi.sub_apply, htrans]

lemma coeFn_jointStreamDminus (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    jointStreamDminus D U v =ᵐ[jointLaw D U] fun a =>
      v (jointTranslate U (step 1) a) - v (jointTranslate U (step 0) a) := by
  change (jointTranslateL D U (step 1) v - jointTranslateL D U (step 0) v) =ᵐ[jointLaw D U] _
  filter_upwards [Lp.coeFn_sub (jointTranslateL D U (step 1) v)
      (jointTranslateL D U (step 0) v),
    coeFn_jointTranslateL D U (step 1) v,
    coeFn_jointTranslateL D U (step 0) v] with a hsub h1 h0
  rw [hsub]
  simp only [Pi.sub_apply, h1, h0]

lemma adjoint_jointStreamDplus (D : StationaryModel) (U : Rect) :
    (jointStreamDplus D U)† =
      jointTranslateL D U (-(step 0 + step 1)) - ContinuousLinearMap.id ℂ _ := by
  simp only [jointStreamDplus, map_sub, adjoint_jointTranslateL,
    ContinuousLinearMap.adjoint_id]

lemma adjoint_jointStreamDminus (D : StationaryModel) (U : Rect) :
    (jointStreamDminus D U)† =
      jointTranslateL D U (-step 1) - jointTranslateL D U (-step 0) := by
  simp only [jointStreamDminus, map_sub, adjoint_jointTranslateL]

/-- The bounded stationary stream operator on the actual joint space. -/
noncomputable def jointStreamOperator (D : StationaryModel) (U : Rect)
    (ψ : StreamBoundedFace D) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  (jointStreamDminus D U)†.comp
      ((jointMulL D U (jointFaceMultiplier D U ψ)).comp (jointStreamDplus D U)) -
    (jointStreamDplus D U)†.comp
      ((jointMulL D U (jointFaceMultiplier D U ψ)).comp (jointStreamDminus D U))

/-- Expanded pointwise representative of the joint bounded stream. -/
theorem coeFn_jointStreamOperator (D : StationaryModel) (U : Rect)
    (ψ : StreamBoundedFace D) (v : Lp ℂ 2 (jointLaw D U)) :
    jointStreamOperator D U ψ v =ᵐ[jointLaw D U] fun a =>
      rawDiagonalStreamC (fun x => ψ.toFun (translate x a.1))
        (fun x => v (jointTranslate U x a)) := by
  let A := jointMulL D U (jointFaceMultiplier D U ψ) (jointStreamDplus D U v)
  let B := jointMulL D U (jointFaceMultiplier D U ψ) (jointStreamDminus D U v)
  rw [jointStreamOperator, adjoint_jointStreamDplus, adjoint_jointStreamDminus]
  simp only [ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply]
  change jointTranslateL D U (-step 1) A - jointTranslateL D U (-step 0) A -
    (jointTranslateL D U (-(step 0 + step 1)) B - B) =ᵐ[jointLaw D U] _
  have hA : A =ᵐ[jointLaw D U]
      fun a => ψ.complex a.1 * jointStreamDplus D U v a := by
    exact coeFn_jointFaceMultiplier_mul D U ψ (jointStreamDplus D U v)
  have hB : B =ᵐ[jointLaw D U]
      fun a => ψ.complex a.1 * jointStreamDminus D U v a := by
    exact coeFn_jointFaceMultiplier_mul D U ψ (jointStreamDminus D U v)
  filter_upwards [
    Lp.coeFn_sub (jointTranslateL D U (-step 1) A - jointTranslateL D U (-step 0) A)
      (jointTranslateL D U (-(step 0 + step 1)) B - B),
    Lp.coeFn_sub (jointTranslateL D U (-step 1) A) (jointTranslateL D U (-step 0) A),
    Lp.coeFn_sub (jointTranslateL D U (-(step 0 + step 1)) B) B,
    coeFn_jointTranslateL D U (-step 1) A, coeFn_jointTranslateL D U (-step 0) A,
    coeFn_jointTranslateL D U (-(step 0 + step 1)) B,
    (measurePreserving_jointTranslate D U (-step 1)).quasiMeasurePreserving.ae hA,
    (measurePreserving_jointTranslate D U (-step 0)).quasiMeasurePreserving.ae hA,
    (measurePreserving_jointTranslate D U (-(step 0 + step 1))).quasiMeasurePreserving.ae hB,
    hA, hB,
    (measurePreserving_jointTranslate D U (-step 1)).quasiMeasurePreserving.ae
      (coeFn_jointStreamDplus D U v),
    (measurePreserving_jointTranslate D U (-step 0)).quasiMeasurePreserving.ae
      (coeFn_jointStreamDplus D U v),
    (measurePreserving_jointTranslate D U (-(step 0 + step 1))).quasiMeasurePreserving.ae
      (coeFn_jointStreamDminus D U v),
    coeFn_jointStreamDplus D U v, coeFn_jointStreamDminus D U v]
    with a hout hleft hright htA1 htA0 htB hA1 hA0 hBt hAz hBz
      hdp1 hdp0 hdmt hdp hdm
  rw [hout]
  simp only [Pi.sub_apply]
  rw [hleft, hright]
  simp only [Pi.sub_apply]
  rw [htA1, htA0, htB, hA1, hA0, hBt, hBz,
    hdp1, hdp0, hdmt, hdm]
  simp only [← jointTranslate_add]
  simp only [jointTranslate]
  have hz1 : step 0 + step 1 + -step 1 = step 0 := by abel
  have hz0 : step 0 + step 1 + -step 0 = step 1 := by abel
  have hzm1 : step 1 + -(step 0 + step 1) = -step 0 := by abel
  have hzm0 : step 0 + -(step 0 + step 1) = -step 1 := by abel
  rw [hz1, hz0, hzm1, hzm0]
  unfold rawDiagonalStreamC StreamBoundedFace.complex
  push_cast
  simp only [translate_zero]
  ring_nf

/-- The actual full-height stream is minus twice the proved joint skew part. -/
noncomputable def jointFullStream (D : StationaryModel) (U : Rect) :
    Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  -(2 : ℂ) • jointSkewPart D U

/-- Expanded arrow formula for the actual joint full stream. -/
lemma coeFn_jointFullStream_arrows (D : StationaryModel) (U : Rect)
    (v : Lp ℂ 2 (jointLaw D U)) :
    jointFullStream D U v =ᵐ[jointLaw D U] fun a =>
      -(arrow 0 a.1 0 : ℂ) * v (jointTranslate U (step 0) a) -
      (arrow 1 a.1 0 : ℂ) * v (jointTranslate U (step 1) a) +
      (arrow 1 a.1 (-step 1) : ℂ) * v (jointTranslate U (-step 1) a) +
      (arrow 0 a.1 (-step 0) : ℂ) * v (jointTranslate U (-step 0) a) := by
  filter_upwards [Lp.coeFn_smul (-(2 : ℂ)) (jointSkewPart D U v),
    Lp.coeFn_smul (2 : ℂ)⁻¹ (jointG D U v - jointGadjoint D U v),
    Lp.coeFn_sub (jointG D U v) (jointGadjoint D U v),
    coeFn_jointG D U v, coeFn_jointGadjoint D U v]
    with a hstream hhalf hsub hG hGa
  change (-(2 : ℂ) • jointSkewPart D U v) a = _
  rw [hstream]
  simp only [Pi.smul_apply, smul_eq_mul]
  change (-(2 : ℂ) * (((2 : ℂ)⁻¹ •
    (jointG D U v - jointGadjoint D U v)) a)) = _
  rw [hhalf]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hG, hGa]
  simp only [Fin.sum_univ_two, forwardRate, backwardRate, jointTranslate,
    arrow_translate, zero_add]
  ring_nf

/-- The datum forcing, retained as an environment observable on the joint
space rather than averaged over the offset. -/
noncomputable def jointFullForcing (D : StationaryModel) (U : Rect)
    (ξ : Axis → ℝ) : Lp ℂ 2 (jointLaw D U) :=
  environmentInclusion D U (D.fullForcing ξ)

lemma coeFn_jointFullForcing (D : StationaryModel) (U : Rect)
    (ξ : Axis → ℝ) :
    jointFullForcing D U ξ =ᵐ[jointLaw D U] fun a =>
      rawHeightForcingC (fun x => (normalizedHeight a.1 x : ℂ)) ξ := by
  filter_upwards [coeFn_environmentInclusion D U (D.fullForcing ξ),
    (SquareIce.InfiniteVolume.Auxiliary.measurePreserving_fst D
      (offsetLaw U)).quasiMeasurePreserving.ae
      (StationaryModel.coeFn_fullForcing_eq_rawHeightForcingC D ξ)] with a hinc hraw
  change environmentInclusion D U (D.fullForcing ξ) a = _
  rw [hinc, hraw]

/-- The complete omitted residual on joint `L²`, with the trial represented
in `L⁴` exactly as in the stationary stream estimates. -/
noncomputable def jointOmittedResidual (D : StationaryModel) (U : Rect)
    (ψ : StreamBoundedFace D) (ξ : Axis → ℝ)
    (u : Lp ℂ 4 (jointLaw D U)) : Lp ℂ 2 (jointLaw D U) :=
  (jointFullStream D U (jointFourToTwo D U u) -
      jointStreamOperator D U ψ (jointFourToTwo D U u)) +
    (jointFullForcing D U ξ - environmentInclusion D U (streamForcing D ψ ξ))

/-- The omitted channel is literally full-minus-cutoff stream and forcing. -/
theorem jointOmittedResidual_eq_actual_sub_cutoff (D : StationaryModel)
    (U : Rect) (ψ : StreamBoundedFace D) (ξ : Axis → ℝ)
    (u : Lp ℂ 4 (jointLaw D U)) :
    jointOmittedResidual D U ψ ξ u =
      ((jointFullStream D U (jointFourToTwo D U u) -
          jointStreamOperator D U ψ (jointFourToTwo D U u)) +
        (jointFullForcing D U ξ - environmentInclusion D U (streamForcing D ψ ξ))) :=
  rfl

/-- The literal scaled massive stream operator of the actual joint pair. -/
noncomputable def jointScaledStreamMassiveOperator (D : StationaryModel)
    (U : Rect) (m ν : ℝ) : Lp ℂ 2 (jointLaw D U) →L[ℂ] Lp ℂ 2 (jointLaw D U) :=
  (m : ℂ) • ContinuousLinearMap.id ℂ _ - (2 * ν : ℂ) • jointSymmetricPart D U +
    jointFullStream D U

/-- Operator-level factor-two dictionary for the scaled actual joint pair. -/
theorem jointScaledStreamMassiveOperator_two_lambda
    (D : StationaryModel) (U : Rect) {ν lambda : ℝ} (hν : 0 ≤ ν) :
    jointScaledStreamMassiveOperator D U (2 * lambda) ν =
      (2 : ℂ) • ((jointDissipativeSkewPair D U).scaleSymmetric ν hν).minus lambda := by
  unfold jointScaledStreamMassiveOperator jointFullStream
  simp only [SquareIce.Analysis.DissipativeSkewPair.minus,
    SquareIce.Analysis.DissipativeSkewPair.H,
    SquareIce.Analysis.DissipativeSkewPair.scaleSymmetric,
    jointDissipativeSkewPair]
  push_cast
  module

/-- The literal scaled residual of the actual joint dissipative/skew pair. -/
noncomputable def jointScaledStreamResidual (D : StationaryModel) (U : Rect)
    (m ν : ℝ) (ξ : Axis → ℝ) (u : Lp ℂ 2 (jointLaw D U)) :
    Lp ℂ 2 (jointLaw D U) :=
  jointScaledStreamMassiveOperator D U m ν u + jointFullForcing D U ξ

/-- At mass `2*lambda`, the scaled joint residual is twice the actual massive
resolvent residual with the exact common datum forcing. -/
theorem jointScaledStreamResidual_eq_two_actualResidual
    (D : StationaryModel) (U : Rect) {ν lambda : ℝ} (hν : 0 ≤ ν)
    (ξ : Axis → ℝ) (u : Lp ℂ 2 (jointLaw D U)) :
    jointScaledStreamResidual D U (2 * lambda) ν ξ u =
      (2 : ℂ) • (((jointDissipativeSkewPair D U).scaleSymmetric ν hν).minus
          lambda u - environmentInclusion D U (D.driftXi ξ)) := by
  have hforcing : jointFullForcing D U ξ =
      -(2 : ℂ) • environmentInclusion D U (D.driftXi ξ) := by
    unfold jointFullForcing
    rw [D.fullForcing_eq_neg_two_driftXi, map_smul]
  unfold jointScaledStreamResidual
  rw [jointScaledStreamMassiveOperator_two_lambda D U hν, hforcing]
  simp only [smul_apply, smul_sub]
  module

/-- Pointwise joint difference and current-divergence representatives. -/
lemma coeFn_jointDifference (D : StationaryModel) (U : Rect) (z : Lattice)
    (v : Lp ℂ 2 (jointLaw D U)) :
    jointDifference D U z v =ᵐ[jointLaw D U] fun a =>
      v (jointTranslate U z a) - v a := by
  change (jointTranslateL D U z v - v) =ᵐ[jointLaw D U] _
  filter_upwards [Lp.coeFn_sub (jointTranslateL D U z v) v,
    coeFn_jointTranslateL D U z v] with a hsub htrans
  rw [hsub]
  simp only [Pi.sub_apply, htrans]

lemma coeFn_jointCurrentDivergence (D : StationaryModel) (U : Rect)
    (Z0 Z1 : Lp ℂ 2 (jointLaw D U)) :
    jointCurrentDivergence D U Z0 Z1 =ᵐ[jointLaw D U] fun a =>
      (Z0 (jointTranslate U (-step 0) a) - Z0 a) +
        (Z1 (jointTranslate U (-step 1) a) - Z1 a) := by
  unfold jointCurrentDivergence
  filter_upwards [Lp.coeFn_add (jointDifference D U (-step 0) Z0)
      (jointDifference D U (-step 1) Z1),
    coeFn_jointDifference D U (-step 0) Z0,
    coeFn_jointDifference D U (-step 1) Z1] with a hadd h0 h1
  rw [hadd]
  simp only [Pi.add_apply]
  rw [h0, h1]

/-- Backward divergence of the forward gradient on joint `L²`. -/
noncomputable def jointForwardDivergence (D : StationaryModel) (U : Rect)
    (u : Lp ℂ 2 (jointLaw D U)) : Lp ℂ 2 (jointLaw D U) :=
  jointCurrentDivergence D U (jointDifference D U (step 0) u)
    (jointDifference D U (step 1) u)

/-- Minus twice the joint symmetric part is the literal backward divergence
of the forward gradient, with no face-map or projection premise. -/
theorem neg_two_jointSymmetricPart_eq_jointForwardDivergence
    (D : StationaryModel) (U : Rect) (u : Lp ℂ 2 (jointLaw D U)) :
    -(2 : ℂ) • jointSymmetricPart D U u = jointForwardDivergence D U u := by
  rw [jointSymmetricPart_eq_explicit]
  unfold jointForwardDivergence
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (-(2 : ℂ)) (jointExplicitSymmetric D U u),
    coeFn_jointExplicitSymmetric D U u,
    coeFn_jointCurrentDivergence D U (jointDifference D U (step 0) u)
      (jointDifference D U (step 1) u),
    (measurePreserving_jointTranslate D U (-step 0)).quasiMeasurePreserving.ae
      (coeFn_jointDifference D U (step 0) u),
    (measurePreserving_jointTranslate D U (-step 1)).quasiMeasurePreserving.ae
      (coeFn_jointDifference D U (step 1) u),
    coeFn_jointDifference D U (step 0) u,
    coeFn_jointDifference D U (step 1) u] with a hneg hS hdiv h0b h1b h0 h1
  rw [hneg]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hS, hdiv, h0b, h1b, h0, h1]
  simp only [← jointTranslate_add]
  simp only [add_neg_cancel, jointTranslate_zero, Fin.sum_univ_two]
  ring

/-- The scaled residual expanded into mass, forward-gradient divergence,
full stream, and datum forcing. -/
theorem jointScaledStreamResidual_eq_mass_forwardDivergence
    (D : StationaryModel) (U : Rect) (m ν : ℝ) (ξ : Axis → ℝ)
    (u : Lp ℂ 2 (jointLaw D U)) :
    jointScaledStreamResidual D U m ν ξ u =
      (m : ℂ) • u + (ν : ℂ) • jointForwardDivergence D U u +
        jointFullStream D U u + jointFullForcing D U ξ := by
  unfold jointScaledStreamResidual jointScaledStreamMassiveOperator
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  rw [show (2 * ν : ℂ) • jointSymmetricPart D U u =
      -(ν : ℂ) • (-(2 : ℂ) • jointSymmetricPart D U u) by module,
    neg_two_jointSymmetricPart_eq_jointForwardDivergence]
  module

/-- The tiled trial evaluates covariantly at every lattice point, outside one
common joint-null set. -/
lemma ae_tiledPotentialL2_translate (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∀ᵐ a ∂jointLaw D U, ∀ x : Lattice,
      tiledPotentialL2 D G U ν hν P 0 (jointTranslate U x a) =
        tiledPotentialComplex G U ν hν P a x := by
  rw [ae_all_iff]
  intro x
  have hLp : jointTranslateL D U x (tiledPotentialL2 D G U ν hν P 0) =
      tiledPotentialL2 D G U ν hν P x := by
    change jointTranslateLp D U 2 x (tiledPotentialL2 D G U ν hν P 0) = _
    simpa using jointTranslateLp_tiledPotentialL2 D G U ν hν P x 0
  filter_upwards [coeFn_jointTranslateL D U x (tiledPotentialL2 D G U ν hν P 0),
    coeFn_tiledPotentialL2 D G U ν hν P x] with a htrans hx
  rw [hLp] at htrans
  exact htrans.symm.trans hx

/-- Raw normalized-height form of the actual joint full stream. -/
theorem coeFn_jointFullStream_eq_rawDiagonalStreamC
    (D : StationaryModel) (U : Rect) (v : Lp ℂ 2 (jointLaw D U)) :
    jointFullStream D U v =ᵐ[jointLaw D U] fun a =>
      rawDiagonalStreamC (fun x => (normalizedHeight a.1 x : ℂ))
        (fun x => v (jointTranslate U x a)) := by
  filter_upwards [coeFn_jointFullStream_arrows D U v] with a ha
  rw [ha]
  have ha00 := (normalizedHeight_rep a.1 0).1
  have ha10 := (normalizedHeight_rep a.1 0).2
  have ha1m := (normalizedHeight_rep a.1 (-step 1)).2
  have ha0m := (normalizedHeight_rep a.1 (-step 0)).1
  have ha00C : (a.1.omega1 0 : ℂ) =
      (normalizedHeight a.1 0 : ℂ) - normalizedHeight a.1 (0 - step 1) := by
    exact_mod_cast ha00
  have ha10C : (a.1.omega2 0 : ℂ) =
      (normalizedHeight a.1 (0 - step 0) : ℂ) - normalizedHeight a.1 0 := by
    exact_mod_cast ha10
  have ha1mC : (a.1.omega2 (-step 1) : ℂ) =
      (normalizedHeight a.1 (-step 1 - step 0) : ℂ) -
        normalizedHeight a.1 (-step 1) := by
    exact_mod_cast ha1m
  have ha0mC : (a.1.omega1 (-step 0) : ℂ) =
      (normalizedHeight a.1 (-step 0) : ℂ) -
        normalizedHeight a.1 (-step 0 - step 1) := by
    exact_mod_cast ha0m
  simp only [rawDiagonalStreamC, arrow_zero, arrow_one]
  rw [ha00C, ha10C, ha1mC, ha0mC]
  have hzero : normalizedHeight a.1 0 = 0 := normalizedHeight_zero a.1
  simp [step, hzero]
  ring_nf

/-- Direct joint dictionary for the tiled finite-cutoff stream and forcing. -/
theorem joint_tiledCutoffStream_eq_streamOperator
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    jointCurrentDivergence D U
        ((tiledCorrectorStreamJointField G G U ν hν P 0).l2 D 0)
        ((tiledCorrectorStreamJointField G G U ν hν P 1).l2 D 0) +
      jointCurrentDivergence D U
        ((tiledDatumStreamJointField (U := U) G P 0).l2 D 0)
        ((tiledDatumStreamJointField (U := U) G P 1).l2 D 0) =
    jointStreamOperator D U (StationaryModel.cutoffFace D G)
        (tiledPotentialL2 D G U ν hν P 0) +
      environmentInclusion D U (streamForcing D (StationaryModel.cutoffFace D G)
        (fun i => (WithLp.fst P).ofLp i)) := by
  rw [← cutoffForcing_eq_actualStreamForcing]
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_add
      (jointCurrentDivergence D U
        ((tiledCorrectorStreamJointField G G U ν hν P 0).l2 D 0)
        ((tiledCorrectorStreamJointField G G U ν hν P 1).l2 D 0))
      (jointCurrentDivergence D U
        ((tiledDatumStreamJointField (U := U) G P 0).l2 D 0)
        ((tiledDatumStreamJointField (U := U) G P 1).l2 D 0)),
    Lp.coeFn_add
      (jointStreamOperator D U (StationaryModel.cutoffFace D G)
        (tiledPotentialL2 D G U ν hν P 0))
      (environmentInclusion D U (cutoffForcing D G (fun i => (WithLp.fst P).ofLp i))),
    coeFn_jointCurrentDivergence_jointField_l2 D
      (tiledCorrectorStreamJointField G G U ν hν P 0)
      (tiledCorrectorStreamJointField G G U ν hν P 1),
    coeFn_jointCurrentDivergence_jointField_l2 D
      (tiledDatumStreamJointField (U := U) G P 0)
      (tiledDatumStreamJointField (U := U) G P 1),
    coeFn_jointStreamOperator D U (StationaryModel.cutoffFace D G)
      (tiledPotentialL2 D G U ν hν P 0),
    coeFn_environmentInclusion D U
      (cutoffForcing D G (fun i => (WithLp.fst P).ofLp i)),
    ae_tiledPotentialL2_translate D G U ν hν P,
    (SquareIce.InfiniteVolume.Auxiliary.measurePreserving_fst D
      (offsetLaw U)).quasiMeasurePreserving.ae
      (coeFn_cutoffForcing D G (fun i => (WithLp.fst P).ofLp i))]
    with a hL hR hC hD hS hF ht hraw
  rw [hL, hR]
  simp only [Pi.add_apply]
  rw [hC, hD, hS, hF, hraw]
  simp only [StationaryModel.cutoffFace_translate]
  simp_rw [ht]
  rw [tiledCorrectorStream_jointDivergence_eq_raw,
    tiledDatumStream_jointDivergence_eq_raw]

/-- Exact truncated joint tiled corrector equation at the common datum. -/
theorem joint_tiledTruncatedScaledCorrector_eq
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (m ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (m : ℂ) • tiledPotentialL2 D G U ν hν P 0 +
        (ν : ℂ) • jointForwardDivergence D U (tiledPotentialL2 D G U ν hν P 0) +
      jointCurrentDivergence D U
        ((tiledCorrectorStreamJointField G G U ν hν P 0).l2 D 0)
        ((tiledCorrectorStreamJointField G G U ν hν P 1).l2 D 0) +
      jointCurrentDivergence D U
        ((tiledDatumStreamJointField (U := U) G P 0).l2 D 0)
        ((tiledDatumStreamJointField (U := U) G P 1).l2 D 0) =
    (m : ℂ) • tiledPotentialL2 D G U ν hν P 0 +
      (ν : ℂ) • jointCurrentDivergence D U
        ((tiledResidualZJointField G U ν hν P 0).l2 D 0)
        ((tiledResidualZJointField G U ν hν P 1).l2 D 0) := by
  have h := joint_tiled_fullScaledCorrector_eq D G G U m ν hν P
  have ho : jointCurrentDivergence D U
      ((tiledOmittedStreamJointField G G U ν hν P 0).l2 D 0)
      ((tiledOmittedStreamJointField G G U ν hν P 1).l2 D 0) = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_jointCurrentDivergence_jointField_l2 D
      (tiledOmittedStreamJointField G G U ν hν P 0)
      (tiledOmittedStreamJointField G G U ν hν P 1)] with a ha
    rw [ha]
    simp [jointFieldDivergenceValue, tiledOmittedStreamJointField_toFun,
      tiledOmittedStreamCurrentValue]
  rw [ho, add_zero] at h
  simpa only [jointForwardDivergence, jointDifference_tiledPotentialL2] using h

/-- **Actual residual `hdecomp` of the unprojected augmented tiled trial.**
The left side is the genuine joint massive residual. The right retains the
physical residual current and the actual full-minus-cutoff omitted residual,
with the trial's constructed joint `L⁴` representative. -/
theorem augmentedTiledTrial_jointScaledStreamResidual_hdecomp_omittedResidual
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (m : ℝ) :
    jointScaledStreamResidual D U m ν (fun i => (WithLp.fst P).ofLp i)
        (augmentedTiledTrial D G U ν hν P) =
      (m : ℂ) • augmentedTiledTrial D G U ν hν P +
        ((ν : ℂ) • jointCurrentDivergence D U
          ((tiledResidualZJointField G U ν hν P 0).l2 D 0)
          ((tiledResidualZJointField G U ν hν P 1).l2 D 0) +
        jointOmittedResidual D U (StationaryModel.cutoffFace D G)
          (fun i => (WithLp.fst P).ofLp i)
          (augmentedTiledTrialL4 D G U ν hν P)) := by
  have ht := joint_tiledTruncatedScaledCorrector_eq D G U m ν hν P
  have hd := joint_tiledCutoffStream_eq_streamOperator D G U ν hν P
  rw [jointScaledStreamResidual_eq_mass_forwardDivergence]
  unfold jointOmittedResidual
  rw [jointFourToTwo_augmentedTiledTrialL4]
  linear_combination (norm := module) ht - hd

/-- The same exact joint identity at the mass used by `ScaledResponseGate`. -/
theorem augmentedTiledTrial_jointScaledStreamResidual_hdecomp_two_lambda
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (lambda : ℝ) :
    jointScaledStreamResidual D U (2 * lambda) ν (fun i => (WithLp.fst P).ofLp i)
        (augmentedTiledTrial D G U ν hν P) =
      ((2 * lambda : ℝ) : ℂ) • augmentedTiledTrial D G U ν hν P +
        ((ν : ℂ) • jointCurrentDivergence D U
          ((tiledResidualZJointField G U ν hν P 0).l2 D 0)
          ((tiledResidualZJointField G U ν hν P 1).l2 D 0) +
        jointOmittedResidual D U (StationaryModel.cutoffFace D G)
          (fun i => (WithLp.fst P).ofLp i)
          (augmentedTiledTrialL4 D G U ν hν P)) := by
  exact augmentedTiledTrial_jointScaledStreamResidual_hdecomp_omittedResidual
    D G U ν hν P (2 * lambda)

end
end SquareIce.InfiniteVolume.StationaryCellTrial
