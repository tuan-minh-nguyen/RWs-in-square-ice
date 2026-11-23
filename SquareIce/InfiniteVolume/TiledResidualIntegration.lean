import SquareIce.InfiniteVolume.ForwardCurrentHodge

/-!
# Faithful integration premises for the physical tiled residual

`TiledResidualDual` controls inverse-`H` energy on an *arbitrary* augmented
joint Hilbert space.  That cannot be used as a residual bound for the actual
full-plane generator.  The structure below isolates precisely the missing
arrow-only channel: a norm-one translation-equivariant linear projection which
identifies the tiled potential and the two literal tiled residual components.
No existence of this channel is asserted.

Under that compatibility and the literal scaled corrector equation, the actual
scaled-generator inverse-`H` residual is bounded by the exact tiled moments.
The omitted stream remains separate; a final theorem inserts the proved strong
commutator estimate.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

local instance tiledIntegrationFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

noncomputable section

/-- Exact missing channel from augmented joint `L²` to arrow-only full-plane
`L²`.  The physical equalities prevent a vacuous zero projection from giving a
corrector equation unless it genuinely satisfies that equation. -/
structure TiledResidualArrowBridge (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) where
  projection : Lp ℂ 2 (jointLaw D U) →L[ℂ] D.H
  projection_norm_le : ‖projection‖ ≤ 1
  commute_translate : ∀ z v, projection (jointTranslateL D U z v) =
    D.translateL z (projection v)
  trial : D.H
  trial_eq : projection (tiledPotentialL2 D G U ν hν Q 0) = trial
  residualZero : D.H
  residualOne : D.H
  residual_zero_eq : projection (tiledResidualZL2 D G U ν hν Q 0 0) = residualZero
  residual_one_eq : projection (tiledResidualZL2 D G U ν hν Q 1 0) = residualOne

namespace TiledResidualArrowBridge

variable {D : StationaryModel} {G : FiniteRangeFaceField} {U : Rect}
  {ν : ℝ} {hν : 0 < ν} {Q : Datum2}
  (B : TiledResidualArrowBridge D G U ν hν Q)

/-- A norm-one projection does not increase any tiled moment. -/
theorem norm_projection_apply (v : Lp ℂ 2 (jointLaw D U)) :
    ‖B.projection v‖ ≤ ‖v‖ := by
  calc
    ‖B.projection v‖ ≤ ‖B.projection‖ * ‖v‖ := B.projection.le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right B.projection_norm_le (norm_nonneg v)
    _ = ‖v‖ := one_mul _

/-- Equivarant projection identifies every forward tiled gradient with the
actual stationary difference of its trial. -/
theorem projection_tiledGradient (i : Axis) :
    B.projection (tiledGradientL2 D G U ν hν Q i 0) =
      D.difference (step i) B.trial := by
  rw [← jointDifference_tiledPotentialL2]
  simp [jointDifference, StationaryModel.difference, B.commute_translate, B.trial_eq]

/-- All four oriented gradient components are compatible with the arrow-only
full-plane face map, with exactly the same `faceScale` normalization. -/
theorem faceMap_trial_apply (k : Fin 4) :
    D.faceMap B.trial k =
      B.projection (jointFaceMap D U (tiledPotentialL2 D G U ν hν Q 0) k) := by
  rw [StationaryModel.faceMap_apply, jointFaceMap_apply]
  fin_cases k
  · change (SquareIce.Stream.faceScale : ℂ) • D.difference (step 0) B.trial =
      B.projection ((SquareIce.Stream.faceScale : ℂ) •
        jointDifference D U (step 0) (tiledPotentialL2 D G U ν hν Q 0))
    rw [map_smul, jointDifference_tiledPotentialL2, B.projection_tiledGradient]
  · change (SquareIce.Stream.faceScale : ℂ) •
        D.translateL (step 0) (D.difference (step 1) B.trial) =
      B.projection ((SquareIce.Stream.faceScale : ℂ) •
        jointTranslateL D U (step 0)
          (jointDifference D U (step 1) (tiledPotentialL2 D G U ν hν Q 0)))
    rw [map_smul, jointDifference_tiledPotentialL2, B.commute_translate,
      B.projection_tiledGradient]
  · change (-(SquareIce.Stream.faceScale : ℂ)) •
        D.translateL (step 1) (D.difference (step 0) B.trial) =
      B.projection ((-(SquareIce.Stream.faceScale : ℂ)) •
        jointTranslateL D U (step 1)
          (jointDifference D U (step 0) (tiledPotentialL2 D G U ν hν Q 0)))
    rw [map_smul, jointDifference_tiledPotentialL2, B.commute_translate,
      B.projection_tiledGradient]
  · change (-(SquareIce.Stream.faceScale : ℂ)) • D.difference (step 1) B.trial =
      B.projection ((-(SquareIce.Stream.faceScale : ℂ)) •
        jointDifference D U (step 1) (tiledPotentialL2 D G U ν hν Q 0))
    rw [map_smul, jointDifference_tiledPotentialL2, B.projection_tiledGradient]

/-- The actual trial gradient energy is dominated by the literal joint offset
energy; there is no additional factor from the four-component packing. -/
theorem faceMap_trial_norm_sq_le :
    ‖D.faceMap B.trial‖ ^ 2 ≤
      ‖jointFaceMap D U (tiledPotentialL2 D G U ν hν Q 0)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro k hk
  rw [B.faceMap_trial_apply]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (B.norm_projection_apply _)

end TiledResidualArrowBridge


namespace TiledResidualArrowBridge

variable {D : StationaryModel} {G : FiniteRangeFaceField} {U : Rect}
  {ν : ℝ} {hν : 0 < ν} {Q : Datum2}
  (B : TiledResidualArrowBridge D G U ν hν Q)

/-- Actual scaled-generator residual control from the literal physical tiled
potential and residual moments.  The corrector equation is an explicit premise,
not inferred from joint-space `hMinusEnergy`. -/
theorem two_scaled_hMinusEnergy_actualResidual_le
    {lambda : ℝ} (hlambda : 0 < lambda) (xi : Axis → ℝ) (w : D.H)
    (hdecomp : D.scaledStreamResidual (2 * lambda) ν xi B.trial =
        ((2 * lambda : ℝ) : ℂ) • B.trial +
          ((ν : ℂ) • forwardDivergence D B.residualZero B.residualOne + w)) :
    2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hMinusEnergy hlambda
        ((D.dissipativeSkewPair.scaleSymmetric ν hν.le).minus lambda B.trial -
          D.driftXi xi) ≤
      2 * (2 * lambda) *
          (∫ a, (tiledPotentialValue G U ν hν Q a 0) ^ 2 ∂jointLaw D U) +
        8 * ν * ((∫ a, (tiledResidualZValue G U ν hν Q 0 a 0) ^ 2
          ∂jointLaw D U) + ∫ a, (tiledResidualZValue G U ν hν Q 1 a 0) ^ 2
          ∂jointLaw D U) +
        4 * D.scaledStreamDualEnergy hν.le
          (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda) w := by
  have h := D.two_scaled_hMinusEnergy_actualResidual_le_of_forwardCurrent
    hν hlambda xi B.trial w B.residualZero B.residualOne hdecomp
  have hu := B.norm_projection_apply (tiledPotentialL2 D G U ν hν Q 0)
    |> (fun hh => by rw [B.trial_eq] at hh; exact hh)
  have hz0 := B.norm_projection_apply (tiledResidualZL2 D G U ν hν Q 0 0)
    |> (fun hh => by rw [B.residual_zero_eq] at hh; exact hh)
  have hz1 := B.norm_projection_apply (tiledResidualZL2 D G U ν hν Q 1 0)
    |> (fun hh => by rw [B.residual_one_eq] at hh; exact hh)
  have hu2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hu
  have hz02 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hz0
  have hz12 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hz1
  calc
    _ ≤ 2 * (2 * lambda) * ‖B.trial‖ ^ 2 +
        8 * ν * (‖B.residualZero‖ ^ 2 + ‖B.residualOne‖ ^ 2) +
        4 * D.scaledStreamDualEnergy hν.le
          (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda) w := h
    _ ≤ 2 * (2 * lambda) * ‖tiledPotentialL2 D G U ν hν Q 0‖ ^ 2 +
        8 * ν * (‖tiledResidualZL2 D G U ν hν Q 0 0‖ ^ 2 +
          ‖tiledResidualZL2 D G U ν hν Q 1 0‖ ^ 2) +
        4 * D.scaledStreamDualEnergy hν.le
          (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda) w := by
      nlinarith
    _ = _ := by rw [norm_tiledPotentialL2_sq, norm_tiledResidualZL2_sq,
      norm_tiledResidualZL2_sq]

/-- The same physical residual estimate after inserting the exact strong
three-commutator omitted-stream term. -/
theorem two_scaled_hMinusEnergy_actualResidual_le_omittedStream
    {lambda : ℝ} (hlambda : 0 < lambda) (xi : Axis → ℝ)
    (psi : StreamBoundedFace D) (u4 : Lp ℂ 4 D.π)
    (hdecomp : D.scaledStreamResidual (2 * lambda) ν xi B.trial =
        ((2 * lambda : ℝ) : ℂ) • B.trial +
          ((ν : ℂ) • forwardDivergence D B.residualZero B.residualOne +
            streamOperator D psi (fourToTwo D u4))) :
    2 * (D.dissipativeSkewPair.scaleSymmetric ν hν.le).hMinusEnergy hlambda
        ((D.dissipativeSkewPair.scaleSymmetric ν hν.le).minus lambda B.trial -
          D.driftXi xi) ≤
      2 * (2 * lambda) *
          (∫ a, (tiledPotentialValue G U ν hν Q a 0) ^ 2 ∂jointLaw D U) +
        8 * ν * ((∫ a, (tiledResidualZValue G U ν hν Q 0 a 0) ^ 2
          ∂jointLaw D U) + ∫ a, (tiledResidualZValue G U ν hν Q 1 a 0) ^ 2
          ∂jointLaw D U) +
        4 * (((16 * Real.sqrt 2 * streamDFaceNorm D psi * ‖u4‖) ^ 2) / ν) := by
  have h := B.two_scaled_hMinusEnergy_actualResidual_le hlambda xi
    (streamOperator D psi (fourToTwo D u4)) hdecomp
  have hw := D.scaledStreamDualEnergy_streamOperator_second psi hν
    (mul_pos (by norm_num : (0 : ℝ) < 2) hlambda) u4
  nlinarith

end TiledResidualArrowBridge

end
end SquareIce.InfiniteVolume.StationaryCellTrial

#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge.norm_projection_apply
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge.projection_tiledGradient
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge.faceMap_trial_apply
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge.faceMap_trial_norm_sq_le
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge.two_scaled_hMinusEnergy_actualResidual_le
#print axioms SquareIce.InfiniteVolume.StationaryCellTrial.TiledResidualArrowBridge.two_scaled_hMinusEnergy_actualResidual_le_omittedStream
