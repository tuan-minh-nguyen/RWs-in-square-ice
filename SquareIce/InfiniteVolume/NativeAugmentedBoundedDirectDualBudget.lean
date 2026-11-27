/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAugmentedBoundedTiledTrialU4
import SquareIce.InfiniteVolume.NativePhaseAugmentedN2DyadicBudget
import SquareIce.InfiniteVolume.JointCelmass2Comparison

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Direct bounded-augmented mass and omitted-stream dual budgets

The direct tiled representative is used on its literal carrier
`(law D).prod (offsetLaw U)`. Probability-Hölder converts its fourth moment
to a second moment. At `lambda*r²*s²=1`, this gives a constant mass bound,
while the omitted `L⁴` and datum-forcing `L²` dual terms retain their exact
`r*s`, `ν`, and `2*lambda` normalizations.

This is not a physical response theorem. In particular, the final scalar
obstruction shows that the U4-to-U2 step alone cannot supply the small common-
scale mass budget: a separate cell/Poincare (or stronger second-moment) input
is still required. No changing-cell `celiso`, small-defect asymptotic,
infinite-cutoff construction, or spectral inference is asserted.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectDualBudget

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response CellGrid.Rect

noncomputable section

local instance directDualOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

local instance directDualJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- The real direct tiled value belongs to `L⁴`, with no finite-range field. -/
theorem memLp_augmentedTiledPotentialValue_four
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    {μ : Measure (Ω × GridOffset U)} [IsFiniteMeasure μ]
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (x : Lattice) :
    MemLp (fun a => augmentedTiledPotentialValue G U ν hν P a x) 4 μ := by
  apply MemLp.of_bound
    (measurable_augmentedTiledPotentialValue G U ν hν P x).aestronglyMeasurable
    (augmentedLocalPotentialBound G U ν P)
  exact ae_of_all _ (fun a => norm_augmentedTiledPotentialValue_le G U ν hν P a x)

/-- Probability-Hölder controls the literal second stationary moment by the
squared norm of the direct `L⁴` representative on the same augmented law. -/
theorem integral_augmentedTiledPotential_sq_le_norm_L4_sq
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, augmentedTiledPotentialValue G U ν hν P a 0 ^ 2
      ∂(law D).prod (offsetLaw U)) ≤
    ‖augmentedTiledPotentialL4 G U ν hν P 0
      (μ := (law D).prod (offsetLaw U))‖ ^ 2 := by
  let f : (Ω × GridOffset U) → ℝ := fun a =>
    augmentedTiledPotentialValue G U ν hν P a 0
  have hf : MemLp f 4 ((law D).prod (offsetLaw U)) :=
    memLp_augmentedTiledPotentialValue_four G U ν hν P 0
  have hcs := integral_sq_le_sqrt_integral_four_mul_sqrt_measureReal_compl
    (μ := (law D).prod (offsetLaw U)) hf (G := ∅)
    MeasurableSet.empty (by simp)
  have hsecond : (∫ a, f a ^ 2 ∂(law D).prod (offsetLaw U)) ≤
      Real.sqrt (∫ a, f a ^ 4 ∂(law D).prod (offsetLaw U)) := by
    simpa using hcs
  rw [augmentedTiledPotentialL4_norm_sq D G U ν hν P]
  exact hsecond

/-- Square-cell normalized second-moment bound inherited from the actual U4
representative. The denominator is deliberately `r²*s²`, not `r²*s`. -/
theorem integral_augmentedTiledPotential_sq_div_le_of_square
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ s)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    (∫ a, augmentedTiledPotentialValue G U ν hν
      (FiniteCell.pair p (s • p)) a 0 ^ 2 ∂(law D).prod (offsetLaw U)) /
      (r ^ 2 * s ^ 2) ≤ 4 * correctorGradientConstant ν G.bound := by
  calc
    _ ≤ ‖augmentedTiledPotentialL4 G U ν hν (FiniteCell.pair p (s • p)) 0
        (μ := (law D).prod (offsetLaw U))‖ ^ 2 / (r ^ 2 * s ^ 2) := by
      exact div_le_div_of_nonneg_right
        (integral_augmentedTiledPotential_sq_le_norm_L4_sq D G U ν hν _)
        (by positivity)
    _ ≤ _ := augmentedTiledPotentialL4_hU4_of_square
      D G U ν hν hr hs hmr hsquare p hp

/-- At common scale the mass part of the direct trial dual budget is bounded
by the constant `4 * (4*Cν)`. This theorem makes no small-`d` claim. -/
theorem four_lambda_integral_augmentedTiledPotential_sq_le_commonScale
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s lambda r : ℝ} (hlambda : 0 < lambda)
    (hr : 0 < r) (hs : 1 ≤ s) (hscale : lambda * r ^ 2 * s ^ 2 = 1)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    4 * lambda * (∫ a, augmentedTiledPotentialValue G U ν hν
      (FiniteCell.pair p (s • p)) a 0 ^ 2 ∂(law D).prod (offsetLaw U)) ≤
      4 * (4 * correctorGradientConstant ν G.bound) := by
  let C := 4 * correctorGradientConstant ν G.bound
  let u2 := ∫ a, augmentedTiledPotentialValue G U ν hν
    (FiniteCell.pair p (s • p)) a 0 ^ 2 ∂(law D).prod (offsetLaw U)
  have hden : 0 < r ^ 2 * s ^ 2 := by positivity
  have hu2div : u2 / (r ^ 2 * s ^ 2) ≤ C :=
    integral_augmentedTiledPotential_sq_div_le_of_square
      D G U ν hν hr hs hmr hsquare p hp
  have hu2 : u2 ≤ C * (r ^ 2 * s ^ 2) :=
    (div_le_iff₀ hden).mp hu2div
  change 4 * lambda * u2 ≤ 4 * C
  calc
    4 * lambda * u2 ≤ 4 * lambda * (C * (r ^ 2 * s ^ 2)) := by
      exact mul_le_mul_of_nonneg_left hu2 (by positivity)
    _ = 4 * C * (lambda * r ^ 2 * s ^ 2) := by ring
    _ = 4 * C := by rw [hscale, mul_one]

/-- The two omitted-stream dual terms, with their exact common-scale factors.
`N4` and `N2` remain the actual supplied stream amplitudes; neither is set to
zero. -/
theorem augmentedDirect_dualStream_le_commonScale
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d lambda r B4 C2 N4 N2 : ℝ}
    (hr : 0 < r) (hs : 1 ≤ s) (hscale : lambda * r ^ 2 * s ^ 2 = 1)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hN4 : (256 / ν) * (r * s * N4) ^ 2 ≤ B4 * (s * d + s⁻¹))
    (hN2 : 4 * (r * s * N2) ^ 2 ≤ C2 * (s * d + s⁻¹)) :
    8 * (((4 * Real.sqrt 2 * N4 *
        ‖augmentedTiledPotentialL4 G U ν hν (FiniteCell.pair p (s • p)) 0
          (μ := (law D).prod (offsetLaw U))‖) ^ 2) / ν) +
      8 * ((2 * lambda)⁻¹ * N2 ^ 2) ≤
    ((4 * correctorGradientConstant ν G.bound) * B4 + C2) *
      (s * d + s⁻¹) := by
  let C := 4 * correctorGradientConstant ν G.bound
  let u4 := ‖augmentedTiledPotentialL4 G U ν hν
    (FiniteCell.pair p (s • p)) 0 (μ := (law D).prod (offsetLaw U))‖
  let T := s * d + s⁻¹
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hU4 : u4 ^ 2 / (r ^ 2 * s ^ 2) ≤ C :=
    augmentedTiledPotentialL4_hU4_of_square D G U ν hν hr hs hmr hsquare p hp
  have hC : 0 ≤ C :=
    mul_nonneg (by norm_num) (correctorGradientConstant_nonneg _ _)
  have hcoef : 0 ≤ (256 / ν) * (r * s * N4) ^ 2 := by positivity
  have hL4 : 8 * (((4 * Real.sqrt 2 * N4 * u4) ^ 2) / ν) ≤ (C * B4) * T := by
    rw [celmass2_L4_common_scale ν r s N4 u4 hr.ne' hs0.ne']
    calc
      (256 / ν) * (r * s * N4) ^ 2 * (u4 ^ 2 / (r ^ 2 * s ^ 2)) ≤
          (256 / ν) * (r * s * N4) ^ 2 * C :=
        mul_le_mul_of_nonneg_left hU4 hcoef
      _ ≤ (B4 * T) * C := mul_le_mul_of_nonneg_right hN4 hC
      _ = (C * B4) * T := by ring
  have hL2 : 8 * ((2 * lambda)⁻¹ * N2 ^ 2) ≤ C2 * T := by
    rw [celmass2_L2_common_scale hscale]
    exact hN2
  simpa only [C, T, u4, add_mul] using add_le_add hL4 hL2

/-- The combined direct mass and omitted-stream dual budget. The first term
on the right is constant; only the two omitted-stream contributions carry the
common defect factor `T = s*d+s⁻¹`. -/
theorem augmentedDirect_mass_add_dualStream_le_commonScale
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d lambda r B4 C2 N4 N2 : ℝ}
    (hlambda : 0 < lambda) (hr : 0 < r) (hs : 1 ≤ s)
    (hscale : lambda * r ^ 2 * s ^ 2 = 1)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hN4 : (256 / ν) * (r * s * N4) ^ 2 ≤ B4 * (s * d + s⁻¹))
    (hN2 : 4 * (r * s * N2) ^ 2 ≤ C2 * (s * d + s⁻¹)) :
    4 * lambda * (∫ a, augmentedTiledPotentialValue G U ν hν
        (FiniteCell.pair p (s • p)) a 0 ^ 2 ∂(law D).prod (offsetLaw U)) +
      (8 * (((4 * Real.sqrt 2 * N4 *
        ‖augmentedTiledPotentialL4 G U ν hν (FiniteCell.pair p (s • p)) 0
          (μ := (law D).prod (offsetLaw U))‖) ^ 2) / ν) +
        8 * ((2 * lambda)⁻¹ * N2 ^ 2)) ≤
    4 * (4 * correctorGradientConstant ν G.bound) +
      ((4 * correctorGradientConstant ν G.bound) * B4 + C2) *
        (s * d + s⁻¹) := by
  exact add_le_add
    (four_lambda_integral_augmentedTiledPotential_sq_le_commonScale
      D G U ν hν hlambda hr hs hscale hmr hsquare p hp)
    (augmentedDirect_dualStream_le_commonScale
      D G U ν hν hr hs hscale hmr hsquare p hp hN4 hN2)

/-- **Closed-form limitation of the U4-only mass estimate.** For every
positive `C,K` there are scalar common-scale data satisfying the normalized U4
bound for which no `K*(s*d+s⁻¹)` mass estimate holds. Taking `d=0` and large
`s` makes the right side arbitrarily small while the mass term stays `16*C`.
This does not obstruct a separate cell/Poincare second-moment estimate. -/
theorem exists_u4Only_commonScale_mass_budget_obstruction
    {C K : ℝ} (hC : 0 < C) (hK : 0 < K) :
    ∃ lambda r s d u2 : ℝ, 0 < lambda ∧ 0 < r ∧ 1 ≤ s ∧ 0 ≤ d ∧
      lambda * r ^ 2 * s ^ 2 = 1 ∧
      u2 / (r ^ 2 * s ^ 2) ≤ 4 * C ∧
      ¬ 4 * lambda * u2 ≤ K * (s * d + s⁻¹) := by
  let s : ℝ := 1 + K / (16 * C)
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs1 : 1 ≤ s := by
    have hnonneg : 0 ≤ K / (16 * C) := (div_pos hK (by positivity)).le
    dsimp [s]
    linarith
  have hdiv : 16 * C * (K / (16 * C)) = K := by field_simp
  have hsK : K < 16 * C * s := by
    dsimp [s]
    nlinarith
  refine ⟨(s ^ 2)⁻¹, 1, s, 0, 4 * C * s ^ 2, by positivity, by norm_num,
    hs1, by norm_num, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    nlinarith
  · have hmul := mul_lt_mul_of_pos_right hsK (inv_pos.mpr hs0)
    have hright : K * (s * 0 + s⁻¹) < 16 * C := by
      calc
        K * (s * 0 + s⁻¹) = K * s⁻¹ := by ring
        _ < (16 * C * s) * s⁻¹ := hmul
        _ = 16 * C := by field_simp
    have hleft : 4 * (s ^ 2)⁻¹ * (4 * C * s ^ 2) = 16 * C := by
      field_simp
      ring
    rw [hleft]
    exact not_le_of_gt hright

end

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectDualBudget

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectDualBudget

#check @directDualOffsetProbability
#check @directDualJointProbability
#check @memLp_augmentedTiledPotentialValue_four
#check @integral_augmentedTiledPotential_sq_le_norm_L4_sq
#check @integral_augmentedTiledPotential_sq_div_le_of_square
#check @four_lambda_integral_augmentedTiledPotential_sq_le_commonScale
#check @augmentedDirect_dualStream_le_commonScale
#check @augmentedDirect_mass_add_dualStream_le_commonScale
#check @exists_u4Only_commonScale_mass_budget_obstruction

#print axioms directDualOffsetProbability
#print axioms directDualJointProbability
#print axioms memLp_augmentedTiledPotentialValue_four
#print axioms integral_augmentedTiledPotential_sq_le_norm_L4_sq
#print axioms integral_augmentedTiledPotential_sq_div_le_of_square
#print axioms four_lambda_integral_augmentedTiledPotential_sq_le_commonScale
#print axioms augmentedDirect_dualStream_le_commonScale
#print axioms augmentedDirect_mass_add_dualStream_le_commonScale
#print axioms exists_u4Only_commonScale_mass_budget_obstruction
