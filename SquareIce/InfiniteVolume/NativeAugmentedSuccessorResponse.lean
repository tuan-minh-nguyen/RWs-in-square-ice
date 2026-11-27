/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAugmentedBoundedCellResponse

set_option maxHeartbeats 800000

/-!
# Successor corrector response on the bounded augmented carrier

This file instantiates the subtracted minimizer system and retains the mixed
second moments of the actual successor-minus-predecessor Dirichlet gradient.
The constant-competitor bounds on the bounded augmented carrier discharge all
integrability hypotheses. A translated-cell observable identity gives the
same response moment at every lattice anchor.

No `celiso`, matrix ordering, changing-scale law, or physical-response identity
is asserted.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.SuccessorResponse

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeTiledTrialU4
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response CellGrid.Rect

noncomputable section

local instance augSuccEdgeMeasurableSpace (U : Rect) :
    MeasurableSpace (Rect.EdgeField U) := borel _
local instance augSuccEdgeBorelSpace (U : Rect) : BorelSpace (Rect.EdgeField U) := ⟨rfl⟩
local instance augSuccNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance augSuccNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance augSuccOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance augSuccJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- The second Dirichlet-gradient moment of an actual minimizer difference. -/
def cellDirichletDifferenceIntegral {α : Type*} [MeasurableSpace α]
    (U : Rect) (g₀ g₁ : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) : ℝ :=
  ∫ b, ‖Rect.dirichletGradient U
    (localPotential U ν hν (g₁ b) Q - localPotential U ν hν (g₀ b) Q)‖ ^ 2 ∂μ

/-- Exact gradient polarization for an actual minimizer difference. Both old
and new second moments and their mixed moment are retained. -/
theorem cellDirichletDifferenceIntegral_eq
    {α : Type*} [MeasurableSpace α]
    (U : Rect) (g₀ g₁ : α → Rect.Face U → ℝ) (μ : Measure α)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    (hG₀ : Integrable (fun b => ‖Rect.dirichletGradient U
      (localPotential U ν hν (g₀ b) Q)‖ ^ 2) μ)
    (hG₁ : Integrable (fun b => ‖Rect.dirichletGradient U
      (localPotential U ν hν (g₁ b) Q)‖ ^ 2) μ)
    (hGc : Integrable (fun b => inner ℝ
      (Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q))
      (Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q))) μ) :
    cellDirichletDifferenceIntegral U g₀ g₁ μ ν hν Q =
      (∫ b, ‖Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q)‖ ^ 2 ∂μ) +
      (∫ b, ‖Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q)‖ ^ 2 ∂μ) -
      2 * (∫ b, inner ℝ
        (Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q))
        (Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q)) ∂μ) := by
  unfold cellDirichletDifferenceIntegral
  have hG : (fun b => ‖Rect.dirichletGradient U
      (localPotential U ν hν (g₁ b) Q - localPotential U ν hν (g₀ b) Q)‖ ^ 2) =
      (fun b => ‖Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q)‖ ^ 2 -
        2 * inner ℝ
          (Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q))
          (Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q)) +
        ‖Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q)‖ ^ 2) := by
    funext b
    exact norm_dirichletGradient_sub_sq U _ _
  rw [hG]
  calc
    _ = (∫ b, ‖Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q)‖ ^ 2 -
        2 * inner ℝ
          (Rect.dirichletGradient U (localPotential U ν hν (g₁ b) Q))
          (Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q)) ∂μ) +
        (∫ b, ‖Rect.dirichletGradient U (localPotential U ν hν (g₀ b) Q)‖ ^ 2 ∂μ) :=
      integral_add (hG₁.sub (hGc.const_mul 2)) hG₀
    _ = _ := by
      rw [integral_sub hG₁ (hGc.const_mul 2), integral_const_mul]
      ring

/-- Uniform second-power constant-competitor estimate for an arbitrary tilted
bounded augmented cell datum. -/
theorem augmentedDirichletGradient_sq_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) (a : Ω × GridOffset U) (x : Lattice) :
    ‖Rect.dirichletGradient U (localPotential U ν hν
      (augmentedCellFaceData G U a x) Q)‖ ^ 2 ≤
      correctorGradientConstant ν G.bound * ‖Q‖ ^ 2 := by
  rw [dirichletGradient_localPotential_eq_celmassG]
  exact celmassG_norm_sq_le_correctorGradientConstant U _
    (abs_augmentedCellFaceData_le G U a x) ν hν Q

/-- The arbitrary-tilt second gradient moment is measurable. -/
theorem measurable_augmentedDirichletGradient_sq
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    Measurable (fun a : Ω × GridOffset U =>
      ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) Q)‖ ^ 2) := by
  exact (continuous_norm.pow 2).measurable.comp
    (measurable_augmentedDirichletGradient G U ν hν Q)

/-- The arbitrary-tilt second gradient moment is integrable on the literal
augmented product law. -/
theorem integrable_augmentedDirichletGradient_sq
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    Integrable (fun a : Ω × GridOffset U =>
      ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) Q)‖ ^ 2)
      ((law D).prod (offsetLaw U)) := by
  apply Integrable.of_bound
    (measurable_augmentedDirichletGradient_sq G U ν hν Q).aestronglyMeasurable
    (correctorGradientConstant ν G.bound * ‖Q‖ ^ 2)
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact augmentedDirichletGradient_sq_le G U ν hν Q a 0

/-- Joint measurability of the mixed second Dirichlet-gradient moment of two
bounded augmented fields. -/
theorem measurable_augmentedDirichletGradient_inner
    (G₀ G₁ : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    Measurable (fun a : Ω × GridOffset U => inner ℝ
      (Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G₁ U a 0) Q))
      (Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G₀ U a 0) Q))) := by
  exact continuous_inner.measurable.comp
    ((measurable_augmentedDirichletGradient G₁ U ν hν Q).prodMk
      (measurable_augmentedDirichletGradient G₀ U ν hν Q))

/-- The mixed old/new second gradient moment is integrable. No cross-field
independence or multiplicativity assumption is used. -/
theorem integrable_augmentedDirichletGradient_inner
    (D : StationaryModel) (G₀ G₁ : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    Integrable (fun a : Ω × GridOffset U => inner ℝ
      (Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G₁ U a 0) Q))
      (Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G₀ U a 0) Q)))
      ((law D).prod (offsetLaw U)) := by
  apply Integrable.of_bound
    (measurable_augmentedDirichletGradient_inner G₀ G₁ U ν hν Q).aestronglyMeasurable
    ((correctorGradientConstant ν G₁.bound + correctorGradientConstant ν G₀.bound) *
      ‖Q‖ ^ 2)
  filter_upwards with a
  have h₀ := augmentedDirichletGradient_sq_le G₀ U ν hν Q a 0
  have h₁ := augmentedDirichletGradient_sq_le G₁ U ν hν Q a 0
  have hi := abs_real_inner_le_norm
    (Rect.dirichletGradient U (localPotential U ν hν
      (augmentedCellFaceData G₁ U a 0) Q))
    (Rect.dirichletGradient U (localPotential U ν hν
      (augmentedCellFaceData G₀ U a 0) Q))
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G₁ U a 0) Q)‖ *
        ‖Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G₀ U a 0) Q)‖ := hi
    _ ≤ ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G₁ U a 0) Q)‖ ^ 2 +
        ‖Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G₀ U a 0) Q)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G₁ U a 0) Q)‖ -
        ‖Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G₀ U a 0) Q)‖)]
    _ ≤ _ := by nlinarith

/-- Second-power bound for the difference of two actual Dirichlet gradients. -/
theorem augmentedDirichletGradient_sub_sq_le
    (G₀ G₁ : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) (a : Ω × GridOffset U) :
    ‖Rect.dirichletGradient U
      (localPotential U ν hν (augmentedCellFaceData G₁ U a 0) Q -
        localPotential U ν hν (augmentedCellFaceData G₀ U a 0) Q)‖ ^ 2 ≤
      2 * (correctorGradientConstant ν G₁.bound +
        correctorGradientConstant ν G₀.bound) * ‖Q‖ ^ 2 := by
  rw [map_sub]
  have h₀ := augmentedDirichletGradient_sq_le G₀ U ν hν Q a 0
  have h₁ := augmentedDirichletGradient_sq_le G₁ U ν hν Q a 0
  calc
    ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G₁ U a 0) Q) -
      Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G₀ U a 0) Q)‖ ^ 2 ≤
        (‖Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G₁ U a 0) Q)‖ +
        ‖Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G₀ U a 0) Q)‖) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    _ ≤ 2 * (‖Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G₁ U a 0) Q)‖ ^ 2 +
        ‖Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G₀ U a 0) Q)‖ ^ 2) := add_sq_le
    _ ≤ _ := by nlinarith

/-- The successor-gradient second moment is measurable. -/
theorem measurable_augmentedDirichletGradient_sub_sq
    (G₀ G₁ : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    Measurable (fun a : Ω × GridOffset U => ‖Rect.dirichletGradient U
      (localPotential U ν hν (augmentedCellFaceData G₁ U a 0) Q -
        localPotential U ν hν (augmentedCellFaceData G₀ U a 0) Q)‖ ^ 2) := by
  have heq : (fun a : Ω × GridOffset U => ‖Rect.dirichletGradient U
      (localPotential U ν hν (augmentedCellFaceData G₁ U a 0) Q -
        localPotential U ν hν (augmentedCellFaceData G₀ U a 0) Q)‖ ^ 2) =
      (fun a => ‖Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G₁ U a 0) Q) -
        Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G₀ U a 0) Q)‖ ^ 2) := by
    funext a
    rw [map_sub]
  rw [heq]
  exact (continuous_norm.pow 2).measurable.comp
    ((measurable_augmentedDirichletGradient G₁ U ν hν Q).sub
      (measurable_augmentedDirichletGradient G₀ U ν hν Q))

/-- The integrated successor-gradient moment is finite with an explicit bound
in terms of the two bounded-field amplitudes and the tilt norm. -/
theorem cellDirichletDifferenceIntegral_augmented_le
    (D : StationaryModel) (G₀ G₁ : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    cellDirichletDifferenceIntegral U
      (fun a : Ω × GridOffset U => augmentedCellFaceData G₀ U a 0)
      (fun a => augmentedCellFaceData G₁ U a 0)
      ((law D).prod (offsetLaw U)) ν hν Q ≤
      2 * (correctorGradientConstant ν G₁.bound +
        correctorGradientConstant ν G₀.bound) * ‖Q‖ ^ 2 := by
  unfold cellDirichletDifferenceIntegral
  have hi : Integrable (fun a : Ω × GridOffset U => ‖Rect.dirichletGradient U
      (localPotential U ν hν (augmentedCellFaceData G₁ U a 0) Q -
        localPotential U ν hν (augmentedCellFaceData G₀ U a 0) Q)‖ ^ 2)
      ((law D).prod (offsetLaw U)) := by
    apply Integrable.of_bound
      (measurable_augmentedDirichletGradient_sub_sq G₀ G₁ U ν hν Q).aestronglyMeasurable
      (2 * (correctorGradientConstant ν G₁.bound +
        correctorGradientConstant ν G₀.bound) * ‖Q‖ ^ 2)
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact augmentedDirichletGradient_sub_sq_le G₀ G₁ U ν hν Q a
  calc
    _ ≤ ∫ _a : Ω × GridOffset U,
        2 * (correctorGradientConstant ν G₁.bound +
          correctorGradientConstant ν G₀.bound) * ‖Q‖ ^ 2
        ∂((law D).prod (offsetLaw U)) := by
      apply integral_mono hi (integrable_const _)
      exact fun a => augmentedDirichletGradient_sub_sq_le G₀ G₁ U ν hν Q a
    _ = _ := by simp

/-- Fully discharged integrated polarization for any pair of bounded augmented
fields on the canonical product law. -/
theorem cellDirichletDifferenceIntegral_augmented_eq
    (D : StationaryModel) (G₀ G₁ : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    cellDirichletDifferenceIntegral U
      (fun a : Ω × GridOffset U => augmentedCellFaceData G₀ U a 0)
      (fun a => augmentedCellFaceData G₁ U a 0)
      ((law D).prod (offsetLaw U)) ν hν Q =
      (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G₁ U a 0) Q)‖ ^ 2
        ∂((law D).prod (offsetLaw U))) +
      (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G₀ U a 0) Q)‖ ^ 2
        ∂((law D).prod (offsetLaw U))) -
      2 * (∫ a, inner ℝ
        (Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G₁ U a 0) Q))
        (Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData G₀ U a 0) Q))
        ∂((law D).prod (offsetLaw U))) := by
  exact cellDirichletDifferenceIntegral_eq U _ _ _ ν hν Q
    (integrable_augmentedDirichletGradient_sq D G₀ U ν hν Q)
    (integrable_augmentedDirichletGradient_sq D G₁ U ν hν Q)
    (integrable_augmentedDirichletGradient_inner D G₀ G₁ U ν hν Q)

/-- Simultaneous environment/phase/offset translation as a measurable
equivalence. The inverse is translation by the negative lattice vector. -/
def augmentedJointTranslateEquiv (D : StationaryModel) (U : Rect) (z : Lattice) :
    (Ω × GridOffset U) ≃ᵐ (Ω × GridOffset U) where
  toFun := augmentedJointTranslate U z
  invFun := augmentedJointTranslate U (-z)
  left_inv a := by
    rcases a with ⟨a, θ⟩
    apply Prod.ext
    · change augTranslate (-z) (augTranslate z a) = a
      rw [← augTranslate_add]
      simp
    · change θ - offsetCast U z - offsetCast U (-z) = θ
      rw [show offsetCast U (-z) = -offsetCast U z by
        ext <;> simp [offsetCast]]
      abel
  right_inv a := by
    rcases a with ⟨a, θ⟩
    apply Prod.ext
    · change augTranslate z (augTranslate (-z) a) = a
      rw [← augTranslate_add]
      simp
    · change θ - offsetCast U (-z) - offsetCast U z = θ
      rw [show offsetCast U (-z) = -offsetCast U z by
        ext <;> simp [offsetCast]]
      abel
  measurable_toFun := (measurePreserving_augmentedCellJointTranslate D U z).measurable
  measurable_invFun := (measurePreserving_augmentedCellJointTranslate D U (-z)).measurable

/-- Simultaneous translation fixes every scalar observable of a pair of actual
bounded augmented cell data. -/
theorem integral_augmentedCellPairObservable_translate
    (D : StationaryModel) (G₀ G₁ : AugmentedBoundedCovariantFaceField)
    (U : Rect) (Φ : (Rect.Face U → ℝ) → (Rect.Face U → ℝ) → ℝ) (z : Lattice) :
    (∫ a, Φ (augmentedCellFaceData G₀ U a z) (augmentedCellFaceData G₁ U a z)
      ∂((law D).prod (offsetLaw U))) =
    ∫ a, Φ (augmentedCellFaceData G₀ U a 0) (augmentedCellFaceData G₁ U a 0)
      ∂((law D).prod (offsetLaw U)) := by
  calc
    _ = ∫ a, Φ
        (augmentedCellFaceData G₀ U (augmentedJointTranslate U z a) 0)
        (augmentedCellFaceData G₁ U (augmentedJointTranslate U z a) 0)
        ∂((law D).prod (offsetLaw U)) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => by
        have h₀ := augmentedCellFaceData_translate G₀ U z z a
        have h₁ := augmentedCellFaceData_translate G₁ U z z a
        simp only [sub_self] at h₀ h₁
        dsimp only
        exact congrArg₂ Φ h₀.symm h₁.symm)
    _ = _ := MeasurePreserving.integral_comp'
      (f := augmentedJointTranslateEquiv D U z)
      (measurePreserving_augmentedCellJointTranslate D U z)
      (fun a => Φ (augmentedCellFaceData G₀ U a 0) (augmentedCellFaceData G₁ U a 0))

/-- The actual corrector-difference response is stationary at every anchor;
no integrability hypothesis is needed for this measure-preserving identity. -/
theorem cellDirichletDifferenceIntegral_augmented_translate
    (D : StationaryModel) (G₀ G₁ : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) (z : Lattice) :
    cellDirichletDifferenceIntegral U
      (fun a : Ω × GridOffset U => augmentedCellFaceData G₀ U a z)
      (fun a => augmentedCellFaceData G₁ U a z)
      ((law D).prod (offsetLaw U)) ν hν Q =
    cellDirichletDifferenceIntegral U
      (fun a : Ω × GridOffset U => augmentedCellFaceData G₀ U a 0)
      (fun a => augmentedCellFaceData G₁ U a 0)
      ((law D).prod (offsetLaw U)) ν hν Q := by
  exact integral_augmentedCellPairObservable_translate D G₀ G₁ U
    (fun g₀ g₁ => ‖Rect.dirichletGradient U
      (localPotential U ν hν g₁ Q - localPotential U ν hν g₀ Q)‖ ^ 2) z

/-- The subtracted weak Euler equation on the literal native augmented cutoff
fields. The source uses the old minimizer and the new normalized band. -/
theorem cumulativeAugmentedSuccessor_minimizer_euler
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (a : Ω × GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2)
    (v : PairSpace (Rect.EdgeField U))
    (hv : v ∈ pairSubspace (Rect.potZero U) (Rect.solZero U)) :
    let g₀ := augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a x
    let gb := normalizedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite (N + 1))
      a.1.2 U a.2 x a.1.1
    let K₀ := Rect.streamOperator U g₀
    let Kb := Rect.streamOperator U gb
    inner ℝ v
      (cellOperator ν (K₀ + Kb)
          (localPrimalMinimizer U ν hν
              (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a x) Q -
            localPrimalMinimizer U ν hν g₀ Q) +
        bandMinimizerSource ν K₀ Kb (localPrimalMinimizer U ν hν g₀ Q)) = 0 := by
  simpa only [augmentedCellFaceData_cumulative] using
    (cumulativeSuccessor_minimizer_euler D hfinite N U a x ν hν Q v hv)

/-- The exact mean-current increment between two arbitrary bounded augmented
cell responses is zero for each fixed tilt. -/
theorem integral_augmentedLocalFlux_sub_mean
    {U : Rect} {μ : Measure (Ω × GridOffset U)} [IsProbabilityMeasure μ]
    (G₀ G₁ : AugmentedBoundedCovariantFaceField) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    (∫ a, datumMean U (localFlux U ν hν (augmentedCellFaceData G₁ U a 0) Q) ∂μ) -
      (∫ a, datumMean U (localFlux U ν hν (augmentedCellFaceData G₀ U a 0) Q) ∂μ) = 0 := by
  rw [integral_augmentedLocalFlux_mean G₁ ν hν Q,
    integral_augmentedLocalFlux_mean G₀ ν hν Q, sub_self]

/-- Literal native successor version of the zero-mean-current identity. -/
theorem integral_cumulativeAugmentedSuccessorLocalFlux_sub_mean
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    (∫ a, datumMean U (localFlux U ν hν
      (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a 0) Q)
      ∂((law D).prod (offsetLaw U))) -
    (∫ a, datumMean U (localFlux U ν hν
      (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0) Q)
      ∂((law D).prod (offsetLaw U))) = 0 := by
  exact integral_augmentedLocalFlux_sub_mean
    (cumulativeAugmentedFaceField D hfinite N)
    (cumulativeAugmentedFaceField D hfinite (N + 1)) ν hν Q

/-- Literal native successor gradient polarization and its explicit finite
budget. The conclusion is only a finite-cutoff second-moment statement. -/
theorem cumulativeAugmentedSuccessor_response_package
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (U : Rect) (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    (cellDirichletDifferenceIntegral U
      (fun a : Ω × GridOffset U =>
        augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0)
      (fun a => augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a 0)
      ((law D).prod (offsetLaw U)) ν hν Q =
      (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a 0) Q)‖ ^ 2
        ∂((law D).prod (offsetLaw U))) +
      (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0) Q)‖ ^ 2
        ∂((law D).prod (offsetLaw U))) -
      2 * (∫ a, inner ℝ
        (Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a 0) Q))
        (Rect.dirichletGradient U (localPotential U ν hν
          (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0) Q))
        ∂((law D).prod (offsetLaw U)))) ∧
    (cellDirichletDifferenceIntegral U
      (fun a : Ω × GridOffset U =>
        augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite N) U a 0)
      (fun a => augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite (N + 1)) U a 0)
      ((law D).prod (offsetLaw U)) ν hν Q ≤
      2 * (correctorGradientConstant ν (cumulativeAugmentedFaceField D hfinite (N + 1)).bound +
        correctorGradientConstant ν (cumulativeAugmentedFaceField D hfinite N).bound) * ‖Q‖ ^ 2) := by
  constructor
  · exact cellDirichletDifferenceIntegral_augmented_eq D _ _ U ν hν Q
  · exact cellDirichletDifferenceIntegral_augmented_le D _ _ U ν hν Q

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.SuccessorResponse
