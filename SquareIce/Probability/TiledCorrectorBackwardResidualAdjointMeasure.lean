/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorBackwardResidualAdjointPrefix

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Restricted-count adjoint prefix measures and integral transports

The ordinary clock prefix of the adjoint fixed-time law has the same restricted
exponential law produced by reversal of the original prefix.  Retaining both
finite states and finite choices gives a common data space for residual and
bracket integrands.  All integral transports below are count-by-count changes
of variables only; none asserts a stratumwise second-moment/bracket identity.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- The finite state path together with its finite choice history. -/
def qfbFinitePathChoiceMark (U : Rect) (a : Environment × GridOffset U)
    (start : Lattice) (k : ℕ) (C : ℕ → Choice) :
    (Fin (k + 2) → Environment × GridOffset U) × (Fin (k + 1) → Choice) :=
  (qfbFiniteStatePath U a start C (k + 1), fun j => C j.1)

/-- The choice-retaining finite mark is measurable. -/
theorem measurable_qfbFinitePathChoiceMark (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    Measurable (qfbFinitePathChoiceMark U a start k) := by
  apply Measurable.prodMk
  · unfold qfbFiniteStatePath
    apply measurable_pi_lambda
    intro j
    exact measurable_tiledSkeletonProcess_at U a start j.1
  · apply measurable_pi_lambda
    intro j
    exact measurable_pi_apply j.1

/-- Ordinary clock prefix and choice-retaining finite path data on the
adjoint path. -/
def qfbFiniteClockPathChoiceData (U : Rect) (a : Environment × GridOffset U)
    (start : Lattice) (k : ℕ) (z : QuenchedSpace) :
    ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice)) :=
  (rateTwoClockPrefix k z.1, qfbFinitePathChoiceMark U a start k z.2)

/-- The common finite-data observation is measurable. -/
theorem measurable_qfbFiniteClockPathChoiceData (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    Measurable (qfbFiniteClockPathChoiceData U a start k) := by
  exact ((measurable_rateTwoClockPrefix k).comp measurable_fst).prodMk
    ((measurable_qfbFinitePathChoiceMark U a start k).comp measurable_snd)

/-- On a positive-count stratum, the adjoint law's ordinary clock prefix and
finite path/choice mark have the exact restricted product law. -/
theorem map_qfbFiniteClockPathChoiceData_adjoint_restrict_count (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) (T : ℝ) :
    ((qfbAdjointClockSkeletonLaw U a start).restrict
      {z | (realizedJumpClock z.1).count T = k + 1}).map
        (qfbFiniteClockPathChoiceData U a start k) =
      ((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod
        ((qfbAdjointSkeletonLaw U a start).map
          (qfbFinitePathChoiceMark U a start k)) := by
  let A : Set RateTwoClockSpace := {g | (realizedJumpClock g).count T = k + 1}
  have hset : {z : QuenchedSpace | (realizedJumpClock z.1).count T = k + 1} =
      A ×ˢ (univ : Set (ℕ → Choice)) := by
    ext z
    simp only [A, mem_ofPred_eq, mem_prod, mem_univ, and_true]
  change ((rateTwoGapLaw.prod (qfbAdjointSkeletonLaw U a start)).restrict
    {z | (realizedJumpClock z.1).count T = k + 1}).map
      (qfbFiniteClockPathChoiceData U a start k) = _
  rw [hset, ← Measure.prod_restrict, Measure.restrict_univ]
  change ((rateTwoGapLaw.restrict A).prod (qfbAdjointSkeletonLaw U a start)).map
    (Prod.map (rateTwoClockPrefix k) (qfbFinitePathChoiceMark U a start k)) = _
  rw [← Measure.map_prod_map _ _ (measurable_rateTwoClockPrefix k)
    (measurable_qfbFinitePathChoiceMark U a start k),
    map_rateTwoClockPrefix_restrict_count]

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Compensated adjoint residual evaluated on the common finite clock/state/
choice data. -/
def qfbAdjointResidualOnPrefix (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ) {k : ℕ} (T : ℝ)
    (w : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice))) : ℝ :=
  qfbFiniteAdjointResidualOnPath V w.2.1 w.2.2 (clippedHoldingTimes T w.1)

/-- Backward bracket occupation on the same common finite data. -/
def qfbBackwardBracketOccupationOnPrefix (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ) {k : ℕ} (T : ℝ)
    (w : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice))) : ℝ :=
  qfbFiniteBackwardBracketOccupationOnPath V w.2.1 (clippedHoldingTimes T w.1)

/-- The literal original backward residual is the common-prefix residual on
m2's exact reversed clock and terminal-anchored path/choice data. -/
theorem qfbBackwardResidual_eq_adjointResidualOnPrefix_of_count_eq_succ (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    {T : ℝ} (hT : 0 ≤ T) {k : ℕ}
    (hcount : (realizedJumpClock z.1).count T = k + 1) :
    qfbBackwardResidual U V a start T z =
      qfbAdjointResidualOnPrefix U V T
        (reverseClockPrefix T (rateTwoClockPrefix k z.1),
          qfbFinitePathChoiceMark U (tiledSkeletonState U a start z.2 (k + 1)) 0 k
            (qfbReverseChoices (k + 1) z.2)) := by
  exact qfbBackwardResidual_eq_reversedAdjoint_of_count_eq_succ
    U V a start z hg hT hcount

/-- The original backward bracket occupation has exactly the same common-prefix
representation, by simultaneous reversal of states and clipped durations. -/
theorem qfbBackwardBracketOccupation_eq_onPrefix_of_count_eq_succ (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    {T : ℝ} (hT : 0 ≤ T) {k : ℕ}
    (hcount : (realizedJumpClock z.1).count T = k + 1) :
    qfbCurrentOccupation U (qfbBackwardBracketDensity U V) a start T z =
      qfbBackwardBracketOccupationOnPrefix U V T
        (reverseClockPrefix T (rateTwoClockPrefix k z.1),
          qfbFinitePathChoiceMark U (tiledSkeletonState U a start z.2 (k + 1)) 0 k
            (qfbReverseChoices (k + 1) z.2)) := by
  rw [qfbCurrentOccupation_eq_finiteOnPath_of_count_eq_succ
    U (qfbBackwardBracketDensity U V) a start z hg hT hcount]
  unfold qfbBackwardBracketOccupationOnPrefix qfbFiniteBackwardBracketOccupationOnPath
    qfbFinitePathChoiceMark
  rw [qfbFiniteStatePath_reverse]
  simpa only [Function.comp_apply] using
    (sum_clippedHoldingTimes_reverse_mul T (rateTwoClockPrefix k z.1)
      (fun i => qfbBackwardBracketDensity U V
        (qfbFiniteStatePath U a start z.2 (k + 1) i))).symm

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Each clipped duration is measurable on the finite clock prefix. -/
theorem measurable_clippedHoldingTimes_apply {k : ℕ} (T : ℝ) (i : Fin (k + 2)) :
    Measurable (fun p : ClockPrefix k => clippedHoldingTimes T p i) := by
  have hp : Measurable (fun p : ClockPrefix k => p.1) := measurable_fst
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [clippedHoldingTimes, Fin.snoc_last]
    exact measurable_const.sub (Finset.measurable_sum _ fun j _ =>
      (measurable_pi_apply j).comp hp)
  · simp only [clippedHoldingTimes, Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp hp

/-- Measurability of the common-prefix adjoint residual. -/
theorem measurable_qfbAdjointResidualOnPrefix (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {k : ℕ} (T : ℝ) :
    Measurable (qfbAdjointResidualOnPrefix U V (k := k) T) := by
  unfold qfbAdjointResidualOnPrefix qfbFiniteAdjointResidualOnPath
  apply Measurable.sub
  · apply Finset.measurable_sum
    intro j _hj
    have hstate : Measurable (fun w : ClockPrefix k ×
        ((Fin (k + 2) → Environment × GridOffset U) × (Fin (k + 1) → Choice)) =>
        w.2.1 j.castSucc) :=
      (measurable_pi_apply j.castSucc).comp (measurable_fst.comp measurable_snd)
    have hchoice : Measurable (fun w : ClockPrefix k ×
        ((Fin (k + 2) → Environment × GridOffset U) × (Fin (k + 1) → Choice)) =>
        w.2.2 j) :=
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
    exact (measurable_qfbSignedJump_uncurried V hV).comp (hstate.prodMk hchoice)
  · apply Finset.measurable_sum
    intro i _hi
    exact ((measurable_clippedHoldingTimes_apply T i).comp measurable_fst).mul
      ((measurable_qfbBackwardCompensator V hV).comp
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))

/-- Measurability of the common-prefix backward bracket occupation. -/
theorem measurable_qfbBackwardBracketOccupationOnPrefix (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {k : ℕ} (T : ℝ) :
    Measurable (qfbBackwardBracketOccupationOnPrefix U V (k := k) T) := by
  unfold qfbBackwardBracketOccupationOnPrefix qfbFiniteBackwardBracketOccupationOnPath
  apply Finset.measurable_sum
  intro i _hi
  exact ((measurable_clippedHoldingTimes_apply T i).comp measurable_fst).mul
    ((measurable_qfbBackwardBracketDensity V hV).comp
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))

/-- The adjoint residual uses exactly its ordinary clock prefix in the common
finite-data function. -/
theorem qfbAdjointResidual_eq_onPrefix_of_count_eq_succ (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    {T : ℝ} (hT : 0 ≤ T) {k : ℕ}
    (hcount : (realizedJumpClock z.1).count T = k + 1) :
    qfbAdjointResidual U V a start T z =
      qfbAdjointResidualOnPrefix U V T (qfbFiniteClockPathChoiceData U a start k z) := by
  exact qfbAdjointResidual_eq_finiteOnPath_of_count_eq_succ
    U V a start z hg hT hcount

/-- The adjoint bracket occupation has the same ordinary-prefix representation. -/
theorem qfbAdjointBracketOccupation_eq_onPrefix_of_count_eq_succ (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    {T : ℝ} (hT : 0 ≤ T) {k : ℕ}
    (hcount : (realizedJumpClock z.1).count T = k + 1) :
    qfbCurrentOccupation U (qfbBackwardBracketDensity U V) a start T z =
      qfbBackwardBracketOccupationOnPrefix U V T
        (qfbFiniteClockPathChoiceData U a start k z) := by
  exact qfbBackwardBracketOccupation_eq_finiteOnPath_of_count_eq_succ
    U V a start z hg hT hcount

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Generic change of variables from a positive-count adjoint-law restriction
to the exact restricted finite-prefix product measure. -/
theorem integral_restrict_adjointLaw_eq_onPrefix (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) (T : ℝ)
    (F : QuenchedSpace → ℝ)
    (H : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice)) → ℝ) (hH : Measurable H)
    (hpoint : ∀ z, GoodRateTwoGaps z.1 →
      (realizedJumpClock z.1).count T = k + 1 →
      F z = H (qfbFiniteClockPathChoiceData U a start k z)) :
    (∫ z in {z | (realizedJumpClock z.1).count T = k + 1}, F z
      ∂qfbAdjointClockSkeletonLaw U a start) =
    ∫ w, H w ∂(((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod
      ((qfbAdjointSkeletonLaw U a start).map
        (qfbFinitePathChoiceMark U a start k))) := by
  let μ := qfbAdjointClockSkeletonLaw U a start
  let A : Set QuenchedSpace := {z | (realizedJumpClock z.1).count T = k + 1}
  have hc : Measurable (fun z : QuenchedSpace => (realizedJumpClock z.1).count T) := by
    have hreal : Measurable (fun z : QuenchedSpace =>
        ClockBridge.realizedCount z.1 (Real.toNNReal T)) :=
      (measurable_realizedCount (Real.toNNReal T)).comp measurable_fst
    rw [show (fun z : QuenchedSpace => (realizedJumpClock z.1).count T) =
        (fun z => ClockBridge.realizedCount z.1 (Real.toNNReal T)) by
      funext z
      exact ClockBridge.realizedRealCount_eq_toNNReal z.1 T]
    exact hreal
  have hA : MeasurableSet A := hc (measurableSet_singleton (k + 1))
  have hgfull : ∀ᵐ z ∂μ, GoodRateTwoGaps z.1 := by
    dsimp only [μ]
    rw [qfbAdjointClockSkeletonLaw_eq_independent_reverse]
    exact ae_goodRateTwoGaps_independentQuenchedLaw (SquareIce.reverse a.1) start
  have hpoint' : (fun z => F z) =ᵐ[μ.restrict A]
      (fun z => H (qfbFiniteClockPathChoiceData U a start k z)) := by
    filter_upwards [ae_restrict_of_ae hgfull, ae_restrict_mem hA] with z hg hz
    exact hpoint z hg hz
  change (∫ z, F z ∂μ.restrict A) = _
  calc
    (∫ z, F z ∂μ.restrict A) =
        ∫ z, H (qfbFiniteClockPathChoiceData U a start k z) ∂μ.restrict A :=
      integral_congr_ae hpoint'
    _ = ∫ w, H w ∂(μ.restrict A).map (qfbFiniteClockPathChoiceData U a start k) :=
      (integral_map (measurable_qfbFiniteClockPathChoiceData U a start k).aemeasurable
        hH.stronglyMeasurable.aestronglyMeasurable).symm
    _ = _ := by
      rw [map_qfbFiniteClockPathChoiceData_adjoint_restrict_count]

/-- Positive-count restricted adjoint residual square transported to the common
finite-prefix product law. This is only a change of variables. -/
theorem integral_restrict_qfbAdjointResidual_sq_eq_onPrefix (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (a : Environment × GridOffset U)
    (start : Lattice) (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ z in {z | (realizedJumpClock z.1).count T = k + 1},
      (qfbAdjointResidual U V a start T z) ^ 2 ∂qfbAdjointClockSkeletonLaw U a start) =
    ∫ w, (qfbAdjointResidualOnPrefix U V T w) ^ 2
      ∂(((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod
        ((qfbAdjointSkeletonLaw U a start).map
          (qfbFinitePathChoiceMark U a start k))) := by
  apply integral_restrict_adjointLaw_eq_onPrefix U a start k T
    (fun z => (qfbAdjointResidual U V a start T z) ^ 2)
    (fun w => (qfbAdjointResidualOnPrefix U V T w) ^ 2)
    ((measurable_qfbAdjointResidualOnPrefix U V hV T).pow_const 2)
  intro z hg hcount
  rw [qfbAdjointResidual_eq_onPrefix_of_count_eq_succ U V a start z hg hT hcount]

/-- Positive-count restricted adjoint bracket occupation transported to the
same finite-prefix product law. No equality to the previous integral is asserted
on this stratum. -/
theorem integral_restrict_qfbAdjointBracketOccupation_eq_onPrefix (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (a : Environment × GridOffset U)
    (start : Lattice) (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ z in {z | (realizedJumpClock z.1).count T = k + 1},
      qfbCurrentOccupation U (qfbBackwardBracketDensity U V) a start T z
      ∂qfbAdjointClockSkeletonLaw U a start) =
    ∫ w, qfbBackwardBracketOccupationOnPrefix U V T w
      ∂(((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod
        ((qfbAdjointSkeletonLaw U a start).map
          (qfbFinitePathChoiceMark U a start k))) := by
  apply integral_restrict_adjointLaw_eq_onPrefix U a start k T
    (fun z => qfbCurrentOccupation U (qfbBackwardBracketDensity U V) a start T z)
    (qfbBackwardBracketOccupationOnPrefix U V T)
    (measurable_qfbBackwardBracketOccupationOnPrefix U V hV T)
  intro z hg hcount
  exact qfbAdjointBracketOccupation_eq_onPrefix_of_count_eq_succ
    U V a start z hg hT hcount

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
