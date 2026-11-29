/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorBackwardResidualAnnealedMoment

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Gate A: common-prefix reversal and adjoint moments

This module assembles the choice-labelled real-time reversal with the adjoint
fixed-fibre bracket identity. Count restrictions are used only in lintegral
changes of variables. The global adjoint moment identity is applied after the
count strata are reunited; no stratumwise bracket identity is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Convert m1's clocked full-choice/state label to the common finite data. -/
def qfbFinitePrefixDataOfLabelled {U : Rect} {k : ℕ}
    (x : ClockPrefix k × ((ℕ → Choice) ×
      (Fin (k + 2) → Environment × GridOffset U))) :
    ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice)) :=
  (x.1, (x.2.2, fun j => x.2.1 j.1))

/-- The labelled-to-common-data conversion is measurable. -/
theorem measurable_qfbFinitePrefixDataOfLabelled {U : Rect} {k : ℕ} :
    Measurable (qfbFinitePrefixDataOfLabelled (U := U) (k := k)) := by
  apply Measurable.prodMk measurable_fst
  apply Measurable.prodMk
  · exact measurable_snd.comp measurable_snd
  · apply measurable_pi_lambda
    intro j
    exact (measurable_pi_apply j.1).comp (measurable_fst.comp measurable_snd)

/-- The reversed clocked full adjoint labelled family is exactly the
terminal-state family of positive-count restrictions of the actual adjoint
fixed-time law, for every common finite observable. -/
theorem lintegral_fullLabelledClock_eq_adjoint_restrict
    (D : StationaryModel) (U : Rect) (k : ℕ) (T : ℝ)
    (H : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice)) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ x, H (qfbFinitePrefixDataOfLabelled x)
      ∂((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod
        (qfbAdjointFullLabelledFinitePathFamilyMeasure D U k)) =
    ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
      H (qfbFiniteClockPathChoiceData U a 0 k z)
      ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
  let _ : SFinite (qfbAdjointFullLabelledFinitePathFamilyMeasure D U k) := by
    unfold qfbAdjointFullLabelledFinitePathFamilyMeasure
    rw [← Measure.sum_fintype]
    infer_instance
  let _ : IsProbabilityMeasure (exponentialClockPrefix 2 k) := by
    unfold exponentialClockPrefix
    infer_instance
  let L := qfbFinitePrefixDataOfLabelled (U := U) (k := k)
  have hL : Measurable L := measurable_qfbFinitePrefixDataOfLabelled
  have hHL : Measurable (H ∘ L) := hH.comp hL
  let J : ClockPrefix k × (Environment × GridOffset U) → ℝ≥0∞ := fun pa =>
    ∫⁻ C, H (L (pa.1, (qfbFiniteChoicePrefix k C,
      qfbFiniteStatePath U pa.2 0 C (k + 1)))) ∂qfbAdjointSkeletonLaw U pa.2 0
  have hJeq (pa : ClockPrefix k × (Environment × GridOffset U)) :
      J pa = ∑ h : (i : ↥(Finset.Iic k)) → Choice,
        qfbAdjointFinitePathWeight U pa.2 0 (prefixChoices h) (k + 1) *
          H (L (pa.1, (prefixChoices h,
            qfbFiniteStatePath U pa.2 0 (prefixChoices h) (k + 1)))) := by
    dsimp only [J]
    exact lintegral_qfbAdjointSkeleton_labelledFinitePath U pa.2 0 k
      (fun x => H (L (pa.1, x)))
  have hJ : Measurable J := by
    rw [show J = fun pa => ∑ h : (i : ↥(Finset.Iic k)) → Choice,
      qfbAdjointFinitePathWeight U pa.2 0 (prefixChoices h) (k + 1) *
        H (L (pa.1, (prefixChoices h,
          qfbFiniteStatePath U pa.2 0 (prefixChoices h) (k + 1)))) from
      funext hJeq]
    apply Finset.measurable_sum
    intro h _hh
    exact ((measurable_qfbAdjointFinitePathWeight U 0 (prefixChoices h) (k + 1)).comp
      measurable_snd).mul (hHL.comp (measurable_fst.prodMk
        (measurable_const.prodMk
          ((measurable_qfbFiniteStatePath U 0 (prefixChoices h) (k + 1)).comp
            measurable_snd))))
  calc
    (∫⁻ x, H (L x)
        ∂((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod
          (qfbAdjointFullLabelledFinitePathFamilyMeasure D U k)) =
        ∫⁻ p, ∫⁻ x, H (L (p, x))
          ∂qfbAdjointFullLabelledFinitePathFamilyMeasure D U k
          ∂(exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T) :=
      lintegral_prod _ hHL.aemeasurable
    _ = ∫⁻ p, ∫⁻ a, ∫⁻ C, H (L (p, (qfbFiniteChoicePrefix k C,
          qfbFiniteStatePath U a 0 C (k + 1))))
          ∂qfbAdjointSkeletonLaw U a 0 ∂jointLaw D U
          ∂(exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T) := by
      apply lintegral_congr
      intro p
      exact lintegral_qfbAdjointFullLabelledFamily_eq_fibres D U k
        (hHL.comp (measurable_const.prodMk measurable_id))
    _ = ∫⁻ a, ∫⁻ p, ∫⁻ C, H (L (p, (qfbFiniteChoicePrefix k C,
          qfbFiniteStatePath U a 0 C (k + 1))))
          ∂qfbAdjointSkeletonLaw U a 0
          ∂(exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)
          ∂jointLaw D U := lintegral_lintegral_swap hJ.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro a
      calc
        (∫⁻ p, ∫⁻ C, H (L (p, (qfbFiniteChoicePrefix k C,
            qfbFiniteStatePath U a 0 C (k + 1))))
            ∂qfbAdjointSkeletonLaw U a 0
            ∂(exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)) =
            ∫⁻ p, ∫⁻ C, H (p, qfbFinitePathChoiceMark U a 0 k C)
              ∂qfbAdjointSkeletonLaw U a 0
              ∂(exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T) := by
          apply lintegral_congr
          intro p
          apply lintegral_congr
          intro C
          have hdata : L (p, (qfbFiniteChoicePrefix k C,
              qfbFiniteStatePath U a 0 C (k + 1))) =
              (p, qfbFinitePathChoiceMark U a 0 k C) := by
            have hchoices : (fun j : Fin (k + 1) => qfbFiniteChoicePrefix k C j.1) =
                (fun j => C j.1) := by
              funext j
              simp [qfbFiniteChoicePrefix, prefixChoices, frestrictLe_apply,
                Nat.le_of_lt_succ j.isLt]
            dsimp only [L, qfbFinitePrefixDataOfLabelled, qfbFinitePathChoiceMark]
            rw [hchoices]
          rw [hdata]
        _ = ∫⁻ p, ∫⁻ m, H (p, m)
            ∂(qfbAdjointSkeletonLaw U a 0).map (qfbFinitePathChoiceMark U a 0 k)
            ∂(exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T) := by
          apply lintegral_congr
          intro p
          exact (lintegral_map (hH.comp (measurable_const.prodMk measurable_id))
            (measurable_qfbFinitePathChoiceMark U a 0 k)).symm
        _ = ∫⁻ w, H w ∂((exponentialClockPrefix 2 k).restrict
            (clockPrefixStraddle T)).prod
            ((qfbAdjointSkeletonLaw U a 0).map (qfbFinitePathChoiceMark U a 0 k)) :=
          (lintegral_prod H hH.aemeasurable).symm
        _ = ∫⁻ w, H w ∂((qfbAdjointClockSkeletonLaw U a 0).restrict
            {z | (realizedJumpClock z.1).count T = k + 1}).map
              (qfbFiniteClockPathChoiceData U a 0 k) := by
          rw [map_qfbFiniteClockPathChoiceData_adjoint_restrict_count]
        _ = ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
            H (qfbFiniteClockPathChoiceData U a 0 k z)
            ∂qfbAdjointClockSkeletonLaw U a 0 :=
          lintegral_map hH (measurable_qfbFiniteClockPathChoiceData U a 0 k)

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Positive-count reversal of any common finite observable, from the literal
original augmented quenched law to terminal-state adjoint fibres. -/
theorem lintegral_reverseOriginalChoices_eq_adjoint_restrict
    (D : StationaryModel) (U : Rect) (start : Lattice) (k : ℕ) (T : ℝ)
    (H : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice)) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k + 1},
      H (reverseClockPrefix T (rateTwoClockPrefix k q.2.1),
        ((qfbFiniteStatePath U q.1 start q.2.2 (k + 1)) ∘ Fin.rev,
          fun j => qfbReverseChoices (k + 1) q.2.2 j.1))
      ∂tiledAugmentedQuenchedLaw D U start) =
    ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
      H (qfbFiniteClockPathChoiceData U a 0 k z)
      ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
  have hL : Measurable (qfbFinitePrefixDataOfLabelled (U := U) (k := k)) :=
    measurable_qfbFinitePrefixDataOfLabelled
  calc
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k + 1},
        H (reverseClockPrefix T (rateTwoClockPrefix k q.2.1),
          ((qfbFiniteStatePath U q.1 start q.2.2 (k + 1)) ∘ Fin.rev,
            fun j => qfbReverseChoices (k + 1) q.2.2 j.1))
        ∂tiledAugmentedQuenchedLaw D U start) =
        ∫⁻ x, H (qfbFinitePrefixDataOfLabelled x)
          ∂((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod
            (qfbAdjointReversedLabelledFinitePathFamilyMeasure D U k) := by
      exact lintegral_reverseOriginalChoices_tiledAugmentedQuenchedLaw
        D U start k T (hH.comp hL)
    _ = ∫⁻ x, H (qfbFinitePrefixDataOfLabelled x)
        ∂((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod
          (qfbAdjointFullLabelledFinitePathFamilyMeasure D U k) := by
      rw [qfbAdjointReversedLabelledFinitePathFamilyMeasure_eq_full]
    _ = _ := lintegral_fullLabelledClock_eq_adjoint_restrict D U k T H hH

/-- Replace a restricted original integrand by its reversed common-prefix form
and apply the positive-count reversal. -/
theorem lintegral_restrict_original_eq_adjoint_of_pointwise
    (D : StationaryModel) (U : Rect) (start : Lattice) (k : ℕ) (T : ℝ)
    (F : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞)
    (H : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice)) → ℝ≥0∞) (hH : Measurable H)
    (hpoint : ∀ q, GoodRateTwoGaps q.2.1 →
      (realizedJumpClock q.2.1).count T = k + 1 →
      F q = H (reverseClockPrefix T (rateTwoClockPrefix k q.2.1),
        ((qfbFiniteStatePath U q.1 start q.2.2 (k + 1)) ∘ Fin.rev,
          fun j => qfbReverseChoices (k + 1) q.2.2 j.1))) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k + 1}, F q
      ∂tiledAugmentedQuenchedLaw D U start) =
    ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
      H (qfbFiniteClockPathChoiceData U a 0 k z)
      ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
  let μ := tiledAugmentedQuenchedLaw D U start
  let A : Set ((Environment × GridOffset U) × QuenchedSpace) :=
    {q | (realizedJumpClock q.2.1).count T = k + 1}
  have hc : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (realizedJumpClock q.2.1).count T) := by
    have hreal : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        ClockBridge.realizedCount q.2.1 (Real.toNNReal T)) :=
      (measurable_realizedCount (Real.toNNReal T)).comp (measurable_fst.comp measurable_snd)
    rw [show (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        (realizedJumpClock q.2.1).count T) =
        (fun q => ClockBridge.realizedCount q.2.1 (Real.toNNReal T)) by
      funext q
      exact ClockBridge.realizedRealCount_eq_toNNReal q.2.1 T]
    exact hreal
  have hA : MeasurableSet A := hc (measurableSet_singleton (k + 1))
  have hpoint' : (fun q => F q) =ᵐ[μ.restrict A] (fun q =>
      H (reverseClockPrefix T (rateTwoClockPrefix k q.2.1),
        ((qfbFiniteStatePath U q.1 start q.2.2 (k + 1)) ∘ Fin.rev,
          fun j => qfbReverseChoices (k + 1) q.2.2 j.1))) := by
    filter_upwards [ae_restrict_of_ae
      (ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw D U start),
      ae_restrict_mem hA] with q hg hq
    exact hpoint q hg hq
  change (∫⁻ q, F q ∂μ.restrict A) = _
  calc
    (∫⁻ q, F q ∂μ.restrict A) = ∫⁻ q,
        H (reverseClockPrefix T (rateTwoClockPrefix k q.2.1),
          ((qfbFiniteStatePath U q.1 start q.2.2 (k + 1)) ∘ Fin.rev,
            fun j => qfbReverseChoices (k + 1) q.2.2 j.1)) ∂μ.restrict A :=
      lintegral_congr_ae hpoint'
    _ = _ := lintegral_reverseOriginalChoices_eq_adjoint_restrict D U start k T H hH

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Count events on quenched space are measurable, including the regular clock
fallback off the good fibre. -/
theorem measurableSet_quenched_realizedCount_eq (T : ℝ) (n : ℕ) :
    MeasurableSet {z : QuenchedSpace | (realizedJumpClock z.1).count T = n} := by
  have hc : Measurable (fun z : QuenchedSpace => (realizedJumpClock z.1).count T) := by
    have hreal : Measurable (fun z : QuenchedSpace =>
        ClockBridge.realizedCount z.1 (Real.toNNReal T)) :=
      (ContinuousNaturalFiltration.measurable_realizedCount (Real.toNNReal T)).comp
        measurable_fst
    rw [show (fun z : QuenchedSpace => (realizedJumpClock z.1).count T) =
        (fun z => ClockBridge.realizedCount z.1 (Real.toNNReal T)) by
      funext z
      exact ClockBridge.realizedRealCount_eq_toNNReal z.1 T]
    exact hreal
  exact hc (measurableSet_singleton n)

/-- Restricted a.e. replacement of a common-prefix observable by the actual
adjoint-path observable on one fibre. -/
theorem lintegral_restrict_adjoint_onPrefix_eq_of_pointwise (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) (T : ℝ)
    (G : QuenchedSpace → ℝ≥0∞)
    (H : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice)) → ℝ≥0∞)
    (hpoint : ∀ z, GoodRateTwoGaps z.1 →
      (realizedJumpClock z.1).count T = k + 1 →
      G z = H (qfbFiniteClockPathChoiceData U a start k z)) :
    (∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
      H (qfbFiniteClockPathChoiceData U a start k z)
      ∂qfbAdjointClockSkeletonLaw U a start) =
    ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1}, G z
      ∂qfbAdjointClockSkeletonLaw U a start := by
  have hgfull : ∀ᵐ z ∂qfbAdjointClockSkeletonLaw U a start, GoodRateTwoGaps z.1 := by
    rw [qfbAdjointClockSkeletonLaw_eq_independent_reverse]
    exact PhysicalOccupationBracket.ae_goodRateTwoGaps_independentQuenchedLaw
      (SquareIce.reverse a.1) start
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hgfull,
    ae_restrict_mem (measurableSet_quenched_realizedCount_eq T (k + 1))] with z hg hz
  exact (hpoint z hg hz).symm

/-- Positive-count residual-square lintegrals are identified by the actual
joint reversal. This is not a residual-versus-bracket comparison. -/
theorem lintegral_restrict_qfbBackwardResidual_sq_eq_adjoint
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k + 1},
      ENNReal.ofReal ((qfbBackwardResidual U V q.1 start T q.2) ^ 2)
      ∂tiledAugmentedQuenchedLaw D U start) =
    ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
      ENNReal.ofReal ((qfbAdjointResidual U V a 0 T z) ^ 2)
      ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
  let H : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice)) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal ((qfbAdjointResidualOnPrefix U V T w) ^ 2)
  have hH : Measurable H := ENNReal.measurable_ofReal.comp
    ((measurable_qfbAdjointResidualOnPrefix U V hV T).pow_const 2)
  calc
    _ = ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
        H (qfbFiniteClockPathChoiceData U a 0 k z)
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
      apply lintegral_restrict_original_eq_adjoint_of_pointwise D U start k T
        (fun q => ENNReal.ofReal ((qfbBackwardResidual U V q.1 start T q.2) ^ 2)) H hH
      intro q hg hcount
      dsimp only [H]
      rw [qfbBackwardResidual_eq_adjointResidualOnPrefix_of_count_eq_succ
        U V q.1 start q.2 hg hT hcount]
      unfold qfbAdjointResidualOnPrefix qfbFinitePathChoiceMark
      rw [qfbFiniteStatePath_reverse]
    _ = _ := by
      apply lintegral_congr
      intro a
      apply lintegral_restrict_adjoint_onPrefix_eq_of_pointwise U a 0 k T
        (fun z => ENNReal.ofReal ((qfbAdjointResidual U V a 0 T z) ^ 2)) H
      intro z hg hcount
      rw [qfbAdjointResidual_eq_onPrefix_of_count_eq_succ U V a 0 z hg hT hcount]

/-- Positive-count backward bracket lintegrals are identified by the same
joint reversal, separately from the residual-square lintegral. -/
theorem lintegral_restrict_qfbBackwardBracket_eq_adjoint
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k + 1},
      ENNReal.ofReal (qfbCurrentOccupation U (qfbBackwardBracketDensity U V)
        q.1 start T q.2) ∂tiledAugmentedQuenchedLaw D U start) =
    ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
      ENNReal.ofReal (qfbCurrentOccupation U (qfbBackwardBracketDensity U V) a 0 T z)
      ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
  let H : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice)) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (qfbBackwardBracketOccupationOnPrefix U V T w)
  have hH : Measurable H := ENNReal.measurable_ofReal.comp
    (measurable_qfbBackwardBracketOccupationOnPrefix U V hV T)
  calc
    _ = ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
        H (qfbFiniteClockPathChoiceData U a 0 k z)
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
      apply lintegral_restrict_original_eq_adjoint_of_pointwise D U start k T
        (fun q => ENNReal.ofReal (qfbCurrentOccupation U (qfbBackwardBracketDensity U V)
          q.1 start T q.2)) H hH
      intro q hg hcount
      dsimp only [H]
      rw [qfbBackwardBracketOccupation_eq_onPrefix_of_count_eq_succ
        U V q.1 start q.2 hg hT hcount]
      unfold qfbBackwardBracketOccupationOnPrefix qfbFiniteBackwardBracketOccupationOnPath
        qfbFinitePathChoiceMark
      rw [qfbFiniteStatePath_reverse]
    _ = _ := by
      apply lintegral_congr
      intro a
      apply lintegral_restrict_adjoint_onPrefix_eq_of_pointwise U a 0 k T
        (fun z => ENNReal.ofReal (qfbCurrentOccupation U (qfbBackwardBracketDensity U V)
          a 0 T z)) H
      intro z hg hcount
      dsimp only [H]
      rw [qfbAdjointBracketOccupation_eq_onPrefix_of_count_eq_succ U V a 0 z hg hT hcount]

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- A measurable natural count splits any lintegral into its zero-count term
and the sum of all positive-count restrictions. -/
theorem lintegral_eq_zeroCount_add_tsum_succCount {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (N : α → ℕ) (hN : Measurable N) (F : α → ℝ≥0∞) :
    (∫⁻ x, F x ∂μ) =
      (∫⁻ x in {x | N x = 0}, F x ∂μ) +
        ∑' k : ℕ, ∫⁻ x in {x | N x = k + 1}, F x ∂μ := by
  have hsets (n : ℕ) : MeasurableSet {x | N x = n} := hN (measurableSet_singleton n)
  have hdisj : Pairwise (Disjoint on fun n => {x | N x = n}) := by
    intro i j hij
    apply Set.disjoint_left.2
    intro x hxi hxj
    exact hij (hxi.symm.trans hxj)
  have hunion : (⋃ n, {x | N x = n}) = (Set.univ : Set α) := by
    ext x
    simp
  have hdecomp : (∫⁻ x, F x ∂μ) =
      ∑' n : ℕ, ∫⁻ x in {x | N x = n}, F x ∂μ := by
    calc
      (∫⁻ x, F x ∂μ) = ∫⁻ x, F x ∂Measure.sum (fun n => μ.restrict {x | N x = n}) := by
        rw [← Measure.restrict_iUnion hdisj hsets, hunion, Measure.restrict_univ]
      _ = _ := lintegral_sum_measure F _
  rw [hdecomp]
  simpa using (Summable.sum_add_tsum_nat_add' (k := 1)
    (ENNReal.summable : Summable fun k : ℕ => ∫⁻ x in {x | N x = k + 1}, F x ∂μ)).symm

/-- Measurable evaluation of the literal count on the augmented quenched path. -/
theorem measurable_augmented_realizedCount (U : Rect) (T : ℝ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (realizedJumpClock q.2.1).count T) := by
  have hreal : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      ClockBridge.realizedCount q.2.1 (Real.toNNReal T)) :=
    (ContinuousNaturalFiltration.measurable_realizedCount (Real.toNNReal T)).comp
      (measurable_fst.comp measurable_snd)
  rw [show (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (realizedJumpClock q.2.1).count T) =
      (fun q => ClockBridge.realizedCount q.2.1 (Real.toNNReal T)) by
    funext q
    exact ClockBridge.realizedRealCount_eq_toNNReal q.2.1 T]
  exact hreal

/-- The actual adjoint clock/skeleton trajectory as a Markov kernel in the
terminal augmented state. This is the existing quenched trajectory kernel
composed with deterministic arrow reversal. -/
noncomputable def qfbAdjointClockSkeletonTrajectoryKernel (U : Rect)
    (start : Lattice) : Kernel (Environment × GridOffset U) QuenchedSpace :=
  (QuenchedJ1.quenchedClockSkeletonKernel start).comap
    (fun a : Environment × GridOffset U => SquareIce.reverse a.1)
    (InfiniteVolume.measurable_reverse.comp measurable_fst)

instance qfbAdjointClockSkeletonTrajectoryKernel_isMarkov (U : Rect)
    (start : Lattice) : IsMarkovKernel (qfbAdjointClockSkeletonTrajectoryKernel U start) := by
  unfold qfbAdjointClockSkeletonTrajectoryKernel
  infer_instance

@[simp] theorem qfbAdjointClockSkeletonTrajectoryKernel_apply (U : Rect)
    (start : Lattice) (a : Environment × GridOffset U) :
    qfbAdjointClockSkeletonTrajectoryKernel U start a =
      qfbAdjointClockSkeletonLaw U a start := by
  rw [qfbAdjointClockSkeletonTrajectoryKernel, Kernel.comap_apply,
    qfbAdjointClockSkeletonLaw_eq_independent_reverse,
    QuenchedJ1.quenchedClockSkeletonKernel_apply]

/-- Joint measurability yields measurability of every count-restricted
adjoint fibre expectation in the terminal state. -/
theorem measurable_adjoint_restricted_lintegral (U : Rect)
    (start : Lattice) (T : ℝ) (n : ℕ)
    (F : (Environment × GridOffset U) → QuenchedSpace → ℝ≥0∞)
    (hF : Measurable (uncurry F)) :
    Measurable (fun a => ∫⁻ z in {z | (realizedJumpClock z.1).count T = n},
      F a z ∂qfbAdjointClockSkeletonLaw U a start) := by
  have hS : MeasurableSet {q : (Environment × GridOffset U) × QuenchedSpace |
      (realizedJumpClock q.2.1).count T = n} :=
    (measurableSet_quenched_realizedCount_eq T n).preimage measurable_snd
  have hFi : Measurable (uncurry fun a z =>
      {z : QuenchedSpace | (realizedJumpClock z.1).count T = n}.indicator (F a) z) :=
    hF.indicator hS
  have h := hFi.lintegral_kernel_prod_right
    (κ := qfbAdjointClockSkeletonTrajectoryKernel U start)
  have heq : (fun a => ∫⁻ z,
      {z : QuenchedSpace | (realizedJumpClock z.1).count T = n}.indicator (F a) z
      ∂qfbAdjointClockSkeletonLaw U a start) = (fun a =>
      ∫⁻ z in {z | (realizedJumpClock z.1).count T = n}, F a z
      ∂qfbAdjointClockSkeletonLaw U a start) := by
    funext a
    exact lintegral_indicator (measurableSet_quenched_realizedCount_eq T n) (F a)
  rw [← heq]
  simpa only [qfbAdjointClockSkeletonTrajectoryKernel_apply] using h

/-- Terminal-state integration also splits into zero and positive count strata. -/
theorem lintegral_adjoint_fibres_eq_zeroCount_add_tsum_succCount
    {U : Rect} (ρ : Measure (Environment × GridOffset U))
    (T : ℝ) (F : (Environment × GridOffset U) → QuenchedSpace → ℝ≥0∞)
    (hF : Measurable (uncurry F)) :
    (∫⁻ a, ∫⁻ z, F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂ρ) =
      (∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0}, F a z
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂ρ) +
      ∑' k : ℕ, ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
        F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂ρ := by
  have hN : Measurable (fun z : QuenchedSpace => (realizedJumpClock z.1).count T) := by
    have hreal : Measurable (fun z : QuenchedSpace =>
        ClockBridge.realizedCount z.1 (Real.toNNReal T)) :=
      (ContinuousNaturalFiltration.measurable_realizedCount (Real.toNNReal T)).comp
        measurable_fst
    rw [show (fun z : QuenchedSpace => (realizedJumpClock z.1).count T) =
        (fun z => ClockBridge.realizedCount z.1 (Real.toNNReal T)) by
      funext z
      exact ClockBridge.realizedRealCount_eq_toNNReal z.1 T]
    exact hreal
  have hzero : Measurable (fun a =>
      ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0}, F a z
      ∂qfbAdjointClockSkeletonLaw U a 0) :=
    measurable_adjoint_restricted_lintegral U 0 T 0 F hF
  have hsucc (k : ℕ) : Measurable (fun a =>
      ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1}, F a z
      ∂qfbAdjointClockSkeletonLaw U a 0) :=
    measurable_adjoint_restricted_lintegral U 0 T (k + 1) F hF
  calc
    (∫⁻ a, ∫⁻ z, F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂ρ) =
        ∫⁻ a, (∫⁻ z in {z | (realizedJumpClock z.1).count T = 0}, F a z
          ∂qfbAdjointClockSkeletonLaw U a 0) + ∑' k : ℕ,
          ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1}, F a z
          ∂qfbAdjointClockSkeletonLaw U a 0 ∂ρ := by
      apply lintegral_congr
      intro a
      exact lintegral_eq_zeroCount_add_tsum_succCount
        (qfbAdjointClockSkeletonLaw U a 0) (fun z => (realizedJumpClock z.1).count T)
        hN (F a)
    _ = (∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0}, F a z
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂ρ) +
        ∫⁻ a, ∑' k : ℕ, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
        F a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂ρ := lintegral_add_left hzero _
    _ = _ := by
      rw [lintegral_tsum (fun k => (hsucc k).aemeasurable)]

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Count events on the bare exponential clock are measurable. -/
theorem measurableSet_rateTwo_realizedCount_eq (T : ℝ) (n : ℕ) :
    MeasurableSet {g : RateTwoClockSpace | (realizedJumpClock g).count T = n} := by
  have hc : Measurable (fun g : RateTwoClockSpace => (realizedJumpClock g).count T) := by
    have hreal : Measurable (fun g : RateTwoClockSpace =>
        ClockBridge.realizedCount g (Real.toNNReal T)) :=
      ContinuousNaturalFiltration.measurable_realizedCount (Real.toNNReal T)
    rw [show (fun g : RateTwoClockSpace => (realizedJumpClock g).count T) =
        (fun g => ClockBridge.realizedCount g (Real.toNNReal T)) by
      funext g
      exact ClockBridge.realizedRealCount_eq_toNNReal g T]
    exact hreal
  exact hc (measurableSet_singleton n)

/-- A constant integrand on a quenched count stratum factors through the bare
clock marginal, independently of the frozen environment. -/
theorem lintegral_independentQuenchedLaw_count_const
    (ω : Environment) (start : Lattice) (T : ℝ) (n : ℕ) (c : ℝ≥0∞) :
    (∫⁻ _z in {z | (realizedJumpClock z.1).count T = n}, c
      ∂independentQuenchedLaw ω start) =
      c * (rateTwoGapLaw.restrict {g | (realizedJumpClock g).count T = n}) Set.univ := by
  have hmass : (independentQuenchedLaw ω start).restrict
      {z | (realizedJumpClock z.1).count T = n} Set.univ =
      (rateTwoGapLaw.restrict {g | (realizedJumpClock g).count T = n}) Set.univ := by
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    have hpre : {z : QuenchedSpace | (realizedJumpClock z.1).count T = n} =
        Prod.fst ⁻¹' {g : RateTwoClockSpace | (realizedJumpClock g).count T = n} := rfl
    rw [hpre, ← Measure.fst_apply (measurableSet_rateTwo_realizedCount_eq T n),
      fst_independentQuenchedLaw]
  rw [lintegral_const, hmass]

/-- Zero-count state-only observables agree between the arbitrary-start
original annealed law and the relative-zero adjoint fibres, by joint
stationarity. -/
theorem lintegral_zeroCount_state_eq_adjoint
    (D : StationaryModel) (U : Rect) (start : Lattice) (T : ℝ)
    (F : (Environment × GridOffset U) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0},
      F (jointTranslate U start q.1) ∂tiledAugmentedQuenchedLaw D U start) =
    ∫⁻ a, ∫⁻ _z in {z | (realizedJumpClock z.1).count T = 0}, F a
      ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
  let A : Set ((Environment × GridOffset U) × QuenchedSpace) :=
    {q | (realizedJumpClock q.2.1).count T = 0}
  have hA : MeasurableSet A := (measurable_augmented_realizedCount U T)
    (measurableSet_singleton 0)
  have hInd : Measurable (A.indicator (fun q => F (jointTranslate U start q.1))) :=
    (hF.comp ((measurable_jointTranslate_uncurry U).comp
      (measurable_fst.prodMk measurable_const))).indicator hA
  calc
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0},
        F (jointTranslate U start q.1) ∂tiledAugmentedQuenchedLaw D U start) =
        ∫⁻ q, A.indicator (fun q => F (jointTranslate U start q.1)) q
          ∂tiledAugmentedQuenchedLaw D U start := (lintegral_indicator hA _).symm
    _ = ∫⁻ a, ∫⁻ z, A.indicator (fun q => F (jointTranslate U start q.1)) (a, z)
        ∂independentQuenchedLaw a.1 start ∂jointLaw D U := by
      rw [tiledAugmentedQuenchedLaw, Measure.lintegral_compProd hInd]
      simp_rw [tiledAugmentedQuenchedKernel_apply]
    _ = ∫⁻ a, F (jointTranslate U start a) *
        (rateTwoGapLaw.restrict {g : RateTwoClockSpace |
          (realizedJumpClock g).count T = 0}) Set.univ ∂jointLaw D U := by
      apply lintegral_congr
      intro a
      change (∫⁻ z, ({z : QuenchedSpace |
        (realizedJumpClock z.1).count T = 0}.indicator
          (fun _ => F (jointTranslate U start a))) z
        ∂independentQuenchedLaw a.1 start) = _
      rw [lintegral_indicator (measurableSet_quenched_realizedCount_eq T 0),
        lintegral_independentQuenchedLaw_count_const]
    _ = ∫⁻ a, F a * (rateTwoGapLaw.restrict
        {g : RateTwoClockSpace | (realizedJumpClock g).count T = 0}) Set.univ
        ∂jointLaw D U := by
      exact (measurePreserving_jointTranslate D U start).lintegral_comp
        (hF.mul measurable_const)
    _ = ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0}, F a
        ∂independentQuenchedLaw (SquareIce.reverse a.1) 0 ∂jointLaw D U := by
      apply lintegral_congr
      intro a
      rw [lintegral_independentQuenchedLaw_count_const]
    _ = _ := by
      simp_rw [← qfbAdjointClockSkeletonLaw_eq_independent_reverse U]

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
