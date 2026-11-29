/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorBackwardResidualAdjointMeasure
import SquareIce.Probability.TiledCorrectorBackwardLabelledRealTimeReversal

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Annealed adjoint prefix normalization and moment transport

The full adjoint labelled family from finite reversal is identified with the
terminal-state integral of finite marginals of the actual adjoint skeleton law.
This is a finite `frestrictLe` disintegration using the explicit adjoint
singleton weights. No choice recovery, infinite trajectory kernel, or global
arrow-reversal invariance is used.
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

/-- Finite-marginal disintegration of the actual adjoint skeleton into its
explicit adjoint-rate-weighted choice histories. -/
theorem lintegral_qfbAdjointSkeleton_labelledFinitePath (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ)
    (F : ((ℕ → Choice) × (Fin (k + 2) → Environment × GridOffset U)) → ℝ≥0∞) :
    (∫⁻ C, F (qfbFiniteChoicePrefix k C, qfbFiniteStatePath U a start C (k + 1))
      ∂qfbAdjointSkeletonLaw U a start) =
      ∑ h : (i : ↥(Finset.Iic k)) → Choice,
        qfbAdjointFinitePathWeight U a start (prefixChoices h) (k + 1) *
          F (prefixChoices h,
            qfbFiniteStatePath U a start (prefixChoices h) (k + 1)) := by
  let H : ((i : ↥(Finset.Iic k)) → Choice) → ℝ≥0∞ := fun h =>
    F (prefixChoices h, qfbFiniteStatePath U a start (prefixChoices h) (k + 1))
  have hH : Measurable H := measurable_of_countable H
  calc
    (∫⁻ C, F (qfbFiniteChoicePrefix k C, qfbFiniteStatePath U a start C (k + 1))
        ∂qfbAdjointSkeletonLaw U a start) =
        ∫⁻ C, H (frestrictLe k C) ∂qfbAdjointSkeletonLaw U a start := by
      apply lintegral_congr
      intro C
      exact congrArg F (congrArg (qfbFiniteChoicePrefix k C, ·)
        (qfbFiniteStatePath_prefixChoices_frestrictLe U a start C k).symm)
    _ = ∫⁻ h, H h ∂(qfbAdjointSkeletonLaw U a start).map (frestrictLe k) :=
      (lintegral_map hH (measurable_frestrictLe k)).symm
    _ = ∑ h, H h * (qfbAdjointSkeletonLaw U a start).map (frestrictLe k) {h} :=
      lintegral_fintype H
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _hh
      have hprefix : frestrictLe k (prefixChoices h) = h := by
        funext i
        have hi : (i : ℕ) ≤ k := Finset.mem_Iic.mp i.2
        simp [frestrictLe_apply, prefixChoices, hi]
      calc
        H h * (qfbAdjointSkeletonLaw U a start).map (frestrictLe k) {h} =
            H h * (qfbAdjointSkeletonLaw U a start).map (frestrictLe k)
              {frestrictLe k (prefixChoices h)} := by rw [hprefix]
        _ = H h * qfbAdjointFinitePathWeight U a start (prefixChoices h) (k + 1) := by
          rw [map_frestrictLe_qfbAdjointSkeletonLaw_singleton]
          rfl
        _ = _ := mul_comm _ _

/-- The full adjoint labelled family is the terminal-state integral of the
actual adjoint skeleton's finite path marginals. -/
theorem lintegral_qfbAdjointFullLabelledFamily_eq_fibres
    (D : StationaryModel) (U : Rect) (k : ℕ)
    {F : ((ℕ → Choice) × (Fin (k + 2) → Environment × GridOffset U)) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ x, F x ∂qfbAdjointFullLabelledFinitePathFamilyMeasure D U k) =
      ∫⁻ a, ∫⁻ C, F (qfbFiniteChoicePrefix k C,
        qfbFiniteStatePath U a 0 C (k + 1))
        ∂qfbAdjointSkeletonLaw U a 0 ∂jointLaw D U := by
  unfold qfbAdjointFullLabelledFinitePathFamilyMeasure
  calc
    (∫⁻ x, F x ∂∑ h : (i : ↥(Finset.Iic k)) → Choice,
        qfbAdjointLabelledFinitePathLaw D U (prefixChoices h) (k + 1)) =
        ∑ h : (i : ↥(Finset.Iic k)) → Choice,
          ∫⁻ x, F x ∂qfbAdjointLabelledFinitePathLaw D U (prefixChoices h) (k + 1) := by
      rw [← Measure.sum_fintype, lintegral_sum_measure]
      simp only [tsum_fintype]
    _ = ∑ h : (i : ↥(Finset.Iic k)) → Choice,
        ∫⁻ a, qfbAdjointFinitePathWeight U a 0 (prefixChoices h) (k + 1) *
          F (prefixChoices h,
            qfbFiniteStatePath U a 0 (prefixChoices h) (k + 1)) ∂jointLaw D U := by
      apply Finset.sum_congr rfl
      intro h _hh
      rw [qfbAdjointLabelledFinitePathLaw, lintegral_map hF
        (measurable_const.prodMk
          (measurable_qfbFiniteStatePath U 0 (prefixChoices h) (k + 1))),
        lintegral_withDensity_eq_lintegral_mul _
          (measurable_qfbAdjointFinitePathWeight U 0 (prefixChoices h) (k + 1))
          (g := fun a => F (prefixChoices h,
            qfbFiniteStatePath U a 0 (prefixChoices h) (k + 1)))
          (hF.comp (measurable_const.prodMk
            (measurable_qfbFiniteStatePath U 0 (prefixChoices h) (k + 1))))]
      rfl
    _ = ∫⁻ a, ∑ h : (i : ↥(Finset.Iic k)) → Choice,
        qfbAdjointFinitePathWeight U a 0 (prefixChoices h) (k + 1) *
          F (prefixChoices h,
            qfbFiniteStatePath U a 0 (prefixChoices h) (k + 1)) ∂jointLaw D U := by
      rw [lintegral_finsetSum]
      intro h _hh
      exact (measurable_qfbAdjointFinitePathWeight U 0 (prefixChoices h) (k + 1)).mul
        (hF.comp (measurable_const.prodMk
          (measurable_qfbFiniteStatePath U 0 (prefixChoices h) (k + 1))))
    _ = _ := by
      apply lintegral_congr
      intro a
      exact (lintegral_qfbAdjointSkeleton_labelledFinitePath U a 0 k F).symm

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
