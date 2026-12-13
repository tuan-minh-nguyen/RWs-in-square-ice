import SquareIce.Analysis.Occupation.ActualCurrentMoments

/-!
# Actual phase corrector current on the offset path

This module evaluates the existing forward/backward eighth-moment theorem on
an actual phase-augmented `L⁸` corrector.  A measurable representative is used
only to form its finite differences.  No new field, path, or stationarity
hypothesis is introduced.  The phase is realized by the canonical two-to-one
offset map already proved measure-preserving in `O2ActualCurrentMoments`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace SquareIce.Analysis.O2ActualPhaseCurrent

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.Analysis.O2DiscreteEighthMoment
open CellGrid
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments

noncomputable section

/-- The common measurable representative of the given phase-augmented `L⁸`
field.  The scalar and current occupation components use this same choice. -/
def potentialRep (D : StationaryModel) (w : Lp ℂ 8 (law D)) : Ω → ℂ :=
  (Lp.aestronglyMeasurable w).aemeasurable.mk w

private theorem ae_potentialRep (D : StationaryModel) (w : Lp ℂ 8 (law D)) :
    (w : Ω → ℂ) =ᵐ[law D] potentialRep D w :=
  (Lp.aestronglyMeasurable w).aemeasurable.ae_eq_mk

private theorem measurable_potentialRep (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) : Measurable (potentialRep D w) :=
  (Lp.aestronglyMeasurable w).aemeasurable.measurable_mk

private theorem memLp_potentialRep (D : StationaryModel) (w : Lp ℂ 8 (law D)) :
    MemLp (potentialRep D w) 8 (law D) :=
  (memLp_congr_ae (ae_potentialRep D w)).mp (Lp.memLp w)

/-- The forward-difference edge current of the same representative. -/
private def potentialCurrent (D : StationaryModel) (w : Lp ℂ 8 (law D))
    (i : Axis) (x : Ω) : ℝ :=
  (potentialRep D w (augTranslate (step i) x) - potentialRep D w x).re

private theorem measurable_potentialCurrent (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (i : Axis) : Measurable (potentialCurrent D w i) :=
  Complex.measurable_re.comp
    (((measurable_potentialRep D w).comp (measurable_augTranslate (step i))).sub
      (measurable_potentialRep D w))

private theorem memLp_potentialCurrent (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (i : Axis) : MemLp (potentialCurrent D w i) 8 (law D) := by
  exact ((memLp_potentialRep D w).comp_measurePreserving
    (measurePreserving_augTranslate D (step i)) |>.sub (memLp_potentialRep D w)).re

/-- Both physical incident directions, with the same two-axis normalization
as the path current budget. -/
def phaseCurrentBudget (D : StationaryModel) (w : Lp ℂ 8 (law D))
    (x : Ω) : ℝ :=
  ∑ i : Axis, (‖potentialCurrent D w i x‖ +
    ‖potentialCurrent D w i (augTranslate (-step i) x)‖)

private theorem measurable_phaseCurrentBudget (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) : Measurable (phaseCurrentBudget D w) := by
  unfold phaseCurrentBudget
  apply Finset.measurable_sum
  intro i hi
  exact (measurable_potentialCurrent D w i).norm.add
    (((measurable_potentialCurrent D w i).comp (measurable_augTranslate (-step i))).norm)

private theorem memLp_phaseCurrentBudget (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) : MemLp (phaseCurrentBudget D w) 8 (law D) := by
  unfold phaseCurrentBudget
  apply memLp_finsetSum
  intro i hi
  exact (memLp_potentialCurrent D w i).norm.add
    ((memLp_potentialCurrent D w i).comp_measurePreserving
      (measurePreserving_augTranslate D (-step i))).norm

/-- The literal four-translate Dirichlet representative at exponent eight. -/
def phaseDirichletRep (D : StationaryModel) (w : Lp ℂ 8 (law D))
    (x : Ω) : ℝ :=
  4 * (potentialRep D w x).re -
    (potentialRep D w (augTranslate (step 0) x)).re -
    (potentialRep D w (augTranslate (-step 0) x)).re -
    (potentialRep D w (augTranslate (step 1) x)).re -
    (potentialRep D w (augTranslate (-step 1) x)).re

private theorem currentBudget_liftPhaseCurrent (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (a : Environment × GridOffset phaseRect) :
    currentBudget (liftPhaseCurrent (potentialCurrent D w)) a =
      phaseCurrentBudget D w (phaseStateOfOffset a) := by
  unfold currentBudget phaseCurrentBudget
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only [liftPhaseCurrent]
  rw [liftPhaseCurrent_translate]

/-- The path divergence and the four-translate Dirichlet representative agree
pointwise, not merely after a stationary expectation. -/
theorem qfbCurrentDivergence_phasePotentialCurrent (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) (a : Environment × GridOffset phaseRect) :
    qfbCurrentDivergence phaseRect (liftPhaseCurrent (potentialCurrent D w)) a =
      phaseDirichletRep D w (phaseStateOfOffset a) := by
  unfold qfbCurrentDivergence phaseDirichletRep
  simp only [Fin.sum_univ_two]
  dsimp only [qfbCurrentTranslate,liftPhaseCurrent,potentialCurrent]
  rw [phaseStateOfOffset_translate,phaseStateOfOffset_translate]
  simp only [← augTranslate_add,add_neg_cancel,augTranslate_zero,Complex.sub_re]
  ring

private theorem memLp_liftedBudget (D : StationaryModel)
    (w : Lp ℂ 8 (law D)) :
    MemLp (currentBudget (liftPhaseCurrent (potentialCurrent D w))) 8
      (jointLaw D phaseRect) := by
  have h := (memLp_phaseCurrentBudget D w).comp_measurePreserving
    (measurePreserving_phaseStateOfOffset D)
  apply (memLp_congr_ae (ae_of_all _ fun a =>
    currentBudget_liftPhaseCurrent D w a)).mpr
  exact h

/-- **Actual phase/path `qlow8` divergence client.**  The supremum is over the
whole physical horizon, the power is eight, and the right side is the incident
`L⁸` budget of the same phase corrector.  Reversal invariance remains an
explicit input because the backward martingale uses it. -/
theorem exists_phaseDirichlet_occupation_eighth_moment_le
    (D : StationaryModel) (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Lp ℂ 8 (law D))
      (start : Lattice) (T : ℝ), 1 ≤ T →
      (∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
        ⨆ t : Set.Icc (0:ℝ) T, ENNReal.ofReal
          ((qfbCurrentOccupation phaseRect
            (fun a => phaseDirichletRep D w (phaseStateOfOffset a))
            q.1 start t.val q.2)^8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
      ENNReal.ofReal (C*T^4*(∫ x, phaseCurrentBudget D w x^8 ∂law D)) := by
  obtain ⟨C,hC,h⟩ := exists_divergence_occupation_eighth_moment_le D phaseRect hrev
  refine ⟨C,hC,fun w start T hT => ?_⟩
  have hV : ∀ i, Measurable (liftPhaseCurrent (potentialCurrent D w) i) := fun i =>
    (measurable_potentialCurrent D w i).comp (measurePreserving_phaseStateOfOffset D).measurable
  have hI : Integrable
      (fun a => currentBudget (liftPhaseCurrent (potentialCurrent D w)) a^8)
      (jointLaw D phaseRect) :=
    integrable_eighth_power (memLp_liftedBudget D w)
  have hbudget :
      (∫ a, currentBudget (liftPhaseCurrent (potentialCurrent D w)) a^8
        ∂jointLaw D phaseRect) = ∫ x, phaseCurrentBudget D w x^8 ∂law D := by
    calc
      _ = ∫ a, (phaseCurrentBudget D w ∘ phaseStateOfOffset) a^8
          ∂jointLaw D phaseRect := by
        apply integral_congr_ae
        exact ae_of_all _ fun a => by
          dsimp only
          rw [currentBudget_liftPhaseCurrent,Function.comp_apply]
      _ = _ := by
        have hm := integral_map (μ := jointLaw D phaseRect)
          (measurePreserving_phaseStateOfOffset D).measurable.aemeasurable
          (f := fun x => phaseCurrentBudget D w x^8)
          (((measurable_phaseCurrentBudget D w).pow_const 8).aestronglyMeasurable)
        rw [(measurePreserving_phaseStateOfOffset D).map_eq] at hm
        exact hm.symm
  rw [← hbudget]
  have he : (fun a => phaseDirichletRep D w (phaseStateOfOffset a)) =
      qfbCurrentDivergence phaseRect (liftPhaseCurrent (potentialCurrent D w)) := by
    funext a
    exact (qfbCurrentDivergence_phasePotentialCurrent D w a).symm
  rw [he]
  exact h (liftPhaseCurrent (potentialCurrent D w)) hV hI start T hT

end

end SquareIce.Analysis.O2ActualPhaseCurrent
