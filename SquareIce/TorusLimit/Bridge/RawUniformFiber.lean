import SquareIce.TorusLimit.ConditionalFiber
import SquareIce.TorusLimit.Entropy.LocalFibers
import SquareIce.TorusLimit.CommonLimit.RawColoringRecovery

/-!
The raw shifted-box law as a map of the actual uniform finite product.
No finite-sum calculation is used: the atom and entropy estimates are the
accepted generic conditional-fibre theorems.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimit.Bridge

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.ConditionalFiber
open SquareIce.TorusLimit.M7

noncomputable section

open scoped Classical

/-- Box colouring from an actual finite torus configuration and an independent
colour coordinate. -/
def rawShiftedBox (n : ℕ) [NeZero (n + 1)]
    (p : IceEnvironment (n + 1) × ZMod 3) : BoxColoring n :=
  shiftedBoxColoring n (periodicLift p.1, p.2)

lemma measurable_rawShiftedBox (n : ℕ) [NeZero (n + 1)] :
    Measurable (rawShiftedBox n) := by
  exact (measurable_boxRestriction n).comp
    (measurable_shiftedIceColoring.comp
      ((measurable_periodicLift (n + 1)).prodMap measurable_id))

/-- Exact raw shifted box law as a map of two independent finite uniform PMFs. -/
lemma boxLaw_shifted_torus_eq_uniform_prod_map (n : ℕ) :
    (boxLaw (shiftedColoringLaw (torusProbability n)) n : Measure (BoxColoring n)) =
      Measure.map (rawShiftedBox n)
        ((PMF.uniformOfFintype (IceEnvironment (n + 1))).toMeasure.prod
          (PMF.uniformOfFintype (ZMod 3)).toMeasure) := by
  change Measure.map (boxRestriction n)
    (Measure.map shiftedIceColoring
      ((finiteVolumeMeasure (n + 1)).prod uniformShiftMeasure)) = _
  unfold finiteVolumeMeasure uniformMeasure uniformPMF uniformShiftMeasure
  rw [← Measure.map_id (μ := (PMF.uniformOfFintype (ZMod 3)).toMeasure)]
  rw [Measure.map_prod_map _ _ (measurable_periodicLift (n + 1)) measurable_id,
    Measure.map_id]
  rw [Measure.map_map measurable_shiftedIceColoring
    ((measurable_periodicLift (n + 1)).prodMap measurable_id)]
  rw [Measure.map_map (measurable_boxRestriction n)
    (measurable_shiftedIceColoring.comp
      ((measurable_periodicLift (n + 1)).prodMap measurable_id))]
  rfl

/-- Restricting the canonical product-fibre estimate to a fixed colour gives
exactly the hypothesis of the generic M5 estimate. -/
lemma card_rawShiftedBox_fixed_fiber_le (n : ℕ) [NeZero (n + 1)]
    (c : BoxColoring n) (t : ZMod 3) :
    (Fintype.card {ω : IceEnvironment (n + 1) // rawShiftedBox n (ω, t) = c} : ℝ) ≤
      (2 : ℝ) ^ (2 * (n + 1)) := by
  classical
  let F : {ω : IceEnvironment (n + 1) // rawShiftedBox n (ω, t) = c} →
      ShiftedBoxFiber n c := fun ω => ⟨(ω.1, t), ω.2⟩
  have hF : Function.Injective F := by
    intro ω η h
    apply Subtype.ext
    exact congrArg (fun p : ShiftedBoxFiber n c => p.1.1) h
  have hcard : Fintype.card {ω : IceEnvironment (n + 1) //
      rawShiftedBox n (ω, t) = c} ≤ 2 ^ (2 * (n + 1)) :=
    (Fintype.card_le_of_injective F hF).trans (card_shiftedBoxFiber_le n c)
  exact_mod_cast hcard

/-- Exact raw atom bound from the accepted generic product-map theorem. -/
theorem measureMass_shifted_torus_box_le (n : ℕ) (c : BoxColoring n) :
    measureMass (boxLaw (shiftedColoringLaw (torusProbability n)) n) c ≤
      (2 : ℝ) ^ (2 * (n + 1)) / Fintype.card (IceEnvironment (n + 1)) := by
  exact measureMass_le_of_uniform_prod_map _ (rawShiftedBox n)
    (measurable_rawShiftedBox n) (boxLaw_shifted_torus_eq_uniform_prod_map n)
    ((2 : ℝ) ^ (2 * (n + 1))) (card_rawShiftedBox_fixed_fiber_le n) c

/-- Raw finite entropy lower bound, without the old explicit finite-sum proof. -/
theorem log_card_torus_sub_two_mul_le_probabilityEntropy (n : ℕ) :
    Real.log (Fintype.card (IceEnvironment (n + 1))) -
        2 * (n + 1) * Real.log 2 ≤
      probabilityEntropy (boxLaw (shiftedColoringLaw (torusProbability n)) n) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (log_card_sub_two_mul_log_two_le_probabilityEntropy_of_uniform_prod_map
    _ (rawShiftedBox n) (measurable_rawShiftedBox n)
    (boxLaw_shifted_torus_eq_uniform_prod_map n) (n + 1)
    (card_rawShiftedBox_fixed_fiber_le n))

end
end SquareIce.TorusLimit.CommonLimit.Bridge
