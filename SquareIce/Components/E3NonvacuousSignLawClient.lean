import SquareIce.Components.E3NonvacuousSignLaw
import SquareIce.Components.ZeroEvenModel

/-!
# Nonconstant checks for the E3 input-integrity package
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.E3Integrity

noncomputable section

section CounterexampleClient

local instance : MeasurableSpace Bool := ⊥

/-- The two displayed integrals agree by Lean's default rule, not by a fair
conditional law: the averaged observable is non-integrable and equals `-1`
at a charged sample point. -/
theorem counterexample_fairAverage_zero_but_pointwise_neg_one :
    (∫ ω, badFairAverage ω ∂twoPointProbability) = 0 ∧
      badFairAverage false = -1 ∧
      ¬ Integrable badFairAverage twoPointProbability := by
  obtain ⟨_, _, _, hnot, hne⟩ := default_zero_counterexample
  refine ⟨integral_undef hnot, ?_, hnot⟩
  rw [badFairAverage_eq_badGeometry]
  norm_num [badGeometry]

/-- The witness point is non-null, so its value is not an ignored null-sample
artifact in the counterexample. -/
theorem twoPointProbability_singleton_false_ne_zero :
    twoPointProbability {false} ≠ 0 := by
  rw [twoPointProbability, Measure.smul_apply]
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
    (Measure.count_ne_zero_iff.mpr ⟨false, rfl⟩)

end CounterexampleClient

/-- The literal odd seed used in the actual square-ice flip client. -/
def clientSeed : Lattice := (1, 0)

lemma oddFace_clientSeed : OddFace clientSeed := by
  norm_num [clientSeed, OddFace, Odd]

/-- A genuine two-state arrow environment from the exact zero-even model. -/
noncomputable def zeroEvenEnvironment (b : Bool) : Environment :=
  arrowOfHeight (zeroEvenHeight clientSeed b)
    (zeroEvenHeight_oneLipschitz clientSeed b)

lemma normalizedHeight_zeroEvenEnvironment (b : Bool) :
    normalizedHeight (zeroEvenEnvironment b) = zeroEvenHeight clientSeed b := by
  symm
  apply normalizedHeight_unique
  · exact zeroEvenHeight_zero clientSeed b
  · exact arrowOfHeight_rep _ _

lemma finite_clientSeed (b : Bool) :
    (complementComponent (normalizedHeight (zeroEvenEnvironment b)) clientSeed).Finite := by
  rw [normalizedHeight_zeroEvenEnvironment,
    complementComponent_zeroEvenHeight oddFace_clientSeed b]
  exact Set.finite_singleton clientSeed

/-- The selected cylinder asking that the origin selected spin be plus. -/
def clientSelectedEvent : Set Environment :=
  selectedField ⁻¹' {σ | σ ⟨0, by simp [EvenFace]⟩ = 1}

lemma measurableSet_clientSelectedEvent :
    MeasurableSet[selectedGeometrySigma] clientSelectedEvent := by
  refine ⟨{σ | σ ⟨0, by simp [EvenFace]⟩ = 1}, ?_, rfl⟩
  exact measurableSet_eq_fun (measurable_pi_apply _) measurable_const

lemma clientSelectedEvent_zeroEvenEnvironment (b : Bool) :
    zeroEvenEnvironment b ∈ clientSelectedEvent := by
  change evenSpin (normalizedHeight (zeroEvenEnvironment b)) 0 = 1
  rw [normalizedHeight_zeroEvenEnvironment]
  exact evenSpin_zeroEvenHeight_of_even b (by simp [EvenFace])

/-- Actual nontrivial transport: the component reversal changes the model's
odd sign but leaves the selected origin cylinder and the marked good event
unchanged. -/
theorem zeroEven_flip_selected_cylinder_and_good_event (b : Bool) :
    environmentComponentFlip (zeroEvenEnvironment b) oddFace_clientSeed
        (finite_clientSeed b) ∈ clientSelectedEvent ∧
      GoodSeeds {⟨clientSeed, oddFace_clientSeed⟩}
        (environmentComponentFlip (zeroEvenEnvironment b) oddFace_clientSeed
          (finite_clientSeed b)) := by
  constructor
  · exact (mem_environmentComponentFlip_iff measurableSet_clientSelectedEvent
      (zeroEvenEnvironment b) oddFace_clientSeed (finite_clientSeed b)).mpr
      (clientSelectedEvent_zeroEvenEnvironment b)
  · apply (goodSeeds_environmentComponentFlip (zeroEvenEnvironment b)
      oddFace_clientSeed (finite_clientSeed b) _).mpr
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst i
    exact finite_clientSeed b

end

end SquareIce.ComponentBandBridge.CompatibleO1.E3Integrity
