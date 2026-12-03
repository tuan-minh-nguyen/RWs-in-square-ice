import SquareIce.Probability.RaySpinkaOuterBeforeInnerCommonCircuit
import SquareIce.Probability.RaySpinkaAdaptiveConcrete

/-!
# Native tests of the finite outer-before-inner common-circuit coupling

The strict client uses `diamond 2 ⊂ diamond 3 ⊂ diamond 4`, reveals the larger
colouring outside `diamond 3` before sampling the smaller one, and transports
whole-interior agreement to disagreement at the origin. A separate actual
plus/minus sample verifies that the successful splice is not vacuous: it
changes the first centre colour from `2` to the untouched second colour `1`.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka
open FiniteColoringModel
noncomputable section
local instance outerBeforeInnerClientPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

local instance diamondTwoNonemptyClient : Nonempty (diamond 2) :=
  ⟨⟨(0, 0), by norm_num [mem_diamond]⟩⟩

/-- Inclusion of the common interior in the smaller sampled domain. -/
def diamondTwoToThree (z : diamond 2) : diamond 3 :=
  ⟨z.1, diamond_mono (by decide : 2 ≤ 3) z.2⟩

/-- Inclusion of the smaller sampled domain in the larger one. -/
def diamondThreeToFour (z : diamond 3) : diamond 4 :=
  ⟨z.1, diamond_mono (by decide : 3 ≤ 4) z.2⟩

/-- Inclusion of the common interior in the larger sampled domain. -/
def diamondTwoToFour (z : diamond 2) : diamond 4 :=
  ⟨z.1, diamond_mono (by decide : 2 ≤ 4) z.2⟩

lemma diamondTwoToFour_eq_threeToFour_twoToThree (z : diamond 2) :
    diamondTwoToFour z = diamondThreeToFour (diamondTwoToThree z) := rfl

lemma diamondTwoToThree_not_mem_internalBoundary (z : diamond 2) :
    diamondTwoToThree z ∉ internalBoundary (diamond 3) := by
  rw [mem_internalBoundary]
  push Not
  rcases z with ⟨⟨x, y⟩, hz⟩
  rw [mem_diamond] at hz
  rcases hz with ⟨⟨hxl, hxu, hyl, hyu⟩, hxy⟩
  change (east (x, y) ∈ diamond 3 ∧ north (x, y) ∈ diamond 3 ∧
    west (x, y) ∈ diamond 3 ∧ south (x, y) ∈ diamond 3)
  interval_cases x <;> interval_cases y <;>
    norm_num [east, north, west, south, mem_diamond] at *

lemma diamondTwoToFour_not_mem_internalBoundary (z : diamond 2) :
    diamondTwoToFour z ∉ internalBoundary (diamond 4) := by
  rw [mem_internalBoundary]
  push Not
  rcases z with ⟨⟨x, y⟩, hz⟩
  rw [mem_diamond] at hz
  rcases hz with ⟨⟨hxl, hxu, hyl, hyu⟩, hxy⟩
  change (east (x, y) ∈ diamond 4 ∧ north (x, y) ∈ diamond 4 ∧
    west (x, y) ∈ diamond 4 ∧ south (x, y) ∈ diamond 4)
  interval_cases x <;> interval_cases y <;>
    norm_num [east, north, west, south, mem_diamond] at *

/-- The literal separating-circuit data for the three strictly nested finite
square-lattice domains. -/
theorem strictDiamondCommonCircuitSpec :
    CommonCircuitSpliceSpec (squareLatticeModel (diamond 4) 0 1)
      (squareLatticeModel (diamond 3) 0 1) diamondTwoToFour diamondTwoToThree
      (internalBoundary (diamond 2)) :=
  nestedSquareLatticeCommonCircuitSpec
    (diamond_mono (by decide : 2 ≤ 3)) (diamond_mono (by decide : 3 ≤ 4))
    diamondTwoToFour_not_mem_internalBoundary diamondTwoToThree_not_mem_internalBoundary

/-- Vertices of the larger domain outside the smaller sampled domain. These
are revealed before the smaller-domain colouring is sampled. -/
abbrev StrictDiamondOuterExteriorVertex :=
  {z : diamond 4 // z.1 ∉ diamond 3}

def strictDiamondOuterObservation : Unit → StrictDiamondOuterExteriorVertex → diamond 4 :=
  fun _ z => z.1

def strictDiamondOuterStop :
    Coloring (squareLatticeModel (diamond 4) 0 1) → Unit :=
  fun _ => ()

lemma strictDiamondOuterObservation_rule :
    AdaptiveObservationRule strictDiamondOuterObservation strictDiamondOuterStop := by
  intro c d hcd
  rfl

/-- The resulting actual finite coupling. It is an adaptive outer-exploration
mixture followed by the successful common-circuit exchange, not a new
independent or periodic colouring law. -/
noncomputable def strictDiamondOuterBeforeInnerCoupling :=
  squareLatticeOuterBeforeInnerCoupling (diamond 4) (diamond 3)
    (by decide : (0 : ZMod 3) ≠ 1) (by decide : (0 : ZMod 3) ≠ 1)
    strictDiamondOuterObservation strictDiamondOuterStop
    diamondTwoToFour diamondTwoToThree (internalBoundary (diamond 2))
    strictDiamondCommonCircuitSpec

/-- Native client: the larger finite proper-colouring marginal is unchanged. -/
theorem strictDiamondOuterBeforeInnerCoupling_fst_client :
    strictDiamondOuterBeforeInnerCoupling.map (fun q => q.2.1) =
      squareLatticeUniformLaw (diamond 4) (by decide : (0 : ZMod 3) ≠ 1) := by
  exact squareLatticeOuterBeforeInnerCoupling_fst _ _ _ _ _ _
    strictDiamondOuterObservation_rule _ _ _ _

/-- Native client: the smaller finite proper-colouring marginal is unchanged. -/
theorem strictDiamondOuterBeforeInnerCoupling_snd_client :
    strictDiamondOuterBeforeInnerCoupling.map (fun q => q.2.2) =
      squareLatticeUniformLaw (diamond 3) (by decide : (0 : ZMod 3) ≠ 1) := by
  exact squareLatticeOuterBeforeInnerCoupling_snd _ _ _ _ _ _
    strictDiamondOuterObservation_rule _ _ _ _

/-- Native downstream consumer: arbitrary real exterior and second-sample
observables factor exactly after the successful-circuit splice. -/
theorem strictDiamondOuterBeforeInnerCoupling_expect_exterior_mul_client
    (G : ({z : diamond 4 // z ∉ Set.range diamondTwoToFour} → ZMod 3) → ℝ)
    (F : Coloring (squareLatticeModel (diamond 3) 0 1) → ℝ) :
    Coupling.expect strictDiamondOuterBeforeInnerCoupling
      (fun q => G (exteriorColorRestriction diamondTwoToFour q.2.1) * F q.2.2) =
    Coupling.expect (squareLatticeUniformLaw (diamond 4)
      (by decide : (0 : ZMod 3) ≠ 1))
      (fun a => G (exteriorColorRestriction diamondTwoToFour a)) *
        Coupling.expect (squareLatticeUniformLaw (diamond 3)
          (by decide : (0 : ZMod 3) ≠ 1)) F := by
  exact squareLatticeOuterBeforeInnerCoupling_expect_exterior_mul
    (diamond 4) (diamond 3) (by decide) (by decide)
    strictDiamondOuterObservation strictDiamondOuterStop strictDiamondOuterObservation_rule
    diamondTwoToFour diamondTwoToThree (internalBoundary (diamond 2))
    strictDiamondCommonCircuitSpec G F

/-- The target vertex surrounded by the common internal circuit. -/
def diamondTwoOrigin : diamond 2 := ⟨(0, 0), by norm_num [mem_diamond]⟩

/-- The actual finite origin disagreement event is contained in the exact
whole-interior event supplied to the next iteration/scale-loss stage. -/
theorem strictDiamondOuterBeforeInnerCoupling_origin_success_disagreement_eq_zero :
    strictDiamondOuterBeforeInnerCoupling.toOuterMeasure
      {q | q.1 = true ∧
        q.2.1.1 (diamondTwoToFour diamondTwoOrigin) ≠
          q.2.2.1 (diamondTwoToThree diamondTwoOrigin)} = 0 := by
  apply le_antisymm _ bot_le
  calc
    strictDiamondOuterBeforeInnerCoupling.toOuterMeasure
        {q | q.1 = true ∧
          q.2.1.1 (diamondTwoToFour diamondTwoOrigin) ≠
            q.2.2.1 (diamondTwoToThree diamondTwoOrigin)} ≤
      strictDiamondOuterBeforeInnerCoupling.toOuterMeasure
        {q | q.1 = true ∧ ¬ CommonInteriorAgreement diamondTwoToFour
          diamondTwoToThree q.2.1 q.2.2} := by
      apply strictDiamondOuterBeforeInnerCoupling.toOuterMeasure.mono
      intro q hq
      exact ⟨hq.1, fun hagree => hq.2 (hagree diamondTwoOrigin)⟩
    _ = 0 := squareLatticeOuterBeforeInnerCoupling_success_disagreement_eq_zero
      _ _ _ _ _ _ strictDiamondOuterObservation_rule _ _ _ _

/-- The exact finite disagreement/failure equation at the instantiated law. -/
theorem strictDiamondOuterBeforeInnerCoupling_disagreement_eq_failure_client :
    strictDiamondOuterBeforeInnerCoupling.toOuterMeasure
      {q | ¬ CommonInteriorAgreement diamondTwoToFour diamondTwoToThree q.2.1 q.2.2} =
    strictDiamondOuterBeforeInnerCoupling.toOuterMeasure {q | q.1 = false} := by
  exact squareLatticeOuterBeforeInnerCoupling_disagreement_eq_failure _ _ _ _ _ _
    strictDiamondOuterObservation_rule _ _ _ _

/-- The same common circuit on two copies of the original radius-three model,
used only to check that the swap changes an actual successful sample. -/
theorem sameDiamondCommonCircuitSpec :
    CommonCircuitSpliceSpec (squareLatticeModel (diamond 3) 0 1)
      (squareLatticeModel (diamond 3) 0 1) diamondTwoToThree diamondTwoToThree
      (internalBoundary (diamond 2)) :=
  nestedSquareLatticeCommonCircuitSpec (diamond_mono (by decide : 2 ≤ 3))
    (fun _ hz => hz) diamondTwoToThree_not_mem_internalBoundary
    diamondTwoToThree_not_mem_internalBoundary

/-- The existing actual plus and minus colourings agree on every point of the
selected internal circuit, although they differ inside it. -/
lemma diamondPlusMinus_commonCircuit :
    CommonCircuit diamondTwoToThree diamondTwoToThree (internalBoundary (diamond 2))
      diamondPlus_finite diamondMinus_finite := by
  intro k hk
  rcases k with ⟨⟨x, y⟩, hz⟩
  rw [mem_internalBoundary] at hk
  rw [mem_diamond] at hz
  rcases hz with ⟨⟨hxl, hxu, hyl, hyu⟩, hxy⟩
  change diamondPlus_finite.1 (diamondTwoToThree ⟨(x, y), by assumption⟩) =
    diamondMinus_finite.1 (diamondTwoToThree ⟨(x, y), by assumption⟩)
  interval_cases x <;> interval_cases y <;>
    norm_num [diamondTwoToThree, diamondPlus_finite_apply, diamondMinus_finite_apply,
      diamondPlusColor, diamondMinusColor, diamondOutside, alternatingColor,
      EvenVertex, unitCross, east, north, west, south, mem_diamond, parity_simps] at *

/-- On this actual successful pair, the Boolean success flag is true. -/
theorem diamondPlusMinus_output_success :
    (outerBeforeInnerOutput sameDiamondCommonCircuitSpec
      (diamondPlus_finite, diamondMinus_finite)).1 = true :=
  (outerBeforeInnerOutput_applied_iff _ _).mpr diamondPlusMinus_commonCircuit

/-- Nontriviality witness: after the swap, the first output has the second
sample's centre colour `1`, not the original first centre colour `2`. -/
theorem diamondPlusMinus_output_changes_centre :
    (outerBeforeInnerOutput sameDiamondCommonCircuitSpec
      (diamondPlus_finite, diamondMinus_finite)).2.1.1
        (diamondTwoToThree diamondTwoOrigin) = 1 ∧
    (outerBeforeInnerOutput sameDiamondCommonCircuitSpec
      (diamondPlus_finite, diamondMinus_finite)).2.1.1
        (diamondTwoToThree diamondTwoOrigin) ≠
      diamondPlus_finite.1 (diamondTwoToThree diamondTwoOrigin) := by
  have h := outerBeforeInnerOutput_agree_of_success sameDiamondCommonCircuitSpec
    (diamondPlus_finite, diamondMinus_finite) diamondPlusMinus_commonCircuit diamondTwoOrigin
  have hval : (outerBeforeInnerOutput sameDiamondCommonCircuitSpec
      (diamondPlus_finite, diamondMinus_finite)).2.1.1
        (diamondTwoToThree diamondTwoOrigin) = 1 := by
    simpa [outerBeforeInnerOutput, diamondTwoToThree, diamondTwoOrigin,
      diamondMinus_finite_apply, diamondMinusColor] using h
  refine ⟨hval, ?_⟩
  rw [hval]
  norm_num [diamondTwoToThree, diamondTwoOrigin, diamondPlusColor]
  decide

end
end SquareIce.RaySpinka
