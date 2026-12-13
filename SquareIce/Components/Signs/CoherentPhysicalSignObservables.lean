import SquareIce.Components.Signs.CoherentE3

/-!
Bounded linear and quadratic observables in the corrected E3 coefficient class.

-/
open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3

variable {s : Finset OddFaceIndex}

/-- One physical component sign is selected-field coherent. -/
theorem selectedFieldCoherent_componentSign (i : s) :
    SelectedFieldCoherent (fun {ω} (_h : GoodSeeds s ω) ε =>
      ComponentSigns.spin (ε (componentIndex _h i))) := by
  intro ω η hω hη hgeom ε
  exact congrArg ComponentSigns.spin (transportSigns_componentIndex hgeom hω hη ε i).symm

/-- Every fixed real linear combination of physical component signs is a
bounded selected-field observable. The coefficients themselves depend on no
actual signs or non-selected geometry. -/
noncomputable def linearComponentSignObservable (a : s → ℝ) :
    SelectedSignObservable s (∑ i, |a i|) where
  apply _h ε := ∑ i, a i * ComponentSigns.spin (ε (componentIndex _h i))
  bounded _h ε := by
    calc
      |∑ i, a i * ComponentSigns.spin (ε (componentIndex _h i))|
          ≤ ∑ i, |a i * ComponentSigns.spin (ε (componentIndex _h i))| :=
            Finset.abs_sum_le_sum_abs ..
      _ = ∑ i, |a i| := by
            apply Finset.sum_congr rfl
            intro i _
            rcases ε (componentIndex _h i) <;> simp [ComponentSigns.spin]
  coherent := by
    intro ω η hω hη hgeom ε
    dsimp only
    apply Finset.sum_congr rfl
    intro i _
    rw [transportSigns_componentIndex hgeom hω hη ε i]

/-- The single-coordinate specialization, with an explicit bound. -/
noncomputable def singleComponentSignObservable (i : s) (a : ℝ) :
    SelectedSignObservable s |a| where
  apply _h ε := a * ComponentSigns.spin (ε (componentIndex _h i))
  bounded _h ε := by
    rw [abs_mul]
    rcases ε (componentIndex _h i) <;> simp [ComponentSigns.spin]
  coherent := by
    intro ω η hω hη hgeom ε
    dsimp only
    rw [transportSigns_componentIndex hgeom hω hη ε i]

/-- Product of two signed coordinates. This is the basic second-order shape
used by covariance and Parseval calculations. -/
noncomputable def componentSignProductObservable (i j : s) :
    SelectedSignObservable s 1 where
  apply _h ε := ComponentSigns.spin (ε (componentIndex _h i)) *
    ComponentSigns.spin (ε (componentIndex _h j))
  bounded _h ε := by
    rw [abs_mul]
    rcases ε (componentIndex _h i) <;> rcases ε (componentIndex _h j) <;>
      simp [ComponentSigns.spin]
  coherent := by
    intro ω η hω hη hgeom ε
    dsimp only
    rw [transportSigns_componentIndex hgeom hω hη ε i,
      transportSigns_componentIndex hgeom hω hη ε j]

end SquareIce.ComponentBandBridge.CompatibleO1.CoherentE3
