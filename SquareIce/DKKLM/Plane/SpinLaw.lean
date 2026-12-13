import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Distributions.Uniform
import SquareIce.InfiniteVolume.Basic

/-! The unpinned full-plane square-ice law used for the spin events of
DKKLM, arXiv:2603.06268v1, Sections 14 and 16. -/

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory Set

namespace SquareIce.TorusLimit

/-- The additive representative of the unpinned Boolean gauge. -/
def twoGaugeOffset (g : Bool) : ℤ := if g then 2 else 0

@[simp] lemma twoGaugeOffset_false : twoGaugeOffset false = 0 := rfl

@[simp] lemma twoGaugeOffset_true : twoGaugeOffset true = 2 := rfl

namespace DKKLMAuxiliary.PlaneExterior

/-- The full-plane arrow configuration and its independent gauge. -/
abbrev PlaneSpinState := Environment × Bool

/-- The height with the gauge retained. -/
def planeHeight (s : PlaneSpinState) : ℤ × ℤ → ℤ :=
  fun z => normalizedHeight s.1 z + twoGaugeOffset s.2

namespace Client

noncomputable def uniformGauge : ProbabilityMeasure Bool :=
  ⟨(PMF.uniformOfFintype Bool).toMeasure, inferInstance⟩

/-- The plane spin law at square ice, with the uniform gauge independent
of the arrows. -/
noncomputable def planeSpinLaw (π : ProbabilityMeasure Environment) :
    ProbabilityMeasure PlaneSpinState := π.prod uniformGauge

/-- Forgetting the gauge recovers the arrow law. -/
theorem map_fst_planeSpinLaw (π : ProbabilityMeasure Environment) :
    Measure.map Prod.fst (planeSpinLaw π : Measure PlaneSpinState) = (π : Measure Environment) := by
  change Measure.map Prod.fst ((π : Measure Environment).prod (uniformGauge : Measure Bool)) = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- An event containing the zero-gauge copy of an arrow event has at least
half its probability. -/
theorem measure_le_two_mul_planeSpinLaw (π : ProbabilityMeasure Environment)
    {A : Set Environment} {B : Set PlaneSpinState} (h : ∀ ω ∈ A, (ω, false) ∈ B) :
    (π : Measure Environment) A ≤ 2 * (planeSpinLaw π : Measure PlaneSpinState) B := by
  have hhalf : (uniformGauge : Measure Bool) ({false} : Set Bool) = (2 : ℝ≥0∞)⁻¹ := by
    change (PMF.uniformOfFintype Bool).toMeasure {false} = _
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton false)]
    simp [PMF.uniformOfFintype_apply]
  have hmass : (planeSpinLaw π : Measure PlaneSpinState) (A ×ˢ ({false} : Set Bool)) =
      (π : Measure Environment) A * (2 : ℝ≥0∞)⁻¹ := by
    change (π : Measure Environment).prod (uniformGauge : Measure Bool) _ = _
    rw [Measure.prod_prod, hhalf]
  calc
    (π : Measure Environment) A =
        2 * (planeSpinLaw π : Measure PlaneSpinState) (A ×ˢ ({false} : Set Bool)) := by
      rw [hmass, mul_left_comm, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    _ ≤ 2 * (planeSpinLaw π : Measure PlaneSpinState) B := by
      apply mul_le_mul_right
      apply measure_mono
      rintro ⟨ω, g⟩ ⟨hω, hg⟩
      have hg' : g = false := Set.mem_singleton_iff.mp hg
      subst g
      exact h ω hω

end Client
end DKKLMAuxiliary.PlaneExterior
end SquareIce.TorusLimit
