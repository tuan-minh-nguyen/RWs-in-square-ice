import Mathlib.Probability.Process.Filtration
import SquareIce.InfiniteVolume.Basic

set_option autoImplicit false
set_option warningAsError true

/-!
# Filtration of the retained domains

In the exploration of Ray–Spinka, §4.2, we record the retained domain and
whether the two interiors have been coupled. At time `i` we condition on
these observations at times `0` through `i`.
-/

open MeasureTheory SquareIce.InfiniteVolume

namespace SquareIce.RaySpinka.RetainedFiltration

variable {N : ℕ} (retained : ℕ → Fin N → Option (Finset Lattice))
    (success : ℕ → Fin N → Prop)

/-- We generate the σ-algebra at time `i` by all events concerning the
retained domain or success at some time `j ≤ i`. -/
def history : Filtration ℕ (inferInstance : MeasurableSpace (Fin N)) where
  seq i := MeasurableSpace.generateFrom {s | ∃ j ≤ i,
    (∃ A, s = retained j ⁻¹' A) ∨ s = {ω | success j ω}}
  mono' := by
    intro i k hik
    apply MeasurableSpace.generateFrom_mono
    rintro s ⟨j, hji, hs⟩
    exact ⟨j, hji.trans hik, hs⟩
  le' _ := le_top

theorem retained_measurable (i : ℕ) (A : Set (Option (Finset Lattice))) :
    MeasurableSet[history retained success i] (retained i ⁻¹' A) := by
  apply MeasurableSpace.measurableSet_generateFrom
  exact ⟨i, le_rfl, Or.inl ⟨A, rfl⟩⟩

theorem success_measurable (i : ℕ) :
    MeasurableSet[history retained success i] {ω | success i ω} := by
  apply MeasurableSpace.measurableSet_generateFrom
  exact ⟨i, le_rfl, Or.inr rfl⟩

end SquareIce.RaySpinka.RetainedFiltration
