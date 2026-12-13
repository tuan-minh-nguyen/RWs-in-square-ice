import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing nonnegativity hypotheses from finite weighted FKG

A finite weighted four-function inequality formulated for nonnegative
observables implies the same correlation inequality for arbitrary real
observables: add a constant at least `∑ |F|` and cancel the shifts. -/

open scoped BigOperators

namespace SquareIce.TorusLimit

noncomputable section

private lemma shift_cancel {A C Z E a b : ℝ}
    (h : (A + a * Z) * (C + b * Z) ≤
      Z * (E + b * A + a * C + (a * b) * Z)) : A * C ≤ Z * E := by
  nlinarith only [h]

/-- Generic finite shift argument, separated from any particular lattice or
probability model. -/
theorem weighted_fkg_of_monotone_of_nonneg_version {ι : Type*} [Fintype ι] [Preorder ι]
    (w : ι → ℝ)
    (base : ∀ F G : ι → ℝ, 0 ≤ F → 0 ≤ G → Monotone F → Monotone G →
      (∑ i, w i * F i) * (∑ i, w i * G i) ≤
        (∑ i, w i) * ∑ i, w i * (F i * G i))
    (F G : ι → ℝ) (hF : Monotone F) (hG : Monotone G) :
    (∑ i, w i * F i) * (∑ i, w i * G i) ≤
      (∑ i, w i) * ∑ i, w i * (F i * G i) := by
  let a : ℝ := ∑ i, |F i|
  let b : ℝ := ∑ i, |G i|
  let Z : ℝ := ∑ i, w i
  let A : ℝ := ∑ i, w i * F i
  let C : ℝ := ∑ i, w i * G i
  let E : ℝ := ∑ i, w i * (F i * G i)
  have hFa : 0 ≤ fun i => F i + a := by
    intro i
    have hterm : |F i| ≤ a := by
      dsimp [a]
      exact Finset.single_le_sum (fun j _ => abs_nonneg (F j)) (Finset.mem_univ i)
    have hneg := neg_abs_le (F i)
    change 0 ≤ F i + a
    linarith
  have hGb : 0 ≤ fun i => G i + b := by
    intro i
    have hterm : |G i| ≤ b := by
      dsimp [b]
      exact Finset.single_le_sum (fun j _ => abs_nonneg (G j)) (Finset.mem_univ i)
    have hneg := neg_abs_le (G i)
    change 0 ≤ G i + b
    linarith
  have hFA : (∑ i, w i * (F i + a)) = A + a * Z := by
    calc
      _ = ∑ i, (w i * F i + w i * a) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = A + a * Z := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        dsimp [A, Z]
        ring
  have hGB : (∑ i, w i * (G i + b)) = C + b * Z := by
    calc
      _ = ∑ i, (w i * G i + w i * b) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = C + b * Z := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        dsimp [C, Z]
        ring
  have hFG : (∑ i, w i * ((F i + a) * (G i + b))) =
      E + b * A + a * C + (a * b) * Z := by
    calc
      _ = ∑ i, (w i * (F i * G i) + b * (w i * F i) +
          a * (w i * G i) + (a * b) * w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = E + b * A + a * C + (a * b) * Z := by
        dsimp [E, A, C, Z]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h := base (fun i => F i + a) (fun i => G i + b) hFa hGb
    (fun _ _ hij => add_le_add (hF hij) (le_refl a))
    (fun _ _ hij => add_le_add (hG hij) (le_refl b))
  rw [hFA, hGB, hFG] at h
  exact shift_cancel h

end
end SquareIce.TorusLimit
