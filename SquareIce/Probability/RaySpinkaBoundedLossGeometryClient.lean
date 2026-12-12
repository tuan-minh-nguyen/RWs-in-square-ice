import SquareIce.Probability.RaySpinkaGuardedAnnulusLoss
import SquareIce.Probability.RaySpinkaCor43SourceGeometry

set_option warningAsError true

/-! We verify the geometric conditions in Ray–Spinka (4.8)
from the bound on the dyadic scale decrease at the stopping time. -/

open SquareIce.RaySpinka
namespace SquareIce.RaySpinka.Equation47M5
noncomputable section

/-- At a positive selected exponent the defining dyadic box exists.
At exponent zero an additional unit-box premise would be necessary. -/
lemma vertexBox_enclosedDyadicExponent_of_positive
    {D : Finset (ℤ × ℤ)} {v : ℤ × ℤ}
    (hpos : 0 < enclosedDyadicExponent D v) :
    vertexBox v (2 ^ enclosedDyadicExponent D v) ⊆ D := by
  classical
  let s := enclosedDyadicExponent D v
  have hs : enclosedDyadicExponent D v = s := rfl
  have hs0 : s ≠ 0 := Nat.ne_of_gt hpos
  unfold enclosedDyadicExponent at hs
  exact (Nat.findGreatest_eq_iff.mp hs).2.1 hs0

/-- A loss at most a, with a < s, excludes genuine failure and implies
all four domain relations of equation (4.8). No unit-box premise is
introduced for the new domain. -/
theorem exists_boundedLossGeometry_of_stoppedDyadicLoss_le
    {h h' : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    {D : Finset (ℤ × ℤ)} {new newPrime : Option (Finset (ℤ × ℤ))}
    {a s : ℕ} (T : StoppedStepSpec h h' v (some D) new newPrime)
    (hs : enclosedDyadicExponent D v = s)
    (has : a < s)
    (hloss : stoppedDyadicLoss (v := v) (some D) newPrime ≤ a) :
    ∃ E D', new = some E ∧ newPrime = some D' ∧
      BoundedLossGeometry v a s D D' E := by
  cases T with
  | noFirst old hno =>
      simp [stoppedDyadicLoss, hs] at hloss
      omega
  | noSecond old E hnested first hno =>
      simp [stoppedDyadicLoss, hs] at hloss
      omega
  | next old E D' hnested hprime first second =>
      have hle : enclosedDyadicExponent D' v ≤ s := by
        rw [← hs]
        exact enclosedDyadicExponent_mono (hprime.trans hnested) v
      have hlo : s - a ≤ enclosedDyadicExponent D' v := by
        simp only [stoppedDyadicLoss, dyadicRadiusDecrement, hs] at hloss
        omega
      have hp : 0 < enclosedDyadicExponent D' v := by omega
      have hbox : vertexBox v (2 ^ (s - a)) ⊆ D' :=
        (vertexBox_subset_vertexBox v
          (Nat.pow_le_pow_right (by omega) hlo)).trans
          (vertexBox_enclosedDyadicExponent_of_positive hp)
      refine ⟨E, D', rfl, rfl, hbox, hprime, hnested, ?_⟩
      intro hbad
      have hmax := le_enclosedDyadicExponent hbad
      rw [hs] at hmax
      omega

end
end SquareIce.RaySpinka.Equation47M5
