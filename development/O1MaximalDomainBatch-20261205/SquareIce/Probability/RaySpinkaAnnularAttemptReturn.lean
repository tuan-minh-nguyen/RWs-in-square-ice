import SquareIce.Probability.RaySpinkaWalkHittingClient
import SquareIce.Probability.RaySpinkaCor43ReturnGeometry

set_option warningAsError true

/-! Return geometry for a search for an exact zero circuit, followed on
failure by a separate colour-zero search in a smaller square. The return
circuit need not be the first among nonessential circuits. -/

namespace SquareIce.RaySpinka.AnnularAttempt
open SquareIce.RaySpinka

/-- The parity-corrected return lies at one of the first two inside times. -/
lemma correctedTime_bounds (j : ℕ) :
    j + 1 ≤ zeroHeightWalkLength j ∧ zeroHeightWalkLength j ≤ j + 2 := by
  unfold zeroHeightWalkLength
  split <;> omega

/-- For a nested sequence indexed by essential-loop times, if the first two
inside loops enclose the observation box, the parity-corrected return loop
is itself enclosed in the test box and encloses the observation box. -/
theorem correctedReturn_enclosure {X : Type*} {D : ℕ → Finset X}
    (hn : Antitone D) {j : ℕ} {inner outer : Finset X}
    (hout : D (j + 1) ⊆ outer) (hin : inner ⊆ D (j + 2)) :
    inner ⊆ D (zeroHeightWalkLength j) ∧ D (zeroHeightWalkLength j) ⊆ outer := by
  obtain ⟨h₁,h₂⟩ := correctedTime_bounds j
  exact ⟨hin.trans (hn h₂), (hn h₁).trans hout⟩

/-- A uniform positive conditional return probability on the event that
the number of essential loops outside the test box is bounded. This uses
the accepted fair-walk endpoint estimate, not any local mixing claim. -/
theorem bounded_return_probability {j B : ℕ} (hj : j ≤ B) :
    1 / (2 * Real.sqrt ((B + 2 : ℕ) : ℝ)) ≤
      walkReturnProbability (zeroHeightReturnIndex j) := by
  have hjt : zeroHeightWalkLength j ≤ B + 2 := by
    have h := (correctedTime_bounds j).2
    omega
  have hs : Real.sqrt (zeroHeightWalkLength j : ℝ) ≤ Real.sqrt ((B + 2 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hjt)
  have hp : 0 < Real.sqrt (zeroHeightWalkLength j : ℝ) := by
    apply Real.sqrt_pos.2
    have h := (correctedTime_bounds j).1
    exact_mod_cast (show 0 < zeroHeightWalkLength j by omega)
  calc
    _ ≤ 1 / (2 * Real.sqrt (zeroHeightWalkLength j : ℝ)) := by
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ _ := zeroHeightReturnProbability_lower j

/-- One step can lose the fixed attempt width plus twice the annular loss;
there is no tail event when this exceeds the original dyadic scale. -/
lemma loss_impossible_of_small_scale {s a u Snext : ℕ}
    (h : s < a + 2 * u) : ¬ a + 2 * u + 1 ≤ (s + 1) - Snext := by omega

lemma loss_bound_of_enclosure {s a u Snext : ℕ}
    (h : a + 2 * u ≤ s) (hnext : s - (a + 2 * u) + 1 ≤ Snext) :
    (s + 1) - Snext ≤ a + 2 * u := by omega

/-- On a bounded-loss transition, the previous outer test radius is at most
a fixed multiple of the next test radius. -/
lemma comparable_test_radii {s s' b : ℕ} (h : s ≤ s' + b) :
    2 ^ (s + 1) ≤ (2 : ℕ) ^ (b + 1) * 2 ^ s' := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end SquareIce.RaySpinka.AnnularAttempt
