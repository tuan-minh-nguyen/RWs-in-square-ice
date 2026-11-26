import SquareIce.Probability.RaySpinkaAdaptiveLoop

/-!
# The short return window in Ray--Spinka, Corollary 4.3

This file isolates one deterministic step of the first-zero-mod-6 argument.
It proves no probability estimate and no assertion about essential loops.
The actual probabilistic inputs are the essential-history sign law and the
central-binomial estimate, both of which remain separate.
-/

open SquareIce.RaySpinka

namespace SquareIce.RaySpinka.SourceAudit

private lemma zeroHeightWalkLength_le_add_two (N' : ℕ) :
    zeroHeightWalkLength N' ≤ N' + 2 := by
  unfold zeroHeightWalkLength
  split <;> omega

/-- If a unit-step integer walk returns to zero at the parity-corrected time
`zeroHeightWalkLength N'`, then *every* value divisible by three strictly
after `N'` and up to that return time is itself zero.

The point is that this window has length at most two.  A nonzero multiple of
three cannot be one step away from the final zero.  No first-hit assumption is
needed in this formulation, so it applies in particular at the first such hit.
-/
theorem eq_zero_of_modThree_mem_zeroHeightReturnWindow
    (S : ℕ → ℤ) (hstep : ∀ i, |S (i + 1) - S i| = 1)
    (N' m : ℕ) (hmlo : N' < m)
    (hmhi : m ≤ zeroHeightWalkLength N') (hmod : S m % 3 = 0)
    (hend : S (zeroHeightWalkLength N') = 0) : S m = 0 := by
  have hwindow := zeroHeightWalkLength_le_add_two N'
  by_cases hmend : m = zeroHeightWalkLength N'
  · simpa [hmend] using hend
  · have hmnext : m + 1 = zeroHeightWalkLength N' := by omega
    have hsmall : |S m| = 1 := by
      have hs := hstep m
      rw [hmnext, hend] at hs
      simpa using hs
    rcases (abs_eq (show (0 : ℤ) ≤ 1 by norm_num)).mp hsmall with hm | hm
    · rw [hm] at hmod
      norm_num at hmod
    · rw [hm] at hmod
      norm_num at hmod

/-- First-hit form of the short-window lemma.  The extra minimality assumption
records the quantifier used by Corollary 4.3, although the stronger preceding
lemma does not need it. -/
theorem first_modThree_eq_zero_of_zeroHeightReturn
    (S : ℕ → ℤ) (hstep : ∀ i, |S (i + 1) - S i| = 1)
    (N' m : ℕ) (hmlo : N' < m)
    (hmhi : m ≤ zeroHeightWalkLength N') (hmod : S m % 3 = 0)
    (_hfirst : ∀ j, N' < j → j < m → S j % 3 ≠ 0)
    (hend : S (zeroHeightWalkLength N') = 0) : S m = 0 :=
  eq_zero_of_modThree_mem_zeroHeightReturnWindow
    S hstep N' m hmlo hmhi hmod hend

#print axioms zeroHeightWalkLength_le_add_two

end SquareIce.RaySpinka.SourceAudit

#print axioms SquareIce.RaySpinka.SourceAudit.eq_zero_of_modThree_mem_zeroHeightReturnWindow
#print axioms SquareIce.RaySpinka.SourceAudit.first_modThree_eq_zero_of_zeroHeightReturn
