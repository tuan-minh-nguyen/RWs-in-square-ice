import SquareIce.Probability.RaySpinkaReturnWindow

open SquareIce.RaySpinka
open SquareIce.RaySpinka.SourceAudit

namespace SquareIce.RaySpinka.SourceAudit.Client

/-- A nontrivial alternating unit-step walk, used to exercise the window theorem
without referring to a particular loop configuration. -/
def alternatingWalk (n : ℕ) : ℤ := if n % 2 = 0 then 0 else 1

lemma alternatingWalk_step (i : ℕ) :
    |alternatingWalk (i + 1) - alternatingWalk i| = 1 := by
  have hi : i % 2 < 2 := Nat.mod_lt _ (by omega)
  have hnext : (i + 1) % 2 = 1 - i % 2 := by omega
  unfold alternatingWalk
  rw [hnext]
  by_cases hi0 : i % 2 = 0
  · simp [hi0]
  · have hi1 : i % 2 = 1 := by omega
    simp [hi1]

/-- At `N' = 2`, Corollary 4.3's corrected length is four.  The generic window
lemma applies to the alternating walk at that return point. -/
theorem alternatingWalk_return_example : alternatingWalk 4 = 0 := by
  apply eq_zero_of_modThree_mem_zeroHeightReturnWindow
    alternatingWalk alternatingWalk_step 2 4
  · omega
  · norm_num [zeroHeightWalkLength]
  · norm_num [alternatingWalk]
  · norm_num [zeroHeightWalkLength, alternatingWalk]

end SquareIce.RaySpinka.SourceAudit.Client

#print axioms SquareIce.RaySpinka.SourceAudit.Client.alternatingWalk_step
#print axioms SquareIce.RaySpinka.SourceAudit.Client.alternatingWalk_return_example
