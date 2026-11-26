import SquareIce.Probability.RaySpinkaCor42Geometry
import SquareIce.Probability.RaySpinkaPositiveSecondChildTrace

/-!
# Nontrivial clients for the Corollary 4.2 geometric fragment

These examples exercise the general vertical-shift and discrete level-crossing
mechanisms.  The finite examples are not used as substitutes for those general
proofs or for the loop-count estimates needed by Corollary 4.2.
-/

namespace SquareIce.RaySpinka.Cor42Geometry.Client

noncomputable section

/-- In the sharpest ascending example, the general gap theorem has exactly one
possible output, namely `24`. -/
theorem twentyGapClient_unique_24 :
    ∃! q : ℤ, q % 6 = 0 ∧ ((20 ≤ q ∧ q ≤ 26) ∨ (26 ≤ q ∧ q ≤ 20)) := by
  obtain ⟨q, hqmod, hq⟩ := exists_six_multiple_of_twenty_gap
    (H₀ := 0) (H₁ := 26) (x := 20) (y := 26)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hqeq : q = 24 := by omega
  subst q
  refine ⟨24, ⟨hqmod, hq⟩, ?_⟩
  intro y hy
  rcases hy.2 with hy | hy <;> omega

/-- The height `h(x,y)=x+y` used only by the path client. -/
private def diagonalClientHeight (z : ℤ × ℤ) : ℤ := z.1 + z.2

private lemma diagonalClientHeight_isHeight : IsHeight diagonalClientHeight := by
  intro v
  simp [diagonalClientHeight, east, north]

/-- Four consecutive eastward lattice vertices. -/
def clientPath : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0)]

private lemma clientPath_chain : clientPath.IsChain ColoringAdjacent := by
  norm_num [clientPath, List.isChain_cons_cons, ColoringAdjacent, east, north]

/-- The intermediate-value theorem really selects the unique interior vertex
at level two on the concrete path. -/
theorem pathClient_unique_level_two :
    ∃! z, z ∈ clientPath ∧ diagonalClientHeight z = 2 := by
  have hne : clientPath ≠ [] := by decide
  have hbetween : (diagonalClientHeight (clientPath.head hne) ≤ 2 ∧
      2 ≤ diagonalClientHeight (clientPath.getLast hne)) ∨
      (diagonalClientHeight (clientPath.getLast hne) ≤ 2 ∧
        2 ≤ diagonalClientHeight (clientPath.head hne)) := by
    left
    norm_num [diagonalClientHeight, clientPath]
  obtain ⟨z, hz, hzval⟩ := exists_on_path_of_between diagonalClientHeight_isHeight
    clientPath_chain hne hbetween
  have hzeq : z = (2, 0) := by
    simp only [clientPath, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      norm_num [diagonalClientHeight] at hzval
    rfl
  subst z
  refine ⟨(2, 0), by norm_num [clientPath, diagonalClientHeight], ?_⟩
  intro y hy
  have hymem := hy.1
  have hyval := hy.2
  simp only [clientPath, List.mem_cons, List.not_mem_nil, or_false] at hymem
  rcases hymem with rfl | rfl | rfl | rfl <;>
    norm_num [diagonalClientHeight] at hyval
  rfl

/-- Vertical shifting of the actual two-step radius-six essential trace leaves
it a two-loop trace.  The proof uses the general covariance theorem and the
already established, non-vacuous two-loop computation. -/
theorem positiveSecond_shifted_trace_length_two (a : ℤ) :
    ((genuineEssentialTrace 2 (shiftEssentialLoopDatum
      (positiveSecondParentOf positiveSecondVariantHeight
        positiveSecondVariantHeight_agrees) a)).map
      (fun δ => (δ.certificate.circuit, δ.certificate.enclosed, δ.height))).length = 2 := by
  obtain ⟨child, grandchild, ht, _⟩ := positiveSecondVariant_genuineEssentialTrace_two
  have hcov := genuineEssentialTrace_verticalShift_covariance
    (parent := positiveSecondParentOf positiveSecondVariantHeight
      positiveSecondVariantHeight_agrees)
    (parent' := shiftEssentialLoopDatum
      (positiveSecondParentOf positiveSecondVariantHeight
        positiveSecondVariantHeight_agrees) a)
    (a := a) (fun _ => rfl) rfl rfl 2
  have hlen := congrArg List.length hcov
  rw [ht] at hlen
  simpa using hlen

end
end SquareIce.RaySpinka.Cor42Geometry.Client
