import SquareIce.Probability.RaySpinkaSignedExteriorSplice

set_option warningAsError true
set_option maxHeartbeats 1000000

/-! Finite outside-in exploration. All newly observed vertices are adjacent
to a previously observed vertex whose height is not zero modulo six.
Every actual separating zero-mod-six boundary protects its strict interior.
The planar identification of the terminal observed boundary with the
source's outermost diagonal loop is a separate geometric obligation. -/
open scoped BigOperators
namespace SquareIce.RaySpinka.ExteriorExploration
open SquareIce SquareIce.RaySpinka FiniteColoringModel FiniteHeight
open SquareIce.RaySpinka.EvenDomainPadding
open SquareIce.RaySpinka.SignedExteriorSplice
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {D : Finset (ℤ × ℤ)}

/-- A vertex of the current finite domain is available for an exterior step
if it is adjacent to a revealed vertex not on a zero-mod-six level. -/
def Available (h : Height01 D) (S : Finset D) (v : D) : Prop :=
  v ∉ S ∧ ∃ w ∈ S, (h.1 w) % 6 ≠ 0 ∧ ColoringAdjacent v.1 w.1

/-- The step depends only on observations already made. -/
theorem available_congr (h g : Height01 D) (S : Finset D)
    (heq : ∀ w ∈ S, |h.1 w| = |g.1 w|) (v : D) :
    Available h S v ↔ Available g S v := by
  have hm (w : D) (hw : w ∈ S) : h.1 w % 6 = 0 ↔ g.1 w % 6 = 0 := by
    have habs := heq w hw
    have hsign : h.1 w = g.1 w ∨ h.1 w = -g.1 w := by
      rcases le_total 0 (h.1 w) with hh | hh
      · rcases le_total 0 (g.1 w) with hg | hg
        · rw [abs_of_nonneg hh, abs_of_nonneg hg] at habs
          exact Or.inl habs
        · rw [abs_of_nonneg hh, abs_of_nonpos hg] at habs
          exact Or.inr habs
      · rcases le_total 0 (g.1 w) with hg | hg
        · rw [abs_of_nonpos hh, abs_of_nonneg hg] at habs
          exact Or.inr (by omega)
        · rw [abs_of_nonpos hh, abs_of_nonpos hg] at habs
          exact Or.inl (by omega)
    rcases hsign with hh | hh
    · rw [hh]
    · rw [hh]
      omega
  constructor <;> rintro ⟨hv,w,hw,hz,ha⟩
  · exact ⟨hv,w,hw,fun hg => hz ((hm w hw).mpr hg),ha⟩
  · exact ⟨hv,w,hw,fun hh => hz ((hm w hw).mp hh),ha⟩

/-- The complete next set of possible observations is finite. -/
def frontier (h : Height01 D) (S : Finset D) : Finset D :=
  Finset.univ.filter (Available h S)

lemma mem_frontier (h : Height01 D) (S : Finset D) (v : D) :
    v ∈ frontier h S ↔ Available h S v := by simp [frontier]

theorem frontier_congr (h g : Height01 D) (S : Finset D)
    (heq : ∀ w ∈ S, |h.1 w| = |g.1 w|) : frontier h S = frontier g S := by
  ext v
  rw [mem_frontier,mem_frontier]
  exact available_congr h g S heq v

/-- No strict interior point has been revealed. -/
def OutsideOnly (E : Finset (ℤ × ℤ)) (S : Finset D) : Prop :=
  ∀ v ∈ S, Retained (E := E) v

/-- Every vertex of the separating boundary is blocked by the exploration. -/
def ZeroModSixBoundary (E : Finset (ℤ × ℤ)) (h : Height01 D) : Prop :=
  ∀ v : D, (∃ hv : v.1 ∈ E, (⟨v.1,hv⟩ : E) ∈ internalBoundary E) →
    h.1 v % 6 = 0

/-- Every possible next observation is still outside the protected strict
interior. No probabilistic estimate or choice of loop is needed here. -/
theorem retained_of_available (E : Finset (ℤ × ℤ))
    (h : Height01 D) (S : Finset D) (hE : ZeroModSixBoundary E h)
    (hS : OutsideOnly E S) {v : D} (hv : Available h S v) :
    Retained (E := E) v := by
  obtain ⟨_,w,hw,hpass,ha⟩ := hv
  rcases hS w hw with hout | hb
  · by_cases he : v.1 ∈ E
    · exact Or.inr ⟨he,boundary_of_adjacent_outside he hout ha⟩
    · exact Or.inl he
  · exact (hpass (hE w hb)).elim

/-- Reveal the whole frontier in a deterministic round. Individual sites
may instead be revealed sequentially in any history-dependent order. -/
def round (h : Height01 D) (S : Finset D) : Finset D := S ∪ frontier h S

theorem outsideOnly_round (E : Finset (ℤ × ℤ)) (h : Height01 D)
    (S : Finset D) (hE : ZeroModSixBoundary E h) (hS : OutsideOnly E S) :
    OutsideOnly E (round h S) := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact hS v hv
  · exact retained_of_available E h S hE hS ((mem_frontier h S v).mp hv)

/-- The set of observations after n rounds. -/
def run (h : Height01 D) (S : Finset D) : ℕ → Finset D
  | 0 => S
  | n+1 => round h (run h S n)

theorem outsideOnly_run (E : Finset (ℤ × ℤ)) (h : Height01 D)
    (S : Finset D) (hE : ZeroModSixBoundary E h) (hS : OutsideOnly E S) (n : ℕ) :
    OutsideOnly E (run h S n) := by
  induction n with
  | zero => exact hS
  | succ n ih => exact outsideOnly_round E h _ hE ih

lemma subset_round (h : Height01 D) (S : Finset D) : S ⊆ round h S := by
  intro v hv
  exact Finset.mem_union_left _ hv

lemma round_ne_of_frontier_nonempty (h : Height01 D) (S : Finset D)
    (hn : (frontier h S).Nonempty) : S ≠ round h S := by
  obtain ⟨v,hv⟩ := hn
  have hnot := ((mem_frontier h S v).mp hv).1
  intro he
  exact hnot (he.symm ▸ Finset.mem_union_right S hv)

/-- Starting outside a larger subdomain is also outside the strict interior
of every smaller subdomain. -/
theorem outsideOnly_of_nested {E G : Finset (ℤ × ℤ)} (hGE : G ⊆ E)
    (S : Finset D) (hS : OutsideOnly E S) : OutsideOnly G S := by
  intro v hv
  rcases hS v hv with hn | ⟨he,hb⟩
  · exact Or.inl (fun h => hn (hGE h))
  · by_cases hg : v.1 ∈ G
    · exact Or.inr ⟨hg,boundary_restrict hGE ⟨v.1,he⟩ hb hg⟩
    · exact Or.inl hg

end
end SquareIce.RaySpinka.ExteriorExploration
