import SquareIce.RaySpinka.Estimates.EnclosingBoundaries

set_option autoImplicit false
set_option warningAsError true

/-!
# Nesting of domains with disjoint even boundaries

We test membership in one domain on the boundary of the other by an
auxiliary height function. We do not need a parametrisation of either
boundary by a simple circuit.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero
open FiniteAlternating (FiniteSimplyConnected VertexConnected)
open FiniteHeight FiniteColoringModel MaximalEvenDomain Coupling

variable {D I J : Finset Lattice} {h : Lattice → ℤ} {K L : ℤ}

private theorem hit_boundary {S : Set Lattice} (hs : VertexConnected S)
    {v w : Lattice} (hv : v ∈ S) (hw : w ∈ S) (hvi : v ∈ I) (hwi : w ∉ I) :
    ∃ z ∈ bd I, z ∈ S := by
  have p := hs.2 v hv w hw
  clear hw
  induction p with
  | refl => exact (hwi hvi).elim
  | @tail u w _ e ih =>
    by_cases hu : u ∈ I
    · exact ⟨u, mem_bd_iff.mpr ⟨hu, w, hwi, e.1⟩, e.2.1⟩
    · exact ih hu

/-- The sign of the auxiliary height records membership in $J$.
We assign absolute height two on the boundary of $I$, zero at the
other even vertices and one at every odd vertex. -/
private theorem boundary_side (hi : FiniteSimplyConnected I)
    (ei : ∀ z ∈ bd I, EvenVertex z) (ej : ∀ z ∈ bd J, EvenVertex z)
    (hd : ∀ z ∈ bd I, z ∉ bd J) {v w : Lattice}
    (hv : v ∈ bd I) (hw : w ∈ bd I) (hvj : v ∈ J) (hwj : w ∉ J) : False := by
  classical
  let f := fun z : Lattice => if EvenVertex z then
      (if z ∈ bd I then (if z ∈ J then (2 : ℤ) else -2) else 0)
    else if z ∈ J then 1 else -1
  have step {x y : Lattice} (e : ColoringAdjacent x y) (hx : EvenVertex x) :
      |f x - f y| = 1 := by
    have hy := (evenVertex_iff_not_of_adjacent e).mp hx
    simp only [f, if_pos hx, if_neg hy]
    by_cases hb : x ∈ bd I
    · have hxj : x ∈ J ↔ y ∈ J := by
        constructor
        · intro hx'
          by_contra hy'
          exact hd x hb (mem_bd_iff.mpr ⟨hx', y, hy', e⟩)
        · intro hy'
          by_contra hx'
          exact hy (ej y (mem_bd_iff.mpr ⟨hy', x, hx', coloringAdjacent_symm e⟩))
      simp only [if_pos hb, hxj]
      split <;> decide
    · rw [if_neg hb]
      split <;> decide
  have hf : IsHeight f := by
    rw [isHeight_iff_adjacent]
    intro x y e
    by_cases hx : EvenVertex x
    · exact step e hx
    · rw [abs_sub_comm]
      exact step (coloringAdjacent_symm e)
        ((evenVertex_iff_not_of_adjacent (coloringAdjacent_symm e)).mpr hx)
  obtain ⟨_, _, hs⟩ := same_level (L := 0) hi hf (by
    intro z hz
    refine ⟨ei z hz, ?_⟩
    simp only [f, if_pos (ei z hz), if_pos hz, sub_zero]
    split <;> decide)
  have he := (hs v hv).trans (hs w hw).symm
  simp [f, ei v hv, ei w hw, hv, hw, hvj, hwj] at he

/-- Two admissible domains containing the origin and having distinct
boundary heights are nested. -/
theorem boundary_nested (hi : Admissible D 0 (fun v => h v = K) I)
    (hj : Admissible D 0 (fun v => h v = L) J) (hne : K ≠ L) : I ⊆ J ∨ J ⊆ I := by
  by_contra! hn
  obtain ⟨x, hx, hxj⟩ := Finset.not_subset.mp hn.1
  obtain ⟨y, hy, hyi⟩ := Finset.not_subset.mp hn.2
  obtain ⟨a, ha⟩ := Finset.exists_notMem D
  obtain ⟨v, hv, hvj⟩ := hit_boundary hj.2.2.1.domain hj.2.1 hy hi.2.1 hyi
  obtain ⟨w, hw, hwj⟩ := hit_boundary hj.2.2.1.complement hxj
    (show a ∉ J from fun h => ha (hj.1 h)) hx (fun h => ha (hi.1 h))
  exact boundary_side hi.2.2.1 (fun z hz => (hi.2.2.2 z hz).1)
    (fun z hz => (hj.2.2.2 z hz).1)
    (fun z hzi hzj => hne ((hi.2.2.2 z hzi).2.symm.trans (hj.2.2.2 z hzj).2))
    hv hw hvj hwj

/-- A change in boundary height strictly decreases the domain. -/
theorem next_strict (hb : ∀ v ∈ bd D, h v = L)
    (hi : Admissible D 0 (fun v => h v = K) I) (hne : K ≠ L) : I.card < D.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hi.1, ?_⟩)
  rintro rfl
  obtain ⟨v, hv⟩ := internalBoundary_nonempty (D := I) hi.2.2.1.domain.1
  have hvb : v.1 ∈ bd I := Finset.mem_image.mpr ⟨v, hv, rfl⟩
  exact hne ((hi.2.2.2 v.1 hvb).2.symm.trans (hb v.1 hvb))

end SquareIce.RaySpinka.SelectedZero
