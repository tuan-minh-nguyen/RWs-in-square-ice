import SquareIce.Probability.DCKMORectangleIntersections
import SquareIce.Probability.DCKMOCycleExtraction

/-!
# The circuit from four rectangle crossings

The two crossings in each corner overlap meet. Concatenate walks
between these four intersections. A ray from the centre counts the
western part with odd parity and the other three parts with even
parity. We extract a simple cycle with the same odd parity.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph SquareIce Environment InfiniteVolume SquareIce.RaySpinkaGeneralHeight

namespace SquareIce.DCKMOQuadParity

private def walkBetweenSupportVertices {u v a b : Lattice} (p : latticeGraph.Walk u v)
    (ha : a ∈ p.support) (hb : b ∈ p.support) : latticeGraph.Walk a b := by
  classical
  exact (p.takeUntil a ha).reverse.append (p.takeUntil b hb)

private theorem walkBetweenSupportVertices_subset {u v a b : Lattice} (p : latticeGraph.Walk u v)
    (ha : a ∈ p.support) (hb : b ∈ p.support) : (walkBetweenSupportVertices p ha hb).support ⊆ p.support := by
  classical
  intro x hx
  simp only [walkBetweenSupportVertices, Walk.mem_support_append_iff, Walk.support_reverse,
    List.mem_reverse] at hx
  exact hx.elim (fun h => p.support_takeUntil_subset_support ha h) (fun h => p.support_takeUntil_subset_support hb h)

/-- The four crossings inside the annulus formed by the two squares
give a simple cycle of odd ray parity about their centre. Every face
of the cycle belongs to one of the four input walks. -/
theorem exists_cycle_of_four_rectangle_crossings (o : Lattice) {r R : ℤ} (hr : 0 < r) (hR : r < R)
    {aN bN aE bE aS bS aW bW : Lattice}
    (pN : latticeGraph.Walk aN bN) (pE : latticeGraph.Walk aE bE)
    (pS : latticeGraph.Walk aS bS) (pW : latticeGraph.Walk aW bW)
    (haN : aN.1 = o.1 - R) (hbN : bN.1 = o.1 + R)
    (haE : aE.2 = o.2 - R) (hbE : bE.2 = o.2 + R)
    (haS : aS.1 = o.1 - R) (hbS : bS.1 = o.1 + R)
    (haW : aW.2 = o.2 - R) (hbW : bW.2 = o.2 + R)
    (hN : ∀ u ∈ pN.support, u ∈ Set.Icc (o.1 - R) (o.1 + R) ×ˢ Set.Icc (o.2 + r) (o.2 + R))
    (hE : ∀ u ∈ pE.support, u ∈ Set.Icc (o.1 + r) (o.1 + R) ×ˢ Set.Icc (o.2 - R) (o.2 + R))
    (hS : ∀ u ∈ pS.support, u ∈ Set.Icc (o.1 - R) (o.1 + R) ×ˢ Set.Icc (o.2 - R) (o.2 - r))
    (hW : ∀ u ∈ pW.support, u ∈ Set.Icc (o.1 - R) (o.1 - r) ×ˢ Set.Icc (o.2 - R) (o.2 + R)) :
    ∃ u : Lattice, ∃ c : latticeGraph.Walk u u, c.IsCycle ∧ o ∈ latticeCycleInterior c ∧
      ∀ x ∈ c.support, x ∈ pN.support ∨ x ∈ pE.support ∨ x ∈ pS.support ∨ x ∈ pW.support := by
  obtain ⟨nw, hnwW, hnwN, _⟩ := orthogonal_band_crossings_intersect
    (l := o.1 - R) (r := o.1 - r) (s := o.2 + r) (t := o.2 + R)
    (by omega) (by omega) pW pN (by omega) (by omega) (by omega) (by omega)
    (fun x hx => (hW x hx).1) (fun x hx => (hN x hx).2)
  obtain ⟨ne, hneE, hneN, _⟩ := orthogonal_band_crossings_intersect
    (l := o.1 + r) (r := o.1 + R) (s := o.2 + r) (t := o.2 + R)
    (by omega) (by omega) pE pN (by omega) (by omega) (by omega) (by omega)
    (fun x hx => (hE x hx).1) (fun x hx => (hN x hx).2)
  obtain ⟨se, hseE, hseS, _⟩ := orthogonal_band_crossings_intersect
    (l := o.1 + r) (r := o.1 + R) (s := o.2 - R) (t := o.2 - r)
    (by omega) (by omega) pE pS (by omega) (by omega) (by omega) (by omega)
    (fun x hx => (hE x hx).1) (fun x hx => (hS x hx).2)
  obtain ⟨sw, hswW, hswS, _⟩ := orthogonal_band_crossings_intersect
    (l := o.1 - R) (r := o.1 - r) (s := o.2 - R) (t := o.2 - r)
    (by omega) (by omega) pW pS (by omega) (by omega) (by omega) (by omega)
    (fun x hx => (hW x hx).1) (fun x hx => (hS x hx).2)
  let N := walkBetweenSupportVertices pN hnwN hneN
  let E := walkBetweenSupportVertices pE hneE hseE
  let S := walkBetweenSupportVertices pS hseS hswS
  let W := walkBetweenSupportVertices pW hswW hnwW
  let w := N.append (E.append (S.append W))
  have hNP : latticeWalkRayParity N o = 0 := latticeWalkRayParity_eq_zero_of_missing_row N o (Or.inr rfl)
    (fun u hu => by
      have h : o.2 + r ≤ u.2 := (hN u (walkBetweenSupportVertices_subset pN hnwN hneN hu)).2.1
      omega)
  have hSP : latticeWalkRayParity S o = 0 := latticeWalkRayParity_eq_zero_of_missing_row S o (Or.inr rfl)
    (fun u hu => by
      have h : u.2 ≤ o.2 - r := (hS u (walkBetweenSupportVertices_subset pS hseS hswS hu)).2.2
      omega)
  have hEP : latticeWalkRayParity E o = 0 := latticeWalkRayParity_eq_zero_of_left E o
    (fun u hu => by
      have h : o.1 + r ≤ u.1 := (hE u (walkBetweenSupportVertices_subset pE hneE hseE hu)).1.1
      omega)
  have hWP : latticeWalkRayParity W o = 1 := by
    rw [latticeWalkRayParity_at_right _ _ (fun u hu => by
      have h : u.1 ≤ o.1 - r := (hW u (walkBetweenSupportVertices_subset pW hswW hnwW hu)).1.2
      omega)]
    have hl : sw.2 < o.2 := by have h : sw.2 ≤ o.2 - r := (hS sw hswS).2.2; omega
    have ht : ¬ nw.2 < o.2 := by have h : o.2 + r ≤ nw.2 := (hN nw hnwN).2.1; omega
    rw [if_pos hl, if_neg ht, add_zero]
  have hw : o ∈ latticeCycleInterior w := by
    change latticeWalkRayParity w o = 1
    simp only [w, latticeWalkRayParity_append, hNP, hEP, hSP, hWP, zero_add]
  obtain ⟨u, c, hc, hsub, ho⟩ := exists_cycle_of_mem_latticeCycleInterior w hw
  refine ⟨u, c, hc, ho, fun x hx => ?_⟩
  have h := hsub hx
  simp only [w, Walk.mem_support_append_iff] at h
  rcases h with h | h | h | h
  · exact Or.inl (walkBetweenSupportVertices_subset pN hnwN hneN h)
  · exact Or.inr (Or.inl (walkBetweenSupportVertices_subset pE hneE hseE h))
  · exact Or.inr (Or.inr (Or.inl (walkBetweenSupportVertices_subset pS hseS hswS h)))
  · exact Or.inr (Or.inr (Or.inr (walkBetweenSupportVertices_subset pW hswW hnwW h)))

end SquareIce.DCKMOQuadParity
