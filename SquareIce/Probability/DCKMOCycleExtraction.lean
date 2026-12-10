import SquareIce.Probability.DCKMOCycleInterior

/-!
# Extracting a simple cycle with odd ray parity

When paths in four rectangles are concatenated, the resulting walk
can revisit faces. We remove closed portions of even ray parity,
or find a simple cycle of odd ray parity on the original support.
-/

set_option autoImplicit false
set_option warningAsError true

open SimpleGraph SquareIce Environment InfiniteVolume SquareIce.RaySpinkaGeneralHeight

namespace SquareIce.DCKMOQuadParity

private theorem latticeWalkRayParity_short_closed {u x : Lattice} (p : latticeGraph.Walk u u)
    (hp : p.length < 3) : latticeWalkRayParity p x = 0 := by
  cases p with
  | nil => rfl
  | @cons _ v _ huv q =>
    cases q with
    | nil => exact (latticeGraph.irrefl huv).elim
    | @cons _ w _ hvw r =>
      cases r with
      | nil =>
        simp only [latticeWalkRayParity, Walk.edges_cons, Walk.edges_nil,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [show s(v, u) = s(u, v) from Sym2.eq_swap, add_self_eq_zero]
      | cons _ _ => simp only [Walk.length_cons] at hp; omega

private theorem path_or_odd_cycle_of_walk {u v x : Lattice} (p : latticeGraph.Walk u v) :
    (∃ q : latticeGraph.Walk u v, q.IsPath ∧ q.support ⊆ p.support ∧
      latticeWalkRayParity q x = latticeWalkRayParity p x) ∨
    ∃ a : Lattice, ∃ c : latticeGraph.Walk a a,
      c.IsCycle ∧ c.support ⊆ p.support ∧ latticeWalkRayParity c x = 1 := by
  classical
  induction p with
  | nil => exact Or.inl ⟨Walk.nil, Walk.IsPath.nil, List.Subset.refl _, rfl⟩
  | @cons a b d hab p ih =>
    rcases ih with ⟨q, hq, hsub, he⟩ | ⟨z, c, hc, hs, hr⟩
    swap
    · exact Or.inr ⟨z, c, hc, fun y hy => List.mem_cons_of_mem _ (hs hy), hr⟩
    have he' : latticeWalkRayParity (Walk.cons hab q) x = latticeWalkRayParity (Walk.cons hab p) x := by
      simp only [latticeWalkRayParity, Walk.edges_cons, List.map_cons, List.sum_cons] at he ⊢
      rw [he]
    by_cases ha : a ∈ q.support
    swap
    · refine Or.inl ⟨Walk.cons hab q, hq.cons ha, ?_, he'⟩
      simp only [Walk.support_cons]
      exact List.cons_subset_cons _ hsub
    let c := Walk.cons hab (q.takeUntil a ha)
    let r := q.dropUntil a ha
    have hsplit : c.append r = Walk.cons hab q := by
      change Walk.cons hab ((q.takeUntil a ha).append (q.dropUntil a ha)) = _
      rw [Walk.take_spec]
    have hpar : latticeWalkRayParity c x + latticeWalkRayParity r x =
        latticeWalkRayParity (Walk.cons hab p) x := by
      rw [← latticeWalkRayParity_append, hsplit, he']
    by_cases hzero : latticeWalkRayParity c x = 0
    · rw [hzero, zero_add] at hpar
      exact Or.inl ⟨r, hq.dropUntil ha, fun y hy => List.mem_cons_of_mem _
        (hsub (q.support_dropUntil_subset_support ha hy)), hpar⟩
    have hlen : 3 ≤ c.length := le_of_not_gt (fun h => hzero (latticeWalkRayParity_short_closed c h))
    have hcycle : c.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa only [c, Walk.tail_cons, Walk.getVert_cons_succ, Walk.isPath_copy] using hq.takeUntil ha, hlen⟩
    refine Or.inr ⟨a, c, hcycle, ?_, ?_⟩
    · intro y hy
      change y ∈ a :: (q.takeUntil a ha).support at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Walk.start_mem_support _
      · exact List.mem_cons_of_mem _ (hsub (q.support_takeUntil_subset_support ha hy))
    · let z := latticeWalkRayParity c x
      have hval : z.val = 0 ∨ z.val = 1 := by have := ZMod.val_lt z; omega
      rcases hval with hval | hval
      · exact (hzero (by simpa only [hval, Nat.cast_zero] using (ZMod.natCast_zmod_val z).symm)).elim
      · simpa only [hval, Nat.cast_one] using (ZMod.natCast_zmod_val z).symm

/-- A closed walk surrounding a primal vertex contains a simple cycle
surrounding the same vertex, with no additional faces. -/
theorem exists_cycle_of_mem_latticeCycleInterior {u x : Lattice} (p : latticeGraph.Walk u u)
    (hx : x ∈ latticeCycleInterior p) :
    ∃ a : Lattice, ∃ c : latticeGraph.Walk a a,
      c.IsCycle ∧ c.support ⊆ p.support ∧ x ∈ latticeCycleInterior c := by
  rcases path_or_odd_cycle_of_walk (x := x) p with ⟨q, hq, _, he⟩ | ⟨a, c, hc, hs, hr⟩
  · rw [(Walk.isPath_iff_nil.mp hq).eq_nil] at he
    exact (zero_ne_one (he.trans hx)).elim
  · exact ⟨a, c, hc, hs, hr⟩

end SquareIce.DCKMOQuadParity
