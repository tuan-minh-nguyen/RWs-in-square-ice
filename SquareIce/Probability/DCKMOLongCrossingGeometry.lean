import SquareIce.Probability.DCKMOBridgeSelection

/-!
# Joining consecutive middle-strip bridges

We join walks whose bottom endpoints are interlaced, and extract
a walk between two prescribed columns. This is the path inclusion
used in DCKMO (3.13), DOI 10.4171/JEMS/1436.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph
open SquareIce Environment InfiniteVolume SquareIce.RaySpinkaGeneralHeight
open SquareIce.DCKMOStripBoundary SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- The successive bottom slits in the proof of DCKMO Proposition 3.6. -/
def stripBridgeSlit (w : ℤ) (j : ℕ) : Set ℤ := Set.Icc ((j : ℤ) * w) (((j : ℤ) + 1) * w)

/-- A high horizontal crossing of a rectangle in the middle strip. -/
def StripLongCrossing (l r : ℤ) (n : ℕ) (h : Lattice → ℤ) (b : ℤ) : Prop :=
  ∃ a z : Lattice, ∃ p : latticeGraph.Walk a z, a.1 = l ∧ z.1 = r ∧
    ∀ x ∈ p.support, x ∈ stripRectangle l r n ∧ b ≤ h x

private theorem stripWalk_between_bridge_ends {n : ℕ} {h : Lattice → ℤ} {b : ℤ} {a z u v : Lattice}
    (p : latticeGraph.Walk a z) (q : latticeGraph.Walk u v)
    (ha : a.2 = 0) (hz : z.2 = 0) (hu : u.2 = 0) (hv : v.2 = 0)
    (hp : ∀ x ∈ p.support, x ∈ stripFaces n ∧ b ≤ h x)
    (hq : ∀ x ∈ q.support, x ∈ stripFaces n ∧ b ≤ h x)
    (hau : a.1 ≤ u.1) (huz : u.1 ≤ z.1) (hzv : z.1 ≤ v.1) :
    ∃ t : latticeGraph.Walk z v, ∀ x ∈ t.support, x ∈ stripFaces n ∧ b ≤ h x := by
  obtain ⟨x, hx, hx'⟩ := bottomWalks_intersect_of_interlaced p q ha hz hu hv
    (fun x hx => (hp x hx).1.2.1) (fun x hx => (hq x hx).1.2.1) hau huz hzv
  refine ⟨(p.dropUntil x hx).reverse.append (q.dropUntil x hx'), fun y hy => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy
  exact hy.elim (fun hh => hp y (p.support_dropUntil_subset_support hx hh))
    (fun hh => hq y (q.support_dropUntil_subset_support hx' hh))

theorem stripLongCrossing_of_walk {n : ℕ} {h : Lattice → ℤ} {b l r : ℤ}
    {a z : Lattice} (p : latticeGraph.Walk a z) (hlr : l ≤ r) (ha : a.1 ≤ l) (hz : r ≤ z.1)
    (hp : ∀ x ∈ p.support, x ∈ stripFaces n ∧ b ≤ h x) :
    StripLongCrossing l r n h b := by
  classical
  let P (k : ℕ) := ∃ u v : Lattice, ∃ q : latticeGraph.Walk u v,
    u.1 = l ∧ v.1 = r ∧ q.length = k ∧ ∀ x ∈ q.support, x ∈ stripFaces n ∧ b ≤ h x
  have hex : ∃ k, P k := by
    obtain ⟨v, hv, hvr⟩ := exists_vertex_on_vertical_line p r (ha.trans hlr) hz
    let q := p.takeUntil v hv
    obtain ⟨u, hu, hul⟩ := exists_vertex_on_vertical_line q l ha (hlr.trans hvr.symm.le)
    exact ⟨_, u, v, q.dropUntil u hu, hul, hvr, rfl, fun x hx =>
      hp x (p.support_takeUntil_subset_support hv (q.support_dropUntil_subset_support hu hx))⟩
  obtain ⟨u, v, q, hul, hvr, hlen, hq⟩ := Nat.find_spec hex
  refine ⟨u, v, q, hul, hvr, fun x hx => ⟨⟨⟨?_, ?_⟩, (hq x hx).1.2⟩, (hq x hx).2⟩⟩
  · by_contra! h
    let t := q.dropUntil x hx
    obtain ⟨y, hy, hyl⟩ := exists_vertex_on_vertical_line t l h.le (hlr.trans hvr.symm.le)
    have ht : P (t.dropUntil y hy).length :=
      ⟨y, v, t.dropUntil y hy, hyl, hvr, rfl, fun z hz =>
        hq z (q.support_dropUntil_subset_support hx (t.support_dropUntil_subset_support hy hz))⟩
    have hne : x ≠ u := fun e => (ne_of_lt h) (e ▸ hul)
    have hlt := (t.length_dropUntil_le_length hy).trans_lt (Walk.length_dropUntil_lt_length hx hne)
    exact (not_lt_of_ge (Nat.find_min' hex ht)) (hlen ▸ hlt)
  · by_contra! h
    let t := q.takeUntil x hx
    obtain ⟨y, hy, hyr⟩ := exists_vertex_on_vertical_line t r (hul.le.trans hlr) h.le
    have ht : P (t.takeUntil y hy).length :=
      ⟨u, y, t.takeUntil y hy, hul, hyr, rfl, fun z hz =>
        hq z (q.support_takeUntil_subset_support hx (t.support_takeUntil_subset_support hy hz))⟩
    have hne : x ≠ v := fun e => (ne_of_gt h) (e ▸ hvr)
    have hlt := (t.length_takeUntil_le_length hy).trans_lt (Walk.length_takeUntil_lt_length hx hne)
    exact (not_lt_of_ge (Nat.find_min' hex ht)) (hlen ▸ hlt)

/-- A chain of consecutive bridges forces a long crossing of the
middle strip. The entire chain uses the same threshold. -/
theorem stripLongCrossing_of_consecutive_bridges {n : ℕ} {w b : ℤ} (hw : 0 ≤ w)
    (h : Lattice → ℤ) (m : ℕ)
    (hBr : ∀ i ≤ m, StripBridgeIn (stripFaces n) (stripBridgeSlit w i) (stripBridgeSlit w (i + 2)) h b) :
    StripLongCrossing w (((m : ℤ) + 2) * w) n h b := by
  classical
  have hBr' (i : Fin (m + 1)) := hBr i (by omega)
  choose a z p ha hz haI hzI hp using hBr'
  let start : Fin (m + 1) := ⟨0, by omega⟩
  have hjoin (i : ℕ) (hi : i ≤ m) :
      ∃ q : latticeGraph.Walk (a start) (z ⟨i, by omega⟩),
        ∀ x ∈ q.support, x ∈ stripFaces n ∧ b ≤ h x := by
    induction i with
    | zero => exact ⟨p start, hp start⟩
    | succ i ih =>
      let j : Fin (m + 1) := ⟨i, by omega⟩
      let k : Fin (m + 1) := ⟨i + 1, by omega⟩
      obtain ⟨q, hq⟩ := ih (by omega)
      have haf : (a j).1 ≤ (a k).1 := (haI j).2.trans (by simpa [stripBridgeSlit, j, k] using (haI k).1)
      have haz : (a k).1 ≤ (z j).1 := by
        simpa [stripBridgeSlit, j, k, Nat.cast_add, Nat.cast_one, add_assoc] using (haI k).2.trans
          (show (((k : ℕ) : ℤ) + 1) * w ≤ (z j).1 by
            have hh := (hzI j).1
            simpa [stripBridgeSlit, j, k, Nat.cast_add, Nat.cast_one, add_assoc] using hh)
      have hzf : (z j).1 ≤ (z k).1 := by
        have h₁ := (hzI j).2
        have h₂ := (hzI k).1
        have he : (((j : ℕ) + 2 : ℕ) + 1) = (k : ℕ) + 2 := rfl
        have hc : ((((j : ℕ) + 2 : ℕ) : ℤ) + 1) * w = (((k : ℕ) + 2 : ℕ) : ℤ) * w := by
          exact congrArg (fun t : ℕ => (t : ℤ) * w) he
        exact h₁.trans (hc.trans_le h₂)
      obtain ⟨t, ht⟩ := stripWalk_between_bridge_ends (p j) (p k) (ha j) (hz j) (ha k) (hz k)
        (hp j) (hp k) haf haz hzf
      refine ⟨q.append t, fun x hx => ?_⟩
      rw [Walk.mem_support_append_iff] at hx
      exact hx.elim (hq x) (ht x)
  obtain ⟨q, hq⟩ := hjoin m le_rfl
  apply stripLongCrossing_of_walk q ?_ ?_ ?_ hq
  · calc
      w = 1 * w := (one_mul w).symm
      _ ≤ ((m : ℤ) + 2) * w := mul_le_mul_of_nonneg_right (by omega) hw
  · simpa [stripBridgeSlit, start] using (haI start).2
  · simpa [stripBridgeSlit] using (hzI ⟨m, by omega⟩).1

end SquareIce.RaySpinka.DCKMOBoundaryPushing
