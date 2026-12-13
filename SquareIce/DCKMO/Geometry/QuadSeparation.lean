import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Tactic.NormNum
import SquareIce.DCKMO.Geometry.QuadParity

set_option warningAsError true

/-!
# Complementary crossing by counting separating edges

We prove the finite combinatorial argument for the existence direction of
Duminil-Copin, Karrila, Manolescu and Oulamara, Remark 3.2. The cells are
closed walks, and their odd-incidence edges form the simple boundary.
The square-cell application establishes the incidence and diagonal facts
on the source graph.
-/

open scoped BigOperators

namespace SquareIce.DCKMOQuadParity

open SimpleGraph

variable {X : Type*}

private def reaches (G : SimpleGraph X) (A : List X) (P : X → Prop) (v : X) : Prop :=
  ∃ u ∈ A, ∃ p : G.Walk u v, ∀ x ∈ p.support, P x

private theorem reaches_self {G : SimpleGraph X} {A : List X} {P : X → Prop} {v : X}
    (hv : v ∈ A) (hP : P v) : reaches G A P v :=
  ⟨v, hv, .nil, by simpa using hP⟩

private theorem reaches_step {G : SimpleGraph X} {A : List X} {P : X → Prop} {v w : X}
    (hv : reaches G A P v) (hvw : G.Adj v w) (hw : P w) : reaches G A P w := by
  obtain ⟨u, hu, p, hp⟩ := hv
  refine ⟨u, hu, p.concat hvw, ?_⟩
  intro x hx
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
  exact hx.elim (hp x) (fun h => h.symm ▸ hw)

private noncomputable def bit (P : Prop) : ZMod 2 := by
  classical
  exact if P then 1 else 0

private noncomputable def selected (R K : X → Prop) : Sym2 X → ZMod 2 :=
  Sym2.lift ⟨fun x y => bit ((R x ∧ ¬ R y ∧ K y) ∨ (R y ∧ ¬ R x ∧ K x)),
    fun x y => by
      change bit ((R x ∧ ¬ R y ∧ K y) ∨ (R y ∧ ¬ R x ∧ K x)) =
        bit ((R y ∧ ¬ R x ∧ K x) ∨ (R x ∧ ¬ R y ∧ K y))
      rw [or_comm]⟩

@[simp] private theorem selected_mk (R K : X → Prop) (x y : X) :
    selected R K s(x, y) = bit ((R x ∧ ¬ R y ∧ K y) ∨ (R y ∧ ¬ R x ∧ K x)) := rfl

private theorem sum_selected_cell {G : SimpleGraph X} {z : X} (p : G.Walk z z)
    (R K : X → Prop)
    (hK : ∀ u v x y, s(u, v) ∈ p.edges → s(x, y) ∈ p.edges →
      R u → ¬ R v → K v → R x → ¬ R y → K y) :
    (p.edges.map (selected R K)).sum = 0 := by
  classical
  by_cases he : ∃ u v, s(u, v) ∈ p.edges ∧ R u ∧ ¬ R v ∧ K v
  · obtain ⟨u, v, huv, hu, hv, hvK⟩ := he
    calc
      _ = (p.edges.map (endpointSum (fun x => bit (R x)))).sum := by
        apply sum_map_edges_congr
        intro e h
        induction e using Sym2.ind with
        | h x y =>
          by_cases hx : R x <;> by_cases hy : R y
          · simp [bit, hx, hy, add_self_eq_zero]
          · have hyK := hK u v x y huv h hu hv hvK hx hy
            simp [bit, hx, hy, hyK]
          · have hxK := hK u v y x huv (Sym2.eq_swap ▸ h) hu hv hvK hy hx
            simp [bit, hx, hy, hxK]
          · simp [bit, hx, hy]
      _ = 0 := by rw [sum_endpointSum_walk, add_self_eq_zero]
  · calc
      (p.edges.map (selected R K)).sum = (p.edges.map (fun _ => 0)).sum := by
        apply sum_map_edges_congr
        intro e h
        induction e using Sym2.ind with
        | h x y =>
          apply if_neg
          rintro (⟨hx, hy, hyK⟩ | ⟨hy, hx, hxK⟩)
          · exact he ⟨x, y, h, hx, hy, hyK⟩
          · exact he ⟨y, x, Sym2.eq_swap ▸ h, hy, hx, hxK⟩
      _ = 0 := List.sum_map_zero

private theorem opposite_disjoint {G : SimpleGraph X} {a b c d : X}
    (ab : G.Walk a b) (bc : G.Walk b c) (cd : G.Walk c d) (da : G.Walk d a)
    (had : a ≠ d) (hcb : c ≠ b) (hcycle : (ab.append (bc.append (cd.append da))).IsCycle) :
    ab.support.Disjoint cd.support := by
  have hn := hcycle.2
  simp only [Walk.tail_support_append] at hn
  have h₁ := (List.nodup_append'.mp hn).2.2
  have h₂ := (List.nodup_append'.mp (List.nodup_append'.mp hn).2.1).2.2
  have h₃ := (List.nodup_append'.mp
    (List.nodup_append'.mp (List.nodup_append'.mp hn).2.1).2.1).2.2
  have ha : a ∈ da.support.tail :=
    ((Walk.mem_support_iff (p := da)).mp da.end_mem_support).resolve_left had
  have hc : c ∈ bc.support.tail :=
    ((Walk.mem_support_iff (p := bc)).mp bc.end_mem_support).resolve_left hcb
  intro x hab hcd
  rcases (Walk.mem_support_iff (p := ab)).mp hab with rfl | hab
  · rcases (Walk.mem_support_iff (p := cd)).mp hcd with rfl | hcd
    · exact h₂ hc (List.mem_append_right _ ha)
    · exact h₃ hcd ha
  · rcases (Walk.mem_support_iff (p := cd)).mp hcd with rfl | hcd
    · exact h₁ hab (List.mem_append_left _ hc)
    · exact h₁ hab (List.mem_append_right _ (List.mem_append_left _ hcd))

private theorem cut_endpoint {G : SimpleGraph X} (h : X → ℤ) (k : ℤ)
    (A : List X) (hstep : ∀ x y, G.Adj x y → |h x - h y| = 1)
    {x y : X} (hxy : G.Adj x y)
    (hx : reaches G A (fun z => k ≤ h z) x ∨ (x ∈ A ∧ h x % 2 = k % 2))
    (hy : ¬ (reaches G A (fun z => k ≤ h z) y ∨ (y ∈ A ∧ h y % 2 = k % 2))) :
    h y < k ∧ h y % 2 = (k - 1) % 2 := by
  have hd := hstep x y hxy
  rw [abs_eq (show (0 : ℤ) ≤ 1 by norm_num)] at hd
  have high (hxreach : reaches G A (fun z => k ≤ h z) x) :
      h y < k ∧ h y % 2 = (k - 1) % 2 := by
    have hylt : h y < k := by
      by_contra! hyge
      exact hy (Or.inl (reaches_step hxreach hxy hyge))
    obtain ⟨_, _, p, hp⟩ := hxreach
    have hxge := hp x p.end_mem_support
    have hyval : h y = k - 1 := by omega
    exact ⟨hylt, by rw [hyval]⟩
  rcases hx with hx | hx
  · exact high hx
  · by_cases hxge : k ≤ h x
    · exact high (reaches_self hx.1 hxge)
    · have hp := hx.2
      omega

/-- Given a simple boundary formed by the odd incidences of closed cells,
absence of an ordinary high crossing forces a low crossing on the graph
of allowable diagonals. The condition on each cell compares vertices of
the same height parity. -/
theorem exists_low_crossing_of_no_high_crossing
    {ι : Type*} [DecidableEq X] [DecidableEq ι] {G H : SimpleGraph X} {a b c d : X}
    (ab : G.Walk a b) (bc : G.Walk b c) (cd : G.Walk c d) (da : G.Walk d a)
    (had : a ≠ d) (hcb : c ≠ b)
    (hcycle : (ab.append (bc.append (cd.append da))).IsCycle)
    (cells : Finset ι) (cell : ι → Σ x : X, G.Walk x x)
    (htrail : ∀ i ∈ cells, (cell i).2.IsTrail)
    (hboundary : oddIncidenceEdges cells (fun i => (cell i).2.edges.toFinset) =
      (ab.append (bc.append (cd.append da))).edges.toFinset)
    (h : X → ℤ) (k : ℤ) (hstep : ∀ x y, G.Adj x y → |h x - h y| = 1)
    (hdiag : ∀ i ∈ cells, ∀ x ∈ (cell i).2.support, ∀ y ∈ (cell i).2.support,
      h x % 2 = h y % 2 → x = y ∨ H.Adj x y)
    (hhigh : ¬ ∃ u ∈ ab.support, ∃ v ∈ cd.support, ∃ p : G.Walk u v,
      ∀ x ∈ p.support, k ≤ h x) :
    ∃ u ∈ bc.support, ∃ v ∈ da.support, ∃ p : H.Walk u v, ∀ x ∈ p.support, h x < k := by
  classical
  by_contra hlow
  let R (x : X) := reaches G ab.support (fun z => k ≤ h z) x ∨
    (x ∈ ab.support ∧ h x % 2 = k % 2)
  let K := reaches H bc.support (fun z => h z < k)
  have hC (x : X) (hx : x ∈ cd.support) : ¬ R x := by
    rintro (⟨u, hu, p, hp⟩ | ⟨hxA, _⟩)
    · exact hhigh ⟨u, hu, x, hx, p, hp⟩
    · exact opposite_disjoint ab bc cd da had hcb hcycle hxA hx
  have hD (x : X) (hx : x ∈ da.support) : ¬ K x := by
    rintro ⟨u, hu, p, hp⟩
    exact hlow ⟨u, hu, x, hx, p, hp⟩
  have hcut (x y : X) (hxy : G.Adj x y) (hx : R x) (hy : ¬ R y) :
      h y < k ∧ h y % 2 = (k - 1) % 2 := cut_endpoint h k ab.support hstep hxy hx hy
  let w := selected R K
  have hcell (i : ι) (hi : i ∈ cells) : ∑ e ∈ (cell i).2.edges.toFinset, w e = 0 := by
    rw [sum_edges_toFinset _ (htrail i hi)]
    apply sum_selected_cell
    intro u v x y huv hxy hu hv hvK hx hy
    have hvp := (hcut u v ((cell i).2.adj_of_mem_edges huv) hu hv).2
    obtain ⟨hylt, hyp⟩ := hcut x y ((cell i).2.adj_of_mem_edges hxy) hx hy
    rcases hdiag i hi v ((cell i).2.snd_mem_support_of_mem_edges huv)
        y ((cell i).2.snd_mem_support_of_mem_edges hxy) (hvp.trans hyp.symm) with rfl | hadj
    · exact hvK
    · exact reaches_step hvK hadj hylt
  have hsum := sum_cells_eq_sum_oddIncidenceEdges cells (fun i => (cell i).2.edges.toFinset) w
  have hz : ∑ i ∈ cells, ∑ e ∈ (cell i).2.edges.toFinset, w e = 0 :=
    Finset.sum_eq_zero hcell
  rw [hz, hboundary, sum_edges_toFinset _ hcycle.1.1] at hsum
  have hab : (ab.edges.map w).sum = bit (¬ R b ∧ K b) := by
    calc
      _ = (ab.edges.map (endpointSum (fun x => bit (¬ R x ∧ K x)))).sum := by
        apply sum_map_edges_congr
        intro e he
        induction e using Sym2.ind with
        | h x y =>
          have hany : R x ∨ R y := by
            have hd := hstep x y (ab.adj_of_mem_edges he)
            rw [abs_eq (show (0 : ℤ) ≤ 1 by norm_num)] at hd
            have hm : h x % 2 = k % 2 ∨ h y % 2 = k % 2 := by omega
            exact hm.imp (fun p => Or.inr ⟨ab.fst_mem_support_of_mem_edges he, p⟩)
              (fun p => Or.inr ⟨ab.snd_mem_support_of_mem_edges he, p⟩)
          by_cases hx : R x <;> by_cases hy : R y <;>
            simp_all [w, bit]
      _ = _ := by rw [sum_endpointSum_walk]; simp [bit, hD a da.end_mem_support]
  have hbc : (bc.edges.map w).sum = bit (R b) := by
    calc
      _ = (bc.edges.map (endpointSum (fun x => bit (R x)))).sum := by
        apply sum_map_edges_congr
        intro e he
        induction e using Sym2.ind with
        | h x y =>
          by_cases hx : R x <;> by_cases hy : R y
          · simp [w, bit, hx, hy, add_self_eq_zero]
          · have hyK : K y := reaches_self (bc.snd_mem_support_of_mem_edges he)
              (hcut x y (bc.adj_of_mem_edges he) hx hy).1
            simp [w, bit, hx, hy, hyK]
          · have hxK : K x := reaches_self (bc.fst_mem_support_of_mem_edges he)
              (hcut y x (bc.adj_of_mem_edges he).symm hy hx).1
            simp [w, bit, hx, hy, hxK]
          · simp [w, bit, hx, hy]
      _ = _ := by rw [sum_endpointSum_walk]; simp [bit, hC c cd.start_mem_support]
  have hcd : (cd.edges.map w).sum = 0 := by
    rw [← List.sum_map_zero (l := cd.edges)]
    apply sum_map_edges_congr
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      simp [w, bit, hC x (cd.fst_mem_support_of_mem_edges he), hC y (cd.snd_mem_support_of_mem_edges he)]
  have hda : (da.edges.map w).sum = 0 := by
    rw [← List.sum_map_zero (l := da.edges)]
    apply sum_map_edges_congr
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      simp [w, bit, hD x (da.fst_mem_support_of_mem_edges he), hD y (da.snd_mem_support_of_mem_edges he)]
  have hb (hb : ¬ R b) : K b := by
    apply reaches_self bc.start_mem_support
    by_contra! hge
    exact hb (Or.inl (reaches_self ab.end_mem_support hge))
  simp only [Walk.edges_append, List.map_append, List.sum_append, hab, hbc, hcd, hda,
    add_zero] at hsum
  by_cases hRb : R b
  · simp [bit, hRb] at hsum
  · simp [bit, hRb, hb hRb] at hsum

end SquareIce.DCKMOQuadParity

