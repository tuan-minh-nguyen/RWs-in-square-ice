import SquareIce.Components.ActualCircuitAnnulusContactAssembly
import SquareIce.Probability.RaySpinkaLevelTwoWinding
import PicksTheorem.Winding

set_option warningAsError true

/-! Unelaborated O1 development candidate.
Extract an excursion of the actual cyclic polygon from its nonzero winding,
using a telescoping sum rather than an assumed ordered family of crossings.
The return-arc argument uses the same winding number on a closed polygon
obtained by adding a straight segment on the entry side. -/

open scoped BigOperators
open Set Classical Pick Pick.LatticePolygon
namespace SquareIce.O1CrossingWinding

noncomputable section

/-- Reversing an oriented segment negates its signed ray contribution. -/
lemma edgeWind_reverse (a b q : ℝ × ℝ) :
    edgeWind b a q = -edgeWind a b q := by
  have hc : Pick.cross (a-b) (q-b) = -Pick.cross (b-a) (q-a) := by
    simp only [Pick.cross, Prod.fst_sub, Prod.snd_sub]
    ring
  have hplus : edgeWind b a q = 1 ↔ edgeWind a b q = -1 := by
    rw [Pick.edgeWind_eq_one_iff, Pick.edgeWind_eq_neg_one_iff, hc]
    constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h1,h2,by linarith⟩
  have hminus : edgeWind b a q = -1 ↔ edgeWind a b q = 1 := by
    rw [Pick.edgeWind_eq_neg_one_iff, Pick.edgeWind_eq_one_iff, hc]
    constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h1,h2,by linarith⟩
  rcases Pick.edgeWind_mem a b q with ha | ha | ha
  · rw [ha,hplus.mpr ha] ; norm_num
  · have hp : edgeWind b a q ≠ 1 := by
      intro h; have := hplus.mp h; omega
    have hm : edgeWind b a q ≠ -1 := by
      intro h; have := hminus.mp h; omega
    rcases Pick.edgeWind_mem b a q with h | h | h <;> omega
  · rw [ha,hminus.mpr ha]

variable (P : Pick.LatticePolygon)

def CycleAdj (i j : ZMod P.n) : Prop := j = i+1 ∨ i = j+1

lemma cycleAdj_symm {i j : ZMod P.n} (h : CycleAdj P i j) :
    CycleAdj P j i := Or.symm h

def Above (q : ℝ × ℝ) (i : ZMod P.n) : Prop := q.2 < (Pick.toReal (P.vert i)).2

def AboveStep (q : ℝ × ℝ) (i j : ZMod P.n) : Prop :=
  CycleAdj P i j ∧ Above P q i ∧ Above P q j

/-- A contact at which an edge enters the upper half-plane to the right of q
in the ray-casting convention of Pick.edgeWind. -/
def HighEntry (q : ℝ × ℝ) (i : ZMod P.n) : Prop :=
  Above P q i ∧ ∃ j, ¬ Above P q j ∧ CycleAdj P j i ∧
    edgeWind (Pick.toReal (P.vert j)) (Pick.toReal (P.vert i)) q = 1

/-- A contact on the other side of the ray from q. The equality case
can only be a boundary point and will be excluded by the actual circuit. -/
def LowEntry (q : ℝ × ℝ) (i : ZMod P.n) : Prop :=
  Above P q i ∧ ∃ j, ¬ Above P q j ∧ CycleAdj P j i ∧
    edgeWind (Pick.toReal (P.vert j)) (Pick.toReal (P.vert i)) q = 0

def ReachedFromHigh (q : ℝ × ℝ) (i : ZMod P.n) : Prop :=
  ∃ j, HighEntry P q j ∧ Relation.ReflTransGen (AboveStep P q) j i

lemma above_of_reached {q : ℝ × ℝ} {i : ZMod P.n} (h : ReachedFromHigh P q i) :
    Above P q i := by
  obtain ⟨j,hj,hp⟩ := h
  induction hp with
  | refl => exact hj.1
  | tail _ hs _ => exact hs.2.2

lemma reached_iff_of_aboveStep {q : ℝ × ℝ} {i j : ZMod P.n}
    (h : AboveStep P q i j) :
    ReachedFromHigh P q i ↔ ReachedFromHigh P q j := by
  constructor
  · rintro ⟨k,hk,hp⟩
    exact ⟨k,hk,Relation.ReflTransGen.tail hp h⟩
  · rintro ⟨k,hk,hp⟩
    exact ⟨k,hk,Relation.ReflTransGen.tail hp
      ⟨cycleAdj_symm P h.1,h.2.2,h.2.1⟩⟩

/-- Nonzero winding forces an actual cyclic-boundary walk in the strict
upper half-plane from a high contact to a low contact. No prescribed
selection of an extremal crossing is needed. -/
theorem exists_high_low_excursion_of_winding_ne_zero
    (q : ℝ × ℝ) (hw : P.winding q ≠ 0) :
    ∃ i j, HighEntry P q i ∧ LowEntry P q j ∧
      Relation.ReflTransGen (AboveStep P q) i j := by
  classical
  by_contra hno
  let f : ZMod P.n → ℤ := fun i => if ReachedFromHigh P q i then 1 else 0
  have hzero {i : ZMod P.n} (hi : ¬ Above P q i) : f i = 0 :=
    if_neg (fun h => hi (above_of_reached P h))
  have hentry (i j : ZMod P.n) (hij : CycleAdj P i j)
      (hi : ¬ Above P q i) (hj : Above P q j) :
      edgeWind (Pick.toReal (P.vert i)) (Pick.toReal (P.vert j)) q = f j - f i := by
    have hj' : q.2 < (Pick.toReal (P.vert j)).2 := hj
    rw [hzero hi,sub_zero]
    by_cases he : edgeWind (Pick.toReal (P.vert i)) (Pick.toReal (P.vert j)) q = 1
    · rw [he]
      have hH : HighEntry P q j := ⟨hj,i,hi,hij,he⟩
      exact (if_pos (show ReachedFromHigh P q j from
        ⟨j,hH,Relation.ReflTransGen.refl⟩)).symm
    · have he0 : edgeWind (Pick.toReal (P.vert i)) (Pick.toReal (P.vert j)) q = 0 := by
        rcases Pick.edgeWind_mem (Pick.toReal (P.vert i)) (Pick.toReal (P.vert j)) q with hh | hh | hh
        · have hh' := (Pick.edgeWind_eq_neg_one_iff _ _ _).mp hh
          exfalso
          exact (not_le_of_gt hj') hh'.1
        · exact hh
        · exact (he hh).elim
      rw [he0]
      have hL : LowEntry P q j := ⟨hj,i,hi,hij,he0⟩
      have hnr : ¬ ReachedFromHigh P q j := by
        rintro ⟨k,hk,hp⟩
        exact hno ⟨k,j,hk,hL,hp⟩
      exact (if_neg hnr).symm
  have hper (i : ZMod P.n) :
      edgeWind (Pick.toReal (P.vert i)) (Pick.toReal (P.vert (i+1))) q =
        f (i+1)-f i := by
    have hA : CycleAdj P i (i+1) := Or.inl rfl
    by_cases hi : Above P q i <;> by_cases hj : Above P q (i+1)
    · have he := Pick.edgeWind_eq_zero_of_below
        (Pick.toReal (P.vert i)) (Pick.toReal (P.vert (i+1))) q hi hj
      have hiff := reached_iff_of_aboveStep P ⟨hA,hi,hj⟩
      have hf : f i = f (i+1) := by simp only [f,hiff]
      rw [he,hf,sub_self]
    · calc
        _ = -edgeWind (Pick.toReal (P.vert (i+1))) (Pick.toReal (P.vert i)) q := by
          rw [edgeWind_reverse (Pick.toReal (P.vert i)) (Pick.toReal (P.vert (i+1))) q]
          ring
        _ = _ := by
          rw [hentry (i+1) i (cycleAdj_symm P hA) hj hi]
          ring
    · exact hentry i (i+1) hA hi hj
    · rw [Pick.edgeWind_eq_zero_of_above _ _ _ (le_of_not_gt hi) (le_of_not_gt hj),
        hzero hi,hzero hj,sub_self]
  apply hw
  unfold Pick.LatticePolygon.winding
  rw [Finset.sum_congr rfl (fun i _ => hper i),Finset.sum_sub_distrib]
  have hreindex : (∑ i : ZMod P.n, f (i+1)) = ∑ i : ZMod P.n, f i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod P.n)) f
  rw [hreindex,sub_self]

/-- Explicit winding contribution at a half-integer cut. The two possible
transverse half-steps of the inner path are covered by the same estimate.
The endpoints of distinct even diagonals at the integer side differ by
at least two, which is exactly the gap used here. -/
lemma edgeWind_halfStep_up_high (a b : Pick.Pt) (l y : ℤ) (δ : ℝ)
    (ha : a.2 = l) (hb : b.2 = l+1)
    (htrans : -1 ≤ b.1-a.1 ∧ b.1-a.1 ≤ 1)
    (hgap : y+2 ≤ a.1) (hδ : -(1/2 : ℝ) ≤ δ ∧ δ ≤ 1/2) :
    edgeWind (Pick.toReal a) (Pick.toReal b) ((y : ℝ)+δ,(l : ℝ)+1/2) = 1 := by
  have ha' : (a.2 : ℝ) = l := by exact_mod_cast ha
  have hb' : (b.2 : ℝ) = (l : ℝ)+1 := by exact_mod_cast hb
  have ht₁ : -(1 : ℝ) ≤ (b.1 : ℝ)-a.1 := by exact_mod_cast htrans.1
  have ht₂ : (b.1 : ℝ)-a.1 ≤ 1 := by exact_mod_cast htrans.2
  have hg : (y : ℝ)+2 ≤ a.1 := by exact_mod_cast hgap
  apply (Pick.edgeWind_eq_one_iff _ _ _).mpr
  simp only [Pick.toReal_fst,Pick.toReal_snd,Pick.cross,Prod.fst_sub,Prod.snd_sub,
    ha',hb']
  refine ⟨by linarith,by linarith,?_⟩
  linarith

lemma edgeWind_halfStep_up_low (a b : Pick.Pt) (l y : ℤ) (δ : ℝ)
    (ha : a.2 = l) (hb : b.2 = l+1)
    (htrans : -1 ≤ b.1-a.1 ∧ b.1-a.1 ≤ 1)
    (hgap : a.1+2 ≤ y) (hδ : -(1/2 : ℝ) ≤ δ ∧ δ ≤ 1/2) :
    edgeWind (Pick.toReal a) (Pick.toReal b) ((y : ℝ)+δ,(l : ℝ)+1/2) = 0 := by
  have ha' : (a.2 : ℝ) = l := by exact_mod_cast ha
  have hb' : (b.2 : ℝ) = (l : ℝ)+1 := by exact_mod_cast hb
  have ht₁ : -(1 : ℝ) ≤ (b.1 : ℝ)-a.1 := by exact_mod_cast htrans.1
  have ht₂ : (b.1 : ℝ)-a.1 ≤ 1 := by exact_mod_cast htrans.2
  have hg : (a.1 : ℝ)+2 ≤ y := by exact_mod_cast hgap
  rcases Pick.edgeWind_mem (Pick.toReal a) (Pick.toReal b)
    ((y : ℝ)+δ,(l : ℝ)+1/2) with he | he | he
  · have hn := (Pick.edgeWind_eq_neg_one_iff _ _ _).mp he
    simp only [Pick.toReal_snd,hb'] at hn
    linarith [hn.1]
  · exact he
  · have hp := (Pick.edgeWind_eq_one_iff _ _ _).mp he
    simp only [Pick.toReal_fst,Pick.toReal_snd,Pick.cross,Prod.fst_sub,Prod.snd_sub,
      ha',hb'] at hp
    linarith [hp.2.2]

/-- Winding of the actual return polygon, formed by an upper-side arc
and its closing segment on the entry line. Only the two end edges
span the half-integer line. No simplicity assumption is required. -/
theorem winding_returnPolygon_eq_one
    (l y : ℤ) (δ : ℝ) (hδ : -(1/2 : ℝ) ≤ δ ∧ δ ≤ 1/2)
    (i j : ZMod P.n)
    (hi0 : (P.vert i).2 = l) (hi1 : (P.vert (i+1)).2 = l+1)
    (hiT : -1 ≤ (P.vert (i+1)).1-(P.vert i).1 ∧
      (P.vert (i+1)).1-(P.vert i).1 ≤ 1)
    (hiY : y+2 ≤ (P.vert i).1)
    (hj0 : (P.vert (j+1)).2 = l) (hj1 : (P.vert j).2 = l+1)
    (hjT : -1 ≤ (P.vert j).1-(P.vert (j+1)).1 ∧
      (P.vert j).1-(P.vert (j+1)).1 ≤ 1)
    (hjY : (P.vert (j+1)).1+2 ≤ y)
    (hrest : ∀ k, k ≠ i → k ≠ j →
      ((P.vert k).2 ≤ l ∧ (P.vert (k+1)).2 ≤ l) ∨
      (l+1 ≤ (P.vert k).2 ∧ l+1 ≤ (P.vert (k+1)).2)) :
    P.winding ((y : ℝ)+δ,(l : ℝ)+1/2) = 1 := by
  classical
  unfold Pick.LatticePolygon.winding
  rw [Fintype.sum_eq_single i]
  · exact edgeWind_halfStep_up_high _ _ l y δ hi0 hi1 hiT hiY hδ
  · intro k hki
    by_cases hkj : k = j
    · subst k
      rw [edgeWind_reverse,edgeWind_halfStep_up_low _ _ l y δ hj0 hj1 hjT hjY hδ]
      norm_num
    · rcases hrest k hki hkj with h | h
      · apply Pick.edgeWind_eq_zero_of_above
        · have ht : ((P.vert k).2 : ℝ) ≤ l := by exact_mod_cast h.1
          simp only [Pick.toReal_snd]
          linarith
        · have ht : ((P.vert (k+1)).2 : ℝ) ≤ l := by exact_mod_cast h.2
          simp only [Pick.toReal_snd]
          linarith
      · apply Pick.edgeWind_eq_zero_of_below
        · have ht : (l : ℝ)+1 ≤ (P.vert k).2 := by exact_mod_cast h.1
          simp only [Pick.toReal_snd]
          linarith
        · have ht : (l : ℝ)+1 ≤ (P.vert (k+1)).2 := by exact_mod_cast h.2
          simp only [Pick.toReal_snd]
          linarith

/-- The returning arc cannot stay below the far side of a disjoint
crossing. Here S is its trace after the initial point, including the
first-edge midpoint. Constancy is applied off the entire closed return
polygon, including the straight closing segment. -/
theorem not_returnPolygon_below_farSide
    {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) (havoid : S ⊆ P.boundaryᶜ)
    {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (hwind : P.winding p = 1) (hfar : ∀ i, ((P.vert i).2 : ℝ) ≤ q.2) :
    False := by
  have heq := Pick.winding_const_of_isPreconnected P havoid hS hp hq
  rw [hwind,Pick.winding_eq_zero_of_above P q hfar] at heq
  omega

/-- Unit progress on both sides of an integer cut identifies its two
endpoints without rounding a continuum boundary. -/
lemma levels_of_cut_edge (a b : Pick.Pt) (l : ℤ)
    (ha : a.2 ≤ l) (hb : l < b.2)
    (hunit : b.2=a.2+1 ∨ a.2=b.2+1) :
    a.2=l ∧ b.2=l+1 := by omega

lemma edgeWind_integer_cut (a b : Pick.Pt) (l y : ℤ)
    (ha : a.2=l) (hb : b.2=l+1) :
    edgeWind (Pick.toReal a) (Pick.toReal b) (Pick.toReal (y,l)) =
      if y<a.1 then 1 else 0 := by
  have ha' : (a.2 : ℝ) = l := by exact_mod_cast ha
  have hb' : (b.2 : ℝ) = (l : ℝ)+1 := by exact_mod_cast hb
  have hc : Pick.cross (Pick.toReal b-Pick.toReal a)
      (Pick.toReal (y,l)-Pick.toReal a) = (a.1 : ℝ)-y := by
    simp only [Pick.cross,Prod.fst_sub,Prod.snd_sub,Pick.toReal_fst,Pick.toReal_snd,
      ha',hb']
    ring
  have hpos : edgeWind (Pick.toReal a) (Pick.toReal b) (Pick.toReal (y,l)) = 1 ↔ y<a.1 := by
    rw [Pick.edgeWind_eq_one_iff, hc]
    simp only [Pick.toReal_snd,ha',hb']
    constructor
    · intro h
      have hr : (y : ℝ)<a.1 := by linarith [h.2.2]
      exact_mod_cast hr
    · intro h
      have hr : (y : ℝ)<a.1 := by exact_mod_cast h
      exact ⟨le_rfl,by linarith,by linarith⟩
  by_cases h : y<a.1
  · rw [if_pos h,hpos.mpr h]
  · rw [if_neg h]
    rcases Pick.edgeWind_mem (Pick.toReal a) (Pick.toReal b) (Pick.toReal (y,l)) with he | he | he
    · have hn := (Pick.edgeWind_eq_neg_one_iff _ _ _).mp he
      simp only [Pick.toReal_snd,hb'] at hn
      linarith [hn.1]
    · exact he
    · exact (h (hpos.mp he)).elim

/-- The alternating parity on a lattice side converts strict order
of two distinct contacts into the gap two needed at the half-step. -/
lemma gap_two_of_even_side {a b : Pick.Pt} (ha : EvenFace a) (hb : EvenFace b)
    (hside : a.2=b.2) (hlt : a.1<b.1) : a.1+2≤b.1 := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  omega

/-- Extract a finite list from an actual right-side cyclic walk, with
every vertex strictly above the cut. The list retains all edges. -/
lemma exists_above_list_of_reflTransGen {q : ℝ × ℝ} {i j : ZMod P.n}
    (hi : Above P q i)
    (h : Relation.ReflTransGen (AboveStep P q) i j) :
    ∃ γ : List (ZMod P.n), γ.head?=some i ∧ γ.getLast?=some j ∧
      γ.IsChain (AboveStep P q) ∧ (∀ k∈γ, Above P q k) := by
  revert hi
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro hi
      exact ⟨[j],rfl,rfl,by simp,by simpa using hi⟩
  | @head a b hab hbj ih =>
      intro _
      obtain ⟨γ,hhead,hlast,hchain,hall⟩ := ih hab.2.2
      cases γ with
      | nil => simp at hhead
      | cons c cs =>
          have hc : c=b := by simpa using hhead
          subst c
          refine ⟨a::b::cs,rfl,?_,List.isChain_cons_cons.mpr ⟨hab,hchain⟩,?_⟩
          · rw [List.getLast?_cons_cons]
            exact hlast
          · intro k hk
            rcases List.mem_cons.mp hk with rfl | hk
            · exact hab.2.1
            · exact hall k hk

/-- The high-low excursion is now an actual finite sequence of polygon
indices. Both endpoint contacts occur on the original polygon. -/
theorem exists_high_low_list_of_winding_ne_zero
    (q : ℝ × ℝ) (hw : P.winding q ≠ 0) :
    ∃ i j, ∃ γ : List (ZMod P.n), HighEntry P q i ∧ LowEntry P q j ∧
      γ.head?=some i ∧ γ.getLast?=some j ∧ γ.IsChain (AboveStep P q) ∧
      (∀ k∈γ, Above P q k) := by
  obtain ⟨i,j,hi,hj,h⟩ := exists_high_low_excursion_of_winding_ne_zero P q hw
  obtain ⟨γ,hhead,hlast,hchain,hall⟩ := exists_above_list_of_reflTransGen P hi.1 h
  exact ⟨i,j,γ,hi,hj,hhead,hlast,hchain,hall⟩

end
end SquareIce.O1CrossingWinding
