import SquareIce.Probability.RaySpinkaFinite

/-! # Counting proper colourings with additional prescribed colours

We prove Lemma 5.1 of Galvin, Kahn, Randall and Sorkin,
*Phase coexistence and torpid mixing in the 3-coloring model on ℤ^d*,
[§5](https://arxiv.org/html/1210.4232v1#S5).
On a bipartite graph we prescribe one colour on each parity class.
For every new vertex we interchange two colours on its connected component
in the subgraph spanned by those colours. We recover the original colouring
from the new one and the previous colour at that vertex.
-/

set_option autoImplicit false
set_option warningAsError true

namespace SquareIce.RaySpinka.FiniteColoringModel

noncomputable section

variable {V : Type*} [Fintype V] (M : FiniteColoringModel V)

/-- Proper colourings with the additional values prescribed on `S`. -/
def Pinned (S : Finset V) :=
  {c : Coloring M // ∀ v ∈ S, c.1 v = M.boundary v}

instance (S : Finset V) : Fintype (M.Pinned S) := by
  classical
  exact Subtype.fintype _

private def reaches (x : V) (a b : ZMod 3) (f : V → ZMod 3) : V → Prop :=
  Relation.ReflTransGen (fun v w => M.Adj v w ∧ (f w = a ∨ f w = b)) x

private def interchange (x : V) (a b : ZMod 3) (f : V → ZMod 3) (v : V) : ZMod 3 := by
  classical
  exact if M.reaches x a b f v then Equiv.swap a b (f v) else f v

omit [Fintype V] in
private lemma interchange_twice (x : V) (a b : ZMod 3) (f : V → ZMod 3) :
    M.interchange x a b (M.interchange x a b f) = f := by
  classical
  have hs (v : V) :
      (M.interchange x a b f v = a ∨ M.interchange x a b f v = b) ↔
      (f v = a ∨ f v = b) := by
    unfold interchange
    split
    · by_cases ha : f v = a
      · simp [ha]
      by_cases hb : f v = b
      · simp [hb]
      rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    · rfl
  have hr : M.reaches x a b (M.interchange x a b f) = M.reaches x a b f := by
    simp only [reaches, hs]
  funext v
  rw [interchange, hr, interchange]
  split
  · exact (Equiv.swap a b).symm_apply_apply (f v)
  · rfl

private lemma interchange_proper
    (hsymm : ∀ v w, M.Adj v w → M.Adj w v) (x : V) (a b : ZMod 3) (c : Coloring M)
    (v w : V) (hvw : M.Adj v w) :
    M.interchange x a b c.1 v ≠ M.interchange x a b c.1 w := by
  classical
  have h := c.2.1 _ _ hvw
  have hfix {u z : V} (huz : M.Adj u z)
      (hu : M.reaches x a b c.1 u) (hz : ¬M.reaches x a b c.1 z) :
      Equiv.swap a b (c.1 z) = c.1 z := by
    by_contra hn
    exact hz (hu.tail ⟨huz, Equiv.eq_or_eq_of_swap_apply_ne_self hn⟩)
  unfold interchange
  split <;> rename_i hv <;> split <;> rename_i hw
  · exact (Equiv.swap a b).injective.ne h
  · rw [← hfix hvw hv hw]
    exact (Equiv.swap a b).injective.ne h
  · rw [← hfix (hsymm _ _ hvw) hw hv]
    exact (Equiv.swap a b).injective.ne h
  · exact h

private lemma interchange_preserves
    (hpar : ∀ x v w, M.Adj v w → (M.boundary v = M.boundary x ↔ M.boundary w ≠ M.boundary x))
    (x : V) (c : Coloring M) (v : V) (hv : c.1 v = M.boundary v) :
    M.interchange x (c.1 x) (M.boundary x) c.1 v = M.boundary v := by
  classical
  have hp {z : V} (hz : M.reaches x (c.1 x) (M.boundary x) c.1 z) :
      (c.1 z = c.1 x ∧ M.boundary z = M.boundary x) ∨
      (c.1 z = M.boundary x ∧ M.boundary z ≠ M.boundary x) := by
    induction hz with
    | refl => exact Or.inl ⟨rfl, rfl⟩
    | @tail u w _ huw ih =>
      have hne := c.2.1 u w huw.1
      have he := hpar x u w huw.1
      rcases ih with ⟨hu, h⟩ | ⟨hu, h⟩
      · exact Or.inr ⟨huw.2.resolve_left (fun e => hne (hu.trans e.symm)), he.mp h⟩
      · exact Or.inl ⟨huw.2.resolve_right (fun e => hne (hu.trans e.symm)),
          not_ne_iff.mp (mt he.mpr h)⟩
  unfold interchange
  split
  · rename_i hr
    rcases hp hr with ⟨h, hb⟩ | ⟨h, hb⟩
    · rw [h, Equiv.swap_apply_left, hb]
    · exact (hb (hv.symm.trans h)).elim
  · exact hv

private def pin
    (hsymm : ∀ v w, M.Adj v w → M.Adj w v)
    (hpar : ∀ x v w, M.Adj v w → (M.boundary v = M.boundary x ↔ M.boundary w ≠ M.boundary x))
    (S : Finset V) (x : V) [DecidableEq V] (c : M.Pinned S) : M.Pinned (insert x S) :=
  ⟨⟨M.interchange x (c.1.1 x) (M.boundary x) c.1.1,
    M.interchange_proper hsymm x _ _ c.1,
    fun v hv => M.interchange_preserves hpar x c.1 v (c.1.2.2 v hv)⟩, by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | h
    · exact (if_pos Relation.ReflTransGen.refl).trans (Equiv.swap_apply_left _ _)
    · exact M.interchange_preserves hpar x c.1 v (c.2 v h)⟩

private lemma card_pinned_insert [DecidableEq V]
    (hsymm : ∀ v w, M.Adj v w → M.Adj w v)
    (hpar : ∀ x v w, M.Adj v w → (M.boundary v = M.boundary x ↔ M.boundary w ≠ M.boundary x))
    (S : Finset V) (x : V) :
    Fintype.card (M.Pinned S) ≤ 3 * Fintype.card (M.Pinned (insert x S)) := by
  let f (c : M.Pinned S) := (c.1.1 x, M.pin hsymm hpar S x c)
  have hf : Function.Injective f := by
    intro c d he
    have h : c.1.1 x = d.1.1 x := congrArg Prod.fst he
    have h' : M.interchange x (c.1.1 x) (M.boundary x) c.1.1 =
        M.interchange x (d.1.1 x) (M.boundary x) d.1.1 :=
      congrArg (fun p : ZMod 3 × M.Pinned (insert x S) => p.2.1.1) he
    rw [h] at h'
    apply Subtype.ext
    apply Subtype.ext
    exact Function.LeftInverse.injective (M.interchange_twice x _ _) h'
  simpa only [Fintype.card_prod, ZMod.card] using Fintype.card_le_of_injective f hf

/-- Galvin–Kahn–Randall–Sorkin, Lemma 5.1, with the probabilities written as counts. -/
theorem card_le_three_pow_mul_card_pinned
    (hsymm : ∀ v w, M.Adj v w → M.Adj w v)
    (hpar : ∀ x v w, M.Adj v w → (M.boundary v = M.boundary x ↔ M.boundary w ≠ M.boundary x))
    (S : Finset V) :
    Fintype.card (Coloring M) ≤ 3 ^ S.card * Fintype.card (M.Pinned S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_mul]
    exact Fintype.card_le_of_injective (fun c => ⟨c, by simp⟩)
      (fun _ _ h => congrArg Subtype.val h)
  | @insert x S hx ih =>
    rw [Finset.card_insert_of_notMem hx, pow_succ, mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (M.card_pinned_insert hsymm hpar S x))

end
end SquareIce.RaySpinka.FiniteColoringModel
