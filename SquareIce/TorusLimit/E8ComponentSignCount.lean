import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Component sign fields and their product over two graphs

This is the finite counting core of the E8 odd-spin completion count.  The
only non-local hypothesis is that the union of the two graphs is
preconnected.  It rules out independent simultaneous sign flips on different
components of the union.
-/

open scoped BigOperators

namespace SquareIce.TorusLimit.DKKLMAuxiliary.OddSpinCompletion

open SimpleGraph

variable {V : Type*}

/-- Boolean fields constant on the connected components of a graph. -/
abbrev ComponentSigns (G : SimpleGraph V) : Type _ :=
  {ζ : V → Bool // ∀ u v, G.Reachable u v → ζ u = ζ v}

/-- Component-constant fields are equivalently functions on components. -/
noncomputable def componentSignsEquiv (G : SimpleGraph V) :
    ComponentSigns G ≃ (G.ConnectedComponent → Bool) where
  toFun ζ := ConnectedComponent.lift ζ.1
    (fun _ _ p _ => ζ.2 _ _ p.reachable)
  invFun τ :=
    ⟨fun v => τ (G.connectedComponentMk v), fun u v huv => by
      change τ (G.connectedComponentMk u) = τ (G.connectedComponentMk v)
      rw [ConnectedComponent.sound huv]⟩
  left_inv ζ := Subtype.ext rfl
  right_inv τ := by
    funext c
    exact ConnectedComponent.ind (fun _ => rfl) c

/-- There are two independent signs on every connected component. -/
theorem card_componentSigns [Finite V] (G : SimpleGraph V) :
    Nat.card (ComponentSigns G) = 2 ^ Nat.card G.ConnectedComponent := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite G.ConnectedComponent
  let _ := Fintype.ofFinite (ComponentSigns G)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_congr (componentSignsEquiv G), Fintype.card_fun, Fintype.card_bool]

/-- Simultaneous negation of two component-constant sign fields. -/
def globalFlip {G H : SimpleGraph V}
    (s : ComponentSigns G × ComponentSigns H) : ComponentSigns G × ComponentSigns H :=
  (⟨fun v => !(s.1.1 v), fun u v huv => congrArg Bool.not (s.1.2 u v huv)⟩,
   ⟨fun v => !(s.2.1 v), fun u v huv => congrArg Bool.not (s.2.2 u v huv)⟩)

/-- The spin is the product of the two signs, written in Boolean form. -/
def spinPair {G H : SimpleGraph V}
    (s : ComponentSigns G × ComponentSigns H) : V → Bool :=
  fun v => !(Bool.xor (s.1.1 v) (s.2.1 v))

/-- Simultaneous negation does not change the product of the signs. -/
theorem spinPair_globalFlip {G H : SimpleGraph V}
    (s : ComponentSigns G × ComponentSigns H) :
    spinPair (globalFlip s) = spinPair s := by
  funext v
  simp only [spinPair, globalFlip]
  generalize s.1.1 v = a
  generalize s.2.1 v = b
  cases a <;> cases b <;> rfl

/-- Simultaneous negation is fixed-point free on a nonempty vertex type. -/
theorem globalFlip_ne [Nonempty V] {G H : SimpleGraph V}
    (s : ComponentSigns G × ComponentSigns H) : globalFlip s ≠ s := by
  intro hs
  let v : V := Classical.choice (inferInstance : Nonempty V)
  have hv := congrFun (congrArg (fun z : ComponentSigns G × ComponentSigns H => z.1.1) hs) v
  simp only [globalFlip] at hv
  cases s.1.1 v <;> simp at hv

/-- If the union graph is preconnected, a product fibre consists of a sign
pair and its simultaneous negation, with no other possibilities. -/
theorem eq_or_eq_globalFlip_of_spinPair_eq [Nonempty V]
    {G H : SimpleGraph V} (hconn : (G ⊔ H).Preconnected)
    {s t : ComponentSigns G × ComponentSigns H}
    (hst : spinPair s = spinPair t) : t = s ∨ t = globalFlip s := by
  let d₁ : V → Bool := fun v => Bool.xor (s.1.1 v) (t.1.1 v)
  let d₂ : V → Bool := fun v => Bool.xor (s.2.1 v) (t.2.1 v)
  have hd (v : V) : d₁ v = d₂ v := by
    have hv := congrFun hst v
    dsimp [d₁, d₂]
    unfold spinPair at hv
    cases ha : s.1.1 v <;> cases hb : s.2.1 v <;>
      cases hc : t.1.1 v <;> cases hd : t.2.1 v <;> simp_all
  have hd₁ {u v : V} (huv : G.Reachable u v) : d₁ u = d₁ v := by
    dsimp [d₁]
    rw [s.1.2 u v huv, t.1.2 u v huv]
  have hd₂ {u v : V} (huv : H.Reachable u v) : d₂ u = d₂ v := by
    dsimp [d₂]
    rw [s.2.2 u v huv, t.2.2 u v huv]
  have hd₁_reachable {u v : V} (huv : (G ⊔ H).Reachable u v) : d₁ u = d₁ v := by
    obtain ⟨p⟩ := huv
    induction p with
    | nil => rfl
    | cons huv p ih =>
        rw [sup_adj] at huv
        rcases huv with hG | hH
        · exact (hd₁ hG.reachable).trans ih
        · exact ((hd _).trans ((hd₂ hH.reachable).trans (hd _).symm)).trans ih
  have hd_const (u v : V) : d₁ u = d₁ v := hd₁_reachable (hconn u v)
  let v₀ : V := Classical.choice (inferInstance : Nonempty V)
  cases h₀ : d₁ v₀
  · left
    apply Prod.ext
    · apply Subtype.ext
      funext v
      have hv : d₁ v = false := (hd_const v v₀).trans h₀
      dsimp [d₁] at hv
      cases hs : s.1.1 v <;> cases ht : t.1.1 v <;> simp_all
    · apply Subtype.ext
      funext v
      have hv₁ : d₁ v = false := (hd_const v v₀).trans h₀
      have hv : d₂ v = false := (hd v).symm.trans hv₁
      dsimp [d₂] at hv
      cases hs : s.2.1 v <;> cases ht : t.2.1 v <;> simp_all
  · right
    apply Prod.ext
    · apply Subtype.ext
      funext v
      have hv : d₁ v = true := (hd_const v v₀).trans h₀
      dsimp [d₁, globalFlip] at hv ⊢
      cases hs : s.1.1 v <;> cases ht : t.1.1 v <;> simp_all
    · apply Subtype.ext
      funext v
      have hv₁ : d₁ v = true := (hd_const v v₀).trans h₀
      have hv : d₂ v = true := (hd v).symm.trans hv₁
      dsimp [d₂, globalFlip] at hv ⊢
      cases hs : s.2.1 v <;> cases ht : t.2.1 v <;> simp_all

/-- The spin fields arising from component-constant sign pairs. -/
def spinRange (G H : SimpleGraph V) : Set (V → Bool) :=
  Set.range (spinPair (G := G) (H := H))

/-- Exact cardinality of the spin range.  Division by two is justified by the
explicit two-element fibres, not by extrapolation from finite examples. -/
theorem card_spinRange [Finite V] [Nonempty V]
    (G H : SimpleGraph V) (hconn : (G ⊔ H).Preconnected) :
    Nat.card (spinRange G H) =
      2 ^ (Nat.card G.ConnectedComponent + Nat.card H.ConnectedComponent - 1) := by
  classical
  let α := ComponentSigns G × ComponentSigns H
  let β := spinRange G H
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite G.ConnectedComponent
  let _ := Fintype.ofFinite H.ConnectedComponent
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let f : α → β := fun s => ⟨spinPair s, ⟨s, rfl⟩⟩
  have hfibre (y : β) : Nat.card {s : α // f s = y} = 2 := by
    rcases y with ⟨_, s₀, rfl⟩
    let y₀ : β := ⟨spinPair s₀, ⟨s₀, rfl⟩⟩
    let x₀ : {s : α // f s = y₀} := ⟨s₀, rfl⟩
    have hflip : f (globalFlip s₀) = y₀ := Subtype.ext (spinPair_globalFlip s₀)
    let x₁ : {s : α // f s = y₀} := ⟨globalFlip s₀, hflip⟩
    apply Nat.card_eq_two_iff.mpr
    refine ⟨x₀, x₁, ?_, Set.eq_univ_iff_forall.mpr ?_⟩
    · intro hx
      apply globalFlip_ne s₀
      exact (congrArg Subtype.val hx).symm
    · rintro ⟨s, hs⟩
      have hxy : spinPair s₀ = spinPair s := congrArg Subtype.val hs.symm
      rcases eq_or_eq_globalFlip_of_spinPair_eq hconn hxy with h | h
      · exact Set.mem_insert_iff.mpr (Or.inl (Subtype.ext h))
      · exact Set.mem_insert_iff.mpr
          (Or.inr (Set.mem_singleton_iff.mpr (Subtype.ext h)))
  have hα : Nat.card α =
      2 ^ (Nat.card G.ConnectedComponent + Nat.card H.ConnectedComponent) := by
    rw [show α = (ComponentSigns G × ComponentSigns H) from rfl, Nat.card_prod,
      card_componentSigns, card_componentSigns, pow_add]
  have hfibre' (y : β) : Fintype.card {s : α // f s = y} = 2 := by
    rw [← Nat.card_eq_fintype_card, hfibre]
  have hcard : Nat.card α = 2 * Nat.card β := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    calc
      Fintype.card α = Fintype.card (Σ y : β, {s : α // f s = y}) :=
        (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm
      _ = ∑ y : β, Fintype.card {s : α // f s = y} := Fintype.card_sigma
      _ = ∑ _y : β, 2 := Finset.sum_congr rfl (fun y _ => hfibre' y)
      _ = 2 * Fintype.card β := by simp [mul_comm]
  have hn₁ : 0 < Nat.card G.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  have hn₂ : 0 < Nat.card H.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  obtain ⟨k, hk⟩ : ∃ k, Nat.card G.ConnectedComponent + Nat.card H.ConnectedComponent = k + 1 :=
    ⟨Nat.card G.ConnectedComponent + Nat.card H.ConnectedComponent - 1, by omega⟩
  rw [hk, pow_succ] at hα
  have hfinal : Nat.card β = 2 ^ k := by omega
  simpa only [β, hk, Nat.add_sub_cancel] using hfinal

/-- Package a Boolean field known to be constant on every edge. -/
def componentSignsOfAdjacent {G : SimpleGraph V} (ζ : V → Bool)
    (hζ : ∀ {u v}, G.Adj u v → ζ u = ζ v) : ComponentSigns G := by
  refine ⟨ζ, ?_⟩
  intro u v huv
  obtain ⟨p⟩ := huv
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hζ hadj).trans ih

@[simp] lemma componentSignsOfAdjacent_apply {G : SimpleGraph V} (ζ : V → Bool)
    (hζ : ∀ {u v}, G.Adj u v → ζ u = ζ v) (v : V) :
    (componentSignsOfAdjacent ζ hζ).1 v = ζ v := rfl

/-- Equality of products on component-constant pairs has exactly two lifts:
the pair itself and its simultaneous negation. -/
theorem card_spinPairFiber [Nonempty V] {G H : SimpleGraph V}
    (hconn : (G ⊔ H).Preconnected) (s₀ : ComponentSigns G × ComponentSigns H) :
    Nat.card {s : ComponentSigns G × ComponentSigns H // spinPair s = spinPair s₀} = 2 := by
  let x₀ : {s : ComponentSigns G × ComponentSigns H // spinPair s = spinPair s₀} :=
    ⟨s₀, rfl⟩
  let x₁ : {s : ComponentSigns G × ComponentSigns H // spinPair s = spinPair s₀} :=
    ⟨globalFlip s₀, spinPair_globalFlip s₀⟩
  apply Nat.card_eq_two_iff.mpr
  refine ⟨x₀, x₁, ?_, Set.eq_univ_iff_forall.mpr ?_⟩
  · intro hx
    apply globalFlip_ne s₀
    exact (congrArg Subtype.val hx).symm
  · rintro ⟨s, hs⟩
    rcases eq_or_eq_globalFlip_of_spinPair_eq hconn hs.symm with h | h
    · exact Set.mem_insert_iff.mpr (Or.inl (Subtype.ext h))
    · exact Set.mem_insert_iff.mpr
        (Or.inr (Set.mem_singleton_iff.mpr (Subtype.ext h)))

end SquareIce.TorusLimit.DKKLMAuxiliary.OddSpinCompletion
