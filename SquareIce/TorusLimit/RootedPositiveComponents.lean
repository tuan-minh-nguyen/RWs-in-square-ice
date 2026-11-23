import SquareIce.TorusLimit.WeightedAbsoluteHeightLocalLaw
import SquareIce.TorusLimit.GraphComponentSubmodular
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Rooted positive-support graphs

Original Lean formalization for the square-ice campaign, Apache-2.0.
A root represents the positively wired boundary.  Non-root components are
exactly free positive-support components together with isolated zero vertices.
-/

open scoped BigOperators
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume
open SimpleGraph

noncomputable section

local instance rootedPositiveComponentsPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Positive-support graph with one additional root wired to `B`. -/
def rootedPositiveGraph {n : ℕ} (ξ : NonnegativeTorusHeight n)
    (B : Set (Vertex n)) : SimpleGraph (Option (Vertex n)) where
  Adj x y := match x, y with
    | none, some v => v ∈ B ∧ 0 < torusHeightAt ξ.1 v
    | some u, none => u ∈ B ∧ 0 < torusHeightAt ξ.1 u
    | some u, some v => (torusGraph n).Adj u v ∧
        0 < torusHeightAt ξ.1 u ∧ 0 < torusHeightAt ξ.1 v
    | none, none => False
  symm := ⟨by
    intro x y h
    cases x with
    | none => cases y <;> exact h
    | some u =>
      cases y with
      | none => exact h
      | some v => exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨by
    intro x
    cases x <;> simp⟩

@[simp] lemma rootedPositiveGraph_none_some {n : ℕ}
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n)) (v : Vertex n) :
    (rootedPositiveGraph ξ B).Adj none (some v) ↔
      v ∈ B ∧ 0 < torusHeightAt ξ.1 v := Iff.rfl

@[simp] lemma rootedPositiveGraph_some_none {n : ℕ}
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n)) (u : Vertex n) :
    (rootedPositiveGraph ξ B).Adj (some u) none ↔
      u ∈ B ∧ 0 < torusHeightAt ξ.1 u := Iff.rfl

@[simp] lemma rootedPositiveGraph_some_some {n : ℕ}
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n)) (u v : Vertex n) :
    (rootedPositiveGraph ξ B).Adj (some u) (some v) ↔
      (torusGraph n).Adj u v ∧ 0 < torusHeightAt ξ.1 u ∧
        0 < torusHeightAt ξ.1 v := Iff.rfl

/-- Embedding of the ordinary positive-support graph in its rooted version. -/
def positiveSupportToRootedHom {n : ℕ} (ξ : NonnegativeTorusHeight n)
    (B : Set (Vertex n)) : positiveSupportGraph ξ →g rootedPositiveGraph ξ B where
  toFun u := some u.1
  map_rel' := by
    intro u v huv
    exact ⟨huv, u.2, v.2⟩

/-- The vertex at a zero height is isolated in the rooted graph. -/
lemma rootedPositiveGraph_isolated_of_eq_zero {n : ℕ}
    {ξ : NonnegativeTorusHeight n} (B : Set (Vertex n)) {u : Vertex n}
    (hu : torusHeightAt ξ.1 u = 0) {x : Option (Vertex n)} :
    ¬ (rootedPositiveGraph ξ B).Adj (some u) x := by
  cases x <;> simp [hu]

lemma eq_of_rooted_reachable_of_eq_zero_left {n : ℕ}
    {ξ : NonnegativeTorusHeight n} (B : Set (Vertex n)) {u : Vertex n}
    (hu : torusHeightAt ξ.1 u = 0) {x : Option (Vertex n)}
    (h : (rootedPositiveGraph ξ B).Reachable (some u) x) : some u = x := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons huv p => exact False.elim (rootedPositiveGraph_isolated_of_eq_zero B hu huv)

/-- Progress along a rooted walk either wires the initial positive component
or remains in that ordinary positive-support component. -/
def RootedProgress {n : ℕ} {ξ : NonnegativeTorusHeight n}
    (B : Set (Vertex n)) (u : positiveSupport ξ) : Option (Vertex n) → Prop
  | none => ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u)
  | some v => ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u) ∨
      ∃ hv : 0 < torusHeightAt ξ.1 v, (positiveSupportGraph ξ).Reachable u ⟨v, hv⟩

lemma rootedProgress_step {n : ℕ} {ξ : NonnegativeTorusHeight n}
    (B : Set (Vertex n)) (u : positiveSupport ξ) {x y : Option (Vertex n)}
    (hxy : (rootedPositiveGraph ξ B).Adj x y) :
    RootedProgress B u x → RootedProgress B u y := by
  cases x <;> cases y
  · exact False.elim hxy
  · rename_i v
    exact fun h => Or.inl h
  · rename_i v
    intro h
    by_cases ht : ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u)
    · exact ht
    · exfalso
      apply ht
      rcases h with ht | ⟨hv, huv⟩
      · exact ht
      · exact ⟨⟨v, hv⟩, hxy.1, ConnectedComponent.sound huv.symm⟩
  · rename_i v w
    intro h
    rcases h with ht | ⟨hv, huv⟩
    · exact Or.inl ht
    · refine Or.inr ⟨hxy.2.2, huv.trans ?_⟩
      exact (show (positiveSupportGraph ξ).Adj ⟨v, hv⟩ ⟨w, hxy.2.2⟩ from hxy.1).reachable

lemma rootedProgress_of_reachable {n : ℕ} {ξ : NonnegativeTorusHeight n}
    (B : Set (Vertex n)) (u : positiveSupport ξ) {x : Option (Vertex n)}
    (h : (rootedPositiveGraph ξ B).Reachable (some u.1) x) : RootedProgress B u x := by
  obtain ⟨p⟩ := h
  have aux : ∀ {x y : Option (Vertex n)} (p : (rootedPositiveGraph ξ B).Walk x y),
      RootedProgress B u x → RootedProgress B u y := by
    intro x y p
    induction p with
    | nil => exact fun h => h
    | cons hxy p ih => exact fun h => ih (rootedProgress_step B u hxy h)
  apply aux p
  exact Or.inr ⟨u.2, SimpleGraph.Reachable.rfl⟩

lemma touches_of_rooted_reachable_root {n : ℕ} {ξ : NonnegativeTorusHeight n}
    (B : Set (Vertex n)) (u : positiveSupport ξ)
    (h : (rootedPositiveGraph ξ B).Reachable (some u.1) none) :
    ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u) := by
  exact rootedProgress_of_reachable B u h

lemma rooted_reachable_root_of_touches {n : ℕ} {ξ : NonnegativeTorusHeight n}
    (B : Set (Vertex n)) (u : positiveSupport ξ)
    (h : ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u)) :
    (rootedPositiveGraph ξ B).Reachable (some u.1) none := by
  obtain ⟨v, hvB, huv⟩ := h
  have hr : (positiveSupportGraph ξ).Reachable u v :=
    ConnectedComponent.exact huv.symm
  have hr' := hr.map (positiveSupportToRootedHom ξ B)
  have hw : (rootedPositiveGraph ξ B).Adj (some v.1) none := ⟨hvB, v.2⟩
  exact hr'.trans hw.reachable

end

end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

open InfiniteVolume
open SimpleGraph

noncomputable section

local instance rootedPositiveComponentsNonrootPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Rooted components other than the boundary root. -/
abbrev RootedNonroot {n : ℕ} (ξ : NonnegativeTorusHeight n)
    (B : Set (Vertex n)) :=
  {c : (rootedPositiveGraph ξ B).ConnectedComponent //
    c ≠ (rootedPositiveGraph ξ B).connectedComponentMk none}

/-- Vertices of zero height, which are isolated in the rooted graph. -/
abbrev ZeroSupport {n : ℕ} (ξ : NonnegativeTorusHeight n) :=
  {u : Vertex n // torusHeightAt ξ.1 u = 0}

lemma rootedComponent_eq_root_iff_touches {n : ℕ}
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n)) (c : PositiveComponent ξ) :
    ConnectedComponent.map (positiveSupportToRootedHom ξ B) c =
        (rootedPositiveGraph ξ B).connectedComponentMk none ↔
      ComponentTouches ξ B c := by
  constructor
  · intro h
    refine ConnectedComponent.ind
      (β := fun c => ConnectedComponent.map (positiveSupportToRootedHom ξ B) c =
        (rootedPositiveGraph ξ B).connectedComponentMk none → ComponentTouches ξ B c)
      (fun u hu => touches_of_rooted_reachable_root B u (ConnectedComponent.exact hu)) c h
  · refine ConnectedComponent.ind
      (β := fun c => ComponentTouches ξ B c →
        ConnectedComponent.map (positiveSupportToRootedHom ξ B) c =
          (rootedPositiveGraph ξ B).connectedComponentMk none)
      (fun u hu => ConnectedComponent.sound (rooted_reachable_root_of_touches B u hu)) c

/-- The disjoint sum of free components and zero vertices maps to non-root
components of the rooted graph. -/
def freeZeroToRootedNonroot {n : ℕ} (ξ : NonnegativeTorusHeight n)
    (B : Set (Vertex n)) : FreeComponent ξ B ⊕ ZeroSupport ξ → RootedNonroot ξ B
  | .inl c => ⟨ConnectedComponent.map (positiveSupportToRootedHom ξ B) c.1,
      (rootedComponent_eq_root_iff_touches ξ B c.1).not.mpr c.2⟩
  | .inr u => ⟨(rootedPositiveGraph ξ B).connectedComponentMk (some u.1), by
      intro hu
      have hr := ConnectedComponent.exact hu
      have heq := eq_of_rooted_reachable_of_eq_zero_left B u.2 hr
      cases heq⟩

lemma freeZeroToRootedNonroot_injective {n : ℕ} (ξ : NonnegativeTorusHeight n)
    (B : Set (Vertex n)) : Function.Injective (freeZeroToRootedNonroot ξ B) := by
  intro s t h
  cases s with
  | inl c =>
    obtain ⟨u, hu⟩ := c.1.nonempty_supp
    have huc : (positiveSupportGraph ξ).connectedComponentMk u = c.1 :=
      (c.1.mem_supp_iff u).mp hu
    have hcu : ¬ ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u) := by
      simpa only [huc] using c.2
    cases t with
    | inl d =>
      obtain ⟨v, hv⟩ := d.1.nonempty_supp
      have hvc : (positiveSupportGraph ξ).connectedComponentMk v = d.1 :=
        (d.1.mem_supp_iff v).mp hv
      apply congrArg Sum.inl
      apply Subtype.ext
      change c.1 = d.1
      rw [← huc, ← hvc]
      replace h := congrArg Subtype.val h
      change ConnectedComponent.map (positiveSupportToRootedHom ξ B) c.1 =
        ConnectedComponent.map (positiveSupportToRootedHom ξ B) d.1 at h
      rw [← huc, ← hvc] at h
      have hp := rootedProgress_of_reachable B u (ConnectedComponent.exact h)
      rcases hp with ht | ⟨hvpos, huv⟩
      · exact False.elim (hcu ht)
      · exact ConnectedComponent.sound huv
    | inr z =>
      exfalso
      replace h := congrArg Subtype.val h
      change ConnectedComponent.map (positiveSupportToRootedHom ξ B) c.1 =
        (rootedPositiveGraph ξ B).connectedComponentMk (some z.1) at h
      rw [← huc] at h
      have hp := rootedProgress_of_reachable B u (ConnectedComponent.exact h)
      rcases hp with ht | ⟨hzpos, huv⟩
      · exact hcu ht
      · rw [z.2] at hzpos
        exact (lt_irrefl 0 hzpos)
  | inr z =>
    cases t with
    | inl c =>
      exfalso
      obtain ⟨u, hu⟩ := c.1.nonempty_supp
      have huc : (positiveSupportGraph ξ).connectedComponentMk u = c.1 :=
        (c.1.mem_supp_iff u).mp hu
      have hcu : ¬ ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u) := by
        simpa only [huc] using c.2
      replace h := congrArg Subtype.val h
      change (rootedPositiveGraph ξ B).connectedComponentMk (some z.1) =
        ConnectedComponent.map (positiveSupportToRootedHom ξ B) c.1 at h
      rw [← huc] at h
      have hp := rootedProgress_of_reachable B u (ConnectedComponent.exact h.symm)
      rcases hp with ht | ⟨hzpos, huv⟩
      · exact hcu ht
      · rw [z.2] at hzpos
        exact (lt_irrefl 0 hzpos)
    | inr w =>
      apply congrArg Sum.inr
      apply Subtype.ext
      replace h := congrArg Subtype.val h
      change (rootedPositiveGraph ξ B).connectedComponentMk (some z.1) =
        (rootedPositiveGraph ξ B).connectedComponentMk (some w.1) at h
      exact Option.some.inj (eq_of_rooted_reachable_of_eq_zero_left B z.2
        (ConnectedComponent.exact h))

lemma freeZeroToRootedNonroot_surjective {n : ℕ} (ξ : NonnegativeTorusHeight n)
    (B : Set (Vertex n)) : Function.Surjective (freeZeroToRootedNonroot ξ B) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, hx⟩ := c.nonempty_supp
  have hxc : (rootedPositiveGraph ξ B).connectedComponentMk x = c :=
    (c.mem_supp_iff x).mp hx
  cases x with
  | none => exact False.elim (hc hxc.symm)
  | some v =>
    by_cases hv : 0 < torusHeightAt ξ.1 v
    · let u : positiveSupport ξ := ⟨v, hv⟩
      have hu : (rootedPositiveGraph ξ B).connectedComponentMk (some u.1) = c := hxc
      have hfree : ¬ ComponentTouches ξ B ((positiveSupportGraph ξ).connectedComponentMk u) := by
        intro ht
        apply hc
        rw [← hu]
        exact ConnectedComponent.sound (rooted_reachable_root_of_touches B u ht)
      refine ⟨.inl ⟨(positiveSupportGraph ξ).connectedComponentMk u, hfree⟩,
        Subtype.ext ?_⟩
      exact hu
    · have hv0 : torusHeightAt ξ.1 v = 0 := by
        have hvnonneg : 0 ≤ torusHeightAt ξ.1 v := ξ.2 (planeRepresentative v)
        omega
      refine ⟨.inr ⟨v, hv0⟩, Subtype.ext ?_⟩
      exact hxc

/-- Exact decomposition of non-root components. -/
def freeZeroRootedNonrootEquiv {n : ℕ} (ξ : NonnegativeTorusHeight n)
    (B : Set (Vertex n)) : FreeComponent ξ B ⊕ ZeroSupport ξ ≃ RootedNonroot ξ B :=
  Equiv.ofBijective (freeZeroToRootedNonroot ξ B)
    ⟨freeZeroToRootedNonroot_injective ξ B, freeZeroToRootedNonroot_surjective ξ B⟩

/-- Adjoining the distinguished root recovers every rooted component. -/
def optionNonrootRootedEquiv {n : ℕ} (ξ : NonnegativeTorusHeight n)
    (B : Set (Vertex n)) : Option (RootedNonroot ξ B) ≃
      (rootedPositiveGraph ξ B).ConnectedComponent where
  toFun
    | none => (rootedPositiveGraph ξ B).connectedComponentMk none
    | some c => c.1
  invFun c := if hc : c = (rootedPositiveGraph ξ B).connectedComponentMk none
    then none else some ⟨c, hc⟩
  left_inv
    | none => by simp
    | some c => by simp [c.2]
  right_inv c := by
    by_cases hc : c = (rootedPositiveGraph ξ B).connectedComponentMk none
    · subst c
      simp
    · simp [hc]

/-- The rooted component count is the free-component count plus the number of
zero vertices and the one root component. -/
theorem card_free_add_card_zero_add_one_eq_card_rooted {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n)) :
    Nat.card (FreeComponent ξ B) + Nat.card (ZeroSupport ξ) + 1 =
      Nat.card (rootedPositiveGraph ξ B).ConnectedComponent := by
  letI : Finite (PositiveComponent ξ) := finite_connectedComponent _
  calc
    Nat.card (FreeComponent ξ B) + Nat.card (ZeroSupport ξ) + 1 =
        Nat.card (Option (FreeComponent ξ B ⊕ ZeroSupport ξ)) := by
      rw [Finite.card_option, Nat.card_sum]
    _ = Nat.card (Option (RootedNonroot ξ B)) :=
      Nat.card_congr (Equiv.optionCongr (freeZeroRootedNonrootEquiv ξ B))
    _ = Nat.card (rootedPositiveGraph ξ B).ConnectedComponent :=
      Nat.card_congr (optionNonrootRootedEquiv ξ B)

end

end SquareIce.TorusLimit
