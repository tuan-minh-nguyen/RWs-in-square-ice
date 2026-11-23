import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finite.Sum

/-!
# Submodularity of the number of graph components

Original formalization for the square-ice campaign, Apache-2.0.
The auxiliary component graph argument is elementary and uses no probability.
-/

open scoped BigOperators

namespace SquareIce.TorusLimit

open SimpleGraph

/-- Mapping an unordered pair by an injective map is injective. -/
lemma sym2_map_injective' {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro s t
  induction s using Sym2.inductionOn with
  | _ x y =>
    induction t using Sym2.inductionOn with
    | _ z w =>
      simp only [Sym2.map_pair_eq, Sym2.eq_iff]
      intro h
      rcases h with h | h
      · exact Or.inl ⟨hf h.1, hf h.2⟩
      · exact Or.inr ⟨hf h.1, hf h.2⟩

/-- The vertices of a finite graph are the disjoint union of its components. -/
noncomputable def componentVertexSigmaEquiv {V : Type*} (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c) ≃ V where
  toFun q := q.2.1
  invFun v := ⟨G.connectedComponentMk v,
    ⟨v, ((G.connectedComponentMk v).mem_supp_iff v).mpr rfl⟩⟩
  left_inv q := by
    obtain ⟨c, v, hv⟩ := q
    have hc : G.connectedComponentMk v = c := (c.mem_supp_iff v).mp hv
    cases hc
    rfl
  right_inv _ := rfl

/-- Every edge of a component determines an edge of the ambient graph. -/
noncomputable def componentEdgeSigmaToEdge {V : Type*} (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) → G.edgeSet
  | ⟨c, e⟩ => c.toSimpleGraph_hom.mapEdgeSet e

lemma component_eq_of_componentEdgeSigmaToEdge_eq {V : Type*} (G : SimpleGraph V)
    {c d : G.ConnectedComponent} {e : c.toSimpleGraph.edgeSet}
    {f : d.toSimpleGraph.edgeSet}
    (h : componentEdgeSigmaToEdge G ⟨c, e⟩ = componentEdgeSigmaToEdge G ⟨d, f⟩) :
    c = d := by
  rcases e with ⟨e, he⟩
  rcases f with ⟨f, hf⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    induction f using Sym2.inductionOn with
    | _ z w =>
      have h' := congrArg Subtype.val h
      change s((x : V), (y : V)) = s((z : V), (w : V)) at h'
      rw [Sym2.eq_iff] at h'
      rcases h' with h' | h'
      · exact ConnectedComponent.eq_of_common_vertex x.2 (h'.1 ▸ z.2)
      · exact ConnectedComponent.eq_of_common_vertex x.2 (h'.1 ▸ w.2)

lemma componentEdgeSigmaToEdge_injective {V : Type*} (G : SimpleGraph V) :
    Function.Injective (componentEdgeSigmaToEdge G) := by
  rintro ⟨c, e⟩ ⟨d, f⟩ h
  have hcd := component_eq_of_componentEdgeSigmaToEdge_eq G h
  subst d
  have hef : e = f := by
    apply Subtype.ext
    apply sym2_map_injective' Subtype.val_injective
    exact congrArg Subtype.val h
  cases hef
  rfl

/-- A finite graph has at most `edges + components` vertices. -/
theorem card_vertices_le_edges_add_components {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    Nat.card V ≤ Nat.card G.edgeSet + Nat.card G.ConnectedComponent := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite G.ConnectedComponent
  calc
    Nat.card V = ∑ c : G.ConnectedComponent, Nat.card c := by
      rw [← Nat.card_sigma]
      exact (Nat.card_congr (componentVertexSigmaEquiv G)).symm
    _ ≤ ∑ c : G.ConnectedComponent, (Nat.card c.toSimpleGraph.edgeSet + 1) := by
      exact Finset.sum_le_sum fun c _ => c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    _ = Nat.card (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) +
          Nat.card G.ConnectedComponent := by
      rw [Nat.card_sigma, Finset.sum_add_distrib]
      simp
    _ ≤ Nat.card G.edgeSet + Nat.card G.ConnectedComponent := by
      exact Nat.add_le_add_right
        (Nat.card_le_card_of_injective (componentEdgeSigmaToEdge G)
          (componentEdgeSigmaToEdge_injective G)) _

end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

open SimpleGraph

variable {V : Type*} (A B : SimpleGraph V)

/-- Canonical images of intersection components in the two factors. -/
def interComponentToLeft (c : (A ⊓ B).ConnectedComponent) : A.ConnectedComponent :=
  ConnectedComponent.map (.ofLE inf_le_left) c

def interComponentToRight (c : (A ⊓ B).ConnectedComponent) : B.ConnectedComponent :=
  ConnectedComponent.map (.ofLE inf_le_right) c

/-- The bipartite graph whose edges are intersection components. -/
def componentBridge (A B : SimpleGraph V) :
    SimpleGraph (A.ConnectedComponent ⊕ B.ConnectedComponent) where
  Adj x y := match x, y with
    | .inl a, .inr b => ∃ c : (A ⊓ B).ConnectedComponent,
        interComponentToLeft A B c = a ∧ interComponentToRight A B c = b
    | .inr b, .inl a => ∃ c : (A ⊓ B).ConnectedComponent,
        interComponentToLeft A B c = a ∧ interComponentToRight A B c = b
    | _, _ => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simpa using h⟩
  loopless := ⟨by
    intro x
    cases x <;> simp⟩

lemma componentBridge_adj_mk (v : V) :
    (componentBridge A B).Adj
      (.inl (A.connectedComponentMk v)) (.inr (B.connectedComponentMk v)) := by
  refine ⟨(A ⊓ B).connectedComponentMk v, ?_, ?_⟩ <;>
    simp [interComponentToLeft, interComponentToRight]

/-- Graph homomorphisms from the two factors to the union. -/
def leftComponentToUnion (c : A.ConnectedComponent) : (A ⊔ B).ConnectedComponent :=
  ConnectedComponent.map (.ofLE le_sup_left) c

def rightComponentToUnion (c : B.ConnectedComponent) : (A ⊔ B).ConnectedComponent :=
  ConnectedComponent.map (.ofLE le_sup_right) c

/-- An edge of the union gives a bridge walk between the corresponding left
component vertices. Throughout, each original vertex links its two sides. -/
lemma componentBridge_reachable_left_of_union_adj {v w : V}
    (h : (A ⊔ B).Adj v w) :
    (componentBridge A B).Reachable
      (.inl (A.connectedComponentMk v)) (.inl (A.connectedComponentMk w)) := by
  rw [sup_adj] at h
  rcases h with hAB | hAB
  · rw [ConnectedComponent.sound hAB.reachable]
  · have hV := (componentBridge_adj_mk A B v).reachable
    have hW := (componentBridge_adj_mk A B w).reachable
    have heq : B.connectedComponentMk v = B.connectedComponentMk w :=
      ConnectedComponent.sound hAB.reachable
    rw [← heq] at hW
    exact hV.trans hW.symm

lemma componentBridge_reachable_left_of_union {v w : V}
    (h : (A ⊔ B).Reachable v w) :
    (componentBridge A B).Reachable
      (.inl (A.connectedComponentMk v)) (.inl (A.connectedComponentMk w)) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons huv p ih =>
      exact (componentBridge_reachable_left_of_union_adj A B huv).trans ih

end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

open SimpleGraph

variable {V : Type*} (A B : SimpleGraph V)

/-- The union component associated to a vertex of the bridge graph. -/
def componentBridgeVertexToUnion :
    A.ConnectedComponent ⊕ B.ConnectedComponent → (A ⊔ B).ConnectedComponent
  | .inl a => leftComponentToUnion A B a
  | .inr b => rightComponentToUnion A B b

lemma componentBridgeVertexToUnion_eq_of_adj {x y}
    (h : (componentBridge A B).Adj x y) :
    componentBridgeVertexToUnion A B x = componentBridgeVertexToUnion A B y := by
  cases x <;> cases y
  · exact False.elim h
  · obtain ⟨c, hca, hcb⟩ := h
    subst hca
    subst hcb
    refine ConnectedComponent.ind (fun v => ?_) c
    simp [componentBridgeVertexToUnion, leftComponentToUnion, rightComponentToUnion,
      interComponentToLeft, interComponentToRight]
  · obtain ⟨c, hca, hcb⟩ := h
    subst hca
    subst hcb
    refine ConnectedComponent.ind (fun v => ?_) c
    simp [componentBridgeVertexToUnion, leftComponentToUnion, rightComponentToUnion,
      interComponentToLeft, interComponentToRight]
  · exact False.elim h

lemma componentBridgeVertexToUnion_eq_of_reachable {x y}
    (h : (componentBridge A B).Reachable x y) :
    componentBridgeVertexToUnion A B x = componentBridgeVertexToUnion A B y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons huv p ih => exact (componentBridgeVertexToUnion_eq_of_adj A B huv).trans ih

/-- Map bridge components to components of the union. -/
def componentBridgeToUnion : (componentBridge A B).ConnectedComponent →
    (A ⊔ B).ConnectedComponent :=
  Quot.lift (componentBridgeVertexToUnion A B)
    (fun _ _ h => componentBridgeVertexToUnion_eq_of_reachable A B h)

/-- Map a union component to the left copy of any of its original vertices. -/
def unionToComponentBridge : (A ⊔ B).ConnectedComponent →
    (componentBridge A B).ConnectedComponent :=
  Quot.lift (fun v => (componentBridge A B).connectedComponentMk
      (.inl (A.connectedComponentMk v)))
    (fun _ _ h => ConnectedComponent.sound (componentBridge_reachable_left_of_union A B h))

/-- The bridge graph has exactly the components of the union. -/
def componentBridgeUnionEquiv : (componentBridge A B).ConnectedComponent ≃
    (A ⊔ B).ConnectedComponent where
  toFun := componentBridgeToUnion A B
  invFun := unionToComponentBridge A B
  left_inv q := by
    refine ConnectedComponent.ind (fun x => ?_) q
    cases x with
    | inl a =>
        refine ConnectedComponent.ind (fun v => ?_) a
        rfl
    | inr b =>
        refine ConnectedComponent.ind (fun v => ?_) b
        exact ConnectedComponent.sound (componentBridge_adj_mk A B v).reachable
  right_inv q := by
    refine ConnectedComponent.ind (fun v => ?_) q
    rfl

/-- Label an intersection component by its corresponding bridge edge. -/
def interComponentToBridgeEdge (c : (A ⊓ B).ConnectedComponent) :
    (componentBridge A B).edgeSet :=
  ⟨s(.inl (interComponentToLeft A B c), .inr (interComponentToRight A B c)),
    ⟨c, rfl, rfl⟩⟩

lemma interComponentToBridgeEdge_surjective :
    Function.Surjective (interComponentToBridgeEdge A B) := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    cases x <;> cases y
    · exact False.elim he
    · rename_i a b
      obtain ⟨c, hca, hcb⟩ := he
      refine ⟨c, Subtype.ext ?_⟩
      simp [interComponentToBridgeEdge, hca, hcb]
    · rename_i b a
      obtain ⟨c, hca, hcb⟩ := he
      refine ⟨c, Subtype.ext ?_⟩
      simp [interComponentToBridgeEdge, hca, hcb, Sym2.eq_swap]
    · exact False.elim he

lemma finite_connectedComponent (G : SimpleGraph V) [Finite V] :
    Finite G.ConnectedComponent :=
  Finite.of_surjective G.connectedComponentMk
    (ConnectedComponent.ind (fun v => ⟨v, rfl⟩))

/-- **Submodularity of graph component count.** -/
theorem card_components_add_le_card_inter_add_card_union [Finite V] (A B : SimpleGraph V) :
    Nat.card A.ConnectedComponent + Nat.card B.ConnectedComponent ≤
      Nat.card (A ⊓ B).ConnectedComponent + Nat.card (A ⊔ B).ConnectedComponent := by
  classical
  letI := Fintype.ofFinite V
  letI : Finite A.ConnectedComponent := finite_connectedComponent A
  letI : Finite B.ConnectedComponent := finite_connectedComponent B
  letI : Finite (A ⊓ B).ConnectedComponent := finite_connectedComponent (A ⊓ B)
  letI : Finite (A ⊔ B).ConnectedComponent := finite_connectedComponent (A ⊔ B)
  letI : Finite (A.ConnectedComponent ⊕ B.ConnectedComponent) := Finite.instSum
  let G := componentBridge A B
  letI : Finite G.ConnectedComponent := finite_connectedComponent G
  have hcard := card_vertices_le_edges_add_components G
  have hedge : Nat.card G.edgeSet ≤ Nat.card (A ⊓ B).ConnectedComponent :=
    Nat.card_le_card_of_surjective (interComponentToBridgeEdge A B)
      (interComponentToBridgeEdge_surjective A B)
  have hcomp : Nat.card G.ConnectedComponent = Nat.card (A ⊔ B).ConnectedComponent :=
    Nat.card_congr (componentBridgeUnionEquiv A B)
  have hverts : Nat.card (A.ConnectedComponent ⊕ B.ConnectedComponent) =
      Nat.card A.ConnectedComponent + Nat.card B.ConnectedComponent := by
    simp
  dsimp only [G] at hcard hedge hcomp
  rw [hverts, hcomp] at hcard
  exact hcard.trans (Nat.add_le_add_right hedge _)

end SquareIce.TorusLimit
