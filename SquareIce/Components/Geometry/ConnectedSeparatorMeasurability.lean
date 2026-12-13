/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import SquareIce.Components.Geometry.ConnectedSeparatorCount

set_option autoImplicit false
set_option warningAsError true

namespace SquareIce.Components

private def walkLength {V : Type*} (G : SimpleGraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ w, G.Adj u w ∧ walkLength G n w v

private theorem reachable_iff_exists_walkLength {V : Type*} (G : SimpleGraph V) (u v : V) :
    G.Reachable u v ↔ ∃ n, walkLength G n u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact ⟨0, rfl⟩
    | cons h _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, h, hn⟩
  · rintro ⟨n, h⟩
    induction n generalizing u with
    | zero =>
      change u = v at h
      subst u
      exact SimpleGraph.Reachable.rfl
    | succ n ih =>
      obtain ⟨w, hw, h⟩ := h
      exact hw.reachable.trans (ih w h)

section Measurability

variable {Ω V : Type*} [MeasurableSpace Ω] [Countable V]

/-- On a countable vertex set, connectivity between two vertices is
measurable whenever each adjacency event is measurable. -/
theorem measurableSet_graph_reachable (G : Ω → SimpleGraph V)
    (hadj : ∀ u v, MeasurableSet {ω | (G ω).Adj u v}) (u v : V) :
    MeasurableSet {ω | (G ω).Reachable u v} := by
  have hlength (n : ℕ) (a b : V) : Measurable (fun ω => walkLength (G ω) n a b) := by
    induction n generalizing a with
    | zero => exact measurable_const
    | succ n ih => exact .exists fun w => ((hadj a w).mem).and (ih w)
  simp only [measurableSet_setOfPred, reachable_iff_exists_walkLength]
  exact .exists fun n => hlength n u v

/-- On a countable vertex set, the event that a fixed vertex belongs to
an infinite component is measurable. -/
theorem measurableSet_infinite_graph_component (G : Ω → SimpleGraph V)
    (hadj : ∀ u v, MeasurableSet {ω | (G ω).Adj u v}) (u : V) :
    MeasurableSet {ω | {v | (G ω).Reachable u v}.Infinite} := by
  exact MeasurableSet.setOfPred_infinite.preimage <| measurable_set_iff.2 fun v =>
    (measurableSet_graph_reachable G hadj u v).mem

/-- Having three infinite branches after deleting a fixed connected set is
a measurable event for a countable graph with measurable adjacency. -/
theorem measurableSet_threeInfiniteBranches (G : Ω → SimpleGraph V)
    (hadj : ∀ u v, MeasurableSet {ω | (G ω).Adj u v}) (S : Set V) :
    MeasurableSet {ω | Nonempty (ThreeInfiniteBranches (G ω) S)} := by
  have hpreconnected : Measurable (fun ω => ((G ω).induce S).Preconnected) :=
    .forall fun u => .forall fun v =>
      (measurableSet_graph_reachable (fun ω => (G ω).induce S)
        (fun a b => hadj a b) u v).mem
  have hdel (u v : V) : MeasurableSet {ω | (deleteVertices (G ω) S).Adj u v} :=
    ((hadj u v).mem.and (measurable_const.and measurable_const)).setOf
  have hinfinite (b : V) : Measurable (fun ω =>
      {v | (deleteVertices (G ω) S).Reachable b v}.Infinite) :=
    (measurableSet_infinite_graph_component (fun ω => deleteVertices (G ω) S) hdel b).mem
  have hseparated (b c : V) :
      Measurable (fun ω => ¬ (deleteVertices (G ω) S).Reachable b c) :=
    (measurableSet_graph_reachable (fun ω => deleteVertices (G ω) S) hdel b c).mem.not
  have hrepr (ω : Ω) : Nonempty (ThreeInfiniteBranches (G ω) S) ↔
      ((G ω).induce S).Preconnected ∧ ∃ (center : V) (branch : Fin 3 → V),
        center ∈ S ∧
        (∀ i, branch i ∉ S) ∧
        (∀ i, (G ω).Reachable center (branch i)) ∧
        (∀ i, {v | (deleteVertices (G ω) S).Reachable (branch i) v}.Infinite) ∧
        (∀ i j, i ≠ j → ¬ (deleteVertices (G ω) S).Reachable (branch i) (branch j)) := by
    constructor
    · rintro ⟨B⟩
      exact ⟨B.preconnected, B.center, B.branch, B.center_mem, B.branch_notMem,
        B.reachable_branch, B.infinite, fun _ _ => B.not_reachable⟩
    · rintro ⟨hp, center, branch, hc, hb, hr, hi, hs⟩
      exact ⟨⟨hp, center, hc, branch, hb, hr, hi, fun hij => hs _ _ hij⟩⟩
  simp only [measurableSet_setOfPred, hrepr]
  exact hpreconnected.and <| .exists fun center => .exists fun branch =>
    (measurable_const (a := center ∈ S)).and <|
      (measurable_const (a := ∀ i, branch i ∉ S)).and <|
      (Measurable.forall fun i => (measurableSet_graph_reachable G hadj center (branch i)).mem).and <|
      (Measurable.forall fun i => hinfinite (branch i)).and <|
      .forall fun i => .forall fun j =>
        (measurable_const (a := i ≠ j)).imp (hseparated (branch i) (branch j))

end Measurability

namespace ThreeInfiniteBranches

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {S : Set V} {T : Set W}

private theorem iso_mem_iff (e : G ≃g H) (he : Set.BijOn e S T) (u : V) :
    e u ∈ T ↔ u ∈ S := by
  constructor
  · intro hu
    obtain ⟨v, hv, hev⟩ := he.surjOn hu
    exact e.injective hev ▸ hv
  · exact fun hu => he.mapsTo hu

private def deleteVerticesIso (e : G ≃g H) (he : Set.BijOn e S T) :
    deleteVertices G S ≃g deleteVertices H T where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    change (H.Adj (e u) (e v) ∧ e u ∉ T ∧ e v ∉ T) ↔
      G.Adj u v ∧ u ∉ S ∧ v ∉ S
    rw [e.map_adj_iff, iso_mem_iff e he u, iso_mem_iff e he v]

/-- Transport three infinite branches under an isomorphism that carries the
deleted vertex set onto the new deleted vertex set. -/
def map (B : ThreeInfiniteBranches G S) (e : G ≃g H) (he : Set.BijOn e S T) :
    ThreeInfiniteBranches H T where
  preconnected := (e.induce he).preconnected_iff.mp B.preconnected
  center := e B.center
  center_mem := he.mapsTo B.center_mem
  branch i := e (B.branch i)
  branch_notMem i := fun hi => B.branch_notMem i ((iso_mem_iff e he _).mp hi)
  reachable_branch i := (B.reachable_branch i).map e.toHom
  infinite i := Set.infinite_of_injOn_mapsTo e.injective.injOn
    (fun _ hv => hv.map (deleteVerticesIso e he).toHom) (B.infinite i)
  not_reachable hij := fun h => B.not_reachable hij
    ((SimpleGraph.Iso.reachable_iff (φ := deleteVerticesIso e he)).mp h)

/-- The existence of three infinite branches is preserved by graph
isomorphisms and the corresponding transport of the deleted set. -/
theorem nonempty_iff_of_iso (e : G ≃g H) (he : Set.BijOn e S T) :
    Nonempty (ThreeInfiniteBranches G S) ↔ Nonempty (ThreeInfiniteBranches H T) :=
  ⟨fun ⟨B⟩ => ⟨B.map e he⟩, fun ⟨B⟩ => ⟨B.map e.symm (e.bijOn_symm.mpr he)⟩⟩

end ThreeInfiniteBranches

end SquareIce.Components
