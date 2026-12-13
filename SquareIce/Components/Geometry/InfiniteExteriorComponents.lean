/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.Geometry.ConnectedSeparatorCount
import Mathlib.Data.Set.Finite.Lattice

set_option warningAsError true
set_option autoImplicit false

open Set

namespace SquareIce.Components

variable {V : Type*} {G : SimpleGraph V} {K : Set V}

/-- An infinite component meeting a finite set has an infinite exterior
component adjacent to that set. -/
theorem exists_infinite_exteriorComponent_adjacent
    (hdegree : ∀ v, (G.neighborSet v).Finite) (hK : K.Finite) {u : V} (hu : u ∈ K)
    (hinfinite : {v | G.Reachable u v}.Infinite) :
    ∃ w, w ∉ K ∧ G.Reachable u w ∧ (∃ b ∈ K, G.Adj b w) ∧
      {v | (deleteVertices G K).Reachable w v}.Infinite := by
  classical
  let B : Set V := {w | w ∉ K ∧ G.Reachable u w ∧ ∃ b ∈ K, G.Adj b w}
  have hB : B.Finite := by
    refine (hK.biUnion (t := G.neighborSet) fun v _ => hdegree v).subset ?_
    intro w hw
    obtain ⟨b, hb, hbw⟩ := hw.2.2
    exact mem_iUnion₂.mpr ⟨b, hb, hbw⟩
  by_contra hexists
  have hfinite (w : V) (hw : w ∈ B) : {v | (deleteVertices G K).Reachable w v}.Finite := by
    by_contra h
    exact hexists ⟨w, hw.1, hw.2.1, hw.2.2, h⟩
  apply hinfinite
  refine (hK.union (hB.biUnion hfinite)).subset ?_
  intro v hv
  by_cases hvK : v ∈ K
  · exact Or.inl hvK
  · have hvu : G.Reachable v u := SimpleGraph.Reachable.symm hv
    have hunreachable : ¬ (deleteVertices G K).Reachable v u :=
      fun h => notMem_of_reachable_deleteVertices hvK h hu
    obtain ⟨w, b, hvw, hwb, hb⟩ :=
      exists_adj_mem_of_not_reachable_deleteVertices hvu hvK hunreachable
    have hwK : w ∉ K := notMem_of_reachable_deleteVertices hvK hvw
    have huw : G.Reachable u w := hvu.symm.trans (hvw.mono deleteVertices_le)
    exact Or.inr (mem_iUnion₂.mpr ⟨w, ⟨hwK, huw, b, hb, hwb.symm⟩, hvw.symm⟩)

/-- Different infinite components meeting the cut yield different infinite
exterior components adjacent to the cut. -/
theorem exists_infinite_exteriorComponents_adjacent
    (hdegree : ∀ v, (G.neighborSet v).Finite) (hK : K.Finite) {ι : Type*} (u : ι → V)
    (hu : ∀ i, u i ∈ K) (hinfinite : ∀ i, {v | G.Reachable (u i) v}.Infinite)
    (hpair : Pairwise fun i j => ¬ G.Reachable (u i) (u j)) :
    ∃ w : ι → V,
      (∀ i, w i ∉ K ∧ G.Reachable (u i) (w i) ∧ (∃ b ∈ K, G.Adj b (w i)) ∧
        {v | (deleteVertices G K).Reachable (w i) v}.Infinite) ∧
      Pairwise fun i j => ¬ (deleteVertices G K).Reachable (w i) (w j) := by
  choose w hw using fun i => exists_infinite_exteriorComponent_adjacent hdegree hK (hu i) (hinfinite i)
  refine ⟨w, hw, ?_⟩
  intro i j hij hreach
  exact hpair hij ((hw i).2.1.trans ((hreach.mono deleteVertices_le).trans (hw j).2.1.symm))

end SquareIce.Components
