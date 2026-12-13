import SquareIce.SixVertex.Cylinder.Sector

set_option warningAsError true

/-!
# Reversing paths of the six-vertex cylinder

We use the deterministic turning rule of Duminil-Copin, Karrila, Manolescu
and Oulamara, DOI 10.4171/JEMS/1436, Figure 11 and Lemma 4.2. At each vertex
we pair an incoming edge with an outgoing edge by a turn. Reversing a union
of these pairs preserves the ice rule. We compute the new arrow count from
the reversed arrows at the bottom of the cylinder.
-/

open Finset
open SquareIce.Environment.Torus.SixVertexBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace

/-- The four edges incident to a vertex of the cylinder. -/
inductive CylinderPort where
  | west | north | east | south
  deriving DecidableEq

namespace CylinderPort

/-- The left-turning pairing used when both pairings are possible. -/
def leftTurn : CylinderPort → CylinderPort
  | .west => .north
  | .north => .west
  | .east => .south
  | .south => .east

/-- The other noncrossing pairing. -/
def rightTurn : CylinderPort → CylinderPort
  | .west => .south
  | .south => .west
  | .east => .north
  | .north => .east

/-- Whether the indicated edge points toward the vertex. -/
def incoming (l r d u : Bool) : CylinderPort → Bool
  | .west => l
  | .north => !u
  | .east => !r
  | .south => d

/-- The deterministic pairing of the incident edges. -/
def mate (l r d u : Bool) (p : CylinderPort) : CylinderPort :=
  if incoming l r d u .west ≠ incoming l r d u .north then leftTurn p else rightTurn p

theorem mate_involutive (l r d u : Bool) : Function.Involutive (mate l r d u) := by
  intro p
  unfold mate
  split <;> cases p <;> rfl

theorem incoming_mate {l r d u : Bool} (h : inDegree l r d u = 2) (p : CylinderPort) :
    incoming l r d u (mate l r d u p) = !incoming l r d u p := by
  cases l <;> cases r <;> cases d <;> cases u <;> cases p <;>
    simp_all [inDegree, incoming, mate, leftTurn, rightTurn]

/-- Each turn connects a horizontal edge to a vertical edge. -/
def horizontal : CylinderPort → Bool
  | .west | .east => true
  | .north | .south => false

theorem horizontal_mate (l r d u : Bool) (p : CylinderPort) :
    (mate l r d u p).horizontal = !p.horizontal := by
  unfold mate
  split <;> cases p <;> rfl

end CylinderPort

/-- Reverse the direction of an arrow when its edge is selected. -/
private def reverseIf (selected b : Bool) : Bool := if selected then !b else b

private theorem reverseIf_involutive (s : Bool) : Function.Involutive (reverseIf s) := by
  intro b
  cases s <;> cases b <;> rfl

private theorem inDegree_reverseIf_aux (l r d u sw se ss sn : Bool)
    (h : inDegree l r d u = 2)
    (hs : if CylinderPort.incoming l r d u .west ≠ CylinderPort.incoming l r d u .north
      then sn = sw ∧ ss = se else ss = sw ∧ sn = se) :
    inDegree (reverseIf sw l) (reverseIf se r) (reverseIf ss d) (reverseIf sn u) = 2 := by
  revert l r d u sw se ss sn
  decide

private theorem inDegree_reverseIf {l r d u : Bool} (h : inDegree l r d u = 2)
    {s : CylinderPort → Bool} (hs : ∀ p, s (CylinderPort.mate l r d u p) = s p) :
    inDegree (reverseIf (s .west) l) (reverseIf (s .east) r)
      (reverseIf (s .south) d) (reverseIf (s .north) u) = 2 := by
  apply inDegree_reverseIf_aux _ _ _ _ _ _ _ _ h
  rw [show (if CylinderPort.incoming l r d u .west ≠ CylinderPort.incoming l r d u .north
      then s .north = s .west ∧ s .south = s .east else s .south = s .west ∧ s .north = s .east) =
    (s (CylinderPort.mate l r d u .west) = s .west ∧
      s (CylinderPort.mate l r d u .east) = s .east) by
    unfold CylinderPort.mate
    split <;> simp_all [CylinderPort.leftTurn, CylinderPort.rightTurn]]
  exact ⟨hs .west, hs .east⟩

/-- A selection of vertical and horizontal edges for reversal. -/
@[ext] structure CylinderEdgeSet (N m : ℕ) where
  vert : Fin (m + 1) → Finset (Fin N)
  horiz : Fin m → Finset (Fin N)

namespace CylinderEdgeSet

variable {N m k : ℕ}

/-- Whether an incident edge at the vertex `(j, i)` is selected. -/
def selected (s : CylinderEdgeSet N m) (j : Fin m) (i : Fin N) : CylinderPort → Bool
  | .west => decide (prv i ∈ s.horiz j)
  | .east => decide (i ∈ s.horiz j)
  | .south => decide (i ∈ s.vert j.castSucc)
  | .north => decide (i ∈ s.vert j.succ)

/-- The two incident edges of each paired turn are selected together. -/
def Paired (s : CylinderEdgeSet N m) (ω : CylinderSectorConfig N m k) : Prop :=
  ∀ j i p, s.selected j i (CylinderPort.mate (ω.2 j (prv i)) (ω.2 j i)
      (decide (i ∈ (ω.1 j.castSucc).1)) (decide (i ∈ (ω.1 j.succ).1)) p) = s.selected j i p

/-- The up-arrow positions after reversal in row `j`. -/
def reverseVert (s : CylinderEdgeSet N m) (ω : CylinderSectorConfig N m k)
    (j : Fin (m + 1)) : Finset (Fin N) :=
  ((ω.1 j).1 \ s.vert j) ∪ (s.vert j \ (ω.1 j).1)

/-- The horizontal arrows after reversal in row `j`. -/
def reverseHoriz (s : CylinderEdgeSet N m) (ω : CylinderSectorConfig N m k)
    (j : Fin m) (i : Fin N) : Bool := reverseIf (decide (i ∈ s.horiz j)) (ω.2 j i)

/-- A selected horizontal edge changes direction under reversal. -/
theorem reverseHoriz_eq (s : CylinderEdgeSet N m) (ω : CylinderSectorConfig N m k)
    (j : Fin m) (i : Fin N) :
    s.reverseHoriz ω j i = if i ∈ s.horiz j then !ω.2 j i else ω.2 j i := by
  by_cases hi : i ∈ s.horiz j <;> simp [reverseHoriz, reverseIf, hi]

private theorem decide_mem_reverseVert (s : CylinderEdgeSet N m)
    (ω : CylinderSectorConfig N m k) (j : Fin (m + 1)) (i : Fin N) :
    decide (i ∈ s.reverseVert ω j) = reverseIf (decide (i ∈ s.vert j)) (decide (i ∈ (ω.1 j).1)) := by
  by_cases hs : i ∈ s.vert j <;> by_cases hw : i ∈ (ω.1 j).1 <;>
    simp [reverseVert, reverseIf, hs, hw]

/-- Reversing a union of paths and loops leaves the ice rule at each vertex. -/
theorem flux_reverse {s : CylinderEdgeSet N m} {ω : CylinderSectorConfig N m k}
    (hs : s.Paired ω) (hω : ω.IceRule) (j : Fin m) :
    Flux (s.reverseVert ω j.castSucc) (s.reverseVert ω j.succ) (s.reverseHoriz ω j) := by
  intro i
  apply (inDegree_eq_two_iff ..).1
  simp only [reverseHoriz, decide_mem_reverseVert]
  exact inDegree_reverseIf (s := s.selected j i) ((inDegree_eq_two_iff ..).2 (hω j i)) (hs j i)

/-- The exact change in the up-arrow count in one row. -/
theorem card_reverseVert (s : CylinderEdgeSet N m)
    (ω : CylinderSectorConfig N m k) (j : Fin (m + 1)) :
    ((s.reverseVert ω j).card : ℤ) = k - ((s.vert j ∩ (ω.1 j).1).card : ℤ) +
      ((s.vert j \ (ω.1 j).1).card : ℤ) := by
  unfold reverseVert
  have hdisj : Disjoint ((ω.1 j).1 \ s.vert j) (s.vert j \ (ω.1 j).1) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_sdiff]
    tauto
  have hpart := Finset.card_sdiff_add_card_inter ((ω.1 j).1) (s.vert j)
  rw [Finset.card_union_of_disjoint hdisj]
  rw [(ω.1 j).2, Finset.inter_comm] at hpart
  omega

private theorem card_reverseVert_eq {s : CylinderEdgeSet (N + 1) m}
    {ω : CylinderSectorConfig (N + 1) m k} (hs : s.Paired ω) (hω : ω.IceRule)
    (j : Fin (m + 1)) : (s.reverseVert ω j).card = (s.reverseVert ω 0).card := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih => exact ((flux_reverse hs hω j).card_eq).symm.trans ih

/-- Reversing the selected paths gives a cylinder configuration in the sector
specified by the up-arrow count of the new bottom row. -/
def reverse {s : CylinderEdgeSet (N + 1) m} {ω : CylinderSectorConfig (N + 1) m k}
    (hs : s.Paired ω) (hω : ω.IceRule) :
    CylinderSectorConfig (N + 1) m (s.reverseVert ω 0).card :=
  (fun j => ⟨s.reverseVert ω j, card_reverseVert_eq hs hω j⟩, s.reverseHoriz ω)

theorem reverse_iceRule {s : CylinderEdgeSet (N + 1) m} {ω : CylinderSectorConfig (N + 1) m k}
    (hs : s.Paired ω) (hω : ω.IceRule) : (reverse hs hω).IceRule :=
  flux_reverse hs hω

/-- For a fixed choice of edges, the original vertical and horizontal arrows
are recovered by reversing the same edges again. -/
theorem reverseVert_reverse {s : CylinderEdgeSet (N + 1) m} {ω : CylinderSectorConfig (N + 1) m k}
    (hs : s.Paired ω) (hω : ω.IceRule) (j : Fin (m + 1)) :
    s.reverseVert (reverse hs hω) j = (ω.1 j).1 := by
  ext i
  rw [← decide_eq_decide, decide_mem_reverseVert]
  change reverseIf (decide (i ∈ s.vert j)) (decide (i ∈ s.reverseVert ω j)) = _
  rw [decide_mem_reverseVert, reverseIf_involutive]

theorem reverseHoriz_reverse {s : CylinderEdgeSet (N + 1) m} {ω : CylinderSectorConfig (N + 1) m k}
    (hs : s.Paired ω) (hω : ω.IceRule) (j : Fin m) (i : Fin (N + 1)) :
    s.reverseHoriz (reverse hs hω) j i = ω.2 j i := by
  exact reverseIf_involutive _ _

/-- Two configurations that agree after reversing the same edges agree
before the reversal. -/
theorem eq_of_reverse_fields_eq (s : CylinderEdgeSet N m) {ω ξ : CylinderSectorConfig N m k}
    (hv : s.reverseVert ω = s.reverseVert ξ) (hh : s.reverseHoriz ω = s.reverseHoriz ξ) : ω = ξ := by
  apply Prod.ext
  · funext j
    apply Subtype.ext
    ext i
    rw [← decide_eq_decide]
    have h := congrArg (fun g : Fin (m + 1) → Finset (Fin N) => decide (i ∈ g j)) hv
    simp only [decide_mem_reverseVert] at h
    exact (reverseIf_involutive _).injective h
  · funext j i
    exact (reverseIf_involutive _).injective (congrFun (congrFun hh j) i)

end CylinderEdgeSet

end SquareIce.Environment.Torus.SixVertexRowTrace
