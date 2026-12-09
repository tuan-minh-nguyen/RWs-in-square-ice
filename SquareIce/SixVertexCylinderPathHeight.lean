import SquareIce.SixVertexCylinderHeight
import SquareIce.SixVertexCylinderPaths

set_option warningAsError true

/-!
# Height differences for reversals of cylinder paths

For two upward paths, the corresponding single-path reversals have the same
up-arrow count. We compare their heights on the covering strip. The difference
is periodic and its bottom values distinguish the interval between the two
paths. This is the interval used in the reversal of Duminil-Copin, Karrila,
Manolescu and Oulamara, DOI 10.4171/JEMS/1436, Lemma 4.2.
-/

open Finset
open SquareIce.Environment.Torus.SixVertexBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace

noncomputable section

namespace CylinderEdgeSet

variable {N m k : ℕ} {ω : CylinderSectorConfig (N + 1) m k}
  {s : CylinderEdgeSet (N + 1) m}

private theorem east_reverse (hs : s.Paired ω) (hω : ω.IceRule)
    (i : ℤ) (j : Fin (m + 1)) : (reverse hs hω).east i j =
    if cylinderColumn (N + 1) i ∈ s.vert j then -ω.east i j else ω.east i j := by
  simp only [CylinderSectorConfig.east, reverse, reverseVert]
  by_cases h₁ : cylinderColumn (N + 1) i ∈ s.vert j <;>
    by_cases h₂ : cylinderColumn (N + 1) i ∈ (ω.1 j).1 <;> simp [h₁, h₂, toInt]

private theorem north_reverse (hs : s.Paired ω) (hω : ω.IceRule)
    (i : ℤ) (j : Fin m) : (reverse hs hω).north i j =
    if prv (cylinderColumn (N + 1) i) ∈ s.horiz j then -ω.north i j else ω.north i j := by
  simp only [CylinderSectorConfig.north, reverse, reverseHoriz_eq]
  split_ifs <;> cases ω.2 j (prv (cylinderColumn (N + 1) i)) <;> decide

/-- For the west-to-north and east-to-south pairing, the two faces on the
same side of a turn have equal heights after reversing paths. -/
theorem height_ne_eq_sw_of_leftTurn (hs : s.Paired ω) (hω : ω.IceRule)
    (i : ℤ) (j : Fin m)
    (hm : CylinderPort.mate (ω.2 j (prv (cylinderColumn (N + 1) i)))
      (ω.2 j (cylinderColumn (N + 1) i))
      (decide (cylinderColumn (N + 1) i ∈ (ω.1 j.castSucc).1))
      (decide (cylinderColumn (N + 1) i ∈ (ω.1 j.succ).1)) .west = .north) :
    (reverse hs hω).height (i + 1) j.succ = (reverse hs hω).height i j.castSucc := by
  let p := cylinderColumn (N + 1) i
  have hsel := hs j p .west
  rw [hm] at hsel
  have hsel' : p ∈ s.vert j.succ ↔ prv p ∈ s.horiz j := decide_eq_decide.mp hsel
  have hmate := CylinderPort.incoming_mate ((inDegree_eq_two_iff ..).2 (hω j p)) .west
  rw [hm] at hmate
  have ha : decide (p ∈ (ω.1 j.succ).1) = ω.2 j (prv p) := by
    change (!decide (p ∈ (ω.1 j.succ).1)) = !ω.2 j (prv p) at hmate
    simpa only [Bool.not_not] using congrArg Bool.not hmate
  have hsum : (reverse hs hω).east i j.succ + (reverse hs hω).north i j = 0 := by
    rw [east_reverse, north_reverse]
    change (if p ∈ s.vert j.succ then -ω.east i j.succ else ω.east i j.succ) +
      (if prv p ∈ s.horiz j then -ω.north i j else ω.north i j) = 0
    have hzero : ω.east i j.succ + ω.north i j = 0 := by
      change 1 - 2 * toInt (decide (p ∈ (ω.1 j.succ).1)) + (2 * toInt (ω.2 j (prv p)) - 1) = 0
      rw [ha]
      ring
    simp only [hsel']
    split_ifs <;> linarith
  linarith [(reverse hs hω).height_east i j.succ,
    CylinderSectorConfig.height_north (reverse_iceRule hs hω) i j]

/-- For the west-to-south and east-to-north pairing, the other two faces
on opposite corners of the vertex have equal heights after reversal. -/
theorem height_nw_eq_se_of_rightTurn (hs : s.Paired ω) (hω : ω.IceRule)
    (i : ℤ) (j : Fin m)
    (hm : CylinderPort.mate (ω.2 j (prv (cylinderColumn (N + 1) i)))
      (ω.2 j (cylinderColumn (N + 1) i))
      (decide (cylinderColumn (N + 1) i ∈ (ω.1 j.castSucc).1))
      (decide (cylinderColumn (N + 1) i ∈ (ω.1 j.succ).1)) .west = .south) :
    (reverse hs hω).height i j.succ = (reverse hs hω).height (i + 1) j.castSucc := by
  let p := cylinderColumn (N + 1) i
  have hsel := hs j p .west
  rw [hm] at hsel
  have hsel' : p ∈ s.vert j.castSucc ↔ prv p ∈ s.horiz j := decide_eq_decide.mp hsel
  have hmate := CylinderPort.incoming_mate ((inDegree_eq_two_iff ..).2 (hω j p)) .west
  rw [hm] at hmate
  have ha : decide (p ∈ (ω.1 j.castSucc).1) = !ω.2 j (prv p) := hmate
  have hdiff : (reverse hs hω).east i j.castSucc = (reverse hs hω).north i j := by
    rw [east_reverse, north_reverse]
    change (if p ∈ s.vert j.castSucc then -ω.east i j.castSucc else ω.east i j.castSucc) =
      (if prv p ∈ s.horiz j then -ω.north i j else ω.north i j)
    have he : ω.east i j.castSucc = ω.north i j := by
      change 1 - 2 * toInt (decide (p ∈ (ω.1 j.castSucc).1)) = 2 * toInt (ω.2 j (prv p)) - 1
      rw [ha]
      cases ω.2 j (prv p) <;> norm_num [toInt]
    simp only [hsel', he]
  linarith [(reverse hs hω).height_east i j.castSucc,
    CylinderSectorConfig.height_north (reverse_iceRule hs hω) i j]

end CylinderEdgeSet

namespace CylinderHalfEdge

variable {N m k : ℕ} {ω : CylinderSectorConfig (N + 1) (m + 1) k}

/-- The cylinder obtained by reversing one bottom-to-top path. -/
def reverseUpwardPath (hω : ω.IceRule) (a : upwardPaths hω) :=
  CylinderEdgeSet.reverse (pathEdges_paired hω (startHalfEdge_isStart ω (.inl a.val))) hω

theorem reverseUpwardPath_iceRule (hω : ω.IceRule) (a : upwardPaths hω) :
    (reverseUpwardPath hω a).IceRule := CylinderEdgeSet.reverse_iceRule _ _

/-- The difference of the heights after the two single-path reversals. -/
def pathHeightDifference (hω : ω.IceRule) (a b : upwardPaths hω)
    (i : ℤ) (j : Fin (m + 2)) : ℤ :=
  (reverseUpwardPath hω b).height i j - (reverseUpwardPath hω a).height i j

/-- The difference descends to the cylinder even in a sector with nonzero tilt. -/
theorem pathHeightDifference_periodic (hω : ω.IceRule) (a b : upwardPaths hω) :
    Function.Periodic (pathHeightDifference hω a b) (N + 1 : ℕ) := by
  intro i
  funext j
  have ha := (reverseUpwardPath hω a).height_period i j
  have hb := (reverseUpwardPath hω b).height_period i j
  simp only [card_reverseVert_zero_of_upward hω a.val a.property] at ha
  simp only [card_reverseVert_zero_of_upward hω b.val b.property] at hb
  change pathHeightDifference hω a b (i + (↑(N + 1) : ℤ)) j = pathHeightDifference hω a b i j
  unfold pathHeightDifference
  linarith

private theorem cylinderColumn_natCast (i : Fin (N + 1)) : cylinderColumn (N + 1) i.val = i := by
  change (↑(i.val : ℤ) : ZMod (N + 1)) = i
  rw [Int.cast_natCast]
  exact Fin.cast_val_eq_self i

private theorem east_reverseUpwardPath_zero (hω : ω.IceRule) (a : upwardPaths hω)
    (i : Fin (N + 1)) :
    (reverseUpwardPath hω a).east i.val 0 = ω.east i.val 0 + if i = a.val.val then 2 else 0 := by
  have hs := pathEdges_vert_zero_of_upward hω a.val a.property
  simp only [CylinderSectorConfig.east, cylinderColumn_natCast]
  change 1 - 2 * toInt (decide (i ∈ (pathEdges hω
    (startHalfEdge_isStart ω (.inl a.val))).reverseVert ω 0)) = _
  rw [CylinderEdgeSet.reverseVert, hs]
  by_cases hi : i = a.val.val
  · subst i
    simp [toInt, a.val.property]
  · by_cases hm : i ∈ (ω.1 0).1 <;> simp [toInt, hi, hm]

/-- At the bottom of the cylinder, the height difference is `-2` inside the
interval between the entry edges and `0` outside. -/
theorem pathHeightDifference_bottom (hω : ω.IceRule) (a b : upwardPaths hω)
    (hab : a.val.val < b.val.val) (i : Fin (N + 1)) :
    pathHeightDifference hω a b i.val 0 = if a.val.val < i ∧ i ≤ b.val.val then -2 else 0 := by
  induction i using Fin.induction with
  | zero => simp [pathHeightDifference]
  | succ i ih =>
      have ha := (reverseUpwardPath hω a).height_east (i.castSucc.val : ℤ) (0 : Fin (m + 2))
      have hb := (reverseUpwardPath hω b).height_east (i.castSucc.val : ℤ) (0 : Fin (m + 2))
      rw [east_reverseUpwardPath_zero hω a] at ha
      rw [east_reverseUpwardPath_zero hω b] at hb
      have he : (i.castSucc.val : ℤ) + 1 = (i.succ.val : ℤ) := by simp
      rw [he] at ha hb
      have hinc : pathHeightDifference hω a b i.succ.val 0 -
          pathHeightDifference hω a b i.castSucc.val 0 =
        (if i.castSucc = b.val.val then 2 else 0) - (if i.castSucc = a.val.val then 2 else 0) := by
        unfold pathHeightDifference
        linarith
      rw [ih] at hinc
      simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hinc ⊢
      have hab' : a.val.val.val < b.val.val.val := hab
      split_ifs at hinc ⊢ <;> omega

end CylinderHalfEdge

end

end SquareIce.Environment.Torus.SixVertexRowTrace
