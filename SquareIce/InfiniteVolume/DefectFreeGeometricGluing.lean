import SquareIce.InfiniteVolume.FluxGluingResidual

/-!
# Defect-free geometric gluing of the rectangular stream residuals

This module finishes the geometric comparison between the boundary-weighted
local stream coordinates and the literal full-lattice stream operator.  All
coordinates are the original `Rect` coordinates; the only new arithmetic is
the successor/predecessor description of a coordinate modulo its tile size.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance defectFreeNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance defectFreeNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

/-- Moving to the next point inside a tile increments its local coordinate. -/
lemma localCoordinate_add_one_of_lt {N : ℕ} [NeZero N] (θ : ZMod N) (x : ℤ)
    (h : localCoordinate θ x + 1 < N) :
    localCoordinate θ (x + 1) = localCoordinate θ x + 1 := by
  unfold localCoordinate
  rw [Int.cast_add, Int.cast_one]
  have he : ((x : ZMod N) + 1 - θ) = ((x : ZMod N) - θ) + 1 := by abel
  rw [he]
  have hv : (1 : ZMod N).val = 1 := by
    apply ZMod.val_one''
    omega
  rw [ZMod.val_add_of_lt]
  · rw [hv]
  · rw [hv]
    exact h

/-- Moving to the next point from the last face of a tile starts a new tile. -/
lemma localCoordinate_add_one_of_last {N : ℕ} [NeZero N] (θ : ZMod N) (x : ℤ)
    (h : localCoordinate θ x + 1 = N) :
    localCoordinate θ (x + 1) = 0 := by
  by_cases hN : N = 1
  · have hl := localCoordinate_lt θ (x + 1)
    omega
  · unfold localCoordinate
    rw [Int.cast_add, Int.cast_one]
    have he : ((x : ZMod N) + 1 - θ) = ((x : ZMod N) - θ) + 1 := by abel
    rw [he]
    have hv : (1 : ZMod N).val = 1 := ZMod.val_one'' hN
    rw [ZMod.val_add_of_le]
    · rw [hv]
      change localCoordinate θ x + 1 - N = 0
      omega
    · rw [hv]
      change N ≤ localCoordinate θ x + 1
      omega

/-- The predecessor coordinate away from a tile boundary. -/
lemma localCoordinate_sub_one_of_ne_zero {N : ℕ} [NeZero N] (θ : ZMod N) (x : ℤ)
    (h : localCoordinate θ x ≠ 0) :
    localCoordinate θ (x - 1) = localCoordinate θ x - 1 := by
  have hN : N ≠ 1 := by
    intro hN
    have hl := localCoordinate_lt θ x
    omega
  unfold localCoordinate
  rw [Int.cast_sub, Int.cast_one]
  have he : ((x : ZMod N) - 1 - θ) = ((x : ZMod N) - θ) - 1 := by abel
  rw [he]
  have hv : (1 : ZMod N).val = 1 := ZMod.val_one'' hN
  rw [ZMod.val_sub]
  · rw [hv]
  · rw [hv]
    change 1 ≤ localCoordinate θ x
    omega

/-- The predecessor of a tile boundary is the last face of the previous tile. -/
lemma localCoordinate_sub_one_of_zero {N : ℕ} [NeZero N] (θ : ZMod N) (x : ℤ)
    (h : localCoordinate θ x = 0) :
    localCoordinate θ (x - 1) = N - 1 := by
  by_cases hN : N = 1
  · have hl := localCoordinate_lt θ (x - 1)
    omega
  · unfold localCoordinate at h ⊢
    rw [Int.cast_sub, Int.cast_one]
    rw [ZMod.val_eq_zero] at h
    have he : ((x : ZMod N) - 1 - θ) = (((x : ZMod N) - θ) - 1) := by abel
    rw [he, h]
    simp only [zero_sub]
    have hv : (1 : ZMod N).val = 1 := ZMod.val_one'' hN
    have h1 : (1 : ZMod N) ≠ 0 := by
      intro h1
      have hv0 := congrArg ZMod.val h1
      rw [hv] at hv0
      simp at hv0
    rw [ZMod.neg_val, if_neg h1, hv]

/-- Reconstruction of a global point from its tile anchor and face coordinate. -/
lemma cellAnchor_add_localFaceCoordinate (U : Rect) (θ : GridOffset U) (x : Lattice) :
    cellAnchor U θ x +
      (((localFaceCoordinate θ.1 x.1).val : ℤ),
        ((localFaceCoordinate θ.2 x.2).val : ℤ)) = x := by
  exact cellAnchor_add_gridVertex U θ x

/-- The local face data at the local coordinates of `x` is exactly `H x`. -/
lemma cellFaceData_localFaceCoordinate (U : Rect) (θ : GridOffset U) (x : Lattice)
    (H : Lattice → ℝ) :
    cellFaceData U θ x H
      (localFaceCoordinate θ.1 x.1, localFaceCoordinate θ.2 x.2) = H x := by
  unfold cellFaceData
  rw [cellAnchor_add_localFaceCoordinate]

/-- Moving one step in the first coordinate does not change the tile anchor
before the right boundary of the tile. -/
lemma cellAnchor_add_step_zero_of_lt (U : Rect) (θ : GridOffset U) (x : Lattice)
    (h : localCoordinate θ.1 x.1 + 1 < U.m) :
    cellAnchor U θ (x + step 0) = cellAnchor U θ x := by
  apply Prod.ext
  · change (x.1 + 1) - (localCoordinate θ.1 (x.1 + 1) : ℤ) =
      x.1 - (localCoordinate θ.1 x.1 : ℤ)
    rw [localCoordinate_add_one_of_lt θ.1 x.1 h]
    push_cast
    ring
  · simp [cellAnchor, step]

/-- Moving one step in the second coordinate does not change the tile anchor
before the upper boundary of the tile. -/
lemma cellAnchor_add_step_one_of_lt (U : Rect) (θ : GridOffset U) (x : Lattice)
    (h : localCoordinate θ.2 x.2 + 1 < U.n) :
    cellAnchor U θ (x + step 1) = cellAnchor U θ x := by
  apply Prod.ext
  · simp [cellAnchor, step]
  · change (x.2 + 1) - (localCoordinate θ.2 (x.2 + 1) : ℤ) =
      x.2 - (localCoordinate θ.2 x.2 : ℤ)
    rw [localCoordinate_add_one_of_lt θ.2 x.2 h]
    push_cast
    ring

/-- Equal anchors give literally equal cell data. -/
lemma cellFaceData_of_anchor_eq (U : Rect) (θ : GridOffset U) (x y : Lattice)
    (H : Lattice → ℝ) (h : cellAnchor U θ x = cellAnchor U θ y) :
    cellFaceData U θ x H = cellFaceData U θ y H := by
  funext f
  simp only [cellFaceData, h]

/-- Equal anchors also give equal minimizing cell gradients. -/
lemma cellGradientData_of_anchor_eq (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x y : Lattice)
    (h : cellAnchor U θ x = cellAnchor U θ y) :
    cellGradientData U ν hν P H θ x = cellGradientData U ν hν P H θ y := by
  unfold cellGradientData
  rw [cellFaceData_of_anchor_eq U θ x y H h]


/-- The next vertical bond inside a tile is the right edge of the current face. -/
lemma gridVEdge_add_step_zero_of_lt (U : Rect) (θ : GridOffset U) (x : Lattice)
    (h : localCoordinate θ.1 x.1 + 1 < U.m) :
    gridVEdge U θ (x + step 0) =
      ((localFaceCoordinate θ.1 x.1).succ, localFaceCoordinate θ.2 x.2) := by
  apply Prod.ext
  · apply Fin.ext
    exact localCoordinate_add_one_of_lt θ.1 x.1 h
  · apply Fin.ext
    simp [gridVEdge, localFaceCoordinate, step]

/-- After the last vertical bond of a tile, the next bond is the left edge of
the next tile. -/
lemma gridVEdge_add_step_zero_of_last (U : Rect) (θ : GridOffset U) (x : Lattice)
    (h : localCoordinate θ.1 x.1 + 1 = U.m) :
    gridVEdge U θ (x + step 0) =
      (⟨0, Nat.zero_lt_succ _⟩, localFaceCoordinate θ.2 x.2) := by
  apply Prod.ext
  · apply Fin.ext
    exact localCoordinate_add_one_of_last θ.1 x.1 h
  · apply Fin.ext
    simp [gridVEdge, localFaceCoordinate, step]

/-- The next horizontal bond inside a tile is the upper edge of the current face. -/
lemma gridHEdge_add_step_one_of_lt (U : Rect) (θ : GridOffset U) (x : Lattice)
    (h : localCoordinate θ.2 x.2 + 1 < U.n) :
    gridHEdge U θ (x + step 1) =
      (localFaceCoordinate θ.1 x.1, (localFaceCoordinate θ.2 x.2).succ) := by
  apply Prod.ext
  · apply Fin.ext
    simp [gridHEdge, localFaceCoordinate, step]
  · apply Fin.ext
    exact localCoordinate_add_one_of_lt θ.2 x.2 h

/-- After the last horizontal bond of a tile, the next bond is the lower edge
of the next tile. -/
lemma gridHEdge_add_step_one_of_last (U : Rect) (θ : GridOffset U) (x : Lattice)
    (h : localCoordinate θ.2 x.2 + 1 = U.n) :
    gridHEdge U θ (x + step 1) =
      (localFaceCoordinate θ.1 x.1, ⟨0, Nat.zero_lt_succ _⟩) := by
  apply Prod.ext
  · apply Fin.ext
    simp [gridHEdge, localFaceCoordinate, step]
  · apply Fin.ext
    exact localCoordinate_add_one_of_last θ.2 x.2 h



/-- The lower predecessor belongs to the same tile away from a horizontal seam. -/
lemma cellAnchor_sub_step_one_of_ne_zero (U : Rect) (θ : GridOffset U) (x : Lattice)
    (h : localCoordinate θ.2 x.2 ≠ 0) :
    cellAnchor U θ (x - step 1) = cellAnchor U θ x := by
  apply Prod.ext
  · simp [cellAnchor, step]
  · change (x.2 - 1) - (localCoordinate θ.2 (x.2 - 1) : ℤ) =
      x.2 - (localCoordinate θ.2 x.2 : ℤ)
    rw [localCoordinate_sub_one_of_ne_zero θ.2 x.2 h]
    have hc : 1 ≤ localCoordinate θ.2 x.2 := Nat.one_le_iff_ne_zero.mpr h
    rw [Nat.cast_sub hc]
    push_cast
    ring

/-- The left predecessor belongs to the same tile away from a vertical seam. -/
lemma cellAnchor_sub_step_zero_of_ne_zero (U : Rect) (θ : GridOffset U) (x : Lattice)
    (h : localCoordinate θ.1 x.1 ≠ 0) :
    cellAnchor U θ (x - step 0) = cellAnchor U θ x := by
  apply Prod.ext
  · change (x.1 - 1) - (localCoordinate θ.1 (x.1 - 1) : ℤ) =
      x.1 - (localCoordinate θ.1 x.1 : ℤ)
    rw [localCoordinate_sub_one_of_ne_zero θ.1 x.1 h]
    have hc : 1 ≤ localCoordinate θ.1 x.1 := Nat.one_le_iff_ne_zero.mpr h
    rw [Nat.cast_sub hc]
    push_cast
    ring
  · simp [cellAnchor, step]

/-- The full-lattice vertical face mean is the literal `Rect.faceB` of the
owning cell.  At a right seam the two adjacent cells have the same vertical
boundary datum, so their common value is the right edge of the owning cell. -/
theorem fullFaceB_tiledGradientData (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    fullFaceB (fun j y => tiledGradientData U ν hν P H j θ y) x =
      Rect.faceB U (cellGradientData U ν hν P H θ x)
        (localFaceCoordinate θ.1 x.1, localFaceCoordinate θ.2 x.2) := by
  unfold fullFaceB Rect.faceB
  dsimp only
  rw [tiledGradientData_vertical_current U ν hν P H θ x,
    tiledGradientData_vertical_current U ν hν P H θ (x + step 0)]
  have he : gridVEdge U θ x =
      ((localFaceCoordinate θ.1 x.1).castSucc, localFaceCoordinate θ.2 x.2) := by
    apply Prod.ext <;> apply Fin.ext <;> rfl
  rw [he]
  by_cases hi : localCoordinate θ.1 x.1 + 1 < U.m
  · rw [cellGradientData_of_anchor_eq U ν hν P H θ (x + step 0) x
      (cellAnchor_add_step_zero_of_lt U θ x hi),
      gridVEdge_add_step_zero_of_lt U θ x hi]
  · have hilast : localCoordinate θ.1 x.1 + 1 = U.m := by
      have hlt := localCoordinate_lt θ.1 x.1
      omega
    rw [gridVEdge_add_step_zero_of_last U θ x hilast]
    have hright := localGradient_vertical_boundary U ν hν (cellFaceData U θ x H) P
      ((localFaceCoordinate θ.1 x.1).succ, localFaceCoordinate θ.2 x.2)
      (Or.inr hilast)
    have hleft := localGradient_vertical_boundary U ν hν
      (cellFaceData U θ (x + step 0) H) P
      (⟨0, Nat.zero_lt_succ _⟩, localFaceCoordinate θ.2 x.2) (Or.inl rfl)
    unfold cellGradientData
    rw [hright, hleft]

/-- The full-lattice horizontal face mean is the literal `Rect.faceA` of the
owning cell, including the common horizontal datum on an upper seam. -/
theorem fullFaceA_tiledGradientData (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    fullFaceA (fun j y => tiledGradientData U ν hν P H j θ y) x =
      Rect.faceA U (cellGradientData U ν hν P H θ x)
        (localFaceCoordinate θ.1 x.1, localFaceCoordinate θ.2 x.2) := by
  unfold fullFaceA Rect.faceA
  dsimp only
  rw [tiledGradientData_horizontal_current U ν hν P H θ x,
    tiledGradientData_horizontal_current U ν hν P H θ (x + step 1)]
  have he : gridHEdge U θ x =
      (localFaceCoordinate θ.1 x.1, (localFaceCoordinate θ.2 x.2).castSucc) := by
    apply Prod.ext <;> apply Fin.ext <;> rfl
  rw [he]
  by_cases hi : localCoordinate θ.2 x.2 + 1 < U.n
  · rw [cellGradientData_of_anchor_eq U ν hν P H θ (x + step 1) x
      (cellAnchor_add_step_one_of_lt U θ x hi),
      gridHEdge_add_step_one_of_lt U θ x hi]
  · have hilast : localCoordinate θ.2 x.2 + 1 = U.n := by
      have hlt := localCoordinate_lt θ.2 x.2
      omega
    rw [gridHEdge_add_step_one_of_last U θ x hilast]
    have htop := localGradient_horizontal_boundary U ν hν (cellFaceData U θ x H) P
      (localFaceCoordinate θ.1 x.1, (localFaceCoordinate θ.2 x.2).succ)
      (Or.inr hilast)
    have hbottom := localGradient_horizontal_boundary U ν hν
      (cellFaceData U θ (x + step 1) H) P
      (localFaceCoordinate θ.1 x.1, ⟨0, Nat.zero_lt_succ _⟩) (Or.inl rfl)
    unfold cellGradientData
    rw [htop, hbottom]


/-- Horizontal geometric gluing is exact: the full-lattice stream expression
is the boundary-weighted sum of the local stream coordinates. -/
theorem fullStreamData_zero_eq_tiledLocalStreamData (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    fullStreamData H (fun j y => tiledGradientData U ν hν P H j θ y) 0 x =
      tiledLocalStreamData U ν hν P H 0 θ x := by
  unfold fullStreamData
  dsimp only
  change _ = gluedCellHorizontalData U (cellStreamGradientData U ν hν P H) θ x
  rw [fullFaceB_tiledGradientData U ν hν P H θ x,
    fullFaceB_tiledGradientData U ν hν P H θ (x - step 1)]
  by_cases hb : localCoordinate θ.2 x.2 = 0
  · rw [gluedCellHorizontalData_stream_of_boundary U ν hν P H θ x hb]
    have hf0 :
        (localFaceCoordinate θ.1 x.1, localFaceCoordinate θ.2 x.2) =
          ((gridHEdge U θ x).1, ⟨0, U.hn⟩) := by
      apply Prod.ext
      · rfl
      · apply Fin.ext
        exact hb
    have hf1 :
        (localFaceCoordinate θ.1 (x - step 1).1,
          localFaceCoordinate θ.2 (x - step 1).2) =
          ((gridHEdge U θ x).1,
            ⟨U.n - 1, Nat.sub_lt U.hn Nat.zero_lt_one⟩) := by
      apply Prod.ext
      · apply Fin.ext
        simp [gridHEdge, localFaceCoordinate, step]
      · apply Fin.ext
        exact localCoordinate_sub_one_of_zero θ.2 x.2 hb
    rw [← cellFaceData_localFaceCoordinate U θ x H,
      ← cellFaceData_localFaceCoordinate U θ (x - step 1) H, hf0, hf1]
  · have ha := cellAnchor_sub_step_one_of_ne_zero U θ x hb
    rw [cellGradientData_of_anchor_eq U ν hν P H θ (x - step 1) x ha]
    rw [gluedCellHorizontalData_stream_of_nonboundary U ν hν P H θ x hb]
    have hf0 :
        (localFaceCoordinate θ.1 x.1, localFaceCoordinate θ.2 x.2) =
          ((gridHEdge U θ x).1,
            ⟨localCoordinate θ.2 x.2, localCoordinate_lt θ.2 x.2⟩) := by
      apply Prod.ext <;> apply Fin.ext <;> rfl
    have hf1 :
        (localFaceCoordinate θ.1 (x - step 1).1,
          localFaceCoordinate θ.2 (x - step 1).2) =
          ((gridHEdge U θ x).1,
            ⟨localCoordinate θ.2 x.2 - 1,
              (Nat.sub_le _ _).trans_lt (localCoordinate_lt θ.2 x.2)⟩) := by
      apply Prod.ext
      · apply Fin.ext
        simp [gridHEdge, localFaceCoordinate, step]
      · apply Fin.ext
        exact localCoordinate_sub_one_of_ne_zero θ.2 x.2 hb
    rw [← cellFaceData_localFaceCoordinate U θ x H,
      ← cellFaceData_localFaceCoordinate U θ (x - step 1) H,
      cellFaceData_of_anchor_eq U θ (x - step 1) x H ha, hf0, hf1]


/-- Vertical geometric gluing is exact, with the global positive sign matching
the two local vertical incident-face contributions. -/
theorem fullStreamData_one_eq_tiledLocalStreamData (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    fullStreamData H (fun j y => tiledGradientData U ν hν P H j θ y) 1 x =
      tiledLocalStreamData U ν hν P H 1 θ x := by
  unfold fullStreamData
  dsimp only
  change _ = gluedCellVerticalData U (cellStreamGradientData U ν hν P H) θ x
  rw [fullFaceA_tiledGradientData U ν hν P H θ x,
    fullFaceA_tiledGradientData U ν hν P H θ (x - step 0)]
  by_cases hb : localCoordinate θ.1 x.1 = 0
  · rw [gluedCellVerticalData_stream_of_boundary U ν hν P H θ x hb]
    have hf0 :
        (localFaceCoordinate θ.1 x.1, localFaceCoordinate θ.2 x.2) =
          (⟨0, U.hm⟩, (gridVEdge U θ x).2) := by
      apply Prod.ext
      · apply Fin.ext
        exact hb
      · rfl
    have hf1 :
        (localFaceCoordinate θ.1 (x - step 0).1,
          localFaceCoordinate θ.2 (x - step 0).2) =
          (⟨U.m - 1, Nat.sub_lt U.hm Nat.zero_lt_one⟩,
            (gridVEdge U θ x).2) := by
      apply Prod.ext
      · apply Fin.ext
        exact localCoordinate_sub_one_of_zero θ.1 x.1 hb
      · apply Fin.ext
        simp [gridVEdge, localFaceCoordinate, step]
    rw [← cellFaceData_localFaceCoordinate U θ x H,
      ← cellFaceData_localFaceCoordinate U θ (x - step 0) H, hf0, hf1]
  · have ha := cellAnchor_sub_step_zero_of_ne_zero U θ x hb
    rw [cellGradientData_of_anchor_eq U ν hν P H θ (x - step 0) x ha]
    rw [gluedCellVerticalData_stream_of_nonboundary U ν hν P H θ x hb]
    have hf0 :
        (localFaceCoordinate θ.1 x.1, localFaceCoordinate θ.2 x.2) =
          (⟨localCoordinate θ.1 x.1, localCoordinate_lt θ.1 x.1⟩,
            (gridVEdge U θ x).2) := by
      apply Prod.ext <;> apply Fin.ext <;> rfl
    have hf1 :
        (localFaceCoordinate θ.1 (x - step 0).1,
          localFaceCoordinate θ.2 (x - step 0).2) =
          (⟨localCoordinate θ.1 x.1 - 1,
              (Nat.sub_le _ _).trans_lt (localCoordinate_lt θ.1 x.1)⟩,
            (gridVEdge U θ x).2) := by
      apply Prod.ext
      · apply Fin.ext
        exact localCoordinate_sub_one_of_ne_zero θ.1 x.1 hb
      · apply Fin.ext
        simp [gridVEdge, localFaceCoordinate, step]
    rw [← cellFaceData_localFaceCoordinate U θ x H,
      ← cellFaceData_localFaceCoordinate U θ (x - step 0) H,
      cellFaceData_of_anchor_eq U θ (x - step 0) x H ha, hf0, hf1]

/-- The tiled local stream data is literally the full stream operator on the
tiled minimizing gradient, for both axes and every offset and lattice bond. -/
theorem tiledLocalStreamData_eq_fullStreamData (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (i : Axis) (θ : GridOffset U) (x : Lattice) :
    tiledLocalStreamData U ν hν P H i θ x =
      fullStreamData H (fun j y => tiledGradientData U ν hν P H j θ y) i x := by
  fin_cases i
  · exact (fullStreamData_zero_eq_tiledLocalStreamData U ν hν P H θ x).symm
  · exact (fullStreamData_one_eq_tiledLocalStreamData U ν hν P H θ x).symm

/-- The geometric edge defect vanishes identically. -/
theorem fullStreamResidualDefect_eq_zero (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (i : Axis) (θ : GridOffset U) (x : Lattice) :
    fullStreamResidualDefect U ν hν P H i θ x = 0 := by
  unfold fullStreamResidualDefect
  rw [← tiledLocalStreamData_eq_fullStreamData U ν hν P H i θ x]
  exact sub_self _


/-- Exact defect-free physical residual equation for the actual tiled cell
minimizers.  No energy, tail, or divergence assertion is involved. -/
theorem tiled_fullStream_residual (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (i : Axis) (θ : GridOffset U) (x : Lattice) :
    ν * tiledGradientData U ν hν P H i θ x +
        fullStreamData H (fun j y => tiledGradientData U ν hν P H j θ y) i x -
        tiledFluxData U ν hν P i H θ x =
      ν * tiledGradientSubResidualData U ν hν P H i θ x := by
  have h := tiled_fullStream_residual_with_defect U ν hν P H i θ x
  rw [fullStreamResidualDefect_eq_zero U ν hν P H i θ x, add_zero] at h
  exact h

/-- The same exact equation in the paper's `ν⁻¹` normalization. -/
theorem tiled_residual_z (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (i : Axis) (θ : GridOffset U) (x : Lattice) :
    ν⁻¹ * (ν * tiledGradientData U ν hν P H i θ x +
        fullStreamData H (fun j y => tiledGradientData U ν hν P H j θ y) i x -
        tiledFluxData U ν hν P i H θ x) =
      tiledGradientSubResidualData U ν hν P H i θ x := by
  have h := tiled_residual_z_with_defect U ν hν P H i θ x
  rw [fullStreamResidualDefect_eq_zero U ν hν P H i θ x, mul_zero, add_zero] at h
  exact h

#print axioms localCoordinate_add_one_of_lt
#print axioms localCoordinate_add_one_of_last
#print axioms localCoordinate_sub_one_of_ne_zero
#print axioms localCoordinate_sub_one_of_zero
#print axioms fullFaceA_tiledGradientData
#print axioms fullFaceB_tiledGradientData
#print axioms fullStreamData_zero_eq_tiledLocalStreamData
#print axioms fullStreamData_one_eq_tiledLocalStreamData
#print axioms tiledLocalStreamData_eq_fullStreamData
#print axioms fullStreamResidualDefect_eq_zero
#print axioms tiled_fullStream_residual
#print axioms tiled_residual_z

end
end SquareIce.InfiniteVolume.StationaryCellTrial
