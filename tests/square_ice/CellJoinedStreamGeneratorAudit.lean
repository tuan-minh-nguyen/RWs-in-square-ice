import SquareIce.Analysis.CellJoinedStreamGenerator

set_option pp.fullNames true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.joinedPlaquetteRate
#print axioms SquareIce.CellGrid.Rect.joinedPlaquetteRate

#check @SquareIce.CellGrid.Rect.joinedStreamRate
#print axioms SquareIce.CellGrid.Rect.joinedStreamRate

#check @SquareIce.CellGrid.Rect.joinedStreamRate_skew
#print axioms SquareIce.CellGrid.Rect.joinedStreamRate_skew

#check @SquareIce.CellGrid.Rect.joinedStreamRate_row
#print axioms SquareIce.CellGrid.Rect.joinedStreamRate_row

#check @SquareIce.CellGrid.Rect.joinedStreamRate_col
#print axioms SquareIce.CellGrid.Rect.joinedStreamRate_col

#check @SquareIce.CellGrid.Rect.joinedStreamGenerator
#print axioms SquareIce.CellGrid.Rect.joinedStreamGenerator

#check @SquareIce.CellGrid.Rect.joinedStreamGenerator_row
#print axioms SquareIce.CellGrid.Rect.joinedStreamGenerator_row

#check @SquareIce.CellGrid.Rect.joinedStreamGenerator_col
#print axioms SquareIce.CellGrid.Rect.joinedStreamGenerator_col

#check @SquareIce.CellGrid.Rect.joinedStreamGenerator_offDiag_nonneg_of_bound
#print axioms SquareIce.CellGrid.Rect.joinedStreamGenerator_offDiag_nonneg_of_bound

#check @SquareIce.CellGrid.Rect.weightedHalfPowerSum_joinedStream_eq_two_bondHalfPowerSum
#print axioms SquareIce.CellGrid.Rect.weightedHalfPowerSum_joinedStream_eq_two_bondHalfPowerSum

#check @SquareIce.CellGrid.Rect.joinedStreamRate_pairing
#print axioms SquareIce.CellGrid.Rect.joinedStreamRate_pairing

#check @SquareIce.CellGrid.Rect.joinedGenerator_pairing_eq
#print axioms SquareIce.CellGrid.Rect.joinedGenerator_pairing_eq

#check @SquareIce.CellGrid.Rect.joinedStreamGenerator_pairing_eq
#print axioms SquareIce.CellGrid.Rect.joinedStreamGenerator_pairing_eq

#check @SquareIce.CellGrid.Rect.cellEdgeCirculation
#print axioms SquareIce.CellGrid.Rect.cellEdgeCirculation

#check @SquareIce.CellGrid.Rect.joinedBondSkew
#print axioms SquareIce.CellGrid.Rect.joinedBondSkew

#check @SquareIce.CellGrid.Rect.joinedStreamRate_eq_sum_edgeCirculation
#print axioms SquareIce.CellGrid.Rect.joinedStreamRate_eq_sum_edgeCirculation

#check @SquareIce.CellGrid.Rect.cellEdgeCirculation_horizontal
#print axioms SquareIce.CellGrid.Rect.cellEdgeCirculation_horizontal

#check @SquareIce.CellGrid.Rect.cellEdgeCirculation_vertical
#print axioms SquareIce.CellGrid.Rect.cellEdgeCirculation_vertical

#check @SquareIce.CellGrid.Rect.joinedBondSkew_zero_of_boundary
#print axioms SquareIce.CellGrid.Rect.joinedBondSkew_zero_of_boundary

#check @SquareIce.CellGrid.Rect.cellEdgeCirculation_abs_le_of_adjacent_faces
#print axioms SquareIce.CellGrid.Rect.cellEdgeCirculation_abs_le_of_adjacent_faces

#check @SquareIce.CellGrid.Rect.joinedStreamRate_abs_le_of_adjacent_faces
#print axioms SquareIce.CellGrid.Rect.joinedStreamRate_abs_le_of_adjacent_faces

#check @SquareIce.CellGrid.Rect.joinedStreamGenerator_offDiag_nonneg_of_adjacent_faces
#print axioms SquareIce.CellGrid.Rect.joinedStreamGenerator_offDiag_nonneg_of_adjacent_faces


namespace SquareIce.CellGrid.Rect

noncomputable section

private def auditUnitCell : Rect := ⟨1, 1, by decide, by decide⟩
private def auditTwoCell : Rect := ⟨2, 2, by decide, by decide⟩

-- The rate bound requires no upper bound on the constant stream, even on
-- the smallest positive cell.
example (c : ℝ) (x y : JoinedVertex auditUnitCell) :
    |joinedStreamRate auditUnitCell (fun _ => c) x y| ≤
      joinedConductance auditUnitCell x y := by
  apply joinedStreamRate_abs_le_of_adjacent_faces
  intro z w _
  simp

-- A nonconstant stream on a cell with a genuine interior vertex.
example (x y : JoinedVertex auditTwoCell) :
    |joinedStreamRate auditTwoCell (fun z => (z.1.val : ℝ)) x y| ≤
      joinedConductance auditTwoCell x y := by
  apply joinedStreamRate_abs_le_of_adjacent_faces
  intro z w h
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · rw [h]
    norm_num
  · have hh : (w.1.val : ℝ) = (z.1.val : ℝ) + 1 := by exact_mod_cast h.symm
    rw [hh]
    ring_nf <;> norm_num

end

end SquareIce.CellGrid.Rect
