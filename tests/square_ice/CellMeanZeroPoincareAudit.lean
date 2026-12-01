import SquareIce.Analysis.CellMeanZeroPoincare

set_option pp.fullNames true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.vertexInner_sub_mean_sq_le_directionalEnergy
#print axioms SquareIce.CellGrid.Rect.vertexInner_sub_mean_sq_le_directionalEnergy

#check @SquareIce.CellGrid.Rect.vertexInner_meanZero_le_squareEnergy
#print axioms SquareIce.CellGrid.Rect.vertexInner_meanZero_le_squareEnergy

namespace SquareIce.CellGrid.Rect

noncomputable section

private def meanAuditCell : Rect := ⟨1, 1, by decide, by decide⟩

example (v : Vertex meanAuditCell → ℝ) (hv : vertexMean meanAuditCell v = 0) :
    vertexInner meanAuditCell v v ≤ (meanAuditCell.m : ℝ) ^ 2 *
      ‖gradient meanAuditCell v‖ ^ 2 :=
  vertexInner_meanZero_le_squareEnergy meanAuditCell rfl v hv

end

end SquareIce.CellGrid.Rect

#check @SquareIce.CellGrid.Rect.nextOrLast
#print axioms SquareIce.CellGrid.Rect.nextOrLast

#check @SquareIce.CellGrid.Rect.square_edge_array_variance_le
#print axioms SquareIce.CellGrid.Rect.square_edge_array_variance_le
