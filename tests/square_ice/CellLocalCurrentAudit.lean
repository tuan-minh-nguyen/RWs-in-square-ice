import SquareIce.Analysis.CellLocalCurrent

set_option pp.fullNames true
set_option pp.explicit true

#check @SquareIce.CellGrid.Rect.cellEdgeAverage
#print axioms SquareIce.CellGrid.Rect.cellEdgeAverage

#check @SquareIce.CellGrid.Rect.cellAverageMul
#print axioms SquareIce.CellGrid.Rect.cellAverageMul

#check @SquareIce.CellGrid.Rect.gradient_product_eq_cellAverageMul
#print axioms SquareIce.CellGrid.Rect.gradient_product_eq_cellAverageMul

#check @SquareIce.CellGrid.Rect.weightedPlaquetteCurrent
#print axioms SquareIce.CellGrid.Rect.weightedPlaquetteCurrent

#check @SquareIce.CellGrid.Rect.cellSkewCurrent
#print axioms SquareIce.CellGrid.Rect.cellSkewCurrent

#check @SquareIce.CellGrid.Rect.cellSkewCurrent_commutator
#print axioms SquareIce.CellGrid.Rect.cellSkewCurrent_commutator

#check @SquareIce.CellGrid.Rect.cellSkewCurrent_constant
#print axioms SquareIce.CellGrid.Rect.cellSkewCurrent_constant

#check @SquareIce.CellGrid.Rect.cellAverageMul_add
#print axioms SquareIce.CellGrid.Rect.cellAverageMul_add

#check @SquareIce.CellGrid.Rect.cellSkewCurrent_polarization
#print axioms SquareIce.CellGrid.Rect.cellSkewCurrent_polarization

#check @SquareIce.CellGrid.Rect.cellAverageMul_sub
#print axioms SquareIce.CellGrid.Rect.cellAverageMul_sub

#check @SquareIce.CellGrid.Rect.cellAverageMul_inner_swap
#print axioms SquareIce.CellGrid.Rect.cellAverageMul_inner_swap

#check @SquareIce.CellGrid.Rect.cellEnergyCurrent
#print axioms SquareIce.CellGrid.Rect.cellEnergyCurrent

#check @SquareIce.CellGrid.Rect.cellResidualCurrent
#print axioms SquareIce.CellGrid.Rect.cellResidualCurrent

#check @SquareIce.CellGrid.Rect.cellEnergyCurrent_weak
#print axioms SquareIce.CellGrid.Rect.cellEnergyCurrent_weak

#check @SquareIce.CellGrid.Rect.cellGradientResidual_weak
#print axioms SquareIce.CellGrid.Rect.cellGradientResidual_weak

#check @SquareIce.CellGrid.Rect.cellResidualCurrent_weak
#print axioms SquareIce.CellGrid.Rect.cellResidualCurrent_weak

#check @SquareIce.CellGrid.Rect.exists_centered_localCurrent_weak
#print axioms SquareIce.CellGrid.Rect.exists_centered_localCurrent_weak

#check @SquareIce.CellGrid.Rect.cellVertexIndicator
#print axioms SquareIce.CellGrid.Rect.cellVertexIndicator

#check @SquareIce.CellGrid.Rect.cellProductDensity
#print axioms SquareIce.CellGrid.Rect.cellProductDensity

#check @SquareIce.CellGrid.Rect.cellGradientAdjoint
#print axioms SquareIce.CellGrid.Rect.cellGradientAdjoint

#check @SquareIce.CellGrid.Rect.cellProductDensity_indicator
#print axioms SquareIce.CellGrid.Rect.cellProductDensity_indicator

#check @SquareIce.CellGrid.Rect.cellGradientAdjoint_indicator
#print axioms SquareIce.CellGrid.Rect.cellGradientAdjoint_indicator

#check @SquareIce.CellGrid.Rect.cellEnergyCurrent_pointwise
#print axioms SquareIce.CellGrid.Rect.cellEnergyCurrent_pointwise

#check @SquareIce.CellGrid.Rect.cellResidualCurrent_pointwise
#print axioms SquareIce.CellGrid.Rect.cellResidualCurrent_pointwise

#check @SquareIce.CellGrid.Rect.exists_centered_localCurrent_pointwise
#print axioms SquareIce.CellGrid.Rect.exists_centered_localCurrent_pointwise

namespace SquareIce.CellGrid.Rect

open scoped InnerProductSpace

noncomputable section

private def currentAuditCell : Rect := ⟨1, 1, by decide, by decide⟩

-- Arbitrary boundary tests and arbitrary fields on a nonempty unit cell.
example (g : Face currentAuditCell → ℝ) (A : EdgeField currentAuditCell)
    (η : Vertex currentAuditCell → ℝ) :
    inner ℝ (cellAverageMul currentAuditCell η A)
        (streamOperator currentAuditCell g A) =
      inner ℝ (gradient currentAuditCell η) (cellSkewCurrent currentAuditCell g A) :=
  cellSkewCurrent_commutator currentAuditCell g A η

end

end SquareIce.CellGrid.Rect

#check @SquareIce.CellGrid.Rect.cellFaceEdgeSq
#print axioms SquareIce.CellGrid.Rect.cellFaceEdgeSq

#check @SquareIce.CellGrid.Rect.sum_cellFaceEdgeSq
#print axioms SquareIce.CellGrid.Rect.sum_cellFaceEdgeSq

#check @SquareIce.CellGrid.Rect.cellSkewCurrent_pairing
#print axioms SquareIce.CellGrid.Rect.cellSkewCurrent_pairing

#check @SquareIce.CellGrid.Rect.abs_cellSkewCurrent_pairing_le_scaled
#print axioms SquareIce.CellGrid.Rect.abs_cellSkewCurrent_pairing_le_scaled

#check @SquareIce.CellGrid.Rect.cellSkewCurrent_norm_le
#print axioms SquareIce.CellGrid.Rect.cellSkewCurrent_norm_le

#check @SquareIce.CellGrid.Rect.abs_cellEdgeAverage_le
#print axioms SquareIce.CellGrid.Rect.abs_cellEdgeAverage_le

#check @SquareIce.CellGrid.Rect.cellAverageMul_norm_le
#print axioms SquareIce.CellGrid.Rect.cellAverageMul_norm_le

#check @SquareIce.CellGrid.Rect.abs_gradient_le_two_of_bound
#print axioms SquareIce.CellGrid.Rect.abs_gradient_le_two_of_bound

#check @SquareIce.CellGrid.Rect.normalized_edgeFourth_le
#print axioms SquareIce.CellGrid.Rect.normalized_edgeFourth_le

#check @SquareIce.CellGrid.Rect.cellPrimalResidualFourth_le
#print axioms SquareIce.CellGrid.Rect.cellPrimalResidualFourth_le

#check @SquareIce.CellGrid.Rect.cellEnergyResidualCurrent_norm_le
#print axioms SquareIce.CellGrid.Rect.cellEnergyResidualCurrent_norm_le

#check @SquareIce.CellGrid.Rect.sum_weighted_cellEdgeAverage
#print axioms SquareIce.CellGrid.Rect.sum_weighted_cellEdgeAverage

#check @SquareIce.CellGrid.Rect.cellProductDensity_vertexSq_le
#print axioms SquareIce.CellGrid.Rect.cellProductDensity_vertexSq_le

#check @SquareIce.CellGrid.Rect.cellProductDensity_normalized_sq_le
#print axioms SquareIce.CellGrid.Rect.cellProductDensity_normalized_sq_le

#check @SquareIce.CellGrid.Rect.cellProductDensity_mean_eq_inner
#print axioms SquareIce.CellGrid.Rect.cellProductDensity_mean_eq_inner

#check @SquareIce.CellGrid.Rect.sum_weighted_cellGradientAdjoint_eq_zero
#print axioms SquareIce.CellGrid.Rect.sum_weighted_cellGradientAdjoint_eq_zero

#check @SquareIce.CellGrid.Rect.abs_cellSkewCurrent_pairing_le_of_test_bound
#print axioms SquareIce.CellGrid.Rect.abs_cellSkewCurrent_pairing_le_of_test_bound

#check @SquareIce.CellGrid.Rect.abs_localized_stream_le
#print axioms SquareIce.CellGrid.Rect.abs_localized_stream_le
