import SquareIce.Probability.TiledCorrectorQbrackResidual

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

#print cellBracketError
#check @cellBracketError
#print axioms cellBracketError
#print cellBracketD
#check @cellBracketD
#print axioms cellBracketD
#print cellBracketG
#check @cellBracketG
#print axioms cellBracketG
#check @cellBracketError_eq_half_sq_sub
#print axioms cellBracketError_eq_half_sq_sub
#check @abs_cellBracketError_le_sqrt
#print axioms abs_cellBracketError_le_sqrt
#check @abs_cellBracketError_le_sqrt_s_g_d_half
#print axioms abs_cellBracketError_le_sqrt_s_g_d_half
#check @tiledMinimizing_cellHEdgePoint
#print axioms tiledMinimizing_cellHEdgePoint
#check @tiledMinimizing_cellVEdgePoint
#print axioms tiledMinimizing_cellVEdgePoint
#check @cellHEdgeForm_sq_tiledMinimizing
#print axioms cellHEdgeForm_sq_tiledMinimizing
#check @cellVEdgeForm_sq_tiledMinimizing
#print axioms cellVEdgeForm_sq_tiledMinimizing
#check @cellMinimizingEnergy_eq_edgeForms
#print axioms cellMinimizingEnergy_eq_edgeForms
#check @localCellBracketError_eq_half_sq_sub
#print axioms localCellBracketError_eq_half_sq_sub
#check @abs_localCellBracketError_le_sqrt_s_g_d_half
#print axioms abs_localCellBracketError_le_sqrt_s_g_d_half
#check @integral_localMinimizing_energy
#print axioms integral_localMinimizing_energy

end SquareIce.InfiniteVolume.StationaryCellTrial
