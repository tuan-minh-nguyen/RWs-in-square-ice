import SquareIce.Analysis.CellJoinedGraph

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

open SquareIce.CellMoserConvex
open SquareIce.CellGrid
open SquareIce.CellGrid.Rect

#check @total_joinedWeight
#check @exists_boundaryAgree_pair
#check @pairToJoined_injective
#check @joinedGenerator_row
#check @joinedGenerator_col
#check @joinedGenerator_offDiag_nonneg
#check @joined_weightedHalfPowerSum_le_generatorPairing
#check @weightedHalfPowerSum_joined_eq_two_bondHalfPowerSum
#check @two_bondHalfPowerSum_le_generatorPairing
#check @card_joinedVertex22
#check @total_joinedWeight22
#check @joinedWeight22_corner
#check @copyVertex22_boundary
#check @copyVertex22_interior_ne

#print axioms total_joinedWeight
#print axioms exists_boundaryAgree_pair
#print axioms pairToJoined_injective
#print axioms joinedGenerator_row
#print axioms joinedGenerator_col
#print axioms joined_weightedHalfPowerSum_le_generatorPairing
#print axioms weightedHalfPowerSum_joined_eq_two_bondHalfPowerSum
#print axioms two_bondHalfPowerSum_le_generatorPairing
#print axioms card_joinedVertex22
#print axioms total_joinedWeight22
#print axioms joinedWeight22_corner
#print axioms copyVertex22_boundary
#print axioms copyVertex22_interior_ne
