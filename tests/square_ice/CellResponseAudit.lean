import SquareIce.Analysis.CellResponse

open SquareIce FiniteCell Response

#print axioms SquareIce.FiniteCell.Response.coarseOperator_isSymmetric
#print axioms SquareIce.FiniteCell.Response.meanMap_cellOperator_primalMinimizer
#print axioms SquareIce.FiniteCell.Response.hasDerivAt_coarseQuadratic_direction
#print axioms SquareIce.FiniteCell.Response.correctorFlux_eq
#print axioms SquareIce.FiniteCell.Response.mean_correctorFlux
#print axioms SquareIce.FiniteCell.Response.coarseMatrix_isSymm
#print axioms SquareIce.FiniteCell.Response.coarseMatrix4_isSymm
#print axioms SquareIce.FiniteCell.Response.coarseOperator_quadratic_nonneg
#print axioms SquareIce.FiniteCell.Response.coarseMatrix4_posSemidef
#print axioms SquareIce.FiniteCell.Response.Grid.grid_mean_cellOperator
#print axioms SquareIce.FiniteCell.Response.Grid.grid_celflux
#print axioms SquareIce.FiniteCell.Response.Grid.grid_celflux_scaled
#print axioms SquareIce.FiniteCell.Response.Grid.grid_coarseMatrix4_entry_eq_mean
#print axioms SquareIce.FiniteCell.Response.Grid.grid_coarseMatrix4_isSymm
#print axioms SquareIce.FiniteCell.Response.Grid.grid_shearedCoarseMatrix4_le_majorant

#check SquareIce.FiniteCell.Response.Grid.grid_celflux
#check SquareIce.FiniteCell.Response.Grid.grid_celflux_scaled
#check SquareIce.FiniteCell.Response.coarseMatrix4_posSemidef
#check SquareIce.FiniteCell.Response.Grid.grid_shearedCoarseMatrix4_le_majorant
