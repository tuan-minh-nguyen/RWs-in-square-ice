import SquareIce.InfiniteVolume.StationaryCellFlux

open SquareIce.InfiniteVolume.StationaryCellTrial

-- Foundation: finite-range measurability, independent offset, and local means.
#print axioms FiniteRangeMap.measurable_comp
#print axioms FiniteRangeMap.memLp_comp
#print axioms measurePreserving_jointTranslate
#print axioms gradient_localPotential
#print axioms localFlux_mean
#print axioms localCorrectorFlux_mean
#print axioms integral_localFlux_mean
#print axioms integral_localCorrectorFlux_mean

-- Foundation: exact cell restriction, tiled potential, and L2 covariance.
#print axioms FiniteRangeMap.map
#print axioms localCoordinate_translate
#print axioms cellAnchor_add_gridVertex
#print axioms fieldCellFaceData_translate
#print axioms tiledPotentialValue_translate
#print axioms tiledPotentialValue_eq_zero_of_boundary
#print axioms tiledPotentialLp
#print axioms tiledPotentialL2
#print axioms jointTranslateLp_tiledPotentialL2

-- Boundary-weighted physical minimizing flux (never localCorrectorFlux).
#print axioms tiledHorizontalFluxData_of_nonboundary
#print axioms tiledHorizontalFluxData_of_boundary
#print axioms tiledVerticalFluxData_of_nonboundary
#print axioms tiledVerticalFluxData_of_boundary
#print axioms tiledFluxValue_translate
#print axioms tiledFluxL2
#print axioms jointTranslateLp_tiledFluxL2
#print axioms integral_tiledCellFlux_mean
