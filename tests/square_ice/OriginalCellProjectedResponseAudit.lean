import SquareIce.Components.OriginalCellProjectedResponse

/-!
Separate audit process: complete explicit signatures and axiom dependencies
for every principal declaration of the projected original-cell component.
-/

namespace SquareIce.FiniteOrbitExample.ProjectedCellResponse

#check @originalPP_eq_ppResponseMatrix
#check @originalQQ_eq_qqResponseMatrix
#check @originalPP_quadratic
#check @originalQQ_quadratic
#check @originalPP_rayleigh_lower
#check @originalPP_rayleigh_upper
#check @originalQQ_rayleigh_lower
#check @originalQQ_rayleigh_upper
#check @originalPP_rayleigh_sharpness
#check @originalQQ_rayleigh_sharpness
#check @originalPP_posDef
#check @originalQQ_posDef
#check @isotropicPart_eq_quarterTurn_average
#check @isotropicPart_quadratic
#check @isotropicPart_posDef
#check @projectedS_eq
#check @projectedD_eq
#check @isotropicPart_originalPP
#check @isotropicPart_originalQQ
#check @one_le_projectedS
#check @projectedD_pos
#check @originalPP_ne_isotropicPart
#check @originalQQ_ne_isotropicPart
#check @isotropicPart_originalPP_posDef
#check @isotropicPart_originalQQ_posDef
#check @projectedS_pos
#check @ppResponseMatrix_posDef
#check @ppResponseMatrix_rayleigh_lower
#check @qqResponseMatrix_posDef
#check @qqResponseMatrix_rayleigh_lower

#print axioms originalPP_eq_ppResponseMatrix
#print axioms originalQQ_eq_qqResponseMatrix
#print axioms originalPP_quadratic
#print axioms originalQQ_quadratic
#print axioms originalPP_rayleigh_lower
#print axioms originalPP_rayleigh_upper
#print axioms originalQQ_rayleigh_lower
#print axioms originalQQ_rayleigh_upper
#print axioms originalPP_rayleigh_sharpness
#print axioms originalQQ_rayleigh_sharpness
#print axioms originalPP_posDef
#print axioms originalQQ_posDef
#print axioms isotropicPart_eq_quarterTurn_average
#print axioms isotropicPart_quadratic
#print axioms isotropicPart_posDef
#print axioms projectedS_eq
#print axioms projectedD_eq
#print axioms isotropicPart_originalPP
#print axioms isotropicPart_originalQQ
#print axioms one_le_projectedS
#print axioms projectedD_pos
#print axioms originalPP_ne_isotropicPart
#print axioms originalQQ_ne_isotropicPart
#print axioms isotropicPart_originalPP_posDef
#print axioms isotropicPart_originalQQ_posDef
#print axioms projectedS_pos
#print axioms ppResponseMatrix_posDef
#print axioms ppResponseMatrix_rayleigh_lower
#print axioms qqResponseMatrix_posDef
#print axioms qqResponseMatrix_rayleigh_lower

end SquareIce.FiniteOrbitExample.ProjectedCellResponse
