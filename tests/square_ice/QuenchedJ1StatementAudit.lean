import SquareIce.Probability.QuenchedJ1Statement

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

#check @boundedEDist_triangle
#print axioms boundedEDist_triangle

#check @timeDistortion_symm
#print axioms timeDistortion_symm

#check @pathDistortion_symm
#print axioms pathDistortion_symm

#check @timeDistortion_trans_le
#print axioms timeDistortion_trans_le

#check @pathDistortion_trans_le
#print axioms pathDistortion_trans_le

#check @distortion_trans_le
#print axioms distortion_trans_le

#check @j1EDist
#print axioms j1EDist

#check @j1EDist_self
#print axioms j1EDist_self

#check @j1EDist_comm
#print axioms j1EDist_comm

#check @j1EDist_triangle
#print axioms j1EDist_triangle

#check @isCadlagPath_map_continuous
#print axioms isCadlagPath_map_continuous

#check @isCadlagPath_comp_time_of_strictMono
#print axioms isCadlagPath_comp_time_of_strictMono

#check @restrictRealPath
#print axioms restrictRealPath

#check @CadlagInterval.ofContinuous
#print axioms CadlagInterval.ofContinuous

#check @normalizedRealPath
#print axioms normalizedRealPath

#check @isCadlagPath_normalizedRealPath
#print axioms isCadlagPath_normalizedRealPath

#check @scaledSquareIcePath
#print axioms scaledSquareIcePath

#check @scaledSquareIcePath_apply_of_ne_zero
#print axioms scaledSquareIcePath_apply_of_ne_zero

#check @IsStandardPlanarBrownian.isBrownianReal
#print axioms IsStandardPlanarBrownian.isBrownianReal

#check @paperSpatialScale
#print axioms paperSpatialScale

#check @brownianPath
#print axioms brownianPath

#check @StandardPlanarBrownianModel.path
#print axioms StandardPlanarBrownianModel.path

#check @QuenchedLocalJ1Convergence
#print axioms QuenchedLocalJ1Convergence

#check @AnnealedLocalJ1Convergence
#print axioms AnnealedLocalJ1Convergence

#check @NormalizedIdentityCovariance
#print axioms NormalizedIdentityCovariance

#check @normalizedIdentityCovariance_of_axis_and_diagonalSum
#print axioms normalizedIdentityCovariance_of_axis_and_diagonalSum

#check @qip
#print axioms qip

end SquareIce.FullPlaneWalk.QuenchedJ1
