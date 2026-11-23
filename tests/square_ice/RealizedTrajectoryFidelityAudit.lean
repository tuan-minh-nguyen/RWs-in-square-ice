import SquareIce.Probability.RealizedTrajectoryFidelity

open MeasureTheory ProbabilityTheory
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealizedTrajectory

set_option pp.universes true

#print axioms quenchedPathMeasure
#print axioms displacementAt
#print axioms quenchedDisplacementLaw
#print axioms measurable_displacementAt
#print axioms quenchedCount_real_singleton
#print axioms quenchedDisplacementLaw_eq_timeDisplacementLaw
#print axioms integral_sqNorm_quenchedDisplacementLaw
#print axioms clockSq
#print axioms measurable_clockSq
#print axioms integrable_clockSq
#print axioms integrable_sqNorm_quenchedPath
#print axioms integral_sqNorm_quenchedPath
#print axioms environmentClockSkeletonKernel
#print axioms environmentClockSkeletonKernel_apply
#print axioms annealedPathMeasure
#print axioms annealedDisplacementAt
#print axioms annealedDisplacementLaw
#print axioms measurable_annealedDisplacementAt
#print axioms integrable_clockSq_annealedPath
#print axioms integrable_sqNorm_annealedPath
#print axioms integral_sqNorm_annealedDisplacementLaw

#check @quenchedPathMeasure
#check @displacementAt
#check @quenchedDisplacementLaw
#check @measurable_displacementAt
#check @quenchedCount_real_singleton
#check @quenchedDisplacementLaw_eq_timeDisplacementLaw
#check @integral_sqNorm_quenchedDisplacementLaw
#check @clockSq
#check @measurable_clockSq
#check @integrable_clockSq
#check @integrable_sqNorm_quenchedPath
#check @integral_sqNorm_quenchedPath
#check @environmentClockSkeletonKernel
#check @environmentClockSkeletonKernel_apply
#check @annealedPathMeasure
#check @annealedDisplacementAt
#check @annealedDisplacementLaw
#check @measurable_annealedDisplacementAt
#check @integrable_clockSq_annealedPath
#check @integrable_sqNorm_annealedPath
#check @integral_sqNorm_annealedDisplacementLaw
