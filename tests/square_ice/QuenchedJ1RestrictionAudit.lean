import SquareIce.Probability.QuenchedJ1Restriction

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

#check @horizonEmbed
#print axioms horizonEmbed

#check @horizonEmbed_apply
#print axioms horizonEmbed_apply

#check @continuous_horizonEmbed
#print axioms continuous_horizonEmbed

#check @CadlagInterval.restrictHorizon
#print axioms CadlagInterval.restrictHorizon

#check @CadlagInterval.restrictHorizon_apply
#print axioms CadlagInterval.restrictHorizon_apply

#check @CadlagInterval.restrictHorizon_refl
#print axioms CadlagInterval.restrictHorizon_refl

#check @CadlagInterval.restrictHorizon_trans
#print axioms CadlagInterval.restrictHorizon_trans

#check @tendsto_of_tendstoUniformly
#print axioms tendsto_of_tendstoUniformly

#check @tendstoUniformly_of_tendsto_of_continuous
#print axioms tendstoUniformly_of_tendsto_of_continuous

#check @tendstoUniformly_iff_tendsto_of_continuous
#print axioms tendstoUniformly_iff_tendsto_of_continuous

#check @tendsto_restrictHorizon_of_tendsto_of_continuous
#print axioms tendsto_restrictHorizon_of_tendsto_of_continuous

#check @continuousAt_restrictHorizon
#print axioms continuousAt_restrictHorizon

#check @continuousOn_restrictHorizon
#print axioms continuousOn_restrictHorizon

#check @CadlagInterval.restrictHorizon_map
#print axioms CadlagInterval.restrictHorizon_map

#check @restrictRealPath_restrictHorizon
#print axioms restrictRealPath_restrictHorizon

#check @scaledSquareIcePath_restrictHorizon
#print axioms scaledSquareIcePath_restrictHorizon

#check @brownianPath_restrictHorizon
#print axioms brownianPath_restrictHorizon

#check @StandardPlanarBrownianModel.path_restrictHorizon
#print axioms StandardPlanarBrownianModel.path_restrictHorizon

#check @tendsto_restrictHorizon_of_tendsto_brownian
#print axioms tendsto_restrictHorizon_of_tendsto_brownian

end SquareIce.FullPlaneWalk.QuenchedJ1
