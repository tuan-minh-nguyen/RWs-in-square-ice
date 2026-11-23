import SquareIce.Probability.QuenchedJ1Mapping

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

#check @CadlagInterval.map
#print axioms CadlagInterval.map

#check @CadlagInterval.map_apply
#print axioms CadlagInterval.map_apply

#check @uniformContinuous_map
#print axioms uniformContinuous_map

#check @tendsto_map_of_tendsto
#print axioms tendsto_map_of_tendsto

#check @continuous_map
#print axioms continuous_map

#check @measurable_map
#print axioms measurable_map

#check @tendstoInDistribution_map
#print axioms tendstoInDistribution_map

end SquareIce.FullPlaneWalk.QuenchedJ1
