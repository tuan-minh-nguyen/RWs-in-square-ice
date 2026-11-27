/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import SquareIce
import SquareIce.TorusLimit.E1BothWindingHeightVarianceClient

/-! Full-root aggregate signatures and permitted-axiom audit for every new
library/client declaration. No local instances are introduced by this package. -/

#check @SquareIce.TorusLimit.E1.BalancedPlaneLimit.of_rectangularLimit_of_probability_tendsto_one
#print axioms SquareIce.TorusLimit.E1.BalancedPlaneLimit.of_rectangularLimit_of_probability_tendsto_one
#check @SquareIce.TorusLimit.E1.BalancedPlaneLimit.of_rectangularLimit_of_probability_tendsto_one_law
#print axioms SquareIce.TorusLimit.E1.BalancedPlaneLimit.of_rectangularLimit_of_probability_tendsto_one_law
#check @SquareIce.TorusLimit.E1.BalancedPlaneLimit.zeroWinding_tendsto_of_horizontalProbability_tendsto_one
#print axioms SquareIce.TorusLimit.E1.BalancedPlaneLimit.zeroWinding_tendsto_of_horizontalProbability_tendsto_one
#check @SquareIce.TorusLimit.E1.BalancedPlaneLimit.tendsto_zeroWindingHeightSecondMoment
#print axioms SquareIce.TorusLimit.E1.BalancedPlaneLimit.tendsto_zeroWindingHeightSecondMoment
#check @SquareIce.TorusLimit.E1.BalancedPlaneLimit.tendsto_zeroWindingCenteredHeightSecondMoment
#print axioms SquareIce.TorusLimit.E1.BalancedPlaneLimit.tendsto_zeroWindingCenteredHeightSecondMoment
#check @SquareIce.TorusLimit.E1.BalancedPlaneLimit.log_centeredHeightVariance_of_horizontalProbability_tendsto_one
#print axioms SquareIce.TorusLimit.E1.BalancedPlaneLimit.log_centeredHeightVariance_of_horizontalProbability_tendsto_one
#check @SquareIce.TorusLimit.E1.BalancedPlaneLimit.log_heightVariance_of_horizontalProbability_tendsto_one
#print axioms SquareIce.TorusLimit.E1.BalancedPlaneLimit.log_heightVariance_of_horizontalProbability_tendsto_one
#check @SquareIce.TorusLimit.E1.BalancedPlaneLimit.rectangularLimit_log_centeredHeightVariance
#print axioms SquareIce.TorusLimit.E1.BalancedPlaneLimit.rectangularLimit_log_centeredHeightVariance

#check @SquareIce.TorusLimit.E1.BalancedPlaneLimit.Client.twoTorus_centeredHeightSecondMoment_antipodal
#print axioms SquareIce.TorusLimit.E1.BalancedPlaneLimit.Client.twoTorus_centeredHeightSecondMoment_antipodal
#check @SquareIce.TorusLimit.E1.BalancedPlaneLimit.Client.twoTorus_horizontalProbability_lt_one
#print axioms SquareIce.TorusLimit.E1.BalancedPlaneLimit.Client.twoTorus_horizontalProbability_lt_one
#check @SquareIce.TorusLimit.E1.BalancedPlaneLimit.Client.antipodal_centeredHeightVariance_client
#print axioms SquareIce.TorusLimit.E1.BalancedPlaneLimit.Client.antipodal_centeredHeightVariance_client
#check @SquareIce.TorusLimit.E1.BalancedPlaneLimit.Client.antipodal_centeredMoment_tendsto_client
#print axioms SquareIce.TorusLimit.E1.BalancedPlaneLimit.Client.antipodal_centeredMoment_tendsto_client
#check @SquareIce.TorusLimit.E1.BalancedPlaneLimit.Client.rectangularLimit_stationary_antipodal_client
#print axioms SquareIce.TorusLimit.E1.BalancedPlaneLimit.Client.rectangularLimit_stationary_antipodal_client
#check @SquareIce.TorusLimit.E1.BalancedPlaneLimit.Client.transverseEnergy_eventual_log_on_e1_client
#print axioms SquareIce.TorusLimit.E1.BalancedPlaneLimit.Client.transverseEnergy_eventual_log_on_e1_client
