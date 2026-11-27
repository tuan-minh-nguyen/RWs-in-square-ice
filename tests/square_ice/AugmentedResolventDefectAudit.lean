import SquareIce
import SquareIce.InfiniteVolume.AugmentedResolventDefectClient

/-!
# Full-root aggregate audit for the augmented resolvent defect

This file imports the current root aggregate and the new client overlay. Every
new declaration (including the exponent-four local-client instance and the
measurability/positivity helpers) has its signature checked and its axioms
printed. The last commands audit the principal retained root inputs as well.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect.FullRootAudit

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open SquareIce.MassiveHeat
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect.Client

#check @massiveWalkKernel_nonneg
#check @tsum_norm_complexWalkKernel
#check @norm_walkResolvent_le_inv
#check @norm_walkResolvent_apply_le_inv
#check @walkResolvent_phaseMassiveOperator_apply
#check @walkResolvent_twoSided
#check @walkResolvent_sub_resolvent
#check @norm_walkResolvent_sub_resolvent_le
#check @norm_walkResolvent_sub_le
#check @streamCorrectorOne_sub_resolvent
#check @norm_streamCorrectorOne_sub_resolvent_le
#check @streamCorrectorTwo_sub_resolvent
#check @norm_streamCorrectorTwo_sub_resolvent_le

#print axioms massiveWalkKernel_nonneg
#print axioms tsum_norm_complexWalkKernel
#print axioms norm_walkResolvent_le_inv
#print axioms norm_walkResolvent_apply_le_inv
#print axioms walkResolvent_phaseMassiveOperator_apply
#print axioms walkResolvent_twoSided
#print axioms walkResolvent_sub_resolvent
#print axioms norm_walkResolvent_sub_resolvent_le
#print axioms norm_walkResolvent_sub_le
#print axioms streamCorrectorOne_sub_resolvent
#print axioms norm_streamCorrectorOne_sub_resolvent_le
#print axioms streamCorrectorTwo_sub_resolvent
#print axioms norm_streamCorrectorTwo_sub_resolvent_le

#check @clientFactOneLeFour
#check @memLp_clientPhaseSignFour
#check @clientPhaseSignFour
#check @norm_clientPhaseSignFour
#check @clientPhaseSignFour_ne_zero
#check @phaseSign_nonconstant_witness
#check @twoTorus_clientPhaseSignFour_greenDefect
#check @twoTorus_clientPhaseSignFour_greenDefect_identity
#check @twoTorus_clientPhaseSignFour_correctorTwoDefect

#print axioms clientFactOneLeFour
#print axioms memLp_clientPhaseSignFour
#print axioms clientPhaseSignFour
#print axioms norm_clientPhaseSignFour
#print axioms clientPhaseSignFour_ne_zero
#print axioms phaseSign_nonconstant_witness
#print axioms twoTorus_clientPhaseSignFour_greenDefect
#print axioms twoTorus_clientPhaseSignFour_greenDefect_identity
#print axioms twoTorus_clientPhaseSignFour_correctorTwoDefect

-- Principal retained root inputs, audited rather than silently trusted.
#print axioms SquareIce.MassiveHeat.tsum_massiveWalkKernel
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.phaseMassiveOperator_walkResolvent_apply
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.norm_streamCorrectorOne_le
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.norm_streamCorrectorTwo_le
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.measurePreserving_augTranslate

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect.FullRootAudit
