import SquareIce.Probability.RaySpinkaEquation48GlobalMass

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

/-! Exact public signatures for the Proposition-4.1 global-mass discharge and
its literal unconditioned-return client. -/

open SquareIce.RaySpinka.Equation48GlobalMass

#check @BoxDomainHypothesis
#check @StoppedCountGood
#check @Proposition41OnStoppedLaw
#check @contained_tail_le_quarter
#check @exists_outsideConstant_tail
#check @exists_outsideConstant_globalMass_half
#check @InteriorProposition41Input
#check @stoppedCountGood_mem_completeSourceLoopCountEvent
#check @sourceDomain_boxDomainHypothesis
#check @exists_sourceDomain_completeSourceLoopCountEvent_half
#check @exists_sourceDomain_returnDepth_exactZero_of_proposition41
#check @SquareIce.RaySpinka.Cor43SourceGeometry.cor43_source_hypotheses

#print axioms contained_tail_le_quarter
#print axioms exists_outsideConstant_tail
#print axioms exists_outsideConstant_globalMass_half
#print axioms stoppedCountGood_mem_completeSourceLoopCountEvent
#print axioms sourceDomain_boxDomainHypothesis
#print axioms exists_sourceDomain_completeSourceLoopCountEvent_half
#print axioms exists_sourceDomain_returnDepth_exactZero_of_proposition41
