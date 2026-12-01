import SquareIce.Analysis.O2QLowEight
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

elab "audit_o2_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let publics := declarations.filter fun name => !name.toString.startsWith "_private."
  let privates := declarations.filter fun name => name.toString.startsWith "_private."
  if publics.isEmpty then throwError "No dynamically discovered public/generated declarations in {mod.getId}"
  logInfo m!"MODULE {mod.getId}: {publics.size} public/generated and {privates.size} canonical-private declarations"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    let kind := if declaration.toString.startsWith "_private." then "CANONICAL_PRIVATE" else "PUBLIC_OR_GENERATED"
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"{kind} @{declaration} : {info.type}"
    else if declaration.toString.startsWith "_private." then
      throwError "Canonical-private declaration not discoverable with exporting disabled: {declaration}"
    else if let some info := env.find? declaration then
      logInfo m!"INTERNAL_GENERATED @{declaration} : {info.type}"
    else
      logInfo m!"MODULE_INDEX_ONLY @{declaration}: no ConstantInfo; no axiom check applicable"
    if (env.find? declaration).isSome then
      let axioms ← collectAxioms declaration
      unless axioms.all allowed.contains do
        throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
      if axioms.isEmpty then
        logInfo m!"AXIOMS @{declaration}: []"
      else
        logInfo m!"AXIOMS @{declaration}: {axioms.toList} (permitted)"
  logInfo m!"MODULE_COMPLETE {mod.getId}: processed {declarations.size} module-index entries individually"

audit_o2_module SquareIce.Analysis.O2CoherentBandMoments
audit_o2_module SquareIce.Analysis.O2RegularizedCutoff
audit_o2_module SquareIce.Analysis.O2RegularizedHigherMoments
audit_o2_module SquareIce.Analysis.O2DyadicSummation
audit_o2_module SquareIce.Analysis.O2AveragingWeights
audit_o2_module SquareIce.Analysis.O2LowFrequency
audit_o2_module SquareIce.Analysis.O2AveragingDifference
audit_o2_module SquareIce.Analysis.O2ExplicitAveraging
audit_o2_module SquareIce.Analysis.O2LowFrequencyAssembly
audit_o2_module SquareIce.Analysis.O2LogarithmicSplit
audit_o2_module SquareIce.Analysis.O2PhysicalFaceLp
audit_o2_module SquareIce.Analysis.O2CorrectorExponentCompatibility
audit_o2_module SquareIce.Analysis.O2ActualBandLowFrequency
audit_o2_module SquareIce.Analysis.O2QLowEight

#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2LowFrequency.halfRate_streamCorrectorOne_bounds
#print axioms SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2LowFrequency.halfRate_streamCorrectorTwo_bounds
#print axioms SquareIce.Analysis.O2ExplicitAveraging.norm_translatedCoefficient_weights_sub_le
#print axioms SquareIce.Analysis.O2ExplicitAveraging.explicit_average_norms
#print axioms SquareIce.Analysis.O2ExplicitAveraging.explicit_average_forcings
#print axioms SquareIce.Analysis.O2ActualBandLowFrequency.exists_actual_dyadic_forcing_bounds
#print axioms SquareIce.Analysis.O2ActualBandLowFrequency.actual_halfRate_band_bounds
#print axioms SquareIce.Analysis.O2ActualBandLowFrequency.exists_actual_halfRate_band_bounds
#print axioms SquareIce.Analysis.O2ActualBandLowFrequency.exists_actual_summed_lowFrequency_bounds
#print axioms SquareIce.Analysis.O2QLowEight.summedLowFrequencyLog_le_manuscriptEll
#print axioms SquareIce.Analysis.O2QLowEight.exists_actual_summed_lowFrequency_manuscript_bounds
#print axioms SquareIce.Analysis.O2QLowEight.manuscriptEll_le_qtnormLog

#check @SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2LowFrequency.halfRate_streamCorrectorOne_bounds
#check @SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2LowFrequency.halfRate_streamCorrectorTwo_bounds
#check @SquareIce.Analysis.O2ExplicitAveraging.norm_translatedCoefficient_weights_sub_le
#check @SquareIce.Analysis.O2ActualBandLowFrequency.actual_halfRate_band_bounds
#check @SquareIce.Analysis.O2ActualBandLowFrequency.exists_actual_summed_lowFrequency_bounds
#check @SquareIce.Analysis.O2QLowEight.summedLowFrequencyLog_le_manuscriptEll
#check @SquareIce.Analysis.O2QLowEight.exists_actual_summed_lowFrequency_manuscript_bounds
#check @SquareIce.Analysis.O2QLowEight.manuscriptEll_le_qtnormLog
