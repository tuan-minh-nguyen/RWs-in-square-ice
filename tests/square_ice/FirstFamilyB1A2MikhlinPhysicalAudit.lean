import SquareIce.Analysis.FirstFamilyB1A2MikhlinPhysicalClient
import Lean.Util.CollectAxioms

/-! Complete dynamic module-index signature and axiom inventory for the two
new physical-consumer modules.  Public, generated, canonical-private and
metadata-only entries are retained.  Every available declaration receives a
full `@` signature and both kernel-printed and collected axiom reports. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

elab "audit_ordered_mikhlin_physical " mod:ident : command => do
  let env ← getEnv
  let module := mod.getId
  let some index := env.getModuleIdx? module
    | throwError "candidate module is not imported: {module}"
  let fullEnv := env.setExporting false
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "candidate module has no attributed entries: {module}"
  let expectedCore : Array Name := #[
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin.summable_massiveB1A2Kernel_of_orderedMikhlin,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin.hasStrongType_two_kernelConvolution_massiveB1A2_of_orderedMikhlin,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin.norm_convolutionOperator_streamGradientTwo_zero_L2_of_orderedMikhlin,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin.norm_convolutionOperator_streamGradientTwo_two_L2_of_orderedMikhlin,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin.norm_streamCorrectorTwo_zero_L2_of_orderedMikhlin,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin.norm_streamCorrectorTwo_two_L2_of_orderedMikhlin,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin.streamCorrectorTwoB1A2Block,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin.streamCorrectorTwoB1A2Pair,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin.streamCorrectorTwoB1A2Pair_zero,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin.streamCorrectorTwoB1A2Pair_one,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin.norm_streamCorrectorTwoB1A2Pair_le_two,
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin.norm_streamCorrectorTwoB1A2Block_le_two]
  let expectedClient : Array Name := #[
    `SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.EqMul1Mikhlin.Client.twoTorus_phaseObservable_streamCorrectorTwoB1A2Pair_le_two]
  let expected := if module == `SquareIce.Analysis.FirstFamilyB1A2MikhlinPhysical
    then expectedCore else expectedClient
  unless expected.all indexed.contains do
    throwError "a required physical-consumer declaration is missing from {module}"
  let privatePrefix := "_private." ++ module.toString ++ "."
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  let mut artifactAxiomFailures : Nat := 0
  for name in indexed do
    let isPrivate := name.toString.startsWith "_private."
    if isPrivate then
      privateCount := privateCount + 1
      unless name.toString.startsWith privatePrefix do
        throwError "noncanonical private declaration: {name}"
    else
      publicGenerated := publicGenerated + 1
    let visibility := if isPrivate then "PRIVATE" else "PUBLIC_OR_GENERATED"
    match fullEnv.find? name with
    | some info =>
        logInfo m!"ORDERED-MIKHLIN-PHYSICAL-SIGNATURE|{module}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"ORDERED-MIKHLIN-PHYSICAL-METADATA-ONLY-NO-CONSTANT-INFO|{module}|{visibility}|{name}|signatureUnavailable=true"
    let axiomReport ← try
      let axioms ← Lean.collectAxioms name
      unless axioms.all allowed.contains do
        throwError "forbidden axioms for {name}: {axioms.toList}"
      pure m!"{axioms.toList}"
    catch err =>
      if (fullEnv.find? name).isSome then
        throwError "collectAxioms failed for declared constant {name}: {err.toMessageData}"
      artifactAxiomFailures := artifactAxiomFailures + 1
      pure m!"UNAVAILABLE_METADATA_ONLY: {err.toMessageData}"
    logInfo m!"ORDERED-MIKHLIN-PHYSICAL-COLLECT-AXIOMS|{module}|{visibility}|{name}|{axiomReport}"
  logInfo m!"ORDERED-MIKHLIN-PHYSICAL-AUDIT-OK|{module}"
  logInfo m!"ORDERED-MIKHLIN-PHYSICAL-AUDIT-COUNTS|{module}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|metadataAxiomInformationUnavailable={artifactAxiomFailures}"

audit_ordered_mikhlin_physical SquareIce.Analysis.FirstFamilyB1A2MikhlinPhysical
audit_ordered_mikhlin_physical SquareIce.Analysis.FirstFamilyB1A2MikhlinPhysicalClient
