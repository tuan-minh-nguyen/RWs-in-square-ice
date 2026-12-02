import SquareIce.Components.ActualOrderedCrossingStatistics
import Lean.Util.CollectAxioms

/-! Full dynamic module-index signature and axiom audit. Every entry assigned
by the compiler to the candidate module is inspected. Entries without
`ConstantInfo` are labelled explicitly rather than filtered out. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Components.ActualOrderedCrossingStatistics
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let fullEnv := env.setExporting false
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if declarations.isEmpty then
    throwError "candidate module has no declarations: {target}"
  let expected : Array Name := #[
    `SquareIce.OrderedRectangleCrossings.measurableSet_orderedCrossingEvent_native,
    `SquareIce.OrderedRectangleCrossings.measurable_actualOrderedCrossingZ_native,
    `SquareIce.OrderedRectangleCrossings.measurable_maximalOrderedPrefixLength_native,
    `SquareIce.OrderedRectangleCrossings.measurable_highestStartObservation_native,
    `SquareIce.OrderedRectangleCrossings.measurable_highestStartObservation_get?_native,
    `SquareIce.OrderedRectangleCrossings.actualOrderedCrossingPairCount,
    `SquareIce.OrderedRectangleCrossings.actualOrderedCrossingZ_eq_two_mul_pairCount,
    `SquareIce.OrderedRectangleCrossings.measurable_actualOrderedCrossingPairCount_native,
    `SquareIce.OrderedRectangleCrossings.actualOrderedCrossingPairTail,
    `SquareIce.OrderedRectangleCrossings.integrable_actualOrderedCrossingPairCount_moment,
    `SquareIce.OrderedRectangleCrossings.integral_actualOrderedCrossingPairCount_moment_le,
    `SquareIce.OrderedRectangleCrossings.integrable_actualOrderedCrossingZ_moment,
    `SquareIce.OrderedRectangleCrossings.integral_actualOrderedCrossingZ_moment_le,
    `SquareIce.alternatingArms_congr_on_box,
    `SquareIce.alternatingArmsEvent,
    `SquareIce.isClopen_alternatingArmsEvent,
    `SquareIce.measurable_alternatingArmNumber_native,
    `SquareIce.measurable_actualJordanCutArmK_native,
    `SquareIce.measurable_actualStrictJordanCutArmK_native,
    `SquareIce.measurable_K_of_eq_actualJordanCutArmK,
    `SquareIce.measurable_K_of_eq_actualStrictJordanCutArmK,
    `SquareIce.measurable_Z_of_eq_actualOrderedCrossingZ]
  unless expected.all declarations.contains do
    throwError "a required actual crossing declaration is missing"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let privatePrefix := "_private." ++ target.toString ++ "."
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
  let mut signatures : Nat := 0
  for name in declarations do
    if name.toString.startsWith "_private." then
      privateCount := privateCount + 1
      unless name.toString.startsWith privatePrefix do
        throwError "noncanonical private declaration: {name}"
    else
      publicGenerated := publicGenerated + 1
    match fullEnv.find? name with
    | some info =>
      signatures := signatures + 1
      logInfo m!"DYNAMIC-SIGNATURE {name} : {info.type}"
    | none =>
      artifacts := artifacts + 1
      logInfo m!"COMPILER-ARTIFACT-NO-CONSTANT-INFO {name}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError m!"forbidden axioms for {name}: {axioms}"
    logInfo m!"COLLECT-AXIOMS {name} : {axioms.toList}"
  logInfo m!"DYNAMIC-AUDIT-OK module={target}; total={declarations.size}; signatures={signatures}; publicGenerated={publicGenerated}; private={privateCount}; compilerArtifactsWithoutConstantInfo={artifacts}"
