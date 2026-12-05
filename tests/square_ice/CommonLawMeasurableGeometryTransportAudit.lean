import SquareIce.TorusLimit.CommonLawMeasurableGeometryTransport
import Lean.Util.CollectAxioms

/-! Complete dynamic compiler-attributed signature and recursive axiom audit
for the common-law measurable-geometry transport.  Every public, generated,
private and metadata-only entry attributed to the new module is retained. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target := `SquareIce.TorusLimit.CommonLawMeasurableGeometryTransport
  let required : Array Name := #[
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawMeasurableGeometryTransport.agreementCircuitPolygon_boundary_eq_of_circuitEdgeSet_eq,
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawMeasurableGeometryTransport.boundedComplementInterior_eq_of_circuitEdgeSet_eq,
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawMeasurableGeometryTransport.selectedWholeExteriorSignOrOne_eq_canonicalBoundarySign,
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawMeasurableGeometryTransport.circuitEdgeSet_selected_eq_native,
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawMeasurableGeometryTransport.selectedWholeExteriorInterior_eq_nativeExteriorInterior,
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawMeasurableGeometryTransport.measurableCanonicalActualExternalBoundaries_interior_eq_canonical,
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawMeasurableGeometryTransport.measurableCanonicalActualExternalBoundaries_sign_eq_canonical,
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawMeasurableGeometryTransport.measurableCanonicalActualExternalBoundaries_geometry_eq_canonical,
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawMeasurableGeometryTransport.dkklmFullPlaneInterface_measurable_of_canonical,
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawMeasurableGeometryTransport.dkklmFullPlaneInterface_measurableDyadic_of_canonical,
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawMeasurableGeometryTransport.commonLimit_measurableDyadicExterior_of_canonicalInterface,
    `SquareIce.ComponentBandBridge.CompatibleO1.CommonLawMeasurableGeometryTransport.commonLimit_measurableE135Package_of_canonicalInterface]
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "candidate module has no attributed entries: {target}"
  for name in required do
    unless indexed.contains name do
      throwError "required declaration {name} is not attributed to {target}"
  let privatePrefix := "_private." ++ target.toString ++ "."
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  let mut artifacts : Nat := 0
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
        logInfo m!"MGT-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
    | none =>
        artifacts := artifacts + 1
        logInfo m!"MGT-COMPILER-METADATA-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
    let axioms ←
      try Lean.collectAxioms name
      catch err =>
        throwError "unavailable compiler-attributed axiom information for {name}: {err.toMessageData}"
    unless axioms.all allowed.contains do
      throwError "forbidden axioms for {name}: {axioms.toList}"
    logInfo m!"MGT-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axioms.toList}"
  logInfo m!"MGT-MODULE-OK|{target}"
  logInfo m!"MGT-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadataWithoutConstantInfo={artifacts}"
