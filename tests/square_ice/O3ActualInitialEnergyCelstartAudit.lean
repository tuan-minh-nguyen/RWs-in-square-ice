import SquareIce.Components.O3ActualInitialEnergyCelstart

/-! Complete dynamic declaration and axiom audit for the new module. -/

set_option pp.fullNames true
set_option pp.explicit true
set_option pp.privateNames true

#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.celstartDatum
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.celstartDatum
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.cumulativeCelstartScale
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.cumulativeCelstartScale
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.cumulativeCelstartDatum
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.cumulativeCelstartDatum
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.celstartDatum_fst
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.celstartDatum_fst
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.celstartDatum_snd
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.celstartDatum_snd
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.celstartDatum_fst_norm_sq
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.celstartDatum_fst_norm_sq
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.celstartDatum_snd_norm_sq
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.celstartDatum_snd_norm_sq
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.integral_cumulativeNormalized_celstartDatum_oldResponse
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.integral_cumulativeNormalized_celstartDatum_oldResponse
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_celstart_fixedOffset_logWidth
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_celstart_fixedOffset_logWidth
#check @SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_nativeQmomCellFourth_celstartDatum
#print axioms SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_nativeQmomCellFourth_celstartDatum

open Lean Elab Command

-- Harness adapted from the published base audit
-- `tests/square_ice/O3ActualCellMixingAverageAudit.lean` (Apache-2.0).
run_cmd do
  let env ← getEnv
  let target := `SquareIce.Components.O3ActualInitialEnergyCelstart
  let namedPublic : Array Name := #[
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.celstartDatum,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.cumulativeCelstartScale,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.cumulativeCelstartDatum,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.celstartDatum_fst,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.celstartDatum_snd,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.celstartDatum_fst_norm_sq,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.celstartDatum_snd_norm_sq,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.integral_cumulativeNormalized_celstartDatum_oldResponse,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_celstart_fixedOffset_logWidth,
    `SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart.exists_nativeQmomCellFourth_celstartDatum
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut publicCount : Nat := 0
  let mut privateCount : Nat := 0
  let mut generatedCount : Nat := 0
  let mut names : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == target then
        names := names.push name
        if Lean.isPrivateName name then
          privateCount := privateCount + 1
        else if namedPublic.contains name then
          publicCount := publicCount + 1
        else
          generatedCount := generatedCount + 1
  let sortedNames := names.qsort (fun a b => a.toString < b.toString)
  logInfo m!"MODULE {target}: public={publicCount}, generated={generatedCount}, private={privateCount}, total={sortedNames.size}"
  unless publicCount == namedPublic.size do
    throwError m!"named-public inventory mismatch: {publicCount} != {namedPublic.size}"
  unless privateCount == 0 do
    throwError m!"unexpected private declarations in {target}: {privateCount}"
  for name in sortedNames do
    let some info := env.find? name | throwError m!"missing inventoried declaration {name}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError m!"forbidden axioms for {name}: {axioms}"
    logInfo m!"FULL-@ SIGNATURE {name} : {info.type}"
    if axioms.isEmpty then
      logInfo m!"PRINT AXIOMS {name}: no axioms"
    else
      logInfo m!"PRINT AXIOMS {name}: {axioms.toList}"
