import SquareIce.Probability.RaySpinkaOuterBeforeInnerCommonCircuitClient
import Lean.Util.CollectAxioms

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true
set_option maxHeartbeats 1000000

open Lean Elab Command

/-! Complete compiler-attributed source/client inventory, including private,
generated and metadata entries. Every available entry gets a full `@`
signature and every entry gets an individual axiom check. -/

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let targets : Array (Name × Array Name) := #[
    (`SquareIce.Probability.RaySpinkaOuterBeforeInnerCommonCircuit, #[
      `SquareIce.RaySpinka.CommonCircuitSpliceSpec,
      `SquareIce.RaySpinka.commonCircuitSwap_involutive,
      `SquareIce.RaySpinka.nestedSquareLatticeCommonCircuitSpec,
      `SquareIce.RaySpinka.uniformOuterBeforeInnerCoupling_fst,
      `SquareIce.RaySpinka.uniformOuterBeforeInnerCoupling_snd,
      `SquareIce.RaySpinka.uniformOuterBeforeInnerCoupling_map_exterior_second,
      `SquareIce.RaySpinka.uniformOuterBeforeInnerCoupling_expect_exterior_mul,
      `SquareIce.RaySpinka.squareLatticeOuterBeforeInnerCoupling_fst,
      `SquareIce.RaySpinka.squareLatticeOuterBeforeInnerCoupling_snd,
      `SquareIce.RaySpinka.squareLatticeOuterBeforeInnerCoupling_map_exterior_second,
      `SquareIce.RaySpinka.squareLatticeOuterBeforeInnerCoupling_expect_exterior_mul,
      `SquareIce.RaySpinka.squareLatticeOuterBeforeInnerCoupling_disagreement_eq_failure,
      `SquareIce.RaySpinka.squareLatticeOuterBeforeInnerCoupling_success_disagreement_eq_zero]),
    (`SquareIce.Probability.RaySpinkaOuterBeforeInnerCommonCircuitClient, #[
      `SquareIce.RaySpinka.strictDiamondCommonCircuitSpec,
      `SquareIce.RaySpinka.strictDiamondOuterBeforeInnerCoupling,
      `SquareIce.RaySpinka.strictDiamondOuterBeforeInnerCoupling_fst_client,
      `SquareIce.RaySpinka.strictDiamondOuterBeforeInnerCoupling_snd_client,
      `SquareIce.RaySpinka.strictDiamondOuterBeforeInnerCoupling_expect_exterior_mul_client,
      `SquareIce.RaySpinka.strictDiamondOuterBeforeInnerCoupling_origin_success_disagreement_eq_zero,
      `SquareIce.RaySpinka.strictDiamondOuterBeforeInnerCoupling_disagreement_eq_failure_client,
      `SquareIce.RaySpinka.diamondPlusMinus_commonCircuit,
      `SquareIce.RaySpinka.diamondPlusMinus_output_success,
      `SquareIce.RaySpinka.diamondPlusMinus_output_changes_centre])]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (target, expected) in targets do
    let some index := env.getModuleIdx? target
      | throwError "candidate module is not imported: {target}"
    let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
      if source == index then some name else none).qsort
        (fun a b => a.toString < b.toString)
    if declarations.isEmpty then
      throwError "candidate module has no attributed entries: {target}"
    unless expected.all declarations.contains do
      let missing := expected.filter (fun name => !declarations.contains name)
      throwError "required declarations are missing from {target}: {missing.toList}"
    let privatePrefix := "_private." ++ target.toString ++ "."
    let mut publicGenerated : Nat := 0
    let mut privateCount : Nat := 0
    let mut artifacts : Nat := 0
    for name in declarations do
      let isPrivate := name.toString.startsWith "_private."
      if isPrivate then
        privateCount := privateCount + 1
        unless name.toString.startsWith privatePrefix do
          throwError "noncanonical private declaration: {name}"
      else
        publicGenerated := publicGenerated + 1
      let visibility := if isPrivate then "private" else "publicGenerated"
      match fullEnv.find? name with
      | some info =>
        logInfo m!"OUTER-INNER-FULL-SIGNATURE|module={target}|{visibility}|{name}|{info.type}"
        let stx := mkIdent name
        elabCommand (← `(command| #check @$stx))
        elabCommand (← `(command| #print axioms $stx))
      | none =>
        artifacts := artifacts + 1
        logInfo m!"OUTER-INNER-METADATA-ONLY-NO-CONSTANT-INFO|module={target}|{visibility}|{name}|signatureUnavailable=true"
      let axioms ←
        try Lean.collectAxioms name
        catch err => throwError "axiom attribution unavailable for {name}: {err.toMessageData}"
      unless axioms.all allowed.contains do
        throwError "forbidden axioms in {name}: {axioms.toList}"
      logInfo m!"OUTER-INNER-COLLECT-AXIOMS|module={target}|{visibility}|{name}|{axioms.toList}"
    logInfo m!"OUTER-INNER-DYNAMIC-MODULE-AUDIT-OK|module={target}|total={declarations.size}|publicGenerated={publicGenerated}|private={privateCount}|compilerMetadata={artifacts}|axiomInfoUnavailable=0"
