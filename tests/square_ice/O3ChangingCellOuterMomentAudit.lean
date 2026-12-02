/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ChangingCellOuterMoment
import Lean.Util.CollectAxioms

/-! Complete compiler-attributed signature and axiom census for the normalized
outer-moment package. Public, generated, canonical-private and metadata-only
entries are retained without filtering. -/

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.privateNames true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let target := `SquareIce.Analysis.O3ChangingCellOuterMoment
  let required : Array Name := #[
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.clm_norm_le_sum_abs_entry,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.integral_clm_norm_sub_id_sq_le,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.norm_invSqrtTwo_smul_add_of_orthogonal,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.norm_invSqrtTwo_smul_sub_of_orthogonal,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.inner_basis_sub_id_eq_quadratic_sub_div_two,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.integrable_sub_integral_sq,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.integral_sq_le_of_centered_mean,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.integral_basis_entry_sq_le_of_unit_statistics,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.integrable_basis_entry_sq_of_unit_statistics,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.integral_clm_norm_sub_id_sq_le_of_unit_statistics,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.centered_mean_error_of_raw_second_moment,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.normalizedCellCoarse_apply_outer,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.normalizedCellCoarse_isSymmetric,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.coherent_exists_nativeAnchoredCoarse_rawSecondMoment_uniform_bound,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.normalizedCellCoarse_quadratic,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.coherentOuterErrorBudget,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.coherent_exists_nativeAnchored_normalizedError_sq_uniform_bound,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.coherentOuterErrorBudget_pos,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.coherent_exists_actualCumulative_nestedOuter_error_sq_uniform_bound,
    `SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment.coherent_exists_actualCumulative_nestedOuter_epsilon]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let some index := env.getModuleIdx? target
    | throwError "candidate module is not imported: {target}"
  let indexed := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort
      (fun a b => a.toString < b.toString)
  if indexed.isEmpty then
    throwError "candidate module has no attributed entries: {target}"
  unless required.all indexed.contains do
    let missing := required.filter (fun name => !indexed.contains name)
    throwError "required declarations missing from {target}: {missing.toList}"
  let privatePrefix := "_private." ++ target.toString ++ "."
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
      logInfo m!"OUTERMOMENT-SIGNATURE|{target}|{visibility}|{name}|{info.type}"
      let stx := mkIdent name
      elabCommand (← `(command| #check @$stx))
      elabCommand (← `(command| #print axioms $stx))
    | none =>
      artifacts := artifacts + 1
      logInfo m!"OUTERMOMENT-METADATA-ONLY-NO-CONSTANT-INFO|{target}|{visibility}|{name}|signatureUnavailable=true"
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
    logInfo m!"OUTERMOMENT-COLLECT-AXIOMS|{target}|{visibility}|{name}|{axiomReport}"
  logInfo m!"OUTERMOMENT-AUDIT-OK|{target}"
  logInfo m!"OUTERMOMENT-MODULE-COUNTS|{target}|total={indexed.size}|publicGenerated={publicGenerated}|private={privateCount}|metadataOnly={artifacts}|axiomInfoUnavailable={artifactAxiomFailures}"
