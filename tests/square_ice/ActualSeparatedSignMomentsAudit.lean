import SquareIce.Components.ActualSeparatedSignMoments

/- Full-@ dynamic public/generated/private signature and axiom inventory. -/
set_option pp.fullNames true
set_option pp.explicit true
set_option pp.privateNames true
set_option pp.universes true

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Components.ActualSeparatedSignMoments
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let expected : Array Name := #[
    `SquareIce.ComponentSigns.restrictSigns,
    `SquareIce.ComponentSigns.restrictSigns_splitSigns_left,
    `SquareIce.ComponentSigns.restrictSigns_splitSigns_right,
    `SquareIce.ComponentSigns.expect_disjoint_sign_observable_mul,
    `SquareIce.FiniteSignAction.expect_disjoint_sign_observable_mul,
    `SquareIce.HeightEnsemble.actualRestrictedSpins,
    `SquareIce.HeightEnsemble.actualRestrictedSpins_eq_spin_signData,
    `SquareIce.HeightEnsemble.conditional_actualSignObservable_mul_of_disjoint,
    `SquareIce.HeightEnsemble.conditional_disjoint_actualSpinBand_observable_mul,
    `SquareIce.HeightEnsemble.conditional_actualSpinBand_sq_mul_disjoint_band_zero,
    `SquareIce.HeightEnsemble.nested_actualSpinBand_sq_mul_disjoint_band_zero
  ]
  let mut actual : Array Name := #[]
  let mut publicGenerated : Array Name := #[]
  let mut privateActual : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == target then
        actual := actual.push name
        if Lean.isPrivateName name then
          privateActual := privateActual.push name
        else
          publicGenerated := publicGenerated.push name
  for name in expected do
    unless actual.contains name do
      throwError m!"missing principal declaration {name}"
  for name in actual do
    let some info := env.find? name | throwError m!"missing declaration {name}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError m!"forbidden axioms for {name}: {axioms}"
    logInfo m!"{name} : {info.type}"
    if axioms.isEmpty then
      logInfo m!"'{name}' does not depend on any axioms"
    else
      logInfo m!"'{name}' depends on axioms: {axioms.toList}"
  logInfo m!"principal declarations checked: {expected.size}"
  logInfo m!"module declaration inventory: {actual.size}"
  logInfo m!"public/generated inventory: {publicGenerated.size}"
  logInfo m!"private inventory: {privateActual.size}"
