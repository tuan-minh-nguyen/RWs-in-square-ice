import SquareIce.Probability.RaySpinkaNativeColoringLocalDetermination

/-! Independent audit of every declaration in the canonical locality module. -/
set_option warningAsError true
set_option pp.fullNames true
set_option pp.explicit true
set_option pp.privateNames true
set_option pp.universes true

#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.ColorBoxAgreement
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.nativeEnvironmentOfColoring
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.nativeEnvironmentOfColoring_eq_environmentOfColoring
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.squareLatticeUniformLaw_map_nativeEnvironmentOfColoring
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.boxArrowAgreement_nativeEnvironment_of_colorBox
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.boxArrowAgreement_nativeEnvironmentOfColoring
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.colorBoxAgreement_of_restrict
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.exists_cumulativeCellObservable_nativeColorBox
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.exists_cumulativeCellObservable_native_centered_mul
#check @SquareIce.RaySpinka.NativeColoringLocalDetermination.exists_cumulativeCellObservable_native_adaptiveCommonInteriorSupport

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Probability.RaySpinkaNativeColoringLocalDetermination
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut actual : Array Name := #[]
  let mut publicGenerated : Nat := 0
  let mut privateCount : Nat := 0
  for (name, info) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == target then
        actual := actual.push name
        if Lean.isPrivateName name then
          privateCount := privateCount + 1
        else
          publicGenerated := publicGenerated + 1
        let axioms ← Lean.collectAxioms name
        unless axioms.all allowed.contains do
          throwError m!"forbidden axioms for {name}: {axioms}"
        logInfo m!"{name} : {info.type}"
        if axioms.isEmpty then
          logInfo m!"'{name}' does not depend on any axioms"
        else
          logInfo m!"'{name}' depends on axioms: {axioms.toList}"
  unless publicGenerated == 14 && privateCount == 0 && actual.size == 14 do
    throwError m!"unexpected locality inventory: public={publicGenerated}, private={privateCount}, total={actual.size}"
  logInfo m!"audited public/generated declarations: {publicGenerated}"
  logInfo m!"audited private declarations: {privateCount}"
