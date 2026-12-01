import SquareIce.Components.O3LocalDependence

/- Full-@ public/generated inventory and exact-name private inventory. -/
set_option pp.fullNames true
set_option pp.explicit true
set_option pp.privateNames true

#check @SquareIce.ComponentBandBridge.O3LocalDependence.BoxArrowAgreement
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.BoxArrowAgreement

#check @SquareIce.ComponentBandBridge.O3LocalDependence.component_containedInBox_of_active
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.component_containedInBox_of_active

#check @SquareIce.ComponentBandBridge.O3LocalDependence.component_containedInBox_of_active._proof_1_1
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.component_containedInBox_of_active._proof_1_1

#check @SquareIce.ComponentBandBridge.O3LocalDependence.component_containedInBox_of_active._proof_1_2
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.component_containedInBox_of_active._proof_1_2

#check @SquareIce.ComponentBandBridge.O3LocalDependence.cumulativeNormalizedPhaseValue_eq_of_translatedArrowBox
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.cumulativeNormalizedPhaseValue_eq_of_translatedArrowBox

#check @SquareIce.ComponentBandBridge.O3LocalDependence.cumulativeNormalizedPhaseValue_eq_of_translatedArrowBox._proof_1_1
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.cumulativeNormalizedPhaseValue_eq_of_translatedArrowBox._proof_1_1

#check @SquareIce.ComponentBandBridge.O3LocalDependence.exists_cumulativeCellData_arrowBox
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.exists_cumulativeCellData_arrowBox

#check @SquareIce.ComponentBandBridge.O3LocalDependence.exists_cumulativeCellData_arrowBox._abel_1_1
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.exists_cumulativeCellData_arrowBox._abel_1_1

#check @SquareIce.ComponentBandBridge.O3LocalDependence.exists_even_center_for_cell
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.exists_even_center_for_cell

#check @SquareIce.ComponentBandBridge.O3LocalDependence.exists_even_center_for_cell._abel_1_1
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.exists_even_center_for_cell._abel_1_1

#check @SquareIce.ComponentBandBridge.O3LocalDependence.exists_even_center_for_cell._abel_1_4
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.exists_even_center_for_cell._abel_1_4

#check @SquareIce.ComponentBandBridge.O3LocalDependence.exists_even_center_for_cell._abel_1_7
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.exists_even_center_for_cell._abel_1_7

#check @SquareIce.ComponentBandBridge.O3LocalDependence.exists_even_center_for_cell._proof_1_2
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.exists_even_center_for_cell._proof_1_2

#check @SquareIce.ComponentBandBridge.O3LocalDependence.exists_even_center_for_cell._proof_1_3
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.exists_even_center_for_cell._proof_1_3

#check @SquareIce.ComponentBandBridge.O3LocalDependence.exists_even_center_for_cell._proof_1_5
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.exists_even_center_for_cell._proof_1_5

#check @SquareIce.ComponentBandBridge.O3LocalDependence.exists_even_center_for_cell._proof_1_6
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.exists_even_center_for_cell._proof_1_6

#check @SquareIce.ComponentBandBridge.O3LocalDependence.localDependenceNeZeroM
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.localDependenceNeZeroM

#check @SquareIce.ComponentBandBridge.O3LocalDependence.localDependenceNeZeroN
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.localDependenceNeZeroN

#check @SquareIce.ComponentBandBridge.O3LocalDependence.normalizedHeight_eq_of_boxArrowAgreement
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.normalizedHeight_eq_of_boxArrowAgreement

#check @SquareIce.ComponentBandBridge.O3LocalDependence.normalizedHeight_eq_of_boxArrowAgreement._proof_1_1
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.normalizedHeight_eq_of_boxArrowAgreement._proof_1_1

#check @SquareIce.ComponentBandBridge.O3LocalDependence.normalizedValue_eq_of_arrowBox
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.normalizedValue_eq_of_arrowBox

#check @SquareIce.ComponentBandBridge.O3LocalDependence.normalizedValue_eq_of_arrowBox._simp_1_1
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.normalizedValue_eq_of_arrowBox._simp_1_1

#check @SquareIce.ComponentBandBridge.O3LocalDependence.normalizedValue_eq_of_arrowBox._simp_1_2
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.normalizedValue_eq_of_arrowBox._simp_1_2

#check @SquareIce.ComponentBandBridge.O3LocalDependence.normalizedValue_eq_of_heightBox
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.normalizedValue_eq_of_heightBox

#check @SquareIce.ComponentBandBridge.O3LocalDependence.saturatedNormalizedValue_eq_of_translatedArrowBox
#print axioms SquareIce.ComponentBandBridge.O3LocalDependence.saturatedNormalizedValue_eq_of_translatedArrowBox

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let target := `SquareIce.Components.O3LocalDependence
  let privPrefix := Name.mkNum `_private.SquareIce.Components.O3LocalDependence 0
  let privateNames : Array Name := #[
    privPrefix ++ `SquareIce.ComponentBandBridge.O3LocalDependence.active_data_of_agreement,
    privPrefix ++ `SquareIce.ComponentBandBridge.O3LocalDependence.intSum_eq_of_interval,
    privPrefix ++ `SquareIce.ComponentBandBridge.O3LocalDependence.intSum_eq_of_interval._proof_1_1,
    privPrefix ++ `SquareIce.ComponentBandBridge.O3LocalDependence.intSum_eq_of_interval._proof_1_2,
    privPrefix ++ `SquareIce.ComponentBandBridge.O3LocalDependence.intSum_eq_of_interval._proof_1_3
  ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut publicActual : Array Name := #[]
  let mut actual : Array Name := #[]
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == target then
        if Lean.isPrivateName name then
          actual := actual.push name
        else
          publicActual := publicActual.push name
  unless publicActual.size == 25 do
    throwError m!"public/generated inventory size {publicActual.size}, expected 25"
  logInfo m!"public/generated inventory count: {publicActual.size}"
  unless actual.size == privateNames.size do
    throwError m!"private inventory size {actual.size}, expected {privateNames.size}"
  for name in actual do
    unless privateNames.contains name do
      throwError m!"unexpected private declaration {name}"
  for name in privateNames do
    let some info := env.find? name | throwError m!"missing private declaration {name}"
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError m!"forbidden axioms for {name}: {axioms}"
    logInfo m!"{name} : {info.type}"
    if axioms.isEmpty then
      logInfo m!"'{name}' does not depend on any axioms"
    else
      logInfo m!"'{name}' depends on axioms: {axioms.toList}"
