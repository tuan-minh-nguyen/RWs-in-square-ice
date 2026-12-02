import SquareIce.Probability.RaySpinkaNativeExteriorCell

set_option pp.fullNames true
set_option pp.privateNames true

#print SquareIce.RaySpinka.NativeExteriorCell.nativeExteriorCellPropDecidable
#print SquareIce.RaySpinka.NativeExteriorCell.expect_fiberResamplingLaw_eq_of_observed_eq
#print SquareIce.RaySpinka.NativeExteriorCell.nativeCumulativeCell_abs_le_sum_abs
#print SquareIce.RaySpinka.NativeExteriorCell.nativeCumulativeCell_normalized_conditional_exterior_mul
#print SquareIce.RaySpinka.NativeExteriorCell.nativeCumulativeCell_normalized_conditional_exterior_mul_signCylinders

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let root := `SquareIce.RaySpinka.NativeExteriorCell
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let expected : Array Name := #[
    `SquareIce.RaySpinka.NativeExteriorCell.nativeExteriorCellPropDecidable,
    `SquareIce.RaySpinka.NativeExteriorCell.expect_fiberResamplingLaw_eq_of_observed_eq,
    `SquareIce.RaySpinka.NativeExteriorCell.nativeCumulativeCell_abs_le_sum_abs,
    `SquareIce.RaySpinka.NativeExteriorCell.nativeCumulativeCell_normalized_conditional_exterior_mul,
    `SquareIce.RaySpinka.NativeExteriorCell.nativeCumulativeCell_normalized_conditional_exterior_mul_signCylinders]
  let mut found : Array Name := #[]
  for (name, info) in env.constants do
    if root.isPrefixOf name then
      found := found.push name
      let axioms ← Lean.collectAxioms name
      unless axioms.all allowed.contains do
        throwError m!"forbidden axioms for {name}: {axioms}"
      logInfo m!"AUDIT {name} : {info.type}"
      if axioms.isEmpty then
        logInfo m!"'{name}' does not depend on any axioms"
      else
        logInfo m!"'{name}' depends on axioms: {axioms.toList}"
  for name in expected do
    unless found.contains name do
      throwError m!"missing declaration from dynamic audit: {name}"
  unless found.size == expected.size do
    throwError m!"dynamic declaration inventory has {found.size} entries, expected {expected.size}: {found}"
  logInfo m!"dynamic #print/collectAxioms audit passed for {found.size} declarations: {found}"
