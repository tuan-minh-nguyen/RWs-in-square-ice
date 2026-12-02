import SquareIce.Analysis.B2A2MassZeroDuality
import SquareIce.Analysis.B2A2MassZeroDualityClient
import Lean

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.MassiveMultiplier.MassZeroDuality.massZeroAdjointB2A2SymbolTorus
#check @SquareIce.MassiveMultiplier.MassZeroDuality.massZeroAdjointB2A2Kernel
#check @SquareIce.MassiveMultiplier.MassZeroDuality.massZeroAdjointB2A2Kernel_eq_mFourierCoeff
#check @SquareIce.MassiveMultiplier.MassZeroDuality.massZeroB2A2MultiplierOperator_adjoint_single
#check @SquareIce.MassiveMultiplier.MassZeroDuality.norm_massZeroB2A2MultiplierOperator_adjoint_le_one
#check @SquareIce.MassiveMultiplier.MassZeroDuality.kernelConvolution_massZeroAdjointB2A2_eq
#check @SquareIce.MassiveMultiplier.MassZeroDuality.inner_massZeroB2A2MultiplierOperator_single_right
#check @SquareIce.MassiveMultiplier.MassZeroDuality.norm_massZeroB2A2MultiplierOperator_adjoint_apply_le
#check @SquareIce.MassiveMultiplier.MassZeroDuality.hasStrongType_two_kernelConvolution_massZeroAdjointB2A2_zero

#check @SquareIce.MassiveMultiplier.MassZeroDuality.Client.massZeroAdjoint_symbol_is_literal_paper_conjugate
#check @SquareIce.MassiveMultiplier.MassZeroDuality.Client.massZero_dual_delta_convolution
#check @SquareIce.MassiveMultiplier.MassZeroDuality.Client.massZero_dual_unit_delta_output
#check @SquareIce.MassiveMultiplier.MassZeroDuality.Client.massZero_delta_adjoint_delta_pairing
#check @SquareIce.MassiveMultiplier.MassZeroDuality.Client.massZero_dual_raw_strong_two_endpoint

#print axioms SquareIce.MassiveMultiplier.MassZeroDuality.massZeroAdjointB2A2Kernel_eq_mFourierCoeff
#print axioms SquareIce.MassiveMultiplier.MassZeroDuality.massZeroB2A2MultiplierOperator_adjoint_single
#print axioms SquareIce.MassiveMultiplier.MassZeroDuality.kernelConvolution_massZeroAdjointB2A2_eq
#print axioms SquareIce.MassiveMultiplier.MassZeroDuality.inner_massZeroB2A2MultiplierOperator_single_right
#print axioms SquareIce.MassiveMultiplier.MassZeroDuality.hasStrongType_two_kernelConvolution_massZeroAdjointB2A2_zero
#print axioms SquareIce.MassiveMultiplier.MassZeroDuality.Client.massZeroAdjoint_symbol_is_literal_paper_conjugate
#print axioms SquareIce.MassiveMultiplier.MassZeroDuality.Client.massZero_dual_delta_convolution
#print axioms SquareIce.MassiveMultiplier.MassZeroDuality.Client.massZero_delta_adjoint_delta_pairing
#print axioms SquareIce.MassiveMultiplier.MassZeroDuality.Client.massZero_dual_raw_strong_two_endpoint

open Lean Elab Command

/-- Audit every declaration attributed to the two new modules.  The
`const2ModIdx` inventory includes compiler-generated companions and canonical
private names; disabling exporting exposes their full signatures as well. -/
elab "audit_mass_zero_duality_module " mod:ident : command => do
  let env ← getEnv
  let some index := env.getModuleIdx? mod.getId
    | throwError "Module is not imported: {mod.getId}"
  let declarations := (env.const2ModIdx.toArray.filterMap fun (name, source) =>
    if source == index then some name else none).qsort (fun a b => a.toString < b.toString)
  if declarations.isEmpty then throwError "Module has no declarations: {mod.getId}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in declarations do
    if let some info := (env.setExporting false).find? declaration then
      logInfo m!"SIGNATURE @{declaration} : {info.type}"
    let axioms ← collectAxioms declaration
    unless axioms.all allowed.contains do
      throwError "{declaration} depends on forbidden axioms: {axioms.toList}"
    if axioms.isEmpty then
      logInfo m!"AXIOMS {declaration}: none"
    else
      logInfo m!"AXIOMS {declaration}: {axioms.toList}"
  logInfo m!"Audited {declarations.size} declarations in {mod.getId}"

audit_mass_zero_duality_module SquareIce.Analysis.B2A2MassZeroDuality
audit_mass_zero_duality_module SquareIce.Analysis.B2A2MassZeroDualityClient
