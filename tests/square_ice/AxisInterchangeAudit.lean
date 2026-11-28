import SquareIce
import SquareIce.Analysis.AxisInterchange
import SquareIce.Analysis.AxisInterchangeClient

/-! Full-root signature and axiom audit for every declaration added here. -/

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

/- Audit 1: `SquareIce.Analysis.AxisInterchange.swapPoint_swapPoint`. -/
#check @SquareIce.Analysis.AxisInterchange.swapPoint_swapPoint
#print axioms SquareIce.Analysis.AxisInterchange.swapPoint_swapPoint

/- Audit 2: `SquareIce.Analysis.AxisInterchange.swapPoint_step`. -/
#check @SquareIce.Analysis.AxisInterchange.swapPoint_step
#print axioms SquareIce.Analysis.AxisInterchange.swapPoint_step

/- Audit 3: `SquareIce.Analysis.AxisInterchange.swapPoint_neg`. -/
#check @SquareIce.Analysis.AxisInterchange.swapPoint_neg
#print axioms SquareIce.Analysis.AxisInterchange.swapPoint_neg

/- Audit 4: `SquareIce.Analysis.AxisInterchange.transpose_translate`. -/
#check @SquareIce.Analysis.AxisInterchange.transpose_translate
#print axioms SquareIce.Analysis.AxisInterchange.transpose_translate

/- Audit 5: `SquareIce.Analysis.AxisInterchange.translate_transpose`. -/
#check @SquareIce.Analysis.AxisInterchange.translate_transpose
#print axioms SquareIce.Analysis.AxisInterchange.translate_transpose

/- Audit 6: `SquareIce.Analysis.AxisInterchange.arrow_transpose`. -/
#check @SquareIce.Analysis.AxisInterchange.arrow_transpose
#print axioms SquareIce.Analysis.AxisInterchange.arrow_transpose

/- Audit 7: `SquareIce.Analysis.AxisInterchange.drift_transpose`. -/
#check @SquareIce.Analysis.AxisInterchange.drift_transpose
#print axioms SquareIce.Analysis.AxisInterchange.drift_transpose

/- Audit 8: `SquareIce.Analysis.AxisInterchange.forwardRate_transpose`. -/
#check @SquareIce.Analysis.AxisInterchange.forwardRate_transpose
#print axioms SquareIce.Analysis.AxisInterchange.forwardRate_transpose

/- Audit 9: `SquareIce.Analysis.AxisInterchange.backwardRate_transpose`. -/
#check @SquareIce.Analysis.AxisInterchange.backwardRate_transpose
#print axioms SquareIce.Analysis.AxisInterchange.backwardRate_transpose

/- Audit 10: `SquareIce.Analysis.AxisInterchange.transposeL`. -/
#check @SquareIce.Analysis.AxisInterchange.transposeL
#print axioms SquareIce.Analysis.AxisInterchange.transposeL

/- Audit 11: `SquareIce.Analysis.AxisInterchange.coeFn_transposeL`. -/
#check @SquareIce.Analysis.AxisInterchange.coeFn_transposeL
#print axioms SquareIce.Analysis.AxisInterchange.coeFn_transposeL

/- Audit 12: `SquareIce.Analysis.AxisInterchange.norm_transposeL`. -/
#check @SquareIce.Analysis.AxisInterchange.norm_transposeL
#print axioms SquareIce.Analysis.AxisInterchange.norm_transposeL

/- Audit 13: `SquareIce.Analysis.AxisInterchange.ae_transpose`. -/
#check @SquareIce.Analysis.AxisInterchange.ae_transpose
#print axioms SquareIce.Analysis.AxisInterchange.ae_transpose

/- Audit 14: `SquareIce.Analysis.AxisInterchange.transposeL_transposeL`. -/
#check @SquareIce.Analysis.AxisInterchange.transposeL_transposeL
#print axioms SquareIce.Analysis.AxisInterchange.transposeL_transposeL

/- Audit 15: `SquareIce.Analysis.AxisInterchange.transposeUnitary`. -/
#check @SquareIce.Analysis.AxisInterchange.transposeUnitary
#print axioms SquareIce.Analysis.AxisInterchange.transposeUnitary

/- Audit 16: `SquareIce.Analysis.AxisInterchange.transposeUnitary_apply`. -/
#check @SquareIce.Analysis.AxisInterchange.transposeUnitary_apply
#print axioms SquareIce.Analysis.AxisInterchange.transposeUnitary_apply

/- Audit 17: `SquareIce.Analysis.AxisInterchange.transposeUnitary_symm_apply`. -/
#check @SquareIce.Analysis.AxisInterchange.transposeUnitary_symm_apply
#print axioms SquareIce.Analysis.AxisInterchange.transposeUnitary_symm_apply

/- Audit 18: `SquareIce.Analysis.AxisInterchange.inner_transposeL`. -/
#check @SquareIce.Analysis.AxisInterchange.inner_transposeL
#print axioms SquareIce.Analysis.AxisInterchange.inner_transposeL

/- Audit 19: `SquareIce.Analysis.AxisInterchange.transposeL_translateL`. -/
#check @SquareIce.Analysis.AxisInterchange.transposeL_translateL
#print axioms SquareIce.Analysis.AxisInterchange.transposeL_translateL

/- Audit 20: `SquareIce.Analysis.AxisInterchange.transposeL_phi`. -/
#check @SquareIce.Analysis.AxisInterchange.transposeL_phi
#print axioms SquareIce.Analysis.AxisInterchange.transposeL_phi

/- Audit 21: `SquareIce.Analysis.AxisInterchange.transposeL_forwardMultiplier`. -/
#check @SquareIce.Analysis.AxisInterchange.transposeL_forwardMultiplier
#print axioms SquareIce.Analysis.AxisInterchange.transposeL_forwardMultiplier

/- Audit 22: `SquareIce.Analysis.AxisInterchange.transposeL_backwardMultiplier`. -/
#check @SquareIce.Analysis.AxisInterchange.transposeL_backwardMultiplier
#print axioms SquareIce.Analysis.AxisInterchange.transposeL_backwardMultiplier

/- Audit 23: `SquareIce.Analysis.AxisInterchange.transposeL_B`. -/
#check @SquareIce.Analysis.AxisInterchange.transposeL_B
#print axioms SquareIce.Analysis.AxisInterchange.transposeL_B

/- Audit 24: `SquareIce.Analysis.AxisInterchange.transposeL_C`. -/
#check @SquareIce.Analysis.AxisInterchange.transposeL_C
#print axioms SquareIce.Analysis.AxisInterchange.transposeL_C

/- Audit 25: `SquareIce.Analysis.AxisInterchange.transposeL_G`. -/
#check @SquareIce.Analysis.AxisInterchange.transposeL_G
#print axioms SquareIce.Analysis.AxisInterchange.transposeL_G

/- Audit 26: `SquareIce.Analysis.AxisInterchange.symmetricPart_transpose`. -/
#check @SquareIce.Analysis.AxisInterchange.symmetricPart_transpose
#print axioms SquareIce.Analysis.AxisInterchange.symmetricPart_transpose

/- Audit 27: `SquareIce.Analysis.AxisInterchange.hInverse_transpose`. -/
#check @SquareIce.Analysis.AxisInterchange.hInverse_transpose
#print axioms SquareIce.Analysis.AxisInterchange.hInverse_transpose

/- Audit 28: `SquareIce.Analysis.AxisInterchange.hMinusEnergy_transpose`. -/
#check @SquareIce.Analysis.AxisInterchange.hMinusEnergy_transpose
#print axioms SquareIce.Analysis.AxisInterchange.hMinusEnergy_transpose

/- Audit 29: `SquareIce.Analysis.AxisInterchange.dualEnergyAtMass_transpose`. -/
#check @SquareIce.Analysis.AxisInterchange.dualEnergyAtMass_transpose
#print axioms SquareIce.Analysis.AxisInterchange.dualEnergyAtMass_transpose

/- Audit 30: `SquareIce.Analysis.AxisInterchange.hMinusEnergy_phi_axisSwap`. -/
#check @SquareIce.Analysis.AxisInterchange.hMinusEnergy_phi_axisSwap
#print axioms SquareIce.Analysis.AxisInterchange.hMinusEnergy_phi_axisSwap

/- Audit 31: `SquareIce.Analysis.AxisInterchange.dualEnergyAtMass_phi_axisSwap`. -/
#check @SquareIce.Analysis.AxisInterchange.dualEnergyAtMass_phi_axisSwap
#print axioms SquareIce.Analysis.AxisInterchange.dualEnergyAtMass_phi_axisSwap

/- Audit 32: `SquareIce.Analysis.AxisInterchange.reversibleEnergy_axisSwap`. -/
#check @SquareIce.Analysis.AxisInterchange.reversibleEnergy_axisSwap
#print axioms SquareIce.Analysis.AxisInterchange.reversibleEnergy_axisSwap

/- Audit 33: `SquareIce.Analysis.AxisInterchange.resolventEquiv_transpose`. -/
#check @SquareIce.Analysis.AxisInterchange.resolventEquiv_transpose
#print axioms SquareIce.Analysis.AxisInterchange.resolventEquiv_transpose

/- Audit 34: `SquareIce.Analysis.AxisInterchange.massiveResponse_transpose`. -/
#check @SquareIce.Analysis.AxisInterchange.massiveResponse_transpose
#print axioms SquareIce.Analysis.AxisInterchange.massiveResponse_transpose

/- Audit 35: `SquareIce.Analysis.AxisInterchange.massiveResponse_phi_axisSwap`. -/
#check @SquareIce.Analysis.AxisInterchange.massiveResponse_phi_axisSwap
#print axioms SquareIce.Analysis.AxisInterchange.massiveResponse_phi_axisSwap

/- Audit 36: `SquareIce.Analysis.AxisInterchangeClient.balanced_transposeUnitary_involution`. -/
#check @SquareIce.Analysis.AxisInterchangeClient.balanced_transposeUnitary_involution
#print axioms SquareIce.Analysis.AxisInterchangeClient.balanced_transposeUnitary_involution

/- Audit 37: `SquareIce.Analysis.AxisInterchangeClient.balanced_transposeL_phi_zero`. -/
#check @SquareIce.Analysis.AxisInterchangeClient.balanced_transposeL_phi_zero
#print axioms SquareIce.Analysis.AxisInterchangeClient.balanced_transposeL_phi_zero

/- Audit 38: `SquareIce.Analysis.AxisInterchangeClient.balanced_transposeL_phi_one`. -/
#check @SquareIce.Analysis.AxisInterchangeClient.balanced_transposeL_phi_one
#print axioms SquareIce.Analysis.AxisInterchangeClient.balanced_transposeL_phi_one

/- Audit 39: `SquareIce.Analysis.AxisInterchangeClient.balanced_generator_transpose`. -/
#check @SquareIce.Analysis.AxisInterchangeClient.balanced_generator_transpose
#print axioms SquareIce.Analysis.AxisInterchangeClient.balanced_generator_transpose

/- Audit 40: `SquareIce.Analysis.AxisInterchangeClient.balanced_symmetricPart_transpose`. -/
#check @SquareIce.Analysis.AxisInterchangeClient.balanced_symmetricPart_transpose
#print axioms SquareIce.Analysis.AxisInterchangeClient.balanced_symmetricPart_transpose

/- Audit 41: `SquareIce.Analysis.AxisInterchangeClient.balanced_hMinusEnergy_phi_zero_one`. -/
#check @SquareIce.Analysis.AxisInterchangeClient.balanced_hMinusEnergy_phi_zero_one
#print axioms SquareIce.Analysis.AxisInterchangeClient.balanced_hMinusEnergy_phi_zero_one

/- Audit 42: `SquareIce.Analysis.AxisInterchangeClient.balanced_dualEnergyAtMass_phi_zero_one`. -/
#check @SquareIce.Analysis.AxisInterchangeClient.balanced_dualEnergyAtMass_phi_zero_one
#print axioms SquareIce.Analysis.AxisInterchangeClient.balanced_dualEnergyAtMass_phi_zero_one

/- Audit 43: `SquareIce.Analysis.AxisInterchangeClient.balanced_reversibleEnergy_zero_one`. -/
#check @SquareIce.Analysis.AxisInterchangeClient.balanced_reversibleEnergy_zero_one
#print axioms SquareIce.Analysis.AxisInterchangeClient.balanced_reversibleEnergy_zero_one

/- Audit 44: `SquareIce.Analysis.AxisInterchangeClient.balanced_massiveResponse_phi_zero_one`. -/
#check @SquareIce.Analysis.AxisInterchangeClient.balanced_massiveResponse_phi_zero_one
#print axioms SquareIce.Analysis.AxisInterchangeClient.balanced_massiveResponse_phi_zero_one
