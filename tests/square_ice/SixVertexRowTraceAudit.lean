import SquareIce.SixVertexRowTrace

set_option pp.universes true

namespace SquareIce.Environment.Torus.SixVertexRowTrace

#check @Psi
#check @InterlacedLE
#check @Interlaced
#check @transferMatrix
#check @cnt
#check @orderEmbOfFin_le_iff
#check @cnt_le_card
#check @interlacedLE_iff
#check @interlaced_iff
#check @Interlaced.symm
#check @interlaced_comm
#check @Interlaced.card_eq
#check @interlaced_refl
#check @transferMatrix_apply
#check @transferMatrix_apply_of_ne
#check @transferMatrix_apply_of_not_interlaced
#check @transferMatrix_apply_eq_zero_of_card_ne
#check @transferMatrix_symm
#check @transferMatrix_transpose
#check @transferMatrix_isHermitian
#check @transferMatrix_nonneg
#check @transferMatrix_pos_iff
#check @nxt_castSucc
#check @prv_succ
#check @prv_zero
#check @cnt_zero
#check @cnt_succ
#check @cnt_last
#check @toInt
#check @Flux
#check @rowWeight
#check @rowSum
#check @inDegree_eq_two_iff
#check @prod_ite_vertical
#check @rowWeight_eq
#check @Dd
#check @eFlux
#check @Dd_zero
#check @Dd_succ
#check @Dd_last
#check @Flux.eq_add_Dd
#check @Flux.card_eq
#check @ValidS
#check @hOf
#check @toInt_hOf
#check @flux_hOf
#check @validS_of_flux
#check @hOf_last
#check @hOf_h_last
#check @card_flux_eq
#check @eq_iff_Dd_zero
#check @validS_false_iff
#check @validS_true_iff
#check @interlaced_iff_validS
#check @card_flux
#check @rowSum_eq_transferMatrix
#check @pow_succ_apply_chain
#check @trace_pow_succ_eq_sum_chain
#check @stateRows
#check @stateRowsEquiv
#check @decide_mem_stateRows
#check @sum_prod_rows
#check @sum_weight_mul
#check @Z6V1_eq_sum_chain
#check @prod_prv_eq_prod_nxt
#check @Z6V1_eq_trace
#check @rootPartition_one_one_eq_trace
#check @rootPartition_unit_eq_trace
#check @card_iceEnvironment_eq_trace
#check @weightedExpectation_one_one_eq_trace_quotient

#print axioms Psi
#print axioms InterlacedLE
#print axioms Interlaced
#print axioms transferMatrix
#print axioms cnt
#print axioms orderEmbOfFin_le_iff
#print axioms cnt_le_card
#print axioms interlacedLE_iff
#print axioms interlaced_iff
#print axioms Interlaced.symm
#print axioms interlaced_comm
#print axioms Interlaced.card_eq
#print axioms interlaced_refl
#print axioms transferMatrix_apply
#print axioms transferMatrix_apply_of_ne
#print axioms transferMatrix_apply_of_not_interlaced
#print axioms transferMatrix_apply_eq_zero_of_card_ne
#print axioms transferMatrix_symm
#print axioms transferMatrix_transpose
#print axioms transferMatrix_isHermitian
#print axioms transferMatrix_nonneg
#print axioms transferMatrix_pos_iff
#print axioms nxt_castSucc
#print axioms prv_succ
#print axioms prv_zero
#print axioms cnt_zero
#print axioms cnt_succ
#print axioms cnt_last
#print axioms toInt
#print axioms Flux
#print axioms rowWeight
#print axioms rowSum
#print axioms inDegree_eq_two_iff
#print axioms prod_ite_vertical
#print axioms rowWeight_eq
#print axioms Dd
#print axioms eFlux
#print axioms Dd_zero
#print axioms Dd_succ
#print axioms Dd_last
#print axioms Flux.eq_add_Dd
#print axioms Flux.card_eq
#print axioms ValidS
#print axioms hOf
#print axioms toInt_hOf
#print axioms flux_hOf
#print axioms validS_of_flux
#print axioms hOf_last
#print axioms hOf_h_last
#print axioms card_flux_eq
#print axioms eq_iff_Dd_zero
#print axioms validS_false_iff
#print axioms validS_true_iff
#print axioms interlaced_iff_validS
#print axioms card_flux
#print axioms rowSum_eq_transferMatrix
#print axioms pow_succ_apply_chain
#print axioms trace_pow_succ_eq_sum_chain
#print axioms stateRows
#print axioms stateRowsEquiv
#print axioms decide_mem_stateRows
#print axioms sum_prod_rows
#print axioms sum_weight_mul
#print axioms Z6V1_eq_sum_chain
#print axioms prod_prv_eq_prod_nxt
#print axioms Z6V1_eq_trace
#print axioms rootPartition_one_one_eq_trace
#print axioms rootPartition_unit_eq_trace
#print axioms card_iceEnvironment_eq_trace
#print axioms weightedExpectation_one_one_eq_trace_quotient

end SquareIce.Environment.Torus.SixVertexRowTrace
