import SquareIce.TorusLimit.Bridge.CommonLimitAperiodicity
import Lean

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open Lean Elab Command

-- Resolve the internal names of the private helpers for the same audit.
elab "audit_private_decl " mod:ident decl:ident : command => do
  let id := mkIdent (mkPrivateNameCore mod.getId decl.getId)
  elabCommand (← `(#check @$id))
  elabCommand (← `(#print axioms $id))

audit_private_decl SquareIce.TorusLimit.Entropy.PositiveBoxEntropy
  SquareIce.TorusLimit.Entropy.halfBoxIndex
audit_private_decl SquareIce.TorusLimit.Entropy.PositiveBoxEntropy
  SquareIce.TorusLimit.Entropy.evenBoxSite
audit_private_decl SquareIce.TorusLimit.Entropy.PositiveBoxEntropy
  SquareIce.TorusLimit.Entropy.halfBoxIndex_evenBoxSite
audit_private_decl SquareIce.TorusLimit.Entropy.PositiveBoxEntropy
  SquareIce.TorusLimit.Entropy.coloringOfEvenBoxChoices
audit_private_decl SquareIce.TorusLimit.Entropy.PositiveBoxEntropy
  SquareIce.TorusLimit.Entropy.coloringOfEvenBoxChoices_injective
#check @SquareIce.TorusLimit.Entropy.pow_le_card_boxColoring
#print axioms SquareIce.TorusLimit.Entropy.pow_le_card_boxColoring
#check @SquareIce.TorusLimit.Entropy.log_two_div_four_le_boxEntropyRatio
#print axioms SquareIce.TorusLimit.Entropy.log_two_div_four_le_boxEntropyRatio
#check @SquareIce.TorusLimit.Entropy.boxTopologicalEntropy_pos
#print axioms SquareIce.TorusLimit.Entropy.boxTopologicalEntropy_pos

#check @SquareIce.TorusLimit.Entropy.HasBoxPeriod
#print axioms SquareIce.TorusLimit.Entropy.HasBoxPeriod
#check @SquareIce.TorusLimit.Entropy.periodicBoxColorings
#print axioms SquareIce.TorusLimit.Entropy.periodicBoxColorings
#check @SquareIce.TorusLimit.Entropy.mem_periodicBoxColorings
#print axioms SquareIce.TorusLimit.Entropy.mem_periodicBoxColorings
audit_private_decl SquareIce.TorusLimit.Entropy.PeriodicBoxCount
  SquareIce.TorusLimit.Entropy.boundaryStrips
audit_private_decl SquareIce.TorusLimit.Entropy.PeriodicBoxCount
  SquareIce.TorusLimit.Entropy.card_boundaryStrips_le
audit_private_decl SquareIce.TorusLimit.Entropy.PeriodicBoxCount
  SquareIce.TorusLimit.Entropy.mem_boundaryStrips_of_sub_notMem
audit_private_decl SquareIce.TorusLimit.Entropy.PeriodicBoxCount
  SquareIce.TorusLimit.Entropy.periodRank
audit_private_decl SquareIce.TorusLimit.Entropy.PeriodicBoxCount
  SquareIce.TorusLimit.Entropy.periodRank_sub_lt
audit_private_decl SquareIce.TorusLimit.Entropy.PeriodicBoxCount
  SquareIce.TorusLimit.Entropy.restrictToBoundaryStrips
audit_private_decl SquareIce.TorusLimit.Entropy.PeriodicBoxCount
  SquareIce.TorusLimit.Entropy.eq_of_restrictToBoundaryStrips_eq
#check @SquareIce.TorusLimit.Entropy.card_periodicBoxColorings_le
#print axioms SquareIce.TorusLimit.Entropy.card_periodicBoxColorings_le

#check @SquareIce.TorusLimit.FiniteEntropy.probabilityEntropy_le_of_card_le_of_le_measureReal
#print axioms SquareIce.TorusLimit.FiniteEntropy.probabilityEntropy_le_of_card_le_of_le_measureReal
audit_private_decl SquareIce.TorusLimit.CommonLimit.PeriodicColoringEntropy
  SquareIce.TorusLimit.M7.boxRestriction_mem_periodicBoxColorings
#check @SquareIce.TorusLimit.M7.measure_fixedColorings_eq_zero_of_isMaxEntropyColoringLaw
#print axioms SquareIce.TorusLimit.M7.measure_fixedColorings_eq_zero_of_isMaxEntropyColoringLaw
#check @SquareIce.TorusLimit.M7.ae_no_translation_period_of_isMaxEntropyColoringLaw
#print axioms SquareIce.TorusLimit.M7.ae_no_translation_period_of_isMaxEntropyColoringLaw

audit_private_decl SquareIce.TorusLimit.CommonLimit.NativeAperiodicity
  SquareIce.TorusLimit.M7.nativeColorTranslate_three_nsmul_eq_of_translate_eq
audit_private_decl SquareIce.TorusLimit.CommonLimit.NativeAperiodicity
  SquareIce.TorusLimit.M7.three_nsmul_ne_zero
#check @SquareIce.TorusLimit.M7.measure_fixedEnvironments_eq_zero_of_isMaxEntropyColoringLaw
#print axioms SquareIce.TorusLimit.M7.measure_fixedEnvironments_eq_zero_of_isMaxEntropyColoringLaw
#check @SquareIce.TorusLimit.M7.ae_no_translation_period_of_shifted_maxEntropy
#print axioms SquareIce.TorusLimit.M7.ae_no_translation_period_of_shifted_maxEntropy

#check @SquareIce.TorusLimit.CommonLimit.Bridge.evenBoxIndex_add_one
#print axioms SquareIce.TorusLimit.CommonLimit.Bridge.evenBoxIndex_add_one
#check @SquareIce.TorusLimit.CommonLimit.Bridge.iceEntropyLower
#print axioms SquareIce.TorusLimit.CommonLimit.Bridge.iceEntropyLower
#check @SquareIce.TorusLimit.CommonLimit.Bridge.tendsto_sub_two_mul_log_two_div_sq
#print axioms SquareIce.TorusLimit.CommonLimit.Bridge.tendsto_sub_two_mul_log_two_div_sq
#check @SquareIce.TorusLimit.CommonLimit.Bridge.tendsto_iceEntropyLower_div
#print axioms SquareIce.TorusLimit.CommonLimit.Bridge.tendsto_iceEntropyLower_div
#check @SquareIce.TorusLimit.CommonLimit.Bridge.iceEntropyLower_le_probabilityEntropy
#print axioms SquareIce.TorusLimit.CommonLimit.Bridge.iceEntropyLower_le_probabilityEntropy
#check @SquareIce.TorusLimit.CommonLimit.Bridge.measurePreserving_translate_torusProbability
#print axioms SquareIce.TorusLimit.CommonLimit.Bridge.measurePreserving_translate_torusProbability
#check @SquareIce.TorusLimit.CommonLimit.Bridge.isMaxEntropyColoringLaw_shifted_rectangularLimit
#print axioms SquareIce.TorusLimit.CommonLimit.Bridge.isMaxEntropyColoringLaw_shifted_rectangularLimit

#check @SquareIce.TorusLimit.CommonLimit.Bridge.ae_no_translation_period_rectangularLimit
#print axioms SquareIce.TorusLimit.CommonLimit.Bridge.ae_no_translation_period_rectangularLimit
#check @SquareIce.TorusLimit.CommonLimit.Bridge.ae_no_augmented_translation_period_rectangularLimit
#print axioms SquareIce.TorusLimit.CommonLimit.Bridge.ae_no_augmented_translation_period_rectangularLimit
