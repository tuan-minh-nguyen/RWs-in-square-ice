import SquareIce.InfiniteVolume.PhaseZeroEvenExtensionClient

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge

open SquareIce SquareIce.Environment SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral

#check @evenAnchorExtension
#check @evenAnchorExtension_zero
#check @evenAnchorExtension_self
#check @evenAnchorExtension_translate_even
#check @evenAnchorExtensionField
#check @evenAnchorExtensionField_zero
#check @evenAnchorExtensionField_self
#check @phaseFieldOfEven
#check @phaseZeroEvenField
#check @scalarBoundedCovariantField
#check @ae_scalar_eq_phaseZero_of_faceAgreement
#check @ae_phaseOne_eq_phaseZero_of_faceAgreement
#check @ae_phaseZero_covariant_of_phaseOne_eq_zero
#check @ae_nativePhaseOne_eq_unphased_of_faceAgreement
#check @phaseFieldOfEven_zero_apply
#check @phaseFieldOfEven_one_apply

#print axioms evenAnchorExtension
#print axioms evenAnchorExtension_zero
#print axioms evenAnchorExtension_self
#print axioms evenAnchorExtension_translate_even
#print axioms evenAnchorExtensionField
#print axioms evenAnchorExtensionField_zero
#print axioms evenAnchorExtensionField_self
#print axioms phaseFieldOfEven
#print axioms phaseZeroEvenField
#print axioms scalarBoundedCovariantField
#print axioms ae_scalar_eq_phaseZero_of_faceAgreement
#print axioms ae_phaseOne_eq_phaseZero_of_faceAgreement
#print axioms ae_phaseZero_covariant_of_phaseOne_eq_zero
#print axioms ae_nativePhaseOne_eq_unphased_of_faceAgreement
#print axioms phaseFieldOfEven_zero_apply
#print axioms phaseFieldOfEven_one_apply

noncomputable section

example (D : StationaryModel) (G : FiniteRangeFaceField)
    (F : BoundedCovariantPhaseFaceField) (A : PhaseZeroScalarFaceAgreement D G F)
    (x : Lattice) :
    ∀ᵐ ω ∂D.π, F.toFun 1 ω x = F.toFun 0 ω x :=
  ae_phaseOne_eq_phaseZero_of_faceAgreement D G F A x

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge

namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client

open SquareIce SquareIce.Environment SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.FiniteOrbitExample
open SquareIce.Environment.Torus

#check @finiteOrbitNormalizedEvenField
#check @finiteOrbitNormalizedPhaseField
#check @finiteOrbitNormalizedEvenField_zero
#check @finiteOrbitNormalizedEvenField_anchor
#check @finiteOrbitNormalizedPhaseField_zero_anchor
#check @finiteOrbitNormalizedPhaseField_one_anchor
#check @translate_sampleEnv_mod
#check @normalizedValue_eq_zero_of_nonSingleton_at
#check @normalizedValue_origin_sampleEnv
#check @normalizedValue_anchor_sample01_ne_zero
#check @orbitUniform_sample01_singleton_ne_zero
#check @not_ae_phaseOne_eq_phaseZero_anchor
#check @no_finiteRangeScalarFaceAgreement

#print axioms finiteOrbitNormalizedEvenField
#print axioms finiteOrbitNormalizedPhaseField
#print axioms finiteOrbitNormalizedEvenField_zero
#print axioms finiteOrbitNormalizedEvenField_anchor
#print axioms finiteOrbitNormalizedPhaseField_zero_anchor
#print axioms finiteOrbitNormalizedPhaseField_one_anchor
#print axioms translate_sampleEnv_mod
#print axioms normalizedValue_eq_zero_of_nonSingleton_at
#print axioms normalizedValue_origin_sampleEnv
#print axioms normalizedValue_anchor_sample01_ne_zero
#print axioms orbitUniform_sample01_singleton_ne_zero
#print axioms not_ae_phaseOne_eq_phaseZero_anchor
#print axioms no_finiteRangeScalarFaceAgreement

noncomputable section

example (G : FiniteRangeFaceField) (A : PhaseZeroScalarFaceAgreement model G
    finiteOrbitNormalizedPhaseField) : False :=
  (no_finiteRangeScalarFaceAgreement G).false A

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client
