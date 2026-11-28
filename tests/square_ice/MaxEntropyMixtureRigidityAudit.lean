import SquareIce.TorusLimit.MaxEntropyMixtureRigidity

/-!
Individual full-signature and axiom audit for every declaration introduced by
`MaxEntropyMixtureRigidity.lean`.
-/

set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

#check @SquareIce.TorusLimit.FiniteEntropy.probabilityMix
#print axioms SquareIce.TorusLimit.FiniteEntropy.probabilityMix

#check @SquareIce.TorusLimit.FiniteEntropy.measureMass_probabilityMix
#print axioms SquareIce.TorusLimit.FiniteEntropy.measureMass_probabilityMix

#check @SquareIce.TorusLimit.FiniteEntropy.weighted_probabilityEntropy_le
#print axioms SquareIce.TorusLimit.FiniteEntropy.weighted_probabilityEntropy_le

#check @SquareIce.TorusLimit.FiniteEntropy.weighted_probabilityEntropy_lt
#print axioms SquareIce.TorusLimit.FiniteEntropy.weighted_probabilityEntropy_lt

#check @SquareIce.TorusLimit.M7.boxLaw_probabilityMix
#print axioms SquareIce.TorusLimit.M7.boxLaw_probabilityMix

#check @SquareIce.TorusLimit.M7.measurePreserving_nativeColorTranslate_probabilityMix
#print axioms SquareIce.TorusLimit.M7.measurePreserving_nativeColorTranslate_probabilityMix

#check @SquareIce.TorusLimit.M7.isMaxEntropyColoringLaw_probabilityMix
#print axioms SquareIce.TorusLimit.M7.isMaxEntropyColoringLaw_probabilityMix

#check @SquareIce.TorusLimit.M7.boxCylinderRestriction
#print axioms SquareIce.TorusLimit.M7.boxCylinderRestriction

#check @SquareIce.TorusLimit.M7.boxCylinderRestriction_comp
#print axioms SquareIce.TorusLimit.M7.boxCylinderRestriction_comp

#check @SquareIce.TorusLimit.M7.exists_box_for_finite_cylinder
#print axioms SquareIce.TorusLimit.M7.exists_box_for_finite_cylinder

#check @SquareIce.TorusLimit.M7.map_boxCylinderRestriction_eq_restrict
#print axioms SquareIce.TorusLimit.M7.map_boxCylinderRestriction_eq_restrict

#check @SquareIce.TorusLimit.M7.finiteCylinderLaw_eq_of_boxLaw_eq
#print axioms SquareIce.TorusLimit.M7.finiteCylinderLaw_eq_of_boxLaw_eq

#check @SquareIce.TorusLimit.M7.probabilityMeasure_eq_of_boxLaw_eq
#print axioms SquareIce.TorusLimit.M7.probabilityMeasure_eq_of_boxLaw_eq

#check @SquareIce.TorusLimit.M7.exists_boxLaw_ne_of_ne
#print axioms SquareIce.TorusLimit.M7.exists_boxLaw_ne_of_ne

#check @SquareIce.TorusLimit.M7.exists_weighted_boxEntropy_lt_of_ne
#print axioms SquareIce.TorusLimit.M7.exists_weighted_boxEntropy_lt_of_ne
