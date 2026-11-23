import SquareIce.Components.FourTorusFrozenCertificate

open SquareIce SquareIce.TorusLimit SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData

-- Full explicit types, including every implicit/typeclass premise.
#check @HorizontalUnequalBranch
#check @VerticalUnequalBranch
#check @LastVerticalUnequalBranch
#check @MinusTargetData
#check @frozenPlusBranch
#check @frozenMinusBranch
#check @mem_frozenPlusBranch_iff_dataOf
#check @mem_frozenMinusBranch_iff_dataOf
#check @mem_horizontalUnequalDataList_iff
#check @mem_verticalUnequalDataList_iff
#check @mem_lastVerticalUnequalDataList_iff
#check @frozenPlusBranches_union
#check @frozenMinusBranches_union
#check @card_horizontalFrozenPlus_four
#check @card_horizontalFrozenMinus_four
#check @card_verticalFrozenPlus_four
#check @card_verticalFrozenMinus_four
#check @card_lastVerticalFrozenPlus_four
#check @card_lastVerticalFrozenMinus_four
#check @card_frozenPlus_four
#check @card_frozenMinus_four
#check @card_frozenCylinder_four
#check @card_emptyPlusSet_four

-- Separate-import axiom audit of principal definitions and semantic lemmas.
#print axioms HorizontalUnequalBranch
#print axioms VerticalUnequalBranch
#print axioms LastVerticalUnequalBranch
#print axioms MinusTargetData
#print axioms plusPart
#print axioms minusPart
#print axioms frozenPlusBranch
#print axioms frozenMinusBranch
#print axioms horizontalUnequalDataList
#print axioms verticalUnequalDataList
#print axioms lastVerticalUnequalDataList
#print axioms mem_frozenPlus_height_iff
#print axioms mem_frozenMinus_height_iff
#print axioms mem_frozenPlusBranch_iff_dataOf
#print axioms mem_frozenMinusBranch_iff_dataOf
#print axioms mem_horizontalUnequalDataList_iff
#print axioms mem_verticalUnequalDataList_iff
#print axioms mem_lastVerticalUnequalDataList_iff
#print axioms mem_horizontalUnequalPlusDataList_iff
#print axioms mem_horizontalUnequalMinusDataList_iff
#print axioms mem_verticalUnequalPlusDataList_iff
#print axioms mem_verticalUnequalMinusDataList_iff
#print axioms mem_lastVerticalUnequalPlusDataList_iff
#print axioms mem_lastVerticalUnequalMinusDataList_iff
#print axioms horizontalUnequalPlus_certificate
#print axioms horizontalUnequalMinus_certificate
#print axioms verticalUnequalPlus_certificate
#print axioms verticalUnequalMinus_certificate
#print axioms lastVerticalUnequalPlus_certificate
#print axioms lastVerticalUnequalMinus_certificate
#print axioms horizontalFrozenPlusFourEquiv
#print axioms horizontalFrozenMinusFourEquiv
#print axioms verticalFrozenPlusFourEquiv
#print axioms verticalFrozenMinusFourEquiv
#print axioms lastVerticalFrozenPlusFourEquiv
#print axioms lastVerticalFrozenMinusFourEquiv
#print axioms card_horizontalFrozenPlus_four
#print axioms card_horizontalFrozenMinus_four
#print axioms card_verticalFrozenPlus_four
#print axioms card_verticalFrozenMinus_four
#print axioms card_lastVerticalFrozenPlus_four
#print axioms card_lastVerticalFrozenMinus_four
#print axioms frozenPlusBranches_union
#print axioms frozenMinusBranches_union
#print axioms card_frozenPlus_four
#print axioms card_frozenMinus_four
#print axioms card_frozenCylinder_four
#print axioms card_emptyPlusSet_four
