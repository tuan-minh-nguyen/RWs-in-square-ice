import SquareIce.Components.FourTorusPrunedCertificate

open SquareIce
open SquareIce.TorusLimit
open SquareIce.CrossingFirstMoment
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData

-- Signature fidelity checks for the literal target index map and residual sets.
#check (fourIndices : Unit → ℤ × ℤ)
#check (fourTarget : ℤ × ℤ)
#check (card_legalPlus_four : (legalPlus (n := 4) fourIndices ∅ ()).card = 228)
#check (card_legalMinus_four : (legalMinus (n := 4) fourIndices ∅ ()).card = 228)
#check (card_legalCylinder_four : (legalCylinder (n := 4) fourIndices ∅ ()).card = 456)
#check (mem_prunedData_iff_mem_allData : ∀ d : FourData,
  d ∈ prunedData ↔ d ∈ allData)
#check (mem_legalTargetDataList_iff : ∀ d : FourData,
  d ∈ legalTargetDataList ↔ d ∈ prunedData ∧ LegalTargetData d)
#check (legalPlusFourEquiv :
  {h : TorusHeight 4 // h ∈ legalPlus (n := 4) fourIndices ∅ ()} ≃
    {d : FourData // d ∈ legalPlusDataList.toFinset})

#print axioms SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData.mem_prunedData_iff_mem_allData
#print axioms SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData.torusHeightFourEquiv
#print axioms SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData.legalCenter_four
#print axioms SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData.mem_legalTargetDataList_iff
#print axioms SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData.mem_legalPlus_four_iff_dataOf
#print axioms SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData.legalPlusFourEquiv
#print axioms SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData.legalPlusDataList_certificate
#print axioms SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData.card_legalPlus_four
#print axioms SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData.card_legalMinus_four
#print axioms SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData.fourIndices_orbitSeparated
#print axioms SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData.fourTarget_even
#print axioms SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData.card_legalCylinder_four
#print axioms SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourData.legalCylinder_four_nonempty
