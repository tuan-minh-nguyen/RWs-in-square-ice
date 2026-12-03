import SquareIce.Analysis.O2NativeCelwideJordanFaceConnectivity

set_option warningAsError true

open scoped BigOperators ENNReal ProbabilityTheory InnerProductSpace
open MeasureTheory Filter Set Classical
open SquareIce Components InfiniteVolume TorusLimit
open SquareIce.Analysis.O2NativeCelwideTwoCircuit
open ComponentBandBridge ComponentBandBridge.ComponentNormalized

#check JordanInside
#check JordanOutside
#check JordanInsideStep
#check JordanOutsideStep
#check componentFacePathCarrier
#check componentFacePathCarrier_refl
#check componentFacePathCarrier_tail
#check exists_componentFacePath_carrier_of_reflTransGen
#check jordanOutside_of_mem_circuit
#check insidePath_two_of_circuitDiagonal
#check outsidePath_two_of_circuitDiagonal
#check insidePath_of_mem_circuit
#check outsidePath_of_mem_circuit
#check insidePath_of_jordanInside
#check outsidePath_of_jordanOutside
#check exists_outsidePath_beyond_centeredFaceBox
#check exists_componentFacePath_jordanInside
#check exists_componentFacePath_jordanOutside
#check exists_componentFacePath_jordanOutside_beyond_centeredFaceBox

example {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u z : Lattice}
    (hu : JordanInside C u) (hz : JordanInside C z) :
    ∃ p : ComponentFacePath u z, ∀ w ∈ componentFacePathCarrier p, JordanInside C w :=
  exists_componentFacePath_jordanInside C hu hz

example {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {u seed : Lattice}
    (hu : JordanOutside C u) (R : ℕ) :
    ∃ z, z ∉ centeredFaceBox seed R ∧
      ∃ p : ComponentFacePath u z,
        ∀ w ∈ componentFacePathCarrier p, JordanOutside C w :=
  exists_componentFacePath_jordanOutside_beyond_centeredFaceBox C hu R

#print axioms insidePath_two_of_circuitDiagonal
#print axioms outsidePath_two_of_circuitDiagonal
#print axioms insidePath_of_jordanInside
#print axioms outsidePath_of_jordanOutside
#print axioms exists_outsidePath_beyond_centeredFaceBox
#print axioms exists_componentFacePath_jordanInside
#print axioms exists_componentFacePath_jordanOutside
#print axioms exists_componentFacePath_jordanOutside_beyond_centeredFaceBox
