/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import SquareIce.TorusLimit.FiniteComponentFlipDLR
import SquareIce.Components.NativeJointComponentDLR
import SquareIce.TorusLimit.ZeroWindingAEPhaseCellTranspose

/-!
# Actual two-torus clients for finite component-flip transport

The positive client uses the genuine uniform zero-winding two-torus law and a
nonempty flat singleton sector. The negative client refutes the full per-seed
native-flip family for the corresponding actual stationary finite-volume
model. It says nothing about the intended full-plane weak limit.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.FiniteComponentFlipDLR.Client

open TorusLimit FlatStar FiniteComponentFlipDLR InfiniteVolume
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR

noncomputable section

local instance clientZeroWindingNonempty : Nonempty (ZeroWindingEnvironment 2) :=
  zeroWindingEnvironment_nonempty 0

/-- One genuine odd face on the two-torus. -/
def clientSeed : Lattice := (1, 0)

lemma oddFace_clientSeed : OddFace clientSeed := by
  norm_num [clientSeed, OddFace, Int.odd_iff]

/-- A one-mark flat family, not an auxiliary sign orbit. -/
def clientSeeds : Unit → Lattice := fun _ => clientSeed

lemma clientOdd (i : Unit) : OddFace (clientSeeds i) := oddFace_clientSeed

lemma clientSeparated : Pairwise (fun i j : Unit =>
    vertexMod 2 (clientSeeds i) ≠ vertexMod 2 (clientSeeds j)) := by
  intro i j hij
  exact False.elim (hij (Subsingleton.elim i j))

/-- The flat-odd two-torus configuration belongs to this exact flat-family
subtype; in particular all sign fibres and the conditioning event are
nonempty. -/
local instance clientFlatFamilyNonempty :
    Nonempty (FlatFamilyEnvironment 2 clientSeeds) := by
  apply nonempty_flatFamilyEnvironment_flatOdd 1 clientSeeds clientOdd
  exact clientSeparated

/-- Positive actual finite Gibbs conditioning denominator on the two-torus. -/
theorem two_flatFamily_conditioning_pos :
    0 < (zeroWindingMeasure 2).real
      {ω | FlatFamilyCertificateAt 2 (zeroWindingHeight ω).1.1 clientSeeds} :=
  zeroWindingMeasure_flatFamily_pos 2 clientSeeds

/-- The period-residue flip preserves the exact normalized conditional
finite-volume law on this genuine nonempty sector. -/
theorem two_measurePreserving_periodized_flatFamilyFlip :
    MeasurePreserving (flatFamilyFlipEquiv 2 clientSeeds ())
      (PMF.uniformOfFintype (FlatFamilyEnvironment 2 clientSeeds)).toMeasure
      (PMF.uniformOfFintype (FlatFamilyEnvironment 2 clientSeeds)).toMeasure :=
  measurePreserving_flatFamilyFlip 2 clientSeeds ()

/-- The full family of single-seed native flip invariances required by
`coherentE3Input_of_all_native_flips` is false for the actual stationary
zero-winding two-torus model. This finite counterexample does not refute the
separate intended full-plane law. -/
theorem two_not_all_nativeFlips :
    ¬ (∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2)
        (zeroWindingFiniteVolumeStationaryModel 2).π
        (zeroWindingFiniteVolumeStationaryModel 2).π) := by
  intro h
  have hi := h ⟨clientSeed, oddFace_clientSeed⟩
  apply not_measurePreserving_boundedComponentFlip_zeroWindingMeasure
    1 oddFace_clientSeed
  simpa only [zeroWindingFiniteVolumeStationaryModel_pi] using hi

/-- At the actual flat-odd two-torus witness, one native flip gives height
`-1` at the flipped face and height `1` at its horizontal period translate. -/
theorem two_nativeFlip_period_values :
    normalizedHeight
        (boundedComponentFlip clientSeed oddFace_clientSeed
          (periodicLift (flatOddSample 1).1)) clientSeed = -1 ∧
      normalizedHeight
        (boundedComponentFlip clientSeed oddFace_clientSeed
          (periodicLift (flatOddSample 1).1)) (clientSeed + (2, 0)) = 1 := by
  constructor
  · rw [boundedComponentFlip_flatOddSample_apply 1 oddFace_clientSeed,
      if_pos rfl, flatOddHeight_apply,
      if_neg (not_evenFace_of_oddFace oddFace_clientSeed)]
  · have hother : clientSeed + (2, 0) ≠ clientSeed := by
      norm_num [clientSeed]
    have hodd : OddFace (clientSeed + (2, 0)) := by
      norm_num [clientSeed, OddFace, Int.odd_iff]
    rw [boundedComponentFlip_flatOddSample_apply 1 oddFace_clientSeed,
      if_neg hother, flatOddHeight_apply,
      if_neg (not_evenFace_of_oddFace hodd)]

end

end SquareIce.TorusLimit.FiniteComponentFlipDLR.Client

#check @SquareIce.TorusLimit.FiniteComponentFlipDLR.uniformPmfMeasure_real_pos_of_nonempty
#check @SquareIce.TorusLimit.FiniteComponentFlipDLR.zeroWindingMeasure_flatFamily_pos
#check @SquareIce.TorusLimit.FiniteComponentFlipDLR.measurePreserving_flatFamilyFlip
#check @SquareIce.TorusLimit.FiniteComponentFlipDLR.map_periodicLift_flatFamilyFlip
#check @SquareIce.TorusLimit.FiniteComponentFlipDLR.normalizedHeight_boundedComponentFlip_flatStar_apply
#check @SquareIce.TorusLimit.FiniteComponentFlipDLR.boundedComponentFlip_flatOddSample_ne_periodicLift
#check @SquareIce.TorusLimit.FiniteComponentFlipDLR.not_measurePreserving_boundedComponentFlip_zeroWindingMeasure
#check @SquareIce.TorusLimit.FiniteComponentFlipDLR.Client.two_flatFamily_conditioning_pos
#check @SquareIce.TorusLimit.FiniteComponentFlipDLR.Client.two_measurePreserving_periodized_flatFamilyFlip
#check @SquareIce.TorusLimit.FiniteComponentFlipDLR.Client.two_not_all_nativeFlips
#check @SquareIce.TorusLimit.FiniteComponentFlipDLR.Client.two_nativeFlip_period_values

#print axioms SquareIce.TorusLimit.FiniteComponentFlipDLR.uniformPmfMeasure_real_pos_of_nonempty
#print axioms SquareIce.TorusLimit.FiniteComponentFlipDLR.zeroWindingMeasure_flatFamily_pos
#print axioms SquareIce.TorusLimit.FiniteComponentFlipDLR.measurePreserving_flatFamilyFlip
#print axioms SquareIce.TorusLimit.FiniteComponentFlipDLR.map_periodicLift_flatFamilyFlip
#print axioms SquareIce.TorusLimit.FiniteComponentFlipDLR.normalizedHeight_boundedComponentFlip_flatStar_apply
#print axioms SquareIce.TorusLimit.FiniteComponentFlipDLR.boundedComponentFlip_flatOddSample_ne_periodicLift
#print axioms SquareIce.TorusLimit.FiniteComponentFlipDLR.not_measurePreserving_boundedComponentFlip_zeroWindingMeasure
#print axioms SquareIce.TorusLimit.FiniteComponentFlipDLR.Client.two_flatFamily_conditioning_pos
#print axioms SquareIce.TorusLimit.FiniteComponentFlipDLR.Client.two_measurePreserving_periodized_flatFamilyFlip
#print axioms SquareIce.TorusLimit.FiniteComponentFlipDLR.Client.two_not_all_nativeFlips
#print axioms SquareIce.TorusLimit.FiniteComponentFlipDLR.Client.two_nativeFlip_period_values
