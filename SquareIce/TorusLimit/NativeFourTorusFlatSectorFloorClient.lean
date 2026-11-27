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

import SquareIce.TorusLimit.NativeFourTorusFlatSectorFloor
import SquareIce.TorusLimit.FlatFamilySignsClient

/-!
# Nonvacuous clients of the exact four-torus flat-sector mass

The exact index-one mass is transported to the literal `FlatFamilyEvent` API.
Each physical sign pair has conditional probability `1/4`, and all four sign
probabilities sum to one.  A separate application of the actual finite
native-flip bridge transports every complete signed event on its
residue-unique family-coordinate window.

The last statement is a restricted preimage identity.  It is not global
fixed-torus native-flip invariance, an eventual mass floor, or a weak-limit
statement.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeFourTorusFlatSectorFloor.Client

open InfiniteVolume EnvironmentCompact FlatStar
open SquareIce.TorusLimit
open SquareIce.TorusLimit.NativeTwoTorusFlatSectorFloor
open SquareIce.TorusLimit.NativeFourTorusFlatSectorFloor
open SquareIce.TorusLimit.NativeFlatFamilyLimitFlip
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR

noncomputable section

open Classical

local instance zeroWindingFourNonempty : Nonempty (ZeroWindingEnvironment 4) :=
  zeroWindingEnvironment_nonempty 1

/-- The actual two-mark family used in the index-one computation. -/
def seeds : Bool → Lattice := pairFlatSeeds east north

lemma oddFace_seeds (i : Bool) : OddFace (seeds i) := by
  cases i
  · exact oddFace_north
  · exact oddFace_east

lemma flatFamilyEvent_four : FlatFamilyEvent seeds = FlatPairEvent east north :=
  flatFamilyEvent_pair east north

lemma flatFamilySignedEvent_four (s : Bool → Bool) :
    FlatFamilySignedEvent seeds s = FlatSignedEvent east north s :=
  flatFamilySignedEvent_pair east north s

/-- The finite family certificate is the original two-star certificate. -/
lemma finiteFlatFamilyEvent_pair (n : ℕ) [NeZero n] (x y : Lattice) :
    FiniteFlatFamilyEvent n (pairFlatSeeds x y) = FiniteFlatPairEvent n x y := by
  ext ω
  change FlatFamilyCertificateAt n (normalizedHeight ω) (pairFlatSeeds x y) ↔
    FlatPairAtHeight (normalizedHeight ω) x y ∧ vertexMod n x ≠ vertexMod n y
  constructor
  · rintro ⟨hf, hp⟩
    refine ⟨⟨hf true, hf false⟩, ?_⟩
    exact hp (show true ≠ false by decide)
  · rintro ⟨⟨hx, hy⟩, hxy⟩
    constructor
    · intro i
      cases i
      · exact hy
      · exact hx
    · intro i j hij
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact hxy.symm
      · exact hxy
      · exact (hij rfl).elim

lemma finiteFlatFamilyEvent_four :
    FiniteFlatFamilyEvent 4 seeds = FlatFamilyEvent seeds := by
  change FiniteFlatFamilyEvent 4 (pairFlatSeeds east north) =
    FlatFamilyEvent (pairFlatSeeds east north)
  rw [finiteFlatFamilyEvent_pair, finiteFlatPairEvent_four, flatFamilyEvent_pair]

/-- The literal flat-family event has exact finite-volume mass `164 / 495`. -/
theorem measureReal_zeroWindingProbability_one_flatFamily :
    (zeroWindingProbability 1 : Measure Environment).real
      (FlatFamilyEvent seeds) = 164 / 495 := by
  rw [flatFamilyEvent_four]
  exact measureReal_zeroWindingProbability_one_flatPair

/-- Every literal complete physical sign pair has exact mass `41 / 495`. -/
theorem measureReal_zeroWindingProbability_one_flatFamilySigned
    (s : Bool → Bool) :
    (zeroWindingProbability 1 : Measure Environment).real
      (FlatFamilySignedEvent seeds s) = 41 / 495 := by
  rw [flatFamilySignedEvent_four]
  exact measureReal_zeroWindingProbability_one_flatSigned s

/-- The four unnormalized sign-sector masses add to the unsigned mass. -/
theorem sum_measureReal_zeroWindingProbability_one_flatFamilySigned :
    (∑ s : Bool → Bool, (zeroWindingProbability 1 : Measure Environment).real
      (FlatFamilySignedEvent seeds s)) = 164 / 495 := by
  simp_rw [measureReal_zeroWindingProbability_one_flatFamilySigned]
  norm_num

/-- Conditional on the charged four-torus flat pair, every physical sign pair
has probability exactly `1/4`. -/
theorem cond_zeroWindingProbability_one_flatFamilySigned (s : Bool → Bool) :
    (((zeroWindingProbability 1 : Measure Environment))[|
      FlatFamilyEvent seeds]).real (FlatFamilySignedEvent seeds s) = 1 / 4 := by
  let μ : Measure Environment := zeroWindingProbability 1
  have hcommon : MeasurableSet (FlatFamilyEvent seeds) :=
    (isClopen_flatFamilyEvent seeds).1.measurableSet
  have hinter : FlatFamilyEvent seeds ∩ FlatFamilySignedEvent seeds s =
      FlatFamilySignedEvent seeds s := by
    ext ω
    simp only [Set.mem_inter_iff, FlatFamilySignedEvent,
      FlatFamilySignedAtHeight, Set.mem_ofPred_eq]
    tauto
  have hsigned : μ.real (FlatFamilySignedEvent seeds s) = 41 / 495 :=
    measureReal_zeroWindingProbability_one_flatFamilySigned s
  have hflat : μ.real (FlatFamilyEvent seeds) = 164 / 495 :=
    measureReal_zeroWindingProbability_one_flatFamily
  change ((μ[|FlatFamilyEvent seeds]).real
    (FlatFamilySignedEvent seeds s) = 1 / 4)
  simp only [Measure.real_def, ProbabilityTheory.cond_apply hcommon,
    hinter, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (μ (FlatFamilySignedEvent seeds s)).toReal = 41 / 495 at hsigned
  change (μ (FlatFamilyEvent seeds)).toReal = 164 / 495 at hflat
  rw [hsigned, hflat]
  norm_num

/-- The four conditional sign probabilities form a normalized distribution. -/
theorem sum_cond_zeroWindingProbability_one_flatFamilySigned :
    (∑ s : Bool → Bool,
      (((zeroWindingProbability 1 : Measure Environment))[|
        FlatFamilyEvent seeds]).real (FlatFamilySignedEvent seeds s)) = 1 := by
  simp_rw [cond_zeroWindingProbability_one_flatFamilySigned]
  norm_num

/-- The family-coordinate window contains no second representative of the
east residue on the four-torus. -/
lemma familyCoordinates_residueUnique_east (z : Lattice)
    (hz : z ∈ FamilyCoordinates seeds) :
    vertexMod 4 z = vertexMod 4 east → z = east := by
  simp only [FamilyCoordinates, Finset.mem_biUnion, Finset.mem_univ,
    true_and] at hz
  obtain ⟨i, hz⟩ := hz
  cases i <;>
    simp only [StarCoordinates, seeds, pairFlatSeeds, Finset.mem_insert,
      Finset.mem_singleton] at hz
  · rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [vertexMod, east, north] <;> decide
  · rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [vertexMod, east, north] <;> decide

/-- The family-coordinate window determines membership and physical signs of
each complete signed event. -/
lemma flatFamilySigned_congr_on_familyCoordinates {ω η : Environment}
    (s : Bool → Bool)
    (h : ∀ z ∈ FamilyCoordinates seeds,
      normalizedHeight η z = normalizedHeight ω z) :
    η ∈ FlatFamilySignedEvent seeds s ↔ ω ∈ FlatFamilySignedEvent seeds s := by
  unfold FlatFamilySignedEvent FlatFamilySignedAtHeight
  change (FlatFamilyAt (normalizedHeight η) seeds ∧
      PhysicalFamilySignsAt (normalizedHeight η) seeds = s) ↔
    (FlatFamilyAt (normalizedHeight ω) seeds ∧
      PhysicalFamilySignsAt (normalizedHeight ω) seeds = s)
  rw [flatFamilyAt_congr_of_eqOn seeds h,
    physicalFamilySignsAt_congr_of_eqOn seeds h]

lemma flatFamilySigned_inter_flatFamily (s : Bool → Bool) :
    FlatFamilySignedEvent seeds s ∩ FlatFamilyEvent seeds =
      FlatFamilySignedEvent seeds s := by
  ext ω
  simp only [Set.mem_inter_iff, FlatFamilySignedEvent,
    FlatFamilySignedAtHeight, Set.mem_ofPred_eq]
  tauto

/-- **Nonvacuous restricted native-flip transport at index one.**  Flipping
only the east component, the native preimage of every complete physical sign
sector, intersected with the actual flat family, has mass `41 / 495`.

The proof uses the literal finite period-flip/native-flip agreement on
`FamilyCoordinates seeds`.  No assertion is made outside this window or for
arbitrary periodic height lifts. -/
theorem measureReal_zeroWindingProbability_one_nativeFlip_preimage_flatSigned
    (s : Bool → Bool) :
    (zeroWindingProbability 1 : Measure Environment).real
      (boundedComponentFlip east oddFace_east ⁻¹' FlatFamilySignedEvent seeds s ∩
        FlatFamilyEvent seeds) = 41 / 495 := by
  have h := measureReal_zeroWinding_nativeFlip_preimage_inter
    (FamilyCoordinates seeds) (isClopen_flatFamilySignedEvent seeds s)
    (fun ω η heq => flatFamilySigned_congr_on_familyCoordinates s heq)
    seeds true (oddFace_seeds true) familyCoordinates_residueUnique_east
  change (zeroWindingProbability 1 : Measure Environment).real
      (boundedComponentFlip (seeds true) (oddFace_seeds true) ⁻¹'
        FlatFamilySignedEvent seeds s ∩ FiniteFlatFamilyEvent 4 seeds) =
    (zeroWindingProbability 1 : Measure Environment).real
      (FlatFamilySignedEvent seeds s ∩ FiniteFlatFamilyEvent 4 seeds) at h
  rw [finiteFlatFamilyEvent_four, flatFamilySigned_inter_flatFamily,
    measureReal_zeroWindingProbability_one_flatFamilySigned] at h
  simpa [seeds, pairFlatSeeds] using h

/-- In particular, the transported native-preimage event is not vacuous. -/
theorem measureReal_zeroWindingProbability_one_nativeFlip_preimage_flatSigned_pos
    (s : Bool → Bool) :
    0 < (zeroWindingProbability 1 : Measure Environment).real
      (boundedComponentFlip east oddFace_east ⁻¹' FlatFamilySignedEvent seeds s ∩
        FlatFamilyEvent seeds) := by
  rw [measureReal_zeroWindingProbability_one_nativeFlip_preimage_flatSigned]
  norm_num

end

end SquareIce.TorusLimit.NativeFourTorusFlatSectorFloor.Client
