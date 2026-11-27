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

import SquareIce.TorusLimit.NativeFlatFamilyLimitFlip
import SquareIce.TorusLimit.NearestHeightCylinder

/-!
# Four-torus and actual weak-cluster clients of the local native flip bridge

The four-torus client uses a genuinely nonempty flat-family sector and a
window with two distinct residue representatives.  Its measured event asks
for normalized height `1` at the marked odd face, not for membership in the
whole space.  The weak-cluster client uses `exists_zeroWinding_cluster`; it
does not assert that this cluster is the intended DKKLM balanced plane limit.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeFlatFamilyLimitFlip.Client

open InfiniteVolume EnvironmentCompact TorusLimit FlatStar
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open NativeFlatFamilyLimitFlip
open FiniteComponentFlipDLR

noncomputable section

open Classical

local instance clientZeroWindingNonempty : Nonempty (ZeroWindingEnvironment 4) :=
  zeroWindingEnvironment_nonempty 1

/-- One odd face and its first nontrivial horizontal translate on the
four-torus. -/
def clientSeed : Lattice := (1, 0)

def clientSeeds : Unit → Lattice := fun _ => clientSeed

def clientTranslate : Lattice := clientSeed + (2, 0)

def clientWindow : Finset Lattice := {clientSeed, clientTranslate}

lemma oddFace_clientSeed : OddFace clientSeed := by
  norm_num [clientSeed, OddFace, Int.odd_iff]

/-- The two displayed window members are the only possible representatives of
the seed's residue class in that window on the four-torus. -/
lemma clientWindow_residueUnique (z : Lattice) (hz : z ∈ clientWindow) :
    vertexMod 4 z = vertexMod 4 clientSeed → z = clientSeed := by
  simp only [clientWindow, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · intro _heq
    rfl
  · have hne : vertexMod 4 clientTranslate ≠ vertexMod 4 clientSeed := by
      decide
    intro heq
    exact (hne heq).elim

/-- The actual flat-odd four-torus state has the required one-mark flat-family
certificate. -/
lemma flatOddCertificate_four :
    FlatFamilyCertificateAt 4 (zeroWindingHeight (flatOddSample 2)).1.1 clientSeeds := by
  have hh : (zeroWindingHeight (flatOddSample 2)).1.1 = flatOddHeight := by
    rw [← normalizedHeight_periodicLift_eq_zeroWindingHeight,
      normalizedHeight_flatOddSample]
  rw [hh]
  constructor
  · intro i
    cases i
    exact flatStarAt_flatOddHeight oddFace_clientSeed
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))

/-- The flat-odd sample as a member of the real finite flat-family subtype. -/
noncomputable def fourFlatOddFamily : FlatFamilyEnvironment 4 clientSeeds :=
  ⟨flatOddSample 2, flatOddCertificate_four⟩

/-- On the four-torus, the period flip and the native flip agree at both the
marked face and its nontrivial horizontal translate in `clientWindow`.
Elsewhere in the plane they can disagree: this is not global torus invariance. -/
theorem four_periodFlip_eq_nativeFlip_window (z : Lattice) (hz : z ∈ clientWindow) :
    normalizedHeight
        (periodicLift (flipFamily 4 clientSeeds () fourFlatOddFamily).1.1) z =
      normalizedHeight
        (boundedComponentFlip clientSeed oddFace_clientSeed
          (periodicLift (flatOddSample 2).1)) z := by
  exact normalizedHeight_periodFlip_eq_nativeFlip_on (J := clientWindow)
    clientSeeds () oddFace_clientSeed clientWindow_residueUnique fourFlatOddFamily z hz

/-- The exact finite-volume native-preimage equality on the nonconstant event
`normalizedHeight = 1` at the marked face. -/
theorem four_measureReal_nativeFlip_preimage_heightOne :
    (zeroWindingFiniteVolumeMeasure 4).real
        (boundedComponentFlip clientSeed oddFace_clientSeed ⁻¹'
            heightValueCylinder clientSeed 1 ∩ FiniteFlatFamilyEvent 4 clientSeeds) =
      (zeroWindingFiniteVolumeMeasure 4).real
        (heightValueCylinder clientSeed 1 ∩ FiniteFlatFamilyEvent 4 clientSeeds) := by
  have hC : IsClopen (heightValueCylinder clientSeed 1) :=
    isClopen_of_mem_finiteHeightCylinders
      (heightValueCylinder_mem_finiteHeightCylinders clientSeed 1)
  have hlocal : ∀ ω η : Environment, (∀ z ∈ clientWindow,
      normalizedHeight η z = normalizedHeight ω z) →
        (η ∈ heightValueCylinder clientSeed 1 ↔
          ω ∈ heightValueCylinder clientSeed 1) := by
    intro ω η h
    change normalizedHeight η clientSeed = 1 ↔ normalizedHeight ω clientSeed = 1
    rw [h clientSeed (by simp [clientWindow])]
  exact measureReal_zeroWinding_nativeFlip_preimage_inter clientWindow hC hlocal
    clientSeeds () oddFace_clientSeed clientWindow_residueUnique

/-- The nonconstant height-one event on the flat-family sector has strictly
positive mass under the actual uniform zero-winding four-torus law. -/
theorem four_heightOne_flatFamily_real_pos :
    0 < (zeroWindingFiniteVolumeMeasure 4).real
      (heightValueCylinder clientSeed 1 ∩ FiniteFlatFamilyEvent 4 clientSeeds) := by
  have hC : MeasurableSet (heightValueCylinder clientSeed 1) :=
    measurableSet_heightValueCylinder clientSeed 1
  have hF : MeasurableSet (FiniteFlatFamilyEvent 4 clientSeeds) :=
    (isClopen_finiteFlatFamilyEvent 4 clientSeeds).1.measurableSet
  have hmem : periodicLift (flatOddSample 2).1 ∈
      heightValueCylinder clientSeed 1 ∩ FiniteFlatFamilyEvent 4 clientSeeds := by
    constructor
    · change normalizedHeight (periodicLift (flatOddSample 2).1) clientSeed = 1
      rw [normalizedHeight_flatOddSample, flatOddHeight_apply,
        if_neg (not_evenFace_of_oddFace oddFace_clientSeed)]
    · exact (periodicLift_mem_finiteFlatFamilyEvent_iff 4 clientSeeds
        (flatOddSample 2)).mpr flatOddCertificate_four
  have hp := zeroWindingFiniteVolumeMeasure_pos_of_periodicLift_mem 4
    (hC.inter hF) hmem
  rw [Measure.real_def]
  exact ENNReal.toReal_pos (ne_of_gt hp) (measure_ne_top _ _)

/-- Consequently the native-preimage event itself is charged; the equality is
not a vacuous `0 = 0` calculation. -/
theorem four_nativeFlip_preimage_heightOne_real_pos :
    0 < (zeroWindingFiniteVolumeMeasure 4).real
      (boundedComponentFlip clientSeed oddFace_clientSeed ⁻¹'
        heightValueCylinder clientSeed 1 ∩ FiniteFlatFamilyEvent 4 clientSeeds) := by
  rw [four_measureReal_nativeFlip_preimage_heightOne]
  exact four_heightOne_flatFamily_real_pos

/-- There is an actual weak cluster of the native positive-even zero-winding
laws for which the full restricted flat-family law is invariant under the
literal native flip.  No intended-plane identification or sector positivity is
added. -/
theorem exists_zeroWinding_cluster_nativeFlip_flatFamily_law :
    ∃ π : ProbabilityMeasure Environment, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π) ∧
      Measure.map
        (fun ω : FlatFamilyEvent clientSeeds =>
          boundedComponentFlip clientSeed oddFace_clientSeed ω.1)
        (Measure.comap (Subtype.val : FlatFamilyEvent clientSeeds → Environment)
          (π : Measure Environment)) =
        (π : Measure Environment).restrict (FlatFamilyEvent clientSeeds) := by
  obtain ⟨π, φ, hφ, hlim⟩ := exists_zeroWinding_cluster
  have hinj : Function.Injective clientSeeds := fun _ _ _ => Subsingleton.elim _ _
  exact ⟨π, φ, hφ, hlim, map_nativeFlip_flatFamily_of_zeroWinding_cluster
    hφ.tendsto_atTop hlim clientSeeds hinj () oddFace_clientSeed⟩

end

end SquareIce.TorusLimit.NativeFlatFamilyLimitFlip.Client
