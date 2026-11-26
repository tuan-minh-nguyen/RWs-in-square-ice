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

import SquareIce.Components.ActualFiniteOrbitBand
import SquareIce.TorusLimit.FlatStarRemoteIndependence

/-!
# An exact non-singleton component sign sector

The zero translate of the actual defect four-torus has a four-point
complementary component.  We upgrade the previously proved enclosing set to
an equality by exhibiting the three missing diagonal paths.  More
importantly, the same statement holds on an explicit clopen finite-height
cylinder in the full-plane environment space.  On that cylinder every point
of the literal component has physical spin `-1`; the component is finite and
has cardinality four.

This is a bounded local sign law, not a conditional fair-sign theorem.  It
makes no assertion about arbitrary or nested components, independence of
component signs, a Gibbs/DKKLM law, an infinite-volume sector lower bound, or
a radius tail.  The charged orbit-law client is in the separate client file.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.FiniteOrbitExample

open Components ComponentBandBridge ComponentTranslation InfiniteVolume TorusLimit
open CrossingFirstMoment.OrbitFiniteEnergy
open CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

/-- An open diagonal step depends only on the two even neighbours of its
starting odd face.  This elementary local form is used for both the geometry
and the selected-spin calculation. -/
lemma oddOpenStep_congr_of_eqOn_adjacent {h k : Lattice → ℤ} {v w : Lattice}
    (heq : ∀ u, Adjacent u v → h u = k u) :
    OddOpenStep h v w ↔ OddOpenStep k v w := by
  constructor
  · rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
    refine ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, ?_⟩
    simpa only [evenSpin, heq u huv, heq z hzv] using hs
  · rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
    refine ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, ?_⟩
    simpa only [evenSpin, heq u huv, heq z hzv] using hs

private lemma defect_step_northeast :
    OddOpenStep (sampleHeight (0 : Vertex 4)) seed (2, 1) := by
  change OddOpenStep (sampleHeight (0 : Vertex 4)) seed (seed + (1, 1))
  rw [oddOpenStep_add_one_one_iff odd_seed]
  simp +decide [sampleHeight, translatedHeight, defectHeight, height,
    preHeight, defectData, value, vertexMod, planeRepresentative,
    evenSpin, signPow, seed]

private lemma defect_step_southeast :
    OddOpenStep (sampleHeight (0 : Vertex 4)) seed (2, -1) := by
  change OddOpenStep (sampleHeight (0 : Vertex 4)) seed (seed + (1, -1))
  rw [oddOpenStep_add_one_neg_one_iff odd_seed]
  simp +decide [sampleHeight, translatedHeight, defectHeight, height,
    preHeight, defectData, value, vertexMod, planeRepresentative,
    evenSpin, signPow, seed]

private lemma defect_odd_northeast : OddFace ((2, 1) : Lattice) := by
  change Odd ((2 : ℤ) + 1)
  norm_num

private lemma defect_step_outer :
    OddOpenStep (sampleHeight (0 : Vertex 4)) (2, 1) (3, 0) := by
  change OddOpenStep (sampleHeight (0 : Vertex 4)) (2, 1) ((2, 1) + (1, -1))
  rw [oddOpenStep_add_one_neg_one_iff defect_odd_northeast]
  simp +decide [sampleHeight, translatedHeight, defectHeight, height,
    preHeight, defectData, value, vertexMod, planeRepresentative,
    evenSpin, signPow]

private lemma defect_northeast_mem :
    (2, 1) ∈ complementComponent (sampleHeight (0 : Vertex 4)) seed := by
  exact oddOpenStep_connected defect_step_northeast

private lemma defect_southeast_mem :
    (2, -1) ∈ complementComponent (sampleHeight (0 : Vertex 4)) seed := by
  exact oddOpenStep_connected defect_step_southeast

private lemma defect_outer_mem :
    (3, 0) ∈ complementComponent (sampleHeight (0 : Vertex 4)) seed := by
  exact Relation.EqvGen.trans _ _ _ defect_northeast_mem
    (oddOpenStep_connected defect_step_outer)

/-- The marked component in the zero-translated defect environment is exactly
the previously listed four-point diamond, not merely a subset of it. -/
theorem complementComponent_sampleHeight_zero :
    complementComponent (sampleHeight (0 : Vertex 4)) seed = envelope 0 := by
  apply Set.Subset.antisymm (complementComponent_sampleHeight_subset 0)
  intro w hw
  simp +decide [envelope] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact seed_mem_complementComponent _ _
  · exact defect_southeast_mem
  · exact defect_northeast_mem
  · exact defect_outer_mem

/-- The four adjacent even coordinates potentially occurring in an open
step from `v`. -/
def defectStepCoordinates (v : Lattice) : Finset Lattice :=
  {v + (1, 0), v - (1, 0), v + (0, 1), v - (0, 1)}

/-- The finite normalized-height support of the non-singleton sector: all
four component values together with every adjacent selected-spin value. -/
def defectCoordinates : Finset Lattice :=
  envelope (0 : Vertex 4) ∪ (envelope (0 : Vertex 4)).biUnion defectStepCoordinates

lemma mem_defectCoordinates_of_mem_envelope {v : Lattice}
    (hv : v ∈ envelope (0 : Vertex 4)) : v ∈ defectCoordinates :=
  Finset.mem_union_left _ hv

lemma mem_defectCoordinates_of_mem_envelope_of_adjacent {v u : Lattice}
    (hv : v ∈ envelope (0 : Vertex 4)) (hu : Adjacent u v) :
    u ∈ defectCoordinates := by
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨v, hv, ?_⟩
  rcases hu with rfl | rfl | rfl | rfl <;>
    simp +decide [defectStepCoordinates]

/-- The exact finite-height cylinder on which the four-point geometry and its
physical signs are proved. -/
def defectCylinder : Set Environment :=
  FlatStar.normalizedHeightCylinder defectCoordinates
    {fun z : defectCoordinates => sampleHeight (0 : Vertex 4) z.1}

/-- Membership in the defect cylinder is precisely the displayed finite
height agreement. -/
lemma mem_defectCylinder_iff {ω : Environment} :
    ω ∈ defectCylinder ↔ ∀ z ∈ defectCoordinates,
      normalizedHeight ω z = sampleHeight (0 : Vertex 4) z := by
  constructor
  · intro hω z hz
    change defectCoordinates.restrict (normalizedHeight ω) ∈
      ({fun z : defectCoordinates => sampleHeight (0 : Vertex 4) z.1} :
        Set (defectCoordinates → ℤ)) at hω
    have heq := congrFun (Set.mem_singleton_iff.mp hω) ⟨z, hz⟩
    exact heq
  · intro hω
    change defectCoordinates.restrict (normalizedHeight ω) ∈
      ({fun z : defectCoordinates => sampleHeight (0 : Vertex 4) z.1} :
        Set (defectCoordinates → ℤ))
    apply Set.mem_singleton_iff.mpr
    funext z
    exact hω z.1 z.2

/-- The non-singleton sector is a genuine clopen finite-height event in the
arrow-environment topology. -/
theorem isClopen_defectCylinder : IsClopen defectCylinder :=
  FlatStar.isClopen_normalizedHeightCylinder _ _

/-- The zero-translated sample belongs to its defining cylinder. -/
theorem sampleEnv_zero_mem_defectCylinder :
    sampleEnv (0 : Vertex 4) ∈ defectCylinder := by
  rw [mem_defectCylinder_iff]
  intro z hz
  rw [normalizedHeight_sampleEnv]

/-- Every environment in the finite-height cylinder has exactly the same
four-point marked component as the explicit defect sample. -/
theorem complementComponent_eq_envelope_of_mem_defectCylinder {ω : Environment}
    (hω : ω ∈ defectCylinder) :
    complementComponent (normalizedHeight ω) seed = envelope 0 := by
  have hlocal := mem_defectCylinder_iff.mp hω
  have hstep {v w : Lattice} (hv : v ∈ envelope (0 : Vertex 4))
      (hs : OddOpenStep (sampleHeight (0 : Vertex 4)) v w) :
      OddOpenStep (normalizedHeight ω) v w := by
    apply (oddOpenStep_congr_of_eqOn_adjacent (k := normalizedHeight ω) ?_).mp hs
    intro u hu
    exact (hlocal u (mem_defectCoordinates_of_mem_envelope_of_adjacent hv hu)).symm
  apply Set.Subset.antisymm
  · apply complement_subset_of_closed (seed_mem_envelope 0)
    intro v hv w hw
    have hs : OddOpenStep (sampleHeight (0 : Vertex 4)) v w := by
      apply (oddOpenStep_congr_of_eqOn_adjacent
        (h := sampleHeight (0 : Vertex 4)) (k := normalizedHeight ω) ?_).mpr hw
      intro u hu
      exact (hlocal u (mem_defectCoordinates_of_mem_envelope_of_adjacent hv hu)).symm
    have hvS : v ∈ complementComponent (sampleHeight (0 : Vertex 4)) seed := by
      rw [complementComponent_sampleHeight_zero]
      exact hv
    have hwS : w ∈ complementComponent (sampleHeight (0 : Vertex 4)) seed :=
      Relation.EqvGen.trans _ _ _ hvS (oddOpenStep_connected hs)
    exact complementComponent_sampleHeight_subset 0 hwS
  · intro w hw
    simp +decide [envelope] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact seed_mem_complementComponent _ _
    · exact oddOpenStep_connected (hstep (seed_mem_envelope 0) defect_step_southeast)
    · exact oddOpenStep_connected (hstep (seed_mem_envelope 0) defect_step_northeast)
    · have hne : (2, 1) ∈ complementComponent (normalizedHeight ω) seed :=
        oddOpenStep_connected (hstep (seed_mem_envelope 0) defect_step_northeast)
      have hmem : (2, 1) ∈ envelope (0 : Vertex 4) := by
        simp +decide [envelope]
      exact Relation.EqvGen.trans _ _ _ hne
        (oddOpenStep_connected (hstep hmem defect_step_outer))

/-- In particular, the selected component on the cylinder is finite. -/
theorem finiteComponent_of_mem_defectCylinder {ω : Environment}
    (hω : ω ∈ defectCylinder) : FiniteComponentAt seed ω := by
  change (complementComponent (normalizedHeight ω) seed).Finite
  rw [complementComponent_eq_envelope_of_mem_defectCylinder hω]
  exact (envelope 0).finite_toSet

/-- Its literal set cardinality is four, so this is not a singleton-sector
reformulation. -/
theorem ncard_component_of_mem_defectCylinder {ω : Environment}
    (hω : ω ∈ defectCylinder) :
    (complementComponent (normalizedHeight ω) seed).ncard = 4 := by
  rw [complementComponent_eq_envelope_of_mem_defectCylinder hω,
    Set.ncard_coe_finset]
  simp +decide [envelope, seed]

private lemma oddSpin_sampleHeight_zero_seed :
    oddSpin (sampleHeight (0 : Vertex 4)) seed = -1 := by
  simp +decide [sampleHeight, translatedHeight, defectHeight, height,
    preHeight, defectData, value, vertexMod, planeRepresentative,
    oddSpin, signPow, seed]

private lemma oddSpin_sampleHeight_zero_of_mem_envelope {w : Lattice}
    (hw : w ∈ envelope (0 : Vertex 4)) :
    oddSpin (sampleHeight (0 : Vertex 4)) w = -1 := by
  have h0 : sampleHeight (0 : Vertex 4) 0 = 0 := by
    rw [← normalizedHeight_sampleEnv]
    exact normalizedHeight_zero _
  have hh : OneLipschitz (sampleHeight (0 : Vertex 4)) := by
    rw [← normalizedHeight_sampleEnv]
    exact normalizedHeight_oneLipschitz _
  rw [oddSpin_eq_on_complementComponent h0 hh
    (show w ∈ complementComponent (sampleHeight (0 : Vertex 4)) seed by
      rw [complementComponent_sampleHeight_zero]
      exact hw)]
  exact oddSpin_sampleHeight_zero_seed

/-- **Non-singleton physical sign law.**  Every point of the literal selected
component on the finite-height cylinder has spin `-1`.  The statement is
quantified over the component itself, not only over the four a priori listed
coordinates. -/
theorem oddSpin_eq_neg_one_of_mem_defectCylinder {ω : Environment}
    (hω : ω ∈ defectCylinder) {w : Lattice}
    (hw : w ∈ complementComponent (normalizedHeight ω) seed) :
    oddSpin (normalizedHeight ω) w = -1 := by
  rw [complementComponent_eq_envelope_of_mem_defectCylinder hω] at hw
  have hlocal := mem_defectCylinder_iff.mp hω
  calc
    oddSpin (normalizedHeight ω) w = oddSpin (sampleHeight (0 : Vertex 4)) w := by
      simp only [oddSpin, hlocal w (mem_defectCoordinates_of_mem_envelope hw)]
    _ = -1 := oddSpin_sampleHeight_zero_of_mem_envelope hw

end

end SquareIce.FiniteOrbitExample
