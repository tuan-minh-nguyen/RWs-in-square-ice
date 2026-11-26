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

import SquareIce.Components.NonSingletonActualComponentSigns

/-!
# Positive mass of the exact non-singleton sign sector

The actual stationary translation-orbit law charges the zero defect sample.
Consequently the explicit finite-height cylinder from the principal module
has strictly positive measure.  At that sample the component really has a
second point and its outer physical spin is `-1`.

The probability lower bound is not upgraded to an exact numerical cylinder
probability: distinct orbit indices could in principle give the same cylinder.
No limiting sector positivity, arbitrary-component sign law, sign
independence, or conditional Gibbs statement is claimed.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.FiniteOrbitExample

open Components ComponentBandBridge ComponentTranslation InfiniteVolume TorusLimit
open CrossingFirstMoment.OrbitFiniteEnergy
open CrossingFirstMoment.OrbitFiniteEnergy.FourData

noncomputable section

set_option linter.unusedSimpArgs false

/-- One atom has positive mass in a finite uniform pushforward. -/
private lemma measureReal_map_uniform_pos_of_mem
    {α β : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] {f : α → β} (hf : Measurable f)
    {A : Set β} (hA : MeasurableSet A) {a : α} (ha : f a ∈ A) :
    0 < (Measure.map f (PMF.uniformOfFintype α).toMeasure).real A := by
  rw [map_measureReal_apply hf hA]
  let _ : Fintype (f ⁻¹' A) := Fintype.ofFinite _
  rw [Measure.real_def, PMF.toMeasure_uniformOfFintype_apply _ (hA.preimage hf)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  have ha' : a ∈ f ⁻¹' A := ha
  have hnum : 0 < Fintype.card (f ⁻¹' A) :=
    Fintype.card_pos_iff.mpr ⟨⟨a, ha'⟩⟩
  have hden : 0 < Fintype.card α := Fintype.card_pos
  exact div_pos (by exact_mod_cast hnum) (by exact_mod_cast hden)

/-- The exact sample form of the four-point component equality. -/
theorem complementComponent_sampleEnv_zero :
    complementComponent (normalizedHeight (sampleEnv (0 : Vertex 4))) seed = envelope 0 := by
  rw [normalizedHeight_sampleEnv]
  exact complementComponent_sampleHeight_zero

/-- The sample's selected component is genuinely non-singleton, with an
explicit second point. -/
theorem sampleEnv_zero_component_nonSingleton :
    (3, 0) ∈ complementComponent (normalizedHeight (sampleEnv (0 : Vertex 4))) seed ∧
      (3, 0) ≠ seed := by
  constructor
  · rw [complementComponent_sampleEnv_zero]
    simp +decide [envelope]
  · norm_num [seed]

/-- The outer physical sign at the charged non-singleton sample. -/
theorem oddSpin_sampleEnv_zero_outer :
    oddSpin (normalizedHeight (sampleEnv (0 : Vertex 4))) (3, 0) = -1 := by
  apply oddSpin_eq_neg_one_of_mem_defectCylinder sampleEnv_zero_mem_defectCylinder
  rw [complementComponent_sampleEnv_zero]
  simp +decide [envelope]

/-- **Positive-mass non-singleton sector.**  The actual full-plane stationary
four-torus orbit law strictly charges the clopen finite-height cylinder on
which the selected component has four points and constant physical sign. -/
theorem measureReal_orbit_defectCylinder_pos :
    0 < orbitMeasure.real defectCylinder := by
  exact measureReal_map_uniform_pos_of_mem measurable_sampleEnv
    isClopen_defectCylinder.1.measurableSet sampleEnv_zero_mem_defectCylinder

end

end SquareIce.FiniteOrbitExample
