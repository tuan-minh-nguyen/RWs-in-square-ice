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

import SquareIce.TorusLimit.FiniteDLROpenSupport
import SquareIce.TorusLimit.ZeroWindingAEPhaseCellTranspose

/-!
# A zero-winding representative of the finite band cylinder

The three-torus band used for the physical source is not zero winding. This
module constructs a six-torus zero-winding configuration which nevertheless
agrees with that band on every arrow in the literal finite band cylinder.
Consequently the normalized zero-winding six-torus law charges the same clopen
source cylinder. This is a finite-box support theorem, not positivity for a
weak cluster or full-plane DLR law.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set TopologicalSpace
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact
open InfiniteVolume.StationaryModel.ActualDualSkew
open SquareIce.Analysis.FullPlaneLocalBandSource
open SquareIce.Analysis.ReversibleSourceLargeMass

noncomputable section

/-- Horizontal arrows depend only on the row, with three forward rows, and
vertical arrows depend only on the column, with three forward columns. -/
private def bandZeroWindingConfiguration : Configuration 6 :=
  ⟨fun x i => if i = 0 then
      (if x.2 = 2 ∨ x.2 = 3 ∨ x.2 = 5 then .forward else .backward)
    else
      (if x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 then .forward else .backward)⟩

private lemma ice_bandZeroWindingConfiguration :
    IceConfiguration bandZeroWindingConfiguration := by
  intro x
  simp [IceAt, bandZeroWindingConfiguration, Environment.Torus.step, Arrow.value]

private def bandZeroWindingEnvironment : IceEnvironment 6 :=
  ⟨bandZeroWindingConfiguration, ice_bandZeroWindingConfiguration⟩

/-- The explicit band modification has zero winding in both directions. -/
private theorem zeroWinding_bandZeroWindingEnvironment :
    ZeroWinding bandZeroWindingEnvironment := by
  constructor
  · intro a
    revert a
    decide
  · intro b
    revert b
    decide

private def bandZeroWindingWitness : ZeroWindingEnvironment 6 :=
  ⟨bandZeroWindingEnvironment, zeroWinding_bandZeroWindingEnvironment⟩

private instance bandZeroWindingNonempty : Nonempty (ZeroWindingEnvironment 6) :=
  ⟨bandZeroWindingWitness⟩

/-- The explicit six-torus witness agrees with the original three-torus band
on every coordinate read by the direct skew drift. -/
private theorem bandZeroWindingWitness_mem_bandSkewCylinder_aux :
    periodicLift bandZeroWindingWitness.1 ∈ bandSkewCylinder := by
  intro q hq
  simp only [directSkewCoordinates, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
  rcases hq with hq | ⟨k, hq⟩
  · rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [periodicLift, vertexMod, bandZeroWindingWitness,
        bandZeroWindingEnvironment, bandZeroWindingConfiguration,
        bandEnvironment, bandConfiguration, arrowIntValue,
        InfiniteVolume.step] <;> decide
  · fin_cases k <;>
      simp [iceNeighborStep, InfiniteVolume.step] at hq <;>
      rcases hq with rfl | rfl <;>
      norm_num [periodicLift, vertexMod, bandZeroWindingWitness,
        bandZeroWindingEnvironment, bandZeroWindingConfiguration,
        bandEnvironment, bandConfiguration, arrowIntValue,
        InfiniteVolume.step] <;> decide

/-- The literal band cylinder has a representative in the actual zero-winding
six-torus sector. -/
theorem exists_zeroWinding_periodicLift_mem_bandSkewCylinder :
    ∃ ω : ZeroWindingEnvironment 6, periodicLift ω.1 ∈ bandSkewCylinder :=
  ⟨bandZeroWindingWitness, bandZeroWindingWitness_mem_bandSkewCylinder_aux⟩

/-- The normalized uniform zero-winding law is positive on every nonempty
set of its finite state space. -/
theorem zeroWindingMeasure_pos_of_nonempty (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)]
    {U : Set (ZeroWindingEnvironment n)} (hU : U.Nonempty) :
    0 < zeroWindingMeasure n U := by
  classical
  obtain ⟨ω, hω⟩ := hU
  let _ : Fintype U := Fintype.ofFinite U
  rw [zeroWindingMeasure, PMF.toMeasure_uniformOfFintype_apply U trivial]
  have hnum : (Fintype.card U : ℝ≥0∞) ≠ 0 := by
    have hc : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨⟨ω, hω⟩⟩
    exact_mod_cast hc.ne'
  exact ENNReal.div_pos hnum (ENNReal.natCast_ne_top _)

/-- Exact point mass under the normalized uniform zero-winding law. -/
theorem zeroWindingMeasure_singleton (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (ω : ZeroWindingEnvironment n) :
    zeroWindingMeasure n {ω} = (Fintype.card (ZeroWindingEnvironment n) : ℝ≥0∞)⁻¹ := by
  classical
  rw [zeroWindingMeasure, PMF.toMeasure_uniformOfFintype_apply
    ({ω} : Set (ZeroWindingEnvironment n)) (MeasurableSet.singleton ω)]
  simp [one_div]

/-- Every measurable full-plane cylinder witnessed by a zero-winding torus
configuration is charged by its normalized finite-volume lift. -/
theorem zeroWindingFiniteVolumeMeasure_pos_of_periodicLift_mem
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    {C : Set Environment} (hC : MeasurableSet C)
    {ω : ZeroWindingEnvironment n} (hω : periodicLift ω.1 ∈ C) :
    0 < zeroWindingFiniteVolumeMeasure n C := by
  rw [zeroWindingFiniteVolumeMeasure,
    Measure.map_apply (measurable_zeroWindingLift n) hC]
  exact zeroWindingMeasure_pos_of_nonempty n ⟨ω, hω⟩

/-- A witnessed cylinder has at least the exact singleton mass. The constant
is volume-dependent and is not asserted to survive a weak limit. -/
theorem inv_card_le_zeroWindingFiniteVolumeMeasure_of_periodicLift_mem
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    {C : Set Environment} (hC : MeasurableSet C)
    {ω : ZeroWindingEnvironment n} (hω : periodicLift ω.1 ∈ C) :
    (Fintype.card (ZeroWindingEnvironment n) : ℝ≥0∞)⁻¹ ≤
      zeroWindingFiniteVolumeMeasure n C := by
  rw [zeroWindingFiniteVolumeMeasure,
    Measure.map_apply (measurable_zeroWindingLift n) hC]
  calc
    (Fintype.card (ZeroWindingEnvironment n) : ℝ≥0∞)⁻¹ =
        zeroWindingMeasure n {ω} := (zeroWindingMeasure_singleton n ω).symm
    _ ≤ zeroWindingMeasure n
        ((fun η : ZeroWindingEnvironment n => periodicLift η.1) ⁻¹' C) :=
      measure_mono (Set.singleton_subset_iff.mpr hω)

/-- The actual normalized zero-winding six-torus lift charges the literal
clopen band cylinder used for the physical source. -/
theorem zeroWindingFiniteVolumeMeasure_six_bandSkewCylinder_pos :
    0 < zeroWindingFiniteVolumeMeasure 6 bandSkewCylinder :=
  zeroWindingFiniteVolumeMeasure_pos_of_periodicLift_mem 6
    isClopen_bandSkewCylinder.1.measurableSet
    bandZeroWindingWitness_mem_bandSkewCylinder_aux

/-- The explicit inverse-cardinality lower bound for the zero-winding band
cylinder on the six-torus. -/
theorem inv_card_le_zeroWindingFiniteVolumeMeasure_six_bandSkewCylinder :
    (Fintype.card (ZeroWindingEnvironment 6) : ℝ≥0∞)⁻¹ ≤
      zeroWindingFiniteVolumeMeasure 6 bandSkewCylinder :=
  inv_card_le_zeroWindingFiniteVolumeMeasure_of_periodicLift_mem 6
    isClopen_bandSkewCylinder.1.measurableSet
    bandZeroWindingWitness_mem_bandSkewCylinder_aux

/-- In particular, the nonzero horizontal direct-skew event is charged by the
zero-winding six-torus law. -/
theorem zeroWindingFiniteVolumeMeasure_six_directSkewEvent_pos :
    0 < zeroWindingFiniteVolumeMeasure 6 {ω | directSkewDrift 0 ω ≠ 0} :=
  zeroWindingFiniteVolumeMeasure_six_bandSkewCylinder_pos.trans_le
    (measure_mono bandSkewCylinder_subset_directSkewEvent)

/-- The actual zero-winding six-torus stationary model has nonzero horizontal
physical skew drift. This finite-model application uses no periodic-singleton
or full-plane open-support hypothesis. -/
theorem zeroWindingFiniteVolumeStationaryModel_six_skewPart_phi_zero_ne_zero :
    (zeroWindingFiniteVolumeStationaryModel 6).skewPart
      ((zeroWindingFiniteVolumeStationaryModel 6).phi 0) ≠ 0 := by
  apply skewPart_phi_ne_zero_of_directSkewDrift_pos
    (zeroWindingFiniteVolumeStationaryModel 6) 0
  exact zeroWindingFiniteVolumeMeasure_six_directSkewEvent_pos

end
end SquareIce.TorusLimit
