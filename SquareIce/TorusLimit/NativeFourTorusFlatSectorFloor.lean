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


import SquareIce.TorusLimit.BoundaryInsertionOuterMomentFourTorus
import SquareIce.TorusLimit.NativeTwoTorusFlatSectorFloor

/-!
# The exact charged flat-pair sector on the native four-torus

The complete duplicate-free `FourData.prunedData` enumeration has 990 actual
zero-winding heights.  Filtering it by the literal five-face flat-star
conditions at `(1,0)` and `(0,1)` leaves 328 heights.  The corresponding
finite-volume flat-pair mass is `164 / 495`, and each of its four physical
sign fibres has mass `41 / 495`.

This is an exact fixed-index (`k = 1`) calculation.  It is not a bound uniform
in torus size, an eventual floor, or an infinite-volume positivity theorem.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeFourTorusFlatSectorFloor

open InfiniteVolume EnvironmentCompact FlatStar
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.TorusLimit
open SquareIce.TorusLimit.NativeTwoTorusFlatSectorFloor

noncomputable section

open Classical

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

local instance zeroWindingFourNonempty : Nonempty (ZeroWindingEnvironment 4) :=
  zeroWindingEnvironment_nonempty 1

/-- Data form of the actual flat-star certificate at `(1,0)`. -/
def EastFlatData (d : FourData) : Prop :=
  (d.o10 = 1 ∨ d.o10 = -1) ∧
    d.e20 = 0 ∧ d.e00 = 0 ∧ d.e11 = 0 ∧ d.e13 = 0

/-- Data form of the actual flat-star certificate at `(0,1)`. -/
def NorthFlatData (d : FourData) : Prop :=
  (d.o01 = 1 ∨ d.o01 = -1) ∧
    d.e11 = 0 ∧ d.e31 = 0 ∧ d.e02 = 0 ∧ d.e00 = 0

instance eastFlatDataDecidable (d : FourData) : Decidable (EastFlatData d) := by
  unfold EastFlatData
  infer_instance

instance northFlatDataDecidable (d : FourData) : Decidable (NorthFlatData d) := by
  unfold NorthFlatData
  infer_instance

/-- The two marked residues remain distinct on the four-torus. -/
lemma vertexMod_four_east_ne_north : vertexMod 4 east ≠ vertexMod 4 north := by
  decide

/-- The stored odd/even values give the literal flat-star conditions. -/
lemma flatStarAt_height_four_east_iff (d : FourData) (hd : FourData.Valid d) :
    FlatStarAt (FourData.height d hd).1.1 east ↔ EastFlatData d := by
  simp +decide [FlatStarAt, EastFlatData, east, FourData.height_apply,
    FourData.value]

lemma flatStarAt_height_four_north_iff (d : FourData) (hd : FourData.Valid d) :
    FlatStarAt (FourData.height d hd).1.1 north ↔ NorthFlatData d := by
  simp +decide [FlatStarAt, NorthFlatData, north, FourData.height_apply,
    FourData.value]

/-- Exact translation of the native flat-pair certificate to finite data. -/
lemma flatPairCertificateAt_four_iff_dataOf (h : TorusHeight 4) :
    FlatPairCertificateAt 4 h.1.1 east north ↔
      EastFlatData (FourData.dataOf h) ∧ NorthFlatData (FourData.dataOf h) := by
  have he := flatStarAt_height_four_east_iff (FourData.dataOf h)
    (FourData.valid_dataOf h)
  have hn := flatStarAt_height_four_north_iff (FourData.dataOf h)
    (FourData.valid_dataOf h)
  rw [FourData.height_dataOf h] at he hn
  unfold FlatPairCertificateAt
  rw [he, hn]
  constructor
  · rintro ⟨hee, hnn, _⟩
    exact ⟨hee, hnn⟩
  · rintro ⟨hee, hnn⟩
    exact ⟨hee, hnn, vertexMod_four_east_ne_north⟩

/-- The precisely filtered finite enumeration of the charged flat pair. -/
def flatPairDataList : List FourData :=
  FourData.prunedData.filter (fun d => decide (EastFlatData d ∧ NorthFlatData d))

lemma mem_flatPairDataList_iff_dataOf (h : TorusHeight 4) :
    FourData.dataOf h ∈ flatPairDataList.toFinset ↔
      FlatPairCertificateAt 4 h.1.1 east north := by
  have hd : FourData.dataOf h ∈ FourData.prunedData := by
    rw [FourData.mem_prunedData_iff_mem_allData]
    exact FourData.allData_complete h
  simp only [flatPairDataList, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq, flatPairCertificateAt_four_iff_dataOf, hd, true_and]

lemma valid_of_mem_flatPairDataList {d : FourData}
    (hd : d ∈ flatPairDataList.toFinset) : FourData.Valid d := by
  apply (FourData.mem_prunedData_iff_valid d).mp
  exact (List.mem_filter.mp (List.mem_toFinset.mp hd)).1

/-- The favourable heights are equivalent to the filtered data subtype. -/
noncomputable def flatPairHeightFourEquiv :
    {h : TorusHeight 4 // FlatPairCertificateAt 4 h.1.1 east north} ≃
      {d : FourData // d ∈ flatPairDataList.toFinset} where
  toFun h := ⟨FourData.dataOf h.1, (mem_flatPairDataList_iff_dataOf h.1).mpr h.2⟩
  invFun d :=
    ⟨FourData.height d.1 (valid_of_mem_flatPairDataList d.2), by
      have hh := flatPairCertificateAt_four_iff_dataOf
        (FourData.height d.1 (valid_of_mem_flatPairDataList d.2))
      rw [FourData.dataOf_height] at hh
      apply hh.mpr
      exact of_decide_eq_true
        (List.mem_filter.mp (List.mem_toFinset.mp d.2)).2⟩
  left_inv h := by
    apply Subtype.ext
    exact FourData.height_dataOf h.1
  right_inv d := by
    apply Subtype.ext
    exact FourData.dataOf_height d.1 (valid_of_mem_flatPairDataList d.2)

/-- The numerical filter certificate is checked by Lean's kernel, not by an
external evaluator or a numerical hypothesis. -/
lemma flatPairDataList_length : flatPairDataList.length = 328 := by
  decide +kernel

lemma flatPairDataList_nodup : flatPairDataList.Nodup :=
  FourOuterCertificate.prunedData_nodup.filter _

/-- Exactly 328 of the 990 actual four-torus heights carry the flat pair. -/
theorem card_flatPairHeight_four :
    Fintype.card {h : TorusHeight 4 //
      FlatPairCertificateAt 4 h.1.1 east north} = 328 := by
  rw [Fintype.card_congr flatPairHeightFourEquiv, Fintype.card_coe,
    List.toFinset_card_of_nodup flatPairDataList_nodup,
    flatPairDataList_length]

/-- The checked full four-torus height count, transported from the existing
`prunedData` enumeration. -/
theorem card_torusHeight_four : Fintype.card (TorusHeight 4) = 990 := by
  rw [Fintype.card_congr FourData.torusHeightFourEquiv,
    FourOuterCertificate.card_listToFinset_subtype
      FourOuterCertificate.prunedData_nodup,
    FourOuterCertificate.prunedData_length]

/-- The actual both-zero-winding state space has 990 elements. -/
theorem card_zeroWinding_four : Fintype.card (ZeroWindingEnvironment 4) = 990 := by
  rw [Fintype.card_congr (zeroWindingHeightEquiv 4)]
  exact card_torusHeight_four

/-- The favourable sum in the original zero-winding state space. -/
lemma sum_flatPairCertificateAt_four :
    (∑ ω : ZeroWindingEnvironment 4,
      if FlatPairCertificateAt 4 (zeroWindingHeight ω).1.1 east north then
        (1 : ℝ) else 0) = 328 := by
  let P : TorusHeight 4 → Prop := fun h =>
    FlatPairCertificateAt 4 h.1.1 east north
  change (∑ ω : ZeroWindingEnvironment 4,
    if P (zeroWindingHeightEquiv 4 ω) then (1 : ℝ) else 0) = 328
  rw [Equiv.sum_comp (zeroWindingHeightEquiv 4)
    (fun h => if P h then (1 : ℝ) else 0)]
  rw [sum_ite_one_eq_card_subtype]
  exact_mod_cast card_flatPairHeight_four

/-- On the four-torus the finite certificate and full event coincide. -/
lemma finiteFlatPairEvent_four : FiniteFlatPairEvent 4 east north =
    FlatPairEvent east north := by
  ext ω
  simp [FiniteFlatPairEvent, FlatPairEvent, vertexMod_four_east_ne_north]

lemma finiteFlatSignedEvent_four (s : Bool → Bool) :
    FiniteFlatSignedEvent 4 east north s = FlatSignedEvent east north s := by
  ext ω
  simp [FiniteFlatSignedEvent, FlatSignedEvent, vertexMod_four_east_ne_north]

/-- The actual size-four zero-winding law gives the full flat-pair event exact
strictly positive mass `164 / 495`. -/
theorem measureReal_zeroWindingProbability_one_flatPair :
    (zeroWindingProbability 1 : Measure Environment).real
      (FlatPairEvent east north) = 164 / 495 := by
  change (zeroWindingFiniteVolumeMeasure 4).real
    (FlatPairEvent east north) = 164 / 495
  rw [← finiteFlatPairEvent_four]
  have hi : (∫ ω, finiteFlatPairObservable 4 east north ω
      ∂zeroWindingFiniteVolumeMeasure 4) = 164 / 495 := by
    rw [integral_zeroWindingFiniteVolumeMeasure_eq_average 4 _
      (finiteFlatPairObservable 4 east north).continuous.measurable]
    simp_rw [finiteFlatPairObservable_lift]
    rw [sum_flatPairCertificateAt_four, card_zeroWinding_four]
    norm_num
  simpa only [finiteFlatPairObservable,
    BoundedContinuousFunction.indicator_apply, Pi.one_apply,
    integral_indicator_one
      (isClopen_finiteFlatPairEvent 4 east north).1.measurableSet] using hi

/-- Every complete physical sign pair has exact unnormalized mass `41 / 495`. -/
theorem measureReal_zeroWindingProbability_one_flatSigned (s : Bool → Bool) :
    (zeroWindingProbability 1 : Measure Environment).real
      (FlatSignedEvent east north s) = 41 / 495 := by
  change (zeroWindingFiniteVolumeMeasure 4).real
    (FlatSignedEvent east north s) = 41 / 495
  rw [← finiteFlatSignedEvent_four]
  rw [measureReal_zeroWinding_finiteFlatSigned_eq_quarter_flatPair]
  rw [finiteFlatPairEvent_four]
  change (1 / 4 : ℝ) * (zeroWindingProbability 1 : Measure Environment).real
    (FlatPairEvent east north) = 41 / 495
  rw [measureReal_zeroWindingProbability_one_flatPair]
  norm_num

/-- Strict positivity of each signed sector, with the exact value above. -/
theorem measureReal_zeroWindingProbability_one_flatSigned_pos (s : Bool → Bool) :
    0 < (zeroWindingProbability 1 : Measure Environment).real
      (FlatSignedEvent east north s) := by
  rw [measureReal_zeroWindingProbability_one_flatSigned]
  norm_num

end

end SquareIce.TorusLimit.NativeFourTorusFlatSectorFloor
