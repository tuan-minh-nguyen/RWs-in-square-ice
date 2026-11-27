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

import SquareIce.TorusLimit.NativeTwoTorusFlatSectorFloor
import SquareIce.TorusLimit.FlatFamilySignsClient

/-!
# The measured two-torus sector in the native flat-family API

This client translates the exact `FlatPairEvent` computation to the literal
`FlatFamilyEvent` and `FlatFamilySignedEvent` events consumed by
`NativeRectangularBalancedSameLaw`.  It then checks normalized conditioning:
each complete physical sign pair has conditional probability `1/4`, and the
four probabilities sum to one.

The index of the measured law is only `k = 0`.  This client deliberately does
not package the value as an eventual floor in `k`; no large-torus uniformity
has been proved.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeTwoTorusFlatSectorFloor.Client

open InfiniteVolume EnvironmentCompact FlatStar
open SquareIce.TorusLimit
open SquareIce.TorusLimit.NativeTwoTorusFlatSectorFloor

noncomputable section

/-- The actual two-mark flat family on the native two-torus. -/
def seeds : Bool → Lattice := pairFlatSeeds east north

lemma flatFamilyEvent_two : FlatFamilyEvent seeds = FlatPairEvent east north := by
  exact flatFamilyEvent_pair east north

lemma flatFamilySignedEvent_two (s : Bool → Bool) :
    FlatFamilySignedEvent seeds s = FlatSignedEvent east north s := by
  exact flatFamilySignedEvent_pair east north s

/-- The literal flat-family event consumed by the same-law frontier has exact
finite-volume mass `2/3` at index zero. -/
theorem measureReal_zeroWindingProbability_zero_flatFamily :
    (zeroWindingProbability 0 : Measure Environment).real
      (FlatFamilyEvent seeds) = 2 / 3 := by
  rw [flatFamilyEvent_two]
  exact measureReal_zeroWindingProbability_zero_flatPair

/-- An explicit numerical lower mass for the measured native family. -/
theorem two_div_three_le_zeroWindingProbability_zero_flatFamily :
    (2 / 3 : ℝ) ≤ (zeroWindingProbability 0 : Measure Environment).real
      (FlatFamilyEvent seeds) := by
  rw [measureReal_zeroWindingProbability_zero_flatFamily]

/-- Every literal flat-family physical sign vector has exact mass `1/6`. -/
theorem measureReal_zeroWindingProbability_zero_flatFamilySigned (s : Bool → Bool) :
    (zeroWindingProbability 0 : Measure Environment).real
      (FlatFamilySignedEvent seeds s) = 1 / 6 := by
  rw [flatFamilySignedEvent_two]
  exact measureReal_zeroWindingProbability_zero_flatSigned s

/-- Positive unnormalized mass makes every physical sign sector non-vacuous. -/
theorem measureReal_zeroWindingProbability_zero_flatFamilySigned_pos
    (s : Bool → Bool) :
    0 < (zeroWindingProbability 0 : Measure Environment).real
      (FlatFamilySignedEvent seeds s) := by
  rw [measureReal_zeroWindingProbability_zero_flatFamilySigned]
  norm_num

/-- The four sign-sector masses add exactly to the measured unsigned mass. -/
theorem sum_measureReal_zeroWindingProbability_zero_flatFamilySigned :
    (∑ s : Bool → Bool, (zeroWindingProbability 0 : Measure Environment).real
      (FlatFamilySignedEvent seeds s)) = 2 / 3 := by
  simp_rw [measureReal_zeroWindingProbability_zero_flatFamilySigned]
  norm_num

/-- Conditional on the exact charged flat-pair sector, each genuine physical
sign pair has probability `1/4`. -/
theorem cond_zeroWindingProbability_zero_flatSigned (s : Bool → Bool) :
    (((zeroWindingProbability 0 : Measure Environment))[|
      FlatPairEvent east north]).real (FlatSignedEvent east north s) = 1 / 4 := by
  let μ : Measure Environment := zeroWindingProbability 0
  have hcommon : MeasurableSet (FlatPairEvent east north) :=
    (isClopen_flatPairEvent east north).1.measurableSet
  have hinter : FlatPairEvent east north ∩ FlatSignedEvent east north s =
      FlatSignedEvent east north s := by
    ext ω
    simp only [Set.mem_inter_iff, FlatSignedEvent, FlatSignedAtHeight,
      Set.mem_ofPred_eq]
    tauto
  have hsigned : μ.real (FlatSignedEvent east north s) = 1 / 6 :=
    measureReal_zeroWindingProbability_zero_flatSigned s
  have hflat : μ.real (FlatPairEvent east north) = 2 / 3 :=
    measureReal_zeroWindingProbability_zero_flatPair
  change ((μ[|FlatPairEvent east north]).real
    (FlatSignedEvent east north s) = 1 / 4)
  simp only [Measure.real_def, ProbabilityTheory.cond_apply hcommon,
    hinter, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (μ (FlatSignedEvent east north s)).toReal = 1 / 6 at hsigned
  change (μ (FlatPairEvent east north)).toReal = 2 / 3 at hflat
  rw [hsigned, hflat]
  norm_num

/-- The same conditional law on the literal `FlatFamilyEvent` carrier. -/
theorem cond_zeroWindingProbability_zero_flatFamilySigned (s : Bool → Bool) :
    (((zeroWindingProbability 0 : Measure Environment))[|
      FlatFamilyEvent seeds]).real (FlatFamilySignedEvent seeds s) = 1 / 4 := by
  rw [flatFamilyEvent_two, flatFamilySignedEvent_two]
  exact cond_zeroWindingProbability_zero_flatSigned s

/-- Normalization over all four physical sign vectors after conditioning. -/
theorem sum_cond_zeroWindingProbability_zero_flatFamilySigned :
    (∑ s : Bool → Bool,
      (((zeroWindingProbability 0 : Measure Environment))[|
        FlatFamilyEvent seeds]).real (FlatFamilySignedEvent seeds s)) = 1 := by
  simp_rw [cond_zeroWindingProbability_zero_flatFamilySigned]
  norm_num

/-- One fully explicit nonconstant sign assignment, included as a direct check
that the positive-mass statement is not only a universal normalization. -/
def alternatingSigns : Bool → Bool := fun b => b

theorem alternatingSigns_mass :
    (zeroWindingProbability 0 : Measure Environment).real
      (FlatFamilySignedEvent seeds alternatingSigns) = 1 / 6 :=
  measureReal_zeroWindingProbability_zero_flatFamilySigned alternatingSigns

end

end SquareIce.TorusLimit.NativeTwoTorusFlatSectorFloor.Client
