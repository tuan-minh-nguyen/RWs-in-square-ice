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

import SquareIce.TorusLimit.ZeroWindingRemoteSignSupport
import Mathlib.Probability.ConditionalProbability

/-!
# Conditional four-sign laws on remote flat-pair fibres

Wave 71 proves the exact quarter identity on the whole remote height
sigma-algebra. This module turns that identity into a genuine normalized
conditional probability law on every nonnull common flat-pair/remote event.
It also specializes the result to concrete finite normalized-height cylinders
and proves normalization over the four possible physical sign pairs.

The positivity premise concerns the actual common conditioning event. No
positivity of the unsigned flat-pair event is produced, and no exterior DLR,
weak-limit Gibbs property, independence of flipped coordinates, or full-plane
open-support statement is inferred.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact
open FlatStar

noncomputable section

private lemma flatPair_inter_flatSigned (x y : Lattice) (s : Bool → Bool)
    (C : Set Environment) :
    (FlatPairEvent x y ∩ C) ∩ FlatSignedEvent x y s =
      FlatSignedEvent x y s ∩ C := by
  ext ω
  simp only [Set.mem_inter_iff, FlatSignedEvent, FlatSignedAtHeight,
    Set.mem_ofPred_eq]
  tauto

private lemma measurableSet_of_remoteMeasurable {x y : Lattice} {C : Set Environment}
    (hC : @MeasurableSet Environment (remoteHeightMeasurableSpace x y) C) :
    MeasurableSet C := by
  have hle : remoteHeightMeasurableSpace x y ≤
      (inferInstance : MeasurableSpace Environment) := by
    apply MeasurableSpace.generateFrom_le
    intro A hA
    exact (isClopen_of_mem_finiteHeightCylinders hA.1).1.measurableSet
  exact hle C hC

/-- On each nonnull common flat-pair/remote fibre of an actual zero-winding
weak cluster, either prescribed physical sign pair has conditional probability
exactly one quarter. -/
theorem cond_flatSigned_real_of_flatPair_inter_remoteMeasurable
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    {x y : Lattice} (hxy : x ≠ y) (s : Bool → Bool)
    {C : Set Environment}
    (hC : @MeasurableSet Environment (remoteHeightMeasurableSpace x y) C)
    (hpos : 0 < (π : Measure Environment).real (FlatPairEvent x y ∩ C)) :
    ((π : Measure Environment)[|FlatPairEvent x y ∩ C]).real
      (FlatSignedEvent x y s) = (1 / 4 : ℝ) := by
  have hCm : MeasurableSet C := measurableSet_of_remoteMeasurable hC
  have hcommon : MeasurableSet (FlatPairEvent x y ∩ C) :=
    (isClopen_flatPairEvent x y).1.measurableSet.inter hCm
  have hne : ((π : Measure Environment) (FlatPairEvent x y ∩ C)).toReal ≠ 0 :=
    ne_of_gt hpos
  have hr := measureReal_flatSigned_inter_of_remoteMeasurable hφ hlim hxy s hC
  simp only [Measure.real_def, ProbabilityTheory.cond_apply hcommon,
    flatPair_inter_flatSigned, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change ((π : Measure Environment) (FlatSignedEvent x y s ∩ C)).toReal =
    (1 / 4 : ℝ) * ((π : Measure Environment) (FlatPairEvent x y ∩ C)).toReal at hr
  rw [hr]
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  field_simp

/-- Concrete cylinder form: after fixing a nonnull flat-pair sector and any
prescribed normalized heights on finitely many sites away from `x,y`, the
conditional law of either physical sign pair is uniform with mass `1/4`. -/
theorem cond_flatSigned_real_of_flatPair_inter_normalizedHeightCylinder
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (I : Finset Lattice) (S : Set (I → ℤ))
    {x y : Lattice} (hxy : x ≠ y) (hxI : x ∉ I) (hyI : y ∉ I)
    (s : Bool → Bool)
    (hpos : 0 < (π : Measure Environment).real
      (FlatPairEvent x y ∩ normalizedHeightCylinder I S)) :
    ((π : Measure Environment)[|FlatPairEvent x y ∩ normalizedHeightCylinder I S]).real
      (FlatSignedEvent x y s) = (1 / 4 : ℝ) := by
  apply cond_flatSigned_real_of_flatPair_inter_remoteMeasurable hφ hlim hxy s _ hpos
  apply MeasurableSpace.measurableSet_generateFrom
  exact ⟨normalizedHeightCylinder_mem_finiteHeightCylinders I S,
    I, hxI, hyI, mem_normalizedHeightCylinder_iff_of_eqOn I S⟩

/-- The four prescribed sign pairs exhaust the conditioned flat-pair/remote
fibre in mass: their conditional probabilities sum to one. -/
theorem sum_cond_flatSigned_real_of_flatPair_inter_remoteMeasurable
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    {x y : Lattice} (hxy : x ≠ y)
    {C : Set Environment}
    (hC : @MeasurableSet Environment (remoteHeightMeasurableSpace x y) C)
    (hpos : 0 < (π : Measure Environment).real (FlatPairEvent x y ∩ C)) :
    ∑ s : Bool → Bool,
      ((π : Measure Environment)[|FlatPairEvent x y ∩ C]).real
        (FlatSignedEvent x y s) = 1 := by
  simp_rw [cond_flatSigned_real_of_flatPair_inter_remoteMeasurable
    hφ hlim hxy _ hC hpos]
  norm_num

end
end SquareIce.TorusLimit
