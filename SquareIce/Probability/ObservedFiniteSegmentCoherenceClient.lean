/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ObservedFiniteSegmentCoherence

set_option autoImplicit false

/-!
# Nonzero client for cross-cutoff observed-process coherence

A unit predictable coefficient and explicit residual gaps evaluate the joint
normalized profile before and after the common terminal arrival.  The first
calculation is coherent between cutoffs zero and one; the second retains the
new arrival rather than freezing the future.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ObservedFiniteSegment.Coherence.Client

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ObservedFiniteSegment
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Moments
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.PredictableFinite
open SquareIce.FullPlaneWalk.ObservedFiniteSegment.Coherence

/-- The nonvanishing predictable unit coefficient at every arrival. -/
def unitCoefficients (n : ℕ) : ObservedCoefficientFamily n :=
  fun _i _p ↦ 1

lemma measurable_unitCoefficients (n : ℕ) (i : ↥(Finset.Iic n)) :
    Measurable (unitCoefficients n i) := measurable_const

/-- A two-arrival sample with first residual gap `1`, second residual gap `3`,
and fixed lattice labels.  The labels are inert because the coefficient is
unit-valued. -/
def sampleObservedSegment : ResidualGapSegment 1 × ObservedWalkSegment 1 :=
  (fun i ↦ if i.1 = 0 then 1 else 3, fun _i ↦ (0 : Lattice))

lemma unit_sample_innovation_zero :
    observedFiniteInnovationAt (unitCoefficients 1) 0 sampleObservedSegment = 1 / 2 := by
  rw [observedFiniteInnovationAt_of_lt _ (by omega)]
  norm_num [observedFiniteInnovation, sampleObservedSegment, unitCoefficients,
    rateTwoCenteredResidual]

lemma unit_sample_innovation_one :
    observedFiniteInnovationAt (unitCoefficients 1) 1 sampleObservedSegment = 5 / 2 := by
  rw [observedFiniteInnovationAt_of_lt _ (by omega)]
  norm_num [observedFiniteInnovation, sampleObservedSegment, unitCoefficients,
    rateTwoCenteredResidual]

lemma unit_sample_bracket_zero :
    observedFiniteBracketIncrementAt (unitCoefficients 1) 0 sampleObservedSegment = 1 / 4 := by
  rw [observedFiniteBracketIncrementAt_of_lt _ (by omega)]
  norm_num [observedFiniteBracketIncrement, unitCoefficients]

lemma unit_sample_bracket_one :
    observedFiniteBracketIncrementAt (unitCoefficients 1) 1 sampleObservedSegment = 1 / 4 := by
  rw [observedFiniteBracketIncrementAt_of_lt _ (by omega)]
  norm_num [observedFiniteBracketIncrement, unitCoefficients]

/-- At the first terminal arrival, amplitude scale `2` gives normalized process
`1` and normalized bracket `1`, both nonzero. -/
theorem normalizedObservedProfile_unit_sample_one :
    normalizedObservedProfile 2 (unitCoefficients 1) 1 sampleObservedSegment = (1, 1) := by
  unfold normalizedObservedProfile normalizedObservedFiniteProcess normalizedObservedFiniteBracket
  simp only [observedFiniteProcess_succ, observedFiniteBracket_succ,
    observedFiniteProcess_zero, observedFiniteBracket_zero, Pi.zero_apply, zero_add,
    unit_sample_innovation_zero, unit_sample_bracket_zero]
  norm_num

/-- Restriction from cutoff one to cutoff zero preserves the same nonzero joint
normalized profile at their common terminal arrival. -/
theorem normalizedObservedProfile_unit_sample_restrict :
    normalizedObservedProfile 2
        (observedCoefficientFamilyRestrict (Nat.zero_le 1) (unitCoefficients 1)) 1
        (observedSegmentRestrict (Nat.zero_le 1) sampleObservedSegment) = (1, 1) := by
  have h := congrFun (normalizedObservedProfile_comp_restrict (Nat.zero_le 1) 2
    (unitCoefficients 1) (t := 1) (by omega)) sampleObservedSegment
  exact h.trans normalizedObservedProfile_unit_sample_one

/-- At the second arrival the original profile is `(6,2)`: the second residual
gap contributes rather than being discarded by the common-prefix theorem. -/
theorem normalizedObservedProfile_unit_sample_two :
    normalizedObservedProfile 2 (unitCoefficients 1) 2 sampleObservedSegment = (6, 2) := by
  unfold normalizedObservedProfile normalizedObservedFiniteProcess normalizedObservedFiniteBracket
  simp only [observedFiniteProcess_succ, observedFiniteBracket_succ,
    observedFiniteProcess_zero, observedFiniteBracket_zero, Pi.zero_apply, zero_add,
    unit_sample_innovation_zero, unit_sample_innovation_one,
    unit_sample_bracket_zero, unit_sample_bracket_one]
  norm_num

end

end SquareIce.FullPlaneWalk.ObservedFiniteSegment.Coherence.Client
