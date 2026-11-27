import SquareIce.TorusLimit.NativeBalancedSliceSharpTwo

/-!
# Nonempty clients for the sharp native two-slice estimate

The ordinary checkerboard and its global reversal are actual balanced states.
They lie in different explicit slices.  Thus both slices are nonempty on the
actual square-ice carrier, and the second conditional probability is evaluated
at a client rather than merely bounded abstractly.  No torus limit or E1 input
is constructed.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.NativeBalancedSliceSharpTwo.Client

open InfiniteVolume EnvironmentCompact OrderedBalancedSliceEstimate
open SquareIce.TorusLimit.NativeBalancedSliceSharpTwo
open SquareIce.TorusLimit.OrderedBalancedSliceEstimate.Client

noncomputable section

/-- The ordinary checkerboard belongs to the explicit second slice. -/
theorem checkerboard_mem_second_slice :
    twoTorusSample ∈ sharpTwoSlices 1 := by
  change twoSliceOne twoTorusSample
  decide

/-- Its global reversal belongs to the explicit first slice. -/
theorem reversed_checkerboard_mem_first_slice :
    rectReverse twoTorusSample ∈ sharpTwoSlices 0 := by
  change twoSliceZero (rectReverse twoTorusSample)
  decide

/-- The second slice is nonempty on the actual native carrier. -/
theorem second_slice_nonempty : (sharpTwoSlices 1).Nonempty :=
  ⟨twoTorusSample, checkerboard_mem_second_slice⟩

/-- The first slice is nonempty, using a state distinct from the second-slice
checkerboard client. -/
theorem first_slice_nonempty : (sharpTwoSlices 0).Nonempty :=
  ⟨rectReverse twoTorusSample, reversed_checkerboard_mem_first_slice⟩

/-- The two evaluated clients are genuinely different actual environments. -/
theorem checkerboard_clients_distinct :
    rectReverse twoTorusSample ≠ twoTorusSample :=
  reverse_twoTorusSample_ne

/-- Conditional on failure of the first explicit slice, the second slice has
actual uniform conditional probability exactly `1/3`. -/
theorem second_slice_conditional_probability_client :
    ((rectUniformMeasure 2 2)[|{ω | twoSliceZero ω}ᶜ]).real
      {ω | twoSliceOne ω} = 1 / 3 := by
  have h := sharpTwoSlices_conditional_probability 1 (by omega)
  rw [sliceUnion_sharpTwoSlices_one, sharpTwoSlices_one] at h
  exact h

/-- The checkerboard is in the union, so the exact slice-union theorem is
nonvacuous for an independently known balanced state. -/
theorem checkerboard_mem_sliceUnion :
    twoTorusSample ∈ sliceUnion sharpTwoSlices 2 := by
  rw [sliceUnion_sharpTwoSlices_two]
  exact twoTorusSample_balanced

/-- A generic size-uniform slice family is instantiated at its side-two cell;
this client makes the exact retained premises and the finite conclusion clear. -/
theorem uniform_family_client
    (S : (m l : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) (l + 1)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsub : ∀ m l n, S m l n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ m l j, j < m + 1 → ε ≤
      ((rectUniformMeasure (m + 1) (l + 1))[|
        (sliceUnion (S m l) j)ᶜ]).real (S m l j)) :
    0 < ε ∧ ε ≤ 1 / 3 :=
  ⟨hε0, uniform_native_slice_floor_le_one_third S hε1 hsub hcond⟩

end

end SquareIce.TorusLimit.NativeBalancedSliceSharpTwo.Client
