import SquareIce.Components.FrozenFibreNeighbourPinning

set_option autoImplicit false
set_option warningAsError true

/-!
# Concrete period-eight client of exact neighbour pinning

This client uses the actual signed zero-winding `TorusHeight 8` carrier and the
literal normalized remote-fibre law. It checks that the conditioning event is
nonempty and off-orbit, that the complete remote fibre has one atom and total
mass one, and that its frozen-minus and remote-plus masses are one and zero.
The general source supplies the unequal-neighbour premise separately.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment
open SquareIce.Environment.Torus SquareIce.InfiniteVolume
open scoped BigOperators ENNReal Classical

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FrozenDefect.NeighbourPinning.Client

open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FrozenDefect
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FrozenDefect.NeighbourPinning

noncomputable section

/-- The retained period-eight event really is an off-orbit event. -/
theorem periodEight_offOrbitEvent :
    OffOrbitEvent pinnedFrozenTarget (pinnedFrozenCylinder 1) :=
  offOrbitEvent_pinnedFrozenCylinder 1

/-- The complete period-eight relation fibre is exactly the frozen atom. -/
theorem periodEight_remoteFibre :
    remoteFibre pinnedFrozenTarget (pinnedFrozenCylinder 1)
      (frozenFourHeightMultiple 1) = {frozenFourHeightMultiple 1} :=
  remoteFibre_pinnedFrozenCylinder 1

/-- Its conditional denominator is exactly one, hence positive. -/
theorem periodEight_remoteFibre_card :
    (remoteFibre pinnedFrozenTarget (pinnedFrozenCylinder 1)
      (frozenFourHeightMultiple 1)).card = 1 := by
  rw [periodEight_remoteFibre]
  simp

/-- Non-vacuity is witnessed directly on the actual retained relation fibre. -/
theorem periodEight_remoteFibre_nonempty :
    (remoteFibre pinnedFrozenTarget (pinnedFrozenCylinder 1)
      (frozenFourHeightMultiple 1)).Nonempty := by
  rw [periodEight_remoteFibre]
  exact Finset.singleton_nonempty _

/-- The original conditional PMF puts its full mass on the frozen atom. -/
theorem periodEight_conditional_atom :
    remoteEvenSpinConditionalLaw pinnedFrozenTarget (pinnedFrozenCylinder 1)
      (frozenFourHeightMultiple 1) (frozenFourHeightMultiple 1) = 1 := by
  rw [remoteEvenSpinConditionalLaw_apply_of_mem]
  · rw [periodEight_remoteFibre]
    norm_num
  · rw [periodEight_remoteFibre]
    exact Finset.mem_singleton_self _

/-- The four signed classes have cardinalities `(0,0,0,1)` on period eight. -/
theorem periodEight_signed_card_partition :
    ((remoteLegalPlus pinnedFrozenTarget (pinnedFrozenCylinder 1)
        (frozenFourHeightMultiple 1)).card,
      (remoteLegalMinus pinnedFrozenTarget (pinnedFrozenCylinder 1)
        (frozenFourHeightMultiple 1)).card,
      (remoteFrozenPlus pinnedFrozenTarget (pinnedFrozenCylinder 1)
        (frozenFourHeightMultiple 1)).card,
      (remoteFrozenMinus pinnedFrozenTarget (pinnedFrozenCylinder 1)
        (frozenFourHeightMultiple 1)).card) = (0, 0, 0, 1) := by
  have hc := remote_signedPartition_pinnedFrozenCylinder 1
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  norm_num

/-- The total conditional mass is one on the same nonempty singleton fibre. -/
theorem periodEight_total_mass :
    remoteTotalProbability pinnedFrozenTarget (pinnedFrozenCylinder 1)
      (frozenFourHeightMultiple 1) = 1 :=
  remoteTotalProbability_eq_one _ _ _

/-- The exact normalized frozen-minus mass on period eight is one. -/
theorem periodEight_frozenMinus_mass :
    remoteFrozenMinusProbability pinnedFrozenTarget (pinnedFrozenCylinder 1)
      (frozenFourHeightMultiple 1) = 1 :=
  remoteFrozenMinusProbability_pinnedFrozenCylinder 1

/-- The exact normalized frozen-plus mass on period eight is zero. -/
theorem periodEight_frozenPlus_mass :
    remoteFrozenPlusProbability pinnedFrozenTarget (pinnedFrozenCylinder 1)
      (frozenFourHeightMultiple 1) = 0 :=
  remoteFrozenPlusProbability_pinnedFrozenCylinder 1

/-- The exact normalized remote-plus mass on period eight is zero. -/
theorem periodEight_plus_mass :
    remotePlusProbability pinnedFrozenTarget (pinnedFrozenCylinder 1)
      (frozenFourHeightMultiple 1) = 0 :=
  remotePlusProbability_pinnedFrozenCylinder 1

/-- The normalized defect identity is consistent with, and does not improve,
the zero-plus endpoint: `2 * 0 + 1 = 1 + 0`. -/
theorem periodEight_normalized_defect_endpoint :
    2 * remotePlusProbability pinnedFrozenTarget (pinnedFrozenCylinder 1)
        (frozenFourHeightMultiple 1) +
      remoteFrozenMinusProbability pinnedFrozenTarget (pinnedFrozenCylinder 1)
        (frozenFourHeightMultiple 1) =
    1 + remoteFrozenPlusProbability pinnedFrozenTarget (pinnedFrozenCylinder 1)
      (frozenFourHeightMultiple 1) :=
  two_mul_remotePlusProbability_add_remoteFrozenMinusProbability_eq
    (offOrbitEvent_pinnedFrozenCylinder 1) _

-- The general source certificate `frozenFourMultiple_pinned_neighbours_ne`
-- already supplies the unequal-neighbour premise at every volume.

/-- The uniform bound fails already on the genuine period-eight retained
fibre, not just in an abstract family over unspecified examples. -/
theorem periodEight_refutes_any_positive_uniform_constant :
    ¬ ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ,
      letI : NeZero (4 * (m + 1)) := ⟨by omega⟩
      η ≤ remotePlusProbability pinnedFrozenTarget (pinnedFrozenCylinder m)
        (frozenFourHeightMultiple m) :=
  no_positive_uniform_plus_bound_on_pinnedFrozenCylinder

end

end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FrozenDefect.NeighbourPinning.Client
