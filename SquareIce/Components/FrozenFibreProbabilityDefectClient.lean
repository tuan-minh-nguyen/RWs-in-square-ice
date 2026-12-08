import SquareIce.Components.FourTorusRemoteFibreClient
import SquareIce.Components.FrozenFibreProbabilityDefect

set_option autoImplicit false
set_option warningAsError true

/-!
# A normalized frozen-minus blocker on the actual four-torus fibre

The accepted period-four remote fibre is used as a non-vacuity client for the
general legal-sign coupling. Its 24 frozen-minus configurations have conditional
mass `3/5`, not merely cardinality 24. The exact defect identity then accounts
for the plus mass `1/5`, with no frozen-comparison hypothesis.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment
open SquareIce.Environment.Torus SquareIce.InfiniteVolume
open scoped BigOperators ENNReal Classical

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FrozenDefect.FourClient

open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FourRemoteFibre

noncomputable section

/-- The actual period-four fibre has no frozen-plus set. -/
theorem negativeRemoteFrozenPlus_eq_empty :
    remoteFrozenPlus fourTarget negativeRemoteCylinder negativeRemoteHeight = ∅ :=
  Finset.card_eq_zero.mp card_negativeRemoteFrozenPlus

/-- Frozen-plus mass vanishes under the actual conditional fibre law. -/
theorem negativeRemoteFrozenPlusProbability_eq_zero :
    remoteFrozenPlusProbability fourTarget negativeRemoteCylinder
      negativeRemoteHeight = 0 := by
  rw [remoteFrozenPlusProbability_eq_div, card_negativeRemoteFrozenPlus]
  norm_num

/-- The 24 frozen-minus configurations have exact normalized mass `3/5`. -/
theorem negativeRemoteFrozenMinusProbability_eq_three_fifths :
    remoteFrozenMinusProbability fourTarget negativeRemoteCylinder
      negativeRemoteHeight = (3 : ℝ) / 5 := by
  rw [remoteFrozenMinusProbability_eq_div, card_negativeRemoteFrozenMinus,
    remoteFibre_negativeRemoteCylinder, card_negativeRemoteCylinder]
  norm_num

/-- The frozen-minus blocker is nonempty in probability, with the literal
conditional denominator retained. -/
theorem negativeRemoteFrozenMinusProbability_pos :
    0 < remoteFrozenMinusProbability fourTarget negativeRemoteCylinder
      negativeRemoteHeight := by
  rw [negativeRemoteFrozenMinusProbability_eq_three_fifths]
  norm_num

/-- The legal-sign coupling and frozen residual account for all mass on the
actual period-four fibre: `2/5 + 3/5 = 1`. -/
theorem negativeRemote_normalized_defect_identity :
    2 * remotePlusProbability fourTarget negativeRemoteCylinder negativeRemoteHeight +
      remoteFrozenMinusProbability fourTarget negativeRemoteCylinder
        negativeRemoteHeight = 1 := by
  have h := two_mul_remotePlusProbability_add_remoteFrozenMinusProbability_eq
    offOrbitEvent_negativeRemoteCylinder negativeRemoteHeight
  rw [negativeRemoteFrozenPlusProbability_eq_zero, add_zero] at h
  exact h

/-- The accepted plus value is exactly the value forced by the normalized
frozen-minus blocker; this is a client of the general mechanism, not a new
finite enumeration. -/
theorem negativeRemotePlusProbability_eq_blocker_formula :
    remotePlusProbability fourTarget negativeRemoteCylinder negativeRemoteHeight =
      (1 - remoteFrozenMinusProbability fourTarget negativeRemoteCylinder
        negativeRemoteHeight) / 2 :=
  remotePlusProbability_eq_one_sub_remoteFrozenMinusProbability_div_two
    offOrbitEvent_negativeRemoteCylinder negativeRemoteFrozenPlus_eq_empty

/-- The general blocker lower bound returns the sharp `1/5` on the actual
period-four example. -/
theorem negativeRemote_blocker_bound_eq_one_fifth :
    (1 - (3 : ℝ) / 5) / 2 ≤
      remotePlusProbability fourTarget negativeRemoteCylinder negativeRemoteHeight := by
  apply one_sub_div_two_le_remotePlusProbability_of_remoteFrozenMinusProbability_le
    offOrbitEvent_negativeRemoteCylinder negativeRemoteFrozenPlus_eq_empty
  rw [negativeRemoteFrozenMinusProbability_eq_three_fifths]

end

end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FrozenDefect.FourClient
