import SquareIce.Components.FrozenFibreBufferFidelity
import SquareIce.TorusLimit.NativeFourTorusFlatSectorFloor

set_option autoImplicit false
set_option warningAsError true

/-!
# Period-four client of the buffered-event fidelity certificate

The client uses the actual 990-element signed zero-winding four-torus and its
uniform law.  The exact neighbour-pinning event has mass `1/990`; the retained
remote fibre is nonempty and has normalized remote-plus mass zero.  Yet the
same event is not measurable for `rectangleExteriorSigma` at the literal
rectangle `[1,2] × [-24,24]`, whose buffer has radius `1/5`.

Thus the obstruction cannot be inserted as the event `E` in the (325) premise
of `ConditionalInput`, and it does not refute (325) or the small-width step
(333).  No open positive bound is asserted.
-/

open SquareIce SquareIce.TorusLimit SquareIce.Environment
open SquareIce.Environment.Torus SquareIce.InfiniteVolume
open MeasureTheory Set
open scoped BigOperators ENNReal Classical

namespace SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FrozenDefect.NeighbourPinning.BufferFidelity.Client

open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FrozenDefect.NeighbourPinning
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FrozenDefect.NeighbourPinning.BufferFidelity
open SquareIce.UnpinnedDKKLM.FullPlaneConditional

noncomputable section

/-- Discrete measurability for the original finite uniform law; the comap in
`rectangleExteriorSigma` below is separately specified and is not replaced by
this instance. -/
instance fourBufferTorusHeightMeasurableSpace : MeasurableSpace (TorusHeight 4) := ⊤

/-- Read a normalized periodic height as a full-plane height function. -/
def periodFourPlaneHeight (h : TorusHeight 4) : Lattice → ℤ := h.1.1

/-- The exact pinning event as a set on the actual uniform-law carrier. -/
def periodFourPinnedEvent : Set (TorusHeight 4) :=
  {h | h ∈ pinnedFrozenFourCylinder}

/-- It is a genuine retained off-orbit event. -/
theorem periodFour_offOrbitEvent :
    OffOrbitEvent pinnedFrozenTarget pinnedFrozenFourCylinder :=
  offOrbitEvent_exactOffOrbitHeightCylinder _ _

/-- The event is exactly one atom. -/
theorem periodFourPinnedEvent_eq_singleton :
    periodFourPinnedEvent = {frozenFourHeight} := by
  ext h
  change h ∈ pinnedFrozenFourCylinder ↔ h ∈ ({frozenFourHeight} : Set (TorusHeight 4))
  rw [pinnedFrozenFourCylinder_eq_singleton]
  exact Finset.mem_singleton

/-- Its exact uniform mass is `1/990`, not zero. -/
theorem uniform_periodFourPinnedEvent_mass :
    (PMF.uniformOfFintype (TorusHeight 4)).toMeasure periodFourPinnedEvent =
      (1 : ℝ≥0∞) / 990 := by
  classical
  rw [PMF.toMeasure_uniformOfFintype_apply]
  · have hc : Fintype.card periodFourPinnedEvent = 1 := by
      rw [periodFourPinnedEvent_eq_singleton]
      simp
    rw [hc, TorusLimit.NativeFourTorusFlatSectorFloor.card_torusHeight_four]
    norm_num
  · exact MeasurableSet.of_discrete

/-- Positivity of the conditioning denominator on the actual finite law. -/
theorem uniform_periodFourPinnedEvent_mass_pos :
    0 < (PMF.uniformOfFintype (TorusHeight 4)).toMeasure periodFourPinnedEvent := by
  rw [uniform_periodFourPinnedEvent_mass]
  norm_num

/-- The complete retained remote relation fibre is the same singleton. -/
theorem periodFour_remoteFibre :
    remoteFibre pinnedFrozenTarget pinnedFrozenFourCylinder frozenFourHeight =
      {frozenFourHeight} := by
  apply remoteFibre_exactOffOrbitHeightCylinder_eq_singleton
    (u := pinnedFrozenTarget + (1, 0)) (w := pinnedFrozenTarget + (0, 1))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · norm_num [pinnedFrozenTarget, frozenFourHeight_apply, frozenFourFunction,
      triangleFour, Int.add_emod, Int.emod_eq_of_lt]

/-- Non-vacuity of the retained conditional fibre is witnessed directly. -/
theorem periodFour_remoteFibre_nonempty :
    (remoteFibre pinnedFrozenTarget pinnedFrozenFourCylinder frozenFourHeight).Nonempty := by
  rw [periodFour_remoteFibre]
  exact Finset.singleton_nonempty _

/-- Total mass under the normalized retained-fibre kernel is one. -/
theorem periodFour_remoteTotalProbability :
    remoteTotalProbability pinnedFrozenTarget pinnedFrozenFourCylinder frozenFourHeight = 1 :=
  remoteTotalProbability_eq_one _ _ _

/-- The actual normalized remote-plus mass is zero. -/
theorem periodFour_remotePlusProbability :
    remotePlusProbability pinnedFrozenTarget pinnedFrozenFourCylinder frozenFourHeight = 0 := by
  apply remotePlusProbability_exactOffOrbitHeightCylinder_eq_zero
    (u := pinnedFrozenTarget + (1, 0)) (w := pinnedFrozenTarget + (0, 1))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · norm_num [pinnedFrozenTarget, frozenFourHeight_apply, frozenFourFunction,
      triangleFour, Int.add_emod, Int.emod_eq_of_lt]
  · exact evenSpin_frozenFour

/-- The critical premise of `ConditionalInput.rectangle` fails at the literal
buffered rectangle.  This proves event-class exclusion, not the negation of
its probability estimate for measurable events. -/
theorem periodFourPinnedEvent_not_measurableSet :
    ¬ MeasurableSet[rectangleExteriorSigma periodFourPlaneHeight 0 1 0]
      periodFourPinnedEvent :=
  not_measurableSet_pinnedFrozenFourCylinder 0 1 0

/-- The distinguishing raw-height face has zero `ℓ∞` distance to the
rectangle, hence lies below the required `1/5` buffer radius. -/
theorem periodFour_bufferWitnessFace_infDist :
    Metric.infDist (Pick.toReal bufferWitnessFace)
      (crossingRectangle (0 : Lattice) 1 0) = 0 :=
  bufferWitnessFace_infDist

/-- The same even face is absent from the exterior support used by the sigma
field, independently of the discrete ambient measurable-space instance. -/
theorem periodFour_bufferWitnessFace_not_mem_support :
    bufferWitnessFace ∉ rectangleExteriorSupport (0 : Lattice) 1 0 :=
  bufferWitnessFace_not_mem_rectangleExteriorSupport

/-- At that interior face the raw heights differ (`0` versus `-4`), while the
spins observed by the exterior field coincide. -/
theorem periodFour_bufferWitnessFace_spin_agreement :
    evenSpin interiorAlternateHeight.1.1 bufferWitnessFace =
      evenSpin frozenFourHeight.1.1 bufferWitnessFace :=
  evenSpin_interiorAlternateHeight _ bufferWitnessFace_even

end

end SquareIce.CrossingFirstMoment.OrbitFiniteEnergy.FrozenDefect.NeighbourPinning.BufferFidelity.Client
