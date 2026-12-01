import SquareIce.TorusLimit.GeometricPartialCircuitEvents
import SquareIce.TorusLimit.ProjectedBothZeroFourPointObstruction

set_option warningAsError true

/-!
# Independent geometric-fidelity checks

This private client strengthens two existing obstructions without turning them
into the DKKLM circuit estimate.  The two implementations of the signed
projection are identified definitionally.  The explicit period-four
counterexample therefore rules out the universal summed-atom premise.  At the
nondegenerate period-32 scale, the supported negative representative has a
genuine open circuit but no centre-surrounding open circuit.  Its fixed open
circuit has positive mass; no positive mass is inferred for the surrounding
event.
-/

open scoped ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.M6GeometricFidelity

open InfiniteVolume
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit
open SquareIce.TorusLimit.DKKLMAuxiliary.SurroundingCircuitBridge
open SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMAuxiliary.Lemma18_5Transport
open SquareIce.TorusLimit.DKKLMAuxiliary.HomogeneousCircuitObstruction

noncomputable section

/-- The two source modules use the same literal signed observation. -/
theorem signedObservation_eq_bothZeroSignedProjection {L : ℕ} [NeZero L]
    (a : ZeroWindingState L) :
    signedObservation a =
      ProjectedBothZeroFourPointObstruction.bothZeroSignedProjection a := rfl

/-- Consequently their normalized projected both-zero laws coincide. -/
theorem projectedBothZeroPMF_eq_obstruction (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (c : ℝ≥0) (hc : 1 ≤ c) :
    projectedBothZeroPMF L c hc =
      ProjectedBothZeroFourPointObstruction.projectedBothZeroPMF L c hc := rfl

/-- The summed-atom premise cannot be asserted universally on the projected
both-zero law.  This transports the existing explicit counterexample to the
name used by the geometric comparison; it says nothing about DKKLM (330). -/
theorem projectedBothZeroPMF_univ_atomLattice_fails
    [Nonempty (ZeroWindingEnvironment 4)] :
    ¬ (∀ a ∈ (Set.univ : Set (ProjectedSignedState 4)),
      ∀ b ∈ (Set.univ : Set (ProjectedSignedState 4)),
      pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) a *
          pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) b ≤
        pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) (a ⊓ b) *
          pmfRealWeight (projectedBothZeroPMF 4 1 le_rfl) (a ⊔ b)) := by
  intro h
  apply ProjectedBothZeroFourPointObstruction.projectedBothZeroPMF_fourPoint_fails
  exact h _ (Set.mem_univ _) _ (Set.mem_univ _)

/-- The nondegenerate negative state's unit circuit is genuinely open in the
actual signed auxiliary configuration, not merely an agreement circuit. -/
theorem nondegenerateNegativeState_actualOpenCircuit :
    actualOpenObservationCircuit nondegenerateNegativeState false
      nondegenerateCircuit := by
  apply actualOpenObservationCircuit_of_signedAgreementCircuit_of_canonicalEdges
    (by decide) nondegenerateNegativeState false nondegenerateCircuit
  · simpa only [observationSign] using nondegenerateNegativeState_circuit
  · rfl

/-- The same state belongs to the preimage of the fixed open-circuit event. -/
theorem nondegenerateNegativeState_mem_fixedOpenCircuitPreimage :
    nondegenerateNegativeState ∈ signedObservation ⁻¹'
      negativeOpenCircuitEvent (L := 32) nondegenerateCircuit := by
  rw [signedObservation_preimage_negativeOpenCircuitEvent]
  exact nondegenerateNegativeState_actualOpenCircuit

/-- Nevertheless, no circuit at this state satisfies all the annulus, Jordan
centre and polar-interior requirements of the surrounding event. -/
theorem nondegenerateNegativeState_not_mem_openSurroundingEvent :
    nondegenerateNegativeState ∉
      negativeCircuitPreimage nondegenerateDomain 0 4 8 := by
  intro h
  exact nondegenerateNegativeState_not_mem_surroundingEvent
    (negativeCircuitPreimage_subset_surroundingAgreementEvent
      (by decide) nondegenerateDomain 0 4 8 h)

/-- Exact event-level separation from the older support-only annular event. -/
theorem nondegenerateSupportOnlyEvent_ne_openSurroundingEvent :
    interiorNegativeAnnularCircuitEvent nondegenerateDomain 0 4 8 ≠
      negativeCircuitPreimage nondegenerateDomain 0 4 8 := by
  intro heq
  have hmem := nondegenerateNegativeState_mem_supportOnlyEvent
  rw [heq] at hmem
  exact nondegenerateNegativeState_not_mem_openSurroundingEvent hmem

/-- The fixed genuine open circuit is charged by the actual both-zero law.
This is nonvacuity of a non-surrounding event, not a scale-uniform bound and
not positivity of `negativeCircuitPreimage`. -/
theorem zeroWindingPMF_nondegenerateFixedOpenCircuit_pos :
    0 < (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
      (signedObservation ⁻¹'
        negativeOpenCircuitEvent (L := 32) nondegenerateCircuit) := by
  have hatom : 0 < zeroWindingPMF 32 1 le_rfl nondegenerateNegativeState :=
    lt_of_le_of_ne bot_le (Ne.symm
      ((PMF.mem_support_iff _ _).mp nondegenerateNegativeState_mem_support))
  have hsingle : zeroWindingPMF 32 1 le_rfl nondegenerateNegativeState ≤
      (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
        (signedObservation ⁻¹'
          negativeOpenCircuitEvent (L := 32) nondegenerateCircuit) := by
    calc
      zeroWindingPMF 32 1 le_rfl nondegenerateNegativeState =
          (zeroWindingPMF 32 1 le_rfl).toOuterMeasure
            {nondegenerateNegativeState} :=
        (PMF.toOuterMeasure_apply_singleton _ _).symm
      _ ≤ _ := measure_mono (Set.singleton_subset_iff.mpr
        nondegenerateNegativeState_mem_fixedOpenCircuitPreimage)
  exact hatom.trans_le hsingle

end

end SquareIce.TorusLimit.DKKLMAuxiliary.M6GeometricFidelity
