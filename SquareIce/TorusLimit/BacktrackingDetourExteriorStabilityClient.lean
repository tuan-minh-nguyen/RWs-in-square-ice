import SquareIce.TorusLimit.BacktrackingDetourExteriorStability
import SquareIce.TorusLimit.BacktrackingUpperDetourSurgeryClient

set_option warningAsError true

/-!
# A genuine lower-arc change with an unchanged backtracking replacement

Starting from the actual finite-spin `lexEnvelopeHeight`, delete the two lower
arc vertices `(2,40)` and `(3,39)` from the prescribed positive-spin set. The
result is another one-Lipschitz full-plane square-ice height. The original
lower detour is no longer positive-signed, but exterior stability proves that
the exact upper-contact replacement remains the same self-avoiding crossing.
-/

open scoped ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior.NativeClient

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMPolarExplored
open UpperContactClient

noncomputable section

/-- The old positive-spin prescription with precisely the two removed-arc
vertices deleted. -/
def lowerArcSpins : Finset Lattice :=
  ((insert 0 lexEnvelopeVertices).erase (2, 40)).erase (3, 39)

/-- A new genuine one-Lipschitz full-plane height on the changed spin set. -/
noncomputable def lowerArcPerturbedHeight : Lattice → ℤ :=
  finiteEvenSpinHeight lowerArcSpins

lemma lowerArcPerturbedHeight_oneLipschitz : OneLipschitz lowerArcPerturbedHeight :=
  finiteEvenSpinHeight_oneLipschitz lowerArcSpins

lemma lowerArcPerturbedHeight_zero : lowerArcPerturbedHeight 0 = 0 := by
  apply finiteEvenSpinHeight_zero_of_mem
  norm_num [lowerArcSpins]
  decide

/-- The actual full-plane square-ice environment for the changed height. -/
noncomputable def lowerArcPerturbedState : Environment :=
  arrowOfHeight lowerArcPerturbedHeight lowerArcPerturbedHeight_oneLipschitz

lemma normalizedHeight_lowerArcPerturbedState :
    normalizedHeight lowerArcPerturbedState = lowerArcPerturbedHeight := by
  exact (normalizedHeight_unique lowerArcPerturbedHeight_zero
    (arrowOfHeight_rep lowerArcPerturbedHeight
      lowerArcPerturbedHeight_oneLipschitz)).symm

/-- The two displayed points are exactly the explored lower arc. -/
theorem mem_lowerArcRegion_iff {v : Lattice} :
    v ∈ lowerArcRegion lexTopUpperContactDetour ↔ v = (2, 40) ∨ v = (3, 39) := by
  simp [lowerArcRegion, lexTopUpperContactDetour, or_comm]

/-- Away from the complete removed arc, the old and perturbed heights coincide. -/
theorem lexEnvelopeHeight_eq_perturbed_outside_lowerArc (v : Lattice)
    (hv : v ∉ lowerArcRegion lexTopUpperContactDetour) :
    lexEnvelopeHeight v = lowerArcPerturbedHeight v := by
  by_cases hv40 : v = (2, 40)
  · subst v
    exact (hv (mem_lowerArcRegion_iff.mpr (Or.inl rfl))).elim
  by_cases hv39 : v = (3, 39)
  · subst v
    exact (hv (mem_lowerArcRegion_iff.mpr (Or.inr rfl))).elim
  simp [lowerArcPerturbedHeight, lowerArcSpins, lexEnvelopeHeight,
    finiteEvenSpinHeight, hv40, hv39]

/-- The first erased lower-arc vertex genuinely changes height and sign. -/
theorem lowerArcPerturbedHeight_two40 :
    lowerArcPerturbedHeight (2, 40) = 2 ∧ lexEnvelopeHeight (2, 40) = 0 ∧
      evenSpin lowerArcPerturbedHeight (2, 40) = -1 := by
  norm_num [lowerArcPerturbedHeight, lowerArcSpins, lexEnvelopeHeight,
    lexEnvelopeVertices, finiteEvenSpinHeight, evenSpin, signPow,
    EvenFace, Int.even_iff]

/-- The second erased lower-arc vertex genuinely changes height and sign. -/
theorem lowerArcPerturbedHeight_three39 :
    lowerArcPerturbedHeight (3, 39) = 2 ∧ lexEnvelopeHeight (3, 39) = 0 ∧
      evenSpin lowerArcPerturbedHeight (3, 39) = -1 := by
  norm_num [lowerArcPerturbedHeight, lowerArcSpins, lexEnvelopeHeight,
    lexEnvelopeVertices, finiteEvenSpinHeight, evenSpin, signPow,
    EvenFace, Int.even_iff]

/-- The original lower detour is no longer a positive signed path. -/
theorem not_signed_lowerArcPerturbedHeight :
    ¬ SignedAgreementPath lowerArcPerturbedHeight 1 lexGeometricUpperPath := by
  intro hp
  have hmem : (2, 40) ∈ lexGeometricUpperPath := by
    norm_num [lexGeometricUpperPath]
  have hs := (List.forall_iff_forall_mem.mp hp.1 (2, 40) hmem).2
  rw [lowerArcPerturbedHeight_two40.2.2] at hs
  norm_num at hs

/-- Nevertheless, exterior stability preserves the literal replacement
crossing on the perturbed height. -/
theorem lowerArcPerturbed_replacement_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex lowerArcPerturbedHeight 0 2 0 1 2
      lexTopUpperContactDetour.replacement := by
  apply selfAvoidingPathCrossingAtStartIndex_replacement_of_sameLowerArcExterior
    lexTopUpperContactDetour
    lexGeometricTopChordPath_envelope_selfAvoiding
    lexGeometricUpperPath_envelope_selfAvoiding
    separated_lexTopUpperContactDetour
  exact lexEnvelopeHeight_eq_perturbed_outside_lowerArc

/-- The same replacement crossing on the normalized height of the actual
perturbed square-ice environment. -/
theorem normalized_lowerArcPerturbed_replacement_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex (normalizedHeight lowerArcPerturbedState)
      0 2 0 1 2 lexTopUpperContactDetour.replacement := by
  rw [normalizedHeight_lowerArcPerturbedState]
  exact lowerArcPerturbed_replacement_selfAvoiding

/-- Combined native check: the actual environment changes the removed path's
sign, while the exact upper chord remains a crossing and retains no removed
vertex. No highest-path assertion is made for the perturbed configuration. -/
theorem normalized_lowerArcPerturbation_client :
    lexTopUpperContactDetour.replacement = lexGeometricTopChordPath ∧
    SelfAvoidingPathCrossingAtStartIndex (normalizedHeight lowerArcPerturbedState)
        0 2 0 1 2 lexGeometricTopChordPath ∧
    ¬ SignedAgreementPath (normalizedHeight lowerArcPerturbedState)
        1 lexGeometricUpperPath ∧
    ∀ v ∈ lexTopUpperContactDetour.lowerPrefix,
      v ∉ lexTopUpperContactDetour.replacement := by
  rw [normalizedHeight_lowerArcPerturbedState]
  refine ⟨replacement_lexTopUpperContactDetour, ?_, not_signed_lowerArcPerturbedHeight, ?_⟩
  · rw [← replacement_lexTopUpperContactDetour]
    exact lowerArcPerturbed_replacement_selfAvoiding
  · intro v hv
    exact lowerArc_lexTopUpperContactDetour_not_mem_replacement hv

end

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior.NativeClient
