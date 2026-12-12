import SquareIce.Components.CompatibleSquareIceGeometry
import SquareIce.Components.CoherentComponentSigns
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Non-vacuous conditional sign laws

The cited physical-component E3 interface integrates bounded observables on
selected-field events.  A Bochner integral of a non-integrable function is
zero by definition.  This file isolates the resulting input-integrity issue
and the precise measurability hypothesis which removes it.

-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.E3Integrity

noncomputable section

/-! ## Actual selected geometry and component flips -/

/-- The actual component flip leaves the complete selected field unchanged. -/
lemma selectedField_environmentComponentFlip (ω : Environment) {seed : Lattice}
    (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) :
    selectedField (environmentComponentFlip ω hseed hC) = selectedField ω := by
  funext u
  change evenSpin (normalizedHeight (environmentComponentFlip ω hseed hC)) u.1 =
    evenSpin (normalizedHeight ω) u.1
  rw [normalizedHeight_environmentComponentFlip ω hseed hC]
  exact evenSpin_componentFlip (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) hseed hC u.2

/-- Agreement geometry is preserved by the actual flip, at every seed and not
only at the flipped seed. -/
lemma complementComponent_environmentComponentFlip (ω : Environment)
    {seed : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite)
    (other : Lattice) :
    complementComponent (normalizedHeight (environmentComponentFlip ω hseed hC)) other =
      complementComponent (normalizedHeight ω) other := by
  rw [normalizedHeight_environmentComponentFlip ω hseed hC]
  apply complementComponent_eq_of_step_iff
  intro v w _
  exact (oddOpenStep_componentFlip_iff (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) hseed hC v w).symm

/-- Consequently a real component flip preserves every finite marked good
cylinder, rather than merely the component being reversed. -/
lemma goodSeeds_environmentComponentFlip (ω : Environment) {seed : Lattice}
    (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite)
    (s : Finset OddFaceIndex) :
    GoodSeeds s (environmentComponentFlip ω hseed hC) ↔ GoodSeeds s ω := by
  apply goodSeeds_iff_of_selectedField_eq _ s
  exact selectedField_environmentComponentFlip ω hseed hC

/-- Membership of any selected-measurable event depends only on the selected
field; no enlargement of the conditioning sigma algebra is involved. -/
lemma mem_of_selectedField_eq {A : Set Environment}
    (hA : MeasurableSet[selectedGeometrySigma] A) {ω η : Environment}
    (h : selectedField ω = selectedField η) : ω ∈ A ↔ η ∈ A := by
  obtain ⟨B, hB, rfl⟩ := hA
  change selectedField ω ∈ B ↔ selectedField η ∈ B
  rw [h]

/-- Therefore every selected-measurable test event is literally invariant
under an actual component flip. -/
lemma mem_environmentComponentFlip_iff {A : Set Environment}
    (hA : MeasurableSet[selectedGeometrySigma] A) (ω : Environment)
    {seed : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) :
    environmentComponentFlip ω hseed hC ∈ A ↔ ω ∈ A := by
  exact mem_of_selectedField_eq hA
    (selectedField_environmentComponentFlip ω hseed hC)

/-- A bounded fair average is genuinely integrable as soon as its required
almost-everywhere strong measurability is supplied.  This applies verbatim on
every selected-event restriction in the E3 clause. -/
lemma integrable_fairAverage_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {G : Ω → ℝ} {K : ℝ}
    (hG : AEStronglyMeasurable G μ) (hbound : ∀ ω, |G ω| ≤ K) :
    Integrable G μ := by
  apply Integrable.of_bound hG K
  exact ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs] using hbound ω)

/-- Non-vacuous form of one E3 fair-sign integral, with precisely the missing
fair-side measurability premise made explicit. -/
theorem fair_sign_observable_nonvacuous {D : SquareIce.InfiniteVolume.StationaryModel}
    (S : E3PhysicalComponentSignInput D)
    (s : Finset OddFaceIndex)
    (F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ)
    (K : ℝ)
    (hbound : ∀ {ω : Environment}
      (h : GoodSeeds s ω) ε, |F h ε| ≤ K)
    (A : Set Environment) (hA : MeasurableSet[selectedGeometrySigma] A)
    (hint : Integrable
      (fun ω => if h : GoodSeeds s ω then
        F h (actualComponentSigns h) else 0)
      (D.π.restrict A))
    (hfair : AEStronglyMeasurable
      (fun ω => if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F h ε)
        else 0) (D.π.restrict A)) :
    Integrable
      (fun ω => if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F h ε)
        else 0) (D.π.restrict A) ∧
    (∫ ω in A, if h : GoodSeeds s ω then
        F h (actualComponentSigns h) else 0 ∂D.π) =
      ∫ ω in A, if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F h ε)
        else 0 ∂D.π := by
  have hK : ∀ ω, |(if h : GoodSeeds s ω then
      (𝔼 ε : physicalComponents s h → Bool, F h ε)
      else 0)| ≤ max K 0 := by
    intro ω
    by_cases h : GoodSeeds s ω
    · rw [dif_pos h]
      apply le_trans _ (le_max_left K 0)
      exact (Finset.abs_expect_le Finset.univ _).trans
        (Finset.expect_le Finset.univ_nonempty (fun ε _ => hbound h ε))
    · rw [dif_neg h, abs_zero]
      exact le_max_right K 0
  have hInt := integrable_fairAverage_of_bound hfair hK
  exact ⟨hInt, S.fair_sign_observable s F K (fun h ε => hbound h ε) A hA hint⟩

end

end SquareIce.ComponentBandBridge.CompatibleO1.E3Integrity
