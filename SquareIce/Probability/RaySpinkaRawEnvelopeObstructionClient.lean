import SquareIce.Probability.RaySpinkaRawEnvelopeObstruction
import SquareIce.Probability.RaySpinkaInitialLoopPosteriorClient

set_option warningAsError true

/-!
# Finite-uniform realization of the raw-envelope countermodel

The countermodel is restricted to the actual alternating-boundary height
carrier on the radius-sixteen diamond. It has nonzero finite-uniform source
mass. No source-simple envelope obstruction or probability tail is claimed.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.RawEnvelopeObstruction.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.InitialLoopPosterior.Client
open SquareIce.RaySpinka.RawEnvelopeObstruction
open SquareIce.RaySpinka.GenuineExplorationLawM2
open LoopGeometry

noncomputable section
local instance rawEnvelopeClientPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

private lemma natAbs_modEq_client (x : ℤ) : (x.natAbs : ℤ) % 2 = x % 2 := by
  by_cases hx : 0 ≤ x
  · rw [Int.natAbs_of_nonneg hx]
  · have hx' : 0 ≤ -x := by omega
    have hn : ((-x).natAbs : ℤ) = -x := Int.natAbs_of_nonneg hx'
    rw [← Int.natAbs_neg x]
    change ((-x).natAbs : ℤ) % 2 = x % 2
    rw [hn]
    omega

private lemma evenVertex_of_latticeRadius_sixteen {z : ℤ × ℤ}
    (hr : latticeRadius z = 16) : EvenVertex z := by
  rw [EvenVertex, Int.even_iff]
  have hx := natAbs_modEq_client z.1
  have hy := natAbs_modEq_client z.2
  have hrZ : (z.1.natAbs : ℤ) + (z.2.natAbs : ℤ) = 16 := by
    exact_mod_cast hr
  omega

/-- The actual radius-sixteen diamond has the finite-model connectivity
hypotheses, using the established general diamond proofs. -/
theorem diamondSixteen_finiteSimplyConnected :
    FiniteSimplyConnected (diamond 16) :=
  ⟨diamond_vertexConnected 16, diamond_complement_vertexConnected 16⟩

/-- Restriction of the full-plane countermodel to the actual finite
alternating-boundary carrier. -/
def envelopeHeight01 : FiniteAlternating.Height01 (diamond 16) where
  val z := envelopeHeight z.1
  property := by
    constructor
    · intro z w hzw
      exact (isHeight_iff_adjacent _).mp envelopeHeight_isHeight z.1 w.1 hzw
    · intro z hz
      have hc : z.1 ∈ repeatedCircuit 16 := by
        rcases (mem_internalBoundary z).mp hz with he | hn | hw | hs
        · exact mem_repeatedCircuit_of_inside_outside z.2 he (Or.inl rfl)
        · exact mem_repeatedCircuit_of_inside_outside z.2 hn
            (Or.inr (Or.inr (Or.inl rfl)))
        · exact mem_repeatedCircuit_of_inside_outside z.2 hw
            (Or.inr (Or.inl (by simp [east, west])))
        · exact mem_repeatedCircuit_of_inside_outside z.2 hs
            (Or.inr (Or.inr (Or.inr (by simp [north, south]))))
      have hr : latticeRadius z.1 = 16 := mem_repeatedCircuit_iff.mp hc
      change envelopeHeight z.1 = parityHeight z.1
      rw [envelopeHeight_eq_zero_of_radius_sixteen hr]
      simp [parityHeight, evenVertex_of_latticeRadius_sixteen hr]

/-- The explicit sample has nonzero mass in the actual finite-uniform
alternating-boundary source law. -/
theorem envelopeHeight01_support :
    envelopeHeight01 ∈ (uniformHeight01Law (diamond 16)
      diamondSixteen_finiteSimplyConnected).support := by
  simp [uniformHeight01Law]

/-- One package of the exact bounded result: an actual finite-uniform source
sample, full-plane unit-step extension, two nonterminal raw children, failure
of the unqualified envelope, and preservation of raw height uniqueness. -/
theorem envelope_actual_finite_countermodel :
    envelopeHeight01 ∈ (uniformHeight01Law (diamond 16)
        diamondSixteen_finiteSimplyConnected).support ∧
      IsHeight envelopeHeight ∧
      EssentialChildGeometry envelopePositiveGeometry envelopeParent ∧
      EssentialChildGeometry envelopeNegativeGeometry envelopeParent ∧
      ¬ EssentialChildEnvelope envelopeParent ∧
      ¬ GenuineExplorationHistory.EssentialDescendantGeometry 1 envelopeParent ∧
      EssentialChildHeightUnique envelopeParent := by
  exact ⟨envelopeHeight01_support, envelopeHeight_isHeight,
    envelopePositiveGeometry_eligible, envelopeNegativeGeometry_eligible,
    not_essentialChildEnvelope_envelopeParent,
    not_essentialDescendantGeometry_one_envelopeParent, envelopeParent_heightUnique⟩

end
end SquareIce.RaySpinka.RawEnvelopeObstruction.Client
