import SquareIce.Probability.RaySpinkaUnconditionedSignIndependence

set_option warningAsError true

/-!
# Client checks for unconditioned sign independence

The first theorem instantiates the full-carrier list law with the integrated
one-step stopped geometry.  It does not assume that the survival fibre is
nonempty.  The second records the exact exponential bound for a constant sign
list of arbitrary length.  Neither theorem is Proposition 4.1 or O1.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.UnconditionedSignIndependence.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.UnconditionedSignGroup
open SquareIce.RaySpinka.UnconditionedSignIndependence
open LoopGeometry

noncomputable section

#check @SquareIce.RaySpinka.UnconditionedSignIndependence.fullStageReflection_involution
#check @SquareIce.RaySpinka.UnconditionedSignIndependence.interiorUniformLaw_expect_depthWeighted_history_signProducts
#check @SquareIce.RaySpinka.UnconditionedSignIndependence.probability_stageOutcomeEvent_of_length
#check @SquareIce.RaySpinka.UnconditionedSignIndependence.probability_stageOutcomeEvent_eq_of_length

variable {v : ℤ × ℤ}

/-- Nonvacuous one-step instantiation through the already integrated raw
one-step geometry.  Both probabilities are on the complete interior carrier. -/
theorem probability_one_stageOutcomeEvent
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0)
    (hgeom : InteriorTraceGeometry γ a H hH)
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)]
    (D : EssentialHistory B) (b : Bool) :
    Coupling.probability (interiorUniformLaw γ a H)
        (stageOutcomeEvent B γ a H hH 1 D [b]) =
      (1 / 2 : ℝ) * Coupling.probability (interiorUniformLaw γ a H)
        (stageDepthHistoryEvent B γ a H hH 1 D) := by
  simpa using probability_stageOutcomeEvent_of_length B γ a ha H hH 1
    (stoppedHistoryGeometry_one γ a ha H hH hgeom) D [b] rfl

/-- A complete constant sign list has exponentially small unconditioned mass
at every fixed domain history, with no positive-fibre hypothesis. -/
theorem probability_stageOutcomeEvent_replicate_le_two_pow_neg
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hgeom : StoppedHistoryGeometry γ a ha H hH n)
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)]
    (D : EssentialHistory B) (b : Bool) :
    Coupling.probability (interiorUniformLaw γ a H)
        (stageOutcomeEvent B γ a H hH n D (List.replicate n b)) ≤
      (1 / 2 : ℝ) ^ n := by
  exact probability_stageOutcomeEvent_le_two_pow_neg B γ a ha H hH n hgeom D _ (by simp)

end
end SquareIce.RaySpinka.UnconditionedSignIndependence.Client
