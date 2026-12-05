import SquareIce.Probability.RaySpinkaProtectedHistoryPhase

set_option warningAsError true
set_option autoImplicit false

/-!
# Independent clients of the protected-limit coherent phase

These examples use only the actual finite local-mixing source and, for the
last comparison, a supplied balanced full-plane limit.  None assumes maximal
entropy, protected-process convergence, or equality of the two arrow laws.
-/

open scoped ENNReal Topology ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace SquareIce.RaySpinka.ProtectedHistoryPhase.Client

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.ProtectedHistoryPhase
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7

noncomputable section

/-- Finite covariance is on the exact original carrier and boundary law. -/
example (D : Finset Lattice) (t : ZMod 3) :
    (extendedColoringProbability D).map (measurable_colorTranslation t).aemeasurable =
      extendedAlternatingColoringProbability D (zero_one_add_ne t) :=
  extendedColoringProbability_map_colorTranslation D t

/-- Local mixing realizes a proper large-diamond limit with every cyclic
colour translation preserving that same law. -/
example {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      (Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) ∧
      ∀ t : ZMod 3, MeasurePreserving (colorTranslation t)
        (μ : Measure ProperColoring) μ := by
  obtain ⟨μ, hμ, _hshift, _hdisintegration, _huniform⟩ :=
    exists_largeDiamondLimit_coherentPhase S 0
  exact ⟨μ, hμ, fun t =>
    measurePreserving_colorTranslation_of_largeDiamondLimit S t 0 hμ⟩

/-- The independent-phase disintegration is available from the source law,
with no entropy hypothesis. -/
example {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      disintegratedColoringLaw μ =
        (anchoredEnvironmentLaw μ).prod uniformShiftProbability := by
  obtain ⟨μ, _hμ, _hshift, hdisintegration, _huniform⟩ :=
    exists_largeDiamondLimit_coherentPhase S 0
  exact ⟨μ, hdisintegration⟩

/-- The actual protected and balanced limits agree at the full coherent-phase
level of every vertex colour, without any assertion about their arrow laws. -/
example {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ)
    (E : E1.BalancedPlaneLimit) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      (Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) ∧
      ∀ z : Lattice,
        Measure.map (fun c : ProperColoring => c.1 z) (μ : Measure ProperColoring) =
          Measure.map (fun c : ProperColoring => c.1 z)
            (BalancedColoringExterior.balancedColoringLaw E : Measure ProperColoring) :=
  exists_largeDiamondLimit_balanced_vertexColorLaw S 0 E

end
end SquareIce.RaySpinka.ProtectedHistoryPhase.Client
