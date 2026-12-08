import SquareIce.Probability.RaySpinkaProtectedHistoryPhase
import SquareIce.TorusLimit.MaxEntropyComponentAffinity
import SquareIce.TorusLimit.CountableMaxEntropyComponents

/-!
# The raw/proper predecessor of the actual large-diamond law gate

The proper representatives are the alternating extensions on the *same*
`sourceLargeDiamond` domains.  Their raw convergence is already proved from
finite visible-marginal compatibility; compactness on `ProperColoring` then
supplies the proper limit.  No maximality, Gibbs, DLR, or balanced-law
hypothesis is used in this predecessor.

The final equivalence isolates the remaining maximality burden as an entropy
density statement.  It does not assert that statement.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.M7

namespace SquareIce.RaySpinka.LargeDiamondRawProperGate

open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.RaySpinka.ProperLimitIdentification
open SquareIce.TorusLimit.CommonLimitConstruction
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy

noncomputable section
set_option warningAsError true
set_option autoImplicit false

/-- The raw predecessor of a supplied large-diamond padded limit is the
actual alternating proper-extension sequence on the same diamonds. -/
theorem exists_properLimit_of_largeDiamondPaddedLimit
    (a₀ : ZMod 3) {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun n => (largeDiamondField n).paddedLaw a₀) atTop (𝓝 π)) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ) ∧
      μ.map measurable_subtype_coe.aemeasurable = π ∧
      (π : Measure (Lattice → ZMod 3))
        (Set.range (Subtype.val : ProperColoring → Lattice → ZMod 3)) = 1 := by
  have hraw := rawLargeDiamond_tendsto_of_paddedLimit a₀ hπ
  obtain ⟨μ, hμ, hμπ⟩ := exists_properColoringLimit_of_tendsto_map_val
    (fun n => extendedColoringProbability (sourceLargeDiamond 0 n).enclosed) hraw
  exact ⟨μ, hμ, hμπ, rawRange_eq_one_of_properColoringLimit hμπ⟩

/-- Local mixing supplies both the padded limit and its exact proper
predecessor.  The raw law `π` is not an arbitrarily lifted raw mixture. -/
theorem exists_largeDiamondPaddedAndProperLimit {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3) :
    ∃ (π : ProbabilityMeasure (Lattice → ZMod 3))
      (μ : ProbabilityMeasure ProperColoring),
      Tendsto (fun n => (largeDiamondField n).paddedLaw a₀) atTop (𝓝 π) ∧
      Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ) ∧
      μ.map measurable_subtype_coe.aemeasurable = π := by
  obtain ⟨π, hπ⟩ := exists_largeDiamond_paddedLimit S a₀
  obtain ⟨μ, hμ, hμπ, -⟩ := exists_properLimit_of_largeDiamondPaddedLimit a₀ hπ
  exact ⟨π, μ, hπ, hμ, hμπ⟩

/-- For the actual proper large-diamond limit, stationarity is already
available.  Thus maximal entropy is equivalent to the displayed entropy
density convergence; neither direction supplies the missing density proof. -/
theorem largeDiamond_maxEntropy_iff_entropyDensity {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    IsMaxEntropyColoringLaw boxTopologicalEntropy μ ↔
      Tendsto (fun m => probabilityEntropy (boxLaw μ m) /
        (((m + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 boxTopologicalEntropy) := by
  constructor
  · exact tendsto_boxEntropyDensity_of_isMaxEntropyColoringLaw
  · intro hdensity
    apply isMaxEntropyColoringLaw_of_boxEntropyDensity _ hdensity
    intro z
    exact measurePreserving_nativeColorTranslate_of_largeDiamondLimit S z a₀ hμ

end

end SquareIce.RaySpinka.LargeDiamondRawProperGate
