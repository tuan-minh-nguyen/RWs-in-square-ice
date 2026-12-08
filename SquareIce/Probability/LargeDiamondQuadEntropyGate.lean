import SquareIce.Probability.RaySpinkaQuadReflectedAlternatingLaw
import SquareIce.Probability.RaySpinkaProperLimitIdentification

set_option warningAsError true
set_option autoImplicit false

/-!
# Large-diamond maximal entropy through a raw quad comparison

This file proves the actual entropy part of the law-identification gate after
one sequence-comparison input.  It does not identify the full-cell phase
mixture with `quadEntropyApproximant`, and it does not assume large-diamond
maximality.  Instead, compactness of the actual proper-colouring subtype and
the already proved maximal-entropy quad clusters transfer maximality through
an explicitly supplied raw quad limit.

The only residual hypothesis is the displayed raw quad convergence.  Proving
that hypothesis from the full-cell signed-cylinder approximations requires an
exact finite recombination and is not done here.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.M7

namespace SquareIce.RaySpinka.QuadEntropyGate

open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.RaySpinka.QuadReflectedAlternating
open SquareIce.RaySpinka.ProperLimitIdentification
open SquareIce.TorusLimit.Entropy

noncomputable section

/-- Raw convergence to the raw image of one proper law, together with proper
convergence of the same sequence, determines that proper law.  This is the
closed subtype embedding, not an arbitrary lift of a raw probability law. -/
theorem properLaw_eq_of_raw_tendsto_of_proper_tendsto
    {ν : ℕ → ProbabilityMeasure ProperColoring}
    {μ ρ : ProbabilityMeasure ProperColoring}
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hρ : Tendsto ν atTop (𝓝 ρ))
    (hraw : Tendsto (fun k => (ν k).map measurable_subtype_coe.aemeasurable)
      atTop (𝓝 π))
    (hμπ : μ.map measurable_subtype_coe.aemeasurable = π) : μ = ρ := by
  have hρraw : Tendsto (fun k => (ν k).map measurable_subtype_coe.aemeasurable)
      atTop (𝓝 (ρ.map measurable_subtype_coe.aemeasurable)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν ρ hρ
      continuous_subtype_val
  have hrawEq : μ.map measurable_subtype_coe.aemeasurable =
      ρ.map measurable_subtype_coe.aemeasurable := by
    rw [hμπ]
    exact tendsto_nhds_unique hraw hρraw
  apply ProbabilityMeasure.toMeasure_injective
  apply NativeColoringCoupling.properColoringEmbedding.map_injective
  exact congrArg ProbabilityMeasure.toMeasure hrawEq

/-- **The exact entropy gate for the actual large-diamond law.**

Given a supplied raw large-diamond limit, suppose the raw images of the actual
`quadEntropyApproximant` sequence converge to the same raw target.  Then there
is a full proper large-diamond limit having maximal entropy and having that
supplied raw target.  No maximal-entropy uniqueness input is used.

The second hypothesis is the sole remaining sequence-comparison bridge. -/
theorem exists_largeDiamond_maxEntropyLimit_of_quadRawLimit
    (a₀ : ZMod 3) {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun L => (largeDiamondField L).paddedLaw a₀)
      atTop (𝓝 π))
    (hquad : Tendsto (fun k =>
      (quadEntropyApproximant k).map measurable_subtype_coe.aemeasurable)
      atTop (𝓝 π)) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ) ∧
      μ.map measurable_subtype_coe.aemeasurable = π ∧
      IsMaxEntropyColoringLaw boxTopologicalEntropy μ := by
  let ν : ℕ → ProbabilityMeasure ProperColoring := fun n =>
    extendedColoringProbability (sourceLargeDiamond 0 n).enclosed
  have hrawDiamond : Tendsto (fun n =>
      (ν n).map measurable_subtype_coe.aemeasurable) atTop (𝓝 π) := by
    exact rawLargeDiamond_tendsto_of_paddedLimit a₀ hπ
  obtain ⟨μ, hμ, hμπ⟩ := exists_properColoringLimit_of_tendsto_map_val ν hrawDiamond
  obtain ⟨ρ, φ, hφ, hρ, hmax⟩ :=
    exists_isMaxEntropyColoringLaw_quadEntropyApproximant_cluster
  have hrawSub : Tendsto (fun k =>
      ((quadEntropyApproximant ∘ φ) k).map measurable_subtype_coe.aemeasurable)
      atTop (𝓝 π) := by
    simpa only [Function.comp_def] using hquad.comp hφ.tendsto_atTop
  have hμρ : μ = ρ := properLaw_eq_of_raw_tendsto_of_proper_tendsto hρ hrawSub hμπ
  refine ⟨μ, hμ, hμπ, ?_⟩
  rw [hμρ]
  exact hmax

/-- Balanced-law form of the same gate.  The hypotheses `H`, `U`, and `E` are
the existing rectangular-limit, external maximal-entropy-uniqueness, and
balanced-plane-limit inputs; none is proved or manufactured here. -/
theorem exists_largeDiamond_balancedLaw_of_quadRawLimit
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit)
    (a₀ : ZMod 3) {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun L => (largeDiamondField L).paddedLaw a₀)
      atTop (𝓝 π))
    (hquad : Tendsto (fun k =>
      (quadEntropyApproximant k).map measurable_subtype_coe.aemeasurable)
      atTop (𝓝 π)) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ) ∧
      μ.map measurable_subtype_coe.aemeasurable = π ∧
      IsMaxEntropyColoringLaw boxTopologicalEntropy μ ∧
      μ = shiftedColoringLaw E.law ∧
      disintegratedColoringLaw μ = E.law.prod uniformShiftProbability := by
  obtain ⟨μ, hμ, hμπ, hmax⟩ :=
    exists_largeDiamond_maxEntropyLimit_of_quadRawLimit a₀ hπ hquad
  have htarget : μ = shiftedColoringLaw E.law :=
    coloringLaw_eq_shifted_balancedLaw_of_maxEntropy H U E hmax
  refine ⟨μ, hμ, hμπ, hmax, htarget, ?_⟩
  exact disintegratedColoringLaw_eq_balancedModel_prod_uniform H U E hmax

end

end SquareIce.RaySpinka.QuadEntropyGate
