import SquareIce.TorusLimit.StoppedWalkHeightVariance
import SquareIce.Analysis.BalancedPlaneReversibleTranspose

/-!
# Conditional energy clients of the stopped-walk height conversion

The same-law torus/DCHLRR inputs remain explicit. Constants are returned before
any mass is quantified, so the `72 / c` hypothesis refers to the actual lower
height witness. These are conditional component estimates, not Gate 2, a full
physical response statement, QIP, or `thm:main`.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.Analysis.BalancedPlaneReversibleTranspose

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.TorusLimit.E1
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Analysis.ReversibleHeightIdentity
open SquareIce.Analysis.ReversibleGeometricLog
open SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight

noncomputable section

/-- The converted DCHLRR input gives both-axis `hMinusEnergy` logarithmic
windows. The constants are uniform over every mass satisfying `0 < λ ≤ 1`. -/
theorem balancedPlane_components_hMinusEnergy_log_bounds_of_horizontalProbability_tendsto_one
    (E : BalancedPlaneLimit)
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1))
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {lambda : ℝ} (hlambda : 0 < lambda),
      lambda ≤ 1 →
      ((c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) - 1) / 2 ≤
          E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 0) ∧
        E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 0) ≤
          C * Real.log (1 + Real.sqrt (2 / lambda)) / 2) ∧
      ((c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) - 1) / 2 ≤
          E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 1) ∧
        E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 1) ≤
          C * Real.log (1 + Real.sqrt (2 / lambda)) / 2) := by
  obtain ⟨c, C, hc, hC, hV⟩ := E.log_heightVariance_on_stoppedWalkRadius hp hinput
  refine ⟨c, C, hc, hC, ?_⟩
  intro lambda hlambda hlambdaOne
  exact balancedPlane_components_hMinusEnergy_log_bounds E hlambda hlambdaOne hc hC
    (fun z => (hV z).1) (fun z => (hV z).2)

/-- The converted DCHLRR input gives both-axis `hMinusEnergy` logarithmic
growth, with `0 < λ ≤ 1 / 2` and the literal `72 / c` window retained. -/
theorem balancedPlane_components_hMinusEnergy_log_growth_of_horizontalProbability_tendsto_one
    (E : BalancedPlaneLimit)
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1))
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {lambda : ℝ} (hlambda : 0 < lambda),
      lambda ≤ 1 / 2 → 72 / c ≤ Real.log lambda⁻¹ →
      (c / 144 * Real.log lambda⁻¹ ≤
          E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 0) ∧
        E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 0) ≤
          C * Real.log lambda⁻¹) ∧
      (c / 144 * Real.log lambda⁻¹ ≤
          E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 1) ∧
        E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 1) ≤
          C * Real.log lambda⁻¹) := by
  obtain ⟨c, C, hc, hC, hV⟩ := E.log_heightVariance_on_stoppedWalkRadius hp hinput
  refine ⟨c, C, hc, hC, ?_⟩
  intro lambda hlambda hlambdaHalf hlarge
  exact balancedPlane_components_hMinusEnergy_log_growth E hlambda hlambdaHalf hc hC hlarge
    (fun z => (hV z).1) (fun z => (hV z).2)

/-- The same conditional logarithmic windows for the actual two-axis
`reversibleEnergy`, using its proved equality with `hMinusEnergy`. -/
theorem balancedPlane_components_reversibleEnergy_log_bounds_of_horizontalProbability_tendsto_one
    (E : BalancedPlaneLimit)
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1))
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {lambda : ℝ} (_hlambda : 0 < lambda),
      lambda ≤ 1 →
      ((c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) - 1) / 2 ≤
          reversibleEnergy E.model 0 lambda ∧
        reversibleEnergy E.model 0 lambda ≤
          C * Real.log (1 + Real.sqrt (2 / lambda)) / 2) ∧
      ((c / 18 * Real.log (1 + Real.sqrt lambda⁻¹) - 1) / 2 ≤
          reversibleEnergy E.model 1 lambda ∧
        reversibleEnergy E.model 1 lambda ≤
          C * Real.log (1 + Real.sqrt (2 / lambda)) / 2) := by
  obtain ⟨c, C, hc, hC, hV⟩ := E.log_heightVariance_on_stoppedWalkRadius hp hinput
  refine ⟨c, C, hc, hC, ?_⟩
  intro lambda hlambda hlambdaOne
  rw [reversibleEnergy_eq_hMinusEnergy E.model 0 hlambda,
    reversibleEnergy_eq_hMinusEnergy E.model 1 hlambda]
  exact balancedPlane_components_hMinusEnergy_log_bounds E hlambda hlambdaOne hc hC
    (fun z => (hV z).1) (fun z => (hV z).2)

/-- The same conditional logarithmic growth for actual `reversibleEnergy`,
retaining positivity, the half-mass bound and the `72 / c` window. -/
theorem balancedPlane_components_reversibleEnergy_log_growth_of_horizontalProbability_tendsto_one
    (E : BalancedPlaneLimit)
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1))
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {lambda : ℝ} (_hlambda : 0 < lambda),
      lambda ≤ 1 / 2 → 72 / c ≤ Real.log lambda⁻¹ →
      (c / 144 * Real.log lambda⁻¹ ≤ reversibleEnergy E.model 0 lambda ∧
        reversibleEnergy E.model 0 lambda ≤ C * Real.log lambda⁻¹) ∧
      (c / 144 * Real.log lambda⁻¹ ≤ reversibleEnergy E.model 1 lambda ∧
        reversibleEnergy E.model 1 lambda ≤ C * Real.log lambda⁻¹) := by
  obtain ⟨c, C, hc, hC, hV⟩ := E.log_heightVariance_on_stoppedWalkRadius hp hinput
  refine ⟨c, C, hc, hC, ?_⟩
  intro lambda hlambda hlambdaHalf hlarge
  rw [reversibleEnergy_eq_hMinusEnergy E.model 0 hlambda,
    reversibleEnergy_eq_hMinusEnergy E.model 1 hlambda]
  exact balancedPlane_components_hMinusEnergy_log_growth E hlambda hlambdaHalf hc hC hlarge
    (fun z => (hV z).1) (fun z => (hV z).2)

end

end SquareIce.Analysis.BalancedPlaneReversibleTranspose
