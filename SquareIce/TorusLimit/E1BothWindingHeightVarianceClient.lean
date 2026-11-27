/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import SquareIce.TorusLimit.E1BothWindingHeightVariance
import SquareIce.TorusLimit.BalancedCenteredDensityComparisonClient
import SquareIce.Probability.PaperTransverseScaleBridge

/-!
# Clients for the common E1/both-zero-winding height law

The first client evaluates a genuinely nonconstant centred observable on the
six-state two-torus. The second specializes the new limiting bounds at a
nonzero antipodal displacement. The last feeds the *same* E1 law into the
existing transverse-energy comparison; its `qhcomp` premise remains explicit
and no QIP or physical transverse estimate is manufactured.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.E1.BalancedPlaneLimit.Client

open InfiniteVolume EnvironmentCompact
open SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

/-- On the actual six-state two-torus, the centred full-plane height square at
the antipodal representative is nonzero and exactly `4/3`. -/
theorem twoTorus_centeredHeightSecondMoment_antipodal :
    centeredHeightSecondMoment (zeroWindingProbability 0 : Measure Environment)
      (0, 0) (1, 1) = 4 / 3 := by
  rw [zeroWinding_centeredHeightSecondMoment_eq_raw,
    twoTorusAntipodalZeroWindingHeightSecondMoment]

/-- The finite nonzero client is not evidence for the asymptotic gate: at size
zero the actual additional horizontal-winding probability is only `3/5`. -/
theorem twoTorus_horizontalProbability_lt_one :
    balancedHorizontalPeriodProbability 0 < 1 := by
  rw [twoTorusBalancedHorizontalPeriodProbability]
  norm_num

/-- At displacement `(1,1)`, the logarithm in the new same-law estimate is
`log 3`; both inequalities therefore test a nonzero scale. -/
theorem antipodal_centeredHeightVariance_client
    (E : BalancedPlaneLimit)
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1))
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ K : ℝ, 0 < K ∧
      K⁻¹ * Real.log 3 ≤ centeredHeightSecondMoment E.model.π (1, 1) 0 ∧
      centeredHeightSecondMoment E.model.π (1, 1) 0 ≤ K * Real.log 3 := by
  obtain ⟨K, hK, h⟩ :=
    E.log_centeredHeightVariance_of_horizontalProbability_tendsto_one hp hinput
  have hdist : logL1Distance (1, 1) 0 = Real.log 3 := by
    norm_num [logL1Distance, l1Distance]
  refine ⟨K, hK, ?_⟩
  simpa only [hdist] using h (1, 1) 0

/-- The exact two-sided raw and centred moment sequences have the same limit
on the prescribed E1 model at a nonconstant pair. -/
theorem antipodal_centeredMoment_tendsto_client
    (E : BalancedPlaneLimit)
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1)) :
    Tendsto
      (fun k => centeredHeightSecondMoment
        (zeroWindingProbability k : Measure Environment) (1, 1) 0) atTop
      (𝓝 (centeredHeightSecondMoment E.model.π (1, 1) 0)) :=
  E.tendsto_zeroWindingCenteredHeightSecondMoment hp (1, 1) 0

/-- The full rectangular package returns an actual stationary model, not only
an analytic bound on an unrelated measure. This client checks stationarity and
the nonzero antipodal bound on that same returned model.-/
theorem rectangularLimit_stationary_antipodal_client
    (H : RectangularTorusLimitInput)
    (hq : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 1))
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1))
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ E : BalancedPlaneLimit, E.law = H.law ∧
      MeasurePreserving (translate (2, -1)) E.model.π E.model.π ∧ ∃ K : ℝ, 0 < K ∧
        K⁻¹ * Real.log 3 ≤ centeredHeightSecondMoment E.model.π (1, 1) 0 ∧
        centeredHeightSecondMoment E.model.π (1, 1) 0 ≤ K * Real.log 3 := by
  obtain ⟨E, hlaw, K, hK, _hz, hvar⟩ :=
    rectangularLimit_log_centeredHeightVariance H hq hp hinput
  have hdist : logL1Distance (1, 1) 0 = Real.log 3 := by
    norm_num [logL1Distance, l1Distance]
  refine ⟨E, hlaw, E.model.stationary (2, -1), K, hK, ?_⟩
  simpa only [hdist] using hvar (1, 1) 0

/-- A downstream client of the same-law construction. If a genuine transverse
energy `V` satisfies the separate bounded `qhcomp` comparison against the
original height energy *on this E1 model*, then `V` inherits the eventual
logarithmic bounds. Neither that comparison nor any identification of `V`
with pointwise height variance is assumed by the library.-/
theorem transverseEnergy_eventual_log_on_e1_client
    (E : BalancedPlaneLimit)
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1))
    (hinput : PositiveLogTorusDCHLRRInput)
    (V : ℝ → ℝ) {K₀ R : ℝ} (hK₀ : 0 ≤ K₀)
    (hqhcomp : ∀ r : ℝ, R ≤ r →
      |V r - manuscriptHeightEnergy E.model.π r| ≤ K₀) :
    ∃ c C R' : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, R' ≤ r →
      c * Real.log r ≤ V r ∧ V r ≤ C * Real.log r := by
  have hlim : Tendsto (zeroWindingProbability ∘ id) atTop (𝓝 E.law) := by
    simpa only [Function.comp_id] using
      E.zeroWinding_tendsto_of_horizontalProbability_tendsto_one hp
  have hch : ∀ r : ℝ, R ≤ r →
      |V r - manuscriptHeightEnergy (E.law : Measure Environment) r| ≤ K₀ := by
    simpa only [model_pi] using hqhcomp
  exact transverseEnergy_eventual_log_of_dchlrr_zeroWinding_of_qhcomp
    V strictMono_id hlim hinput hK₀ hch

end

end SquareIce.TorusLimit.E1.BalancedPlaneLimit.Client
