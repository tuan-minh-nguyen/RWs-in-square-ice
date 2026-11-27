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

import SquareIce.TorusLimit.BalancedPlaneHighProbability
import SquareIce.TorusLimit.NativeWindingConditioningDefect
import SquareIce.TorusLimit.BalancedCenteredDensityComparison

/-!
# E1 and DCHLRR height variance on one prescribed full-plane law

The balanced positive-even torus limit in `E1.BalancedPlaneLimit` and the
both-zero-winding torus limit used for DCHLRR must be the *same* law. This
module supplies that identification when the additional horizontal winding
probability tends to one, and then transports the sourced finite-torus
logarithmic estimate to the genuinely centred height difference on the E1
model. All convergence statements concern the complete prescribed sequence,
not an arbitrarily selected weak cluster.

The raw rectangular limit, both high-probability winding inputs, and
`PositiveLogTorusDCHLRRInput` remain explicit hypotheses. Nothing here proves
DKKLM, DCHLRR, the full exterior DLR specification, `qhcomp`, or `qip`.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.E1.BalancedPlaneLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Construct the existing E1 record directly from the raw arbitrary-rectangle
limit and high-probability balancedness. The raw full square diagonal is a
consequence of the arbitrary-rectangle input, not an additional cluster. -/
def of_rectangularLimit_of_probability_tendsto_one
    (H : RectangularTorusLimitInput)
    (hq : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 1)) :
    BalancedPlaneLimit :=
  of_fullTorusLimit_of_probability_tendsto_one H.law H.torus_tendsto hq

@[simp] theorem of_rectangularLimit_of_probability_tendsto_one_law
    (H : RectangularTorusLimitInput)
    (hq : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 1)) :
    (of_rectangularLimit_of_probability_tendsto_one H hq).law = H.law := rfl

/-- The additional high-probability horizontal-winding gate identifies the
complete both-zero-winding sequence with the law of a supplied E1 model. -/
theorem zeroWinding_tendsto_of_horizontalProbability_tendsto_one
    (E : BalancedPlaneLimit)
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1)) :
    Tendsto zeroWindingProbability atTop (𝓝 E.law) :=
  TorusLimit.zeroWinding_tendsto_of_balanced_of_horizontalProbability_tendsto_one
    E.law E.balanced_tendsto hp

/-- Fixed height-difference second moments on the complete both-zero-winding
sequence converge on the same model as the existing balanced E1 moments. -/
theorem tendsto_zeroWindingHeightSecondMoment
    (E : BalancedPlaneLimit)
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1)) (x y : Lattice) :
    Tendsto (fun k => zeroWindingHeightSecondMoment k x y) atTop
      (𝓝 (heightSecondMoment E.model.π x y)) := by
  have hlim : Tendsto (zeroWindingProbability ∘ id) atTop (𝓝 E.law) := by
    simpa only [Function.comp_id] using
      E.zeroWinding_tendsto_of_horizontalProbability_tendsto_one hp
  have h := TorusLimit.tendsto_zeroWindingHeightSecondMoment hlim x y
  simpa only [Function.id_def, model_pi] using h

/-- The centred second moments themselves, rather than only their raw
representatives, converge to the centred moment on the E1 model. -/
theorem tendsto_zeroWindingCenteredHeightSecondMoment
    (E : BalancedPlaneLimit)
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1)) (x y : Lattice) :
    Tendsto
      (fun k => centeredHeightSecondMoment
        (zeroWindingProbability k : Measure Environment) x y) atTop
      (𝓝 (centeredHeightSecondMoment E.model.π x y)) := by
  simpa only [zeroWinding_centeredHeightSecondMoment_eq_raw,
    centeredHeightSecondMoment_eq_raw E.measurePreserving_reverse] using
    E.tendsto_zeroWindingHeightSecondMoment hp x y

/-- **Same-law E1/E2 transport.** Under the explicit horizontal-winding gate,
the sourced both-zero-winding DCHLRR estimate gives two-sided regularized
logarithmic bounds for the genuinely centred height difference on the very
stationary model carried by `E`. The positive finite-torus analytic input is
not proved here. -/
theorem log_centeredHeightVariance_of_horizontalProbability_tendsto_one
    (E : BalancedPlaneLimit)
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1))
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : Lattice,
      K⁻¹ * logL1Distance x y ≤ centeredHeightSecondMoment E.model.π x y ∧
        centeredHeightSecondMoment E.model.π x y ≤ K * logL1Distance x y := by
  have hlim : Tendsto (zeroWindingProbability ∘ id) atTop (𝓝 E.law) := by
    simpa only [Function.comp_id] using
      E.zeroWinding_tendsto_of_horizontalProbability_tendsto_one hp
  have h := TorusLimit.zeroWinding_log_centeredHeightSecondMoment_of_dchlrr_of_cluster
    (π := E.law) (φ := id) strictMono_id hlim hinput
  simpa only [model_pi] using h

/-- Raw-moment form of the same-law E1/E2 transport. Reversal invariance of
`E.model` identifies this with the centred statement above. -/
theorem log_heightVariance_of_horizontalProbability_tendsto_one
    (E : BalancedPlaneLimit)
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1))
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : Lattice,
      K⁻¹ * logL1Distance x y ≤ heightSecondMoment E.model.π x y ∧
        heightSecondMoment E.model.π x y ≤ K * logL1Distance x y := by
  simpa only [centeredHeightSecondMoment_eq_raw E.measurePreserving_reverse] using
    E.log_centeredHeightVariance_of_horizontalProbability_tendsto_one hp hinput

/-- Full rectangular-input assembly: one constructed stationary E1 model
receives the both-zero-winding limit and the complete centred logarithmic
estimate. The four displayed hypotheses are precisely the retained statistical
inputs, and the returned law is definitionally the raw rectangular limit law. -/
theorem rectangularLimit_log_centeredHeightVariance
    (H : RectangularTorusLimitInput)
    (hq : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 1))
    (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 1))
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ E : BalancedPlaneLimit, E.law = H.law ∧ ∃ K : ℝ, 0 < K ∧
      Tendsto zeroWindingProbability atTop (𝓝 E.law) ∧ ∀ x y : Lattice,
        K⁻¹ * logL1Distance x y ≤ centeredHeightSecondMoment E.model.π x y ∧
          centeredHeightSecondMoment E.model.π x y ≤ K * logL1Distance x y := by
  let E := of_rectangularLimit_of_probability_tendsto_one H hq
  have hlaw : E.law = H.law :=
    of_rectangularLimit_of_probability_tendsto_one_law H hq
  have hz : Tendsto zeroWindingProbability atTop (𝓝 E.law) :=
    E.zeroWinding_tendsto_of_horizontalProbability_tendsto_one hp
  obtain ⟨K, hK, hvar⟩ :=
    E.log_centeredHeightVariance_of_horizontalProbability_tendsto_one hp hinput
  exact ⟨E, hlaw, K, hK, hz, hvar⟩

end

end SquareIce.TorusLimit.E1.BalancedPlaneLimit
