import SquareIce.Probability.PaperTransverseScaleBridge

/-!
# The paper's `qhnorm` normalization from `qhcomp`

`PaperTransverseScaleBridge` identifies `paperSpatialScale` with the
manuscript's fourth-root scale.  This file proves the remaining asymptotic
comparison with the original-height scale.  An additive bound on `V - H`
and a positive logarithmic lower bound for `H` imply `V / H → 1`; two square
roots then give the stated `qhnorm` ratio at `r = sqrt T`.

The geometric `qhcomp` estimate and the statistical logarithmic lower bound
remain explicit premises.  The final corollary obtains only the latter from
the existing DCHLRR/zero-winding interface; it does not construct `V`, prove
`qhcomp`, identify a Gibbs measure, or prove QIP.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume SquareIce.FullPlaneWalk

noncomputable section

/-- A bounded additive error divided by a function tending to infinity is
asymptotically negligible.  No sign assumption on the bound is needed: the
eventual absolute-value inequality itself is the only boundedness input. -/
theorem tendsto_div_nhds_one_of_bounded_sub
    {f g : ℝ → ℝ} {K : ℝ}
    (hg : Tendsto g atTop atTop)
    (hfg : ∀ᶠ r in atTop, |f r - g r| ≤ K) :
    Tendsto (fun r => f r / g r) atTop (𝓝 1) := by
  have herror : Tendsto (fun r => (f r - g r) / g r) atTop (𝓝 0) := by
    apply tendsto_bdd_div_atTop_nhds_zero (b := -K) (B := K) _ _ hg
    · filter_upwards [hfg] with r hr
      exact (abs_le.mp hr).1
    · filter_upwards [hfg] with r hr
      exact (abs_le.mp hr).2
  rw [← tendsto_sub_nhds_zero_iff]
  apply herror.congr'
  filter_upwards [hg.eventually_gt_atTop 0] with r hr
  exact (div_sub_one hr.ne').symm

/-- The eventual numerator positivity needed to commute the two square roots
with division follows from bounded additive error and divergence of the
original-height energy. -/
theorem eventually_pos_of_bounded_sub_of_tendsto_atTop
    {f g : ℝ → ℝ} {K : ℝ}
    (hg : Tendsto g atTop atTop)
    (hfg : ∀ᶠ r in atTop, |f r - g r| ≤ K) :
    ∀ᶠ r in atTop, 0 < f r := by
  filter_upwards [hfg, hg.eventually_gt_atTop K] with r hr hgr
  have hlow := (abs_le.mp hr).1
  linarith

/-- Ratio convergence for the two manuscript fourth-root scales.  This is the
analytic part of `qhnorm`; the radius is exactly `sqrt T`, with no dyadic or
other subsequence restriction. -/
theorem manuscriptSpatialScale_ratio_tendsto_one
    {V H : ℝ → ℝ}
    (hratio : Tendsto (fun r => V r / H r) atTop (𝓝 1))
    (hV : ∀ᶠ r in atTop, 0 ≤ V r) :
    Tendsto (fun T : ℝ≥0 => manuscriptSpatialScale V T /
      manuscriptSpatialScale H T) atTop (𝓝 1) := by
  have hsqrt : Tendsto (fun T : ℝ≥0 => Real.sqrt (T : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hratio' : Tendsto (fun T : ℝ≥0 =>
      V (Real.sqrt (T : ℝ)) / H (Real.sqrt (T : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def] using hratio.comp hsqrt
  have hroots : Tendsto (fun T : ℝ≥0 => Real.sqrt (Real.sqrt
      (V (Real.sqrt (T : ℝ)) / H (Real.sqrt (T : ℝ))))) atTop (𝓝 1) := by
    simpa using hratio'.sqrt.sqrt
  apply hroots.congr'
  have hV' : ∀ᶠ T : ℝ≥0 in atTop, 0 ≤ V (Real.sqrt (T : ℝ)) :=
    hsqrt.eventually hV
  filter_upwards [hV', hsqrt.eventually_gt_atTop 0] with T hVT hT
  simp only [manuscriptSpatialScale]
  symm
  calc
    Real.sqrt (T : ℝ) * Real.sqrt (Real.sqrt (V (Real.sqrt (T : ℝ)))) /
        (Real.sqrt (T : ℝ) * Real.sqrt (Real.sqrt (H (Real.sqrt (T : ℝ))))) =
        Real.sqrt (Real.sqrt (V (Real.sqrt (T : ℝ)))) /
          Real.sqrt (Real.sqrt (H (Real.sqrt (T : ℝ)))) :=
      mul_div_mul_left _ _ (ne_of_gt hT)
    _ = Real.sqrt (Real.sqrt (V (Real.sqrt (T : ℝ))) /
        Real.sqrt (H (Real.sqrt (T : ℝ)))) :=
      (Real.sqrt_div (Real.sqrt_nonneg _) _).symm
    _ = Real.sqrt (Real.sqrt
        (V (Real.sqrt (T : ℝ)) / H (Real.sqrt (T : ℝ)))) := by
      rw [← Real.sqrt_div hVT _]

/-- `qhnorm` under the exact two analytic consequences used by the paper:
`H` has a positive logarithmic lower bound and `V - H` is eventually bounded.
The left side is rewritten to the literal native QIP scale. -/
theorem qhnorm_of_logLower_of_qhcomp
    (V : ℝ → ℝ) {π : ProbabilityMeasure Environment} {c K R : ℝ}
    (hc : 0 < c)
    (hH : ∀ r : ℝ, R ≤ r →
      c * Real.log r ≤ manuscriptHeightEnergy (π : Measure Environment) r)
    (hqhcomp : ∀ r : ℝ, R ≤ r →
      |V r - manuscriptHeightEnergy (π : Measure Environment) r| ≤ K) :
    Tendsto (fun T : ℝ≥0 =>
      paperSpatialScale (transverseEnergyAmplitude V) T /
        manuscriptSpatialScale (manuscriptHeightEnergy (π : Measure Environment)) T)
      atTop (𝓝 1) := by
  let H := manuscriptHeightEnergy (π : Measure Environment)
  have hlim : Tendsto (fun r => c * Real.log r) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hc
  have hHdiv : Tendsto H atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hlim
    exact eventually_atTop.mpr ⟨R, hH⟩
  have hdiff : ∀ᶠ r in atTop, |V r - H r| ≤ K :=
    eventually_atTop.mpr ⟨R, hqhcomp⟩
  have hratio := tendsto_div_nhds_one_of_bounded_sub hHdiv hdiff
  have hV := (eventually_pos_of_bounded_sub_of_tendsto_atTop hHdiv hdiff).mono
    (fun _ h => h.le)
  simpa only [paperSpatialScale_transverseEnergyAmplitude] using
    (manuscriptSpatialScale_ratio_tendsto_one (V := V) (H := H) hratio hV)

/-- Asymptotic-equivalence form of the same `qhnorm` conclusion. -/
theorem qhnorm_isEquivalent_of_logLower_of_qhcomp
    (V : ℝ → ℝ) {π : ProbabilityMeasure Environment} {c K R : ℝ}
    (hc : 0 < c)
    (hH : ∀ r : ℝ, R ≤ r →
      c * Real.log r ≤ manuscriptHeightEnergy (π : Measure Environment) r)
    (hqhcomp : ∀ r : ℝ, R ≤ r →
      |V r - manuscriptHeightEnergy (π : Measure Environment) r| ≤ K) :
    Asymptotics.IsEquivalent atTop
      (fun T : ℝ≥0 => paperSpatialScale (transverseEnergyAmplitude V) T)
      (fun T : ℝ≥0 =>
        manuscriptSpatialScale (manuscriptHeightEnergy (π : Measure Environment)) T) :=
  Asymptotics.isEquivalent_of_tendsto_one
    (qhnorm_of_logLower_of_qhcomp V hc hH hqhcomp)

/-- The sourced DCHLRR/zero-winding lower bound plus the separate geometric
`qhcomp` premise proves the paper's full `qhnorm` normalization.  This theorem
keeps every external and native premise visible and asserts no QIP. -/
theorem qhnorm_of_dchlrr_zeroWinding_of_qhcomp
    (V : ℝ → ℝ) {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : Tendsto (SquareIce.TorusLimit.zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (hinput : SquareIce.TorusLimit.PositiveLogTorusDCHLRRInput)
    {K R : ℝ}
    (hqhcomp : ∀ r : ℝ, R ≤ r →
      |V r - manuscriptHeightEnergy (π : Measure Environment) r| ≤ K) :
    Tendsto (fun T : ℝ≥0 =>
      paperSpatialScale (transverseEnergyAmplitude V) T /
        manuscriptSpatialScale (manuscriptHeightEnergy (π : Measure Environment)) T)
      atTop (𝓝 1) := by
  obtain ⟨c, C, R₀, hc, hC, hH⟩ :=
    manuscriptHeightEnergy_eventual_log_of_dchlrr_zeroWinding hφ hlim hinput
  exact qhnorm_of_logLower_of_qhcomp V (R := max R R₀) hc
    (fun r hr => (hH r ((le_max_right R R₀).trans hr)).1)
    (fun r hr => hqhcomp r ((le_max_left R R₀).trans hr))

end
end SquareIce.FullPlaneWalk.QuenchedJ1
