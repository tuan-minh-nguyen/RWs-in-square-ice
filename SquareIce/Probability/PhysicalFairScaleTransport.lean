/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeFairResidual
import SquareIce.Probability.PhysicalQsizeBridge

set_option autoImplicit false

/-!
# Transport from cumulative fair scale to physical cutoff amplitude

The manuscript identifies the squared fair-cell inverse flux with transverse
energy up to the `qident` error, and then moves between nearby cutoffs using
`qadd`.  This file keeps those two inputs separate and proves the resulting
pointwise amplitude comparison.  In particular, no `(qtnorm)` or `(qsize)`
relation is assumed.

For `2 ≤ r ≤ m ≤ 2*r`, the logarithmic cutoff loss on both `[r,m]` and
`[m,2*r]` is at most `1 + log 2`.  If `E` bounds `|s² - V m|`, then
`|s / sqrt(V r) - 1|` is bounded by `(E + C*(1 + log 2)) / V r`, with the
analogous estimate at `2*r`.  The sharp quotient estimate uses
`|s-u| ≤ |s²-u²|/(s+u)` and does not require a lower bound comparable to `s`.

The final theorem instantiates `s` by the actual cumulative fair matrix from
`CumulativeFairResidual`.  Its `qident` hypothesis is still an analytic input:
this file does not prove the fair-scale/transverse-energy identification, a
ratio limit, a changing-cell estimate, QIP, or a small-mass response bound.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk.PhysicalFairScaleTransport

open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open InfiniteVolume
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier

noncomputable section

/-- A squared-error estimate gives a relative amplitude estimate, with no
extra lower bound on `s`.  The denominator is the physical energy `v`, not
the squared fair scale. -/
theorem abs_div_sqrt_sub_one_le_of_abs_sq_sub_le
    {s v E : ℝ} (hs : 0 < s) (hv : 0 < v)
    (h : |s ^ 2 - v| ≤ E) :
    |s / Real.sqrt v - 1| ≤ E / v := by
  let u := Real.sqrt v
  have hu : 0 < u := Real.sqrt_pos.2 hv
  have huSq : u ^ 2 = v := Real.sq_sqrt hv.le
  have hfactor : |s - u| * (s + u) = |s ^ 2 - v| := by
    rw [← abs_of_nonneg (add_nonneg hs.le hu.le), ← abs_mul]
    congr 1
    dsimp only [u] at huSq ⊢
    nlinarith
  calc
    |s / Real.sqrt v - 1| = |s - u| / u := by
      rw [show s / Real.sqrt v - 1 = (s - u) / u by
        dsimp only [u]
        field_simp]
      rw [abs_div, abs_of_pos hu]
    _ ≤ (|s - u| * (s + u)) / v := by
      apply (div_le_div_iff₀ hu hv).2
      have hnonneg : 0 ≤ |s - u| := abs_nonneg _
      nlinarith [sq_nonneg (s - u), mul_nonneg hnonneg hu.le]
    _ = |s ^ 2 - v| / v := by rw [hfactor]
    _ ≤ E / v := by gcongr

/-- The exact `qadd` interface gives bounded logarithmic loss on the two
ordered intervals determined by `2 ≤ r ≤ m ≤ 2*r`.  The case of equal
endpoints is included. -/
theorem abs_transverseEnergy_slack_le_of_two_le
    (V : ℝ → ℝ) {r m C : ℝ} (hr : 2 ≤ r) (hrm : r ≤ m) (hmr : m ≤ 2 * r)
    (hC : 0 ≤ C)
    (hqadd : ∀ {R L : ℝ}, 2 ≤ R → R < L →
      0 ≤ V L - V R ∧ V L - V R ≤ C * (1 + Real.log (L / R))) :
    |V m - V r| ≤ C * (1 + Real.log 2) ∧
      |V (2 * r) - V m| ≤ C * (1 + Real.log 2) := by
  have hr0 : 0 < r := by linarith
  have hm0 : 0 < m := hr0.trans_le hrm
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK : 0 ≤ C * (1 + Real.log 2) :=
    mul_nonneg hC (add_nonneg zero_le_one hlog2)
  constructor
  · by_cases h : r = m
    · subst m
      simpa using hK
    · have hlt : r < m := lt_of_le_of_ne hrm h
      have hq := hqadd hr hlt
      rw [abs_of_nonneg hq.1]
      apply hq.2.trans
      apply mul_le_mul_of_nonneg_left _ hC
      have hlog : Real.log (m / r) ≤ Real.log 2 := by
        apply Real.log_le_log (div_pos hm0 hr0)
        exact (div_le_iff₀ hr0).2 (by nlinarith [hmr])
      exact add_le_add_right hlog 1
  · by_cases h : m = 2 * r
    · subst m
      simpa using hK
    · have hlt : m < 2 * r := lt_of_le_of_ne hmr h
      have hq := hqadd (hr.trans hrm) hlt
      rw [abs_of_nonneg hq.1]
      apply hq.2.trans
      apply mul_le_mul_of_nonneg_left _ hC
      have hlog : Real.log (2 * r / m) ≤ Real.log 2 := by
        apply Real.log_le_log (div_pos (mul_pos (by norm_num) hr0) hm0)
        exact (div_le_iff₀ hm0).2 (by nlinarith [hrm])
      exact add_le_add_right hlog 1

/-- Pointwise `qident + qadd` transport at both radii `r` and `2*r`.
The fair amplitude is `s`; the physical amplitude is literally
`transverseEnergyAmplitude V = sqrt V`.  The `7/4` error is not rounded to a
different power, and the cutoff slack retains its `1 + log 2` term. -/
theorem fairScale_transverseEnergyAmplitude_qident_slack_bound
    (V : ℝ → ℝ) {r m s C₀ C Cadd : ℝ}
    (hs : 1 ≤ s) (hr : 2 ≤ r) (hrm : r ≤ m) (hmr : m ≤ 2 * r)
    (hCadd : 0 ≤ Cadd)
    (hqadd : ∀ {R L : ℝ}, 2 ≤ R → R < L →
      0 ≤ V L - V R ∧ V L - V R ≤ Cadd * (1 + Real.log (L / R)))
    (hident : |s ^ 2 - V m| ≤ C₀ + C * s ^ (7 / 4 : ℝ))
    (hVr : 0 < V r) :
    |s / transverseEnergyAmplitude V r - 1| ≤
        (C₀ + C * s ^ (7 / 4 : ℝ) + Cadd * (1 + Real.log 2)) / V r ∧
      |s / transverseEnergyAmplitude V (2 * r) - 1| ≤
        (C₀ + C * s ^ (7 / 4 : ℝ) + Cadd * (1 + Real.log 2)) / V (2 * r) := by
  have hr0 : 0 < r := by linarith
  have hV2r : 0 < V (2 * r) := by
    have hq := hqadd hr (show r < 2 * r by nlinarith)
    linarith [hq.1]
  obtain ⟨hEr, hE2r⟩ := abs_transverseEnergy_slack_le_of_two_le
    V hr hrm hmr hCadd hqadd
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hE2r' : |V m - V (2 * r)| ≤ Cadd * (1 + Real.log 2) := by
    rwa [abs_sub_comm]
  have htri_r : |s ^ 2 - V r| ≤
      C₀ + C * s ^ (7 / 4 : ℝ) + Cadd * (1 + Real.log 2) := by
    calc
      |s ^ 2 - V r| ≤ |s ^ 2 - V m| + |V m - V r| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add hident hEr
  have htri_2r : |s ^ 2 - V (2 * r)| ≤
      C₀ + C * s ^ (7 / 4 : ℝ) + Cadd * (1 + Real.log 2) := by
    calc
      |s ^ 2 - V (2 * r)| ≤ |s ^ 2 - V m| + |V m - V (2 * r)| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add hident hE2r'
  constructor
  · simpa only [transverseEnergyAmplitude] using
      abs_div_sqrt_sub_one_le_of_abs_sq_sub_le hs0 hVr htri_r
  · simpa only [transverseEnergyAmplitude] using
      abs_div_sqrt_sub_one_le_of_abs_sq_sub_le hs0 hV2r htri_2r

/-- The same estimate on the literal dyadic `(qtnorm)` quotient.  The
existing exact squared-scale identity rewrites this quotient as the cell
amplitude divided by `sqrt V`; no convergence or lower logarithmic bound is
assumed here. -/
theorem paperDyadicNormalizationRatio_transverseEnergyAmplitude_qident_slack_bound
    (sCell : ℕ → ℝ) (V : ℝ → ℝ) (m : ℝ) (n : ℕ) {C₀ C Cadd : ℝ}
    (hs : 1 ≤ sCell n) (hr : 2 ≤ Real.sqrt ((2 : ℝ) ^ n))
    (hrm : Real.sqrt ((2 : ℝ) ^ n) ≤ m) (hmr : m ≤ 2 * Real.sqrt ((2 : ℝ) ^ n))
    (hCadd : 0 ≤ Cadd)
    (hqadd : ∀ {R L : ℝ}, 2 ≤ R → R < L →
      0 ≤ V L - V R ∧ V L - V R ≤ Cadd * (1 + Real.log (L / R)))
    (hident : |sCell n ^ 2 - V m| ≤ C₀ + C * sCell n ^ (7 / 4 : ℝ))
    (hVr : 0 < V (Real.sqrt ((2 : ℝ) ^ n))) :
    |paperDyadicNormalizationRatio sCell (transverseEnergyAmplitude V) n - 1| ≤
      (C₀ + C * sCell n ^ (7 / 4 : ℝ) + Cadd * (1 + Real.log 2)) /
        V (Real.sqrt ((2 : ℝ) ^ n)) := by
  rw [PhysicalQsizeBridge.paperDyadicNormalizationRatio_transverseEnergyAmplitude_eq_of_pos
    sCell V n hVr]
  exact (fairScale_transverseEnergyAmplitude_qident_slack_bound
    V hs hr hrm hmr hCadd hqadd hident hVr).1

/-- Actual cumulative fair-scale specialization at the physical radius `r`.
The matrix is the phase-averaged matrix of the bounded augmented cumulative
field.  No fixed-phase scale is substituted for its inverse flux. -/
theorem cumulativeFairScale_transverseEnergyAmplitude_qident_slack_bound
    (D : StationaryModel) (G : AugmentedBoundedCovariantFaceField)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (V : ℝ → ℝ) {r m C₀ C Cadd : ℝ}
    (hs : 1 ≤ meanCellInverseFlux (fairPhaseMeanCellMatrix D G hN ν hν))
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmr : m ≤ 2 * r)
    (hCadd : 0 ≤ Cadd)
    (hqadd : ∀ {R L : ℝ}, 2 ≤ R → R < L →
      0 ≤ V L - V R ∧ V L - V R ≤ Cadd * (1 + Real.log (L / R)))
    (hident : |(meanCellInverseFlux (fairPhaseMeanCellMatrix D G hN ν hν)) ^ 2 - V m| ≤
      C₀ + C * (meanCellInverseFlux (fairPhaseMeanCellMatrix D G hN ν hν)) ^
        (7 / 4 : ℝ))
    (hVr : 0 < V r) :
    |meanCellInverseFlux (fairPhaseMeanCellMatrix D G hN ν hν) /
        transverseEnergyAmplitude V r - 1| ≤
      (C₀ + C * (meanCellInverseFlux (fairPhaseMeanCellMatrix D G hN ν hν)) ^
          (7 / 4 : ℝ) + Cadd * (1 + Real.log 2)) / V r := by
  exact (fairScale_transverseEnergyAmplitude_qident_slack_bound
    (s := meanCellInverseFlux (fairPhaseMeanCellMatrix D G hN ν hν))
    V hs hr hrm hmr hCadd hqadd hident hVr).1

end
end SquareIce.FullPlaneWalk.PhysicalFairScaleTransport
