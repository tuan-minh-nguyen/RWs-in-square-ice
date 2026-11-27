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

Sharp physical dyadic bands for the reversible-minimizer source.
-/
import SquareIce.Analysis.ReversibleSourceSpectralFloor

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.Analysis.PeriodicPhysicalSpectral

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.StationaryModel
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open TranslationPeriod

/-- Frequencies whose native nearest-neighbour eigenvalue lies below the mass. -/
def lowFrequencyWindow {n : ℕ} [NeZero n] (lambda : ℝ) : Finset (Freq n) :=
  Finset.univ.filter (fun q => spectralLambda q ≤ lambda)

/-- The open-left, closed-right dyadic frequency shell above the mass. -/
def dyadicFrequencyBand {n : ℕ} [NeZero n] (lambda : ℝ) (j : ℕ) : Finset (Freq n) :=
  Finset.univ.filter (fun q =>
    2 ^ j * lambda < spectralLambda q ∧ spectralLambda q ≤ 2 ^ (j + 1) * lambda)

/-- All frequencies below the `N`-th dyadic endpoint. -/
def cumulativeFrequencyWindow {n : ℕ} [NeZero n] (lambda : ℝ) (N : ℕ) : Finset (Freq n) :=
  Finset.univ.filter (fun q => spectralLambda q ≤ 2 ^ N * lambda)

/-- The physical Laplacian has the exact universal upper endpoint four. -/
theorem spectralLambda_le_four {n : ℕ} [NeZero n] (q : Freq n) :
    spectralLambda q ≤ 4 := by
  have h₀ := Complex.abs_re_le_norm
    (frequencyCharacter q (vertexMod n (InfiniteVolume.step 0)))
  have h₁ := Complex.abs_re_le_norm
    (frequencyCharacter q (vertexMod n (InfiniteVolume.step 1)))
  rw [norm_frequencyCharacter] at h₀ h₁
  have h₀' : -1 ≤ re (frequencyCharacter q (vertexMod n (InfiniteVolume.step 0))) := by
    exact neg_le_of_abs_le h₀
  have h₁' : -1 ≤ re (frequencyCharacter q (vertexMod n (InfiniteVolume.step 1))) := by
    exact neg_le_of_abs_le h₁
  simp only [RCLike.re_eq_complex_re] at h₀' h₁'
  unfold spectralLambda
  simp only [RCLike.re_eq_complex_re]
  linarith

/-- On the low physical window, the resolvent contribution is trapped between
`1/(2*lambda)` and `1/lambda` times its exact spectral mass. -/
theorem lowWindow_resolventSum_sandwich
    {n : ℕ} [NeZero n] {lambda : ℝ} (hlambda : 0 < lambda)
    (w : Freq n → ℝ) (hw : ∀ q, 0 ≤ w q) :
    (2 * lambda)⁻¹ * (∑ q ∈ lowFrequencyWindow lambda, w q) ≤
        SpectralWindow.resolventSum (lowFrequencyWindow lambda) lambda spectralLambda w ∧
      SpectralWindow.resolventSum (lowFrequencyWindow lambda) lambda spectralLambda w ≤
        lambda⁻¹ * (∑ q ∈ lowFrequencyWindow lambda, w q) := by
  classical
  have hpointLower (q : Freq n) (hq : q ∈ lowFrequencyWindow lambda) :
      (2 * lambda)⁻¹ * w q ≤ w q / (lambda + spectralLambda q) := by
    have hq' : spectralLambda q ≤ lambda := (Finset.mem_filter.mp hq).2
    have hden : 0 < lambda + spectralLambda q :=
      add_pos_of_pos_of_nonneg hlambda (spectralLambda_nonneg q)
    have hle : lambda + spectralLambda q ≤ 2 * lambda := by linarith
    rw [div_eq_mul_inv]
    have hi := inv_anti₀ hden hle
    simpa only [mul_comm (w q)] using mul_le_mul_of_nonneg_right hi (hw q)
  have hpointUpper (q : Freq n) (hq : q ∈ lowFrequencyWindow lambda) :
      w q / (lambda + spectralLambda q) ≤ lambda⁻¹ * w q := by
    have hqΛ : 0 ≤ spectralLambda q := spectralLambda_nonneg q
    have hden : 0 < lambda + spectralLambda q :=
      add_pos_of_pos_of_nonneg hlambda hqΛ
    have hle : lambda ≤ lambda + spectralLambda q := by linarith
    rw [div_eq_mul_inv]
    have hi := inv_anti₀ hlambda hle
    simpa only [mul_comm (w q)] using mul_le_mul_of_nonneg_right hi (hw q)
  unfold SpectralWindow.resolventSum
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum hpointLower, Finset.sum_le_sum hpointUpper⟩

/-- Sharp two-sided contribution estimate for one open-left, closed-right
physical dyadic shell.  The denominator constants differ by a factor less than
two and no mass-independent replacement of the physical eigenvalue is made. -/
theorem dyadicBand_resolventSum_sandwich
    {n : ℕ} [NeZero n] {lambda : ℝ} (hlambda : 0 < lambda)
    (w : Freq n → ℝ) (hw : ∀ q, 0 ≤ w q) (j : ℕ) :
    ((1 + 2 ^ (j + 1)) * lambda)⁻¹ *
          (∑ q ∈ dyadicFrequencyBand lambda j, w q) ≤
        SpectralWindow.resolventSum (dyadicFrequencyBand lambda j) lambda spectralLambda w ∧
      SpectralWindow.resolventSum (dyadicFrequencyBand lambda j) lambda spectralLambda w ≤
        ((1 + 2 ^ j) * lambda)⁻¹ *
          (∑ q ∈ dyadicFrequencyBand lambda j, w q) := by
  classical
  have hpow (k : ℕ) : 0 < (2 : ℝ) ^ k := pow_pos (by norm_num) _
  have hpointLower (q : Freq n) (hq : q ∈ dyadicFrequencyBand lambda j) :
      ((1 + 2 ^ (j + 1)) * lambda)⁻¹ * w q ≤ w q / (lambda + spectralLambda q) := by
    have hq' := (Finset.mem_filter.mp hq).2
    have hden : 0 < lambda + spectralLambda q :=
      add_pos_of_pos_of_nonneg hlambda (spectralLambda_nonneg q)
    have hbig : 0 < (1 + 2 ^ (j + 1)) * lambda := mul_pos (by positivity) hlambda
    have hle : lambda + spectralLambda q ≤ (1 + 2 ^ (j + 1)) * lambda := by
      nlinarith [hq'.2]
    rw [div_eq_mul_inv]
    have hi := inv_anti₀ hden hle
    simpa only [mul_comm (w q)] using mul_le_mul_of_nonneg_right hi (hw q)
  have hpointUpper (q : Freq n) (hq : q ∈ dyadicFrequencyBand lambda j) :
      w q / (lambda + spectralLambda q) ≤ ((1 + 2 ^ j) * lambda)⁻¹ * w q := by
    have hq' := (Finset.mem_filter.mp hq).2
    have hden : 0 < lambda + spectralLambda q :=
      add_pos_of_pos_of_nonneg hlambda (spectralLambda_nonneg q)
    have hbig : 0 < (1 + 2 ^ j) * lambda := mul_pos (by positivity) hlambda
    have hle : (1 + 2 ^ j) * lambda ≤ lambda + spectralLambda q := by
      nlinarith [hq'.1]
    rw [div_eq_mul_inv]
    have hi := inv_anti₀ hbig hle
    simpa only [mul_comm (w q)] using mul_le_mul_of_nonneg_right hi (hw q)
  unfold SpectralWindow.resolventSum
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum hpointLower, Finset.sum_le_sum hpointUpper⟩


/-- Exact finite resolvent decomposition through the `N`-th dyadic endpoint.
The low window is included once, and the final shell is closed on the right. -/
theorem resolventSum_cumulative_eq_low_add_dyadic
    {n : ℕ} [NeZero n] (lambda : ℝ) (hlambda : 0 < lambda)
    (w : Freq n → ℝ) (N : ℕ) :
    SpectralWindow.resolventSum (cumulativeFrequencyWindow lambda N) lambda spectralLambda w =
      SpectralWindow.resolventSum (lowFrequencyWindow lambda) lambda spectralLambda w +
        ∑ j ∈ Finset.range N,
          SpectralWindow.resolventSum (dyadicFrequencyBand lambda j) lambda spectralLambda w := by
  classical
  induction N with
  | zero => simp [cumulativeFrequencyWindow, lowFrequencyWindow]
  | succ N ih =>
      have hscale : (2 : ℝ) ^ N * lambda ≤ 2 ^ (N + 1) * lambda := by
        rw [pow_succ]
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) N]
      have hsubset : cumulativeFrequencyWindow (n := n) lambda N ⊆
          cumulativeFrequencyWindow (n := n) lambda (N + 1) := by
        intro (q : Freq n) hq
        have hq' := (Finset.mem_filter.mp hq).2
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ q, hq'.trans hscale⟩
      have hsdiff : cumulativeFrequencyWindow (n := n) lambda (N + 1) \
          cumulativeFrequencyWindow (n := n) lambda N = dyadicFrequencyBand (n := n) lambda N := by
        ext q
        simp [cumulativeFrequencyWindow, dyadicFrequencyBand, not_le, and_comm]
      have hsum := Finset.sum_sdiff
        (f := fun q : Freq n => w q / (lambda + spectralLambda q)) hsubset
      rw [hsdiff] at hsum
      change SpectralWindow.resolventSum (dyadicFrequencyBand lambda N) lambda spectralLambda w +
          SpectralWindow.resolventSum (cumulativeFrequencyWindow lambda N) lambda spectralLambda w =
        SpectralWindow.resolventSum (cumulativeFrequencyWindow lambda (N + 1))
          lambda spectralLambda w at hsum
      rw [Finset.sum_range_succ]
      calc
        SpectralWindow.resolventSum (cumulativeFrequencyWindow lambda (N + 1))
            lambda spectralLambda w =
            SpectralWindow.resolventSum (dyadicFrequencyBand lambda N) lambda spectralLambda w +
              SpectralWindow.resolventSum (cumulativeFrequencyWindow lambda N)
                lambda spectralLambda w := hsum.symm
        _ = SpectralWindow.resolventSum (dyadicFrequencyBand lambda N) lambda spectralLambda w +
              (SpectralWindow.resolventSum (lowFrequencyWindow lambda) lambda spectralLambda w +
                ∑ j ∈ Finset.range N,
                  SpectralWindow.resolventSum (dyadicFrequencyBand (n := n) lambda j)
                    lambda spectralLambda w) := by rw [ih]
        _ = _ := by ring

/-- Once the dyadic endpoint reaches the universal eigenvalue bound four, the
low window and the finite shells exhaust the whole physical spectrum. -/
theorem resolventSum_eq_low_add_dyadic_of_four_le
    {n : ℕ} [NeZero n] {lambda : ℝ} (hlambda : 0 < lambda) (N : ℕ)
    (hN : 4 ≤ 2 ^ N * lambda) (w : Freq n → ℝ) :
    SpectralWindow.resolventSum (Finset.univ : Finset (Freq n)) lambda spectralLambda w =
      SpectralWindow.resolventSum (lowFrequencyWindow lambda) lambda spectralLambda w +
        ∑ j ∈ Finset.range N,
          SpectralWindow.resolventSum (dyadicFrequencyBand lambda j) lambda spectralLambda w := by
  classical
  have hcover : cumulativeFrequencyWindow lambda N = (Finset.univ : Finset (Freq n)) := by
    ext q
    simp only [cumulativeFrequencyWindow, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (spectralLambda_le_four q).trans hN
  rw [← hcover]
  exact resolventSum_cumulative_eq_low_add_dyadic lambda hlambda w N

/-- A finite physical frequency spectrum always has an exhaustive low/dyadic
resolvent decomposition; no infinite-tail term is hidden at the upper endpoint. -/
theorem exists_resolventSum_eq_low_add_dyadic
    {n : ℕ} [NeZero n] {lambda : ℝ} (hlambda : 0 < lambda) (w : Freq n → ℝ) :
    ∃ N : ℕ,
      SpectralWindow.resolventSum (Finset.univ : Finset (Freq n)) lambda spectralLambda w =
        SpectralWindow.resolventSum (lowFrequencyWindow lambda) lambda spectralLambda w +
          ∑ j ∈ Finset.range N,
            SpectralWindow.resolventSum (dyadicFrequencyBand (n := n) lambda j)
              lambda spectralLambda w := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4 / lambda)
    (show (1 : ℝ) < 2 by norm_num)
  have hN' : 4 < (2 : ℝ) ^ N * lambda := (div_lt_iff₀ hlambda).mp hN
  exact ⟨N, resolventSum_eq_low_add_dyadic_of_four_le hlambda N hN'.le w⟩

/-- Complete scalar summation with sharp mass-weighted low and dyadic
contributions, after an exhaustive endpoint `4 ≤ 2^N*lambda` is supplied. -/
theorem resolventSum_sandwich_low_add_dyadic_of_four_le
    {n : ℕ} [NeZero n] {lambda : ℝ} (hlambda : 0 < lambda) (N : ℕ)
    (hN : 4 ≤ 2 ^ N * lambda) (w : Freq n → ℝ) (hw : ∀ q, 0 ≤ w q) :
    (2 * lambda)⁻¹ * (∑ q ∈ lowFrequencyWindow lambda, w q) +
          ∑ j ∈ Finset.range N, ((1 + 2 ^ (j + 1)) * lambda)⁻¹ *
            (∑ q ∈ dyadicFrequencyBand lambda j, w q) ≤
        SpectralWindow.resolventSum (Finset.univ : Finset (Freq n)) lambda spectralLambda w ∧
      SpectralWindow.resolventSum (Finset.univ : Finset (Freq n)) lambda spectralLambda w ≤
        lambda⁻¹ * (∑ q ∈ lowFrequencyWindow lambda, w q) +
          ∑ j ∈ Finset.range N, ((1 + 2 ^ j) * lambda)⁻¹ *
            (∑ q ∈ dyadicFrequencyBand lambda j, w q) := by
  classical
  rw [resolventSum_eq_low_add_dyadic_of_four_le hlambda N hN w]
  have hlow := lowWindow_resolventSum_sandwich hlambda w hw
  constructor
  · apply add_le_add hlow.1
    exact Finset.sum_le_sum (fun j _ => (dyadicBand_resolventSum_sandwich hlambda w hw j).1)
  · apply add_le_add hlow.2
    exact Finset.sum_le_sum (fun j _ => (dyadicBand_resolventSum_sandwich hlambda w hw j).2)


namespace TranslationPeriod

variable {D : StationaryModel} {n : ℕ} [NeZero n]

/-- The complete low/dyadic scalar estimate for the literal source
`A H_lambda⁻¹ V`, including the exact factor and physical mass in every term. -/
theorem dualSkewEnergy_sandwich_low_add_dyadic_of_four_le
    (P : TranslationPeriod D n) {lambda : ℝ} (hlambda : 0 < lambda)
    (N : ℕ) (hN : 4 ≤ 2 ^ N * lambda) (V : D.H) :
    (2 * lambda)⁻¹ *
          (∑ q ∈ lowFrequencyWindow (n := n) lambda, sourceSpectralWeight D hlambda q V) +
          ∑ j ∈ Finset.range N, ((1 + 2 ^ (j + 1)) * lambda)⁻¹ *
            (∑ q ∈ dyadicFrequencyBand (n := n) lambda j, sourceSpectralWeight D hlambda q V) ≤
        D.dissipativeSkewPair.dualSkewEnergy hlambda V ∧
      D.dissipativeSkewPair.dualSkewEnergy hlambda V ≤
        lambda⁻¹ * (∑ q ∈ lowFrequencyWindow (n := n) lambda, sourceSpectralWeight D hlambda q V) +
          ∑ j ∈ Finset.range N, ((1 + 2 ^ j) * lambda)⁻¹ *
            (∑ q ∈ dyadicFrequencyBand (n := n) lambda j, sourceSpectralWeight D hlambda q V) := by
  rw [P.dualSkewEnergy_eq_source_resolventSum hlambda V]
  exact resolventSum_sandwich_low_add_dyadic_of_four_le hlambda N hN _
    (fun q => sourceSpectralWeight_nonneg D hlambda q V)

/-- One sharp dyadic source-shell contribution is a lower bound for the whole
nonnegative dual-skew energy on the actual periodic physical carrier. -/
theorem dyadicFrequencyBand_mass_le_dualSkewEnergy
    (P : TranslationPeriod D n) {lambda : ℝ} (hlambda : 0 < lambda)
    (V : D.H) (j : ℕ) :
    ((1 + 2 ^ (j + 1)) * lambda)⁻¹ *
        (∑ q ∈ dyadicFrequencyBand (n := n) lambda j, sourceSpectralWeight D hlambda q V) ≤
      D.dissipativeSkewPair.dualSkewEnergy hlambda V := by
  classical
  have hband := (dyadicBand_resolventSum_sandwich (n := n) hlambda
    (fun q => sourceSpectralWeight D hlambda q V)
    (fun q => sourceSpectralWeight_nonneg D hlambda q V) j).1
  have hrest : SpectralWindow.resolventSum (dyadicFrequencyBand (n := n) lambda j)
      lambda spectralLambda (fun q => sourceSpectralWeight D hlambda q V) ≤
    SpectralWindow.resolventSum (Finset.univ : Finset (Freq n)) lambda spectralLambda
      (fun q => sourceSpectralWeight D hlambda q V) := by
    unfold SpectralWindow.resolventSum
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun q _ _ => div_nonneg (sourceSpectralWeight_nonneg D hlambda q V)
        (add_nonneg hlambda.le (spectralLambda_nonneg q)))
  rw [P.dualSkewEnergy_eq_source_resolventSum hlambda V]
  exact hband.trans hrest

/-- The low physical source window likewise supplies an explicit lower bound,
with its zero-frequency atom retained rather than projected away. -/
theorem lowFrequencyWindow_mass_le_dualSkewEnergy
    (P : TranslationPeriod D n) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    (2 * lambda)⁻¹ *
        (∑ q ∈ lowFrequencyWindow (n := n) lambda, sourceSpectralWeight D hlambda q V) ≤
      D.dissipativeSkewPair.dualSkewEnergy hlambda V := by
  classical
  have hband := (lowWindow_resolventSum_sandwich (n := n) hlambda
    (fun q => sourceSpectralWeight D hlambda q V)
    (fun q => sourceSpectralWeight_nonneg D hlambda q V)).1
  have hrest : SpectralWindow.resolventSum (lowFrequencyWindow (n := n) lambda)
      lambda spectralLambda (fun q => sourceSpectralWeight D hlambda q V) ≤
    SpectralWindow.resolventSum (Finset.univ : Finset (Freq n)) lambda spectralLambda
      (fun q => sourceSpectralWeight D hlambda q V) := by
    unfold SpectralWindow.resolventSum
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun q _ _ => div_nonneg (sourceSpectralWeight_nonneg D hlambda q V)
        (add_nonneg hlambda.le (spectralLambda_nonneg q)))
  rw [P.dualSkewEnergy_eq_source_resolventSum hlambda V]
  exact hband.trans hrest

/-- A retained dyadic source mass gives a quantitative lower bound for the
actual full-minimizer response amplitude.  The `lambda³` source factor,
`(‖S‖+3)²‖V‖²` denominator and factor-two response normalization are unchanged. -/
theorem dyadicFrequencyBand_responseAmplitude_floor
    (P : TranslationPeriod D n) {lambda : ℝ} (hlambda : 0 < lambda)
    (hlambda1 : lambda ≤ 1) {V : D.H} (hV : V ≠ 0) (j : ℕ) :
    lambda ^ 3 * (((1 + 2 ^ (j + 1)) * lambda)⁻¹ *
        (∑ q ∈ dyadicFrequencyBand (n := n) lambda j, sourceSpectralWeight D hlambda q V)) /
        ((‖D.dissipativeSkewPair.S‖ + 3) ^ 2 * ‖V‖ ^ 2) ≤
      2 * D.dissipativeSkewPair.hMinusEnergy hlambda V /
        D.massiveResponse hlambda V - 1 := by
  have hlower := P.dyadicFrequencyBand_mass_le_dualSkewEnergy hlambda V j
  have hbase := D.cube_mass_mul_dualSkewEnergy_div_uniform_le_responseAmplitude
    hlambda hlambda1 hV
  have hmul := mul_le_mul_of_nonneg_left hlower (pow_nonneg hlambda.le 3)
  have hdiv := div_le_div_of_nonneg_right hmul
    (mul_nonneg (sq_nonneg (‖D.dissipativeSkewPair.S‖ + 3)) (sq_nonneg ‖V‖))
  exact hdiv.trans hbase

/-- Low-window version of the quantitative actual response floor. -/
theorem lowFrequencyWindow_responseAmplitude_floor
    (P : TranslationPeriod D n) {lambda : ℝ} (hlambda : 0 < lambda)
    (hlambda1 : lambda ≤ 1) {V : D.H} (hV : V ≠ 0) :
    lambda ^ 3 * ((2 * lambda)⁻¹ *
        (∑ q ∈ lowFrequencyWindow (n := n) lambda, sourceSpectralWeight D hlambda q V)) /
        ((‖D.dissipativeSkewPair.S‖ + 3) ^ 2 * ‖V‖ ^ 2) ≤
      2 * D.dissipativeSkewPair.hMinusEnergy hlambda V /
        D.massiveResponse hlambda V - 1 := by
  have hlower := P.lowFrequencyWindow_mass_le_dualSkewEnergy hlambda V
  have hbase := D.cube_mass_mul_dualSkewEnergy_div_uniform_le_responseAmplitude
    hlambda hlambda1 hV
  have hmul := mul_le_mul_of_nonneg_left hlower (pow_nonneg hlambda.le 3)
  have hdiv := div_le_div_of_nonneg_right hmul
    (mul_nonneg (sq_nonneg (‖D.dissipativeSkewPair.S‖ + 3)) (sq_nonneg ‖V‖))
  exact hdiv.trans hbase

end TranslationPeriod

end SquareIce.Analysis.PeriodicPhysicalSpectral

#print axioms SquareIce.Analysis.PeriodicPhysicalSpectral.lowFrequencyWindow
#print axioms SquareIce.Analysis.PeriodicPhysicalSpectral.dyadicFrequencyBand
#print axioms SquareIce.Analysis.PeriodicPhysicalSpectral.cumulativeFrequencyWindow
#print axioms SquareIce.Analysis.PeriodicPhysicalSpectral.spectralLambda_le_four
#print axioms SquareIce.Analysis.PeriodicPhysicalSpectral.lowWindow_resolventSum_sandwich
#print axioms SquareIce.Analysis.PeriodicPhysicalSpectral.dyadicBand_resolventSum_sandwich
#print axioms SquareIce.Analysis.PeriodicPhysicalSpectral.resolventSum_cumulative_eq_low_add_dyadic
#print axioms SquareIce.Analysis.PeriodicPhysicalSpectral.resolventSum_eq_low_add_dyadic_of_four_le
#print axioms SquareIce.Analysis.PeriodicPhysicalSpectral.exists_resolventSum_eq_low_add_dyadic
#print axioms SquareIce.Analysis.PeriodicPhysicalSpectral.resolventSum_sandwich_low_add_dyadic_of_four_le
#print axioms SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod.dualSkewEnergy_sandwich_low_add_dyadic_of_four_le
#print axioms SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod.dyadicFrequencyBand_mass_le_dualSkewEnergy
#print axioms SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod.lowFrequencyWindow_mass_le_dualSkewEnergy
#print axioms SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod.dyadicFrequencyBand_responseAmplitude_floor
#print axioms SquareIce.Analysis.PeriodicPhysicalSpectral.TranslationPeriod.lowFrequencyWindow_responseAmplitude_floor
