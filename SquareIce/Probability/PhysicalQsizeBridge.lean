/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.PaperTransverseScaleBridge
import SquareIce.Probability.TiledCorrectorPaperScaleSummability

/-!
# Transfer of the physical logarithmic normalization to `(qsize)`

The manuscript's physical amplitude is `sqrt V`.  At dyadic times its radius is
`sqrt (2^n)`, so a logarithmic lower bound for `V` gives a linear lower bound
for the squared physical amplitude.  The actual `(qtnorm)` relation transports
that lower bound to the *distinct* cell amplitude.  Positivity at the finitely
many remaining indices allows one uniform positive constant at every index.

The DCHLRR corollary uses the already proved comparison of the transverse
energy with the original height variance.  Its `qhcomp`, zero-winding cluster,
positive-log torus and `(qtnorm)` inputs remain explicit.  No identification of
pointwise cutoff variance with transverse energy, no cell/statistical estimate,
and no QIP or small-mass response is constructed here.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk.PhysicalQsizeBridge

open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

/-- Pointwise form of the `(qtnorm)` quotient at the manuscript's physical
amplitude.  Only positivity at the displayed dyadic radius is required. -/
theorem paperDyadicNormalizationRatio_transverseEnergyAmplitude_eq_of_pos
    (sCell : ℕ → ℝ) (V : ℝ → ℝ) (n : ℕ)
    (hV : 0 < V (Real.sqrt ((2 : ℝ) ^ n))) :
    paperDyadicNormalizationRatio sCell (transverseEnergyAmplitude V) n =
      sCell n / transverseEnergyAmplitude V (Real.sqrt ((2 : ℝ) ^ n)) := by
  have hsbar : 0 < transverseEnergyAmplitude V (Real.sqrt ((2 : ℝ) ^ n)) :=
    Real.sqrt_pos.2 hV
  unfold paperDyadicNormalizationRatio
  rw [physicalDyadicSpatialScale_eq]
  unfold transverseEnergyAmplitude
  rw [qpaperNormalization_sq (by positivity : 0 ≤ (2 : ℝ) ^ n) (Real.sqrt_nonneg _)]
  have hT : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hs : Real.sqrt (V (Real.sqrt ((2 : ℝ) ^ n))) ≠ 0 := hsbar.ne'
  field_simp

/-- An eventually positive linear lower bound for a positive sequence can be
extended to all indices by decreasing its constant finitely many times. -/
theorem exists_global_linear_lower_of_eventually
    (f : ℕ → ℝ) (hf : ∀ n, 0 < f n) {c : ℝ} (hc : 0 < c) {N : ℕ}
    (h : ∀ n : ℕ, n ≥ N → c * ((n : ℝ) + 1) ≤ f n) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ n : ℕ, c' * ((n : ℝ) + 1) ≤ f n := by
  induction N generalizing c with
  | zero => exact ⟨c, hc, fun n => h n (Nat.zero_le n)⟩
  | succ N ih =>
      let c' := min c (f N / ((N : ℝ) + 1))
      have hNreal : 0 < (N : ℝ) + 1 := by positivity
      have hc' : 0 < c' := lt_min hc (div_pos (hf N) hNreal)
      apply ih hc'
      intro n hn
      by_cases hnN : n = N
      · subst n
        calc
          c' * ((N : ℝ) + 1) ≤ (f N / ((N : ℝ) + 1)) * ((N : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hNreal.le
          _ = f N := by field_simp
      · have hn' : N + 1 ≤ n := by omega
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (by positivity : 0 ≤ (n : ℝ) + 1)).trans (h n hn')

/-- `(qtnorm)` transfers a positive logarithmic lower bound for the actual
transverse energy into the global dyadic `(qsize)` estimate.  The cell and
physical amplitudes are not identified. -/
theorem exists_qsize_of_qtnorm_of_log_lower
    (sCell : ℕ → ℝ) (V : ℝ → ℝ) {c R : ℝ} (hc : 0 < c)
    (hV : ∀ r : ℝ, R ≤ r → c * Real.log r ≤ V r)
    (hsCell : ∀ n, 0 < sCell n)
    (hqtnorm : Tendsto
      (paperDyadicNormalizationRatio sCell (transverseEnergyAmplitude V))
      atTop (𝓝 1)) :
    ∃ radiusC : ℝ, 0 < radiusC ∧
      ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2 := by
  let r : ℕ → ℝ := fun n => Real.sqrt ((2 : ℝ) ^ n)
  have hr : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hV' : ∀ᶠ n in atTop, c * Real.log (r n) ≤ V (r n) := by
    filter_upwards [hr.eventually (eventually_ge_atTop R)] with n hn
    exact hV (r n) hn
  have hrOne : ∀ᶠ n in atTop, 1 < r n := hr.eventually (eventually_gt_atTop 1)
  have hratio : ∀ᶠ n in atTop,
      (1 / 2 : ℝ) < paperDyadicNormalizationRatio sCell
        (transverseEnergyAmplitude V) n :=
    hqtnorm.eventually (Ioi_mem_nhds (by norm_num))
  have hmain : ∀ᶠ (n : ℕ) in atTop,
      (c * Real.log 2 / 16) * ((n : ℝ) + 1) ≤ sCell n ^ 2 := by
    filter_upwards [hV', hrOne, hratio, eventually_ge_atTop 1]
      with n hnV hnOne hnRatio hn
    have hlogpos : 0 < Real.log (r n) := Real.log_pos hnOne
    have hVpos : 0 < V (r n) := (mul_pos hc hlogpos).trans_le hnV
    have hsbar : 0 < transverseEnergyAmplitude V (r n) := Real.sqrt_pos.2 hVpos
    have hre : r n = Real.sqrt ((2 : ℝ) ^ n) := rfl
    have hVpos' : 0 < V (Real.sqrt ((2 : ℝ) ^ n)) := by simpa only [hre] using hVpos
    rw [paperDyadicNormalizationRatio_transverseEnergyAmplitude_eq_of_pos
      sCell V n hVpos'] at hnRatio
    have hlt : (1 / 2 : ℝ) * transverseEnergyAmplitude V (r n) < sCell n := by
      rw [hre]
      exact (lt_div_iff₀ (by simpa only [hre] using hsbar)).mp hnRatio
    have hsquare : (transverseEnergyAmplitude V (r n)) ^ 2 / 4 ≤ sCell n ^ 2 := by
      have hpow := pow_le_pow_left₀
        (by positivity : 0 ≤ transverseEnergyAmplitude V (r n) / 2)
        (show transverseEnergyAmplitude V (r n) / 2 ≤ sCell n by linarith) 2
      nlinarith [hpow]
    have hamp : (transverseEnergyAmplitude V (r n)) ^ 2 = V (r n) :=
      transverseEnergyAmplitude_sq hVpos.le
    rw [hamp] at hsquare
    have hlog : Real.log (r n) = (n : ℝ) * Real.log 2 / 2 := by
      change Real.log (Real.sqrt ((2 : ℝ) ^ n)) = _
      rw [Real.log_sqrt (by positivity), Real.log_pow]
    rw [hlog] at hnV
    let K := c * Real.log 2
    have hK : 0 < K := mul_pos hc (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    have hKn : K * (n : ℝ) / 2 ≤ V (r n) := by
      calc
        K * (n : ℝ) / 2 = c * ((n : ℝ) * Real.log 2 / 2) := by dsimp [K]; ring
        _ ≤ V (r n) := hnV
    have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hKn_nonneg : 0 ≤ K * ((n : ℝ) - 1) :=
      mul_nonneg hK.le (sub_nonneg.mpr hnreal)
    change K / 16 * ((n : ℝ) + 1) ≤ sCell n ^ 2
    nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmain
  have hc : 0 < c * Real.log 2 / 16 :=
    div_pos (mul_pos hc (Real.log_pos (by norm_num : (1 : ℝ) < 2))) (by norm_num)
  exact exists_global_linear_lower_of_eventually (fun n => sCell n ^ 2)
    (fun n => sq_pos_of_pos (hsCell n)) hc hN

/-- DCHLRR and the actual geometric `qhcomp` comparison supply the logarithmic
input to `(qsize)`.  This is a conditional normalization theorem, not a proof
of `qhcomp`, `(qtnorm)`, the zero-winding limit, or any changing-cell moment. -/
theorem exists_qsize_of_qtnorm_of_dchlrr_zeroWinding_of_qhcomp
    (sCell : ℕ → ℝ) (V : ℝ → ℝ) (hsCell : ∀ n, 0 < sCell n)
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : Tendsto (SquareIce.TorusLimit.zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (hinput : SquareIce.TorusLimit.PositiveLogTorusDCHLRRInput)
    {K₀ R : ℝ} (hK₀ : 0 ≤ K₀)
    (hqhcomp : ∀ r : ℝ, R ≤ r →
      |V r - manuscriptHeightEnergy (π : Measure Environment) r| ≤ K₀)
    (hqtnorm : Tendsto
      (paperDyadicNormalizationRatio sCell (transverseEnergyAmplitude V))
      atTop (𝓝 1)) :
    ∃ radiusC : ℝ, 0 < radiusC ∧
      ∀ n : ℕ, radiusC * ((n : ℝ) + 1) ≤ sCell n ^ 2 := by
  obtain ⟨c, C, R', hc, _hC, hV⟩ :=
    transverseEnergy_eventual_log_of_dchlrr_zeroWinding_of_qhcomp
      V hφ hlim hinput hK₀ hqhcomp
  exact exists_qsize_of_qtnorm_of_log_lower sCell V hc
    (fun r hr => (hV r hr).1) hsCell hqtnorm

end
end SquareIce.FullPlaneWalk.PhysicalQsizeBridge
