import SquareIce.Analysis.Multipliers.LowFrequency.B1A2LowFrequency
import SquareIce.Analysis.Heat.SecondFamilyUniformHeatKernel

/-!
# Fourier-kernel form of the localized `b₁A₂` decomposition

This file proves linearity of the actual `periodicKernel2`/`kernelConvolution`
maps under the symbol split, and a weak-(1,1) sum rule used to expose the
remaining analytic inputs separately.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier

noncomputable section

open Transverse
open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Additivity of the genuine two-dimensional period Fourier kernel. -/
theorem periodicKernel2_add_low {m g : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (hg : Continuous (Function.uncurry g))
    (n : TwoIndex) :
    periodicKernel2 (fun x y => m x y + g x y) n =
      periodicKernel2 m n + periodicKernel2 g n :=
  SecondFamilyUniformHeatKernel.periodicKernel2_add_of_continuous hm hg n

/-- A single sum rule for raw convolution on `TwoIndex`, with no Fubini step:
only the two already-proved summable rows are added pointwise. -/
theorem kernelConvolution_add_kernel_low {K L : TwoIndex → ℂ}
    (hK : Summable K) (hL : Summable L) {f : TwoIndex → ℂ}
    (hf : MemLp f 1 Measure.count) (n : TwoIndex) :
    kernelConvolution (fun k => K k + L k) f n =
      kernelConvolution K f n + kernelConvolution L f n := by
  have hKf : Summable (fun m => K (n - m) * f m) :=
    summable_kernelConvolution_terms_of_memLp_or (p₀ := 1) (p₁ := 1)
      (by norm_num) (by norm_num) hK (Or.inl hf) n
  have hLf : Summable (fun m => L (n - m) * f m) :=
    summable_kernelConvolution_terms_of_memLp_or (p₀ := 1) (p₁ := 1)
      (by norm_num) (by norm_num) hL (Or.inl hf) n
  unfold kernelConvolution
  simp_rw [add_mul]
  exact hKf.tsum_add hLf

/-- Weak type passes through an exact pointwise sum, with threshold splitting
`t = t/2+t/2`. The constant is `2*(c+d)`, not a mass-dependent norm bound. -/
theorem hasWeakType_one_one_add_low
    {T S : (TwoIndex → ℂ) → (TwoIndex → ℂ)} {c d : ℝ≥0∞}
    (hT : HasWeakType T 1 1 Measure.count Measure.count c)
    (hS : HasWeakType S 1 1 Measure.count Measure.count d) :
    HasWeakType (fun f n => T f n + S f n) 1 1 Measure.count Measure.count
      (2 * (c + d)) := by
  intro f hf
  have hTf := hT f hf
  have hSf := hS f hf
  refine ⟨hTf.1.add hSf.1, ?_⟩
  have weak_term (V : (TwoIndex → ℂ) → (TwoIndex → ℂ)) (e : ℝ≥0∞)
      (hV : wnorm (V f) 1 Measure.count ≤ e * eLpNorm f 1 Measure.count)
      (q : ℝ≥0) :
      (q : ℝ≥0∞) * distribution (V f) q Measure.count ≤
        e * eLpNorm f 1 Measure.count := by
    have hq := le_iSup (fun q : ℝ≥0 =>
      (q : ℝ≥0∞) * distribution (V f) q Measure.count) q
    apply hq.trans
    apply le_trans _ hV
    simp [wnorm, wnorm']
  rw [wnorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)]
  simp only [ENNReal.toReal_one, inv_one, ENNReal.rpow_one]
  apply iSup_le
  intro q
  have hdist : distribution (fun n => T f n + S f n) (q : ℝ≥0∞) Measure.count ≤
      distribution (T f) ((q : ℝ≥0∞) / 2) Measure.count +
        distribution (S f) ((q : ℝ≥0∞) / 2) Measure.count := by
    have hadd := distribution_add_le_of_enorm
      (μ := Measure.count) (f := fun n => T f n + S f n)
      (g₁ := T f) (g₂ := S f) (A := 1)
      (t := (q : ℝ≥0∞) / 2) (s := (q : ℝ≥0∞) / 2) (by
        filter_upwards [] with n
        simpa only [one_mul, Pi.add_apply] using enorm_add_le (T f n) (S f n))
    simpa only [one_mul, ENNReal.add_halves] using hadd
  simp only [inv_one, ENNReal.rpow_one]
  calc
    (q : ℝ≥0∞) * distribution (fun n => T f n + S f n) q Measure.count
        ≤ (q : ℝ≥0∞) * (distribution (T f) ((q : ℝ≥0∞) / 2) Measure.count +
          distribution (S f) ((q : ℝ≥0∞) / 2) Measure.count) :=
      mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = 2 * (((q : ℝ≥0∞) / 2) * distribution (T f) ((q : ℝ≥0∞) / 2) Measure.count +
          ((q : ℝ≥0∞) / 2) * distribution (S f) ((q : ℝ≥0∞) / 2) Measure.count) := by
      have hq : 2 * ((q : ℝ≥0∞) / 2) = (q : ℝ≥0∞) :=
        ENNReal.mul_div_cancel (by norm_num) (by norm_num)
      rw [mul_add]
      calc
        (q : ℝ≥0∞) * distribution (T f) ((q : ℝ≥0∞) / 2) Measure.count +
            (q : ℝ≥0∞) * distribution (S f) ((q : ℝ≥0∞) / 2) Measure.count =
            (2 * ((q : ℝ≥0∞) / 2)) * distribution (T f) ((q : ℝ≥0∞) / 2) Measure.count +
            (2 * ((q : ℝ≥0∞) / 2)) * distribution (S f) ((q : ℝ≥0∞) / 2) Measure.count := by
          rw [hq]
        _ = _ := by ring
    _ ≤ 2 * (c * eLpNorm f 1 Measure.count + d * eLpNorm f 1 Measure.count) := by
      have htermT := weak_term T c hTf.2 (q / 2)
      have htermS := weak_term S d hSf.2 (q / 2)
      rw [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)] at htermT htermS
      exact mul_le_mul_of_nonneg_left (add_le_add htermT htermS) (by positivity)
    _ = (2 * (c + d)) * eLpNorm f 1 Measure.count := by ring

end

end SquareIce.MassiveMultiplier
