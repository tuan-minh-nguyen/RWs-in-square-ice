import SquareIce.Analysis.B1A1TightHighStrong

/-!
# Axis-fibre cancellation for the literal B1A1 low raw kernel

The low B1A1 symbol vanishes on both frequency axes.  Absolute Fourier
summability at fixed positive mass therefore gives exact zero horizontal and
vertical fibre sums.  This file proves the corresponding mixed
rectangle-centred identity and weighted oscillation estimate for the literal
untruncated raw low convolution, including the bounded-finite-support class
used in Calderón--Zygmund estimates.  It does not assert a weak endpoint, an
operator bound for the phase correction, or a mass-uniform kernel `L1` bound.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier.B1A1Transport
namespace LowFrequency

noncomputable section

open DiscreteMikhlin

/-- Pointwise inversion at zero for an absolutely summable periodic Fourier series. -/
theorem tsum_periodicKernel_eq_eval_zero {g : ℝ → ℂ}
    (hg : Continuous g) (hper : Function.Periodic g 1)
    (hsum : Summable (periodicKernel g)) :
    (∑' n : ℤ, periodicKernel g n) = g 0 := by
  have hendpoint : g 0 = g 1 := by simpa using (hper 0).symm
  have hendpoint0 : g 0 = g (0 + 1) := by simpa only [zero_add] using hendpoint
  let G : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIoc 1 0 g,
      AddCircle.liftIoc_zero_continuous hendpoint hg.continuousOn⟩
  have hcoeff (n : ℤ) : fourierCoeff G n = periodicKernel g n := by
    change fourierCoeff (AddCircle.liftIoc (1 : ℝ) 0 g) n = periodicKernel g n
    rw [fourierCoeff_liftIoc_eq (T := 1) (a := 0) g n]
    unfold periodicKernel
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    norm_num
  have hsumG : Summable (fourierCoeff G) := by
    apply hsum.congr
    intro n
    exact (hcoeff n).symm
  have H := has_pointwise_sum_fourier_series_of_summable hsumG (0 : AddCircle (1 : ℝ))
  have hG0 : G 0 = g 0 := by
    change AddCircle.liftIoc 1 0 g (0 : AddCircle (1 : ℝ)) = g 0
    rw [AddCircle.liftIoc_eq_liftIco hendpoint0]
    exact AddCircle.liftIco_zero_coe_apply ⟨le_rfl, by norm_num⟩
  have hchar (n : ℤ) : (fourier n) (0 : AddCircle (1 : ℝ)) = 1 := by simp
  rw [← hG0]
  simpa only [hcoeff, hchar, smul_eq_mul, mul_one] using H.tsum_eq

end
end LowFrequency
end SquareIce.MassiveMultiplier.B1A1Transport

namespace SquareIce.MassiveMultiplier.B1A1Transport.LowFrequency
noncomputable section
open DiscreteMikhlin

lemma continuous_periodicKernel_slice_x {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (b : ℤ) :
    Continuous (fun x => periodicKernel (m x) b) := by
  have heq : (fun x => periodicKernel (m x) b) = fun x =>
      ∫ y in (0 : ℝ)..1, periodicPhase b y * m x y := by
    funext x
    rw [periodicKernel_eq_exp_integral]
    rfl
  rw [heq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (((continuous_periodicPhase b).comp continuous_snd).mul hm) 0 1

lemma continuous_periodicKernel_slice_y {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) (a : ℤ) :
    Continuous (fun y => periodicKernel (fun x => m x y) a) := by
  have heq : (fun y => periodicKernel (fun x => m x y) a) = fun y =>
      ∫ x in (0 : ℝ)..1, periodicPhase a x * m x y := by
    funext y
    rw [periodicKernel_eq_exp_integral]
    rfl
  rw [heq]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y x => periodicPhase a x * m x y) ?_ 0 1
  have h1 : Continuous (fun p : ℝ × ℝ => periodicPhase a p.2) :=
    (continuous_periodicPhase a).comp continuous_snd
  have h2 : Continuous (fun p : ℝ × ℝ => m p.2 p.1) :=
    hm.comp (continuous_snd.prodMk continuous_fst)
  convert h1.mul h2 using 1
  ext p
  rcases p with ⟨y, x⟩
  simp only [Function.uncurry_apply_pair, Pi.mul_apply]

lemma periodic_periodicKernel_slice_x {m : ℝ → ℝ → ℂ}
    (hper : ∀ y, Function.Periodic (fun x => m x y) 1) (b : ℤ) :
    Function.Periodic (fun x => periodicKernel (m x) b) 1 := by
  intro x
  have heq : m (x + 1) = m x := funext fun y => hper y x
  change periodicKernel (m (x + 1)) b = periodicKernel (m x) b
  rw [heq]

lemma periodic_periodicKernel_slice_y {m : ℝ → ℝ → ℂ}
    (hper : ∀ x, Function.Periodic (m x) 1) (a : ℤ) :
    Function.Periodic (fun y => periodicKernel (fun x => m x y) a) 1 := by
  intro y
  change periodicKernel (fun x => m x (y + 1)) a =
    periodicKernel (fun x => m x y) a
  congr 1
  funext x
  exact hper x y

theorem tsum_periodicKernel2_horizontalFiber {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m))
    (hpx : ∀ y, Function.Periodic (fun x => m x y) 1)
    (hsum : Summable (periodicKernel2 m)) (b : ℤ) :
    (∑' a : ℤ, periodicKernel2 m ![a, b]) = periodicKernel (m 0) b := by
  let g : ℝ → ℂ := fun x => periodicKernel (m x) b
  have hs : Summable (fun a : ℤ => periodicKernel2 m ![a, b]) := by
    apply hsum.comp_injective
    intro a c hac
    have h := congrArg (fun n : TwoIndex => n 0) hac
    simpa using h
  have hcoeff (a : ℤ) : periodicKernel g a = periodicKernel2 m ![a, b] := by
    unfold periodicKernel2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [periodicKernel_eq_exp_integral]
    rfl
  have hsG : Summable (periodicKernel g) := by
    apply hs.congr
    intro a
    exact (hcoeff a).symm
  rw [← tsum_periodicKernel_eq_eval_zero (continuous_periodicKernel_slice_x hm b)
    (periodic_periodicKernel_slice_x hpx b) hsG]
  apply tsum_congr
  intro a
  exact (hcoeff a).symm

theorem tsum_periodicKernel2_verticalFiber {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m))
    (hpy : ∀ x, Function.Periodic (m x) 1)
    (hsum : Summable (periodicKernel2 m)) (a : ℤ) :
    (∑' b : ℤ, periodicKernel2 m ![a, b]) = periodicKernel (fun x => m x 0) a := by
  let g : ℝ → ℂ := fun y => periodicKernel (fun x => m x y) a
  have hs : Summable (fun b : ℤ => periodicKernel2 m ![a, b]) := by
    apply hsum.comp_injective
    intro b c hbc
    have h := congrArg (fun n : TwoIndex => n 1) hbc
    simpa using h
  have hcoeff (b : ℤ) : periodicKernel g b = periodicKernel2 m ![a, b] := by
    rw [periodicKernel2_eq_swapped hm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [periodicKernel_eq_exp_integral]
    rfl
  have hsG : Summable (periodicKernel g) := by
    apply hs.congr
    intro b
    exact (hcoeff b).symm
  rw [← tsum_periodicKernel_eq_eval_zero (continuous_periodicKernel_slice_y hm a)
    (periodic_periodicKernel_slice_y hpy a) hsG]
  apply tsum_congr
  intro b
  exact (hcoeff b).symm

end
end SquareIce.MassiveMultiplier.B1A1Transport.LowFrequency

namespace SquareIce.MassiveMultiplier.B1A1Transport.LowFrequency
noncomputable section

/-- Reflected convolution on the integer product lattice. -/
def pairReflectedConvolution (K : ℤ × ℤ → ℂ) (f : ℤ × ℤ → ℂ)
    (n : ℤ × ℤ) : ℂ :=
  ∑' z : ℤ × ℤ, K z * f (n - z)

/-- Mixed horizontal/vertical oscillation of `f` on the rectangle from `n-z` to `n`. -/
def pairRectangleIncrement (f : ℤ × ℤ → ℂ) (n z : ℤ × ℤ) : ℂ :=
  f (n - z) - f (n.1, n.2 - z.2) - f (n.1 - z.1, n.2) + f n

lemma summable_pair_mul_of_le_l1 {K f : ℤ × ℤ → ℂ}
    (hK : Summable K) (_hf : Summable f) {g : ℤ × ℤ → ℂ}
    (hg : ∀ z, ‖g z‖ ≤ ∑' w, ‖f w‖) :
    Summable (fun z => K z * g z) := by
  apply Summable.of_norm_bounded (hK.norm.mul_right (∑' w, ‖f w‖))
  intro z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hg z) (norm_nonneg _)

lemma pair_l1_value_le (f : ℤ × ℤ → ℂ) (hf : Summable f) (z : ℤ × ℤ) :
    ‖f z‖ ≤ ∑' w, ‖f w‖ :=
  hf.norm.le_tsum z (fun j _ => norm_nonneg (f j))

lemma pair_total_sum_zero {K : ℤ × ℤ → ℂ} (hK : Summable K)
    (hV : ∀ a, ∑' b : ℤ, K (a, b) = 0) :
    (∑' z : ℤ × ℤ, K z) = 0 := by
  rw [hK.tsum_prod]
  simp_rw [hV]
  exact tsum_zero

lemma pair_reflected_summable_increments {K f : ℤ × ℤ → ℂ}
    (hK : Summable K) (hf : Summable f) (n : ℤ × ℤ) :
    Summable (fun z => K z * f (n - z)) ∧
    Summable (fun z => K z * f (n.1, n.2 - z.2)) ∧
    Summable (fun z => K z * f (n.1 - z.1, n.2)) ∧
    Summable (fun z => K z * f n) := by
  have hpoint := pair_l1_value_le f hf
  exact ⟨summable_pair_mul_of_le_l1 hK hf (fun z => hpoint (n - z)),
    summable_pair_mul_of_le_l1 hK hf (fun z => hpoint (n.1, n.2 - z.2)),
    summable_pair_mul_of_le_l1 hK hf (fun z => hpoint (n.1 - z.1, n.2)),
    summable_pair_mul_of_le_l1 hK hf (fun _ => hpoint n)⟩

lemma pair_reflected_corrections_zero {K f : ℤ × ℤ → ℂ}
    (hK : Summable K) (hf : Summable f)
    (hH : ∀ b, ∑' a : ℤ, K (a, b) = 0)
    (hV : ∀ a, ∑' b : ℤ, K (a, b) = 0) (n : ℤ × ℤ) :
    (∑' z : ℤ × ℤ, K z * f (n.1, n.2 - z.2)) = 0 ∧
    (∑' z : ℤ × ℤ, K z * f (n.1 - z.1, n.2)) = 0 ∧
    (∑' z : ℤ × ℤ, K z * f n) = 0 := by
  obtain ⟨hA, hB, hC, hD⟩ := pair_reflected_summable_increments hK hf n
  refine ⟨?_, ?_, ?_⟩
  · calc
      (∑' z : ℤ × ℤ, K z * f (n.1, n.2 - z.2)) =
          ∑' b : ℤ, ∑' a : ℤ, K (a, b) * f (n.1, n.2 - b) :=
        hB.tsum_prod.trans hB.tsum_comm.symm
      _ = 0 := by simp_rw [tsum_mul_right, hH, zero_mul, tsum_zero]
  · calc
      (∑' z : ℤ × ℤ, K z * f (n.1 - z.1, n.2)) =
          ∑' a : ℤ, ∑' b : ℤ, K (a, b) * f (n.1 - a, n.2) := hC.tsum_prod
      _ = 0 := by simp_rw [tsum_mul_right, hV, zero_mul, tsum_zero]
  · rw [tsum_mul_right, pair_total_sum_zero hK hV, zero_mul]

/-- Exact double-centring for arbitrary reflected `ℓ¹` convolution. -/
theorem pairReflectedConvolution_eq_rectangleIncrement {K f : ℤ × ℤ → ℂ}
    (hK : Summable K) (hf : Summable f)
    (hH : ∀ b, ∑' a : ℤ, K (a, b) = 0)
    (hV : ∀ a, ∑' b : ℤ, K (a, b) = 0) (n : ℤ × ℤ) :
    pairReflectedConvolution K f n = ∑' z : ℤ × ℤ, K z * pairRectangleIncrement f n z := by
  obtain ⟨hA, hB, hC, hD⟩ := pair_reflected_summable_increments hK hf n
  obtain ⟨hB0, hC0, hD0⟩ := pair_reflected_corrections_zero hK hf hH hV n
  unfold pairReflectedConvolution
  symm
  calc
    (∑' z : ℤ × ℤ, K z * pairRectangleIncrement f n z) =
        ∑' z : ℤ × ℤ, (K z * f (n - z) - K z * f (n.1, n.2 - z.2) -
          K z * f (n.1 - z.1, n.2) + K z * f n) := by
      apply tsum_congr
      intro z
      unfold pairRectangleIncrement
      ring
    _ = ((∑' z : ℤ × ℤ, K z * f (n - z)) -
        (∑' z : ℤ × ℤ, K z * f (n.1, n.2 - z.2)) -
        (∑' z : ℤ × ℤ, K z * f (n.1 - z.1, n.2))) +
        (∑' z : ℤ × ℤ, K z * f n) := by
      rw [(hA.sub hB).sub hC |>.tsum_add hD, (hA.sub hB).tsum_sub hC, hA.tsum_sub hB]
    _ = ∑' z : ℤ × ℤ, K z * f (n - z) := by rw [hB0, hC0, hD0]; ring

/-- Direction-dependent weighted oscillation bound; no L1 kernel estimate is used. -/
theorem norm_pairReflectedConvolution_le_rectangleOscillation {K f : ℤ × ℤ → ℂ}
    (hK : Summable K) (hf : Summable f)
    (hH : ∀ b, ∑' a : ℤ, K (a, b) = 0)
    (hV : ∀ a, ∑' b : ℤ, K (a, b) = 0) (n : ℤ × ℤ) :
    ‖pairReflectedConvolution K f n‖ ≤
      ∑' z : ℤ × ℤ, ‖K z‖ * ‖pairRectangleIncrement f n z‖ := by
  rw [pairReflectedConvolution_eq_rectangleIncrement hK hf hH hV n]
  obtain ⟨hA, hB, hC, hD⟩ := pair_reflected_summable_increments hK hf n
  have hcenter : Summable (fun z : ℤ × ℤ => K z * pairRectangleIncrement f n z) := by
    have hs := ((hA.sub hB).sub hC).add hD
    apply hs.congr
    intro z
    unfold pairRectangleIncrement
    ring
  calc
    ‖∑' z : ℤ × ℤ, K z * pairRectangleIncrement f n z‖ ≤
        ∑' z : ℤ × ℤ, ‖K z * pairRectangleIncrement f n z‖ :=
      norm_tsum_le_tsum_norm hcenter.norm
    _ = ∑' z : ℤ × ℤ, ‖K z‖ * ‖pairRectangleIncrement f n z‖ := by
      apply tsum_congr
      intro z
      exact norm_mul _ _

end
end SquareIce.MassiveMultiplier.B1A1Transport.LowFrequency

namespace SquareIce.MassiveMultiplier.B1A1Transport.LowFrequency
open scoped ContDiff
noncomputable section
open DiscreteMikhlin

lemma contDiff_b1A1TightLowSymbol {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ ∞ (Function.uncurry (b1A1TightLowSymbol μ)) :=
  (contDiff_const.sub contDiff_b1A2TightHighCutoff).mul
    (contDiff_periodicB1A1Coefficient hμ)

lemma periodic_x_b1A1TightLowSymbol (μ : ℝ) (y : ℝ) :
    Function.Periodic (fun x => b1A1TightLowSymbol μ x y) 1 := by
  simpa only [Function.Periodic, b1A1TightLowSymbol] using periodicLow_mul
    (periodicLow_sub (periodicLow_const (1 : ℂ)) (periodic_x_b1A2LowHighCutoff y))
    (periodic_x_periodicB1A1Coefficient μ y)

lemma periodic_y_b1A1TightLowSymbol (μ : ℝ) (x : ℝ) :
    Function.Periodic (b1A1TightLowSymbol μ x) 1 := by
  simpa only [Function.Periodic, b1A1TightLowSymbol] using periodicLow_mul
    (periodicLow_sub (periodicLow_const (1 : ℂ)) (periodic_y_b1A2LowHighCutoff x))
    (periodic_y_periodicB1A1Coefficient μ x)

lemma summable_periodicKernel2_b1A1TightLowSymbol {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (b1A1TightLowSymbol μ)) :=
  summable_periodicKernel2_contDiff (contDiff_b1A1TightLowSymbol hμ)
    (periodic_x_b1A1TightLowSymbol μ) (periodic_y_b1A1TightLowSymbol μ)

theorem b1A1TightLowSymbol_zero_left (μ : ℝ) (y : ℝ) :
    b1A1TightLowSymbol μ 0 y = 0 := by
  rw [b1A1TightLowSymbol, periodicB1A1Coefficient_eq_factorization]
  norm_num [Transverse.unitExp]

theorem b1A1TightLowSymbol_zero_right (μ : ℝ) (x : ℝ) :
    b1A1TightLowSymbol μ x 0 = 0 := by
  rw [b1A1TightLowSymbol, periodicB1A1Coefficient_eq_factorization]
  norm_num [Transverse.unitExp]

theorem tsum_b1A1TightLowSymbol_horizontalFiber {μ : ℝ} (hμ : 0 < μ) (b : ℤ) :
    (∑' a : ℤ, periodicKernel2 (b1A1TightLowSymbol μ) ![a, b]) = 0 := by
  rw [tsum_periodicKernel2_horizontalFiber (contDiff_b1A1TightLowSymbol hμ).continuous
    (periodic_x_b1A1TightLowSymbol μ) (summable_periodicKernel2_b1A1TightLowSymbol hμ) b]
  have hz : b1A1TightLowSymbol μ 0 = fun _ => 0 := funext (b1A1TightLowSymbol_zero_left μ)
  rw [hz]
  simp [periodicKernel_eq_exp_integral]

theorem tsum_b1A1TightLowSymbol_verticalFiber {μ : ℝ} (hμ : 0 < μ) (a : ℤ) :
    (∑' b : ℤ, periodicKernel2 (b1A1TightLowSymbol μ) ![a, b]) = 0 := by
  rw [tsum_periodicKernel2_verticalFiber (contDiff_b1A1TightLowSymbol hμ).continuous
    (periodic_y_b1A1TightLowSymbol μ) (summable_periodicKernel2_b1A1TightLowSymbol hμ) a]
  have hz : (fun x => b1A1TightLowSymbol μ x 0) = fun _ => 0 :=
    funext (b1A1TightLowSymbol_zero_right μ)
  rw [hz]
  simp [periodicKernel_eq_exp_integral]

/-- Literal raw convolution on `Fin 2 → ℤ`, transported to reflected product coordinates. -/
theorem kernelConvolution_eq_pairReflected (K : TwoIndex → ℂ) (f : TwoIndex → ℂ)
    (n : TwoIndex) :
    kernelConvolution K f n =
      pairReflectedConvolution (K ∘ (finTwoArrowEquiv ℤ).symm) (f ∘ (finTwoArrowEquiv ℤ).symm)
        ((finTwoArrowEquiv ℤ) n) := by
  let E := finTwoArrowEquiv ℤ
  have hsub (p : ℤ × ℤ) : n - E.symm p = E.symm (E n - p) := by
    apply E.injective
    simp only [Equiv.apply_symm_apply]
    change E (n - ![p.1, p.2]) = E n - p
    rw [coefficientFinTwoArrowEquiv_sub_vec]
  unfold kernelConvolution pairReflectedConvolution
  calc
    (∑' m, K (n - m) * f m) = ∑' m, K m * f (n - m) := by
      have H := (Equiv.subLeft n).tsum_eq (fun m => K m * f (n - m))
      simpa only [Equiv.subLeft_apply, sub_sub_cancel] using H
    _ = ∑' p : ℤ × ℤ, K (E.symm p) * f (n - E.symm p) := (E.symm.tsum_eq _).symm
    _ = ∑' p : ℤ × ℤ, K (E.symm p) * f (E.symm (E n - p)) := by
      apply tsum_congr
      intro p
      rw [hsub]

end
end SquareIce.MassiveMultiplier.B1A1Transport.LowFrequency

namespace SquareIce.MassiveMultiplier.B1A1Transport.LowFrequency
noncomputable section
open DiscreteMikhlin

/-- Exact rectangle-centered form of the literal untruncated raw B1A1 LOW convolution. -/
theorem kernelConvolution_b1A1TightLowSymbol_eq_rectangleIncrement
    {μ : ℝ} (hμ : 0 < μ) {f : TwoIndex → ℂ} (hf : Summable f) (n : TwoIndex) :
    kernelConvolution (periodicKernel2 (b1A1TightLowSymbol μ)) f n =
      ∑' z : ℤ × ℤ, periodicKernel2 (b1A1TightLowSymbol μ) ((finTwoArrowEquiv ℤ).symm z) *
        pairRectangleIncrement (f ∘ (finTwoArrowEquiv ℤ).symm) ((finTwoArrowEquiv ℤ) n) z := by
  let E := finTwoArrowEquiv ℤ
  let K := periodicKernel2 (b1A1TightLowSymbol μ)
  have hK : Summable (K ∘ E.symm) := E.symm.summable_iff.mpr
    (summable_periodicKernel2_b1A1TightLowSymbol hμ)
  have hF : Summable (f ∘ E.symm) := E.symm.summable_iff.mpr hf
  have hH : ∀ b, ∑' a : ℤ, (K ∘ E.symm) (a, b) = 0 := by
    intro b
    change (∑' a : ℤ, periodicKernel2 (b1A1TightLowSymbol μ) ![a, b]) = 0
    exact tsum_b1A1TightLowSymbol_horizontalFiber hμ b
  have hV : ∀ a, ∑' b : ℤ, (K ∘ E.symm) (a, b) = 0 := by
    intro a
    change (∑' b : ℤ, periodicKernel2 (b1A1TightLowSymbol μ) ![a, b]) = 0
    exact tsum_b1A1TightLowSymbol_verticalFiber hμ a
  rw [kernelConvolution_eq_pairReflected]
  exact pairReflectedConvolution_eq_rectangleIncrement hK hF hH hV (E n)

/-- Literal LOW/raw weighted rectangle-oscillation estimate.  No mass-dependent
kernel `L1` bound is used: every factor on the right carries its exact sign. -/
theorem norm_kernelConvolution_b1A1TightLowSymbol_le_rectangleOscillation
    {μ : ℝ} (hμ : 0 < μ) {f : TwoIndex → ℂ} (hf : Summable f) (n : TwoIndex) :
    ‖kernelConvolution (periodicKernel2 (b1A1TightLowSymbol μ)) f n‖ ≤
      ∑' z : ℤ × ℤ, ‖periodicKernel2 (b1A1TightLowSymbol μ) ((finTwoArrowEquiv ℤ).symm z)‖ *
        ‖pairRectangleIncrement (f ∘ (finTwoArrowEquiv ℤ).symm) ((finTwoArrowEquiv ℤ) n) z‖ := by
  let E := finTwoArrowEquiv ℤ
  let K := periodicKernel2 (b1A1TightLowSymbol μ)
  have hK : Summable (K ∘ E.symm) := E.symm.summable_iff.mpr
    (summable_periodicKernel2_b1A1TightLowSymbol hμ)
  have hF : Summable (f ∘ E.symm) := E.symm.summable_iff.mpr hf
  have hH : ∀ b, ∑' a : ℤ, (K ∘ E.symm) (a, b) = 0 := by
    intro b
    change (∑' a : ℤ, periodicKernel2 (b1A1TightLowSymbol μ) ![a, b]) = 0
    exact tsum_b1A1TightLowSymbol_horizontalFiber hμ b
  have hV : ∀ a, ∑' b : ℤ, (K ∘ E.symm) (a, b) = 0 := by
    intro a
    change (∑' b : ℤ, periodicKernel2 (b1A1TightLowSymbol μ) ![a, b]) = 0
    exact tsum_b1A1TightLowSymbol_verticalFiber hμ a
  rw [kernelConvolution_eq_pairReflected]
  exact norm_pairReflectedConvolution_le_rectangleOscillation hK hF hH hV (E n)

end
end SquareIce.MassiveMultiplier.B1A1Transport.LowFrequency

namespace SquareIce.MassiveMultiplier.B1A1Transport.LowFrequency
noncomputable section
open DiscreteMikhlin

/-- The mass- and input-dependent quantity still to be summed in a directional CZ bad-part estimate. -/
def b1A1TightLowRectangleBudget (μ : ℝ) (f : TwoIndex → ℂ) (n : TwoIndex) : ℝ :=
  ∑' z : ℤ × ℤ, ‖periodicKernel2 (b1A1TightLowSymbol μ) ((finTwoArrowEquiv ℤ).symm z)‖ *
    ‖pairRectangleIncrement (f ∘ (finTwoArrowEquiv ℤ).symm) ((finTwoArrowEquiv ℤ) n) z‖

/-- Bounded finite support on the discrete counting measure is ordinary summability. -/
lemma summable_twoIndex_of_boundedFiniteSupport {f : TwoIndex → ℂ}
    (hf : BoundedFiniteSupport f Measure.count) : Summable f := by
  apply summable_of_hasFiniteSupport
  exact Measure.count_apply_lt_top.mp hf.measure_support_lt

theorem norm_kernelConvolution_b1A1TightLowSymbol_le_budget
    {μ : ℝ} (hμ : 0 < μ) {f : TwoIndex → ℂ} (hf : Summable f) (n : TwoIndex) :
    ‖kernelConvolution (periodicKernel2 (b1A1TightLowSymbol μ)) f n‖ ≤
      b1A1TightLowRectangleBudget μ f n :=
  norm_kernelConvolution_b1A1TightLowSymbol_le_rectangleOscillation hμ hf n

/-- Carleson-class form of the literal B1A1 LOW rectangle estimate. -/
theorem norm_kernelConvolution_b1A1TightLowSymbol_le_budget_of_boundedFiniteSupport
    {μ : ℝ} (hμ : 0 < μ) {f : TwoIndex → ℂ}
    (hf : BoundedFiniteSupport f Measure.count) (n : TwoIndex) :
    ‖kernelConvolution (periodicKernel2 (b1A1TightLowSymbol μ)) f n‖ ≤
      b1A1TightLowRectangleBudget μ f n :=
  norm_kernelConvolution_b1A1TightLowSymbol_le_budget hμ
    (summable_twoIndex_of_boundedFiniteSupport hf) n

end
end SquareIce.MassiveMultiplier.B1A1Transport.LowFrequency
