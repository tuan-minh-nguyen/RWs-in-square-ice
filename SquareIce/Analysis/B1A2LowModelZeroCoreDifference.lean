import SquareIce.Analysis.B1A2LowModelZeroCoreArea
import SquareIce.Analysis.SecondFamilyUniformHeatKernel

/-!
# Spatial differences of the physical dyadic core

The same centered small-cell estimate that bounds the core Fourier coefficients
also bounds their spatial differences.  The difference is represented exactly
by the phase-perturbed core symbol.  On the small cell the phase perturbation
contributes one additional power of the dyadic length, yielding a cubic rather
than quadratic bound.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Product of the two period-one phases indexed by a lattice point. -/
def periodicPhasePair (n : TwoIndex) (x y : ℝ) : ℂ :=
  periodicPhase (n 0) x * periodicPhase (n 1) y

lemma periodicPhase_mul (a b : ℤ) (x : ℝ) :
    periodicPhase a x * periodicPhase b x = periodicPhase (a + b) x := by
  unfold periodicPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Exact chord bound for one Fourier character, with its integer-frequency
normalization retained. -/
lemma norm_periodicPhase_sub_le (a b : ℤ) (x : ℝ) :
    ‖periodicPhase a x - periodicPhase b x‖ ≤
      2 * Real.pi * |((a - b : ℤ) : ℝ)| * |x| := by
  have hExp (k : ℤ) : periodicPhase k x =
      Complex.exp (Complex.I * ((-2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ)) := by
    unfold periodicPhase
    congr 1
    push_cast
    ring
  rw [hExp a, hExp b]
  let u : ℝ := -2 * Real.pi * (a : ℝ) * x
  let v : ℝ := -2 * Real.pi * (b : ℝ) * x
  change ‖Complex.exp (Complex.I * (u : ℂ)) -
    Complex.exp (Complex.I * (v : ℂ))‖ ≤ _
  have hfactor : Complex.exp (Complex.I * (v : ℂ)) =
      Complex.exp (Complex.I * (u : ℂ)) *
        Complex.exp (Complex.I * ((v - u : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hdiff : Complex.exp (Complex.I * (u : ℂ)) -
      Complex.exp (Complex.I * (v : ℂ)) =
      Complex.exp (Complex.I * (u : ℂ)) *
        (1 - Complex.exp (Complex.I * ((v - u : ℝ) : ℂ))) := by
    rw [hfactor]
    ring
  rw [hdiff, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hswap : ‖1 - Complex.exp (Complex.I * ((v - u : ℝ) : ℂ))‖ =
      ‖Complex.exp (Complex.I * ((v - u : ℝ) : ℂ)) - 1‖ := by
    rw [← norm_neg]
    congr 1
    ring
  rw [hswap]
  calc
    _ ≤ ‖v - u‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |v - u| := Real.norm_eq_abs _
    _ = 2 * Real.pi * |((a - b : ℤ) : ℝ)| * |x| := by
      have huv : v - u = 2 * Real.pi * ((a - b : ℤ) : ℝ) * x := by
        dsimp [u, v]
        push_cast
        ring
      rw [huv, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- On a square of half-side `r`, changing the two lattice indices from `n'`
to `n` costs at most `4π r dist n n'` in the product phase. -/
lemma norm_periodicPhasePair_sub_one_le (n n' : TwoIndex) {r x y : ℝ}
    (hr : 0 ≤ r) (hx : |x| ≤ r) (hy : |y| ≤ r) :
    ‖periodicPhasePair (n - n') x y - 1‖ ≤ 4 * Real.pi * r * dist n n' := by
  have hd (i : Fin 2) : |((((n - n') i : ℤ)) : ℝ)| ≤ dist n n' := by
    calc
      |((((n - n') i : ℤ)) : ℝ)| = |(n i : ℝ) - (n' i : ℝ)| := by
        simp only [Pi.sub_apply, Int.cast_sub]
      _ = dist (n i) (n' i) := (Int.dist_eq _ _).symm
      _ ≤ dist n n' := dist_le_pi_dist n n' i
  have hx' : ‖periodicPhase ((n - n') 0) x - 1‖ ≤
      2 * Real.pi * |((((n - n') 0 : ℤ)) : ℝ)| * |x| := by
    have h := norm_periodicPhase_sub_le ((n - n') 0) 0 x
    simpa [periodicPhase] using h
  have hy' : ‖periodicPhase ((n - n') 1) y - 1‖ ≤
      2 * Real.pi * |((((n - n') 1 : ℤ)) : ℝ)| * |y| := by
    have h := norm_periodicPhase_sub_le ((n - n') 1) 0 y
    simpa [periodicPhase] using h
  have hxterm : |((((n - n') 0 : ℤ)) : ℝ)| * |x| ≤ dist n n' * r :=
    mul_le_mul (hd 0) hx (abs_nonneg _) dist_nonneg
  have hyterm : |((((n - n') 1 : ℤ)) : ℝ)| * |y| ≤ dist n n' * r :=
    mul_le_mul (hd 1) hy (abs_nonneg _) dist_nonneg
  unfold periodicPhasePair
  calc
    _ = ‖(periodicPhase ((n - n') 0) x - 1) * periodicPhase ((n - n') 1) y +
        (periodicPhase ((n - n') 1) y - 1)‖ := by congr 1; ring
    _ ≤ ‖(periodicPhase ((n - n') 0) x - 1) * periodicPhase ((n - n') 1) y‖ +
        ‖periodicPhase ((n - n') 1) y - 1‖ := norm_add_le _ _
    _ = ‖periodicPhase ((n - n') 0) x - 1‖ +
        ‖periodicPhase ((n - n') 1) y - 1‖ := by
      rw [norm_mul, norm_periodicPhase, mul_one]
    _ ≤ 2 * Real.pi * |((((n - n') 0 : ℤ)) : ℝ)| * |x| +
        2 * Real.pi * |((((n - n') 1 : ℤ)) : ℝ)| * |y| := add_le_add hx' hy'
    _ = 2 * Real.pi * (|((((n - n') 0 : ℤ)) : ℝ)| * |x| +
        |((((n - n') 1 : ℤ)) : ℝ)| * |y|) := by ring
    _ ≤ 2 * Real.pi * (dist n n' * r + dist n n' * r) :=
      mul_le_mul_of_nonneg_left (add_le_add hxterm hyterm) (by positivity)
    _ = 4 * Real.pi * r * dist n n' := by ring

/-- Multiplication by a two-coordinate phase shifts both Fourier indices. -/
lemma periodicKernel2_periodicPhasePair_mul (k : TwoIndex) (m : ℝ → ℝ → ℂ)
    (n : TwoIndex) :
    periodicKernel2 (fun x y => periodicPhasePair k x y * m x y) n =
      periodicKernel2 m (n + k) := by
  rw [periodicKernel2_eq_iterated, periodicKernel2_eq_iterated]
  apply intervalIntegral.integral_congr
  intro x _
  apply intervalIntegral.integral_congr
  intro y _
  unfold periodicPhasePair
  calc
    _ = (periodicPhase (n 0) x * periodicPhase (k 0) x) *
        ((periodicPhase (n 1) y * periodicPhase (k 1) y) * m x y) := by ring
    _ = _ := by
      rw [periodicPhase_mul, periodicPhase_mul]
      rfl

lemma periodic_phasePair_x (k : TwoIndex) (y : ℝ) :
    Function.Periodic (fun x => periodicPhasePair k x y) 1 := by
  intro x
  change periodicPhase (k 0) (x + 1) * periodicPhase (k 1) y = _
  rw [show periodicPhase (k 0) (x + 1) = periodicPhase (k 0) x from
    periodic_periodicPhase (k 0) x]
  rfl

lemma periodic_phasePair_y (k : TwoIndex) (x : ℝ) :
    Function.Periodic (periodicPhasePair k x) 1 := by
  intro y
  change periodicPhase (k 0) x * periodicPhase (k 1) (y + 1) = _
  rw [show periodicPhase (k 1) (y + 1) = periodicPhase (k 1) y from
    periodic_periodicPhase (k 1) y]
  rfl

lemma continuous_periodicPhasePair (k : TwoIndex) :
    Continuous (Function.uncurry (periodicPhasePair k)) :=
  ((continuous_periodicPhase (k 0)).comp continuous_fst).mul
    ((continuous_periodicPhase (k 1)).comp continuous_snd)

/-- The exact phase-perturbed-symbol residual for a spatial coefficient difference. -/
theorem periodicKernel2_sub_eq_phasePerturbed_of_continuous
    {m : ℝ → ℝ → ℂ} (hm : Continuous (Function.uncurry m)) (n n' : TwoIndex) :
    periodicKernel2 (fun x y => (periodicPhasePair (n - n') x y - 1) * m x y) n' =
      periodicKernel2 m n - periodicKernel2 m n' := by
  let k := n - n'
  let q : ℝ → ℝ → ℂ := fun x y => periodicPhasePair k x y * m x y
  have hq : Continuous (Function.uncurry q) :=
    (continuous_periodicPhasePair k).mul hm
  have hshift := periodicKernel2_periodicPhasePair_mul k m n'
  have hnk : n' + k = n := by dsimp [k]; abel
  rw [hnk] at hshift
  have hsub := SecondFamilyUniformHeatKernel.periodicKernel2_sub_of_continuous hq hm n'
  change periodicKernel2 q n' = periodicKernel2 m n at hshift
  change periodicKernel2 (fun x y => q x y - m x y) n' = _ at hsub
  rw [show (fun x y => (periodicPhasePair (n - n') x y - 1) * m x y) =
    (fun x y => q x y - m x y) by
      funext x y
      dsimp [q, k]
      ring]
  rw [hsub, hshift]

/-- **Cubic spatial-difference estimate for the actual central core.**  There
is no smallness or non-straddling assumption on `n,n'`, and the constant is
independent of the positive mass. -/
theorem norm_periodicKernel2_b1A2LowModelZeroDyadicCore_sub_le
    {μ : ℝ} (hμ : 0 < μ) (N : ℕ) (n n' : TwoIndex) :
    ‖periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n -
      periodicKernel2 (b1A2LowModelZeroDyadicCore μ N) n'‖ ≤
        4 * Real.pi * dist n n' / ((2 : ℝ) ^ N) ^ 3 := by
  let r := b1A2LowCoreAreaRadius N
  let C := 8 * Real.pi * r * dist n n'
  have hr : 0 ≤ r := (b1A2LowCoreAreaRadius_pos N).le
  have hbound := norm_periodicKernel2_le_four_mul_of_centered_support
    (m := fun x y => (periodicPhasePair (n - n') x y - 1) *
      b1A2LowModelZeroDyadicCore μ N x y)
    (by
      intro y x
      dsimp only
      rw [show periodicPhasePair (n - n') (x + 1) y = periodicPhasePair (n - n') x y from
        periodic_phasePair_x (n - n') y x,
        show b1A2LowModelZeroDyadicCore μ N (x + 1) y =
          b1A2LowModelZeroDyadicCore μ N x y from
          (smoothPeriodicLow_b1A2LowModelZeroDyadicCore hμ N).periodic_x y x])
    (by
      intro x y
      dsimp only
      rw [show periodicPhasePair (n - n') x (y + 1) = periodicPhasePair (n - n') x y from
        periodic_phasePair_y (n - n') x y,
        show b1A2LowModelZeroDyadicCore μ N x (y + 1) =
          b1A2LowModelZeroDyadicCore μ N x y from
          (smoothPeriodicLow_b1A2LowModelZeroDyadicCore hμ N).periodic_y x y])
    hr (b1A2LowCoreAreaRadius_le_half N)
    (by
      intro x y hx hxc
      rw [b1A2LowModelZeroDyadicCore_eq_zero_of_radius_le_x hx hxc, mul_zero])
    (by
      intro x y hy hyc
      rw [b1A2LowModelZeroDyadicCore_eq_zero_of_radius_le_y hy hyc, mul_zero])
    (C := C)
    (by
      intro x y hx hy
      have hp := norm_periodicPhasePair_sub_one_le n n' hr hx hy
      have hc := norm_b1A2LowModelZeroDyadicCore_le_two hμ N x y
      calc
        _ = ‖periodicPhasePair (n - n') x y - 1‖ *
            ‖b1A2LowModelZeroDyadicCore μ N x y‖ := norm_mul _ _
        _ ≤ (4 * Real.pi * r * dist n n') * 2 := by
          apply mul_le_mul hp hc (norm_nonneg _) (by positivity)
        _ = C := by dsimp [C]; ring)
    n'
  have hid := periodicKernel2_sub_eq_phasePerturbed_of_continuous
    (smoothPeriodicLow_b1A2LowModelZeroDyadicCore hμ N).smooth.continuous n n'
  rw [← hid]
  calc
    _ ≤ 4 * C * r ^ 2 := hbound
    _ = 4 * Real.pi * dist n n' / ((2 : ℝ) ^ N) ^ 3 := by
      dsimp [C, r, b1A2LowCoreAreaRadius]
      field_simp [pow_ne_zero 3 (show (2 : ℝ) ≠ 0 by norm_num)] <;> ring

end
end SquareIce.MassiveMultiplier
