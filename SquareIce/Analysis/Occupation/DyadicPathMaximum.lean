import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dyadic maximal estimate from terminal eighth moments

This deterministic subdivision argument applies to a process with
uniform eighth-moment bounds on increments. It avoids a separate
maximal martingale theorem. The moment assumption must still be
proved for the actual compensated current or divergence occupation.
-/

open MeasureTheory

namespace SquareIce.Analysis.O2DyadicPathMaximum

noncomputable section

/-- A convenient strict constant in the dyadic moment recurrence. -/
theorem add_pow_eight_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^8 ≤ 6*a^8 + 390625*b^8 := by
  by_cases h : b ≤ a/4
  · have hle : a+b ≤ (5/4)*a := by linarith
    calc
      _ ≤ ((5/4)*a)^8 := pow_le_pow_left₀ (add_nonneg ha hb) hle 8
      _ = (5/4:ℝ)^8*a^8 := mul_pow _ _ _
      _ ≤ 6*a^8 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg ha _)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hle : a+b ≤ 5*b := by linarith
    calc
      _ ≤ (5*b)^8 := pow_le_pow_left₀ (add_nonneg ha hb) hle 8
      _ = 390625*b^8 := by rw [mul_pow]; norm_num
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem max_pow_eight_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (max a b)^8 ≤ a^8+b^8 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (pow_nonneg ha _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (pow_nonneg hb _)

/-- A recursively defined upper bound on the maximum of all partial
increments of length at most 2^n, starting at l. -/
def blockBound {Ω : Type*} (S : ℕ → Ω → ℝ) (l : ℕ) (n : ℕ) (x : Ω) : ℝ :=
  match n with
  | 0 => |S (l+1) x-S l x|
  | n+1 => max (blockBound S l n x) (blockBound S (l+2^n) n x) +
      |S (l+2^n) x-S l x|

theorem blockBound_nonneg {Ω : Type*} (S : ℕ → Ω → ℝ) (n : ℕ) :
    ∀ l x, 0 ≤ blockBound S l n x := by
  induction n with
  | zero => intro l x; exact abs_nonneg _
  | succ n ih =>
    intro l x
    exact add_nonneg ((ih l x).trans (le_max_left _ _)) (abs_nonneg _)

theorem abs_increment_le_blockBound {Ω : Type*} (S : ℕ → Ω → ℝ) (n : ℕ) :
    ∀ (l k : ℕ) (x : Ω), k ≤ 2^n →
      |S (l+k) x-S l x| ≤ blockBound S l n x := by
  induction n with
  | zero =>
    intro l k x hk
    have hk' : k ≤ 1 := by simpa using hk
    have he : k = 0 ∨ k = 1 := by omega
    rcases he with rfl | rfl
    · simp only [Nat.add_zero,sub_self,abs_zero]
      exact blockBound_nonneg S 0 l x
    · exact le_rfl
  | succ n ih =>
    intro l k x hk
    by_cases h : k ≤ 2^n
    · change _ ≤ max (blockBound S l n x) (blockBound S (l+2^n) n x) +
        |S (l+2^n) x-S l x|
      exact (ih l k x h).trans ((le_max_left _ _).trans
        (le_add_of_nonneg_right (abs_nonneg _)))
    · have hk' : k-2^n ≤ 2^n := by
        rw [pow_succ] at hk
        omega
      have he : l+2^n+(k-2^n) = l+k := by omega
      have hright := ih (l+2^n) (k-2^n) x hk'
      rw [he] at hright
      have hab : S (l+k) x-S l x =
          (S (l+k) x-S (l+2^n) x)+(S (l+2^n) x-S l x) := by ring
      rw [hab]
      exact (abs_add_le _ _).trans
        (add_le_add (hright.trans (le_max_right _ _)) (le_refl _))

theorem measurable_blockBound {Ω : Type*} [MeasurableSpace Ω]
    (S : ℕ → Ω → ℝ) (hS : ∀ l, Measurable (S l)) (n : ℕ) :
    ∀ l, Measurable (blockBound S l n) := by
  induction n with
  | zero =>
    intro l
    simpa only [blockBound,Pi.sub_apply,Real.norm_eq_abs] using
      ((hS (l+1)).sub (hS l)).norm
  | succ n ih =>
    intro l
    exact ((ih l).max (ih (l+2^n))).add (by
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using ((hS (l+2^n)).sub (hS l)).norm)

/-- The dyadic recurrence has coefficient 12, strictly less than 16.
Consequently there is no logarithmic loss in passing from increment
moments of order length^4 to the path maximum. -/
theorem integral_blockBound_eight_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℝ) (hS : ∀ l, Measurable (S l))
    (C : ℝ) (hC : 0 ≤ C)
    (hint : ∀ l n : ℕ, Integrable
      (fun x => |S (l+2^n) x-S l x|^8) μ)
    (hinc : ∀ l n : ℕ, (∫ x, |S (l+2^n) x-S l x|^8 ∂μ) ≤
      C*(2:ℝ)^(4*n)) :
    ∀ n l : ℕ, Integrable (fun x => blockBound S l n x ^8) μ ∧
      (∫ x, blockBound S l n x ^8 ∂μ) ≤ 100000*C*(2:ℝ)^(4*n) := by
  intro n
  induction n with
  | zero =>
    intro l
    refine ⟨by simpa only [pow_zero,blockBound] using hint l 0,?_⟩
    have h := hinc l 0
    simp only [pow_zero,Nat.mul_zero,mul_one,blockBound] at h ⊢
    linarith only [h,hC]
  | succ n ih =>
    intro l
    let A := blockBound S l n
    let B := blockBound S (l+2^n) n
    let d : Ω → ℝ := fun x => |S (l+2^n) x-S l x|
    obtain ⟨hA,hAi⟩ := ih l
    obtain ⟨hB,hBi⟩ := ih (l+2^n)
    have hd := hint l n
    have hpoint (x : Ω) : blockBound S l (n+1) x ^8 ≤
        6*(A x^8+B x^8)+390625*d x^8 := by
      change (max (A x) (B x)+d x)^8 ≤ _
      have ha : 0 ≤ A x := blockBound_nonneg S n l x
      have hb : 0 ≤ B x := blockBound_nonneg S n (l+2^n) x
      exact (add_pow_eight_le _ _ (ha.trans (le_max_left _ _)) (abs_nonneg _)).trans
        (add_le_add (mul_le_mul_of_nonneg_left (max_pow_eight_le _ _ ha hb)
          (by norm_num)) (le_refl _))
    have hmaj : Integrable (fun x => 6*(A x^8+B x^8)+390625*d x^8) μ :=
      ((hA.add hB).const_mul 6).add (hd.const_mul 390625)
    have hi : Integrable (fun x => blockBound S l (n+1) x^8) μ :=
      hmaj.mono_nonneg ((measurable_blockBound S hS (n+1) l).pow_const 8).aestronglyMeasurable
        (ae_of_all _ fun x => pow_nonneg (blockBound_nonneg S (n+1) l x) _)
        (ae_of_all _ hpoint)
    refine ⟨hi,?_⟩
    calc
      _ ≤ ∫ x, 6*(A x^8+B x^8)+390625*d x^8 ∂μ :=
        integral_mono_ae hi hmaj (ae_of_all _ hpoint)
      _ = (∫ x, 6*(A x^8+B x^8) ∂μ) + ∫ x, 390625*d x^8 ∂μ :=
        integral_add ((hA.add hB).const_mul 6) (hd.const_mul 390625)
      _ = 6*(∫ x, A x^8+B x^8 ∂μ)+390625*(∫ x, d x^8 ∂μ) := by
        rw [integral_const_mul,integral_const_mul]
      _ = 6*((∫ x, A x^8 ∂μ)+(∫ x, B x^8 ∂μ))+390625*(∫ x, d x^8 ∂μ) := by
        rw [integral_add hA hB]
      _ ≤ 6*(100000*C*(2:ℝ)^(4*n)+100000*C*(2:ℝ)^(4*n))+
          390625*(C*(2:ℝ)^(4*n)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hAi hBi) (by norm_num))
          (mul_le_mul_of_nonneg_left (hinc l n) (by norm_num))
      _ ≤ _ := by
        rw [Nat.mul_succ,pow_add]
        norm_num only [show (2:ℝ)^4 = 16 by norm_num]
        nlinarith only [mul_nonneg hC (show 0 ≤ (2:ℝ)^(4*n) by positivity)]

/-- Any finite maximum, on the same probability space, inherits the
eighth-moment bound from the recursively constructed majorant. -/
theorem integral_maximum_eight_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : ℕ → Ω → ℝ) (hS : ∀ l, Measurable (S l))
    (C : ℝ) (hC : 0 ≤ C)
    (hint : ∀ l n : ℕ, Integrable
      (fun x => |S (l+2^n) x-S l x|^8) μ)
    (hinc : ∀ l n : ℕ, (∫ x, |S (l+2^n) x-S l x|^8 ∂μ) ≤
      C*(2:ℝ)^(4*n)) (l n : ℕ) (M : Ω → ℝ) (hM : Measurable M)
    (hM0 : ∀ x, 0 ≤ M x)
    (hmax : ∀ x, ∃ k ≤ 2^n, M x = |S (l+k) x-S l x|) :
    Integrable (fun x => M x^8) μ ∧
      (∫ x, M x^8 ∂μ) ≤ 100000*C*(2:ℝ)^(4*n) := by
  obtain ⟨hi,hb⟩ := integral_blockBound_eight_le μ S hS C hC hint hinc n l
  have hle (x : Ω) : M x^8 ≤ blockBound S l n x^8 := by
    obtain ⟨k,hk,he⟩ := hmax x
    apply pow_le_pow_left₀ (hM0 x)
    rw [he]
    exact abs_increment_le_blockBound S n l k x hk
  have hm : Integrable (fun x => M x^8) μ :=
    hi.mono_nonneg (hM.pow_const 8).aestronglyMeasurable
      (ae_of_all _ fun x => pow_nonneg (hM0 x) _) (ae_of_all _ hle)
  exact ⟨hm,(integral_mono_ae hm hi (ae_of_all _ hle)).trans hb⟩

end

end SquareIce.Analysis.O2DyadicPathMaximum
