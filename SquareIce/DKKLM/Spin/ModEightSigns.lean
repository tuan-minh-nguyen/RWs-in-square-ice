import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import SquareIce.Components.Signs.SpinSigns

/-!
# The two modulo-eight sign fields

This file contains the local, integer part of the odd-height decomposition.
The fields are defined for every integer, and their intended arguments are odd
heights. No finite-height enumeration is used: all table cases are reductions
of an arbitrary odd residue modulo eight.
-/

namespace SquareIce.TorusLimit.DKKLMAuxiliary

open SquareIce

/-- The first sign field: `+` at residues `1,3 (mod 8)` and `-` at `5,7`. -/
def zetaPlus (n : ℤ) : ℤ :=
  if n % 8 = 1 ∨ n % 8 = 3 then 1 else -1

/-- The second sign field: `+` at residues `1,7 (mod 8)` and `-` at `3,5`. -/
def zetaMinus (n : ℤ) : ℤ :=
  if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1

lemma odd_mod_eight {n : ℤ} (hn : Odd n) :
    n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by
  rcases hn with ⟨k, hk⟩
  omega

lemma even_mod_eight {n : ℤ} (hn : Even n) :
    n % 8 = 0 ∨ n % 8 = 2 ∨ n % 8 = 4 ∨ n % 8 = 6 := by
  rcases hn with ⟨k, hk⟩
  omega

lemma zetaPlus_eq_or (n : ℤ) : zetaPlus n = 1 ∨ zetaPlus n = -1 := by
  unfold zetaPlus
  split <;> simp_all

lemma zetaMinus_eq_or (n : ℤ) : zetaMinus n = 1 ∨ zetaMinus n = -1 := by
  unfold zetaMinus
  split <;> simp_all

lemma zetaPlus_eq_of_eight_dvd_sub {a b : ℤ} (hab : (8 : ℤ) ∣ b - a) :
    zetaPlus a = zetaPlus b := by
  obtain ⟨k, hk⟩ := hab
  have hb : b = a + 8 * k := by omega
  subst b
  simp [zetaPlus, Int.add_emod]

lemma zetaMinus_eq_of_eight_dvd_sub {a b : ℤ} (hab : (8 : ℤ) ∣ b - a) :
    zetaMinus a = zetaMinus b := by
  obtain ⟨k, hk⟩ := hab
  have hb : b = a + 8 * k := by omega
  subst b
  simp [zetaMinus, Int.add_emod]

/-- The four-row table simultaneously determines both fields and the odd spin. -/
lemma zeta_pair_and_signPow_of_odd {n : ℤ} (_hn : Odd n) :
    (n % 8 = 1 → zetaPlus n = 1 ∧ zetaMinus n = 1 ∧ signPow ((n - 1) / 2) = 1) ∧
    (n % 8 = 3 → zetaPlus n = 1 ∧ zetaMinus n = -1 ∧ signPow ((n - 1) / 2) = -1) ∧
    (n % 8 = 5 → zetaPlus n = -1 ∧ zetaMinus n = -1 ∧ signPow ((n - 1) / 2) = 1) ∧
    (n % 8 = 7 → zetaPlus n = -1 ∧ zetaMinus n = 1 ∧ signPow ((n - 1) / 2) = -1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hr
    have hq : (n - 1) / 2 = 4 * (n / 8) := by omega
    have hs : signPow (4 * (n / 8)) = 1 :=
      signPow_of_even (by use 2 * (n / 8); omega)
    simp [zetaPlus, zetaMinus, hr, hq, hs]
  · intro hr
    have hq : (n - 1) / 2 = 4 * (n / 8) + 1 := by omega
    have hs : signPow (4 * (n / 8) + 1) = -1 :=
      signPow_of_odd (by use 2 * (n / 8); omega)
    simp [zetaPlus, zetaMinus, hr, hq, hs]
  · intro hr
    have hq : (n - 1) / 2 = 4 * (n / 8) + 2 := by omega
    have hs : signPow (4 * (n / 8) + 2) = 1 :=
      signPow_of_even (by use 2 * (n / 8) + 1; omega)
    simp [zetaPlus, zetaMinus, hr, hq, hs]
  · intro hr
    have hq : (n - 1) / 2 = 4 * (n / 8) + 3 := by omega
    have hs : signPow (4 * (n / 8) + 3) = -1 :=
      signPow_of_odd (by use 2 * (n / 8) + 1; omega)
    simp [zetaPlus, zetaMinus, hr, hq, hs]

lemma oddSpin_eq_zetaPlus_mul_zetaMinus {n : ℤ} (hn : Odd n) :
    signPow ((n - 1) / 2) = zetaPlus n * zetaMinus n := by
  obtain ⟨t1, t3, t5, t7⟩ := zeta_pair_and_signPow_of_odd hn
  rcases odd_mod_eight hn with hr | hr | hr | hr
  · rw [(t1 hr).1, (t1 hr).2.1, (t1 hr).2.2]
    norm_num
  · rw [(t3 hr).1, (t3 hr).2.1, (t3 hr).2.2]
    norm_num
  · rw [(t5 hr).1, (t5 hr).2.1, (t5 hr).2.2]
    norm_num
  · rw [(t7 hr).1, (t7 hr).2.1, (t7 hr).2.2]
    norm_num

lemma evenSpin_eq_one_of_mod_eight_eq_zero_or_four {n : ℤ}
    (hr : n % 8 = 0 ∨ n % 8 = 4) : signPow (n / 2) = 1 := by
  rcases hr with hr | hr
  · have hq : n / 2 = 4 * (n / 8) := by omega
    rw [hq]
    exact signPow_of_even ⟨2 * (n / 8), by omega⟩
  · have hq : n / 2 = 4 * (n / 8) + 2 := by omega
    rw [hq]
    exact signPow_of_even ⟨2 * (n / 8) + 1, by omega⟩

lemma evenSpin_eq_neg_one_of_mod_eight_eq_two_or_six {n : ℤ}
    (hr : n % 8 = 2 ∨ n % 8 = 6) : signPow (n / 2) = -1 := by
  rcases hr with hr | hr
  · have hq : n / 2 = 4 * (n / 8) + 1 := by omega
    rw [hq]
    exact signPow_of_odd ⟨2 * (n / 8), by omega⟩
  · have hq : n / 2 = 4 * (n / 8) + 3 := by omega
    rw [hq]
    exact signPow_of_odd ⟨2 * (n / 8) + 1, by omega⟩

end SquareIce.TorusLimit.DKKLMAuxiliary


namespace SquareIce.TorusLimit.DKKLMAuxiliary

open SquareIce

/-- If the first field changes along an odd diagonal step of size at most two,
then the second field is constant and the midpoint has residue `0` or `4`. -/
lemma zetaMinus_eq_and_midpoint_of_zetaPlus_ne {a b : ℤ}
    (ha : Odd a) (hb : Odd b)
    (hd : b - a = -2 ∨ b - a = 0 ∨ b - a = 2)
    (hne : zetaPlus a ≠ zetaPlus b) :
    zetaMinus a = zetaMinus b ∧
      (((a + b) / 2) % 8 = 0 ∨ ((a + b) / 2) % 8 = 4) := by
  rcases odd_mod_eight ha with har | har | har | har <;>
    rcases odd_mod_eight hb with hbr | hbr | hbr | hbr <;>
    simp_all [zetaPlus, zetaMinus] <;> omega

/-- If the second field changes along an odd diagonal step of size at most two,
then the first field is constant and the midpoint has residue `2` or `6`. -/
lemma zetaPlus_eq_and_midpoint_of_zetaMinus_ne {a b : ℤ}
    (ha : Odd a) (hb : Odd b)
    (hd : b - a = -2 ∨ b - a = 0 ∨ b - a = 2)
    (hne : zetaMinus a ≠ zetaMinus b) :
    zetaPlus a = zetaPlus b ∧
      (((a + b) / 2) % 8 = 2 ∨ ((a + b) / 2) % 8 = 6) := by
  rcases odd_mod_eight ha with har | har | har | har <;>
    rcases odd_mod_eight hb with hbr | hbr | hbr | hbr <;>
    simp_all [zetaPlus, zetaMinus] <;> omega

lemma signPow_ne_of_zetaPlus_ne {a b : ℤ}
    (ha : Odd a) (hb : Odd b)
    (hd : b - a = -2 ∨ b - a = 0 ∨ b - a = 2)
    (hne : zetaPlus a ≠ zetaPlus b) :
    signPow ((a - 1) / 2) ≠ signPow ((b - 1) / 2) := by
  rw [oddSpin_eq_zetaPlus_mul_zetaMinus ha, oddSpin_eq_zetaPlus_mul_zetaMinus hb]
  have hm := (zetaMinus_eq_and_midpoint_of_zetaPlus_ne ha hb hd hne).1
  rw [hm]
  rcases zetaPlus_eq_or a with hpa | hpa <;> rcases zetaPlus_eq_or b with hpb | hpb <;>
    rcases zetaMinus_eq_or b with hmb | hmb <;> simp_all

lemma signPow_ne_of_zetaMinus_ne {a b : ℤ}
    (ha : Odd a) (hb : Odd b)
    (hd : b - a = -2 ∨ b - a = 0 ∨ b - a = 2)
    (hne : zetaMinus a ≠ zetaMinus b) :
    signPow ((a - 1) / 2) ≠ signPow ((b - 1) / 2) := by
  rw [oddSpin_eq_zetaPlus_mul_zetaMinus ha, oddSpin_eq_zetaPlus_mul_zetaMinus hb]
  have hp := (zetaPlus_eq_and_midpoint_of_zetaMinus_ne ha hb hd hne).1
  rw [hp]
  rcases zetaPlus_eq_or b with hpb | hpb <;>
    rcases zetaMinus_eq_or a with hma | hma <;>
    rcases zetaMinus_eq_or b with hmb | hmb <;> simp_all

lemma mod_eight_eq_zero_or_four_of_evenSpin_eq_one {n : ℤ}
    (hn : Even n) (hs : signPow (n / 2) = 1) : n % 8 = 0 ∨ n % 8 = 4 := by
  rcases even_mod_eight hn with hr | hr | hr | hr
  · exact Or.inl hr
  · have hneg := evenSpin_eq_neg_one_of_mod_eight_eq_two_or_six (n := n) (Or.inl hr)
    omega
  · exact Or.inr hr
  · have hneg := evenSpin_eq_neg_one_of_mod_eight_eq_two_or_six (n := n) (Or.inr hr)
    omega

lemma mod_eight_eq_two_or_six_of_evenSpin_eq_neg_one {n : ℤ}
    (hn : Even n) (hs : signPow (n / 2) = -1) : n % 8 = 2 ∨ n % 8 = 6 := by
  rcases even_mod_eight hn with hr | hr | hr | hr
  · have hpos := evenSpin_eq_one_of_mod_eight_eq_zero_or_four (n := n) (Or.inl hr)
    omega
  · exact Or.inl hr
  · have hpos := evenSpin_eq_one_of_mod_eight_eq_zero_or_four (n := n) (Or.inr hr)
    omega
  · exact Or.inr hr

/-- The second field has one value on all odd neighbours of a plus even face. -/
lemma zetaMinus_eq_of_evenSpin_eq_one {e a b : ℤ}
    (he : Even e) (hs : signPow (e / 2) = 1)
    (ha : a - e = 1 ∨ a - e = -1) (hb : b - e = 1 ∨ b - e = -1) :
    zetaMinus a = zetaMinus b := by
  rcases mod_eight_eq_zero_or_four_of_evenSpin_eq_one he hs with hr | hr
  · have har : a % 8 = 1 ∨ a % 8 = 7 := by omega
    have hbr : b % 8 = 1 ∨ b % 8 = 7 := by omega
    rcases har with har | har <;> rcases hbr with hbr | hbr <;>
      simp [zetaMinus, har, hbr]
  · have har : a % 8 = 3 ∨ a % 8 = 5 := by omega
    have hbr : b % 8 = 3 ∨ b % 8 = 5 := by omega
    rcases har with har | har <;> rcases hbr with hbr | hbr <;>
      simp [zetaMinus, har, hbr]

/-- The first field has one value on all odd neighbours of a minus even face. -/
lemma zetaPlus_eq_of_evenSpin_eq_neg_one {e a b : ℤ}
    (he : Even e) (hs : signPow (e / 2) = -1)
    (ha : a - e = 1 ∨ a - e = -1) (hb : b - e = 1 ∨ b - e = -1) :
    zetaPlus a = zetaPlus b := by
  rcases mod_eight_eq_two_or_six_of_evenSpin_eq_neg_one he hs with hr | hr
  · have har : a % 8 = 1 ∨ a % 8 = 3 := by omega
    have hbr : b % 8 = 1 ∨ b % 8 = 3 := by omega
    rcases har with har | har <;> rcases hbr with hbr | hbr <;>
      simp [zetaPlus, har, hbr]
  · have har : a % 8 = 5 ∨ a % 8 = 7 := by omega
    have hbr : b % 8 = 5 ∨ b % 8 = 7 := by omega
    rcases har with har | har <;> rcases hbr with hbr | hbr <;>
      simp [zetaPlus, har, hbr]

/-- Abstract unit-square form of the `B⁺` change statement. Here `e₀,e₁`
are the even-diagonal heights and `a,b` the odd-diagonal heights. -/
lemma square_zetaPlus_ne {e₀ e₁ a b : ℤ}
    (_he₀ : Even e₀) (he₁ : Even e₁) (ha : Odd a) (hb : Odd b)
    (h₀a : a - e₀ = 1 ∨ a - e₀ = -1) (h₀b : b - e₀ = 1 ∨ b - e₀ = -1)
    (h₁a : e₁ - a = 1 ∨ e₁ - a = -1) (h₁b : e₁ - b = 1 ∨ e₁ - b = -1)
    (hne : zetaPlus a ≠ zetaPlus b) :
    e₀ = e₁ ∧ zetaMinus a = zetaMinus b ∧
      signPow (e₀ / 2) = 1 ∧ signPow (e₁ / 2) = 1 ∧
      signPow ((a - 1) / 2) ≠ signPow ((b - 1) / 2) := by
  have hab : a ≠ b := by
    intro hab
    subst b
    exact hne rfl
  have hice : e₀ = e₁ ∨ a = b := by
    rcases h₀a with h₀a | h₀a <;> rcases h₀b with h₀b | h₀b <;>
      rcases h₁a with h₁a | h₁a <;> rcases h₁b with h₁b | h₁b <;> omega
  have he : e₀ = e₁ := hice.resolve_right hab
  subst e₁
  have hd : b - a = -2 ∨ b - a = 0 ∨ b - a = 2 := by omega
  obtain ⟨hm, hmid⟩ := zetaMinus_eq_and_midpoint_of_zetaPlus_ne ha hb hd hne
  have heq : e₀ = (a + b) / 2 := by omega
  have hs : signPow (e₀ / 2) = 1 := by
    rw [heq]
    exact evenSpin_eq_one_of_mod_eight_eq_zero_or_four hmid
  exact ⟨rfl, hm, hs, hs, signPow_ne_of_zetaPlus_ne ha hb hd hne⟩

/-- Abstract unit-square form of the `B⁻` change statement. -/
lemma square_zetaMinus_ne {e₀ e₁ a b : ℤ}
    (_he₀ : Even e₀) (he₁ : Even e₁) (ha : Odd a) (hb : Odd b)
    (h₀a : a - e₀ = 1 ∨ a - e₀ = -1) (h₀b : b - e₀ = 1 ∨ b - e₀ = -1)
    (h₁a : e₁ - a = 1 ∨ e₁ - a = -1) (h₁b : e₁ - b = 1 ∨ e₁ - b = -1)
    (hne : zetaMinus a ≠ zetaMinus b) :
    e₀ = e₁ ∧ zetaPlus a = zetaPlus b ∧
      signPow (e₀ / 2) = -1 ∧ signPow (e₁ / 2) = -1 ∧
      signPow ((a - 1) / 2) ≠ signPow ((b - 1) / 2) := by
  have hab : a ≠ b := by
    intro hab
    subst b
    exact hne rfl
  have hice : e₀ = e₁ ∨ a = b := by
    rcases h₀a with h₀a | h₀a <;> rcases h₀b with h₀b | h₀b <;>
      rcases h₁a with h₁a | h₁a <;> rcases h₁b with h₁b | h₁b <;> omega
  have he : e₀ = e₁ := hice.resolve_right hab
  subst e₁
  have hd : b - a = -2 ∨ b - a = 0 ∨ b - a = 2 := by omega
  obtain ⟨hp, hmid⟩ := zetaPlus_eq_and_midpoint_of_zetaMinus_ne ha hb hd hne
  have heq : e₀ = (a + b) / 2 := by omega
  have hs : signPow (e₀ / 2) = -1 := by
    rw [heq]
    exact evenSpin_eq_neg_one_of_mod_eight_eq_two_or_six hmid
  exact ⟨rfl, hp, hs, hs, signPow_ne_of_zetaMinus_ne ha hb hd hne⟩

end SquareIce.TorusLimit.DKKLMAuxiliary


namespace SquareIce.TorusLimit.DKKLMAuxiliary

open SquareIce

/-- Checkerboard parity also holds after adding an even global gauge. -/
lemma even_height_of_even_zero {h : ℤ × ℤ → ℤ} (h0 : Even (h 0))
    (hh : OneLipschitz h) {x : ℤ × ℤ} (hx : EvenFace x) : Even (h x) := by
  let f : ℤ × ℤ → ℤ := fun y => h y - h 0
  have hf0 : f 0 = 0 := by simp [f]
  have hf : OneLipschitz f := by
    intro y z hyz
    simpa only [f, sub_sub_sub_cancel_right] using hh y z hyz
  rcases even_height hf0 hf hx with ⟨k, hk⟩
  rcases h0 with ⟨j, hj⟩
  exact ⟨k + j, by dsimp [f] at hk; omega⟩

/-- The odd-face parity after an even global gauge. -/
lemma odd_height_of_even_zero {h : ℤ × ℤ → ℤ} (h0 : Even (h 0))
    (hh : OneLipschitz h) {x : ℤ × ℤ} (hx : OddFace x) : Odd (h x) := by
  let f : ℤ × ℤ → ℤ := fun y => h y - h 0
  have hf0 : f 0 = 0 := by simp [f]
  have hf : OneLipschitz f := by
    intro y z hyz
    simpa only [f, sub_sub_sub_cancel_right] using hh y z hyz
  rcases odd_height hf0 hf hx with ⟨k, hk⟩
  rcases h0 with ⟨j, hj⟩
  exact ⟨k + j, by dsimp [f] at hk; omega⟩

end SquareIce.TorusLimit.DKKLMAuxiliary
