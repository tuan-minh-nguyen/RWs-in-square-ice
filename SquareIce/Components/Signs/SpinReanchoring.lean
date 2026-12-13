import SquareIce.Components.Signs.SpinSigns

/-! We relate a height representative to its origin-normalized height and
compute the spin change under even shifts. -/

namespace SquareIce

namespace ComponentTranslation

/-- `signPow` is multiplicative under subtraction of exponents. -/
lemma signPow_sub (a b : ℤ) : signPow (a - b) = signPow a * signPow b := by
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
  · have hab : Even (a - b) := by
      obtain ⟨k, hk⟩ := ha; obtain ⟨l, hl⟩ := hb
      exact ⟨k - l, by omega⟩
    rw [signPow_of_even hab, signPow_of_even ha, signPow_of_even hb]
    norm_num
  · have hab : Odd (a - b) := by
      obtain ⟨k, hk⟩ := ha; obtain ⟨l, hl⟩ := hb
      exact ⟨k - l - 1, by omega⟩
    rw [signPow_of_odd hab, signPow_of_even ha, signPow_of_odd hb]
    norm_num
  · have hab : Odd (a - b) := by
      obtain ⟨k, hk⟩ := ha; obtain ⟨l, hl⟩ := hb
      exact ⟨k - l, by omega⟩
    rw [signPow_of_odd hab, signPow_of_odd ha, signPow_of_even hb]
    norm_num
  · have hab : Even (a - b) := by
      obtain ⟨k, hk⟩ := ha; obtain ⟨l, hl⟩ := hb
      exact ⟨k - l, by omega⟩
    rw [signPow_of_even hab, signPow_of_odd ha, signPow_of_odd hb]
    norm_num

end ComponentTranslation

open ComponentTranslation

theorem evenSpin_sub_even (h : ℤ × ℤ → ℤ) (a : ℤ) (ha : Even a) (u : ℤ × ℤ) :
    evenSpin (fun z => h z - a) u = signPow (a / 2) * evenSpin h u := by
  obtain ⟨k, hk⟩ := ha
  have hdiv : (h u - a) / 2 = h u / 2 - a / 2 := by omega
  unfold evenSpin
  rw [hdiv, signPow_sub, mul_comm]

theorem oddSpin_sub_even (h : ℤ × ℤ → ℤ) (a : ℤ) (ha : Even a) (v : ℤ × ℤ) :
    oddSpin (fun z => h z - a) v = signPow (a / 2) * oddSpin h v := by
  obtain ⟨k, hk⟩ := ha
  have hdiv : (h v - a - 1) / 2 = (h v - 1) / 2 - a / 2 := by omega
  unfold oddSpin
  rw [hdiv, signPow_sub, mul_comm]

/-- The height representative of an arrow field becomes its actual
origin-normalized height after subtracting its value at zero. -/
theorem normalizedHeight_eq_sub_origin {ω : Environment} {h : ℤ × ℤ → ℤ}
    (hh : HeightRep ω h) :
    normalizedHeight ω = fun z => h z - h 0 := by
  symm
  apply normalizedHeight_unique
  · simp
  · intro x
    obtain ⟨h₁, h₂⟩ := hh x
    exact ⟨by simpa only [sub_sub_sub_cancel_right] using h₁,
      by simpa only [sub_sub_sub_cancel_right] using h₂⟩

end SquareIce
