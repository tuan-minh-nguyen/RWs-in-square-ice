import SquareIce.Components.SpinSigns

/-!
Concrete residue-class checks for the two spin definitions. There are no
geometric or probabilistic hypotheses.
-/

namespace SquareIce

lemma evenSpin_four_mul (h : ℤ × ℤ → ℤ) (u : ℤ × ℤ) (k : ℤ)
    (hu : h u = 4*k) : evenSpin h u = 1 := by
  have hq : h u / 2 = 2*k := by omega
  rw [evenSpin, hq]
  exact signPow_of_even ⟨k, by omega⟩

lemma evenSpin_four_mul_add_two (h : ℤ × ℤ → ℤ) (u : ℤ × ℤ) (k : ℤ)
    (hu : h u = 4*k+2) : evenSpin h u = -1 := by
  have hq : h u / 2 = 2*k+1 := by omega
  rw [evenSpin, hq]
  exact signPow_of_odd ⟨k, by omega⟩

lemma oddSpin_four_mul_add_one (h : ℤ × ℤ → ℤ) (v : ℤ × ℤ) (k : ℤ)
    (hv : h v = 4*k+1) : oddSpin h v = 1 := by
  have hq : (h v - 1) / 2 = 2*k := by omega
  rw [oddSpin, hq]
  exact signPow_of_even ⟨k, by omega⟩

lemma oddSpin_four_mul_add_three (h : ℤ × ℤ → ℤ) (v : ℤ × ℤ) (k : ℤ)
    (hv : h v = 4*k+3) : oddSpin h v = -1 := by
  have hq : (h v - 1) / 2 = 2*k+1 := by omega
  rw [oddSpin, hq]
  exact signPow_of_odd ⟨k, by omega⟩

example (k : ℤ) : signPow k * signPow k = 1 := signPow_sq k

example (h : ℤ × ℤ → ℤ) (u : ℤ × ℤ) (k : ℤ)
    (hu : h u = 4*k) : evenSpin h u = 1 := evenSpin_four_mul h u k hu

example (h : ℤ × ℤ → ℤ) (u : ℤ × ℤ) (k : ℤ)
    (hu : h u = 4*k+2) : evenSpin h u = -1 := evenSpin_four_mul_add_two h u k hu

example (h : ℤ × ℤ → ℤ) (v : ℤ × ℤ) (k : ℤ)
    (hv : h v = 4*k+1) : oddSpin h v = 1 := oddSpin_four_mul_add_one h v k hv

example (h : ℤ × ℤ → ℤ) (v : ℤ × ℤ) (k : ℤ)
    (hv : h v = 4*k+3) : oddSpin h v = -1 := oddSpin_four_mul_add_three h v k hv

end SquareIce
