import SquareIce.Height

/-!
# Deterministic spin signs for square-ice heights

This file formalizes the local part of the spin representation in the square-ice
scale decomposition. `signPow` uses a natural exponent; since the base is `-1`,
this is the same sign as the corresponding integer power, including negative
exponents. No probability or component geometry is assumed here.
-/

namespace SquareIce

/-- A face is even when the sum of its coordinates is even. -/
def EvenFace (x : ℤ × ℤ) : Prop := Even (x.1 + x.2)

/-- A face is odd when the sum of its coordinates is odd. -/
def OddFace (x : ℤ × ℤ) : Prop := Odd (x.1 + x.2)

/-- The sign `(-1)^k`, written with a natural exponent so that it is total for
negative `k` as well. For base `-1`, using `k.natAbs` agrees with `zpow`. -/
def signPow (k : ℤ) : ℤ := (-1 : ℤ) ^ k.natAbs

lemma signPow_of_even {k : ℤ} (hk : Even k) : signPow k = 1 := by
  exact hk.natAbs.neg_one_pow

lemma signPow_of_odd {k : ℤ} (hk : Odd k) : signPow k = -1 := by
  exact hk.natAbs.neg_one_pow

lemma signPow_eq_or (k : ℤ) : signPow k = 1 ∨ signPow k = -1 := by
  exact neg_one_pow_eq_or ℤ k.natAbs

lemma signPow_sq (k : ℤ) : signPow k * signPow k = 1 := by
  rcases signPow_eq_or k with h | h <;> rw [h] <;> norm_num

lemma signPow_succ (k : ℤ) : signPow (k + 1) = -signPow k := by
  rcases Int.even_or_odd k with hk | hk
  · rw [signPow_of_odd hk.add_one, signPow_of_even hk]
  · rw [signPow_of_even hk.add_one, signPow_of_odd hk]
    norm_num

lemma signPow_pred (k : ℤ) : signPow (k - 1) = -signPow k := by
  have h := signPow_succ (k - 1)
  rw [sub_add_cancel] at h
  rw [h]
  simp

@[simp] lemma signPow_zero : signPow 0 = 1 := by
  exact signPow_of_even ⟨0, by simp⟩

/-- The selected (even-face) spin `(-1)^(h(u)/2)`. -/
def evenSpin (h : ℤ × ℤ → ℤ) (u : ℤ × ℤ) : ℤ :=
  signPow (h u / 2)

/-- The opposite (odd-face) spin `(-1)^((h(v)-1)/2)`. -/
def oddSpin (h : ℤ × ℤ → ℤ) (v : ℤ × ℤ) : ℤ :=
  signPow ((h v - 1) / 2)

lemma evenSpin_eq_or (h : ℤ × ℤ → ℤ) (u : ℤ × ℤ) :
    evenSpin h u = 1 ∨ evenSpin h u = -1 := signPow_eq_or _

lemma oddSpin_eq_or (h : ℤ × ℤ → ℤ) (v : ℤ × ℤ) :
    oddSpin h v = 1 ∨ oddSpin h v = -1 := signPow_eq_or _

lemma even_height {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0) (hh : OneLipschitz h)
    {u : ℤ × ℤ} (hu : EvenFace u) : Even (h u) := by
  have hd := (height_modEq_two h0 hh u).dvd
  rcases hd with ⟨k, hk⟩
  rcases hu with ⟨r, hr⟩
  refine ⟨r - k, ?_⟩
  omega

lemma odd_height {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0) (hh : OneLipschitz h)
    {v : ℤ × ℤ} (hv : OddFace v) : Odd (h v) := by
  have hd := (height_modEq_two h0 hh v).dvd
  rcases hd with ⟨k, hk⟩
  rcases hv with ⟨r, hr⟩
  refine ⟨r - k, ?_⟩
  omega

lemma oddFace_of_even_adjacent {u v : ℤ × ℤ} (huv : Adjacent u v)
    (hu : EvenFace u) : OddFace v := by
  rw [EvenFace, Int.even_iff] at hu
  rw [OddFace, Int.odd_iff]
  rcases huv with h | h | h | h
  · subst v
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  · subst u
    simp only [Prod.fst_add, Prod.snd_add] at hu
    omega
  · subst v
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  · subst u
    simp only [Prod.fst_add, Prod.snd_add] at hu
    omega

lemma evenFace_of_odd_adjacent {u v : ℤ × ℤ} (huv : Adjacent u v)
    (hv : OddFace v) : EvenFace u := by
  by_contra hu
  have hu' : OddFace u := Int.not_even_iff_odd.mp hu
  rw [OddFace, Int.odd_iff] at hu' hv
  rw [EvenFace, Int.even_iff] at hu
  rcases huv with h | h | h | h
  · subst v
    simp only [Prod.fst_add, Prod.snd_add] at hv
    omega
  · subst u
    simp only [Prod.fst_add, Prod.snd_add] at hu hu'
    omega
  · subst v
    simp only [Prod.fst_add, Prod.snd_add] at hv
    omega
  · subst u
    simp only [Prod.fst_add, Prod.snd_add] at hu hu'
    omega

lemma evenFace_or_oddFace (x : ℤ × ℤ) : EvenFace x ∨ OddFace x := by
  exact Int.even_or_odd (x.1 + x.2)

lemma not_evenFace_of_oddFace {x : ℤ × ℤ} (hx : OddFace x) : ¬ EvenFace x := by
  rw [OddFace] at hx
  exact Int.not_even_iff_odd.mpr hx

lemma not_oddFace_of_evenFace {x : ℤ × ℤ} (hx : EvenFace x) : ¬ OddFace x := by
  rw [EvenFace] at hx
  exact Int.not_odd_iff_even.mpr hx

lemma height_step_pm {h : ℤ × ℤ → ℤ} (hh : OneLipschitz h)
    {x y : ℤ × ℤ} (hxy : Adjacent x y) :
    h y - h x = 1 ∨ h y - h x = -1 := by
  apply (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp
  rw [abs_sub_comm]
  exact hh x y hxy

/-- Equation `spin.height`: on an edge oriented from even to odd, the height
increment is the product of the two spins. -/
theorem spin_height {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0) (hh : OneLipschitz h)
    {u v : ℤ × ℤ} (huv : Adjacent u v) (hu : EvenFace u) :
    h v - h u = evenSpin h u * oddSpin h v := by
  have hv : OddFace v := oddFace_of_even_adjacent huv hu
  have hhu : Even (h u) := even_height h0 hh hu
  have hhv : Odd (h v) := odd_height h0 hh hv
  rcases height_step_pm hh huv with hstep | hstep
  · have hq : (h v - 1) / 2 = h u / 2 := by omega
    rw [evenSpin, oddSpin, hq, signPow_sq]
    exact hstep
  · have hq : (h v - 1) / 2 = h u / 2 - 1 := by omega
    rw [evenSpin, oddSpin, hq, signPow_pred]
    have hs := signPow_eq_or (h u / 2)
    rcases hs with hs | hs <;> rw [hs] <;> norm_num <;> exact hstep

/-- Diagonally adjacent faces of either checkerboard class. -/
def DiagonalAdjacent (x y : ℤ × ℤ) : Prop :=
  y = x + (1, 1) ∨ y = x - (1, 1) ∨
    y = x + (1, -1) ∨ y = x - (1, -1)

lemma diagonal_height_step {h : ℤ × ℤ → ℤ} (hh : OneLipschitz h)
    {u v : ℤ × ℤ} (huv : DiagonalAdjacent u v) :
    h v - h u = -2 ∨ h v - h u = 0 ∨ h v - h u = 2 := by
  have aux (z : ℤ × ℤ) (huz : Adjacent u z) (hzv : Adjacent z v) :
      h v - h u = -2 ∨ h v - h u = 0 ∨ h v - h u = 2 := by
    have h1 := height_step_pm hh huz
    have h2 := height_step_pm hh hzv
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  rcases huv with h | h | h | h
  · subst v
    apply aux (u + (1, 0))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl (by abel)))
  · subst v
    apply aux (u - (1, 0))
    · exact Or.inr (Or.inl (by abel))
    · exact Or.inr (Or.inr (Or.inr (by abel)))
  · subst v
    apply aux (u + (1, 0))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (by abel)))
  · subst v
    apply aux (u - (1, 0))
    · exact Or.inr (Or.inl (by abel))
    · exact Or.inr (Or.inr (Or.inl (by abel)))

lemma evenFace_of_diagonal {u v : ℤ × ℤ} (huv : DiagonalAdjacent u v)
    (hu : EvenFace u) : EvenFace v := by
  rw [EvenFace, Int.even_iff] at hu ⊢
  rcases huv with h | h | h | h <;> subst v <;>
    simp_all only [Prod.mk_add_mk, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add] <;> omega

lemma oddFace_of_diagonal {u v : ℤ × ℤ} (huv : DiagonalAdjacent u v)
    (hu : OddFace u) : OddFace v := by
  rw [OddFace, Int.odd_iff] at hu ⊢
  rcases huv with h | h | h | h <;> subst v <;>
    simp_all only [Prod.mk_add_mk, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add] <;> omega

/-- Equation `agreement.local.height`: equality of selected spins on a diagonal
edge is exactly equality of the two even-face heights. -/
theorem evenSpin_eq_iff_height_eq {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) {u v : ℤ × ℤ} (huv : DiagonalAdjacent u v)
    (hu : EvenFace u) :
    evenSpin h u = evenSpin h v ↔ h v = h u := by
  have hv : EvenFace v := evenFace_of_diagonal huv hu
  have hhu : Even (h u) := even_height h0 hh hu
  have hhv : Even (h v) := even_height h0 hh hv
  constructor
  · intro hs
    rcases diagonal_height_step hh huv with hd | hd | hd
    · have hq : h v / 2 = h u / 2 - 1 := by omega
      rw [evenSpin, evenSpin, hq, signPow_pred] at hs
      have hs0 := signPow_eq_or (h u / 2)
      rcases hs0 with hs0 | hs0 <;> rw [hs0] at hs <;> norm_num at hs
    · omega
    · have hq : h v / 2 = h u / 2 + 1 := by omega
      rw [evenSpin, evenSpin, hq, signPow_succ] at hs
      have hs0 := signPow_eq_or (h u / 2)
      rcases hs0 with hs0 | hs0 <;> rw [hs0] at hs <;> norm_num at hs
  · intro hvh
    rw [evenSpin, evenSpin, hvh]

end SquareIce
