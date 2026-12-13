import SquareIce.TorusLimit.RectangularTorus
import SquareIce.TorusLimit.Entropy.TorusEntropy

/-!
# Counting rectangular square-ice configurations

Squares with common boundary arrows can be placed in a rectangle. In each
remaining column or row, the arrows along that strip continue the adjacent
boundary arrows, and the perpendicular arrows point forwards.
-/

set_option autoImplicit false

open scoped BigOperators
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.Entropy

noncomputable section

/-- The outgoing horizontal arrows on the last column and vertical
arrows on the last row of the square. -/
private abbrev RectBoundaryArrows (b : ℕ) := (ZMod b → Arrow) × (ZMod b → Arrow)

private def rectBoundaryArrows {b : ℕ} (w : RectIceEnvironment b b) : RectBoundaryArrows b :=
  (fun y => w.1.arrow (-1, y) 0, fun x => w.1.arrow (x, -1) 1)

private abbrev RectBoundaryClass {b : ℕ} (s : RectBoundaryArrows b) :=
  {w : RectIceEnvironment b b // rectBoundaryArrows w = s}

private noncomputable instance rectBoundaryClassFintype {b : ℕ} [NeZero b]
    (s : RectBoundaryArrows b) : Fintype (RectBoundaryClass s) := by
  classical
  exact Subtype.fintype _

/-- We choose the largest class among at most `2^(2*b)` possibilities. -/
private theorem exists_rectBoundaryClass_card_le (b : ℕ) [NeZero b] :
    ∃ s : RectBoundaryArrows b, Fintype.card (RectIceEnvironment b b) ≤
      2 ^ (2 * b) * Fintype.card (RectBoundaryClass s) := by
  classical
  have hne : (Finset.univ : Finset (RectBoundaryArrows b)).Nonempty :=
    ⟨(fun _ => Arrow.forward, fun _ => Arrow.forward), Finset.mem_univ _⟩
  obtain ⟨s, -, hs⟩ := Finset.exists_max_image Finset.univ
    (fun t : RectBoundaryArrows b => Fintype.card (RectBoundaryClass t)) hne
  refine ⟨s, ?_⟩
  have hpartition : Fintype.card (RectIceEnvironment b b) =
      ∑ t : RectBoundaryArrows b, Fintype.card (RectBoundaryClass t) :=
    (Fintype.card_congr (Equiv.sigmaFiberEquiv rectBoundaryArrows).symm).trans Fintype.card_sigma
  have hcard : Fintype.card (RectBoundaryArrows b) = 2 ^ (2 * b) := by
    have hArrow : Fintype.card Arrow = 2 := by decide
    simp only [RectBoundaryArrows, Fintype.card_prod, Fintype.card_fun, ZMod.card, hArrow]
    rw [← pow_add]
    congr 1
    omega
  calc
    Fintype.card (RectIceEnvironment b b) =
        ∑ t : RectBoundaryArrows b, Fintype.card (RectBoundaryClass t) := hpartition
    _ ≤ ∑ _t : RectBoundaryArrows b, Fintype.card (RectBoundaryClass s) :=
      Finset.sum_le_sum (fun t _ => hs t (Finset.mem_univ t))
    _ = _ := by simp [hcard, Nat.mul_comm]

/-- Arrows along a row of squares and its remaining vertices. -/
private def rowArrow {N b : ℕ} (x : ZMod N)
    (arrows : Fin (N / b) → ZMod b → Arrow) (a : Arrow) : Arrow :=
  if h : x.val / b < N / b then arrows ⟨x.val / b, h⟩ (x.val : ZMod b) else a

private theorem rowArrow_eq_at_last {N b : ℕ} (x : ZMod N)
    (arrows : Fin (N / b) → ZMod b → Arrow) (a : Arrow)
    (hlast : ∀ j, arrows j (-1) = a) (hx : b ∣ x.val + 1) :
    rowArrow x arrows a = a := by
  have hc : (x.val : ZMod b) + 1 = 0 := by
    obtain ⟨k, hk⟩ := hx
    calc
      (x.val : ZMod b) + 1 = ((x.val + 1 : ℕ) : ZMod b) := by rw [Nat.cast_add, Nat.cast_one]
      _ = 0 := by rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hv : (x.val : ZMod b) = -1 := eq_neg_of_add_eq_zero_left hc
  simp [rowArrow, hv, hlast]

/-- The incoming arrow in a square is the incoming arrow of that square.
In the remaining vertices both arrows equal the common boundary arrow. -/
private theorem rowArrow_sub_one {N b : ℕ} [NeZero N] [NeZero b] (x : ZMod N)
    (arrows : Fin (N / b) → ZMod b → Arrow) (a : Arrow)
    (hlast : ∀ j, arrows j (-1) = a) :
    rowArrow (x - 1) arrows a =
      if h : x.val / b < N / b then arrows ⟨x.val / b, h⟩ ((x.val : ZMod b) - 1)
      else a := by
  have hb : 0 < b := NeZero.pos b
  by_cases hx : x = 0
  · subst x
    simp only [zero_sub, ZMod.val_zero, Nat.cast_zero]
    have hv : (-1 : ZMod N).val + 1 = N := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
      simp [ZMod.val_neg_one]
    have hout : rowArrow (-1 : ZMod N) arrows a = a := by
      by_cases h : (-1 : ZMod N).val / b < N / b
      · have hlt := (Nat.div_lt_iff_lt_mul hb).mp h
        have hle := Nat.div_mul_le_self N b
        have he : N / b * b = N := by omega
        exact rowArrow_eq_at_last _ _ _ hlast (by rw [hv, ← he]; exact dvd_mul_left _ _)
      · exact dif_neg h
    rw [hout]
    split <;> simp [hlast]
  · have hpos := ZMod.val_pos.mpr hx
    have hv : (x - 1).val + 1 = x.val := by
      have he : ((x.val - 1 : ℕ) : ZMod N) = x - 1 := by
        rw [Nat.cast_sub hpos, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [← he, ZMod.val_natCast_of_lt (by have := ZMod.val_lt x; omega)]
      omega
    by_cases hdiv : b ∣ x.val
    · have hc : (x.val : ZMod b) = 0 := by
        obtain ⟨k, hk⟩ := hdiv
        rw [hk, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      rw [rowArrow_eq_at_last _ _ _ hlast (by rwa [hv]), hc, zero_sub]
      split <;> simp [hlast]
    · have hq : x.val / b = (x - 1).val / b := by
        nth_rw 1 [← hv]
        exact Nat.succ_div_of_not_dvd (by rwa [hv])
      have hc : ((x - 1).val : ZMod b) = (x.val : ZMod b) - 1 := by
        apply eq_sub_of_add_eq
        simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : ℕ => (n : ZMod b)) hv
      simp only [rowArrow, ← hq, hc]

/-- Tile the rectangle by squares with the specified boundary arrows. -/
private def rectAssembly {M L b : ℕ} (s : RectBoundaryArrows b)
    (f : Fin (M / b) × Fin (L / b) → RectBoundaryClass s) : RectConfiguration M L :=
  ⟨fun x i =>
    if i = 0 then
      if hy : x.2.val / b < L / b then
        rowArrow x.1 (fun j u => (f (j, ⟨x.2.val / b, hy⟩)).1.1.arrow
          (u, (x.2.val : ZMod b)) 0) (s.1 (x.2.val : ZMod b))
      else .forward
    else if hx : x.1.val / b < M / b then
      rowArrow x.2 (fun j u => (f (⟨x.1.val / b, hx⟩, j)).1.1.arrow
        ((x.1.val : ZMod b), u) 1) (s.2 (x.1.val : ZMod b))
    else .forward⟩

private theorem rectAssembly_ice {M L b : ℕ} [NeZero M] [NeZero L] [NeZero b]
    (s : RectBoundaryArrows b) (f : Fin (M / b) × Fin (L / b) → RectBoundaryClass s) :
    RectIceConfiguration (rectAssembly s f) := by
  rintro ⟨x, y⟩
  have h0 (hy : y.val / b < L / b) :=
    rowArrow_sub_one x
      (fun j u => (f (j, ⟨y.val / b, hy⟩)).1.1.arrow (u, (y.val : ZMod b)) 0)
      (s.1 (y.val : ZMod b))
      (fun j => congrFun (congrArg Prod.fst (f (j, ⟨y.val / b, hy⟩)).2) _)
  have h1 (hx : x.val / b < M / b) :=
    rowArrow_sub_one y
      (fun j u => (f (⟨x.val / b, hx⟩, j)).1.1.arrow ((x.val : ZMod b), u) 1)
      (s.2 (x.val : ZMod b))
      (fun j => congrFun (congrArg Prod.snd (f (⟨x.val / b, hx⟩, j)).2) _)
  have haxis : (1 : Fin 2) ≠ 0 := by decide
  simp only [RectIceAt, Fin.sum_univ_two, rectStep, if_true, if_neg haxis,
    Prod.mk_sub_mk, sub_zero, rectAssembly]
  by_cases hx : x.val / b < M / b <;> by_cases hy : y.val / b < L / b
  · simp only [dif_pos hx, dif_pos hy]
    rw [h0 hy, h1 hx]
    simp only [rowArrow, dif_pos hx, dif_pos hy]
    simpa only [RectIceAt, Fin.sum_univ_two, rectStep, if_true, if_neg haxis,
      Prod.mk_sub_mk, sub_zero] using
      (f (⟨x.val / b, hx⟩, ⟨y.val / b, hy⟩)).1.2
        ((x.val : ZMod b), (y.val : ZMod b))
  · simp only [dif_pos hx, dif_neg hy]
    rw [h1 hx]
    simp [rowArrow, hy]
  · simp only [dif_neg hx, dif_pos hy]
    rw [h0 hy]
    simp [rowArrow, hx]
  · simp only [dif_neg hx, dif_neg hy, sub_self, add_zero]

private theorem rectAssembly_injective {M L b : ℕ} [NeZero M] [NeZero L] [NeZero b]
    (s : RectBoundaryArrows b) : Function.Injective (rectAssembly (M := M) (L := L) s) := by
  intro f g h
  funext v
  apply Subtype.ext
  apply Subtype.ext
  apply RectConfiguration.ext
  funext u i
  have hrep (N : ℕ) [NeZero N] (j : Fin (N / b)) (w : ZMod b) :
      let a : ZMod N := (j.val * b + w.val : ℕ)
      a.val / b = j.val ∧ (a.val : ZMod b) = w := by
    have hlt : j.val * b + w.val < N := by
      have hj := Nat.mul_le_mul_right b (Nat.succ_le_of_lt j.isLt)
      rw [Nat.succ_mul] at hj
      have hN := Nat.div_mul_le_self N b
      have hw := ZMod.val_lt w
      omega
    dsimp only
    rw [ZMod.val_natCast_of_lt hlt]
    refine ⟨?_, by simp⟩
    rw [show j.val * b + w.val = w.val + b * j.val by ac_rfl,
      Nat.add_mul_div_left _ _ (NeZero.pos b), Nat.div_eq_of_lt (ZMod.val_lt w), Nat.zero_add]
  let x : RectVertex M L :=
    ((v.1.val * b + u.1.val : ℕ), (v.2.val * b + u.2.val : ℕ))
  obtain ⟨hdx, hx⟩ : x.1.val / b = v.1.val ∧ (x.1.val : ZMod b) = u.1 := hrep M v.1 u.1
  obtain ⟨hdy, hy⟩ : x.2.val / b = v.2.val ∧ (x.2.val : ZMod b) = u.2 := hrep L v.2 u.2
  have he := congrArg (fun a : RectConfiguration M L => a.arrow x i) h
  have hz : (i = 0) ∨ i = 1 := by fin_cases i <;> simp
  rcases hz with rfl | rfl
  · simpa only [rectAssembly, if_true, rowArrow, hdx, hdy,
      dif_pos v.1.isLt, dif_pos v.2.isLt, hx, hy, Fin.eta, Prod.eta] using he
  · simpa only [rectAssembly, if_neg (by decide : (1 : Fin 2) ≠ 0), rowArrow,
      hdx, hdy, dif_pos v.1.isLt, dif_pos v.2.isLt, hx, hy,
      Fin.eta, Prod.eta] using he

private theorem card_rect_ge_of_assembly {M L b : ℕ}
    [NeZero M] [NeZero L] [NeZero b] (s : RectBoundaryArrows b) :
    Fintype.card (RectBoundaryClass s) ^ ((M / b) * (L / b)) ≤
      Fintype.card (RectIceEnvironment M L) := by
  classical
  let f : (Fin (M / b) × Fin (L / b) → RectBoundaryClass s) → RectIceEnvironment M L :=
    fun a => ⟨rectAssembly s a, rectAssembly_ice s a⟩
  have hf : Function.Injective f := by
    intro a c h
    apply rectAssembly_injective s
    exact congrArg Subtype.val h
  simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

/-- We take logarithms of the largest-class counting bound. -/
theorem rect_log_count_lower {M L b : ℕ}
    [NeZero M] [NeZero L] [NeZero b] :
    (((M / b) * (L / b) : ℕ) : ℝ) *
      (Real.log (Fintype.card (RectIceEnvironment b b)) - 2 * (b : ℝ) * Real.log 2) ≤
        Real.log (Fintype.card (RectIceEnvironment M L)) := by
  obtain ⟨s, hs⟩ := exists_rectBoundaryClass_card_le b
  have hn : 0 < Fintype.card (RectIceEnvironment b b) := Fintype.card_pos
  have hpos : 0 < Fintype.card (RectBoundaryClass s) := by
    by_contra! h
    have hzero : Fintype.card (RectBoundaryClass s) = 0 := by omega
    rw [hzero, mul_zero] at hs
    omega
  have h₁ := Real.log_le_log (by exact_mod_cast hn : 0 < (Fintype.card (RectIceEnvironment b b) : ℝ))
    (show (Fintype.card (RectIceEnvironment b b) : ℝ) ≤
      (2 : ℝ) ^ (2 * b) * (Fintype.card (RectBoundaryClass s) : ℝ) by exact_mod_cast hs)
  rw [Real.log_mul (by positivity) (by exact_mod_cast hpos.ne'), Real.log_pow] at h₁
  push_cast at h₁
  have h₂ := Real.log_le_log (by positivity : 0 < (Fintype.card (RectBoundaryClass s) : ℝ) ^ ((M / b) * (L / b)))
    (show (Fintype.card (RectBoundaryClass s) : ℝ) ^ ((M / b) * (L / b)) ≤
      (Fintype.card (RectIceEnvironment M L) : ℝ) by
        exact_mod_cast card_rect_ge_of_assembly (M := M) (L := L) s)
  rw [Real.log_pow] at h₂
  exact (mul_le_mul_of_nonneg_left (by linarith only [h₁]) (by positivity)).trans h₂


end
end SquareIce.TorusLimit.Entropy
