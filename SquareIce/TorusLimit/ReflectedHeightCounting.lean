import SquareIce.TorusLimit.ReflectedHeightBoxes
import SquareIce.TorusLimit.TorusHeightFKG

/-!
# Counting zero-winding torus configurations using fixed boundary heights

A finite family of box heights with a common boundary can be chosen
independently in each box of an even array. The glued height is extended to
the desired even side length. We recover every choice from the resulting
zero-winding torus configuration.
-/

open SquareIce.Environment.Torus

namespace SquareIce.TorusLimit

/-- For `2*q` boxes of side `m` along each axis we have one independent choice
per box, including when extending the torus side length by `2*k`. The family
`B` has a common boundary and is determined by its interior height values. -/
theorem card_pow_le_zeroWindingEnvironment_of_common_boundary
    {B : Type*} [Fintype B] (m q k : ℕ) (hm : 0 < m) (hq : 0 < q)
    [NeZero (2 * q * m + 2 * k)] (height : B → ℤ → ℤ → ℤ)
    (horizontal : ∀ v a b, 0 ≤ a → a < (m : ℤ) → 0 ≤ b → b ≤ (m : ℤ) →
      |height v (a + 1) b - height v a b| = 1)
    (vertical : ∀ v a b, 0 ≤ a → a ≤ (m : ℤ) → 0 ≤ b → b < (m : ℤ) →
      |height v a (b + 1) - height v a b| = 1)
    (boundary : ∀ v w a b, 0 ≤ a → a ≤ (m : ℤ) → 0 ≤ b → b ≤ (m : ℤ) →
      a = 0 ∨ a = (m : ℤ) ∨ b = 0 ∨ b = (m : ℤ) → height v a b = height w a b)
    (origin : ∀ v, height v 0 0 = 0)
    (determined : ∀ v w, (∀ a b, 0 < a → a < (m : ℤ) → 0 < b → b < (m : ℤ) →
      height v a b = height w a b) → v = w) :
    Fintype.card B ^ ((2 * q) ^ 2) ≤
      Fintype.card (ZeroWindingEnvironment (2 * q * m + 2 * k)) := by
  classical
  let : NeZero (2 * q) := ⟨by omega⟩
  have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  have hperiod : 1 < 2 * (q : ℤ) * m := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * (q : ℤ) - 2 by omega)
      (show 0 ≤ (m : ℤ) - 1 by omega)]
  have hk' : 0 ≤ (k : ℤ) := by positivity
  let boxes (choose : Vertex (2 * q) → B) (i j a b : ℤ) :=
    height (choose ((i : ZMod (2 * q)), (j : ZMod (2 * q)))) a b
  let glued (choose : Vertex (2 * q) → B) := reflectedBoxHeight (m : ℤ) (boxes choose)
  have hlip (choose : Vertex (2 * q) → B) : OneLipschitz (glued choose) := by
    apply reflectedBoxHeight_oneLipschitz hm'
    · intro i j a b
      exact horizontal _ a b
    · intro i j a b
      exact vertical _ a b
    · intro i j a b
      exact boundary _ _ _ _
  have cast_period : ((2 * (q : ℤ) : ℤ) : ZMod (2 * q)) = 0 := by
    rw [← show ((2 * q : ℕ) : ℤ) = 2 * (q : ℤ) by push_cast; rfl, Int.cast_natCast]
    exact ZMod.natCast_self (2 * q)
  have hhorizontal (choose : Vertex (2 * q) → B) (x y : ℤ) :
      glued choose (x + 2 * (q : ℤ) * m, y) = glued choose (x, y) := by
    apply reflectedBoxHeight_horizontal_period hm'
    intro i j a b
    simp only [boxes, Int.cast_add, cast_period, add_zero]
  have hvertical (choose : Vertex (2 * q) → B) (x y : ℤ) :
      glued choose (x, y + 2 * (q : ℤ) * m) = glued choose (x, y) := by
    apply reflectedBoxHeight_vertical_period hm'
    intro i j a b
    simp only [boxes, Int.cast_add, cast_period, add_zero]
  let extended (choose : Vertex (2 * q) → B) :=
    paddedPeriodicHeight (2 * (q : ℤ) * m) k (glued choose)
  let torus (choose : Vertex (2 * q) → B) : TorusHeight (2 * q * m + 2 * k) := by
    refine ⟨⟨extended choose, ?_, ?_⟩, ?_⟩
    · change extended choose (0, 0) = 0
      change paddedPeriodicHeight _ _ _ (0, 0) = 0
      rw [paddedPeriodicHeight_eq_on_square hk' _ le_rfl (by omega) le_rfl (by omega)]
      simp [glued, reflectedBoxHeight, reflectedIndex, boxes, origin]
    · exact paddedPeriodicHeight_oneLipschitz hperiod hk' _ (hlip choose)
        (hhorizontal choose) (hvertical choose)
    · rintro ⟨x, y⟩
      constructor
      · simpa only [extended, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat] using paddedPeriodicHeight_horizontal_period
            (2 * (q : ℤ) * m) k (glued choose) x y
      · simpa only [extended, Prod.mk_add_mk, add_zero, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat] using paddedPeriodicHeight_vertical_period
            (2 * (q : ℤ) * m) k (glued choose) x y
  have evaluate (choose : Vertex (2 * q) → B) (u v : ZMod (2 * q)) {a b : ℤ}
      (ha₀ : 0 < a) (ha₁ : a < (m : ℤ)) (hb₀ : 0 < b) (hb₁ : b < (m : ℤ)) :
      (torus choose).1.1
          (reflectedBoxPosition m u.val a, reflectedBoxPosition m v.val b) =
        height (choose (u, v)) a b := by
    have bounds (w : ZMod (2 * q)) {c : ℤ} (hc₀ : 0 < c) (hc₁ : c < (m : ℤ)) :
        0 ≤ reflectedBoxPosition m w.val c ∧
          reflectedBoxPosition m w.val c < 2 * (q : ℤ) * m := by
      obtain ⟨hl, hu⟩ := reflectedBoxPosition_bounds (w.val : ℤ) hc₀ hc₁
      have hidx : (w.val : ℤ) + 1 ≤ 2 * (q : ℤ) := by
        have hw := ZMod.val_lt w
        exact_mod_cast (show w.val + 1 ≤ 2 * q by omega)
      exact ⟨le_trans (by positivity) hl.le,
        hu.trans_le (mul_le_mul_of_nonneg_right hidx hm'.le)⟩
    obtain ⟨hx₀, hx₁⟩ := bounds u ha₀ ha₁
    obtain ⟨hy₀, hy₁⟩ := bounds v hb₀ hb₁
    change paddedPeriodicHeight (2 * (q : ℤ) * m) k (glued choose)
      (reflectedBoxPosition m u.val a, reflectedBoxPosition m v.val b) = _
    rw [paddedPeriodicHeight_eq_on_square hk' _ hx₀ hx₁ hy₀ hy₁]
    change reflectedBoxHeight (m : ℤ) (boxes choose)
      (reflectedBoxPosition m u.val a, reflectedBoxPosition m v.val b) = _
    rw [reflectedBoxHeight_at_interior hm' (boxes choose) (u.val : ℤ) (v.val : ℤ)
      ha₀ ha₁ hb₀ hb₁]
    simp only [boxes, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hinjective : Function.Injective torus := by
    intro choose other he
    funext z
    rcases z with ⟨u, v⟩
    apply determined
    intro a b ha₀ ha₁ hb₀ hb₁
    rw [← evaluate choose u v ha₀ ha₁ hb₀ hb₁, he, evaluate other u v ha₀ ha₁ hb₀ hb₁]
  have hcard := Fintype.card_le_of_injective torus hinjective
  rw [Fintype.card_fun, Fintype.card_prod, ZMod.card,
    ← Fintype.card_congr (zeroWindingHeightEquiv (2 * q * m + 2 * k))] at hcard
  simpa only [pow_two] using hcard

end SquareIce.TorusLimit
