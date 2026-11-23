import SquareIce.Height
import Mathlib

/-!
# Heights and proper three-colorings of the square lattice

This is an independent formalization of the elementary height/coloring
correspondence used in the square-ice paper.  It does not import or depend on
any declaration from `openai/math`.
-/

namespace SquareIce

/-- The prefix sum of the values of `a` on the first `n` nonnegative integers. -/
def natLineSum (a : ℤ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => natLineSum a n + a n

@[simp] theorem natLineSum_zero (a : ℤ → ℤ) : natLineSum a 0 = 0 := rfl

@[simp] theorem natLineSum_succ (a : ℤ → ℤ) (n : ℕ) :
    natLineSum a (n + 1) = natLineSum a n + a n := rfl

/-- The integer primitive of `a`, normalized by `primitive a 0 = 0`.
The value of `a x` is the increment from `x` to `x + 1`. -/
def primitive (a : ℤ → ℤ) : ℤ → ℤ
  | Int.ofNat n => natLineSum a n
  | Int.negSucc n => -(natLineSum (fun m : ℤ ↦ a (-m - 1)) (n + 1))

@[simp] theorem primitive_zero (a : ℤ → ℤ) : primitive a 0 = 0 := rfl

@[simp] theorem primitive_succ (a : ℤ → ℤ) (x : ℤ) :
    primitive a (x + 1) - primitive a x = a x := by
  cases x with
  | ofNat n =>
      rw [show Int.ofNat n + 1 = Int.ofNat (n + 1) by rfl]
      simp [primitive]
  | negSucc n =>
      cases n with
      | zero =>
          rw [show Int.negSucc 0 + 1 = Int.ofNat 0 by rfl]
          simp [primitive]
      | succ n =>
          rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by
            rw [Int.negSucc_eq, Int.negSucc_eq]
            push_cast
            ring_nf]
          simp only [primitive, natLineSum_succ, Int.negSucc_eq]
          push_cast
          ring_nf

/-- One of the four nearest-neighbor moves. -/
def east (v : ℤ × ℤ) : ℤ × ℤ := (v.1 + 1, v.2)

/-- One of the four nearest-neighbor moves. -/
def north (v : ℤ × ℤ) : ℤ × ℤ := (v.1, v.2 + 1)

/-- A height has unit absolute increment across every east and north edge. -/
def IsHeight (h : ℤ × ℤ → ℤ) : Prop :=
  ∀ v, |h (east v) - h v| = 1 ∧ |h (north v) - h v| = 1

/-- A proper coloring, stated on east and north edges. -/
def IsProperColoring (c : ℤ × ℤ → ZMod 3) : Prop :=
  ∀ v, c (east v) ≠ c v ∧ c (north v) ≠ c v

/-- Undirected nearest-neighbor adjacency in the square lattice. -/
def ColoringAdjacent (v w : ℤ × ℤ) : Prop :=
  w = east v ∨ east w = v ∨ w = north v ∨ north w = v

theorem isHeight_iff_adjacent (h : ℤ × ℤ → ℤ) :
    IsHeight h ↔ ∀ v w, ColoringAdjacent v w → |h v - h w| = 1 := by
  constructor
  · intro hh v w hvw
    rcases hvw with h | h | h | h
    · subst w
      simpa only [abs_sub_comm] using (hh v).1
    · subst v
      exact (hh w).1
    · subst w
      simpa only [abs_sub_comm] using (hh v).2
    · subst v
      exact (hh w).2
  · intro hh v
    exact ⟨by simpa only [abs_sub_comm] using hh (east v) v (Or.inr (Or.inl rfl)),
      by simpa only [abs_sub_comm] using hh (north v) v (Or.inr (Or.inr (Or.inr rfl)))⟩


/-- The coloring module's coordinate representation coincides with the shared
ice-environment nearest-neighbor relation. -/
theorem coloringAdjacent_iff_adjacent (v w : ℤ × ℤ) :
    ColoringAdjacent v w ↔ Adjacent v w := by
  rcases v with ⟨vx, vy⟩
  rcases w with ⟨wx, wy⟩
  simp only [ColoringAdjacent, Adjacent, east, north, Prod.ext_iff, Prod.mk_add_mk]
  constructor <;> intro h <;> rcases h with h | h | h | h <;> omega

/-- The two established height predicates describe the same unit-step field. -/
theorem isHeight_iff_oneLipschitz (h : ℤ × ℤ → ℤ) :
    IsHeight h ↔ OneLipschitz h := by
  rw [isHeight_iff_adjacent]
  constructor
  · intro hh v w hv
    exact hh v w ((coloringAdjacent_iff_adjacent v w).mpr hv)
  · intro hh v w hv
    exact hh v w ((coloringAdjacent_iff_adjacent v w).mp hv)

theorem isProperColoring_iff_adjacent (c : ℤ × ℤ → ZMod 3) :
    IsProperColoring c ↔ ∀ v w, ColoringAdjacent v w → c v ≠ c w := by
  constructor
  · intro hc v w hvw
    rcases hvw with h | h | h | h
    · subst w
      exact (hc v).1.symm
    · subst v
      exact (hc w).1
    · subst w
      exact (hc v).2.symm
    · subst v
      exact (hc w).2
  · intro hc v
    exact ⟨hc _ _ (Or.inr (Or.inl rfl)), hc _ _ (Or.inr (Or.inr (Or.inr rfl)))⟩

/-- The unique representative in `{-1, 1}` of a nonzero difference of colors. -/
def colorIncrement (a b : ZMod 3) : ℤ :=
  if b = a + 1 then 1 else -1

theorem colorIncrement_abs (a b : ZMod 3) : |colorIncrement a b| = 1 := by
  revert a b
  decide

theorem colorIncrement_cast : ∀ (a b : ZMod 3), a ≠ b →
    ((colorIncrement a b : ℤ) : ZMod 3) = b - a := by decide

/-- The finite calculation which says that color increments close around a
square.  No topological or graph-theoretic input is needed. -/
theorem colorIncrement_plaquette : ∀ (a b d e : ZMod 3),
    b ≠ a → d ≠ e → e ≠ a → d ≠ b →
      colorIncrement a b + colorIncrement b d =
        colorIncrement a e + colorIncrement e d := by decide

/-- Horizontal color increment. -/
def eastStep (c : ℤ × ℤ → ZMod 3) (v : ℤ × ℤ) : ℤ :=
  colorIncrement (c v) (c (east v))

/-- Vertical color increment. -/
def northStep (c : ℤ × ℤ → ZMod 3) (v : ℤ × ℤ) : ℤ :=
  colorIncrement (c v) (c (north v))

theorem plaquette (c : ℤ × ℤ → ZMod 3) (hc : IsProperColoring c) (v : ℤ × ℤ) :
    eastStep c v + northStep c (east v) =
      northStep c v + eastStep c (north v) := by
  exact colorIncrement_plaquette _ _ _ _ (hc v).1 (hc (north v)).1
    (hc v).2 (hc (east v)).2

/-- The lift obtained by integrating first along the horizontal axis and then
along the vertical line over the resulting point. -/
def lift (c : ℤ × ℤ → ZMod 3) (h₀ : ℤ) (v : ℤ × ℤ) : ℤ :=
  h₀ + primitive (fun x ↦ eastStep c (x, 0)) v.1 +
    primitive (fun y ↦ northStep c (v.1, y)) v.2

@[simp] theorem lift_origin (c : ℤ × ℤ → ZMod 3) (h₀ : ℤ) :
    lift c h₀ (0, 0) = h₀ := by simp [lift]

theorem lift_north_coord (c : ℤ × ℤ → ZMod 3) (h₀ x y : ℤ) :
    lift c h₀ (x, y + 1) - lift c h₀ (x, y) = northStep c (x, y) := by
  have h := primitive_succ (fun y ↦ northStep c (x, y)) y
  simp only [lift]
  linear_combination h

/-- The plaquette identity is precisely what makes the two-axis integration
independent of the order in which the axes are traversed. -/
theorem lift_east_coord (c : ℤ × ℤ → ZMod 3) (hc : IsProperColoring c)
    (h₀ x y : ℤ) :
    lift c h₀ (x + 1, y) - lift c h₀ (x, y) = eastStep c (x, y) := by
  induction y using Int.induction_on with
  | zero =>
      have h := primitive_succ (fun x ↦ eastStep c (x, 0)) x
      simp [lift] at h ⊢
  | succ y ih =>
      have h₁ := lift_north_coord c h₀ (x + 1) (y : ℤ)
      have h₂ := lift_north_coord c h₀ x (y : ℤ)
      have hp := plaquette c hc (x, (y : ℤ))
      simp only [east, north] at hp
      linear_combination ih + h₁ - h₂ + hp
  | pred y ih =>
      let z : ℤ := -(y : ℤ) - 1
      have hz : z + 1 = -(y : ℤ) := by dsimp [z]; ring
      have h₁ := lift_north_coord c h₀ (x + 1) z
      have h₂ := lift_north_coord c h₀ x z
      have hp := plaquette c hc (x, z)
      simp only [east, north] at hp
      rw [← hz] at ih
      change lift c h₀ (x + 1, z) - lift c h₀ (x, z) = eastStep c (x, z)
      linear_combination ih - h₁ + h₂ - hp

theorem lift_east (c : ℤ × ℤ → ZMod 3) (hc : IsProperColoring c)
    (h₀ : ℤ) (v : ℤ × ℤ) :
    lift c h₀ (east v) - lift c h₀ v = eastStep c v := by
  rcases v with ⟨x, y⟩
  exact lift_east_coord c hc h₀ x y

theorem lift_north (c : ℤ × ℤ → ZMod 3) (h₀ : ℤ) (v : ℤ × ℤ) :
    lift c h₀ (north v) - lift c h₀ v = northStep c v := by
  rcases v with ⟨x, y⟩
  exact lift_north_coord c h₀ x y

/-- The constructed lift is a height in the exact unit-increment sense used
in the paper. -/
theorem lift_isHeight (c : ℤ × ℤ → ZMod 3) (hc : IsProperColoring c) (h₀ : ℤ) :
    IsHeight (lift c h₀) := by
  intro v
  constructor
  · rw [lift_east c hc]
    exact colorIncrement_abs _ _
  · rw [lift_north]
    exact colorIncrement_abs _ _

theorem lift_east_cast (c : ℤ × ℤ → ZMod 3) (hc : IsProperColoring c)
    (h₀ : ℤ) (v : ℤ × ℤ) :
    ((lift c h₀ (east v) : ℤ) : ZMod 3) - ((lift c h₀ v : ℤ) : ZMod 3) =
      c (east v) - c v := by
  have h := congrArg (fun z : ℤ ↦ (z : ZMod 3)) (lift_east c hc h₀ v)
  simp only [Int.cast_sub, eastStep] at h
  rw [colorIncrement_cast _ _ (hc v).1.symm] at h
  exact h

theorem lift_north_cast (c : ℤ × ℤ → ZMod 3) (hc : IsProperColoring c)
    (h₀ : ℤ) (v : ℤ × ℤ) :
    ((lift c h₀ (north v) : ℤ) : ZMod 3) - ((lift c h₀ v : ℤ) : ZMod 3) =
      c (north v) - c v := by
  have h := congrArg (fun z : ℤ ↦ (z : ZMod 3)) (lift_north c h₀ v)
  simp only [Int.cast_sub, northStep] at h
  rw [colorIncrement_cast _ _ (hc v).2.symm] at h
  exact h

/-- Induction on all integers using a predecessor step at an arbitrary point. -/
theorem induction_int_bidirectional (P : ℤ → Prop) (h₀ : P 0)
    (up : ∀ x, P x → P (x + 1)) (down : ∀ x, P x → P (x - 1)) (x : ℤ) : P x := by
  induction x using Int.induction_on with
  | zero => exact h₀
  | succ y ih => exact up _ ih
  | pred y ih => exact down _ ih

/-- Reduction modulo three exactly recovers the coloring used to build the
lift. -/
theorem lift_color (c : ℤ × ℤ → ZMod 3) (hc : IsProperColoring c) (h₀ : ℤ)
    (hanchor : ((h₀ : ℤ) : ZMod 3) = c (0, 0)) (v : ℤ × ℤ) :
    ((lift c h₀ v : ℤ) : ZMod 3) = c v := by
  have axis : ∀ x : ℤ, ((lift c h₀ (x, 0) : ℤ) : ZMod 3) = c (x, 0) := by
    apply induction_int_bidirectional
    · simpa using hanchor
    · intro x ih
      have h := lift_east_cast c hc h₀ (x, 0)
      simp only [east] at h
      rw [ih] at h
      linear_combination h
    · intro x ih
      have h := lift_east_cast c hc h₀ (x - 1, 0)
      simp only [east, sub_add_cancel] at h
      rw [ih] at h
      linear_combination -h
  rcases v with ⟨x, y⟩
  refine induction_int_bidirectional
    (fun y : ℤ ↦ ((lift c h₀ (x, y) : ℤ) : ZMod 3) = c (x, y)) (axis x) ?_ ?_ y
  · intro y ih
    have h := lift_north_cast c hc h₀ (x, y)
    simp only [north] at h
    rw [ih] at h
    linear_combination h
  · intro y ih
    have h := lift_north_cast c hc h₀ (x, y - 1)
    simp only [north, sub_add_cancel] at h
    rw [ih] at h
    linear_combination -h

theorem abs_one_cases {a : ℤ} (h : |a| = 1) : a = 1 ∨ a = -1 := by
  simpa using (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h

theorem eq_of_abs_one_of_cast_eq {a b : ℤ} (ha : |a| = 1) (hb : |b| = 1)
    (h : (a : ZMod 3) = (b : ZMod 3)) : a = b := by
  rcases abs_one_cases ha with rfl | rfl <;>
    rcases abs_one_cases hb with rfl | rfl
  · rfl
  · exfalso
    revert h
    decide
  · exfalso
    revert h
    decide
  · rfl

theorem cast_ne_zero_of_abs_one {a : ℤ} (ha : |a| = 1) : (a : ZMod 3) ≠ 0 := by
  rcases abs_one_cases ha with rfl | rfl <;> decide

/-- A height reduced modulo three is a proper coloring. -/
theorem height_isProperColoring (h : ℤ × ℤ → ℤ) (hh : IsHeight h) :
    IsProperColoring (fun v ↦ ((h v : ℤ) : ZMod 3)) := by
  intro v
  constructor
  · intro heq
    apply cast_ne_zero_of_abs_one (hh v).1
    simp only [Int.cast_sub, heq, sub_self]
  · intro heq
    apply cast_ne_zero_of_abs_one (hh v).2
    simp only [Int.cast_sub, heq, sub_self]

/-- Two heights with the same reduction modulo three and the same base value
are identical. -/
theorem height_ext_of_mod_three {h₁ h₂ : ℤ × ℤ → ℤ}
    (hh₁ : IsHeight h₁) (hh₂ : IsHeight h₂)
    (hcolor : ∀ v, ((h₁ v : ℤ) : ZMod 3) = ((h₂ v : ℤ) : ZMod 3))
    (horigin : h₁ (0, 0) = h₂ (0, 0)) : h₁ = h₂ := by
  have heast : ∀ v, h₁ (east v) - h₁ v = h₂ (east v) - h₂ v := by
    intro v
    apply eq_of_abs_one_of_cast_eq (hh₁ v).1 (hh₂ v).1
    simp only [Int.cast_sub, hcolor]
  have hnorth : ∀ v, h₁ (north v) - h₁ v = h₂ (north v) - h₂ v := by
    intro v
    apply eq_of_abs_one_of_cast_eq (hh₁ v).2 (hh₂ v).2
    simp only [Int.cast_sub, hcolor]
  have axis : ∀ x : ℤ, h₁ (x, 0) = h₂ (x, 0) := by
    apply induction_int_bidirectional
    · exact horigin
    · intro x ih
      have h := heast (x, 0)
      simp only [east] at h
      rw [ih] at h
      linarith
    · intro x ih
      have h := heast (x - 1, 0)
      simp only [east, sub_add_cancel] at h
      rw [ih] at h
      linarith
  funext v
  rcases v with ⟨x, y⟩
  refine induction_int_bidirectional (fun y : ℤ ↦ h₁ (x, y) = h₂ (x, y))
    (axis x) ?_ ?_ y
  · intro y ih
    have h := hnorth (x, y)
    simp only [north] at h
    rw [ih] at h
    linarith
  · intro y ih
    have h := hnorth (x, y - 1)
    simp only [north, sub_add_cancel] at h
    rw [ih] at h
    linarith

/-- Anchored proper three-colorings and heights are in exact bijection. -/
theorem existsUnique_height_of_properColoring (c : ℤ × ℤ → ZMod 3)
    (hc : IsProperColoring c) (h₀ : ℤ)
    (hanchor : ((h₀ : ℤ) : ZMod 3) = c (0, 0)) :
    ∃! h : ℤ × ℤ → ℤ, IsHeight h ∧ h (0, 0) = h₀ ∧
      ∀ v, ((h v : ℤ) : ZMod 3) = c v := by
  refine ⟨lift c h₀, ⟨lift_isHeight c hc h₀, lift_origin c h₀,
    lift_color c hc h₀ hanchor⟩, ?_⟩
  intro h hh
  exact height_ext_of_mod_three hh.1 (lift_isHeight c hc h₀)
    (fun v ↦ (hh.2.2 v).trans (lift_color c hc h₀ hanchor v).symm)
    (hh.2.1.trans (lift_origin c h₀).symm)

/-- The zero-based normalization stated in the square-ice paper. -/
theorem existsUnique_zero_height_of_properColoring (c : ℤ × ℤ → ZMod 3)
    (hc : IsProperColoring c) (hc₀ : c (0, 0) = 0) :
    ∃! h : ℤ × ℤ → ℤ, IsHeight h ∧ h (0, 0) = 0 ∧
      ∀ v, ((h v : ℤ) : ZMod 3) = c v := by
  exact existsUnique_height_of_properColoring c hc 0 (by simpa using hc₀.symm)


/-- The normalized height of an actual ice environment induces a proper
coloring, using the common height-layer bridge. -/
theorem environment_normalizedHeight_isProperColoring (ω : Environment) :
    IsProperColoring (fun v => (normalizedHeight ω v : ZMod 3)) :=
  height_isProperColoring _
    ((isHeight_iff_oneLipschitz _).mpr (normalizedHeight_oneLipschitz ω))

end SquareIce
