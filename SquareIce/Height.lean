import Mathlib
import SquareIce.DiscretePrimitive

/-!
# Discrete primitives on the square lattice

This file supplies the algebraic part of the square-ice height correspondence.
No probability or external six-vertex result is assumed.
-/

namespace SquareIce

/-- Two integer pairs are joined by a nearest-neighbor face edge. -/
def Adjacent (x y : ℤ × ℤ) : Prop :=
  y = x + (1, 0) ∨ x = y + (1, 0) ∨ y = x + (0, 1) ∨ x = y + (0, 1)

/-- Exact unit jumps along all nearest-neighbor face edges (equation
 `graph.hom` in the paper). -/
def OneLipschitz (h : ℤ × ℤ → ℤ) : Prop :=
  ∀ x y, Adjacent x y → |h x - h y| = 1

private theorem pm1_of_abs_eq_one {a : ℤ} (ha : |a| = 1) : a = 1 ∨ a = -1 :=
  (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp ha

/-- An arrow configuration with the paper's sign convention and ice rule. -/
@[ext] structure Environment where
  omega1 : ℤ × ℤ → ℤ
  omega2 : ℤ × ℤ → ℤ
  omega1_pm : ∀ x, omega1 x = 1 ∨ omega1 x = -1
  omega2_pm : ∀ x, omega2 x = 1 ∨ omega2 x = -1
  ice : ∀ x, omega1 x - omega1 (x - (1, 0)) +
    (omega2 x - omega2 (x - (0, 1))) = 0

/-- Translation of environments, `(τ_z ω)_i(x) = ω_i(x+z)`. -/
def translate (z : ℤ × ℤ) (ω : Environment) : Environment where
  omega1 x := ω.omega1 (x + z)
  omega2 x := ω.omega2 (x + z)
  omega1_pm x := ω.omega1_pm (x + z)
  omega2_pm x := ω.omega2_pm (x + z)
  ice x := by
    simpa only [add_sub_right_comm] using ω.ice (x + z)

/-- The two displayed equalities in equation (2.3), without a choice of
 additive normalization. -/
def HeightRep (ω : Environment) (h : ℤ × ℤ → ℤ) : Prop :=
  ∀ x, ω.omega1 x = h x - h (x - (0, 1)) ∧
    ω.omega2 x = h (x - (1, 0)) - h x

/-- The arrows determined by a one-Lipschitz height. -/
def arrowOfHeight (h : ℤ × ℤ → ℤ) (hh : OneLipschitz h) : Environment where
  omega1 x := h x - h (x - (0, 1))
  omega2 x := h (x - (1, 0)) - h x
  omega1_pm x := by
    apply pm1_of_abs_eq_one
    have ha : Adjacent (x - (0, 1)) x := by
      exact Or.inr (Or.inr (Or.inl (by abel)))
    rw [abs_sub_comm]
    exact hh _ _ ha
  omega2_pm x := by
    apply pm1_of_abs_eq_one
    apply hh
    exact Or.inl (by abel)
  ice x := by
    have hp : x - (1, 0) - (0, 1) = x - (0, 1) - (1, 0) := by abel
    rw [hp]
    ring

@[simp] theorem arrowOfHeight_rep (h : ℤ × ℤ → ℤ) (hh : OneLipschitz h) :
    HeightRep (arrowOfHeight h hh) h := by
  intro x
  exact ⟨rfl, rfl⟩

/-- The discrete one-form whose primitive is the square-ice height. -/
def horizontalForm (ω : Environment) (x : ℤ × ℤ) : ℤ := -ω.omega2 (x + (1, 0))
def verticalForm (ω : Environment) (x : ℤ × ℤ) : ℤ := ω.omega1 (x + (0, 1))

/-- The ice rule is precisely the zero-curl condition for the height gradient. -/
theorem closed_of_ice (ω : Environment) : Closed (horizontalForm ω) (verticalForm ω) := by
  intro x
  have hi := ω.ice (x + (1, 0) + (0, 1))
  have h1 : x + (1, 0) + (0, 1) - (1, 0) = x + (0, 1) := by abel
  have h2 : x + (1, 0) + (0, 1) - (0, 1) = x + (1, 0) := by abel
  rw [h1, h2] at hi
  change -ω.omega2 (x + (0, 1) + (1, 0)) - -ω.omega2 (x + (1, 0)) =
    ω.omega1 (x + (1, 0) + (0, 1)) - ω.omega1 (x + (0, 1))
  have h3 : x + (0, 1) + (1, 0) = x + (1, 0) + (0, 1) := by abel
  rw [h3]
  linarith

/-- The canonical height, normalized by `h(0)=0`. -/
def normalizedHeight (ω : Environment) : ℤ × ℤ → ℤ :=
  potential (horizontalForm ω) (verticalForm ω)

@[simp] theorem normalizedHeight_zero (ω : Environment) : normalizedHeight ω 0 = 0 := by
  exact potential_zero _ _

 theorem normalizedHeight_rep (ω : Environment) : HeightRep ω (normalizedHeight ω) := by
  intro x
  constructor
  · have h := potential_e2 (horizontalForm ω) (verticalForm ω) (closed_of_ice ω)
      (x - (0, 1))
    have hp : x - (0, 1) + (0, 1) = x := sub_add_cancel x (0, 1)
    rw [hp] at h
    change ω.omega1 x = normalizedHeight ω x - normalizedHeight ω (x - (0, 1))
    change potential (horizontalForm ω) (verticalForm ω) x -
      potential (horizontalForm ω) (verticalForm ω) (x - (0, 1)) =
        ω.omega1 (x - (0, 1) + (0, 1)) at h
    rw [hp] at h
    exact h.symm
  · have h := potential_e1 (horizontalForm ω) (verticalForm ω) (x - (1, 0))
    have hp : x - (1, 0) + (1, 0) = x := sub_add_cancel x (1, 0)
    rw [hp] at h
    change ω.omega2 x = potential (horizontalForm ω) (verticalForm ω) (x - (1, 0)) -
      potential (horizontalForm ω) (verticalForm ω) x
    change potential (horizontalForm ω) (verticalForm ω) x -
      potential (horizontalForm ω) (verticalForm ω) (x - (1, 0)) =
        -ω.omega2 (x - (1, 0) + (1, 0)) at h
    rw [hp] at h
    linarith

/-- A normalized height representation is unique, as asserted immediately
 after equation (2.3) in the paper. -/
theorem normalizedHeight_unique {ω : Environment} {h : ℤ × ℤ → ℤ}
    (h0 : h 0 = 0) (hh : HeightRep ω h) : h = normalizedHeight ω := by
  apply potential_unique h0
  · intro x
    have hi := (hh (x + (1, 0))).2
    change h (x + (1, 0)) - h x = -ω.omega2 (x + (1, 0))
    have hp : x + (1, 0) - (1, 0) = x := by abel
    rw [hp] at hi
    linarith
  · intro x
    have hi := (hh (x + (0, 1))).1
    change h (x + (0, 1)) - h x = ω.omega1 (x + (0, 1))
    have hp : x + (0, 1) - (0, 1) = x := by abel
    rw [hp] at hi
    exact hi.symm

 theorem exists_unique_height (ω : Environment) :
    ∃! h : ℤ × ℤ → ℤ, h 0 = 0 ∧ HeightRep ω h :=
  ⟨normalizedHeight ω, ⟨normalizedHeight_zero ω, normalizedHeight_rep ω⟩,
    fun _ hh => normalizedHeight_unique hh.1 hh.2⟩

/-- Every height representation has exact unit nearest-neighbor jumps. -/
theorem oneLipschitz_of_heightRep {ω : Environment} {h : ℤ × ℤ → ℤ}
    (hh : HeightRep ω h) : OneLipschitz h := by
  have horizontal (x : ℤ × ℤ) : |h (x + (1, 0)) - h x| = 1 := by
    have hi := (hh (x + (1, 0))).2
    have hp : x + (1, 0) - (1, 0) = x := by abel
    rw [hp] at hi
    have hs := ω.omega2_pm (x + (1, 0))
    rw [hi] at hs
    rw [abs_sub_comm]
    rcases hs with hs | hs <;> rw [hs] <;> norm_num
  have vertical (x : ℤ × ℤ) : |h (x + (0, 1)) - h x| = 1 := by
    have hi := (hh (x + (0, 1))).1
    have hp : x + (0, 1) - (0, 1) = x := by abel
    rw [hp] at hi
    have hs := ω.omega1_pm (x + (0, 1))
    rw [hi] at hs
    rcases hs with hs | hs <;> rw [hs] <;> norm_num
  intro x y hxy
  rcases hxy with hxy | hxy | hxy | hxy
  · subst y
    rw [abs_sub_comm]
    exact horizontal x
  · subst x
    exact horizontal y
  · subst y
    rw [abs_sub_comm]
    exact vertical x
  · subst x
    exact vertical y

@[simp] theorem normalizedHeight_oneLipschitz (ω : Environment) :
    OneLipschitz (normalizedHeight ω) :=
  oneLipschitz_of_heightRep (normalizedHeight_rep ω)

/-- Translating and re-anchoring a height represents the translated
 environment. -/
theorem heightRep_translate {ω : Environment} {h : ℤ × ℤ → ℤ}
    (z : ℤ × ℤ) (hh : HeightRep ω h) :
    HeightRep (translate z ω) (fun x => h (x + z) - h z) := by
  intro x
  have h1 := (hh (x + z)).1
  have h2 := (hh (x + z)).2
  constructor
  · change ω.omega1 (x + z) = h (x + z) - h z - (h (x - (0, 1) + z) - h z)
    have hp : x - (0, 1) + z = x + z - (0, 1) := by abel
    rw [hp]
    linarith
  · change ω.omega2 (x + z) = h (x - (1, 0) + z) - h z - (h (x + z) - h z)
    have hp : x - (1, 0) + z = x + z - (1, 0) := by abel
    rw [hp]
    linarith

@[simp] theorem translate_height_zero {h : ℤ × ℤ → ℤ}
    (z : ℤ × ℤ) : (fun x => h (x + z) - h z) 0 = 0 := by
  simp

/-- Exact formula for the normalized height of a translated environment. -/
theorem normalizedHeight_translate (ω : Environment) (z : ℤ × ℤ) :
    normalizedHeight (translate z ω) =
      fun x => normalizedHeight ω (x + z) - normalizedHeight ω z := by
  symm
  apply normalizedHeight_unique
  · simp
  · exact heightRep_translate z (normalizedHeight_rep ω)


/-- Normalized one-Lipschitz heights. -/
def NormalizedHeight := {h : ℤ × ℤ → ℤ // h 0 = 0 ∧ OneLipschitz h}

/-- The exact equivalence between ice configurations and normalized
 one-Lipschitz heights. -/
def environmentHeightEquiv : Environment ≃ NormalizedHeight where
  toFun ω := ⟨normalizedHeight ω, normalizedHeight_zero ω, normalizedHeight_oneLipschitz ω⟩
  invFun h := arrowOfHeight h.1 h.2.2
  left_inv ω := by
    apply Environment.ext
    · funext x
      exact (normalizedHeight_rep ω x).1.symm
    · funext x
      exact (normalizedHeight_rep ω x).2.symm
  right_inv h := by
    apply Subtype.ext
    exact (normalizedHeight_unique h.2.1 (arrowOfHeight_rep h.1 h.2.2)).symm

private theorem step_e1_pm {h : ℤ × ℤ → ℤ} (hh : OneLipschitz h) (x : ℤ × ℤ) :
    h (x + (1, 0)) - h x = 1 ∨ h (x + (1, 0)) - h x = -1 := by
  apply pm1_of_abs_eq_one
  apply hh
  exact Or.inr (Or.inl rfl)

private theorem step_e2_pm {h : ℤ × ℤ → ℤ} (hh : OneLipschitz h) (x : ℤ × ℤ) :
    h (x + (0, 1)) - h x = 1 ∨ h (x + (0, 1)) - h x = -1 := by
  apply pm1_of_abs_eq_one
  apply hh
  exact Or.inr (Or.inr (Or.inr rfl))

private theorem pm1_cast_zmod_two {a : ℤ} (ha : a = 1 ∨ a = -1) :
    (a : ZMod 2) = 1 := by
  rcases ha with rfl | rfl
  · norm_num
  · norm_num
    decide

/-- A one-dimensional line of unit jumps has the expected parity. -/
private theorem cast_zmod_two_line {f : ℤ → ℤ} (hf0 : f 0 = 0)
    (hf : ∀ n, f (n + 1) - f n = 1 ∨ f (n + 1) - f n = -1) (n : ℤ) :
    (f n : ZMod 2) = (n : ZMod 2) := by
  induction n using Int.induction_on with
  | zero => simp [hf0]
  | succ n ih =>
      have hs := pm1_cast_zmod_two (hf n)
      push_cast at hs
      have hn : (f ((n : ℤ) + 1) : ZMod 2) = (f n : ZMod 2) + 1 := by
        linear_combination hs
      rw [hn, ih]
      push_cast
      ring
  | pred n ih =>
      have hs := pm1_cast_zmod_two (hf (-(n : ℤ) - 1))
      rw [sub_add_cancel] at hs
      push_cast at hs
      have hn : (f (-(n : ℤ) - 1) : ZMod 2) = (f (-(n : ℤ)) : ZMod 2) - 1 := by
        linear_combination -hs
      rw [hn, ih]
      push_cast
      ring

/-- The parity identity asserted after equation (2.4):
 `h(x) ≡ x₁+x₂ (mod 2)`. -/
theorem height_cast_zmod_two {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) (x : ℤ × ℤ) :
    (h x : ZMod 2) = (x.1 : ZMod 2) + (x.2 : ZMod 2) := by
  rcases x with ⟨m, n⟩
  have vertical : (h (0, n) : ZMod 2) = (n : ZMod 2) := by
    apply cast_zmod_two_line (f := fun j => h (0, j))
    · exact h0
    · intro j
      convert step_e2_pm hh (0, j) using 1 <;> simp only [Prod.mk_add_mk,
        add_zero]
  have horizontal : ((h (m, n) - h (0, n) : ℤ) : ZMod 2) = (m : ZMod 2) := by
    apply cast_zmod_two_line (f := fun i => h (i, n) - h (0, n))
    · simp
    · intro i
      have hs := step_e1_pm hh (i, n)
      have hs' : h (i + 1, n) - h (i, n) = 1 ∨ h (i + 1, n) - h (i, n) = -1 := by
        simpa only [Prod.mk_add_mk, add_zero, zero_add] using hs
      rcases hs' with hs' | hs'
      · left
        linarith
      · right
        linarith
  push_cast at horizontal
  rw [vertical] at horizontal
  change (h (m, n) : ZMod 2) = (m : ZMod 2) + (n : ZMod 2)
  linear_combination horizontal

/-- Integer `ModEq` form of `height_cast_zmod_two`. -/
theorem height_modEq_two {h : ℤ × ℤ → ℤ} (h0 : h 0 = 0)
    (hh : OneLipschitz h) (x : ℤ × ℤ) : h x ≡ x.1 + x.2 [ZMOD 2] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  simpa only [Int.cast_add] using height_cast_zmod_two h0 hh x

@[simp] theorem normalizedHeight_modEq_two (ω : Environment) (x : ℤ × ℤ) :
    normalizedHeight ω x ≡ x.1 + x.2 [ZMOD 2] :=
  height_modEq_two (normalizedHeight_zero ω) (normalizedHeight_oneLipschitz ω) x

@[simp] theorem translate_zero (ω : Environment) : translate 0 ω = ω := by
  ext x <;> simp [translate]

/-- The translations obey `τ_z ∘ τ_w = τ_{z+w}`. -/
@[simp] theorem translate_translate (ω : Environment) (z w : ℤ × ℤ) :
    translate z (translate w ω) = translate (z + w) ω := by
  ext x <;> simp [translate, add_assoc]

/-- Global reversal of all arrows. -/
def reverse (ω : Environment) : Environment where
  omega1 x := -ω.omega1 x
  omega2 x := -ω.omega2 x
  omega1_pm x := by
    rcases ω.omega1_pm x with h | h <;> simp [h]
  omega2_pm x := by
    rcases ω.omega2_pm x with h | h <;> simp [h]
  ice x := by
    have h := ω.ice x
    linarith

@[simp] theorem reverse_reverse (ω : Environment) : reverse (reverse ω) = ω := by
  ext x <;> simp [reverse]

/-- Height reversal is dual to global arrow reversal. -/
theorem normalizedHeight_reverse (ω : Environment) :
    normalizedHeight (reverse ω) = fun x => -normalizedHeight ω x := by
  symm
  apply normalizedHeight_unique
  · simp
  · intro x
    have h := normalizedHeight_rep ω x
    constructor
    · change -ω.omega1 x = -normalizedHeight ω x - -normalizedHeight ω (x - (0, 1))
      linarith [h.1]
    · change -ω.omega2 x = -normalizedHeight ω (x - (1, 0)) - -normalizedHeight ω x
      linarith [h.2]

/-- A simple height used to check the sign conventions. -/
def diagonalHeight (x : ℤ × ℤ) : ℤ := x.1 + x.2

 theorem diagonalHeight_oneLipschitz : OneLipschitz diagonalHeight := by
  intro x y hxy
  rcases hxy with hxy | hxy | hxy | hxy
  · subst y
    simp [diagonalHeight]
  · subst x
    simp [diagonalHeight]
  · subst y
    simp [diagonalHeight]
  · subst x
    simp [diagonalHeight]

example (x : ℤ × ℤ) :
    (arrowOfHeight diagonalHeight diagonalHeight_oneLipschitz).omega1 x = 1 := by
  simp [arrowOfHeight, diagonalHeight]

example (x : ℤ × ℤ) :
    (arrowOfHeight diagonalHeight diagonalHeight_oneLipschitz).omega2 x = -1 := by
  simp [arrowOfHeight, diagonalHeight]

/-- The four oriented arrows incident to a vertex.  `w,e,s,n` are respectively
 `ω₁(x-e₁),ω₁(x),ω₂(x-e₂),ω₂(x)`. -/
def IceLocal (w e s n : ℤ) : Prop :=
  (w = 1 ∨ w = -1) ∧ (e = 1 ∨ e = -1) ∧
    (s = 1 ∨ s = -1) ∧ (n = 1 ∨ n = -1) ∧ e - w + (n - s) = 0

/-- Number of outgoing arrows in a local state. -/
def outgoing (w e s n : ℤ) : ℕ :=
  (if w = -1 then 1 else 0) + (if e = 1 then 1 else 0) +
    (if s = -1 then 1 else 0) + (if n = 1 then 1 else 0)

/-- The six local arrow configurations of square ice. -/
theorem iceLocal_iff_six (w e s n : ℤ) : IceLocal w e s n ↔
    (w, e, s, n) = (-1, -1, -1, -1) ∨
    (w, e, s, n) = (-1, -1, 1, 1) ∨
    (w, e, s, n) = (-1, 1, 1, -1) ∨
    (w, e, s, n) = (1, -1, -1, 1) ∨
    (w, e, s, n) = (1, 1, -1, -1) ∨
    (w, e, s, n) = (1, 1, 1, 1) := by
  constructor
  · rintro ⟨hw, he, hs, hn, hi⟩
    simp only [Prod.mk.injEq]
    rcases hw with rfl | rfl <;> rcases he with rfl | rfl <;>
      rcases hs with rfl | rfl <;> rcases hn with rfl | rfl <;>
      norm_num at hi <;> omega
  · intro h
    rcases h with h | h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num [IceLocal]

/-- The ice rule is equivalent to exactly two outgoing arrows among the four
 oriented incident edges. -/
theorem outgoing_eq_two_of_iceLocal {w e s n : ℤ} (h : IceLocal w e s n) :
    outgoing w e s n = 2 := by
  rcases h with ⟨hw, he, hs, hn, hi⟩
  rcases hw with rfl | rfl <;> rcases he with rfl | rfl <;>
    rcases hs with rfl | rfl <;> rcases hn with rfl | rfl <;>
    norm_num [outgoing] at *

/-- Conversely, two outgoing arrows force the divergence equation when all
 four arrows are nondegenerate. -/
theorem iceLocal_of_outgoing {w e s n : ℤ}
    (hw : w = 1 ∨ w = -1) (he : e = 1 ∨ e = -1)
    (hs : s = 1 ∨ s = -1) (hn : n = 1 ∨ n = -1)
    (hout : outgoing w e s n = 2) : IceLocal w e s n := by
  refine ⟨hw, he, hs, hn, ?_⟩
  rcases hw with rfl | rfl <;> rcases he with rfl | rfl <;>
    rcases hs with rfl | rfl <;> rcases hn with rfl | rfl <;>
    norm_num [outgoing] at *

/-- The local state at every environment vertex satisfies the ice predicate. -/
theorem iceLocal_at (ω : Environment) (x : ℤ × ℤ) :
    IceLocal (ω.omega1 (x - (1, 0))) (ω.omega1 x)
      (ω.omega2 (x - (0, 1))) (ω.omega2 x) :=
  ⟨ω.omega1_pm _, ω.omega1_pm _, ω.omega2_pm _, ω.omega2_pm _, ω.ice x⟩

/-- Every environment vertex has exactly two outgoing edges. -/
theorem outgoing_eq_two (ω : Environment) (x : ℤ × ℤ) :
    outgoing (ω.omega1 (x - (1, 0))) (ω.omega1 x)
      (ω.omega2 (x - (0, 1))) (ω.omega2 x) = 2 :=
  outgoing_eq_two_of_iceLocal (iceLocal_at ω x)

end SquareIce
