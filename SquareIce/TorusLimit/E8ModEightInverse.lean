import SquareIce.TorusLimit.DKKLMSpinLaw
import SquareIce.HeightColoring

/-!
# Inverse reconstruction of E8 heights modulo eight

This file proves the inverse part of the odd-spin decomposition. Boolean
`true` denotes the sign `+1`. At odd faces the residue table is
`1 ↦ (+,+)`, `3 ↦ (+,-)`, `5 ↦ (-,-)`, `7 ↦ (-,+)`.
No probability or completion-count statement is made here.
-/

open SquareIce.Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.ModEightInverse

open InfiniteVolume

abbrev Residue := ZMod 8

/-- The even residues, in the order used by the spin table. -/
def IsEvenResidue (r : Residue) : Prop := r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6

/-- The odd residues, in the order used by the sign table. -/
def IsOddResidue (r : Residue) : Prop := r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7

/-- The even spin (`true` is `+`) read from a residue modulo eight. -/
def evenSpinResidue (r : Residue) : Bool := decide (r = 0 ∨ r = 4)

/-- The odd spin (`true` is `+`) read from a residue modulo eight. -/
def oddSpinResidue (r : Residue) : Bool := decide (r = 1 ∨ r = 5)

/-- Product of Boolean signs, with `true = +1` and `false = -1`. -/
def boolSignMul (p q : Bool) : Bool := if p then q else !q

/-- Inverse of the odd-residue/sign-pair table (equation (48)). -/
def oddResidue (p q : Bool) : Residue :=
  if p then (if q then 1 else 3) else (if q then 7 else 5)

/-- The height at an even face. For `s = true`, `q` is the common
`ζ⁻`; for `s = false`, it is the common `ζ⁺` (equation (49)). -/
def evenResidue (s q : Bool) : Residue :=
  if s then (if q then 0 else 4) else (if q then 2 else 6)

/-- The first sign recovered from an odd residue. -/
def zetaPlusResidue (r : Residue) : Bool := decide (r = 1 ∨ r = 3)

/-- The second sign recovered from an odd residue. -/
def zetaMinusResidue (r : Residue) : Bool := decide (r = 1 ∨ r = 7)

/-- Adjacent values differ by one modulo eight. -/
def UnitStep (c : Lattice → Residue) : Prop :=
  ∀ x y, Adjacent x y → c y - c x = 1 ∨ c y - c x = -1

/-- Even and odd faces carry even and odd residues respectively. -/
def ParityCompatible (c : Lattice → Residue) : Prop :=
  (∀ x, EvenFace x → IsEvenResidue (c x)) ∧
    (∀ x, OddFace x → IsOddResidue (c x))

/-- The selected even or odd Boolean spin of a residue field. -/
noncomputable def spinAt (c : Lattice → Residue) (x : Lattice) : Bool := by
  classical
  exact if EvenFace x then evenSpinResidue (c x) else oddSpinResidue (c x)

/-- Both spin fields of a residue height. -/
noncomputable def spinField (c : Lattice → Residue) : Lattice → Bool :=
  fun x => spinAt c x

/-- The common sign at an even face is read on its eastern odd neighbour. -/
def guideSign (sigma zetaPlus zetaMinus : Lattice → Bool) (x : Lattice) : Bool :=
  if sigma x then zetaMinus (x + (1, 0)) else zetaPlus (x + (1, 0))

/-- Reconstruction of residues from the two sign fields and the even spins. -/
noncomputable def residueOfSigns (sigma zetaPlus zetaMinus : Lattice → Bool)
    (x : Lattice) : Residue := by
  classical
  exact if EvenFace x then evenResidue (sigma x) (guideSign sigma zetaPlus zetaMinus x)
    else oddResidue (zetaPlus x) (zetaMinus x)

/-- The local constancy condition for inverse reconstruction. -/
def SignDataCompatible (sigma zetaPlus zetaMinus : Lattice → Bool) : Prop :=
  ∀ x, EvenFace x → ∀ y, Adjacent x y →
    if sigma x then zetaMinus y = zetaMinus (x + (1, 0))
      else zetaPlus y = zetaPlus (x + (1, 0))

/-! ## Finite residue tables -/

theorem oddResidue_zetaPlus (p q : Bool) :
    zetaPlusResidue (oddResidue p q) = p := by
  cases p <;> cases q <;> decide

theorem oddResidue_zetaMinus (p q : Bool) :
    zetaMinusResidue (oddResidue p q) = q := by
  cases p <;> cases q <;> decide

theorem oddResidue_injective : Function.Injective (fun z : Bool × Bool => oddResidue z.1 z.2) := by
  decide

theorem oddResidue_odd (p q : Bool) : IsOddResidue (oddResidue p q) := by
  unfold IsOddResidue
  cases p <;> cases q <;> decide

theorem evenResidue_even (s q : Bool) : IsEvenResidue (evenResidue s q) := by
  unfold IsEvenResidue
  cases s <;> cases q <;> decide

theorem oddSpin_oddResidue (p q : Bool) :
    oddSpinResidue (oddResidue p q) = boolSignMul p q := by
  cases p <;> cases q <;> decide

theorem evenSpin_evenResidue (s q : Bool) :
    evenSpinResidue (evenResidue s q) = s := by
  cases s <;> cases q <;> decide

/-- The inverse table gives an increment of `±1` from even to odd. -/
theorem oddResidue_sub_evenResidue : ∀ (s p q t : Bool),
    (if s then q = t else p = t) →
      oddResidue p q - evenResidue s t = 1 ∨ oddResidue p q - evenResidue s t = -1 := by
  decide

theorem evenSpinResidue_add_four (r : Residue) :
    evenSpinResidue (r + 4) = evenSpinResidue r := by
  revert r
  decide

/-- Adding four preserves the odd spin. -/
theorem oddSpinResidue_add_four (r : Residue) :
    oddSpinResidue (r + 4) = oddSpinResidue r := by
  revert r
  decide

theorem eq_or_add_four_of_evenSpinResidue_eq : ∀ e f : Residue,
    IsEvenResidue e → IsEvenResidue f →
      evenSpinResidue e = evenSpinResidue f → f = e ∨ f = e + 4 := by
  unfold IsEvenResidue
  decide

/-- On an even-to-odd edge, the two spins determine the unit increment. -/
theorem step_eq_of_residue_spin : ∀ e f e' f' : Residue,
    IsEvenResidue e → IsOddResidue f → IsEvenResidue e' → IsOddResidue f' →
    (f - e = 1 ∨ f - e = -1) → (f' - e' = 1 ∨ f' - e' = -1) →
    evenSpinResidue e = evenSpinResidue e' → oddSpinResidue f = oddSpinResidue f' →
      f - e = f' - e' := by
  unfold IsEvenResidue IsOddResidue
  decide

/-! ## Reconstruction from componentwise sign data -/

theorem parityCompatible_residueOfSigns (sigma zetaPlus zetaMinus : Lattice → Bool) :
    ParityCompatible (residueOfSigns sigma zetaPlus zetaMinus) := by
  classical
  constructor
  · intro x hx
    simp only [residueOfSigns, if_pos hx]
    exact evenResidue_even _ _
  · intro x hx
    simp only [residueOfSigns, if_neg (not_evenFace_of_oddFace hx)]
    exact oddResidue_odd _ _

theorem adjacent_symm {x y : Lattice} (hxy : Adjacent x y) : Adjacent y x := by
  rcases hxy with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

theorem unitStep_residueOfSigns {sigma zetaPlus zetaMinus : Lattice → Bool}
    (hdata : SignDataCompatible sigma zetaPlus zetaMinus) :
    UnitStep (residueOfSigns sigma zetaPlus zetaMinus) := by
  classical
  intro x y hxy
  rcases evenFace_or_oddFace x with hx | hx
  · have hy : OddFace y := oddFace_of_even_adjacent hxy hx
    have hconst := hdata x hx y hxy
    simp only [residueOfSigns, if_pos hx, if_neg (not_evenFace_of_oddFace hy),
      guideSign]
    apply oddResidue_sub_evenResidue
    by_cases hs : sigma x <;> simpa [hs, guideSign] using hconst
  · have hy : EvenFace y := evenFace_of_odd_adjacent (adjacent_symm hxy) hx
    have hconst := hdata y hy x (adjacent_symm hxy)
    have hstep := oddResidue_sub_evenResidue (sigma y) (zetaPlus x) (zetaMinus x)
      (guideSign sigma zetaPlus zetaMinus y) (by
        by_cases hs : sigma y <;> simpa [hs, guideSign] using hconst)
    simp only [residueOfSigns, if_neg (not_evenFace_of_oddFace hx), if_pos hy] at hstep ⊢
    rcases hstep with h | h
    · exact Or.inr (by linear_combination -h)
    · exact Or.inl (by linear_combination -h)

@[simp] theorem spinAt_residueOfSigns_even {sigma zetaPlus zetaMinus : Lattice → Bool}
    {x : Lattice} (hx : EvenFace x) :
    spinAt (residueOfSigns sigma zetaPlus zetaMinus) x = sigma x := by
  classical
  simp [spinAt, residueOfSigns, hx, evenSpin_evenResidue]

@[simp] theorem spinAt_residueOfSigns_odd {sigma zetaPlus zetaMinus : Lattice → Bool}
    {x : Lattice} (hx : OddFace x) :
    spinAt (residueOfSigns sigma zetaPlus zetaMinus) x =
      boolSignMul (zetaPlus x) (zetaMinus x) := by
  classical
  simp [spinAt, residueOfSigns, not_evenFace_of_oddFace hx, oddSpin_oddResidue]

/-! ## The exact two-to-one ambiguity -/

theorem step_eq_of_spinField_eq {c d : Lattice → Residue}
    (hc : UnitStep c) (hd : UnitStep d) (hpc : ParityCompatible c)
    (hpd : ParityCompatible d) (hs : spinField c = spinField d)
    {x y : Lattice} (hxy : Adjacent x y) :
    c y - c x = d y - d x := by
  classical
  have hsx : spinAt c x = spinAt d x := congrFun hs x
  have hsy : spinAt c y = spinAt d y := congrFun hs y
  rcases evenFace_or_oddFace x with hx | hx
  · have hy : OddFace y := oddFace_of_even_adjacent hxy hx
    simp only [spinAt, if_pos hx, if_neg (not_evenFace_of_oddFace hy)] at hsx hsy
    exact step_eq_of_residue_spin _ _ _ _ (hpc.1 x hx) (hpc.2 y hy)
      (hpd.1 x hx) (hpd.2 y hy) (hc x y hxy) (hd x y hxy) hsx hsy
  · have hy : EvenFace y := evenFace_of_odd_adjacent (adjacent_symm hxy) hx
    simp only [spinAt, if_neg (not_evenFace_of_oddFace hx), if_pos hy] at hsx hsy
    have h := step_eq_of_residue_spin (c y) (c x) (d y) (d x)
      (hpc.1 y hy) (hpc.2 x hx) (hpd.1 y hy) (hpd.2 x hx)
      (hc y x (adjacent_symm hxy)) (hd y x (adjacent_symm hxy)) hsy hsx
    linear_combination -h

theorem sub_eq_origin_sub_of_step_eq {c d : Lattice → Residue}
    (hstep : ∀ x y, Adjacent x y → c y - c x = d y - d x) (x : Lattice) :
    d x - c x = d 0 - c 0 := by
  have hlocal {u v : Lattice} (huv : Adjacent u v) : d v - c v = d u - c u := by
    have h := hstep u v huv
    linear_combination -h
  have axis : ∀ a : ℤ, d (a, 0) - c (a, 0) = d (0, 0) - c (0, 0) := by
    apply induction_int_bidirectional
    · rfl
    · intro a ih
      have h := hlocal (show Adjacent (a, 0) ((a + 1, 0)) from Or.inl (by ext <;> simp))
      change d (a + 1, 0) - c (a + 1, 0) = d (a, 0) - c (a, 0) at h
      exact h.trans ih
    · intro a ih
      have h := hlocal (show Adjacent (a - 1, 0) ((a, 0)) from Or.inl (by ext <;> simp))
      change d (a, 0) - c (a, 0) = d (a - 1, 0) - c (a - 1, 0) at h
      exact h.symm.trans ih
  rcases x with ⟨a, b⟩
  change d (a, b) - c (a, b) = d (0, 0) - c (0, 0)
  have vertical : d (a, b) - c (a, b) = d (a, 0) - c (a, 0) := by
    refine induction_int_bidirectional
      (fun b : ℤ => d (a, b) - c (a, b) = d (a, 0) - c (a, 0)) rfl ?_ ?_ b
    · intro y ih
      have h := hlocal (show Adjacent (a, y) (a, y + 1) from
        Or.inr (Or.inr (Or.inl (by ext <;> simp))))
      change d (a, y + 1) - c (a, y + 1) = d (a, y) - c (a, y) at h
      exact h.trans ih
    · intro y ih
      have h := hlocal (show Adjacent (a, y - 1) (a, y) from
        Or.inr (Or.inr (Or.inl (by ext <;> simp))))
      change d (a, y) - c (a, y) = d (a, y - 1) - c (a, y - 1) at h
      exact h.symm.trans ih
  exact vertical.trans (axis a)

/-- A prescribed even/odd spin pair has at most two unit-step residue
heights, and they differ by the global shift four. -/
theorem eq_or_add_four_of_spinField_eq {c d : Lattice → Residue}
    (hc : UnitStep c) (hd : UnitStep d) (hpc : ParityCompatible c)
    (hpd : ParityCompatible d) (hs : spinField c = spinField d) :
    d = c ∨ d = fun x => c x + 4 := by
  classical
  have hsub := sub_eq_origin_sub_of_step_eq
    (fun x y hxy => step_eq_of_spinField_eq hc hd hpc hpd hs hxy)
  have hzero : EvenFace (0 : Lattice) := by norm_num [EvenFace]
  have hs0 : evenSpinResidue (c 0) = evenSpinResidue (d 0) := by
    have h := congrFun hs 0
    simpa [spinField, spinAt, hzero] using h
  rcases eq_or_add_four_of_evenSpinResidue_eq _ _ (hpc.1 0 hzero) (hpd.1 0 hzero) hs0 with h0 | h0
  · left
    funext x
    calc
      d x = (d x - c x) + c x := by abel
      _ = (d 0 - c 0) + c x := by rw [hsub x]
      _ = c x := by rw [h0]; abel
  · right
    funext x
    calc
      d x = (d x - c x) + c x := by abel
      _ = (d 0 - c 0) + c x := by rw [hsub x]
      _ = c x + 4 := by rw [h0]; abel

@[simp] theorem spinField_add_four (c : Lattice → Residue) :
    spinField (fun x => c x + 4) = spinField c := by
  classical
  funext x
  by_cases hx : EvenFace x
  · simp [spinField, spinAt, hx, evenSpinResidue_add_four]
  · simp [spinField, spinAt, hx, oddSpinResidue_add_four]

/-! ## Integer lifts and period gains -/

/-- The unique representative in `{-1,1}` of a unit residue increment. -/
def residueIncrement (a b : Residue) : ℤ := if b = a + 1 then 1 else -1

theorem residueIncrement_eq_one_or_neg (a b : Residue) :
    residueIncrement a b = 1 ∨ residueIncrement a b = -1 := by
  unfold residueIncrement
  split <;> norm_num

theorem residueIncrement_cast : ∀ a b : Residue,
    (b - a = 1 ∨ b - a = -1) →
      ((residueIncrement a b : ℤ) : Residue) = b - a := by
  decide

/-- Reversing a unit residue increment negates its integer representative. -/
theorem residueIncrement_reverse : ∀ a b : Residue,
    (b - a = 1 ∨ b - a = -1) →
      residueIncrement a b = -residueIncrement b a := by
  decide

/-- Four unit increments close around a square: their signed sum is in
`8ℤ ∩ [-4,4]`, hence is zero. -/
theorem residueIncrement_plaquette : ∀ a b d e : Residue,
    (b - a = 1 ∨ b - a = -1) → (d - b = 1 ∨ d - b = -1) →
    (e - a = 1 ∨ e - a = -1) → (d - e = 1 ∨ d - e = -1) →
      residueIncrement a b + residueIncrement b d =
        residueIncrement a e + residueIncrement e d := by
  decide

/-- The horizontal integer one-form of a residue field. -/
def horizontalStep (c : Lattice → Residue) (x : Lattice) : ℤ :=
  residueIncrement (c x) (c (x + (1, 0)))

/-- The vertical integer one-form of a residue field. -/
def verticalStep (c : Lattice → Residue) (x : Lattice) : ℤ :=
  residueIncrement (c x) (c (x + (0, 1)))

theorem closed_steps {c : Lattice → Residue} (hc : UnitStep c) :
    Closed (horizontalStep c) (verticalStep c) := by
  intro x
  have h := residueIncrement_plaquette _ _ _ _
    (hc x (x + (1, 0)) (Or.inl rfl))
    (hc (x + (1, 0)) (x + (1, 0) + (0, 1)) (Or.inr (Or.inr (Or.inl rfl))))
    (hc x (x + (0, 1)) (Or.inr (Or.inr (Or.inl rfl))))
    (hc (x + (0, 1)) (x + (1, 0) + (0, 1))
      (Or.inl (by abel)))
  dsimp only [horizontalStep, verticalStep]
  rw [show x + (0, 1) + (1, 0) = x + (1, 0) + (0, 1) by abel]
  linear_combination -h

/-- Integration first uses the repository's curl-free potential, then adds
an arbitrary integer anchor. -/
def heightLift (c : Lattice → Residue) (h0 : ℤ) : Lattice → ℤ :=
  fun x => h0 + potential (horizontalStep c) (verticalStep c) x

@[simp] theorem heightLift_zero (c : Lattice → Residue) (h0 : ℤ) :
    heightLift c h0 0 = h0 := by
  simp [heightLift]

theorem heightLift_east (c : Lattice → Residue) (h0 : ℤ) (x : Lattice) :
    heightLift c h0 (x + (1, 0)) - heightLift c h0 x = horizontalStep c x := by
  have h := potential_e1 (horizontalStep c) (verticalStep c) x
  dsimp only [heightLift]
  linear_combination h

theorem heightLift_north {c : Lattice → Residue} (hc : UnitStep c) (h0 : ℤ)
    (x : Lattice) :
    heightLift c h0 (x + (0, 1)) - heightLift c h0 x = verticalStep c x := by
  have h := potential_e2 (horizontalStep c) (verticalStep c) (closed_steps hc) x
  dsimp only [heightLift]
  linear_combination h

theorem heightLift_step_pm {c : Lattice → Residue} (hc : UnitStep c)
    (h0 : ℤ) {x y : Lattice} (hxy : Adjacent x y) :
    heightLift c h0 y - heightLift c h0 x = 1 ∨
      heightLift c h0 y - heightLift c h0 x = -1 := by
  have h : heightLift c h0 y - heightLift c h0 x = residueIncrement (c x) (c y) := by
    rcases hxy with hxy | hxy | hxy | hxy
    · subst y
      exact heightLift_east c h0 x
    · subst x
      have he := heightLift_east c h0 y
      have hi : residueIncrement (c y) (c (y + (1, 0))) =
          -residueIncrement (c (y + (1, 0))) (c y) :=
        residueIncrement_reverse _ _ (hc y (y + (1, 0)) (Or.inl rfl))
      change heightLift c h0 y - heightLift c h0 (y + (1, 0)) =
        residueIncrement (c (y + (1, 0))) (c y)
      rw [horizontalStep, hi] at he
      linear_combination -he
    · subst y
      exact heightLift_north hc h0 x
    · subst x
      have he := heightLift_north hc h0 y
      have hi : residueIncrement (c y) (c (y + (0, 1))) =
          -residueIncrement (c (y + (0, 1))) (c y) :=
        residueIncrement_reverse _ _ (hc y (y + (0, 1)) (Or.inr (Or.inr (Or.inl rfl))))
      change heightLift c h0 y - heightLift c h0 (y + (0, 1)) =
        residueIncrement (c (y + (0, 1))) (c y)
      rw [verticalStep, hi] at he
      linear_combination -he
  rw [h]
  exact residueIncrement_eq_one_or_neg _ _

theorem oneLipschitz_heightLift {c : Lattice → Residue} (hc : UnitStep c) (h0 : ℤ) :
    OneLipschitz (heightLift c h0) := by
  intro x y hxy
  rw [abs_sub_comm]
  exact (abs_eq (by omega : (0 : ℤ) ≤ 1)).mpr (heightLift_step_pm hc h0 hxy)

theorem heightLift_east_cast {c : Lattice → Residue} (hc : UnitStep c)
    (h0 : ℤ) (x : Lattice) :
    ((heightLift c h0 (x + (1, 0)) : ℤ) : Residue) -
      ((heightLift c h0 x : ℤ) : Residue) = c (x + (1, 0)) - c x := by
  have h := congrArg (fun z : ℤ => (z : Residue)) (heightLift_east c h0 x)
  simp only [Int.cast_sub, horizontalStep] at h
  rw [residueIncrement_cast _ _ (hc x (x + (1, 0)) (Or.inl rfl))] at h
  exact h

theorem heightLift_north_cast {c : Lattice → Residue} (hc : UnitStep c)
    (h0 : ℤ) (x : Lattice) :
    ((heightLift c h0 (x + (0, 1)) : ℤ) : Residue) -
      ((heightLift c h0 x : ℤ) : Residue) = c (x + (0, 1)) - c x := by
  have h := congrArg (fun z : ℤ => (z : Residue)) (heightLift_north hc h0 x)
  simp only [Int.cast_sub, verticalStep] at h
  rw [residueIncrement_cast _ _ (hc x (x + (0, 1)) (Or.inr (Or.inr (Or.inl rfl))))] at h
  exact h

theorem heightLift_cast_step {c : Lattice → Residue} (hc : UnitStep c)
    (h0 : ℤ) {x y : Lattice} (hxy : Adjacent x y) :
    ((heightLift c h0 y : ℤ) : Residue) - ((heightLift c h0 x : ℤ) : Residue) =
      c y - c x := by
  rcases hxy with hxy | hxy | hxy | hxy
  · subst y
    exact heightLift_east_cast hc h0 x
  · subst x
    have h := heightLift_east_cast hc h0 y
    linear_combination -h
  · subst y
    exact heightLift_north_cast hc h0 x
  · subst x
    have h := heightLift_north_cast hc h0 y
    linear_combination -h

/-- The integrated integer lift reduces to exactly the prescribed residue
field, including all negative coordinates. -/
theorem heightLift_cast {c : Lattice → Residue} (hc : UnitStep c) (h0 : ℤ)
    (hanchor : ((h0 : ℤ) : Residue) = c 0) (x : Lattice) :
    ((heightLift c h0 x : ℤ) : Residue) = c x := by
  have hstep : ∀ u v, Adjacent u v → c v - c u =
      ((heightLift c h0 v : ℤ) : Residue) - ((heightLift c h0 u : ℤ) : Residue) :=
    fun u v huv => (heightLift_cast_step hc h0 huv).symm
  have hx := sub_eq_origin_sub_of_step_eq hstep x
  have hz : ((heightLift c h0 0 : ℤ) : Residue) - c 0 = 0 := by
    rw [heightLift_zero, hanchor, sub_self]
  rw [hz] at hx
  exact sub_eq_zero.mp hx

@[simp] theorem heightLift_add_four (c : Lattice → Residue) (h0 : ℤ) (x : Lattice) :
    heightLift c (h0 + 4) x = heightLift c h0 x + 4 := by
  unfold heightLift
  abel

theorem eight_dvd_sub_of_intCast_eq {a b : ℤ} (h : (a : Residue) = (b : Residue)) :
    (8 : ℤ) ∣ b - a := by
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub a b 8).mp h

/-- Division by two and `signPow` are unchanged by a shift in `8ℤ`. -/
theorem signPow_sub_divTwo_eq_of_eight_dvd_sub {a b : ℤ} (s : ℤ)
    (hab : (8 : ℤ) ∣ b - a) :
    signPow ((a - s) / 2) = signPow ((b - s) / 2) := by
  obtain ⟨k, hk⟩ := hab
  have hn : (b - s) / 2 = (a - s) / 2 + 4 * k := by omega
  rcases Int.even_or_odd ((a - s) / 2) with ha | ha
  · rcases ha with ⟨j, hj⟩
    rw [signPow_of_even ⟨j, hj⟩, signPow_of_even ⟨j + 2 * k, by omega⟩]
  · rcases ha with ⟨j, hj⟩
    rw [signPow_of_odd ⟨j, hj⟩, signPow_of_odd ⟨j + 2 * k, by omega⟩]

/-- The even-face Boolean spin table agrees with the actual integer spin. -/
theorem evenSpinResidue_sign_eq {a : ℤ} {r : Residue}
    (ha : (a : Residue) = r) (hr : IsEvenResidue r) :
    (if evenSpinResidue r then (1 : ℤ) else -1) = signPow (a / 2) := by
  have hrc : (((r.val : ℤ)) : Residue) = r :=
    ZMod.intCast_zmod_cast r
  have hd : (8 : ℤ) ∣ a - (r.val : ℤ) :=
    eight_dvd_sub_of_intCast_eq (hrc.trans ha.symm)
  have hs : signPow ((r.val : ℤ) / 2) = signPow (a / 2) := by
    simpa only [sub_zero] using signPow_sub_divTwo_eq_of_eight_dvd_sub 0 hd
  rw [← hs]
  rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- The odd-face Boolean spin table agrees with the actual integer spin. -/
theorem oddSpinResidue_sign_eq {a : ℤ} {r : Residue}
    (ha : (a : Residue) = r) (hr : IsOddResidue r) :
    (if oddSpinResidue r then (1 : ℤ) else -1) = signPow ((a - 1) / 2) := by
  have hrc : (((r.val : ℤ)) : Residue) = r :=
    ZMod.intCast_zmod_cast r
  have hd : (8 : ℤ) ∣ a - (r.val : ℤ) :=
    eight_dvd_sub_of_intCast_eq (hrc.trans ha.symm)
  have hs : signPow (((r.val : ℤ) - 1) / 2) = signPow ((a - 1) / 2) :=
    signPow_sub_divTwo_eq_of_eight_dvd_sub 1 hd
  rw [← hs]
  rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- A residue lift determines precisely the repository's checkerboard spins. -/
theorem sign_eq_faceSpin_of_intCast_eq {h : Lattice → ℤ} {c : Lattice → Residue}
    (hcast : ∀ x, ((h x : ℤ) : Residue) = c x)
    (hparity : ParityCompatible c) (x : Lattice) :
    (if spinField c x then (1 : ℤ) else -1) = faceSpin h x := by
  by_cases hx : EvenFace x
  · simp only [spinField, spinAt, if_pos hx, faceSpin, evenSpin]
    exact evenSpinResidue_sign_eq (hcast x) (hparity.1 x hx)
  · have hxodd : OddFace x := Int.not_even_iff_odd.mp hx
    simp only [spinField, spinAt, if_neg hx, faceSpin, oddSpin]
    exact oddSpinResidue_sign_eq (hcast x) (hparity.2 x hxodd)

/-- Any integer lift of a torus-periodic residue field has all closed height
gains in `8ℤ`; no prior normalizer or arrow field is used. -/
theorem eight_dvd_sub_of_periodic_residue {L : ℕ} [NeZero L]
    {h : Lattice → ℤ} {c : Lattice → Residue}
    (hcast : ∀ x, ((h x : ℤ) : Residue) = c x)
    (hperiod : ∀ x y, vertexMod L x = vertexMod L y → c x = c y)
    {x y : Lattice} (hxy : vertexMod L x = vertexMod L y) :
    (8 : ℤ) ∣ h y - h x := by
  apply eight_dvd_sub_of_intCast_eq
  rw [hcast x, hcast y, hperiod x y hxy]

/-- In particular the explicit integrated lift has the E8 period-gain
condition on every closed lift of a torus face. -/
theorem eight_dvd_heightLift_sub_of_periodic {L : ℕ} [NeZero L]
    {c : Lattice → Residue} (hc : UnitStep c) (h0 : ℤ)
    (hanchor : ((h0 : ℤ) : Residue) = c 0)
    (hperiod : ∀ x y, vertexMod L x = vertexMod L y → c x = c y)
    {x y : Lattice} (hxy : vertexMod L x = vertexMod L y) :
    (8 : ℤ) ∣ heightLift c h0 y - heightLift c h0 x := by
  exact eight_dvd_sub_of_periodic_residue (heightLift_cast hc h0 hanchor) hperiod hxy

/-- A bundled unit-step residue height with the checkerboard parity. -/
structure ResidueField where
  residue : Lattice → Residue
  unitStep : UnitStep residue
  parity : ParityCompatible residue

@[ext] theorem ResidueField.ext {c d : ResidueField} (h : c.residue = d.residue) : c = d := by
  cases c
  cases d
  cases h
  rfl

/-- The fixed-point-free global action which preserves the spin pair. -/
def translateFour (c : ResidueField) : ResidueField where
  residue x := c.residue x + 4
  unitStep x y hxy := by
    rcases c.unitStep x y hxy with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  parity := by
    constructor
    · intro x hx
      have h := c.parity.1 x hx
      rcases h with h | h | h | h <;> simp [IsEvenResidue, h] <;> decide
    · intro x hx
      have h := c.parity.2 x hx
      rcases h with h | h | h | h <;> simp [IsOddResidue, h] <;> decide

@[simp] theorem spinField_translateFour (c : ResidueField) :
    spinField (translateFour c).residue = spinField c.residue := by
  exact spinField_add_four c.residue

@[simp] theorem translateFour_translateFour (c : ResidueField) :
    translateFour (translateFour c) = c := by
  ext x
  change c.residue x + 4 + 4 = c.residue x
  calc
    c.residue x + 4 + 4 = c.residue x + (4 + 4) := by abel
    _ = c.residue x + 0 := by rw [show (4 : Residue) + 4 = 0 by decide]
    _ = c.residue x := add_zero _

theorem translateFour_ne (c : ResidueField) : translateFour c ≠ c := by
  intro h
  have hx := congrArg (fun d : ResidueField => d.residue 0) h
  change c.residue 0 + 4 = c.residue 0 at hx
  have : (4 : Residue) = 0 := by linear_combination hx
  revert this
  decide

/-- On any prescribed-spin fibre, the two lifts are exactly related by
`translateFour`; in particular this identification is two-to-one whenever
the fibre is nonempty. -/
theorem eq_or_eq_translateFour_of_spinField_eq {c d : ResidueField}
    (hs : spinField c.residue = spinField d.residue) :
    d = c ∨ d = translateFour c := by
  rcases eq_or_add_four_of_spinField_eq c.unitStep d.unitStep c.parity d.parity hs with h | h
  · exact Or.inl (ResidueField.ext h)
  · exact Or.inr (ResidueField.ext h)

/-- The residue heights with one prescribed pair of checkerboard spins. -/
def SpinFibre (c : ResidueField) :=
  {d : ResidueField // spinField d.residue = spinField c.residue}

/-- Every prescribed-spin fibre is explicitly parametrized by the two choices
`c` and `translateFour c`; in particular, it has exactly two elements. -/
noncomputable def spinFibreEquivBool (c : ResidueField) : Bool ≃ SpinFibre c := by
  classical
  let fc : SpinFibre c := ⟨c, rfl⟩
  let tc : SpinFibre c := ⟨translateFour c, spinField_translateFour c⟩
  refine
    { toFun := fun b => if b then fc else tc
      invFun := fun d => decide (d.1 = c)
      left_inv := ?_
      right_inv := ?_ }
  · intro b
    cases b <;> simp [fc, tc, translateFour_ne]
  · intro d
    rcases eq_or_eq_translateFour_of_spinField_eq (c := c) (d := d.1) d.2.symm with h | h
    · apply Subtype.ext
      simp [fc, h]
    · have hne : d.1 ≠ c := by simpa [h] using translateFour_ne c
      apply Subtype.ext
      simpa [tc, hne] using h.symm

end SquareIce.TorusLimit.DKKLMAuxiliary.ModEightInverse
