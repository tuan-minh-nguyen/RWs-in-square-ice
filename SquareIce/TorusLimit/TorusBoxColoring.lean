import SquareIce.TorusLimit.TorusHeightRepresentatives
import SquareIce.TorusLimit.FiniteShannonEntropy

/-!
# Colourings of a box cut from a square torus

The height of the lifted arrows, reduced modulo three with a uniform shift,
determines the arrows across all pairs of adjacent faces inside the box.
There are two sets of period-boundary arrows, each of size the torus side.
-/

open scoped BigOperators
open SquareIce.Environment.Torus

namespace SquareIce.TorusLimit

noncomputable section

/-- A proper three-colouring on the square box of side `n`. Modular indices
are used only to name faces. Edges crossing the period boundary are excluded. -/
def ProperBoxColoring (n : ℕ) [NeZero n] :=
  {c : Vertex n → ZMod 3 //
    (∀ a b : ZMod n, a ≠ 0 → c (a, b) ≠ c (a - 1, b)) ∧
    (∀ a b : ZMod n, b ≠ 0 → c (a, b) ≠ c (a, b - 1))}

instance properBoxColoringFintype (n : ℕ) [NeZero n] : Fintype (ProperBoxColoring n) := by
  classical
  unfold ProperBoxColoring
  infer_instance

instance properBoxColoringDecidableEq (n : ℕ) [NeZero n] :
    DecidableEq (ProperBoxColoring n) := Classical.decEq _

theorem cast_val_sub_one_of_ne_zero {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) :
    ((a - 1).val : ℤ) = (a.val : ℤ) - 1 := by
  have ha₀ : 0 < a.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero a).not.mpr ha)
  have ha₁ := ZMod.val_lt a
  have haCast : ((↑(a.val : ℤ) - 1 : ZMod n)) = a - 1 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← haCast, ← Int.cast_one, ← Int.cast_sub, ZMod.val_intCast,
    Int.emod_eq_of_lt (by omega) (by omega)]

private theorem torusHeight_vertical_difference {n : ℕ} [NeZero n] (ω : IceEnvironment n)
    {a b : ZMod n} (hb : b ≠ 0) :
    torusHeight n ω (a, b) - torusHeight n ω (a, b - 1) =
      arrowIntValue (ω.1.arrow (a, b) 0) := by
  have hrep : vertexRep n (a, b - 1) = vertexRep n (a, b) - (0, 1) := by
    apply Prod.ext
    · simp [vertexRep]
    · exact cast_val_sub_one_of_ne_zero hb
  unfold torusHeight
  rw [hrep, ← (normalizedHeight_rep (periodicLift ω) (vertexRep n (a, b))).1]
  change arrowIntValue (ω.1.arrow (vertexMod n (vertexRep n (a, b))) 0) = _
  rw [vertexMod_vertexRep]

private theorem torusHeight_horizontal_difference {n : ℕ} [NeZero n] (ω : IceEnvironment n)
    {a b : ZMod n} (ha : a ≠ 0) :
    torusHeight n ω (a - 1, b) - torusHeight n ω (a, b) =
      arrowIntValue (ω.1.arrow (a, b) 1) := by
  have hrep : vertexRep n (a - 1, b) = vertexRep n (a, b) - (1, 0) := by
    apply Prod.ext
    · exact cast_val_sub_one_of_ne_zero ha
    · simp [vertexRep]
  unfold torusHeight
  rw [hrep, ← (normalizedHeight_rep (periodicLift ω) (vertexRep n (a, b))).2]
  change arrowIntValue (ω.1.arrow (vertexMod n (vertexRep n (a, b))) 1) = _
  rw [vertexMod_vertexRep]

private theorem arrow_cast_ne_zero (a : Arrow) : (arrowIntValue a : ZMod 3) ≠ 0 := by
  cases a <;> decide

private theorem arrow_cast_injective :
    Function.Injective (fun a : Arrow => (arrowIntValue a : ZMod 3)) := by
  intro a b
  cases a <;> cases b <;> decide

/-- The normalized torus height modulo three with its colour at the origin
added to all faces. This restricts the plane colouring to a box. -/
def torusBoxColoring {n : ℕ} [NeZero n] (ω : IceEnvironment n) (s : ZMod 3) :
    ProperBoxColoring n := by
  refine ⟨fun u => (torusHeight n ω u : ZMod 3) + s, ?_, ?_⟩
  · intro a b ha he
    have heq := add_right_cancel he
    apply arrow_cast_ne_zero (ω.1.arrow (a, b) 1)
    rw [← torusHeight_horizontal_difference ω ha, Int.cast_sub, heq, sub_self]
  · intro a b hb he
    have heq := add_right_cancel he
    apply arrow_cast_ne_zero (ω.1.arrow (a, b) 0)
    rw [← torusHeight_vertical_difference ω hb, Int.cast_sub, heq, sub_self]

/-- The arrows crossing the bottom and left sides of the box of faces. -/
def boxBoundaryArrows {n : ℕ} (ω : IceEnvironment n) (p : Fin 2 × ZMod n) : Arrow :=
  if p.1 = 0 then ω.1.arrow (p.2, 0) 0 else ω.1.arrow (0, p.2) 1

theorem torusBoxColoring_apply_origin {n : ℕ} [NeZero n] (ω : IceEnvironment n)
    (s : ZMod 3) : (torusBoxColoring ω s).1 (0, 0) = s := by
  change (torusHeight n ω (0, 0) : ZMod 3) + s = s
  have h : vertexRep n (0, 0) = 0 := by simp [vertexRep]
  simp [torusHeight, h]

/-- The box colouring and the period-boundary arrows recover the torus
configuration and the colour at the origin. -/
theorem torusBoxColoring_boundary_injective (n : ℕ) [NeZero n] :
    Function.Injective (fun p : IceEnvironment n × ZMod 3 =>
      (torusBoxColoring p.1 p.2, boxBoundaryArrows p.1)) := by
  rintro ⟨ω, s⟩ ⟨ω', s'⟩ h
  have hc : torusBoxColoring ω s = torusBoxColoring ω' s' := congrArg Prod.fst h
  have hb : boxBoundaryArrows ω = boxBoundaryArrows ω' := congrArg Prod.snd h
  have hs : s = s' := by
    simpa only [torusBoxColoring_apply_origin] using
      congrArg (fun c : ProperBoxColoring n => c.1 (0, 0)) hc
  subst s'
  have hh (v : Vertex n) :
      (torusHeight n ω v : ZMod 3) = (torusHeight n ω' v : ZMod 3) :=
    add_right_cancel (congrArg (fun c : ProperBoxColoring n => c.1 v) hc)
  congr 1
  apply Subtype.ext
  apply Configuration.ext
  funext v i
  rcases v with ⟨a, b⟩
  fin_cases i
  · by_cases hb₀ : b = 0
    · subst b
      simpa [boxBoundaryArrows] using congrFun hb (0, a)
    · apply arrow_cast_injective
      change (arrowIntValue (ω.1.arrow (a, b) 0) : ZMod 3) =
        (arrowIntValue (ω'.1.arrow (a, b) 0) : ZMod 3)
      rw [← torusHeight_vertical_difference ω hb₀,
        ← torusHeight_vertical_difference ω' hb₀, Int.cast_sub, hh]
      rw [Int.cast_sub, hh]
  · by_cases ha₀ : a = 0
    · subst a
      simpa [boxBoundaryArrows] using congrFun hb (1, b)
    · apply arrow_cast_injective
      change (arrowIntValue (ω.1.arrow (a, b) 1) : ZMod 3) =
        (arrowIntValue (ω'.1.arrow (a, b) 1) : ZMod 3)
      rw [← torusHeight_horizontal_difference ω ha₀,
        ← torusHeight_horizontal_difference ω' ha₀, Int.cast_sub, hh]
      rw [Int.cast_sub, hh]

private theorem card_boundaryArrows (n : ℕ) [NeZero n] :
    Fintype.card (Fin 2 × ZMod n → Arrow) = 2 ^ (2 * n) := by
  have hArrow : Fintype.card Arrow = 2 := by
    rw [Fintype.card_congr Arrow.equivBool, Fintype.card_bool]
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, hArrow]

/-- The unrestricted torus count, multiplied by the three choices at the
origin, is at most the number of proper box colourings times the choices of
period-boundary arrows. -/
theorem card_iceEnvironment_mul_three_le (n : ℕ) [NeZero n] :
    Fintype.card (IceEnvironment n) * 3 ≤
      Fintype.card (ProperBoxColoring n) * 2 ^ (2 * n) := by
  simpa only [Fintype.card_prod, ZMod.card, card_boundaryArrows] using
    Fintype.card_le_of_injective _ (torusBoxColoring_boundary_injective n)

/-- Each box-colouring fibre over a specified finite sector has size at most
`2^(2*n)`. The sector may be the unrestricted, balanced, or zero-winding
state space. -/
theorem card_torusBoxColoring_fibre_le {n : ℕ} [NeZero n]
    {α : Type*} [Fintype α] (toIce : α ↪ IceEnvironment n) (c : ProperBoxColoring n) :
    (Finset.univ.filter (fun p : α × ZMod 3 => torusBoxColoring (toIce p.1) p.2 = c)).card ≤
      2 ^ (2 * n) := by
  rw [← card_boundaryArrows n]
  apply Finset.card_le_card_of_injOn (fun p : α × ZMod 3 => boxBoundaryArrows (toIce p.1))
    (fun _ _ => Finset.mem_univ _)
  intro p hp q hq hb
  have he := torusBoxColoring_boundary_injective n (a₁ := (toIce p.1, p.2))
    (a₂ := (toIce q.1, q.2)) (Prod.ext
      ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hb)
  exact Prod.ext (toIce.injective (congrArg Prod.fst he))
    (congrArg (fun p : IceEnvironment n × ZMod 3 => p.2) he)

/-- Entropy retained by the box restriction of the uniform distribution on
a finite torus sector with an independent uniform colour at the origin. -/
theorem log_card_torusSector_mul_three_sub_le_box_entropy {n : ℕ} [NeZero n]
    {α : Type*} [Fintype α] [Nonempty α] (toIce : α ↪ IceEnvironment n) :
    Real.log (3 * Fintype.card α : ℝ) - (2 * n : ℝ) * Real.log 2 ≤
      FiniteShannon.entropy (FiniteShannon.marginal
        (fun _ : α × ZMod 3 => (Fintype.card (α × ZMod 3) : ℝ)⁻¹)
        (fun p => torusBoxColoring (toIce p.1) p.2)) := by
  have hcard : 0 < (Fintype.card (α × ZMod 3) : ℝ) := by positivity
  have hsum : (∑ _p : α × ZMod 3, (Fintype.card (α × ZMod 3) : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  have h := FiniteShannon.entropy_le_entropy_marginal_add_log
    (p := fun _ : α × ZMod 3 => (Fintype.card (α × ZMod 3) : ℝ)⁻¹)
    (fun _ => inv_nonneg.mpr hcard.le) hsum
    (fun p => torusBoxColoring (toIce p.1) p.2)
    (card_torusBoxColoring_fibre_le toIce)
  rw [FiniteShannon.entropy_uniform, Fintype.card_prod, ZMod.card] at h
  push_cast at h
  rw [Real.log_pow, mul_comm (Fintype.card α : ℝ) 3] at h
  push_cast at h
  apply sub_le_iff_le_add.mpr
  simpa only [Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_ofNat,
    mul_comm (Fintype.card α : ℝ) 3] using h

end
end SquareIce.TorusLimit
