import SquareIce.TorusLimit.TorusBoxColoring

/-!
# Partition of a square box into smaller boxes and remaining sites

For fixed side `m`, the box of side `n` has `(n / m)^2` disjoint boxes of
side `m`. All other sites belong to two strips of width less than `m`. Reading
the colourings of the small boxes and the colours on these strips recovers the
original colouring.
-/

open scoped BigOperators
open Finset SquareIce.Environment.Torus

namespace SquareIce.TorusLimit

noncomputable section

/-- The positions of the full boxes of side `m` in the partition. -/
abbrev BoxTile (n m : ℕ) := Fin (n / m) × Fin (n / m)

private def tileIndex (n : ℕ) {m : ℕ} (i : Fin (n / m)) (a : ZMod m) : ZMod n :=
  ((i.val : ℤ) * (m : ℤ) + a.val : ℤ)

private theorem tileIndex_val {n m : ℕ} [NeZero m] (i : Fin (n / m)) (a : ZMod m) :
    (tileIndex n i a).val = i.val * m + a.val := by
  have h : i.val * m + a.val < n := calc
    _ < i.val * m + m := Nat.add_lt_add_left (ZMod.val_lt a) _
    _ = (i.val + 1) * m := by rw [add_mul, one_mul]
    _ ≤ (n / m) * m := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
    _ ≤ n := Nat.div_mul_le_self _ _
  unfold tileIndex
  rw [← Nat.cast_mul, ← Nat.cast_add, Int.cast_natCast, ZMod.val_natCast_of_lt h]

private theorem tileIndex_ne_zero {n m : ℕ} [NeZero m] (i : Fin (n / m))
    {a : ZMod m} (ha : a ≠ 0) : tileIndex n i a ≠ 0 := by
  have ha' := (ZMod.val_eq_zero a).not.mpr ha
  intro he
  have hval := (ZMod.val_eq_zero (tileIndex n i a)).mpr he
  rw [tileIndex_val] at hval
  omega

private theorem tileIndex_sub_one {n m : ℕ} [NeZero m] (i : Fin (n / m))
    {a : ZMod m} (ha : a ≠ 0) : tileIndex n i (a - 1) = tileIndex n i a - 1 := by
  unfold tileIndex
  rw [cast_val_sub_one_of_ne_zero ha, ← add_sub_assoc, Int.cast_sub, Int.cast_one]

/-- The face of the larger box that belongs to a given smaller box. -/
def tileSite (n m : ℕ) (i : BoxTile n m) (a : Vertex m) : Vertex n :=
  (tileIndex n i.1 a.1, tileIndex n i.2 a.2)

theorem vertexRep_tileSite {n m : ℕ} [NeZero m] (i : BoxTile n m) (v : Vertex m) :
    vertexRep n (tileSite n m i v) =
      ((i.1.val : ℤ) * m, (i.2.val : ℤ) * m) + vertexRep m v := by
  simp only [tileSite, vertexRep, tileIndex_val, Nat.cast_add, Nat.cast_mul, Prod.mk_add_mk]

/-- Restriction to a full small box preserves properness. -/
def restrictTile {n m : ℕ} [NeZero n] [NeZero m] (c : ProperBoxColoring n)
    (i : BoxTile n m) : ProperBoxColoring m := by
  refine ⟨fun a => c.1 (tileSite n m i a), ?_, ?_⟩
  · intro a b ha
    simpa only [tileSite, tileIndex_sub_one i.1 ha] using
      c.2.1 (tileIndex n i.1 a) (tileIndex n i.2 b) (tileIndex_ne_zero i.1 ha)
  · intro a b hb
    simpa only [tileSite, tileIndex_sub_one i.2 hb] using
      c.2.2 (tileIndex n i.1 a) (tileIndex n i.2 b) (tileIndex_ne_zero i.2 hb)

/-- The sites left after taking all full small boxes in the partition. -/
def BoxRemainder (n m : ℕ) :=
  {v : Vertex n // (n / m) * m ≤ v.1.val ∨ (n / m) * m ≤ v.2.val}

instance boxRemainderFintype (n m : ℕ) [NeZero n] : Fintype (BoxRemainder n m) := by
  classical
  unfold BoxRemainder
  infer_instance

private theorem exists_tileSite {n m : ℕ} [NeZero n] [NeZero m] (v : Vertex n)
    (h₁ : v.1.val < (n / m) * m) (h₂ : v.2.val < (n / m) * m) :
    ∃ (i : BoxTile n m) (a : Vertex m), tileSite n m i a = v := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let i₁ : Fin (n / m) := ⟨v.1.val / m, (Nat.div_lt_iff_lt_mul hm).mpr h₁⟩
  let i₂ : Fin (n / m) := ⟨v.2.val / m, (Nat.div_lt_iff_lt_mul hm).mpr h₂⟩
  refine ⟨(i₁, i₂), ((v.1.val % m : ℕ), (v.2.val % m : ℕ)), ?_⟩
  apply Prod.ext
  · change tileIndex n i₁ (↑(v.1.val % m)) = v.1
    rw [tileIndex, ZMod.val_natCast_of_lt (Nat.mod_lt _ hm)]
    rw [← Nat.cast_mul, ← Nat.cast_add, Int.cast_natCast]
    rw [show i₁.val * m + v.1.val % m = v.1.val by
      simpa only [i₁, add_comm, mul_comm] using Nat.mod_add_div v.1.val m]
    exact ZMod.natCast_zmod_val v.1
  · change tileIndex n i₂ (↑(v.2.val % m)) = v.2
    rw [tileIndex, ZMod.val_natCast_of_lt (Nat.mod_lt _ hm)]
    rw [← Nat.cast_mul, ← Nat.cast_add, Int.cast_natCast]
    rw [show i₂.val * m + v.2.val % m = v.2.val by
      simpa only [i₂, add_comm, mul_comm] using Nat.mod_add_div v.2.val m]
    exact ZMod.natCast_zmod_val v.2

theorem card_boxRemainder_le {n m : ℕ} [NeZero n] [NeZero m] :
    Fintype.card (BoxRemainder n m) ≤ 2 * m * n := by
  let edge := (n / m) * m
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hedge : n = edge + n % m := by
    simpa only [edge, mul_comm, add_comm] using (Nat.mod_add_div n m).symm
  have hwidth : n % m < m := Nat.mod_lt _ hm
  let excess (a : ZMod n) : Fin m :=
    ⟨a.val - edge, by have ha := ZMod.val_lt a; omega⟩
  let encode (v : BoxRemainder n m) : Bool × Fin m × ZMod n :=
    if edge ≤ v.1.1.val then (false, excess v.1.1, v.1.2) else
      (true, excess v.1.2, v.1.1)
  let decode (p : Bool × Fin m × ZMod n) : Vertex n :=
    if p.1 then (p.2.2, (edge + p.2.1.val : ℕ)) else ((edge + p.2.1.val : ℕ), p.2.2)
  have hval (a : ZMod n) (ha : edge ≤ a.val) : (↑(edge + (excess a).val) : ZMod n) = a := by
    change (↑(edge + (a.val - edge)) : ZMod n) = a
    rw [Nat.add_sub_of_le ha, ZMod.natCast_zmod_val]
  have hdecode (v : BoxRemainder n m) : decode (encode v) = v.1 := by
    by_cases ha : edge ≤ v.1.1.val
    · rw [show encode v = (false, excess v.1.1, v.1.2) from if_pos ha]
      change ((↑(edge + (excess v.1.1).val) : ZMod n), v.1.2) = v.1
      rw [hval _ ha]
    · have hb : edge ≤ v.1.2.val := v.2.resolve_left ha
      rw [show encode v = (true, excess v.1.2, v.1.1) from if_neg ha]
      change (v.1.1, (↑(edge + (excess v.1.2).val) : ZMod n)) = v.1
      rw [hval _ hb]
  have hinj : Function.Injective encode := by
    intro v w he
    apply Subtype.ext
    rw [← hdecode v, he, hdecode w]
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ZMod.card,
    mul_assoc] using Fintype.card_le_of_injective encode hinj

private def Reading {n m : ℕ} [NeZero m] : BoxTile n m ⊕ BoxRemainder n m → Type
  | .inl _ => ProperBoxColoring m
  | .inr _ => ZMod 3

private instance readingFintype {n m : ℕ} [NeZero m] (i : BoxTile n m ⊕ BoxRemainder n m) :
    Fintype (Reading i) := by
  cases i <;> unfold Reading <;> infer_instance

private instance readingDecidableEq {n m : ℕ} [NeZero m] (i : BoxTile n m ⊕ BoxRemainder n m) :
    DecidableEq (Reading i) := by
  cases i <;> unfold Reading <;> infer_instance

private def boxReadings {n m : ℕ} [NeZero n] [NeZero m] (c : ProperBoxColoring n) :
    (i : BoxTile n m ⊕ BoxRemainder n m) → Reading i
  | .inl i => restrictTile c i
  | .inr v => c.1 v.1

private theorem boxReadings_injective (n m : ℕ) [NeZero n] [NeZero m] :
    Function.Injective (boxReadings (n := n) (m := m)) := by
  intro c c' he
  apply Subtype.ext
  funext v
  by_cases hv : (n / m) * m ≤ v.1.val ∨ (n / m) * m ≤ v.2.val
  · exact congrFun he (.inr ⟨v, hv⟩)
  · have hx : v.1.val < (n / m) * m := by omega
    have hy : v.2.val < (n / m) * m := by omega
    obtain ⟨i, a, rfl⟩ := exists_tileSite v hx hy
    exact congrArg (fun col : ProperBoxColoring m => col.1 a) (congrFun he (.inl i))

private theorem card_boxTile (n m : ℕ) : Fintype.card (BoxTile n m) = (n / m) ^ 2 := by
  simp only [BoxTile, Fintype.card_prod, Fintype.card_fin, pow_two]

/-- Cardinality bound for the box partition. -/
theorem card_properBoxColoring_le_partition (n m : ℕ) [NeZero n] [NeZero m] :
    Fintype.card (ProperBoxColoring n) ≤
      Fintype.card (ProperBoxColoring m) ^ ((n / m) ^ 2) * 3 ^ (2 * m * n) := by
  classical
  have h := Fintype.card_le_of_injective _ (boxReadings_injective n m)
  rw [Fintype.card_pi, Fintype.prod_sum_type] at h
  change Fintype.card (ProperBoxColoring n) ≤
    (∏ _i : BoxTile n m, Fintype.card (ProperBoxColoring m)) *
      (∏ _v : BoxRemainder n m, Fintype.card (ZMod 3)) at h
  simp only [prod_const, card_univ, card_boxTile, ZMod.card] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) card_boxRemainder_le))

/-- If the full small boxes have a common marginal, their entropy contributes
once per box. The remainder contributes at most `2*m*n*log 3`. -/
theorem entropy_le_partition_of_marginals_eq {n m : ℕ} [NeZero n] [NeZero m]
    (p : ProperBoxColoring n → ℝ) (q : ProperBoxColoring m → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (htile : ∀ i : BoxTile n m, FiniteShannon.marginal p (fun c => restrictTile c i) = q) :
    FiniteShannon.entropy p ≤
      (((n / m) ^ 2 : ℕ) : ℝ) * FiniteShannon.entropy q + (2 * m * n : ℝ) * Real.log 3 := by
  have h := FiniteShannon.entropy_le_sum_of_injective hp hsum _
    (boxReadings_injective n m)
  rw [Fintype.sum_sum_type] at h
  change FiniteShannon.entropy p ≤
    (∑ i : BoxTile n m, FiniteShannon.entropy
      (FiniteShannon.marginal p (fun c => restrictTile c i))) +
    ∑ v : BoxRemainder n m, FiniteShannon.entropy
      (FiniteShannon.marginal p (fun c => c.1 v.1)) at h
  simp only [htile, sum_const, card_univ, card_boxTile, nsmul_eq_mul] at h
  refine h.trans (add_le_add_right ?_ _)
  have hrem (v : BoxRemainder n m) :
      FiniteShannon.entropy (FiniteShannon.marginal p (fun c => c.1 v.1)) ≤ Real.log 3 := by
    simpa only [FiniteShannon.entropy, card_univ, ZMod.card, Nat.cast_ofNat] using
      FiniteShannon.entropyOn_le_log_card (s := (univ : Finset (ZMod 3)))
        (fun a _ => FiniteShannon.marginal_nonneg hp _ a)
        ((FiniteShannon.sum_marginal p (fun c => c.1 v.1)).trans hsum)
  calc
    _ ≤ ∑ _v : BoxRemainder n m, Real.log 3 := sum_le_sum (fun v _ => hrem v)
    _ = (Fintype.card (BoxRemainder n m) : ℝ) * Real.log 3 := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ (2 * m * n : ℝ) * Real.log 3 := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_boxRemainder_le (n := n) (m := m))) (Real.log_nonneg (by norm_num))

end
end SquareIce.TorusLimit
