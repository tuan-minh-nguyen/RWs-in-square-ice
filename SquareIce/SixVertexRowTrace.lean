/-
Square-torus six-vertex row transfer and trace formula.

The flux/interlacing, row-sum, closed-chain and trace mechanisms are independently
re-elaborated on Lean 4.33.1 from the Apache-2.0 PottsDiscontinuity-lean sources
`SixVertex/Defs.lean`, `Interlace.lean`, `TransferMatrix.lean`, `RowTransfer.lean`,
`PathSum.lean`, and `TraceFormula.lean` at immutable commit
435fb57856860eda7a65c8fec9e5fb29eff2b46b.  No upstream module or upstream olean
is imported.  The root `rootPartition` transport is new project integration.

Only the straight-normalised slice `a=b=1` has a trace formula here.  No arm,
FKG, discontinuity, or spectral asymptotic statement is claimed.
-/
import SquareIce.SixVertexWeightedBridge

open Finset Matrix
open scoped BigOperators
open SquareIce.Environment.Torus.SixVertexBridge
open SquareIce.Environment.Torus.SixVertexWeightedBridge

namespace SquareIce.Environment.Torus.SixVertexRowTrace

noncomputable section

/-- The `±1` state associated with a set of up-arrow positions. -/
def Psi {N : ℕ} (x : Finset (Fin N)) (i : Fin N) : ℤ := if i ∈ x then 1 else -1

/-- Increasing enumerations of `x` and `y` interlace in the `x ≤ y` orientation. -/
def InterlacedLE {N : ℕ} (x y : Finset (Fin N)) : Prop :=
  ∃ h : x.card = y.card,
    (∀ k : Fin x.card, x.orderEmbOfFin rfl k ≤ y.orderEmbOfFin h.symm k) ∧
    ∀ k l : Fin x.card, k.val + 1 = l.val → y.orderEmbOfFin h.symm k ≤ x.orderEmbOfFin rfl l

/-- The two oriented interlacing relations used by the transfer matrix. -/
def Interlaced {N : ℕ} (x y : Finset (Fin N)) : Prop := InterlacedLE x y ∨ InterlacedLE y x

open Classical in
noncomputable instance {N : ℕ} (x y : Finset (Fin N)) : Decidable (Interlaced x y) :=
  Classical.propDecidable _

/-- The explicit six-vertex transfer matrix, with diagonal entries exactly `2`. -/
noncomputable def transferMatrix (N : ℕ) (c : ℝ) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℝ :=
  fun x y =>
    if x = y then 2
    else if Interlaced x y then c ^ (univ.filter fun i => Psi x i ≠ Psi y i).card
    else 0


/-! ## Counting-function characterisation of interlacing -/

open Finset


variable {N : ℕ}

/-- `cnt x t = |{a ∈ x : a ≤ t}|`: the number of entries of `x` that are `≤ t`. -/
def cnt (x : Finset (Fin N)) (t : Fin N) : ℕ := (x.filter (· ≤ t)).card

/-- The `k`-th smallest entry of `x` is `≤ t` iff `x` has more than `k` entries `≤ t`. -/
theorem orderEmbOfFin_le_iff {x : Finset (Fin N)} {n : ℕ} (h : x.card = n) (k : Fin n)
    (t : Fin N) : x.orderEmbOfFin h k ≤ t ↔ k.val < cnt x t := by
  constructor
  · intro hk
    have hsub : (Finset.Iic k).image (x.orderEmbOfFin h) ⊆ x.filter (· ≤ t) := by
      intro a ha
      obtain ⟨m, hm, rfl⟩ := mem_image.1 ha
      rw [mem_filter]
      exact ⟨x.orderEmbOfFin_mem h m, le_trans ((x.orderEmbOfFin h).monotone (mem_Iic.1 hm)) hk⟩
    have := card_le_card hsub
    rw [card_image_of_injective _ (x.orderEmbOfFin h).injective, Fin.card_Iic] at this
    unfold cnt
    omega
  · intro hk
    by_contra hlt
    replace hlt := not_le.1 hlt
    have hsub : x.filter (· ≤ t) ⊆ (Finset.Iio k).image (x.orderEmbOfFin h) := by
      intro a ha
      rw [mem_filter] at ha
      have : a ∈ Set.range (x.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]; exact ha.1
      obtain ⟨m, rfl⟩ := this
      refine mem_image.2 ⟨m, mem_Iio.2 ?_, rfl⟩
      exact (x.orderEmbOfFin h).lt_iff_lt.1 (lt_of_le_of_lt ha.2 hlt)
    have := card_le_card hsub
    have h2 : ((Finset.Iio k).image (x.orderEmbOfFin h)).card ≤ (Finset.Iio k).card :=
      card_image_le
    rw [Fin.card_Iio] at h2
    unfold cnt at hk
    omega

theorem cnt_le_card (x : Finset (Fin N)) (t : Fin N) : cnt x t ≤ x.card :=
  card_le_card (filter_subset _ _)

/-- Counting-function characterisation of `x_1 ≤ y_1 ≤ x_2 ≤ ⋯ ≤ x_n ≤ y_n`. -/
theorem interlacedLE_iff (x y : Finset (Fin N)) :
    InterlacedLE x y ↔ x.card = y.card ∧ ∀ t, cnt y t ≤ cnt x t ∧ cnt x t ≤ cnt y t + 1 := by
  constructor
  · rintro ⟨h, h1, h2⟩
    refine ⟨h, fun t => ⟨?_, ?_⟩⟩
    · by_contra hlt
      replace hlt := not_le.1 hlt
      have hm : cnt x t < x.card := lt_of_lt_of_le hlt (h ▸ cnt_le_card y t)
      have hy : y.orderEmbOfFin h.symm ⟨cnt x t, hm⟩ ≤ t :=
        (orderEmbOfFin_le_iff h.symm _ t).2 hlt
      have hx : x.orderEmbOfFin rfl ⟨cnt x t, hm⟩ ≤ t := le_trans (h1 _) hy
      have := (orderEmbOfFin_le_iff rfl _ t).1 hx
      simp at this
    · by_contra hlt
      replace hlt := not_le.1 hlt
      have hm : cnt y t + 1 < x.card := lt_of_lt_of_le hlt (cnt_le_card x t)
      have hk : cnt y t < x.card := by omega
      have hx : x.orderEmbOfFin rfl ⟨cnt y t + 1, hm⟩ ≤ t :=
        (orderEmbOfFin_le_iff rfl _ t).2 hlt
      have hy : y.orderEmbOfFin h.symm ⟨cnt y t, hk⟩ ≤ t :=
        le_trans (h2 ⟨cnt y t, hk⟩ ⟨cnt y t + 1, hm⟩ rfl) hx
      have := (orderEmbOfFin_le_iff h.symm _ t).1 hy
      simp at this
  · rintro ⟨h, hc⟩
    refine ⟨h, fun k => ?_, fun k l hkl => ?_⟩
    · set t := y.orderEmbOfFin h.symm k with ht
      have h1 : k.val < cnt y t := (orderEmbOfFin_le_iff h.symm k t).1 le_rfl
      exact (orderEmbOfFin_le_iff rfl k t).2 (lt_of_lt_of_le h1 (hc t).1)
    · set t := x.orderEmbOfFin rfl l with ht
      have h1 : l.val < cnt x t := (orderEmbOfFin_le_iff rfl l t).1 le_rfl
      refine (orderEmbOfFin_le_iff h.symm k t).2 ?_
      have := (hc t).2
      omega

/-- Counting-function characterisation of the interlacing relation of (1.5). -/
theorem interlaced_iff (x y : Finset (Fin N)) :
    Interlaced x y ↔ x.card = y.card ∧
      ((∀ t, cnt y t ≤ cnt x t ∧ cnt x t ≤ cnt y t + 1) ∨
        ∀ t, cnt x t ≤ cnt y t ∧ cnt y t ≤ cnt x t + 1) := by
  unfold Interlaced
  rw [interlacedLE_iff, interlacedLE_iff]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨h, Or.inl h'⟩
    · exact ⟨h.symm, Or.inr h'⟩
  · rintro ⟨h, h' | h'⟩
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h.symm, h'⟩

theorem Interlaced.symm {x y : Finset (Fin N)} (h : Interlaced x y) : Interlaced y x :=
  Or.symm h

theorem interlaced_comm (x y : Finset (Fin N)) : Interlaced x y ↔ Interlaced y x :=
  ⟨Interlaced.symm, Interlaced.symm⟩

theorem Interlaced.card_eq {x y : Finset (Fin N)} (h : Interlaced x y) : x.card = y.card :=
  ((interlaced_iff x y).1 h).1

theorem interlaced_refl (x : Finset (Fin N)) : Interlaced x x :=
  Or.inl ((interlacedLE_iff x x).2 ⟨rfl, fun _ => ⟨le_rfl, Nat.le_succ _⟩⟩)


/-! ## Elementary entries of the explicit transfer matrix -/

open Finset Matrix


variable {N : ℕ} {c : ℝ}

theorem transferMatrix_apply (c : ℝ) (x y : Finset (Fin N)) :
    transferMatrix N c x y =
      if x = y then 2 else
        if Interlaced x y then c ^ (univ.filter fun i => Psi x i ≠ Psi y i).card else 0 := by
  rfl

@[simp] theorem transferMatrix_apply_self (c : ℝ) (x : Finset (Fin N)) :
    transferMatrix N c x x = 2 := by
  rw [transferMatrix_apply]; simp

theorem transferMatrix_apply_of_ne {x y : Finset (Fin N)} (hxy : x ≠ y) (h : Interlaced x y) :
    transferMatrix N c x y = c ^ (univ.filter fun i => Psi x i ≠ Psi y i).card := by
  rw [transferMatrix_apply]; simp [hxy, h]

theorem transferMatrix_apply_of_not_interlaced {x y : Finset (Fin N)} (hxy : x ≠ y)
    (h : ¬ Interlaced x y) : transferMatrix N c x y = 0 := by
  rw [transferMatrix_apply]; simp [hxy, h]

/-- `V(x, y) = 0` unless `x` and `y` have the same number of entries (block diagonality). -/
theorem transferMatrix_apply_eq_zero_of_card_ne {x y : Finset (Fin N)} (h : x.card ≠ y.card) :
    transferMatrix N c x y = 0 := by
  have hxy : x ≠ y := fun e => h (e ▸ rfl)
  exact transferMatrix_apply_of_not_interlaced hxy (fun hi => h hi.card_eq)

/-- `V` is symmetric. -/
theorem transferMatrix_symm (x y : Finset (Fin N)) :
    transferMatrix N c x y = transferMatrix N c y x := by
  rw [transferMatrix_apply, transferMatrix_apply]
  by_cases hxy : x = y
  · subst hxy; rfl
  · have hyx : y ≠ x := fun e => hxy e.symm
    simp only [hxy, hyx, ↓reduceIte]
    by_cases hi : Interlaced x y
    · simp only [hi, hi.symm, ↓reduceIte]
      congr 2
      ext i
      simp [ne_comm]
    · have hi' : ¬ Interlaced y x := fun h => hi h.symm
      simp [hi, hi']

theorem transferMatrix_transpose : (transferMatrix N c)ᵀ = transferMatrix N c := by
  ext x y
  exact transferMatrix_symm y x

theorem transferMatrix_isHermitian : (transferMatrix N c).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact transferMatrix_transpose

theorem transferMatrix_nonneg (hc : 0 ≤ c) (x y : Finset (Fin N)) :
    0 ≤ transferMatrix N c x y := by
  rw [transferMatrix_apply]
  split_ifs
  · norm_num
  · exact pow_nonneg hc _
  · exact le_rfl

/-- For `c > 0`: `V(x, y) > 0` iff `x = y` or `x` and `y` are interlaced. -/
theorem transferMatrix_pos_iff (hc : 0 < c) (x y : Finset (Fin N)) :
    0 < transferMatrix N c x y ↔ x = y ∨ Interlaced x y := by
  rw [transferMatrix_apply]
  by_cases hxy : x = y
  · simp [hxy]
  · by_cases hi : Interlaced x y
    · simp [hxy, hi, pow_pos hc]
    · simp [hxy, hi]

/-! ## Exact row flux and row-sum identification -/

open Finset


variable {N : ℕ} {c : ℝ}

/-! ### Cyclic successor/predecessor on `Fin (n + 1)` -/

theorem nxt_castSucc {n : ℕ} (i : Fin n) : nxt (Fin.castSucc i) = Fin.succ i := by
  simp [nxt]

theorem prv_succ {n : ℕ} (i : Fin n) : prv (Fin.succ i) = Fin.castSucc i := by
  simp only [prv]
  rw [Equiv.symm_apply_eq]
  exact (nxt_castSucc i).symm

theorem prv_zero {n : ℕ} : prv (0 : Fin (n + 1)) = Fin.last n := by
  simp only [prv]
  rw [Equiv.symm_apply_eq]
  simp

/-! ### Counting functions along the cycle -/

theorem cnt_zero {n : ℕ} (x : Finset (Fin (n + 1))) :
    cnt x 0 = if (0 : Fin (n + 1)) ∈ x then 1 else 0 := by
  unfold cnt
  have : x.filter (· ≤ 0) = if (0 : Fin (n + 1)) ∈ x then {0} else ∅ := by
    ext a
    simp only [mem_filter, nonpos_iff_eq_zero]
    split_ifs with h
    · simp only [mem_singleton]
      exact ⟨fun h => h.2, by rintro rfl; exact ⟨h, rfl⟩⟩
    · simp only [notMem_empty, iff_false]
      rintro ⟨ha, rfl⟩
      exact h ha
  rw [this]
  split_ifs <;> simp

theorem cnt_succ {n : ℕ} (x : Finset (Fin (n + 1))) (i : Fin n) :
    cnt x (Fin.succ i) = cnt x (Fin.castSucc i) + if Fin.succ i ∈ x then 1 else 0 := by
  unfold cnt
  have : x.filter (· ≤ Fin.succ i) =
      if Fin.succ i ∈ x then insert (Fin.succ i) (x.filter (· ≤ Fin.castSucc i))
      else x.filter (· ≤ Fin.castSucc i) := by
    ext a
    split_ifs with h
    · simp only [mem_filter, mem_insert, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      constructor
      · rintro ⟨ha, hle⟩
        by_cases hle' : a.val ≤ i.val
        · exact Or.inr ⟨ha, hle'⟩
        · left; apply Fin.ext; simp; omega
      · rintro (rfl | ⟨ha, hle⟩)
        · exact ⟨h, le_rfl⟩
        · exact ⟨ha, by omega⟩
    · simp only [mem_filter, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      constructor
      · rintro ⟨ha, hle⟩
        refine ⟨ha, ?_⟩
        by_contra hlt
        have : a = Fin.succ i := Fin.ext (by simp; omega)
        exact h (this ▸ ha)
      · rintro ⟨ha, hle⟩
        exact ⟨ha, by omega⟩
  rw [this]
  split_ifs with h
  · rw [card_insert_of_notMem]
    simp
  · rfl

theorem cnt_last {n : ℕ} (x : Finset (Fin (n + 1))) : cnt x (Fin.last n) = x.card := by
  unfold cnt
  congr 1
  apply filter_true_of_mem
  intro a _
  exact Fin.le_last a

/-! ### The flux equation -/

/-- `1` for `true` and `0` for `false`, as an integer. -/
def toInt (b : Bool) : ℤ := if b then 1 else 0

/-- The ice rule on a row, in terms of the horizontal arrows `h` (`h i = true`: the edge from `i`
to `i + 1` points right), the up arrows `x` below and `y` above the row:
`h(i) = h(i - 1) + [i ∈ x] - [i ∈ y]` for all `i`. -/
def Flux (x y : Finset (Fin N)) (h : Fin N → Bool) : Prop :=
  ∀ i, toInt (h i) = toInt (h (prv i)) + toInt (decide (i ∈ x)) - toInt (decide (i ∈ y))

instance (x y : Finset (Fin N)) (h : Fin N → Bool) : Decidable (Flux x y h) := by
  unfold Flux; infer_instance

/-- The weight of a row of vertices with horizontal arrows `h`, up arrows `x` below and `y`
above (`a = b = 1`). -/
def rowWeight (c : ℝ) (x y : Finset (Fin N)) (h : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, localWeight 1 1 c (h (prv i)) (h i) (decide (i ∈ x)) (decide (i ∈ y))

/-- The total weight `Ṽ(x, y)` of the ice-rule row configurations between `x` and `y`. -/
def rowSum (c : ℝ) (x y : Finset (Fin N)) : ℝ := ∑ h : Fin N → Bool, rowWeight c x y h

theorem inDegree_eq_two_iff (l r d u : Bool) :
    inDegree l r d u = 2 ↔ toInt r = toInt l + toInt d - toInt u := by
  cases l <;> cases r <;> cases d <;> cases u <;> simp [inDegree, toInt]

theorem prod_ite_vertical (c : ℝ) (x y : Finset (Fin N)) :
    (∏ i : Fin N, if decide (i ∈ x) = decide (i ∈ y) then (1 : ℝ) else c) =
      c ^ (univ.filter fun i => Psi x i ≠ Psi y i).card := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have : (univ.filter fun i => ¬ (decide (i ∈ x) = decide (i ∈ y))) =
      (univ.filter fun i => Psi x i ≠ Psi y i) := by
    refine Finset.filter_congr fun i _ => ?_
    by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [Psi, hx, hy]
  rw [this]

theorem rowWeight_eq (c : ℝ) (x y : Finset (Fin N)) (h : Fin N → Bool) :
    rowWeight c x y h =
      if Flux x y h then c ^ (univ.filter fun i => Psi x i ≠ Psi y i).card else 0 := by
  have key : rowWeight c x y h =
      if Flux x y h then (∏ i : Fin N, if decide (i ∈ x) = decide (i ∈ y) then (1 : ℝ) else c)
      else 0 := by
    unfold rowWeight
    simp_rw [localWeight_one_one, inDegree_eq_two_iff]
    rw [Finset.prod_ite_zero]
    simp only [mem_univ, forall_const]
    rfl
  rw [key]
  by_cases hf : Flux x y h
  · simp only [hf, ↓reduceIte]
    exact prod_ite_vertical c x y
  · simp only [hf, ↓reduceIte]

/-! ### Solving the flux equation -/

section Count

variable {n : ℕ}

@[simp] theorem toInt_decide_mem {α : Type*} [DecidableEq α] (a : α) (x : Finset α) :
    toInt (decide (a ∈ x)) = if a ∈ x then 1 else 0 := by
  by_cases h : a ∈ x <;> simp [toInt, h]

/-- `D(i) = cnt x i - cnt y i`: the accumulated flux up to position `i`. -/
def Dd (x y : Finset (Fin (n + 1))) (i : Fin (n + 1)) : ℤ := (cnt x i : ℤ) - cnt y i

/-- The flux increment at position `i`. -/
def eFlux (x y : Finset (Fin (n + 1))) (i : Fin (n + 1)) : ℤ :=
  toInt (decide (i ∈ x)) - toInt (decide (i ∈ y))

theorem Dd_zero (x y : Finset (Fin (n + 1))) : Dd x y 0 = eFlux x y 0 := by
  simp [Dd, eFlux, cnt_zero]

theorem Dd_succ (x y : Finset (Fin (n + 1))) (i : Fin n) :
    Dd x y (Fin.succ i) = Dd x y (Fin.castSucc i) + eFlux x y (Fin.succ i) := by
  simp only [Dd, eFlux, cnt_succ, toInt_decide_mem]
  push_cast
  ring

theorem Dd_last (x y : Finset (Fin (n + 1))) : Dd x y (Fin.last n) = (x.card : ℤ) - y.card := by
  simp [Dd, cnt_last]

/-- Every solution of the flux equation is `h(i) = h(last) + D(i)`. -/
theorem Flux.eq_add_Dd {x y : Finset (Fin (n + 1))} {h : Fin (n + 1) → Bool} (hf : Flux x y h) :
    ∀ i, toInt (h i) = toInt (h (Fin.last n)) + Dd x y i := by
  intro i
  induction i using Fin.induction with
  | zero =>
    have := hf 0
    rw [prv_zero] at this
    rw [this, Dd_zero]
    simp [eFlux]
    ring
  | succ i ih =>
    have := hf (Fin.succ i)
    rw [prv_succ] at this
    rw [this, ih, Dd_succ]
    simp [eFlux]
    ring

/-- A solution of the flux equation forces `|x| = |y|`. -/
theorem Flux.card_eq {x y : Finset (Fin (n + 1))} {h : Fin (n + 1) → Bool} (hf : Flux x y h) :
    x.card = y.card := by
  have := hf.eq_add_Dd (Fin.last n)
  rw [Dd_last] at this
  omega

/-- The parameter `s ∈ {0, 1}` (the value of the arrow entering position `0`) is admissible. -/
def ValidS (x y : Finset (Fin (n + 1))) (s : Bool) : Prop :=
  Dd x y (Fin.last n) = 0 ∧ ∀ i, toInt s + Dd x y i = 0 ∨ toInt s + Dd x y i = 1

instance (x y : Finset (Fin (n + 1))) (s : Bool) : Decidable (ValidS x y s) := by
  unfold ValidS; infer_instance

/-- The explicit solution `h(i) = s + D(i)` of the flux equation. -/
def hOf (x y : Finset (Fin (n + 1))) (s : Bool) (i : Fin (n + 1)) : Bool :=
  decide (toInt s + Dd x y i = 1)

theorem toInt_hOf {x y : Finset (Fin (n + 1))} {s : Bool} (hs : ValidS x y s) (i : Fin (n + 1)) :
    toInt (hOf x y s i) = toInt s + Dd x y i := by
  rcases hs.2 i with h | h
  · have h' : ¬ (toInt s + Dd x y i = 1) := by omega
    unfold hOf
    rw [decide_eq_false h', h]
    simp [toInt]
  · unfold hOf
    rw [decide_eq_true h, h]
    simp [toInt]

theorem flux_hOf {x y : Finset (Fin (n + 1))} {s : Bool} (hs : ValidS x y s) :
    Flux x y (hOf x y s) := by
  intro i
  induction i using Fin.cases with
  | zero =>
    rw [prv_zero, toInt_hOf hs, toInt_hOf hs, Dd_zero, hs.1]
    simp [eFlux]
    ring
  | succ i =>
    rw [prv_succ, toInt_hOf hs, toInt_hOf hs, Dd_succ]
    simp [eFlux]
    ring

theorem validS_of_flux {x y : Finset (Fin (n + 1))} {h : Fin (n + 1) → Bool} (hf : Flux x y h) :
    ValidS x y (h (Fin.last n)) := by
  refine ⟨?_, fun i => ?_⟩
  · have := hf.eq_add_Dd (Fin.last n)
    omega
  · rw [← hf.eq_add_Dd i]
    cases h i <;> simp [toInt]

theorem hOf_last {x y : Finset (Fin (n + 1))} {s : Bool} (hs : ValidS x y s) :
    hOf x y s (Fin.last n) = s := by
  have := toInt_hOf hs (Fin.last n)
  rw [hs.1] at this
  cases s <;> cases h : hOf x y _ (Fin.last n) <;> simp_all [toInt]

theorem hOf_h_last {x y : Finset (Fin (n + 1))} {h : Fin (n + 1) → Bool} (hf : Flux x y h) :
    hOf x y (h (Fin.last n)) = h := by
  funext i
  have := hf.eq_add_Dd i
  unfold hOf
  cases hi : h i
  · have h' : ¬ (toInt (h (Fin.last n)) + Dd x y i = 1) := by
      rw [← this, hi]; simp [toInt]
    simpa using h'
  · have h' : toInt (h (Fin.last n)) + Dd x y i = 1 := by
      rw [← this, hi]; simp [toInt]
    simpa using h'

/-- The number of solutions of the flux equation equals the number of admissible parameters. -/
theorem card_flux_eq (x y : Finset (Fin (n + 1))) :
    (univ.filter fun h : Fin (n + 1) → Bool => Flux x y h).card =
      (univ.filter fun s : Bool => ValidS x y s).card := by
  symm
  refine Finset.card_nbij' (hOf x y) (fun h => h (Fin.last n)) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_filter] at hs ⊢
    exact ⟨mem_univ _, flux_hOf hs.2⟩
  · intro h hh
    rw [Finset.mem_coe, Finset.mem_filter] at hh ⊢
    exact ⟨mem_univ _, validS_of_flux hh.2⟩
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_filter] at hs
    exact hOf_last hs.2
  · intro h hh
    rw [Finset.mem_coe, Finset.mem_filter] at hh
    exact hOf_h_last hh.2

theorem eq_iff_Dd_zero (x y : Finset (Fin (n + 1))) : x = y ↔ ∀ i, Dd x y i = 0 := by
  constructor
  · rintro rfl i
    simp [Dd]
  · intro hD
    have he : ∀ i, eFlux x y i = 0 := by
      intro i
      induction i using Fin.cases with
      | zero => rw [← Dd_zero]; exact hD 0
      | succ j =>
        have := Dd_succ x y j
        rw [hD, hD] at this
        omega
    ext i
    have := he i
    simp only [eFlux, toInt_decide_mem] at this
    by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp_all

theorem validS_false_iff (x y : Finset (Fin (n + 1))) :
    ValidS x y false ↔ x.card = y.card ∧ ∀ t, cnt y t ≤ cnt x t ∧ cnt x t ≤ cnt y t + 1 := by
  unfold ValidS
  simp only [toInt, Bool.false_eq_true, ↓reduceIte, zero_add, Dd_last]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun t => ?_⟩
    have := h2 t
    simp only [Dd] at this
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun t => ?_⟩
    have := h2 t
    simp only [Dd]
    omega

theorem validS_true_iff (x y : Finset (Fin (n + 1))) :
    ValidS x y true ↔ x.card = y.card ∧ ∀ t, cnt x t ≤ cnt y t ∧ cnt y t ≤ cnt x t + 1 := by
  unfold ValidS
  simp only [toInt, ↓reduceIte, Dd_last]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun t => ?_⟩
    have := h2 t
    simp only [Dd] at this
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun t => ?_⟩
    have := h2 t
    simp only [Dd]
    omega

theorem interlaced_iff_validS (x y : Finset (Fin (n + 1))) :
    Interlaced x y ↔ ValidS x y false ∨ ValidS x y true := by
  rw [interlaced_iff, validS_false_iff, validS_true_iff]
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨h, Or.inl h'⟩
    · exact ⟨h, Or.inr h'⟩

/-- Lemma `lem:Interlacement` of the companion paper: the number of ice-rule horizontal arrow
configurations of a row between `x` and `y`. -/
theorem card_flux (x y : Finset (Fin (n + 1))) :
    (univ.filter fun h : Fin (n + 1) → Bool => Flux x y h).card =
      if x = y then 2 else if Interlaced x y then 1 else 0 := by
  rw [card_flux_eq, Finset.card_filter, Fintype.sum_bool]
  by_cases hxy : x = y
  · subst hxy
    have hf : ValidS x x false := (validS_false_iff x x).2 ⟨rfl, fun t => ⟨le_rfl, Nat.le_succ _⟩⟩
    have ht : ValidS x x true := (validS_true_iff x x).2 ⟨rfl, fun t => ⟨le_rfl, Nat.le_succ _⟩⟩
    simp [hf, ht]
  · have hnot : ¬ (ValidS x y false ∧ ValidS x y true) := by
      rintro ⟨h1, h2⟩
      apply hxy
      rw [eq_iff_Dd_zero]
      intro i
      rw [validS_false_iff] at h1
      rw [validS_true_iff] at h2
      have a := h1.2 i
      have b := h2.2 i
      simp only [Dd]
      omega
    have hI := interlaced_iff_validS x y
    simp only [hxy, ↓reduceIte]
    by_cases h1 : ValidS x y false
    · have h2 : ¬ ValidS x y true := fun h2 => hnot ⟨h1, h2⟩
      have : Interlaced x y := hI.2 (Or.inl h1)
      simp [h1, h2, this]
    · by_cases h2 : ValidS x y true
      · have : Interlaced x y := hI.2 (Or.inr h2)
        simp [h1, h2, this]
      · have : ¬ Interlaced x y := fun h => by
          rcases hI.1 h with h | h
          · exact h1 h
          · exact h2 h
        simp [h1, h2, this]

end Count

/-- `Ṽ = V`: the total weight of the ice-rule configurations of one row of vertices with the
vertical arrows prescribed by `x` below and `y` above equals the entry `V(x, y)` of (1.5)
(companion paper, Corollary `cor:MatrixEquality`). -/
theorem rowSum_eq_transferMatrix (hN : 0 < N) (c : ℝ) (x y : Finset (Fin N)) :
    rowSum c x y = transferMatrix N c x y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  unfold rowSum
  simp_rw [rowWeight_eq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have := card_flux x y
  change ((univ.filter fun h : Fin (n + 1) → Bool => Flux x y h).card : ℝ) * _ = _
  rw [this, transferMatrix_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · by_cases hi : Interlaced x y
    · simp [hxy, hi]
    · simp [hxy, hi]


/-! ## Matrix powers as closed chains -/

open Finset Matrix


/-- Matrix power entries as sums over chains `x₀ = a, x₁, …, x_m` ending in `b`. -/
theorem pow_succ_apply_chain {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    (A : Matrix S S R) (m : ℕ) (a b : S) :
    (A ^ (m + 1)) a b = ∑ x : Fin (m + 1) → S,
      if x 0 = a then (∏ j : Fin m, A (x j.castSucc) (x j.succ)) * A (x (Fin.last m)) b else 0 := by
  induction m generalizing b with
  | zero =>
    rw [pow_one]
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Finset.sum_mul]
    symm
    rw [← Equiv.sum_comp (M := R) (Fin.snocEquiv fun _ : Fin (m + 2) => S), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
    have hx : ∀ i : Fin m, (Fin.snoc x c : Fin (m + 2) → S) i.castSucc.succ = x i.succ := by
      intro i
      rw [Fin.succ_castSucc, Fin.snoc_castSucc]
    have h0 : (Fin.snoc x c : Fin (m + 2) → S) 0 = x 0 :=
      Fin.snoc_castSucc (α := fun _ => S) c x 0
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, hx, h0]
    split_ifs with h
    · simp [mul_assoc]
    · simp

/-- `tr (A ^ (m + 1))` as a sum over closed chains of length `m + 1`. -/
theorem trace_pow_succ_eq_sum_chain {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    (A : Matrix S S R) (m : ℕ) :
    Matrix.trace (A ^ (m + 1)) = ∑ x : Fin (m + 1) → S,
      ∏ j : Fin (m + 1), A (x j) (x (finRotate (m + 1) j)) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, pow_succ_apply_chain]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [Fin.coeSucc_eq_succ]
  · simp only [finRotate_last]


/-! ## Row decomposition and the trace formula -/

open Finset Matrix


variable {N M : ℕ}

/-! ### Rows of vertical arrows -/

/-- The up arrows between row `j` and row `j + 1`, as a subset of `Fin N`. -/
def stateRows (V : Fin N × Fin M → Bool) : Fin M → Finset (Fin N) :=
  fun j => univ.filter fun i => V (i, j) = true

/-- Vertical edge fields correspond to families of states, one per row. -/
def stateRowsEquiv (N M : ℕ) : (Fin N × Fin M → Bool) ≃ (Fin M → Finset (Fin N)) where
  toFun := stateRows
  invFun x p := decide (p.1 ∈ x p.2)
  left_inv V := by funext p; simp [stateRows]
  right_inv x := by funext j; ext i; simp [stateRows]

theorem decide_mem_stateRows (V : Fin N × Fin M → Bool) (i : Fin N) (j : Fin M) :
    decide (i ∈ stateRows V j) = V (i, j) := by
  simp [stateRows]

/-- `∑ H ∏_j G j (row j of H) = ∏_j ∑_h G j h`. -/
theorem sum_prod_rows (G : Fin M → (Fin N → Bool) → ℝ) :
    ∑ H : Fin N × Fin M → Bool, ∏ j, G j (fun i => H (i, j)) = ∏ j, ∑ h : Fin N → Bool, G j h := by
  let e : (Fin N × Fin M → Bool) ≃ (Fin M → Fin N → Bool) :=
    (Equiv.curry _ _ _).trans (Equiv.piComm _)
  calc ∑ H : Fin N × Fin M → Bool, ∏ j, G j (fun i => H (i, j))
      = ∑ x : Fin M → Fin N → Bool, ∏ j, G j (x j) :=
        Fintype.sum_equiv e _ _ (fun H => rfl)
    _ = ∏ j, ∑ h : Fin N → Bool, G j h := by
        have := Finset.sum_prod_piFinset (univ : Finset (Fin N → Bool)) G
        rwa [Fintype.piFinset_univ] at this

/-- The key decomposition of the sum over arrow configurations into rows. -/
theorem sum_weight_mul (c : ℝ) (Φ : (Fin M → Finset (Fin N)) → ℝ) :
    ∑ ω : ArrowConfig N M, Φ (stateRows ω.vert) * w6V1 c ω =
      ∑ x : Fin M → Finset (Fin N), Φ x * ∏ j, rowSum c (x (prv j)) (x j) := by
  -- the weight as a function of the two fields
  let W : (Fin N × Fin M → Bool) → (Fin N × Fin M → Bool) → ℝ := fun H V =>
    ∏ v : Fin N × Fin M, localWeight 1 1 c (H (prv v.1, v.2)) (H v) (V (v.1, prv v.2)) (V v)
  have h1 : ∀ ω : ArrowConfig N M, Φ (stateRows ω.vert) * w6V1 c ω =
      Φ (stateRows ω.vert) * W ω.horiz ω.vert := fun ω => by
    rw [w6V1_eq_prod]; rfl
  simp_rw [h1]
  refine (Fintype.sum_equiv (ArrowConfig.equivProd N M) _
    (fun p : (Fin N × Fin M → Bool) × (Fin N × Fin M → Bool) => Φ (stateRows p.2) * W p.1 p.2)
    (fun ω => rfl)).trans ?_
  rw [Fintype.sum_prod_type_right]
  -- sum over the horizontal fields for a fixed vertical field
  have h2 : ∀ V : Fin N × Fin M → Bool, ∑ H, W H V =
      ∏ j, rowSum c (stateRows V (prv j)) (stateRows V j) := by
    intro V
    have hW : ∀ H, W H V = ∏ j, (∏ i : Fin N, localWeight 1 1 c (H (prv i, j)) (H (i, j))
        (V (i, prv j)) (V (i, j))) := fun H => Fintype.prod_prod_type_right _
    simp_rw [hW]
    rw [sum_prod_rows (fun j h => ∏ i : Fin N, localWeight 1 1 c (h (prv i)) (h i)
      (V (i, prv j)) (V (i, j)))]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold rowSum rowWeight
    simp_rw [decide_mem_stateRows]
  simp_rw [← Finset.mul_sum, h2]
  exact Fintype.sum_equiv (stateRowsEquiv N M) _ _ (fun V => rfl)

/-- The partition function as a sum over closed chains of states. -/
theorem Z6V1_eq_sum_chain (hN : 0 < N) (c : ℝ) :
    Z6V1 c N M = ∑ x : Fin M → Finset (Fin N), ∏ j, transferMatrix N c (x (prv j)) (x j) := by
  have := sum_weight_mul (N := N) (M := M) c (fun _ => 1)
  simp only [one_mul] at this
  change (∑ ω : ArrowConfig N M, w6V1 c ω) = _
  rw [this]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Finset.prod_congr rfl fun j _ => rowSum_eq_transferMatrix hN c _ _

/-- Reindexing a cyclic product: `∏_j A (x (j - 1)) (x j) = ∏_j A (x j) (x (j + 1))`. -/
theorem prod_prv_eq_prod_nxt {S : Type*} (A : S → S → ℝ) (x : Fin M → S) :
    ∏ j : Fin M, A (x (prv j)) (x j) = ∏ j : Fin M, A (x j) (x (finRotate M j)) := by
  calc ∏ j : Fin M, A (x (prv j)) (x j)
      = ∏ j : Fin M, A (x (prv (finRotate M j))) (x (finRotate M j)) :=
        (Equiv.prod_comp (finRotate M) (fun j => A (x (prv j)) (x j))).symm
    _ = ∏ j : Fin M, A (x j) (x (finRotate M j)) :=
        Finset.prod_congr rfl fun j _ => by simp only [prv, Equiv.symm_apply_apply]

/-- **Proposition 2.1 of the companion paper.** `Z_6V(N, M) = tr (V ^ M)` for `N, M ≥ 1`. -/
theorem Z6V1_eq_trace (hN : 0 < N) (hM : 0 < M) (c : ℝ) :
    Z6V1 c N M = Matrix.trace ((transferMatrix N c) ^ M) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  rw [Z6V1_eq_sum_chain hN, trace_pow_succ_eq_sum_chain]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact prod_prv_eq_prod_nxt (fun a b => transferMatrix N c a b) x


/-- The straight-normalised partition function is exactly a transfer-matrix trace.
The hypotheses are precisely positive torus dimensions; loops at size one are included. -/
theorem rootPartition_one_one_eq_trace (n : ℕ) (c : ℝ) :
    rootPartition 1 1 c n = Matrix.trace ((transferMatrix (n + 1) c) ^ (n + 1)) := by
  rw [rootPartition_eq_Z6V]
  exact Z6V1_eq_trace (Nat.succ_pos n) (Nat.succ_pos n) c

/-- The actual equal-unit root partition function is the unit-parameter trace. -/
theorem rootPartition_unit_eq_trace (n : ℕ) :
    rootPartition 1 1 1 n = Matrix.trace ((transferMatrix (n + 1) 1) ^ (n + 1)) :=
  rootPartition_one_one_eq_trace n 1

/-- Consequently the root ice-state cardinality is the unit transfer-matrix trace. -/
theorem card_iceEnvironment_eq_trace (n : ℕ) :
    (Fintype.card (IceEnvironment (n + 1)) : ℝ) =
      Matrix.trace ((transferMatrix (n + 1) 1) ^ (n + 1)) := by
  rw [← rootPartition_unit_eq_trace, rootPartition_one]

/-- New downstream use: the weighted-root expectation has the trace as its exact normaliser. -/
theorem weightedExpectation_one_one_eq_trace_quotient (n : ℕ) (c : ℝ)
    (f : IceEnvironment (n + 1) → ℝ) :
    weightedExpectation 1 1 c n f =
      (∑ ω, rootIceWeight 1 1 c n ω * f ω) /
        Matrix.trace ((transferMatrix (n + 1) c) ^ (n + 1)) := by
  rw [weightedExpectation_eq_quotient, rootPartition_one_one_eq_trace]

end
end SquareIce.Environment.Torus.SixVertexRowTrace
