import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

set_option warningAsError true

/-!
# Finite six-vertex transfer matrices

We keep the explicit interlacing matrix and its sector restrictions in a
module that depends only on Mathlib. The row-sum and torus partition proofs
remain in `SixVertexRowTrace` and `SixVertexSectorTrace`.

The interlacing definitions and entry proofs are adapted from the Apache-2.0
PottsDiscontinuity-lean sources at commit
435fb57856860eda7a65c8fec9e5fb29eff2b46b. The sector spectral definitions are
unchanged project declarations moved from `SixVertexSectorTrace`.
-/

open Finset Matrix
open scoped BigOperators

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

/-- Row states with exactly `k` up arrows. -/
abbrev RowSector (N k : ℕ) := {x : Finset (Fin N) // x.card = k}

/-- The block of the transfer matrix with `k` up arrows. -/
def sectorTransferMatrix (N k : ℕ) (c : ℝ) : Matrix (RowSector N k) (RowSector N k) ℝ :=
  (transferMatrix N c).submatrix Subtype.val Subtype.val

theorem rowSector_nonempty {N k : ℕ} (hk : k ≤ N) : Nonempty (RowSector N k) := by
  obtain ⟨x, _, hx⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
    (by simpa using hk)
  exact ⟨⟨x, hx⟩⟩

theorem sectorTransferMatrix_isHermitian (N k : ℕ) (c : ℝ) :
    (sectorTransferMatrix N k c).IsHermitian :=
  (transferMatrix_isHermitian (N := N) (c := c)).submatrix Subtype.val

/-- The largest absolute eigenvalue of the nonempty sector block. -/
def sectorSpectralRadius (N k : ℕ) (c : ℝ) [Nonempty (RowSector N k)] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => |(sectorTransferMatrix_isHermitian N k c).eigenvalues i|


end
end SquareIce.Environment.Torus.SixVertexRowTrace
