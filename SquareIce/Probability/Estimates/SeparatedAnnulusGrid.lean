import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Separating classes for the annular grid

We count the tiles and prove disjointness of the enlarged boxes in each
of the twenty-five classes used in DKKLM, arXiv:2603.06268v1, (344).
The integer indices describe the lower-left corners of the tiles.
-/

open Set

namespace SquareIce.SeparatedAnnulusGrid

private noncomputable def indexSquare (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Ico (-(m : ℤ)) (m : ℤ)

/-- The square annulus formed by removing the `4m`-by-`4m` square
of tiles from the `6m`-by-`6m` square. -/
noncomputable def annulusGrid (m : ℕ) : Finset (ℤ × ℤ) :=
  indexSquare (3 * m) \ indexSquare (2 * m)

/-- The two outer index inequalities and exclusion of the inner square
characterize membership in the annular grid. -/
theorem mem_annulusGrid_iff {m : ℕ} {u : ℤ × ℤ} :
    u ∈ annulusGrid m ↔
      (u.1 ∈ Finset.Ico (-(3 * (m : ℤ))) (3 * (m : ℤ)) ∧
        u.2 ∈ Finset.Ico (-(3 * (m : ℤ))) (3 * (m : ℤ))) ∧
      ¬ (u.1 ∈ Finset.Ico (-(2 * (m : ℤ))) (2 * (m : ℤ)) ∧
        u.2 ∈ Finset.Ico (-(2 * (m : ℤ))) (2 * (m : ℤ))) := by
  simp only [annulusGrid, indexSquare, Finset.mem_sdiff, Finset.mem_product,
    Nat.cast_mul, Nat.cast_ofNat]

private theorem indexSquare_subset {m n : ℕ} (h : m ≤ n) :
    indexSquare m ⊆ indexSquare n := by
  unfold indexSquare
  have hi : Finset.Ico (-(m : ℤ)) (m : ℤ) ⊆ Finset.Ico (-(n : ℤ)) (n : ℤ) := by
    intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  exact Finset.product_subset_product hi hi

private theorem card_indexSquare (m : ℕ) :
    (indexSquare m).card = (2 * m) ^ 2 := by
  rw [indexSquare, Finset.card_product, Int.card_Ico, ← pow_two]
  congr 1
  omega

/-- For `m = 2^k` the grid has `20 * 2^(2*k)` tiles, as in the proof of
DKKLM Theorem 19.7. -/
theorem card_annulusGrid (m : ℕ) :
    (annulusGrid m).card = 20 * m ^ 2 := by
  rw [annulusGrid, Finset.card_sdiff_of_subset (indexSquare_subset (by omega)),
    card_indexSquare, card_indexSquare]
  have h₁ : (2 * (3 * m)) ^ 2 = 36 * m ^ 2 := by ring
  have h₂ : (2 * (2 * m)) ^ 2 = 16 * m ^ 2 := by ring
  rw [h₁, h₂]
  omega

/-- Classes obtained by reducing each tile index modulo five. -/
def gridClass (u : ℤ × ℤ) : ZMod 5 × ZMod 5 := (u.1, u.2)

/-- There are twenty-five separating classes. -/
theorem card_gridClass : Fintype.card (ZMod 5 × ZMod 5) = 25 := by
  simp [Fintype.card_prod, ZMod.card]

/-- The centre of a tile of side length `2 * a`. -/
def gridCentre (x : ℝ × ℝ) (a : ℝ) (u : ℤ × ℤ) : ℝ × ℝ :=
  (x.1 + (2 * (u.1 : ℝ) + 1) * a, x.2 + (2 * (u.2 : ℝ) + 1) * a)

/-- The closed square of radius `2 * a` around the tile centre. -/
def enlargedGridBox (x : ℝ × ℝ) (a : ℝ) (u : ℤ × ℤ) : Set (ℝ × ℝ) :=
  {z | |z.1 - (gridCentre x a u).1| ≤ 2 * a ∧ |z.2 - (gridCentre x a u).2| ≤ 2 * a}

private theorem coordinate_separation {a b : ℤ}
    (h : (a : ZMod 5) = (b : ZMod 5)) (hab : a ≠ b) :
    5 ≤ b - a ∨ b - a ≤ -5 := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b 5).mp h
  omega

private theorem equal_of_common_coordinate {a x z : ℝ} (ha : 0 < a) {u v : ℤ}
    (hc : (u : ZMod 5) = (v : ZMod 5))
    (hu : |z - (x + (2 * (u : ℝ) + 1) * a)| ≤ 2 * a)
    (hv : |z - (x + (2 * (v : ℝ) + 1) * a)| ≤ 2 * a) : u = v := by
  by_contra hne
  rcases coordinate_separation hc hne with hp | hn
  · have hi : (5 : ℝ) ≤ (v : ℝ) - (u : ℝ) := by exact_mod_cast hp
    have hmul := mul_le_mul_of_nonneg_right hi ha.le
    linarith [(abs_le.mp hu).2, (abs_le.mp hv).1]
  · have hi : (v : ℝ) - (u : ℝ) ≤ -5 := by exact_mod_cast hn
    have hmul := mul_le_mul_of_nonneg_right hi ha.le
    linarith [(abs_le.mp hu).1, (abs_le.mp hv).2]

/-- Two different tile centres in the same class have disjoint enlarged
closed squares. -/
theorem disjoint_enlargedGridBox_of_gridClass_eq {x : ℝ × ℝ} {a : ℝ} (ha : 0 < a)
    {u v : ℤ × ℤ} (hclass : gridClass u = gridClass v) (hne : u ≠ v) :
    Disjoint (enlargedGridBox x a u) (enlargedGridBox x a v) := by
  refine Set.disjoint_left.mpr fun z hu hv => hne (Prod.ext ?_ ?_)
  · exact equal_of_common_coordinate ha (congrArg Prod.fst hclass) hu.1 hv.1
  · exact equal_of_common_coordinate ha (congrArg Prod.snd hclass) hu.2 hv.2

private theorem coordinate_mem_large_square {a x z : ℝ} (ha : 0 ≤ a)
    {m : ℕ} {i : ℤ} (hlo : -(3 * (m : ℤ)) ≤ i) (hhi : i < 3 * (m : ℤ))
    (hz : |z - (x + (2 * (i : ℝ) + 1) * a)| ≤ 2 * a) :
    |z - x| ≤ (6 * (m : ℝ) + 1) * a := by
  have hlor : -(3 * (m : ℝ)) ≤ (i : ℝ) := by exact_mod_cast hlo
  have hhir : (i : ℝ) ≤ 3 * (m : ℝ) - 1 := by
    exact_mod_cast (show i ≤ 3 * (m : ℤ) - 1 by omega)
  have hla := mul_le_mul_of_nonneg_right hlor ha
  have hha := mul_le_mul_of_nonneg_right hhir ha
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hz).1], by linarith [(abs_le.mp hz).2]⟩

/-- An enlarged box extends at most one half tile width beyond the outer
boundary of the tiled square. -/
theorem enlargedGridBox_subset_square {x : ℝ × ℝ} {a : ℝ} (ha : 0 ≤ a)
    {m : ℕ} {u : ℤ × ℤ} (hu : u ∈ annulusGrid m) :
    enlargedGridBox x a u ⊆
      {z | max |z.1 - x.1| |z.2 - x.2| ≤ (6 * (m : ℝ) + 1) * a} := by
  obtain ⟨h₁, h₂⟩ := (mem_annulusGrid_iff.mp hu).1
  intro z hz
  exact max_le_iff.mpr ⟨coordinate_mem_large_square ha
      (Finset.mem_Ico.mp h₁).1 (Finset.mem_Ico.mp h₁).2 hz.1,
    coordinate_mem_large_square ha (Finset.mem_Ico.mp h₂).1 (Finset.mem_Ico.mp h₂).2 hz.2⟩

/-- Each enlarged square stays strictly inside the original outer square.
In the annular grid construction the original inner radius is `4 * m * a`
and the original outer radius is twice as large. -/
theorem enlargedGridBox_subset_large_square {x : ℝ × ℝ} {a : ℝ} (ha : 0 < a)
    {m : ℕ} (hm : 0 < m) {u : ℤ × ℤ} (hu : u ∈ annulusGrid m) :
    enlargedGridBox x a u ⊆ {z | max |z.1 - x.1| |z.2 - x.2| < 8 * (m : ℝ) * a} := by
  intro z hz
  have hle : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact (enlargedGridBox_subset_square ha.le hu hz).trans_lt
    (mul_lt_mul_of_pos_right (by linarith) ha)

end SquareIce.SeparatedAnnulusGrid
