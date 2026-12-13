import SquareIce.Probability.Estimates.SeparatedAnnulusGrid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option warningAsError true

/-!
# Tile visits by an annular crossing

Work on the one-path geometric assertion in the proof of DKKLM
(arXiv:2603.06268v1, Figure 19 and (343)).
-/

open scoped BigOperators Classical
open Set

namespace SquareIce.SeparatedAnnulusGrid

/-- A half-open tile of side length `2 * a`. The convention gives a
unique tile along shared sides. -/
def gridTile (x : ℝ × ℝ) (a : ℝ) (u : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Ico (x.1 + 2 * (u.1 : ℝ) * a) (x.1 + 2 * ((u.1 : ℝ) + 1) * a) ×ˢ
    Set.Ico (x.2 + 2 * (u.2 : ℝ) * a) (x.2 + 2 * ((u.2 : ℝ) + 1) * a)

private theorem coordinate_mem_floor_tile {x z a : ℝ} (ha : 0 < a) :
    z ∈ Set.Ico (x + 2 * (⌊(z - x) / (2 * a)⌋ : ℝ) * a)
      (x + 2 * ((⌊(z - x) / (2 * a)⌋ : ℝ) + 1) * a) := by
  have hp : 0 < 2 * a := by positivity
  have hlo := (le_div_iff₀ hp).mp (Int.floor_le ((z - x) / (2 * a)))
  have hhi := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((z - x) / (2 * a)))
  constructor <;> linarith

private theorem index_mem_of_point_mem_outer {x z a : ℝ} (ha : 0 < a)
    {m : ℕ} {u : ℤ} (hz : |z - x| < 6 * (m : ℝ) * a)
    (hu : z ∈ Set.Ico (x + 2 * (u : ℝ) * a) (x + 2 * ((u : ℝ) + 1) * a)) :
    u ∈ Finset.Ico (-(3 * (m : ℤ))) (3 * (m : ℤ)) := by
  have hab := abs_lt.mp hz
  refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
  · by_contra! h
    have ho : u + 1 ≤ -(3 * (m : ℤ)) := by omega
    have hor : (u : ℝ) + 1 ≤ -(3 * (m : ℝ)) := by exact_mod_cast ho
    have hr := mul_le_mul_of_nonneg_right hor ha.le
    linarith [hu.2, hab.1]
  · by_contra! h
    have hr' : 3 * (m : ℝ) ≤ (u : ℝ) := by exact_mod_cast h
    have hr := mul_le_mul_of_nonneg_right hr' ha.le
    linarith [hu.1, hab.2]

private theorem abs_sub_le_of_mem_inner {x z a : ℝ} (ha : 0 < a)
    {m : ℕ} {u : ℤ} (hu : u ∈ Finset.Ico (-(2 * (m : ℤ))) (2 * (m : ℤ)))
    (hz : z ∈ Set.Ico (x + 2 * (u : ℝ) * a) (x + 2 * ((u : ℝ) + 1) * a)) :
    |z - x| ≤ 4 * (m : ℝ) * a := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hu
  have hlor : -(2 * (m : ℝ)) ≤ (u : ℝ) := by exact_mod_cast hlo
  have hhir : (u : ℝ) + 1 ≤ 2 * (m : ℝ) := by
    exact_mod_cast (show u + 1 ≤ 2 * (m : ℤ) by omega)
  have hl := mul_le_mul_of_nonneg_right hlor ha.le
  have hh := mul_le_mul_of_nonneg_right hhir ha.le
  exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- A point strictly between the inner and outer radii lies in a tile of
the annular grid. -/
theorem exists_gridTile_of_radius {x z : ℝ × ℝ} {a : ℝ} (ha : 0 < a) {m : ℕ}
    (hlo : 4 * (m : ℝ) * a < dist z x) (hhi : dist z x < 6 * (m : ℝ) * a) :
    ∃ u : annulusGrid m, z ∈ gridTile x a u.1 := by
  let u : ℤ × ℤ := (⌊(z.1 - x.1) / (2 * a)⌋, ⌊(z.2 - x.2) / (2 * a)⌋)
  have htile : z ∈ gridTile x a u := ⟨coordinate_mem_floor_tile ha, coordinate_mem_floor_tile ha⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hlo hhi
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hhi
  have hp₁ := index_mem_of_point_mem_outer ha h₁ htile.1
  have hp₂ := index_mem_of_point_mem_outer ha h₂ htile.2
  have hu : u ∈ annulusGrid m := by
    rw [mem_annulusGrid_iff]
    refine ⟨⟨hp₁, hp₂⟩, ?_⟩
    rintro ⟨hi₁, hi₂⟩
    exact (not_le_of_gt hlo) (max_le_iff.mpr
      ⟨abs_sub_le_of_mem_inner ha hi₁ htile.1, abs_sub_le_of_mem_inner ha hi₂ htile.2⟩)
  exact ⟨⟨u, hu⟩, htile⟩

theorem dist_gridCentre_le_of_mem_gridTile {x z : ℝ × ℝ} {a : ℝ} {u : ℤ × ℤ}
    (hz : z ∈ gridTile x a u) : dist z (gridCentre x a u) ≤ a := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  exact ⟨abs_le.mpr ⟨by dsimp [gridCentre]; linarith [hz.1.1],
      by dsimp [gridCentre]; linarith [hz.1.2]⟩,
    abs_le.mpr ⟨by dsimp [gridCentre]; linarith [hz.2.1],
      by dsimp [gridCentre]; linarith [hz.2.2]⟩⟩

private theorem dist_lt_of_mem_same_tile {x z w : ℝ × ℝ} {a : ℝ} {u : ℤ × ℤ}
    (hz : z ∈ gridTile x a u) (hw : w ∈ gridTile x a u) :
    dist z w < 2 * a := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
  exact ⟨abs_lt.mpr ⟨by linarith [hz.1.1, hw.1.2], by linarith [hz.1.2, hw.1.1]⟩,
    abs_lt.mpr ⟨by linarith [hz.2.1, hw.2.2], by linarith [hz.2.2, hw.2.1]⟩⟩

/-- A continuous path has distinct tiles at the specified radial levels,
which are spaced by one tile width. -/
theorem exists_injective_gridTile_hits_at_radii {x : ℝ × ℝ} {a : ℝ} (ha : 0 < a) {m : ℕ}
    (γ : ℝ → ℝ × ℝ) (hγ : ContinuousOn γ (Set.Icc 0 1))
    (hstart : dist (γ 0) x ≤ (4 * (m : ℝ) + 1) * a)
    (hend : (6 * (m : ℝ) - 1) * a ≤ dist (γ 1) x) :
    ∃ u : Fin m ↪ annulusGrid m, ∃ t : Fin m → ℝ,
      ∀ i, t i ∈ Set.Icc 0 1 ∧ γ (t i) ∈ gridTile x a (u i).1 ∧
        dist (γ (t i)) x = (4 * (m : ℝ) + 2 * (i : ℝ) + 1) * a := by
  let radius (i : Fin m) : ℝ := (4 * (m : ℝ) + 2 * (i : ℝ) + 1) * a
  have hcont : ContinuousOn (fun t => dist (γ t) x) (Set.Icc 0 1) :=
    continuous_dist.comp_continuousOn (hγ.prodMk continuousOn_const)
  have hh (i : Fin m) : ∃ t ∈ Set.Icc (0 : ℝ) 1, dist (γ t) x = radius i := by
    apply intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont
    have hi : (i : ℝ) + 1 ≤ m := by
      exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hi₀ : 0 ≤ (i : ℝ) := Nat.cast_nonneg i.val
    have hl : 4 * (m : ℝ) + 1 ≤ 4 * (m : ℝ) + 2 * (i : ℝ) + 1 := by linarith
    have hu : 4 * (m : ℝ) + 2 * (i : ℝ) + 1 ≤ 6 * (m : ℝ) - 1 := by linarith
    exact ⟨hstart.trans (mul_le_mul_of_nonneg_right hl ha.le),
      (mul_le_mul_of_nonneg_right hu ha.le).trans hend⟩
  choose t ht hrad using hh
  have htile (i : Fin m) : ∃ u : annulusGrid m, γ (t i) ∈ gridTile x a u.1 := by
    have hi : (i : ℝ) + 1 ≤ m := by
      exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hi₀ : 0 ≤ (i : ℝ) := Nat.cast_nonneg i.val
    have hl : 4 * (m : ℝ) < 4 * (m : ℝ) + 2 * (i : ℝ) + 1 := by linarith
    have hu : 4 * (m : ℝ) + 2 * (i : ℝ) + 1 < 6 * (m : ℝ) := by linarith
    apply exists_gridTile_of_radius ha
    · rw [hrad i]
      exact mul_lt_mul_of_pos_right hl ha
    · rw [hrad i]
      exact mul_lt_mul_of_pos_right hu ha
  choose u hu using htile
  have horder {i j : Fin m} (hij : i < j) : u i ≠ u j := by
    intro huv
    have hsame : γ (t j) ∈ gridTile x a (u i).1 := huv.symm ▸ hu j
    have hsmall := dist_lt_of_mem_same_tile hsame (hu i)
    have hd := dist_triangle (γ (t j)) (γ (t i)) x
    rw [hrad i, hrad j] at hd
    have hij' : (i : ℝ) + 1 ≤ j := by
      exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hij)
    have hsep : radius i + 2 * a ≤ radius j := by dsimp only [radius]; nlinarith
    linarith
  exact ⟨⟨u, fun i j h => by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact False.elim (horder hlt h)
    · exact heq
    · exact False.elim (horder hgt h.symm)⟩, t, fun i => ⟨ht i, hu i, hrad i⟩⟩

/-- A continuous path joining the inner and outer parts of this annulus
visits at least `m` distinct tiles. -/
theorem exists_injective_gridTile_hits {x : ℝ × ℝ} {a : ℝ} (ha : 0 < a) {m : ℕ}
    (γ : ℝ → ℝ × ℝ) (hγ : ContinuousOn γ (Set.Icc 0 1))
    (hstart : dist (γ 0) x ≤ (4 * (m : ℝ) + 1) * a)
    (hend : (6 * (m : ℝ) - 1) * a ≤ dist (γ 1) x) :
    ∃ u : Fin m ↪ annulusGrid m, ∃ t : Fin m → ℝ,
      ∀ i, t i ∈ Set.Icc 0 1 ∧ γ (t i) ∈ gridTile x a (u i).1 := by
  obtain ⟨u, t, ht⟩ := exists_injective_gridTile_hits_at_radii ha γ hγ hstart hend
  exact ⟨u, t, fun i => ⟨(ht i).1, (ht i).2.1⟩⟩

/-- Omitting the first two radial levels leaves `m - 2` distinct tiles.
Their local inner squares of radius `a + 1` stay strictly between the
global clipped radii `4 * m * a + 1` and `8 * m * a - 1`. -/
theorem exists_injective_gridTile_hits_between_clipped_radii {x : ℝ × ℝ}
    {a : ℝ} (ha : 2 ≤ a) {m : ℕ} (hm : 2 ≤ m)
    (γ : ℝ → ℝ × ℝ) (hγ : ContinuousOn γ (Set.Icc 0 1))
    (hstart : dist (γ 0) x = 4 * (m : ℝ) * a + 1)
    (hend : dist (γ 1) x = 8 * (m : ℝ) * a - 1) :
    ∃ u : Fin (m - 2) ↪ annulusGrid m, ∃ t : Fin (m - 2) → ℝ,
      ∀ i, t i ∈ Set.Icc 0 1 ∧ γ (t i) ∈ gridTile x a (u i).1 ∧
        Metric.closedBall (gridCentre x a (u i).1) (a + 1) ⊆
          {z | 4 * (m : ℝ) * a + 1 < dist z x ∧ dist z x < 8 * (m : ℝ) * a - 1} := by
  have ha' : 0 < a := by linarith
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have haend : (6 * (m : ℝ) - 1) * a ≤ dist (γ 1) x := by
    rw [hend]
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr ha)]
  obtain ⟨u, t, h⟩ := exists_injective_gridTile_hits_at_radii ha' γ hγ
    (by rw [hstart]; nlinarith) haend
  let skip : Fin (m - 2) ↪ Fin m :=
    ⟨fun i => ⟨i.val + 2, by have hi := i.isLt; omega⟩,
      fun i j hij => Fin.ext (by have he := congrArg Fin.val hij; dsimp at he; omega)⟩
  refine ⟨skip.trans u, t ∘ skip, fun i => ⟨(h (skip i)).1, (h (skip i)).2.1, ?_⟩⟩
  intro z hz
  let c := gridCentre x a (u (skip i)).1
  have hz' : dist z c ≤ a + 1 := hz
  have hvisit : dist (γ (t (skip i))) c ≤ a :=
    dist_gridCentre_le_of_mem_gridTile (h (skip i)).2.1
  have hlower : dist (γ (t (skip i))) x ≤ a + (a + 1) + dist z x := by
    calc
      _ ≤ dist (γ (t (skip i))) c + dist c x := dist_triangle _ _ _
      _ ≤ a + (dist c z + dist z x) := add_le_add hvisit (dist_triangle _ _ _)
      _ ≤ _ := by rw [dist_comm c z]; linarith
  rw [(h (skip i)).2.2] at hlower
  have hn : 2 ≤ (skip i).val := by change 2 ≤ i.val + 2; omega
  have hskip : (2 : ℝ) ≤ (skip i : ℝ) := by exact_mod_cast hn
  refine ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hskip) ha'.le], ?_⟩
  have hzbox : z ∈ enlargedGridBox x a (u (skip i)).1 := by
    have hout : dist z c ≤ 2 * a := hz'.trans (by linarith)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hout
    exact hout
  have hupper : max |z.1 - x.1| |z.2 - x.2| ≤ (6 * (m : ℝ) + 1) * a :=
    enlargedGridBox_subset_square ha'.le (u (skip i)).2 hzbox
  rw [← Real.dist_eq, ← Real.dist_eq, ← Prod.dist_eq] at hupper
  nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr ha)]

/-- Counting incidences in the opposite order preserves all visits when
each member of a family selects distinct tiles. -/
theorem sum_card_visiting_paths {T : Type*} [Fintype T] {n m : ℕ}
    (selected : Fin n → Fin m ↪ T) :
    (∑ u : T, (Finset.univ.filter (fun j : Fin n => u ∈ Set.range (selected j))).card) =
      n * m := by
  classical
  calc
    _ = ∑ u : T, ∑ j : Fin n, if u ∈ Set.range (selected j) then (1 : ℕ) else 0 := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ j : Fin n, ∑ u : T, if u ∈ Set.range (selected j) then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ j : Fin n, (Finset.univ.map (selected j)).card := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      congr 1
      ext u
      simp
    _ = _ := by simp [Finset.card_map]

end SquareIce.SeparatedAnnulusGrid
