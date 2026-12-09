import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option warningAsError true

/-!
# Easy crossings of the four DKKLM radial cells

This file proves the deterministic geometric step in DKKLM (338)--(339).
Balls are square (`ℓ∞`) balls, as in (278)--(280).  A continuous arm from the
inner square to the boundary of the square of twice the radius has a subpath
which crosses one of the four rotated rectangles in its easy direction.
The arm and its selected subpath need not be simple and may backtrack.

The proof first hits the boundary of the square of radius `7*r/4`.  On the
open time interval before that hit, the transverse coordinate is strictly
bounded by `7*r/4`.  A last-contact/first-contact segment between the
longitudinal levels `5*r/4` and `6*r/4` removes all backtracking.

The geometrical statements below are independent of probability.  The set
`S` plays the role of a percolation configuration and is retained on every
point of the selected subpath.  No RSW estimate, signed-circuit theorem,
high-height estimate, or DKKLM (331) is asserted.

Source (mathematics only, no code reused):
DKKLM, arXiv:2603.06268v1, (278)--(283) and Lemma 19.5, (338)--(339).
-/

open Set Topology

namespace SquareIce.TorusLimit.DKKLMAuxiliary.RadialCellCrossing

/-- The radius in the square (`ℓ∞`) norm on `ℝ × ℝ`. -/
def supRadius (z : ℝ × ℝ) : ℝ := max |z.1| |z.2|

/-- The square of a given radius and centre. -/
def supBall (x : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {p | supRadius (p - x) ≤ r}

/-- The boundary of a square of a given radius and centre. -/
def supSphere (x : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {p | supRadius (p - x) = r}

/-- A continuous real function has a first hit of a closed level between an
initial strict sublevel and a final superlevel. -/
theorem exists_firstHit {f : ℝ → ℝ} {a b q : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hab : a ≤ b) (ha : f a < q) (hb : q ≤ f b) :
    ∃ T ∈ Icc a b, f T = q ∧ ∀ t ∈ Ico a T, f t < q := by
  let S : Set ℝ := Icc a b ∩ f ⁻¹' (Ici q)
  have hSclosed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hScompact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hSclosed inter_subset_left
  have hSne : S.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb⟩
  obtain ⟨T, ⟨hTab, hTq⟩, hTmin⟩ := hScompact.exists_isMinOn hSne continuousOn_id
  refine ⟨T, hTab, ?_, ?_⟩
  · apply le_antisymm _ hTq
    by_contra hnot
    have hqT : q < f T := lt_of_not_ge hnot
    have haT : a < T := by
      apply lt_of_le_of_ne hTab.1
      intro heq
      subst T
      exact (not_le_of_gt ha) hTq
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Ioo haT.le
      (hf.mono (Icc_subset_Icc_right hTab.2))
      (show q ∈ Ioo (f a) (f T) from ⟨ha, hqT⟩)
    have hsS : s ∈ S := ⟨⟨hs.1.le, hs.2.le.trans hTab.2⟩, hfs.ge⟩
    exact (not_le_of_gt hs.2) (hTmin hsS)
  · intro t ht
    by_contra hnot
    have htq : q ≤ f t := le_of_not_gt hnot
    have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hTab.2⟩, htq⟩
    exact (not_le_of_gt ht.2) (hTmin htS)

/-- A continuous real function has a last visit to the closed sublevel set
before a strict superlevel endpoint. -/
theorem exists_lastLower {f : ℝ → ℝ} {a b q : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hab : a ≤ b) (ha : f a ≤ q) (hb : q < f b) :
    ∃ T ∈ Icc a b, f T = q ∧ ∀ t ∈ Ioc T b, q < f t := by
  let S : Set ℝ := Icc a b ∩ f ⁻¹' (Iic q)
  have hSclosed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hScompact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hSclosed inter_subset_left
  have hSne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  obtain ⟨T, ⟨hTab, hTq⟩, hTmax⟩ := hScompact.exists_isMaxOn hSne continuousOn_id
  refine ⟨T, hTab, ?_, ?_⟩
  · apply le_antisymm hTq
    by_contra hnot
    have hqT : f T < q := lt_of_not_ge hnot
    have hTb : T < b := by
      apply lt_of_le_of_ne hTab.2
      intro heq
      subst T
      exact (not_le_of_gt hb) hTq
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Ioo hTb.le
      (hf.mono (Icc_subset_Icc_left hTab.1))
      (show q ∈ Ioo (f T) (f b) from ⟨hqT, hb⟩)
    have hsS : s ∈ S := ⟨⟨hTab.1.trans hs.1.le, hs.2.le⟩, hfs.le⟩
    exact (not_le_of_gt hs.1) (hTmax hsS)
  · intro t ht
    by_contra hnot
    have htq : f t ≤ q := le_of_not_gt hnot
    have htS : t ∈ S := ⟨⟨hTab.1.trans ht.1.le, ht.2⟩, htq⟩
    exact (not_le_of_gt ht.1) (hTmax htS)

/-- Extract a clean increasing crossing of two levels.  Longitudinal
backtracking is removed by taking the last lower contact before the first
upper contact. -/
theorem exists_cleanCrossing {f : ℝ → ℝ} {T a b : ℝ}
    (hf : ContinuousOn f (Icc 0 T))
    (hT : 0 ≤ T) (hab : a < b) (hf0 : f 0 < a) (hfT : b < f T) :
    ∃ s t, 0 ≤ s ∧ s < t ∧ t ≤ T ∧ f s = a ∧ f t = b ∧
      ∀ u ∈ Icc s t, f u ∈ Icc a b := by
  obtain ⟨t, htT, hft, hbefore⟩ := exists_firstHit hf hT
    (hf0.trans hab) hfT.le
  obtain ⟨s, hs0t, hfs, hafter⟩ := exists_lastLower
    (hf.mono (Icc_subset_Icc_right htT.2)) htT.1
    hf0.le (by simpa [hft] using hab)
  have hst : s < t := by
    apply lt_of_le_of_ne hs0t.2
    intro heq
    subst s
    rw [hft] at hfs
    exact hab.ne hfs.symm
  refine ⟨s, t, hs0t.1, hst, htT.2, hfs, hft, ?_⟩
  intro u hu
  constructor
  · rcases eq_or_lt_of_le hu.1 with rfl | hsu
    · exact hfs.ge
    · exact (hafter u ⟨hsu, hu.2⟩).le
  · rcases eq_or_lt_of_le hu.2 with rfl | hut
    · exact hft.le
    · exact (hbefore u ⟨hs0t.1.trans hu.1, hut⟩).le

/-- Quarter-turn coordinate frames.  Applying `quarterTurn d` to the
coordinates relative to the centre puts the `d`-th rotated cell in the
standard horizontal position. -/
def quarterTurn (d : Fin 4) (z : ℝ × ℝ) : ℝ × ℝ :=
  match d with
  | 0 => z
  | 1 => (z.2, -z.1)
  | 2 => (-z.1, -z.2)
  | 3 => (-z.2, z.1)

@[simp] theorem supRadius_quarterTurn (d : Fin 4) (z : ℝ × ℝ) :
    supRadius (quarterTurn d z) = supRadius z := by
  fin_cases d <;> simp [quarterTurn, supRadius, max_comm]

/-- Every quarter-turn is continuous. -/
theorem continuous_quarterTurn (d : Fin 4) : Continuous (quarterTurn d) := by
  fin_cases d
  · change Continuous (fun z : ℝ × ℝ => z)
    fun_prop
  · change Continuous (fun z : ℝ × ℝ => (z.2, -z.1))
    fun_prop
  · change Continuous (fun z : ℝ × ℝ => (-z.1, -z.2))
    fun_prop
  · change Continuous (fun z : ℝ × ℝ => (-z.2, z.1))
    fun_prop

/-- The square radius is continuous. -/
theorem continuous_supRadius : Continuous supRadius := by
  unfold supRadius
  fun_prop

/-- The first coordinate is bounded by the square radius. -/
theorem fst_le_supRadius (z : ℝ × ℝ) : z.1 ≤ supRadius z :=
  (le_abs_self z.1).trans (le_max_left _ _)

/-- The absolute second coordinate is bounded by the square radius. -/
theorem abs_snd_le_supRadius (z : ℝ × ℝ) : |z.2| ≤ supRadius z :=
  le_max_right _ _

/-- One of the four coordinate frames puts a longest signed coordinate first,
with positive sign. -/
theorem exists_quarterTurn_fst_eq_supRadius (z : ℝ × ℝ) :
    ∃ d : Fin 4, (quarterTurn d z).1 = supRadius z := by
  unfold supRadius
  rcases le_total |z.2| |z.1| with hyx | hxy
  · rw [max_eq_left hyx]
    by_cases hx : 0 ≤ z.1
    · exact ⟨0, by simp [quarterTurn, abs_of_nonneg hx]⟩
    · have hx' : z.1 < 0 := lt_of_not_ge hx
      exact ⟨2, by simp [quarterTurn, abs_of_neg hx']⟩
  · rw [max_eq_right hxy]
    by_cases hy : 0 ≤ z.2
    · exact ⟨1, by simp [quarterTurn, abs_of_nonneg hy]⟩
    · have hy' : z.2 < 0 := lt_of_not_ge hy
      exact ⟨3, by simp [quarterTurn, abs_of_neg hy']⟩

/-- The `d`-th rotated DKKLM rectangle in coordinates relative to its centre.
At `d = 0` this is exactly `[5*r/4,6*r/4] × [-7*r/4,7*r/4]`. -/
def radialCell (x : ℝ × ℝ) (r : ℝ) (d : Fin 4) : Set (ℝ × ℝ) :=
  {p | (quarterTurn d (p - x)).1 ∈ Icc (5 * r / 4) (6 * r / 4) ∧
    |(quarterTurn d (p - x)).2| ≤ 7 * r / 4}

/-- An easy crossing of the `d`-th rotated cell by a subpath, with its whole
range contained in both `S` and the cell.  The two endpoint equalities put the
endpoints on the two easy sides. -/
def EasyCrossingWithin (S : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ)
    (x : ℝ × ℝ) (r : ℝ) (d : Fin 4) : Prop :=
  ∃ s t : ℝ, s ∈ Icc 0 1 ∧ t ∈ Icc 0 1 ∧ s < t ∧
    (quarterTurn d (γ s - x)).1 = 5 * r / 4 ∧
    (quarterTurn d (γ t - x)).1 = 6 * r / 4 ∧
    ∀ u ∈ Icc s t, γ u ∈ S ∩ radialCell x r d

/-- A continuous arm in `S`, from the inner square to the boundary of the
square of twice the radius. -/
def IsRadialArm (S : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ)
    (x : ℝ × ℝ) (r : ℝ) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ γ 0 ∈ supBall x r ∧ γ 1 ∈ supSphere x (2 * r) ∧
    ∀ t ∈ Icc 0 1, γ t ∈ S

/-- **Four-cell radial-arm decomposition.**  Every continuous arm in `S`
contains an easy crossing of one of the four DKKLM cells, also in `S`.
No simplicity, monotonicity, or absence of backtracking is required. -/
theorem IsRadialArm.exists_easyCrossingWithin {S : Set (ℝ × ℝ)}
    {γ : ℝ → ℝ × ℝ} {x : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (arm : IsRadialArm S γ x r) : ∃ d : Fin 4, EasyCrossingWithin S γ x r d := by
  rcases arm with ⟨hγ, h0, h1, hS⟩
  change supRadius (γ 0 - x) ≤ r at h0
  change supRadius (γ 1 - x) = 2 * r at h1
  let ρ : ℝ → ℝ := fun t => supRadius (γ t - x)
  have hρ : ContinuousOn ρ (Icc 0 1) :=
    continuous_supRadius.comp_continuousOn (hγ.sub continuousOn_const)
  have h0q : ρ 0 < 7 * r / 4 := by
    change supRadius (γ 0 - x) < 7 * r / 4
    nlinarith
  have h1q : 7 * r / 4 ≤ ρ 1 := by
    change 7 * r / 4 ≤ supRadius (γ 1 - x)
    rw [h1]
    nlinarith
  obtain ⟨T, hT01, hρT, hbefore⟩ := exists_firstHit hρ (by norm_num) h0q h1q
  obtain ⟨d, hd⟩ := exists_quarterTurn_fst_eq_supRadius (γ T - x)
  change (quarterTurn d (γ T - x)).1 = ρ T at hd
  rw [hρT] at hd
  let f : ℝ → ℝ := fun t => (quarterTurn d (γ t - x)).1
  have hf : ContinuousOn f (Icc 0 1) := continuous_fst.comp_continuousOn
    ((continuous_quarterTurn d).comp_continuousOn (hγ.sub continuousOn_const))
  have hf0ρ : f 0 ≤ ρ 0 := by
    change (quarterTurn d (γ 0 - x)).1 ≤ supRadius (γ 0 - x)
    rw [← supRadius_quarterTurn]
    exact fst_le_supRadius _
  have hf0 : f 0 < 5 * r / 4 := by
    change f 0 ≤ supRadius (γ 0 - x) at hf0ρ
    nlinarith
  have hfT : 6 * r / 4 < f T := by
    change 6 * r / 4 < (quarterTurn d (γ T - x)).1
    rw [hd]
    nlinarith
  obtain ⟨s, t, hs0, hst, htT, hfs, hft, hsegment⟩ :=
    exists_cleanCrossing (hf.mono (Icc_subset_Icc_right hT01.2)) hT01.1
      (show 5 * r / 4 < 6 * r / 4 by nlinarith) hf0 hfT
  have htTlt : t < T := by
    apply lt_of_le_of_ne htT
    intro heq
    subst t
    change (quarterTurn d (γ T - x)).1 = 6 * r / 4 at hft
    rw [hd] at hft
    nlinarith
  refine ⟨d, s, t, ⟨hs0, (hst.le.trans htT).trans hT01.2⟩,
    ⟨hs0.trans hst.le, htT.trans hT01.2⟩, hst, hfs, hft, ?_⟩
  intro u hu
  have hu0 : 0 ≤ u := hs0.trans hu.1
  have hu1 : u ≤ 1 := (hu.2.trans htT).trans hT01.2
  have huT : u < T := hu.2.trans_lt htTlt
  have hρu : ρ u < 7 * r / 4 := hbefore u ⟨hu0, huT⟩
  refine ⟨hS u ⟨hu0, hu1⟩, hsegment u hu, ?_⟩
  have htrans : |(quarterTurn d (γ u - x)).2| ≤
      supRadius (quarterTurn d (γ u - x)) := abs_snd_le_supRadius _
  rw [supRadius_quarterTurn] at htrans
  change |(quarterTurn d (γ u - x)).2| ≤ ρ u at htrans
  exact htrans.trans hρu.le

/-- The first cell is literally DKKLM's rectangle (338) in relative
coordinates. -/
theorem radialCell_zero (x : ℝ × ℝ) (r : ℝ) :
    radialCell x r 0 =
      {p | (p - x).1 ∈ Icc (5 * r / 4) (6 * r / 4) ∧
        |(p - x).2| ≤ 7 * r / 4} := rfl

/-- The set of parameterized continuous arms in `S`. -/
def radialArmEvent (S : Set (ℝ × ℝ)) (x : ℝ × ℝ) (r : ℝ) :
    Set (ℝ → ℝ × ℝ) := {γ | IsRadialArm S γ x r}

/-- The set of parameterized paths containing an easy crossing of cell `d`
with all of its points in `S`. -/
def easyCrossingEvent (S : Set (ℝ × ℝ)) (x : ℝ × ℝ) (r : ℝ) (d : Fin 4) :
    Set (ℝ → ℝ × ℝ) := {γ | EasyCrossingWithin S γ x r d}

/-- Event form of the four-cell decomposition, matching the geometric part of
DKKLM (338)--(339) before any crossing counts or probabilities are used. -/
theorem radialArmEvent_subset_iUnion_easyCrossingEvent (hr : 0 < r)
    (S : Set (ℝ × ℝ)) (x : ℝ × ℝ) :
    radialArmEvent S x r ⊆ ⋃ d : Fin 4, easyCrossingEvent S x r d := by
  intro γ arm
  obtain ⟨d, hd⟩ := arm.exists_easyCrossingWithin hr
  exact Set.mem_iUnion.mpr ⟨d, hd⟩

/-- A diagonal piecewise-linear test arm at `r = 4`. -/
def diagonalTestArm : ℝ → ℝ × ℝ := fun t => (8 * t, 8 * t)

/-- The diagonal test arm really is a continuous arm in the universal set. -/
theorem isRadialArm_diagonalTest :
    IsRadialArm Set.univ diagonalTestArm 0 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold diagonalTestArm
    fun_prop
  · norm_num [supBall, supRadius, diagonalTestArm]
  · norm_num [supSphere, supRadius, diagonalTestArm]
  · intro t _ht
    exact Set.mem_univ _

/-- Independent concrete calculation: the diagonal arm crosses the first cell
between times `5/8` and `3/4`. -/
theorem easyCrossingWithin_diagonalTest_zero :
    EasyCrossingWithin Set.univ diagonalTestArm 0 4 0 := by
  refine ⟨5 / 8, 3 / 4, by norm_num, by norm_num, by norm_num,
    by norm_num [diagonalTestArm, quarterTurn],
    by norm_num [diagonalTestArm, quarterTurn], ?_⟩
  intro u hu
  refine ⟨Set.mem_univ _, ?_⟩
  norm_num [radialCell, diagonalTestArm, quarterTurn]
  have hu0 : 0 ≤ u := by nlinarith [hu.1]
  constructor
  · constructor <;> nlinarith [hu.1, hu.2]
  · rw [abs_of_nonneg hu0]
    nlinarith [hu.1, hu.2]

end SquareIce.TorusLimit.DKKLMAuxiliary.RadialCellCrossing
