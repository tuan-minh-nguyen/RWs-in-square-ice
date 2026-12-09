import SquareIce.Probability.DKKLMAnnulusTileHits
import SquareIce.TorusLimit.RadialCellCrossing

set_option autoImplicit false
set_option warningAsError true

/-!
# Local crossings from one annular arm

We extract a crossing of the smaller annulus at each selected tile
of one continuous path, as in the geometric part of DKKLM (343).
The inner and outer radii may be clipped before extraction.
-/

open Set
open SquareIce.TorusLimit.DKKLMAuxiliary.RadialCellCrossing

namespace SquareIce.SeparatedAnnulusGrid

private theorem dist_gridCentre_le_of_mem_gridTile {x z : ℝ × ℝ} {a : ℝ} {u : ℤ × ℤ}
    (hz : z ∈ gridTile x a u) : dist z (gridCentre x a u) ≤ a := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  exact ⟨abs_le.mpr ⟨by dsimp [gridCentre]; linarith [hz.1.1],
      by dsimp [gridCentre]; linarith [hz.1.2]⟩,
    abs_le.mpr ⟨by dsimp [gridCentre]; linarith [hz.2.1],
      by dsimp [gridCentre]; linarith [hz.2.2]⟩⟩

private theorem dist_gridCentre_gt_of_large_radius {x z : ℝ × ℝ} {a : ℝ} (ha : 0 ≤ a)
    {m : ℕ} {u : ℤ × ℤ} (hu : u ∈ annulusGrid m)
    (hz : (6 * (m : ℝ) + 1) * a < dist z x) :
    2 * a < dist z (gridCentre x a u) := by
  by_contra! h
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at h
  have hout := enlargedGridBox_subset_square ha hu (show z ∈ enlargedGridBox x a u from h)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hz
  exact (not_le_of_gt hz) hout

/-- An annular crossing has a subpath crossing the prescribed smaller
annulus at each of at least `m` distinct tiles. The retained interval is
open at the inner endpoint for the annulus support assertion. -/
theorem exists_injective_local_grid_crossings {x : ℝ × ℝ} {a : ℝ} (ha : 0 < a) {m : ℕ}
    (γ : ℝ → ℝ × ℝ) (hγ : ContinuousOn γ (Set.Icc 0 1))
    (hstart : dist (γ 0) x ≤ (4 * (m : ℝ) + 1) * a)
    (hend : (6 * (m : ℝ) + 1) * a < dist (γ 1) x)
    {r R : ℝ} (hr : a ≤ r) (hrR : r < R) (hR : R ≤ 2 * a) :
    ∃ u : Fin m ↪ annulusGrid m, ∀ i, ∃ s t,
      0 ≤ s ∧ s < t ∧ t ≤ 1 ∧
      dist (γ s) (gridCentre x a (u i).1) = r ∧
      dist (γ t) (gridCentre x a (u i).1) = R ∧
      (∀ v ∈ Set.Ioc s t, dist (γ v) (gridCentre x a (u i).1) ∈ Set.Ioc r R) ∧
      ∀ v ∈ Set.Ioc s 1, r < dist (γ v) (gridCentre x a (u i).1) := by
  have hend' : (6 * (m : ℝ) - 1) * a ≤ dist (γ 1) x :=
    (mul_le_mul_of_nonneg_right (by linarith) ha.le).trans hend.le
  obtain ⟨u, τ, hτ⟩ := exists_injective_gridTile_hits ha γ hγ hstart hend'
  refine ⟨u, fun i => ?_⟩
  let c := gridCentre x a (u i).1
  let f (t : ℝ) := dist (γ t) c
  have hcont : ContinuousOn f (Set.Icc (τ i) 1) :=
    continuous_dist.comp_continuousOn
      ((hγ.mono (Icc_subset_Icc_left (hτ i).1.1)).prodMk continuousOn_const)
  have he : f (τ i) ≤ r := (dist_gridCentre_le_of_mem_gridTile (hτ i).2).trans hr
  have hf : R < f 1 := hR.trans_lt (dist_gridCentre_gt_of_large_radius ha.le (u i).2 hend)
  obtain ⟨s, hs, hfs, hafter⟩ :=
    exists_lastLower hcont (hτ i).1.2 he (hrR.trans hf)
  obtain ⟨t, ht, hft, hbefore⟩ := exists_firstHit
    (hcont.mono (Icc_subset_Icc_left hs.1)) hs.2 (by rwa [hfs]) hf.le
  have hst : s < t := by
    apply lt_of_le_of_ne ht.1
    intro h
    exact hrR.ne (hfs.symm.trans (show f s = R by rw [h, hft]))
  refine ⟨s, t, (hτ i).1.1.trans hs.1, hst, ht.2, hfs, hft, ?_, hafter⟩
  intro v hv
  refine ⟨hafter v ⟨hv.1, hv.2.trans ht.2⟩, ?_⟩
  rcases hv.2.lt_or_eq with hvlt | hveq
  · exact (hbefore v ⟨hv.1.le, hvlt⟩).le
  · simpa only [hveq] using hft.le

/-- The local arm witnesses can be taken as actual subpaths, so every
local arm inherits the trace and the sign of its original arm. -/
theorem exists_injective_local_grid_subpaths {x p q : ℝ × ℝ} {a : ℝ} (ha : 0 < a)
    {m : ℕ} (γ : Path p q) (hstart : dist p x ≤ (4 * (m : ℝ) + 1) * a)
    (hend : (6 * (m : ℝ) + 1) * a < dist q x)
    {r R : ℝ} (hr : a ≤ r) (hrR : r < R) (hR : R ≤ 2 * a) :
    ∃ u : Fin m ↪ annulusGrid m, ∀ i, ∃ (p' q' : ℝ × ℝ) (δ : Path p' q'),
      dist p' (gridCentre x a (u i).1) = r ∧
      dist q' (gridCentre x a (u i).1) = R ∧
      (Set.range δ \ {p'}) ⊆ {z | dist z (gridCentre x a (u i).1) ∈ Set.Ioc r R} ∧
      Set.range δ ⊆ Set.range γ := by
  obtain ⟨u, hu⟩ := exists_injective_local_grid_crossings ha γ.extend
    γ.continuous_extend.continuousOn (by simpa using hstart) (by simpa using hend) hr hrR hR
  refine ⟨u, fun i => ?_⟩
  obtain ⟨s, t, _, hst, _, hs, ht, hsub, _⟩ := hu i
  let δ := γ.truncateOfLE hst.le
  refine ⟨γ.extend s, γ.extend t, δ, hs, ht, ?_, ?_⟩
  · rintro z ⟨⟨v, rfl⟩, hs'⟩
    let w := min (max (v : ℝ) s) t
    have hw₁ : s ≤ w := le_min (le_max_right _ _) hst.le
    have hw₂ : w ≤ t := min_le_right _ _
    have hne : w ≠ s := by
      intro hw
      exact hs' (by change γ.extend w = γ.extend s; rw [hw])
    change dist (γ.extend w) (gridCentre x a (u i).1) ∈ Set.Ioc r R
    exact hsub w ⟨lt_of_le_of_ne hw₁ hne.symm, hw₂⟩
  · simpa only [δ, Path.truncateOfLE, Path.cast_coe] using
      (γ.truncate_range (t₀ := s) (t₁ := t))

end SquareIce.SeparatedAnnulusGrid
