import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import SquareIce.Components.ContinuousArmLocalSupport
import SquareIce.Probability.DKKLMAnnulusTileHits
import SquareIce.TorusLimit.RadialCellCrossing

set_option autoImplicit false
set_option warningAsError true

/-! # Alternating subpaths from last exits

For the annular grid in DKKLM, arXiv:2603.06268v1, (343), we use the last
visit to a local inner square as the start of each local arm. The path from
that visit to the original endpoint stays outside the local inner square.
Stopping it at the local outer radius preserves its starting point and sign.
-/

open scoped BigOperators Classical
open Set
open SquareIce.TorusLimit.DKKLMAuxiliary.RadialCellCrossing

namespace SquareIce.SeparatedAnnulusGrid

/-- The last time at which a path visits the closed square. -/
noncomputable def lastSquareExit {p q : ℝ × ℝ} (γ : Path p q)
    (c : ℝ × ℝ) (r : ℝ) : ℝ :=
  sSup (Icc 0 1 ∩ {t : ℝ | dist (γ.extend t) c ≤ r})

theorem lastSquareExit_spec {p q : ℝ × ℝ} (γ : Path p q) {c : ℝ × ℝ} {r : ℝ}
    (hvisit : (Set.range γ ∩ Metric.closedBall c r).Nonempty) (hend : r < dist q c) :
    lastSquareExit γ c r ∈ Icc 0 1 ∧ dist (γ.extend (lastSquareExit γ c r)) c = r ∧
      ∀ t ∈ Ioc (lastSquareExit γ c r) 1, r < dist (γ.extend t) c := by
  obtain ⟨_, ⟨⟨v, rfl⟩, hv⟩⟩ := hvisit
  let f (t : ℝ) := dist (γ.extend t) c
  have hc : Continuous f := γ.continuous_extend.dist continuous_const
  have hv' : f (v : ℝ) ≤ r := by
    change dist (γ v) c ≤ r at hv
    simpa only [f, Path.extend_extends'] using hv
  have hend' : r < f 1 := by simpa [f] using hend
  obtain ⟨s, hs, hfs, hafter⟩ := exists_lastLower hc.continuousOn
    v.property.2 hv' hend'
  have hsG : IsGreatest (Icc 0 1 ∩ {t : ℝ | dist (γ.extend t) c ≤ r}) s := by
    refine ⟨⟨⟨v.property.1.trans hs.1, hs.2⟩, hfs.le⟩, ?_⟩
    intro t ht
    by_contra! hst
    exact (not_le_of_gt (hafter t ⟨hst, ht.1.2⟩)) ht.2
  rw [lastSquareExit, hsG.csSup_eq]
  exact ⟨⟨v.property.1.trans hs.1, hs.2⟩, hfs, hafter⟩

/-- The last exit starts a path all the way to the original endpoint,
with its subsequent image disjoint from the closed inner square. -/
theorem exists_tail_from_lastSquareExit {p q : ℝ × ℝ} (γ : Path p q)
    {c : ℝ × ℝ} {r : ℝ} (hvisit : (Set.range γ ∩ Metric.closedBall c r).Nonempty)
    (hend : r < dist q c) :
    ∃ δ : Path (γ.extend (lastSquareExit γ c r)) q,
      Set.range δ ⊆ Set.range γ ∧
      Set.range δ \ {γ.extend (lastSquareExit γ c r)} ⊆ (Metric.closedBall c r)ᶜ := by
  let s := lastSquareExit γ c r
  obtain ⟨hs, _, hafter⟩ := lastSquareExit_spec γ hvisit hend
  let δ := γ.truncateOfLE hs.2
  refine ⟨δ.cast rfl (by simp), ?_, ?_⟩
  · simpa only [δ, Path.truncateOfLE, Path.cast_coe] using
      (γ.truncate_range (t₀ := s) (t₁ := (1 : ℝ)))
  · rintro z ⟨⟨v, rfl⟩, hs'⟩
    let w := min (max (v : ℝ) s) 1
    have hw₁ : s ≤ w := le_min (le_max_right _ _) hs.2
    have hw₂ : w ≤ 1 := min_le_right _ _
    have hne : w ≠ s := by
      intro hw
      exact hs' (by change γ.extend w = γ.extend s; rw [hw])
    exact not_le_of_gt (hafter w ⟨lt_of_le_of_ne hw₁ hne.symm, hw₂⟩)

/-- A local arm begins at the same last exit as the path to the original
endpoint. We preserve this point when stopping at the local outer square. -/
theorem exists_subpath_from_lastSquareExit {p q : ℝ × ℝ} (γ : Path p q)
    {c : ℝ × ℝ} {r R : ℝ} (hrR : r < R)
    (hvisit : (Set.range γ ∩ Metric.closedBall c r).Nonempty) (hend : R < dist q c) :
    ∃ (q' : ℝ × ℝ) (δ : Path (γ.extend (lastSquareExit γ c r)) q'),
      squareDistance c (γ.extend (lastSquareExit γ c r)) = r ∧ squareDistance c q' = R ∧
      Set.range δ \ {γ.extend (lastSquareExit γ c r)} ⊆ realSquareAnnulus c r R ∧
      Set.range δ ⊆ Set.range γ := by
  let s := lastSquareExit γ c r
  let f (t : ℝ) := dist (γ.extend t) c
  obtain ⟨hs, hfs, hafter⟩ := lastSquareExit_spec γ hvisit (hrR.trans hend)
  have hc : Continuous f := γ.continuous_extend.dist continuous_const
  have hf₁ : R ≤ f 1 := by simpa [f] using hend.le
  obtain ⟨t, ht, hft, hbefore⟩ := exists_firstHit hc.continuousOn hs.2
    (hfs.trans_lt hrR) hf₁
  let δ := γ.truncateOfLE ht.1
  refine ⟨γ.extend t, δ, (squareDistance_eq_dist ..).trans hfs,
    (squareDistance_eq_dist ..).trans hft, ?_, ?_⟩
  · rintro z ⟨⟨v, rfl⟩, hs'⟩
    let w := min (max (v : ℝ) s) t
    have hw₁ : s ≤ w := le_min (le_max_right _ _) ht.1
    have hw₂ : w ≤ t := min_le_right _ _
    have hne : w ≠ s := by
      intro hw
      exact hs' (by change γ.extend w = γ.extend s; rw [hw])
    change r < squareDistance c (γ.extend w) ∧ squareDistance c (γ.extend w) ≤ R
    rw [squareDistance_eq_dist]
    refine ⟨hafter w ⟨lt_of_le_of_ne hw₁ hne.symm, hw₂.trans ht.2⟩, ?_⟩
    rcases hw₂.lt_or_eq with hw₂ | hw₂
    · exact (hbefore w ⟨hw₁, hw₂⟩).le
    · simpa only [hw₂] using hft.le
  · simpa only [δ, Path.truncateOfLE, Path.cast_coe] using
      (γ.truncate_range (t₀ := s) (t₁ := t))

/-- Stopping at the first outer hit preserves the original inner endpoint
and excludes every other point on the outer boundary. -/
theorem exists_subpath_to_first_outer_hit {p q : ℝ × ℝ} (γ : Path p q)
    {x : ℝ × ℝ} {R : ℝ} (hs : squareDistance x p < R) (he : R ≤ squareDistance x q) :
    ∃ (q' : ℝ × ℝ) (δ : Path p q'), squareDistance x q' = R ∧
      Set.range δ \ {q'} ⊆ {z | squareDistance x z < R} ∧ Set.range δ ⊆ Set.range γ := by
  let f (t : ℝ) := dist (γ.extend t) x
  have hc : Continuous f := γ.continuous_extend.dist continuous_const
  have hf₀ : f 0 < R := by simpa [f, squareDistance_eq_dist] using hs
  have hf₁ : R ≤ f 1 := by simpa [f, squareDistance_eq_dist] using he
  obtain ⟨t, ht, hft, hbefore⟩ := exists_firstHit hc.continuousOn (by norm_num) hf₀ hf₁
  let δ := γ.truncateOfLE ht.1
  refine ⟨γ.extend t, δ.cast (by simp) rfl, (squareDistance_eq_dist ..).trans hft, ?_, ?_⟩
  · rintro z ⟨⟨v, rfl⟩, he'⟩
    let w := min (max (v : ℝ) 0) t
    have hw₁ : 0 ≤ w := le_min (le_max_right _ _) ht.1
    have hw₂ : w ≤ t := min_le_right _ _
    have hne : w ≠ t := by
      intro hw
      exact he' (by change γ.extend w = γ.extend t; rw [hw])
    change squareDistance x (γ.extend w) < R
    rw [squareDistance_eq_dist]
    exact hbefore w ⟨hw₁, lt_of_le_of_ne hw₂ hne⟩
  · simpa only [δ, Path.truncateOfLE, Path.cast_coe] using
      (γ.truncate_range (t₀ := (0 : ℝ)) (t₁ := t))

/-- The paths of an alternating family can be chosen to have no extra
contacts with either boundary. -/
theorem exists_strict_alternating_paths {Splus Sminus : Set (ℝ × ℝ)} {x : ℝ × ℝ}
    {r R : ℝ} {n : ℕ} (hrR : r < R) (h : HasContinuousAlternatingArms Splus Sminus x r R n) :
    ∃ (s e : Fin (2 * n) → ℝ × ℝ) (γ : ∀ i, Path (s i) (e i)) (first : Bool),
      StrictMono (fun i => squareBoundaryArclength x r (s i)) ∧
      Pairwise (fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))) ∧
      ∀ i, squareDistance x (s i) = r ∧ squareDistance x (e i) = R ∧
        Set.range (γ i) \ {s i, e i} ⊆ {z | squareDistance x z ∈ Ioo r R} ∧
        Set.range (γ i) ⊆
          if (i.val % 2 = 0) ↔ first = true then Splus else Sminus := by
  obtain ⟨s, e, γ, first, horder, hdisj, hγ⟩ := h
  have ht (i : Fin (2 * n)) := exists_subpath_to_first_outer_hit (γ i)
    ((hγ i).1.trans_lt hrR) (hγ i).2.1.ge
  choose e' δ hend houter hsub using ht
  refine ⟨s, e', δ, first, horder, fun i j hij => (hdisj hij).mono (hsub i) (hsub j), ?_⟩
  intro i
  obtain ⟨hs, _, hinner, htrace⟩ := hγ i
  refine ⟨hs, hend i, ?_, (hsub i).trans htrace⟩
  rintro z ⟨hz, hne⟩
  have hs' : z ≠ s i := fun he => hne (by simp [he])
  have he' : z ≠ e' i := fun he => hne (by simp [he])
  exact ⟨(hinner ⟨hsub i hz, hs'⟩).1, houter i ⟨hz, he'⟩⟩

/-- For each retained tile we have a visit to its local inner square.
That square lies strictly within the global annulus, and the global arm
ends strictly beyond the local outer square. -/
theorem exists_clipped_grid_visits {x p q : ℝ × ℝ} {a : ℝ} (ha : 2 ≤ a) {m : ℕ}
    (hm : 2 ≤ m) (γ : Path p q)
    (hs : squareDistance x p = 4 * (m : ℝ) * a + 1)
    (he : squareDistance x q = 8 * (m : ℝ) * a - 1) :
    ∃ u : Fin (m - 2) ↪ annulusGrid m, ∀ i,
      let c := gridCentre x a (u i).1
      (Set.range γ ∩ Metric.closedBall c (a + 1)).Nonempty ∧
        Metric.closedBall c (a + 1) ⊆
          {z | squareDistance x z ∈ Ioo (4 * (m : ℝ) * a + 1) (8 * (m : ℝ) * a - 1)} ∧
        2 * a < dist q c := by
  obtain ⟨u, t, ht⟩ := exists_injective_gridTile_hits_between_clipped_radii ha hm γ.extend
    γ.continuous_extend.continuousOn (by simpa [squareDistance_eq_dist] using hs)
    (by simpa [squareDistance_eq_dist] using he)
  refine ⟨u, fun i => ?_⟩
  obtain ⟨hi, htile, hsubset⟩ := ht i
  let c := gridCentre x a (u i).1
  have hvisit : dist (γ.extend (t i)) c ≤ a := dist_gridCentre_le_of_mem_gridTile htile
  refine ⟨⟨γ.extend (t i), ⟨⟨⟨t i, hi⟩, (γ.extend_extends' ⟨t i, hi⟩).symm⟩,
    hvisit.trans (by linarith)⟩⟩, ?_, ?_⟩
  · intro z hz
    simpa only [Set.mem_Ioo, Set.mem_ofPred_eq, squareDistance_eq_dist] using hsubset hz
  · by_contra! hout
    have hb : q ∈ enlargedGridBox x a (u i).1 := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hout
      exact hout
    have hu : squareDistance x q ≤ (6 * (m : ℝ) + 1) * a :=
      enlargedGridBox_subset_square (by linarith) (u i).2 hb
    rw [he] at hu
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr ha)]

/-- Select a consecutive even number of indices, starting at any point
of a cyclically indexed family of even size. -/
def cyclicArmBlock {k n : ℕ} (hkn : k ≤ n) (a : ℕ) : Fin (2 * k) ↪ Fin (2 * n) where
  toFun i := ⟨(i.val + a) % (2 * n), Nat.mod_lt _ (by have hi := i.isLt; omega)⟩
  inj' := by
    intro i j h
    have hi : i.val < 2 * n := i.isLt.trans_le (by omega)
    have hj : j.val < 2 * n := j.isLt.trans_le (by omega)
    have hm : i.val + a ≡ j.val + a [MOD 2 * n] := congrArg Fin.val h
    have hm' := hm.add_right_cancel' a
    exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hm')

private theorem cyclicArmBlock_parity {k n : ℕ} (hkn : k ≤ n) (a : ℕ)
    (i : Fin (2 * k)) : (cyclicArmBlock hkn a i).val % 2 = (i.val + a) % 2 :=
  Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 n)

/-- From an even block of global arms visiting one square, we obtain local
alternating arms as soon as their last-exit points are in the same cyclic
order. `b` specifies the change of starting point on the local boundary. -/
theorem hasContinuousAlternatingArms_of_lastExitOrder {Splus Sminus : Set (ℝ × ℝ)}
    {c : ℝ × ℝ} {r R : ℝ} (hrR : r < R) {k n : ℕ} (hkn : k ≤ n)
    {s e : Fin (2 * n) → ℝ × ℝ} (γ : ∀ i, Path (s i) (e i)) (first : Bool)
    (hdisj : Pairwise (fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j))))
    (hsign : ∀ i, Set.range (γ i) ⊆
      if (i.val % 2 = 0) ↔ first = true then Splus else Sminus)
    (a b : ℕ)
    (hvisit : ∀ i : Fin (2 * k),
      (Set.range (γ (cyclicArmBlock hkn a i)) ∩ Metric.closedBall c r).Nonempty)
    (hend : ∀ i : Fin (2 * k), R < dist (e (cyclicArmBlock hkn a i)) c)
    (horder : StrictMono (fun i : Fin (2 * k) =>
      let j := cyclicArmBlock hkn a (cyclicArmBlock le_rfl b i)
      squareBoundaryArclength c r ((γ j).extend (lastSquareExit (γ j) c r)))) :
    HasContinuousAlternatingArms Splus Sminus c r R k := by
  classical
  let idx := (cyclicArmBlock le_rfl b).trans (cyclicArmBlock hkn a)
  have ht (i : Fin (2 * k)) := exists_subpath_from_lastSquareExit (γ (idx i)) hrR
    (hvisit (cyclicArmBlock le_rfl b i)) (hend (cyclicArmBlock le_rfl b i))
  choose q δ hstart hfinish hinside htrace using ht
  let localFirst := if (a + b) % 2 = 0 then first else !first
  refine ⟨fun i => (γ (idx i)).extend (lastSquareExit (γ (idx i)) c r), q,
    δ, localFirst, horder, fun i j hij => ?_, fun i => ?_⟩
  · exact (hdisj (idx.injective.ne hij)).mono (htrace i) (htrace j)
  · refine ⟨hstart i, hfinish i, hinside i, (htrace i).trans ?_⟩
    have hi : (idx i).val % 2 = (i.val + (a + b)) % 2 := by
      change (cyclicArmBlock hkn a (cyclicArmBlock le_rfl b i)).val % 2 = _
      rw [cyclicArmBlock_parity]
      have hparity := cyclicArmBlock_parity (n := k) le_rfl b i
      omega
    have heq : ((idx i).val % 2 = 0 ↔ first = true) ↔
        (i.val % 2 = 0 ↔ localFirst = true) := by
      change (_ ↔ first = true) ↔ (_ ↔ (if _ then first else !first) = true)
      rw [hi]
      by_cases hab : (a + b) % 2 = 0
      · have h : (i.val + (a + b)) % 2 = i.val % 2 := by omega
        rw [if_pos hab, h]
      · have h : (i.val + (a + b)) % 2 = 0 ↔ i.val % 2 ≠ 0 := by omega
        rw [if_neg hab, h]
        cases first <;> simp
    simpa only [heq] using hsign (idx i)

/-- The number of paths which select a given tile. -/
noncomputable def selectedTileVisitCount {T : Type*} {n m : ℕ}
    (selected : Fin n → Fin m ↪ T) (u : T) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => u ∈ Set.range (selected j))).card

/-- If each local arm count pays for its visits except for one unpaired
arm, the loss is at most the total number of tiles. -/
theorem mul_le_two_mul_sum_add_card_of_gridVisits {T : Type*} [Fintype T] {n m : ℕ}
    (selected : Fin n → Fin m ↪ T) (localPairs : T → ℕ)
    (hlocal : ∀ u, selectedTileVisitCount selected u ≤ 2 * localPairs u + 1) :
    n * m ≤ 2 * (∑ u, localPairs u) + Fintype.card T := by
  classical
  calc
    n * m = ∑ u : T, selectedTileVisitCount selected u :=
      (sum_card_visiting_paths selected).symm
    _ ≤ ∑ u : T, (2 * localPairs u + 1) := Finset.sum_le_sum fun u _ => hlocal u
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]; simp

/-- At the sample size in DKKLM (343), the two discarded inner radial
levels and the one-arm loss per tile still leave the stated grid threshold. -/
theorem threshold_le_sum_of_gridVisits {m K : ℕ} (hm : 4 ≤ m) (hK : 1 ≤ K)
    (selected : Fin (2 * (100 * K * m)) → Fin (m - 2) ↪ annulusGrid m)
    (localPairs : annulusGrid m → ℕ)
    (hlocal : ∀ u, selectedTileVisitCount selected u ≤ 2 * localPairs u + 1) :
    25 * K * m ^ 2 ≤ ∑ u, localPairs u := by
  have hbound := mul_le_two_mul_sum_add_card_of_gridVisits selected localPairs hlocal
  rw [Fintype.card_coe, card_annulusGrid] at hbound
  have hwidth : m ≤ 2 * (m - 2) := by omega
  have hcost : 20 * m ^ 2 ≤ 50 * K * m ^ 2 := by
    exact Nat.mul_le_mul_right _ (by omega)
  have h := Nat.mul_le_mul_left (100 * K * m) hwidth
  have h₁ : 100 * K * m * m = 100 * K * m ^ 2 := by ring
  have h₂ : 100 * K * m * (2 * (m - 2)) = 2 * (100 * K * m) * (m - 2) := by ring
  rw [h₁, h₂] at h
  have h₃ : 100 * K * m ^ 2 = 2 * (25 * K * m ^ 2) + 50 * K * m ^ 2 := by ring
  omega

end SquareIce.SeparatedAnnulusGrid
