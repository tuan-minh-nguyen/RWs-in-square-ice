import SquareIce.Components.FiniteParentExternalBoundaryTriple
import SquareIce.TorusLimit.DualBoundaryCycleClient
import SquareIce.TorusLimit.PlaneAgreementComponents

/-!
# The concrete external dual boundary of the innermost `NestedTent` component

This module identifies an actual finite square-ice component with its planar
Jordan interior and its oriented external agreement-edge set.  It does not
assert that an arbitrary cycle in a finite dual-interface graph is external:
that graph can also contain circuits around holes.
-/

open Set Metric
open scoped Topology

namespace SquareIce
namespace FiniteParentExternalBoundary

open TorusLimit InfiniteVolume NestedTent

/-- The four odd faces at Manhattan radius one. -/
def innermostOddFaces : Set Lattice := {(1, 0), (0, 1), (-1, 0), (0, -1)}

lemma oddFace_mem_innermostOddFaces {v : Lattice} (hv : v ∈ innermostOddFaces) :
    OddFace v := by
  simp only [innermostOddFaces, mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl <;>
    norm_num [OddFace, Int.odd_iff]

lemma innermostOddFaces_finite : innermostOddFaces.Finite := by
  simp [innermostOddFaces]

lemma innermostOddFaces_nonempty : innermostOddFaces.Nonempty := by
  exact ⟨(1, 0), by simp [innermostOddFaces]⟩

private lemma innermostOpenStep_northwest :
    OddOpenStep NestedTent.height (1, 0) (0, 1) := by
  refine ⟨?_, ?_, (0, 0), (1, 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [DiagonalAdjacent, OddFace, EvenFace, Adjacent, evenSpin, signPow,
      NestedTent.height, NestedTent.profile, NestedTent.radius, Int.even_iff]

private lemma innermostOpenStep_southwest :
    OddOpenStep NestedTent.height (1, 0) (0, -1) := by
  refine ⟨?_, ?_, (0, 0), (1, -1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [DiagonalAdjacent, OddFace, EvenFace, Adjacent, evenSpin, signPow,
      NestedTent.height, NestedTent.profile, NestedTent.radius, Int.even_iff]

private lemma innermostOpenStep_west :
    OddOpenStep NestedTent.height (0, 1) (-1, 0) := by
  refine ⟨?_, ?_, (0, 0), (-1, 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [DiagonalAdjacent, OddFace, EvenFace, Adjacent, evenSpin, signPow,
      NestedTent.height, NestedTent.profile, NestedTent.radius, Int.even_iff]

/-- The radius-one odd component is exactly the four-element odd cell. -/
theorem innermostComplementComponent_eq :
    complementComponent NestedTent.height innermostSeed = innermostOddFaces := by
  ext z
  constructor
  · intro hz
    have hr : NestedTent.radius z = 1 := by
      simpa [innermostSeed, NestedTent.radius] using
        NestedTent.radius_eq_of_mem_complementComponent hz
    simp only [innermostOddFaces, mem_insert_iff, mem_singleton_iff]
    have hc : (z.1 = 1 ∧ z.2 = 0) ∨ (z.1 = 0 ∧ z.2 = 1) ∨
        (z.1 = -1 ∧ z.2 = 0) ∨ (z.1 = 0 ∧ z.2 = -1) := by
      unfold NestedTent.radius at hr
      rcases abs_cases z.1 with hx | hx <;> rcases abs_cases z.2 with hy | hy <;>
        simp only [hx, hy] at hr <;> omega
    rcases hc with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl (Prod.ext hx hy)
    · exact Or.inr (Or.inl (Prod.ext hx hy))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext hx hy)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext hx hy)))
  · intro hz
    simp only [innermostOddFaces, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact seed_mem_complementComponent _ _
    · exact oddOpenStep_connected innermostOpenStep_northwest
    · exact Relation.EqvGen.trans _ _ _
        (oddOpenStep_connected innermostOpenStep_northwest)
        (oddOpenStep_connected innermostOpenStep_west)
    · exact oddOpenStep_connected innermostOpenStep_southwest

/-- Membership in the actual radius-one component is decided by its radius. -/
theorem mem_innermostComplementComponent_iff_radius {z : Lattice} :
    z ∈ complementComponent NestedTent.height innermostSeed ↔
      NestedTent.radius z = 1 := by
  rw [innermostComplementComponent_eq]
  constructor
  · intro hz
    simp only [innermostOddFaces, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> norm_num [NestedTent.radius]
  · intro hr
    have hc : (z.1 = 1 ∧ z.2 = 0) ∨ (z.1 = 0 ∧ z.2 = 1) ∨
        (z.1 = -1 ∧ z.2 = 0) ∨ (z.1 = 0 ∧ z.2 = -1) := by
      unfold NestedTent.radius at hr
      rcases abs_cases z.1 with hx | hx <;> rcases abs_cases z.2 with hy | hy <;>
        simp only [hx, hy] at hr <;> omega
    simp only [innermostOddFaces, mem_insert_iff, mem_singleton_iff]
    rcases hc with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl (Prod.ext hx hy)
    · exact Or.inr (Or.inl (Prod.ext hx hy))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext hx hy)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext hx hy)))

end FiniteParentExternalBoundary
end SquareIce

namespace SquareIce
namespace FiniteParentExternalBoundary

open TorusLimit InfiniteVolume NestedTent Filter

/-- Manhattan length in the face-centre embedding. -/
def innermostPlaneL1 (p : ℝ × ℝ) : ℝ := |p.1| + |p.2|

/-- The open radius-two diamond, which will be identified with the component. -/
def innermostOpenDiamond : Set (ℝ × ℝ) := {p | innermostPlaneL1 p < 2}

/-- Its open exterior. -/
def innermostExterior : Set (ℝ × ℝ) := {p | 2 < innermostPlaneL1 p}

lemma continuous_innermostPlaneL1 : Continuous innermostPlaneL1 := by
  unfold innermostPlaneL1
  fun_prop

lemma isOpen_innermostOpenDiamond : IsOpen innermostOpenDiamond :=
  isOpen_lt continuous_innermostPlaneL1 continuous_const

lemma innermostPlaneL1_smul (c : ℝ) (p : ℝ × ℝ) :
    innermostPlaneL1 (c • p) = |c| * innermostPlaneL1 p := by
  simp only [innermostPlaneL1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    abs_mul]
  ring

private noncomputable def innermostOutwardDirection (q : ℝ × ℝ) : ℝ × ℝ :=
  (if 0 ≤ q.1 then 1 else -1, if 0 ≤ q.2 then 1 else -1)

private lemma innermostPlaneL1_add_outward (q : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    innermostPlaneL1 (q + t • innermostOutwardDirection q) =
      innermostPlaneL1 q + 2 * t := by
  have hx : |q.1 + t * (if 0 ≤ q.1 then (1 : ℝ) else -1)| = |q.1| + t := by
    by_cases h : 0 ≤ q.1
    · rw [if_pos h, abs_of_nonneg (by nlinarith), abs_of_nonneg h]
      ring
    · have h' : q.1 < 0 := lt_of_not_ge h
      rw [if_neg h, abs_of_nonpos (by nlinarith), abs_of_neg h']
      ring
  have hy : |q.2 + t * (if 0 ≤ q.2 then (1 : ℝ) else -1)| = |q.2| + t := by
    by_cases h : 0 ≤ q.2
    · rw [if_pos h, abs_of_nonneg (by nlinarith), abs_of_nonneg h]
      ring
    · have h' : q.2 < 0 := lt_of_not_ge h
      rw [if_neg h, abs_of_nonpos (by nlinarith), abs_of_neg h']
      ring
  simp only [innermostPlaneL1, innermostOutwardDirection, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  rw [hx, hy]
  ring

lemma innermostPlaneL1_toReal (z : Lattice) :
    innermostPlaneL1 (Pick.toReal z) = (NestedTent.radius z : ℝ) := by
  simp [innermostPlaneL1, NestedTent.radius, Pick.toReal]

lemma innermost_closure_openDiamond_subset {p : ℝ × ℝ}
    (hp : p ∈ closure innermostOpenDiamond) : innermostPlaneL1 p ≤ 2 := by
  exact closure_minimal (fun q hq => le_of_lt hq)
    (isClosed_le continuous_innermostPlaneL1 continuous_const) hp

/-- Points strictly outside the closed radius-two diamond are not in the fill. -/
theorem not_mem_filledPlanarRegion_innermostOpenDiamond {p : ℝ × ℝ}
    (hp : p ∈ innermostExterior) : p ∉ filledPlanarRegion innermostOpenDiamond := by
  intro hfill
  change Bornology.IsBounded
    (connectedComponentIn (closure innermostOpenDiamond)ᶜ p) at hfill
  let S : Set (ℝ × ℝ) :=
    (fun t : ℝ => p + t • innermostOutwardDirection p) '' Set.Ici 0
  have hpre : IsPreconnected S := by
    apply (convex_Ici 0).isPreconnected.image
    fun_prop
  have hpS : p ∈ S := ⟨0, by simp, by simp⟩
  have hsub : S ⊆ (closure innermostOpenDiamond)ᶜ := by
    rintro q ⟨t, ht, rfl⟩ hq
    have hle := innermost_closure_openDiamond_subset hq
    rw [innermostPlaneL1_add_outward p ht] at hle
    change 2 < innermostPlaneL1 p at hp
    have ht0 : 0 ≤ t := ht
    linarith
  have hScomp : S ⊆ connectedComponentIn (closure innermostOpenDiamond)ᶜ p :=
    hpre.subset_connectedComponentIn hpS hsub
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp
    hfill
  let t : ℝ := max R 0 + 1
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hRt : R < t := by
    dsimp [t]
    exact lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  let q : ℝ × ℝ := p + t • innermostOutwardDirection p
  have hqS : q ∈ S := ⟨t, ht0, rfl⟩
  have hqball := hR (hScomp hqS)
  rw [Metric.mem_closedBall, dist_zero_right] at hqball
  have hx : |q.1| = |p.1| + t := by
    change |p.1 + t * (if 0 ≤ p.1 then (1 : ℝ) else -1)| = |p.1| + t
    by_cases h : 0 ≤ p.1
    · rw [if_pos h, abs_of_nonneg (by nlinarith), abs_of_nonneg h]
      ring
    · have h' : p.1 < 0 := lt_of_not_ge h
      rw [if_neg h, abs_of_nonpos (by nlinarith), abs_of_neg h']
      ring
  have hnorm : t ≤ ‖q‖ := by
    calc
      t ≤ |p.1| + t := le_add_of_nonneg_left (abs_nonneg _)
      _ = |q.1| := hx.symm
      _ = ‖q.1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖q‖ := by
        rw [Prod.norm_def]
        exact le_max_left _ _
  linarith

lemma innermost_exterior_subset_compl_filled :
    innermostExterior ⊆ (filledPlanarRegion innermostOpenDiamond)ᶜ := by
  intro p hp
  exact not_mem_filledPlanarRegion_innermostOpenDiamond hp

private lemma tendsto_innermost_factor (s : ℝ) :
    Tendsto (fun n : ℕ => s + 1 / ((n : ℝ) + 2)) atTop (𝓝 s) := by
  have hx : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    convert (tendsto_add_atTop_iff_nat 1).2
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1 <;>
      norm_num [Nat.cast_add, Nat.cast_one, add_assoc]
  simpa using (tendsto_const_nhds (x := s)).add hx

lemma mem_closure_innermostExterior {p : ℝ × ℝ}
    (hp : 2 ≤ innermostPlaneL1 p) : p ∈ closure innermostExterior := by
  by_cases h : 2 < innermostPlaneL1 p
  · exact subset_closure h
  · have heq : innermostPlaneL1 p = 2 := le_antisymm (le_of_not_gt h) hp
    let y : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 2)
    let x : ℕ → (ℝ × ℝ) := fun n => y n • p
    have hxmem (n : ℕ) : x n ∈ innermostExterior := by
      change 2 < innermostPlaneL1 ((1 + 1 / ((n : ℝ) + 2)) • p)
      rw [innermostPlaneL1_smul, heq]
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 2))]
      nlinarith [one_div_pos.mpr hn]
    have hy : Tendsto y atTop (𝓝 1) := by
      simpa [y] using tendsto_innermost_factor 1
    have hx : Tendsto x atTop (𝓝 p) := by
      simpa [x] using hy.smul_const p
    exact mem_closure_of_tendsto hx (Eventually.of_forall hxmem)

lemma mem_closure_compl_filled_innermostOpenDiamond {p : ℝ × ℝ}
    (hp : 2 ≤ innermostPlaneL1 p) :
    p ∈ closure (filledPlanarRegion innermostOpenDiamond)ᶜ :=
  closure_mono innermost_exterior_subset_compl_filled
    (mem_closure_innermostExterior hp)

lemma mem_closure_innermostOpenDiamond {p : ℝ × ℝ}
    (hp : innermostPlaneL1 p ≤ 2) : p ∈ closure innermostOpenDiamond := by
  by_cases h : innermostPlaneL1 p < 2
  · exact subset_closure h
  · have heq : innermostPlaneL1 p = 2 := le_antisymm hp (le_of_not_gt h)
    let y : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
    let x : ℕ → (ℝ × ℝ) := fun n => y n • p
    have hxmem (n : ℕ) : x n ∈ innermostOpenDiamond := by
      change innermostPlaneL1 ((1 - 1 / ((n : ℝ) + 2)) • p) < 2
      rw [innermostPlaneL1_smul, heq]
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hd : (0 : ℝ) < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn
      have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hn).mpr hn1
      rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2))]
      nlinarith
    have hy : Tendsto y atTop (𝓝 1) := by
      have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa using tendsto_innermost_factor 0
      simpa [y] using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
    have hx : Tendsto x atTop (𝓝 p) := by
      simpa [x] using hy.smul_const p
    exact mem_closure_of_tendsto hx (Eventually.of_forall hxmem)

/-- On the radius-two diamond, the literal external-boundary definition is
exactly agreement on segments lying in the radius-two level. -/
theorem mem_planarExternalBoundaryEdges_innermostOpenDiamond_iff {e : Lattice × Lattice} :
    e ∈ planarExternalBoundaryEdges NestedTent.height innermostOpenDiamond ↔
      AgreementDiagonal NestedTent.height e.1 e.2 ∧
        ∀ p ∈ segment ℝ (Pick.toReal e.1) (Pick.toReal e.2),
          innermostPlaneL1 p = 2 := by
  constructor
  · rintro ⟨ha, hs⟩
    refine ⟨ha, ?_⟩
    intro p hp
    have hp' := hs hp
    have hle := innermost_closure_openDiamond_subset hp'.1
    apply le_antisymm hle
    by_contra hn
    have hlt : innermostPlaneL1 p < 2 := lt_of_not_ge hn
    have hpc : p ∈ innermostOpenDiamond := hlt
    have hcc : closure (filledPlanarRegion innermostOpenDiamond)ᶜ ⊆
        innermostOpenDiamondᶜ :=
      closure_minimal (compl_subset_compl.mpr (subset_filledPlanarRegion _))
        isOpen_innermostOpenDiamond.isClosed_compl
    exact hcc hp'.2 hpc
  · rintro ⟨ha, hs⟩
    refine ⟨ha, ?_⟩
    intro p hp
    have hr := hs p hp
    exact ⟨mem_closure_innermostOpenDiamond (le_of_eq hr),
      mem_closure_compl_filled_innermostOpenDiamond (ge_of_eq hr)⟩

end FiniteParentExternalBoundary
end SquareIce

namespace SquareIce
namespace FiniteParentExternalBoundary

open TorusLimit InfiniteVolume NestedTent

private lemma innermostPlaneL1_segment_of_sameSign {a b : ℝ × ℝ} {r t : ℝ}
    (ha : innermostPlaneL1 a = r) (hb : innermostPlaneL1 b = r)
    (hx : (0 ≤ a.1 ∧ 0 ≤ b.1) ∨ (a.1 ≤ 0 ∧ b.1 ≤ 0))
    (hy : (0 ≤ a.2 ∧ 0 ≤ b.2) ∨ (a.2 ≤ 0 ∧ b.2 ≤ 0))
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    innermostPlaneL1 ((1 - t) • a + t • b) = r := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  simp only [innermostPlaneL1, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
    Prod.smul_snd, smul_eq_mul] at ha hb ⊢
  rcases hx with hx | hx
  · have hx' : |(1 - t) * a.1 + t * b.1| = (1 - t) * a.1 + t * b.1 :=
      abs_of_nonneg (by nlinarith)
    rw [hx']
    rcases hy with hy | hy
    · rw [abs_of_nonneg (show 0 ≤ (1 - t) * a.2 + t * b.2 by nlinarith)]
      rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1] at ha
      rw [abs_of_nonneg hx.2, abs_of_nonneg hy.2] at hb
      nlinarith
    · rw [abs_of_nonpos (show (1 - t) * a.2 + t * b.2 ≤ 0 by nlinarith)]
      rw [abs_of_nonneg hx.1, abs_of_nonpos hy.1] at ha
      rw [abs_of_nonneg hx.2, abs_of_nonpos hy.2] at hb
      nlinarith
  · have hx' : |(1 - t) * a.1 + t * b.1| = -((1 - t) * a.1 + t * b.1) :=
      abs_of_nonpos (by nlinarith)
    rw [hx']
    rcases hy with hy | hy
    · rw [abs_of_nonneg (show 0 ≤ (1 - t) * a.2 + t * b.2 by nlinarith)]
      rw [abs_of_nonpos hx.1, abs_of_nonneg hy.1] at ha
      rw [abs_of_nonpos hx.2, abs_of_nonneg hy.2] at hb
      nlinarith
    · rw [abs_of_nonpos (show (1 - t) * a.2 + t * b.2 ≤ 0 by nlinarith)]
      rw [abs_of_nonpos hx.1, abs_of_nonpos hy.1] at ha
      rw [abs_of_nonpos hx.2, abs_of_nonpos hy.2] at hb
      nlinarith

private lemma innermostIntCast_sameSign_adjacent (a b : ℤ)
    (hb : b = a + 1 ∨ b = a - 1) :
    ((0 : ℝ) ≤ a ∧ (0 : ℝ) ≤ b) ∨ ((a : ℝ) ≤ 0 ∧ (b : ℝ) ≤ 0) := by
  rcases hb with rfl | rfl
  · have hc : 0 ≤ a ∨ a ≤ -1 := by omega
    rcases hc with ha | ha
    · left
      exact_mod_cast (show 0 ≤ a ∧ 0 ≤ a + 1 by omega)
    · right
      exact_mod_cast (show a ≤ 0 ∧ a + 1 ≤ 0 by omega)
  · have hc : 1 ≤ a ∨ a ≤ 0 := by omega
    rcases hc with ha | ha
    · left
      exact_mod_cast (show 0 ≤ a ∧ 0 ≤ a - 1 by omega)
    · right
      exact_mod_cast (show a ≤ 0 ∧ a - 1 ≤ 0 by omega)

lemma nestedTent_radius_diagonal {u z : Lattice} (h : DiagonalAdjacent u z) :
    NestedTent.radius z = NestedTent.radius u + 2 ∨
      NestedTent.radius z = NestedTent.radius u ∨
      NestedTent.radius z = NestedTent.radius u - 2 := by
  have aux (w : Lattice) (huw : Adjacent u w) (hwz : Adjacent w z) :
      NestedTent.radius z = NestedTent.radius u + 2 ∨
        NestedTent.radius z = NestedTent.radius u ∨
        NestedTent.radius z = NestedTent.radius u - 2 := by
    rcases NestedTent.radius_adjacent huw with h1 | h1 <;>
      rcases NestedTent.radius_adjacent hwz with h2 | h2 <;> omega
  rcases h with h | h | h | h
  · subst z
    exact aux (u + (1, 0)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl (by abel))))
  · subst z
    exact aux (u - (1, 0)) (Or.inr (Or.inl (by abel)))
      (Or.inr (Or.inr (Or.inr (by abel))))
  · subst z
    exact aux (u + (1, 0)) (Or.inl rfl) (Or.inr (Or.inr (Or.inr (by abel))))
  · subst z
    exact aux (u - (1, 0)) (Or.inr (Or.inl (by abel)))
      (Or.inr (Or.inr (Or.inl (by abel))))

private lemma nestedTent_height_ne_of_radius_add_two {u z : Lattice}
    (hu : EvenFace u) (hr : NestedTent.radius z = NestedTent.radius u + 2) :
    NestedTent.height z ≠ NestedTent.height u := by
  have hradius : Even (NestedTent.radius u) := by
    unfold NestedTent.radius
    rw [EvenFace, Int.even_iff] at hu
    rw [Int.even_iff]
    rcases abs_cases u.1 with hx | hx <;> rcases abs_cases u.2 with hy | hy
    all_goals simp only [hx, hy]
    all_goals omega
  rw [Int.even_iff] at hradius
  intro hh
  rw [NestedTent.height, NestedTent.height, hr] at hh
  unfold NestedTent.profile at hh
  split_ifs at hh <;> omega

/-- For this radial height, every agreement edge joins equal-radius faces. -/
lemma nestedTent_radius_eq_of_agreementDiagonal {u z : Lattice}
    (h : AgreementDiagonal NestedTent.height u z) :
    NestedTent.radius z = NestedTent.radius u := by
  have hh : NestedTent.height z = NestedTent.height u :=
    (evenSpin_eq_iff_height_eq NestedTent.height_zero NestedTent.height_oneLipschitz
      h.1 h.2.1).mp h.2.2
  rcases nestedTent_radius_diagonal h.1 with hr | hr | hr
  · exact False.elim (nestedTent_height_ne_of_radius_add_two h.2.1 hr hh)
  · exact hr
  · have hr' : NestedTent.radius u = NestedTent.radius z + 2 := by omega
    exact False.elim ((nestedTent_height_ne_of_radius_add_two
      (evenFace_of_diagonal h.1 h.2.1) hr').symm hh)

/-- Every point of an agreement segment has the same Manhattan radius as its
endpoints. -/
theorem nestedTent_planeL1_eq_of_mem_agreementSegment {u z : Lattice}
    (h : AgreementDiagonal NestedTent.height u z) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ (Pick.toReal u) (Pick.toReal z)) :
    innermostPlaneL1 p = (NestedTent.radius u : ℝ) := by
  have hd := h.1
  have hx := innermostIntCast_sameSign_adjacent u.1 z.1 (by
    rcases hd with hd | hd | hd | hd <;> subst z <;> simp)
  have hd' := h.1
  have hy := innermostIntCast_sameSign_adjacent u.2 z.2 (by
    rcases hd' with hd | hd | hd | hd <;> subst z <;> simp <;> omega)
  rw [segment_eq_image] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  apply innermostPlaneL1_segment_of_sameSign (innermostPlaneL1_toReal u) _
    (by simpa [Pick.toReal] using hx) (by simpa [Pick.toReal] using hy) ht
  rw [innermostPlaneL1_toReal, nestedTent_radius_eq_of_agreementDiagonal h]

lemma dualBoundaryAdj_adjacent_witnesses {u z : Lattice}
    (h : dualBoundaryAdj (complementComponent NestedTent.height innermostSeed) u z) :
    ∃ v w, OddFace v ∧ OddFace w ∧ Adjacent u v ∧ Adjacent u w ∧
      Adjacent z v ∧ Adjacent z w ∧
      ((v ∈ complementComponent NestedTent.height innermostSeed ∧
          w ∉ complementComponent NestedTent.height innermostSeed) ∨
        (w ∈ complementComponent NestedTent.height innermostSeed ∧
          v ∉ complementComponent NestedTent.height innermostSeed)) := by
  obtain ⟨huz, hue, hze, v, w, hv, hw, hcut, hsum⟩ := h
  have hv' := hv
  obtain ⟨a, ha⟩ := hue
  obtain ⟨b, hb⟩ := hv
  have hvw := hcut.1
  rw [diagonalAdjacent_iff_coords] at huz hvw
  have hs1 : u.1 + z.1 = v.1 + w.1 := congrArg Prod.fst hsum
  have hs2 : u.2 + z.2 = v.2 + w.2 := congrArg Prod.snd hsum
  have huv : Adjacent u v := by
    rw [adjacent_iff_coords]
    rcases huz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hvw with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> omega
  have huw : Adjacent u w := by
    rw [adjacent_iff_coords]
    rcases huz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hvw with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> omega
  have hzv : Adjacent z v := by
    rw [adjacent_iff_coords]
    rcases huz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hvw with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> omega
  have hzw : Adjacent z w := by
    rw [adjacent_iff_coords]
    rcases huz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hvw with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> omega
  exact ⟨v, w, hv', hw, huv, huw, hzv, hzw, hcut.2⟩

private lemma nestedTent_eq_zero_of_radius_zero {z : Lattice}
    (hz : NestedTent.radius z = 0) : z = 0 := by
  unfold NestedTent.radius at hz
  rcases abs_cases z.1 with hx | hx <;> rcases abs_cases z.2 with hy | hy <;>
    simp only [hx, hy] at hz
  all_goals apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> omega

/-- Every dual-interface edge of this component lies on radius two. -/
lemma nestedTent_radius_eq_two_of_innermostDualBoundaryAdj {u z : Lattice}
    (h : dualBoundaryAdj (complementComponent NestedTent.height innermostSeed) u z) :
    NestedTent.radius u = 2 := by
  obtain ⟨v, w, hv, hw, huv, huw, hzv, hzw, hcut⟩ :=
    dualBoundaryAdj_adjacent_witnesses h
  have ha : AgreementDiagonal NestedTent.height u z :=
    agreementDiagonal_of_dualBoundaryAdj_component oddFace_innermostSeed h
  have hr : NestedTent.radius z = NestedTent.radius u :=
    nestedTent_radius_eq_of_agreementDiagonal ha
  have hrv : NestedTent.radius v = 1 ∨ NestedTent.radius w = 1 := by
    rcases hcut with hcut | hcut
    · exact Or.inl (mem_innermostComplementComponent_iff_radius.mp hcut.1)
    · exact Or.inr (mem_innermostComplementComponent_iff_radius.mp hcut.1)
  have hu02 : NestedTent.radius u = 0 ∨ NestedTent.radius u = 2 := by
    rcases hrv with hrv | hrw
    · rcases NestedTent.radius_adjacent huv with h | h <;> omega
    · rcases NestedTent.radius_adjacent huw with h | h <;> omega
  rcases hu02 with hu0 | hu2
  · have hu : u = 0 := nestedTent_eq_zero_of_radius_zero hu0
    have hz : z = 0 := nestedTent_eq_zero_of_radius_zero (by omega)
    subst u
    subst z
    have hd := ha.1
    rw [diagonalAdjacent_iff_coords] at hd
    omega
  · exact hu2

/-- The actual external agreement-edge set of the radius-two diamond is the
full oriented dual interface of the radius-one component. -/
theorem mem_planarExternalBoundaryEdges_innermostOpenDiamond_iff_dualBoundaryAdj
    {u z : Lattice} :
    (u, z) ∈ planarExternalBoundaryEdges NestedTent.height innermostOpenDiamond ↔
      dualBoundaryAdj (complementComponent NestedTent.height innermostSeed) u z := by
  rw [show (u, z) ∈ planarExternalBoundaryEdges NestedTent.height innermostOpenDiamond ↔
    AgreementDiagonal NestedTent.height u z ∧
      ∀ p ∈ segment ℝ (Pick.toReal u) (Pick.toReal z), innermostPlaneL1 p = 2 from
      mem_planarExternalBoundaryEdges_innermostOpenDiamond_iff]
  constructor
  · rintro ⟨ha, hs⟩
    have hu : NestedTent.radius u = 2 := by
      have hp := hs (Pick.toReal u) (left_mem_segment ℝ _ _)
      rw [innermostPlaneL1_toReal] at hp
      exact_mod_cast hp
    have hz : NestedTent.radius z = 2 := by
      have hp := hs (Pick.toReal z) (right_mem_segment ℝ _ _)
      rw [innermostPlaneL1_toReal] at hp
      exact_mod_cast hp
    rcases ha.1 with hd | hd | hd | hd
    · subst z
      apply (dualBoundaryGraph_adj_northeast _ u ha.2.1).mpr
      rcases NestedTent.radius_add_one_cases u.1 with hx | hx <;>
        rcases NestedTent.radius_add_one_cases u.2 with hy | hy
      all_goals simp only [mem_innermostComplementComponent_iff_radius]
      all_goals unfold NestedTent.radius at *
      all_goals simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero,
        sub_eq_add_neg, Prod.fst_neg, Prod.snd_neg, neg_neg] at *
      all_goals omega
    · subst z
      apply (dualBoundaryGraph_adj_southwest _ u ha.2.1).mpr
      rcases NestedTent.radius_sub_one_cases u.1 with hx | hx <;>
        rcases NestedTent.radius_sub_one_cases u.2 with hy | hy
      all_goals simp only [mem_innermostComplementComponent_iff_radius]
      all_goals unfold NestedTent.radius at *
      all_goals simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero,
        sub_eq_add_neg, Prod.fst_neg, Prod.snd_neg, neg_neg] at *
      all_goals omega
    · subst z
      apply (dualBoundaryGraph_adj_southeast _ u ha.2.1).mpr
      rcases NestedTent.radius_add_one_cases u.1 with hx | hx <;>
        rcases NestedTent.radius_sub_one_cases u.2 with hy | hy
      all_goals simp only [mem_innermostComplementComponent_iff_radius]
      all_goals unfold NestedTent.radius at *
      all_goals simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero,
        sub_eq_add_neg, Prod.fst_neg, Prod.snd_neg, neg_neg] at *
      all_goals omega
    · subst z
      apply (dualBoundaryGraph_adj_northwest _ u ha.2.1).mpr
      rcases NestedTent.radius_sub_one_cases u.1 with hx | hx <;>
        rcases NestedTent.radius_add_one_cases u.2 with hy | hy
      all_goals simp only [mem_innermostComplementComponent_iff_radius]
      all_goals unfold NestedTent.radius at *
      all_goals simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero,
        sub_eq_add_neg, Prod.fst_neg, Prod.snd_neg, neg_neg] at *
      all_goals omega
  · intro h
    have ha : AgreementDiagonal NestedTent.height u z :=
      agreementDiagonal_of_dualBoundaryAdj_component oddFace_innermostSeed h
    have hu := nestedTent_radius_eq_two_of_innermostDualBoundaryAdj h
    exact ⟨ha, fun p hp => by
      rw [nestedTent_planeL1_eq_of_mem_agreementSegment ha hp, hu]
      norm_num⟩

end FiniteParentExternalBoundary
end SquareIce

namespace SquareIce
namespace FiniteParentExternalBoundary

open TorusLimit InfiniteVolume NestedTent Filter

lemma nestedTent_even_radius_of_evenFace {u : Lattice} (hu : EvenFace u) :
    Even (NestedTent.radius u) := by
  unfold NestedTent.radius
  rw [EvenFace, Int.even_iff] at hu
  rw [Int.even_iff]
  rcases abs_cases u.1 with hx | hx <;> rcases abs_cases u.2 with hy | hy
  all_goals simp only [hx, hy]
  all_goals omega

lemma convex_innermostOpenDiamond : Convex ℝ innermostOpenDiamond := by
  intro x hx y hy a b ha hb hab
  simp only [innermostOpenDiamond, Set.mem_ofPred_eq] at hx hy ⊢
  have hxc : |(a • x + b • y).1| ≤ a * |x.1| + b * |y.1| := by
    change |a * x.1 + b * y.1| ≤ _
    calc
      |a * x.1 + b * y.1| ≤ |a * x.1| + |b * y.1| := abs_add_le _ _
      _ = a * |x.1| + b * |y.1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hyc : |(a • x + b • y).2| ≤ a * |x.2| + b * |y.2| := by
    change |a * x.2 + b * y.2| ≤ _
    calc
      |a * x.2 + b * y.2| ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
      _ = a * |x.2| + b * |y.2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  change |(a • x + b • y).1| + |(a • x + b • y).2| < 2
  calc
    _ ≤ a * innermostPlaneL1 x + b * innermostPlaneL1 y := by
      simp only [innermostPlaneL1]
      nlinarith
    _ < a * 2 + b * 2 := by
      rcases eq_or_lt_of_le ha with ha0 | ha0
      · have hb1 : b = 1 := by linarith
        simp [← ha0, hb1, hy]
      · have h1 := mul_lt_mul_of_pos_left hx ha0
        have h2 := mul_le_mul_of_nonneg_left hy.le hb
        linarith
    _ = 2 := by calc
      a * 2 + b * 2 = (a + b) * 2 := by ring
      _ = 2 := by rw [hab, one_mul]

lemma innermostOpenDiamond_subset_agreementComplement :
    innermostOpenDiamond ⊆ (embeddedAgreementEdges NestedTent.height)ᶜ := by
  rintro p hp ⟨u, z, ha, hseg⟩
  have hr0 : NestedTent.radius u ≠ 0 := by
    intro hr
    have hu := nestedTent_eq_zero_of_radius_zero hr
    have hz0 : NestedTent.radius z = 0 := by
      rw [nestedTent_radius_eq_of_agreementDiagonal ha]
      exact hr
    have hz := nestedTent_eq_zero_of_radius_zero hz0
    subst u
    subst z
    have hd := ha.1
    rw [diagonalAdjacent_iff_coords] at hd
    omega
  have hre := nestedTent_even_radius_of_evenFace ha.2.1
  rw [Int.even_iff] at hre
  have hrn := NestedTent.radius_nonneg u
  have hr2 : 2 ≤ NestedTent.radius u := by omega
  have hp2 : 2 ≤ innermostPlaneL1 p := by
    rw [nestedTent_planeL1_eq_of_mem_agreementSegment ha hseg]
    exact_mod_cast hr2
  exact (not_le_of_gt hp) hp2

lemma innermost_seed_mem_openDiamond :
    Pick.toReal innermostSeed ∈ innermostOpenDiamond := by
  norm_num [innermostOpenDiamond, innermostPlaneL1, innermostSeed, Pick.toReal]

lemma innermostOpenDiamond_subset_planarComponent :
    innermostOpenDiamond ⊆ connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
      (Pick.toReal innermostSeed) :=
  convex_innermostOpenDiamond.isPreconnected.subset_connectedComponentIn
    innermost_seed_mem_openDiamond innermostOpenDiamond_subset_agreementComplement

lemma innermostExternalCircuit_radius_eq_two {u : Lattice}
    (hu : u ∈ innermostExternalCircuit) : NestedTent.radius u = 2 := by
  simp only [innermostExternalCircuit, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [NestedTent.radius]

lemma innermostExternalCircuit_boundary_planeL1 {p : ℝ × ℝ}
    (hp : p ∈ (agreementCircuitPolygon signedCircuit_innermostExternalCircuit).boundary) :
    innermostPlaneL1 p = 2 := by
  obtain ⟨k, hk, hseg⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary
    signedCircuit_innermostExternalCircuit hp
  have ha := List.isChain_iff_getElem.mp signedCircuit_innermostExternalCircuit.path.2 k hk
  have hk0 : k < innermostExternalCircuit.length := by omega
  rw [nestedTent_planeL1_eq_of_mem_agreementSegment ha hseg,
    innermostExternalCircuit_radius_eq_two (List.getElem_mem hk0)]
  norm_num

lemma innermost_seed_mem_jordan :
    Pick.toReal innermostSeed ∈ boundedComplementInterior
      (agreementCircuitPolygon signedCircuit_innermostExternalCircuit) := by
  have h := tripleCommonFace_mem_interior 0
  exact h

lemma innermostOpenDiamond_subset_jordan :
    innermostOpenDiamond ⊆ boundedComplementInterior
      (agreementCircuitPolygon signedCircuit_innermostExternalCircuit) := by
  have hsub : innermostOpenDiamond ⊆
      (agreementCircuitPolygon signedCircuit_innermostExternalCircuit).boundaryᶜ := by
    intro p hp hpb
    have hr := innermostExternalCircuit_boundary_planeL1 hpb
    change innermostPlaneL1 p < 2 at hp
    linarith
  intro p hp
  have hmem : p ∈ connectedComponentIn
      (agreementCircuitPolygon signedCircuit_innermostExternalCircuit).boundaryᶜ
      (Pick.toReal innermostSeed) :=
    convex_innermostOpenDiamond.isPreconnected.subset_connectedComponentIn
      innermost_seed_mem_openDiamond hsub hp
  refine ⟨hsub hp, ?_⟩
  rw [← connectedComponentIn_eq hmem]
  exact innermost_seed_mem_jordan.2

def innermostVertex : ℕ → Lattice
  | 0 => (2, 0)
  | 1 => (1, 1)
  | 2 => (0, 2)
  | 3 => (-1, 1)
  | 4 => (-2, 0)
  | 5 => (-1, -1)
  | 6 => (0, -2)
  | 7 => (1, -1)
  | _ => (2, 0)

/-- An explicit polygon presentation of the radius-two circuit. -/
def innermostPolygon : Pick.LatticePolygon where
  n := 8
  pos := by norm_num
  vert := fun i : ZMod 8 => innermostVertex i.val

lemma innermostPolygon_eq_circuit :
    innermostPolygon = agreementCircuitPolygon signedCircuit_innermostExternalCircuit := by
  have hlen : innermostExternalCircuit.dropLast.length = 8 := by
    norm_num [innermostExternalCircuit]
  unfold innermostPolygon agreementCircuitPolygon closedListPolygon
  cases hlen
  congr 1
  funext i
  fin_cases i <;> rfl

lemma innermost_mem_circuitBoundary_of_planeL1_eq_two {p : ℝ × ℝ}
    (hp : innermostPlaneL1 p = 2) :
    p ∈ (agreementCircuitPolygon signedCircuit_innermostExternalCircuit).boundary := by
  rw [← innermostPolygon_eq_circuit]
  have edge (i : ZMod 8) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (heq : p = (1 - t) • Pick.toReal (innermostVertex i.val) +
        t • Pick.toReal (innermostVertex (i + (1 : ZMod 8)).val)) :
      p ∈ innermostPolygon.boundary := by
    rw [Pick.LatticePolygon.boundary]
    apply Set.mem_iUnion.mpr ⟨i, ?_⟩
    change p ∈ segment ℝ (Pick.toReal (innermostVertex i.val))
      (Pick.toReal (innermostVertex (i + (1 : ZMod 8)).val))
    rw [segment_eq_image]
    exact ⟨t, ht, heq.symm⟩
  have hv0 : (0 : ZMod 8).val = 0 := by decide
  have hv1 : (1 : ZMod 8).val = 1 := by decide
  by_cases hx : 0 ≤ p.1 <;> by_cases hy : 0 ≤ p.2
  · rw [innermostPlaneL1, abs_of_nonneg hx, abs_of_nonneg hy] at hp
    by_cases hyle : p.2 ≤ 1
    · apply edge 0 p.2 ⟨hy, hyle⟩
      apply Prod.ext <;> norm_num [innermostPolygon, innermostVertex, Pick.toReal, ZMod.val_ofNat, ZMod.val_zero, ZMod.val_one, hv0, hv1] <;> linarith
    · apply edge 1 (p.2 - 1) ⟨by linarith, by linarith⟩
      apply Prod.ext <;> norm_num [innermostPolygon, innermostVertex, Pick.toReal, ZMod.val_ofNat, ZMod.val_zero, ZMod.val_one, hv0, hv1] <;> linarith
  · rw [innermostPlaneL1, abs_of_nonneg hx, abs_of_nonpos (le_of_not_ge hy)] at hp
    by_cases hy1 : -1 ≤ p.2
    · apply edge 7 (1 + p.2) ⟨by linarith, by linarith⟩
      apply Prod.ext <;> norm_num [innermostPolygon, innermostVertex, Pick.toReal, ZMod.val_ofNat, ZMod.val_zero, ZMod.val_one, hv0, hv1] <;> linarith
    · apply edge 6 (2 + p.2) ⟨by linarith, by linarith⟩
      apply Prod.ext <;> norm_num [innermostPolygon, innermostVertex, Pick.toReal, ZMod.val_ofNat, ZMod.val_zero, ZMod.val_one, hv0, hv1] <;> linarith
  · rw [innermostPlaneL1, abs_of_nonpos (le_of_not_ge hx), abs_of_nonneg hy] at hp
    by_cases hy1 : 1 ≤ p.2
    · apply edge 2 (2 - p.2) ⟨by linarith, by linarith⟩
      apply Prod.ext <;> norm_num [innermostPolygon, innermostVertex, Pick.toReal, ZMod.val_ofNat, ZMod.val_zero, ZMod.val_one, hv0, hv1] <;> linarith
    · apply edge 3 (1 - p.2) ⟨by linarith, by linarith⟩
      apply Prod.ext <;> norm_num [innermostPolygon, innermostVertex, Pick.toReal, ZMod.val_ofNat, ZMod.val_zero, ZMod.val_one, hv0, hv1] <;> linarith
  · rw [innermostPlaneL1, abs_of_nonpos (le_of_not_ge hx),
      abs_of_nonpos (le_of_not_ge hy)] at hp
    by_cases hy1 : -1 ≤ p.2
    · apply edge 4 (-p.2) ⟨by linarith, by linarith⟩
      apply Prod.ext <;> norm_num [innermostPolygon, innermostVertex, Pick.toReal, ZMod.val_ofNat, ZMod.val_zero, ZMod.val_one, hv0, hv1] <;> linarith
    · apply edge 5 (-1 - p.2) ⟨by linarith, by linarith⟩
      apply Prod.ext <;> norm_num [innermostPolygon, innermostVertex, Pick.toReal, ZMod.val_ofNat, ZMod.val_zero, ZMod.val_one, hv0, hv1] <;> linarith

lemma innermost_jordan_subset_openDiamond :
    boundedComplementInterior (agreementCircuitPolygon signedCircuit_innermostExternalCircuit) ⊆
      innermostOpenDiamond := by
  intro p hpJ
  by_contra hp
  change ¬ innermostPlaneL1 p < 2 at hp
  have hp2 : 2 ≤ innermostPlaneL1 p := le_of_not_gt hp
  have hgt : 2 < innermostPlaneL1 p := by
    by_contra hn
    have heq : innermostPlaneL1 p = 2 := le_antisymm (le_of_not_gt hn) hp2
    exact hpJ.1 (innermost_mem_circuitBoundary_of_planeL1_eq_two heq)
  let S : Set (ℝ × ℝ) :=
    (fun t : ℝ => p + t • innermostOutwardDirection p) '' Set.Ici 0
  have hpre : IsPreconnected S := by
    apply (convex_Ici 0).isPreconnected.image
    fun_prop
  have hpS : p ∈ S := ⟨0, by simp, by simp⟩
  have hsub : S ⊆ (agreementCircuitPolygon signedCircuit_innermostExternalCircuit).boundaryᶜ := by
    rintro q ⟨t, ht, rfl⟩ hqb
    have hr := innermostExternalCircuit_boundary_planeL1 hqb
    rw [innermostPlaneL1_add_outward p ht] at hr
    have ht0 : 0 ≤ t := ht
    linarith
  have hScomp : S ⊆ connectedComponentIn
      (agreementCircuitPolygon signedCircuit_innermostExternalCircuit).boundaryᶜ p :=
    hpre.subset_connectedComponentIn hpS hsub
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hpJ.2
  let t : ℝ := max R 0 + 1
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hRt : R < t := by
    dsimp [t]
    exact lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  let q : ℝ × ℝ := p + t • innermostOutwardDirection p
  have hqball := hR (hScomp (show q ∈ S from ⟨t, ht0, rfl⟩))
  rw [Metric.mem_closedBall, dist_zero_right] at hqball
  have hx : |q.1| = |p.1| + t := by
    change |p.1 + t * (if 0 ≤ p.1 then (1 : ℝ) else -1)| = |p.1| + t
    by_cases h : 0 ≤ p.1
    · rw [if_pos h, abs_of_nonneg (by nlinarith), abs_of_nonneg h]
      ring
    · have h' : p.1 < 0 := lt_of_not_ge h
      rw [if_neg h, abs_of_nonpos (by nlinarith), abs_of_neg h']
      ring
  have hnorm : t ≤ ‖q‖ := by
    calc
      t ≤ |p.1| + t := le_add_of_nonneg_left (abs_nonneg _)
      _ = |q.1| := hx.symm
      _ = ‖q.1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖q‖ := by
        rw [Prod.norm_def]
        exact le_max_left _ _
  linarith

/-- The radius-two open diamond is exactly the circuit's bounded Jordan side. -/
theorem innermost_jordan_eq_openDiamond :
    boundedComplementInterior (agreementCircuitPolygon signedCircuit_innermostExternalCircuit) =
      innermostOpenDiamond :=
  Subset.antisymm innermost_jordan_subset_openDiamond innermostOpenDiamond_subset_jordan

lemma innermost_planarComponent_subset_jordan :
    connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
      (Pick.toReal innermostSeed) ⊆
        boundedComplementInterior (agreementCircuitPolygon signedCircuit_innermostExternalCircuit) := by
  intro p hp
  have hq := planarComponent_subset_of_surroundingAgreementCircuit
    signedCircuit_innermostExternalCircuit hp
  refine ⟨connectedComponentIn_subset _ _ hq, ?_⟩
  rw [← connectedComponentIn_eq hq]
  exact innermost_seed_mem_jordan.2

/-- The actual planar component is exhausted by the explicit radius-two
Jordan interior. -/
theorem innermost_planarComponent_eq_jordan :
    connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
      (Pick.toReal innermostSeed) =
        boundedComplementInterior (agreementCircuitPolygon signedCircuit_innermostExternalCircuit) := by
  apply Subset.antisymm innermost_planarComponent_subset_jordan
  rw [innermost_jordan_eq_openDiamond]
  exact innermostOpenDiamond_subset_planarComponent

theorem innermost_planarComponent_eq_openDiamond :
    connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
      (Pick.toReal innermostSeed) = innermostOpenDiamond :=
  innermost_planarComponent_eq_jordan.trans innermost_jordan_eq_openDiamond

/-- Final external edge-set identification on the actual planar component. -/
theorem innermost_planarExternalBoundaryEdges_eq_dualBoundary :
    planarExternalBoundaryEdges NestedTent.height
      (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
        (Pick.toReal innermostSeed)) =
      {e | dualBoundaryAdj (complementComponent NestedTent.height innermostSeed) e.1 e.2} := by
  rw [innermost_planarComponent_eq_openDiamond]
  ext ⟨u, z⟩
  exact mem_planarExternalBoundaryEdges_innermostOpenDiamond_iff_dualBoundaryAdj

/-- The same identification with the edge set of the existing finite dual graph. -/
theorem innermost_planarExternalBoundaryEdges_eq_graphEdges :
    planarExternalBoundaryEdges NestedTent.height
      (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
        (Pick.toReal innermostSeed)) =
      {e | (dualBoundaryGraph (complementComponent NestedTent.height innermostSeed)).Adj
        e.1 e.2} :=
  innermost_planarExternalBoundaryEdges_eq_dualBoundary

end FiniteParentExternalBoundary
end SquareIce
