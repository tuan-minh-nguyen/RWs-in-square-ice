import SquareIce.TorusLimit.PlanarExternalBoundaryRadiusThree

set_option warningAsError true

/-!
# Planar identification of the radius-three external boundary

The radius-three planar component of `NestedTent` is the open Manhattan
annulus between radii two and four.  Its hole is filled by
`filledPlanarRegion`; consequently only the radius-four agreement circuit is
external.  In particular, the radius-two interface is not assumed to be
external.
-/

open Set Metric
open scoped Topology

namespace SquareIce
namespace FiniteParentExternalBoundary

open TorusLimit InfiniteVolume NestedTent Filter

/-- The actual planar component of the radius-three odd seed. -/
def radiusThreePlanarComponent : Set (ℝ × ℝ) :=
  connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
    (Pick.toReal NestedTent.seedInner)

/-- The open Manhattan annulus between the two dual interfaces. -/
def radiusThreeOpenAnnulus : Set (ℝ × ℝ) :=
  {p | 2 < innermostPlaneL1 p ∧ innermostPlaneL1 p < 4}

/-- The open exterior of the radius-four agreement circuit. -/
def radiusThreeOpenExterior : Set (ℝ × ℝ) :=
  {p | 4 < innermostPlaneL1 p}

lemma isOpen_radiusThreeOpenAnnulus : IsOpen radiusThreeOpenAnnulus :=
  isOpen_lt continuous_const continuous_innermostPlaneL1 |>.inter
    (isOpen_lt continuous_innermostPlaneL1 continuous_const)

lemma isOpen_radiusThreeOpenExterior : IsOpen radiusThreeOpenExterior :=
  isOpen_lt continuous_const continuous_innermostPlaneL1

/-- Every edge of an actual signed agreement circuit belongs to the embedded
agreement graph. -/
lemma mem_embeddedAgreementEdges_of_mem_agreementCircuitPolygon_boundary
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {p : ℝ × ℝ}
    (hp : p ∈ (agreementCircuitPolygon C).boundary) :
    p ∈ embeddedAgreementEdges h := by
  obtain ⟨k, hk, hseg⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hp
  exact ⟨γ[k], γ[k + 1], List.isChain_iff_getElem.mp C.path.2 k hk, hseg⟩

/-- The complete radius-two Manhattan circle is an agreement barrier. -/
lemma radiusThree_mem_embedded_of_planeL1_eq_two {p : ℝ × ℝ}
    (hp : innermostPlaneL1 p = 2) : p ∈ embeddedAgreementEdges NestedTent.height :=
  mem_embeddedAgreementEdges_of_mem_agreementCircuitPolygon_boundary
    signedCircuit_innermostExternalCircuit
    (innermost_mem_circuitBoundary_of_planeL1_eq_two hp)

private lemma radiusThree_agreement_of_mem_outerCycle {u z : Lattice}
    (h : s(u,z) ∈ radiusThreeOuterCycle.edges) :
    AgreementDiagonal NestedTent.height u z :=
  (radiusThreeOuterCycle_edge_support.mp h).1

/-- Every point of the radius-four Manhattan circle lies on one of the
sixteen concrete outer agreement edges. -/
lemma radiusThree_mem_embedded_of_planeL1_eq_four {p : ℝ × ℝ}
    (hp : innermostPlaneL1 p = 4) : p ∈ embeddedAgreementEdges NestedTent.height := by
  by_cases hx : 0 ≤ p.1 <;> by_cases hy : 0 ≤ p.2
  · rw [innermostPlaneL1, abs_of_nonneg hx, abs_of_nonneg hy] at hp
    by_cases hy1 : p.2 ≤ 1
    · refine ⟨(4,0), (3,1), radiusThree_agreement_of_mem_outerCycle (by decide), ?_⟩
      rw [segment_eq_image]
      refine ⟨p.2, ⟨hy, hy1⟩, ?_⟩
      apply Prod.ext <;> (norm_num [Pick.toReal]; try linarith)
    by_cases hy2 : p.2 ≤ 2
    · refine ⟨(3,1), (2,2), radiusThree_agreement_of_mem_outerCycle (by decide), ?_⟩
      rw [segment_eq_image]
      refine ⟨p.2 - 1, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> (norm_num [Pick.toReal]; try linarith)
    by_cases hy3 : p.2 ≤ 3
    · refine ⟨(2,2), (1,3), radiusThree_agreement_of_mem_outerCycle (by decide), ?_⟩
      rw [segment_eq_image]
      refine ⟨p.2 - 2, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> (norm_num [Pick.toReal]; try linarith)
    · refine ⟨(1,3), (0,4), radiusThree_agreement_of_mem_outerCycle (by decide), ?_⟩
      rw [segment_eq_image]
      refine ⟨p.2 - 3, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> (norm_num [Pick.toReal]; try linarith)
  · rw [innermostPlaneL1, abs_of_nonneg hx, abs_of_nonpos (le_of_not_ge hy)] at hp
    by_cases hy1 : -1 ≤ p.2
    · refine ⟨(3,-1), (4,0), radiusThree_agreement_of_mem_outerCycle (by decide), ?_⟩
      rw [segment_eq_image]
      refine ⟨1 + p.2, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> (norm_num [Pick.toReal]; try linarith)
    by_cases hy2 : -2 ≤ p.2
    · refine ⟨(2,-2), (3,-1), radiusThree_agreement_of_mem_outerCycle (by decide), ?_⟩
      rw [segment_eq_image]
      refine ⟨2 + p.2, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> (norm_num [Pick.toReal]; try linarith)
    by_cases hy3 : -3 ≤ p.2
    · refine ⟨(1,-3), (2,-2), radiusThree_agreement_of_mem_outerCycle (by decide), ?_⟩
      rw [segment_eq_image]
      refine ⟨3 + p.2, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> (norm_num [Pick.toReal]; try linarith)
    · refine ⟨(0,-4), (1,-3), radiusThree_agreement_of_mem_outerCycle (by decide), ?_⟩
      rw [segment_eq_image]
      refine ⟨4 + p.2, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> (norm_num [Pick.toReal]; try linarith)
  · rw [innermostPlaneL1, abs_of_nonpos (le_of_not_ge hx), abs_of_nonneg hy] at hp
    by_cases hy3 : 3 ≤ p.2
    · refine ⟨(-1,3), (0,4), radiusThree_agreement_of_mem_outerCycle (by decide), ?_⟩
      rw [segment_eq_image]
      refine ⟨p.2 - 3, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> (norm_num [Pick.toReal]; try linarith)
    by_cases hy2 : 2 ≤ p.2
    · refine ⟨(-2,2), (-1,3), radiusThree_agreement_of_mem_outerCycle (by decide), ?_⟩
      rw [segment_eq_image]
      refine ⟨p.2 - 2, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> (norm_num [Pick.toReal]; try linarith)
    by_cases hy1 : 1 ≤ p.2
    · refine ⟨(-3,1), (-2,2), radiusThree_agreement_of_mem_outerCycle (by decide), ?_⟩
      rw [segment_eq_image]
      refine ⟨p.2 - 1, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> (norm_num [Pick.toReal]; try linarith)
    · refine ⟨(-4,0), (-3,1), radiusThree_agreement_of_mem_outerCycle (by decide), ?_⟩
      rw [segment_eq_image]
      refine ⟨p.2, ⟨hy, by linarith⟩, ?_⟩
      apply Prod.ext <;> (norm_num [Pick.toReal]; try linarith)
  · rw [innermostPlaneL1, abs_of_nonpos (le_of_not_ge hx),
      abs_of_nonpos (le_of_not_ge hy)] at hp
    by_cases hy1 : -1 ≤ p.2
    · refine ⟨(-4,0), (-3,-1), radiusThree_agreement_of_mem_outerCycle (by decide), ?_⟩
      rw [segment_eq_image]
      refine ⟨-p.2, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> (norm_num [Pick.toReal]; try linarith)
    by_cases hy2 : -2 ≤ p.2
    · refine ⟨(-3,-1), (-2,-2), radiusThree_agreement_of_mem_outerCycle (by decide), ?_⟩
      rw [segment_eq_image]
      refine ⟨-1 - p.2, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> (norm_num [Pick.toReal]; try linarith)
    by_cases hy3 : -3 ≤ p.2
    · refine ⟨(-2,-2), (-1,-3), radiusThree_agreement_of_mem_outerCycle (by decide), ?_⟩
      rw [segment_eq_image]
      refine ⟨-2 - p.2, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> (norm_num [Pick.toReal]; try linarith)
    · refine ⟨(-1,-3), (0,-4), radiusThree_agreement_of_mem_outerCycle (by decide), ?_⟩
      rw [segment_eq_image]
      refine ⟨-3 - p.2, ⟨by linarith, by linarith⟩, ?_⟩
      apply Prod.ext <;> (norm_num [Pick.toReal]; try linarith)

/-- A convex strip in one of the four closed coordinate quadrants. -/
private def radiusThreeStrip (sx sy : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ sx * p.1 ∧ 0 ≤ sy * p.2 ∧
    2 < sx * p.1 + sy * p.2 ∧ sx * p.1 + sy * p.2 < 4}

private lemma convex_radiusThreeStrip (sx sy : ℝ) : Convex ℝ (radiusThreeStrip sx sy) := by
  intro x hx y hy a b ha hb hab
  simp only [radiusThreeStrip, mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := mul_nonneg ha hx.1
    have h2 := mul_nonneg hb hy.1
    nlinarith
  · have h1 := mul_nonneg ha hx.2.1
    have h2 := mul_nonneg hb hy.2.1
    nlinarith
  · by_cases ha0 : a = 0
    · subst a
      have hb1 : b = 1 := by linarith
      subst b
      simpa using hy.2.2.1
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 := mul_lt_mul_of_pos_left hx.2.2.1 ha'
      have h2 := mul_le_mul_of_nonneg_left hy.2.2.1.le hb
      nlinarith
  · by_cases ha0 : a = 0
    · subst a
      have hb1 : b = 1 := by linarith
      subst b
      simpa using hy.2.2.2
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 := mul_lt_mul_of_pos_left hx.2.2.2 ha'
      have h2 := mul_le_mul_of_nonneg_left hy.2.2.2.le hb
      nlinarith

private lemma radiusThreeStrip_union :
    ((radiusThreeStrip 1 1 ∪ radiusThreeStrip (-1) 1) ∪
      radiusThreeStrip (-1) (-1)) ∪ radiusThreeStrip 1 (-1) =
        radiusThreeOpenAnnulus := by
  ext p
  constructor
  · rintro (((h | h) | h) | h)
    · rcases h with ⟨hx, hy, hlo, hhi⟩
      simp only [one_mul] at hx hy hlo hhi
      exact ⟨by simpa [radiusThreeOpenAnnulus, innermostPlaneL1,
        abs_of_nonneg hx, abs_of_nonneg hy] using hlo,
        by simpa [innermostPlaneL1, abs_of_nonneg hx, abs_of_nonneg hy] using hhi⟩
    · rcases h with ⟨hx, hy, hlo, hhi⟩
      simp only [neg_one_mul, one_mul] at hx hy hlo hhi
      have hx' : p.1 ≤ 0 := by linarith
      exact ⟨by simpa [radiusThreeOpenAnnulus, innermostPlaneL1,
        abs_of_nonpos hx', abs_of_nonneg hy] using hlo,
        by simpa [innermostPlaneL1, abs_of_nonpos hx', abs_of_nonneg hy] using hhi⟩
    · rcases h with ⟨hx, hy, hlo, hhi⟩
      simp only [neg_one_mul] at hx hy hlo hhi
      have hx' : p.1 ≤ 0 := by linarith
      have hy' : p.2 ≤ 0 := by linarith
      exact ⟨by simpa [radiusThreeOpenAnnulus, innermostPlaneL1,
        abs_of_nonpos hx', abs_of_nonpos hy'] using hlo,
        by simpa [innermostPlaneL1, abs_of_nonpos hx', abs_of_nonpos hy'] using hhi⟩
    · rcases h with ⟨hx, hy, hlo, hhi⟩
      simp only [one_mul, neg_one_mul] at hx hy hlo hhi
      have hy' : p.2 ≤ 0 := by linarith
      exact ⟨by simpa [radiusThreeOpenAnnulus, innermostPlaneL1,
        abs_of_nonneg hx, abs_of_nonpos hy'] using hlo,
        by simpa [innermostPlaneL1, abs_of_nonneg hx, abs_of_nonpos hy'] using hhi⟩
  · intro hp
    change 2 < innermostPlaneL1 p ∧ innermostPlaneL1 p < 4 at hp
    by_cases hx : 0 ≤ p.1 <;> by_cases hy : 0 ≤ p.2
    · refine Or.inl (Or.inl (Or.inl ⟨?_, ?_, ?_, ?_⟩))
      · simpa using hx
      · simpa using hy
      · simpa [innermostPlaneL1, abs_of_nonneg hx, abs_of_nonneg hy] using hp.1
      · simpa [innermostPlaneL1, abs_of_nonneg hx, abs_of_nonneg hy] using hp.2
    · refine Or.inr ⟨?_, ?_, ?_, ?_⟩
      · simpa using hx
      · simpa using (le_of_not_ge hy)
      · have hy' := le_of_not_ge hy
        simpa [innermostPlaneL1, abs_of_nonneg hx, abs_of_nonpos hy'] using hp.1
      · have hy' := le_of_not_ge hy
        simpa [innermostPlaneL1, abs_of_nonneg hx, abs_of_nonpos hy'] using hp.2
    · refine Or.inl (Or.inl (Or.inr ⟨?_, ?_, ?_, ?_⟩))
      · simpa using (le_of_not_ge hx)
      · simpa using hy
      · have hx' := le_of_not_ge hx
        simpa [innermostPlaneL1, abs_of_nonpos hx', abs_of_nonneg hy] using hp.1
      · have hx' := le_of_not_ge hx
        simpa [innermostPlaneL1, abs_of_nonpos hx', abs_of_nonneg hy] using hp.2
    · refine Or.inl (Or.inr ⟨?_, ?_, ?_, ?_⟩)
      · simpa using (le_of_not_ge hx)
      · simpa using (le_of_not_ge hy)
      · have hx' := le_of_not_ge hx
        have hy' := le_of_not_ge hy
        simpa [innermostPlaneL1, abs_of_nonpos hx', abs_of_nonpos hy'] using hp.1
      · have hx' := le_of_not_ge hx
        have hy' := le_of_not_ge hy
        simpa [innermostPlaneL1, abs_of_nonpos hx', abs_of_nonpos hy'] using hp.2

/-- The open Manhattan annulus is preconnected: its four quadrant strips
are convex and consecutive strips share an axial point. -/
lemma isPreconnected_radiusThreeOpenAnnulus :
    IsPreconnected radiusThreeOpenAnnulus := by
  have h01 : (radiusThreeStrip 1 1 ∩ radiusThreeStrip (-1) 1).Nonempty := by
    refine ⟨(0,3), ?_, ?_⟩ <;> norm_num [radiusThreeStrip]
  have h12 : ((radiusThreeStrip 1 1 ∪ radiusThreeStrip (-1) 1) ∩
      radiusThreeStrip (-1) (-1)).Nonempty := by
    refine ⟨(-3,0), Or.inr ?_, ?_⟩ <;> norm_num [radiusThreeStrip]
  have h23 : (((radiusThreeStrip 1 1 ∪ radiusThreeStrip (-1) 1) ∪
      radiusThreeStrip (-1) (-1)) ∩ radiusThreeStrip 1 (-1)).Nonempty := by
    refine ⟨(0,-3), Or.inr ?_, ?_⟩ <;> norm_num [radiusThreeStrip]
  rw [← radiusThreeStrip_union]
  exact IsPreconnected.union' h23 (IsPreconnected.union' h12 (IsPreconnected.union' h01
    (convex_radiusThreeStrip 1 1).isPreconnected
    (convex_radiusThreeStrip (-1) 1).isPreconnected)
    (convex_radiusThreeStrip (-1) (-1)).isPreconnected)
    (convex_radiusThreeStrip 1 (-1)).isPreconnected

lemma radiusThree_seed_mem_annulus :
    Pick.toReal NestedTent.seedInner ∈ radiusThreeOpenAnnulus := by
  norm_num [radiusThreeOpenAnnulus, innermostPlaneL1, NestedTent.seedInner, Pick.toReal]

lemma radiusThreeOpenAnnulus_subset_agreementComplement :
    radiusThreeOpenAnnulus ⊆ (embeddedAgreementEdges NestedTent.height)ᶜ := by
  rintro p hp ⟨u, z, ha, hseg⟩
  have hrR := nestedTent_planeL1_eq_of_mem_agreementSegment ha hseg
  have he := nestedTent_even_radius_of_evenFace ha.2.1
  rw [Int.even_iff] at he
  change 2 < innermostPlaneL1 p ∧ innermostPlaneL1 p < 4 at hp
  rw [hrR] at hp
  have hr : 2 < NestedTent.radius u ∧ NestedTent.radius u < 4 := by
    exact_mod_cast hp
  omega

lemma radiusThreeOpenAnnulus_subset_planarComponent :
    radiusThreeOpenAnnulus ⊆ radiusThreePlanarComponent := by
  unfold radiusThreePlanarComponent
  exact isPreconnected_radiusThreeOpenAnnulus.subset_connectedComponentIn
    radiusThree_seed_mem_annulus radiusThreeOpenAnnulus_subset_agreementComplement

lemma radiusThree_seed_mem_planarComponent :
    Pick.toReal NestedTent.seedInner ∈ radiusThreePlanarComponent :=
  radiusThreeOpenAnnulus_subset_planarComponent radiusThree_seed_mem_annulus

lemma isPreconnected_radiusThreePlanarComponent :
    IsPreconnected radiusThreePlanarComponent := by
  unfold radiusThreePlanarComponent
  exact isPreconnected_connectedComponentIn

lemma radiusThree_planarComponent_planeL1_gt_two {p : ℝ × ℝ}
    (hp : p ∈ radiusThreePlanarComponent) : 2 < innermostPlaneL1 p := by
  by_contra hn
  have hle : innermostPlaneL1 p ≤ 2 := le_of_not_gt hn
  have hs : innermostPlaneL1 (Pick.toReal NestedTent.seedInner) = 3 := by
    norm_num [innermostPlaneL1, NestedTent.seedInner, Pick.toReal]
  obtain ⟨q, hq, hq2⟩ := isPreconnected_radiusThreePlanarComponent.intermediate_value
    hp radiusThree_seed_mem_planarComponent continuous_innermostPlaneL1.continuousOn
    (show 2 ∈ Icc (innermostPlaneL1 p) (innermostPlaneL1 (Pick.toReal NestedTent.seedInner))
      from ⟨hle, by rw [hs]; norm_num⟩)
  exact (connectedComponentIn_subset _ _ hq) (radiusThree_mem_embedded_of_planeL1_eq_two hq2)

lemma radiusThree_planarComponent_planeL1_lt_four {p : ℝ × ℝ}
    (hp : p ∈ radiusThreePlanarComponent) : innermostPlaneL1 p < 4 := by
  by_contra hn
  have hge : 4 ≤ innermostPlaneL1 p := le_of_not_gt hn
  have hs : innermostPlaneL1 (Pick.toReal NestedTent.seedInner) = 3 := by
    norm_num [innermostPlaneL1, NestedTent.seedInner, Pick.toReal]
  obtain ⟨q, hq, hq4⟩ := isPreconnected_radiusThreePlanarComponent.intermediate_value
    radiusThree_seed_mem_planarComponent hp continuous_innermostPlaneL1.continuousOn
    (show 4 ∈ Icc (innermostPlaneL1 (Pick.toReal NestedTent.seedInner)) (innermostPlaneL1 p)
      from ⟨by rw [hs]; norm_num, hge⟩)
  exact (connectedComponentIn_subset _ _ hq) (radiusThree_mem_embedded_of_planeL1_eq_four hq4)

/-- The actual planar component is exactly the open annulus. -/
theorem radiusThree_planarComponent_eq_openAnnulus :
    radiusThreePlanarComponent = radiusThreeOpenAnnulus := by
  apply Subset.antisymm
  · intro p hp
    exact ⟨radiusThree_planarComponent_planeL1_gt_two hp,
      radiusThree_planarComponent_planeL1_lt_four hp⟩
  · exact radiusThreeOpenAnnulus_subset_planarComponent

private noncomputable def radiusThreeOutwardDirection (q : ℝ × ℝ) : ℝ × ℝ :=
  (if 0 ≤ q.1 then 1 else -1, if 0 ≤ q.2 then 1 else -1)

private lemma radiusThreePlaneL1_add_outward (q : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    innermostPlaneL1 (q + t • radiusThreeOutwardDirection q) =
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
  simp only [innermostPlaneL1, radiusThreeOutwardDirection, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  rw [hx, hy]
  ring

private lemma tendsto_radiusThree_inverse_two :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  convert (tendsto_add_atTop_iff_nat 1).2
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1
  all_goals norm_num [Nat.cast_add, Nat.cast_one, add_assoc]

private lemma tendsto_radiusThree_inverse_three :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
  convert (tendsto_add_atTop_iff_nat 2).2
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1
  all_goals norm_num [Nat.cast_add, Nat.cast_one, add_assoc]

lemma radiusThree_closure_planarComponent_planeL1_le_four {p : ℝ × ℝ}
    (hp : p ∈ closure radiusThreePlanarComponent) : innermostPlaneL1 p ≤ 4 := by
  apply closure_minimal (fun q hq => (radiusThree_planarComponent_planeL1_lt_four hq).le)
    (isClosed_le continuous_innermostPlaneL1 continuous_const) hp

/-- The outer Manhattan circle is in the closure of the actual component. -/
lemma radiusThree_mem_closure_planarComponent_of_planeL1_eq_four {p : ℝ × ℝ}
    (hp : innermostPlaneL1 p = 4) : p ∈ closure radiusThreePlanarComponent := by
  let y : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 3)
  let x : ℕ → (ℝ × ℝ) := fun n => y n • p
  have hxmem (n : ℕ) : x n ∈ radiusThreePlanarComponent := by
    rw [radiusThree_planarComponent_eq_openAnnulus]
    change 2 < innermostPlaneL1 (y n • p) ∧ innermostPlaneL1 (y n • p) < 4
    rw [innermostPlaneL1_smul, hp]
    have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hd : 0 < 1 / ((n : ℝ) + 3) := one_div_pos.mpr hn
    have hhalf : 1 / ((n : ℝ) + 3) < 1 / 2 := by
      apply (div_lt_iff₀ hn).mpr
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hy : 0 < y n := by dsimp [y]; linarith
    rw [abs_of_pos hy]
    dsimp [y]
    constructor <;> nlinarith
  have hy : Tendsto y atTop (𝓝 1) := by
    simpa [y] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_radiusThree_inverse_three
  have hx : Tendsto x atTop (𝓝 p) := by
    simpa [x] using hy.smul_const p
  exact mem_closure_of_tendsto hx (Eventually.of_forall hxmem)

/-- The strict outside has an unbounded outward ray, hence lies outside the
fill of the actual annular component. -/
lemma radiusThree_exterior_subset_compl_filled :
    radiusThreeOpenExterior ⊆ (filledPlanarRegion radiusThreePlanarComponent)ᶜ := by
  intro p hp hfill
  change Bornology.IsBounded
    (connectedComponentIn (closure radiusThreePlanarComponent)ᶜ p) at hfill
  let S : Set (ℝ × ℝ) :=
    (fun t : ℝ => p + t • radiusThreeOutwardDirection p) '' Set.Ici 0
  have hpre : IsPreconnected S := by
    apply (convex_Ici 0).isPreconnected.image
    fun_prop
  have hpS : p ∈ S := ⟨0, by simp, by simp⟩
  have hsub : S ⊆ (closure radiusThreePlanarComponent)ᶜ := by
    rintro q ⟨t, ht, rfl⟩ hq
    have hle := radiusThree_closure_planarComponent_planeL1_le_four hq
    rw [radiusThreePlaneL1_add_outward p ht] at hle
    change 4 < innermostPlaneL1 p at hp
    have ht0 : 0 ≤ t := ht
    linarith
  have hScomp : S ⊆ connectedComponentIn (closure radiusThreePlanarComponent)ᶜ p :=
    hpre.subset_connectedComponentIn hpS hsub
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hfill
  let t : ℝ := max R 0 + 1
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hRt : R < t := by
    dsimp [t]
    exact lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  let q : ℝ × ℝ := p + t • radiusThreeOutwardDirection p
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

/-- The closure of the complement of the fill contains the closed outer
exterior, including its radius-four boundary. -/
lemma radiusThree_mem_closure_compl_filled {p : ℝ × ℝ}
    (hp : 4 ≤ innermostPlaneL1 p) :
    p ∈ closure (filledPlanarRegion radiusThreePlanarComponent)ᶜ := by
  by_cases h : 4 < innermostPlaneL1 p
  · exact subset_closure (radiusThree_exterior_subset_compl_filled h)
  · have heq : innermostPlaneL1 p = 4 := le_antisymm (le_of_not_gt h) hp
    let y : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 2)
    let x : ℕ → (ℝ × ℝ) := fun n => y n • p
    have hxmem (n : ℕ) : x n ∈ radiusThreeOpenExterior := by
      change 4 < innermostPlaneL1 (y n • p)
      rw [innermostPlaneL1_smul, heq]
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 2))]
      nlinarith [one_div_pos.mpr hn]
    have hy : Tendsto y atTop (𝓝 1) := by
      simpa [y] using (tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_radiusThree_inverse_two
    have hx : Tendsto x atTop (𝓝 p) := by
      simpa [x] using hy.smul_const p
    exact mem_closure_of_tendsto hx (Eventually.of_forall fun n =>
      radiusThree_exterior_subset_compl_filled (hxmem n))

/-- The radius-four open diamond, which is the fill of the annulus together
with its boundary. -/
def radiusThreeOpenDiamond : Set (ℝ × ℝ) := {p | innermostPlaneL1 p < 4}

lemma isOpen_radiusThreeOpenDiamond : IsOpen radiusThreeOpenDiamond :=
  isOpen_lt continuous_innermostPlaneL1 continuous_const

/-- Every point strictly inside the outer circuit has a bounded complementary
component: an unbounded one would cross the outer circle in the closure of
the annulus. -/
lemma radiusThreeOpenDiamond_subset_filled :
    radiusThreeOpenDiamond ⊆ filledPlanarRegion radiusThreePlanarComponent := by
  intro p hp
  change innermostPlaneL1 p < 4 at hp
  change Bornology.IsBounded
    (connectedComponentIn (closure radiusThreePlanarComponent)ᶜ p)
  by_cases hpc : p ∈ closure radiusThreePlanarComponent
  · rw [connectedComponentIn_eq_empty (by
      simpa only [mem_compl_iff, not_not] using hpc)]
    exact Bornology.isBounded_empty
  · apply (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr
    refine ⟨4, ?_⟩
    intro q hq
    have hpcomp : p ∈ connectedComponentIn (closure radiusThreePlanarComponent)ᶜ p :=
      mem_connectedComponentIn hpc
    have hq4 : innermostPlaneL1 q < 4 := by
      by_contra hn
      have hge : 4 ≤ innermostPlaneL1 q := le_of_not_gt hn
      obtain ⟨r, hr, hr4⟩ := isPreconnected_connectedComponentIn.intermediate_value
        hpcomp hq continuous_innermostPlaneL1.continuousOn
        (show 4 ∈ Icc (innermostPlaneL1 p) (innermostPlaneL1 q) from ⟨hp.le, hge⟩)
      exact (connectedComponentIn_subset _ _ hr)
        (radiusThree_mem_closure_planarComponent_of_planeL1_eq_four hr4)
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    simp only [Real.norm_eq_abs, max_le_iff]
    constructor
    · have habs : |q.1| ≤ innermostPlaneL1 q := by
        change |q.1| ≤ |q.1| + |q.2|
        linarith [abs_nonneg q.2]
      exact (lt_of_le_of_lt habs hq4).le
    · have habs : |q.2| ≤ innermostPlaneL1 q := by
        change |q.2| ≤ |q.1| + |q.2|
        linarith [abs_nonneg q.1]
      exact (lt_of_le_of_lt habs hq4).le

/-- Conversely, points in the closure of the exterior cannot lie strictly
inside the radius-four diamond. -/
lemma radiusThree_planeL1_ge_four_of_mem_closure_compl_filled {p : ℝ × ℝ}
    (hp : p ∈ closure (filledPlanarRegion radiusThreePlanarComponent)ᶜ) :
    4 ≤ innermostPlaneL1 p := by
  by_contra hn
  have hlt : innermostPlaneL1 p < 4 := lt_of_not_ge hn
  have hsub : closure (filledPlanarRegion radiusThreePlanarComponent)ᶜ ⊆
      radiusThreeOpenDiamondᶜ :=
    closure_minimal (compl_subset_compl.mpr radiusThreeOpenDiamond_subset_filled)
      isOpen_radiusThreeOpenDiamond.isClosed_compl
  exact hsub hp hlt

/-- On the actual radius-three planar component, the literal external
boundary is exactly agreement on the radius-four circle. -/
theorem mem_planarExternalBoundaryEdges_radiusThreeComponent_iff {u z : Lattice} :
    (u,z) ∈ planarExternalBoundaryEdges NestedTent.height radiusThreePlanarComponent ↔
      (u,z) ∈ radiusThreeOuterAgreementEdges := by
  constructor
  · rintro ⟨ha, hs⟩
    have hlevel (p : ℝ × ℝ)
        (hp : p ∈ segment ℝ (Pick.toReal u) (Pick.toReal z)) :
        innermostPlaneL1 p = 4 := by
      have hp' := hs hp
      exact le_antisymm (radiusThree_closure_planarComponent_planeL1_le_four hp'.1)
        (radiusThree_planeL1_ge_four_of_mem_closure_compl_filled hp'.2)
    have hu : NestedTent.radius u = 4 := by
      have h := hlevel (Pick.toReal u) (left_mem_segment ℝ _ _)
      rw [innermostPlaneL1_toReal] at h
      exact_mod_cast h
    have hz : NestedTent.radius z = 4 := by
      have h := hlevel (Pick.toReal z) (right_mem_segment ℝ _ _)
      rw [innermostPlaneL1_toReal] at h
      exact_mod_cast h
    exact ⟨ha, hu, hz⟩
  · rintro ⟨ha, hu, hz⟩
    refine ⟨ha, fun p hp => ?_⟩
    have hr : innermostPlaneL1 p = 4 := by
      rw [nestedTent_planeL1_eq_of_mem_agreementSegment ha hp, hu]
      norm_num
    exact ⟨radiusThree_mem_closure_planarComponent_of_planeL1_eq_four hr,
      radiusThree_mem_closure_compl_filled (ge_of_eq hr)⟩

/-- **Radius-three planar identification.** The remaining premise of the
previous conditional client is proved: the actual external edge set is the
outer sixteen-edge agreement circuit, with both orientations retained. -/
theorem radiusThree_planarExternalBoundaryEdges_eq_outer :
    planarExternalBoundaryEdges NestedTent.height
      (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
        (Pick.toReal NestedTent.seedInner)) = radiusThreeOuterAgreementEdges := by
  change planarExternalBoundaryEdges NestedTent.height radiusThreePlanarComponent = _
  ext ⟨u,z⟩
  exact mem_planarExternalBoundaryEdges_radiusThreeComponent_iff

/-- The inner radius-two interface is genuinely a hole boundary, not an
external boundary edge. -/
theorem radiusThree_inner_edge_not_external :
    ((2,0),(1,1)) ∉ planarExternalBoundaryEdges NestedTent.height
      (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
        (Pick.toReal NestedTent.seedInner)) := by
  rw [radiusThree_planarExternalBoundaryEdges_eq_outer]
  exact radiusThree_inner_edge_not_outer.2

/-- Unconditional external-circuit uniqueness at radius three. -/
theorem radiusThree_externalBoundaryCircuit_unique
    {p : (dualBoundaryGraph
      (complementComponent NestedTent.height NestedTent.seedInner)).Walk (4,0) (4,0)}
    (hp : p.IsCycle) {u z : Lattice} :
    s(u,z) ∈ p.edges ↔
      (u,z) ∈ planarExternalBoundaryEdges NestedTent.height
        (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
          (Pick.toReal NestedTent.seedInner)) := by
  rw [radiusThree_planarExternalBoundaryEdges_eq_outer]
  exact radiusThreeOuterDualBoundary_cycle_exhausts hp

end FiniteParentExternalBoundary
end SquareIce
