import SquareIce.TorusLimit.PlanarExternalBoundaryAllOrientations
import SquareIce.TorusLimit.ExteriorBoundarySeed

/-! # Planar realization of the rightmost exterior interface

The finite odd-diamond carrier identifies closure points off the agreement
graph. An eastward ray certifies that the northeast cell at a rightmost
component face lies outside the filled planar region. This is a rooted
external-edge identification, not yet an exhaustion or ordering theorem.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set Filter Topology
namespace SquareIce.TorusLimit

open InfiniteVolume

/-- The union of odd diamonds covering a discrete component carrier. -/
def oddComponentDiamondCover (h : Lattice → ℤ) (seed : Lattice) : Set (ℝ × ℝ) :=
  ⋃ v ∈ complementComponent h seed, closedOddDiamond v

lemma mem_oddComponentDiamondCover_iff {h : Lattice → ℤ} {seed : Lattice}
    {p : ℝ × ℝ} :
    p ∈ oddComponentDiamondCover h seed ↔
      ∃ v ∈ complementComponent h seed, p ∈ closedOddDiamond v := by
  simp only [oddComponentDiamondCover, mem_iUnion, exists_prop]

lemma oddComponentCarrier_subset_diamondCover (h : Lattice → ℤ) (seed : Lattice) :
    oddComponentCarrier h seed ⊆ oddComponentDiamondCover h seed := by
  rintro p ⟨_hpXi, v, hvC, hvD⟩
  exact mem_oddComponentDiamondCover_iff.mpr ⟨v, hvC, hvD⟩

lemma isBounded_closedOddDiamond (v : Lattice) :
    Bornology.IsBounded (closedOddDiamond v) := by
  apply (Metric.isBounded_closedBall).subset
  intro p hp
  exact (dist_le_l1Dist p (Pick.toReal v)).trans hp

lemma isClosed_oddComponentDiamondCover {h : Lattice → ℤ} {seed : Lattice}
    (hF : (complementComponent h seed).Finite) :
    IsClosed (oddComponentDiamondCover h seed) := by
  exact hF.isClosed_biUnion fun v _hv => isClosed_closedOddDiamond v

lemma isBounded_oddComponentDiamondCover {h : Lattice → ℤ} {seed : Lattice}
    (hF : (complementComponent h seed).Finite) :
    Bornology.IsBounded (oddComponentDiamondCover h seed) := by
  exact (Bornology.isBounded_biUnion hF).mpr fun v _hv => isBounded_closedOddDiamond v

/-- Finiteness of the discrete odd component gives boundedness of its exact
recovered planar component. -/
theorem isBounded_planarComponent_of_finite_complementComponent
    (h : Lattice → ℤ) {seed : Lattice}
    (_hs : OddFace seed) (hF : (complementComponent h seed).Finite) :
    Bornology.IsBounded
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)) := by
  apply (isBounded_oddComponentDiamondCover hF).subset
  exact (oddComponent_subset_carrier h _hs).trans
    (oddComponentCarrier_subset_diamondCover h seed)

/-- The planar component is exactly its odd-diamond carrier, not merely a
subset of it. -/
theorem planarComponent_eq_oddComponentCarrier (h : Lattice → ℤ) {seed : Lattice}
    (hs : OddFace seed) :
    connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) =
      oddComponentCarrier h seed := by
  apply Subset.antisymm (oddComponent_subset_carrier h hs)
  rintro p ⟨hpXi, v, hvC, hvD⟩
  exact planarComponent_of_mem_closedOddDiamond hs
    (oddFace_of_mem_complementComponent hs hvC) hvC hpXi hvD

/-- A closure point of a finite planar odd component off the agreement graph
is already in the component. -/
lemma mem_planarComponent_of_mem_closure_of_notMem_agreement
    {h : Lattice → ℤ} {seed : Lattice} {p : ℝ × ℝ}
    (hs : OddFace seed) (hF : (complementComponent h seed).Finite)
    (hp : p ∈ closure (connectedComponentIn (embeddedAgreementEdges h)ᶜ
      (Pick.toReal seed))) (hpXi : p ∉ embeddedAgreementEdges h) :
    p ∈ connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) := by
  have hsub : connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) ⊆
      oddComponentDiamondCover h seed := by
    rw [planarComponent_eq_oddComponentCarrier h hs]
    exact oddComponentCarrier_subset_diamondCover h seed
  have hpK := closure_minimal hsub (isClosed_oddComponentDiamondCover hF) hp
  rw [planarComponent_eq_oddComponentCarrier h hs]
  exact ⟨hpXi, mem_oddComponentDiamondCover_iff.mp hpK⟩

/-- The closed finite diamond cover identifies all closure points off the
agreement graph. -/
lemma closure_planarComponent_subset_union {h : Lattice → ℤ} {seed : Lattice}
    (hs : OddFace seed) (hF : (complementComponent h seed).Finite) :
    closure (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)) ⊆
      connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) ∪
        embeddedAgreementEdges h := by
  intro p hp
  by_cases hpXi : p ∈ embeddedAgreementEdges h
  · exact Or.inr hpXi
  · exact Or.inl (mem_planarComponent_of_mem_closure_of_notMem_agreement
      hs hF hp hpXi)

/-- Any other planar odd component misses the closed selected component. -/
lemma other_planarComponent_disjoint_closure {h : Lattice → ℤ} {seed w : Lattice}
    (hs : OddFace seed) (hw : OddFace w) (hF : (complementComponent h seed).Finite)
    (hwC : w ∉ complementComponent h seed) :
    Disjoint (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal w))
      (closure (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed))) := by
  apply Set.disjoint_left.mpr
  intro q hqW hqClosure
  have hqXi := connectedComponentIn_subset _ _ hqW
  have hqC := mem_planarComponent_of_mem_closure_of_notMem_agreement
    hs hF hqClosure hqXi
  have heq : connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal w) =
      connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) :=
    (connectedComponentIn_eq hqW).trans (connectedComponentIn_eq hqC).symm
  apply hwC
  apply (mem_complementComponent_iff_toReal_mem_planarComponent hs hw).mpr
  rw [← heq]
  exact toReal_mem_planarComponent_of_mem_complementComponent hw
    (seed_mem_complementComponent h w)

/-- A set containing every off-agreement point of a closed odd diamond also
contains that whole diamond in its closure. -/
lemma closedOddDiamond_subset_closure {h : Lattice → ℤ} {w : Lattice}
    (hw : OddFace w) {S : Set (ℝ × ℝ)}
    (hS : ∀ q ∈ closedOddDiamond w, q ∉ embeddedAgreementEdges h → q ∈ S) :
    closedOddDiamond w ⊆ closure S := by
  intro q hqD
  let f : ℝ → ℝ × ℝ := fun t => (1 - t) • q + t • Pick.toReal w
  have hcont : Continuous f := by
    dsimp [f]
    fun_prop
  have htend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 q) := by
    have ht0 : Tendsto f (𝓝 (0 : ℝ)) (𝓝 (f 0)) := hcont.continuousAt
    have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      ht0.mono_left nhdsWithin_le_nhds
    convert ht using 1
    simp [f]
  apply mem_closure_of_tendsto htend
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [self_mem_nhdsWithin, hev] with t ht0 ht1
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have hq : l1Dist q (Pick.toReal w) ≤ 1 := hqD
  have hlt : l1Dist (f t) (Pick.toReal w) < 1 := by
    rw [l1Dist_segment_right q (Pick.toReal w) htI]
    calc
      (1 - t) * l1Dist q (Pick.toReal w) ≤ (1 - t) * 1 :=
        mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr ht1.le)
      _ < 1 := by change 0 < t at ht0; linarith
  exact hS (f t) hlt.le (notMem_embeddedAgreementEdges_of_l1Dist_lt hw hlt)

/-- The entire closed diamond of a component face lies in the closure of its
planar component. -/
lemma closedOddDiamond_subset_closure_planarComponent {h : Lattice → ℤ}
    {seed v : Lattice} (hs : OddFace seed) (hv : OddFace v)
    (hvC : v ∈ complementComponent h seed) :
    closedOddDiamond v ⊆ closure
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)) := by
  exact closedOddDiamond_subset_closure hv fun q hqD hqXi =>
    planarComponent_of_mem_closedOddDiamond hs hv hvC hqXi hqD

/-- If one face of another component is in the unbounded filled-region
complement, its whole closed diamond lies in the closure of that complement. -/
lemma closedOddDiamond_subset_closure_filledComplement {h : Lattice → ℤ}
    {seed w : Lattice} (hs : OddFace seed) (hw : OddFace w)
    (hF : (complementComponent h seed).Finite)
    (hwC : w ∉ complementComponent h seed)
    (hwU : Pick.toReal w ∈ (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)))ᶜ) :
    closedOddDiamond w ⊆ closure (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)))ᶜ := by
  apply closedOddDiamond_subset_closure hw
  intro q hqD hqXi
  have hqW : q ∈ connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal w) :=
    planarComponent_of_mem_closedOddDiamond hw hw (seed_mem_complementComponent h w)
      hqXi hqD
  have hwSelf : Pick.toReal w ∈
      connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal w) :=
    toReal_mem_planarComponent_of_mem_complementComponent hw
      (seed_mem_complementComponent h w)
  have hwNotClosure : Pick.toReal w ∈ (closure
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)))ᶜ := by
    intro hwClosure
    exact Set.disjoint_left.mp (other_planarComponent_disjoint_closure
      hs hw hF hwC) hwSelf hwClosure
  have hsub : connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal w) ⊆
      (closure (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal seed)))ᶜ := by
    intro z hzW hzClosure
    exact Set.disjoint_left.mp (other_planarComponent_disjoint_closure hs hw hF hwC)
      hzW hzClosure
  have hqComp := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    hwSelf hsub hqW
  intro hqFill
  apply hwU
  change Bornology.IsBounded (connectedComponentIn (closure
    (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)))ᶜ
      (Pick.toReal w))
  rw [connectedComponentIn_eq hqComp]
  exact hqFill

/-- Odd diamonds are convex in their explicit L1 coordinates. -/
lemma segment_subset_closedOddDiamond (v : Lattice) {a b : ℝ × ℝ}
    (ha : a ∈ closedOddDiamond v) (hb : b ∈ closedOddDiamond v) :
    segment ℝ a b ⊆ closedOddDiamond v := by
  intro p hp
  rw [segment_eq_image] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hax : |(1 - t) * (a.1 - (Pick.toReal v).1) +
      t * (b.1 - (Pick.toReal v).1)| ≤
      (1 - t) * |a.1 - (Pick.toReal v).1| + t * |b.1 - (Pick.toReal v).1| := by
    calc
      |(1 - t) * (a.1 - (Pick.toReal v).1) + t * (b.1 - (Pick.toReal v).1)| ≤
          |(1 - t) * (a.1 - (Pick.toReal v).1)| +
            |t * (b.1 - (Pick.toReal v).1)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg ht.1]
  have hay : |(1 - t) * (a.2 - (Pick.toReal v).2) +
      t * (b.2 - (Pick.toReal v).2)| ≤
      (1 - t) * |a.2 - (Pick.toReal v).2| + t * |b.2 - (Pick.toReal v).2| := by
    calc
      |(1 - t) * (a.2 - (Pick.toReal v).2) + t * (b.2 - (Pick.toReal v).2)| ≤
          |(1 - t) * (a.2 - (Pick.toReal v).2)| +
            |t * (b.2 - (Pick.toReal v).2)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg ht.1]
  change |((1 - t) • a + t • b).1 - (Pick.toReal v).1| +
    |((1 - t) • a + t • b).2 - (Pick.toReal v).2| ≤ 1
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hx : |(1 - t) * a.1 + t * b.1 - (Pick.toReal v).1| =
      |(1 - t) * (a.1 - (Pick.toReal v).1) +
        t * (b.1 - (Pick.toReal v).1)| := congrArg abs (by ring)
  have hy : |(1 - t) * a.2 + t * b.2 - (Pick.toReal v).2| =
      |(1 - t) * (a.2 - (Pick.toReal v).2) +
        t * (b.2 - (Pick.toReal v).2)| := congrArg abs (by ring)
  rw [hx, hy]
  calc
    |(1 - t) * (a.1 - (Pick.toReal v).1) + t * (b.1 - (Pick.toReal v).1)| +
        |(1 - t) * (a.2 - (Pick.toReal v).2) + t * (b.2 - (Pick.toReal v).2)| ≤
      ((1 - t) * |a.1 - (Pick.toReal v).1| + t * |b.1 - (Pick.toReal v).1|) +
        ((1 - t) * |a.2 - (Pick.toReal v).2| + t * |b.2 - (Pick.toReal v).2|) :=
      add_le_add hax hay
    _ = (1 - t) * (|a.1 - (Pick.toReal v).1| + |a.2 - (Pick.toReal v).2|) +
        t * (|b.1 - (Pick.toReal v).1| + |b.2 - (Pick.toReal v).2|) := by ring
    _ ≤ (1 - t) * 1 + t * 1 := add_le_add
      (mul_le_mul_of_nonneg_left ha ht0) (mul_le_mul_of_nonneg_left hb ht.1)
    _ = 1 := by ring

lemma toReal_mem_closedOddDiamond_of_adjacent {u v : Lattice} (huv : Adjacent u v) :
    Pick.toReal u ∈ closedOddDiamond v := by
  rcases huv with rfl | rfl | rfl | rfl <;>
    norm_num [closedOddDiamond, l1Dist, Pick.toReal, abs_of_nonneg, abs_of_nonpos]

/-- The horizontal ray starting at an odd face. -/
def eastRay (w : Lattice) : Set (ℝ × ℝ) :=
  {p | (w.1 : ℝ) ≤ p.1 ∧ p.2 = (w.2 : ℝ)}

lemma toReal_mem_eastRay (w : Lattice) : Pick.toReal w ∈ eastRay w := by
  exact ⟨le_rfl, rfl⟩

lemma convex_eastRay (w : Lattice) : Convex ℝ (eastRay w) := by
  rw [convex_iff_segment_subset]
  intro a ha b hb p hp
  rw [segment_eq_image] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  constructor
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    calc
      (w.1 : ℝ) = (1 - t) * (w.1 : ℝ) + t * (w.1 : ℝ) := by ring
      _ ≤ (1 - t) * a.1 + t * b.1 := add_le_add
        (mul_le_mul_of_nonneg_left ha.1 (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hb.1 ht.1)
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, ha.2, hb.2]
    ring

lemma eastRay_not_isBounded (w : Lattice) : ¬ Bornology.IsBounded (eastRay w) := by
  intro hb
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (Pick.toReal w)).mp hb
  let n : ℕ := ⌈r⌉₊ + 1
  let q : ℝ × ℝ := ((w.1 : ℝ) + (n : ℝ), (w.2 : ℝ))
  have hq : q ∈ eastRay w := by
    exact ⟨by dsimp [q]; exact le_add_of_nonneg_right (Nat.cast_nonneg _), rfl⟩
  have hd := hr hq
  have hdist : dist q (Pick.toReal w) = (n : ℝ) := by
    simp [q, Prod.dist_eq, Pick.toReal]
  rw [Metric.mem_closedBall, hdist] at hd
  have hn : r < (n : ℝ) := by
    dsimp [n]
    exact lt_of_le_of_lt (Nat.le_ceil r) (by exact_mod_cast Nat.lt_succ_self _)
  exact (not_le_of_gt hn) hd

/-- At a rightmost component face, the east ray from its northeast cell misses
the closed planar component. -/
lemma eastRay_disjoint_closure_planarComponent_of_rightmost
    {h : Lattice → ℤ} {seed v : Lattice} (hs : OddFace seed)
    (hF : (complementComponent h seed).Finite)
    (hvC : v ∈ complementComponent h seed)
    (hmax : ∀ q ∈ complementComponent h seed, q.1 ≤ v.1) :
    ∀ p ∈ eastRay (v + (1, 1)), p ∈ (closure
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)))ᶜ := by
  intro p hpRay hpClosure
  have hvOdd : OddFace v := oddFace_of_mem_complementComponent hs hvC
  have hsub : connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) ⊆
      oddComponentDiamondCover h seed := by
    rw [planarComponent_eq_oddComponentCarrier h hs]
    exact oddComponentCarrier_subset_diamondCover h seed
  have hpK := closure_minimal hsub (isClosed_oddComponentDiamondCover hF) hpClosure
  obtain ⟨a, haC, haD⟩ := mem_oddComponentDiamondCover_iff.mp hpK
  have haOdd : OddFace a := oddFace_of_mem_complementComponent hs haC
  have ha_le : (a.1 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast hmax a haC
  simp only [eastRay, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_one] at hpRay
  change |p.1 - (a.1 : ℝ)| + |p.2 - (a.2 : ℝ)| ≤ 1 at haD
  have hdx : 1 ≤ p.1 - (a.1 : ℝ) := by linarith
  have hdx_abs : |p.1 - (a.1 : ℝ)| = p.1 - (a.1 : ℝ) :=
    abs_of_nonneg (by linarith)
  rw [hdx_abs] at haD
  have hdy_nonneg : 0 ≤ |p.2 - (a.2 : ℝ)| := abs_nonneg _
  have hdx_eq : p.1 - (a.1 : ℝ) = 1 := by linarith
  have hdy : |p.2 - (a.2 : ℝ)| = 0 := by linarith
  have hpx : p.1 = (v.1 : ℝ) + 1 := by linarith [hpRay.1]
  have haxR : (a.1 : ℝ) = (v.1 : ℝ) := by linarith
  have hy0 := abs_eq_zero.mp hdy
  rw [hpRay.2] at hy0
  have hayR : (a.2 : ℝ) = (v.2 : ℝ) + 1 := by linarith
  have hax : a.1 = v.1 := by exact_mod_cast haxR
  have hay : a.2 = v.2 + 1 := by exact_mod_cast hayR
  obtain ⟨i, hi⟩ := hvOdd
  obtain ⟨j, hj⟩ := haOdd
  omega

/-- The northeast cell of a rightmost component face belongs to the genuine
unbounded outside of its filled planar component. -/
theorem rightmost_northeast_mem_filledComplement {h : Lattice → ℤ}
    {seed v : Lattice} (hs : OddFace seed)
    (hF : (complementComponent h seed).Finite)
    (hvC : v ∈ complementComponent h seed)
    (hmax : ∀ q ∈ complementComponent h seed, q.1 ≤ v.1) :
    Pick.toReal (v + (1, 1)) ∈ (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)))ᶜ := by
  let w : Lattice := v + (1, 1)
  have hw_self : Pick.toReal w ∈ eastRay w := toReal_mem_eastRay w
  have hdisjoint := eastRay_disjoint_closure_planarComponent_of_rightmost
    hs hF hvC hmax
  have hsub : eastRay w ⊆ (closure
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)))ᶜ := by
    intro q hq
    exact hdisjoint q hq
  have hcomp : eastRay w ⊆ connectedComponentIn (closure
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)))ᶜ
        (Pick.toReal w) :=
    (convex_eastRay w).isPreconnected.subset_connectedComponentIn hw_self hsub
  change ¬ Bornology.IsBounded (connectedComponentIn (closure
    (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)))ᶜ
      (Pick.toReal w))
  intro hb
  exact eastRay_not_isBounded w (hb.subset hcomp)

/-- A discrete exterior interface whose outside face is genuinely in the
unbounded filled-region complement is an exact planar external edge. -/
theorem mem_planarExternalBoundary_of_exteriorInterfaceSeed
    {h : Lattice → ℤ} (C : BoundedOddComponent h)
    (S : ExteriorInterfaceSeed C)
    (hwU : Pick.toReal S.w ∈ (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)))ᶜ) :
    (S.u, S.z) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)) := by
  have hs : OddFace C.representative := C.2.2.choose_spec.1
  have hF : (complementComponent h C.representative).Finite :=
    C.finite_complementComponent_representative
  have hvC : S.v ∈ complementComponent h C.representative := by
    rw [C.complementComponent_representative]
    exact S.inside
  have hvodd : OddFace S.v := S.odd_v
  have hwodd : OddFace S.w := S.odd_w
  have hwC : S.w ∉ complementComponent h C.representative := S.outside'
  refine ⟨S.agreement, ?_⟩
  intro q hq
  have huV : Pick.toReal S.u ∈ closedOddDiamond S.v :=
    toReal_mem_closedOddDiamond_of_adjacent S.adj_uv
  have hzV : Pick.toReal S.z ∈ closedOddDiamond S.v :=
    toReal_mem_closedOddDiamond_of_adjacent S.adj_zv
  have huW : Pick.toReal S.u ∈ closedOddDiamond S.w :=
    toReal_mem_closedOddDiamond_of_adjacent S.adj_uw
  have hzW : Pick.toReal S.z ∈ closedOddDiamond S.w :=
    toReal_mem_closedOddDiamond_of_adjacent S.adj_zw
  exact ⟨closedOddDiamond_subset_closure_planarComponent hs hvodd hvC
      (segment_subset_closedOddDiamond S.v huV hzV hq),
    closedOddDiamond_subset_closure_filledComplement hs hwodd hF hwC hwU
      (segment_subset_closedOddDiamond S.w huW hzW hq)⟩

/-- Every actual bounded odd component has a discrete exterior interface
whose outside face and edge are genuinely external in the planar model. -/
theorem exists_planarExternalInterfaceSeed_boundedOddComponent
    {h : Lattice → ℤ} (C : BoundedOddComponent h) :
    ∃ S : ExteriorInterfaceSeed C,
      Pick.toReal S.w ∈ (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)))ᶜ ∧
      (S.u, S.z) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)) := by
  classical
  have hs : OddFace C.representative := C.2.2.choose_spec.1
  have hF : (complementComponent h C.representative).Finite :=
    C.finite_complementComponent_representative
  have hrep : C.representative ∈ C.1 := by
    rw [← C.complementComponent_representative]
    exact seed_mem_complementComponent h C.representative
  obtain ⟨v, hv, hmax⟩ := C.2.1.toFinset.exists_max_image (fun q : Lattice => q.1)
    ⟨C.representative, C.2.1.mem_toFinset.mpr hrep⟩
  have hvC : v ∈ C.1 := C.2.1.mem_toFinset.mp hv
  have hvcomp : v ∈ complementComponent h C.representative := by
    rw [C.complementComponent_representative]
    exact hvC
  have hmaxcomp : ∀ q ∈ complementComponent h C.representative, q.1 ≤ v.1 := by
    intro q hq
    apply hmax
    apply C.2.1.mem_toFinset.mpr
    rwa [← C.complementComponent_representative]
  have hvOdd : OddFace v := oddFace_of_mem_complementComponent hs hvcomp
  have hw : v + (1, 1) ∉ C.1 := by
    intro hm
    have hh := hmax (v + (1, 1)) (C.2.1.mem_toFinset.mpr hm)
    change v.1 + 1 ≤ v.1 at hh
    omega
  let u : Lattice := v + (1, 0)
  let z : Lattice := v + (0, 1)
  let w : Lattice := v + (1, 1)
  have hu : EvenFace u := evenFace_east_of_oddFace hvOdd
  have hz : EvenFace z := evenFace_north_of_oddFace hvOdd
  have hwOdd : OddFace w := oddFace_northeast_of_oddFace hvOdd
  have hne : u ≠ z := by
    intro he
    have hx := congrArg Prod.fst he
    dsimp [u, z] at hx
    omega
  have hescape : ZeroConnected
      (componentForm 1 (evenSpin h) (complementComponent h C.representative)) w
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h)
        C.finite_complementComponent_representative).anchor :=
    escape_northeast_of_rightmost hs hF hvcomp hmaxcomp
  let S : ExteriorInterfaceSeed C := {
    u := u
    z := z
    v := v
    w := w
    even_u := hu
    even_z := hz
    odd_v := hvOdd
    odd_w := hwOdd
    diagonal := Or.inl rfl
    adj_uv := Or.inr (Or.inl rfl)
    adj_uw := Or.inr (Or.inr (Or.inl (by dsimp [u, w]; abel)))
    adj_zv := Or.inr (Or.inr (Or.inr rfl))
    adj_zw := Or.inl (by dsimp [z, w]; abel)
    ne_uz := hne
    inside := hvC
    outside := hw
    escape := hescape }
  have hwU : Pick.toReal S.w ∈ (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)))ᶜ :=
    rightmost_northeast_mem_filledComplement hs hF hvcomp hmaxcomp
  exact ⟨S, hwU, mem_planarExternalBoundary_of_exteriorInterfaceSeed C S hwU⟩

/-- Every actual bounded odd component has an edge of its literal planar
external boundary. -/
theorem exists_planarExternalBoundaryEdge_boundedOddComponent
    {h : Lattice → ℤ} (C : BoundedOddComponent h) :
    ∃ u z : Lattice, (u, z) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)) := by
  obtain ⟨S, _hwU, he⟩ := exists_planarExternalInterfaceSeed_boundedOddComponent C
  exact ⟨S.u, S.z, he⟩

/-- A native nonconstant consumer: the same reconstructed seed supplies an
exact planar external edge, actual dual adjacency, both exterior zeros and
the nonzero inside value of its component potential. -/
theorem exterior_potential_reconstruction_on_planarExternalEdge
    {h : Lattice → ℤ} (C : BoundedOddComponent h) :
    ∃ u z v : Lattice,
      (u, z) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)) ∧
      (dualBoundaryGraph C.1).Adj u z ∧
      C.potential u = 0 ∧ C.potential z = 0 ∧
      v ∈ C.1 ∧ C.potential v = evenSpin h u ∧ C.potential v ≠ 0 := by
  obtain ⟨S, _hwU, he⟩ := exists_planarExternalInterfaceSeed_boundedOddComponent C
  exact ⟨S.u, S.z, S.v, he, S.graphAdj, S.potential_u, S.potential_z,
    S.inside, S.potential_v, S.potential_v_ne_zero⟩

end SquareIce.TorusLimit
