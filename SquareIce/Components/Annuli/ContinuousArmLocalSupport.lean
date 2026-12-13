import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Int.Interval
import SquareIce.Components.Annuli.ContinuousAlternatingArms

set_option warningAsError true

namespace SquareIce

theorem squareDistance_eq_dist (x z : ℝ × ℝ) :
    squareDistance x z = dist z x := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rfl

/-- If an edge of supremum-norm length at most one meets the observation
square, both of its endpoints lie in the square enlarged by one. -/
theorem segment_endpoints_mem_enlarged_square
    {x u v z : ℝ × ℝ} {R : ℝ}
    (hz : z ∈ segment ℝ u v) (hR : squareDistance x z ≤ R)
    (hstep : squareDistance u v ≤ 1) :
    squareDistance x u ≤ R + 1 ∧ squareDistance x v ≤ R + 1 := by
  simp only [squareDistance_eq_dist] at hR hstep ⊢
  have hstep' : dist u v ≤ 1 := by rwa [dist_comm]
  have hlu : dist z u ≤ 1 := (segment_subset_closedBall_left u v hz).trans hstep'
  have hrv : dist z v ≤ 1 := (segment_subset_closedBall_right u v hz).trans hstep'
  constructor
  · calc
      dist u x ≤ dist u z + dist z x := dist_triangle _ _ _
      _ ≤ 1 + R := add_le_add (by rwa [dist_comm]) hR
      _ = R + 1 := add_comm _ _
  · calc
      dist v x ≤ dist v z + dist z x := dist_triangle _ _ _
      _ ≤ 1 + R := add_le_add (by rwa [dist_comm]) hR
      _ = R + 1 := add_comm _ _


private def latticePoint (z : ℤ × ℤ) : ℝ × ℝ := (z.1, z.2)

/-- The union of the closed segments corresponding to a set of lattice edges. -/
def latticeEdgeTrace (A : Set ((ℤ × ℤ) × (ℤ × ℤ))) : Set (ℝ × ℝ) :=
  {z | ∃ e ∈ A, z ∈ segment ℝ (latticePoint e.1) (latticePoint e.2)}

/-- The continuous alternating arm count is finite for both signed traces
of a lattice graph with diagonal unit edges, including an infinite graph. -/
theorem exists_lattice_continuousArmPairCount
    {A B : Set ((ℤ × ℤ) × (ℤ × ℤ))} (x : ℝ × ℝ) {r R : ℝ} (hrR : r ≤ R)
    (hstep : ∀ e ∈ A ∪ B,
      |e.2.1 - e.1.1| = 1 ∧ |e.2.2 - e.1.2| = 1) :
    ∃ n, ∀ m, HasContinuousAlternatingArms (latticeEdgeTrace A) (latticeEdgeTrace B)
      x r R m ↔ m ≤ n := by
  classical
  let N : ℕ := ⌈R + 1 + dist x (0 : ℝ × ℝ)⌉₊
  let box : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)
  let edges := (box ×ˢ box).filter fun e => e ∈ A ∪ B
  have hbox (z : ℤ × ℤ) (hz : squareDistance x (latticePoint z) ≤ R + 1) :
      z ∈ box := by
    rw [squareDistance_eq_dist] at hz
    have htri : dist (latticePoint z) 0 ≤ R + 1 + dist x 0 :=
      (dist_triangle _ x _).trans (add_le_add hz le_rfl)
    have h0 : dist (latticePoint z) 0 ≤ (N : ℝ) := htri.trans (Nat.le_ceil _)
    have hnorm : max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ (N : ℝ) := by
      simpa only [Prod.dist_eq, Real.dist_eq, latticePoint, Prod.fst_zero,
        Prod.snd_zero, sub_zero] using h0
    have hleft : |z.1| ≤ (N : ℤ) := by exact_mod_cast (max_le_iff.mp hnorm).1
    have hright : |z.2| ≤ (N : ℤ) := by exact_mod_cast (max_le_iff.mp hnorm).2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp hleft), Finset.mem_Icc.mpr (abs_le.mp hright)⟩
  have hnorm (e : (ℤ × ℤ) × (ℤ × ℤ)) (he : e ∈ A ∪ B) :
      |(e.2.1 : ℝ) - (e.1.1 : ℝ)| = 1 ∧ |(e.2.2 : ℝ) - (e.1.2 : ℝ)| = 1 := by
    exact ⟨by exact_mod_cast (hstep e he).1, by exact_mod_cast (hstep e he).2⟩
  have hdist (e : (ℤ × ℤ) × (ℤ × ℤ)) (he : e ∈ A ∪ B) :
      squareDistance (latticePoint e.1) (latticePoint e.2) ≤ 1 := by
    change max |(e.2.1 : ℝ) - (e.1.1 : ℝ)| |(e.2.2 : ℝ) - (e.1.2 : ℝ)| ≤ 1
    rw [(hnorm e he).1, (hnorm e he).2, max_self]
  have hlocal {C : Set ((ℤ × ℤ) × (ℤ × ℤ))} (hC : C ⊆ A ∪ B) (z : ℝ × ℝ)
      (hz : squareDistance x z ≤ R) :
      z ∈ latticeEdgeTrace C ↔ z ∈ latticeEdgeTrace (C ∩ ↑edges) := by
    constructor
    · rintro ⟨e, he, hseg⟩
      obtain ⟨hl, hr⟩ := segment_endpoints_mem_enlarged_square hseg hz (hdist e (hC he))
      exact ⟨e, ⟨he, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hbox _ hl, hbox _ hr⟩, hC he⟩⟩, hseg⟩
    · rintro ⟨e, he, hseg⟩
      exact ⟨e, he.1, hseg⟩
  let u : edges → ℝ × ℝ := fun e => latticePoint e.val.1
  let v : edges → ℝ × ℝ := fun e => latticePoint e.val.2
  have hcoord (e : edges) : |(v e).1 - (u e).1| = 1 ∧ |(v e).2 - (u e).2| = 1 :=
    hnorm e.val (Finset.mem_filter.mp e.property).2
  have hleft (e : edges) : (v e).1 ≠ (u e).1 := by
    intro h
    have hcoord := (hcoord e).1
    rw [h, sub_self, abs_zero] at hcoord
    exact zero_ne_one hcoord
  have hright (e : edges) : (v e).2 ≠ (u e).2 := by
    intro h
    have hcoord := (hcoord e).2
    rw [h, sub_self, abs_zero] at hcoord
    exact zero_ne_one hcoord
  have hcover :
      latticeEdgeTrace (A ∩ ↑edges) ∪ latticeEdgeTrace (B ∩ ↑edges) ⊆
        ⋃ e, segment ℝ (u e) (v e) := by
    rintro z (⟨e, he, hseg⟩ | ⟨e, he, hseg⟩) <;>
      exact Set.mem_iUnion.mpr ⟨⟨e, he.2⟩, hseg⟩
  obtain ⟨n, hn⟩ := exists_greatest_continuousArmPairCount (x := x) (r := r) (R := R)
    u v hleft hright hcover
  exact ⟨n, fun m =>
    (hasContinuousAlternatingArms_congr_outerSquare hrR
      (hlocal Set.subset_union_left) (hlocal Set.subset_union_right)).trans (hn m)⟩

end SquareIce
