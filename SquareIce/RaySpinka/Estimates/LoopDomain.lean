import SquareIce.RaySpinka.Geometry.OutermostDiagonal
import SquareIce.RaySpinka.Estimates.AnnulusComparison

set_option autoImplicit false
set_option warningAsError true

/-!
# Nested simple diagonal level loops

For the lower bound in Ray–Spinka, Proposition 4.1, (4.2), we consider
nested simple diagonal loops in the annulus. We fill their enclosures
in the same ambient domain with a common exterior point. We preserve
the nesting, the boundary heights and both box constraints.
-/

open SquareIce InfiniteVolume
namespace SquareIce.RaySpinka.SelectedZero
open FiniteAlternating (FiniteSimplyConnected)
open FiniteHeight FiniteColoringModel MaximalEvenDomain

variable {D I J : Finset Lattice} {q u n : ℕ}

private theorem fill_mono {a : Lattice} (h : I ⊆ J) : fill D I a ⊆ fill D J a := by
  classical
  intro x hx
  obtain ⟨hd, hn⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hd, fun he => hn ⟨fun hi => he.1 (h hi), ?_⟩⟩
  have lift {v w : Lattice} (p : Reach ((J : Set Lattice)ᶜ) v w) :
      Reach ((I : Set Lattice)ᶜ) v w := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail ⟨e.1, fun hi => e.2.1 (h hi), fun hi => e.2.2 (h hi)⟩
  exact lift he.2

/-- Among vertices outside the box, we maximise $|x_1|$. We can then
step horizontally out of the domain. -/
private theorem subset_box {r : ℕ} (hb : bd I ⊆ vertexBox 0 r) : I ⊆ vertexBox 0 r := by
  classical
  by_contra hn
  obtain ⟨⟨x, y⟩, h, hm⟩ := Finset.exists_max_image (I \ vertexBox 0 r)
    (fun v => v.1.natAbs) (Finset.sdiff_nonempty.mpr hn)
  obtain ⟨hi, ho⟩ := Finset.mem_sdiff.mp h
  have hs : ∃ v : Lattice, ColoringAdjacent (x, y) v ∧ v ∉ vertexBox 0 r ∧ x.natAbs < v.1.natAbs := by
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero, Prod.snd_zero] at ho ⊢
    by_cases hx : x < 0
    · exact ⟨(x - 1, y), Or.inr (Or.inl (by simp [east])), by dsimp; omega⟩
    · exact ⟨(x + 1, y), Or.inl rfl, by dsimp; omega⟩
  obtain ⟨v, he, hv, hd⟩ := hs
  have hne : v ∉ I := fun hv' => hd.not_ge (hm v (Finset.mem_sdiff.mpr ⟨hv', hv⟩))
  exact ho (hb (mem_bd_iff.mpr ⟨hi, v, hne, he⟩))

open DiagonalLoop

variable {x : Height01 D} {L K : ℤ} {r R : ℕ}

private theorem inner_box {γ : DiagonalLoop} (h : 0 ∈ γ.enclosed) (hp : Contained r R γ) :
    vertexBox 0 r ⊆ γ.enclosed := by
  intro w hw
  by_contra hn
  obtain ⟨v, hv, hi⟩ := hit_boundary (box_connected r) (center_mem_vertexBox 0 r) hw h hn
  obtain ⟨z, hz, rfl⟩ := γ.boundary hv
  exact (hp z hz).2 hi

/-- From a nonzero count we select the first loop counted. Its entire
enclosure is inside the larger box. Every path from the origin to a
point of the smaller box stays inside the enclosure if it stays in
that box. -/
private theorem first_contained
    (h : CountAtLeast (Contained r R) x n I L) (hn : 0 < n) :
    ∃ (γ : DiagonalLoop) (K : ℤ), Even K ∧ γ.enclosed ⊆ I ∧
      vertexBox 0 r ⊆ γ.enclosed ∧ γ.enclosed ⊆ vertexBox 0 R ∧
      (∀ z ∈ γ.walk.support, extendHeight D x (corner z) = K) ∧
      CountAtLeast (Contained r R) x (n - 1) γ.enclosed K := by
  induction h with
  | zero => contradiction
  | @take n I L K γ ho hp ht _ =>
    refine ⟨γ, K, ho.1.even, ho.1.sub, inner_box ho.1.origin hp, subset_box ?_, ho.1.level, ht⟩
    · intro v hv
      obtain ⟨z, hz, rfl⟩ := γ.boundary hv
      exact (hp z hz).1
  | skip ho _ ih =>
    obtain ⟨γ, K, he, hs, hγ⟩ := ih hn
    exact ⟨γ, K, he, hs.trans ho.1.sub, hγ⟩

private theorem drop_one {P : DiagonalLoop → Prop} (h : CountAtLeast P x n I L) :
    CountAtLeast P x (n - 1) I L := by
  induction h with
  | zero => exact .zero
  | take ho _ ht _ => exact .skip ho ht
  | skip ho _ ih => exact .skip ho ih

/-- In the common ambient domain the boundary of the filled enclosure
is a subset of the original level loop. -/
private theorem admissible_fill {a : Lattice} {γ : DiagonalLoop}
    (hD : FiniteSimplyConnected D) (ha : a ∉ D) (hi : γ.enclosed ⊆ D)
    (hz : 0 ∈ γ.enclosed) (hs : fill D γ.enclosed a ⊆ J)
    (hl : ∀ z ∈ γ.walk.support, extendHeight D x (corner z) = K) :
    Admissible J 0 (fun v => extendHeight D x v = K) (fill D γ.enclosed a) := by
  refine ⟨hs, subset_fill hi a hz, simplyConnected_fill hi hD (connected hz) ha, ?_⟩
  intro v hv
  obtain ⟨z, hz', rfl⟩ := γ.boundary (bd_fill_subset hi hD.complement ha hv)
  exact ⟨corner_even z, hl z hz'⟩

/-- After the first counted loop, we retain intervening essential loops.
They enclose the inner box as long as a counted loop remains inside. -/
private theorem further_of_count {a : Lattice} (hD : FiniteSimplyConnected D) (ha : a ∉ D)
    (hi : I ⊆ D) (hb : vertexBox 0 (2 ^ q) ⊆ I)
    (h : CountAtLeast (Contained (2 ^ q) R) x n I L) :
    Further q x n (fill D I a) L := by
  induction n generalizing I L with
  | zero => exact hb.trans (subset_fill hi a)
  | succ n ih =>
    have step {γ K} (ho : Outermost x I L γ K) (hg : vertexBox 0 (2 ^ q) ⊆ γ.enclosed)
        (ht : CountAtLeast (Contained (2 ^ q) R) x n γ.enclosed K) :
        Further q x (n + 1) (fill D I a) L := by
      have hs := ho.1.sub.trans hi
      exact ⟨_, K, ho.1.jump, admissible_fill hD ha hs ho.1.origin (fill_mono ho.1.sub) ho.1.level,
        ih hs hg ht⟩
    cases h with
    | take ho hp ht => exact step ho (inner_box ho.1.origin hp) ht
    | skip ho ht =>
      obtain ⟨_, _, _, hs, hb', _⟩ := first_contained ht (Nat.succ_pos _)
      exact step ho (hb'.trans hs) (drop_one ht)

/-- We pass from the number of essential loops contained in the
annulus to a sequence of nested admissible domains of the same length. -/
theorem nestedBoundaries_of_loops (hD : FiniteSimplyConnected D)
    (h : CountAtLeast (Contained (2 ^ q) (2 ^ (q + u))) x n D 0) :
    NestedBoundaries q u n x := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨a, ha⟩ := hD.complement.1
    obtain ⟨γ, K, he, hs, hb, ho, hl, ht⟩ := first_contained h (Nat.succ_pos _)
    have hs' := subset_box (((bd_fill_subset hs hD.complement ha).trans
      (bd_subset γ.enclosed)).trans ho)
    exact ⟨_, K, he, admissible_fill hD ha hs (hb (center_mem_vertexBox _ _)) hs' hl,
      further_of_count hD ha hs hb ht⟩

end SquareIce.RaySpinka.SelectedZero
