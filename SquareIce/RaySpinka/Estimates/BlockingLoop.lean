import SquareIce.RaySpinka.Estimates.DiagonalPath
import SquareIce.RaySpinka.Estimates.SurroundingLoop

set_option autoImplicit false
set_option warningAsError true

/-!
# Blocking a diagonal path by a loop of positive height

For the comparison in Ray–Spinka, Lemma 4.9, we consider a height $h$
with boundary value zero. On a diagonal path from the inner box to the
boundary with $|2-h| ≥ 2$, we have $h ≤ 0$ throughout. A surrounding
diagonal loop with $h ≥ 2$ blocks every such path.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero

open FiniteHeight EvenDomainPadding MaximalEvenDomain Coupling

/-- A diagonal path inside $E$ from the box to the internal boundary
on which the condition $A$ holds at every vertex. -/
def ToBoundary (z : Lattice) (b : ℕ) (E : Finset Lattice) (A : Lattice → Prop) : Prop :=
  ∃ i ∈ vertexBox z b, ∃ j ∈ bd E, DiagonalPath (fun v => v ∈ E ∧ A v) i j

variable {q : ℕ} {E : Finset Lattice} {x : Height01 E}

private theorem positive_loop_blocks (he : EvenBoundary E) (γ : DiagonalLoop)
    (hg : γ.enclosed ⊆ E) (hb : vertexBox 0 (2 ^ q) ⊆ γ.enclosed)
    (hl : ∀ t ∈ γ.walk.support, 2 ≤ |extendHeight E x (corner t)|)
    (hs : 0 < extendHeight E x (corner γ.start)) :
    ¬ ToBoundary 0 (2 ^ q) E (fun v => 2 ≤ |2 - extendHeight E x v|) := by
  have hf := extendHeight_isHeight E x
  have hp (t) (ht : t ∈ γ.walk.support) : 2 ≤ extendHeight E x (corner t) := by
    have p : DiagonalPath (fun v => 2 ≤ |extendHeight E x v|) (corner t) (corner γ.start) :=
      .of_walk (γ.walk.dropUntil t ht) (fun z hz =>
        hl z (γ.walk.support_dropUntil_subset_support ht hz))
    exact (p.side hf (fun _ h => h) hs).start
  rintro ⟨i, hi, j, hj, h⟩
  have hz : extendHeight E x j = 0 := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    rw [extendHeight, dif_pos v.2]
    exact height_boundary_zero he x v hv
  have ho : j ∉ γ.enclosed := by
    intro hj'
    obtain ⟨t, ht, rfl⟩ := γ.boundary (mem_bd_of_subset hg hj hj')
    have := hp t ht
    omega
  have hγ : EvenBoundary γ.enclosed := by
    intro v hv
    obtain ⟨t, _, ht⟩ := γ.boundary (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    rw [ht]
    exact corner_even t
  have hf' : IsHeight (fun v => 2 - extendHeight E x v) := by
    rw [isHeight_iff_adjacent]
    intro v w e
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact (isHeight_iff_adjacent _).mp hf v w e
  obtain ⟨v, hv, hle⟩ := (h.side hf' (fun _ h => h.2) (by simp [hz])).hit hγ (hb hi) ho
  obtain ⟨t, ht, rfl⟩ := γ.boundary hv
  have := hp t ht
  change 2 ≤ 2 - extendHeight E x (corner t) at hle
  omega

/-- By sign symmetry, with at least half the probability of a surrounding
loop of absolute height at least two, we have a positive blocking loop. -/
theorem probability_toBoundary_le [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (he : EvenBoundary E) {d : ℝ}
    (h : probability (PMF.uniformOfFintype (Height01 E)) {x | ¬ SurroundsAbs q x} ≤
      Real.exp (-d)) :
    probability (PMF.uniformOfFintype (Height01 E))
        {x | ToBoundary 0 (2 ^ q) E (fun v => 2 ≤ |2 - extendHeight E x v|)} ≤
      (1 + Real.exp (-d)) / 2 := by
  let p := PMF.uniformOfFintype (Height01 E)
  let A := {x : Height01 E | ToBoundary 0 (2 ^ q) E (fun v => 2 ≤ |2 - extendHeight E x v|)}
  let B := {x : Height01 E | SurroundsAbs q x}
  let e := (negate_involutive he).toPerm (negate he)
  have hp : probability p B ≤ probability p Aᶜ + probability p Aᶜ := by
    refine (probability_pair p (T := Aᶜ) (U := e ⁻¹' Aᶜ) ?_).trans ?_
    · rintro x ⟨γ, hg, hb, hl⟩
      by_cases hs : 0 < extendHeight E x (corner γ.start)
      · exact Or.inl (positive_loop_blocks he γ hg hb (fun t ht => (hl t ht).2) hs)
      have hn (t) (ht : t ∈ γ.walk.support) :
          extendHeight E (negate he x) (corner t) = -extendHeight E x (corner t) := by
        have hm := hg (bd_subset _ ((γ.support_iff t).mp ht))
        rw [extendHeight, dif_pos hm, extendHeight, dif_pos hm]
        rfl
      right
      refine positive_loop_blocks (x := negate he x) he γ hg hb ?_ ?_
      · intro t ht
        rw [hn t ht, abs_neg]
        exact (hl t ht).2
      · rw [hn _ γ.walk.start_mem_support]
        have := le_abs.mp (hl _ γ.walk.start_mem_support).2
        omega
    · rw [SelectedReflection.uniform_preimage]
  change probability p Bᶜ ≤ Real.exp (-d) at h
  change probability p A ≤ _
  linarith only [hp, h, probability_add_compl p A, probability_add_compl p B]

open ExactAbsoluteObservation (map_uniform_equiv)
open SecondLargeDomain (probability_map_preimage)

/-- The even box of radius $2^{q+1}$ centred at $z$. -/
noncomputable def shiftedBox (z : Lattice) (q : ℕ) : Finset Lattice :=
  (evenBox (2 ^ (q + 1))).image (· + z)

private theorem sub_mem_box (v z : Lattice) (r : ℕ) :
    v - z ∈ vertexBox 0 r ↔ v ∈ vertexBox z r := by
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero, Prod.snd_zero,
    Prod.fst_sub, Prod.snd_sub]
  omega

theorem shiftedBox_geometry {z : Lattice} (hz : EvenVertex z) (q : ℕ) :
    EvenBoundary (shiftedBox z q) ∧ vertexBox z (2 ^ q) ⊆ shiftedBox z q ∧
      shiftedBox z q ⊆ vertexBox z (2 ^ (q + 1)) := by
  refine ⟨evenBoundary_translate (evenBox_boundary _) hz, ?_, ?_⟩
  · intro v hv
    refine Finset.mem_image.mpr ⟨v - z, ?_, sub_add_cancel _ _⟩
    have hq : 2 ^ q + 1 ≤ (2 : ℕ) ^ (q + 1) := by
      rw [pow_succ]
      have h := Nat.one_le_two_pow (n := q)
      omega
    have hs := vertexBox_subset_vertexBox 0 hq
    have hi := (sub_mem_box v z _).mpr hv
    classical
    refine Finset.mem_filter.mpr ⟨hs (vertexBox_subset_vertexBox 0 (Nat.le_succ _) hi), ?_⟩
    exact Or.inr fun h => DiagonalLoop.outside_inner_box h hs hi
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    rw [← sub_mem_box, add_sub_cancel_right]
    exact evenBox_subset _ hw

theorem shiftedBox_bound {z : Lattice} {q : ℕ} (hz : EvenVertex z)
    [Fintype (Height01 (shiftedBox z q))] [Nonempty (Height01 (shiftedBox z q))] {d : ℝ}
    (ha : ∀ [Fintype (Height01 (evenBox (2 ^ (q + 1))))] [Nonempty (Height01 (evenBox (2 ^ (q + 1))))],
      probability (PMF.uniformOfFintype (Height01 (evenBox (2 ^ (q + 1)))))
        {y | ¬ SurroundsAbs q y} ≤ Real.exp (-d)) :
    probability (PMF.uniformOfFintype (Height01 (shiftedBox z q)))
        {x | ToBoundary z (2 ^ q) (shiftedBox z q) (fun v => 2 ≤ |2 - extendHeight _ x v|)} ≤
      (1 + Real.exp (-d)) / 2 := by
  let E := evenBox (2 ^ (q + 1))
  let e : Height01 E ≃ Height01 (shiftedBox z q) := translateHeight hz E
  let _ := Fintype.ofEquiv _ e.symm
  let _ : Nonempty (Height01 E) := (inferInstance : Nonempty (Height01 (shiftedBox z q))).map e.symm
  have hs := image_sub z E
  rw [← map_uniform_equiv e, probability_map_preimage]
  refine le_trans (probability_mono ?_) (probability_toBoundary_le (evenBox_boundary _) ha)
  rintro x ⟨i, hi, j, hj, p⟩
  refine ⟨i - z, (sub_mem_box i z _).mpr hi, j - z, ?_, (p.translate hz).mono ?_⟩
  · rw [sub_eq_add_neg]
    exact boundary_add hs hj
  · rintro v ⟨hv, hh⟩
    have hm : v ∈ E := by simpa only [add_neg_cancel_right] using (hs _).mpr hv
    change 2 ≤ |2 - extendHeight (E.image (· + z)) (translateHeight hz E x) (v + z)| at hh
    rw [extendHeight_translateHeight] at hh
    exact ⟨hm, hh⟩

end SquareIce.RaySpinka.SelectedZero
