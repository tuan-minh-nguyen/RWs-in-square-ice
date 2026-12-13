import SquareIce.RaySpinka.Estimates.SurroundingLoop

set_option autoImplicit false
set_option warningAsError true

/-!
# Comparing a crossing at height two with a crossing on a box

We follow the two absolute-height comparisons of Ray–Spinka, Lemma 4.9.
We work on one larger box containing the domain and the annulus. We
first prescribe height two at the exterior even sites where height zero
is not already prescribed. We then remove the original zero boundary
condition, keeping height two on the boundary of the smaller box.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero

open FiniteHeight EvenDomainPadding MaximalEvenDomain Coupling
open SecondLargeDomain (probability_map_preimage)
open scoped Classical

private theorem larger_box (D E : Finset Lattice) :
    ∃ P : Finset Lattice, EvenBoundary P ∧ D ⊆ P ∧ E ⊆ P ∧ ∀ v ∈ E, v ∉ bd P := by
  let f := fun z : Lattice => max z.1.natAbs z.2.natAbs
  let r := (D ∪ E).sup f
  have h : D ∪ E ⊆ vertexBox 0 r := by
    intro v hv
    have hs : f v ≤ r := Finset.le_sup hv
    simp only [f, vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero, Prod.snd_zero] at hs ⊢
    omega
  have ht := h.trans ((vertexBox_subset_vertexBox 0 (Nat.le_succ r)).trans (inner_evenBox (r + 1)))
  exact ⟨_, evenBox_boundary _, Finset.subset_union_left.trans ht, Finset.subset_union_right.trans ht,
    fun v hv hbd => DiagonalLoop.outside_inner_box hbd (inner_evenBox (r + 1))
      (h (Finset.mem_union_right _ hv))⟩

private theorem pins_nonempty {P S T : Finset Lattice} (hs : S ⊆ P) (ht : T ⊆ P)
    (hes : ∀ v ∈ S, EvenVertex v) (het : ∀ v ∈ T, EvenVertex v)
    (hb : bd P ⊆ S) (hd : ∀ v ∈ T, v ∉ S) : Nonempty (Pinned P S T) := by
  let f := fun v : Lattice => if v ∈ T then (2 : ℤ) else height01 v
  have hf : IsHeight f := by
    rw [isHeight_iff_adjacent]
    intro v w ha
    have h := evenVertex_iff_not_of_adjacent ha
    by_cases hv : v ∈ T
    · have hn := h.mp (het v hv)
      simp [f, hv, show w ∉ T from fun hw => hn (het w hw), height01, hn]
    by_cases hw : w ∈ T
    · have hn := (evenVertex_iff_not_of_adjacent (coloringAdjacent_symm ha)).mp (het w hw)
      simp [f, hv, hw, height01, hn]
    simpa only [f, if_neg hv, if_neg hw] using
      (isHeight_iff_adjacent _).mp height01_isHeight v w ha
  have hn (v) (hv : v ∈ S) : v ∉ T := fun h => hd v h hv
  let x : Height01 P := ⟨fun v => f v.1, fun v w => (isHeight_iff_adjacent _).mp hf v.1 w.1,
    fun v hv => if_neg (hn v.1 (hb (Finset.mem_image.mpr ⟨v, hv, rfl⟩)))⟩
  refine ⟨x, ?_, ?_⟩
  · intro v hv
    rw [extendHeight, dif_pos (hs hv)]
    exact (if_neg (hn v hv)).trans (by simp [height01, hes v hv])
  · intro v hv
    rw [extendHeight, dif_pos (ht hv)]
    exact if_pos hv

private theorem boundary_even {E : Finset Lattice} (he : EvenBoundary E) (v : Lattice)
    (hv : v ∈ bd E) : EvenVertex v := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  exact he w hw

/-- We test an increasing event $A$ in the box $E$ and an increasing event
$U$ on even vertices of $D$ outside the strict interior of $E$. We bound
the probability that both occur at height two. The two domains may overlap
in an arbitrary way. -/
theorem crossing_comparison {D E : Finset Lattice}
    [Fintype (Height01 D)] [Nonempty (Height01 D)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]
    (hD : EvenBoundary D) (hE : EvenBoundary E)
    (A U : (Lattice → Prop) → Prop)
    (hA : ∀ f g : Lattice → Prop, (∀ v ∈ E, f v → g v) → A f → A g)
    (hU : ∀ f g : Lattice → Prop,
      (∀ v ∈ D, EvenVertex v → (v ∉ E ∨ v ∈ bd E) → f v → g v) → U f → U g) :
    probability (PMF.uniformOfFintype (Height01 D))
      {x | A (fun v => v ∈ D ∧ extendHeight D x v = 2) ∧ U (fun v => extendHeight D x v = 2)} ≤
    probability (PMF.uniformOfFintype (Height01 E))
      {y | A (fun v => 2 ≤ |2 - extendHeight E y v|)} *
    probability (PMF.uniformOfFintype (Height01 D)) {x | U (fun v => extendHeight D x v = 2)} := by
  obtain ⟨P, hp, hd, he, hpe⟩ := larger_box D E
  obtain ⟨z, hz⟩ := Finset.exists_notMem P
  let _ := height01Fintype P z hz
  let S := bd P ∪ bd D
  let T := P.filter fun v => EvenVertex v ∧ (v ∉ E ∨ v ∈ bd E) ∧ v ∉ S
  have hs : S ⊆ P := Finset.union_subset (bd_subset P) ((bd_subset D).trans hd)
  have ht : T ⊆ P := Finset.filter_subset _ _
  have hes (v) (hv : v ∈ S) : EvenVertex v :=
    (Finset.mem_union.mp hv).elim (boundary_even hp v) (boundary_even hD v)
  have hb : bd P ⊆ S := Finset.subset_union_left
  have hbe : bd E ⊆ P := (bd_subset E).trans he
  have he' : bd E ⊆ S ∪ T := by
    intro v hv
    by_cases h : v ∈ S
    · exact Finset.mem_union_left _ h
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hbe hv, boundary_even hE v hv, Or.inr hv, h⟩)
  let _ := pins_nonempty hs (Finset.empty_subset P) hes (by simp) hb (by simp)
  let _ := pins_nonempty hs ht hes (fun _ h => (Finset.mem_filter.mp h).2.1)
    hb (fun _ h => (Finset.mem_filter.mp h).2.2.2)
  let T' := T ∪ bd E
  have ht' : T' ⊆ P := Finset.union_subset ht hbe
  have ht's : T' ⊆ S ∪ T := Finset.union_subset Finset.subset_union_right he'
  let _ := pins_nonempty (bd_subset P) ht' (boundary_even hp)
    (fun v h => (Finset.mem_union.mp h).elim (fun hv => (Finset.mem_filter.mp hv).2.1)
      (boundary_even hE v)) (Finset.Subset.refl _)
    (fun v h => (Finset.mem_union.mp h).elim
      (fun ht hb' => (Finset.mem_filter.mp ht).2.2.2 (hb hb')) (fun he => hpe v (bd_subset _ he)))
  obtain ⟨f, hf, hfx⟩ := exists_pinned_restriction_zero (S := S) (T := ∅) hd hD
    (fun x v hv => x.2.1 v (Finset.mem_union_right _ hv)) (by
      intro v hv h
      rw [Finset.union_empty] at h
      exact (Finset.mem_union.mp h).elim (fun b => mem_bd_of_subset hd b hv) id)
  obtain ⟨g, hg, hgy⟩ := exists_pinned_restriction (S := bd P) (T := T') (L := 2) he hE
    (fun x v hv => x.2.2 v (Finset.mem_union_right _ hv)) (by
      intro v hv h
      rcases Finset.mem_union.mp h with hv' | h'
      · exact mem_bd_of_subset he hv' hv
      rcases Finset.mem_union.mp h' with hv' | hv'
      · exact (Finset.mem_filter.mp hv').2.2.1.resolve_left (not_not.mpr hv)
      · exact hv')
  let a := {x : Height01 P | A (fun v => extendHeight P x v = 2)}
  let u := {x : Height01 P | U (fun v => extendHeight P x v = 2)}
  let b := {x : Height01 P | A (fun v => 2 ≤ |extendHeight P x v|)}
  have ha : pinProb P S ∅ (a ∩ u) ≤ pinProb P S T a * pinProb P S ∅ u := by
    refine probability_shifted_pin hp hb hs ht a u ?_ ?_
    · intro x y h
      apply hA
      intro v hv hv'
      have hz' := h v (he hv)
      rw [hv', sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at hz'
      exact hz'.symm
    · intro x y h
      apply hU
      intro v hv hev ho hx
      have hn : v ∉ S := fun h => (by have := x.2.1 v h; omega)
      have hv' : v ∈ T := Finset.mem_filter.mpr ⟨hd hv, hev, ho, hn⟩
      have h' := h v hv'
      rw [hx, sub_self, abs_zero, eq_comm, abs_eq_zero, sub_eq_zero] at h'
      exact h'.symm
  have hc : pinProb P S T b ≤ pinProb P (bd P) T' b := by
    apply probability_pin_mono hp (Finset.Subset.refl _) hs ht' hb Finset.subset_union_left ht's
    intro x y h
    exact hA _ _ (fun v hv hv' => hv'.trans (h v (he hv)))
  rw [← hf, ← hg, probability_map_preimage, probability_map_preimage, probability_map_preimage]
  refine le_trans (probability_mono ?_) (ha.trans (mul_le_mul
    ((probability_mono ?_).trans (hc.trans (probability_mono ?_)))
    (probability_mono ?_) (probability_nonneg _ _) (probability_nonneg _ _)))
  · rintro x ⟨h, k⟩
    refine ⟨hA _ _ ?_ h, hU _ _ ?_ k⟩
    · rintro v _ ⟨hv, hv'⟩
      exact (hfx x v hv).trans hv'
    · intro v hv _ _ hv'
      exact (hfx x v hv).trans hv'
  · intro x
    refine hA _ _ ?_
    intro v _ hv
    rw [hv, abs_of_pos (by decide : (0 : ℤ) < 2)]
  · intro x
    exact hA _ _ (fun v hv => by rw [hgy x v hv]; exact id)
  · intro x
    exact hU _ _ (fun v hv _ _ => by rw [hfx x v hv]; exact id)

end SquareIce.RaySpinka.SelectedZero
