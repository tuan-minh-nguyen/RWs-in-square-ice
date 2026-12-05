import SquareIce.TorusLimit.O1PhysicalNestingJordan

/-!
Source draft, with elaboration checked at fffeaee8.  Consecutive sign reversal uses finite-path height
reconstruction; no summability of the absolute full-plane height series is
assumed. All indices are physical components, not odd-face marks.
-/

open scoped BigOperators
open Set Classical
open SquareIce SquareIce.Components SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.Analysis.O2NativeCelwideTwoCircuit

namespace SquareIce.TorusLimit.O1PhysicalNesting

noncomputable section
variable {h : Lattice → ℤ}

lemma edge_component_reconstruction (h0 : h 0 = 0) (hh : OneLipschitz h)
    (hfin : ∀ v : Lattice, OddFace v → (complementComponent h v).Finite)
    {u v : Lattice} (huv : Adjacent u v) :
    ∃ C : Comp h,
      h v - h u = oddSpin h C.representative * (C.potential v - C.potential u) ∧
      ∀ D : Comp h, D ≠ C → D.potential v = D.potential u := by
  have forward {a b : Lattice} (hab : Adjacent a b) (ha : EvenFace a) :
      ∃ C : Comp h,
        h b - h a = oddSpin h C.representative * (C.potential b - C.potential a) ∧
        ∀ D : Comp h, D ≠ C → D.potential b = D.potential a := by
    have hb := oddFace_of_even_adjacent hab ha
    let C := BoundedOddComponent.ofSeed b hb (hfin b hb)
    have hbC : b ∈ C.1 := seed_mem_complementComponent h b
    have hbcomp : b ∈ complementComponent h C.representative := by
      rwa [C.complementComponent_representative]
    have hspin := oddSpin_eq_on_complementComponent h0 hh hbcomp
    have he := component_gradient_factor h0 hh 1 (oddSpin h C.representative)
      (Or.inl rfl) (gradient C) hab ha hbcomp hspin
    refine ⟨C, by simpa only [one_mul] using he.symm, ?_⟩
    intro D hne
    have hbD : b ∉ complementComponent h D.representative := by
      rw [D.complementComponent_representative]
      intro hbmem
      exact hne (comp_eq_of_common_mem hbmem hbC)
    have hd := other_component_gradient_zero_of_adjacent 1 (gradient D) hab ha hbD
    omega
  rcases evenFace_or_oddFace u with hu | hu
  · exact forward huv hu
  · have hv := evenFace_of_odd_adjacent (adjacent_symm huv) hu
    obtain ⟨C,hC,hD⟩ := forward (adjacent_symm huv) hv
    refine ⟨C, ?_, fun D hne => (hD D hne).symm⟩
    linarith [hC]

/-- Only finitely many physical potentials change between any two fixed
faces: take the components meeting one finite nearest-neighbour path. -/
lemma finite_height_difference (h0 : h 0 = 0) (hh : OneLipschitz h)
    (hfin : ∀ v : Lattice, OddFace v → (complementComponent h v).Finite)
    (u v : Lattice) :
    ∃ s : Finset (Comp h),
      h v - h u = ∑ C ∈ s, oddSpin h C.representative * (C.potential v - C.potential u) ∧
      ∀ C : Comp h, C ∉ s → C.potential v = C.potential u := by
  classical
  have p := facePath_to_actual u v
  induction p with
  | refl => exact ⟨∅, by simp, fun _ _ => rfl⟩
  | @tail w z huw hwz ih =>
    obtain ⟨s,hs,hout⟩ := ih
    obtain ⟨D,hD,hother⟩ := edge_component_reconstruction h0 hh hfin hwz
    let t := insert D s
    have hprev : (∑ C ∈ t, oddSpin h C.representative * (C.potential w - C.potential u)) = h w - h u := by
      rw [hs]
      symm
      apply Finset.sum_subset (Finset.subset_insert D s)
      intro C _ hC
      simp [hout C hC]
    have hstep : (∑ C ∈ t, oddSpin h C.representative * (C.potential z - C.potential w)) = h z - h w := by
      rw [hD]
      apply Finset.sum_eq_single D
      · intro C _ hne
        simp [hother C hne]
      · intro hn
        exact (hn (Finset.mem_insert_self D s)).elim
    refine ⟨t, ?_, ?_⟩
    · calc
        h z - h u = (h w - h u) + (h z - h w) := by ring
        _ = (∑ C ∈ t, oddSpin h C.representative * (C.potential w - C.potential u)) +
            (∑ C ∈ t, oddSpin h C.representative * (C.potential z - C.potential w)) := by rw [hprev,hstep]
        _ = ∑ C ∈ t, oddSpin h C.representative * (C.potential z - C.potential u) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro C _
          ring
    · intro C hC
      have hCs : C ∉ s := fun hm => hC (Finset.mem_insert_of_mem hm)
      have hCD : C ≠ D := fun he => hC (by simp [t,he])
      exact (hother C hCD).trans (hout C hCs)

lemma potential_eq_two_mul_at_even_of_ne_zero (C : Comp h) {a : Lattice}
    (ha : EvenFace a) (hn : C.potential a ≠ 0) :
    C.potential a = 2 * C.potential C.representative := by
  have hnot : a ∉ complementComponent h C.representative := by
    intro hm
    exact (not_evenFace_of_oddFace (oddFace_of_mem_complementComponent C.2.2.choose_spec.1 hm)) ha
  have hev := even_componentPotential_of_not_mem h C.2.2.choose_spec.1
    C.finite_complementComponent_representative hnot
  change Even (C.potential a) at hev
  obtain ⟨k,hk⟩ := hev
  have hsign := componentPotential_seed_eq_one_or_neg_one h C.2.2.choose_spec.1
    C.finite_complementComponent_representative
  have hvalues := componentPotential_values_up_to_sign h C.2.2.choose_spec.1
    C.finite_complementComponent_representative a
  change C.potential C.representative = 1 ∨ C.potential C.representative = -1 at hsign
  change C.potential a = 0 ∨ C.potential a = C.potential C.representative ∨
    C.potential a = 2 * C.potential C.representative at hvalues
  rcases hvalues with hz | hs | ht
  · exact (hn hz).elim
  · rcases hsign with hpos | hneg <;> omega
  · exact ht

/-- Exterior vertices of consecutive active physical components have the
same nonzero physical potentials, except for the outer component itself. -/
lemma consecutive_potentials_eq (E : ∀ C : Comp h, NativeExteriorEnclosure C)
    {x : Lattice} {C D : Comp h} (hc : (physicalGeometry E).ConsecutiveAt x C D)
    {a b : Lattice} (ha : a ∈ (E C).walk.support) (hb : b ∈ (E D).walk.support)
    (K : Comp h) (hKD : K ≠ D) : K.potential a = K.potential b := by
  have hactiveC := hc.1
  have hactiveD := hc.2.1
  have hprec := hc.2.2.1
  have hiff : K.potential a ≠ 0 ↔ K.potential b ≠ 0 := by
    rw [active_at_exterior_iff E hactiveC ha, active_at_exterior_iff E hactiveD hb]
    constructor
    · rintro ⟨hK,hCK⟩
      rcases physicalGeometry_nested E x hactiveD hK with he | hDK | hKD'
      · exact (hKD he.symm).elim
      · exact ⟨hK,hDK⟩
      · exact (hc.2.2.2 K hK ⟨hCK,hKD'⟩).elim
    · rintro ⟨hK,hDK⟩
      refine ⟨hK, ⟨hprec.1.trans hDK.1, ?_⟩⟩
      intro hKC
      exact hprec.2 (hDK.1.trans hKC)
  by_cases hzero : K.potential a = 0
  · have hzeroB : K.potential b = 0 := by
      by_contra hn
      exact (hiff.mpr hn) hzero
    rw [hzero,hzeroB]
  · have heA := evenFace_mem_signedAgreementPath (E C).signedCircuit.path ha
    have heB := evenFace_mem_signedAgreementPath (E D).signedCircuit.path hb
    rw [potential_eq_two_mul_at_even_of_ne_zero K heA hzero,
      potential_eq_two_mul_at_even_of_ne_zero K heB (hiff.mp hzero)]

lemma physicalGeometry_sign_alternation (h0 : h 0 = 0) (hh : OneLipschitz h)
    (hfin : ∀ v : Lattice, OddFace v → (complementComponent h v).Finite)
    (E : ∀ C : Comp h, NativeExteriorEnclosure C)
    {x : Lattice} {C D : Comp h} (hc : (physicalGeometry E).ConsecutiveAt x C D) :
    (physicalGeometry E).boundarySign D = -(physicalGeometry E).boundarySign C := by
  classical
  let a := polygonVertex (E C)
  let b := polygonVertex (E D)
  have ha : a ∈ (E C).walk.support := polygonVertex_mem_support (E C)
  have hb : b ∈ (E D).walk.support := polygonVertex_mem_support (E D)
  have heA := evenFace_mem_signedAgreementPath (E C).signedCircuit.path ha
  have heB := evenFace_mem_signedAgreementPath (E D).signedCircuit.path hb
  have hDa : D.potential a ≠ 0 := (active_at_exterior_iff E hc.1 ha).mpr ⟨hc.2.1,hc.2.2.1⟩
  have hDb : D.potential b = 0 := (E D).potential_eq_zero_of_mem_walk_support hb
  have hDa' := potential_eq_two_mul_at_even_of_ne_zero D heA hDa
  obtain ⟨s,hs,hout⟩ := finite_height_difference h0 hh hfin b a
  have hDs : D ∈ s := by
    by_contra hn
    exact hDa ((hout D hn).trans hDb)
  have hsum : (∑ K ∈ s, oddSpin h K.representative * (K.potential a - K.potential b)) =
      oddSpin h D.representative * (D.potential a - D.potential b) := by
    apply Finset.sum_eq_single D
    · intro K _ hKD
      rw [consecutive_potentials_eq E hc ha hb K hKD, sub_self, mul_zero]
    · intro hn
      exact (hn hDs).elim
  rw [hsum,hDa',hDb,sub_zero] at hs
  have hsign := (physicalGeometry E).boundarySign_values D
  change D.potential D.representative = 1 ∨ D.potential D.representative = -1 at hsign
  have hheight : h a = h b + 2 ∨ h a = h b - 2 := by
    rcases hsign with hsign | hsign <;>
      rcases oddSpin_eq_or h D.representative with ht | ht <;>
      rw [hsign,ht] at hs <;> omega
  have hspinA := evenSpin_mem_signedAgreementPath (E C).signedCircuit.path ha
  have hspinB := evenSpin_mem_signedAgreementPath (E D).signedCircuit.path hb
  have hflip : evenSpin h a = -evenSpin h b := by
    unfold evenSpin
    rcases hheight with hp | hp
    · rw [show h a / 2 = h b / 2 + 1 by omega, signPow_succ]
    · rw [show h a / 2 = h b / 2 - 1 by omega, signPow_pred]
  change D.potential D.representative = -C.potential C.representative
  omega

/-- Full deterministic nesting input on the corrected physical index type. -/
theorem physicalGeometry_dkklm (h0 : h 0 = 0) (hh : OneLipschitz h)
    (hfin : ∀ v : Lattice, OddFace v → (complementComponent h v).Finite)
    (E : ∀ C : Comp h, NativeExteriorEnclosure C) : DKKLMInput (physicalGeometry E) where
  nested := physicalGeometry_nested E
  fill_ssubset := physicalGeometry_fill_ssubset E
  sign_alternation := physicalGeometry_sign_alternation h0 hh hfin E

/-- All native finite components have an exterior enclosure, and the
corrected physical E4 input is constructed from these data. -/
theorem exists_physicalGeometry_dkklm (h0 : h 0 = 0) (hh : OneLipschitz h)
    (hfin : ∀ v : Lattice, OddFace v → (complementComponent h v).Finite) :
    ∃ E : ∀ C : Comp h, NativeExteriorEnclosure C, DKKLMInput (physicalGeometry E) := by
  let E := fun C : Comp h => Classical.choice (nonempty_nativeExteriorEnclosure C)
  exact ⟨E,physicalGeometry_dkklm h0 hh hfin E⟩

end
end SquareIce.TorusLimit.O1PhysicalNesting
