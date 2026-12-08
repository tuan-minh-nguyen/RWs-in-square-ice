import SquareIce.TorusLimit.O1PhysicalNestingJordan

/-!
# Sign alternation of consecutive exterior circuits

Using a finite path from the outer circuit to the inner circuit, we show
that their boundary heights differ by two. We obtain the interface
assertions for the normalized potentials and filled planar regions.
-/

open scoped BigOperators
open Set Classical
open SquareIce SquareIce.Components SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.Analysis.O2NativeCelwideTwoCircuit
open SquareIce.TorusLimit.DKKLMAuxiliary
open SquareIce.TorusLimit.PlanarExternalEnclosure

namespace SquareIce.TorusLimit.O1PhysicalNesting

noncomputable section
variable {h : Lattice → ℤ}

private def adjacentWithFiniteOddComponents (h : Lattice → ℤ) (u v : Lattice) : Prop :=
  Adjacent u v ∧ (OddFace u → (complementComponent h u).Finite) ∧
    (OddFace v → (complementComponent h v).Finite)

private lemma edge_component_reconstruction_of_finite (h0 : h 0 = 0) (hh : OneLipschitz h)
    {u v : Lattice} (huv : adjacentWithFiniteOddComponents h u v) :
    ∃ C : Comp h,
      h v - h u = oddSpin h C.representative * (C.potential v - C.potential u) ∧
      ∀ D : Comp h, D ≠ C → D.potential v = D.potential u := by
  have forward {a b : Lattice} (hab : Adjacent a b) (ha : EvenFace a)
      (hfin : OddFace b → (complementComponent h b).Finite) :
      ∃ C : Comp h,
        h b - h a = oddSpin h C.representative * (C.potential b - C.potential a) ∧
        ∀ D : Comp h, D ≠ C → D.potential b = D.potential a := by
    have hb := oddFace_of_even_adjacent hab ha
    let C := BoundedOddComponent.ofSeed b hb (hfin hb)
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
  · exact forward huv.1 hu huv.2.2
  · have hv := evenFace_of_odd_adjacent (adjacent_symm huv.1) hu
    obtain ⟨C,hC,hD⟩ := forward (adjacent_symm huv.1) hv huv.2.1
    refine ⟨C, ?_, fun D hne => (hD D hne).symm⟩
    linarith [hC]

lemma edge_component_reconstruction (h0 : h 0 = 0) (hh : OneLipschitz h)
    (hfin : ∀ v : Lattice, OddFace v → (complementComponent h v).Finite)
    {u v : Lattice} (huv : Adjacent u v) :
    ∃ C : Comp h,
      h v - h u = oddSpin h C.representative * (C.potential v - C.potential u) ∧
      ∀ D : Comp h, D ≠ C → D.potential v = D.potential u :=
  edge_component_reconstruction_of_finite h0 hh ⟨huv, hfin u, hfin v⟩

private lemma finite_height_difference_on_path (h0 : h 0 = 0) (hh : OneLipschitz h)
    {u v : Lattice} (p : Relation.ReflTransGen (adjacentWithFiniteOddComponents h) u v) :
    ∃ s : Finset (Comp h),
      h v - h u = ∑ C ∈ s, oddSpin h C.representative * (C.potential v - C.potential u) ∧
      ∀ C : Comp h, C ∉ s → C.potential v = C.potential u := by
  classical
  induction p with
  | refl => exact ⟨∅, by simp, fun _ _ => rfl⟩
  | @tail w z huw hwz ih =>
    obtain ⟨s,hs,hout⟩ := ih
    obtain ⟨D,hD,hother⟩ := edge_component_reconstruction_of_finite h0 hh hwz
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

/-- Only potentials of components met on a finite path contribute to its height difference. -/
lemma finite_height_difference (h0 : h 0 = 0) (hh : OneLipschitz h)
    (hfin : ∀ v : Lattice, OddFace v → (complementComponent h v).Finite)
    (u v : Lattice) :
    ∃ s : Finset (Comp h),
      h v - h u = ∑ C ∈ s, oddSpin h C.representative * (C.potential v - C.potential u) ∧
      ∀ C : Comp h, C ∉ s → C.potential v = C.potential u :=
  finite_height_difference_on_path h0 hh
    (Relation.ReflTransGen.mono (fun _ _ huv => ⟨huv, hfin _, hfin _⟩) u v (facePath_to_actual u v))

private lemma exists_finiteComponentPath_to_interior {C : Comp h}
    (E : NativeExteriorEnclosure C) {a : Lattice} (ha : Pick.toReal a ∈ interior E) :
    ∃ b ∈ E.walk.support, Relation.ReflTransGen (adjacentWithFiniteOddComponents h) b a := by
  let P := agreementCircuitPolygon E.signedCircuit
  have hfinite {v : Lattice} (hv : Pick.toReal v ∈ interior E) (hodd : OddFace v) :
      (complementComponent h v).Finite :=
    finite_complementComponent_of_isBounded_planar hodd
      (hv.2.subset (planarComponent_subset_of_surroundingAgreementCircuit E.signedCircuit))
  have pathOrBoundary {v : Lattice} (p : Relation.ReflTransGen Adjacent a v) :
      (Pick.toReal v ∈ interior E ∧
        Relation.ReflTransGen (adjacentWithFiniteOddComponents h) v a) ∨
      ∃ b ∈ E.walk.support, Relation.ReflTransGen (adjacentWithFiniteOddComponents h) b a := by
    induction p with
    | refl => exact Or.inl ⟨ha, .refl⟩
    | @tail u v _ huv ih =>
      rcases ih with ⟨hu, hpath⟩ | hdone
      · by_cases hv : Pick.toReal v ∈ interior E
        · exact Or.inl ⟨hv, hpath.head ⟨adjacent_symm huv, hfinite hv, hfinite hu⟩⟩
        · have hb := mem_circuit_of_adjacent_inside_outside E.signedCircuit huv hu hv
          have he := evenFace_mem_signedAgreementPath E.signedCircuit.path hb
          have hvo (ho : OddFace v) : (complementComponent h v).Finite :=
            (not_evenFace_of_oddFace ho he).elim
          exact Or.inr ⟨v, hb, hpath.head ⟨adjacent_symm huv, hvo, hfinite hu⟩⟩
      · exact Or.inr hdone
  obtain ⟨R, hR⟩ := Pick.winding_zero_on_cobounded P
  obtain ⟨k, hk⟩ := exists_int_gt R
  let v : Lattice := (k, 0)
  have hfar : R < ‖Pick.toReal v‖ := hk.trans_le (by
    rw [Pick.toReal, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (le_abs_self _).trans (le_max_left _ _))
  have hv : Pick.toReal v ∉ interior E := fun hi =>
    ((mem_boundedComplementInterior_iff_winding P (agreementCircuitPolygon_isSimple _) _).mp hi).2
      (hR _ hfar)
  exact (pathOrBoundary (facePath_to_actual a v)).resolve_left fun hv' => hv hv'.1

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

/-- The path from the outer circuit to the inner circuit meets only bounded
odd components, since it can stop on first reaching the outer circuit. -/
lemma physicalGeometry_sign_alternation_of_enclosures (h0 : h 0 = 0) (hh : OneLipschitz h)
    (E : ∀ C : Comp h, NativeExteriorEnclosure C)
    {x : Lattice} {C D : Comp h} (hc : (physicalGeometry E).ConsecutiveAt x C D) :
    (physicalGeometry E).boundarySign D = -(physicalGeometry E).boundarySign C := by
  classical
  let a := polygonVertex (E C)
  have ha : a ∈ (E C).walk.support := polygonVertex_mem_support (E C)
  have heA := evenFace_mem_signedAgreementPath (E C).signedCircuit.path ha
  have hDa : D.potential a ≠ 0 := (active_at_exterior_iff E hc.1 ha).mpr ⟨hc.2.1,hc.2.2.1⟩
  obtain ⟨b,hb,hpath⟩ := exists_finiteComponentPath_to_interior (E D)
    ((E D).mem_interior_of_potential_ne_zero hDa)
  have hDb : D.potential b = 0 := (E D).potential_eq_zero_of_mem_walk_support hb
  have hDa' := potential_eq_two_mul_at_even_of_ne_zero D heA hDa
  obtain ⟨s,hs,hout⟩ := finite_height_difference_on_path h0 hh hpath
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

lemma physicalGeometry_sign_alternation (h0 : h 0 = 0) (hh : OneLipschitz h)
    (_hfin : ∀ v : Lattice, OddFace v → (complementComponent h v).Finite)
    (E : ∀ C : Comp h, NativeExteriorEnclosure C)
    {x : Lattice} {C D : Comp h} (hc : (physicalGeometry E).ConsecutiveAt x C D) :
    (physicalGeometry E).boundarySign D = -(physicalGeometry E).boundarySign C :=
  physicalGeometry_sign_alternation_of_enclosures h0 hh E hc

/-- The deterministic nesting facts in the lattice dual fill. -/
theorem physicalGeometry_dkklm_of_enclosures (h0 : h 0 = 0) (hh : OneLipschitz h)
    (E : ∀ C : Comp h, NativeExteriorEnclosure C) : DKKLMInput (physicalGeometry E) where
  nested := physicalGeometry_nested E
  fill_ssubset := physicalGeometry_fill_ssubset E
  sign_alternation := physicalGeometry_sign_alternation_of_enclosures h0 hh E

theorem physicalGeometry_dkklm (h0 : h 0 = 0) (hh : OneLipschitz h)
    (_hfin : ∀ v : Lattice, OddFace v → (complementComponent h v).Finite)
    (E : ∀ C : Comp h, NativeExteriorEnclosure C) : DKKLMInput (physicalGeometry E) :=
  physicalGeometry_dkklm_of_enclosures h0 hh E

/-- All native finite components have an exterior enclosure, and the
corrected physical E4 input is constructed from these data. -/
theorem exists_physicalGeometry_dkklm (h0 : h 0 = 0) (hh : OneLipschitz h)
    (hfin : ∀ v : Lattice, OddFace v → (complementComponent h v).Finite) :
    ∃ E : ∀ C : Comp h, NativeExteriorEnclosure C, DKKLMInput (physicalGeometry E) := by
  let E := fun C : Comp h => Classical.choice (nonempty_nativeExteriorEnclosure C)
  exact ⟨E,physicalGeometry_dkklm h0 hh hfin E⟩

/-- The component potentials, exterior signs and planar fills from the manuscript. -/
def planarPhysicalGeometry (E : ∀ C : Comp h, NativeExteriorEnclosure C) :
    Geometry (Comp h) (ℝ × ℝ) Lattice where
  toAmbient := Pick.toReal
  potential := planarComponentPotential
  fill C := filledPlanarRegion (boundedOddPlanarComponent C)
  interior C := interior (E C)
  boundarySign := exteriorSpinOfComponent
  boundarySign_values := exteriorSpinOfComponent_eq_one_or_neg_one
  fill_bounded C := by
    have hC := isBounded_planarComponent_of_finite_complementComponent h
      C.2.2.choose_spec.1 C.finite_complementComponent_representative
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hC
    exact Metric.isBounded_closedBall.subset (filledPlanarRegion_subset_closedBall hR)

lemma planarPhysicalGeometry_active_iff (E : ∀ C : Comp h, NativeExteriorEnclosure C)
    (C : Comp h) (x : Lattice) :
    (planarPhysicalGeometry E).Active C x ↔ (physicalGeometry E).Active C x := by
  change exteriorSpinOfComponent C * C.potential x ≠ 0 ↔ C.potential x ≠ 0
  rcases exteriorSpinOfComponent_eq_one_or_neg_one C with hs | hs <;> simp [hs]

/-- The interface assertions hold for all bounded components of any square-ice
height. The support and strict nesting concern the filled planar region. -/
theorem exists_planarPhysicalGeometry (h0 : h 0 = 0) (hh : OneLipschitz h) :
    ∃ E : ∀ C : Comp h, NativeExteriorEnclosure C,
      PlanarSupportInput (planarPhysicalGeometry E) ∧ DKKLMInput (planarPhysicalGeometry E) := by
  let E := fun C : Comp h => Classical.choice (nonempty_nativeExteriorEnclosure C)
  have active := planarPhysicalGeometry_active_iff E
  refine ⟨E, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro C x hx
    change Pick.toReal x ∈ filledPlanarRegion (boundedOddPlanarComponent C)
    unfold boundedOddPlanarComponent
    rw [filledPlanarRegion_eq_interior_union_boundary C (E C).isCycle
      (E C).externalEdges (E C).signedCircuit]
    exact Or.inl ((E C).mem_interior_of_potential_ne_zero ((active C x).mp hx))
  · intro C x hx
    exact (E C).mem_interior_of_potential_ne_zero ((active C x).mp hx)
  · intro x C D hC hD
    exact physicalGeometry_nested E x ((active C x).mp hC) ((active D x).mp hD)
  · intro x C D hC hD hprec
    have hne : C ≠ D := by
      intro he
      subst D
      exact hprec.2 Subset.rfl
    exact filledPlanarRegion_ssubset_of_interior_ssubset hne (E C) (E D)
      ((active C x).mp hC) ((active D x).mp hD) hprec
  · intro x C D hCD
    apply physicalGeometry_sign_alternation_of_enclosures h0 hh E
    exact ⟨(active C x).mp hCD.1, (active D x).mp hCD.2.1, hCD.2.2.1,
      fun F hF => hCD.2.2.2 F ((active F x).mpr hF)⟩

end
end SquareIce.TorusLimit.O1PhysicalNesting
