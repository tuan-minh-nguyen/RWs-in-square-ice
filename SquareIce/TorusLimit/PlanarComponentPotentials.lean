import SquareIce.TorusLimit.PlanarExteriorSeedIdentification
import SquareIce.TorusLimit.PlanarExternalExteriorSides
import Mathlib.Topology.LocallyFinite

/-!
# Potentials of bounded planar components

For Proposition 3.2 we normalize the existing component potential by the
exterior even spin. To locate its support, we cover the unbounded exterior
by the closed diamonds of odd faces. The values at the centres of any two
diamonds meeting there agree, so the potential vanishes throughout the
exterior. This uses only the finiteness of the component.
-/

open Set Metric Topology

namespace SquareIce.TorusLimit

open Components InfiniteVolume

noncomputable section

private lemma locallyFinite_closedOddDiamond : LocallyFinite closedOddDiamond := by
  intro p
  have hi : Isometry Pick.toReal := Real.isometry_intCast.prodMap Real.isometry_intCast
  have hf : (Pick.toReal ⁻¹' closedBall p 2).Finite :=
    (hi.isClosedEmbedding.isCompact_preimage (isCompact_closedBall p 2)).finite_of_discrete
  refine ⟨ball p 1, ball_mem_nhds p zero_lt_one, hf.subset ?_⟩
  rintro v ⟨q, hqv, hqp⟩
  change dist (Pick.toReal v) p ≤ 2
  have hvq : dist (Pick.toReal v) q ≤ 1 :=
    (dist_comm _ _).trans_le ((dist_le_l1Dist q (Pick.toReal v)).trans hqv)
  exact (dist_triangle _ q _).trans (by
    have hqp' : dist q p < 1 := hqp
    linarith)

private lemma eq_or_adjacent_of_mem_diamond {u v : Lattice}
    (h : Pick.toReal u ∈ closedOddDiamond v) : u = v ∨ Adjacent u v := by
  change l1Dist (Pick.toReal u) (Pick.toReal v) ≤ 1 at h
  rw [l1Dist_toReal_eq_abs_add_abs] at h
  have h' : |u.1 - v.1| + |u.2 - v.2| ≤ (1 : ℤ) := by exact_mod_cast h
  rw [Prod.ext_iff, adjacent_iff_coords]
  rcases abs_cases (u.1 - v.1) with hx | hx <;>
    rcases abs_cases (u.2 - v.2) with hy | hy <;>
    simp only [hx, hy] at h' <;> omega

private lemma eq_or_common_neighbor_of_mem_diamonds {p : ℝ × ℝ} {v w : Lattice}
    (hv : OddFace v) (hw : OddFace w) (hpv : p ∈ closedOddDiamond v)
    (hpw : p ∈ closedOddDiamond w) : v = w ∨ ∃ u, Adjacent u v ∧ Adjacent u w := by
  by_cases heq : v = w
  · exact Or.inl heq
  right
  have hdist := l1Dist_triangle (Pick.toReal v) p (Pick.toReal w)
  rw [l1Dist_comm (Pick.toReal v) p, l1Dist_toReal_eq_abs_add_abs] at hdist
  change l1Dist p (Pick.toReal v) ≤ 1 at hpv
  change l1Dist p (Pick.toReal w) ≤ 1 at hpw
  have hle : (↑(|v.1 - w.1| + |v.2 - w.2| : ℤ) : ℝ) ≤ 2 :=
    hdist.trans (by linarith)
  have h' : |v.1 - w.1| + |v.2 - w.2| ≤ (2 : ℤ) := by exact_mod_cast hle
  obtain ⟨j, hj⟩ := hv
  obtain ⟨k, hk⟩ := hw
  rw [Prod.ext_iff] at heq
  have htwo : |v.1 - w.1| + |v.2 - w.2| = 2 := by
    rcases abs_cases (v.1 - w.1) with hx | hx <;>
      rcases abs_cases (v.2 - w.2) with hy | hy <;>
      simp only [hx, hy] at h' ⊢ <;> omega
  have near {u : Lattice} (hd : |u.1 - w.1| + |u.2 - w.2| = 1) : Adjacent u w := by
    rw [adjacent_iff_coords]
    rcases abs_cases (u.1 - w.1) with hx | hx <;>
      rcases abs_cases (u.2 - w.2) with hy | hy <;>
      simp only [hx, hy] at hd <;> omega
  rcases lt_trichotomy v.1 w.1 with hx | hx | hx
  · refine ⟨v + (1, 0), Or.inr (Or.inl rfl), near ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
    rw [abs_of_nonpos (by omega : v.1 + 1 - w.1 ≤ 0)]
    rw [abs_of_nonpos (by omega : v.1 - w.1 ≤ 0)] at htwo
    omega
  · rcases lt_or_gt_of_ne (fun hy => heq ⟨hx, hy⟩) with hy | hy
    · refine ⟨v + (0, 1), Or.inr (Or.inr (Or.inr rfl)), near ?_⟩
      simp only [Prod.fst_add, Prod.snd_add, add_zero]
      rw [abs_of_nonpos (by omega : v.2 + 1 - w.2 ≤ 0)]
      rw [abs_of_nonpos (by omega : v.2 - w.2 ≤ 0)] at htwo
      omega
    · refine ⟨v - (0, 1), Or.inr (Or.inr (Or.inl (sub_add_cancel _ _).symm)), near ?_⟩
      simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
      rw [abs_of_nonneg (by omega : 0 ≤ v.2 - 1 - w.2)]
      rw [abs_of_nonneg (by omega : 0 ≤ v.2 - w.2)] at htwo
      omega
  · refine ⟨v - (1, 0), Or.inl (sub_add_cancel _ _).symm, near ?_⟩
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
    rw [abs_of_nonneg (by omega : 0 ≤ v.1 - 1 - w.1)]
    rw [abs_of_nonneg (by omega : 0 ≤ v.1 - w.1)] at htwo
    omega

variable {h : Lattice → ℤ} (C : BoundedOddComponent h)

/-- The planar component corresponding to the finite set of odd faces. -/
def boundedOddPlanarComponent : Set (ℝ × ℝ) :=
  connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal C.representative)

private lemma potential_eq_of_adjacent_odd_outside {u v : Lattice}
    (huv : Adjacent u v) (hv : OddFace v) (hvC : v ∉ C.1) : C.potential u = C.potential v := by
  have hg := componentPotential_gradient h C.representative
    C.finite_complementComponent_representative huv
  rw [componentForm_even_not_mem 1 _ (evenFace_of_odd_adjacent huv hv)
    (by rwa [C.complementComponent_representative])] at hg
  exact (sub_eq_zero.mp hg).symm

/-- The finite-support component potential vanishes outside the actual
filled planar region, independently of any choice of external circuit. -/
theorem componentPotential_eq_zero_of_toReal_notMem_fill {x : Lattice}
    (hx : Pick.toReal x ∉ filledPlanarRegion (boundedOddPlanarComponent C)) :
    C.potential x = 0 := by
  let K := closure (boundedOddPlanarComponent C)
  let U := connectedComponentIn Kᶜ (Pick.toReal x)
  have hunbounded : ¬ Bornology.IsBounded U := hx
  have hxK : Pick.toReal x ∈ Kᶜ := by
    by_contra hn
    exact hunbounded (by rw [show U = ∅ from connectedComponentIn_eq_empty hn]; exact
      Bornology.isBounded_empty)
  let Z := ⋃ v : {v : Lattice // OddFace v ∧ C.potential v = 0}, closedOddDiamond v.1
  let N := ⋃ v ∈ {v : Lattice | OddFace v ∧ C.potential v ≠ 0}, closedOddDiamond v
  have hZ : IsClosed Z := (locallyFinite_closedOddDiamond.comp_injective
    Subtype.val_injective).isClosed_iUnion fun v => isClosed_closedOddDiamond v.1
  have hfin : {v : Lattice | OddFace v ∧ C.potential v ≠ 0}.Finite :=
    (componentPotential_finite h C.representative C.finite_complementComponent_representative).subset
      fun _ hv => hv.2
  have hN : IsClosed N := hfin.isClosed_biUnion fun v _ => isClosed_closedOddDiamond v
  have hNb : Bornology.IsBounded N :=
    (Bornology.isBounded_biUnion hfin).mpr fun v _ => isBounded_closedOddDiamond v
  have hout {p : ℝ × ℝ} (hp : p ∈ U) {v : Lattice} (hv : OddFace v)
      (hd : p ∈ closedOddDiamond v) : v ∉ C.1 := by
    intro hvc
    have hvC : v ∈ complementComponent h C.representative := by
      rwa [C.complementComponent_representative]
    exact (connectedComponentIn_subset _ _ hp)
      (closedOddDiamond_subset_closure_planarComponent C.2.2.choose_spec.1 hv hvC hd)
  have hcover : U ⊆ Z ∪ N := by
    intro p _
    obtain ⟨v, hv, hp⟩ := exists_oddFace_mem_closedOddDiamond p
    by_cases hval : C.potential v = 0
    · exact Or.inl (mem_iUnion.mpr ⟨⟨v, hv, hval⟩, hp⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨v, ⟨hv, hval⟩, hp⟩)
  have hsep : ¬ (U ∩ (Z ∩ N)).Nonempty := by
    rintro ⟨p, hp, hz, hn⟩
    obtain ⟨v, hpv⟩ := mem_iUnion.mp hz
    obtain ⟨w, ⟨hw, hnw⟩, hpw⟩ := mem_iUnion₂.mp hn
    apply hnw
    have heq : C.potential v.1 = C.potential w := by
      rcases eq_or_common_neighbor_of_mem_diamonds v.2.1 hw hpv hpw with he | ⟨u, huv, huw⟩
      · rw [he]
      · exact (potential_eq_of_adjacent_odd_outside C huv v.2.1 (hout hp v.2.1 hpv)).symm.trans
          (potential_eq_of_adjacent_odd_outside C huw hw (hout hp hw hpw))
    exact heq.symm.trans v.2.2
  have hUZ : U ⊆ Z := by
    intro p hp
    by_contra hpZ
    have hpN := (hcover hp).resolve_left hpZ
    have hnoZ : ¬ (U ∩ Z).Nonempty := fun hZmem =>
      hsep (isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn Z N
        hZ hN hcover hZmem ⟨p, hp, hpN⟩)
    exact hunbounded (hNb.subset fun q hq =>
      (hcover hq).resolve_left (fun hqZ => hnoZ ⟨q, hq, hqZ⟩))
  have hxU : Pick.toReal x ∈ U := mem_connectedComponentIn hxK
  obtain ⟨v, hxv⟩ := mem_iUnion.mp (hUZ hxU)
  rcases eq_or_adjacent_of_mem_diamond hxv with he | ha
  · rw [he]
    exact v.2.2
  · exact (potential_eq_of_adjacent_odd_outside C ha v.2.1 (hout hxU v.2.1 hxv)).trans v.2.2

/-- The exterior spin of the component, recovered at any odd face of the
component from its signed primitive. -/
def exteriorSpinOfComponent : ℤ :=
  C.potential C.representative

theorem exteriorSpinOfComponent_eq_one_or_neg_one :
    exteriorSpinOfComponent C = 1 ∨ exteriorSpinOfComponent C = -1 :=
  componentPotential_seed_eq_one_or_neg_one h C.2.2.choose_spec.1
    C.finite_complementComponent_representative

private lemma exteriorSpinOfComponent_eq_of_sides {u v w : Lattice}
    (hv : OddFace v) (hw : OddFace w) (huv : Adjacent u v) (huw : Adjacent u w)
    (hcut : planarExteriorSideCut h C.representative v w) :
    exteriorSpinOfComponent C = evenSpin h u := by
  have oneSide {a b : Lattice} (ha : OddFace a) (hb : OddFace b)
      (hua : Adjacent u a) (hub : Adjacent u b)
      (hin : a ∈ complementComponent h C.representative)
      (hout : b ∉ complementComponent h C.representative)
      (hfill : Pick.toReal b ∉ filledPlanarRegion (boundedOddPlanarComponent C)) :
      exteriorSpinOfComponent C = evenSpin h u := by
    have hzero := (potential_eq_of_adjacent_odd_outside C hub hb
      (by rwa [← C.complementComponent_representative])).trans
        (componentPotential_eq_zero_of_toReal_notMem_fill C hfill)
    have hval : C.potential a = C.potential C.representative :=
      componentPotential_eq_seed_of_mem_actual
        (componentPotential_gradient h C.representative C.finite_complementComponent_representative)
        hin
    have hg := componentPotential_gradient h C.representative
      C.finite_complementComponent_representative hua
    rw [componentForm_even_mem 1 _ (evenFace_of_odd_adjacent hua ha) hin] at hg
    change C.potential a - C.potential u = 1 * evenSpin h u at hg
    simpa [exteriorSpinOfComponent, hzero, hval] using hg
  rcases hcut with ⟨hin, hout, hfill⟩ | ⟨hin, hout, hfill⟩
  · exact oneSide hv hw huv huw hin hout hfill
  · exact oneSide hw hv huw huv hin hout hfill

/-- The normalization sign agrees with the even spin at both ends of every
edge in the literal planar external boundary. -/
theorem exteriorSpinOfComponent_eq_evenSpin_of_mem_externalBoundary
    (e : Lattice × Lattice)
    (he : e ∈ planarExternalBoundaryEdges h (boundedOddPlanarComponent C)) :
    exteriorSpinOfComponent C = evenSpin h e.1 := by
  obtain ⟨v, hv, hs⟩ := (mem_planarExternalBoundary_iff_planarExteriorSideData
    C.2.2.choose_spec.1 C.finite_complementComponent_representative e).mp he
  rcases hs with ⟨rfl | rfl, hcut⟩ | ⟨rfl | rfl, hcut⟩ |
    ⟨rfl | rfl, hcut⟩ | ⟨rfl | rfl, hcut⟩
  all_goals
    refine exteriorSpinOfComponent_eq_of_sides C hv (oddFace_of_diagonal ?_ hv) ?_ ?_ hcut
    · simp [diagonalAdjacent_iff_coords] <;> omega
    · simp [adjacent_iff_coords]
    · simp [adjacent_iff_coords]

/-- The unsigned component potential `χ_C` of Proposition 3.2. -/
def planarComponentPotential (x : Lattice) : ℤ :=
  exteriorSpinOfComponent C * C.potential x

theorem planarComponentPotential_gradient :
    HasGradient (planarComponentPotential C) (componentForm (exteriorSpinOfComponent C)
      (evenSpin h) C.1) := by
  intro u v huv
  have hg := componentPotential_gradient h C.representative
    C.finite_complementComponent_representative huv
  rw [C.complementComponent_representative] at hg
  change C.potential v - C.potential u = componentForm 1 (evenSpin h) C.1 u v at hg
  change exteriorSpinOfComponent C * C.potential v -
    exteriorSpinOfComponent C * C.potential u = _
  rw [← mul_sub, hg]
  unfold componentForm
  split
  · ring
  · split <;> ring

theorem planarComponentPotential_values (x : Lattice) :
    planarComponentPotential C x = 0 ∨ planarComponentPotential C x = 1 ∨
      planarComponentPotential C x = 2 := by
  have hv := componentPotential_values_up_to_sign h C.2.2.choose_spec.1
    C.finite_complementComponent_representative x
  change C.potential x = 0 ∨ C.potential x = exteriorSpinOfComponent C ∨
    C.potential x = 2 * exteriorSpinOfComponent C at hv
  rcases exteriorSpinOfComponent_eq_one_or_neg_one C with hs | hs <;>
    rcases hv with hx | hx | hx <;> simp [planarComponentPotential, hs, hx]

/-- For every actual bounded component we obtain the unique finitely
supported primitive with the required values and support in its planar fill. -/
theorem exists_unique_planarComponentPotential :
    ∃! χ : Lattice → ℤ, HasGradient χ (componentForm (exteriorSpinOfComponent C)
        (evenSpin h) C.1) ∧
      (Function.support χ).Finite ∧
      Function.support χ ⊆ Pick.toReal ⁻¹' filledPlanarRegion (boundedOddPlanarComponent C) ∧
      ∀ x, χ x = 0 ∨ χ x = 1 ∨ χ x = 2 := by
  have hsub : Function.support (planarComponentPotential C) ⊆ Function.support C.potential :=
    fun x hx hzero => hx (by simp [planarComponentPotential, hzero])
  have hfin := (componentPotential_finite h C.representative
    C.finite_complementComponent_representative).subset hsub
  refine ⟨planarComponentPotential C,
    ⟨planarComponentPotential_gradient C, hfin, ?_, planarComponentPotential_values C⟩, ?_⟩
  · intro x hx
    by_contra hfill
    exact hsub hx (componentPotential_eq_zero_of_toReal_notMem_fill C hfill)
  · intro χ hχ
    exact finiteSupported_primitive_unique hχ.1 (planarComponentPotential_gradient C) hχ.2.1 hfin

/-- On an edge oriented from even to odd, the physical component containing
the odd endpoint reconstructs the height increment. All other bounded
components have zero increment on the same edge. -/
theorem planarComponentPotential_edge_reconstruction (h0 : h 0 = 0) (hh : OneLipschitz h)
    {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u) (hv : v ∈ C.1) :
    h v - h u = (exteriorSpinOfComponent C * oddSpin h C.representative) *
        (planarComponentPotential C v - planarComponentPotential C u) ∧
      ∀ D : BoundedOddComponent h, D ≠ C →
        planarComponentPotential D v - planarComponentPotential D u = 0 := by
  have hvC : v ∈ complementComponent h C.representative := by
    rwa [C.complementComponent_representative]
  refine ⟨(component_gradient_factor h0 hh _ _ (exteriorSpinOfComponent_eq_one_or_neg_one C)
    (planarComponentPotential_gradient C) huv hu hv
    (oddSpin_eq_on_complementComponent h0 hh hvC)).symm, ?_⟩
  intro D hDC
  apply other_component_gradient_zero_of_adjacent _ (planarComponentPotential_gradient D) huv hu
  intro hvD
  apply hDC
  have hvD' : v ∈ complementComponent h D.representative := by
    rwa [D.complementComponent_representative]
  have hdc : Relation.EqvGen (OddOpenStep h) D.representative C.representative :=
    .trans _ _ _ hvD' (.symm _ _ hvC)
  apply Subtype.ext
  rw [← D.complementComponent_representative, ← C.complementComponent_representative]
  ext q
  exact ⟨fun hq => .trans _ _ _ (.symm _ _ hdc) hq, fun hq => .trans _ _ _ hdc hq⟩

end

end SquareIce.TorusLimit
