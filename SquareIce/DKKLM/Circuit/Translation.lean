import SquareIce.Components.Annuli.ActualContinuousCircuitDefect
import SquareIce.Components.Geometry.ComponentTranslation
import SquareIce.TorusLimit.PlanarBoundary.Winding
import SquareIce.TorusLimit.SmallScaleCircuitWitnesses
import Mathlib.Topology.Homeomorph.Lemmas

set_option autoImplicit false
set_option warningAsError true

/-! # Translation of signed circuits in real annuli -/

open Set

namespace SquareIce

open InfiniteVolume TorusLimit ComponentTranslation TorusLimit.DKKLMAuxiliary.SmallScaleWitnesses

/-- Translating the circuit by an even lattice vector preserves its sign
if the translated vertices have the original even spins. -/
theorem SignedAgreementCircuit.translate {h g : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {a : Lattice} (ha : EvenFace a)
    (hs : ∀ z ∈ γ, EvenFace z → evenSpin g (a + z) = evenSpin h z) :
    SignedAgreementCircuit g κ (γ.map (a + ·)) := by
  have spin (z : Lattice) (hz : z ∈ γ) : evenSpin g (a + z) = κ :=
    (hs z hz (evenFace_mem_signedAgreementPath C.path hz)).trans (evenSpin_mem_signedAgreementPath C.path hz)
  refine ⟨⟨List.forall_iff_forall_mem.mpr ?_, (List.isChain_map (a + ·)).mpr ?_⟩, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
    exact ⟨evenFace_add ha (evenFace_mem_signedAgreementPath C.path hz), spin z hz⟩
  · exact C.path.2.imp_of_mem_imp (fun u v hu hv h =>
      ⟨diagonalAdjacent_add_left a h.1, evenFace_add ha h.2.1, (spin u hu).trans (spin v hv).symm⟩)
  · rw [List.head?_map, List.getLast?_map, C.2.1]
  · exact map_dropLast_nodup (fun _ _ => add_left_cancel) C.2.2.1
  · simpa only [List.length_map] using C.2.2.2

private theorem mem_agreementCircuitPolygon_boundary_of_edge {h : Lattice → ℤ} {κ : ℤ}
    {γ : List Lattice} (C : SignedAgreementCircuit h κ γ) {k : ℕ} (hk : k + 1 < γ.length)
    {z : ℝ × ℝ} (hz : z ∈ segment ℝ (Pick.toReal γ[k]) (Pick.toReal γ[k + 1])) :
    z ∈ (agreementCircuitPolygon C).boundary := by
  obtain ⟨i, hi, hi'⟩ := exists_agreementCircuitPolygon_edge_of_consecutivePair C
    (PartialCircuitBlocking.consecutive_getElem hk)
  apply Set.mem_iUnion.mpr ⟨i, ?_⟩
  change z ∈ segment ℝ (Pick.toReal ((agreementCircuitPolygon C).vert i))
    (Pick.toReal ((agreementCircuitPolygon C).vert (i + (1 : ZMod γ.dropLast.length))))
  simpa only [hi, hi'] using hz

private theorem translate_segment_toReal (a u v : Lattice) :
    (fun z => Pick.toReal a + z) '' segment ℝ (Pick.toReal u) (Pick.toReal v) =
      segment ℝ (Pick.toReal (a + u)) (Pick.toReal (a + v)) := by
  change (fun z => Pick.toReal a +ᵥ z) '' _ = _
  rw [Set.image_vadd, vadd_segment]
  simp [Pick.toReal]

/-- The polygon of the translated circuit has the translated boundary. -/
theorem agreementCircuitPolygon_boundary_translate {h g : Lattice → ℤ} {κ τ : ℤ}
    {γ : List Lattice} (C : SignedAgreementCircuit h κ γ) (a : Lattice)
    (D : SignedAgreementCircuit g τ (γ.map (a + ·))) :
    (agreementCircuitPolygon D).boundary = (fun z => Pick.toReal a + z) '' (agreementCircuitPolygon C).boundary := by
  ext z
  constructor
  · intro hz
    obtain ⟨k, hk, hseg⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary D hz
    simp only [List.getElem_map] at hseg
    rw [← translate_segment_toReal] at hseg
    obtain ⟨w, hw, rfl⟩ := hseg
    exact ⟨w, mem_agreementCircuitPolygon_boundary_of_edge C (by simpa only [List.length_map] using hk) hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨k, hk, hs⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hw
    have hm : k + 1 < (γ.map (a + ·)).length := by simpa only [List.length_map] using hk
    apply mem_agreementCircuitPolygon_boundary_of_edge D hm
    simp only [List.getElem_map]
    rw [← translate_segment_toReal]
    exact ⟨w, hs, rfl⟩

/-- Translation also preserves the bounded component of the polygon. -/
theorem mem_boundedComplementInterior_agreementCircuitPolygon_translate {h g : Lattice → ℤ}
    {κ τ : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h κ γ) (a : Lattice)
    (D : SignedAgreementCircuit g τ (γ.map (a + ·))) {x : ℝ × ℝ} :
    Pick.toReal a + x ∈ boundedComplementInterior (agreementCircuitPolygon D) ↔
      x ∈ boundedComplementInterior (agreementCircuitPolygon C) := by
  let f := Homeomorph.addLeft (Pick.toReal a)
  have hBD : (agreementCircuitPolygon D).boundary = f '' (agreementCircuitPolygon C).boundary :=
    agreementCircuitPolygon_boundary_translate C a D
  have hOff : f x ∉ (agreementCircuitPolygon D).boundary ↔ x ∉ (agreementCircuitPolygon C).boundary := by
    rw [hBD, f.injective.mem_set_image]
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro p q
    change dist (Pick.toReal a + p) (Pick.toReal a + q) = dist p q
    simp only [Prod.dist_eq, Real.dist_eq, Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub]
  constructor
  · intro hx
    have hx' := hOff.mp hx.1
    have he := f.image_connectedComponentIn (s := (agreementCircuitPolygon C).boundaryᶜ) hx'
    rw [Set.image_compl_eq f.bijective, ← hBD] at he
    have hInv : Isometry f.symm := by
      apply Isometry.of_dist_eq
      intro p q
      rw [← hi.dist_eq (f.symm p) (f.symm q), f.apply_symm_apply, f.apply_symm_apply]
    have hb := hInv.lipschitz.isBounded_image (he.symm ▸ hx.2)
    rw [Set.image_image, show (fun p => f.symm (f p)) = id from funext f.symm_apply_apply, Set.image_id] at hb
    exact ⟨hx', hb⟩
  · intro hx
    have he := f.image_connectedComponentIn (s := (agreementCircuitPolygon C).boundaryᶜ) hx.1
    rw [Set.image_compl_eq f.bijective, ← hBD] at he
    exact ⟨hOff.mpr hx.1, he ▸ hi.lipschitz.isBounded_image hx.2⟩

theorem mem_realSquareAnnulus_add_iff (a x z : ℝ × ℝ) (r R : ℝ) :
    a + z ∈ realSquareAnnulus (a + x) r R ↔ z ∈ realSquareAnnulus x r R := by
  simp only [realSquareAnnulus, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub]

/-- Both signs and the order of the two circuits are preserved by
translating a real annulus by an even lattice vector. -/
theorem continuousNestedCircuit_translate {a : Lattice} (ha : EvenFace a) {h : Lattice → ℤ}
    {x : ℝ × ℝ} {r R : ℝ} {s t : ℤ}
    (hc : continuousNestedCircuit (fun z => h (a + z)) x r R s t) :
    continuousNestedCircuit h (Pick.toReal a + x) r R s t := by
  obtain ⟨γ, η, _, _, C, D, hC, hD, hdis, hx, hnest⟩ := hc
  let C' := C.translate ha (fun _ _ _ => rfl)
  let D' := D.translate ha (fun _ _ _ => rfl)
  have hC' := agreementCircuitPolygon_boundary_translate C a C'
  have hD' := agreementCircuitPolygon_boundary_translate D a D'
  refine ⟨_, _, C'.2.2.2, D'.2.2.2, C', D', ?_, ?_, ?_, ?_, ?_⟩
  · change (agreementCircuitPolygon C').boundary ⊆ _
    rw [hC']
    rintro _ ⟨z, hz, rfl⟩
    exact (mem_realSquareAnnulus_add_iff _ _ _ _ _).mpr (hC hz)
  · change (agreementCircuitPolygon D').boundary ⊆ _
    rw [hD']
    rintro _ ⟨z, hz, rfl⟩
    exact (mem_realSquareAnnulus_add_iff _ _ _ _ _).mpr (hD hz)
  · change Disjoint (agreementCircuitPolygon C').boundary (agreementCircuitPolygon D').boundary
    rw [hC', hD']
    apply Set.disjoint_left.mpr
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    exact Set.disjoint_left.mp hdis hu ((add_left_cancel he) ▸ hv)
  · exact (mem_boundedComplementInterior_agreementCircuitPolygon_translate D a D').mpr hx
  · intro z hz
    obtain ⟨w, rfl⟩ := (Homeomorph.addLeft (Pick.toReal a)).surjective z
    exact (mem_boundedComplementInterior_agreementCircuitPolygon_translate C a C').mpr
      (hnest ((mem_boundedComplementInterior_agreementCircuitPolygon_translate D a D').mp hz))

end SquareIce
