import SquareIce.TorusLimit.PlanarBoundary.SideCells

/-! # Every orientation of the exact external side-cell cut

An additive lattice isometry transports open components, their planar carriers,
filled regions and planar external boundaries.  Applying the northeast theorem
to the transported configuration proves all four orientations without choosing
any dual cycle. -/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set Filter Topology
namespace SquareIce.TorusLimit

open InfiniteVolume

/-- A lattice/plane symmetry suitable for transporting agreement geometry. -/
structure AgreementPlanarSymmetry where
  lattice : Lattice ≃+ Lattice
  plane : (ℝ × ℝ) ≃ₗᵢ[ℝ] (ℝ × ℝ)
  toReal_lattice (x : Lattice) : plane (Pick.toReal x) = Pick.toReal (lattice x)
  evenFace_lattice (x : Lattice) : EvenFace (lattice x) ↔ EvenFace x
  oddFace_lattice (x : Lattice) : OddFace (lattice x) ↔ OddFace x
  adjacent_lattice (u v : Lattice) :
    Adjacent (lattice u) (lattice v) ↔ Adjacent u v
  diagonalAdjacent_lattice (u v : Lattice) :
    DiagonalAdjacent (lattice u) (lattice v) ↔ DiagonalAdjacent u v

namespace AgreementPlanarSymmetry

variable (S : AgreementPlanarSymmetry)

/-- The height on the transformed lattice, pulled back to the original one. -/
def transportedHeight (h : Lattice → ℤ) : Lattice → ℤ :=
  fun x => h (S.lattice.symm x)

lemma evenFace_symm (x : Lattice) :
    EvenFace (S.lattice.symm x) ↔ EvenFace x := by
  rw [← S.evenFace_lattice (S.lattice.symm x), S.lattice.apply_symm_apply]

lemma oddFace_symm (x : Lattice) :
    OddFace (S.lattice.symm x) ↔ OddFace x := by
  rw [← S.oddFace_lattice (S.lattice.symm x), S.lattice.apply_symm_apply]

lemma adjacent_symm (u v : Lattice) :
    Adjacent (S.lattice.symm u) (S.lattice.symm v) ↔ Adjacent u v := by
  rw [← S.adjacent_lattice (S.lattice.symm u) (S.lattice.symm v),
    S.lattice.apply_symm_apply, S.lattice.apply_symm_apply]

lemma diagonalAdjacent_symm (u v : Lattice) :
    DiagonalAdjacent (S.lattice.symm u) (S.lattice.symm v) ↔
      DiagonalAdjacent u v := by
  rw [← S.diagonalAdjacent_lattice (S.lattice.symm u) (S.lattice.symm v),
    S.lattice.apply_symm_apply, S.lattice.apply_symm_apply]

@[simp] lemma transportedHeight_lattice (h : Lattice → ℤ) (x : Lattice) :
    S.transportedHeight h (S.lattice x) = h x := by
  simp [transportedHeight]

lemma agreementDiagonal_map {h : Lattice → ℤ} {u z : Lattice}
    (ha : AgreementDiagonal h u z) :
    AgreementDiagonal (S.transportedHeight h) (S.lattice u) (S.lattice z) := by
  refine ⟨(S.diagonalAdjacent_lattice u z).mpr ha.1,
    (S.evenFace_lattice u).mpr ha.2.1, ?_⟩
  simpa only [evenSpin, transportedHeight, S.lattice.symm_apply_apply] using ha.2.2

lemma oddOpenStep_iff {h : Lattice → ℤ} (v w : Lattice) :
    OddOpenStep (S.transportedHeight h) v w ↔
      OddOpenStep h (S.lattice.symm v) (S.lattice.symm w) := by
  constructor
  · rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
    refine ⟨(S.diagonalAdjacent_symm v w).mpr hd, (S.oddFace_symm v).mpr hv,
      S.lattice.symm u, S.lattice.symm z, (S.evenFace_symm u).mpr hu,
      (S.evenFace_symm z).mpr hz, (S.adjacent_symm u v).mpr huv,
      (S.adjacent_symm u w).mpr huw, (S.adjacent_symm z v).mpr hzv,
      (S.adjacent_symm z w).mpr hzw, ?_⟩
    simpa only [evenSpin, transportedHeight, S.lattice.symm_apply_apply,
      S.lattice.apply_symm_apply] using hs
  · rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
    have hu' : EvenFace (S.lattice u) := (S.evenFace_lattice u).mpr hu
    have hz' : EvenFace (S.lattice z) := (S.evenFace_lattice z).mpr hz
    refine ⟨?_, ?_, S.lattice u, S.lattice z, hu', hz', ?_, ?_, ?_, ?_, ?_⟩
    · have := (S.diagonalAdjacent_lattice
        (S.lattice.symm v) (S.lattice.symm w)).mpr hd
      simpa only [S.lattice.apply_symm_apply] using this
    · have := (S.oddFace_lattice (S.lattice.symm v)).mpr hv
      simpa only [S.lattice.apply_symm_apply] using this
    · have := (S.adjacent_lattice u (S.lattice.symm v)).mpr huv
      simpa only [S.lattice.apply_symm_apply] using this
    · have := (S.adjacent_lattice u (S.lattice.symm w)).mpr huw
      simpa only [S.lattice.apply_symm_apply] using this
    · have := (S.adjacent_lattice z (S.lattice.symm v)).mpr hzv
      simpa only [S.lattice.apply_symm_apply] using this
    · have := (S.adjacent_lattice z (S.lattice.symm w)).mpr hzw
      simpa only [S.lattice.apply_symm_apply] using this
    · simpa only [evenSpin, transportedHeight, S.lattice.symm_apply_apply,
      S.lattice.apply_symm_apply] using hs

lemma eqvGen_iff {h : Lattice → ℤ} (v w : Lattice) :
    Relation.EqvGen (OddOpenStep (S.transportedHeight h)) v w ↔
      Relation.EqvGen (OddOpenStep h) (S.lattice.symm v) (S.lattice.symm w) := by
  constructor
  · intro hvw
    induction hvw with
    | rel x y hxy => exact Relation.EqvGen.rel _ _ ((S.oddOpenStep_iff x y).mp hxy)
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ihxy ihyz => exact Relation.EqvGen.trans _ _ _ ihxy ihyz
  · intro hvw
    have aux : ∀ {x y : Lattice}, Relation.EqvGen (OddOpenStep h) x y →
        Relation.EqvGen (OddOpenStep (S.transportedHeight h))
          (S.lattice x) (S.lattice y) := by
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
          apply Relation.EqvGen.rel
          rw [S.oddOpenStep_iff]
          simpa only [S.lattice.symm_apply_apply] using hxy
      | refl x => exact Relation.EqvGen.refl _
      | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans x y z _ _ ihxy ihyz => exact Relation.EqvGen.trans _ _ _ ihxy ihyz
    have hvw' := aux hvw
    simpa only [S.lattice.apply_symm_apply] using hvw'

lemma mem_complementComponent_iff {h : Lattice → ℤ} (r v : Lattice) :
    v ∈ complementComponent (S.transportedHeight h) (S.lattice r) ↔
      S.lattice.symm v ∈ complementComponent h r := by
  change Relation.EqvGen (OddOpenStep (S.transportedHeight h)) (S.lattice r) v ↔
    Relation.EqvGen (OddOpenStep h) r (S.lattice.symm v)
  simpa only [S.lattice.symm_apply_apply] using
    (S.eqvGen_iff (h := h) (S.lattice r) v)

lemma embeddedAgreementEdges_image (h : Lattice → ℤ) :
    S.plane '' embeddedAgreementEdges h =
      embeddedAgreementEdges (S.transportedHeight h) := by
  ext p
  constructor
  · rintro ⟨q, ⟨u, z, ha, hseg⟩, rfl⟩
    refine ⟨S.lattice u, S.lattice z, S.agreementDiagonal_map ha, ?_⟩
    rw [segment_eq_image] at hseg ⊢
    obtain ⟨t, ht, rfl⟩ := hseg
    refine ⟨t, ht, ?_⟩
    rw [← S.toReal_lattice u, ← S.toReal_lattice z]
    simp only [map_add, map_smul]
  · rintro ⟨u, z, ha, hseg⟩
    have ha' : AgreementDiagonal h (S.lattice.symm u) (S.lattice.symm z) := by
      have hu : u = S.lattice (S.lattice.symm u) := S.lattice.apply_symm_apply u |>.symm
      have hz : z = S.lattice (S.lattice.symm z) := S.lattice.apply_symm_apply z |>.symm
      rw [hu, hz] at ha
      obtain ⟨hd, he, hs⟩ := ha
      refine ⟨(S.diagonalAdjacent_lattice _ _).mp hd, (S.evenFace_lattice _).mp he, ?_⟩
      simpa only [evenSpin, transportedHeight, S.lattice.symm_apply_apply,
      S.lattice.apply_symm_apply] using hs
    refine ⟨S.plane.symm p, ⟨S.lattice.symm u, S.lattice.symm z, ha', ?_⟩, ?_⟩
    · rw [segment_eq_image] at hseg ⊢
      obtain ⟨t, ht, heq⟩ := hseg
      refine ⟨t, ht, ?_⟩
      have hu := S.toReal_lattice (S.lattice.symm u)
      have hz := S.toReal_lattice (S.lattice.symm z)
      simp only [S.lattice.apply_symm_apply] at hu hz
      rw [← hu, ← hz] at heq
      have heq' := congrArg S.plane.symm heq
      simpa only [map_add, map_smul, S.plane.symm_apply_apply] using heq'
    · exact S.plane.apply_symm_apply p


/-- Composition of agreement-preserving lattice/plane symmetries. -/
def trans (S T : AgreementPlanarSymmetry) : AgreementPlanarSymmetry where
  lattice := S.lattice.trans T.lattice
  plane := S.plane.trans T.plane
  toReal_lattice x := by
    calc
      T.plane (S.plane (Pick.toReal x)) = T.plane (Pick.toReal (S.lattice x)) :=
        congrArg T.plane (S.toReal_lattice x)
      _ = Pick.toReal (T.lattice (S.lattice x)) := T.toReal_lattice _
      _ = Pick.toReal ((S.lattice.trans T.lattice) x) := rfl
  evenFace_lattice x := by
    exact (T.evenFace_lattice (S.lattice x)).trans (S.evenFace_lattice x)
  oddFace_lattice x := by
    exact (T.oddFace_lattice (S.lattice x)).trans (S.oddFace_lattice x)
  adjacent_lattice u v := by
    exact (T.adjacent_lattice (S.lattice u) (S.lattice v)).trans
      (S.adjacent_lattice u v)
  diagonalAdjacent_lattice u v := by
    exact (T.diagonalAdjacent_lattice (S.lattice u) (S.lattice v)).trans
      (S.diagonalAdjacent_lattice u v)

lemma oddCellCut_map_iff {h : Lattice → ℤ} (r v w : Lattice) :
    oddCellCut (complementComponent (S.transportedHeight h) (S.lattice r))
      (S.lattice v) (S.lattice w) ↔
      oddCellCut (complementComponent h r) v w := by
  have hv := S.mem_complementComponent_iff (h := h) r (S.lattice v)
  have hw := S.mem_complementComponent_iff (h := h) r (S.lattice w)
  simp only [S.lattice.symm_apply_apply] at hv hw
  rw [oddCellCut, oddCellCut, S.diagonalAdjacent_lattice, hv, hw]

lemma planarComponent_image {h : Lattice → ℤ} {r : Lattice} (hr : OddFace r) :
    S.plane '' connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r) =
      connectedComponentIn (embeddedAgreementEdges (S.transportedHeight h))ᶜ
        (Pick.toReal (S.lattice r)) := by
  have hrXi : Pick.toReal r ∈ (embeddedAgreementEdges h)ᶜ := by
    apply notMem_embeddedAgreementEdges_of_l1Dist_lt hr
    simp [l1Dist]
  have him := S.plane.toHomeomorph.image_connectedComponentIn hrXi
  change S.plane '' connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r) =
    connectedComponentIn (S.plane '' (embeddedAgreementEdges h)ᶜ)
      (S.plane (Pick.toReal r)) at him
  rw [Set.image_compl_eq S.plane.bijective, S.embeddedAgreementEdges_image,
    S.toReal_lattice] at him
  exact him

lemma closure_image (C : Set (ℝ × ℝ)) :
    S.plane '' closure C = closure (S.plane '' C) :=
  S.plane.toHomeomorph.image_closure C

lemma mem_closure_image (C : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    S.plane p ∈ closure (S.plane '' C) ↔ p ∈ closure C := by
  have hpre := S.plane.toHomeomorph.preimage_closure (S.plane '' C)
  change S.plane ⁻¹' closure (S.plane '' C) =
    closure (S.plane ⁻¹' (S.plane '' C)) at hpre
  rw [Set.preimage_image_eq _ S.plane.injective] at hpre
  change p ∈ S.plane ⁻¹' closure (S.plane '' C) ↔ p ∈ closure C
  rw [hpre]

lemma connectedComponentIn_closure_image (C : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    S.plane '' connectedComponentIn (closure C)ᶜ p =
      connectedComponentIn (closure (S.plane '' C))ᶜ (S.plane p) := by
  by_cases hp : p ∈ closure C
  · have hempty : connectedComponentIn (closure C)ᶜ p = ∅ :=
      connectedComponentIn_eq_empty (by simpa)
    have hp' : S.plane p ∈ closure (S.plane '' C) :=
      (S.mem_closure_image C p).mpr hp
    rw [hempty, connectedComponentIn_eq_empty (by simpa using hp'), image_empty]
  · have hp' : p ∈ (closure C)ᶜ := by simpa
    have him := S.plane.toHomeomorph.image_connectedComponentIn hp'
    change S.plane '' connectedComponentIn (closure C)ᶜ p =
      connectedComponentIn (S.plane '' (closure C)ᶜ) (S.plane p) at him
    rw [Set.image_compl_eq S.plane.bijective, S.closure_image] at him
    exact him

lemma isBounded_image_iff (C : Set (ℝ × ℝ)) :
    Bornology.IsBounded (S.plane '' C) ↔ Bornology.IsBounded C := by
  constructor
  · intro hb
    have hb' := S.plane.symm.isometry.lipschitz.isBounded_image hb
    simpa [Set.image_image] using hb'
  · intro hb
    exact S.plane.isometry.lipschitz.isBounded_image hb

lemma filledPlanarRegion_image (C : Set (ℝ × ℝ)) :
    S.plane '' filledPlanarRegion C = filledPlanarRegion (S.plane '' C) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    change Bornology.IsBounded
      (connectedComponentIn (closure (S.plane '' C))ᶜ (S.plane p))
    rw [← S.connectedComponentIn_closure_image]
    exact (S.isBounded_image_iff _).mpr hp
  · intro hq
    change Bornology.IsBounded
      (connectedComponentIn (closure (S.plane '' C))ᶜ q) at hq
    refine ⟨S.plane.symm q, ?_, S.plane.apply_symm_apply q⟩
    change Bornology.IsBounded
      (connectedComponentIn (closure C)ᶜ (S.plane.symm q))
    apply (S.isBounded_image_iff _).mp
    rw [S.connectedComponentIn_closure_image]
    simpa only [S.plane.apply_symm_apply] using hq

lemma planarExternalBoundaryEdges_map {h : Lattice → ℤ} {C : Set (ℝ × ℝ)}
    {u z : Lattice} (he : (u, z) ∈ planarExternalBoundaryEdges h C) :
    (S.lattice u, S.lattice z) ∈ planarExternalBoundaryEdges (S.transportedHeight h)
      (S.plane '' C) := by
  refine ⟨S.agreementDiagonal_map he.1, ?_⟩
  intro q hq
  rw [← S.toReal_lattice u, ← S.toReal_lattice z, segment_eq_image] at hq
  obtain ⟨t, ht, heq⟩ := hq
  have hp : (1 - t) • Pick.toReal u + t • Pick.toReal z ∈
      segment ℝ (Pick.toReal u) (Pick.toReal z) := by
    rw [segment_eq_image]
    exact ⟨t, ht, rfl⟩
  have hb := he.2 hp
  have hb' : S.plane ((1 - t) • Pick.toReal u + t • Pick.toReal z) ∈
      closure (S.plane '' C) ∩ closure (filledPlanarRegion (S.plane '' C))ᶜ := by
    constructor
    · exact (S.mem_closure_image C _).mpr hb.1
    · have hset : S.plane '' closure (filledPlanarRegion C)ᶜ =
          closure (filledPlanarRegion (S.plane '' C))ᶜ := by
        rw [S.closure_image, Set.image_compl_eq S.plane.bijective,
          S.filledPlanarRegion_image]
      rw [← hset]
      exact ⟨_, hb.2, rfl⟩
  rw [← heq]
  simpa only [map_add, map_smul] using hb'

end AgreementPlanarSymmetry


/-- Reflection of integer faces across the vertical coordinate axis. -/
def reflectXLattice : Lattice ≃+ Lattice where
  toFun x := (-x.1, x.2)
  invFun x := (-x.1, x.2)
  left_inv x := by apply Prod.ext <;> simp
  right_inv x := by apply Prod.ext <;> simp
  map_add' x y := by apply Prod.ext <;> simp [add_comm]

/-- Reflection of the continuum plane across the vertical coordinate axis. -/
def reflectXPlane : (ℝ × ℝ) ≃ₗᵢ[ℝ] (ℝ × ℝ) where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv p := by apply Prod.ext <;> simp
  right_inv p := by apply Prod.ext <;> simp
  map_add' p q := by apply Prod.ext <;> simp [add_comm]
  map_smul' t p := by apply Prod.ext <;> simp
  norm_map' p := by simp [Prod.norm_def]

@[simp] lemma reflectXLattice_involutive (x : Lattice) :
    reflectXLattice (reflectXLattice x) = x := by
  apply Prod.ext <;> simp [reflectXLattice]

lemma adjacent_reflectXLattice_map {u v : Lattice} (h : Adjacent u v) :
    Adjacent (reflectXLattice u) (reflectXLattice v) := by
  rcases h with h | h | h | h
  · subst v
    exact Or.inr (Or.inl (by apply Prod.ext <;> simp [reflectXLattice]; try omega))
  · subst u
    exact Or.inl (by apply Prod.ext <;> simp [reflectXLattice]; try omega)
  · subst v
    exact Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [reflectXLattice]; try omega)))
  · subst u
    exact Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [reflectXLattice]; try omega)))

lemma adjacent_reflectXLattice (u v : Lattice) :
    Adjacent u v ↔ Adjacent (reflectXLattice u) (reflectXLattice v) := by
  constructor
  · exact adjacent_reflectXLattice_map
  · intro h
    have h' := adjacent_reflectXLattice_map h
    simpa only [reflectXLattice_involutive] using h'

lemma diagonalAdjacent_reflectXLattice_map {u v : Lattice} (h : DiagonalAdjacent u v) :
    DiagonalAdjacent (reflectXLattice u) (reflectXLattice v) := by
  rcases h with h | h | h | h
  · subst v
    exact Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [reflectXLattice]; try omega)))
  · subst v
    exact Or.inr (Or.inr (Or.inl (by
      apply Prod.ext <;> simp [reflectXLattice, sub_eq_add_neg]; try omega)))
  · subst v
    exact Or.inr (Or.inl (by
      apply Prod.ext <;> simp [reflectXLattice, sub_eq_add_neg]; try omega))
  · subst v
    exact Or.inl (by apply Prod.ext <;> simp [reflectXLattice]; try omega)

lemma diagonalAdjacent_reflectXLattice (u v : Lattice) :
    DiagonalAdjacent u v ↔
      DiagonalAdjacent (reflectXLattice u) (reflectXLattice v) := by
  constructor
  · exact diagonalAdjacent_reflectXLattice_map
  · intro h
    have h' := diagonalAdjacent_reflectXLattice_map h
    simpa only [reflectXLattice_involutive] using h'

/-- Reflection across the vertical axis preserves all agreement geometry. -/
def reflectX : AgreementPlanarSymmetry where
  lattice := reflectXLattice
  plane := reflectXPlane
  toReal_lattice x := by
    apply Prod.ext <;> simp [reflectXLattice, reflectXPlane, Pick.toReal]
  evenFace_lattice x := by
    change Even (-x.1 + x.2) ↔ Even (x.1 + x.2)
    rw [Int.even_iff, Int.even_iff]
    omega
  oddFace_lattice x := by
    change Odd (-x.1 + x.2) ↔ Odd (x.1 + x.2)
    rw [Int.odd_iff, Int.odd_iff]
    omega
  adjacent_lattice u v := (adjacent_reflectXLattice u v).symm
  diagonalAdjacent_lattice u v := (diagonalAdjacent_reflectXLattice u v).symm

/-- Reflection of integer faces across the horizontal coordinate axis. -/
def reflectYLattice : Lattice ≃+ Lattice where
  toFun x := (x.1, -x.2)
  invFun x := (x.1, -x.2)
  left_inv x := by apply Prod.ext <;> simp
  right_inv x := by apply Prod.ext <;> simp
  map_add' x y := by apply Prod.ext <;> simp [add_comm]

/-- Reflection of the continuum plane across the horizontal coordinate axis. -/
def reflectYPlane : (ℝ × ℝ) ≃ₗᵢ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by apply Prod.ext <;> simp
  right_inv p := by apply Prod.ext <;> simp
  map_add' p q := by apply Prod.ext <;> simp [add_comm]
  map_smul' t p := by apply Prod.ext <;> simp
  norm_map' p := by simp [Prod.norm_def]

@[simp] lemma reflectYLattice_involutive (x : Lattice) :
    reflectYLattice (reflectYLattice x) = x := by
  apply Prod.ext <;> simp [reflectYLattice]

lemma adjacent_reflectYLattice_map {u v : Lattice} (h : Adjacent u v) :
    Adjacent (reflectYLattice u) (reflectYLattice v) := by
  rcases h with h | h | h | h
  · subst v
    exact Or.inl (by apply Prod.ext <;> simp [reflectYLattice]; try omega)
  · subst u
    exact Or.inr (Or.inl (by apply Prod.ext <;> simp [reflectYLattice]; try omega))
  · subst v
    exact Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [reflectYLattice]; try omega)))
  · subst u
    exact Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [reflectYLattice]; try omega)))

lemma adjacent_reflectYLattice (u v : Lattice) :
    Adjacent u v ↔ Adjacent (reflectYLattice u) (reflectYLattice v) := by
  constructor
  · exact adjacent_reflectYLattice_map
  · intro h
    have h' := adjacent_reflectYLattice_map h
    simpa only [reflectYLattice_involutive] using h'

lemma diagonalAdjacent_reflectYLattice_map {u v : Lattice} (h : DiagonalAdjacent u v) :
    DiagonalAdjacent (reflectYLattice u) (reflectYLattice v) := by
  rcases h with h | h | h | h
  · subst v
    exact Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [reflectYLattice]; try omega)))
  · subst v
    exact Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [reflectYLattice]; try omega)))
  · subst v
    exact Or.inl (by apply Prod.ext <;> simp [reflectYLattice]; try omega)
  · subst v
    exact Or.inr (Or.inl (by apply Prod.ext <;> simp [reflectYLattice]; try omega))

lemma diagonalAdjacent_reflectYLattice (u v : Lattice) :
    DiagonalAdjacent u v ↔
      DiagonalAdjacent (reflectYLattice u) (reflectYLattice v) := by
  constructor
  · exact diagonalAdjacent_reflectYLattice_map
  · intro h
    have h' := diagonalAdjacent_reflectYLattice_map h
    simpa only [reflectYLattice_involutive] using h'

/-- Reflection across the horizontal axis preserves all agreement geometry. -/
def reflectY : AgreementPlanarSymmetry where
  lattice := reflectYLattice
  plane := reflectYPlane
  toReal_lattice x := by
    apply Prod.ext <;> simp [reflectYLattice, reflectYPlane, Pick.toReal]
  evenFace_lattice x := by
    change Even (x.1 + -x.2) ↔ Even (x.1 + x.2)
    rw [Int.even_iff, Int.even_iff]
    omega
  oddFace_lattice x := by
    change Odd (x.1 + -x.2) ↔ Odd (x.1 + x.2)
    rw [Int.odd_iff, Int.odd_iff]
    omega
  adjacent_lattice u v := (adjacent_reflectYLattice u v).symm
  diagonalAdjacent_lattice u v := (diagonalAdjacent_reflectYLattice u v).symm

/-- The half-turn is the composition of the two coordinate reflections. -/
def rotateHalf : AgreementPlanarSymmetry := reflectX.trans reflectY

/-- The northwest side-cell cut of every exact planar external edge. -/
theorem oddCellCut_of_mem_planarExternalBoundary_northwest
    {h : Lattice → ℤ} {r v : Lattice} (hr : OddFace r) (hv : OddFace v)
    (he : (v + (-1, 0), v + (0, 1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r))) :
    oddCellCut (complementComponent h r) v (v + (-1, 1)) := by
  have he' := reflectX.planarExternalBoundaryEdges_map he
  rw [reflectX.planarComponent_image hr] at he'
  have he'' : (reflectX.lattice v + (1, 0), reflectX.lattice v + (0, 1)) ∈
      planarExternalBoundaryEdges (reflectX.transportedHeight h)
        (connectedComponentIn
          (embeddedAgreementEdges (reflectX.transportedHeight h))ᶜ
          (Pick.toReal (reflectX.lattice r))) := by
    simpa [reflectX, reflectXLattice, add_comm] using he'
  have hc' := oddCellCut_of_mem_planarExternalBoundary_northeast
    ((reflectX.oddFace_lattice r).mpr hr) ((reflectX.oddFace_lattice v).mpr hv) he''
  have hcMap : oddCellCut
      (complementComponent (reflectX.transportedHeight h) (reflectX.lattice r))
      (reflectX.lattice v) (reflectX.lattice (v + (-1, 1))) := by
    simpa [reflectX, reflectXLattice, add_comm] using hc'
  exact (reflectX.oddCellCut_map_iff r v (v + (-1, 1))).mp hcMap

/-- The southeast side-cell cut of every exact planar external edge. -/
theorem oddCellCut_of_mem_planarExternalBoundary_southeast
    {h : Lattice → ℤ} {r v : Lattice} (hr : OddFace r) (hv : OddFace v)
    (he : (v + (1, 0), v + (0, -1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r))) :
    oddCellCut (complementComponent h r) v (v + (1, -1)) := by
  have he' := reflectY.planarExternalBoundaryEdges_map he
  rw [reflectY.planarComponent_image hr] at he'
  have he'' : (reflectY.lattice v + (1, 0), reflectY.lattice v + (0, 1)) ∈
      planarExternalBoundaryEdges (reflectY.transportedHeight h)
        (connectedComponentIn
          (embeddedAgreementEdges (reflectY.transportedHeight h))ᶜ
          (Pick.toReal (reflectY.lattice r))) := by
    simpa [reflectY, reflectYLattice, add_comm] using he'
  have hc' := oddCellCut_of_mem_planarExternalBoundary_northeast
    ((reflectY.oddFace_lattice r).mpr hr) ((reflectY.oddFace_lattice v).mpr hv) he''
  have hcMap : oddCellCut
      (complementComponent (reflectY.transportedHeight h) (reflectY.lattice r))
      (reflectY.lattice v) (reflectY.lattice (v + (1, -1))) := by
    simpa [reflectY, reflectYLattice, add_comm] using hc'
  exact (reflectY.oddCellCut_map_iff r v (v + (1, -1))).mp hcMap

/-- The southwest side-cell cut of every exact planar external edge. -/
theorem oddCellCut_of_mem_planarExternalBoundary_southwest
    {h : Lattice → ℤ} {r v : Lattice} (hr : OddFace r) (hv : OddFace v)
    (he : (v + (-1, 0), v + (0, -1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r))) :
    oddCellCut (complementComponent h r) v (v + (-1, -1)) := by
  have he' := rotateHalf.planarExternalBoundaryEdges_map he
  rw [rotateHalf.planarComponent_image hr] at he'
  have he'' : (rotateHalf.lattice v + (1, 0), rotateHalf.lattice v + (0, 1)) ∈
      planarExternalBoundaryEdges (rotateHalf.transportedHeight h)
        (connectedComponentIn
          (embeddedAgreementEdges (rotateHalf.transportedHeight h))ᶜ
          (Pick.toReal (rotateHalf.lattice r))) := by
    simpa [rotateHalf, AgreementPlanarSymmetry.trans, reflectX, reflectY,
      reflectXLattice, reflectYLattice, add_comm] using he'
  have hc' := oddCellCut_of_mem_planarExternalBoundary_northeast
    ((rotateHalf.oddFace_lattice r).mpr hr) ((rotateHalf.oddFace_lattice v).mpr hv) he''
  have hcMap : oddCellCut
      (complementComponent (rotateHalf.transportedHeight h) (rotateHalf.lattice r))
      (rotateHalf.lattice v) (rotateHalf.lattice (v + (-1, -1))) := by
    simpa [rotateHalf, AgreementPlanarSymmetry.trans, reflectX, reflectY,
      reflectXLattice, reflectYLattice, add_comm] using hc'
  exact (rotateHalf.oddCellCut_map_iff r v (v + (-1, -1))).mp hcMap

/-- A northeast exact external edge is an actual dual-interface graph edge. -/
theorem mem_dualBoundaryGraph_of_mem_planarExternalBoundary_northeast'
    {h : Lattice → ℤ} {r v : Lattice} (hr : OddFace r) (hv : OddFace v)
    (he : (v + (1, 0), v + (0, 1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r))) :
    (dualBoundaryGraph (complementComponent h r)).Adj (v + (1, 0)) (v + (0, 1)) :=
  mem_dualBoundaryGraph_of_mem_planarExternalBoundary_northeast hr hv he

/-- A northwest exact external edge is an actual dual-interface graph edge. -/
theorem mem_dualBoundaryGraph_of_mem_planarExternalBoundary_northwest
    {h : Lattice → ℤ} {r v : Lattice} (hr : OddFace r) (hv : OddFace v)
    (he : (v + (-1, 0), v + (0, 1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r))) :
    (dualBoundaryGraph (complementComponent h r)).Adj (v + (-1, 0)) (v + (0, 1)) := by
  have hcut := oddCellCut_of_mem_planarExternalBoundary_northwest hr hv he
  have hd : DiagonalAdjacent v (v + (-1, 1)) :=
    Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [sub_eq_add_neg])))
  have hone : OddFace (v + (-1, 1)) := oddFace_of_diagonal hd hv
  have heven : EvenFace (v + (0, 1)) := evenFace_of_diagonal he.1.1 he.1.2.1
  refine ⟨he.1.1, he.1.2.1, heven, v, v + (-1, 1), hv, hone, hcut, ?_⟩
  apply Prod.ext <;> dsimp <;> omega

/-- A southeast exact external edge is an actual dual-interface graph edge. -/
theorem mem_dualBoundaryGraph_of_mem_planarExternalBoundary_southeast
    {h : Lattice → ℤ} {r v : Lattice} (hr : OddFace r) (hv : OddFace v)
    (he : (v + (1, 0), v + (0, -1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r))) :
    (dualBoundaryGraph (complementComponent h r)).Adj (v + (1, 0)) (v + (0, -1)) := by
  have hcut := oddCellCut_of_mem_planarExternalBoundary_southeast hr hv he
  have hone : OddFace (v + (1, -1)) :=
    oddFace_of_diagonal (Or.inr (Or.inr (Or.inl rfl))) hv
  have heven : EvenFace (v + (0, -1)) := evenFace_of_diagonal he.1.1 he.1.2.1
  refine ⟨he.1.1, he.1.2.1, heven, v, v + (1, -1), hv, hone, hcut, ?_⟩
  apply Prod.ext <;> dsimp <;> omega

/-- A southwest exact external edge is an actual dual-interface graph edge. -/
theorem mem_dualBoundaryGraph_of_mem_planarExternalBoundary_southwest
    {h : Lattice → ℤ} {r v : Lattice} (hr : OddFace r) (hv : OddFace v)
    (he : (v + (-1, 0), v + (0, -1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r))) :
    (dualBoundaryGraph (complementComponent h r)).Adj (v + (-1, 0)) (v + (0, -1)) := by
  have hcut := oddCellCut_of_mem_planarExternalBoundary_southwest hr hv he
  have hd : DiagonalAdjacent v (v + (-1, -1)) :=
    Or.inr (Or.inl (by apply Prod.ext <;> simp [sub_eq_add_neg]))
  have hone : OddFace (v + (-1, -1)) := oddFace_of_diagonal hd hv
  have heven : EvenFace (v + (0, -1)) := evenFace_of_diagonal he.1.1 he.1.2.1
  refine ⟨he.1.1, he.1.2.1, heven, v, v + (-1, -1), hv, hone, hcut, ?_⟩
  apply Prod.ext <;> dsimp <;> omega

/-- **Every exact planar external edge is an actual component interface edge.**
No arbitrary dual cycle or finite-edge-selection premise is involved. -/
theorem mem_dualBoundaryGraph_of_mem_planarExternalBoundary
    {h : Lattice → ℤ} {r u z : Lattice} (hr : OddFace r)
    (he : (u, z) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r))) :
    (dualBoundaryGraph (complementComponent h r)).Adj u z := by
  have hoddEast : OddFace (u + (1, 0)) := oddFace_east he.1.2.1
  have hoddWest : OddFace (u + (-1, 0)) := oddFace_west he.1.2.1
  rcases he.1.1 with hd | hd | hd | hd
  · change z = u + (1, 1) at hd
    subst z
    have he' : ((u + (1, 0)) + (-1, 0), (u + (1, 0)) + (0, 1)) ∈
        planarExternalBoundaryEdges h
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) := by
      convert he using 1; apply Prod.ext <;> simp <;> abel
    have hcut := mem_dualBoundaryGraph_of_mem_planarExternalBoundary_northwest
      hr hoddEast he'
    convert hcut using 1 <;> apply Prod.ext <;> simp
  · change z = u - (1, 1) at hd
    subst z
    have he' : ((u + (-1, 0)) + (1, 0), (u + (-1, 0)) + (0, -1)) ∈
        planarExternalBoundaryEdges h
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) := by
      convert he using 1; apply Prod.ext <;> simp <;> abel
    have hcut := mem_dualBoundaryGraph_of_mem_planarExternalBoundary_southeast
      hr hoddWest he'
    convert hcut using 1 <;> apply Prod.ext <;> simp [sub_eq_add_neg]
  · change z = u + (1, -1) at hd
    subst z
    have he' : ((u + (1, 0)) + (-1, 0), (u + (1, 0)) + (0, -1)) ∈
        planarExternalBoundaryEdges h
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) := by
      convert he using 1; apply Prod.ext <;> simp <;> abel
    have hcut := mem_dualBoundaryGraph_of_mem_planarExternalBoundary_southwest
      hr hoddEast he'
    convert hcut using 1 <;> apply Prod.ext <;> simp
  · change z = u - (1, -1) at hd
    subst z
    have he' : ((u + (-1, 0)) + (1, 0), (u + (-1, 0)) + (0, 1)) ∈
        planarExternalBoundaryEdges h
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) := by
      convert he using 1; apply Prod.ext <;> simp <;> abel
    have hcut := mem_dualBoundaryGraph_of_mem_planarExternalBoundary_northeast'
      hr hoddWest he'
    convert hcut using 1 <;> apply Prod.ext <;> simp [sub_eq_add_neg]

/-- Component-indexed form: all literal planar external edges of the recovered
planar component belong to the actual dual-interface graph of `C.1`. -/
theorem boundedOddComponent_mem_dualBoundaryGraph_of_mem_planarExternalBoundary
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {u z : Lattice}
    (he : (u, z) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative))) :
    (dualBoundaryGraph C.1).Adj u z := by
  rw [← C.complementComponent_representative]
  exact mem_dualBoundaryGraph_of_mem_planarExternalBoundary
    C.2.2.choose_spec.1 he

end SquareIce.TorusLimit
