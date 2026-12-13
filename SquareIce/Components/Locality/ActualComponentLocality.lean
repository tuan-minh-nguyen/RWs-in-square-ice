import SquareIce.Components.Bands.BoundedActualBand

/-!
# Finite local determination of an actual finite component

All equalities in this file are deterministic statements about two heights.
Only adjacent entries of `componentForm` are identified: the definition also
assigns values to nonadjacent pairs, but those entries are never used by its
primitive or by zero-connected paths.
-/

namespace SquareIce

open Components
open InfiniteVolume

noncomputable section

lemma mem_boxFaces_of_containedInBox {R : ℕ} {C : Set Lattice}
    (hC : ContainedInBox R C) {v : Lattice} (hv : v ∈ C) : v ∈ boxFaces R := by
  obtain ⟨h1, h2⟩ := hC v hv
  simp only [boxFaces, Finset.mem_product, Finset.mem_Icc]
  rw [abs_le] at h1 h2
  exact ⟨⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩⟩

lemma mem_boxFaces_succ_of_adjacent {R : ℕ} {u v : Lattice}
    (hv : v ∈ boxFaces R) (huv : Adjacent u v) : u ∈ boxFaces (R + 1) := by
  simp only [boxFaces, Finset.mem_product, Finset.mem_Icc] at hv ⊢
  rcases huv with rfl | rfl | rfl | rfl <;>
    simp only [Prod.fst_add, Prod.snd_add] at hv ⊢ <;>
    push_cast <;>
    omega

lemma oddOpenStep_iff_of_agree_on_component_box
    {h k : Lattice → ℤ} {seed : Lattice} {R : ℕ}
    (_hC : (complementComponent h seed).Finite)
    (hagree : ∀ z ∈ boxFaces (R + 1), h z = k z)
    (hbox : ContainedInBox R (complementComponent h seed))
    {v w : Lattice} (hv : v ∈ complementComponent h seed) :
    OddOpenStep h v w ↔ OddOpenStep k v w := by
  have hvbox : v ∈ boxFaces R := mem_boxFaces_of_containedInBox hbox hv
  have huval (u : Lattice) (huv : Adjacent u v) : evenSpin h u = evenSpin k u := by
    unfold evenSpin
    rw [hagree u (mem_boxFaces_succ_of_adjacent hvbox huv)]
  constructor
  · rintro ⟨hd, hodd, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
    refine ⟨hd, hodd, u, z, hu, hz, huv, huw, hzv, hzw, ?_⟩
    rwa [← huval u huv, ← huval z hzv]
  · rintro ⟨hd, hodd, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
    refine ⟨hd, hodd, u, z, hu, hz, huv, huw, hzv, hzw, ?_⟩
    rwa [huval u huv, huval z hzv]

/-- Equality of all steps issued from a fixed component identifies that component. -/
lemma complementComponent_eq_of_step_iff {h k : Lattice → ℤ} {seed : Lattice}
    (hstep : ∀ {v w : Lattice}, v ∈ complementComponent h seed →
      (OddOpenStep h v w ↔ OddOpenStep k v w)) :
    complementComponent k seed = complementComponent h seed := by
  let C := complementComponent h seed
  have mem_of_path {a b : Lattice} (hab : Relation.EqvGen (OddOpenStep h) a b)
      (ha : a ∈ C) : b ∈ C := by
    exact Relation.EqvGen.trans _ _ _ ha hab
  have forward {a b : Lattice} (hab : Relation.EqvGen (OddOpenStep h) a b)
      (ha : a ∈ C) : Relation.EqvGen (OddOpenStep k) a b := by
    induction hab with
    | rel x y hxy => exact Relation.EqvGen.rel _ _ ((hstep ha).mp hxy)
    | refl x => exact Relation.EqvGen.refl _
    | symm x y hxy ih =>
        have hx : x ∈ C := mem_of_path hxy.symm ha
        exact (ih hx).symm
    | trans x y z hxy hyz ihxy ihyz =>
        have hy : y ∈ C := mem_of_path hxy ha
        exact Relation.EqvGen.trans _ _ _ (ihxy ha) (ihyz hy)
  have backward {a b : Lattice} (hab : Relation.EqvGen (OddOpenStep k) a b) :
      (a ∈ C ↔ b ∈ C) := by
    induction hab with
    | rel x y hxy =>
        constructor
        · intro hx
          exact (mem_complementComponent_iff_of_openStep seed x y
            ((hstep hx).mpr hxy)).mp hx
        · intro hy
          exact (mem_complementComponent_iff_of_openStep seed y x
            ((hstep hy).mpr (oddOpenStep_symm hxy))).mp hy
    | refl x => rfl
    | symm x y hxy ih => exact ih.symm
    | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz
  ext w
  constructor
  · intro hw
    exact (backward hw).mp (seed_mem_complementComponent h seed)
  · intro hw
    exact forward hw (seed_mem_complementComponent h seed)

lemma complementComponent_eq_of_agree_on_box
    {h k : Lattice → ℤ} {seed : Lattice} {R : ℕ}
    (hC : (complementComponent h seed).Finite)
    (hagree : ∀ z ∈ boxFaces (R + 1), h z = k z)
    (hbox : ContainedInBox R (complementComponent h seed)) :
    complementComponent k seed = complementComponent h seed := by
  apply complementComponent_eq_of_step_iff
  intro v w hv
  exact oddOpenStep_iff_of_agree_on_component_box hC hagree hbox hv

/-- A common factor on the spins of all even neighbours also multiplies the
component one-form on every nearest-neighbour edge. -/
lemma componentForm_adjacent_eq_mul_of_spin_mul {sigma tau : Lattice → ℤ}
    {C : Set Lattice} {a : ℤ}
    (hspin : ∀ {u v : Lattice}, Adjacent u v → v ∈ C → tau u = a * sigma u)
    {u v : Lattice} (huv : Adjacent u v) :
    componentForm 1 tau C u v = a * componentForm 1 sigma C u v := by
  by_cases hu : EvenFace u
  · by_cases hv : v ∈ C
    · simp [componentForm, hu, hv, hspin huv hv]
    · simp [componentForm, hu, hv]
  · by_cases hv : EvenFace v
    · by_cases huC : u ∈ C
      · simp [componentForm, hu, hv, huC, hspin (adjacent_symm huv) huC, mul_neg]
      · simp [componentForm, hu, hv, huC]
    · simp [componentForm, hu, hv]

lemma componentForm_adjacent_eq_of_component_eq
    {h k : Lattice → ℤ} {seed : Lattice} {R : ℕ}
    (_hC : (complementComponent h seed).Finite)
    (hagree : ∀ z ∈ boxFaces (R + 1), h z = k z)
    (hbox : ContainedInBox R (complementComponent h seed))
    (hcomp : complementComponent k seed = complementComponent h seed)
    {u v : Lattice} (huv : Adjacent u v) :
    componentForm 1 (evenSpin h) (complementComponent h seed) u v =
      componentForm 1 (evenSpin k) (complementComponent k seed) u v := by
  have hspin {a b : Lattice} (hab : Adjacent a b)
      (hb : b ∈ complementComponent h seed) : evenSpin k a = 1 * evenSpin h a := by
    have hbbox := mem_boxFaces_of_containedInBox hbox hb
    simp only [one_mul, evenSpin, hagree a (mem_boxFaces_succ_of_adjacent hbbox hab)]
  rw [hcomp]
  simpa only [one_mul] using (componentForm_adjacent_eq_mul_of_spin_mul hspin huv).symm

lemma exterior_anchor_eq_of_component_eq {h k : Lattice → ℤ} {seed : Lattice}
    (hC : (complementComponent h seed).Finite)
    (hD : (complementComponent k seed).Finite)
    (hcomp : complementComponent k seed = complementComponent h seed) :
    (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin k) hD).anchor =
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).anchor := by
  have hfin : hD.toFinset = hC.toFinset := by
    ext z
    simpa only [Set.Finite.mem_toFinset] using Set.ext_iff.mp hcomp z
  change exteriorAnchor (finiteCoordinateBound hD) = exteriorAnchor (finiteCoordinateBound hC)
  unfold finiteCoordinateBound
  rw [hfin]

lemma oneFormPotential_eq_of_adjacent {a b : FaceOneForm}
    (hab : ∀ {u v : Lattice}, Adjacent u v → a u v = b u v) :
    oneFormPotential a = oneFormPotential b := by
  have hh : horizontalFaceForm a = horizontalFaceForm b := by
    funext x
    exact hab (Or.inl rfl)
  have hv : verticalFaceForm a = verticalFaceForm b := by
    funext x
    exact hab (Or.inr (Or.inr (Or.inl rfl)))
  unfold oneFormPotential potential
  rw [hh, hv]

lemma zeroConnected_iff_of_adjacent {a b : FaceOneForm}
    (hab : ∀ {u v : Lattice}, Adjacent u v → a u v = b u v)
    (u v : Lattice) : ZeroConnected a u v ↔ ZeroConnected b u v := by
  have hzero {x y : Lattice} (hxy : Adjacent x y) : a x y = 0 ↔ b x y = 0 := by
    rw [hab hxy]
  constructor
  · intro hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail w z hpw hstep ih =>
        exact ih.tail ⟨hstep.1, (hzero hstep.1).mp hstep.2⟩
  · intro hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail w z hpw hstep ih =>
        exact ih.tail ⟨hstep.1, (hzero hstep.1).mpr hstep.2⟩

/-- The complete local component observation used by the band is finite-height
 determined.  In particular, the chosen exterior anchors also agree. -/
theorem componentData_eq_of_agree_on_box
    {h k : Lattice → ℤ} {seed : Lattice} {R : ℕ}
    (hC : (complementComponent h seed).Finite)
    (hD : (complementComponent k seed).Finite)
    (hagree : ∀ z ∈ boxFaces (R + 1), h z = k z)
    (hbox : ContainedInBox R (complementComponent h seed)) (x : Lattice) :
    complementComponent k seed = complementComponent h seed ∧
    componentPotential k seed hD x = componentPotential h seed hC x ∧
    dualFill k seed hD = dualFill h seed hC ∧
    dualRadius k seed hD = dualRadius h seed hC ∧
    oddSpin k seed = oddSpin h seed := by
  have hcomp := complementComponent_eq_of_agree_on_box hC hagree hbox
  have hedge {u v : Lattice} (huv : Adjacent u v) :=
    componentForm_adjacent_eq_of_component_eq hC hagree hbox hcomp huv
  have hp := oneFormPotential_eq_of_adjacent hedge
  have ha := exterior_anchor_eq_of_component_eq hC hD hcomp
  have hpot : componentPotential k seed hD x = componentPotential h seed hC x := by
    unfold componentPotential
    rw [← hp, ha]
  have hfill : dualFill k seed hD = dualFill h seed hC := by
    ext z
    change (¬ ZeroConnected (componentForm 1 (evenSpin k)
        (complementComponent k seed)) z
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin k) hD).anchor) ↔
      (¬ ZeroConnected (componentForm 1 (evenSpin h)
        (complementComponent h seed)) z
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).anchor)
    rw [(zeroConnected_iff_of_adjacent hedge z _).symm, ha]
  have hplane : planeFill k seed hD = planeFill h seed hC := by
    unfold planeFill
    rw [hfill]
  have hradius : dualRadius k seed hD = dualRadius h seed hC := by
    unfold dualRadius
    rw [hplane]
  have hseedbox : seed ∈ boxFaces R :=
    mem_boxFaces_of_containedInBox hbox (seed_mem_complementComponent h seed)
  have hseedbox' : seed ∈ boxFaces (R + 1) := by
    simp only [boxFaces, Finset.mem_product, Finset.mem_Icc] at hseedbox ⊢
    push_cast
    omega
  have hspin : oddSpin k seed = oddSpin h seed := by
    unfold oddSpin
    rw [hagree seed hseedbox']
  exact ⟨hcomp, hpot, hfill, hradius, hspin⟩

end
end SquareIce

namespace SquareIce.ComponentBandBridge.O3LocalDependence

open SquareIce.Components SquareIce.InfiniteVolume

/-- An active component of radius at most R+1 is wholly within distance R
of the observation face. -/
theorem component_containedInBox_of_active
    {h : Lattice → ℤ} {seed x : Lattice}
    (hseed : OddFace seed) (hC : (complementComponent h seed).Finite)
    (hx : componentPotential h seed hC x ≠ 0)
    {M R : ℕ} (hR : dualRadius h seed hC ≤ (R : ℝ)+1)
    (hx1 : |x.1| ≤ (M:ℤ)) (hx2 : |x.2| ≤ (M:ℤ)) :
    ContainedInBox (M+R) (complementComponent h seed) := by
  intro z hz
  have hd := dist_le_dualRadius_sub_one hC
    (complementComponent_subset_dualFill hseed hC hz)
    (mem_dualFill_of_componentPotential_ne_zero hC hx)
  rw [dist_integerToPlane, lInfinityDist] at hd
  push_cast at hd
  have h1 : |(z.1:ℝ)-(x.1:ℝ)| ≤ (R:ℝ) := by
    rw [abs_sub_comm]
    have hh := (le_max_left |(x.1:ℝ)-(z.1:ℝ)|
      |(x.2:ℝ)-(z.2:ℝ)|).trans hd
    linarith
  have h2 : |(z.2:ℝ)-(x.2:ℝ)| ≤ (R:ℝ) := by
    rw [abs_sub_comm]
    have hh := (le_max_right |(x.1:ℝ)-(z.1:ℝ)|
      |(x.2:ℝ)-(z.2:ℝ)|).trans hd
    linarith
  have h1' : |z.1-x.1| ≤ (R:ℤ) := by exact_mod_cast h1
  have h2' : |z.2-x.2| ≤ (R:ℤ) := by exact_mod_cast h2
  constructor
  · rw [abs_le] at hx1 h1' ⊢
    omega
  · rw [abs_le] at hx2 h2' ⊢
    omega

end SquareIce.ComponentBandBridge.O3LocalDependence
