import SquareIce.Components.ActualBandReflection

/-!
# Oriented transposition of actual marked square-ice bands

The checkerboard faces and component seeds are transposed literally.  Since
`normalizedHeight (transposeEnvironment ω) x = -normalizedHeight ω (swapPoint x)`,
the component form and finite primitive are preserved, the opposite spin is
negated, and the signed same-scale band is negated.  This is the exact oriented
stream used by weighted-cell transposition.  No equality in law of two marked
representatives is assumed.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.CelisoTranspose

open InfiniteVolume ComponentBandBridge ComponentTranslation Components EnvironmentCompact TorusLimit

@[simp] lemma swapPoint_involutive (x : Lattice) : swapPoint (swapPoint x) = x := by
  cases x; rfl

@[simp] lemma transposeEnvironment_involutive (ω : Environment) :
    transposeEnvironment (transposeEnvironment ω) = ω :=
  transposeEnvironment_transposeEnvironment ω

def transposePointEquiv : Lattice ≃ Lattice where
  toFun := swapPoint
  invFun := swapPoint
  left_inv := swapPoint_involutive
  right_inv := swapPoint_involutive

lemma evenFace_swapPoint (x : Lattice) : EvenFace (swapPoint x) ↔ EvenFace x := by
  simp only [EvenFace, Int.even_iff, swapPoint]
  omega

lemma oddFace_swapPoint (x : Lattice) : OddFace (swapPoint x) ↔ OddFace x := by
  simp only [OddFace, Int.odd_iff, swapPoint]
  omega

lemma adjacent_swapPoint_map {u v : Lattice} (h : Adjacent u v) :
    Adjacent (swapPoint u) (swapPoint v) := by
  rcases h with h | h | h | h
  · subst v
    exact Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> rfl)))
  · subst u
    exact Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> rfl)))
  · subst v
    exact Or.inl (by apply Prod.ext <;> rfl)
  · subst u
    exact Or.inr (Or.inl (by apply Prod.ext <;> rfl))

lemma adjacent_swapPoint (u v : Lattice) :
    Adjacent u v ↔ Adjacent (swapPoint u) (swapPoint v) := by
  constructor
  · exact adjacent_swapPoint_map
  · intro h
    have h' := adjacent_swapPoint_map (u := swapPoint u) (v := swapPoint v) h
    simpa only [swapPoint_involutive] using h'

lemma diagonalAdjacent_swapPoint_map {u v : Lattice} (h : DiagonalAdjacent u v) :
    DiagonalAdjacent (swapPoint u) (swapPoint v) := by
  rcases h with h | h | h | h
  · subst v
    exact Or.inl (by apply Prod.ext <;> simp [swapPoint] <;> abel)
  · subst v
    exact Or.inr (Or.inl (by apply Prod.ext <;> simp [swapPoint] <;> abel))
  · subst v
    exact Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> simp [swapPoint] <;> abel)))
  · subst v
    exact Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [swapPoint] <;> abel)))

lemma diagonalAdjacent_swapPoint (u v : Lattice) :
    DiagonalAdjacent u v ↔ DiagonalAdjacent (swapPoint u) (swapPoint v) := by
  constructor
  · exact diagonalAdjacent_swapPoint_map
  · intro h
    have h' := diagonalAdjacent_swapPoint_map (u := swapPoint u) (v := swapPoint v) h
    simpa only [swapPoint_involutive] using h'

lemma evenSpin_transposeEnvironment (ω : Environment) {x : Lattice}
    (hx : EvenFace x) :
    evenSpin (normalizedHeight (transposeEnvironment ω)) x =
      evenSpin (normalizedHeight ω) (swapPoint x) := by
  simp only [evenSpin, CelisoSymmetry.normalizedHeight_transpose]
  apply CelisoSymmetry.evenSpin_neg_of_even
  exact even_height (normalizedHeight_zero ω) (normalizedHeight_oneLipschitz ω)
    ((evenFace_swapPoint x).mpr hx)

lemma oddSpin_transposeEnvironment (ω : Environment) {x : Lattice}
    (hx : OddFace x) :
    oddSpin (normalizedHeight (transposeEnvironment ω)) x =
      -oddSpin (normalizedHeight ω) (swapPoint x) := by
  simp only [oddSpin, CelisoSymmetry.normalizedHeight_transpose]
  apply CelisoSymmetry.oddSpin_neg_of_odd
  exact odd_height (normalizedHeight_zero ω) (normalizedHeight_oneLipschitz ω)
    ((oddFace_swapPoint x).mpr hx)

lemma oddOpenStep_transposeEnvironment_iff (ω : Environment) (v w : Lattice) :
    OddOpenStep (normalizedHeight (transposeEnvironment ω)) v w ↔
      OddOpenStep (normalizedHeight ω) (swapPoint v) (swapPoint w) := by
  constructor
  · rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
    refine ⟨(diagonalAdjacent_swapPoint v w).mp hd, (oddFace_swapPoint v).mpr hv,
      swapPoint u, swapPoint z, (evenFace_swapPoint u).mpr hu,
      (evenFace_swapPoint z).mpr hz, (adjacent_swapPoint u v).mp huv,
      (adjacent_swapPoint u w).mp huw, (adjacent_swapPoint z v).mp hzv,
      (adjacent_swapPoint z w).mp hzw, ?_⟩
    rw [evenSpin_transposeEnvironment ω hu, evenSpin_transposeEnvironment ω hz] at hs
    exact hs
  · rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
    have hd' : DiagonalAdjacent v w := (diagonalAdjacent_swapPoint v w).mpr hd
    have hv' : OddFace v := (oddFace_swapPoint v).mp hv
    refine ⟨hd', hv', swapPoint u, swapPoint z,
      (evenFace_swapPoint u).mpr hu, (evenFace_swapPoint z).mpr hz, ?_, ?_, ?_, ?_, ?_⟩
    · have := (adjacent_swapPoint u (swapPoint v)).mp huv
      simpa only [swapPoint_involutive] using this
    · have := (adjacent_swapPoint u (swapPoint w)).mp huw
      simpa only [swapPoint_involutive] using this
    · have := (adjacent_swapPoint z (swapPoint v)).mp hzv
      simpa only [swapPoint_involutive] using this
    · have := (adjacent_swapPoint z (swapPoint w)).mp hzw
      simpa only [swapPoint_involutive] using this
    · have huS : EvenFace (swapPoint u) := (evenFace_swapPoint u).mpr hu
      have hzS : EvenFace (swapPoint z) := (evenFace_swapPoint z).mpr hz
      rw [evenSpin_transposeEnvironment ω huS, evenSpin_transposeEnvironment ω hzS,
        swapPoint_involutive, swapPoint_involutive]
      exact hs

lemma transpose_eqvGen (ω : Environment) {v w : Lattice}
    (hvw : Relation.EqvGen (OddOpenStep (normalizedHeight (transposeEnvironment ω))) v w) :
    Relation.EqvGen (OddOpenStep (normalizedHeight ω))
      (swapPoint v) (swapPoint w) := by
  induction hvw with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ ((oddOpenStep_transposeEnvironment_iff ω x y).mp hxy)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y q _ _ ihxy iyq => exact Relation.EqvGen.trans _ _ _ ihxy iyq

lemma untranspose_eqvGen (ω : Environment) {v w : Lattice}
    (hvw : Relation.EqvGen (OddOpenStep (normalizedHeight ω)) v w) :
    Relation.EqvGen (OddOpenStep (normalizedHeight (transposeEnvironment ω)))
      (swapPoint v) (swapPoint w) := by
  induction hvw with
  | rel x y hxy =>
      have hs := (oddOpenStep_transposeEnvironment_iff ω (swapPoint x) (swapPoint y)).mpr
        (by simpa only [swapPoint_involutive] using hxy)
      exact Relation.EqvGen.rel _ _ hs
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y q _ _ ihxy iyq => exact Relation.EqvGen.trans _ _ _ ihxy iyq

lemma mem_complementComponent_transposeEnvironment (ω : Environment) (seed z : Lattice) :
    z ∈ complementComponent (normalizedHeight (transposeEnvironment ω)) (swapPoint seed) ↔
      swapPoint z ∈ complementComponent (normalizedHeight ω) seed := by
  constructor
  · intro hz
    change Relation.EqvGen (OddOpenStep (normalizedHeight (transposeEnvironment ω)))
      (swapPoint seed) z at hz
    change Relation.EqvGen (OddOpenStep (normalizedHeight ω)) seed (swapPoint z)
    have h := transpose_eqvGen ω hz
    simpa only [swapPoint_involutive] using h
  · intro hz
    change Relation.EqvGen (OddOpenStep (normalizedHeight ω)) seed (swapPoint z) at hz
    change Relation.EqvGen (OddOpenStep (normalizedHeight (transposeEnvironment ω)))
      (swapPoint seed) z
    have h := untranspose_eqvGen ω hz
    simpa only [swapPoint_involutive] using h

lemma complementComponent_transposeEnvironment (ω : Environment) (seed : Lattice) :
    complementComponent (normalizedHeight (transposeEnvironment ω)) (swapPoint seed) =
      swapPoint '' complementComponent (normalizedHeight ω) seed := by
  ext z
  constructor
  · intro hz
    exact ⟨swapPoint z, (mem_complementComponent_transposeEnvironment ω seed z).mp hz,
      swapPoint_involutive z⟩
  · rintro ⟨w, hw, rfl⟩
    apply (mem_complementComponent_transposeEnvironment ω seed _).mpr
    simpa only [swapPoint_involutive] using hw

lemma finite_complementComponent_transposeEnvironment (ω : Environment) (seed : Lattice) :
    (complementComponent (normalizedHeight (transposeEnvironment ω)) (swapPoint seed)).Finite ↔
      (complementComponent (normalizedHeight ω) seed).Finite := by
  rw [complementComponent_transposeEnvironment]
  constructor
  · intro hfin
    have h := hfin.image swapPoint
    simpa only [Set.image_image, Function.comp_def, swapPoint_involutive,
      Set.image_id'] using h
  · intro hfin
    exact hfin.image swapPoint

lemma componentForm_transposeEnvironment (ω : Environment) (seed u v : Lattice) :
    componentForm 1 (evenSpin (normalizedHeight (transposeEnvironment ω)))
        (complementComponent (normalizedHeight (transposeEnvironment ω)) (swapPoint seed)) u v =
      componentForm 1 (evenSpin (normalizedHeight ω))
        (complementComponent (normalizedHeight ω) seed) (swapPoint u) (swapPoint v) := by
  have hm (z : Lattice) :
      z ∈ complementComponent (normalizedHeight (transposeEnvironment ω)) (swapPoint seed) ↔
        swapPoint z ∈ complementComponent (normalizedHeight ω) seed :=
    mem_complementComponent_transposeEnvironment ω seed z
  unfold componentForm
  rw [hm u, hm v]
  by_cases hu : EvenFace u
  · have huR : EvenFace (u.2, u.1) := by
      simpa only [swapPoint] using (evenFace_swapPoint u).mpr hu
    simp [hu, huR, evenSpin_transposeEnvironment ω hu]
  · have huR : ¬ EvenFace (u.2, u.1) := fun h => hu ((evenFace_swapPoint u).mp h)
    by_cases hv : EvenFace v
    · have hvR : EvenFace (v.2, v.1) := by
        simpa only [swapPoint] using (evenFace_swapPoint v).mpr hv
      simp [hu, huR, hv, hvR, evenSpin_transposeEnvironment ω hv]
    · have hvR : ¬ EvenFace (v.2, v.1) := fun h => hv ((evenFace_swapPoint v).mp h)
      simp [hu, huR, hv, hvR]

lemma componentPotential_transposeEnvironment (ω : Environment) (seed x : Lattice)
    (hCr : (complementComponent (normalizedHeight (transposeEnvironment ω))
      (swapPoint seed)).Finite)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) :
    componentPotential (normalizedHeight (transposeEnvironment ω)) (swapPoint seed) hCr x =
      componentPotential (normalizedHeight ω) seed hC (swapPoint x) := by
  have hgrad : HasGradient (fun y => componentPotential (normalizedHeight ω) seed hC
      (swapPoint y))
      (componentForm 1 (evenSpin (normalizedHeight (transposeEnvironment ω)))
        (complementComponent (normalizedHeight (transposeEnvironment ω)) (swapPoint seed))) := by
    intro u v huv
    rw [componentForm_transposeEnvironment]
    exact componentPotential_gradient (normalizedHeight ω) seed hC
      ((adjacent_swapPoint u v).mp huv)
  have hfin : (Function.support (fun y =>
      componentPotential (normalizedHeight ω) seed hC (swapPoint y))).Finite := by
    have h := (componentPotential_finite (normalizedHeight ω) seed hC).image swapPoint
    apply h.subset
    intro z hz
    exact ⟨swapPoint z, hz, swapPoint_involutive z⟩
  have heq := finiteSupported_primitive_unique
    (componentPotential_gradient (normalizedHeight (transposeEnvironment ω))
      (swapPoint seed) hCr) hgrad
    (componentPotential_finite (normalizedHeight (transposeEnvironment ω)) (swapPoint seed) hCr)
    hfin
  exact congrFun heq x

lemma zeroStep_transposeEnvironment_iff (ω : Environment) (seed u v : Lattice) :
    ZeroStep (componentForm 1 (evenSpin (normalizedHeight (transposeEnvironment ω)))
        (complementComponent (normalizedHeight (transposeEnvironment ω)) (swapPoint seed))) u v ↔
      ZeroStep (componentForm 1 (evenSpin (normalizedHeight ω))
        (complementComponent (normalizedHeight ω) seed)) (swapPoint u) (swapPoint v) := by
  constructor
  · rintro ⟨huv, hz⟩
    exact ⟨(adjacent_swapPoint u v).mp huv, by
      rw [← componentForm_transposeEnvironment]
      exact hz⟩
  · rintro ⟨huv, hz⟩
    exact ⟨(adjacent_swapPoint u v).mpr huv, by
      rw [componentForm_transposeEnvironment]
      exact hz⟩

lemma zeroConnected_transposeEnvironment_map (ω : Environment) {seed u v : Lattice}
    (hpath : ZeroConnected (componentForm 1
      (evenSpin (normalizedHeight (transposeEnvironment ω)))
      (complementComponent (normalizedHeight (transposeEnvironment ω)) (swapPoint seed))) u v) :
    ZeroConnected (componentForm 1 (evenSpin (normalizedHeight ω))
      (complementComponent (normalizedHeight ω) seed)) (swapPoint u) (swapPoint v) := by
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @tail w q hwq hstep ih =>
      exact ih.tail ((zeroStep_transposeEnvironment_iff ω seed _ _).mp hstep)

lemma zeroConnected_untransposeEnvironment_map (ω : Environment) {seed u v : Lattice}
    (hpath : ZeroConnected (componentForm 1 (evenSpin (normalizedHeight ω))
      (complementComponent (normalizedHeight ω) seed)) u v) :
    ZeroConnected (componentForm 1
      (evenSpin (normalizedHeight (transposeEnvironment ω)))
      (complementComponent (normalizedHeight (transposeEnvironment ω)) (swapPoint seed)))
      (swapPoint u) (swapPoint v) := by
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @tail w q hwq hstep ih =>
      apply ih.tail
      apply (zeroStep_transposeEnvironment_iff ω seed (swapPoint w) (swapPoint q)).mpr
      simpa only [swapPoint_involutive] using hstep

/-- A finite exterior certificate transported through the oriented transposition.
Its anchor need not be the canonical north-east anchor. -/
noncomputable def transposedExteriorGeometry (ω : Environment) (seed : Lattice)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) :
    ExteriorGeometry (componentForm 1
      (evenSpin (normalizedHeight (transposeEnvironment ω)))
      (complementComponent (normalizedHeight (transposeEnvironment ω)) (swapPoint seed))) where
  excluded := (exteriorGeometryOfFinite (s := 1)
    (sigma := evenSpin (normalizedHeight ω)) hC).excluded.map transposePointEquiv.toEmbedding
  anchor := swapPoint (exteriorGeometryOfFinite (s := 1)
    (sigma := evenSpin (normalizedHeight ω)) hC).anchor
  path y hy := by
    have hx : swapPoint y ∉ (exteriorGeometryOfFinite (s := 1)
        (sigma := evenSpin (normalizedHeight ω)) hC).excluded := by
      intro hc
      apply hy
      rw [Finset.mem_map]
      exact ⟨swapPoint y, hc, by simp [transposePointEquiv]⟩
    have hp := (exteriorGeometryOfFinite (s := 1)
      (sigma := evenSpin (normalizedHeight ω)) hC).path (swapPoint y) hx
    have hp' := zeroConnected_untransposeEnvironment_map ω hp
    simpa only [swapPoint_involutive] using hp'

/-- The exact dual fill, including its non-anchor normalization, is preserved. -/
lemma dualFill_transposeEnvironment (ω : Environment) (seed z : Lattice)
    (hCr : (complementComponent (normalizedHeight (transposeEnvironment ω))
      (swapPoint seed)).Finite)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) :
    z ∈ dualFill (normalizedHeight (transposeEnvironment ω)) (swapPoint seed) hCr ↔
      swapPoint z ∈ dualFill (normalizedHeight ω) seed hC := by
  let Gr := transposedExteriorGeometry ω seed hC
  let G := exteriorGeometryOfFinite (s := 1) (sigma := evenSpin (normalizedHeight ω)) hC
  let H := exteriorGeometryOfFinite (s := 1)
    (sigma := evenSpin (normalizedHeight (transposeEnvironment ω))) hCr
  have hskew : EdgeSkew (componentForm 1
      (evenSpin (normalizedHeight (transposeEnvironment ω)))
      (complementComponent (normalizedHeight (transposeEnvironment ω)) (swapPoint seed))) :=
    componentForm_skew _ _ _
  have ha : ZeroConnected (componentForm 1
      (evenSpin (normalizedHeight (transposeEnvironment ω)))
      (complementComponent (normalizedHeight (transposeEnvironment ω)) (swapPoint seed)))
      H.anchor Gr.anchor := zeroConnected_exterior_anchors hskew H Gr
  change (¬ ZeroConnected (componentForm 1
      (evenSpin (normalizedHeight (transposeEnvironment ω)))
      (complementComponent (normalizedHeight (transposeEnvironment ω)) (swapPoint seed)))
      z H.anchor) ↔
    (¬ ZeroConnected (componentForm 1 (evenSpin (normalizedHeight ω))
      (complementComponent (normalizedHeight ω) seed)) (swapPoint z) G.anchor)
  constructor
  · intro hz hp
    apply hz
    have hp' := zeroConnected_untransposeEnvironment_map ω hp
    simpa only [ZeroConnected, swapPoint_involutive] using hp'.trans (zeroConnected_symm hskew ha)
  · intro hz hp
    apply hz
    have hp' := hp.trans ha
    have hp'' := zeroConnected_transposeEnvironment_map ω hp'
    simpa only [Gr, G, transposedExteriorGeometry, swapPoint_involutive] using hp''

/-- Transposition as an isometry of the product metric space. -/
def transposePlane (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.1)

lemma isometry_transposePlane : Isometry transposePlane := by
  apply Isometry.of_dist_eq
  intro p q
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  simp [transposePlane, Prod.dist_eq, Real.dist_eq, max_comm]

lemma transposePlane_integerToPlane (z : Lattice) :
    transposePlane (integerToPlane z) = integerToPlane (swapPoint z) := by
  apply Prod.ext <;> simp [transposePlane, integerToPlane, swapPoint]

lemma planeFill_transposeEnvironment (ω : Environment) (seed : Lattice)
    (hCr : (complementComponent (normalizedHeight (transposeEnvironment ω))
      (swapPoint seed)).Finite)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) :
    planeFill (normalizedHeight (transposeEnvironment ω)) (swapPoint seed) hCr =
      transposePlane '' planeFill (normalizedHeight ω) seed hC := by
  have hd : dualFill (normalizedHeight (transposeEnvironment ω)) (swapPoint seed) hCr =
      swapPoint '' dualFill (normalizedHeight ω) seed hC := by
    ext z
    constructor
    · intro hz
      exact ⟨swapPoint z, (dualFill_transposeEnvironment ω seed z hCr hC).mp hz,
        swapPoint_involutive z⟩
    · rintro ⟨w, hw, rfl⟩
      apply (dualFill_transposeEnvironment ω seed _ hCr hC).mpr
      simpa only [swapPoint_involutive] using hw
  simp only [planeFill, hd, Set.image_image]
  congr 1

/-- The literal `1 + diam` component radius is unchanged by transposition. -/
lemma dualRadius_transposeEnvironment (ω : Environment) (seed : Lattice)
    (hCr : (complementComponent (normalizedHeight (transposeEnvironment ω))
      (swapPoint seed)).Finite)
    (hC : (complementComponent (normalizedHeight ω) seed).Finite) :
    dualRadius (normalizedHeight (transposeEnvironment ω)) (swapPoint seed) hCr =
      dualRadius (normalizedHeight ω) seed hC := by
  unfold dualRadius
  rw [planeFill_transposeEnvironment, isometry_transposePlane.diam_image]

lemma dualRadius_transposeEnvironment_twice (ω : Environment) (seed : Lattice)
    (hCr : (complementComponent (normalizedHeight ω) (swapPoint seed)).Finite)
    (hC : (complementComponent (normalizedHeight (transposeEnvironment ω)) seed).Finite) :
    dualRadius (normalizedHeight ω) (swapPoint seed) hCr =
      dualRadius (normalizedHeight (transposeEnvironment ω)) seed hC := by
  have hCr' : (complementComponent (normalizedHeight
      (transposeEnvironment (transposeEnvironment ω))) (swapPoint seed)).Finite := by
    simpa only [transposeEnvironment_involutive] using hCr
  have h := dualRadius_transposeEnvironment (transposeEnvironment ω) seed hCr' hC
  simpa only [transposeEnvironment_involutive] using h

/-- Rewriting the primitive in an arbitrary environment uses the transposition
involution twice, once for the height and once for the seed. -/
lemma componentPotential_transposeEnvironment_twice (ω : Environment) (seed x : Lattice)
    (hCr : (complementComponent (normalizedHeight ω) (swapPoint seed)).Finite)
    (hC : (complementComponent (normalizedHeight (transposeEnvironment ω)) seed).Finite) :
    componentPotential (normalizedHeight ω) (swapPoint seed) hCr x =
      componentPotential (normalizedHeight (transposeEnvironment ω)) seed hC (swapPoint x) := by
  have hCr' : (complementComponent (normalizedHeight
      (transposeEnvironment (transposeEnvironment ω))) (swapPoint seed)).Finite := by
    simpa only [transposeEnvironment_involutive] using hCr
  have h := componentPotential_transposeEnvironment (transposeEnvironment ω) seed x hCr' hC
  simpa only [transposeEnvironment_involutive] using h

lemma oddSpin_transposeEnvironment_twice (ω : Environment) {seed : Lattice}
    (hs : OddFace seed) :
    oddSpin (normalizedHeight ω) (swapPoint seed) =
      -oddSpin (normalizedHeight (transposeEnvironment ω)) seed := by
  have h := oddSpin_transposeEnvironment (transposeEnvironment ω)
    (x := swapPoint seed) ((oddFace_swapPoint seed).mpr hs)
  simpa only [transposeEnvironment_involutive, swapPoint_involutive] using h

/-! ## The actual signed same-scale band and its expectation -/

namespace ComponentBandBridge.ActualBandData

variable {ι : Type*} (B : ActualBandData ι)

/-- Transpose the marked seeds, scale and finite-component witnesses of an actual
band.  No finite orbit or realizability assumption is added. -/
def transpose : ActualBandData ι where
  seed i := swapPoint (B.seed i)
  oddSeed i := (oddFace_swapPoint _).mpr (B.oddSeed i)
  seed_injective := by
    intro i j hij
    exact B.seed_injective (transposePointEquiv.injective hij)
  finiteComponent ω i := by
    have h := (finite_complementComponent_transposeEnvironment (transposeEnvironment ω)
      (B.seed i)).mpr (B.finiteComponent (transposeEnvironment ω) i)
    simpa only [transposeEnvironment_involutive] using h
  scale := B.scale

@[simp] lemma transpose_scale : (transpose B).scale = B.scale := rfl

/-- The actual active fibre at a transposed face is the original fibre. -/
lemma components_transpose (x : Lattice) (ω : Environment) :
    (transpose B).components x ω = B.components (swapPoint x) (transposeEnvironment ω) := by
  ext i
  rw [B.mem_components, (transpose B).mem_components]
  simp only [transpose]
  rw [componentPotential_transposeEnvironment_twice, dualRadius_transposeEnvironment_twice]

/-- Pointwise covariance of the literal signed same-scale band. -/
theorem value_transpose (x : Lattice) (ω : Environment) :
    (transpose B).value x ω = -B.value (swapPoint x) (transposeEnvironment ω) := by
  rw [(transpose B).value_eq_sum, B.value_eq_sum, ← Finset.sum_neg_distrib,
    components_transpose]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [transpose]
  rw [oddSpin_transposeEnvironment_twice ω (B.oddSeed i),
    componentPotential_transposeEnvironment_twice]
  push_cast
  ring
  all_goals exact B.finiteComponent _ _

end ComponentBandBridge.ActualBandData
end SquareIce.CelisoTranspose
