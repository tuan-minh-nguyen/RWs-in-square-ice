import SquareIce.RaySpinka.Finite.EvenDomainPadding
import SquareIce.RaySpinka.Geometry.MaximalEvenDomain
import SquareIce.RaySpinka.Coupling.SignedExteriorSplice

set_option autoImplicit false
set_option warningAsError true

/-!
# Restriction to a domain with constant boundary height

In Ray–Spinka, Lemma 4.9, we compare heights on two different domains.
When the boundary height on a subdomain is fixed and no interior values
are prescribed, we may exchange its interior with any other admissible
interior. We prove uniformity by counting the extensions.
-/

open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.SelectedZero

open FiniteHeight EvenDomainPadding MaximalEvenDomain SignedExteriorSplice Coupling
open ExactAbsoluteObservation
open scoped Classical

/-- We fix height zero on $S$ and height two on $T$. -/
abbrev Pinned (P S T : Finset Lattice) :=
  {x : Height01 P // (∀ v ∈ S, extendHeight P x v = 0) ∧
    (∀ v ∈ T, extendHeight P x v = 2)}

/-- Probability under the uniform law with both sets of prescribed heights. -/
noncomputable def pinProb (P S T : Finset Lattice) [Fintype (Height01 P)]
    [Nonempty (Pinned P S T)] (A : Set (Height01 P)) : ℝ :=
  probability (PMF.uniformOfFintype (Pinned P S T)) (Subtype.val ⁻¹' A)

def negate {D : Finset Lattice} (he : EvenBoundary D) (x : Height01 D) : Height01 D := by
  refine ⟨fun v => -x.1 v, ?_, ?_⟩
  · intro v w hvw
    dsimp only
    rw [neg_sub_neg, abs_sub_comm]
    exact x.2.1 v w hvw
  · intro v hv
    dsimp only
    rw [← x.2.2 v hv, height_boundary_zero he x v hv, neg_zero]

theorem negate_involutive {D : Finset Lattice} (he : EvenBoundary D) : Function.Involutive (negate he) := by
  intro x
  exact Subtype.ext (funext fun v => neg_neg (x.1 v))

private theorem uniform_of_replacement {X Y : Type} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (f : X → Y) (put : X → Y → X)
    (hget : ∀ x y, f (put x y) = y) (hput : ∀ x y, put (put x y) (f x) = x) :
    (PMF.uniformOfFintype X).map f = PMF.uniformOfFintype Y := by
  let p := (PMF.uniformOfFintype X).map f
  have heq (y z : Y) : p y = p z := by
    let e : {x // f x = y} ≃ {x // f x = z} :=
      ⟨fun x => ⟨put x.1 z, hget _ _⟩, fun x => ⟨put x.1 y, hget _ _⟩,
        fun x => Subtype.ext (by simpa only [x.2] using hput x.1 z),
        fun x => Subtype.ext (by simpa only [x.2] using hput x.1 y)⟩
    unfold p
    rw [uniformObservation_mass, uniformObservation_mass, Fintype.card_congr e]
  apply PMF.ext
  intro y
  rw [PMF.uniformOfFintype_apply]
  apply ENNReal.eq_inv_of_mul_eq_one_left
  have h := p.tsum_coe
  rw [tsum_fintype, Finset.sum_congr rfl (fun z _ => heq z y), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_comm] at h
  exact h

section Restriction

variable {P S T E : Finset Lattice} {L : ℤ}
    [Fintype (Pinned P S T)] [Nonempty (Pinned P S T)]
    [Fintype (Height01 E)] [Nonempty (Height01 E)]

private theorem pinned_additive_restriction (hsub : E ⊆ P) (he : EvenBoundary E)
    (hl : ∀ x : Pinned P S T, ∀ v ∈ bd E, extendHeight P x.1 v = L)
    (hint : ∀ v ∈ E, v ∈ S ∪ T → v ∈ bd E) :
    ∃ f : Pinned P S T → Height01 E,
      (PMF.uniformOfFintype (Pinned P S T)).map f = PMF.uniformOfFintype (Height01 E) ∧
      ∀ x v, v ∈ E → extendHeight P x.1 v = L + extendHeight E (f x) v := by
  have level (x : Pinned P S T) : LevelOnBoundary hsub x.1 L := by
    intro v hv
    have h := hl x v.1 (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    rwa [extendHeight, dif_pos (hsub v.2)] at h
  let f (x : Pinned P S T) :=
    SignedExteriorSplice.normalize hsub he x.1 L (level x) ⟨x.1, fun _ _ => rfl⟩
  let g (x : Pinned P S T) (y : Height01 E) := splice hsub he x.1 L (level x) y
  have fixed (x : Pinned P S T) (y : Height01 E) (v : Lattice) (hv : v ∈ S ∪ T) :
      extendHeight P (g x y).1 v = extendHeight P x.1 v := by
    by_cases hp : v ∈ P
    · rw [extendHeight, dif_pos hp, extendHeight, dif_pos hp]
      apply (g x y).2
      by_cases h : v ∈ E
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hint v h hv)
        exact Or.inr ⟨w.2, hw⟩
      · exact Or.inl h
    · rw [extendHeight, dif_neg hp, extendHeight, dif_neg hp]
  let put (x : Pinned P S T) (y : Height01 E) : Pinned P S T :=
    ⟨(g x y).1, fun v hv => (fixed x y v (Finset.mem_union_left _ hv)).trans (x.2.1 v hv),
      fun v hv => (fixed x y v (Finset.mem_union_right _ hv)).trans (x.2.2 v hv)⟩
  refine ⟨f, uniform_of_replacement f put ?_ ?_, ?_⟩
  · intro x y
    apply Subtype.ext
    funext v
    change spliceValue x.1 y L ⟨v.1, hsub v.2⟩ - L = y.1 v
    rw [spliceValue, dif_pos v.2, add_sub_cancel_right]
  · intro x y
    apply Subtype.ext
    apply Subtype.ext
    funext v
    change spliceValue (g x y).1 (f x) L v = x.1.1 v
    by_cases hv : v.1 ∈ E
    · rw [spliceValue, dif_pos hv]
      exact sub_add_cancel _ _
    · rw [spliceValue, dif_neg hv]
      exact (g x y).2 _ (Or.inl hv)
  · intro x v hv
    rw [extendHeight, dif_pos (hsub hv), extendHeight, dif_pos hv]
    exact (add_sub_cancel _ _).symm

/-- The restriction to an unpinned interior with boundary height zero is uniform. -/
theorem exists_pinned_restriction_zero (hsub : E ⊆ P) (he : EvenBoundary E)
    (hl : ∀ x : Pinned P S T, ∀ v ∈ bd E, extendHeight P x.1 v = 0)
    (hint : ∀ v ∈ E, v ∈ S ∪ T → v ∈ bd E) :
    ∃ f : Pinned P S T → Height01 E,
      (PMF.uniformOfFintype (Pinned P S T)).map f = PMF.uniformOfFintype (Height01 E) ∧
      ∀ x v, v ∈ E → extendHeight P x.1 v = extendHeight E (f x) v := by
  simpa only [zero_add] using pinned_additive_restriction hsub he hl hint

/-- For a uniform pinned height $h$ with boundary value $L$ on $E$,
the reflected height $L-h$ on $E$ is uniform with boundary value zero. -/
theorem exists_pinned_restriction (hsub : E ⊆ P) (he : EvenBoundary E)
    (hl : ∀ x : Pinned P S T, ∀ v ∈ bd E, extendHeight P x.1 v = L)
    (hint : ∀ v ∈ E, v ∈ S ∪ T → v ∈ bd E) :
    ∃ f : Pinned P S T → Height01 E,
      (PMF.uniformOfFintype (Pinned P S T)).map f = PMF.uniformOfFintype (Height01 E) ∧
      ∀ x v, v ∈ E → extendHeight P x.1 v = L - extendHeight E (f x) v := by
  obtain ⟨f, hf, h⟩ := pinned_additive_restriction hsub he hl hint
  let e := (negate_involutive he).toPerm (negate he)
  refine ⟨e ∘ f, ?_, ?_⟩
  · rw [← PMF.map_comp, hf, map_uniform_equiv]
  · intro x v hv
    rw [h x v hv, extendHeight, dif_pos hv, extendHeight, dif_pos hv]
    exact (sub_neg_eq_add L ((f x).1 ⟨v, hv⟩)).symm

end Restriction

variable {E F : Finset Lattice} {z : Lattice}

private theorem adjacent_add (z v w : Lattice) :
    ColoringAdjacent (v + z) (w + z) ↔ ColoringAdjacent v w := by
  have east_add (u : Lattice) : east (u + z) = east u + z :=
    Prod.ext (add_right_comm _ _ _) rfl
  have north_add (u : Lattice) : north (u + z) = north u + z :=
    Prod.ext rfl (add_right_comm _ _ _)
  simp only [ColoringAdjacent, east_add, north_add, add_left_inj]

private theorem even_add (hz : EvenVertex z) (v : Lattice) :
    EvenVertex (v + z) ↔ EvenVertex v := by
  unfold EvenVertex at hz ⊢
  rw [Prod.fst_add, Prod.snd_add, add_add_add_comm, Int.even_add, iff_true_intro hz, iff_true]

theorem boundary_add (hs : ∀ v : Lattice, v + z ∈ F ↔ v ∈ E)
    {v : Lattice} (hv : v ∈ bd E) : v + z ∈ bd F := by
  obtain ⟨h, w, hw, e⟩ := mem_bd_iff.mp hv
  exact mem_bd_iff.mpr ⟨(hs _).mpr h, w + z, mt (hs _).mp hw, (adjacent_add z v w).mpr e⟩

private theorem image_add (z : Lattice) (E : Finset Lattice) (v : Lattice) :
    v + z ∈ E.image (· + z) ↔ v ∈ E := by
  simp

theorem image_sub (z : Lattice) (E : Finset Lattice) (v : Lattice) :
    v + -z ∈ E ↔ v ∈ E.image (· + z) := by
  simpa only [neg_add_cancel_right] using (image_add z E (v + -z)).symm

/-- Translation by an even vertex preserves the parity of the boundary. -/
theorem evenBoundary_translate (he : EvenBoundary E) (hz : EvenVertex z) :
    EvenBoundary (E.image (· + z)) := by
  intro v hv
  have h := boundary_add (image_sub z E) (v := v.1) (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
  have hm := (even_add hz w.1).mpr (he w hw)
  rwa [hwv, neg_add_cancel_right] at hm

private def pullHeight (hz : EvenVertex z) (hs : ∀ v : Lattice, v + z ∈ F ↔ v ∈ E)
    (x : Height01 F) : Height01 E := by
  refine ⟨fun v => x.1 ⟨v.1 + z, (hs _).mpr v.2⟩, ?_, ?_⟩
  · intro v w e
    exact x.2.1 _ _ ((adjacent_add z v.1 w.1).mpr e)
  · intro v hv
    have h := boundary_add hs (v := v.1) (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp h
    have hw' : (⟨v.1 + z, (hs _).mpr v.2⟩ : F) = w := Subtype.ext hwv.symm
    dsimp only
    rw [hw', x.2.2 _ hw, hwv]
    simp only [height01, even_add hz]

/-- We translate finite heights together with their prescribed boundary values. -/
def translateHeight (hz : EvenVertex z) (E : Finset Lattice) :
    Height01 E ≃ Height01 (E.image (· + z)) where
  toFun := pullHeight (z := -z) (by
    unfold EvenVertex at hz ⊢
    rw [Prod.fst_neg, Prod.snd_neg, ← neg_add, even_neg]
    exact hz) (image_sub z E)
  invFun := pullHeight hz (image_add z E)
  left_inv x := by
    apply Subtype.ext
    funext v
    exact congrArg x.1 (Subtype.ext (add_neg_cancel_right v.1 z))
  right_inv x := by
    apply Subtype.ext
    funext v
    exact congrArg x.1 (Subtype.ext (neg_add_cancel_right v.1 z))

theorem extendHeight_translateHeight (hz : EvenVertex z) (x : Height01 E) (v : Lattice) :
    extendHeight (E.image (· + z)) (translateHeight hz E x) (v + z) = extendHeight E x v := by
  by_cases hv : v ∈ E
  · rw [extendHeight, dif_pos ((image_add z E v).mpr hv), extendHeight, dif_pos hv]
    exact congrArg x.1 (Subtype.ext (add_neg_cancel_right v z))
  · rw [extendHeight, dif_neg (mt (image_add z E v).mp hv), extendHeight, dif_neg hv]
    simp only [height01, even_add hz]

end SquareIce.RaySpinka.SelectedZero
