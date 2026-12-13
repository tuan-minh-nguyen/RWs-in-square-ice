import SquareIce.Components.Signs.SpinSigns

open Classical
namespace SquareIce

/-- An integer-valued one-form on oriented nearest-neighbour face edges. -/
abbrev FaceOneForm := (ℤ × ℤ) → (ℤ × ℤ) → ℤ

/-- A potential with the prescribed oriented-edge derivative. -/
def HasGradient (χ : ℤ × ℤ → ℤ) (a : FaceOneForm) : Prop :=
  ∀ {u v : ℤ × ℤ}, Adjacent u v → χ v - χ u = a u v

/-- Skew-symmetry on the edges of the face graph. -/
def EdgeSkew (a : FaceOneForm) : Prop :=
  ∀ {u v : ℤ × ℤ}, Adjacent u v → a v u = -a u v

/-- The component one-form in `eq:def.component.one.form`. -/
noncomputable def componentForm (s : ℤ) (sigma : ℤ × ℤ → ℤ)
    (C : Set (ℤ × ℤ)) : FaceOneForm := fun u v =>
  if EvenFace u then s * sigma u * (if v ∈ C then (1 : ℤ) else 0)
  else if EvenFace v then -(s * sigma v * (if u ∈ C then (1 : ℤ) else 0))
  else 0

@[simp] lemma componentForm_even (s : ℤ) (sigma : ℤ × ℤ → ℤ)
    (C : Set (ℤ × ℤ)) {u v : ℤ × ℤ} (hu : EvenFace u) :
    componentForm s sigma C u v = s * sigma u * (if v ∈ C then (1 : ℤ) else 0) := by
  simp [componentForm, hu]

lemma componentForm_even_mem (s : ℤ) (sigma : ℤ × ℤ → ℤ)
    {C : Set (ℤ × ℤ)} {u v : ℤ × ℤ} (hu : EvenFace u) (hv : v ∈ C) :
    componentForm s sigma C u v = s * sigma u := by
  simp [componentForm, hu, hv]

lemma componentForm_even_not_mem (s : ℤ) (sigma : ℤ × ℤ → ℤ)
    {C : Set (ℤ × ℤ)} {u v : ℤ × ℤ} (hu : EvenFace u) (hv : v ∉ C) :
    componentForm s sigma C u v = 0 := by
  simp [componentForm, hu, hv]

lemma adjacent_symm {u v : ℤ × ℤ} (huv : Adjacent u v) : Adjacent v u := by
  rcases huv with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

lemma componentForm_skew (s : ℤ) (sigma : ℤ × ℤ → ℤ)
    (C : Set (ℤ × ℤ)) : EdgeSkew (componentForm s sigma C) := by
  intro u v huv
  rcases evenFace_or_oddFace u with hu | hu
  · have hv := not_evenFace_of_oddFace (oddFace_of_even_adjacent huv hu)
    simp [componentForm, hu, hv]
  · have hv := evenFace_of_odd_adjacent (adjacent_symm huv) hu
    have hu' := not_evenFace_of_oddFace hu
    simp [componentForm, hu', hv]

/-- Two height configurations giving the exact component flip in the proof of
`prop:comp.rep`. The equation is between gradients, not an assumed primitive. -/
structure FlipRealization (a : FaceOneForm) where
  plus : ℤ × ℤ → ℤ
  minus : ℤ × ℤ → ℤ
  gradient_eq : ∀ {u v : ℤ × ℤ}, Adjacent u v →
    (plus v - minus v) - (plus u - minus u) = 2 * a u v

/-- Horizontal part of a face one-form. -/
def horizontalFaceForm (a : FaceOneForm) (x : ℤ × ℤ) : ℤ := a x (x + (1, 0))

/-- Vertical part of a face one-form. -/
def verticalFaceForm (a : FaceOneForm) (x : ℤ × ℤ) : ℤ := a x (x + (0, 1))

lemma closed_of_flip {a : FaceOneForm} (F : FlipRealization a) :
    Closed (horizontalFaceForm a) (verticalFaceForm a) := by
  intro x
  have h1 := F.gradient_eq (u := x) (v := x + (1, 0)) (Or.inl rfl)
  have h2 := F.gradient_eq (u := x) (v := x + (0, 1))
    (Or.inr (Or.inr (Or.inl rfl)))
  have h3 := F.gradient_eq (u := x + (1, 0)) (v := x + (1, 0) + (0, 1))
    (Or.inr (Or.inr (Or.inl rfl)))
  have h4 := F.gradient_eq (u := x + (0, 1)) (v := x + (0, 1) + (1, 0))
    (Or.inl rfl)
  have hp : x + (0, 1) + (1, 0) = x + (1, 0) + (0, 1) := by abel
  rw [hp] at h4
  simp only [horizontalFaceForm, verticalFaceForm]
  rw [hp]
  linarith

/-- The canonical zero-at-the-origin primitive of a closed face one-form. -/
def oneFormPotential (a : FaceOneForm) : ℤ × ℤ → ℤ :=
  potential (horizontalFaceForm a) (verticalFaceForm a)

@[simp] lemma oneFormPotential_zero (a : FaceOneForm) : oneFormPotential a 0 = 0 := by
  exact potential_zero _ _

lemma oneFormPotential_e1 (a : FaceOneForm) (x : ℤ × ℤ) :
    oneFormPotential a (x + (1, 0)) - oneFormPotential a x = a x (x + (1, 0)) := by
  exact potential_e1 _ _ x

lemma oneFormPotential_e2 {a : FaceOneForm}
    (ha : Closed (horizontalFaceForm a) (verticalFaceForm a)) (x : ℤ × ℤ) :
    oneFormPotential a (x + (0, 1)) - oneFormPotential a x = a x (x + (0, 1)) := by
  exact potential_e2 _ _ ha x

lemma oneFormPotential_gradient {a : FaceOneForm}
    (ha : Closed (horizontalFaceForm a) (verticalFaceForm a))
    (hskew : EdgeSkew a) : HasGradient (oneFormPotential a) a := by
  intro u v huv
  rcases huv with h | h | h | h
  · subst v
    exact oneFormPotential_e1 a u
  · subst u
    have h := oneFormPotential_e1 a v
    have hs := hskew (u := v) (v := v + (1, 0)) (Or.inl rfl)
    rw [hs]
    linarith
  · subst v
    exact oneFormPotential_e2 ha u
  · subst u
    have h := oneFormPotential_e2 ha v
    have hs := hskew (u := v) (v := v + (0, 1))
      (Or.inr (Or.inr (Or.inl rfl)))
    rw [hs]
    linarith

/-- Every primitive is the canonical primitive plus its value at the origin. -/
lemma eq_oneFormPotential_add_origin {a : FaceOneForm} {χ : ℤ × ℤ → ℤ}
    (hχ : HasGradient χ a) (x : ℤ × ℤ) :
    χ x = oneFormPotential a x + χ 0 := by
  have hnorm : (fun x => χ x - χ 0) =
      potential (horizontalFaceForm a) (verticalFaceForm a) := by
    apply potential_unique (by simp)
    · intro y
      simpa [horizontalFaceForm] using hχ (u := y) (v := y + (1, 0)) (Or.inl rfl)
    · intro y
      simpa [verticalFaceForm] using hχ (u := y) (v := y + (0, 1))
        (Or.inr (Or.inr (Or.inl rfl)))
  have h := congrFun hnorm x
  exact sub_eq_iff_eq_add.mp h

/-- Two finitely supported primitives of the same full-plane one-form agree. -/
theorem finiteSupported_primitive_unique {a : FaceOneForm} {χ η : ℤ × ℤ → ℤ}
    (hχ : HasGradient χ a) (hη : HasGradient η a)
    (hχfin : (Function.support χ).Finite)
    (hηfin : (Function.support η).Finite) : χ = η := by
  have hex : ∃ z : ℤ × ℤ, z ∉ Function.support χ ∪ Function.support η := by
    by_contra hn
    push Not at hn
    have hu : Function.support χ ∪ Function.support η = Set.univ :=
      Set.eq_univ_of_forall hn
    have hi : (Set.univ : Set (ℤ × ℤ)).Infinite := Set.infinite_univ
    rw [← hu] at hi
    exact hi (hχfin.union hηfin)
  obtain ⟨z, hz⟩ := hex
  have hzχ : χ z = 0 := by
    by_contra hn
    exact hz (Or.inl hn)
  have hzη : η z = 0 := by
    by_contra hn
    exact hz (Or.inr hn)
  have hc : χ 0 = η 0 := by
    rw [eq_oneFormPotential_add_origin hχ z,
      eq_oneFormPotential_add_origin hη z] at *
    linarith
  funext x
  rw [eq_oneFormPotential_add_origin hχ x,
    eq_oneFormPotential_add_origin hη x, hc]

/-- Edges left after deleting those on which `a` is nonzero. -/
def ZeroStep (a : FaceOneForm) (u v : ℤ × ℤ) : Prop := Adjacent u v ∧ a u v = 0

/-- Reflexive-transitive paths in the graph with active edges deleted. -/
def ZeroConnected (a : FaceOneForm) (u v : ℤ × ℤ) : Prop :=
  Relation.ReflTransGen (ZeroStep a) u v

lemma eq_of_zeroConnected {a : FaceOneForm} {χ : ℤ × ℤ → ℤ}
    (hχ : HasGradient χ a) {u v : ℤ × ℤ} (huv : ZeroConnected a u v) :
    χ u = χ v := by
  induction huv with
  | refl => rfl
  | @tail w z hzw huv ih =>
      have h := hχ huv.1
      rw [huv.2] at h
      calc
        χ u = χ w := ih
        _ = χ z := by linarith

/-- Explicit finite exterior geometry. Every face outside `excluded` is joined
to `anchor` by a path on which the one-form vanishes. -/
structure ExteriorGeometry (a : FaceOneForm) where
  excluded : Finset (ℤ × ℤ)
  anchor : ℤ × ℤ
  path : ∀ z, z ∉ excluded → ZeroConnected a z anchor

/-- Existence of a finitely supported primitive from closedness and exterior
paths. This is the finite-support part of `prop:comp.rep`. -/
theorem exists_finitelySupported_primitive {a : FaceOneForm}
    (ha : Closed (horizontalFaceForm a) (verticalFaceForm a))
    (hskew : EdgeSkew a) (G : ExteriorGeometry a) :
    ∃ χ : ℤ × ℤ → ℤ,
      HasGradient χ a ∧ (Function.support χ).Finite ∧
      χ G.anchor = 0 ∧ Function.support χ ⊆ (G.excluded : Set (ℤ × ℤ)) := by
  let χ : ℤ × ℤ → ℤ := fun z => oneFormPotential a z - oneFormPotential a G.anchor
  have hgrad : HasGradient χ a := by
    intro u v huv
    have h := oneFormPotential_gradient ha hskew huv
    dsimp only [χ]
    linarith
  have hzero : χ G.anchor = 0 := by simp [χ]
  have hsub : Function.support χ ⊆ (G.excluded : Set (ℤ × ℤ)) := by
    intro z hz
    by_contra hzn
    have hp := eq_of_zeroConnected hgrad (G.path z hzn)
    rw [hzero] at hp
    exact hz hp
  exact ⟨χ, hgrad, G.excluded.finite_toSet.subset hsub, hzero, hsub⟩

/-- The precise flip law for the actual spin construction. -/
def flipRealization_of_spin_flip {hPlus hMinus : ℤ × ℤ → ℤ}
    (hPlus0 : hPlus 0 = 0) (hMinus0 : hMinus 0 = 0)
    (hPlusLip : OneLipschitz hPlus) (hMinusLip : OneLipschitz hMinus)
    (s : ℤ) (C : Set (ℤ × ℤ))
    (heven : ∀ u, EvenFace u → evenSpin hPlus u = evenSpin hMinus u)
    (hmem : ∀ v, v ∈ C → oddSpin hPlus v = s ∧ oddSpin hMinus v = -s)
    (hout : ∀ v, v ∉ C → oddSpin hPlus v = oddSpin hMinus v) :
    FlipRealization (componentForm s (evenSpin hPlus) C) := by
  refine ⟨hPlus, hMinus, ?_⟩
  intro u v huv
  rcases evenFace_or_oddFace u with hu | hu
  · have hp := spin_height hPlus0 hPlusLip huv hu
    have hm := spin_height hMinus0 hMinusLip huv hu
    rw [← heven u hu] at hm
    by_cases hv : v ∈ C
    · obtain ⟨hpC, hmC⟩ := hmem v hv
      rw [hpC] at hp
      rw [hmC] at hm
      rw [componentForm_even_mem s _ hu hv]
      linarith
    · rw [← hout v hv] at hm
      rw [componentForm_even_not_mem s _ hu hv]
      linarith
  · have hv := evenFace_of_odd_adjacent (adjacent_symm huv) hu
    have hu' := not_evenFace_of_oddFace hu
    have hswap := adjacent_symm huv
    have hp := spin_height hPlus0 hPlusLip hswap hv
    have hm := spin_height hMinus0 hMinusLip hswap hv
    rw [← heven v hv] at hm
    by_cases huC : u ∈ C
    · obtain ⟨hpC, hmC⟩ := hmem u huC
      rw [hpC] at hp
      rw [hmC] at hm
      simp [componentForm, hu', hv, huC]
      linarith
    · rw [← hout u huC] at hm
      simp [componentForm, hu', hv, huC]
      linarith

end SquareIce
