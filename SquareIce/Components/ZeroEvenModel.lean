import SquareIce.Components.SignLaw

/-!
# A nontrivial finite component-flip instance

On heights which are zero on every even face and `±1` on every odd face, all
selected diagonals are agreement edges and all complementary components are
singletons.  The one-seed, two-state ensemble is an exact nonempty instance of
`HeightEnsemble`; its flip is checked against the explicit component potential.
-/

open scoped BigOperators
open Classical
namespace SquareIce

/-- A height which is zero on even faces, one on ordinary odd faces and has a
chosen Boolean sign at `seed`. -/
noncomputable def zeroEvenHeight (seed : ℤ × ℤ) (b : Bool) (z : ℤ × ℤ) : ℤ :=
  if EvenFace z then 0 else if z = seed then (if b then 1 else -1) else 1

lemma zeroEvenHeight_zero (seed : ℤ × ℤ) (b : Bool) : zeroEvenHeight seed b 0 = 0 := by
  simp [zeroEvenHeight, EvenFace]

lemma zeroEvenHeight_oneLipschitz (seed : ℤ × ℤ) (b : Bool) :
    OneLipschitz (zeroEvenHeight seed b) := by
  intro x y hxy
  rcases evenFace_or_oddFace x with hx | hx
  · have hy := oddFace_of_even_adjacent hxy hx
    have hy' : ¬ EvenFace y := not_evenFace_of_oddFace hy
    by_cases hys : y = seed
    · subst y
      have hs := not_evenFace_of_oddFace hy
      cases b <;> simp [zeroEvenHeight, hx, hs]
    · cases b <;> simp [zeroEvenHeight, hx, hy', hys]
  · have hy := evenFace_of_odd_adjacent (adjacent_symm hxy) hx
    have hx' : ¬ EvenFace x := not_evenFace_of_oddFace hx
    by_cases hxs : x = seed
    · subst x
      have hs := not_evenFace_of_oddFace hx
      cases b <;> simp [zeroEvenHeight, hy, hs]
    · cases b <;> simp [zeroEvenHeight, hx', hy, hxs]

/-- The normalized one-seed model height. -/
noncomputable def normalizedZeroEvenHeight (seed : ℤ × ℤ) (hseed : OddFace seed) (b : Bool) :
    NormalizedHeight :=
  ⟨zeroEvenHeight seed b, zeroEvenHeight_zero seed b, zeroEvenHeight_oneLipschitz seed b⟩

lemma evenSpin_zeroEvenHeight_of_even {seed u : ℤ × ℤ} (b : Bool)
    (hu : EvenFace u) : evenSpin (zeroEvenHeight seed b) u = 1 := by
  simp [evenSpin, zeroEvenHeight, hu]

lemma oddSpin_zeroEvenHeight_seed {seed : ℤ × ℤ} (hseed : OddFace seed) (b : Bool) :
    oddSpin (zeroEvenHeight seed b) seed = if b then 1 else -1 := by
  have hs : ¬ EvenFace seed := not_evenFace_of_oddFace hseed
  cases b <;> simp [oddSpin, zeroEvenHeight, hs, signPow]

lemma not_oddOpenStep_zeroEvenHeight {seed : ℤ × ℤ} (b : Bool) (v w : ℤ × ℤ) :
    ¬ OddOpenStep (zeroEvenHeight seed b) v w := by
  rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
  rw [evenSpin_zeroEvenHeight_of_even b hu, evenSpin_zeroEvenHeight_of_even b hz] at hs
  exact hs rfl

lemma complementComponent_zeroEvenHeight {seed : ℤ × ℤ}
    (hseed : OddFace seed) (b : Bool) :
    complementComponent (zeroEvenHeight seed b) seed = {seed} := by
  ext v
  constructor
  · intro hv
    change Relation.EqvGen (OddOpenStep (zeroEvenHeight seed b)) seed v at hv
    have aux : ∀ {x y : ℤ × ℤ},
        Relation.EqvGen (OddOpenStep (zeroEvenHeight seed b)) x y → x = y := by
      intro x y hxy
      induction hxy with
      | rel x y hxy => exact False.elim (not_oddOpenStep_zeroEvenHeight b x y hxy)
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ihxy ihyz => exact ihxy.trans ihyz
    have hs : v = seed := (aux hv).symm
    simpa [hs]
  · intro hv
    rw [Set.mem_singleton_iff] at hv
    subst v
    exact seed_mem_complementComponent (zeroEvenHeight seed b) seed

/-- The explicit primitive for a singleton component. -/
def zeroEvenPotential (seed z : ℤ × ℤ) : ℤ := if z = seed then 1 else 0

lemma zeroEvenPotential_gradient {seed : ℤ × ℤ} (hseed : OddFace seed) (b : Bool) :
    HasGradient (zeroEvenPotential seed)
      (componentForm 1 (evenSpin (zeroEvenHeight seed b)) {seed}) := by
  intro u v huv
  rcases evenFace_or_oddFace u with hu | hu
  · have hu_ne : u ≠ seed := by
      intro hs
      subst u
      exact not_evenFace_of_oddFace hseed hu
    by_cases hv : v = seed
    · subst v
      simp [zeroEvenPotential, componentForm, hu, hu_ne,
        evenSpin_zeroEvenHeight_of_even b hu]
    · have hvC : v ∉ ({seed} : Set (ℤ × ℤ)) := by simpa using hv
      simp [zeroEvenPotential, componentForm, hu, hu_ne, hv, hvC]
  · have hu' : ¬ EvenFace u := not_evenFace_of_oddFace hu
    have hv := evenFace_of_odd_adjacent (adjacent_symm huv) hu
    have hv_ne : v ≠ seed := by
      intro hs
      subst v
      exact not_evenFace_of_oddFace hseed hv
    by_cases hus : u = seed
    · subst u
      simp [zeroEvenPotential, componentForm, hu', hv, hv_ne,
        evenSpin_zeroEvenHeight_of_even b hv]
    · have huC : u ∉ ({seed} : Set (ℤ × ℤ)) := by simpa using hus
      simp [zeroEvenPotential, componentForm, hu', hv, hv_ne, hus, huC]

lemma componentPotential_zeroEvenHeight {seed : ℤ × ℤ} (hseed : OddFace seed)
    (b : Bool) (hC : (complementComponent (zeroEvenHeight seed b) seed).Finite) :
    componentPotential (zeroEvenHeight seed b) seed hC = zeroEvenPotential seed := by
  apply finiteSupported_primitive_unique (componentPotential_gradient _ _ _)
  · rw [complementComponent_zeroEvenHeight hseed b]
    exact zeroEvenPotential_gradient hseed b
  · exact componentPotential_finite _ _ _
  · apply Set.Finite.subset (Set.finite_singleton seed)
    intro z hz
    by_contra hzs
    have hne : z ≠ seed := by simpa using hzs
    exact hz (by simp [zeroEvenPotential, hne])

lemma componentFlip_zeroEvenHeight {seed : ℤ × ℤ} (hseed : OddFace seed)
    (b : Bool) (hC : (complementComponent (zeroEvenHeight seed b) seed).Finite) :
    componentFlip (zeroEvenHeight seed b) seed hC = zeroEvenHeight seed (!b) := by
  have hp := componentPotential_zeroEvenHeight hseed b hC
  funext z
  have hzero : (0 : ℤ × ℤ) ≠ seed := by
    intro hs
    have he : EvenFace (0 : ℤ × ℤ) := by simp [EvenFace]
    rw [hs] at he
    exact not_evenFace_of_oddFace hseed he
  by_cases hz : z = seed
  · subst z
    cases b <;>
      simp [componentFlip, hp, zeroEvenPotential, zeroEvenHeight,
        not_evenFace_of_oddFace hseed, hzero, oddSpin, signPow]
  · simp [componentFlip, hp, zeroEvenPotential, zeroEvenHeight, hzero, hz]

/-- The two-state, one-component actual height ensemble. -/
noncomputable def zeroEvenEnsemble (seed : ℤ × ℤ) (hseed : OddFace seed) :
    HeightEnsemble (fun _ : Unit => seed) where
  heights := Finset.univ.image (normalizedZeroEvenHeight seed hseed)
  oddSeeds _ := hseed
  finiteComponents h hh _ := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hh
    change (complementComponent (zeroEvenHeight seed b) seed).Finite
    rw [complementComponent_zeroEvenHeight hseed b]
    exact Set.finite_singleton seed
  separated h hh i j hij := by
    exact False.elim (hij (Subsingleton.elim i j))
  flipClosed h hh _ := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hh
    have hflip : normalizedComponentFlip (normalizedZeroEvenHeight seed hseed b) hseed
        (by
          change (complementComponent (zeroEvenHeight seed b) seed).Finite
          rw [complementComponent_zeroEvenHeight hseed b]
          exact Set.finite_singleton seed) = normalizedZeroEvenHeight seed hseed (!b) := by
      apply Subtype.ext
      exact componentFlip_zeroEvenHeight hseed b _
    rw [hflip]
    apply Finset.mem_image.mpr
    exact ⟨!b, Finset.mem_univ _, rfl⟩

lemma normalizedZeroEvenHeight_mem (seed : ℤ × ℤ) (hseed : OddFace seed) (b : Bool) :
    normalizedZeroEvenHeight seed hseed b ∈ (zeroEvenEnsemble seed hseed).heights := by
  apply Finset.mem_image.mpr
  exact ⟨b, Finset.mem_univ _, rfl⟩

/-- The full two-configuration ensemble is nonempty. -/
noncomputable instance zeroEvenEnsemble_nonempty (seed : ℤ × ℤ) (hseed : OddFace seed) :
    Nonempty (zeroEvenEnsemble seed hseed).Config :=
  ⟨⟨normalizedZeroEvenHeight seed hseed false, normalizedZeroEvenHeight_mem seed hseed false⟩⟩

/-- Conditioning on the all-plus selected spins retains the explicit model. -/
lemma normalizedZeroEvenHeight_mem_condition (seed : ℤ × ℤ) (hseed : OddFace seed)
    (b : Bool) :
    normalizedZeroEvenHeight seed hseed b ∈
      ((zeroEvenEnsemble seed hseed).condition (fun _ => 1)).heights := by
  apply Finset.mem_filter.mpr
  refine ⟨normalizedZeroEvenHeight_mem seed hseed b, ?_⟩
  intro u hu
  exact evenSpin_zeroEvenHeight_of_even b hu

noncomputable instance zeroEvenCondition_nonempty (seed : ℤ × ℤ) (hseed : OddFace seed) :
    Nonempty ((zeroEvenEnsemble seed hseed).condition (fun _ => 1)).Config :=
  ⟨⟨normalizedZeroEvenHeight seed hseed false,
    normalizedZeroEvenHeight_mem_condition seed hseed false⟩⟩

/-- The exact model has conditional probability `1/2` for each sign. -/
theorem zeroEven_conditional_sign_law (seed : ℤ × ℤ) (hseed : OddFace seed)
    (s : Unit → Bool) :
    (𝔼 h : (zeroEvenEnsemble seed hseed).condition (fun _ => 1) |>.Config,
      (if ((zeroEvenEnsemble seed hseed).condition (fun _ => 1)).signData.sign h = s
        then (1 : ℝ) else 0)) = (2 : ℝ)⁻¹ := by
  simpa using conditional_expect_sign_fiber (zeroEvenEnsemble seed hseed) (fun _ => 1) s

end SquareIce
