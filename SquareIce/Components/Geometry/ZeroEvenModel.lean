import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Int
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
noncomputable def normalizedZeroEvenHeight (seed : ℤ × ℤ) (b : Bool) :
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

/-- There are no open steps, so each equivalence class is a singleton. -/
lemma complementComponent_zeroEvenHeight_at (base : ℤ × ℤ) (b : Bool)
    (rep : ℤ × ℤ) :
    complementComponent (zeroEvenHeight base b) rep = {rep} := by
  ext v
  constructor
  · intro hv
    change Relation.EqvGen (OddOpenStep (zeroEvenHeight base b)) rep v at hv
    have aux : ∀ {x y : ℤ × ℤ},
        Relation.EqvGen (OddOpenStep (zeroEvenHeight base b)) x y → x = y := by
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
          exact False.elim (not_oddOpenStep_zeroEvenHeight (seed := base) b x y hxy)
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ihxy ihyz => exact ihxy.trans ihyz
    have hs : v = rep := (aux hv).symm
    simp [hs]
  · intro hv
    have hvr : v = rep := by simpa using hv
    subst v
    exact seed_mem_complementComponent _ _

lemma complementComponent_zeroEvenHeight {seed : ℤ × ℤ}
    (_hseed : OddFace seed) (b : Bool) :
    complementComponent (zeroEvenHeight seed b) seed = {seed} :=
  complementComponent_zeroEvenHeight_at seed b seed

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

lemma componentForm_zeroEvenHeight_at (base rep : ℤ × ℤ) (b : Bool) :
    componentForm 1 (evenSpin (zeroEvenHeight base b)) {rep} =
      componentForm 1 (evenSpin (zeroEvenHeight rep b)) {rep} := by
  funext u v
  by_cases hu : EvenFace u
  · rw [componentForm_even _ _ _ hu, componentForm_even _ _ _ hu,
      evenSpin_zeroEvenHeight_of_even b hu,
      evenSpin_zeroEvenHeight_of_even (seed := rep) b hu]
  · by_cases hv : EvenFace v
    · simp only [componentForm, hu, hv, if_true, if_false,
        evenSpin_zeroEvenHeight_of_even b hv]
    · simp [componentForm, hu, hv]

/-- Explicit primitives for every component in the zero-even model. -/
theorem componentPotential_zeroEvenHeight_at (base : ℤ × ℤ) {rep : ℤ × ℤ}
    (hrep : OddFace rep) (b : Bool)
    (hC : (complementComponent (zeroEvenHeight base b) rep).Finite) :
    componentPotential (zeroEvenHeight base b) rep hC = zeroEvenPotential rep := by
  apply finiteSupported_primitive_unique (componentPotential_gradient _ _ _)
  · rw [complementComponent_zeroEvenHeight_at base b rep]
    rw [componentForm_zeroEvenHeight_at base rep b]
    exact zeroEvenPotential_gradient hrep b
  · exact componentPotential_finite _ _ _
  · apply Set.Finite.subset (Set.finite_singleton rep)
    intro z hz
    by_contra hzr
    have hne : z ≠ rep := by simpa using hzr
    exact hz (by simp [zeroEvenPotential, hne])

lemma componentPotential_zeroEvenHeight {seed : ℤ × ℤ} (hseed : OddFace seed)
    (b : Bool) (hC : (complementComponent (zeroEvenHeight seed b) seed).Finite) :
    componentPotential (zeroEvenHeight seed b) seed hC = zeroEvenPotential seed :=
  componentPotential_zeroEvenHeight_at seed hseed b hC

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
  heights := Finset.univ.image (normalizedZeroEvenHeight seed)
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
    have hflip : normalizedComponentFlip (normalizedZeroEvenHeight seed b) hseed
        (by
          change (complementComponent (zeroEvenHeight seed b) seed).Finite
          rw [complementComponent_zeroEvenHeight hseed b]
          exact Set.finite_singleton seed) = normalizedZeroEvenHeight seed (!b) := by
      apply Subtype.ext
      exact componentFlip_zeroEvenHeight hseed b _
    rw [hflip]
    apply Finset.mem_image.mpr
    exact ⟨!b, Finset.mem_univ _, rfl⟩

lemma normalizedZeroEvenHeight_mem (seed : ℤ × ℤ) (hseed : OddFace seed) (b : Bool) :
    normalizedZeroEvenHeight seed b ∈ (zeroEvenEnsemble seed hseed).heights := by
  apply Finset.mem_image.mpr
  exact ⟨b, Finset.mem_univ _, rfl⟩

/-- The full two-configuration ensemble is nonempty. -/
noncomputable instance zeroEvenEnsemble_nonempty (seed : ℤ × ℤ) (hseed : OddFace seed) :
    Nonempty (zeroEvenEnsemble seed hseed).Config :=
  ⟨⟨normalizedZeroEvenHeight seed false, normalizedZeroEvenHeight_mem seed hseed false⟩⟩

/-- Conditioning on the all-plus selected spins retains the explicit model. -/
lemma normalizedZeroEvenHeight_mem_condition (seed : ℤ × ℤ) (hseed : OddFace seed)
    (b : Bool) :
    normalizedZeroEvenHeight seed b ∈
      ((zeroEvenEnsemble seed hseed).condition (fun _ => 1)).heights := by
  apply Finset.mem_filter.mpr
  refine ⟨normalizedZeroEvenHeight_mem seed hseed b, ?_⟩
  intro u hu
  exact evenSpin_zeroEvenHeight_of_even b hu

noncomputable instance zeroEvenCondition_nonempty (seed : ℤ × ℤ) (hseed : OddFace seed) :
    Nonempty ((zeroEvenEnsemble seed hseed).condition (fun _ => 1)).Config :=
  ⟨⟨normalizedZeroEvenHeight seed false,
    normalizedZeroEvenHeight_mem_condition seed hseed false⟩⟩

/-- The exact model has conditional probability `1/2` for each sign. -/
theorem zeroEven_conditional_sign_law (seed : ℤ × ℤ) (hseed : OddFace seed)
    (s : Unit → Bool) :
    (𝔼 h : (zeroEvenEnsemble seed hseed).condition (fun _ => 1) |>.Config,
      (if ((zeroEvenEnsemble seed hseed).condition (fun _ => 1)).signData.sign h = s
        then (1 : ℝ) else 0)) = (2 : ℝ)⁻¹ := by
  simpa using conditional_expect_sign_fiber (zeroEvenEnsemble seed hseed) (fun _ => 1) s

end SquareIce
