/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import SquareIce.TorusLimit.ZeroWindingFlatPairAtomicPositivity

/-!
# Arbitrary finite families of actual flat-component signs

A flat star certifies a singleton complementary component and has a physical
odd spin.  The two-star construction generalizes to any finite family whose
period residues are pairwise distinct.  Periodized reversal of one singleton
component preserves all the other flat stars and changes exactly its own
physical sign.  The generic finite-sign action therefore gives all
`2 ^ |ι|` sign fibres, on the original uniform zero-winding torus state space.

The later full-plane statement concerns only this explicit singleton-component
sector.  It does not assert a sign law for arbitrary components, positivity of
the flat sector at a cluster point, a radius tail, or global component
finiteness.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.FlatStar

open InfiniteVolume EnvironmentCompact

noncomputable section

open Classical

set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every member of the selected family is a singleton complementary
component, certified by the actual five-face flat-star condition. -/
def FlatFamilyAt (h : Lattice → ℤ) (seeds : ι → Lattice) : Prop :=
  ∀ i, FlatStarAt h (seeds i)

/-- The physical odd spins of an arbitrary finite family; these are computed
from the height, not auxiliary independent labels. -/
def PhysicalFamilySignsAt (h : Lattice → ℤ) (seeds : ι → Lattice) : ι → Bool :=
  fun i => HeightEnsemble.spinBool (oddSpin h (seeds i))

/-- A full-plane flat-family event. -/
def FlatFamilyEvent (seeds : ι → Lattice) : Set Environment :=
  {ω | FlatFamilyAt (normalizedHeight ω) seeds}

/-- A flat-family event together with one complete prescribed physical sign
vector. -/
def FlatFamilySignedAtHeight (h : Lattice → ℤ) (seeds : ι → Lattice)
    (s : ι → Bool) : Prop :=
  FlatFamilyAt h seeds ∧ PhysicalFamilySignsAt h seeds = s

/-- The corresponding full-plane signed cylinder. -/
def FlatFamilySignedEvent (seeds : ι → Lattice) (s : ι → Bool) : Set Environment :=
  {ω | FlatFamilySignedAtHeight (normalizedHeight ω) seeds s}

/-- Finite-torus flat-family certificate.  Distinct residue classes are what
make the periodized component reversals independent. -/
def FlatFamilyCertificateAt (n : ℕ) (h : Lattice → ℤ) (seeds : ι → Lattice) : Prop :=
  FlatFamilyAt h seeds ∧
    Pairwise (fun i j => vertexMod n (seeds i) ≠ vertexMod n (seeds j))

/-- The finite certificate with a prescribed physical sign vector. -/
def FlatFamilySignedCertificateAt (n : ℕ) (h : Lattice → ℤ)
    (seeds : ι → Lattice) (s : ι → Bool) : Prop :=
  FlatFamilyCertificateAt n h seeds ∧ PhysicalFamilySignsAt h seeds = s

/-- Finite-torus event on the original periodic lift. -/
def FiniteFlatFamilyEvent (n : ℕ) (seeds : ι → Lattice) : Set Environment :=
  {ω | FlatFamilyCertificateAt n (normalizedHeight ω) seeds}

/-- Finite-torus signed event on the original periodic lift. -/
def FiniteFlatFamilySignedEvent (n : ℕ) (seeds : ι → Lattice)
    (s : ι → Bool) : Set Environment :=
  {ω | FlatFamilySignedCertificateAt n (normalizedHeight ω) seeds s}

/-- The actual zero-winding configurations carrying the marked flat family. -/
abbrev FlatFamilyEnvironment (n : ℕ) [NeZero n] (seeds : ι → Lattice) :=
  {ω : ZeroWindingEnvironment n //
    FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds}

/-- Reverse only the `i`-th singleton component. -/
noncomputable def flipFamily (n : ℕ) [NeZero n] (seeds : ι → Lattice)
    (i : ι) (ω : FlatFamilyEnvironment n seeds) : FlatFamilyEnvironment n seeds := by
  let h := negateAtOfFlatStar n (ω.2.1 i)
  have hh : FlatFamilyAt h.1.1 seeds := by
    intro j
    by_cases hij : i = j
    · subst j
      exact flatStarAt_negateAtOfFlatStar n (ω.2.1 i)
    · exact flatStarAt_negateAtOfFlatStar_of_ne n (ω.2.1 i)
        (Ne.symm (ω.2.2 hij)) (ω.2.1 j)
  exact ⟨zeroWindingEnvironmentOfHeight n h,
    by simpa only [zeroWindingHeight_environmentOfHeight] using hh, ω.2.2⟩

lemma zeroWindingHeight_flipFamily (n : ℕ) [NeZero n] (seeds : ι → Lattice)
    (i : ι) (ω : FlatFamilyEnvironment n seeds) :
    zeroWindingHeight (flipFamily n seeds i ω).1 = negateAtOfFlatStar n (ω.2.1 i) :=
  zeroWindingHeight_environmentOfHeight n (negateAtOfFlatStar n (ω.2.1 i))

/-- The periodized reversal of a flat singleton is an involution on the actual
zero-winding family sector. -/
lemma flipFamily_involutive (n : ℕ) [NeZero n] (seeds : ι → Lattice)
    (i : ι) (ω : FlatFamilyEnvironment n seeds) :
    flipFamily n seeds i (flipFamily n seeds i ω) = ω := by
  apply Subtype.ext
  apply (zeroWindingHeightEquiv n).injective
  change zeroWindingHeight (flipFamily n seeds i (flipFamily n seeds i ω)).1 =
    zeroWindingHeight ω.1
  simp only [zeroWindingHeight_flipFamily]
  exact negateAtOfFlatStar_involutive n (h := zeroWindingHeight ω.1)
    (seed := seeds i) (ω.2.1 i)

lemma physicalFamilySign_flipFamily_same (n : ℕ) [NeZero n]
    (seeds : ι → Lattice) (i : ι) (ω : FlatFamilyEnvironment n seeds) :
    PhysicalFamilySignsAt (zeroWindingHeight (flipFamily n seeds i ω).1).1.1 seeds i =
      !PhysicalFamilySignsAt (zeroWindingHeight ω.1).1.1 seeds i := by
  change HeightEnsemble.spinBool (oddSpin
    (zeroWindingHeight (flipFamily n seeds i ω).1).1.1 (seeds i)) = _
  rw [zeroWindingHeight_flipFamily, oddSpin_negateAtOfFlatStar]
  exact spinBool_oddSpin_neg

lemma physicalFamilySign_flipFamily_other (n : ℕ) [NeZero n]
    (seeds : ι → Lattice) {i j : ι} (hij : i ≠ j)
    (ω : FlatFamilyEnvironment n seeds) :
    PhysicalFamilySignsAt (zeroWindingHeight (flipFamily n seeds i ω).1).1.1 seeds j =
      PhysicalFamilySignsAt (zeroWindingHeight ω.1).1.1 seeds j := by
  change HeightEnsemble.spinBool (oddSpin
    (zeroWindingHeight (flipFamily n seeds i ω).1).1.1 (seeds j)) = _
  rw [zeroWindingHeight_flipFamily,
    oddSpin_negateAtOfFlatStar_of_ne n (ω.2.1 i) (Ne.symm (ω.2.2 hij))]
  rfl

/-- The independent finite Boolean action on the actual flat-family sector. -/
noncomputable def flatFamilySignData (n : ℕ) [NeZero n] (seeds : ι → Lattice) :
    FiniteSignAction.Data ι (FlatFamilyEnvironment n seeds) where
  sign ω := PhysicalFamilySignsAt (zeroWindingHeight ω.1).1.1 seeds
  flip i := ⟨flipFamily n seeds i, flipFamily n seeds i,
    flipFamily_involutive n seeds i, flipFamily_involutive n seeds i⟩
  flip_sign i j ω := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      exact physicalFamilySign_flipFamily_same n seeds i ω
    · rw [if_neg hij]
      exact physicalFamilySign_flipFamily_other n seeds hij ω

/-- All `2 ^ |ι|` physical sign fibres have the same finite cardinality. -/
theorem card_flatFamily_eq_two_pow_mul_signFiber (n : ℕ) [NeZero n]
    (seeds : ι → Lattice) (s : ι → Bool) :
    Fintype.card (FlatFamilyEnvironment n seeds) =
      2 ^ Fintype.card ι * Fintype.card {ω : FlatFamilyEnvironment n seeds //
        (flatFamilySignData n seeds).sign ω = s} := by
  exact FiniteSignAction.card_eq_two_pow_mul_sign_fiber
    (flatFamilySignData n seeds) s

/-- The same fibre decomposition in the original zero-winding state space. -/
theorem card_zeroWinding_flatFamily_eq_two_pow_mul_flatFamilySigned
    (n : ℕ) [NeZero n] (seeds : ι → Lattice) (s : ι → Bool) :
    Fintype.card (FlatFamilyEnvironment n seeds) =
      2 ^ Fintype.card ι * Fintype.card {ω : ZeroWindingEnvironment n //
        FlatFamilySignedCertificateAt n (zeroWindingHeight ω).1.1 seeds s} := by
  let P : ZeroWindingEnvironment n → Prop := fun ω =>
    FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds
  let Q : ZeroWindingEnvironment n → Prop := fun ω =>
    PhysicalFamilySignsAt (zeroWindingHeight ω).1.1 seeds = s
  let e : {ω : FlatFamilyEnvironment n seeds //
      (flatFamilySignData n seeds).sign ω = s} ≃
      {ω : ZeroWindingEnvironment n //
        FlatFamilySignedCertificateAt n (zeroWindingHeight ω).1.1 seeds s} :=
    Equiv.subtypeSubtypeEquivSubtypeInter P Q
  rw [card_flatFamily_eq_two_pow_mul_signFiber]
  exact congrArg (fun k : ℕ => 2 ^ Fintype.card ι * k) (Fintype.card_congr e)

/-- Exact unnormalized arbitrary-family law on the literal uniform
zero-winding state space. -/
theorem sum_zeroWinding_flatFamilySigned_eq_flatFamily
    (n : ℕ) [NeZero n] (seeds : ι → Lattice) (s : ι → Bool) :
    2 ^ Fintype.card ι * ∑ ω : ZeroWindingEnvironment n,
      (if FlatFamilySignedCertificateAt n (zeroWindingHeight ω).1.1 seeds s then
        (1 : ℝ) else 0) =
      ∑ _ω : FlatFamilyEnvironment n seeds, (1 : ℝ) := by
  rw [sum_ite_one_eq_card_subtype]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hc := card_zeroWinding_flatFamily_eq_two_pow_mul_flatFamilySigned n seeds s
  exact_mod_cast hc.symm

/-- The flat-odd realization makes the arbitrary family sector nonempty
whenever all seeds are odd and have pairwise distinct torus residues. -/
theorem nonempty_flatFamilyEnvironment_flatOdd (m : ℕ) [NeZero (2 * m)]
    (seeds : ι → Lattice) (hodd : ∀ i, OddFace (seeds i))
    (hsep : Pairwise (fun i j =>
      vertexMod (2 * m) (seeds i) ≠ vertexMod (2 * m) (seeds j))) :
    Nonempty (FlatFamilyEnvironment (2 * m) seeds) := by
  let ω₀ := zeroWindingEnvironmentOfHeight (2 * m) (flatOddTorusHeight m)
  refine ⟨⟨ω₀, ?_, hsep⟩⟩
  intro i
  rw [zeroWindingHeight_environmentOfHeight]
  exact flatStarAt_flatOddHeight (hodd i)

/-- Every prescribed physical sign vector occurs on every nonempty actual
flat-family sector. -/
theorem exists_flatFamily_sign (n : ℕ) [NeZero n] (seeds : ι → Lattice)
    [Nonempty (FlatFamilyEnvironment n seeds)] (s : ι → Bool) :
    ∃ ω : FlatFamilyEnvironment n seeds,
      PhysicalFamilySignsAt (zeroWindingHeight ω.1).1.1 seeds = s := by
  exact FiniteSignAction.exists_sign (flatFamilySignData n seeds) s

/-! ## Clopen cylinders and finite-volume measure form -/

/-- The finite height support determining all flat certificates and physical
signs of the family. -/
def FamilyCoordinates (seeds : ι → Lattice) : Finset Lattice :=
  Finset.univ.biUnion (fun i => StarCoordinates (seeds i))

lemma seed_mem_familyCoordinates (seeds : ι → Lattice) (i : ι) :
    seeds i ∈ FamilyCoordinates seeds := by
  apply Finset.mem_biUnion.mpr
  exact ⟨i, Finset.mem_univ i, by simp [StarCoordinates]⟩

lemma starCoordinates_subset_familyCoordinates (seeds : ι → Lattice) (i : ι) :
    StarCoordinates (seeds i) ⊆ FamilyCoordinates seeds := by
  intro z hz
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩

lemma flatFamilyAt_congr_of_eqOn {ω η : Environment} (seeds : ι → Lattice)
    (h : ∀ z ∈ FamilyCoordinates seeds,
      normalizedHeight η z = normalizedHeight ω z) :
    FlatFamilyAt (normalizedHeight η) seeds ↔ FlatFamilyAt (normalizedHeight ω) seeds := by
  constructor <;> intro hf i
  · exact (flatStarAt_congr_of_eqOn_stars (seeds i)
      (fun z hz => h z (starCoordinates_subset_familyCoordinates seeds i hz))).mp (hf i)
  · exact (flatStarAt_congr_of_eqOn_stars (seeds i)
      (fun z hz => h z (starCoordinates_subset_familyCoordinates seeds i hz))).mpr (hf i)

lemma physicalFamilySignsAt_congr_of_eqOn {ω η : Environment} (seeds : ι → Lattice)
    (h : ∀ z ∈ FamilyCoordinates seeds,
      normalizedHeight η z = normalizedHeight ω z) :
    PhysicalFamilySignsAt (normalizedHeight η) seeds =
      PhysicalFamilySignsAt (normalizedHeight ω) seeds := by
  funext i
  unfold PhysicalFamilySignsAt oddSpin
  exact congrArg (fun k : ℤ => HeightEnsemble.spinBool (signPow ((k - 1) / 2)))
    (h (seeds i) (seed_mem_familyCoordinates seeds i))

/-- The full unsigned and signed family events are finite-height clopen
cylinders in the original environment topology. -/
lemma isClopen_flatFamilyEvent (seeds : ι → Lattice) :
    IsClopen (FlatFamilyEvent seeds) := by
  apply isClopen_of_fixedOn_heights (FamilyCoordinates seeds)
  intro ω η h
  exact flatFamilyAt_congr_of_eqOn seeds h

lemma isClopen_flatFamilySignedEvent (seeds : ι → Lattice) (s : ι → Bool) :
    IsClopen (FlatFamilySignedEvent seeds s) := by
  apply isClopen_of_fixedOn_heights (FamilyCoordinates seeds)
  intro ω η h
  unfold FlatFamilySignedAtHeight
  rw [flatFamilyAt_congr_of_eqOn seeds h, physicalFamilySignsAt_congr_of_eqOn seeds h]

/-- On a fixed torus the extra pairwise-residue condition is decidable and
does not affect clopenness. -/
lemma isClopen_finiteFlatFamilyEvent (n : ℕ) (seeds : ι → Lattice) :
    IsClopen (FiniteFlatFamilyEvent n seeds) := by
  by_cases hsep : Pairwise (fun i j =>
      vertexMod n (seeds i) ≠ vertexMod n (seeds j))
  · rw [show FiniteFlatFamilyEvent n seeds = FlatFamilyEvent seeds by
      ext ω
      simp [FiniteFlatFamilyEvent, FlatFamilyEvent, FlatFamilyCertificateAt, hsep]]
    exact isClopen_flatFamilyEvent seeds
  · rw [show FiniteFlatFamilyEvent n seeds = ∅ by
      ext ω
      simp [FiniteFlatFamilyEvent, FlatFamilyCertificateAt, hsep]]
    exact isClopen_empty

lemma isClopen_finiteFlatFamilySignedEvent (n : ℕ) (seeds : ι → Lattice)
    (s : ι → Bool) : IsClopen (FiniteFlatFamilySignedEvent n seeds s) := by
  by_cases hsep : Pairwise (fun i j =>
      vertexMod n (seeds i) ≠ vertexMod n (seeds j))
  · rw [show FiniteFlatFamilySignedEvent n seeds s = FlatFamilySignedEvent seeds s by
      ext ω
      simp [FiniteFlatFamilySignedEvent, FlatFamilySignedEvent,
        FlatFamilySignedCertificateAt, FlatFamilySignedAtHeight,
        FlatFamilyCertificateAt, hsep]]
    exact isClopen_flatFamilySignedEvent seeds s
  · rw [show FiniteFlatFamilySignedEvent n seeds s = ∅ by
      ext ω
      simp [FiniteFlatFamilySignedEvent, FlatFamilySignedCertificateAt,
        FlatFamilyCertificateAt, hsep]]
    exact isClopen_empty

lemma periodicLift_mem_finiteFlatFamilyEvent_iff (n : ℕ) [NeZero n]
    (seeds : ι → Lattice) (ω : ZeroWindingEnvironment n) :
    periodicLift ω.1 ∈ FiniteFlatFamilyEvent n seeds ↔
      FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds := by
  change FlatFamilyCertificateAt n (normalizedHeight (periodicLift ω.1)) seeds ↔ _
  rw [normalizedHeight_periodicLift_eq_zeroWindingHeight]

lemma periodicLift_mem_finiteFlatFamilySignedEvent_iff (n : ℕ) [NeZero n]
    (seeds : ι → Lattice) (s : ι → Bool) (ω : ZeroWindingEnvironment n) :
    periodicLift ω.1 ∈ FiniteFlatFamilySignedEvent n seeds s ↔
      FlatFamilySignedCertificateAt n (zeroWindingHeight ω).1.1 seeds s := by
  change FlatFamilySignedCertificateAt n (normalizedHeight (periodicLift ω.1)) seeds s ↔ _
  rw [normalizedHeight_periodicLift_eq_zeroWindingHeight]

noncomputable def finiteFlatFamilyObservable (n : ℕ) (seeds : ι → Lattice) :
    Environment →ᵇ ℝ := BoundedContinuousFunction.indicator _
  (isClopen_finiteFlatFamilyEvent n seeds)

noncomputable def finiteFlatFamilySignedObservable (n : ℕ) (seeds : ι → Lattice)
    (s : ι → Bool) : Environment →ᵇ ℝ := BoundedContinuousFunction.indicator _
  (isClopen_finiteFlatFamilySignedEvent n seeds s)

lemma finiteFlatFamilyObservable_lift (n : ℕ) [NeZero n]
    (seeds : ι → Lattice) (ω : ZeroWindingEnvironment n) :
    finiteFlatFamilyObservable n seeds (periodicLift ω.1) =
      if FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds then 1 else 0 := by
  by_cases hP : periodicLift ω.1 ∈ FiniteFlatFamilyEvent n seeds
  · have hc := (periodicLift_mem_finiteFlatFamilyEvent_iff n seeds ω).mp hP
    simp [finiteFlatFamilyObservable, hP, hc]
  · have hc : ¬ FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds := by
      intro hc
      exact hP ((periodicLift_mem_finiteFlatFamilyEvent_iff n seeds ω).mpr hc)
    simp [finiteFlatFamilyObservable, hP, hc]

lemma finiteFlatFamilySignedObservable_lift (n : ℕ) [NeZero n]
    (seeds : ι → Lattice) (s : ι → Bool) (ω : ZeroWindingEnvironment n) :
    finiteFlatFamilySignedObservable n seeds s (periodicLift ω.1) =
      if FlatFamilySignedCertificateAt n (zeroWindingHeight ω).1.1 seeds s then 1 else 0 := by
  by_cases hP : periodicLift ω.1 ∈ FiniteFlatFamilySignedEvent n seeds s
  · have hc := (periodicLift_mem_finiteFlatFamilySignedEvent_iff n seeds s ω).mp hP
    simp [finiteFlatFamilySignedObservable, hP, hc]
  · have hc : ¬ FlatFamilySignedCertificateAt n (zeroWindingHeight ω).1.1 seeds s := by
      intro hc
      exact hP ((periodicLift_mem_finiteFlatFamilySignedEvent_iff n seeds s ω).mpr hc)
    simp [finiteFlatFamilySignedObservable, hP, hc]

/-- Exact finite-volume probability of each complete sign vector. -/
theorem measureReal_zeroWinding_finiteFlatFamilySigned_eq
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (seeds : ι → Lattice) (s : ι → Bool) :
    (zeroWindingFiniteVolumeMeasure n).real (FiniteFlatFamilySignedEvent n seeds s) =
      (2 ^ Fintype.card ι : ℝ)⁻¹ *
        (zeroWindingFiniteVolumeMeasure n).real (FiniteFlatFamilyEvent n seeds) := by
  have hi : (2 ^ Fintype.card ι : ℝ) *
      (∫ ω, finiteFlatFamilySignedObservable n seeds s ω
        ∂zeroWindingFiniteVolumeMeasure n) =
      ∫ ω, finiteFlatFamilyObservable n seeds ω
        ∂zeroWindingFiniteVolumeMeasure n := by
    rw [integral_zeroWindingFiniteVolumeMeasure_eq_average n _
        (finiteFlatFamilySignedObservable n seeds s).continuous.measurable,
      integral_zeroWindingFiniteVolumeMeasure_eq_average n _
        (finiteFlatFamilyObservable n seeds).continuous.measurable]
    simp_rw [finiteFlatFamilySignedObservable_lift, finiteFlatFamilyObservable_lift]
    have hconst : (∑ _ω : FlatFamilyEnvironment n seeds, (1 : ℝ)) =
        ∑ ω : ZeroWindingEnvironment n,
          if FlatFamilyCertificateAt n (zeroWindingHeight ω).1.1 seeds then 1 else 0 := by
      rw [sum_ite_one_eq_card_subtype]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← mul_div_assoc, sum_zeroWinding_flatFamilySigned_eq_flatFamily, hconst]
  simp only [finiteFlatFamilySignedObservable, finiteFlatFamilyObservable,
    BoundedContinuousFunction.indicator_apply,
    integral_indicator_one (isClopen_finiteFlatFamilySignedEvent n seeds s).1.measurableSet,
    integral_indicator_one (isClopen_finiteFlatFamilyEvent n seeds).1.measurableSet] at hi
  have hq : (2 ^ Fintype.card ι : ℝ) ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    _ = 1 * (zeroWindingFiniteVolumeMeasure n).real
        (FiniteFlatFamilySignedEvent n seeds s) := (one_mul _).symm
    _ = ((2 ^ Fintype.card ι : ℝ)⁻¹ * (2 ^ Fintype.card ι : ℝ)) * _ := by
      rw [inv_mul_cancel₀ hq]
    _ = (2 ^ Fintype.card ι : ℝ)⁻¹ *
        ((2 ^ Fintype.card ι : ℝ) * (zeroWindingFiniteVolumeMeasure n).real
          (FiniteFlatFamilySignedEvent n seeds s)) := by ring
    _ = _ := by rw [hi]

/-! ## Transport to an actual zero-winding weak cluster -/

/-- Cofinal torus periods eventually separate the residues of every pair of
distinct points in an injective finite family. -/
theorem eventually_flatFamily_residueSeparation (seeds : ι → Lattice)
    (hinj : Function.Injective seeds) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ∀ᶠ k : ℕ in atTop, Pairwise (fun i j =>
      vertexMod (2 * (φ k + 1)) (seeds i) ≠ vertexMod (2 * (φ k + 1)) (seeds j)) := by
  have hev : ∀ᶠ k : ℕ in atTop, ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, i ≠ j →
      vertexMod (2 * (φ k + 1)) (seeds i) ≠ vertexMod (2 * (φ k + 1)) (seeds j) := by
    apply (Finset.univ.eventually_all).2
    intro i _hi
    apply (Finset.univ.eventually_all).2
    intro j _hj
    by_cases hij : i = j
    · simp [hij]
    · filter_upwards [hφ.eventually (eventually_vertexMod_ne (seeds i) (seeds j)
        (fun h => hij (hinj h)))] with k hk
      exact fun _ => hk
  filter_upwards [hev] with k hk i j hij
  exact hk i (Finset.mem_univ i) j (Finset.mem_univ j) hij

lemma finiteFlatFamilyEvent_eq_full_of_separated (n : ℕ) (seeds : ι → Lattice)
    (hsep : Pairwise (fun i j => vertexMod n (seeds i) ≠ vertexMod n (seeds j))) :
    FiniteFlatFamilyEvent n seeds = FlatFamilyEvent seeds := by
  ext ω
  simp [FiniteFlatFamilyEvent, FlatFamilyEvent, FlatFamilyCertificateAt, hsep]

lemma finiteFlatFamilySignedEvent_eq_full_of_separated (n : ℕ)
    (seeds : ι → Lattice) (s : ι → Bool)
    (hsep : Pairwise (fun i j => vertexMod n (seeds i) ≠ vertexMod n (seeds j))) :
    FiniteFlatFamilySignedEvent n seeds s = FlatFamilySignedEvent seeds s := by
  ext ω
  simp [FiniteFlatFamilySignedEvent, FlatFamilySignedEvent,
    FlatFamilySignedCertificateAt, FlatFamilySignedAtHeight,
    FlatFamilyCertificateAt, hsep]

/-- **Arbitrary finite physical sign law at a zero-winding cluster.**  On the
explicit flat-singleton sector, every sign vector in `ι → Bool` has exactly
`2 ^ (-|ι|)` of the unsigned sector mass.  This is the joint law of all the
actual spins at once, not merely a collection of one-coordinate marginals. -/
theorem measureReal_flatFamilySigned_eq_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds) (s : ι → Bool) :
    (π : Measure Environment).real (FlatFamilySignedEvent seeds s) =
      (2 ^ Fintype.card ι : ℝ)⁻¹ *
        (π : Measure Environment).real (FlatFamilyEvent seeds) := by
  have hS : Tendsto (fun k => ((zeroWindingProbability (φ k) :
      ProbabilityMeasure Environment) : Measure Environment).real
      (FlatFamilySignedEvent seeds s)) atTop
      (𝓝 ((π : Measure Environment).real (FlatFamilySignedEvent seeds s))) := by
    simpa only [Function.comp_def] using tendsto_measureReal_of_isClopen hlim
      (isClopen_flatFamilySignedEvent seeds s)
  have hF : Tendsto (fun k => ((zeroWindingProbability (φ k) :
      ProbabilityMeasure Environment) : Measure Environment).real
      (FlatFamilyEvent seeds)) atTop
      (𝓝 ((π : Measure Environment).real (FlatFamilyEvent seeds))) := by
    simpa only [Function.comp_def] using tendsto_measureReal_of_isClopen hlim
      (isClopen_flatFamilyEvent seeds)
  have hsep := eventually_flatFamily_residueSeparation seeds hinj hφ
  have hfour : (fun k => ((zeroWindingProbability (φ k) :
      ProbabilityMeasure Environment) : Measure Environment).real
      (FlatFamilySignedEvent seeds s)) =ᶠ[atTop]
      (fun k => (2 ^ Fintype.card ι : ℝ)⁻¹ *
        ((zeroWindingProbability (φ k) : ProbabilityMeasure Environment) :
          Measure Environment).real (FlatFamilyEvent seeds)) := by
    filter_upwards [hsep] with k hk
    rw [← finiteFlatFamilySignedEvent_eq_full_of_separated
        (2 * (φ k + 1)) seeds s hk,
      ← finiteFlatFamilyEvent_eq_full_of_separated (2 * (φ k + 1)) seeds hk]
    exact measureReal_zeroWinding_finiteFlatFamilySigned_eq
      (2 * (φ k + 1)) seeds s
  have hscaled := hF.const_mul (2 ^ Fintype.card ι : ℝ)⁻¹
  exact tendsto_nhds_unique (hS.congr' hfour) hscaled

/-- Positivity propagates simultaneously to every physical sign fibre whenever
the unsigned flat-family sector is charged. -/
theorem measureReal_flatFamilySigned_pos_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (seeds : ι → Lattice) (hinj : Function.Injective seeds)
    (hpos : 0 < (π : Measure Environment).real (FlatFamilyEvent seeds))
    (s : ι → Bool) :
    0 < (π : Measure Environment).real (FlatFamilySignedEvent seeds s) := by
  rw [measureReal_flatFamilySigned_eq_of_zeroWinding_cluster hφ hlim seeds hinj s]
  exact mul_pos (inv_pos.mpr (pow_pos (by norm_num) _)) hpos

end

end SquareIce.TorusLimit.FlatStar
