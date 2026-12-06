import SquareIce.Probability.RaySpinkaTailTriviality
import SquareIce.Probability.RaySpinkaProtectedHistoryPhase
import Mathlib.MeasureTheory.Measure.MeasuredSets

set_option warningAsError true
set_option autoImplicit false

/-!
# Translation ergodicity of the locally mixing large-diamond limit

The accepted product-tail zero-one law does not by itself imply translation
ergodicity. Here we use the full local-mixing coupling to prove a quantitative
mixing estimate for two finite cylinders, one supported outside the coupling
box. Stationarity and approximation by cylinders then give the zero-one law
for measurable events invariant under *every* lattice translation.

No entropy, Gibbs-uniqueness, or identification with the balanced law is used.
-/

open Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open TopologicalSpace Topology
open scoped BigOperators ENNReal ProbabilityTheory Topology symmDiff

namespace SquareIce.RaySpinka.TranslationErgodicity

open SquareIce SquareIce.InfiniteVolume M7 LimitCoupling VisibleRestriction TailTriviality
open ProtectedHistoryTranslation
open FiniteHeight FiniteAlternating FiniteNativeLawBridge ProtectedIteration.SourceProcess
open ProperLimitIdentification NativeColoringCoupling TorusLimit

noncomputable section

variable {V X : Type*} [MeasurableSpace X]

/-- Translation of a full field in the same convention as
`TorusLimit.M7.nativeColorTranslate`: the value at `v` is the old value at `v + z`. -/
def fieldTranslate [Add V] (z : V) (f : V → X) : V → X := fun v => f (v + z)

lemma measurable_fieldTranslate [Add V] (z : V) : Measurable (fieldTranslate (X := X) z) :=
  measurable_pi_lambda _ (fun v => measurable_pi_apply (v + z))

/-- The finite support obtained by translating `I` by `z`. -/
def translatedSupport [AddGroup V] (z : V) (I : Finset V) : Finset V :=
  I.map (addRightEmbedding z)

/-- Pull back a cylinder base along the canonical equivalence between `I` and
its translated support. -/
def translatedCylinderBase [AddGroup V] (z : V) (I : Finset V)
    (E : Set (I → X)) : Set (translatedSupport z I → X) :=
  (fun g : translatedSupport z I → X =>
    fun i : I => g (Finset.equivMap (addRightEmbedding z) I i)) ⁻¹' E

lemma measurable_translatedCylinderBase [AddGroup V] (z : V) (I : Finset V)
    {E : Set (I → X)} (hE : MeasurableSet E) :
    MeasurableSet (translatedCylinderBase z I E) := by
  exact measurable_pi_lambda _ (fun i =>
    measurable_pi_apply (Finset.equivMap (addRightEmbedding z) I i)) hE

omit [MeasurableSpace X] in
/-- Exact covariance of finite cylinders under raw field translation. -/
lemma preimage_fieldTranslate_cylinder [AddGroup V] (z : V) (I : Finset V)
    (E : Set (I → X)) :
    fieldTranslate z ⁻¹' cylinder I E =
      cylinder (translatedSupport z I) (translatedCylinderBase z I E) := by
  ext f
  simp [fieldTranslate, cylinder, translatedSupport, translatedCylinderBase,
    Finset.equivMap, Finset.restrict_def]

/-- A finite cylinder supported off `C` is measurable for the exterior
restriction outside `C`. -/
lemma measurableSet_exterior_cylinder (C : Set V) (J : Finset V)
    (hJC : ∀ v ∈ J, v ∉ C) (F : Set (J → X)) (hF : MeasurableSet F) :
    MeasurableSet[MeasurableSpace.comap
      (exteriorRestriction (X := X) C) inferInstance] (cylinder J F) := by
  let e : J → ↥(Set.univ \ C) := fun j =>
    ⟨j.1, Set.mem_univ j.1, hJC j.1 j.2⟩
  let G : Set (↥(Set.univ \ C) → X) :=
    (fun g : ↥(Set.univ \ C) → X => fun j : J => g (e j)) ⁻¹' F
  have hG : MeasurableSet G := by
    exact measurable_pi_lambda _ (fun j => measurable_pi_apply (e j)) hF
  refine ⟨G, hG, ?_⟩
  ext f
  simp [G, e, exteriorRestriction, cylinder, Finset.restrict_def]

/-- An explicit eastward translation which moves every coordinate of `I`
strictly past the radius-`n` centred box. -/
def escapingTranslate (I : Finset (ℤ × ℤ)) (n : ℕ) : ℤ × ℤ :=
  (((I.sup (fun v => v.1.natAbs) + n + 1 : ℕ) : ℤ), 0)

lemma mem_translatedSupport_iff [AddGroup V] (z : V) (I : Finset V) (w : V) :
    w ∈ translatedSupport z I ↔ ∃ v ∈ I, v + z = w := by
  simp [translatedSupport]

lemma not_mem_vertexBox_escapingTranslate (I : Finset (ℤ × ℤ)) (n : ℕ) :
    ∀ w ∈ translatedSupport (escapingTranslate I n) I, w ∉ vertexBox 0 n := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := (mem_translatedSupport_iff _ _ _).mp hw
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
    Prod.snd_zero, zero_sub, zero_add]
  rintro ⟨⟨hxlo, hxhi⟩, -⟩
  have hvM : v.1.natAbs ≤ I.sup (fun u => u.1.natAbs) :=
    Finset.le_sup (f := fun u => u.1.natAbs) hv
  have hvabs : |v.1| ≤ ((I.sup (fun u => u.1.natAbs) : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hvM
  have hnonneg : 0 ≤ v.1 + (escapingTranslate I n).1 := by
    dsimp [escapingTranslate]
    omega
  have hxabs : |v.1 + (escapingTranslate I n).1| ≤ (n : ℤ) := by
    apply abs_le.mpr
    exact ⟨hxlo, hxhi⟩
  rw [abs_of_nonneg hnonneg] at hxabs
  dsimp [escapingTranslate] at hxabs
  omega

/-- **Separated-cylinder local mixing.** A cylinder supported outside the
`n`-box and one supported in the earlier `k`-box mix up to the literal
central disagreement bound. -/
theorem dist_separated_cylinders_le [Countable V] [Finite X] [Nonempty X]
    [TopologicalSpace X] [DiscreteTopology X] [BorelSpace X]
    {box : ℕ → Finset V} {hbox : Monotone box} {ρ : ℕ → ℝ}
    (hρ : M7.RateFunction ρ) {π : ProbabilityMeasure (V → X)}
    (hfull : M7.LocallyMixing box hbox ({fullFieldLaw π} : Set (M7.FieldLaw V X)) ρ)
    {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n)
    (I J : Finset V) (hIk : I ⊆ box k) (hJn : ∀ v ∈ J, v ∉ box n)
    {E : Set (I → X)} (hE : MeasurableSet E)
    {F : Set (J → X)} (hF : MeasurableSet F) :
    dist ((π : Measure (V → X)).real (cylinder J F ∩ cylinder I E))
      (((π : Measure (V → X)).real (cylinder J F)) *
        ((π : Measure (V → X)).real (cylinder I E))) ≤
      (I.card : ℝ) * ρ (n - k) := by
  classical
  obtain ⟨ν, hfst, hsnd, hind, hne⟩ := hfull n hn (fullFieldLaw π) (fullFieldLaw π)
    (by simp) (by simp) (Set.subset_univ _) (Set.subset_univ _)
  let c₀ := exteriorCoupling_of_locallyMixing_visibleCoupling (hbox := hbox)
    (Classical.arbitrary X) (fullFieldLaw π) (fullFieldLaw π)
    (Set.subset_univ _) (Set.subset_univ _) ν hfst hsnd hind hne
  let c : ExteriorCoupling π π Set.univ (box n : Set V) (boxRate box ρ n) := by
    simpa only [paddedLaw_fullFieldLaw, fullFieldLaw_domain] using c₀
  let Q : Measure ((V → X) × (V → X)) := c.law
  let A₁ : Set ((V → X) × (V → X)) := Prod.fst ⁻¹' cylinder J F
  let B₁ : Set ((V → X) × (V → X)) := Prod.fst ⁻¹' cylinder I E
  let B₂ : Set ((V → X) × (V → X)) := Prod.snd ⁻¹' cylinder I E
  let bad : Set ((V → X) × (V → X)) :=
    ⋃ v : I, disagreementAt (A := X) (v : V)
  have hA : MeasurableSet (cylinder J F) :=
    MeasurableSet.cylinder (α := fun _ : V => X) J hF
  have hB : MeasurableSet (cylinder I E) :=
    MeasurableSet.cylinder (α := fun _ : V => X) I hE
  have hmarg₁ (U : Set (V → X)) (hU : MeasurableSet U) :
      Q.real (Prod.fst ⁻¹' U) = (π : Measure (V → X)).real U := by
    have hm := congrArg ProbabilityMeasure.toMeasure c.map_fst
    change Q.real (Prod.fst ⁻¹' U) = _
    rw [← map_measureReal_apply measurable_fst hU]
    exact congrArg (fun m : Measure (V → X) => m.real U) hm
  have hmarg₂ (U : Set (V → X)) (hU : MeasurableSet U) :
      Q.real (Prod.snd ⁻¹' U) = (π : Measure (V → X)).real U := by
    have hm := congrArg ProbabilityMeasure.toMeasure c.map_snd
    change Q.real (Prod.snd ⁻¹' U) = _
    rw [← map_measureReal_apply measurable_snd hU]
    exact congrArg (fun m : Measure (V → X) => m.real U) hm
  have hdist : dist (Q.real (A₁ ∩ B₁)) (Q.real (A₁ ∩ B₂)) ≤ Q.real bad := by
    rw [Real.dist_eq]
    refine (abs_measureReal_sub_le_measureReal_symmDiff (μ := Q)
      ((measurable_fst hA).inter (measurable_fst hB)).nullMeasurableSet
      ((measurable_fst hA).inter (measurable_snd hB)).nullMeasurableSet).trans ?_
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    by_cases hzbad : z ∈ bad
    · exact hzbad
    · exfalso
      have hagree (v : I) : z.1 (v : V) = z.2 (v : V) := by
        by_contra hne
        exact hzbad (Set.mem_iUnion.mpr ⟨v, hne⟩)
      have heq : I.restrict z.1 = I.restrict z.2 := funext hagree
      have hBiff : z.1 ∈ cylinder I E ↔ z.2 ∈ cylinder I E := by
        change I.restrict z.1 ∈ E ↔ I.restrict z.2 ∈ E
        rw [heq]
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_preimage] at hz
      tauto
  have hbad : Q.real bad ≤ (I.card : ℝ) * ρ (n - k) := by
    change Q.real (⋃ v : I, disagreementAt (A := X) (v : V)) ≤ _
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc
      _ ≤ ∑ _v : I, ρ (n - k) := by
        apply Finset.sum_le_sum
        intro v _hv
        exact (c.disagreement_le (v : V)).trans
          (boxRate_le_rate hbox hρ hkn (hIk v.property))
      _ = (I.card : ℝ) * ρ (n - k) := by simp
  rcases measurableSet_exterior_cylinder (box n : Set V) J hJn F hF with
    ⟨G, hG, hGA⟩
  let Xₙ : ((V → X) × (V → X)) → (↥(Set.univ \ (box n : Set V)) → X) :=
    fun z => exteriorRestriction (box n : Set V) z.1
  have hXT : Xₙ ⁻¹' G = A₁ := by
    ext z
    change exteriorRestriction (box n : Set V) z.1 ∈ G ↔ z.1 ∈ cylinder J F
    exact Set.ext_iff.mp hGA z.1
  have hfactor : Q.real (Xₙ ⁻¹' G ∩ B₂) = Q.real (Xₙ ⁻¹' G) * Q.real B₂ := by
    have h := c.independent.meas_inter
      (show MeasurableSet[MeasurableSpace.comap Xₙ inferInstance] (Xₙ ⁻¹' G) from
        ⟨G, hG, rfl⟩)
      (show MeasurableSet[MeasurableSpace.comap Prod.snd inferInstance] B₂ from
        ⟨cylinder I E, hB, rfl⟩)
    simpa only [Measure.real_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal h
  rw [hXT] at hfactor
  change dist ((π : Measure (V → X)).real (cylinder J F ∩ cylinder I E))
    (((π : Measure (V → X)).real (cylinder J F)) *
      ((π : Measure (V → X)).real (cylinder I E))) ≤ _
  rw [← hmarg₁ (cylinder J F ∩ cylinder I E) (hA.inter hB),
    ← hmarg₁ (cylinder J F) hA, ← hmarg₂ (cylinder I E) hB]
  change dist (Q.real (A₁ ∩ B₁)) (Q.real A₁ * Q.real B₂) ≤ _
  rw [← hfactor]
  exact hdist.trans hbad

private lemma exists_covering_box {V : Type*} {box : ℕ → Finset V}
    (hbox : Monotone box) (hcover : ∀ v, ∃ k, v ∈ box k) (I : Finset V) :
    ∃ k, I ⊆ box k := by
  classical
  let k : V → ℕ := fun v => Classical.choose (hcover v)
  refine ⟨I.sup k, ?_⟩
  intro v hv
  exact hbox (Finset.le_sup (f := k) hv) (Classical.choose_spec (hcover v))

private lemma exists_cylinder_symmDiff_lt {V X : Type*} [MeasurableSpace X]
    (π : ProbabilityMeasure (V → X)) {U : Set (V → X)} (hU : MeasurableSet U)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (I : Finset V) (E : Set (I → X)), MeasurableSet E ∧
      (π : Measure (V → X)) (cylinder I E ∆ U) < ε := by
  obtain ⟨B, hB, hBU⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := (π : Measure (V → X))) isSetRing_measurableCylinders
    (by
      refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
      intro s hs
      rw [Set.mem_singleton_iff] at hs
      subst s
      exact univ_mem_measurableCylinders _)
    generateFrom_measurableCylinders.symm hU hε
  rcases (mem_measurableCylinders B).mp hB with ⟨I, E, hE, rfl⟩
  exact ⟨I, E, hE, hBU⟩

private lemma dist_invariant_le_four_mul_cylinder_error [Finite X] [Nonempty X]
    [TopologicalSpace X] [DiscreteTopology X] [BorelSpace X]
    {ρ : ℕ → ℝ} (hρ : M7.RateFunction ρ)
    {π : ProbabilityMeasure (Lattice → X)}
    (hfull : M7.LocallyMixing (vertexBox 0) vertexBox_zero_mono
      ({fullFieldLaw π} : Set (M7.FieldLaw Lattice X)) ρ)
    (hstat : ∀ z : Lattice, MeasurePreserving (fieldTranslate z)
      (π : Measure (Lattice → X)) π)
    {U : Set (Lattice → X)} (hU : MeasurableSet U)
    (hinv : ∀ z : Lattice, fieldTranslate z ⁻¹' U = U)
    (I : Finset Lattice) {E : Set (I → X)} (hE : MeasurableSet E) :
    dist ((π : Measure (Lattice → X)).real U)
      (((π : Measure (Lattice → X)).real U) *
        ((π : Measure (Lattice → X)).real U)) ≤
      4 * (π : Measure (Lattice → X)).real (cylinder I E ∆ U) := by
  classical
  let B : Set (Lattice → X) := cylinder I E
  let z : ℕ → Lattice := fun n => escapingTranslate I n
  let J : ℕ → Finset Lattice := fun n => translatedSupport (z n) I
  let F : (n : ℕ) → Set (J n → X) := fun n => translatedCylinderBase (z n) I E
  let A : ℕ → Set (Lattice → X) := fun n => cylinder (J n) (F n)
  have hB : MeasurableSet B := MeasurableSet.cylinder (α := fun _ : Lattice => X) I hE
  have hA (n : ℕ) : MeasurableSet (A n) :=
    MeasurableSet.cylinder (α := fun _ : Lattice => X) (J n)
      (measurable_translatedCylinderBase (z n) I hE)
  have hApre (n : ℕ) : A n = fieldTranslate (z n) ⁻¹' B := by
    exact (preimage_fieldTranslate_cylinder (z n) I E).symm
  have hmassA (n : ℕ) : (π : Measure (Lattice → X)).real (A n) =
      (π : Measure (Lattice → X)).real B := by
    rw [hApre, ← map_measureReal_apply (measurable_fieldTranslate (z n)) hB,
      (hstat (z n)).map_eq]
  have hdiffA (n : ℕ) : (π : Measure (Lattice → X)).real (A n ∆ U) =
      (π : Measure (Lattice → X)).real (B ∆ U) := by
    have hset : A n ∆ U = fieldTranslate (z n) ⁻¹' (B ∆ U) := by
      calc
        A n ∆ U = (fieldTranslate (z n) ⁻¹' B) ∆ U := by rw [hApre]
        _ = (fieldTranslate (z n) ⁻¹' B) ∆ (fieldTranslate (z n) ⁻¹' U) := by
          rw [hinv (z n)]
        _ = fieldTranslate (z n) ⁻¹' (B ∆ U) := (Set.preimage_symmDiff B U).symm
    rw [hset, ← map_measureReal_apply (measurable_fieldTranslate (z n))
      (hB.symmDiff hU), (hstat (z n)).map_eq]
  let p : ℝ := (π : Measure (Lattice → X)).real U
  let b : ℝ := (π : Measure (Lattice → X)).real B
  let δ : ℝ := (π : Measure (Lattice → X)).real (B ∆ U)
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hb0 : 0 ≤ b := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hb1 : b ≤ 1 := measureReal_le_one
  have hδ0 : 0 ≤ δ := measureReal_nonneg
  have hpb : |p - b| ≤ δ := by
    have h := abs_measureReal_sub_le_measureReal_symmDiff
      (μ := (π : Measure (Lattice → X))) hU.nullMeasurableSet hB.nullMeasurableSet
    simpa only [p, b, δ, symmDiff_comm] using h
  have hprod : dist (b * b) (p * p) ≤ 2 * δ := by
    rw [Real.dist_eq, show b * b - p * p = (b - p) * (b + p) by ring, abs_mul]
    have hsum : |b + p| ≤ 2 := by
      rw [abs_of_nonneg (add_nonneg hb0 hp0)]
      linarith
    calc
      |b - p| * |b + p| ≤ δ * 2 := by
        have habs : |b - p| ≤ δ := by simpa only [abs_sub_comm] using hpb
        exact mul_le_mul habs hsum (abs_nonneg _) hδ0
      _ = 2 * δ := by ring
  obtain ⟨k, hIk⟩ := exists_covering_box vertexBox_zero_mono
    exists_vertexBox_cover_zero I
  have hbound : ∀ᶠ n in atTop,
      dist p (p * p) ≤ 4 * δ + (I.card : ℝ) * ρ (n - k) := by
    filter_upwards [eventually_ge_atTop (max 1 k)] with n hn
    have hmix : dist ((π : Measure (Lattice → X)).real (A n ∩ B))
        (((π : Measure (Lattice → X)).real (A n)) * b) ≤
        (I.card : ℝ) * ρ (n - k) := by
      have h := dist_separated_cylinders_le hρ hfull
        ((le_max_left 1 k).trans hn) ((le_max_right 1 k).trans hn)
        I (J n) hIk (by
          intro w hw
          exact not_mem_vertexBox_escapingTranslate I n w hw) hE
          (measurable_translatedCylinderBase (z n) I hE)
      exact h
    have hinter : dist p ((π : Measure (Lattice → X)).real (A n ∩ B)) ≤ 2 * δ := by
      rw [Real.dist_eq]
      calc
        |p - (π : Measure (Lattice → X)).real (A n ∩ B)| =
            |(π : Measure (Lattice → X)).real (U ∩ U) -
              (π : Measure (Lattice → X)).real (A n ∩ B)| := by simp only [p, inter_self]
        _ ≤ (π : Measure (Lattice → X)).real ((U ∩ U) ∆ (A n ∩ B)) :=
          abs_measureReal_sub_le_measureReal_symmDiff
            (hU.inter hU).nullMeasurableSet ((hA n).inter hB).nullMeasurableSet
        _ ≤ (π : Measure (Lattice → X)).real ((A n ∆ U) ∪ (B ∆ U)) := by
          refine measureReal_mono ?_ (measure_ne_top _ _)
          intro x hx
          simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hx ⊢
          tauto
        _ ≤ (π : Measure (Lattice → X)).real (A n ∆ U) +
            (π : Measure (Lattice → X)).real (B ∆ U) := measureReal_union_le _ _
        _ = 2 * δ := by rw [hdiffA]; dsimp [δ]; ring
    calc
      dist p (p * p) ≤ dist p (((π : Measure (Lattice → X)).real (A n)) * b) +
          dist ((((π : Measure (Lattice → X)).real (A n)) * b)) (p * p) :=
        dist_triangle _ _ _
      _ ≤ (2 * δ + (I.card : ℝ) * ρ (n - k)) + 2 * δ := by
        apply add_le_add
        · exact (dist_triangle p ((π : Measure (Lattice → X)).real (A n ∩ B))
            (((π : Measure (Lattice → X)).real (A n)) * b)).trans
              (add_le_add hinter hmix)
        · rw [hmassA]
          exact hprod
      _ = 4 * δ + (I.card : ℝ) * ρ (n - k) := by ring
  have hlim : Tendsto (fun n => 4 * δ + (I.card : ℝ) * ρ (n - k)) atTop
      (𝓝 (4 * δ)) := by
    have h := hρ.tendsto_zero.comp (tendsto_sub_atTop_nat k)
    simpa using (h.const_mul (I.card : ℝ)).const_add (4 * δ)
  exact ge_of_tendsto hlim hbound

/-- **Translation-invariant zero-one law.** Stationarity together with the
actual local-mixing coupling makes every measurable event invariant under all
lattice translations almost empty or almost full. -/
theorem measureReal_eq_zero_or_one_translationInvariant [Finite X] [Nonempty X]
    [TopologicalSpace X] [DiscreteTopology X] [BorelSpace X]
    {ρ : ℕ → ℝ} (hρ : M7.RateFunction ρ)
    {π : ProbabilityMeasure (Lattice → X)}
    (hfull : M7.LocallyMixing (vertexBox 0) vertexBox_zero_mono
      ({fullFieldLaw π} : Set (M7.FieldLaw Lattice X)) ρ)
    (hstat : ∀ z : Lattice, MeasurePreserving (fieldTranslate z)
      (π : Measure (Lattice → X)) π)
    {U : Set (Lattice → X)} (hU : MeasurableSet U)
    (hinv : ∀ z : Lattice, fieldTranslate z ⁻¹' U = U) :
    (π : Measure (Lattice → X)).real U = 0 ∨
      (π : Measure (Lattice → X)).real U = 1 := by
  let p : ℝ := (π : Measure (Lattice → X)).real U
  have hzero : dist p (p * p) = 0 := by
    by_contra hne
    have hpos : 0 < dist p (p * p) := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
    let η : ℝ := dist p (p * p) / 5
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨I, E, hE, hBU⟩ := exists_cylinder_symmDiff_lt π hU
      (ENNReal.ofReal_pos.mpr hη)
    have hd := dist_invariant_le_four_mul_cylinder_error hρ hfull hstat hU hinv I hE
    have hlt : (π : Measure (Lattice → X)).real (cylinder I E ∆ U) < η := by
      simpa only [Measure.real_def] using ENNReal.toReal_lt_of_lt_ofReal hBU
    dsimp [η] at hlt
    dsimp [p] at hd hpos hlt
    linarith
  have heq : p = p * p := dist_eq_zero.mp hzero
  have hfactor : p * (1 - p) = 0 := by
    calc
      p * (1 - p) = p - p * p := by ring
      _ = 0 := sub_eq_zero.mpr heq
  rcases mul_eq_zero.mp hfactor with hp | hp
  · exact Or.inl hp
  · exact Or.inr (by dsimp [p] at *; linarith)

/-- **Translation ergodicity of the actual large-diamond proper-colouring
limit.** Every measurable event fixed by every raw lattice translation has
probability zero or one. This is simultaneous group-action ergodicity; it does
not claim that each individual nonzero translation is itself an ergodic map. -/
theorem largeDiamond_measureReal_eq_zero_or_one_translationInvariant
    {ρ : ℕ → ℝ} (S : ProtectedHistoryTranslation.FiniteLocalMixingSourceInput ρ)
    (a₀ : ZMod 3) {μ : ProbabilityMeasure TorusLimit.M7.ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (T : Set TorusLimit.M7.ProperColoring) (hT : MeasurableSet T)
    (hTinv : ∀ z : Lattice, TorusLimit.M7.nativeColorTranslate z ⁻¹' T = T) :
    (μ : Measure TorusLimit.M7.ProperColoring).real T = 0 ∨
      (μ : Measure TorusLimit.M7.ProperColoring).real T = 1 := by
  obtain ⟨π, hπ⟩ := ProtectedHistoryTranslation.exists_largeDiamond_paddedLimit S a₀
  have hLM := locallyMixing_range_union_fullFieldLaw S.rate
    (ProtectedHistoryTranslation.locallyMixing_range_largeDiamondField S)
    ProtectedHistoryTranslation.largeDiamondField_exhausts a₀ hπ
  have hfull : M7.LocallyMixing (vertexBox 0) vertexBox_zero_mono
      ({fullFieldLaw π} : Set (M7.FieldLaw Lattice (ZMod 3))) ρ := by
    intro n hn p q hp hq hpD hqD
    simp only [Set.mem_singleton_iff] at hp hq
    subst p
    subst q
    exact hLM n hn (fullFieldLaw π) (fullFieldLaw π)
      (Or.inr (by simp)) (Or.inr (by simp)) hpD hqD
  have horig := ProtectedHistoryTranslation.rawLargeDiamond_tendsto_of_paddedLimit a₀ hπ
  have hμraw : Tendsto (fun n => (extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed).map measurable_subtype_coe.aemeasurable)
      atTop (𝓝 (μ.map measurable_subtype_coe.aemeasurable)) := by
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
      continuous_subtype_val
  have hπμ : π = μ.map measurable_subtype_coe.aemeasurable :=
    tendsto_nhds_unique horig hμraw
  have hstat : ∀ z : Lattice, MeasurePreserving (fieldTranslate z)
      (π : Measure (Lattice → ZMod 3)) π := by
    intro z
    have hcoe : MeasurePreserving (Subtype.val : TorusLimit.M7.ProperColoring → Lattice → ZMod 3)
        (μ : Measure TorusLimit.M7.ProperColoring) (π : Measure (Lattice → ZMod 3)) := by
      refine ⟨measurable_subtype_coe, ?_⟩
      exact congrArg ProbabilityMeasure.toMeasure hπμ.symm
    have hcomm : Semiconj (Subtype.val : TorusLimit.M7.ProperColoring → Lattice → ZMod 3)
        (TorusLimit.M7.nativeColorTranslate z) (fieldTranslate z) := by
      intro c
      rfl
    exact hcoe.of_semiconj
      (ProtectedHistoryTranslation.measurePreserving_nativeColorTranslate_of_largeDiamondLimit
        S z a₀ hμ) hcomm (measurable_fieldTranslate z)
  let rawEvent : Set (Lattice → ZMod 3) :=
    (Subtype.val : TorusLimit.M7.ProperColoring → Lattice → ZMod 3) '' T
  have hrawT : MeasurableSet rawEvent := by
    exact NativeColoringCoupling.properColoringEmbedding.measurableSet_image.mpr hT
  have hinv : ∀ z : Lattice, fieldTranslate z ⁻¹' rawEvent = rawEvent := by
    intro z
    ext f
    constructor
    · rintro ⟨c, hc, hcf⟩
      refine ⟨TorusLimit.M7.nativeColorTranslate (-z) c,
        (Set.ext_iff.mp (hTinv (-z)) c).mpr hc, ?_⟩
      funext v
      have hv := congrFun hcf (v - z)
      change c.1 (v - z) = f (v - z + z) at hv
      simpa [TorusLimit.M7.nativeColorTranslate, sub_eq_add_neg] using hv
    · rintro ⟨c, hc, rfl⟩
      exact ⟨TorusLimit.M7.nativeColorTranslate z c,
        (Set.ext_iff.mp (hTinv z) c).mpr hc, rfl⟩
  have h := measureReal_eq_zero_or_one_translationInvariant S.rate hfull hstat
    (U := rawEvent) hrawT hinv
  have hm : (π : Measure (Lattice → ZMod 3)).real rawEvent =
      (μ : Measure TorusLimit.M7.ProperColoring).real T := by
    rw [hπμ]
    change (Measure.map (Subtype.val : TorusLimit.M7.ProperColoring → Lattice → ZMod 3)
      (μ : Measure TorusLimit.M7.ProperColoring)).real rawEvent = _
    rw [map_measureReal_apply measurable_subtype_coe hrawT]
    exact congrArg (μ : Measure TorusLimit.M7.ProperColoring).real
      (Set.preimage_image_eq T Subtype.val_injective)
  rw [hm] at h
  exact h

/-- The accepted coherent-phase constructor supplies a concrete proper
large-diamond limit satisfying the simultaneous translation zero-one law. -/
theorem exists_largeDiamondLimit_translationInvariant
    {ρ : ℕ → ℝ} (S : ProtectedHistoryTranslation.FiniteLocalMixingSourceInput ρ)
    (a₀ : ZMod 3) :
    ∃ μ : ProbabilityMeasure TorusLimit.M7.ProperColoring,
      (Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) ∧
      ∀ (T : Set TorusLimit.M7.ProperColoring), MeasurableSet T →
        (∀ z : Lattice, TorusLimit.M7.nativeColorTranslate z ⁻¹' T = T) →
        (μ : Measure TorusLimit.M7.ProperColoring).real T = 0 ∨
          (μ : Measure TorusLimit.M7.ProperColoring).real T = 1 := by
  obtain ⟨μ, hμ, _hshift, _hdisintegration, _huniform⟩ :=
    ProtectedHistoryPhase.exists_largeDiamondLimit_coherentPhase S a₀
  exact ⟨μ, hμ, fun T hT hTinv =>
    largeDiamond_measureReal_eq_zero_or_one_translationInvariant S a₀ hμ T hT hTinv⟩

end

end SquareIce.RaySpinka.TranslationErgodicity
