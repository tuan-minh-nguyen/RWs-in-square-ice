import Mathlib.Probability.Independence.ZeroOne
import SquareIce.RaySpinka.Limit.ProtectedHistoryTranslation
import SquareIce.RaySpinka.Coupling.VisibleRestriction

set_option warningAsError true
set_option autoImplicit false

/-!
# Tail triviality of a locally mixing full-field limit

The local-mixing interface includes a coupling of the full-field limit with
itself. Its first exterior process is independent of the entire second field.
We use this literally to prove that events measurable outside every finite box
are independent of every fixed cylinder, and hence have probability zero or one.
No ergodicity, entropy, or target-law identification is assumed.
-/

open Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open TopologicalSpace Topology
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace SquareIce.RaySpinka.TailTriviality

open M7 LimitCoupling VisibleRestriction

noncomputable section

variable {V X : Type*} [MeasurableSpace X]

/-- The process of all coordinates outside `C` in a full field. -/
def exteriorRestriction (C : Set V) (f : V → X) : (↥(Set.univ \ C) → X) :=
  fun v => f v.1

lemma measurable_exteriorRestriction (C : Set V) :
    Measurable (exteriorRestriction (X := X) C) := by
  exact measurable_pi_lambda _ (fun v => measurable_pi_apply v.1)

/-- Exact measurability outside every member of a family of finite boxes. -/
def TailAcross (box : ℕ → Finset V) (T : Set (V → X)) : Prop :=
  ∀ n, MeasurableSet[MeasurableSpace.comap
    (exteriorRestriction (X := X) (box n : Set V)) inferInstance] T

lemma TailAcross.measurable {box : ℕ → Finset V} {T : Set (V → X)}
    (hT : TailAcross box T) : MeasurableSet T := by
  rcases hT 0 with ⟨F, hF, hFT⟩
  rw [← hFT]
  exact measurable_exteriorRestriction _ hF

private lemma dist_measureReal_le_of_agree_off
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s t u : Set Ω) (hst : s ⊆ t ∪ u) (hts : t ⊆ s ∪ u) :
    dist (μ.real s) (μ.real t) ≤ μ.real u := by
  have h₁ : μ.real s ≤ μ.real t + μ.real u :=
    (measureReal_mono hst).trans (measureReal_union_le _ _)
  have h₂ : μ.real t ≤ μ.real s + μ.real u :=
    (measureReal_mono hts).trans (measureReal_union_le _ _)
  have hu : 0 ≤ μ.real u := measureReal_nonneg
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

private lemma exists_box_cover_finset {box : ℕ → Finset V} (hbox : Monotone box)
    (hcover : ∀ v, ∃ k, v ∈ box k) (I : Finset V) : ∃ k, I ⊆ box k := by
  classical
  let k : V → ℕ := fun v => Classical.choose (hcover v)
  refine ⟨I.sup k, ?_⟩
  intro v hv
  exact hbox (Finset.le_sup (f := k) hv) (Classical.choose_spec (hcover v))

/-- At one exterior scale, a tail event and an `I`-cylinder factor up to the
union bound for disagreement on `I`. -/
private lemma dist_tail_cylinder_le [Countable V] [Finite X] [Nonempty X]
    [TopologicalSpace X] [DiscreteTopology X] [BorelSpace X]
    {box : ℕ → Finset V} {hbox : Monotone box} {ρ : ℕ → ℝ}
    (hρ : M7.RateFunction ρ) {π : ProbabilityMeasure (V → X)}
    (hfull : M7.LocallyMixing box hbox ({fullFieldLaw π} : Set (M7.FieldLaw V X)) ρ)
    {T : Set (V → X)} (hT : TailAcross box T)
    {I : Finset V} {E : Set (I → X)} (hE : MeasurableSet E)
    {k n : ℕ} (hIk : I ⊆ box k) (hn : 1 ≤ n) (hkn : k ≤ n) :
    dist ((π : Measure (V → X)).real (T ∩ cylinder I E))
      (((π : Measure (V → X)).real T) * ((π : Measure (V → X)).real (cylinder I E))) ≤
        (I.card : ℝ) * ρ (n - k) := by
  classical
  obtain ⟨ν, hfst, hsnd, hind, hne⟩ := hfull n hn (fullFieldLaw π) (fullFieldLaw π)
    (by simp) (by simp) (Set.subset_univ _) (Set.subset_univ _)
  let c₀ := exteriorCoupling_of_locallyMixing_visibleCoupling (hbox := hbox)
    (Classical.arbitrary X) (fullFieldLaw π) (fullFieldLaw π)
    (Set.subset_univ _) (Set.subset_univ _) ν hfst hsnd hind hne
  have c : ExteriorCoupling π π Set.univ (box n : Set V) (boxRate box ρ n) := by
    simpa only [paddedLaw_fullFieldLaw, fullFieldLaw_domain] using c₀
  let Q : Measure ((V → X) × (V → X)) := c.law
  let A₁ : Set ((V → X) × (V → X)) := Prod.fst ⁻¹' T
  let B₁ : Set ((V → X) × (V → X)) := Prod.fst ⁻¹' cylinder I E
  let B₂ : Set ((V → X) × (V → X)) := Prod.snd ⁻¹' cylinder I E
  let bad : Set ((V → X) × (V → X)) :=
    ⋃ v : I, disagreementAt (A := X) (v : V)
  have hA : MeasurableSet T := hT.measurable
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
    apply dist_measureReal_le_of_agree_off
    · intro z hz
      by_cases hzbad : z ∈ bad
      · exact Or.inr hzbad
      · have hagree (v : I) : z.1 (v : V) = z.2 (v : V) := by
          by_contra hne
          exact hzbad (Set.mem_iUnion.mpr ⟨v, hne⟩)
        have heq : I.restrict z.1 = I.restrict z.2 := funext hagree
        apply Or.inl
        refine ⟨hz.1, ?_⟩
        have hzB : z.1 ∈ cylinder I E := hz.2
        change I.restrict z.1 ∈ E at hzB
        change I.restrict z.2 ∈ E
        rwa [← heq]
    · intro z hz
      by_cases hzbad : z ∈ bad
      · exact Or.inr hzbad
      · have hagree (v : I) : z.1 (v : V) = z.2 (v : V) := by
          by_contra hne
          exact hzbad (Set.mem_iUnion.mpr ⟨v, hne⟩)
        have heq : I.restrict z.1 = I.restrict z.2 := funext hagree
        apply Or.inl
        refine ⟨hz.1, ?_⟩
        have hzB : z.2 ∈ cylinder I E := hz.2
        change I.restrict z.2 ∈ E at hzB
        change I.restrict z.1 ∈ E
        rwa [heq]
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
  rcases hT n with ⟨F, hF, hFT⟩
  let Xₙ : ((V → X) × (V → X)) → (↥(Set.univ \ (box n : Set V)) → X) :=
    fun z => exteriorRestriction (box n : Set V) z.1
  have hXT : Xₙ ⁻¹' F = A₁ := by
    ext z
    change exteriorRestriction (box n : Set V) z.1 ∈ F ↔ z.1 ∈ T
    exact Set.ext_iff.mp hFT z.1
  have hfactor : Q.real (Xₙ ⁻¹' F ∩ B₂) = Q.real (Xₙ ⁻¹' F) * Q.real B₂ := by
    have h := c.independent.meas_inter
      (show MeasurableSet[MeasurableSpace.comap Xₙ inferInstance] (Xₙ ⁻¹' F) from
        ⟨F, hF, rfl⟩)
      (show MeasurableSet[MeasurableSpace.comap Prod.snd inferInstance] B₂ from
        ⟨cylinder I E, hB, rfl⟩)
    simpa only [Measure.real_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal h
  rw [hXT] at hfactor
  change dist ((π : Measure (V → X)).real (T ∩ cylinder I E))
    (((π : Measure (V → X)).real T) * ((π : Measure (V → X)).real (cylinder I E))) ≤ _
  rw [← hmarg₁ (T ∩ cylinder I E) (hA.inter hB), ← hmarg₁ T hA, ← hmarg₂ _ hB]
  change dist (Q.real (A₁ ∩ B₁)) (Q.real A₁ * Q.real B₂) ≤ _
  rw [← hfactor]
  exact hdist.trans hbad

/-- A tail event is independent of every fixed measurable cylinder. -/
theorem measureReal_tail_inter_cylinder [Countable V] [Finite X] [Nonempty X]
    [TopologicalSpace X] [DiscreteTopology X] [BorelSpace X]
    {box : ℕ → Finset V} {hbox : Monotone box} {ρ : ℕ → ℝ}
    (hρ : M7.RateFunction ρ) (hcover : ∀ v, ∃ k, v ∈ box k)
    {π : ProbabilityMeasure (V → X)}
    (hfull : M7.LocallyMixing box hbox ({fullFieldLaw π} : Set (M7.FieldLaw V X)) ρ)
    {T : Set (V → X)} (hT : TailAcross box T)
    (I : Finset V) {E : Set (I → X)} (hE : MeasurableSet E) :
    (π : Measure (V → X)).real (T ∩ cylinder I E) =
      ((π : Measure (V → X)).real T) * ((π : Measure (V → X)).real (cylinder I E)) := by
  obtain ⟨k, hIk⟩ := exists_box_cover_finset hbox hcover I
  have hbound : ∀ᶠ n in atTop,
      dist ((π : Measure (V → X)).real (T ∩ cylinder I E))
        (((π : Measure (V → X)).real T) * ((π : Measure (V → X)).real (cylinder I E))) ≤
          (I.card : ℝ) * ρ (n - k) := by
    filter_upwards [eventually_ge_atTop (max 1 k)] with n hn
    exact dist_tail_cylinder_le hρ hfull hT hE hIk
      ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  have hlim : Tendsto (fun n => (I.card : ℝ) * ρ (n - k)) atTop (𝓝 0) := by
    have h := hρ.tendsto_zero.comp (tendsto_sub_atTop_nat k)
    simpa using h.const_mul (I.card : ℝ)
  have hd : dist ((π : Measure (V → X)).real (T ∩ cylinder I E))
      (((π : Measure (V → X)).real T) * ((π : Measure (V → X)).real (cylinder I E))) ≤ 0 :=
    ge_of_tendsto hlim hbound
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

/-- The product-algebra tail is trivial for a full-field law in its own
local-mixing family. -/
theorem measure_eq_zero_or_one_tail [Countable V] [Finite X] [Nonempty X]
    [TopologicalSpace X] [DiscreteTopology X] [BorelSpace X]
    {box : ℕ → Finset V} {hbox : Monotone box} {ρ : ℕ → ℝ}
    (hρ : M7.RateFunction ρ) (hcover : ∀ v, ∃ k, v ∈ box k)
    {π : ProbabilityMeasure (V → X)}
    (hfull : M7.LocallyMixing box hbox ({fullFieldLaw π} : Set (M7.FieldLaw V X)) ρ)
    {T : Set (V → X)} (hT : TailAcross box T) :
    (π : Measure (V → X)) T = 0 ∨ (π : Measure (V → X)) T = 1 := by
  classical
  have hA : MeasurableSet T := hT.measurable
  have hcyl : IndepSets {T} (measurableCylinders (fun _ : V => X))
      (π : Measure (V → X)) := by
    rw [IndepSets_iff]
    intro s t hs ht
    rw [Set.mem_singleton_iff] at hs
    subst s
    obtain ⟨I, E, hE, rfl⟩ := (mem_measurableCylinders _).mp ht
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    simpa only [Measure.real_def, ENNReal.toReal_mul] using
      measureReal_tail_inter_cylinder hρ hcover hfull hT I hE
  have hi : Indep (generateFrom {T})
      (generateFrom (measurableCylinders (fun _ : V => X))) (π : Measure (V → X)) :=
    IndepSets.indep' (by
      intro s hs
      rw [Set.mem_singleton_iff] at hs
      subst s
      exact hA) (fun _ ht => MeasurableSet.of_mem_measurableCylinders ht)
      (IsPiSystem.singleton T) isPiSystem_measurableCylinders hcyl
  rw [generateFrom_measurableCylinders] at hi
  have hle : MeasurableSpace.generateFrom {T} ≤
      (inferInstance : MeasurableSpace (V → X)) :=
    generateFrom_le (by
      intro s hs
      rw [Set.mem_singleton_iff] at hs
      subst s
      exact hA)
  have hiself : Indep (generateFrom {T}) (generateFrom {T}) (π : Measure (V → X)) :=
    indep_of_indep_of_le_right hi hle
  exact measure_eq_zero_or_one_of_indep_self hiself
    (measurableSet_generateFrom (Set.mem_singleton T))

/-- Real-probability form of the full-field tail zero-one law. -/
theorem measureReal_eq_zero_or_one_tail [Countable V] [Finite X] [Nonempty X]
    [TopologicalSpace X] [DiscreteTopology X] [BorelSpace X]
    {box : ℕ → Finset V} {hbox : Monotone box} {ρ : ℕ → ℝ}
    (hρ : M7.RateFunction ρ) (hcover : ∀ v, ∃ k, v ∈ box k)
    {π : ProbabilityMeasure (V → X)}
    (hfull : M7.LocallyMixing box hbox ({fullFieldLaw π} : Set (M7.FieldLaw V X)) ρ)
    {T : Set (V → X)} (hT : TailAcross box T) :
    (π : Measure (V → X)).real T = 0 ∨ (π : Measure (V → X)).real T = 1 := by
  rcases measure_eq_zero_or_one_tail hρ hcover hfull hT with h | h
  · exact Or.inl (congrArg ENNReal.toReal h)
  · exact Or.inr (congrArg ENNReal.toReal h)

end

end SquareIce.RaySpinka.TailTriviality

namespace SquareIce.RaySpinka.ProtectedHistoryTranslation

open SquareIce SquareIce.InfiniteVolume
open Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open TopologicalSpace Topology
open scoped BigOperators ENNReal ProbabilityTheory Topology
open M7 LimitCoupling VisibleRestriction TailTriviality

/-- The actual raw large-diamond limit has trivial product tail. -/
theorem largeDiamond_measureReal_eq_zero_or_one_tail {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun n => (largeDiamondField n).paddedLaw a₀) atTop (𝓝 π))
    {T : Set (Lattice → ZMod 3)}
    (hT : TailAcross (vertexBox 0) T) :
    (π : Measure (Lattice → ZMod 3)).real T = 0 ∨
      (π : Measure (Lattice → ZMod 3)).real T = 1 := by
  have hLM := locallyMixing_range_union_fullFieldLaw S.rate
    (locallyMixing_range_largeDiamondField S) largeDiamondField_exhausts a₀ hπ
  apply measureReal_eq_zero_or_one_tail (hbox := vertexBox_zero_mono)
    S.rate exists_vertexBox_cover_zero _ hT
  intro n hn p q hp hq hpD hqD
  simp only [Set.mem_singleton_iff] at hp hq
  subst p
  subst q
  exact hLM n hn (fullFieldLaw π) (fullFieldLaw π)
    (Or.inr (by simp)) (Or.inr (by simp)) hpD hqD

end SquareIce.RaySpinka.ProtectedHistoryTranslation
