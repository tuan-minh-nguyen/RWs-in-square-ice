import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Independence.Basic

/-!
# Ray–Spinka local mixing: the measure-limit half

This module keeps the asymmetric restriction in Definition 2.1 literal.  It
proves the union-bound comparison of finite marginals and constructs a genuine
probability law on the whole configuration space.  The extension of the two
ordered-pair independence assertions to that limit is deliberately not part of
this module's scope.

The padding used below is only a bookkeeping device for laws on varying
subsets: it does not change any marginal on the original domain.
-/

open Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open TopologicalSpace Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace SquareIce.RaySpinka.M7

noncomputable section

variable {V A : Type*}

/-- A probability law for configurations on one (possibly infinite) subset of
`V`.  The visible coordinates are exactly `domain`; no ambient coordinates are
added to the source law. -/
structure FieldLaw (V A : Type*) [MeasurableSpace A] where
  domain : Set V
  law : ProbabilityMeasure (domain → A)

namespace FieldLaw

variable [MeasurableSpace A]

/-- The exact restriction `f|D\box` used on the left of the asymmetric
independence assertion in Ray–Spinka Definition 2.1. -/
def outsideRestriction (p : FieldLaw V A) (s : Finset V) :
    (p.domain → A) → (↥(p.domain \ (s : Set V)) → A) :=
  fun f x => f ⟨x, x.property.1⟩

lemma measurable_outsideRestriction (p : FieldLaw V A) (s : Finset V) :
    Measurable (p.outsideRestriction s) := by
  apply measurable_pi_lambda
  intro x
  exact measurable_pi_apply (⟨x, x.property.1⟩ : p.domain)

/-- Restriction to a finite set contained in the visible domain. -/
def restriction {p : FieldLaw V A} {I : Finset V} (hID : (I : Set V) ⊆ p.domain) :
    (p.domain → A) → (I → A) :=
  fun f x => f ⟨x, hID x.property⟩

lemma measurable_restriction {p : FieldLaw V A} {I : Finset V}
    (hID : (I : Set V) ⊆ p.domain) : Measurable (restriction hID) := by
  apply measurable_pi_lambda
  intro x
  exact measurable_pi_apply (⟨x, hID x.property⟩ : p.domain)

/-- Extend a partial configuration by a fixed letter outside its domain. -/
def pad (a₀ : A) (p : FieldLaw V A) : (p.domain → A) → (V → A) := by
  classical
  exact fun f v => if hv : v ∈ p.domain then f ⟨v, hv⟩ else a₀

lemma measurable_pad (a₀ : A) (p : FieldLaw V A) :
    Measurable (p.pad a₀) := by
  classical
  apply measurable_pi_lambda
  intro v
  by_cases hv : v ∈ p.domain
  · simpa only [pad, hv, dif_pos] using
      (measurable_pi_apply (⟨v, hv⟩ : p.domain) :
        Measurable fun f : p.domain → A => f ⟨v, hv⟩)
  · simp [pad, hv]

/-- The padded law on all ambient coordinates. -/
noncomputable def paddedLaw (a₀ : A) (p : FieldLaw V A) :
    ProbabilityMeasure (V → A) :=
  ProbabilityMeasure.map p.law (p.measurable_pad a₀).aemeasurable

@[simp] lemma paddedLaw_toMeasure (a₀ : A) (p : FieldLaw V A) :
    (p.paddedLaw a₀ : Measure (V → A)) = p.law.toMeasure.map (p.pad a₀) := rfl

lemma pad_restriction (a₀ : A) {p : FieldLaw V A} {I : Finset V}
    (hID : (I : Set V) ⊆ p.domain) (f : p.domain → A) :
    I.restrict (p.pad a₀ f) = restriction hID f := by
  funext x
  simp [pad, restriction, hID x.property]

/-- The actual finite-dimensional marginal on `I`. -/
noncomputable def marginal {p : FieldLaw V A} {I : Finset V}
    (hID : (I : Set V) ⊆ p.domain) : ProbabilityMeasure (I → A) :=
  ProbabilityMeasure.map p.law (measurable_restriction hID).aemeasurable

@[simp] lemma marginal_toMeasure {p : FieldLaw V A} {I : Finset V}
    (hID : (I : Set V) ⊆ p.domain) :
    (marginal hID : Measure (I → A)) =
      p.law.toMeasure.map (restriction hID) := rfl

/-- Restriction of an already ambient law to a finite set. -/
noncomputable def ambientMarginal (π : ProbabilityMeasure (V → A)) (I : Finset V) :
    ProbabilityMeasure (I → A) :=
  ProbabilityMeasure.map π (Finset.measurable_restrict I).aemeasurable

@[simp] lemma ambientMarginal_toMeasure (π : ProbabilityMeasure (V → A))
    (I : Finset V) : (ambientMarginal π I : Measure (I → A)) =
      π.toMeasure.map I.restrict := rfl

lemma ambientMarginal_paddedLaw (a₀ : A) {p : FieldLaw V A} {I : Finset V}
    (hID : (I : Set V) ⊆ p.domain) :
    ambientMarginal (p.paddedLaw a₀) I = p.marginal hID := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ambientMarginal_toMeasure, paddedLaw_toMeasure, marginal_toMeasure]
  rw [Measure.map_map (Finset.measurable_restrict I) (p.measurable_pad a₀)]
  congr 1
  funext f
  exact pad_restriction a₀ hID f

lemma preimage_cylinder_pad (a₀ : A) {p : FieldLaw V A} {I : Finset V}
    (hID : (I : Set V) ⊆ p.domain) (E : Set (I → A)) :
    p.pad a₀ ⁻¹' cylinder I E = restriction hID ⁻¹' E := by
  ext f
  change I.restrict (p.pad a₀ f) ∈ E ↔ restriction hID f ∈ E
  rw [pad_restriction a₀ hID]

lemma paddedLaw_cylinder_real (a₀ : A) {p : FieldLaw V A} {I : Finset V}
    (hID : (I : Set V) ⊆ p.domain) (E : Set (I → A)) (hE : MeasurableSet E) :
    (p.paddedLaw a₀ : Measure (V → A)).real (cylinder I E) =
      (p.marginal hID : Measure (I → A)).real E := by
  simp only [paddedLaw_toMeasure, marginal_toMeasure, Measure.real_def]
  rw [Measure.map_apply (p.measurable_pad a₀) (hE.cylinder I),
    preimage_cylinder_pad, Measure.map_apply (measurable_restriction hID) hE]

end FieldLaw

/-- A rate function, exactly as in Section 2: nonnegative, decreasing and
converging to zero. -/
structure RateFunction (ρ : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ ρ n
  nonincreasing : ∀ {m n : ℕ}, m ≤ n → ρ n ≤ ρ m
  tendsto_zero : Tendsto ρ atTop (𝓝 0)

/-- The literal asymmetric local-mixing condition.  In particular, the first
coordinate restricted to `D \ box n` is independent of the *whole second
configuration*, not of a symmetrized exterior restriction of it. -/
def LocallyMixing [MeasurableSpace A] (box : ℕ → Finset V)
    (hbox : Monotone box) (M : Set (FieldLaw V A)) (ρ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ p q : FieldLaw V A, p ∈ M → q ∈ M →
    (hp : (box n : Set V) ⊆ p.domain) → (hq : (box n : Set V) ⊆ q.domain) →
    ∃ ν : ProbabilityMeasure ((p.domain → A) × (q.domain → A)),
      (ν : Measure ((p.domain → A) × (q.domain → A))).map Prod.fst = p.law.toMeasure ∧
      (ν : Measure ((p.domain → A) × (q.domain → A))).map Prod.snd = q.law.toMeasure ∧
      IndepFun (fun z => p.outsideRestriction (box n) z.1) Prod.snd
        (ν : Measure ((p.domain → A) × (q.domain → A))) ∧
      ∀ (k : ℕ) (hk : k ≤ n) (v : V) (hv : v ∈ box k),
        (ν : Measure ((p.domain → A) × (q.domain → A))).real
          {z : (p.domain → A) × (q.domain → A) |
            z.1 ⟨v, hp (hbox hk hv)⟩ ≠ z.2 ⟨v, hq (hbox hk hv)⟩} ≤ ρ (n - k)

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

/-- The union-bound half of Proposition 2.2, stated for every measurable event
of the finite marginal.  This is the total-variation bound in its elementary
`sup_{E} |μ(E)-ν(E)|` form; the right side is exactly `|Λ_k|ρ(n-k)`. -/
theorem locallyMixing_dist_marginal_real [MeasurableSpace A]
    {box : ℕ → Finset V} {hbox : Monotone box}
    {M : Set (FieldLaw V A)} {ρ : ℕ → ℝ}
    (hLM : LocallyMixing box hbox M ρ)
    {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n)
    (I : Finset V) (hIk : I ⊆ box k)
    (p q : FieldLaw V A) (hpM : p ∈ M) (hqM : q ∈ M)
    (hp : (box n : Set V) ⊆ p.domain) (hq : (box n : Set V) ⊆ q.domain)
    (E : Set (I → A)) (hE : MeasurableSet E) :
    dist ((p.marginal (fun _ hv => hp (hbox hkn (hIk hv))) : Measure (I → A)).real E)
      ((q.marginal (fun _ hv => hq (hbox hkn (hIk hv))) : Measure (I → A)).real E) ≤
        (I).card * ρ (n - k) := by
  classical
  let hpK : (I : Set V) ⊆ p.domain := fun _ hv => hp (hbox hkn (hIk hv))
  let hqK : (I : Set V) ⊆ q.domain := fun _ hv => hq (hbox hkn (hIk hv))
  obtain ⟨ν, hfst, hsnd, -, hne⟩ := hLM n hn p q hpM hqM hp hq
  let rp : ((p.domain → A) × (q.domain → A)) → (I → A) :=
    fun z => FieldLaw.restriction hpK z.1
  let rq : ((p.domain → A) × (q.domain → A)) → (I → A) :=
    fun z => FieldLaw.restriction hqK z.2
  let bad : Set ((p.domain → A) × (q.domain → A)) := {z | rp z ≠ rq z}
  have hbad : bad = ⋃ v : I,
      {z : (p.domain → A) × (q.domain → A) |
        z.1 ⟨(v : V), hpK v.property⟩ ≠ z.2 ⟨(v : V), hqK v.property⟩} := by
    ext z
    simp only [bad, rp, rq, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hz
      rw [Function.ne_iff] at hz
      obtain ⟨v, hv⟩ := hz
      exact ⟨v, hv⟩
    · rintro ⟨v, hz⟩
      rw [Function.ne_iff]
      exact ⟨v, hz⟩
  have hdist : dist
      ((ν : Measure ((p.domain → A) × (q.domain → A))).real (rp ⁻¹' E))
      ((ν : Measure ((p.domain → A) × (q.domain → A))).real (rq ⁻¹' E)) ≤
        (ν : Measure ((p.domain → A) × (q.domain → A))).real bad := by
    apply dist_measureReal_le_of_agree_off
    · intro z hz
      by_cases hzb : z ∈ bad
      · exact Or.inr hzb
      · have heq : rp z = rq z := by
          simpa only [bad, Set.mem_ofPred_eq, not_not] using hzb
        exact Or.inl (show rq z ∈ E from heq ▸ hz)
    · intro z hz
      by_cases hzb : z ∈ bad
      · exact Or.inr hzb
      · have heq : rp z = rq z := by
          simpa only [bad, Set.mem_ofPred_eq, not_not] using hzb
        exact Or.inl (show rp z ∈ E from heq.symm ▸ hz)
  have hpmap : (ν : Measure ((p.domain → A) × (q.domain → A))).map rp =
      (p.marginal hpK : Measure (I → A)) := by
    calc
      _ = ((ν : Measure ((p.domain → A) × (q.domain → A))).map Prod.fst).map
          (FieldLaw.restriction hpK) := by
        rw [Measure.map_map (FieldLaw.measurable_restriction hpK) measurable_fst]
        rfl
      _ = _ := by rw [hfst]; rfl
  have hqmap : (ν : Measure ((p.domain → A) × (q.domain → A))).map rq =
      (q.marginal hqK : Measure (I → A)) := by
    calc
      _ = ((ν : Measure ((p.domain → A) × (q.domain → A))).map Prod.snd).map
          (FieldLaw.restriction hqK) := by
        rw [Measure.map_map (FieldLaw.measurable_restriction hqK) measurable_snd]
        rfl
      _ = _ := by rw [hsnd]; rfl
  have hrp : Measurable rp :=
    (FieldLaw.measurable_restriction hpK).comp measurable_fst
  have hrq : Measurable rq :=
    (FieldLaw.measurable_restriction hqK).comp measurable_snd
  have hrealp : (p.marginal hpK : Measure (I → A)).real E =
      (ν : Measure ((p.domain → A) × (q.domain → A))).real (rp ⁻¹' E) := by
    simp only [Measure.real_def, ← hpmap]
    rw [Measure.map_apply hrp hE]
  have hrealq : (q.marginal hqK : Measure (I → A)).real E =
      (ν : Measure ((p.domain → A) × (q.domain → A))).real (rq ⁻¹' E) := by
    simp only [Measure.real_def, ← hqmap]
    rw [Measure.map_apply hrq hE]
  rw [hrealp, hrealq]
  refine hdist.trans ?_
  rw [hbad]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _v : I, ρ (n - k) := by
      apply Finset.sum_le_sum
      intro v _hv
      exact hne k hkn v (hIk v.property)
    _ = (I).card * ρ (n - k) := by simp

private lemma eventually_finset_domain [MeasurableSpace A]
    {μ : ℕ → FieldLaw V A} (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain)
    (s : Finset V) : ∀ᶠ i in atTop, (s : Set V) ⊆ (μ i).domain := by
  filter_upwards [(Finset.eventually_all s).2 (fun v _hv => hD v)] with i hi
  exact fun _v hv => hi _ hv

private lemma exists_box_cover {box : ℕ → Finset V} (hbox : Monotone box)
    (hcover : ∀ v : V, ∃ k, v ∈ box k) (I : Finset V) :
    ∃ k, (I : Set V) ⊆ box k := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert v I hv ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨m, hm⟩ := hcover v
    refine ⟨max m k, ?_⟩
    intro x hx
    have hx' : x = v ∨ x ∈ I := by simpa using hx
    rcases hx' with rfl | hxI
    · exact hbox (le_max_left _ _) hm
    · exact hbox (le_max_right _ _) (hk hxI)

/-- Every fixed cylinder probability is Cauchy along an exhausting locally
mixing sequence.  Its approximating values are actual probabilities of the
same visible cylinder under the padded original law. -/
theorem cauchySeq_paddedLaw_cylinder_real [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A]
    {box : ℕ → Finset V} {hbox : Monotone box} {ρ : ℕ → ℝ}
    (hρ : RateFunction ρ) (hcover : ∀ v : V, ∃ k, v ∈ box k)
    (μ : ℕ → FieldLaw V A) (hLM : LocallyMixing box hbox (Set.range μ) ρ)
    (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain)
    (a₀ : A) {I : Finset V} (E : Set (I → A)) :
    CauchySeq (fun i =>
      ((μ i).paddedLaw a₀ : Measure (V → A)).real (cylinder I E)) := by
  classical
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ : ℝ := ε / ((I.card : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hρ.tendsto_zero δ hδ
  obtain ⟨k, hIk⟩ := exists_box_cover hbox hcover I
  let r : ℕ := max N 1
  let n : ℕ := k + r
  have hn : 1 ≤ n := by dsimp [n, r]; omega
  have hkn : k ≤ n := by dsimp [n]; omega
  have hrN : N ≤ n - k := by dsimp [n, r]; omega
  have hρsmall : ρ (n - k) < δ := by
    have hdist := hN (n - k) hrN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ.nonneg _)] at hdist
    exact hdist
  have hev : ∀ᶠ i in atTop, (box n : Set V) ⊆ (μ i).domain :=
    eventually_finset_domain hD (box n)
  obtain ⟨R, hR⟩ := eventually_atTop.1 hev
  refine ⟨R, fun i hi j hj => ?_⟩
  have hpi : (box n : Set V) ⊆ (μ i).domain := hR i hi
  have hpj : (box n : Set V) ⊆ (μ j).domain := hR j hj
  let hpiI : (I : Set V) ⊆ (μ i).domain := fun _ hv => hpi (hbox hkn (hIk hv))
  let hpjI : (I : Set V) ⊆ (μ j).domain := fun _ hv => hpj (hbox hkn (hIk hv))
  rw [FieldLaw.paddedLaw_cylinder_real a₀ hpiI E MeasurableSet.of_discrete,
    FieldLaw.paddedLaw_cylinder_real a₀ hpjI E MeasurableSet.of_discrete]
  refine (locallyMixing_dist_marginal_real hLM hn hkn I hIk (μ i) (μ j)
    ⟨i, rfl⟩ ⟨j, rfl⟩ hpi hpj E MeasurableSet.of_discrete).trans_lt ?_
  calc
    (I.card : ℝ) * ρ (n - k) ≤ (I.card : ℝ) * δ := by
      exact mul_le_mul_of_nonneg_left hρsmall.le (Nat.cast_nonneg _)
    _ < ((I.card : ℝ) + 1) * δ := by nlinarith
    _ = ε := by dsimp [δ]; field_simp

private lemma tendsto_cylinder_real_of_mapClusterPt [Countable V] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {μ : ℕ → FieldLaw V A} (a₀ : A) {I : Finset V} {E : Set (I → A)}
    (hc : CauchySeq (fun i =>
      ((μ i).paddedLaw a₀ : Measure (V → A)).real (cylinder I E)))
    {ν : ProbabilityMeasure (V → A)}
    (hν : MapClusterPt ν atTop (fun i => (μ i).paddedLaw a₀)) :
    Tendsto (fun i => ((μ i).paddedLaw a₀ : Measure (V → A)).real (cylinder I E))
      atTop (𝓝 ((ν : Measure (V → A)).real (cylinder I E))) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨ψ, hψν, hψtop⟩ := hν.exists_seq_tendsto
  have hclopen : IsClopen (cylinder (ι := V) (α := fun _ => A) I E) := by
    change IsClopen ((I.restrict (π := fun _ : V => A)) ⁻¹' E)
    exact (isClopen_discrete E).preimage (Finset.continuous_restrict I)
  have hweak' := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hψν)
    (BoundedContinuousFunction.indicator (cylinder I E) hclopen)
  have hweak : Tendsto (fun n =>
      (((μ (ψ n)).paddedLaw a₀ : Measure (V → A)).real (cylinder I E))) atTop
      (𝓝 ((ν : Measure (V → A)).real (cylinder I E))) := by
    simpa only [Function.comp_def, BoundedContinuousFunction.indicator_apply,
      Pi.one_apply, integral_indicator_one hclopen.1.measurableSet] using hweak'
  have hEq : (ν : Measure (V → A)).real (cylinder I E) = L :=
    tendsto_nhds_unique hweak (hL.comp hψtop)
  simpa only [hEq] using hL

/-- The sequence of padded laws has a weak limit in the actual topology of
weak convergence of probability measures. -/
theorem exists_probabilityMeasure_tendsto_paddedLaw [Countable V] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {box : ℕ → Finset V} {hbox : Monotone box} {ρ : ℕ → ℝ}
    (hρ : RateFunction ρ) (hcover : ∀ v : V, ∃ k, v ∈ box k)
    (μ : ℕ → FieldLaw V A) (hLM : LocallyMixing box hbox (Set.range μ) ρ)
    (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain) (a₀ : A) :
    ∃ π : ProbabilityMeasure (V → A),
      Tendsto (fun i => (μ i).paddedLaw a₀) atTop (𝓝 π) := by
  classical
  obtain ⟨π, -, hπ⟩ := (isCompact_univ :
    IsCompact (Set.univ : Set (ProbabilityMeasure (V → A)))).exists_mapClusterPt
      (f := atTop) (u := fun i => (μ i).paddedLaw a₀) (by simp)
  refine ⟨π, tendsto_nhds_of_unique_mapClusterPt ?_⟩
  intro ν hν
  have hcy (τ : ProbabilityMeasure (V → A))
      (hτ : MapClusterPt τ atTop (fun i => (μ i).paddedLaw a₀))
      (I : Finset V) (E : Set (I → A)) :
      Tendsto (fun i => ((μ i).paddedLaw a₀ : Measure (V → A)).real (cylinder I E))
        atTop (𝓝 ((τ : Measure (V → A)).real (cylinder I E))) := by
    exact tendsto_cylinder_real_of_mapClusterPt a₀
      (cauchySeq_paddedLaw_cylinder_real hρ hcover μ hLM hD a₀ E) hτ
  apply ProbabilityMeasure.toMeasure_injective
  refine MeasureTheory.ext_of_generate_finite (measurableCylinders (fun _ : V => A))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro C hC
    obtain ⟨I, E, hE, rfl⟩ := (mem_measurableCylinders _).mp hC
    apply (measureReal_eq_measureReal_iff).mp
    exact tendsto_nhds_unique (hcy ν hν I E) (hcy π hπ I E)
  · simp

private lemma tendsto_paddedLaw_real_cylinder_of_tendsto [Countable V] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {μ : ℕ → FieldLaw V A} (a₀ : A) {π : ProbabilityMeasure (V → A)}
    (hπ : Tendsto (fun i => (μ i).paddedLaw a₀) atTop (𝓝 π))
    {I : Finset V} (E : Set (I → A)) :
    Tendsto (fun i => ((μ i).paddedLaw a₀ : Measure (V → A)).real (cylinder I E))
      atTop (𝓝 ((π : Measure (V → A)).real (cylinder I E))) := by
  have hclopen : IsClopen (cylinder (ι := V) (α := fun _ => A) I E) := by
    change IsClopen ((I.restrict (π := fun _ : V => A)) ⁻¹' E)
    exact (isClopen_discrete E).preimage (Finset.continuous_restrict I)
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hπ)
    (BoundedContinuousFunction.indicator (cylinder I E) hclopen)
  simpa only [Function.comp_def, BoundedContinuousFunction.indicator_apply,
    Pi.one_apply, integral_indicator_one hclopen.1.measurableSet] using hweak

/-- The artifact-free limit: changing the arbitrary letter used to pad the
partial approximants cannot change their limiting probability law. -/
theorem eq_of_tendsto_paddedLaw [Countable V] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {μ : ℕ → FieldLaw V A}
    (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain)
    (a₀ a₁ : A) {π₀ π₁ : ProbabilityMeasure (V → A)}
    (hπ₀ : Tendsto (fun i => (μ i).paddedLaw a₀) atTop (𝓝 π₀))
    (hπ₁ : Tendsto (fun i => (μ i).paddedLaw a₁) atTop (𝓝 π₁)) :
    π₀ = π₁ := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  refine MeasureTheory.ext_of_generate_finite (measurableCylinders (fun _ : V => A))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro C hC
    obtain ⟨I, E, hE, rfl⟩ := (mem_measurableCylinders _).mp hC
    apply (measureReal_eq_measureReal_iff).mp
    have hev : (fun i =>
        ((μ i).paddedLaw a₀ : Measure (V → A)).real (cylinder I E)) =ᶠ[atTop]
        (fun i => ((μ i).paddedLaw a₁ : Measure (V → A)).real (cylinder I E)) := by
      filter_upwards [eventually_finset_domain hD I] with i hi
      rw [FieldLaw.paddedLaw_cylinder_real a₀ hi E MeasurableSet.of_discrete,
        FieldLaw.paddedLaw_cylinder_real a₁ hi E MeasurableSet.of_discrete]
    exact tendsto_nhds_unique
      ((tendsto_paddedLaw_real_cylinder_of_tendsto a₀ hπ₀ E).congr' hev)
      (tendsto_paddedLaw_real_cylinder_of_tendsto a₁ hπ₁ E)
  · simp

/-- The measure-limit half of Proposition 2.2 in one package.  The same full
probability measure is the weak limit for *every* choice of padding letter. -/
theorem exists_probabilityMeasure_tendsto_all_padding [Countable V] [Finite A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {box : ℕ → Finset V} {hbox : Monotone box} {ρ : ℕ → ℝ}
    (hρ : RateFunction ρ) (hcover : ∀ v : V, ∃ k, v ∈ box k)
    (μ : ℕ → FieldLaw V A) (hLM : LocallyMixing box hbox (Set.range μ) ρ)
    (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain) :
    ∃ π : ProbabilityMeasure (V → A), ∀ a₀ : A,
      Tendsto (fun i => (μ i).paddedLaw a₀) atTop (𝓝 π) := by
  classical
  let a₀ : A := Classical.choice (inferInstance : Nonempty A)
  obtain ⟨π, hπ⟩ := exists_probabilityMeasure_tendsto_paddedLaw
    hρ hcover μ hLM hD a₀
  refine ⟨π, fun a₁ => ?_⟩
  obtain ⟨π₁, hπ₁⟩ := exists_probabilityMeasure_tendsto_paddedLaw
    hρ hcover μ hLM hD a₁
  have heq : π₁ = π := eq_of_tendsto_paddedLaw hD a₁ a₀ hπ₁ hπ
  rwa [heq] at hπ₁

/-- Weak convergence pushes forward to every finite coordinate restriction. -/
theorem tendsto_ambientMarginal_paddedLaw [Countable V] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {μ : ℕ → FieldLaw V A} (a₀ : A) {π : ProbabilityMeasure (V → A)}
    (hπ : Tendsto (fun i => (μ i).paddedLaw a₀) atTop (𝓝 π))
    (I : Finset V) :
    Tendsto (fun i => FieldLaw.ambientMarginal ((μ i).paddedLaw a₀) I) atTop
      (𝓝 (FieldLaw.ambientMarginal π I)) := by
  unfold FieldLaw.ambientMarginal
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hπ
    (Finset.continuous_restrict I)

/-- On the eventual domain where an original finite marginal exists, the
ambient marginal of the padded law is exactly that original marginal. -/
theorem eventually_ambientMarginal_paddedLaw_eq_original [MeasurableSpace A]
    {μ : ℕ → FieldLaw V A}
    (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain)
    (a₀ : A) (I : Finset V) :
    ∀ᶠ i in atTop, ∃ hi : (I : Set V) ⊆ (μ i).domain,
      FieldLaw.ambientMarginal ((μ i).paddedLaw a₀) I = (μ i).marginal hi := by
  filter_upwards [eventually_finset_domain hD I] with i hi
  exact ⟨hi, FieldLaw.ambientMarginal_paddedLaw a₀ hi⟩

/-- The limiting full law together with convergence of all its finite
marginals, for every padding convention. -/
theorem exists_probabilityMeasure_limit_with_marginals [Countable V] [Finite A]
    [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {box : ℕ → Finset V} {hbox : Monotone box} {ρ : ℕ → ℝ}
    (hρ : RateFunction ρ) (hcover : ∀ v : V, ∃ k, v ∈ box k)
    (μ : ℕ → FieldLaw V A) (hLM : LocallyMixing box hbox (Set.range μ) ρ)
    (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain) :
    ∃ π : ProbabilityMeasure (V → A),
      (∀ a₀ : A, Tendsto (fun i => (μ i).paddedLaw a₀) atTop (𝓝 π)) ∧
      ∀ a₀ : A, ∀ I : Finset V,
        Tendsto (fun i => FieldLaw.ambientMarginal ((μ i).paddedLaw a₀) I) atTop
          (𝓝 (FieldLaw.ambientMarginal π I)) := by
  obtain ⟨π, hπ⟩ := exists_probabilityMeasure_tendsto_all_padding hρ hcover μ hLM hD
  exact ⟨π, hπ, fun a₀ I => tendsto_ambientMarginal_paddedLaw a₀ (hπ a₀) I⟩

/-- The source box `[-n,n]^d ∩ Z^d`, represented without quotienting or
translating its `Fin d → Z` coordinates. -/
noncomputable def integerBox (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) (n : ℤ)

@[simp] lemma mem_integerBox {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ integerBox d n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ (n : ℤ) := by
  simp [integerBox, Finset.mem_Icc]

lemma integerBox_mono (d : ℕ) : Monotone (integerBox d) := by
  intro m n hmn x hx
  have hmn' : (m : ℤ) ≤ (n : ℤ) := Nat.cast_le.mpr hmn
  rw [mem_integerBox] at hx ⊢
  intro i
  exact ⟨(neg_le_neg hmn').trans (hx i).1, (hx i).2.trans hmn'⟩

lemma exists_integerBox_cover (d : ℕ) (x : Fin d → ℤ) :
    ∃ n, x ∈ integerBox d n := by
  classical
  let n : ℕ := Finset.univ.sup fun i => (x i).natAbs
  refine ⟨n, mem_integerBox.2 fun i => ?_⟩
  have hnN : (x i).natAbs ≤ n := by
    exact Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)
  have hn : ((x i).natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hnN
  have habs : |x i| ≤ (n : ℤ) := by simpa only [Int.natCast_natAbs] using hn
  exact ⟨(neg_le_neg habs).trans (neg_abs_le _), (le_abs_self _).trans habs⟩

@[simp] lemma card_integerBox (d n : ℕ) :
    (integerBox d n).card = (2 * n + 1) ^ d := by
  classical
  simp [integerBox, Fintype.card_piFinset, Int.card_Icc]
  congr 1
  omega

/-- The finite-marginal comparison specialized to the literal lattice boxes. -/
theorem locallyMixing_dist_integerBox_marginal_real [MeasurableSpace A]
    {d : ℕ} {M : Set (FieldLaw (Fin d → ℤ) A)} {ρ : ℕ → ℝ}
    (hLM : LocallyMixing (integerBox d) (integerBox_mono d) M ρ)
    {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n)
    (p q : FieldLaw (Fin d → ℤ) A) (hpM : p ∈ M) (hqM : q ∈ M)
    (hp : (integerBox d n : Set (Fin d → ℤ)) ⊆ p.domain)
    (hq : (integerBox d n : Set (Fin d → ℤ)) ⊆ q.domain)
    (E : Set (integerBox d k → A)) (hE : MeasurableSet E) :
    dist ((p.marginal (fun _ hv => hp (integerBox_mono d hkn hv)) :
        Measure (integerBox d k → A)).real E)
      ((q.marginal (fun _ hv => hq (integerBox_mono d hkn hv)) :
        Measure (integerBox d k → A)).real E) ≤
        ((2 * k + 1) ^ d : ℕ) * ρ (n - k) := by
  have h := locallyMixing_dist_marginal_real hLM hn hkn (integerBox d k)
    (fun _ h => h) p q hpM hqM hp hq E hE
  simpa only [card_integerBox] using h

end
end SquareIce.RaySpinka.M7
