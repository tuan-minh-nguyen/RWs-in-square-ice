import SquareIce.RaySpinka.Coupling.ObservationDisagreement
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.Lemmas

/-!
# Weak-limit mechanisms for asymmetric local-mixing couplings

This file contains only general probability and topology.  It does not assert
that any square-ice or proper-colouring family is locally mixing.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ENNReal Topology

namespace SquareIce.RaySpinka.LimitCoupling

noncomputable section

variable {Ω E F : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [OpensMeasurableSpace Ω]
  [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E] [HasOuterApproxClosed E]
  [MeasurableSpace F] [TopologicalSpace F] [BorelSpace F] [HasOuterApproxClosed F]

/-- Independence of two fixed continuous observables is closed under weak
convergence.  Only eventual independence is required. -/
theorem indepFun_of_tendsto_probabilityMeasure
    {Q : ℕ → ProbabilityMeasure Ω} {π : ProbabilityMeasure Ω}
    (hQ : Tendsto Q atTop (𝓝 π)) {X : Ω → E} {Y : Ω → F}
    (hX : Continuous X) (hY : Continuous Y)
    (hind : ∀ᶠ n in atTop, IndepFun X Y (Q n : Measure Ω)) :
    IndepFun X Y (π : Measure Ω) := by
  apply indepFun_of_bcf hX.measurable.aemeasurable hY.measurable.aemeasurable
  intro f g
  let fX : Ω →ᵇ ℝ := f.compContinuous ⟨X, hX⟩
  let gY : Ω →ᵇ ℝ := g.compContinuous ⟨Y, hY⟩
  have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ) fX
  have hg := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ) gY
  have hfg := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ) (fX * gY)
  have heq : (fun n => ∫ ω, (fX * gY) ω ∂(Q n : Measure Ω)) =ᶠ[atTop]
      (fun n => (∫ ω, fX ω ∂(Q n : Measure Ω)) *
        ∫ ω, gY ω ∂(Q n : Measure Ω)) := by
    filter_upwards [hind] with n hn
    have hn' := hn.comp f.continuous.measurable g.continuous.measurable
    exact hn'.integral_fun_mul_eq_mul_integral
      (fX.continuous.aestronglyMeasurable) (gY.continuous.aestronglyMeasurable)
  have hlim := hfg.congr' heq
  have hval := tendsto_nhds_unique hlim (hf.mul hg)
  simpa only [fX, gY, BoundedContinuousFunction.coe_mul, Pi.mul_apply,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
    Function.comp_apply] using hval

omit [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [TopologicalSpace E]
  [BorelSpace E] [HasOuterApproxClosed E] [TopologicalSpace F]
  [BorelSpace F] [HasOuterApproxClosed F] in
/-- Independence transports through a deterministic change of probability
space when the two observables are compatible with that change. -/
theorem indepFun_map_of_comp
    {Ω' E' F' : Type*} [MeasurableSpace Ω'] [MeasurableSpace E'] [MeasurableSpace F']
    {μ : Measure Ω} {T : Ω → Ω'} {X : Ω → E} {Y : Ω → F}
    {X' : Ω' → E'} {Y' : Ω' → F'} {u : E → E'} {v : F → F'}
    (hT : Measurable T) (hu : Measurable u) (hv : Measurable v)
    (hX' : Measurable X') (hY' : Measurable Y')
    (hX : u ∘ X = X' ∘ T) (hY : v ∘ Y = Y' ∘ T) (hind : IndepFun X Y μ) :
    IndepFun X' Y' (μ.map T) := by
  have hind' := hind.comp hu hv
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind' ⊢
  intro s t hs ht
  rw [Measure.map_apply hT ((hX' hs).inter (hY' ht)),
    Measure.map_apply hT (hX' hs), Measure.map_apply hT (hY' ht)]
  have hpre_s : T ⁻¹' (X' ⁻¹' s) = (u ∘ X) ⁻¹' s := by
    ext ω
    change X' (T ω) ∈ s ↔ (u ∘ X) ω ∈ s
    rw [hX]
    rfl
  have hpre_t : T ⁻¹' (Y' ⁻¹' t) = (v ∘ Y) ⁻¹' t := by
    ext ω
    change Y' (T ω) ∈ t ↔ (v ∘ Y) ω ∈ t
    rw [hY]
    rfl
  simpa only [Set.preimage_inter, hpre_s, hpre_t] using hind' s t hs ht

/-- Weak limits preserve independence of a process and an observable when
independence is known eventually for each finite marginal of the process. -/
theorem process_indepFun_of_tendsto_probabilityMeasure
    {S : Type*} {E : S → Type*} [∀ s, MeasurableSpace (E s)]
    [∀ s, TopologicalSpace (E s)] [∀ s, SecondCountableTopology (E s)]
    [∀ s, PseudoMetrizableSpace (E s)]
    [∀ s, BorelSpace (E s)] [∀ s, HasOuterApproxClosed (E s)]
    {Q : ℕ → ProbabilityMeasure Ω} {π : ProbabilityMeasure Ω}
    (hQ : Tendsto Q atTop (𝓝 π)) {X : (s : S) → Ω → E s} {Y : Ω → F}
    (hX : ∀ s, Continuous (X s)) (hY : Continuous Y)
    (hind : ∀ I : Finset S, ∀ᶠ n in atTop,
      IndepFun (fun ω (s : I) => X s ω) Y (Q n : Measure Ω)) :
    IndepFun (fun ω s => X s ω) Y (π : Measure Ω) := by
  apply process_indepFun_of_bcf
    (fun s => (hX s).measurable.aemeasurable) hY.measurable.aemeasurable
  intro I f g
  have hXI : Continuous (fun ω (s : I) => X s ω) :=
    continuous_pi fun s => hX s
  have hi : IndepFun (fun ω (s : I) => X s ω) Y (π : Measure Ω) :=
    indepFun_of_tendsto_probabilityMeasure hQ hXI hY (hind I)
  have hi' := hi.comp f.continuous.measurable g.continuous.measurable
  have hmXI : Measurable (fun ω (s : I) => X s ω) :=
    measurable_pi_lambda _ (fun s => (hX s).measurable)
  exact hi'.integral_fun_mul_eq_mul_integral
    (f.continuous.aestronglyMeasurable.comp_aemeasurable hmXI.aemeasurable)
    (g.continuous.aestronglyMeasurable.comp_aemeasurable hY.measurable.aemeasurable)

/-- Real masses of a fixed clopen event converge under weak convergence. -/
theorem tendsto_measureReal_of_isClopen
    {Q : ℕ → ProbabilityMeasure Ω} {π : ProbabilityMeasure Ω}
    (hQ : Tendsto Q atTop (𝓝 π)) {C : Set Ω} (hC : IsClopen C) :
    Tendsto (fun n => (Q n : Measure Ω).real C) atTop
      (𝓝 ((π : Measure Ω).real C)) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ)
    (BoundedContinuousFunction.indicator C hC)
  simpa only [BoundedContinuousFunction.indicator_apply, Pi.one_apply,
    integral_indicator_one hC.1.measurableSet] using h

/-- An eventual uniform bound on a clopen event passes to the weak limit. -/
theorem measureReal_le_of_tendsto_probabilityMeasure
    {Q : ℕ → ProbabilityMeasure Ω} {π : ProbabilityMeasure Ω}
    (hQ : Tendsto Q atTop (𝓝 π)) {C : Set Ω} (hC : IsClopen C) (r : ℝ)
    (hbound : ∀ᶠ n in atTop, (Q n : Measure Ω).real C ≤ r) :
    (π : Measure Ω).real C ≤ r := by
  exact le_of_tendsto (tendsto_measureReal_of_isClopen hQ hC) hbound

/-- Independence of an expanding exterior process from the whole second field
passes to a weak limit.  The retained domains need not be finite and need not
be monotone; they only have to contain each fixed coordinate eventually. -/
theorem indepFun_exterior_of_tendsto_probabilityMeasure
    {ι A : Type*} [Countable ι] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {Q : ℕ → ProbabilityMeasure ((ι → A) × (ι → A))}
    {π : ProbabilityMeasure ((ι → A) × (ι → A))}
    (hQ : Tendsto Q atTop (𝓝 π)) (D : ℕ → Set ι) (D₀ C : Set ι)
    (hD : ∀ s ∈ D₀, ∀ᶠ n in atTop, s ∈ D n)
    (hind : ∀ n, IndepFun
      (fun (ω : (ι → A) × (ι → A)) (s : ↥(D n \ C)) => ω.1 s.1)
      Prod.snd (Q n : Measure _)) :
    IndepFun (fun (ω : (ι → A) × (ι → A)) (s : ↥(D₀ \ C)) => ω.1 s.1)
      Prod.snd (π : Measure _) := by
  refine process_indepFun_of_tendsto_probabilityMeasure hQ
    (X := fun (s : ↥(D₀ \ C)) (ω : (ι → A) × (ι → A)) => ω.1 s.1)
    (Y := Prod.snd) (fun s => (continuous_apply s.1).comp continuous_fst)
    continuous_snd ?_
  intro J
  have hJD : ∀ᶠ n in atTop, ∀ s ∈ J, (s : ι) ∈ D n := by
    rw [eventually_all_finset]
    exact fun s _ => hD s.1 s.2.1
  filter_upwards [hJD] with n hn
  let e : (↥J) → ↥(D n \ C) := fun s =>
    ⟨s.1.1, hn s s.2, s.1.2.2⟩
  let r : ((↥(D n \ C)) → A) → ((↥J) → A) := fun x s => x (e s)
  have hr : Measurable r := measurable_pi_lambda _ (fun s => measurable_pi_apply (e s))
  have hi := (hind n).comp hr measurable_id
  simpa only [Function.comp_def, id_eq, r, e] using hi

/-- On a finite discrete alphabet, one-coordinate disagreement is clopen. -/
theorem isClopen_disagreementAt {ι A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (v : ι) : IsClopen (disagreementAt (A := A) v) := by
  have hc : Continuous (fun ω : (ι → A) × (ι → A) => (ω.1 v, ω.2 v)) :=
    ((continuous_apply v).comp continuous_fst).prodMk
      ((continuous_apply v).comp continuous_snd)
  exact (isClopen_discrete {p : A × A | p.1 ≠ p.2}).preimage hc

/-- A full-field coupling with the asymmetric local-mixing properties.  `D` is
the visible domain of the first field, `C` is the removed central region, and
`r` records the pointwise disagreement bounds. -/
structure ExteriorCoupling {ι A : Type*} [Countable ι] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (μ ν : ProbabilityMeasure (ι → A)) (D C : Set ι) (r : ι → ℝ) where
  law : ProbabilityMeasure ((ι → A) × (ι → A))
  map_fst : law.map measurable_fst.aemeasurable = μ
  map_snd : law.map measurable_snd.aemeasurable = ν
  independent : IndepFun
    (fun (ω : (ι → A) × (ι → A)) (s : ↥(D \ C)) => ω.1 s.1)
    Prod.snd (law : Measure _)
  disagreement_le : ∀ v,
    (law : Measure _).real (disagreementAt (A := A) v) ≤ r v

/-- The independence field as an explicit product-joint-law identity: the
joint law of the retained first exterior process and the entire second field
is the product of their two separate laws. -/
theorem ExteriorCoupling.joint_law_eq_prod {ι A : Type*} [Countable ι] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {μ ν : ProbabilityMeasure (ι → A)} {D C : Set ι} {r : ι → ℝ}
    (c : ExteriorCoupling μ ν D C r) :
    (c.law : Measure _).map (fun (ω : (ι → A) × (ι → A)) =>
      ((fun (s : ↥(D \ C)) => ω.1 s.1), ω.2)) =
      ((c.law : Measure _).map
        (fun (ω : (ι → A) × (ι → A)) (s : ↥(D \ C)) => ω.1 s.1)).prod
        ((c.law : Measure _).map
          (Prod.snd : (ι → A) × (ι → A) → (ι → A))) := by
  exact c.independent.map_prod_eq_prod_map_map
    (measurable_pi_lambda _ (fun s => (measurable_pi_apply s.1).comp measurable_fst)).aemeasurable
    measurable_snd.aemeasurable

/-- A sequence of probability measures on a compact product has a subsequential
limit with the prescribed weak limits as its two marginals. -/
theorem exists_subseq_probabilityMeasure_prod_marginals
    {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    [CompactSpace X] [CompactSpace Y]
    [PseudoMetrizableSpace X] [PseudoMetrizableSpace Y] [T2Space X] [T2Space Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (Q : ℕ → ProbabilityMeasure (X × Y)) (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y)
    (hfst : Tendsto (fun n => (Q n).map measurable_fst.aemeasurable) atTop (𝓝 μ))
    (hsnd : Tendsto (fun n => (Q n).map measurable_snd.aemeasurable) atTop (𝓝 ν)) :
    ∃ (π : ProbabilityMeasure (X × Y)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (Q ∘ φ) atTop (𝓝 π) ∧
      π.map measurable_fst.aemeasurable = μ ∧
      π.map measurable_snd.aemeasurable = ν := by
  let : BorelSpace (X × Y) := Prod.borelSpace
  obtain ⟨π, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq Q
  refine ⟨π, φ, hφ, hlim, ?_, ?_⟩
  · have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (Q ∘ φ) π hlim continuous_fst
    have horig := hfst.comp hφ.tendsto_atTop
    exact tendsto_nhds_unique hmap (by simpa only [Function.comp_def] using horig)
  · have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (Q ∘ φ) π hlim continuous_snd
    have horig := hsnd.comp hφ.tendsto_atTop
    exact tendsto_nhds_unique hmap (by simpa only [Function.comp_def] using horig)


/-- Extract a weak subsequential limit of couplings while preserving both
marginals, the full independence of the retained exterior from the second
field, and every coordinatewise disagreement bound. -/
theorem exists_subseq_exteriorCoupling
    {ι A : Type*} [Countable ι] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (Q : ℕ → ProbabilityMeasure ((ι → A) × (ι → A)))
    (μ ν : ProbabilityMeasure (ι → A)) (D : ℕ → Set ι) (D₀ C : Set ι) (r : ι → ℝ)
    (hfst : Tendsto (fun n => (Q n).map measurable_fst.aemeasurable) atTop (𝓝 μ))
    (hsnd : Tendsto (fun n => (Q n).map measurable_snd.aemeasurable) atTop (𝓝 ν))
    (hD : ∀ s ∈ D₀, ∀ᶠ n in atTop, s ∈ D n)
    (hind : ∀ n, IndepFun
      (fun (ω : (ι → A) × (ι → A)) (s : ↥(D n \ C)) => ω.1 s.1)
      Prod.snd (Q n : Measure _))
    (hbound : ∀ v, ∀ᶠ n in atTop,
      (Q n : Measure _).real (disagreementAt (A := A) v) ≤ r v) :
    ∃ (c : ExteriorCoupling μ ν D₀ C r) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (Q ∘ φ) atTop (𝓝 c.law) := by
  obtain ⟨π, φ, hφ, hlim, hf, hs⟩ :=
    exists_subseq_probabilityMeasure_prod_marginals Q μ ν hfst hsnd
  have hD' : ∀ s ∈ D₀, ∀ᶠ n in atTop, s ∈ (D ∘ φ) n := by
    intro s hs
    exact hφ.tendsto_atTop.eventually (hD s hs)
  have hi : IndepFun
      (fun (ω : (ι → A) × (ι → A)) (s : ↥(D₀ \ C)) => ω.1 s.1)
      Prod.snd (π : Measure _) :=
    indepFun_exterior_of_tendsto_probabilityMeasure hlim (D ∘ φ) D₀ C hD'
      (fun n => hind (φ n))
  have hb : ∀ v, (π : Measure _).real (disagreementAt (A := A) v) ≤ r v := by
    intro v
    apply measureReal_le_of_tendsto_probabilityMeasure hlim
      (isClopen_disagreementAt (A := A) v) (r v)
    exact hφ.tendsto_atTop.eventually (hbound v)
  let c : ExteriorCoupling μ ν D₀ C r :=
    { law := π, map_fst := hf, map_snd := hs,
      independent := hi, disagreement_le := hb }
  exact ⟨c, φ, hφ, by simpa only [c] using hlim⟩

/-- The three ordered pairs involving the limit that must be added to a
locally mixing sequence. -/
structure OrderedLimitCouplings {ι A : Type*} [Countable ι] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (μ : ℕ → ProbabilityMeasure (ι → A)) (ν : ProbabilityMeasure (ι → A))
    (D : ℕ → Set ι) (C : Set ι) (r : ι → ℝ) where
  approximant_limit : ∀ i, ExteriorCoupling (μ i) ν (D i) C r
  limit_approximant : ∀ i, ExteriorCoupling ν (μ i) Set.univ C r
  limit_limit : ExteriorCoupling ν ν Set.univ C r

/-- Extend a sequence of asymmetric full-field couplings to every ordered pair
involving its weak limit.  In particular, the reverse mixed couplings are
constructed from `Q j i`, not by swapping a forward coupling, and the
limit/limit coupling is obtained by a second weak-limit extraction. -/
theorem nonempty_orderedLimitCouplings
    {ι A : Type*} [Countable ι] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (Q : ℕ → ℕ → ProbabilityMeasure ((ι → A) × (ι → A)))
    (μ : ℕ → ProbabilityMeasure (ι → A)) (ν : ProbabilityMeasure (ι → A))
    (D : ℕ → Set ι) (C : Set ι) (r : ι → ℝ)
    (hμ : Tendsto μ atTop (𝓝 ν))
    (hfst : ∀ i j, (Q i j).map measurable_fst.aemeasurable = μ i)
    (hsnd : ∀ i j, (Q i j).map measurable_snd.aemeasurable = μ j)
    (hD : ∀ s : ι, ∀ᶠ i in atTop, s ∈ D i)
    (hind : ∀ i j, IndepFun
      (fun (ω : (ι → A) × (ι → A)) (s : ↥(D i \ C)) => ω.1 s.1)
      Prod.snd (Q i j : Measure _))
    (hbound : ∀ v i j,
      (Q i j : Measure _).real (disagreementAt (A := A) v) ≤ r v) :
    Nonempty (OrderedLimitCouplings μ ν D C r) := by
  classical
  have forward : ∀ i, Nonempty (ExteriorCoupling (μ i) ν (D i) C r) := by
    intro i
    have hf : Tendsto (fun j => (Q i j).map measurable_fst.aemeasurable)
        atTop (𝓝 (μ i)) := by
      simpa only [hfst i] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => μ i) atTop (𝓝 (μ i)))
    have hs : Tendsto (fun j => (Q i j).map measurable_snd.aemeasurable)
        atTop (𝓝 ν) := by
      simpa only [hsnd i] using hμ
    have hDi : ∀ s ∈ D i, ∀ᶠ _j : ℕ in atTop, s ∈ D i :=
      fun _ hs => Eventually.of_forall (fun _ => hs)
    obtain ⟨c, φ, hφ, hlim⟩ := exists_subseq_exteriorCoupling
      (Q := fun j => Q i j) (μ := μ i) (ν := ν)
      (D := fun _ => D i) (D₀ := D i)
      (C := C) (r := r) hf hs hDi (fun j => hind i j)
      (fun v => Eventually.of_forall (fun j => hbound v i j))
    exact ⟨c⟩
  let R : ∀ i, ExteriorCoupling (μ i) ν (D i) C r := fun i => (forward i).some
  have backward : ∀ i, Nonempty (ExteriorCoupling ν (μ i) Set.univ C r) := by
    intro i
    have hf : Tendsto (fun j => (Q j i).map measurable_fst.aemeasurable)
        atTop (𝓝 ν) := by
      simpa only [hfst] using hμ
    have hs : Tendsto (fun j => (Q j i).map measurable_snd.aemeasurable)
        atTop (𝓝 (μ i)) := by
      simpa only [hsnd] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => μ i) atTop (𝓝 (μ i)))
    have hDi : ∀ s ∈ Set.univ, ∀ᶠ j : ℕ in atTop, s ∈ D j :=
      fun s _ => hD s
    obtain ⟨c, φ, hφ, hlim⟩ := exists_subseq_exteriorCoupling
      (Q := fun j => Q j i) (μ := ν) (ν := μ i)
      (D := D) (D₀ := Set.univ)
      (C := C) (r := r) hf hs hDi (fun j => hind j i)
      (fun v => Eventually.of_forall (fun j => hbound v j i))
    exact ⟨c⟩
  let S : ∀ i, ExteriorCoupling ν (μ i) Set.univ C r := fun i => (backward i).some
  have both : Nonempty (ExteriorCoupling ν ν Set.univ C r) := by
    have hf : Tendsto (fun i => (R i).law.map measurable_fst.aemeasurable)
        atTop (𝓝 ν) := by
      have heq : ∀ i, (R i).law.map measurable_fst.aemeasurable = μ i :=
        fun i => (R i).map_fst
      simpa only [heq] using hμ
    have hs : Tendsto (fun i => (R i).law.map measurable_snd.aemeasurable)
        atTop (𝓝 ν) := by
      have heq : ∀ i, (R i).law.map measurable_snd.aemeasurable = ν :=
        fun i => (R i).map_snd
      simpa only [heq] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => ν) atTop (𝓝 ν))
    have hDi : ∀ s ∈ Set.univ, ∀ᶠ i : ℕ in atTop, s ∈ D i :=
      fun s _ => hD s
    obtain ⟨c, φ, hφ, hlim⟩ := exists_subseq_exteriorCoupling
      (Q := fun i => (R i).law) (μ := ν) (ν := ν)
      (D := D) (D₀ := Set.univ)
      (C := C) (r := r) hf hs hDi (fun i => (R i).independent)
      (fun v => Eventually.of_forall (fun i => (R i).disagreement_le v))
    exact ⟨c⟩
  let T : ExteriorCoupling ν ν Set.univ C r := both.some
  exact ⟨{ approximant_limit := R, limit_approximant := S, limit_limit := T }⟩

/-- Restriction of a full field to a visible domain. -/
def restrictField {ι A : Type*} (D : Set ι) (f : ι → A) : (↥D → A) := fun s => f s.1

/-- Deterministic extension of a visible field by a default alphabet value. -/
noncomputable def extendField {ι A : Type*} (a₀ : A) (D : Set ι) (f : ↥D → A) : ι → A := by
  classical
  exact fun s => if hs : s ∈ D then f ⟨s, hs⟩ else a₀

@[simp] theorem extendField_apply_of_mem {ι A : Type*} (a₀ : A) {D : Set ι}
    (f : ↥D → A) {s : ι} (hs : s ∈ D) : extendField a₀ D f s = f ⟨s, hs⟩ := by
  classical
  simp [extendField, hs]

@[simp] theorem extendField_apply_of_not_mem {ι A : Type*} (a₀ : A) {D : Set ι}
    (f : ↥D → A) {s : ι} (hs : s ∉ D) : extendField a₀ D f s = a₀ := by
  classical
  simp [extendField, hs]

@[simp] theorem restrictField_extendField {ι A : Type*} (a₀ : A) (D : Set ι)
    (f : ↥D → A) : restrictField D (extendField a₀ D f) = f := by
  classical
  funext s
  simp [restrictField]

 theorem measurable_restrictField {ι A : Type*} [MeasurableSpace A] (D : Set ι) :
    Measurable (restrictField (A := A) D) := by
  exact measurable_pi_lambda _ (fun s => measurable_pi_apply s.1)

 theorem continuous_restrictField {ι A : Type*} [TopologicalSpace A] (D : Set ι) :
    Continuous (restrictField (A := A) D) := by
  exact continuous_pi (fun s => continuous_apply s.1)

 theorem measurable_extendField {ι A : Type*} [MeasurableSpace A] (a₀ : A) (D : Set ι) :
    Measurable (extendField a₀ D) := by
  apply measurable_pi_lambda
  intro s
  by_cases hs : s ∈ D
  · simpa only [extendField, dif_pos hs] using
      (measurable_pi_apply (⟨s, hs⟩ : ↥D))
  · simpa only [extendField, dif_neg hs] using
      (measurable_const : Measurable (fun _ : (↥D → A) => a₀))

 theorem continuous_extendField {ι A : Type*} [TopologicalSpace A] (a₀ : A) (D : Set ι) :
    Continuous (extendField a₀ D) := by
  apply continuous_pi
  intro s
  by_cases hs : s ∈ D
  · simpa only [extendField, dif_pos hs] using
      (continuous_apply (⟨s, hs⟩ : ↥D))
  · simpa only [extendField, dif_neg hs] using
      (continuous_const : Continuous (fun _ : (↥D → A) => a₀))

/-- Push a visible-domain probability law forward to the common full field. -/
noncomputable def extendLaw {ι A : Type*} [MeasurableSpace A] (a₀ : A) (D : Set ι)
    (μ : ProbabilityMeasure (↥D → A)) : ProbabilityMeasure (ι → A) :=
  μ.map (measurable_extendField a₀ D).aemeasurable

/-- Restrict a full-field probability law to a visible domain. -/
noncomputable def restrictLaw {ι A : Type*} [MeasurableSpace A] (D : Set ι)
    (μ : ProbabilityMeasure (ι → A)) : ProbabilityMeasure (↥D → A) :=
  μ.map (measurable_restrictField D).aemeasurable

@[simp] theorem restrictLaw_extendLaw {ι A : Type*} [MeasurableSpace A]
    (a₀ : A) (D : Set ι) (μ : ProbabilityMeasure (↥D → A)) :
    restrictLaw D (extendLaw a₀ D μ) = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ : Measure _).map (extendField a₀ D)).map (restrictField D) = (μ : Measure _)
  rw [Measure.map_map (measurable_restrictField D) (measurable_extendField a₀ D)]
  have hcomp : restrictField D ∘ extendField a₀ D = id :=
    funext (restrictField_extendField a₀ D)
  rw [hcomp, Measure.map_id]

/-- Extend a coupling of visible fields to one of their deterministic
full-field extensions. -/
noncomputable def extendCouplingLaw {ι A : Type*} [MeasurableSpace A]
    (a₀ : A) (D E : Set ι) (Q : ProbabilityMeasure ((↥D → A) × (↥E → A))) :
    ProbabilityMeasure ((ι → A) × (ι → A)) :=
  Q.map ((measurable_extendField a₀ D).prodMap (measurable_extendField a₀ E)).aemeasurable

@[simp] theorem extendCouplingLaw_map_fst {ι A : Type*} [MeasurableSpace A]
    (a₀ : A) (D E : Set ι) (Q : ProbabilityMeasure ((↥D → A) × (↥E → A)))
    (μ : ProbabilityMeasure (↥D → A))
    (hfst : Q.map measurable_fst.aemeasurable = μ) :
    (extendCouplingLaw a₀ D E Q).map measurable_fst.aemeasurable = extendLaw a₀ D μ := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((Q : Measure _).map (Prod.map (extendField a₀ D) (extendField a₀ E))).map
    Prod.fst = (μ : Measure _).map (extendField a₀ D)
  rw [Measure.map_map measurable_fst
    ((measurable_extendField a₀ D).prodMap (measurable_extendField a₀ E))]
  have hcomp : Prod.fst ∘ Prod.map (extendField a₀ D) (extendField a₀ E) =
      extendField a₀ D ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map (measurable_extendField a₀ D) measurable_fst]
  have hfst' : (Q : Measure ((↥D → A) × (↥E → A))).map Prod.fst =
      (μ : Measure (↥D → A)) :=
    congrArg ProbabilityMeasure.toMeasure hfst
  exact congrArg (fun m : Measure (↥D → A) => m.map (extendField a₀ D)) hfst'

@[simp] theorem extendCouplingLaw_map_snd {ι A : Type*} [MeasurableSpace A]
    (a₀ : A) (D E : Set ι) (Q : ProbabilityMeasure ((↥D → A) × (↥E → A)))
    (ν : ProbabilityMeasure (↥E → A))
    (hsnd : Q.map measurable_snd.aemeasurable = ν) :
    (extendCouplingLaw a₀ D E Q).map measurable_snd.aemeasurable = extendLaw a₀ E ν := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((Q : Measure _).map (Prod.map (extendField a₀ D) (extendField a₀ E))).map
    Prod.snd = (ν : Measure _).map (extendField a₀ E)
  rw [Measure.map_map measurable_snd
    ((measurable_extendField a₀ D).prodMap (measurable_extendField a₀ E))]
  have hcomp : Prod.snd ∘ Prod.map (extendField a₀ D) (extendField a₀ E) =
      extendField a₀ E ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map (measurable_extendField a₀ E) measurable_snd]
  have hsnd' : (Q : Measure ((↥D → A) × (↥E → A))).map Prod.snd =
      (ν : Measure (↥E → A)) :=
    congrArg ProbabilityMeasure.toMeasure hsnd
  exact congrArg (fun m : Measure (↥E → A) => m.map (extendField a₀ E)) hsnd'

/-- Deterministic extension preserves the precise asymmetric independence
statement between the first visible exterior and the entire second field. -/
theorem extendCouplingLaw_independent {ι A : Type*} [MeasurableSpace A]
    (a₀ : A) (D E C : Set ι)
    (Q : ProbabilityMeasure ((↥D → A) × (↥E → A)))
    (hind : IndepFun
      (fun (q : (↥D → A) × (↥E → A)) (s : ↥(D \ C)) => q.1 ⟨s.1, s.2.1⟩)
      Prod.snd (Q : Measure _)) :
    IndepFun (fun (ω : (ι → A) × (ι → A)) (s : ↥(D \ C)) => ω.1 s.1)
      Prod.snd (extendCouplingLaw a₀ D E Q : Measure _) := by
  change IndepFun
    (fun (ω : (ι → A) × (ι → A)) (s : ↥(D \ C)) => ω.1 s.1) Prod.snd
    ((Q : Measure ((↥D → A) × (↥E → A))).map
      (Prod.map (extendField a₀ D) (extendField a₀ E)))
  refine indepFun_map_of_comp
    (T := Prod.map (extendField a₀ D) (extendField a₀ E))
    (X := fun (q : (↥D → A) × (↥E → A)) (s : ↥(D \ C)) => q.1 ⟨s.1, s.2.1⟩)
    (Y := (Prod.snd : (↥D → A) × (↥E → A) → (↥E → A)))
    (X' := fun (ω : (ι → A) × (ι → A)) (s : ↥(D \ C)) => ω.1 s.1)
    (Y' := (Prod.snd : (ι → A) × (ι → A) → (ι → A)))
    (u := id) (v := extendField a₀ E)
    ((measurable_extendField a₀ D).prodMap (measurable_extendField a₀ E))
    measurable_id (measurable_extendField a₀ E)
    (measurable_pi_lambda _ (fun s => (measurable_pi_apply s.1).comp measurable_fst))
    measurable_snd
    (hX := by
      funext q s
      change q.1 ⟨s.1, s.2.1⟩ = extendField a₀ D q.1 s.1
      classical
      simp [s.2.1])
    (hY := by rfl) (hind := hind)

/-- Disagreement at a coordinate visible in both original domains. -/
def domainDisagreementAt {ι A : Type*} (D E : Set ι) (v : ι)
    (hvD : v ∈ D) (hvE : v ∈ E) : Set ((↥D → A) × (↥E → A)) :=
  {q | q.1 ⟨v, hvD⟩ ≠ q.2 ⟨v, hvE⟩}

/-- Visible two-domain disagreement is clopen for a discrete alphabet. -/
theorem isClopen_domainDisagreementAt {ι A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (D E : Set ι) (v : ι) (hvD : v ∈ D) (hvE : v ∈ E) :
    IsClopen (domainDisagreementAt (A := A) D E v hvD hvE) := by
  have hc : Continuous (fun q : (↥D → A) × (↥E → A) =>
      (q.1 ⟨v, hvD⟩, q.2 ⟨v, hvE⟩)) :=
    ((continuous_apply (⟨v, hvD⟩ : ↥D)).comp continuous_fst).prodMk
      ((continuous_apply (⟨v, hvE⟩ : ↥E)).comp continuous_snd)
  exact (isClopen_discrete {p : A × A | p.1 ≠ p.2}).preimage hc

/-- Disagreement at a common visible coordinate is unchanged by deterministic
extension of the two fields. -/
theorem extendCouplingLaw_disagreementReal_of_mem {ι A : Type*}
    [Finite A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (a₀ : A) (D E : Set ι) (Q : ProbabilityMeasure ((↥D → A) × (↥E → A)))
    (v : ι) (hvD : v ∈ D) (hvE : v ∈ E) :
    (extendCouplingLaw a₀ D E Q : Measure _).real (disagreementAt (A := A) v) =
      (Q : Measure _).real (domainDisagreementAt (A := A) D E v hvD hvE) := by
  change ((Q : Measure ((↥D → A) × (↥E → A))).map
    (Prod.map (extendField a₀ D) (extendField a₀ E))).real
      (disagreementAt (A := A) v) = _
  have hc : Measurable (fun ω : (ι → A) × (ι → A) => (ω.1 v, ω.2 v)) :=
    ((measurable_pi_apply v).comp measurable_fst).prodMk
      ((measurable_pi_apply v).comp measurable_snd)
  have hs : MeasurableSet {p : A × A | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hm : MeasurableSet (disagreementAt (A := A) v) := hs.preimage hc
  rw [map_measureReal_apply
    ((measurable_extendField a₀ D).prodMap (measurable_extendField a₀ E)) hm]
  congr 1
  ext q
  classical
  simp [disagreementAt, domainDisagreementAt, Prod.map, extendField, hvD, hvE]

end

end SquareIce.RaySpinka.LimitCoupling
