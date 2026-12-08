import SquareIce.Probability.RaySpinkaActualInitialDomains
import SquareIce.Probability.RaySpinkaProperLimitIdentification
import SquareIce.Probability.RaySpinkaSourceProcessEstimate

set_option warningAsError true
set_option autoImplicit false

/-!
# A proper full-plane limit from protected finite histories

Whole-region comparisons at successively larger fixed source domains make every
finite-cylinder marginal Cauchy.  Compactness then constructs one proper
full-plane law.  At each observation scale, the actual retained finite history
is passed through its second large-domain resampling.  No limiting law or
whole-region disagreement bound is assumed in the final theorem.
-/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess.HistoryLimit

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.SecondLargeDomain
open SquareIce.RaySpinka.SecondLargeDomain.Client
open SquareIce.RaySpinka.WholeInteriorLimit
open SquareIce.RaySpinka.ProperLimitIdentification
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.TorusLimit.M7
open SquareIce.RaySpinka.InitialLoopPosterior
open LoopGeometry

noncomputable section

/-- The raw alternating extension of the genuine alternating-boundary uniform
finite source law. -/
private noncomputable def rawLargeLaw (D : Finset Lattice) :
    ProbabilityMeasure (Lattice → ZMod 3) :=
  (extendedColoringProbability D).map measurable_subtype_coe.aemeasurable

/-- Elementary total-variation comparison from two set inclusions. -/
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

/-- One history gives a total-variation comparison of the exact large and
small finite laws on every fixed finite cylinder.  Its right side is the
single whole-observation disagreement event, not a sum over coordinates. -/
private theorem rawCylinder_dist_le_history
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (D E : Finset Lattice)
    [MeasurableSpace (Coloring (squareLatticeModel D 0 1))]
    [MeasurableSingletonClass (Coloring (squareLatticeModel D 0 1))]
    [MeasurableSpace (Coloring (squareLatticeModel E 0 1))]
    [MeasurableSingletonClass (Coloring (squareLatticeModel E 0 1))]
    (law : PMF Ω)
    (f : Ω → Coloring (squareLatticeModel D 0 1))
    (g : Ω → Coloring (squareLatticeModel E 0 1))
    (hf : law.map f = squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1))
    (hg : law.map g = squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1))
    (I : Finset Lattice) (A : Set (I → ZMod 3)) :
    dist ((rawLargeLaw D : Measure (Lattice → ZMod 3)).real ((cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A)))
        ((rawLargeLaw E : Measure (Lattice → ZMod 3)).real ((cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A))) ≤
      law.toMeasure.real {ω |
        (extendColor D (f ω), extendColor E (g ω)) ∈ interiorDisagreement I} := by
  let F : Ω → (Lattice → ZMod 3) := fun ω => extendColor D (f ω)
  let G : Ω → (Lattice → ZMod 3) := fun ω => extendColor E (g ω)
  let U : Set Ω := {ω | (F ω, G ω) ∈ interiorDisagreement I}
  have hclopen : IsClopen (cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A) := by
    change IsClopen ((I.restrict (π := fun _ : Lattice => ZMod 3)) ⁻¹' A)
    exact (isClopen_discrete A).preimage (Finset.continuous_restrict I)
  have hcy : MeasurableSet (cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A) :=
    hclopen.1.measurableSet
  have hraw (F₀ : Finset Lattice)
      [MeasurableSpace (Coloring (squareLatticeModel F₀ 0 1))]
      [MeasurableSingletonClass (Coloring (squareLatticeModel F₀ 0 1))] :
      Measure.map (extendColor F₀)
          (squareLatticeUniformLaw F₀ (by decide : (0 : ZMod 3) ≠ 1)).toMeasure =
        (rawLargeLaw F₀ : Measure (Lattice → ZMod 3)) := by
    exact congrArg ProbabilityMeasure.toMeasure
      (raw_uniformColoringProbability_eq F₀)
  have hf' := congrArg (fun p : PMF (Coloring (squareLatticeModel D 0 1)) => p.toMeasure) hf
  have hmap : Measure.map (F) law.toMeasure = (rawLargeLaw D : Measure _) := by
    change Measure.map (extendColor D ∘ f) law.toMeasure = _
    rw [← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
      PMF.toMeasure_map f law (measurable_of_finite _), hf']
    exact hraw D
  have hg' := congrArg (fun p : PMF (Coloring (squareLatticeModel E 0 1)) => p.toMeasure) hg
  have hmapG : Measure.map (G) law.toMeasure = (rawLargeLaw E : Measure _) := by
    change Measure.map (extendColor E ∘ g) law.toMeasure = _
    rw [← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
      PMF.toMeasure_map g law (measurable_of_finite _), hg']
    exact hraw E
  have hlarge : (rawLargeLaw D : Measure _).real ((cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A)) =
      law.toMeasure.real (F ⁻¹' (cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A)) := by
    rw [← hmap, Measure.real, Measure.map_apply (measurable_of_finite _) hcy,
      Measure.real]
  have hsmall : (rawLargeLaw E : Measure _).real ((cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A)) =
      law.toMeasure.real (G ⁻¹' (cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A)) := by
    rw [← hmapG, Measure.real, Measure.map_apply (measurable_of_finite _) hcy,
      Measure.real]
  rw [hlarge, hsmall]
  apply dist_measureReal_le_of_agree_off law.toMeasure _ _ U
  · intro ω hω
    by_cases hU : ω ∈ U
    · exact Or.inr hU
    · apply Or.inl
      have hagree : I.restrict (F ω) = I.restrict (G ω) := by
        funext z
        by_contra hne
        apply hU
        exact mem_interiorDisagreement_iff.mpr ⟨z.1, z.2, hne⟩
      change I.restrict (G ω) ∈ A
      rw [← hagree]
      exact hω
  · intro ω hω
    by_cases hU : ω ∈ U
    · exact Or.inr hU
    · apply Or.inl
      have hagree : I.restrict (G ω) = I.restrict (F ω) := by
        funext z
        by_contra hne
        apply hU
        exact mem_interiorDisagreement_iff.mpr ⟨z.1, z.2, Ne.symm hne⟩
      change I.restrict (F ω) ∈ A
      rw [← hagree]
      exact hω

/-- Every finite observation set is contained in some positive-radius source
observation box. -/
private lemma exists_positive_vertexBox_cover (v : Lattice) (I : Finset Lattice) :
    ∃ ρ : ℕ, 0 < ρ ∧ (I : Set Lattice) ⊆ vertexBox v ρ := by
  classical
  let R : ℕ := I.sup fun z => (z.1 - v.1).natAbs + (z.2 - v.2).natAbs
  refine ⟨R + 1, Nat.zero_lt_succ _, ?_⟩
  intro z hz
  have hR : (z.1 - v.1).natAbs + (z.2 - v.2).natAbs ≤ R :=
    Finset.le_sup (f := fun z : Lattice => (z.1 - v.1).natAbs + (z.2 - v.2).natAbs) hz
  have hx : |(z.1 - v.1 : ℤ)| ≤ (R : ℤ) := by
    rw [← Int.natCast_natAbs]
    omega
  have hy : |(z.2 - v.2 : ℤ)| ≤ (R : ℤ) := by
    rw [← Int.natCast_natAbs]
    omega
  change z ∈ (((Finset.Icc (v.1 - ((R + 1 : ℕ) : ℤ)) (v.1 + ((R + 1 : ℕ) : ℤ))) ×ˢ
    (Finset.Icc (v.2 - ((R + 1 : ℕ) : ℤ)) (v.2 + ((R + 1 : ℕ) : ℤ)))) : Finset Lattice)
  simp only [Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- The actual smaller diamond is eventually strictly included in the actual
larger diamond, with every nearest neighbour retained. -/
private lemma eventually_strict_small_large (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, StrictColoringDomainInclusion
      (sourceSmallDiamond (8 * k)).enclosed (sourceLargeDiamond 0 n).enclosed := by
  apply eventually_atTop.mpr
  refine ⟨k, ?_⟩
  intro n hn
  change StrictColoringDomainInclusion (diamond (2 * ((8 * k) / 8)))
    (diamond (2 * (0 + n + 2)))
  have hdiv : (8 * k) / 8 = k := by omega
  rw [hdiv]
  simp only [zero_add]
  exact strictColoringDomainInclusion_diamond (by omega)

/-- Positive powers of the exact protected ratio vanish along the outer source
scale. -/
private lemma tendsto_protectedRate {P α : ℝ} (hα : 0 < α) (ρ : ℕ) :
    Tendsto (fun k : ℕ => P * ((ρ : ℝ) / k) ^ α) atTop (𝓝 0) := by
  have hratio : Tendsto (fun k : ℕ => (ρ : ℝ) / k) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (ρ : ℝ)
  have hpow := (Real.continuous_rpow_const hα.le).tendsto 0 |>.comp hratio
  have hmul := hpow.const_mul P
  simpa only [Function.comp_apply, Real.zero_rpow (ne_of_gt hα), mul_zero] using hmul

/-- Uniform whole-observation comparisons of actual histories force one weak
limit of the larger finite proper laws.  This theorem is used only after its
comparison premise has been derived from the literal protected-process inputs. -/
private theorem exists_properLargeLawLimit_of_historyComparisons
    {Ω : ℕ → ℕ → ℕ → Type*}
    [∀ ρ k n, Fintype (Ω ρ k n)] [∀ ρ k n, MeasurableSpace (Ω ρ k n)]
    [∀ ρ k n, MeasurableSingletonClass (Ω ρ k n)]
    (D : ℕ → Finset Lattice) (E : ℕ → Finset Lattice)
    [∀ n, MeasurableSpace (Coloring (squareLatticeModel (D n) 0 1))]
    [∀ n, MeasurableSingletonClass (Coloring (squareLatticeModel (D n) 0 1))]
    [∀ k, MeasurableSpace (Coloring (squareLatticeModel (E k) 0 1))]
    [∀ k, MeasurableSingletonClass (Coloring (squareLatticeModel (E k) 0 1))]
    (law : ∀ ρ k n, PMF (Ω ρ k n))
    (f : ∀ ρ k n, Ω ρ k n → Coloring (squareLatticeModel (D n) 0 1))
    (g : ∀ ρ k n, Ω ρ k n → Coloring (squareLatticeModel (E k) 0 1))
    (hf : ∀ ρ k n, (law ρ k n).map (f ρ k n) =
      squareLatticeUniformLaw (D n) (by decide : (0 : ZMod 3) ≠ 1))
    (hg : ∀ ρ k n, (law ρ k n).map (g ρ k n) =
      squareLatticeUniformLaw (E k) (by decide : (0 : ZMod 3) ≠ 1))
    (v : Lattice) (δ : ℕ → ℕ → ℝ)
    (hδ : ∀ ρ, 0 < ρ → Tendsto (δ ρ) atTop (𝓝 0))
    (hδ0 : ∀ ρ, 0 < ρ → ∀ᶠ k in atTop, 0 ≤ δ ρ k)
    (hbound : ∀ (I : Finset Lattice) {ρ : ℕ}, 0 < ρ →
      (I : Set Lattice) ⊆ vertexBox v ρ → ∀ᶠ k in atTop, ∀ᶠ n in atTop,
        (law ρ k n).toMeasure.real {ω |
          (extendColor (D n) (f ρ k n ω), extendColor (E k) (g ρ k n ω)) ∈
            interiorDisagreement I} ≤ δ ρ k) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      Tendsto (fun n => extendedColoringProbability (D n)) atTop (𝓝 μ) := by
  classical
  have hcy (I : Finset Lattice) (A : Set (I → ZMod 3)) :
      CauchySeq (fun n => (rawLargeLaw (D n) : Measure (Lattice → ZMod 3)).real
        (cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨ρ, hρ, hIρ⟩ := exists_positive_vertexBox_cover v I
    have hε4 : 0 < ε / 4 := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hδ ρ hρ) (ε / 4) hε4
    have hsmall : ∀ᶠ k in atTop, dist (δ ρ k) 0 < ε / 4 := by
      apply eventually_atTop.mpr
      exact ⟨N, hN⟩
    have hgood : ∀ᶠ k in atTop, 0 ≤ δ ρ k ∧ dist (δ ρ k) 0 < ε / 4 ∧
        ∀ᶠ n in atTop, (law ρ k n).toMeasure.real {ω |
          (extendColor (D n) (f ρ k n ω), extendColor (E k) (g ρ k n ω)) ∈
            interiorDisagreement I} ≤ δ ρ k := by
      filter_upwards [hδ0 ρ hρ, hsmall, hbound I hρ hIρ] with k h0 hk hb
      exact ⟨h0, hk, hb⟩
    obtain ⟨k, hk0, hk, hb⟩ := hgood.exists
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hb
    refine ⟨N₀, fun n hn m hm => ?_⟩
    have hnB := hN₀ n hn
    have hmB := hN₀ m hm
    have hDn := rawCylinder_dist_le_history (D n) (E k) (law ρ k n)
      (f ρ k n) (g ρ k n) (hf ρ k n) (hg ρ k n) I A
    have hDm := rawCylinder_dist_le_history (D m) (E k) (law ρ k m)
      (f ρ k m) (g ρ k m) (hf ρ k m) (hg ρ k m) I A
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hk0] at hk
    calc
      dist ((rawLargeLaw (D n) : Measure _).real
          (cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A))
          ((rawLargeLaw (D m) : Measure _).real
          (cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A)) ≤
          dist ((rawLargeLaw (D n) : Measure _).real
            (cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A))
            ((rawLargeLaw (E k) : Measure _).real
              (cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A)) +
          dist ((rawLargeLaw (E k) : Measure _).real
            (cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A))
            ((rawLargeLaw (D m) : Measure _).real
              (cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A)) :=
        dist_triangle _ _ _
      _ ≤ δ ρ k + δ ρ k := by
        apply add_le_add
        · exact hDn.trans hnB
        · simpa only [dist_comm] using hDm.trans hmB
      _ < ε := by linarith
  obtain ⟨π, -, hπ⟩ := (isCompact_univ :
    IsCompact (Set.univ : Set (ProbabilityMeasure (Lattice → ZMod 3)))).exists_mapClusterPt
      (f := atTop) (u := fun n => rawLargeLaw (D n)) (by simp)
  have hraw : Tendsto (fun n => rawLargeLaw (D n)) atTop (𝓝 π) := by
    apply tendsto_nhds_of_unique_mapClusterPt
    intro τ hτ
    apply ProbabilityMeasure.toMeasure_injective
    refine MeasureTheory.ext_of_generate_finite
      (measurableCylinders (fun _ : Lattice => ZMod 3))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
    · intro S hS
      obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders _).mp hS
      apply (measureReal_eq_measureReal_iff).mp
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcy I A)
      have hvalue (η : ProbabilityMeasure (Lattice → ZMod 3))
          (hη : MapClusterPt η atTop (fun n => rawLargeLaw (D n))) :
          (η : Measure (Lattice → ZMod 3)).real
            (cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A) = L := by
        obtain ⟨ψ, hψη, hψtop⟩ := hη.exists_seq_tendsto
        exact tendsto_nhds_unique
          (tendsto_real_cylinder_of_tendsto hψη A) (hL.comp hψtop)
      exact (hvalue τ hτ).trans (hvalue π hπ).symm
    · simp
  obtain ⟨μ, hμ, -⟩ := exists_properColoringLimit_of_tendsto_map_val
    (fun n => extendedColoringProbability (D n)) (by simpa only [rawLargeLaw] using hraw)
  exact ⟨μ, hμ⟩

/-- The geometry and conditional estimates for one retained exploration. -/
structure ProtectedHistoryInput
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : @Measure Ω (inferInstance : MeasurableSpace Ω)) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    {v : Lattice} (prime : ℕ → Ω → Option (Finset Lattice))
    (success : ℕ → Ω → Prop)
    (colors : Ω → (Lattice → ZMod 3) × (Lattice → ZMod 3))
    (C₀ r q L : ℕ) (C c b : ℝ) : Prop where
  commonAgreement : ∀ᵐ ω ∂μ, ∀ i D, success i ω → prime i ω = some D →
    ∀ z ∈ D, (colors ω).1 z = (colors ω).2 z
  scaleMonotone : ∀ i ω,
    sourceScale v (prime (i + 1) ω) ≤ sourceScale v (prime i ω)
  initialEnclosure : ∀ ω, ∃ D, prime 0 ω = some D ∧
    vertexBox v (2 ^ (q + L)) ⊆ D
  initialThreshold : C₀ * r ≤ 2 ^ q
  lossMeasurable : ∀ i, StronglyMeasurable[ℱ (i + 1)]
    (fun ω => (sourceLoss v prime i ω : ℝ))
  conditionalDecrement : ∀ i, ∀ᵐ ω ∂(μ.trim (ℱ.le i)), ∀ u : ℕ,
    (condExpKernel (mΩ := inferInstance) μ (ℱ i) ω).real
      {ω' | 2 * u + 1 ≤ sourceLoss v prime i ω'} ≤ C * Real.exp (-c * u)
  successMeasurable : ∀ n j, j ≤ n → MeasurableSet[ℱ n] {ω | success j ω}
  gateMeasurable : ∀ n j, j ≤ n →
    MeasurableSet[ℱ n] {ω | DyadicScaleGate v C₀ r (prime j ω)}
  twoAttempt : ∀ j, ∀ᵐ ω ∂(μ.restrict
      (protectedNonSuccessEvent v prime success C₀ r (2 * j))),
    b ≤ (condExpKernel (mΩ := inferInstance) μ (ℱ (2 * j)) ω).real
      {ω' | protectedTau success (2 * (j + 1)) ω' ≤ 2 * (j + 1)}

/-- The canonical protected proof turns the literal history inputs into the
whole-observation estimate.  This is a theorem, not a field of the input. -/
private theorem disagreement_le_of_protectedHistoryInput
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : @Measure Ω (inferInstance : MeasurableSpace Ω)) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    {v : Lattice} {prime : ℕ → Ω → Option (Finset Lattice)}
    {success : ℕ → Ω → Prop}
    {colors : Ω → (Lattice → ZMod 3) × (Lattice → ZMod 3)}
    {I : Finset Lattice} {C₀ r q L rObs t : ℕ}
    {C c theta b epsilon K : ℝ}
    (H : ProtectedHistoryInput (v := v) μ ℱ prime success colors C₀ r q L C c b)
    (hI : I ⊆ vertexBox v r)
    (hC₀ : 1 ≤ C₀) (hrObs : 0 < rObs) (hrt : rObs ≤ t)
    (hC : 1 ≤ C) (hc : 0 < c) (hθ : 0 < theta) (hθc : theta < c / 4)
    (hb0 : 0 < b) (hb1 : b < 1) (hepsilon : 0 < epsilon)
    (hepsM : epsilon * Real.log (1 + (2 * C * Real.exp c) * theta /
      (c / 4 - theta)) ≤ theta / 2)
    (hscale : -Real.log ((rObs : ℝ) / t) / Real.log 2 ≤ (L : ℝ) + K) :
    μ.real {ω | colors ω ∈ interiorDisagreement I} ≤
      protectedPowerConstant theta b epsilon K *
        ((rObs : ℝ) / t) ^ protectedPowerAlpha theta b epsilon := by
  have h := measureReal_finalDisagreement_le_power_after_initial_steps_of_ae_agreement
    (initialSteps := 0) (ell := (L : ℝ)) hI H.commonAgreement H.scaleMonotone
    H.initialEnclosure H.initialThreshold le_rfl H.lossMeasurable hC hc hθ hθc
    H.conditionalDecrement H.successMeasurable H.gateMeasurable
    (by
      intro j
      let bound (i n : ℕ) : Prop :=
        ∀ᵐ ω ∂(μ.restrict (protectedNonSuccessEvent v prime success C₀ r i)),
          b ≤ (condExpKernel (mΩ := inferInstance) μ (ℱ i) ω).real
            {ω' | protectedTau success n ω' ≤ n}
      change bound (0 + 2 * j) (0 + 2 * (j + 1))
      rw [Nat.zero_add, Nat.zero_add]
      exact H.twoAttempt j) hC₀ hrObs hrt hb0 hb1
    hepsilon hepsM (Nat.cast_nonneg _) hscale
  simpa only [pow_zero, one_mul, protectedPowerConstant] using h

/-- Reindex one finite history after a finite prefix.  Eventual strict
inclusion, exterior factorization and protected estimates therefore suffice;
the limit and both marginals are unchanged. -/
private theorem nonempty_coupling_of_eventualActualHistory
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSingletonClass (Ω n)]
    (D : ℕ → Finset Lattice) (E : Finset Lattice)
    [∀ n, MeasurableSpace (Coloring (squareLatticeModel (D n) 0 1))]
    [∀ n, MeasurableSingletonClass (Coloring (squareLatticeModel (D n) 0 1))]
    [MeasurableSpace (Coloring (squareLatticeModel E 0 1))]
    [MeasurableSingletonClass (Coloring (squareLatticeModel E 0 1))]
    (law : ∀ n, PMF (Ω n))
    (f : ∀ n, Ω n → Coloring (squareLatticeModel (D n) 0 1))
    (g : ∀ n, Ω n → Coloring (squareLatticeModel E 0 1))
    (hf : ∀ n, (law n).map (f n) =
      squareLatticeUniformLaw (D n) (by decide : (0 : ZMod 3) ≠ 1))
    (hDE : ∀ᶠ n in atTop, StrictColoringDomainInclusion E (D n))
    (μ : ProbabilityMeasure ProperColoring) (C : Set Lattice)
    (I : Finset Lattice) (ε : ℝ)
    (hμ : Tendsto (fun n => extendedColoringProbability (D n)) atTop (𝓝 μ))
    (hD : ∀ z : Lattice, ∀ᶠ n in atTop, z ∈ D n)
    (hind : ∀ᶠ n in atTop, ∀ (u : (↥((D n : Set Lattice) \ C) → ZMod 3) → ℝ)
        (w : Coloring (squareLatticeModel E 0 1) → ℝ),
      Coupling.expect (law n) (fun ω =>
        u (fun z => extendColor (D n) (f n ω) z.1) * w (g n ω)) =
      Coupling.expect (law n) (fun ω => u (fun z => extendColor (D n) (f n ω) z.1)) *
        Coupling.expect (law n) (fun ω => w (g n ω)))
    (hbound : ∀ᶠ n in atTop, (law n).toMeasure.real {ω |
      (extendColor (D n) (f n ω), extendColor E (g n ω)) ∈
        interiorDisagreement I} ≤ ε) :
    Nonempty (ProperInteriorExteriorCoupling μ (Set.univ \ C) I (2 * ε)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hDE.and (hind.and hbound))
  let D' : ℕ → Finset Lattice := fun n => D (n + N)
  let law' : ∀ n, PMF (Ω (n + N)) := fun n => law (n + N)
  let f' : ∀ n, Ω (n + N) → Coloring (squareLatticeModel (D' n) 0 1) :=
    fun n => f (n + N)
  let g' : ∀ n, Ω (n + N) → Coloring (squareLatticeModel E 0 1) := fun n => g (n + N)
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  let _ : ∀ n, Nonempty (Coloring (squareLatticeModel (D' n) 0 1)) := fun n =>
    squareLatticeColoringNonempty _ (by decide : (0 : ZMod 3) ≠ 1)
  apply nonempty_properInteriorExteriorCoupling_of_actualFiniteHistory
    D' E (fun n => (hN (n + N) (by omega)).1) law' f' g'
    (fun n => hf (n + N)) μ C I ε
  · exact hμ.comp hshift
  · intro z
    exact hshift.eventually (hD z)
  · intro n
    exact (hN (n + N) (by omega)).2.1
  · exact Filter.Eventually.of_forall fun n => (hN (n + N) (by omega)).2.2

/-- From the finite history laws at separated scales we construct a proper
full-plane limit and the whole-region couplings. The loss budget uses the
initial width at each pair of scales. At bounded ratios we use the independent
product of the limiting law. -/
theorem exists_properLimit_and_protectedHistoryCouplings
    {Ω : ℕ → ℕ → ℕ → Type*}
    [∀ ρ k n, Fintype (Ω ρ k n)] [∀ ρ k n, MeasurableSpace (Ω ρ k n)]
    [∀ ρ k n, MeasurableSingletonClass (Ω ρ k n)]
    [∀ ρ k n, StandardBorelSpace (Ω ρ k n)]
    (law : ∀ ρ k n, PMF (Ω ρ k n))
    (f : ∀ ρ k n, Ω ρ k n → Coloring
      (squareLatticeModel (sourceLargeDiamond 0 n).enclosed 0 1))
    (g : ∀ ρ k n, Ω ρ k n → Coloring
      (squareLatticeModel (sourceSmallDiamond (8 * k)).enclosed 0 1))
    [∀ n, MeasurableSpace (Coloring
      (squareLatticeModel (sourceLargeDiamond 0 n).enclosed 0 1))]
    [∀ n, MeasurableSingletonClass (Coloring
      (squareLatticeModel (sourceLargeDiamond 0 n).enclosed 0 1))]
    [∀ k, MeasurableSpace (Coloring
      (squareLatticeModel (sourceSmallDiamond (8 * k)).enclosed 0 1))]
    [∀ k, MeasurableSingletonClass (Coloring
      (squareLatticeModel (sourceSmallDiamond (8 * k)).enclosed 0 1))]
    (hf : ∀ ρ k n, (law ρ k n).map (f ρ k n) =
      squareLatticeUniformLaw (sourceLargeDiamond 0 n).enclosed
        (by decide : (0 : ZMod 3) ≠ 1))
    (hg : ∀ ρ k n, (law ρ k n).map (g ρ k n) =
      squareLatticeUniformLaw (sourceSmallDiamond (8 * k)).enclosed
        (by decide : (0 : ZMod 3) ≠ 1))
    (ℱ : ∀ ρ k n, Filtration ℕ (inferInstance : MeasurableSpace (Ω ρ k n)))
    (prime : ∀ ρ k n, ℕ → Ω ρ k n → Option (Finset Lattice))
    (success : ∀ ρ k n, ℕ → Ω ρ k n → Prop)
    (S : ℕ → Set Lattice) (v : Lattice)
    {C₀ : ℕ} {C c theta b epsilon : ℝ}
    (hind : ∀ ρ k, 0 < ρ → 128 * (C₀ * ρ) ≤ k → ∀ᶠ n in atTop,
      ∀ (u : (↥(((sourceLargeDiamond 0 n).enclosed : Set Lattice) \ S k) → ZMod 3) → ℝ)
        (w : Coloring (squareLatticeModel (sourceSmallDiamond (8 * k)).enclosed 0 1) → ℝ),
      Coupling.expect (law ρ k n) (fun ω =>
        u (fun z => extendColor (sourceLargeDiamond 0 n).enclosed (f ρ k n ω) z.1) *
          w (g ρ k n ω)) =
      Coupling.expect (law ρ k n) (fun ω =>
        u (fun z => extendColor (sourceLargeDiamond 0 n).enclosed (f ρ k n ω) z.1)) *
      Coupling.expect (law ρ k n) (fun ω => w (g ρ k n ω)))
    (hdata : ∀ ρ k, 0 < ρ → 128 * (C₀ * ρ) ≤ k →
      let q := Nat.clog 2 (C₀ * (ρ + 1))
      let L := Nat.log 2 (k / 16) - q
      ∀ᶠ n in atTop,
        ProtectedHistoryInput (v := v) (law ρ k n).toMeasure (ℱ ρ k n)
          (prime ρ k n) (success ρ k n)
          (fun ω => (extendColor (sourceLargeDiamond 0 n).enclosed (f ρ k n ω),
            extendColor (sourceSmallDiamond (8 * k)).enclosed (g ρ k n ω)))
          C₀ ρ q L C c b)
    (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c)
    (hθ : 0 < theta) (hθc : theta < c / 4)
    (hb0 : 0 < b) (hb1 : b < 1) (hepsilon : 0 < epsilon)
    (hepsM : epsilon * Real.log (1 + (2 * C * Real.exp c) * theta /
      (c / 4 - theta)) ≤ theta / 2) :
    let α := protectedPowerAlpha theta b epsilon
    let K := Real.log (128 * (C₀ : ℝ)) / Real.log 2
    let A := max (2 * protectedPowerConstant theta b epsilon K) ((128 * (C₀ : ℝ)) ^ α)
    ∃ μ : ProbabilityMeasure ProperColoring,
      Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ) ∧
      0 < α ∧ 0 < A ∧
      ∀ ρ, 0 < ρ →
        (∀ k : ℕ, ρ ≤ k → ∀ I : Finset Lattice, (I : Set Lattice) ⊆ vertexBox v ρ →
          Nonempty (ProperInteriorExteriorCoupling μ (Set.univ \ S k) I
            (A * ((ρ : ℝ) / k) ^ α))) ∧
        Tendsto (fun k : ℕ => A * ((ρ : ℝ) / k) ^ α) atTop (𝓝 0) := by
  classical
  dsimp only
  let α := protectedPowerAlpha theta b epsilon
  let K := Real.log (128 * (C₀ : ℝ)) / Real.log 2
  let P := protectedPowerConstant theta b epsilon K
  let A := max (2 * P) ((128 * (C₀ : ℝ)) ^ α)
  let D : ℕ → Finset Lattice := fun n => (sourceLargeDiamond 0 n).enclosed
  let E : ℕ → Finset Lattice := fun k => (sourceSmallDiamond (8 * k)).enclosed
  let δ : ℕ → ℕ → ℝ := fun ρ k => P * ((ρ : ℝ) / k) ^ α
  have hα : 0 < α := protectedPowerAlpha_pos hθ hb0 hb1 hepsilon
  have hP : 0 ≤ P := by
    dsimp only [P, protectedPowerConstant]
    positivity
  have hC₀pos : 0 < (C₀ : ℝ) := by exact_mod_cast (show 0 < C₀ by omega)
  have hA : 0 < A :=
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) hC₀pos) α).trans_le (le_max_right _ _)
  have hδ : ∀ ρ, 0 < ρ → Tendsto (δ ρ) atTop (𝓝 0) := by
    intro ρ _hρ
    exact tendsto_protectedRate (P := P) hα ρ
  have hδ0 : ∀ ρ, 0 < ρ → ∀ᶠ k in atTop, 0 ≤ δ ρ k := by
    intro ρ _hρ
    apply Filter.Eventually.of_forall
    intro k
    exact mul_nonneg hP (Real.rpow_nonneg
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
  have hfailure (I : Finset Lattice) {ρ k : ℕ} (hρ : 0 < ρ)
      (hlarge : 128 * (C₀ * ρ) ≤ k)
      (hI : (I : Set Lattice) ⊆ vertexBox v ρ) : ∀ᶠ n in atTop,
        (law ρ k n).toMeasure.real {ω |
          (extendColor (D n) (f ρ k n ω), extendColor (E k) (g ρ k n ω)) ∈
            interiorDisagreement I} ≤ δ ρ k := by
    have hCρ : ρ ≤ C₀ * ρ := by simpa using Nat.mul_le_mul_right ρ hC₀
    have hk : ρ ≤ k := by omega
    let q := Nat.clog 2 (C₀ * (ρ + 1))
    let L := Nat.log 2 (k / 16) - q
    have hgeometry : k ≤ 128 * (C₀ * ρ) * 2 ^ L :=
      (sourceScaleParameters C₀ ρ k hC₀ hρ hlarge).2.2
    have hlog : -Real.log ((ρ : ℝ) / k) / Real.log 2 ≤ (L : ℝ) + K :=
      sourceScale_log_ratio hC₀ hρ (hρ.trans_le hk) hgeometry
    filter_upwards [hdata ρ k hρ hlarge] with n H
    exact disagreement_le_of_protectedHistoryInput (law ρ k n).toMeasure (ℱ ρ k n)
      H hI hC₀ hρ hk hC hc hθ hθc hb0 hb1 hepsilon hepsM hlog
  have hbound : ∀ (I : Finset Lattice) {ρ : ℕ}, 0 < ρ →
      (I : Set Lattice) ⊆ vertexBox v ρ → ∀ᶠ k in atTop, ∀ᶠ n in atTop,
        (law ρ k n).toMeasure.real {ω |
          (extendColor (D n) (f ρ k n ω), extendColor (E k) (g ρ k n ω)) ∈
            interiorDisagreement I} ≤ δ ρ k := by
    intro I ρ hρ hI
    exact eventually_atTop.mpr ⟨128 * (C₀ * ρ), fun k hk => hfailure I hρ hk hI⟩
  obtain ⟨μ, hμ⟩ := exists_properLargeLawLimit_of_historyComparisons
    D E law f g hf hg v δ hδ hδ0 hbound
  refine ⟨μ, hμ, hα, hA, ?_⟩
  intro ρ hρ
  constructor
  · intro k hk I hI
    have hp : 0 ≤ ((ρ : ℝ) / k) ^ α :=
      Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
    by_cases hlarge : 128 * (C₀ * ρ) ≤ k
    · obtain ⟨Q⟩ := nonempty_coupling_of_eventualActualHistory
        D (E k) (law ρ k) (f ρ k) (g ρ k) (hf ρ k) (eventually_strict_small_large k)
        μ (S k) I (δ ρ k) hμ (sourceLargeDiamond_exhausts 0)
        (hind ρ k hρ hlarge) (hfailure I hρ hlarge hI)
      have hle : 2 * δ ρ k ≤ A * ((ρ : ℝ) / k) ^ α := by
        rw [show 2 * δ ρ k = (2 * P) * ((ρ : ℝ) / k) ^ α by simp only [δ, mul_assoc]]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp
      exact ⟨⟨Q.law, Q.map_fst, Q.map_snd, Q.independent, Q.disagreement_le.trans hle⟩⟩
    · have hsmall := one_le_small_sourceScale_power (C₀ := C₀) hρ (hρ.trans_le hk)
        hα.le (le_of_lt (Nat.lt_of_not_ge hlarge))
      have hle : 1 ≤ A * ((ρ : ℝ) / k) ^ α :=
        hsmall.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
      have hone : ((μ.prod μ : ProbabilityMeasure _) : Measure _).real
          (properInteriorDisagreement I) ≤ 1 := measureReal_le_one
      refine ⟨{ law := μ.prod μ
                map_fst := by
                  simp only [ProbabilityMeasure.toMeasure_prod, Measure.map_fst_prod,
                    measure_univ, one_smul]
                map_snd := by
                  simp only [ProbabilityMeasure.toMeasure_prod, Measure.map_snd_prod,
                    measure_univ, one_smul]
                independent := ?_
                disagreement_le := hone.trans hle }⟩
      exact ProbabilityTheory.indepFun_prod
        (μ := (μ : Measure ProperColoring)) (ν := (μ : Measure ProperColoring))
        (X := fun (ω : ProperColoring) (z : ↥(Set.univ \ S k)) => ω.1 z.1) (Y := id)
        (measurable_pi_lambda _ fun z => (measurable_pi_apply z.1).comp measurable_subtype_coe)
        measurable_id
  · exact tendsto_protectedRate (P := A) hα ρ

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess.HistoryLimit
