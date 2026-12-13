import SquareIce.RaySpinka.Coupling.DiamondSearch
import SquareIce.RaySpinka.Limit.ProtectedHistoryTranslation

/-! # The limit of uniform proper three-colourings on diamonds

Following Ray–Spinka, Proposition 2.2 and the paragraph after Theorem 3.1,
we compare the laws on two large diamonds with the law on the same smaller
diamond. We prove convergence of all finite cylinder probabilities and then
weak convergence on the space of proper colourings. -/

set_option warningAsError true
set_option autoImplicit false

open scoped ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open SquareIce InfiniteVolume TorusLimit.M7
open FiniteHeight FiniteNativeLawBridge WholeInteriorLimit ProperLimitIdentification
open FiniteAlternating (FiniteSimplyConnected)
open EvenDomainPadding (EvenBoundary)
open ProtectedHistoryTranslation
open NativeColoringCoupling (properColoringEmbedding)

namespace HistoryLimit

noncomputable section

/-- We extend a uniform finite colouring by the prescribed alternating
colours and view its law on all functions from the lattice to the colours. -/
def rawLargeLaw (D : Finset Lattice) :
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

/-- We bound the difference of two cylinder probabilities by the
probability of a disagreement somewhere in the observation set. -/
theorem rawCylinder_dist_le_history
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

private theorem rawCylinder_dist_le_exploration
    {D : Finset Lattice} {t N C₀ : ℕ} {C c b : ℝ}
    (P : RaySpinkaExploration D t N C₀ C c b) (I : Finset Lattice)
    (A : Set (I → ZMod 3)) {r : ℕ} (hI : (I : Set Lattice) ⊆ vertexBox 0 r) :
    dist ((rawLargeLaw D : Measure (Lattice → ZMod 3)).real (cylinder I A))
        ((rawLargeLaw (smallSourceDomain t) : Measure (Lattice → ZMod 3)).real (cylinder I A)) ≤
      P.law.toMeasure.real {ω |
        (extendColor D (P.large ω), extendColor (smallSourceDomain t) (P.small ω)) ∈
          interiorDisagreement (vertexBox 0 r)} := by
  let _ : MeasurableSpace (Coloring (squareLatticeModel D 0 1)) := ⊤
  let _ : MeasurableSingletonClass (Coloring (squareLatticeModel D 0 1)) := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace (Coloring (squareLatticeModel (smallSourceDomain t) 0 1)) := ⊤
  let _ : MeasurableSingletonClass (Coloring (squareLatticeModel (smallSourceDomain t) 0 1)) :=
    ⟨fun _ => trivial⟩
  refine (rawCylinder_dist_le_history D _ P.law P.large P.small
    P.large_marginal P.small_marginal I A).trans (measureReal_mono ?_)
  intro ω hω
  obtain ⟨z, hz, hne⟩ := mem_interiorDisagreement_iff.mp hω
  exact mem_interiorDisagreement_iff.mpr ⟨z, hI hz, hne⟩

/-- We enclose any finite set in a box of positive radius. -/
lemma exists_positive_vertexBox_cover (v : Lattice) (I : Finset Lattice) :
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

/-- At fixed radius the power bound tends to zero. -/
lemma tendsto_protectedRate {P α : ℝ} (hα : 0 < α) (ρ : ℕ) :
    Tendsto (fun k : ℕ => P * ((ρ : ℝ) / k) ^ α) atTop (𝓝 0) := by
  have hratio : Tendsto (fun k : ℕ => (ρ : ℝ) / k) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (ρ : ℝ)
  have hpow := (Real.continuous_rpow_const hα.le).tendsto 0 |>.comp hratio
  have hmul := hpow.const_mul P
  simpa only [Function.comp_apply, Real.zero_rpow (ne_of_gt hα), mul_zero] using hmul

/-- If the error in each cylinder comparison tends to zero as the
smaller domain grows, then all weak subsequential limits agree. -/
theorem exists_properLargeLawLimit_of_comparisons
    (D E : ℕ → Finset Lattice) (v : Lattice) (δ : ℕ → ℕ → ℝ)
    (hδ : ∀ ρ, 0 < ρ → Tendsto (δ ρ) atTop (𝓝 0))
    (hbound : ∀ (I : Finset Lattice) (A : Set (I → ZMod 3)) {ρ : ℕ}, 0 < ρ →
      (I : Set Lattice) ⊆ vertexBox v ρ → ∀ᶠ k in atTop, ∀ᶠ n in atTop,
        dist ((rawLargeLaw (D n) : Measure (Lattice → ZMod 3)).real
          (cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A))
          ((rawLargeLaw (E k) : Measure (Lattice → ZMod 3)).real
          (cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A)) ≤ δ ρ k) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      Tendsto (fun n => extendedColoringProbability (D n)) atTop (𝓝 μ) := by
  classical
  have hcy (I : Finset Lattice) (A : Set (I → ZMod 3)) :
      CauchySeq (fun n => (rawLargeLaw (D n) : Measure (Lattice → ZMod 3)).real
        (cylinder (ι := Lattice) (α := fun _ => ZMod 3) I A)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨ρ, hρ, hIρ⟩ := exists_positive_vertexBox_cover v I
    obtain ⟨k, hk, hb⟩ := (((hδ ρ hρ).eventually
      (gt_mem_nhds (half_pos hε))).and (hbound I A hρ hIρ)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.mp hb
    refine ⟨N, fun n hn m hm => ?_⟩
    exact (dist_triangle_right _ _ _).trans_lt
      ((add_le_add (hN n hn) (hN m hm)).trans_lt (by linarith))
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

end
end HistoryLimit

open HistoryLimit

/-- Ray–Spinka, p. 5. We deduce weak convergence on even diamonds with
boundary colour zero from the finite exploration estimates. -/
theorem exists_diamond_limit
    {C₀ : ℕ} {C c b : ℝ} (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c)
    (hb : 0 < b) (hb₁ : b < 1)
    (hexplore : ∀ t n, 16 ≤ t → ∃ N, Nonempty (RaySpinkaExploration (largeSourceDomain t n) t N C₀ C c b)) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop (𝓝 μ) := by
  obtain ⟨α, A, hα, _, hbound⟩ := exists_diamond_disagreement_bound hC₀ hC hc hb hb₁
  refine exists_properLargeLawLimit_of_comparisons (largeSourceDomain 0) smallSourceDomain
    0 (fun r t => A * ((r : ℝ) / t) ^ α) (fun r _ => tendsto_protectedRate hα r) ?_
  intro I F r hr hI
  filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop (128 * (C₀ * r))] with t ht htr
  filter_upwards [eventually_ge_atTop t] with n hn
  obtain ⟨N, ⟨P⟩⟩ := hexplore t (n - t) ht
  have he : largeSourceDomain 0 n = largeSourceDomain t (n - t) := by
    simp only [largeSourceDomain, Nat.zero_add, Nat.add_sub_of_le hn]
  rw [he]
  exact (rawCylinder_dist_le_exploration P I F hI).trans (hbound hr htr P)

/-- We compare every finite even domain containing the smaller diamond with
the weak limit on centred diamonds. -/
theorem exists_evenDomain_cylinder_bound
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop (𝓝 μ))
    {C₀ : ℕ} {C c b : ℝ} (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c)
    (hb : 0 < b) (hb₁ : b < 1)
    (hexplore : ∀ (t : ℕ) (D : Finset Lattice), FiniteSimplyConnected D → EvenBoundary D →
      smallSourceDomain t ⊆ D → ∃ N, Nonempty (RaySpinkaExploration D t N C₀ C c b)) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧
      ∀ (I : Finset Lattice) (F : Set (I → ZMod 3)) {r t : ℕ}, 1 ≤ r →
        (I : Set Lattice) ⊆ vertexBox 0 r → 128 * (C₀ * r) ≤ t →
        ∀ (D : Finset Lattice), FiniteSimplyConnected D → EvenBoundary D →
          smallSourceDomain t ⊆ D →
          dist ((rawLargeLaw D : Measure (Lattice → ZMod 3)).real (cylinder I F))
            ((μ.map measurable_subtype_coe.aemeasurable : Measure (Lattice → ZMod 3)).real
              (cylinder I F)) ≤ A * ((r : ℝ) / t) ^ α := by
  obtain ⟨α, A, hα, hA, hbound⟩ := exists_diamond_disagreement_bound hC₀ hC hc hb hb₁
  refine ⟨α, 2 * A, hα, by positivity, ?_⟩
  intro I F r t hr hI ht D hD heD hinc
  have hfinite (E : Finset Lattice) (hE : FiniteSimplyConnected E) (heE : EvenBoundary E)
      (hsub : smallSourceDomain t ⊆ E) :
      dist ((rawLargeLaw E : Measure (Lattice → ZMod 3)).real (cylinder I F))
        ((rawLargeLaw (smallSourceDomain t) : Measure (Lattice → ZMod 3)).real (cylinder I F)) ≤
        A * ((r : ℝ) / t) ^ α := by
    obtain ⟨N, ⟨P⟩⟩ := hexplore t E hE heE hsub
    exact (rawCylinder_dist_le_exploration P I F hI).trans (hbound hr ht P)
  have hμraw : Tendsto (fun n => rawLargeLaw (largeSourceDomain 0 n)) atTop
      (𝓝 (μ.map measurable_subtype_coe.aemeasurable)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_subtype_val
  have hμdist := le_of_tendsto
    ((tendsto_real_cylinder_of_tendsto hμraw F).dist tendsto_const_nhds) (b := A * ((r : ℝ) / t) ^ α)
    (by
      filter_upwards [eventually_ge_atTop t] with n hn
      have he : largeSourceDomain 0 n = largeSourceDomain t (n - t) := by
        simp only [largeSourceDomain, Nat.zero_add, Nat.add_sub_of_le hn]
      rw [he]
      exact hfinite _ (TwoSearchCoupling.diamond_simplyConnected _)
        (TwoSearchCoupling.diamond_even _) (smallSourceDomain_strictly_inside t (n - t)).1)
  exact (dist_triangle_right _ _ _).trans (by
    simpa only [two_mul, add_mul] using add_le_add (hfinite D hD heD hinc) hμdist)

/-- If the translated finite laws approach the diamond limit on each
fixed cylinder, the translation preserves the proper-colouring limit. -/
theorem measurePreserving_of_translated_diamond_cylinders
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop (𝓝 μ))
    (z : Lattice)
    (hclose : ∀ (I : Finset Lattice) (F : Set (I → ZMod 3)) (ε : ℝ), 0 < ε →
      ∀ᶠ n in atTop,
        dist ((((extendedColoringProbability (largeSourceDomain 0 n)).map
            (measurable_nativeColorTranslate z).aemeasurable).map
            measurable_subtype_coe.aemeasurable : Measure (Lattice → ZMod 3)).real (cylinder I F))
          ((μ.map measurable_subtype_coe.aemeasurable : Measure (Lattice → ZMod 3)).real
            (cylinder I F)) ≤ ε) :
    MeasurePreserving (nativeColorTranslate z) (μ : Measure ProperColoring) μ := by
  have htrans := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
    (continuous_nativeColorTranslate z)
  have hraw := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ htrans
    continuous_subtype_val
  refine ⟨measurable_nativeColorTranslate z, properColoringEmbedding.map_injective ?_⟩
  change ((μ.map (measurable_nativeColorTranslate z).aemeasurable).map
      measurable_subtype_coe.aemeasurable : Measure (Lattice → ZMod 3)) =
    (μ.map measurable_subtype_coe.aemeasurable : Measure (Lattice → ZMod 3))
  refine MeasureTheory.ext_of_generate_finite (measurableCylinders (fun _ : Lattice => ZMod 3))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp only [measure_univ])
  intro S hS
  obtain ⟨I, F, _, rfl⟩ := (mem_measurableCylinders _).mp hS
  apply (measureReal_eq_measureReal_iff).mp
  apply dist_le_zero.mp
  by_contra! hd
  have hle := le_of_tendsto ((tendsto_real_cylinder_of_tendsto hraw F).dist tendsto_const_nhds)
    (hclose I F _ (half_pos hd))
  linarith only [hle, hd]

/-- The centred diamond limit is invariant under parity-preserving translations.
We compare the two sequences through the same smaller diamond. -/
theorem measurePreserving_evenTranslate_diamond_limit
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop (𝓝 μ))
    {C₀ : ℕ} {C c b : ℝ} (hC₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hc : 0 < c)
    (hb : 0 < b) (hb₁ : b < 1)
    (hexplore : ∀ (t : ℕ) (D : Finset Lattice), FiniteSimplyConnected D → EvenBoundary D →
      smallSourceDomain t ⊆ D → ∃ N, Nonempty (RaySpinkaExploration D t N C₀ C c b))
    (z : Lattice) (hz : EvenVertex z) :
    MeasurePreserving (nativeColorTranslate z) (μ : Measure ProperColoring) μ := by
  have hfinite (n : ℕ) :
      (extendedColoringProbability (largeSourceDomain 0 n)).map
          (measurable_nativeColorTranslate z).aemeasurable =
        extendedColoringProbability (translateDomain z (largeSourceDomain 0 n)) := by
    rw [extendedColoringProbability_map_nativeColorTranslate,
      ← extendedAlternatingColoringProbability_zero_one]
    have hi : translatedEvenColor z 0 1 = 0 := by simp [translatedEvenColor, alternatingColor, hz]
    have heast : ¬ EvenVertex (east z) := fun h => (evenVertex_east_iff z).mp h hz
    have hj : translatedOddColor z 0 1 = 1 := by simp [translatedOddColor, alternatingColor, heast]
    congr 1
  have heven (n : ℕ) : EvenBoundary (translateDomain z (largeSourceDomain 0 n)) := by
    intro v hv
    have hv' := (mem_internalBoundary_translateDomain z _ v.2).mpr hv
    have hD : EvenBoundary (largeSourceDomain 0 n) := by
      simpa only [largeSourceDomain, Nat.zero_add] using (TwoSearchCoupling.diamond_even (n + 2))
    have he : EvenVertex (v.1 + z) := hD _ hv'
    simp only [EvenVertex, Int.even_iff, Prod.fst_add, Prod.snd_add] at he hz ⊢
    omega
  obtain ⟨α, A, hα, _, hbound⟩ :=
    exists_evenDomain_cylinder_bound hμ hC₀ hC hc hb hb₁ hexplore
  apply measurePreserving_of_translated_diamond_cylinders hμ z
  intro I F ε hε
  obtain ⟨r, hr, hI⟩ := exists_positive_vertexBox_cover 0 I
  obtain ⟨t, ht, hrate⟩ := ((eventually_ge_atTop (128 * (C₀ * r))).and
    ((tendsto_protectedRate (P := A) hα r).eventually (gt_mem_nhds hε))).exists
  filter_upwards [(Finset.eventually_all (smallSourceDomain t)).2
    (fun v _ => largeSourceDomain_exhausts 0 (v + z))] with n hn
  rw [hfinite n]
  refine (hbound I F hr hI ht _
    (FiniteGeometry.finiteSimplyConnected_translateDomain z _
      (TwoSearchCoupling.diamond_simplyConnected _))
    (heven n) (fun v hv => (mem_translateDomain z _ v).mpr (hn v hv))).trans hrate.le

end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
