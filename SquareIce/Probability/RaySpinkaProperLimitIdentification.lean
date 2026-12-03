/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaNativeColoringCoupling
import SquareIce.Probability.RaySpinkaLocalMixingLimitM7
import SquareIce.TorusLimit.CommonLimitConstruction
import SquareIce.TorusLimit.Bridge.CommonLimitBridge

/-!
# Proper full-plane limits and their native square-ice marginal

A weak limit of raw configurations need not be given as a measure on the
proper-colouring subtype.  The first theorem below lifts such a limit when
the approximants are exactly the raw images of proper-colouring laws.  It
also proves convergence on the proper subtype, rather than choosing arbitrary
proper values on an improper null set.

The second theorem uses the genuine finite-box entropy package and the sourced
maximal-entropy uniqueness input to identify the anchored arrow marginal with
the manuscript's balanced full-plane law.  The supplied
`IsMaxEntropyColoringLaw` hypothesis is the Ray--Spinka limiting law's cited
maximal-entropy property; no covariance or coupling conclusion is contained in
it.  The final definition discharges the `hμ` argument of the existing native
exterior-coupling adapter, leaving only its actual raw coupling as input.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.M7

namespace SquareIce.RaySpinka.ProperLimitIdentification

open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.NativeCellCovariance
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.TorusLimit.CommonLimitConstruction
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy

noncomputable section
set_option warningAsError true

/-- On a discrete finite alphabet, weak convergence gives convergence of every
fixed cylinder probability. -/
theorem tendsto_real_cylinder_of_tendsto {V A : Type*} [Countable V] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {η : ℕ → ProbabilityMeasure (V → A)} {τ : ProbabilityMeasure (V → A)}
    (hτ : Tendsto η atTop (𝓝 τ)) {I : Finset V} (E : Set (I → A)) :
    Tendsto (fun i => (η i : Measure (V → A)).real (cylinder I E)) atTop
      (𝓝 ((τ : Measure (V → A)).real (cylinder I E))) := by
  have hclopen : IsClopen (cylinder (ι := V) (α := fun _ => A) I E) := by
    change IsClopen ((I.restrict (π := fun _ : V => A)) ⁻¹' E)
    exact (isClopen_discrete E).preimage (Finset.continuous_restrict I)
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hτ)
    (BoundedContinuousFunction.indicator (cylinder I E) hclopen)
  simpa only [Function.comp_def, BoundedContinuousFunction.indicator_apply,
    Pi.one_apply, integral_indicator_one hclopen.1.measurableSet] using hweak

/-- Full fields having exactly the visible finite marginals converge to the
same law as the original padded fields.  No relation between the arbitrary
values outside the visible domains is required. -/
theorem tendsto_of_tendsto_paddedLaw_of_marginal_compat {V A : Type*}
    [Countable V] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (μ : ℕ → M7.FieldLaw V A) (ν : ℕ → ProbabilityMeasure (V → A))
    (hcompat : ∀ i {I : Finset V} (hID : (I : Set V) ⊆ (μ i).domain),
      M7.FieldLaw.ambientMarginal (ν i) I = (μ i).marginal hID)
    (hD : ∀ v : V, ∀ᶠ i in atTop, v ∈ (μ i).domain)
    (a₀ : A) {π : ProbabilityMeasure (V → A)}
    (hπ : Tendsto (fun i => (μ i).paddedLaw a₀) atTop (𝓝 π)) :
    Tendsto ν atTop (𝓝 π) := by
  classical
  apply tendsto_nhds_of_unique_mapClusterPt
  intro τ hτ
  apply ProbabilityMeasure.toMeasure_injective
  refine MeasureTheory.ext_of_generate_finite (measurableCylinders (fun _ : V => A))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro C hC
    obtain ⟨I, E, hE, rfl⟩ := (mem_measurableCylinders _).mp hC
    apply (measureReal_eq_measureReal_iff).mp
    have hev : (fun i => (ν i : Measure (V → A)).real (cylinder I E)) =ᶠ[atTop]
        (fun i => ((μ i).paddedLaw a₀ : Measure (V → A)).real (cylinder I E)) := by
      have hDI : ∀ᶠ i in atTop, (I : Set V) ⊆ (μ i).domain := by
        filter_upwards [(Finset.eventually_all I).2 (fun v _hv => hD v)] with i hi
        exact fun _v hv => hi _ hv
      filter_upwards [hDI] with i hID
      rw [M7.FieldLaw.paddedLaw_cylinder_real a₀ hID E MeasurableSet.of_discrete]
      have h := congrArg (fun ρ : Measure (I → A) => ρ.real E)
        (congrArg ProbabilityMeasure.toMeasure (hcompat i hID))
      rw [M7.FieldLaw.ambientMarginal_toMeasure,
        map_measureReal_apply (Finset.measurable_restrict I) hE] at h
      exact h
    obtain ⟨ψ, hψτ, hψtop⟩ := hτ.exists_seq_tendsto
    have hleft := tendsto_real_cylinder_of_tendsto hψτ E
    have hright := (tendsto_real_cylinder_of_tendsto hπ E).comp hψtop
    exact tendsto_nhds_unique (hleft.congr' (hψtop hev)) hright
  · simp

/-- Every raw weak limit of full proper-colouring laws is the raw image of a
unique proper-colouring weak limit.  Compactness is used only on the actual
proper subtype; the raw limit identifies every cluster through the closed
subtype embedding. -/
theorem exists_properColoringLimit_of_tendsto_map_val
    (ν : ℕ → ProbabilityMeasure ProperColoring)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun i => (ν i).map measurable_subtype_coe.aemeasurable)
      atTop (𝓝 π)) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      Tendsto ν atTop (𝓝 μ) ∧
        μ.map measurable_subtype_coe.aemeasurable = π := by
  obtain ⟨μ, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq ν
  have hcluster : ∀ (ρ : ProbabilityMeasure ProperColoring) (ψ : ℕ → ℕ),
      StrictMono ψ → Tendsto (ν ∘ ψ) atTop (𝓝 ρ) →
        ρ.map measurable_subtype_coe.aemeasurable = π := by
    intro ρ ψ hψ hρ
    have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (ν ∘ ψ) ρ hρ continuous_subtype_val
    exact tendsto_nhds_unique hmap (hπ.comp hψ.tendsto_atTop)
  have hμπ : μ.map measurable_subtype_coe.aemeasurable = π :=
    hcluster μ φ hφ hlim
  refine ⟨μ, ?_, hμπ⟩
  apply M7.tendsto_of_cluster_eq ν μ
  intro ρ ψ hψ hρ
  apply ProbabilityMeasure.toMeasure_injective
  apply properColoringEmbedding.map_injective
  change (ρ.map measurable_subtype_coe.aemeasurable : Measure (Lattice → ZMod 3)) =
    (μ.map measurable_subtype_coe.aemeasurable : Measure (Lattice → ZMod 3))
  rw [hcluster ρ ψ hψ hρ, hμπ]

/-- The visible-domain Ray--Spinka limit and its full proper extensions have
one and the same proper-subtype limit. -/
theorem exists_properColoringLimit_of_tendsto_paddedLaw
    (μ : ℕ → M7.FieldLaw Lattice (ZMod 3))
    (ν : ℕ → ProbabilityMeasure ProperColoring)
    (hcompat : ∀ i {I : Finset Lattice} (hID : (I : Set Lattice) ⊆ (μ i).domain),
      M7.FieldLaw.ambientMarginal ((ν i).map measurable_subtype_coe.aemeasurable) I =
        (μ i).marginal hID)
    (hD : ∀ v : Lattice, ∀ᶠ i in atTop, v ∈ (μ i).domain)
    (a₀ : ZMod 3) {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun i => (μ i).paddedLaw a₀) atTop (𝓝 π)) :
    ∃ ρ : ProbabilityMeasure ProperColoring,
      Tendsto ν atTop (𝓝 ρ) ∧ ρ.map measurable_subtype_coe.aemeasurable = π := by
  apply exists_properColoringLimit_of_tendsto_map_val ν
  exact tendsto_of_tendsto_paddedLaw_of_marginal_compat μ
    (fun i => (ν i).map measurable_subtype_coe.aemeasurable) hcompat hD a₀ hπ

/-- The proper-limit theorem already gives the exact raw marginal, so no
improper configuration is assigned an arbitrary replacement value. -/
theorem rawRange_eq_one_of_properColoringLimit
    {μ : ProbabilityMeasure ProperColoring}
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hμπ : μ.map measurable_subtype_coe.aemeasurable = π) :
    (π : Measure (Lattice → ZMod 3))
      (Set.range (Subtype.val : ProperColoring → Lattice → ZMod 3)) = 1 := by
  rw [← hμπ]
  change Measure.map (Subtype.val : ProperColoring → Lattice → ZMod 3)
    (μ : Measure ProperColoring)
      (Set.range (Subtype.val : ProperColoring → Lattice → ZMod 3)) = 1
  rw [Measure.map_apply measurable_subtype_coe measurableSet_range_properColoring]
  have hpre : (Subtype.val : ProperColoring → Lattice → ZMod 3) ⁻¹'
      Set.range (Subtype.val : ProperColoring → Lattice → ZMod 3) = Set.univ := by
    ext c
    simp
    exact c.2
  rw [hpre, measure_univ]

/-- Apply an arbitrary permutation of the three colours. -/
def coloringPermutation (e : ZMod 3 ≃ ZMod 3) (c : ProperColoring) : ProperColoring where
  val v := e (c.1 v)
  property v := by
    constructor
    · intro h
      exact (c.2 v).1 (e.injective h)
    · intro h
      exact (c.2 v).2 (e.injective h)

lemma measurable_coloringPermutation (e : ZMod 3 ≃ ZMod 3) :
    Measurable (coloringPermutation e) := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro v
  exact (Measurable.of_discrete : Measurable (fun s : ZMod 3 => e s)).comp
    ((measurable_pi_apply v).comp measurable_subtype_coe)

lemma continuous_coloringPermutation (e : ZMod 3 ≃ ZMod 3) :
    Continuous (coloringPermutation e) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  exact (continuous_of_discreteTopology : Continuous (fun s : ZMod 3 => e s)).comp
    ((continuous_apply v).comp continuous_subtype_val)

/-- The same permutation on a finite proper box colouring. -/
def boxColoringPermutation (n : ℕ) (e : ZMod 3 ≃ ZMod 3) :
    BoxColoring n → BoxColoring n := fun c =>
  ⟨fun v => e (c.1 v), by
    intro v w hvw heq
    exact c.2 hvw (e.injective heq)⟩

@[simp] lemma boxRestriction_coloringPermutation (n : ℕ) (e : ZMod 3 ≃ ZMod 3)
    (c : ProperColoring) :
    boxRestriction n (coloringPermutation e c) =
      boxColoringPermutation n e (boxRestriction n c) := rfl

@[simp] lemma nativeColorTranslate_coloringPermutation (e : ZMod 3 ≃ ZMod 3)
    (z : Lattice) (c : ProperColoring) :
    nativeColorTranslate z (coloringPermutation e c) =
      coloringPermutation e (nativeColorTranslate z c) := rfl

/-- The pushforward of a proper-colouring law by a colour permutation. -/
noncomputable def coloringPermutationLaw (μ : ProbabilityMeasure ProperColoring)
    (e : ZMod 3 ≃ ZMod 3) : ProbabilityMeasure ProperColoring :=
  μ.map (measurable_coloringPermutation e).aemeasurable

/-- Finite Shannon entropy is invariant under pushforward by an equivalence. -/
lemma probabilityEntropy_marginal_equiv {α β : Type*}
    [Fintype α] [Fintype β] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : ProbabilityMeasure α) (e : α ≃ β) :
    probabilityEntropy (marginal μ e) = probabilityEntropy μ := by
  classical
  apply le_antisymm
  · exact probabilityEntropy_marginal_le μ e
  · have h := probabilityEntropy_marginal_le (marginal μ e) e.symm
    have hcomp : marginal (marginal μ e) e.symm = μ := by
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map e.symm (Measure.map e (μ : Measure α)) = μ
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      have heq : e.symm ∘ e = id := by
        funext a
        exact e.symm_apply_apply a
      rw [heq, Measure.map_id]
    calc
      probabilityEntropy μ = probabilityEntropy (marginal (marginal μ e) e.symm) :=
        congrArg probabilityEntropy hcomp.symm
      _ ≤ probabilityEntropy (marginal μ e) := h

/-- Finite-box restriction intertwines the full and finite colour
permutations at the level of laws. -/
theorem boxLaw_coloringPermutationLaw (μ : ProbabilityMeasure ProperColoring)
    (e : ZMod 3 ≃ ZMod 3) (n : ℕ) :
    boxLaw (coloringPermutationLaw μ e) n =
      marginal (boxLaw μ n) (boxColoringPermutation n e) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (boxRestriction n)
    (Measure.map (coloringPermutation e) (μ : Measure ProperColoring)) =
      Measure.map (boxColoringPermutation n e)
        (Measure.map (boxRestriction n) (μ : Measure ProperColoring))
  rw [Measure.map_map (measurable_boxRestriction n)
    (measurable_coloringPermutation e),
    Measure.map_map Measurable.of_discrete (measurable_boxRestriction n)]
  congr 1

/-- Every permutation of a stationary maximal-entropy law is again stationary
and maximal-entropy. -/
theorem isMaxEntropyColoringLaw_coloringPermutationLaw {htop : ℝ}
    {μ : ProbabilityMeasure ProperColoring}
    (hmax : IsMaxEntropyColoringLaw htop μ) (e : ZMod 3 ≃ ZMod 3) :
    IsMaxEntropyColoringLaw htop (coloringPermutationLaw μ e) := by
  constructor
  · intro z
    refine ⟨measurable_nativeColorTranslate z, ?_⟩
    change Measure.map (nativeColorTranslate z)
      (Measure.map (coloringPermutation e) (μ : Measure ProperColoring)) =
        Measure.map (coloringPermutation e) μ
    rw [Measure.map_map (measurable_nativeColorTranslate z)
      (measurable_coloringPermutation e)]
    have heq : nativeColorTranslate z ∘ coloringPermutation e =
        coloringPermutation e ∘ nativeColorTranslate z := by
      funext c
      exact nativeColorTranslate_coloringPermutation e z c
    rw [heq, ← Measure.map_map (measurable_coloringPermutation e)
      (measurable_nativeColorTranslate z), (hmax.1 z).map_eq]
  · intro n
    rw [boxLaw_coloringPermutationLaw]
    let he : BoxColoring n ≃ BoxColoring n :=
      { toFun := boxColoringPermutation n e
        invFun := boxColoringPermutation n e.symm
        left_inv := by
          intro c
          apply Subtype.ext
          funext v
          exact e.symm_apply_apply (c.1 v)
        right_inv := by
          intro c
          apply Subtype.ext
          funext v
          exact e.apply_symm_apply (c.1 v) }
    change htop ≤ probabilityEntropy (marginal (boxLaw μ n) he) /
      (((n + 1 : ℕ) : ℝ)) ^ 2
    rw [probabilityEntropy_marginal_equiv]
    exact hmax.2 n

/-- **Permutation invariance from maximal-entropy uniqueness.**  No separate
colour-symmetry hypothesis is needed. -/
theorem measurePreserving_coloringPermutation_of_maxEntropy {htop : ℝ}
    (U : MaxEntropyColoringUniquenessInput htop)
    {μ : ProbabilityMeasure ProperColoring}
    (hmax : IsMaxEntropyColoringLaw htop μ) (e : ZMod 3 ≃ ZMod 3) :
    MeasurePreserving (coloringPermutation e) (μ : Measure ProperColoring) μ := by
  refine ⟨measurable_coloringPermutation e, ?_⟩
  have heq : coloringPermutationLaw μ e = μ :=
    U.eq_of_isMaxEntropyColoringLaw
      (isMaxEntropyColoringLaw_coloringPermutationLaw hmax e) hmax
  exact congrArg ProbabilityMeasure.toMeasure heq

/-- The finite balanced-source entropy bound in the normalization used by the
common-limit bridge. -/
lemma balancedEntropyLower_le_boxEntropy (k : ℕ) :
    balancedEntropyLower k ≤ probabilityEntropy
      (boxLaw (shiftedColoringLaw (balancedProbability k)) (2 * k + 1)) := by
  unfold balancedEntropyLower evenTorusSide
  convert log_card_sub_boundary_le_balancedBoxEntropy k using 1
  push_cast
  ring

/-- The supplied raw rectangular limit and the supplied full balanced limit
are the same law.  All finite entropy estimates used here are proved on their
actual finite uniform sources. -/
theorem balancedLaw_eq_rectangularLaw
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) : E.law = H.law := by
  apply E.law_unique
  exact balanced_native_tendsto H U balancedEntropyLower_le_boxEntropy

/-- A Ray--Spinka limiting proper-colouring law with its cited maximal-entropy
property is exactly the independently colour-shifted manuscript law. -/
theorem coloringLaw_eq_shifted_balancedLaw_of_maxEntropy
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) {μ : ProbabilityMeasure ProperColoring}
    (hmax : IsMaxEntropyColoringLaw boxTopologicalEntropy μ) :
    μ = shiftedColoringLaw E.law := by
  rw [balancedLaw_eq_rectangularLaw H U E]
  exact U.eq_of_isMaxEntropyColoringLaw hmax
    (isMaxEntropyColoringLaw_shifted_rectangularLimit H)

/-- The independently shifted native law disintegrates to exactly the native
law times the uniform colour law. -/
theorem disintegratedColoringLaw_shiftedColoringLaw
    (π : ProbabilityMeasure Environment) :
    disintegratedColoringLaw (shiftedColoringLaw π) =
      π.prod uniformShiftProbability := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map coloringIceMeasurableEquiv.symm
    (Measure.map shiftedIceColoring
      ((π : Measure Environment).prod uniformShiftMeasure)) =
        (π : Measure Environment).prod uniformShiftMeasure
  rw [Measure.map_map coloringIceMeasurableEquiv.symm.measurable
    measurable_shiftedIceColoring]
  have heq : coloringIceMeasurableEquiv.symm ∘ shiftedIceColoring = id := by
    funext p
    exact coloringIceMeasurableEquiv.symm_apply_apply p
  rw [heq, Measure.map_id]

/-- **Actual joint arrow/origin-colour law.**  This is the manuscript's
`Law(ω,c(0)) = π ⊗ Unif{0,1,2}` on its actual balanced model. -/
theorem disintegratedColoringLaw_eq_balancedModel_prod_uniform
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) {μ : ProbabilityMeasure ProperColoring}
    (hmax : IsMaxEntropyColoringLaw boxTopologicalEntropy μ) :
    disintegratedColoringLaw μ = E.law.prod uniformShiftProbability := by
  rw [coloringLaw_eq_shifted_balancedLaw_of_maxEntropy H U E hmax,
    disintegratedColoringLaw_shiftedColoringLaw]

/-- Cyclic colour permutations preserve the identified Ray--Spinka law. -/
theorem measurePreserving_colorTranslation_of_maxEntropy
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) {μ : ProbabilityMeasure ProperColoring}
    (hmax : IsMaxEntropyColoringLaw boxTopologicalEntropy μ) (t : ZMod 3) :
    MeasurePreserving (colorTranslation t) (μ : Measure ProperColoring) μ := by
  rw [coloringLaw_eq_shifted_balancedLaw_of_maxEntropy H U E hmax]
  exact measurePreserving_colorTranslation_shiftedColoringLaw E.law t

/-- In particular the origin colour is exactly uniform on the actual identified
law, independently of the whole anchored environment by the preceding theorem. -/
theorem originColorLaw_eq_uniform_of_maxEntropy
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) {μ : ProbabilityMeasure ProperColoring}
    (hmax : IsMaxEntropyColoringLaw boxTopologicalEntropy μ) :
    originColorLaw μ = uniformShiftProbability := by
  rw [coloringLaw_eq_shifted_balancedLaw_of_maxEntropy H U E hmax,
    originColorLaw_shiftedColoringLaw]

/-- **Actual common full-plane marginal.**  The anchored arrow law of the
Ray--Spinka maximal-entropy limit is exactly `E.model.π`. -/
theorem map_environmentOfColoring_eq_balancedModel
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) {μ : ProbabilityMeasure ProperColoring}
    (hmax : IsMaxEntropyColoringLaw boxTopologicalEntropy μ) :
    Measure.map environmentOfColoring (μ : Measure ProperColoring) = E.model.π := by
  have hμ := coloringLaw_eq_shifted_balancedLaw_of_maxEntropy H U E hmax
  have ha : anchoredEnvironmentLaw μ = E.law := by
    rw [hμ, anchoredEnvironmentLaw_shiftedColoringLaw]
  exact congrArg ProbabilityMeasure.toMeasure ha

/-- Direct downstream use: the result above discharges the common-marginal
argument of the previously verified proper-colouring/native coupling adapter.
The quantitative raw exterior coupling remains a separate input for A1. -/
noncomputable def nativeExteriorCouplingOfRaySpinkaProperLaw
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) {μ : ProbabilityMeasure ProperColoring}
    (hmax : IsMaxEntropyColoringLaw boxTopologicalEntropy μ)
    (C : Set Lattice) (r : Lattice → ℝ)
    (c : LimitCoupling.ExteriorCoupling
      (μ.map measurable_subtype_coe.aemeasurable)
      (μ.map measurable_subtype_coe.aemeasurable) Set.univ C r) :
    NativeExteriorCoupling E.model Set.univ
      (arrowUnsupportedBy (Set.univ \ C))
      (fun q => r q.2 + r (q.2 - arrowPrevious q.1)) :=
  nativeExteriorCouplingOfRawColoring E.model μ
    (map_environmentOfColoring_eq_balancedModel H U E hmax) C r c

end

end SquareIce.RaySpinka.ProperLimitIdentification
