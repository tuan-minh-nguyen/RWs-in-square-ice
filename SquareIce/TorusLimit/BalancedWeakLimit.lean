import SquareIce.TorusLimit.BalancedConditioning

/-!
# Weak cluster points of the DKKLM-balanced torus laws

The balanced sector is the actual one-sided zero-winding condition used in
DKKLM conditioning, not the smaller both-zero-winding sector.  Translation and
reversal preserve it.  Consequently its uniform positive-even torus laws have
stationary, reversal-invariant weak cluster points.  Fixed normalized-height
differences are centered at finite volume and in every such cluster, and their
second moments converge along the defining subsequence.

No uniqueness assertion, full Gibbs property, or logarithmic variance bound is
made here.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Translations preserve the DKKLM-balanced sector. -/
lemma balanced_translate {n : ℕ} [NeZero n] (z : Vertex n) (ω : IceEnvironment n)
    (hω : Balanced ω) : Balanced (z +ᵥ ω) := by
  rcases z with ⟨a, b⟩
  intro x
  have hx := hω (x + a)
  calc
    ∑ y : ZMod n, arrowIntValue (((a, b) +ᵥ ω).1.arrow (x, y) 0) =
        ∑ y : ZMod n, arrowIntValue (ω.1.arrow (x + a, y + b) 0) := rfl
    _ = ∑ y : ZMod n, arrowIntValue (ω.1.arrow (x + a, y) 0) := by
      simpa only [AddAction.toPerm_apply, vadd_eq_add, add_comm] using
        (Equiv.sum_comp (AddAction.toPerm b)
          (fun y : ZMod n => arrowIntValue (ω.1.arrow (x + a, y) 0)))
    _ = 0 := hx

/-- Global arrow reversal preserves balancedness. -/
lemma balanced_reverse {n : ℕ} [NeZero n] (ω : IceEnvironment n)
    (hω : Balanced ω) : Balanced (reverse ω) := by
  intro a
  have h := hω a
  calc
    ∑ b : ZMod n, arrowIntValue ((reverse ω).1.arrow (a, b) 0) =
        -(∑ b : ZMod n, arrowIntValue (ω.1.arrow (a, b) 0)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      simp
    _ = 0 := by rw [h, neg_zero]

/-- Translation as an equivalence of the balanced sector. -/
def balancedTranslateEquiv (n : ℕ) [NeZero n] (z : Vertex n) :
    BalancedEnvironment n ≃ BalancedEnvironment n :=
  (translateEquiv n z).subtypeEquiv (fun ω => by
    constructor
    · exact balanced_translate z ω
    · intro h
      have hb := balanced_translate (-z) ((translateEquiv n z) ω) h
      simpa only [translateEquiv, AddAction.toPerm_apply, neg_vadd_vadd] using hb)

/-- Reversal as an involutive equivalence of the balanced sector. -/
def balancedReverseEquiv (n : ℕ) [NeZero n] :
    BalancedEnvironment n ≃ BalancedEnvironment n where
  toFun ω := ⟨reverse ω.1, balanced_reverse ω.1 ω.2⟩
  invFun ω := ⟨reverse ω.1, balanced_reverse ω.1 ω.2⟩
  left_inv ω := by apply Subtype.ext; exact reverse_reverse ω.1
  right_inv ω := by apply Subtype.ext; exact reverse_reverse ω.1

lemma balancedMeasure_translate (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] (z : Vertex n) :
    Measure.map (balancedTranslateEquiv n z) (balancedMeasure n) =
      balancedMeasure n :=
  uniformPmfMeasure_map_equiv (balancedTranslateEquiv n z)

lemma balancedMeasure_reverse (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] :
    Measure.map (balancedReverseEquiv n) (balancedMeasure n) =
      balancedMeasure n :=
  uniformPmfMeasure_map_equiv (balancedReverseEquiv n)

lemma measurable_balancedLift (n : ℕ) [NeZero n] :
    Measurable (fun ω : BalancedEnvironment n => periodicLift ω.1) :=
  (measurable_periodicLift n).comp Measurable.of_discrete

/-- The balanced cylinder law is exactly translation invariant. -/
lemma balancedFiniteVolumeMeasure_translate (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] (z : Lattice) :
    Measure.map (translate z) (balancedFiniteVolumeMeasure n) =
      balancedFiniteVolumeMeasure n := by
  unfold balancedFiniteVolumeMeasure
  rw [Measure.map_map (InfiniteVolume.measurable_translate z)
    (measurable_balancedLift n)]
  simp only [Function.comp_def]
  simp_rw [← periodicLift_translate]
  calc
    Measure.map (fun x => periodicLift (vertexMod n z +ᵥ x.1))
        (balancedMeasure n) =
      Measure.map (fun ω : BalancedEnvironment n => periodicLift ω.1)
        (Measure.map (balancedTranslateEquiv n (vertexMod n z))
          (balancedMeasure n)) := by
      rw [Measure.map_map (measurable_balancedLift n) Measurable.of_discrete]
      rfl
    _ = _ := by rw [balancedMeasure_translate]

/-- The balanced cylinder law is exactly reversal invariant. -/
lemma balancedFiniteVolumeMeasure_reverse (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] :
    Measure.map SquareIce.reverse (balancedFiniteVolumeMeasure n) =
      balancedFiniteVolumeMeasure n := by
  unfold balancedFiniteVolumeMeasure
  rw [Measure.map_map InfiniteVolume.measurable_reverse
    (measurable_balancedLift n)]
  simp only [Function.comp_def]
  simp_rw [← periodicLift_reverse]
  calc
    Measure.map (fun x => periodicLift (reverse x.1)) (balancedMeasure n) =
      Measure.map (fun ω : BalancedEnvironment n => periodicLift ω.1)
        (Measure.map (balancedReverseEquiv n) (balancedMeasure n)) := by
      rw [Measure.map_map (measurable_balancedLift n) Measurable.of_discrete]
      rfl
    _ = _ := by rw [balancedMeasure_reverse]

/-- The uniform balanced law on the positive even torus of side `2*(k+1)`. -/
noncomputable def balancedProbability (k : ℕ) : ProbabilityMeasure Environment :=
  ⟨balancedFiniteVolumeMeasure (2 * (k + 1)), inferInstance⟩

@[simp] lemma balancedProbability_toMeasure (k : ℕ) :
    (balancedProbability k : Measure Environment) =
      balancedFiniteVolumeMeasure (2 * (k + 1)) := rfl

@[simp] lemma balancedProbability_map_translate (k : ℕ) (z : Lattice) :
    (balancedProbability k).map (continuous_translate z).measurable.aemeasurable =
      balancedProbability k := by
  apply ProbabilityMeasure.toMeasure_injective
  exact balancedFiniteVolumeMeasure_translate (2 * (k + 1)) z

@[simp] lemma balancedProbability_map_reverse (k : ℕ) :
    (balancedProbability k).map continuous_reverse.measurable.aemeasurable =
      balancedProbability k := by
  apply ProbabilityMeasure.toMeasure_injective
  exact balancedFiniteVolumeMeasure_reverse (2 * (k + 1))

/-- Existence of a weakly convergent subsequence of the genuine balanced
positive-even torus laws. -/
theorem exists_balanced_cluster :
    ∃ π : ProbabilityMeasure Environment, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (balancedProbability ∘ φ) atTop (𝓝 π) := by
  exact SeqCompactSpace.tendsto_subseq balancedProbability

/-- Translation invariance passes to each balanced weak cluster law. -/
theorem measurePreserving_translate_of_balanced_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π)) (z : Lattice) :
    MeasurePreserving (translate z) (π : Measure Environment) (π : Measure Environment) := by
  refine ⟨InfiniteVolume.measurable_translate z, ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (balancedProbability ∘ φ) π hlim (continuous_translate z)
  have hm' : Tendsto (balancedProbability ∘ φ) atTop
      (𝓝 (π.map (continuous_translate z).measurable.aemeasurable)) := by
    simpa only [Function.comp_def, balancedProbability_map_translate] using hm
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hm' hlim)

/-- Reversal invariance passes to each balanced weak cluster law. -/
theorem measurePreserving_reverse_of_balanced_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π)) :
    MeasurePreserving SquareIce.reverse (π : Measure Environment)
      (π : Measure Environment) := by
  refine ⟨InfiniteVolume.measurable_reverse, ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (balancedProbability ∘ φ) π hlim continuous_reverse
  have hm' : Tendsto (balancedProbability ∘ φ) atTop
      (𝓝 (π.map continuous_reverse.measurable.aemeasurable)) := by
    simpa only [Function.comp_def, balancedProbability_map_reverse] using hm
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hm' hlim)

/-- A balanced cluster law as an actual stationary environment model. -/
noncomputable def stationaryModelOfBalancedCluster
    (π : ProbabilityMeasure Environment) (φ : ℕ → ℕ)
    (hlim : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π)) : StationaryModel where
  π := (π : Measure Environment)
  probability := inferInstance
  stationary z := measurePreserving_translate_of_balanced_cluster hlim z

/-- Existence of a stationary, reversal-invariant weak cluster point of the
actual DKKLM-balanced torus sequence. -/
theorem exists_stationary_reversal_invariant_balanced_cluster :
    ∃ D : StationaryModel, ∃ π : ProbabilityMeasure Environment, ∃ φ : ℕ → ℕ,
      D.π = (π : Measure Environment) ∧ StrictMono φ ∧
      Tendsto (balancedProbability ∘ φ) atTop (𝓝 π) ∧
      MeasurePreserving SquareIce.reverse D.π D.π := by
  obtain ⟨π, φ, hφ, hlim⟩ := exists_balanced_cluster
  let D := stationaryModelOfBalancedCluster π φ hlim
  refine ⟨D, π, φ, rfl, hφ, hlim, ?_⟩
  exact measurePreserving_reverse_of_balanced_cluster hlim

/-- Every fixed normalized-height difference is centered under every finite
balanced torus law. -/
theorem balanced_integral_heightDifference_eq_zero (k : ℕ) (x y : Lattice) :
    ∫ ω, heightDifferenceFunction x y ω ∂(balancedProbability k : Measure Environment) = 0 := by
  apply integral_heightDifference_eq_zero
  exact ⟨InfiniteVolume.measurable_reverse,
    balancedFiniteVolumeMeasure_reverse (2 * (k + 1))⟩

/-- Centering also holds at every balanced weak cluster point. -/
theorem integral_heightDifference_eq_zero_of_balanced_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π)) (x y : Lattice) :
    ∫ ω, heightDifferenceFunction x y ω ∂(π : Measure Environment) = 0 :=
  integral_heightDifference_eq_zero
    (measurePreserving_reverse_of_balanced_cluster hlim) x y

/-- Height-difference second moments for the genuine balanced sequence. -/
noncomputable def balancedHeightSecondMoment (k : ℕ) (x y : Lattice) : ℝ :=
  heightSecondMoment (balancedProbability k : Measure Environment) x y

/-- Every fixed balanced height-difference second moment converges along the
subsequence defining a weak cluster. -/
theorem tendsto_balancedHeightSecondMoment
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π)) (x y : Lattice) :
    Tendsto (fun k => balancedHeightSecondMoment (φ k) x y) atTop
      (𝓝 (heightSecondMoment (π : Measure Environment) x y)) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    (heightSecondObservable x y)
  simpa only [Function.comp_def, balancedHeightSecondMoment, heightSecondMoment,
    heightSecondObservable_apply] using h

/-- Eventual finite balanced-height bounds pass to any balanced weak cluster.
This is only a transfer theorem: the DCHLRR finite-volume bounds remain input. -/
theorem balanced_heightSecondMoment_bounds_of_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π))
    (x y : Lattice) (A B : ℝ)
    (hA : ∀ᶠ k in atTop, A ≤ balancedHeightSecondMoment k x y)
    (hB : ∀ᶠ k in atTop, balancedHeightSecondMoment k x y ≤ B) :
    A ≤ heightSecondMoment (π : Measure Environment) x y ∧
      heightSecondMoment (π : Measure Environment) x y ≤ B := by
  have ht := tendsto_balancedHeightSecondMoment hlim x y
  exact ⟨ge_of_tendsto ht (hφ.tendsto_atTop.eventually hA),
    le_of_tendsto ht (hφ.tendsto_atTop.eventually hB)⟩

/-- Pushforward commutes with conditioning on an event specified by its
preimage.  No positivity assumption is needed: both sides are zero when the
conditioning event has measure zero. -/
lemma map_cond_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α → β) (s : Set β)
    (hf : Measurable f) (hs : MeasurableSet s) :
    Measure.map f (μ[|f ⁻¹' s]) = (Measure.map f μ)[|s] := by
  ext t ht
  rw [Measure.map_apply hf ht, ProbabilityTheory.cond_apply (hs.preimage hf),
    ProbabilityTheory.cond_apply hs, Measure.map_apply hf hs,
    Measure.map_apply hf (hs.inter ht), ← Set.preimage_inter]

/-- Vanishing gain of normalized height over one horizontal torus period,
viewed as a literal cylinder event in full-plane environment space. -/
def horizontalPeriodZero (n : ℕ) : Set Environment :=
  {η | normalizedHeight η ((n : ℤ), 0) = 0}

lemma measurableSet_horizontalPeriodZero (n : ℕ) :
    MeasurableSet (horizontalPeriodZero n) := by
  exact measurableSet_eq_fun (continuous_normalizedHeight_int ((n : ℤ), 0)).measurable
    measurable_const

/-- On an `n`-periodic lift, the horizontal period-height event is precisely
the additional winding constraint which remains after balanced conditioning. -/
lemma preimage_horizontalPeriodZero (n : ℕ) [NeZero n] :
    (periodicLift : IceEnvironment n → Environment) ⁻¹' horizontalPeriodZero n =
      {ω | ZeroHorizontalWinding ω} := by
  ext ω
  change normalizedHeight (periodicLift ω) ((n : ℤ), 0) = 0 ↔ ZeroHorizontalWinding ω
  rw [periodicLift_horizontal_period, zeroHorizontalWinding_iff_base]
  exact neg_eq_zero

/-- A nonempty both-zero-winding sector makes the balanced sector nonempty. -/
noncomputable instance balancedNonemptyOfZeroWindingNonempty (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] : Nonempty (BalancedEnvironment n) :=
  let ω := Classical.arbitrary (ZeroWindingEnvironment n)
  ⟨⟨ω.1, ω.2.1⟩⟩

/-- Exact DKKLM/DCHLRR sector comparison on cylinder space: after balanced
conditioning, the further condition `horizontalPeriodZero` gives the actual
both-zero-winding law. -/
theorem zeroWindingFiniteVolumeMeasure_eq_cond_balancedFiniteVolumeMeasure
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)] :
    zeroWindingFiniteVolumeMeasure n =
      (balancedFiniteVolumeMeasure n)[|horizontalPeriodZero n] := by
  rw [zeroWindingFiniteVolumeMeasure_eq_balanced_then_horizontal_cond,
    balancedFiniteVolumeMeasure_eq_cond, ← preimage_horizontalPeriodZero]
  exact map_cond_preimage ((uniformMeasure n)[|{ω | Balanced ω}]) periodicLift
    (horizontalPeriodZero n) (measurable_periodicLift n)
    (measurableSet_horizontalPeriodZero n)

/-- The same exact conditional comparison for the positive-even sequences used
for weak-cluster extraction. -/
theorem zeroWindingProbability_eq_cond_balancedProbability (k : ℕ) :
    (zeroWindingProbability k : Measure Environment) =
      (balancedProbability k : Measure Environment)[|horizontalPeriodZero (2 * (k + 1))] := by
  exact zeroWindingFiniteVolumeMeasure_eq_cond_balancedFiniteVolumeMeasure (2 * (k + 1))

end
end SquareIce.TorusLimit
