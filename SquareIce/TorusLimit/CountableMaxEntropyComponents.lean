import SquareIce.TorusLimit.MaxEntropyComponentAffinity

set_option autoImplicit false
set_option warningAsError true

/-!
# Countable stationary components of a maximal proper-colouring law

A normalized countable weighted sum of probability measures is a probability
measure. If all its components are stationary, then so is the sum. On the
intended proper-colouring carrier, every positive-mass component of a maximal
countable mixture is maximal: the other components are normalized into one
stationary tail and the checked binary component theorem is applied. The
weight-one endpoint is handled without normalizing an empty tail.
-/

open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment
open unitInterval

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- A normalized NNReal-weighted sum of probability measures has total mass
one. No countability assumption on the index type is needed: a sum with finite
total mass has countable support automatically, and `Measure.sum` supplies the
required measurable-set identity. -/
lemma isProbabilityMeasure_measureSum_nnreal
    {ι α : Type*} [MeasurableSpace α] {c : ι → ℝ≥0}
    (μ : ι → ProbabilityMeasure α) (hc : HasSum c 1) :
    IsProbabilityMeasure (Measure.sum fun i => c i • (μ i : Measure α)) where
  measure_univ := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simpa only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, measure_univ,
      mul_one, ENNReal.coe_one] using ENNReal.tsum_coe_eq hc

/-- The probability law of an independently sampled countable mixture label
and a configuration sampled from the corresponding component. -/
noncomputable def probabilityTsumMix
    {ι α : Type*} [MeasurableSpace α] (c : ι → ℝ≥0)
    (μ : ι → ProbabilityMeasure α) (hc : HasSum c 1) :
    ProbabilityMeasure α :=
  ⟨Measure.sum fun i => c i • (μ i : Measure α),
    isProbabilityMeasure_measureSum_nnreal μ hc⟩

@[simp] lemma coe_probabilityTsumMix
    {ι α : Type*} [MeasurableSpace α] (c : ι → ℝ≥0)
    (μ : ι → ProbabilityMeasure α) (hc : HasSum c 1) :
    (probabilityTsumMix c μ hc : Measure α) =
      Measure.sum fun i => c i • (μ i : Measure α) := rfl

/-- A normalized weighted sum of copies of one law is that law. -/
theorem probabilityTsumMix_const
    {ι α : Type*} [MeasurableSpace α] {c : ι → ℝ≥0}
    (μ : ProbabilityMeasure α) (hc : HasSum c 1) :
    probabilityTsumMix c (fun _ => μ) hc = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro s hs
  simp only [coe_probabilityTsumMix, Measure.sum_apply _ hs, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_coe_eq hc, ENNReal.coe_one, one_mul]

/-- Every weight in a normalized nonnegative family is at most one. -/
lemma weight_le_one_of_hasSum {ι : Type*} {c : ι → ℝ≥0}
    (hc : HasSum c 1) (i : ι) : c i ≤ 1 := by
  refine hasSum_le (fun j => ?_) (hasSum_ite_eq i (c i)) hc
  by_cases hji : j = i
  · subst j
    simp
  · simp [hji]

/-- The weighted sum of measure-preserving laws is measure preserving for the
same measurable transformation. -/
lemma measurePreserving_probabilityTsumMix
    {ι α : Type*} [MeasurableSpace α] {c : ι → ℝ≥0}
    (μ : ι → ProbabilityMeasure α) (hc : HasSum c 1) {f : α → α}
    (hf : Measurable f)
    (hμ : ∀ i, MeasurePreserving f (μ i : Measure α) (μ i : Measure α)) :
    MeasurePreserving f (probabilityTsumMix c μ hc : Measure α)
      (probabilityTsumMix c μ hc : Measure α) := by
  refine ⟨hf, ?_⟩
  change Measure.map f (Measure.sum fun i => c i • (μ i : Measure α)) =
    Measure.sum fun i => c i • (μ i : Measure α)
  rw [Measure.map_sum hf.aemeasurable]
  congr 1
  funext i
  rw [Measure.map_smul, (hμ i).map_eq]

/-- Removing one weight leaves a summable nonnegative family. -/
lemma summable_weight_delete {ι : Type*} {c : ι → ℝ≥0}
    (hc : HasSum c 1) (i : ι) :
    Summable (fun j => if j = i then 0 else c j) := by
  apply NNReal.summable_of_le (f := c) _ hc.summable
  intro j
  by_cases hji : j = i <;> simp [hji]

/-- The deleted weights sum to the complementary mass. -/
lemma hasSum_weight_delete {ι : Type*} {c : ι → ℝ≥0}
    (hc : HasSum c 1) (i : ι) :
    HasSum (fun j => if j = i then 0 else c j) (1 - c i) := by
  let s : ℝ≥0 := ∑' j, if j = i then 0 else c j
  have hs : HasSum (fun j => if j = i then 0 else c j) s :=
    (summable_weight_delete hc i).hasSum
  have heq : (1 : ℝ≥0) = s + c i := eq_add_of_hasSum_ite hc i s hs
  have hval : s = 1 - c i := eq_tsub_of_add_eq heq.symm
  rwa [← hval]

/-- If one weight is one, all the other weights vanish. -/
lemma weight_eq_zero_of_ne_of_weight_eq_one {ι : Type*} {c : ι → ℝ≥0}
    (hc : HasSum c 1) {i : ι} (hci : c i = 1) {j : ι} (hji : j ≠ i) : c j = 0 := by
  have hd := hasSum_weight_delete hc i
  rw [hci] at hd
  have hz : HasSum (fun k => if k = i then 0 else c k) 0 := by
    simpa using hd
  have hz' : ∑' k, (((if k = i then 0 else c k : ℝ≥0) : ℝ≥0∞)) = 0 := by
    simpa using ENNReal.tsum_coe_eq hz
  have hj := (ENNReal.tsum_eq_zero.mp hz') j
  simp only [hji, if_false, ENNReal.coe_eq_zero] at hj
  exact hj

/-- A weight-one countable mixture is just that component. -/
theorem probabilityTsumMix_eq_of_weight_eq_one
    {ι α : Type*} [MeasurableSpace α] {c : ι → ℝ≥0}
    (μ : ι → ProbabilityMeasure α) (hc : HasSum c 1) {i : ι} (hci : c i = 1) :
    probabilityTsumMix c μ hc = μ i := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro s hs
  simp only [coe_probabilityTsumMix, Measure.sum_apply _ hs, Measure.smul_apply]
  rw [tsum_eq_single i]
  · simp [hci]
  · intro j hji
    simp [weight_eq_zero_of_ne_of_weight_eq_one hc hci hji]

/-- The normalized tail weights after deleting an index of weight strictly
less than one. -/
noncomputable def tailWeight {ι : Type*} (c : ι → ℝ≥0) (i : ι) : ι → ℝ≥0 :=
  fun j => if j = i then 0 else (1 - c i)⁻¹ * c j

lemma hasSum_tailWeight {ι : Type*} {c : ι → ℝ≥0}
    (hc : HasSum c 1) {i : ι} (hci : c i < 1) :
    HasSum (tailWeight c i) 1 := by
  have hq : 1 - c i ≠ 0 := by
    exact ne_of_gt (tsub_pos_of_lt hci)
  have h := (hasSum_weight_delete hc i).mul_left (1 - c i)⁻¹
  have hone : (1 - c i)⁻¹ * (1 - c i) = 1 := inv_mul_cancel₀ hq
  rw [hone] at h
  apply h.congr_fun
  intro j
  by_cases hji : j = i <;> simp [tailWeight, hji]

/-- Singleton/tail regrouping of a countable weighted measure. The weights and
all measure normalizations are exact, including the complementary scalar. -/
theorem probabilityTsumMix_eq_probabilityMix_component_tail
    {ι α : Type*} [MeasurableSpace α] {c : ι → ℝ≥0}
    (μ : ι → ProbabilityMeasure α) (hc : HasSum c 1)
    {i : ι} (hci₁ : c i < 1) :
    let p : I := ⟨(c i : ℝ), (c i).coe_nonneg,
      (weight_le_one_of_hasSum hc i : (c i : ℝ) ≤ 1)⟩
    probabilityTsumMix c μ hc =
      probabilityMix p (μ i) (probabilityTsumMix (tailWeight c i) μ
        (hasSum_tailWeight hc hci₁)) := by
  dsimp only
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro s hs
  have hpi : toNNReal (⟨(c i : ℝ), (c i).coe_nonneg,
      (weight_le_one_of_hasSum hc i : (c i : ℝ) ≤ 1)⟩ : I) = c i := by
    apply NNReal.eq
    simp
  have hqi : toNNReal (σ (⟨(c i : ℝ), (c i).coe_nonneg,
      (weight_le_one_of_hasSum hc i : (c i : ℝ) ≤ 1)⟩ : I)) = 1 - c i := by
    apply NNReal.eq
    simp [NNReal.coe_sub (weight_le_one_of_hasSum hc i)]
  simp only [coe_probabilityTsumMix, Measure.sum_apply _ hs, probabilityMix,
    ProbabilityMeasure.coe_mk, Measure.add_apply, Measure.smul_apply, hpi, hqi]
  rw [ENNReal.tsum_eq_add_tsum_ite i]
  congr 1
  simp only [ENNReal.smul_def, smul_eq_mul]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  by_cases hji : j = i
  · subst j
    simp [tailWeight]
  · have hq : 1 - c i ≠ 0 := ne_of_gt (tsub_pos_of_lt hci₁)
    have hweight : (1 - c i) * ((1 - c i)⁻¹ * c j) = c j := by
      rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    simp only [hji, if_false, tailWeight]
    rw [← mul_assoc, ← ENNReal.coe_mul, hweight]

/-- The fixed-box maximal-entropy interface determines the actual entropy
 density, since the global box-count ratio is the matching upper bound. -/
theorem tendsto_boxEntropyDensity_of_isMaxEntropyColoringLaw
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : IsMaxEntropyColoringLaw boxTopologicalEntropy μ) :
    Tendsto (fun m => probabilityEntropy (boxLaw μ m) / (((m + 1 : ℕ) : ℝ)) ^ 2)
      atTop (𝓝 boxTopologicalEntropy) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_boxEntropyRatio (fun m => hμ.2 m) (boxEntropy_div_le_boxEntropyRatio μ)

/-- **Countable discrete component affinity on the intended carrier.** Every
positive-weight stationary component of a maximal normalized countable mixture
is itself a maximal proper-colouring law. No extremality, uniqueness,
ergodicity, or maximality of the normalized tail is assumed. -/
theorem isMaxEntropyColoringLaw_component_of_probabilityTsumMix
    {ι : Type*} {c : ι → ℝ≥0} (μ : ι → ProbabilityMeasure ProperColoring)
    (hc : HasSum c 1)
    (hstat : ∀ i z, MeasurePreserving (nativeColorTranslate z)
      (μ i : Measure ProperColoring) (μ i : Measure ProperColoring))
    (hmix : IsMaxEntropyColoringLaw boxTopologicalEntropy
      (probabilityTsumMix c μ hc))
    {i : ι} (hci : 0 < c i) :
    IsMaxEntropyColoringLaw boxTopologicalEntropy (μ i) := by
  by_cases hci_one : c i = 1
  · rw [probabilityTsumMix_eq_of_weight_eq_one μ hc hci_one] at hmix
    exact hmix
  have hci_lt : c i < 1 := lt_of_le_of_ne (weight_le_one_of_hasSum hc i) hci_one
  let p : I := ⟨(c i : ℝ), (c i).coe_nonneg,
    (weight_le_one_of_hasSum hc i : (c i : ℝ) ≤ 1)⟩
  have hp₀ : 0 < (p : ℝ) := by
    exact_mod_cast hci
  have hp₁ : (p : ℝ) < 1 := by
    exact_mod_cast hci_lt
  have htail : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (probabilityTsumMix (tailWeight c i) μ (hasSum_tailWeight hc hci_lt) :
        Measure ProperColoring)
      (probabilityTsumMix (tailWeight c i) μ (hasSum_tailWeight hc hci_lt) :
        Measure ProperColoring) := by
    intro z
    exact measurePreserving_probabilityTsumMix μ (hasSum_tailWeight hc hci_lt)
      (measurable_nativeColorTranslate z) (fun j => hstat j z)
  apply (maximalStationaryMixtureComponents_boxTopologicalEntropy
    (hstat i) htail p hp₀ hp₁ ?_).1
  have hregroup := probabilityTsumMix_eq_probabilityMix_component_tail μ hc hci_lt
  dsimp only at hregroup
  rw [← hregroup]
  exact hmix

/-- Entropy-rate form of countable component affinity. -/
theorem tendsto_boxEntropyDensity_component_of_probabilityTsumMix
    {ι : Type*} {c : ι → ℝ≥0} (μ : ι → ProbabilityMeasure ProperColoring)
    (hc : HasSum c 1)
    (hstat : ∀ i z, MeasurePreserving (nativeColorTranslate z)
      (μ i : Measure ProperColoring) (μ i : Measure ProperColoring))
    (hmix : IsMaxEntropyColoringLaw boxTopologicalEntropy
      (probabilityTsumMix c μ hc))
    {i : ι} (hci : 0 < c i) :
    Tendsto (fun m => probabilityEntropy (boxLaw (μ i) m) /
      (((m + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 boxTopologicalEntropy) :=
  tendsto_boxEntropyDensity_of_isMaxEntropyColoringLaw
    (isMaxEntropyColoringLaw_component_of_probabilityTsumMix μ hc hstat hmix hci)

end
end SquareIce.TorusLimit.M7
