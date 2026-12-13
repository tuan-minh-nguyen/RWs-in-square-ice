import SquareIce.Components.Crossings.ActualOrderedCrossingStatistics

set_option warningAsError true

/-!
# Sharp geometric tail sums for DKKLM crossing counts

This file proves the tail-sum step in Remark 19.2 separately from the open
crossing-tail probability estimate.  For a natural count `N`, the bound
`μ {ω | j ≤ N ω} ≤ C * q ^ j` gives `∫ N ≤ C * q / (1-q)`.  Applying the
slightly weaker `C / (1-q)` form to half of the published even ordered
crossing count supplies its exact factor two.

No independence, DKKLM recursion, or intended full-plane law is assumed.
-/

open scoped ENNReal NNReal BigOperators ProbabilityTheory
open MeasureTheory Set Filter

namespace SquareIce.DKKLMSharpFirstMoment

/-- The elementary `0/1` layer at height `m` of a natural-valued count. -/
def natLayer {Ω : Type*} (N : Ω → ℕ) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if m < N ω then 1 else 0

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : Ω → ℕ}

lemma measurable_natLayer (hN : Measurable N) (m : ℕ) :
    Measurable (natLayer N m) := by
  unfold natLayer
  exact Measurable.ite (measurableSet_lt measurable_const hN)
    measurable_const measurable_const

lemma lintegral_natLayer (hN : Measurable N) (m : ℕ) :
    ∫⁻ ω, natLayer N m ω ∂μ = μ {ω | m < N ω} := by
  have hs : MeasurableSet {ω | m < N ω} :=
    measurableSet_lt measurable_const hN
  simpa only [natLayer, Set.indicator_apply, Set.mem_ofPred_eq, one_mul] using
    (lintegral_indicator_const (μ := μ) hs (1 : ℝ≥0∞))

omit [MeasurableSpace Ω] in
/-- Exact layer-cake decomposition of a natural count in `ℝ≥0∞`. -/
lemma natCast_eq_tsum_natLayer (N : Ω → ℕ) (ω : Ω) :
    (N ω : ℝ≥0∞) = ∑' m, natLayer N m ω := by
  symm
  calc
    (∑' m, natLayer N m ω) = ∑ m ∈ Finset.range (N ω), natLayer N m ω := by
      apply tsum_eq_sum
      intro m hm
      have hnot : ¬m < N ω := by simpa using hm
      simp [natLayer, hnot]
    _ = ∑ _m ∈ Finset.range (N ω), (1 : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro m hm
      simp [natLayer, Finset.mem_range.mp hm]
    _ = (N ω : ℝ≥0∞) := by simp

/-- Sharp lower-Lebesgue-integral bound.  Indexing the tail from one produces
`C * q / (1 - q)`, not merely `C / (1 - q)`. -/
theorem lintegral_natCast_le_mul_div_of_geometric_tail
    (hN : Measurable N) {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (htail : ∀ j : ℕ, μ {ω | j ≤ N ω} ≤ ENNReal.ofReal (C * q ^ j)) :
    ∫⁻ ω, (N ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (C * q / (1 - q)) := by
  have hterm (m : ℕ) : μ {ω | m < N ω} ≤ ENNReal.ofReal (C * q ^ (m + 1)) := by
    have hs : {ω | m < N ω} = {ω | m + 1 ≤ N ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      omega
    rw [hs]
    exact htail (m + 1)
  have hnonneg (m : ℕ) : 0 ≤ C * q ^ (m + 1) :=
    mul_nonneg hC (pow_nonneg hq0 _)
  have hsummable : Summable (fun m : ℕ => C * q ^ (m + 1)) := by
    have hs := (summable_geometric_of_lt_one hq0 hq1).mul_left (C * q)
    apply hs.congr
    intro m
    rw [pow_succ']
    ring
  have hsum : (∑' m : ℕ, C * q ^ (m + 1)) = C * q / (1 - q) := by
    calc
      (∑' m : ℕ, C * q ^ (m + 1)) = ∑' m : ℕ, (C * q) * q ^ m := by
        apply tsum_congr
        intro m
        rw [pow_succ']
        ring
      _ = (C * q) * ∑' m : ℕ, q ^ m := tsum_mul_left
      _ = (C * q) * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
      _ = C * q / (1 - q) := by rw [div_eq_mul_inv]
  calc
    (∫⁻ ω, (N ω : ℝ≥0∞) ∂μ) = ∫⁻ ω, ∑' m, natLayer N m ω ∂μ := by
      apply lintegral_congr
      intro ω
      rw [natCast_eq_tsum_natLayer]
    _ = ∑' m, ∫⁻ ω, natLayer N m ω ∂μ := by
      rw [lintegral_tsum]
      intro m
      exact (measurable_natLayer hN m).aemeasurable
    _ = ∑' m, μ {ω | m < N ω} := by
      apply tsum_congr
      intro m
      exact lintegral_natLayer hN m
    _ ≤ ∑' m, ENNReal.ofReal (C * q ^ (m + 1)) := by
      exact ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' m : ℕ, C * q ^ (m + 1)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hsummable]
    _ = ENNReal.ofReal (C * q / (1 - q)) := by rw [hsum]

/-- The geometric bound implies that the natural count is integrable. -/
theorem integrable_natCast_of_geometric_tail [IsProbabilityMeasure μ]
    (hN : Measurable N) {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (htail : ∀ j : ℕ, μ {ω | j ≤ N ω} ≤ ENNReal.ofReal (C * q ^ j)) :
    Integrable (fun ω => (N ω : ℝ)) μ := by
  have hmeas : Measurable (fun ω => (N ω : ℝ)) :=
    MeasurableEmbedding.natCast.measurable.comp hN
  have hnonneg : 0 ≤ᵐ[μ] fun ω => (N ω : ℝ) :=
    Filter.Eventually.of_forall (fun _ => Nat.cast_nonneg _)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnonneg]
  have hlin := lintegral_natCast_le_mul_div_of_geometric_tail hN hC hq0 hq1 htail
  have heq : (∫⁻ ω, ENNReal.ofReal (N ω : ℝ) ∂μ) = ∫⁻ ω, (N ω : ℝ≥0∞) ∂μ := by
    apply lintegral_congr
    intro ω
    exact ENNReal.ofReal_natCast (N ω)
  rw [heq]
  exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top

/-- Sharp real-expectation form of the geometric tail sum. -/
theorem integral_natCast_le_mul_div_of_geometric_tail [IsProbabilityMeasure μ]
    (hN : Measurable N) {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (htail : ∀ j : ℕ, μ {ω | j ≤ N ω} ≤ ENNReal.ofReal (C * q ^ j)) :
    (∫ ω, (N ω : ℝ) ∂μ) ≤ C * q / (1 - q) := by
  have hmeas : Measurable (fun ω => (N ω : ℝ)) :=
    MeasurableEmbedding.natCast.measurable.comp hN
  have hnonneg : 0 ≤ᵐ[μ] fun ω => (N ω : ℝ) :=
    Filter.Eventually.of_forall (fun _ => Nat.cast_nonneg _)
  have hlin := lintegral_natCast_le_mul_div_of_geometric_tail hN hC hq0 hq1 htail
  have hlin' : (∫⁻ ω, ENNReal.ofReal (N ω : ℝ) ∂μ) ≤
      ENNReal.ofReal (C * q / (1 - q)) := by
    simpa only [ENNReal.ofReal_natCast] using hlin
  have htop : (∫⁻ ω, ENNReal.ofReal (N ω : ℝ) ∂μ) < ∞ := by
    have heq : (∫⁻ ω, ENNReal.ofReal (N ω : ℝ) ∂μ) = ∫⁻ ω, (N ω : ℝ≥0∞) ∂μ := by
      apply lintegral_congr
      intro ω
      exact ENNReal.ofReal_natCast (N ω)
    rw [heq]
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas.aestronglyMeasurable]
  have hreal := (ENNReal.toReal_le_toReal htop.ne ENNReal.ofReal_ne_top).2 hlin'
  have hden : 0 ≤ C * q / (1 - q) := by positivity
  simpa only [ENNReal.ofReal_natCast, ENNReal.toReal_ofReal hden] using hreal

/-- The standard, slightly weaker form used in DKKLM Remark 19.2. -/
theorem integral_natCast_le_div_of_geometric_tail [IsProbabilityMeasure μ]
    (hN : Measurable N) {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (htail : ∀ j : ℕ, μ {ω | j ≤ N ω} ≤ ENNReal.ofReal (C * q ^ j)) :
    (∫ ω, (N ω : ℝ) ∂μ) ≤ C / (1 - q) := by
  calc
    (∫ ω, (N ω : ℝ) ∂μ) ≤ C * q / (1 - q) :=
      integral_natCast_le_mul_div_of_geometric_tail hN hC hq0 hq1 htail
    _ ≤ C / (1 - q) := by
      apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ 1 - q)
      nlinarith

/-- If an even count is literally twice `N`, its bound gains exactly two. -/
theorem integral_two_mul_natCast_le_two_mul_div_of_geometric_tail
    [IsProbabilityMeasure μ] (hN : Measurable N) {C q : ℝ}
    (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (htail : ∀ j : ℕ, μ {ω | j ≤ N ω} ≤ ENNReal.ofReal (C * q ^ j)) :
    (∫ ω, ((2 * N ω : ℕ) : ℝ) ∂μ) ≤ 2 * C / (1 - q) := by
  have hmean := integral_natCast_le_div_of_geometric_tail hN hC hq0 hq1 htail
  calc
    (∫ ω, ((2 * N ω : ℕ) : ℝ) ∂μ) = ∫ ω, (2 : ℝ) * (N ω : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      norm_num
    _ = (2 : ℝ) * ∫ ω, (N ω : ℝ) ∂μ := integral_const_mul _ _
    _ ≤ (2 : ℝ) * (C / (1 - q)) := by nlinarith
    _ = 2 * C / (1 - q) := by ring

end SquareIce.DKKLMSharpFirstMoment

namespace SquareIce.OrderedRectangleCrossings

open Components InfiniteVolume EnvironmentCompact TorusLimit
open SquareIce.DKKLMSharpFirstMoment

/-- DKKLM's tail-sum conversion for the literal published even crossing
counter under a measurable observation map. -/
theorem integral_actualOrderedCrossingZ_le_two_mul_div_of_geometric_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (crossings : Ω → Environment) (hmeas : Measurable crossings)
    (x : Lattice) (t : ℝ) (d : Fin 4) {C q : ℝ}
    (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (htail : ∀ j : ℕ, μ {ω | 2 * j ≤ actualOrderedCrossingZ (crossings ω) x t d} ≤
      ENNReal.ofReal (C * q ^ j)) :
    (∫ ω, (actualOrderedCrossingZ (crossings ω) x t d : ℝ) ∂μ) ≤
      2 * C / (1 - q) := by
  let N : Ω → ℕ := fun ω => actualOrderedCrossingPairCount (crossings ω) x t d
  have hN : Measurable N :=
    (measurable_actualOrderedCrossingPairCount_native x t d).comp hmeas
  have hNtail : ∀ j : ℕ, μ {ω | j ≤ N ω} ≤ ENNReal.ofReal (C * q ^ j) := by
    intro j
    have hs : {ω | j ≤ N ω} =
        {ω | 2 * j ≤ actualOrderedCrossingZ (crossings ω) x t d} := by
      ext ω
      simp only [Set.mem_ofPred_eq, N, actualOrderedCrossingPairCount]
      omega
    rw [hs]
    exact htail j
  have hmean := integral_two_mul_natCast_le_two_mul_div_of_geometric_tail
    hN hC hq0 hq1 hNtail
  apply le_trans _ hmean
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [actualOrderedCrossingZ_eq_two_mul_pairCount]

/-- The same conversion on the actual `Environment`. -/
theorem integral_actualOrderedCrossingZ_native_le_two_mul_div_of_geometric_tail
    (μ : Measure Environment) [IsProbabilityMeasure μ]
    (x : Lattice) (t : ℝ) (d : Fin 4) {C q : ℝ}
    (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (htail : ∀ j : ℕ, μ {ω | 2 * j ≤ actualOrderedCrossingZ ω x t d} ≤
      ENNReal.ofReal (C * q ^ j)) :
    (∫ ω, (actualOrderedCrossingZ ω x t d : ℝ) ∂μ) ≤ 2 * C / (1 - q) := by
  simpa only [id_eq] using integral_actualOrderedCrossingZ_le_two_mul_div_of_geometric_tail
    μ id measurable_id x t d hC hq0 hq1 htail

/-- Conditional form of the DKKLM (325) to (326) tail-sum step. -/
theorem integral_cond_actualOrderedCrossingZ_le_two_mul_div_of_geometric_tail
    (μ : Measure Environment) [IsProbabilityMeasure μ] (E : Set Environment)
    (hE : μ E ≠ 0) (x : Lattice) (t : ℝ) (d : Fin 4) {C q : ℝ}
    (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (htail : ∀ j : ℕ, (μ[|E]) {ω | 2 * j ≤ actualOrderedCrossingZ ω x t d} ≤
      ENNReal.ofReal (C * q ^ j)) :
    (∫ ω, (actualOrderedCrossingZ ω x t d : ℝ) ∂(μ[|E])) ≤ 2 * C / (1 - q) := by
  let _ : IsProbabilityMeasure (μ[|E]) := ProbabilityTheory.cond_isProbabilityMeasure hE
  exact integral_actualOrderedCrossingZ_native_le_two_mul_div_of_geometric_tail
    (μ[|E]) x t d hC hq0 hq1 htail

/-- Exact scalar form of Remark 19.2: base `q = 1 - c ^ ρ` yields the
published upper bound `2 / c ^ ρ`. -/
theorem integral_cond_actualOrderedCrossingZ_le_two_div_rpow
    (μ : Measure Environment) [IsProbabilityMeasure μ] (E : Set Environment)
    (hE : μ E ≠ 0) (x : Lattice) (t : ℝ) (d : Fin 4) {c ρ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hρ : 0 < ρ)
    (htail : ∀ j : ℕ, (μ[|E]) {ω | 2 * j ≤ actualOrderedCrossingZ ω x t d} ≤
      ENNReal.ofReal ((1 - c ^ ρ) ^ j)) :
    (∫ ω, (actualOrderedCrossingZ ω x t d : ℝ) ∂(μ[|E])) ≤ 2 / c ^ ρ := by
  have hcρ0 : 0 < c ^ ρ := Real.rpow_pos_of_pos hc ρ
  have hcρ1 : c ^ ρ < 1 := Real.rpow_lt_one hc.le hc1 hρ
  have hq0 : 0 ≤ 1 - c ^ ρ := by linarith
  have hq1 : 1 - c ^ ρ < 1 := by linarith
  have h := integral_cond_actualOrderedCrossingZ_le_two_mul_div_of_geometric_tail
    μ E hE x t d (C := 1) (q := 1 - c ^ ρ) (by norm_num) hq0 hq1 (by
      intro j
      simpa only [one_mul] using htail j)
  simpa only [mul_one, sub_sub_cancel] using h

end SquareIce.OrderedRectangleCrossings
