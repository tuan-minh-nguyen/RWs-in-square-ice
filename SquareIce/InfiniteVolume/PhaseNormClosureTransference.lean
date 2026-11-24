import SquareIce.InfiniteVolume.GeneralPPhaseConvolutionTransference

/-!
# Operator-norm closure of augmented-action transference

Finite-window transference also controls differences of kernels.  Consequently a
raw operator-norm approximation transfers to an operator-norm approximation on
Nguyen's phase-augmented action, with no summability requirement on the limiting
raw operator.  This is an operator-limit statement, not a singular Mikhlin
multiplier theorem and not a square-ice response estimate.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.NormClosureTransference

open SquareIce InfiniteVolume MassiveMultiplier
open SquareIce.Transference SquareIce.Transference.Untruncated
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference
open SquareIce.InfiniteVolume.PhaseAugmented.UntruncatedL2

noncomputable section

set_option maxHeartbeats 800000

private lemma rawConvolutionOperator_sub (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K L : TwoIndex → ℂ} (hK : Summable K) (hL : Summable L) :
    rawConvolutionOperator p (K - L) =
      rawConvolutionOperator p K - rawConvolutionOperator p L := by
  unfold rawConvolutionOperator
  rw [← (summable_rawConvolutionOperator_terms p hK).tsum_sub
    (summable_rawConvolutionOperator_terms p hL)]
  apply tsum_congr
  intro z
  exact sub_smul (K z) (L z) _

private lemma phaseSeriesLpOperator_sub (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {K L : TwoIndex → ℂ}
    (hK : Summable K) (hL : Summable L) :
    phaseSeriesLpOperator D p (K - L) =
      phaseSeriesLpOperator D p K - phaseSeriesLpOperator D p L := by
  unfold phaseSeriesLpOperator
  rw [← (summable_phaseLp_terms D p hK).tsum_sub
    (summable_phaseLp_terms D p hL)]
  apply tsum_congr
  intro z
  exact sub_smul (rawReflect K z) (rawReflect L z) _

private theorem hasStrongType_kernelConvolution_of_rawOperatorNorm_le
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {K : TwoIndex → ℂ} (hK : Summable K)
    {C : ℝ} (h : ‖rawConvolutionOperator p K‖ ≤ C) :
    HasStrongType (kernelConvolution K) p p Measure.count Measure.count
      (ENNReal.ofReal C) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans h
  intro f hf
  let v : RawLp p := hf.toLp f
  have hrep := coeFn_rawConvolutionOperator p hK v
  have hfn : (v : TwoIndex → ℂ) =ᵐ[Measure.count] f := MemLp.coeFn_toLp hf
  have hfn' : ∀ n, v n = f n := Measure.ae_count_iff.mp hfn
  have hconv : kernelConvolution K (v : TwoIndex → ℂ) = kernelConvolution K f := by
    funext n
    unfold kernelConvolution
    apply tsum_congr
    intro m
    rw [hfn' m]
  have hout : (rawConvolutionOperator p K v : TwoIndex → ℂ) =ᵐ[Measure.count]
      kernelConvolution K f := by
    rw [← hconv]
    exact hrep
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  have hnorm : ‖rawConvolutionOperator p K v‖ ≤ C * ‖v‖ :=
    (rawConvolutionOperator p K).le_of_opNorm_le h v
  have henorm : ‖rawConvolutionOperator p K v‖ₑ ≤
      ENNReal.ofReal C * ‖v‖ₑ := by
    calc
      ‖rawConvolutionOperator p K v‖ₑ =
          ENNReal.ofReal ‖rawConvolutionOperator p K v‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (C * ‖v‖) := ENNReal.ofReal_le_ofReal hnorm
      _ = ENNReal.ofReal C * ‖v‖ₑ := by
        rw [ENNReal.ofReal_mul hC, ofReal_norm]
  calc
    eLpNorm (kernelConvolution K f) p Measure.count =
        ‖rawConvolutionOperator p K v‖ₑ := by
      rw [Lp.enorm_def]
      exact eLpNorm_congr_ae hout.symm
    _ ≤ ENNReal.ofReal C * ‖v‖ₑ := henorm
    _ = ENNReal.ofReal C * eLpNorm f p Measure.count := by
      rw [Lp.enorm_def, eLpNorm_congr_ae hfn]

/-- The individual summable-kernel comparison at continuous-operator level.
The raw constant is its genuine operator norm, not an `ℓ¹` upper bound. -/
theorem norm_phaseSeriesLpOperator_le_rawConvolutionOperator
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : p ≠ 0) {K : TwoIndex → ℂ} (hK : Summable K) :
    ‖phaseSeriesLpOperator D p K‖ ≤ ‖rawConvolutionOperator (p : ℝ≥0∞) K‖ := by
  apply norm_phaseSeriesLpOperator_le D p hp hK
    (C := ‖rawConvolutionOperator (p : ℝ≥0∞) K‖₊)
  rw [← enorm_eq_nnnorm, ← ofReal_norm]
  exact hasStrongType_kernelConvolution_of_rawOperatorNorm_le
    (p : ℝ≥0∞) hK (le_refl _)

private lemma norm_phaseSeriesLpOperator_sub_le_rawConvolutionOperator_sub
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : p ≠ 0) {K L : TwoIndex → ℂ} (hK : Summable K) (hL : Summable L) :
    ‖phaseSeriesLpOperator D p K - phaseSeriesLpOperator D p L‖ ≤
      ‖rawConvolutionOperator (p : ℝ≥0∞) K - rawConvolutionOperator (p : ℝ≥0∞) L‖ := by
  rw [← phaseSeriesLpOperator_sub D p hK hL,
    ← rawConvolutionOperator_sub (p : ℝ≥0∞) hK hL]
  exact norm_phaseSeriesLpOperator_le_rawConvolutionOperator D p hp (hK.sub hL)

private lemma cauchySeq_phaseSeriesLpOperator_of_tendsto_raw
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : p ≠ 0) {K : ℕ → TwoIndex → ℂ} (hK : ∀ n, Summable (K n))
    {A : RawLp (p : ℝ≥0∞) →L[ℂ] RawLp (p : ℝ≥0∞)}
    (hA : Tendsto (fun n => rawConvolutionOperator (p : ℝ≥0∞) (K n))
      atTop (𝓝 A)) :
    CauchySeq (fun n => phaseSeriesLpOperator D p (K n)) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hA.cauchySeq ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  exact (norm_phaseSeriesLpOperator_sub_le_rawConvolutionOperator_sub
    D p hp (hK m) (hK n)).trans_lt (by
      simpa only [dist_eq_norm] using hN m hm n hn)

/-- A transferred operator-norm limit has at most the limiting raw norm. -/
theorem norm_phaseSeriesLpOperator_limit_le_of_tendsto_raw
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : p ≠ 0) {K : ℕ → TwoIndex → ℂ} (hK : ∀ n, Summable (K n))
    {A : RawLp (p : ℝ≥0∞) →L[ℂ] RawLp (p : ℝ≥0∞)}
    {B : Lp ℂ (p : ℝ≥0∞) (law D) →L[ℂ] Lp ℂ (p : ℝ≥0∞) (law D)}
    (hA : Tendsto (fun n => rawConvolutionOperator (p : ℝ≥0∞) (K n))
      atTop (𝓝 A))
    (hB : Tendsto (fun n => phaseSeriesLpOperator D p (K n)) atTop (𝓝 B)) :
    ‖B‖ ≤ ‖A‖ := by
  apply le_of_tendsto_of_tendsto' hB.norm hA.norm
  intro n
  exact (norm_phaseSeriesLpOperator_le_rawConvolutionOperator D p hp (hK n)).trans
    (le_refl _)

/-- **Operator-norm closure of actual augmented-action transference.**
Summable raw convolution operators approximating `A` in norm produce an actual
phase-action operator limit `B`, with `‖B‖ ≤ ‖A‖`.  No summability of a kernel
representing `A`, and no preassigned phase-side limit, is required. -/
theorem exists_phaseSeriesLpOperator_limit_of_tendsto_raw
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : p ≠ 0) {K : ℕ → TwoIndex → ℂ} (hK : ∀ n, Summable (K n))
    {A : RawLp (p : ℝ≥0∞) →L[ℂ] RawLp (p : ℝ≥0∞)}
    (hA : Tendsto (fun n => rawConvolutionOperator (p : ℝ≥0∞) (K n))
      atTop (𝓝 A)) :
    ∃ B : Lp ℂ (p : ℝ≥0∞) (law D) →L[ℂ] Lp ℂ (p : ℝ≥0∞) (law D),
      Tendsto (fun n => phaseSeriesLpOperator D p (K n)) atTop (𝓝 B) ∧
        ‖B‖ ≤ ‖A‖ := by
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_phaseSeriesLpOperator_of_tendsto_raw D p hp hK hA)
  exact ⟨B, hB, norm_phaseSeriesLpOperator_limit_le_of_tendsto_raw D p hp hK hA hB⟩

/-- Literal-lattice form of operator-norm closure.  The dictionary
`KLat n z = K n ((finTwoArrowEquiv ℤ).symm z)` is held fixed at every stage;
there is no reflection inserted into the actual positive-translation action. -/
theorem exists_convolutionOperator_limit_of_tendsto_raw
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : p ≠ 0) {K : ℕ → TwoIndex → ℂ} (hK : ∀ n, Summable (K n))
    (KLat : ℕ → Lattice → ℂ)
    (hrepr : ∀ n z, KLat n z = K n ((finTwoArrowEquiv ℤ).symm z))
    {A : RawLp (p : ℝ≥0∞) →L[ℂ] RawLp (p : ℝ≥0∞)}
    (hA : Tendsto (fun n => rawConvolutionOperator (p : ℝ≥0∞) (K n))
      atTop (𝓝 A)) :
    ∃ B : Lp ℂ (p : ℝ≥0∞) (law D) →L[ℂ] Lp ℂ (p : ℝ≥0∞) (law D),
      Tendsto (fun n => convolutionOperator D (p : ℝ≥0∞) (KLat n)) atTop (𝓝 B) ∧
        ‖B‖ ≤ ‖A‖ := by
  obtain ⟨B, hB, hbound⟩ :=
    exists_phaseSeriesLpOperator_limit_of_tendsto_raw D p hp hK hA
  have heq : (fun n => convolutionOperator D (p : ℝ≥0∞) (KLat n)) =
      (fun n => phaseSeriesLpOperator D p (K n)) := by
    funext n
    exact (phaseSeriesLpOperator_eq_actual D p (K n) (KLat n) (hrepr n)).symm
  rw [heq]
  exact ⟨B, hB, hbound⟩

/-- Observable-level form of the transferred operator-norm closure estimate. -/
theorem norm_phaseSeriesLpOperator_limit_apply_le_of_tendsto_raw
    (D : StationaryModel) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : p ≠ 0) {K : ℕ → TwoIndex → ℂ} (hK : ∀ n, Summable (K n))
    {A : RawLp (p : ℝ≥0∞) →L[ℂ] RawLp (p : ℝ≥0∞)}
    {B : Lp ℂ (p : ℝ≥0∞) (law D) →L[ℂ] Lp ℂ (p : ℝ≥0∞) (law D)}
    (hA : Tendsto (fun n => rawConvolutionOperator (p : ℝ≥0∞) (K n))
      atTop (𝓝 A))
    (hB : Tendsto (fun n => phaseSeriesLpOperator D p (K n)) atTop (𝓝 B))
    (v : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖B v‖ ≤ ‖A‖ * ‖v‖ := by
  exact B.le_of_opNorm_le
    (norm_phaseSeriesLpOperator_limit_le_of_tendsto_raw D p hp hK hA hB) v

end

end SquareIce.InfiniteVolume.PhaseAugmented.NormClosureTransference
