import SquareIce.Analysis.O2MassZeroCovariance
import SquareIce.Analysis.O2StationaryComparison
import SquareIce.Analysis.O2ProjectionFatou

set_option warningAsError true

/-!
# Finite-exponent bounds for the backward curl projection

The forward Hodge projection has finite-exponent bounds in
`O2GeneralVectorProjection`.  This module treats the distinct backward-curl
channel.  The positive-mass bounds come from the native `comparisonW` Hodge
matrix and are transferred to the representative defined in `L²`.  Fatou then
passes them to the actual curl projection on the same augmented action.

No mass-zero kernel, operator-norm convergence, periodic model, or additional
covariance/independence assumption is introduced.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2HodgeProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2StationaryComparison
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ProjectionFatou
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ExponentCompatibility
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ManuscriptMultiplier
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2CellProjectionLp
open SquareIce.MassiveHeat
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePVector

noncomputable section

/-- The mass-independent bound on either backward-curl row. -/
def curlRowBudget (D : StationaryModel) (p : ℝ≥0) (f : Ω → ℂ) (a b : ℂ) : ℝ :=
  (4 + ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant p) *
    (eLpNorm f p (law D)).toReal * (‖a‖ + ‖b‖)

lemma curlRowBudget_nonneg (D : StationaryModel) (p : ℝ≥0)
    (f : Ω → ℂ) (a b : ℂ) : 0 ≤ curlRowBudget D p f a b := by
  unfold curlRowBudget
  have hs := streamGradientMassUniformConstant_nonneg p
  positivity

/-- The arbitrary-vector curl source is the same linear combination of the
centred first-difference sources as `comparisonW`. -/
theorem adjoint_curlGradient_streamCurrent (D : StationaryModel)
    (ψ : phaseH D) (a b : ℂ) :
    (curlGradient D).adjoint (streamCurrent D ψ a b) =
      a • (phaseTranslate D (step 0) ψ - phaseTranslate D (-step 0) ψ) +
      b • (phaseTranslate D (step 1) ψ - phaseTranslate D (-step 1) ψ) := by
  simp only [streamCurrent, map_add, map_smul,
    adjoint_curlGradient_streamCurrentOne, adjoint_curlGradient_streamCurrentTwo]

/-- Translation preserves almost-everywhere agreement across exponents. -/
theorem translate_ae_eq_of_input_ae_eq (D : StationaryModel)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (a : Lattice)
    (v : Lp ℂ p (law D)) (w : Lp ℂ q (law D))
    (h : (v : Ω → ℂ) =ᵐ[law D] (w : Ω → ℂ)) :
    ((translateLp D p a v : Lp ℂ p (law D)) : Ω → ℂ) =ᵐ[law D]
      ((translateLp D q a w : Lp ℂ q (law D)) : Ω → ℂ) := by
  have ht : (fun x => v (augTranslate a x)) =ᵐ[law D]
      (fun x => w (augTranslate a x)) := by
    simpa only [Function.comp_def] using
      (measurePreserving_augTranslate D a).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [coeFn_translateLp D p a v, coeFn_translateLp D q a w, ht]
    with x hv hw hx
  rw [hv, hw, hx]


/-- The two literal backward-curl rows of the positive-mass `comparisonW`
matrix, at an arbitrary admissible exponent. -/
def curlComparisonRow (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : ℝ) (ψ : Lp ℂ p (law D)) (a b : ℂ) (k : Fin 2) : Lp ℂ p (law D) :=
  ![-differenceLp D p (-step 1) (comparisonW D p μ ψ a b),
    differenceLp D p (-step 0) (comparisonW D p μ ψ a b)] k

/-- The centred curl source respects AE agreement of its input. -/
theorem curlSource_ae_eq_of_input_ae_eq (D : StationaryModel)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (v : Lp ℂ p (law D)) (w : Lp ℂ q (law D))
    (h : (v : Ω → ℂ) =ᵐ[law D] (w : Ω → ℂ)) (a b : ℂ) :
    ((a • (translateLp D p (step 0) v - translateLp D p (-step 0) v) +
        b • (translateLp D p (step 1) v - translateLp D p (-step 1) v) :
        Lp ℂ p (law D)) : Ω → ℂ) =ᵐ[law D]
      ((a • (translateLp D q (step 0) w - translateLp D q (-step 0) w) +
        b • (translateLp D q (step 1) w - translateLp D q (-step 1) w) :
        Lp ℂ q (law D)) : Ω → ℂ) := by
  have ht (z : Lattice) := translate_ae_eq_of_input_ae_eq D p q z v w h
  have h0 : ((translateLp D p (step 0) v - translateLp D p (-step 0) v :
      Lp ℂ p (law D)) : Ω → ℂ) =ᵐ[law D]
      ((translateLp D q (step 0) w - translateLp D q (-step 0) w :
      Lp ℂ q (law D)) : Ω → ℂ) := by
    filter_upwards [Lp.coeFn_sub (translateLp D p (step 0) v)
        (translateLp D p (-step 0) v),
      Lp.coeFn_sub (translateLp D q (step 0) w) (translateLp D q (-step 0) w),
      ht (step 0), ht (-step 0)] with x hp hq hpos hneg
    rw [hp, hq]
    simp only [Pi.sub_apply, hpos, hneg]
  have h1 : ((translateLp D p (step 1) v - translateLp D p (-step 1) v :
      Lp ℂ p (law D)) : Ω → ℂ) =ᵐ[law D]
      ((translateLp D q (step 1) w - translateLp D q (-step 1) w :
      Lp ℂ q (law D)) : Ω → ℂ) := by
    filter_upwards [Lp.coeFn_sub (translateLp D p (step 1) v)
        (translateLp D p (-step 1) v),
      Lp.coeFn_sub (translateLp D q (step 1) w) (translateLp D q (-step 1) w),
      ht (step 1), ht (-step 1)] with x hp hq hpos hneg
    rw [hp, hq]
    simp only [Pi.sub_apply, hpos, hneg]
  filter_upwards [Lp.coeFn_add
      (a • (translateLp D p (step 0) v - translateLp D p (-step 0) v))
      (b • (translateLp D p (step 1) v - translateLp D p (-step 1) v)),
    Lp.coeFn_add
      (a • (translateLp D q (step 0) w - translateLp D q (-step 0) w))
      (b • (translateLp D q (step 1) w - translateLp D q (-step 1) w)),
    Lp.coeFn_smul a (translateLp D p (step 0) v - translateLp D p (-step 0) v),
    Lp.coeFn_smul a (translateLp D q (step 0) w - translateLp D q (-step 0) w),
    Lp.coeFn_smul b (translateLp D p (step 1) v - translateLp D p (-step 1) v),
    Lp.coeFn_smul b (translateLp D q (step 1) w - translateLp D q (-step 1) w),
    h0, h1] with x haddp haddq hap haq hbp hbq hzero hone
  rw [haddp, haddq]
  simp only [Pi.add_apply, Pi.smul_apply, hap, haq, hbp, hbq, hzero, hone]


/-- `comparisonW` has the same AE representative at every exponent. -/
theorem comparisonW_ae_eq_of_input_ae_eq (D : StationaryModel)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {μ : ℝ} (hμ : 0 < μ)
    (v : Lp ℂ p (law D)) (w : Lp ℂ q (law D))
    (h : (v : Ω → ℂ) =ᵐ[law D] (w : Ω → ℂ)) (a b : ℂ) :
    (comparisonW D p μ v a b : Ω → ℂ) =ᵐ[law D]
      (comparisonW D q μ w a b : Ω → ℂ) := by
  unfold comparisonW walkResolvent
  exact convolution_ae_eq_of_input_ae_eq D p q (summable_complexWalkKernel hμ)
    _ _ (curlSource_ae_eq_of_input_ae_eq D p q v w h a b)

/-- The actual `L²` curl approximant and its arbitrary-exponent
`curlComparisonRow` have a common pointwise representative. -/
theorem curlApproximant_two_lp_ae_eq (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ)
    (v : phaseH D) (w : Lp ℂ p (law D))
    (h : (v : Ω → ℂ) =ᵐ[law D] (w : Ω → ℂ)) (a b : ℂ) (k : Fin 2) :
    (curlGradient D (walkResolvent D 2 μ
      ((curlGradient D).adjoint (streamCurrent D v a b))) k : Ω → ℂ) =ᵐ[law D]
      (curlComparisonRow D p μ w a b k : Ω → ℂ) := by
  rw [adjoint_curlGradient_streamCurrent]
  change (curlGradient D (comparisonW D 2 μ v a b) k : Ω → ℂ) =ᵐ[law D] _
  have hW := comparisonW_ae_eq_of_input_ae_eq D 2 p hμ v w h a b
  fin_cases k
  · change (((-phaseDifference D (-step 1) (comparisonW D 2 μ v a b) : phaseH D) :
      Ω → ℂ)) =ᵐ[law D]
      (((-differenceLp D p (-step 1) (comparisonW D p μ w a b) : Lp ℂ p (law D)) :
        Ω → ℂ))
    filter_upwards [Lp.coeFn_neg
        (phaseDifference D (-step 1) (comparisonW D 2 μ v a b)),
      Lp.coeFn_neg (differenceLp D p (-step 1) (comparisonW D p μ w a b)),
      translateDifference_ae_eq_of_input_ae_eq D 2 p (-step 1)
        (comparisonW D 2 μ v a b) (comparisonW D p μ w a b) hW]
      with x hleft hright hd
    rw [hleft, hright]
    exact congrArg (fun z : ℂ => -z) hd
  · change (phaseDifference D (-step 0) (comparisonW D 2 μ v a b) : Ω → ℂ) =ᵐ[law D]
      (differenceLp D p (-step 0) (comparisonW D p μ w a b) : Ω → ℂ)
    exact translateDifference_ae_eq_of_input_ae_eq D 2 p (-step 0)
      (comparisonW D 2 μ v a b) (comparisonW D p μ w a b) hW


/-- Positive-mass backward-curl rows have a mass-independent finite-exponent
bound on the representative constructed in `L²`. -/
theorem eLpNorm_curlApproximant_onL2 (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ)
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D))
    (a b : ℂ) (k : Fin 2) :
    eLpNorm (curlGradient D (walkResolvent D 2 μ
      ((curlGradient D).adjoint (streamCurrent D (hf2.toLp f) a b))) k)
      p (law D) ≤ ENNReal.ofReal (curlRowBudget D p f a b) := by
  rw [eLpNorm_congr_ae (curlApproximant_two_lp_ae_eq D p hμ
    (hf2.toLp f) (hfp.toLp f)
    (hf2.coeFn_toLp.trans hfp.coeFn_toLp.symm) a b k)]
  apply eLpNorm_le_of_norm_le
  fin_cases k
  · change ‖-differenceLp D p (-step 1)
      (comparisonW D p μ (hfp.toLp f) a b)‖ ≤ curlRowBudget D p f a b
    rw [norm_neg]
    simpa only [curlRowBudget, Lp.norm_toLp] using
      norm_difference_comparisonW_le D p hp hμ (hfp.toLp f) a b 1
  · change ‖differenceLp D p (-step 0)
      (comparisonW D p μ (hfp.toLp f) a b)‖ ≤ curlRowBudget D p f a b
    simpa only [curlRowBudget, Lp.norm_toLp] using
      norm_difference_comparisonW_le D p hp hμ (hfp.toLp f) a b 0

/-- Every row of the actual backward-curl orthogonal projection inherits the
finite-exponent bound, without any covariance-range or spectral-gap premise. -/
theorem memLp_curlProjection_row (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D))
    (a b : ℂ) (k : Fin 2) :
    MemLp (((curlGradient D).range.topologicalClosure.starProjection
      (streamCurrent D (hf2.toLp f) a b)) k) p (law D) ∧
      eLpNorm (((curlGradient D).range.topologicalClosure.starProjection
        (streamCurrent D (hf2.toLp f) a b)) k) p (law D) ≤
        ENNReal.ofReal (curlRowBudget D p f a b) := by
  let Q := (curlGradient D).range.topologicalClosure.starProjection
    (streamCurrent D (hf2.toLp f) a b)
  have hlim : Tendsto (fun n => curlGradient D (walkResolvent D 2 (m n)
      ((curlGradient D).adjoint (streamCurrent D (hf2.toLp f) a b))) k)
      atTop (𝓝 (Q k)) := by
    have h := ((PiLp.proj 2 (fun _ : Fin 2 => phaseH D) k :
      PiLp 2 (fun _ : Fin 2 => phaseH D) →L[ℂ] phaseH D).continuous.tendsto Q).comp
      (tendsto_curlGradient_projection D m hm hm0 (streamCurrent D (hf2.toLp f) a b))
    simpa only [Q, Function.comp_def, PiLp.proj_apply] using h
  exact memLp_of_tendsto_L2_uniform_eLpNorm p
    (ENNReal.ofReal (curlRowBudget D p f a b)) ENNReal.ofReal_lt_top _ _ hlim
    (fun n => eLpNorm_curlApproximant_onL2 D p hp (hm n) f hf2 hfp a b k)

/-- The complete physical two-vector of the backward-curl projection lies in
the same finite `Lᵖ` space and has the mass-independent bound `2K`. -/
theorem memLp_curlProjectionStream (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D))
    (a b : ℂ) :
    MemLp (forwardField D ((curlGradient D).range.topologicalClosure.starProjection
      (streamCurrent D (hf2.toLp f) a b))) p (law D) ∧
      eLpNorm (forwardField D ((curlGradient D).range.topologicalClosure.starProjection
        (streamCurrent D (hf2.toLp f) a b))) p (law D) ≤
        2 * ENNReal.ofReal (curlRowBudget D p f a b) :=
  memLp_forwardField_of_rows D p _ (ENNReal.ofReal (curlRowBudget D p f a b))
    (fun k => memLp_curlProjection_row D p hp m hm hm0 f hf2 hfp a b k)

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2CurlProjectionLp
