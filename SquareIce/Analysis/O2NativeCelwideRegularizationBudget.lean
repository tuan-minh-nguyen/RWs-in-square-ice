import SquareIce.Analysis.O2NativeCelwideLogAssemblyClient
import SquareIce.Analysis.CumulativeUniformQhcomp
import SquareIce.Analysis.O2ActualBandLowFrequency
import SquareIce.Components.NativeNormalizedOmittedL2Tail

/-!
# Actual regularization and Dirichlet budgets for the native wide client

The residual is expanded as a signed weighted sum of translation differences.
The explicit averaging kernels, rather than arbitrary normalized weights, are
used for the directional Dirichlet estimate.  No shell probability premise,
regularization-smallness premise, or Dirichlet-smallness premise occurs.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2NativeCelwideRegularizationBudget

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.CumulativePhaseCorrectedMass
open SquareIce.Analysis.CumulativeUniformQhcomp
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2SpectralTraceLimit
open SquareIce.Analysis.O2NativeCelwideSpectral
open SquareIce.Analysis.O2NativeCelwideVariance
open SquareIce.Analysis.O2NativeCelwideLogAssembly
open SquareIce.Analysis.O2NativeCelwideLogAssemblyClient
open SquareIce.Analysis.O2AveragingWeights
open SquareIce.Analysis.O2AveragingDifference
open SquareIce.Analysis.O2ExplicitAveraging
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.O2DyadicSummation
open SquareIce.Analysis.NonperiodicWalkEnergy

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The explicit supported averaging data at each native level. -/
def explicitSupport (a k : ℕ) : Finset Lattice :=
  covarianceBox ⌊averagingRadius a k⌋₊

/-- The explicit normalized averaging weights at each native level. -/
def explicitWeights (a k : ℕ) : Lattice → ℝ :=
  weights ⌊averagingRadius a k⌋₊

/-- Norm amplitude in the augmented shell second-moment bound. -/
noncomputable def residualAmplitude (β : ℝ) : ℝ :=
  2 * Real.sqrt (dyadicIncrementSecondFactor β)

/-- Norm geometric rate in the augmented shell second-moment bound. -/
noncomputable def residualRate (β : ℝ) : ℝ :=
  Real.sqrt (dyadicIncrementSecondRate β)

/-- Uniform squared-defect cap for every finite native cutoff. -/
noncomputable def regularizationDefectConstant (β : ℝ) : ℝ :=
  (residualAmplitude β / (1 - residualRate β)) ^ 2

lemma residualAmplitude_nonneg (β : ℝ) : 0 ≤ residualAmplitude β := by
  unfold residualAmplitude
  positivity

lemma residualRate_nonneg (β : ℝ) : 0 ≤ residualRate β :=
  Real.sqrt_nonneg _

lemma residualRate_lt_one {β : ℝ} (hβ : 10 < β) : residualRate β < 1 :=
  sqrt_dyadicIncrementSecondRate_lt_one hβ

lemma regularizationDefectConstant_nonneg (β : ℝ) :
    0 ≤ regularizationDefectConstant β :=
  sq_nonneg _

/-- Exact signed expansion of averaging minus the unaveraged band. -/
theorem averageObservable_sub_eq_weighted_differences
    (D : StationaryModel) (s : Finset Lattice) (η : Lattice → ℝ)
    (v : phaseH D) (hsum : ∑ a ∈ s, η a = 1) :
    averageObservable D s η v - v =
      ∑ a ∈ s, (η a : ℂ) • (translateLp D 2 (-a) v - v) := by
  have hv : v = ∑ a ∈ s, (η a : ℂ) • v := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum,
      Complex.ofReal_one, one_smul]
  calc
    averageObservable D s η v - v =
        averageObservable D s η v - ∑ a ∈ s, (η a : ℂ) • v :=
      congrArg (fun x => averageObservable D s η v - x) hv
    _ = _ := by
      unfold averageObservable
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _ha
      rw [smul_sub]

/-- A uniform signed translation-difference cap passes through normalized
nonnegative averaging.  No cross term is assumed to have a sign. -/
theorem norm_averageObservable_sub_le
    (D : StationaryModel) (s : Finset Lattice) (η : Lattice → ℝ)
    (v : phaseH D) {B : ℝ}
    (hη : ∀ a ∈ s, 0 ≤ η a) (hsum : ∑ a ∈ s, η a = 1)
    (hB : ∀ a ∈ s, ‖translateLp D 2 (-a) v - v‖ ≤ B) :
    ‖averageObservable D s η v - v‖ ≤ B := by
  rw [averageObservable_sub_eq_weighted_differences D s η v hsum]
  calc
    _ ≤ ∑ a ∈ s, ‖(η a : ℂ) • (translateLp D 2 (-a) v - v)‖ :=
      norm_sum_le _ _
    _ = ∑ a ∈ s, η a * ‖translateLp D 2 (-a) v - v‖ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hη a ha)]
    _ ≤ ∑ a ∈ s, η a * B := by
      apply Finset.sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_left (hB a ha) (hη a ha)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Square roots commute with natural powers of a nonnegative scalar. -/
lemma sqrt_nat_pow_of_nonneg {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    Real.sqrt (r ^ j) = (Real.sqrt r) ^ j := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr]
  congr 1
  ring

/-- Exact norm form of the augmented shell second-moment estimate. -/
theorem norm_translate_sub_dyadic_le_residual
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 4 < E.beta)
    (k : ℕ) (x : Lattice) :
    ‖translateLp D 2 x
        (dyadicObservable D (actualOddFiniteField D E hradius) k) -
      dyadicObservable D (actualOddFiniteField D E hradius) k‖ ≤
      residualAmplitude E.beta * residualRate E.beta ^ k := by
  let v := translateLp D 2 x
    (dyadicObservable D (actualOddFiniteField D E hradius) k) -
      dyadicObservable D (actualOddFiniteField D E hradius) k
  have hsquare : ‖v‖ ^ 2 ≤
      4 * (dyadicIncrementSecondFactor E.beta *
        dyadicIncrementSecondRate E.beta ^ k) := by
    dsimp only [v]
    rw [norm_translate_sub_dyadic_sq_eq_phaseShellEnergy]
    exact phaseShellEnergy_le_four_mul_geometric_of_crossingArmTails
      D E hradius hβ k x
  have hv : ‖v‖ ≤ Real.sqrt
      (4 * (dyadicIncrementSecondFactor E.beta *
        dyadicIncrementSecondRate E.beta ^ k)) := by
    rw [← Real.sqrt_sq (norm_nonneg v)]
    exact Real.sqrt_le_sqrt hsquare
  calc
    _ ≤ Real.sqrt (4 * (dyadicIncrementSecondFactor E.beta *
        dyadicIncrementSecondRate E.beta ^ k)) := hv
    _ = residualAmplitude E.beta * residualRate E.beta ^ k := by
      rw [show 4 * (dyadicIncrementSecondFactor E.beta *
          dyadicIncrementSecondRate E.beta ^ k) =
        (2 : ℝ) ^ 2 * (dyadicIncrementSecondFactor E.beta *
          dyadicIncrementSecondRate E.beta ^ k) by ring]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
        Real.sqrt_mul (dyadicIncrementSecondFactor_nonneg E.beta),
        sqrt_nat_pow_of_nonneg (dyadicIncrementSecondRate_nonneg E.beta)]
      unfold residualAmplitude residualRate
      ring

/-- One actual regularized band is close to its unaveraged band. -/
theorem norm_regularizedBand_sub_dyadic_le_residual
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 4 < E.beta)
    (k : ℕ) (s : Finset Lattice) (η : Lattice → ℝ)
    (hη : ∀ a ∈ s, 0 ≤ η a) (hsum : ∑ a ∈ s, η a = 1) :
    ‖regularizedBand D (actualOddFiniteField D E hradius)
        (fun _ => s) (fun _ => η) k -
      dyadicObservable D (actualOddFiniteField D E hradius) k‖ ≤
      residualAmplitude E.beta * residualRate E.beta ^ k := by
  unfold regularizedBand
  apply norm_averageObservable_sub_le D s η _ hη hsum
  intro a _ha
  exact norm_translate_sub_dyadic_le_residual D E hradius hβ k (-a)

/-- The finite sum of residuals has the finite geometric-sum bound. -/
theorem norm_regularizedCutoff_sub_unregularized_le_residual_sum
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 4 < E.beta)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hη : ∀ k ∈ I, ∀ a ∈ s k, 0 ≤ η k a)
    (hsum : ∀ k ∈ I, ∑ a ∈ s k, η k a = 1) :
    ‖regularizedCutoff D (actualOddFiniteField D E hradius) I s η -
      ∑ k ∈ I, dyadicObservable D (actualOddFiniteField D E hradius) k‖ ≤
      ∑ k ∈ I, residualAmplitude E.beta * residualRate E.beta ^ k := by
  unfold regularizedCutoff
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ I, ‖regularizedBand D
        (actualOddFiniteField D E hradius) s η k -
        dyadicObservable D (actualOddFiniteField D E hradius) k‖ :=
      norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      exact norm_regularizedBand_sub_dyadic_le_residual D E hradius hβ k
        (s k) (η k) (hη k hk) (hsum k hk)

/-- Uniform finite-sum cap for the norm amplitudes. -/
theorem residual_sum_le_global (I : Finset ℕ) {β : ℝ} (hβ : 10 < β) :
    (∑ k ∈ I, residualAmplitude β * residualRate β ^ k) ≤
      residualAmplitude β / (1 - residualRate β) := by
  have hq : Summable (fun k : ℕ => residualAmplitude β * residualRate β ^ k) :=
    (summable_geometric_of_lt_one (residualRate_nonneg β)
      (residualRate_lt_one hβ)).mul_left _
  calc
    _ ≤ ∑' k : ℕ, residualAmplitude β * residualRate β ^ k :=
      hq.sum_le_tsum I (fun k _hk => mul_nonneg
        (residualAmplitude_nonneg β) (pow_nonneg (residualRate_nonneg β) k))
    _ = residualAmplitude β / (1 - residualRate β) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (residualRate_nonneg β)
        (residualRate_lt_one hβ), div_eq_mul_inv]

/-- **Actual unaveraged-to-regularized squared defect.**  The right side is a
model-dependent constant, independent of the finite cutoff and of the
normalized averaging supports. -/
theorem unaveraged_regularized_sq_defect_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hη : ∀ k ∈ I, ∀ a ∈ s k, 0 ≤ η k a)
    (hsum : ∀ k ∈ I, ∑ a ∈ s k, η k a = 1) :
    ‖(∑ k ∈ I, dyadicObservable D (actualOddFiniteField D E hradius) k) -
      regularizedCutoff D (actualOddFiniteField D E hradius) I s η‖ ^ 2 ≤
      regularizationDefectConstant E.beta := by
  let hfinite := actualOddFiniteField D E hradius
  let U := ∑ k ∈ I, dyadicObservable D hfinite k
  let V := regularizedCutoff D hfinite I s η
  have hres := norm_regularizedCutoff_sub_unregularized_le_residual_sum
    D E hradius (by linarith : 4 < E.beta) I s η hη hsum
  have hsum' := residual_sum_le_global I hβ
  have hUV : U - V = -(V - U) := by
    dsimp only [U, V]
    abel
  have hnorm : ‖U - V‖ ≤ residualAmplitude E.beta /
      (1 - residualRate E.beta) := by
    rw [hUV, norm_neg]
    exact hres.trans hsum'
  have hcap : 0 ≤ residualAmplitude E.beta / (1 - residualRate E.beta) :=
    div_nonneg (residualAmplitude_nonneg E.beta)
      (sub_nonneg.mpr (residualRate_lt_one hβ).le)
  change ‖U - V‖ ^ 2 ≤ regularizationDefectConstant E.beta
  unfold regularizationDefectConstant
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- One translated difference has exactly the squared Fourier multiplier as
its nonperiodic spectral mass. -/
theorem norm_translate_sub_sq_eq_integral_multiplier
    (D : StationaryModel) (V : phaseH D) (ν : Measure Torus)
    [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) =
      ⟪V, translateLp D 2 z V⟫_ℂ) (z : Lattice) :
    ‖translateLp D 2 (-z) V - V‖ ^ 2 =
      ∫ x, ‖character (-z) x - 1‖ ^ 2 ∂ν := by
  let a : Fin 2 → Lattice := ![-z, 0]
  let c : Fin 2 → ℂ := ![1, -1]
  let P := finiteSymbol a c
  have hW : finiteTranslation D a c V = translateLp D 2 (-z) V - V := by
    simp [finiteTranslation, a, c, Fin.sum_univ_two]
    abel
  have hcov := finiteTranslation_covariance D V ν hν a c 0
  dsimp only at hcov
  rw [hW, translateLp_zero] at hcov
  change ⟪translateLp D 2 (-z) V - V,
    translateLp D 2 (-z) V - V⟫_ℂ =
      weightedIntegral ν (star P * P) (character 0) at hcov
  have hre := congrArg RCLike.re hcov
  have hmass : re (weightedIntegral ν (star P * P) (character 0)) =
      ∫ x, ‖character (-z) x - 1‖ ^ 2 ∂ν := by
    have hpoint (x : Torus) :
        character 0 x * (star P * P) x =
          ((‖character (-z) x - 1‖ ^ 2 : ℝ) : ℂ) := by
      simp [P, finiteSymbol, a, c, Fin.sum_univ_two, ← Complex.conj_mul']
      ring
    rw [weightedIntegral_apply]
    simp_rw [hpoint]
    have hi := integral_complex_ofReal (μ := ν)
      (f := fun x => ‖character (-z) x - 1‖ ^ 2)
    calc
      re (∫ x, ((‖character (-z) x - 1‖ ^ 2 : ℝ) : ℂ) ∂ν) =
          re (((∫ x, ‖character (-z) x - 1‖ ^ 2 ∂ν : ℝ) : ℂ)) :=
        congrArg RCLike.re hi
      _ = _ := RCLike.ofReal_re _
  rw [hmass, inner_self_eq_norm_sq] at hre
  exact hre

/-- The integrated Dirichlet symbol is exactly the two-axis squared
translation-difference mass, with minus steps matching `lambda`. -/
theorem integral_lambda_eq_sum_translate_neg_step_sub_sq
    (D : StationaryModel) (V : phaseH D) (ν : Measure Torus)
    [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) =
      ⟪V, translateLp D 2 z V⟫_ℂ) :
    (∫ x, lambda x ∂ν) =
      ∑ i : Fin 2, ‖translateLp D 2 (-step i) V - V‖ ^ 2 := by
  unfold lambda
  rw [integral_add]
  · rw [← norm_translate_sub_sq_eq_integral_multiplier D V ν hν (step 0),
      ← norm_translate_sub_sq_eq_integral_multiplier D V ν hν (step 1),
      Fin.sum_univ_two]
  · exact (((character (-step 0)).continuous.sub continuous_const).norm.pow 2)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact (((character (-step 1)).continuous.sub continuous_const).norm.pow 2)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The explicit averaging kernel's directional estimate, written with
`averageObservable` rather than a different `Lp` representative. -/
theorem norm_translate_neg_step_sub_explicitAverage
    (D : StationaryModel) (r : ℕ) (hr : 1 ≤ r) (v : phaseH D) (i : Fin 2) :
    ‖translateLp D 2 (-step i)
        (averageObservable D (covarianceBox r) (weights r) v) -
      averageObservable D (covarianceBox r) (weights r) v‖ ≤
      (1600 / (r : ℝ)) * ‖v‖ := by
  have h := (explicit_average_norms D 2 r hr v).2 i
  rw [convolutionOperator_averagingCoefficient_two] at h
  exact h

/-- Uniform cap on the integrated Dirichlet term, expressed using the actual
native uniform second moment and the explicit averaging exponent. -/
noncomputable def dirichletBoundConstant (K : ℝ) (a : ℕ) : ℝ :=
  2 * (3200 * Real.sqrt K * dyadicRateSum a) ^ 2

lemma dirichletBoundConstant_nonneg (K : ℝ) (a : ℕ) :
    0 ≤ dirichletBoundConstant K a := by
  unfold dirichletBoundConstant
  positivity

/-- One explicit native regularized band has summable directional amplitude. -/
theorem norm_translate_neg_step_sub_regularizedBand_le_dyadic
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a k : ℕ) (hr : 1 ≤ averagingRadius a k)
    {K : ℝ} (hK : ‖dyadicObservable D hfinite k‖ ^ 2 ≤ K)
    (i : Fin 2) :
    ‖translateLp D 2 (-step i)
        (averageObservable D (explicitSupport a k) (explicitWeights a k)
          (dyadicObservable D hfinite k)) -
      averageObservable D (explicitSupport a k) (explicitWeights a k)
        (dyadicObservable D hfinite k)‖ ≤
      3200 * Real.sqrt K * dyadicRate a k := by
  let r := ⌊averagingRadius a k⌋₊
  obtain ⟨hr', hl, _hu⟩ := floor_radius_bounds hr
  have hr0 : 0 < r := by omega
  have hpos : 0 < (r : ℝ) := by exact_mod_cast hr0
  have hv : ‖dyadicObservable D hfinite k‖ ≤ Real.sqrt K := by
    rw [← Real.sqrt_sq (norm_nonneg (dyadicObservable D hfinite k))]
    exact Real.sqrt_le_sqrt hK
  have hmain := norm_translate_neg_step_sub_explicitAverage D r hr'
    (dyadicObservable D hfinite k) i
  have hinv : 1600 / (r : ℝ) ≤ 3200 * dyadicRate a k := by
    rw [div_le_iff₀ hpos]
    change averagingRadius a k / 2 ≤ (r : ℝ) at hl
    unfold averagingRadius at hl
    have h := (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).1 hl
    have he := mul_le_mul_of_nonneg_right h (dyadicRate_pos a k).le
    rw [inv_mul_cancel₀ (dyadicRate_pos a k).ne'] at he
    nlinarith only [he]
  change ‖translateLp D 2 (-step i)
    (averageObservable D (covarianceBox r) (weights r)
      (dyadicObservable D hfinite k)) -
    averageObservable D (covarianceBox r) (weights r)
      (dyadicObservable D hfinite k)‖ ≤ _ at hmain
  apply hmain.trans
  calc
    (1600 / (r : ℝ)) * ‖dyadicObservable D hfinite k‖ ≤
        (3200 * dyadicRate a k) * Real.sqrt K :=
      mul_le_mul hinv hv (norm_nonneg _)
        (mul_nonneg (by norm_num) (dyadicRate_nonneg a k))
    _ = 3200 * Real.sqrt K * dyadicRate a k := by ring

/-- The whole finite explicit regularized cutoff has a uniform directional
norm cap. -/
theorem norm_translate_neg_step_sub_regularizedCutoff_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a : ℕ) (I : Finset ℕ)
    (hr : ∀ k ∈ I, 1 ≤ averagingRadius a k)
    {K : ℝ} (hK : ∀ k ∈ I, ‖dyadicObservable D hfinite k‖ ^ 2 ≤ K)
    (i : Fin 2) :
    ‖translateLp D 2 (-step i)
        (regularizedCutoff D hfinite I (explicitSupport a) (explicitWeights a)) -
      regularizedCutoff D hfinite I (explicitSupport a) (explicitWeights a)‖ ≤
      3200 * Real.sqrt K * dyadicRateSum a := by
  have hband (k : ℕ) (hk : k ∈ I) :
      ‖translateLp D 2 (-step i)
          (regularizedBand D hfinite (explicitSupport a) (explicitWeights a) k) -
        regularizedBand D hfinite (explicitSupport a) (explicitWeights a) k‖ ≤
        3200 * Real.sqrt K * dyadicRate a k := by
    exact norm_translate_neg_step_sub_regularizedBand_le_dyadic
      D hfinite a k (hr k hk) (hK k hk) i
  have hsum : (∑ k ∈ I, dyadicRate a k) ≤ dyadicRateSum a := by
    unfold dyadicRateSum
    exact (summable_dyadicRate a).sum_le_tsum I
      (fun k _hk => dyadicRate_nonneg a k)
  have hC : 0 ≤ 3200 * Real.sqrt K := by positivity
  unfold regularizedCutoff
  rw [map_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ I, ‖translateLp D 2 (-step i)
        (regularizedBand D hfinite (explicitSupport a) (explicitWeights a) k) -
        regularizedBand D hfinite (explicitSupport a) (explicitWeights a) k‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ I, 3200 * Real.sqrt K * dyadicRate a k := by
      apply Finset.sum_le_sum
      intro k hk
      exact hband k hk
    _ = (3200 * Real.sqrt K) * ∑ k ∈ I, dyadicRate a k := by
      rw [Finset.mul_sum]
    _ ≤ (3200 * Real.sqrt K) * dyadicRateSum a :=
      mul_le_mul_of_nonneg_left hsum hC
    _ = 3200 * Real.sqrt K * dyadicRateSum a := by ring

/-- **Actual Dirichlet budget for the client's spectral measure.** -/
theorem integral_lambda_regularizedCutoff_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a : ℕ) (I : Finset ℕ)
    (hr : ∀ k ∈ I, 1 ≤ averagingRadius a k)
    {K : ℝ} (hK : ∀ k ∈ I, ‖dyadicObservable D hfinite k‖ ^ 2 ≤ K)
    (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) =
      ⟪regularizedCutoff D hfinite I (explicitSupport a) (explicitWeights a),
        translateLp D 2 z
          (regularizedCutoff D hfinite I (explicitSupport a) (explicitWeights a))⟫_ℂ) :
    (∫ x, lambda x ∂ν) ≤ dirichletBoundConstant K a := by
  let V := regularizedCutoff D hfinite I (explicitSupport a) (explicitWeights a)
  let B := 3200 * Real.sqrt K * dyadicRateSum a
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (by positivity) (dyadicRateSum_nonneg a)
  have haxis (i : Fin 2) : ‖translateLp D 2 (-step i) V - V‖ ^ 2 ≤ B ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact norm_translate_neg_step_sub_regularizedCutoff_le
      D hfinite a I hr hK i
  rw [integral_lambda_eq_sum_translate_neg_step_sub_sq D V ν hν]
  change (∑ i : Fin 2, ‖translateLp D 2 (-step i) V - V‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ _i : Fin 2, B ^ 2 := by
      apply Finset.sum_le_sum
      intro i _hi
      exact haxis i
    _ = 2 * B ^ 2 := by simp
    _ = dirichletBoundConstant K a := by
      unfold dirichletBoundConstant B
      ring

/-- Combined constant consumed by the downstream two-sided estimate. -/
noncomputable def combinedErrorConstant (β K : ℝ) (a : ℕ) : ℝ :=
  2 * regularizationDefectConstant β + dirichletBoundConstant K a / 4

lemma combinedErrorConstant_nonneg (β K : ℝ) (a : ℕ) :
    0 ≤ combinedErrorConstant β K a := by
  unfold combinedErrorConstant
  exact add_nonneg (mul_nonneg (by norm_num)
    (regularizationDefectConstant_nonneg β))
    (div_nonneg (dirichletBoundConstant_nonneg K a) (by norm_num))

lemma explicitWeights_nonneg_of_radius
    (a k : ℕ) (hr : 1 ≤ averagingRadius a k) :
    ∀ z ∈ explicitSupport a k, 0 ≤ explicitWeights a k z := by
  obtain ⟨hr', _hl, _hu⟩ := floor_radius_bounds hr
  intro z _hz
  exact weights_nonneg _ hr' z

lemma sum_explicitWeights_of_radius
    (a k : ℕ) (hr : 1 ≤ averagingRadius a k) :
    ∑ z ∈ explicitSupport a k, explicitWeights a k z = 1 := by
  obtain ⟨hr', _hl, _hu⟩ := floor_radius_bounds hr
  exact sum_weights _ hr'

/-- Faces in an explicit averaging box have the corresponding radius cap. -/
lemma lInfinityDist_mem_explicitSupport_le
    (a k : ℕ) (z : Lattice) (hz : z ∈ explicitSupport a k) :
    lInfinityDist z 0 ≤ (⌊averagingRadius a k⌋₊ : ℝ) := by
  let r := ⌊averagingRadius a k⌋₊
  have hz' := hz
  simp only [explicitSupport, covarianceBox] at hz'
  rcases Finset.mem_product.mp hz' with ⟨hz1, hz2⟩
  rw [Finset.mem_Icc] at hz1 hz2
  have h1 : |z.1| ≤ (r : ℤ) := by
    exact abs_le.mpr ⟨hz1.1, hz1.2⟩
  have h2 : |z.2| ≤ (r : ℤ) := by
    exact abs_le.mpr ⟨hz2.1, hz2.2⟩
  unfold lInfinityDist
  apply max_le
  · simp only [Prod.fst_zero, sub_zero]
    exact_mod_cast h1
  · simp only [Prod.snd_zero, sub_zero]
    exact_mod_cast h2

end

end SquareIce.Analysis.O2NativeCelwideRegularizationBudget
