import SquareIce.Analysis.O2NativeCelwideFixedRatioReal
import SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment
import SquareIce.Analysis.O2ActualSpectralExistence
import SquareIce.Analysis.O2NativeCelwideRegularizationBudget
import SquareIce.Analysis.O2NativeCelwideLogAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

/-!
# The literal `lem:celwide.variance` core

The native level `k` represents `(2^k / 2, 2^k]`. Consequently the
manuscript's `psi_j = psi_{2^j,2^(j+1)}` is native level `j+1`, while its
averaging radius remains `rho_j = 2^j / (j+1)^a`. This file keeps both
indices explicitly. In particular it does not identify the unshifted native
cutoff in `O2NativeCelwideFixedRatioRealClient` with the manuscript core.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory UnitAddTorus RCLike InnerProductSpace
open Classical

namespace SquareIce.Analysis.O2CelwideVariance

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.O2RegularizedCutoff
open SquareIce.Analysis.O2FiniteSpectralDensity
open SquareIce.Analysis.O2CutoffSpectralDensity
open SquareIce.Analysis.O2ActualSpectralExistence
open SquareIce.Analysis.O2SpectralResolvent
open SquareIce.Analysis.O2SpectralTraceLimit
open SquareIce.Analysis.O2NativeCelwideSpectral
open SquareIce.Analysis.O2NativeCelwideLogAssembly
open SquareIce.Analysis.O2NativeCelwideRegularizationBudget
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.O2DyadicSummation
open SquareIce.Analysis.O2AveragingWeights
open SquareIce.Analysis.O2AveragingDifference
open SquareIce.Analysis.O2ExplicitAveraging
open SquareIce.Analysis.NonperiodicWalkEnergy
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
open SquareIce.Analysis.O2NativeCelwideFixedRatioSecondMoment
open SquareIce.Analysis.O2NativeCelwideFixedRatioReal

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Averaging data attached to manuscript level `j-1` when the native band
index is `j`. Only indices in the image of `Nat.succ` are used below. -/
def nativeSupport (a k : ℕ) : Finset Lattice := explicitSupport a (k - 1)

/-- Weights attached to the same manuscript level as `nativeSupport`. -/
def nativeWeights (a k : ℕ) : Lattice → ℝ := explicitWeights a (k - 1)

/-- Native indices of the manuscript bands `j=n,...,m-1`. -/
def manuscriptIndices (n m : ℕ) : Finset ℕ := (Finset.Ico n m).image Nat.succ

/-- The literal regularized sum `sum_{j=n}^{m-1} eta_{rho_j} * psi_j` on the
actual phase-augmented law. There is no unproved identification with a
different indexing convention in this definition. -/
noncomputable def manuscriptCore (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) : phaseH D :=
  ∑ j ∈ Finset.Ico n m, averageObservable D (explicitSupport a j)
    (explicitWeights a j) (dyadicObservable D hfinite (j + 1))

/-- A spectral measure's transverse integral is the nonperiodic version of
`mathcal V`; the deterministic `V` in `celwide` is one half of it. -/
noncomputable def celwideTransverseEnergy (ν : Measure Torus) : ℝ :=
  ∫ x, transverseSymbol x ∂ν

noncomputable def celwideDeterministicV (ν : Measure Torus) : ℝ :=
  celwideTransverseEnergy ν / 2

lemma manuscriptIndices_eq (n m : ℕ) :
    manuscriptIndices n m = Finset.Ico (n + 1) (m + 1) := by
  ext k
  simp only [manuscriptIndices, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨j, ⟨hnj, hjm⟩, rfl⟩
    simp only [Nat.succ_eq_add_one]
    omega
  · intro hk
    refine ⟨k - 1, ⟨?_, ?_⟩, ?_⟩
    · omega
    · omega
    · simp only [Nat.succ_eq_add_one]
      omega

/-- The direct manuscript sum is exactly the shifted native regularized
cutoff. This is a finite reindexing identity, not an approximation. -/
theorem manuscriptCore_eq_shiftedCutoff (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) :
    manuscriptCore D hfinite a n m =
      regularizedCutoff D hfinite (manuscriptIndices n m)
        (nativeSupport a) (nativeWeights a) := by
  rw [manuscriptIndices, regularizedCutoff, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [regularizedBand, nativeSupport, nativeWeights, Nat.succ_eq_add_one,
      Nat.add_sub_cancel]
  · intro x hx y hy hxy
    exact Nat.succ.inj hxy

/-- The distinct radius and band indices needed for `celreg`: `j` determines
`rho_j`, while `b=j+1` determines the native component band. -/
theorem norm_translate_neg_step_sub_manuscriptBand_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a b j : ℕ) (hr : 1 ≤ averagingRadius a j)
    {K : ℝ} (hK : ‖dyadicObservable D hfinite b‖ ^ 2 ≤ K)
    (i : Fin 2) :
    ‖translateLp D 2 (-step i)
        (averageObservable D (explicitSupport a j) (explicitWeights a j)
          (dyadicObservable D hfinite b)) -
      averageObservable D (explicitSupport a j) (explicitWeights a j)
        (dyadicObservable D hfinite b)‖ ≤
      3200 * Real.sqrt K * dyadicRate a j := by
  let r := ⌊averagingRadius a j⌋₊
  obtain ⟨hr', hl, _hu⟩ := floor_radius_bounds hr
  have hr0 : 0 < r := by omega
  have hpos : 0 < (r : ℝ) := by exact_mod_cast hr0
  have hv : ‖dyadicObservable D hfinite b‖ ≤ Real.sqrt K := by
    rw [← Real.sqrt_sq (norm_nonneg (dyadicObservable D hfinite b))]
    exact Real.sqrt_le_sqrt hK
  have hmain := norm_translate_neg_step_sub_explicitAverage D r hr'
    (dyadicObservable D hfinite b) i
  have hinv : 1600 / (r : ℝ) ≤ 3200 * dyadicRate a j := by
    rw [div_le_iff₀ hpos]
    change averagingRadius a j / 2 ≤ (r : ℝ) at hl
    unfold averagingRadius at hl
    have h := (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).1 hl
    have he := mul_le_mul_of_nonneg_right h (dyadicRate_pos a j).le
    rw [inv_mul_cancel₀ (dyadicRate_pos a j).ne'] at he
    nlinarith only [he]
  change ‖translateLp D 2 (-step i)
    (averageObservable D (covarianceBox r) (weights r)
      (dyadicObservable D hfinite b)) -
    averageObservable D (covarianceBox r) (weights r)
      (dyadicObservable D hfinite b)‖ ≤ _ at hmain
  apply hmain.trans
  calc
    (1600 / (r : ℝ)) * ‖dyadicObservable D hfinite b‖ ≤
        (3200 * dyadicRate a j) * Real.sqrt K :=
      mul_le_mul hinv hv (norm_nonneg _)
        (mul_nonneg (by norm_num) (dyadicRate_nonneg a j))
    _ = 3200 * Real.sqrt K * dyadicRate a j := by ring

/-- Directional Dirichlet estimate for the literal manuscript core. -/
theorem norm_translate_neg_step_sub_manuscriptCore_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) (hr : ∀ j ∈ Finset.Ico n m, 1 ≤ averagingRadius a j)
    {K : ℝ} (hK : ∀ j ∈ Finset.Ico n m,
      ‖dyadicObservable D hfinite (j + 1)‖ ^ 2 ≤ K)
    (i : Fin 2) :
    ‖translateLp D 2 (-step i) (manuscriptCore D hfinite a n m) -
      manuscriptCore D hfinite a n m‖ ≤
      3200 * Real.sqrt K * dyadicRateSum a := by
  have hsum : (∑ j ∈ Finset.Ico n m, dyadicRate a j) ≤ dyadicRateSum a := by
    unfold dyadicRateSum
    exact (summable_dyadicRate a).sum_le_tsum (Finset.Ico n m)
      (fun j _hj => dyadicRate_nonneg a j)
  have hC : 0 ≤ 3200 * Real.sqrt K := by positivity
  unfold manuscriptCore
  rw [map_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.Ico n m, ‖translateLp D 2 (-step i)
        (averageObservable D (explicitSupport a j) (explicitWeights a j)
          (dyadicObservable D hfinite (j + 1))) -
        averageObservable D (explicitSupport a j) (explicitWeights a j)
          (dyadicObservable D hfinite (j + 1))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Ico n m, 3200 * Real.sqrt K * dyadicRate a j := by
      apply Finset.sum_le_sum
      intro j hj
      exact norm_translate_neg_step_sub_manuscriptBand_le D hfinite a (j + 1) j
        (hr j hj) (hK j hj) i
    _ = (3200 * Real.sqrt K) * ∑ j ∈ Finset.Ico n m, dyadicRate a j := by
      rw [Finset.mul_sum]
    _ ≤ (3200 * Real.sqrt K) * dyadicRateSum a :=
      mul_le_mul_of_nonneg_left hsum hC
    _ = 3200 * Real.sqrt K * dyadicRateSum a := by ring

/-- The integrated nonperiodic Dirichlet symbol of the manuscript core keeps
the same global summable constant after the band/radius index correction. -/
theorem integral_lambda_manuscriptCore_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) (hr : ∀ j ∈ Finset.Ico n m, 1 ≤ averagingRadius a j)
    {K : ℝ} (hK : ∀ j ∈ Finset.Ico n m,
      ‖dyadicObservable D hfinite (j + 1)‖ ^ 2 ≤ K)
    (ν : Measure Torus) [IsFiniteMeasure ν]
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) =
      ⟪manuscriptCore D hfinite a n m,
        translateLp D 2 z (manuscriptCore D hfinite a n m)⟫_ℂ) :
    (∫ x, lambda x ∂ν) ≤ dirichletBoundConstant K a := by
  let V := manuscriptCore D hfinite a n m
  let B := 3200 * Real.sqrt K * dyadicRateSum a
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (by positivity) (dyadicRateSum_nonneg a)
  have haxis (i : Fin 2) : ‖translateLp D 2 (-step i) V - V‖ ^ 2 ≤ B ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact norm_translate_neg_step_sub_manuscriptCore_le D hfinite a n m hr hK i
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


/-- The real representative has genuinely real Fourier covariance.  Negative
covariance coefficients remain negative; no absolute value or positive-part
operation is used. -/
theorem manuscriptCore_inner_eq_ofReal_re (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) (z : Lattice) :
    ⟪manuscriptCore D hfinite a n m,
      translateLp D 2 z (manuscriptCore D hfinite a n m)⟫_ℂ =
      ((re ⟪manuscriptCore D hfinite a n m,
        translateLp D 2 z (manuscriptCore D hfinite a n m)⟫_ℂ : ℝ) : ℂ) := by
  rw [manuscriptCore_eq_shiftedCutoff]
  have h := regularizedCutoff_covarianceCoefficient_eq_inner D hfinite
    (manuscriptIndices n m) (nativeSupport a) (nativeWeights a) (latticeFrequency z)
  rw [frequencyLattice_latticeFrequency] at h
  rw [← h]
  rfl

/-- The same nonperiodic angular measure represents every signed covariance
moment of the manuscript core. -/
theorem integral_angularCharacter_manuscriptCore (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m : ℕ) (ν : Measure Torus)
    (hν : ∀ z : Lattice, (∫ x, character z x ∂ν) =
      ⟪manuscriptCore D hfinite a n m,
        translateLp D 2 z (manuscriptCore D hfinite a n m)⟫_ℂ)
    (z : Lattice) :
    (∫ θ, angularCharacter z θ ∂Measure.map angularRepresentative ν) =
      ((re ⟪manuscriptCore D hfinite a n m,
        translateLp D 2 z (manuscriptCore D hfinite a n m)⟫_ℂ : ℝ) : ℂ) := by
  calc
    _ = ⟪manuscriptCore D hfinite a n m,
        translateLp D 2 z (manuscriptCore D hfinite a n m)⟫_ℂ := by
      rw [integral_angularCharacter_map, hν z]
    _ = _ := manuscriptCore_inner_eq_ofReal_re D hfinite a n m z

/-- On angular coordinates `(0,2*pi]^2`, the definition is literally half the
integral of the manuscript transverse multiplier. -/
theorem celwideDeterministicV_eq_angular (ν : Measure Torus) :
    celwideDeterministicV ν =
      (∫ θ, angularTransverse θ ∂Measure.map angularRepresentative ν) / 2 := by
  unfold celwideDeterministicV celwideTransverseEnergy
  rw [integral_angularTransverse_map]

/-- Exact nonperiodic spectral representation of the literal manuscript core.
The density is the real finite Fourier polynomial of the signed covariance,
proved nonnegative from positive definiteness, not by replacing coefficients
with their absolute values. -/
theorem exists_manuscriptCore_spectralTrace
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a n m N A : ℕ)
    (hI : ∀ j ∈ Finset.Ico n m, j + 1 ≤ N)
    (hs : ∀ j ∈ Finset.Ico n m, ∀ z ∈ explicitSupport a j,
      lInfinityDist z 0 ≤ A)
    (hη : ∀ j ∈ Finset.Ico n m, ∀ z ∈ explicitSupport a j,
      0 ≤ explicitWeights a j z)
    (hsum : ∀ j ∈ Finset.Ico n m,
      ∑ z ∈ explicitSupport a j, explicitWeights a j z = 1)
    (K : ℝ) (hK : ∀ j ∈ Finset.Ico n m,
      ‖dyadicObservable D hfinite (j + 1)‖ ^ 2 ≤ K) :
    let V := manuscriptCore D hfinite a n m
    let R := 2 ^ N + 2 * A
    let P := covariancePolynomial (frequencyBox R) (covarianceCoefficient D V)
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧
      ν = volume.withDensity (fun x => ENNReal.ofReal (P x).re) ∧
      (∀ x, (volume : Measure Torus) {x} = 0 → ν {x} = 0) ∧
      (∀ z : Lattice, (∫ x, character z x ∂ν) = ⟪V, translateLp D 2 z V⟫_ℂ) ∧
      (∀ x, 0 ≤ (P x).re ∧
        (P x).re ≤ (((2 * R + 1) ^ 2 : ℕ) : ℝ) *
          (((Finset.Ico n m).card : ℝ) * K)) ∧
      (‖(forwardGradient D).range.topologicalClosure.starProjection
          (streamCurrentOne D V)‖ ^ 2 +
       ‖(forwardGradient D).range.topologicalClosure.starProjection
          (streamCurrentTwo D V)‖ ^ 2 = celwideTransverseEnergy ν) := by
  dsimp only
  have hcore := manuscriptCore_eq_shiftedCutoff D hfinite a n m
  have hI' : ∀ k ∈ manuscriptIndices n m, k ≤ N := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact hI j hj
  have hs' : ∀ k ∈ manuscriptIndices n m, ∀ z ∈ nativeSupport a k,
      lInfinityDist z 0 ≤ A := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    simpa only [nativeSupport, Nat.succ_eq_add_one, Nat.add_sub_cancel] using hs j hj
  have hη' : ∀ k ∈ manuscriptIndices n m, ∀ z ∈ nativeSupport a k,
      0 ≤ nativeWeights a k z := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    simpa only [nativeSupport, nativeWeights, Nat.succ_eq_add_one, Nat.add_sub_cancel] using hη j hj
  have hsum' : ∀ k ∈ manuscriptIndices n m,
      ∑ z ∈ nativeSupport a k, nativeWeights a k z = 1 := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    simpa only [nativeSupport, nativeWeights, Nat.succ_eq_add_one,
      Nat.add_sub_cancel] using hsum j hj
  have hK' : ∀ k ∈ manuscriptIndices n m, ‖dyadicObservable D hfinite k‖ ^ 2 ≤ K := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact hK j hj
  obtain ⟨ν, hνfin, hdensity, hAC, hchar, hbounds, htrace⟩ :=
    exists_regularizedCutoff_spectralTrace S hfinite (manuscriptIndices n m)
      (nativeSupport a) (nativeWeights a) N A hI' hs' hη' hsum' K hK'
  rw [← hcore] at hdensity hchar hbounds htrace
  rw [manuscriptIndices, Finset.card_image_of_injective _ Nat.succ_injective] at hbounds
  exact ⟨ν, hνfin, hdensity, hAC, hchar, hbounds, htrace⟩


/-- Literal real-endpoint form of `lem:celwide.variance`.  The returned
measure is on the nonperiodic unit torus.  Its Fourier moments are the signed
real covariances of the exact fixed-phase/symmetrized manuscript core, its
transverse integral is the projected-current trace, and half that integral is
bounded above and below by fixed positive multiples of `h`. -/
theorem actual_celwide_variance_real_client
    {D : StationaryModel}
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (P : ActualUniformDKKLMCircuitInput D)
    (a s d : ℕ) (hβ : 10 < E.beta) :
    ∃ K : ℝ, 0 < K ∧ 0 < 2 * K / Real.log 2 ∧
      0 < (4 * P.mass.toReal ^ 2) / (4 * Real.log 128) ∧
      ∃ N₀ : ℕ, ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ n ≥ N₀, ∀ m ≥ n, ∀ q R' ℓ : ℝ,
        2 ≤ q → 0 < R' → 0 < ℓ →
        q ^ s ≤ R' / ℓ → R' / ℓ < 2 * q ^ s →
        ℓ / (2 * q ^ d) ≤ dyadicScale (m + 1) → dyadicScale (m + 1) ≤ ℓ / q ^ d →
        M₀ * Real.log q ≤ Real.log (R' / dyadicScale (n + 1)) →
        let hfinite := actualOddFiniteField D E hradius
        let I := Finset.Ico n m
        let V := manuscriptCore D hfinite a n m
        let T := ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentOne D V)‖ ^ 2 +
          ‖(forwardGradient D).range.topologicalClosure.starProjection
            (streamCurrentTwo D V)‖ ^ 2
        let A := I.sup (fun j => ⌊averagingRadius a j⌋₊)
        let R := 2 ^ m + 2 * A
        let Q := covariancePolynomial (frequencyBox R) (covarianceCoefficient D V)
        ∃ ν : Measure Torus, IsFiniteMeasure ν ∧ ν {0} = 0 ∧
          (∀ z : Lattice, (∫ x, character z x ∂ν) =
            ((re ⟪V, translateLp D 2 z V⟫_ℂ : ℝ) : ℂ)) ∧
          T = celwideTransverseEnergy ν ∧
          ν = volume.withDensity (fun x => ENNReal.ofReal (Q x).re) ∧
          (∀ x, 0 ≤ (Q x).re ∧
            (Q x).re ≤ (((2 * R + 1) ^ 2 : ℕ) : ℝ) * ((I.card : ℝ) * K)) ∧
          ((4 * P.mass.toReal ^ 2) / (4 * Real.log 128)) *
              Real.log (R' / dyadicScale (n + 1)) ≤ celwideDeterministicV ν ∧
            celwideDeterministicV ν ≤ (2 * K / Real.log 2) *
              Real.log (R' / dyadicScale (n + 1)) := by
  obtain ⟨K, hK, hmoment⟩ := exists_native_dyadic_secondMoment_bound
    D E hradius hcross S
  obtain ⟨Nrad, hNrad⟩ := eventually_averagingRadius_ge_one a
  let c := 4 * P.mass.toReal ^ 2
  let Cerr := combinedErrorConstant E.beta K a
  let B := 2 * (c + Cerr) * Real.log 128 / c
  let M₀ := 2 * ((s + d : ℕ) : ℝ) +
    2 * (Real.log 4 + B) / Real.log 2
  have hc : 0 < c := by
    dsimp only [c]
    exact mul_pos (by norm_num)
      (sq_pos_of_pos (represented_mass_toReal_pos P.toRepresented 0))
  have hCerr : 0 ≤ Cerr := combinedErrorConstant_nonneg E.beta K a
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog128 : 0 < Real.log 128 := Real.log_pos (by norm_num)
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hM₀ : 0 < M₀ := by
    dsimp only [M₀]
    positivity
  have hCK : 0 < 2 * K / Real.log 2 := by positivity
  have hc0 : 0 < (4 * P.mass.toReal ^ 2) / (4 * Real.log 128) := by
    change 0 < c / (4 * Real.log 128)
    positivity
  refine ⟨K, hK, hCK, hc0, max Nrad 5, M₀, hM₀, ?_⟩
  intro n hn m hnm q R' ℓ hq hR' hℓ houterLo houterHi hcoreLo hcoreHi hwide
  dsimp only
  let hfinite := actualOddFiniteField D E hradius
  let I := Finset.Ico n m
  let J := manuscriptIndices n m
  let U := ∑ k ∈ J, dyadicObservable D hfinite k
  let V := manuscriptCore D hfinite a n m
  let T := ‖(forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentOne D V)‖ ^ 2 +
    ‖(forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrentTwo D V)‖ ^ 2
  let Lcore := Real.log (dyadicScale m / dyadicScale n)
  let h := Real.log (R' / dyadicScale (n + 1))
  let δ := regularizationDefectConstant E.beta
  let A := I.sup (fun j => ⌊averagingRadius a j⌋₊)
  have hnrad : Nrad ≤ n := (Nat.le_max_left Nrad 5).trans hn
  have hn5 : 5 ≤ n := (Nat.le_max_right Nrad 5).trans hn
  have hr : ∀ j ∈ I, 1 ≤ averagingRadius a j := by
    intro j hj
    simp only [I, Finset.mem_Ico] at hj
    exact hNrad j (hnrad.trans hj.1)
  have hshell : ∀ j < ((m + 1) - (n + 1)) / 7, c ≤
      ‖∑ k ∈ fixedRatioBlock (n + 1) j, dyadicObservable D hfinite k‖ ^ 2 := by
    exact (actual_fixedRatio_unaveraged_shell_certificate
      E hradius S P (n + 1) (((m + 1) - (n + 1)) / 7) (by omega)).2
  have hI : ∀ j ∈ I, j + 1 ≤ m := by
    intro j hj
    simp only [I, Finset.mem_Ico] at hj
    omega
  have hs : ∀ j ∈ I, ∀ z ∈ explicitSupport a j, lInfinityDist z 0 ≤ A := by
    intro j hj z hz
    apply (lInfinityDist_mem_explicitSupport_le a j z hz).trans
    exact_mod_cast (Finset.le_sup (f := fun j => ⌊averagingRadius a j⌋₊) hj)
  have hη : ∀ j ∈ I, ∀ z ∈ explicitSupport a j, 0 ≤ explicitWeights a j z := by
    intro j hj
    exact explicitWeights_nonneg_of_radius a j (hr j hj)
  have hsum : ∀ j ∈ I, ∑ z ∈ explicitSupport a j, explicitWeights a j z = 1 := by
    intro j hj
    exact sum_explicitWeights_of_radius a j (hr j hj)
  have hηnative : ∀ k ∈ J, ∀ z ∈ nativeSupport a k, 0 ≤ nativeWeights a k z := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    simpa only [nativeSupport, nativeWeights, Nat.succ_eq_add_one,
      Nat.add_sub_cancel] using hη j hj
  have hsumnative : ∀ k ∈ J, ∑ z ∈ nativeSupport a k, nativeWeights a k z = 1 := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    simpa only [nativeSupport, nativeWeights, Nat.succ_eq_add_one,
      Nat.add_sub_cancel] using hsum j hj
  obtain ⟨ν, hνfin, hdensity, hAC, hchar, hbounds, htrace⟩ :=
    exists_manuscriptCore_spectralTrace S hfinite a n m m A hI hs hη hsum K
      (fun j _hj => hmoment (j + 1))
  let _ : IsFiniteMeasure ν := hνfin
  have hzero : ν {0} = 0 := hAC 0 (torus_volume_singleton 0)
  have hcharReal (z : Lattice) : (∫ x, character z x ∂ν) =
      ((re ⟪V, translateLp D 2 z V⟫_ℂ : ℝ) : ℂ) :=
    (hchar z).trans (manuscriptCore_inner_eq_ofReal_re D hfinite a n m z)
  have hclose : ‖U - regularizedCutoff D hfinite J
      (nativeSupport a) (nativeWeights a)‖ ^ 2 ≤ δ := by
    exact unaveraged_regularized_sq_defect_le D E hradius hβ J
      (nativeSupport a) (nativeWeights a) hηnative hsumnative
  have hraw0 := unregularized_log_secondMoment_lower S hfinite (n + 1) (m + 1)
    (by omega) c hc.le hshell
  have hlogshift : Real.log (dyadicScale (m + 1) / dyadicScale (n + 1)) = Lcore := by
    calc
      _ = ((m - n : ℕ) : ℝ) * Real.log 2 := by
        have he := log_dyadicScale_ratio_add (n + 1) (m - n)
        rw [show (n + 1) + (m - n) = m + 1 by omega] at he
        exact he
      _ = Lcore := by
        have he := log_dyadicScale_ratio_add n (m - n)
        rw [show n + (m - n) = m by omega] at he
        exact he.symm
  rw [hlogshift, ← manuscriptIndices_eq n m] at hraw0
  have hreg := regularized_secondMoment_lower_of_unregularized D hfinite J
    (nativeSupport a) (nativeWeights a) hraw0 hclose
  rw [← manuscriptCore_eq_shiftedCutoff D hfinite a n m] at hreg
  have hdir : (∫ x, lambda x ∂ν) ≤ dirichletBoundConstant K a := by
    exact integral_lambda_manuscriptCore_le D hfinite a n m hr
      (fun j _hj => hmoment (j + 1)) ν hchar
  have hmass : ν.real Set.univ = ‖V‖ ^ 2 := by
    have hre := congrArg (RCLike.re : ℂ → ℝ) (hchar (0 : Lattice))
    simpa only [character_zero, translateLp_zero, integral_const,
      Complex.real_smul, mul_one, RCLike.re_to_complex, Complex.ofReal_re,
      inner_self_eq_norm_sq, V] using hre
  have hb := integral_transverseSymbol_bounds ν hzero
  change T = (∫ x, transverseSymbol x ∂ν) at htrace
  rw [hmass, ← htrace] at hb
  have hloglower : (c / Real.log 128 * Lcore - c) - 2 * δ -
      (∫ x, lambda x ∂ν) / 4 ≤ T / 2 := by
    dsimp only [T, V, Lcore]
    nlinarith
  have hmomentI : ‖V‖ ^ 2 ≤ (I.card : ℝ) * K := by
    have hm := norm_regularizedCutoff_sq_le S hfinite J
      (nativeSupport a) (nativeWeights a) hηnative hsumnative K
      (by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        exact hmoment (j + 1))
    rw [← manuscriptCore_eq_shiftedCutoff D hfinite a n m] at hm
    simpa only [V, J, manuscriptIndices,
      Finset.card_image_of_injective _ Nat.succ_injective] using hm
  have hupp' : T ≤ 4 * ((I.card : ℝ) * K) := by
    exact hb.2.trans (mul_le_mul_of_nonneg_left hmomentI (by norm_num))
  have hcard : ((I.card : ℕ) : ℝ) = ((m - n : ℕ) : ℝ) := by
    simp [I]
  have hlog : Lcore = ((m - n : ℕ) : ℝ) * Real.log 2 := by
    dsimp only [Lcore]
    calc
      _ = Real.log (dyadicScale (n + (m - n)) / dyadicScale n) :=
        congrArg (fun k : ℕ => Real.log (dyadicScale k / dyadicScale n))
          (by omega : m = n + (m - n))
      _ = _ := log_dyadicScale_ratio_add n (m - n)
  have hlogupper : T / 2 ≤ (2 * K / Real.log 2) * Lcore := by
    rw [hlog]
    rw [hcard] at hupp'
    calc
      T / 2 ≤ 2 * ((m - n : ℕ) : ℝ) * K := by nlinarith
      _ = (2 * K / Real.log 2) * (((m - n : ℕ) : ℝ) * Real.log 2) := by
        field_simp [hlog2.ne']
  have hbudget : 2 * δ + (∫ x, lambda x ∂ν) / 4 ≤ Cerr := by
    unfold Cerr combinedErrorConstant
    linarith
  have hlogq : Real.log 2 ≤ Real.log q :=
    Real.log_le_log (by norm_num) hq
  have hlogq0 : 0 < Real.log q := hlog2.trans_le hlogq
  have hfactor : 1 ≤ Real.log q / Real.log 2 := by
    exact (le_div_iff₀ hlog2).2 (by simpa using hlogq)
  have hfactorMul : Real.log 4 + B ≤
      (Real.log 4 + B) * (Real.log q / Real.log 2) := by
    calc
      Real.log 4 + B = (Real.log 4 + B) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfactor (by positivity)
  have hMid : M₀ * Real.log q = 2 * ((s + d : ℕ) : ℝ) * Real.log q +
      2 * (Real.log 4 + B) * (Real.log q / Real.log 2) := by
    dsimp only [M₀]
    ring
  have hAB : 2 * ((((s + d : ℕ) : ℝ) * Real.log q + Real.log 4) + B) ≤ h := by
    rw [hMid] at hwide
    dsimp only [h]
    nlinarith
  have hA : 2 * (((s + d : ℕ) : ℝ) * Real.log q + Real.log 4) ≤ h := by
    nlinarith
  have hBwide : 2 * B ≤ h := by
    have hA0 : 0 ≤ ((s + d : ℕ) : ℝ) * Real.log q + Real.log 4 := by positivity
    nlinarith
  have hcore : h / 2 ≤ Lcore ∧ Lcore ≤ h := by
    rw [← hlogshift]
    exact fixedRatio_core_log_bounds s d (dyadicScale_pos (n + 1))
      (dyadicScale_pos (m + 1)) hR' hℓ (by linarith) houterLo houterHi
      hcoreLo hcoreHi hA
  have hBcore : B ≤ Lcore := by linarith [hcore.1]
  have hBc : (c / Real.log 128) * B = 2 * (c + Cerr) := by
    dsimp only [B]
    field_simp [hc.ne', hlog128.ne']
  have hlarge : 2 * (c + Cerr) ≤ (c / Real.log 128) * Lcore := by
    have hmul := mul_le_mul_of_nonneg_left hBcore
      (div_nonneg hc.le hlog128.le)
    rwa [hBc] at hmul
  obtain ⟨_hcoef, hlinear, hupper⟩ := transverse_linear_growth_of_error_budget
    (P := T / 2) (L := Lcore) (c := c) (δ := δ) (K := K) (Cerr := Cerr)
    hc hloglower hlogupper hbudget hlarge
  have hV : celwideDeterministicV ν = T / 2 := by
    unfold celwideDeterministicV celwideTransverseEnergy
    rw [← htrace]
  have hendpoints : (c / (4 * Real.log 128)) * h ≤ T / 2 ∧
      T / 2 ≤ (2 * K / Real.log 2) * h := by
    constructor
    · calc
        (c / (4 * Real.log 128)) * h = (c / (2 * Real.log 128)) * (h / 2) := by ring
        _ ≤ (c / (2 * Real.log 128)) * Lcore :=
          mul_le_mul_of_nonneg_left hcore.1 (by positivity)
        _ ≤ T / 2 := hlinear
    · exact hupper.trans (mul_le_mul_of_nonneg_left hcore.2 (by positivity))
  refine ⟨ν, hνfin, hzero, hcharReal, htrace, hdensity, hbounds, ?_, ?_⟩
  · change (c / (4 * Real.log 128)) * h ≤ celwideDeterministicV ν
    rw [hV]
    exact hendpoints.1
  · change celwideDeterministicV ν ≤ (2 * K / Real.log 2) * h
    rw [hV]
    exact hendpoints.2

end

end SquareIce.Analysis.O2CelwideVariance
