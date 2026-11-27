/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalHermitianOccupationAdaptationClient

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Deterministic covariation on the nonconstant diagonal-arrow model

On the translation-invariant diagonal environment, the nonconstant local-arrow
corrector is constant along the walk.  Every next-arrival Hermitian kernel
moment is therefore the initial moment, independently of the strict prefix.
The literal completed, centred-holding and unfinished-current occupation terms
consequently integrate to a deterministic linear process at almost every
path, separately at each fixed time.  The already constructed joint-natural
projected martingale turns this into one common deterministic covariation,
without assuming one-axis strict-prefix reconstruction or null visibility.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.DiagonalArrowDeterministicCovariation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedCurrentCompensation
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedZeroArrival
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLoss
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient

lemma translate_diagonalEnvironment (z : Lattice) :
    translate z exitVisibilityDiagonalEnvironment =
      exitVisibilityDiagonalEnvironment := by
  ext x <;>
    simp [SquareIce.translate, exitVisibilityDiagonalEnvironment,
      SquareIce.arrowOfHeight, SquareIce.diagonalHeight]

lemma environmentSeen_diagonalEnvironment (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    environmentSeen exitVisibilityDiagonalEnvironment start C n =
      exitVisibilityDiagonalEnvironment := by
  exact translate_diagonalEnvironment _

lemma generator_diagonalArrowObservable :
    complexEnvironmentGenerator diagonalArrowObservable.toFun
      exitVisibilityDiagonalEnvironment = 0 := by
  rw [complexEnvironmentGenerator_eq_choices]
  apply Finset.sum_eq_zero
  intro c _hc
  rw [translate_diagonalEnvironment, diagonalArrowObservable_diagonal]
  simp

lemma continuousCorrectedDrift_diagonalEnvironment
    (start : Lattice) (C : ℕ → Choice) (n : ℕ) (i : Axis) :
    continuousCorrectedDrift i diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start C n =
      exitVisibilityDiagonalDrift i := by
  rw [continuousCorrectedDrift, environmentSeen_diagonalEnvironment,
    generator_diagonalArrowObservable, add_zero]
  fin_cases i <;>
    norm_num [exitVisibilityDiagonalDrift, drift,
      exitVisibilityDiagonalEnvironment, InfiniteVolume.arrow,
      SquareIce.arrowOfHeight, SquareIce.diagonalHeight, InfiniteVolume.step]

lemma choicePMF_diagonalEnvironment (x y : Lattice) :
    choicePMF exitVisibilityDiagonalEnvironment x =
      choicePMF exitVisibilityDiagonalEnvironment y := by
  ext c
  simp only [choicePMF_apply]
  congr 1
  rcases c with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    norm_num [currentRate, currentForwardRate, currentBackwardRate,
      spatialJump, exitVisibilityDiagonalEnvironment, InfiniteVolume.arrow,
      SquareIce.arrowOfHeight, SquareIce.diagonalHeight, InfiniteVolume.step]

lemma nextCorrectedIncrement_diagonalEnvironment
    (i : Axis) (start : Lattice) {a : ℕ} (h : (j : ↥(Finset.Iic a)) → Choice) (c : Choice) :
    nextCorrectedIncrement i diagonalArrowObservable exitVisibilityDiagonalEnvironment
        start h c =
      initialCorrectedChoiceIncrement i diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start c := by
  unfold nextCorrectedIncrement initialCorrectedChoiceIncrement nextObservableSummand
  rw [translate_diagonalEnvironment, translate_diagonalEnvironment,
    translate_diagonalEnvironment, translate_diagonalEnvironment,
    generator_diagonalArrowObservable]

/-- The common completed-arrival Hermitian moment on the diagonal-arrow model. -/
noncomputable def diagonalArrowBracketDensity
    (i j : Axis) (start : Lattice) : ℂ :=
  ∫ w, rawContinuousDynkinInnovation w.1 i diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start w.2 0 *
    conj (rawContinuousDynkinInnovation w.1 j diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start w.2 0)
    ∂dynkinQuenchedClockSkeletonLaw exitVisibilityDiagonalEnvironment start

lemma drift_add_generator_diagonalEnvironment (i : Axis) (start : Lattice) :
    drift i (translate start exitVisibilityDiagonalEnvironment) +
      complexEnvironmentGenerator diagonalArrowObservable.toFun
        (translate start exitVisibilityDiagonalEnvironment) =
      exitVisibilityDiagonalDrift i := by
  rw [translate_diagonalEnvironment, generator_diagonalArrowObservable, add_zero]
  fin_cases i <;>
    norm_num [exitVisibilityDiagonalDrift, drift,
      exitVisibilityDiagonalEnvironment, InfiniteVolume.arrow,
      SquareIce.arrowOfHeight, SquareIce.diagonalHeight, InfiniteVolume.step]

/-- Every strict-prefix next-arrival moment is exactly the initial moment. -/
theorem completedJumpNextHermitianMoment_diagonalEnvironment
    (i j : Axis) (start : Lattice) {a : ℕ}
    (p : ((k : ↥(Finset.Iic a)) → ℝ) × ((k : ↥(Finset.Iic a)) → Choice)) :
    completedJumpNextHermitianMoment i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start p =
      diagonalArrowBracketDensity i j start := by
  rw [diagonalArrowBracketDensity,
    integral_initialRawContinuousDynkinInnovation_mul_conj]
  unfold completedJumpNextHermitianMoment
  simp_rw [nextCorrectedIncrement_diagonalEnvironment]
  have hkernel : nextChoiceKernel exitVisibilityDiagonalEnvironment start a p.2 =
      (choicePMF exitVisibilityDiagonalEnvironment start).toMeasure := by
    change (choicePMF exitVisibilityDiagonalEnvironment
      (prefixState start p.2)).toMeasure = _
    rw [choicePMF_diagonalEnvironment (prefixState start p.2) start]
  simp_rw [continuousCorrectedDrift_diagonalEnvironment]
  rw [hkernel, drift_add_generator_diagonalEnvironment,
    drift_add_generator_diagonalEnvironment]

/-- On one common full-measure event, every completed-arrival density is the
same deterministic moment.  The `succ` equality is only almost everywhere
because it is inherited from the Doob `condExp` representatives. -/
theorem ae_completedHermitianBracketDensity_diagonalEnvironment
    (i j : Axis) (start : Lattice) :
    ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw exitVisibilityDiagonalEnvironment start,
      ∀ k, completedHermitianBracketDensity i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start k z =
          diagonalArrowBracketDensity i j start := by
  rw [ae_all_iff]
  intro k
  cases k with
  | zero =>
      filter_upwards with z
      exact completedHermitianBracketDensity_zero i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start z
  | succ a =>
      filter_upwards [completedHermitianBracketDensity_succ_ae_eq i j
        diagonalArrowObservable exitVisibilityDiagonalEnvironment start a] with z hz
      rw [hz, completedJumpNextHermitianMoment_diagonalEnvironment]

/-- The completed-arrival coefficient matrix is one-half times the identity.
The spatial choice moment and the shared rate-two holding moment are kept
separate in the calculation through `integral_initialRawContinuousDynkinInnovation_mul_conj`. -/
theorem diagonalArrowBracketDensity_apply (i j : Axis) (start : Lattice) :
    diagonalArrowBracketDensity i j start = if i = j then (1 / 2 : ℂ) else 0 := by
  rw [diagonalArrowBracketDensity,
    integral_initialRawContinuousDynkinInnovation_mul_conj]
  fin_cases i <;> fin_cases j <;>
    rw [PMF.integral_eq_sum, Fintype.sum_prod_type] <;>
    simp only [Fintype.sum_bool, Fin.sum_univ_two] <;>
    norm_num [initialCorrectedChoiceIncrement, diagonalArrowObservable,
      exitVisibilityDiagonalDrift, exitVisibilityDiagonalEnvironment,
      currentRate, currentForwardRate, currentBackwardRate,
      InfiniteVolume.arrow, SquareIce.arrowOfHeight, SquareIce.diagonalHeight,
      spatialJump, latticeCoordinate, InfiniteVolume.step,
      drift, complexEnvironmentGenerator, SquareIce.translate, map_ofNat]


noncomputable def diagonalArrowOccupationRate
    (i j : Axis) (start : Lattice) : ℂ :=
  2 * diagonalArrowBracketDensity i j start

/-- The rate-two occupation coefficient matrix is exactly the identity. -/
theorem diagonalArrowOccupationRate_apply (i j : Axis) (start : Lattice) :
    diagonalArrowOccupationRate i j start = if i = j then (1 : ℂ) else 0 := by
  rw [diagonalArrowOccupationRate, diagonalArrowBracketDensity_apply]
  by_cases h : i = j <;> simp [h]

/-- The common deterministic continuous covariation candidate. -/
noncomputable def diagonalArrowLinearCovariation
    (i j : Axis) (start : Lattice) (s : ℝ≥0) : ℂ :=
  (s : ℝ) • diagonalArrowOccupationRate i j start

/-- On one common full-measure event, the literal mixed occupation agrees
with the deterministic linear process at every time.  Its completed,
centred-holding and unfinished-current terms are all present in the integral. -/
theorem ae_allTime_fixedTimeHermitianOccupation_diagonalEnvironment
    (i j : Axis) (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start,
      ∀ s, fixedTimeHermitianOccupation i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start s z =
          diagonalArrowLinearCovariation i j start s := by
  have hdens : ∀ᵐ z ∂independentQuenchedLaw exitVisibilityDiagonalEnvironment start,
      ∀ k, completedHermitianBracketDensity i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start k z =
          diagonalArrowBracketDensity i j start := by
    rw [independentQuenchedLaw_eq_dynkin]
    exact ae_completedHermitianBracketDensity_diagonalEnvironment i j start
  filter_upwards [hdens] with z hz
  intro s
  unfold fixedTimeHermitianOccupation
  have hfun : (fun u : ℝ => hermitianOccupationDensity i j diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start ((realizedJumpClock z.1).count u) z) =
      fun _ => diagonalArrowOccupationRate i j start := by
    funext u
    unfold hermitianOccupationDensity diagonalArrowOccupationRate
    rw [hz]
  rw [hfun]
  simp [diagonalArrowLinearCovariation]

/-- Fixed-time form of the common all-time occupation identification. -/
theorem ae_fixedTimeHermitianOccupation_diagonalEnvironment
    (i j : Axis) (start : Lattice) (s : ℝ≥0) :
    fixedTimeHermitianOccupation i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start s =ᵐ[
      independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
      fun _ => diagonalArrowLinearCovariation i j start s := by
  filter_upwards [ae_allTime_fixedTimeHermitianOccupation_diagonalEnvironment
    i j start] with z hz
  exact hz s

/-- On every good zero-arrival stratum the linear identity is pointwise,
including paths excluded from conditional-expectation null-set arguments. -/
theorem fixedTimeHermitianOccupation_eq_linear_of_mem_goodZeroStratum
    (i j : Axis) (start : Lattice) {s : ℝ≥0} {z : QuenchedSpace}
    (hz : z ∈ goodRealTimeStratum s 0) :
    fixedTimeHermitianOccupation i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start s z =
      diagonalArrowLinearCovariation i j start s := by
  rw [fixedTimeHermitianOccupation_eq_strictPrefix_of_mem_goodStratum
    i j diagonalArrowObservable exitVisibilityDiagonalEnvironment start hz,
    strictPrefixHermitianOccupation_zero]
  rfl

/-- The fixed-time projected occupation has the common linear process itself
as its version, with no null-visibility premise. -/
theorem jointNaturalHermitianOccupationProjection_diagonalEnvironment
    (i j : Axis) (start : Lattice) (s : ℝ≥0) :
    jointNaturalHermitianOccupationProjection i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start s =ᵐ[
      independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
      fun _ => diagonalArrowLinearCovariation i j start s := by
  let P := independentQuenchedLaw exitVisibilityDiagonalEnvironment start
  let N := jointCorrectedNaturalFiltration diagonalArrowObservable
    exitVisibilityDiagonalEnvironment start
  unfold jointNaturalHermitianOccupationProjection
  have h := condExp_congr_ae (m := N s)
    (ae_fixedTimeHermitianOccupation_diagonalEnvironment i j start s)
  rw [condExp_const (N.le s)] at h
  exact h

/-- One common deterministic predictable covariation candidate is strongly
adapted, indeed constant as a random variable at each fixed time. -/
theorem stronglyAdapted_diagonalArrowLinearCovariation (i j : Axis) (start : Lattice) :
    StronglyAdapted (jointCorrectedNaturalFiltration diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start)
      (fun s _ => diagonalArrowLinearCovariation i j start s) := by
  intro s
  exact stronglyMeasurable_const

/-- The actual corrected Hermitian product minus the common linear process is
a martingale on the actual joint-natural filtration, for both axes together. -/
theorem martingale_product_sub_diagonalArrowLinearCovariation
    (i j : Axis) (start : Lattice) :
    Martingale (fun (s : ℝ≥0) z =>
      realizedCorrectedVectorProcess diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start s z i *
        conj (realizedCorrectedVectorProcess diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start s z j) -
        diagonalArrowLinearCovariation i j start s)
      (jointCorrectedNaturalFiltration diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start)
      (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) := by
  have hmart := martingale_hermitianProduct_sub_occupationProjection i j
    diagonalArrowObservable exitVisibilityDiagonalEnvironment start
  apply hmart.congr
    ((stronglyAdapted_realizedHermitianProduct i j diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start).sub
        (stronglyAdapted_diagonalArrowLinearCovariation i j start))
  intro s
  filter_upwards [jointNaturalHermitianOccupationProjection_diagonalEnvironment
    i j start s] with z hz
  simp only [hz, Pi.sub_apply]

theorem continuous_diagonalArrowLinearCovariation
    (i j : Axis) (start : Lattice) (_z : QuenchedSpace) :
    Continuous (fun s : ℝ≥0 => diagonalArrowLinearCovariation i j start s) := by
  unfold diagonalArrowLinearCovariation
  fun_prop

@[simp] theorem diagonalArrowLinearCovariation_zero
    (i j : Axis) (start : Lattice) (_z : QuenchedSpace) :
    diagonalArrowLinearCovariation i j start 0 = 0 := by
  simp [diagonalArrowLinearCovariation]

theorem isStronglyPredictable_diagonalArrowLinearCovariation
    (i j : Axis) (start : Lattice) :
    IsStronglyPredictable (jointCorrectedNaturalFiltration diagonalArrowObservable
      exitVisibilityDiagonalEnvironment start)
      (fun s _ => diagonalArrowLinearCovariation i j start s) := by
  apply isStronglyPredictable_of_stronglyAdapted_of_isLeftContinuous
    (stronglyAdapted_diagonalArrowLinearCovariation i j start)
  intro z t
  exact (continuous_diagonalArrowLinearCovariation i j start z).continuousWithinAt

theorem integrable_diagonalArrowLinearCovariation
    (i j : Axis) (start : Lattice) (s : ℝ≥0) :
    Integrable (fun _ : QuenchedSpace => diagonalArrowLinearCovariation i j start s)
      (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) := by
  exact integrable_const _

@[simp] theorem diagonalArrowLinearCovariation_self
    (i : Axis) (start : Lattice) (s : ℝ≥0) :
    diagonalArrowLinearCovariation i i start s = (s : ℝ) := by
  simp [diagonalArrowLinearCovariation, diagonalArrowOccupationRate_apply]

@[simp] theorem diagonalArrowLinearCovariation_offDiagonal
    (start : Lattice) (s : ℝ≥0) :
    diagonalArrowLinearCovariation 0 1 start s = 0 := by
  simp [diagonalArrowLinearCovariation, diagonalArrowOccupationRate_apply]

/-- Diffusive normalization by amplitude `sqrt T` and acceleration by `T`
leaves each diagonal covariation exactly equal to `s`, for every nonzero `T`. -/
theorem normalized_diagonalArrowLinearCovariation_self
    {T : ℝ≥0} (hT : T ≠ 0) (i : Axis) (start : Lattice) (s : ℝ≥0) :
    ((Real.sqrt (T : ℝ)) ^ 2)⁻¹ •
      diagonalArrowLinearCovariation i i start (T * s) = (s : ℝ) := by
  have hTr : (T : ℝ) ≠ 0 := by exact_mod_cast hT
  rw [diagonalArrowLinearCovariation_self]
  simp only [NNReal.coe_mul, Real.sq_sqrt T.coe_nonneg]
  rw [RCLike.real_smul_eq_coe_mul]
  push_cast
  field_simp [hTr]
  rfl

/-- The same normalization kills the off-diagonal covariation exactly. -/
theorem normalized_diagonalArrowLinearCovariation_offDiagonal
    (T : ℝ≥0) (start : Lattice) (s : ℝ≥0) :
    ((Real.sqrt (T : ℝ)) ^ 2)⁻¹ •
      diagonalArrowLinearCovariation 0 1 start (T * s) = 0 := by
  rw [diagonalArrowLinearCovariation_offDiagonal, smul_zero]

/-- Real-line extension used only to prove local bounded variation. -/
noncomputable def diagonalArrowLinearCovariationReal
    (i j : Axis) (start : Lattice) (t : ℝ) : ℂ :=
  (Real.toNNReal t : ℝ) • diagonalArrowOccupationRate i j start

lemma lipschitzOnWith_diagonalArrowLinearCovariationReal
    (i j : Axis) (start : Lattice) (b : ℝ≥0) :
    LipschitzOnWith (Real.toNNReal ‖diagonalArrowOccupationRate i j start‖)
      (diagonalArrowLinearCovariationReal i j start)
      (Set.Icc (0 : ℝ) (b : ℝ)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [diagonalArrowLinearCovariationReal, Real.toNNReal_of_nonneg hx.1,
    Real.toNNReal_of_nonneg hy.1, dist_eq_norm, ← sub_smul, norm_smul,
    Real.norm_eq_abs, Real.coe_toNNReal _ (norm_nonneg _)]
  exact le_of_eq (mul_comm _ _)

/-- Every deterministic linear covariation path has locally bounded variation. -/
theorem locallyBoundedVariationOn_diagonalArrowLinearCovariation
    (i j : Axis) (start : Lattice) (_z : QuenchedSpace) :
    LocallyBoundedVariationOn
      (fun s : ℝ≥0 => diagonalArrowLinearCovariation i j start s) Set.univ := by
  have hcoe : LocallyBoundedVariationOn (fun t : ℝ≥0 => (t : ℝ)) Set.univ :=
    ((show Monotone (fun t : ℝ≥0 => (t : ℝ)) from
      fun _ _ h => by exact_mod_cast h).monotoneOn Set.univ).locallyBoundedVariationOn
  intro a b ha hb
  have hlip0 := lipschitzOnWith_diagonalArrowLinearCovariationReal i j start b
  have hlip : LipschitzOnWith (Real.toNNReal ‖diagonalArrowOccupationRate i j start‖)
      (diagonalArrowLinearCovariationReal i j start)
      (Set.Icc (a : ℝ) (b : ℝ)) :=
    hlip0.mono (Set.Icc_subset_Icc a.coe_nonneg le_rfl)
  have hmaps : MapsTo (fun t : ℝ≥0 => (t : ℝ))
      (Set.univ ∩ Set.Icc a b) (Set.Icc (a : ℝ) (b : ℝ)) := by
    intro t ht
    exact ⟨ht.2.1, ht.2.2⟩
  have hcomp := hlip.comp_boundedVariationOn hmaps (hcoe a b ha hb)
  simpa only [Function.comp_def, diagonalArrowLinearCovariationReal,
    diagonalArrowLinearCovariation, Real.toNNReal_coe] using hcomp

/-- The diagonal normalized covariation has deterministic limit `s`; in fact
it is eventually constant in the scale parameter. -/
theorem tendsto_normalized_diagonalArrowLinearCovariation_self
    (i : Axis) (start : Lattice) (s : ℝ≥0) :
    Tendsto (fun T : ℝ≥0 => ((Real.sqrt (T : ℝ)) ^ 2)⁻¹ •
      diagonalArrowLinearCovariation i i start (T * s)) atTop (nhds (s : ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with T hT
  have hne : T ≠ 0 := ne_of_gt (zero_lt_one.trans_le hT)
  exact (normalized_diagonalArrowLinearCovariation_self hne i start s).symm

/-- The normalized off-diagonal covariation converges to zero, again by an
exact identity for every scale. -/
theorem tendsto_normalized_diagonalArrowLinearCovariation_offDiagonal
    (start : Lattice) (s : ℝ≥0) :
    Tendsto (fun T : ℝ≥0 => ((Real.sqrt (T : ℝ)) ^ 2)⁻¹ •
      diagonalArrowLinearCovariation 0 1 start (T * s)) atTop (nhds 0) := by
  simp only [normalized_diagonalArrowLinearCovariation_offDiagonal]
  exact tendsto_const_nhds

/-- Complete regular common-covariation package on the nonzero diagonal-arrow
client.  The linear process is a fixed-time version of both the literal
occupation and its joint-natural projection; the same linear process, not a
separately chosen grid proxy, compensates the actual Hermitian product. -/
theorem diagonalArrow_regularCommonCovariation_package (start : Lattice) :
    ∀ i j : Axis,
      IsStronglyPredictable (jointCorrectedNaturalFiltration diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start)
        (fun s _ => diagonalArrowLinearCovariation i j start s) ∧
      (∀ s, Integrable (fun _ : QuenchedSpace =>
        diagonalArrowLinearCovariation i j start s)
        (independentQuenchedLaw exitVisibilityDiagonalEnvironment start)) ∧
      (∀ _z : QuenchedSpace, Continuous (fun s : ℝ≥0 =>
        diagonalArrowLinearCovariation i j start s)) ∧
      (∀ _z : QuenchedSpace, LocallyBoundedVariationOn (fun s : ℝ≥0 =>
        diagonalArrowLinearCovariation i j start s) Set.univ) ∧
      (∀ _z : QuenchedSpace, diagonalArrowLinearCovariation i j start 0 = 0) ∧
      (∀ s, jointNaturalHermitianOccupationProjection i j diagonalArrowObservable
        exitVisibilityDiagonalEnvironment start s =ᵐ[
          independentQuenchedLaw exitVisibilityDiagonalEnvironment start]
        fun _ => diagonalArrowLinearCovariation i j start s) ∧
      Martingale (fun (s : ℝ≥0) z =>
        realizedCorrectedVectorProcess diagonalArrowObservable
            exitVisibilityDiagonalEnvironment start s z i *
          conj (realizedCorrectedVectorProcess diagonalArrowObservable
            exitVisibilityDiagonalEnvironment start s z j) -
          diagonalArrowLinearCovariation i j start s)
        (jointCorrectedNaturalFiltration diagonalArrowObservable
          exitVisibilityDiagonalEnvironment start)
        (independentQuenchedLaw exitVisibilityDiagonalEnvironment start) := by
  intro i j
  exact ⟨isStronglyPredictable_diagonalArrowLinearCovariation i j start,
    integrable_diagonalArrowLinearCovariation i j start,
    continuous_diagonalArrowLinearCovariation i j start,
    locallyBoundedVariationOn_diagonalArrowLinearCovariation i j start,
    diagonalArrowLinearCovariation_zero i j start,
    jointNaturalHermitianOccupationProjection_diagonalEnvironment i j start,
    martingale_product_sub_diagonalArrowLinearCovariation i j start⟩

end

end SquareIce.FullPlaneWalk.DiagonalArrowDeterministicCovariation
