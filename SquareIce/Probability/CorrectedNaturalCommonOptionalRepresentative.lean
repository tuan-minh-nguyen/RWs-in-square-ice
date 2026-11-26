/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development for Wave 99; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalCommonHermitianCovariation

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# A common optional representative for mixed Hermitian covariation

The mixed centered-holding defect is controlled by the actual next-holding
conditional kernel. This gives unbounded optional integrability under the
same finiteness and summable-tail hypotheses as the diagonal theorem. At the
first-arrival time change, the completed/holding residual is therefore an
adapted integrable process. On the common good-clock event its real-time
extension is cadlag and the complete two-axis product decomposition holds at
all times, with the unfinished self/cross residue unchanged.

No null completion, bracket convergence, fixed-time modification, all-time UI,
tightness or QIP assertion is made.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalCommonOptionalRepresentative

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedCurrentCompensation
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedZeroArrival
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedPreStopping
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonHermitianCovariation

private lemma stronglyMeasurable_hermitianDensity
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) :
    StronglyMeasurable[completedJumpFiltration k]
      (completedHermitianBracketDensity i j F ω start k) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  cases k with
  | zero =>
    have heq : completedHermitianBracketDensity i j F ω start 0 =
        fun _ => ∫ w, rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
          conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0) ∂P := by
      funext z
      exact completedHermitianBracketDensity_zero i j F ω start z
    rw [heq]
    exact stronglyMeasurable_const
  | succ a =>
    unfold completedHermitianBracketDensity completedJumpHermitianCovariation
    rw [predictablePart_add_one]
    exact ((stronglyAdapted_predictablePart' (a + 1)).add
      stronglyMeasurable_condExp).sub (stronglyAdapted_predictablePart' (a + 1))

private lemma completedHermitianDensity_zero_norm_le
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    (fun z => ‖completedHermitianBracketDensity i j F ω start 0 z‖) ≤ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      (fun _ => completedJumpEnergyCap i F ω start +
        completedJumpEnergyCap j F ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  filter_upwards [completedJumpHermitianCovariation_norm_le i j F ω start 1]
    with z hz
  have hone (a : Axis) : completedJumpCumulativeBracket a F ω start 1 z ≤
      completedJumpEnergyCap a F ω start := by
    simpa only [completedJumpCumulativeBracket, Finset.sum_range_one] using
      completedJumpBracketDensity_le_energyCap a F ω start 0 z
  have heq : completedHermitianBracketDensity i j F ω start 0 z =
      completedJumpHermitianCovariation i j F ω start 1 z := by
    unfold completedHermitianBracketDensity
    rw [completedJumpHermitianCovariation_zero, sub_zero]
  rw [heq]
  exact hz.trans (add_le_add (hone i) (hone j))

/-- A common energy cap for every mixed Hermitian bracket density. The
successor estimate uses the actual two-axis kernel moment; the initial estimate
uses the completed-bracket domination. -/
theorem completedHermitianBracketDensity_norm_le_energy
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) :
    (fun z => ‖completedHermitianBracketDensity i j F ω start k z‖) ≤ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      (fun _ => completedJumpEnergyCap i F ω start +
        completedJumpEnergyCap j F ω start) := by
  cases k with
  | zero => exact completedHermitianDensity_zero_norm_le i j F ω start
  | succ a =>
    filter_upwards [completedHermitianBracketDensity_succ_ae_eq i j F ω start a]
      with z hz
    rw [hz]
    exact (norm_completedJumpNextHermitianMoment_le i j F ω start
      (completedJumpPrefix a z)).trans (le_add_of_nonneg_right
        (completedJumpEnergyCap_nonneg j F ω start))

private lemma integrable_hermitianDensity
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) :
    Integrable (completedHermitianBracketDensity i j F ω start k)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  apply Integrable.of_bound
    ((stronglyMeasurable_hermitianDensity i j F ω start k).mono
      (completedJumpFiltration.le k)).aestronglyMeasurable
    (completedJumpEnergyCap i F ω start + completedJumpEnergyCap j F ω start)
  exact completedHermitianBracketDensity_norm_le_energy i j F ω start k

private lemma integrable_hermitianDefectIncrement
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) :
    Integrable (hermitianHoldingDefectIncrement i j F ω start k)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hlaw : HasLaw (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 k)
      (expMeasure (2 : ℝ)) P := hasLaw_quenchedGap ω start k
  have hφ : Integrable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
      ((centeredHoldingReal (z.1 k) : ℝ) : ℂ)) P := by
    exact (((hlaw.measurePreserving ((measurable_pi_apply k).comp measurable_fst)).integrable_comp
      (Complex.measurable_ofReal.comp measurable_centeredHoldingReal).aestronglyMeasurable).2
      integrable_centeredHoldingReal.ofReal)
  apply hφ.mul_bdd ((stronglyMeasurable_hermitianDensity i j F ω start k).mono
    (completedJumpFiltration.le k)).aestronglyMeasurable
  exact completedHermitianBracketDensity_norm_le_energy i j F ω start k

/-- The exact absolute conditional moment of a mixed holding increment. -/
private lemma condExp_norm_hermitianDefectIncrement
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) :
    (dynkinQuenchedClockSkeletonLaw ω start)[fun z =>
        ‖hermitianHoldingDefectIncrement i j F ω start k z‖ |
        completedJumpFiltration k] =ᵐ[dynkinQuenchedClockSkeletonLaw ω start]
      fun z => ‖completedHermitianBracketDensity i j F ω start k z‖ *
        ∫ r, |centeredHoldingReal r| ∂expMeasure (2 : ℝ) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hnorm (z : (ℕ → ℝ) × (ℕ → Choice)) :
      ‖hermitianHoldingDefectIncrement i j F ω start k z‖ =
        |centeredHoldingReal (z.1 k)| *
          ‖completedHermitianBracketDensity i j F ω start k z‖ := by
    unfold hermitianHoldingDefectIncrement
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hnorm]
  cases k with
  | zero =>
    let B : ℂ := ∫ w, rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
      conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0) ∂P
    have heq : completedHermitianBracketDensity i j F ω start 0 = fun _ => B := by
      funext z
      exact completedHermitianBracketDensity_zero i j F ω start z
    rw [heq]
    change P[fun z => |centeredHoldingReal (z.1 0)| * ‖B‖ | ⊥] =ᵐ[P]
      fun _ => ‖B‖ * ∫ r, |centeredHoldingReal r| ∂expMeasure (2 : ℝ)
    rw [condExp_bot, integral_mul_const]
    have hlaw : HasLaw (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 0)
        (expMeasure (2 : ℝ)) P := hasLaw_quenchedGap ω start 0
    have hmean := hlaw.integral_comp (f := fun r => |centeredHoldingReal r|)
      measurable_centeredHoldingReal.abs.aestronglyMeasurable
    simp only [Function.comp_apply] at hmean
    rw [hmean]
    filter_upwards with z
    ring
  | succ a =>
    let X := completedJumpPrefix a
    let Y := completedJumpNext a
    have hD : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
        (completedHermitianBracketDensity i j F ω start (a + 1)) := by
      rw [← completedJumpPast_eq_comap_prefix]
      exact stronglyMeasurable_hermitianDensity i j F ω start (a + 1)
    obtain ⟨B, hBm, hBD⟩ := hD.norm.exists_eq_measurable_comp
    let H : (((j : ↥(Finset.Iic a)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) ×
        (ℝ × Choice) → ℝ := fun q => |centeredHoldingReal q.2.1| * B q.1
    have hfun : (fun z => |centeredHoldingReal (z.1 (a + 1))| *
        ‖completedHermitianBracketDensity i j F ω start (a + 1) z‖) =
        fun z => H (X z, Y z) := by
      funext z
      change |centeredHoldingReal (z.1 (a + 1))| *
        ‖completedHermitianBracketDensity i j F ω start (a + 1) z‖ =
          |centeredHoldingReal (z.1 (a + 1))| * B (X z)
      rw [show B (X z) = ‖completedHermitianBracketDensity i j F ω start
        (a + 1) z‖ from congrFun hBD.symm z]
    have hlaw : HasLaw (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 (a + 1))
        (expMeasure (2 : ℝ)) P := hasLaw_quenchedGap ω start (a + 1)
    have hφ : Integrable (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
        |centeredHoldingReal (z.1 (a + 1))|) P := by
      exact ((hlaw.measurePreserving ((measurable_pi_apply (a + 1)).comp
        measurable_fst)).integrable_comp
        measurable_centeredHoldingReal.abs.aestronglyMeasurable).2
        integrable_abs_centeredHoldingReal
    have hfi : Integrable (fun z => H (X z, Y z)) P := by
      rw [← hfun]
      apply hφ.mul_bdd (((stronglyMeasurable_hermitianDensity i j F ω start
        (a + 1)).norm.mono (completedJumpFiltration.le (a + 1))).aestronglyMeasurable)
      filter_upwards [completedHermitianBracketDensity_norm_le_energy
        i j F ω start (a + 1)] with z hz
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hz
    have hX : Measurable X := by unfold X completedJumpPrefix; fun_prop
    have hY : Measurable Y := by unfold Y completedJumpNext; fun_prop
    have hHm : StronglyMeasurable H := by
      exact (measurable_centeredHoldingReal.abs.comp measurable_snd.fst).stronglyMeasurable.mul
        (hBm.comp_measurable measurable_fst)
    have hcond := condExp_prod_ae_eq_integral_condDistrib
      (μ := P) (X := X) (Y := Y) (f := H) hX hY.aemeasurable hHm hfi
    have hdist : condDistrib Y X P =ᵐ[P.map X] completedJumpNextKernel ω start a :=
      condDistrib_completedJumpNext ω start a
    have hdist' : ∀ᵐ z ∂P, condDistrib Y X P (X z) =
        completedJumpNextKernel ω start a (X z) := ae_of_ae_map hX.aemeasurable hdist
    change P[fun z => |centeredHoldingReal (z.1 (a + 1))| *
      ‖completedHermitianBracketDensity i j F ω start (a + 1) z‖ |
        (Filtration.piLE a).prod (Filtration.piLE a)] =ᵐ[P]
      fun z => ‖completedHermitianBracketDensity i j F ω start (a + 1) z‖ *
        ∫ r, |centeredHoldingReal r| ∂expMeasure (2 : ℝ)
    rw [hfun, completedJumpPast_eq_comap_prefix]
    filter_upwards [hcond, hdist'] with z hz hk
    rw [hz, hk]
    simp only [completedJumpNextKernel, Kernel.prod_apply, Kernel.const_apply,
      Kernel.prodMkLeft_apply, H]
    change (∫ y : ℝ × Choice, |centeredHoldingReal y.1| * B (X z)
      ∂(expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a (X z).2)) =
        ‖completedHermitianBracketDensity i j F ω start (a + 1) z‖ *
          ∫ r, |centeredHoldingReal r| ∂expMeasure (2 : ℝ)
    calc
      _ = B (X z) * ∫ r, |centeredHoldingReal r| ∂expMeasure (2 : ℝ) := by
        have hfirst := integral_fun_fst
          (μ := expMeasure (2 : ℝ)) (ν := nextChoiceKernel ω start a (X z).2)
          (f := fun r : ℝ => |centeredHoldingReal r|)
        rw [integral_mul_const, hfirst]
        simp [mul_comm]
      _ = _ := by rw [show B (X z) = ‖completedHermitianBracketDensity i j F ω start
        (a + 1) z‖ from congrFun hBD.symm z]

/-- Explicit uniform absolute conditional bound constant for the two-axis
centered-holding defect. -/
noncomputable def hermitianHoldingDefectL1Bound
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) : ℝ :=
  (completedJumpEnergyCap i F ω start + completedJumpEnergyCap j F ω start) *
    ∫ r, |centeredHoldingReal r| ∂expMeasure (2 : ℝ)

/-- The mixed bound is nonnegative. -/
theorem hermitianHoldingDefectL1Bound_nonneg
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    0 ≤ hermitianHoldingDefectL1Bound i j F ω start := by
  exact mul_nonneg (add_nonneg (completedJumpEnergyCap_nonneg i F ω start)
    (completedJumpEnergyCap_nonneg j F ω start))
    (integral_nonneg fun _ => abs_nonneg _)

/-- Restriction to every completed-arrival past is retained in this absolute
increment bound; it is not merely a bound on total expectation. -/
theorem setIntegral_norm_hermitianHoldingDefectProcess_step_le
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (k : ℕ) (A : Set ((ℕ → ℝ) × (ℕ → Choice)))
    (hA : MeasurableSet[completedJumpFiltration k] A) :
    (∫ z in A, ‖hermitianHoldingDefectProcess i j F ω start (k + 1) z -
      hermitianHoldingDefectProcess i j F ω start k z‖
      ∂dynkinQuenchedClockSkeletonLaw ω start) ≤
    hermitianHoldingDefectL1Bound i j F ω start *
      (dynkinQuenchedClockSkeletonLaw ω start).real A := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let L : ℝ := ∫ r, |centeredHoldingReal r| ∂expMeasure (2 : ℝ)
  have hstep (z : (ℕ → ℝ) × (ℕ → Choice)) :
      hermitianHoldingDefectProcess i j F ω start (k + 1) z -
        hermitianHoldingDefectProcess i j F ω start k z =
        hermitianHoldingDefectIncrement i j F ω start k z := by
    simp [hermitianHoldingDefectProcess, Finset.sum_range_succ]
  simp_rw [hstep]
  have hset := setIntegral_condExp (μ := P) (m := completedJumpFiltration k)
    (completedJumpFiltration.le k) (integrable_hermitianDefectIncrement
      i j F ω start k).norm hA
  calc
    _ = ∫ z in A, P[fun z => ‖hermitianHoldingDefectIncrement i j F ω start k z‖ |
        completedJumpFiltration k] z ∂P := hset.symm
    _ = ∫ z in A, ‖completedHermitianBracketDensity i j F ω start k z‖ * L ∂P := by
      apply integral_congr_ae
      exact ae_restrict_of_ae (condExp_norm_hermitianDefectIncrement i j F ω start k)
    _ ≤ ∫ _z in A, (completedJumpEnergyCap i F ω start +
        completedJumpEnergyCap j F ω start) * L ∂P := by
      apply integral_mono_ae
        ((integrable_hermitianDensity i j F ω start k).norm.mul_const L).integrableOn
        (integrable_const _).integrableOn
      filter_upwards [ae_restrict_of_ae
        (completedHermitianBracketDensity_norm_le_energy i j F ω start k)] with z hz
      exact mul_le_mul_of_nonneg_right hz (integral_nonneg fun _ => abs_nonneg _)
    _ = hermitianHoldingDefectL1Bound i j F ω start * P.real A := by
      rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
      dsimp [hermitianHoldingDefectL1Bound, L]
      ring

end

end SquareIce.FullPlaneWalk.CorrectedNaturalCommonOptionalRepresentative

namespace SquareIce.FullPlaneWalk.CorrectedNaturalCommonOptionalRepresentative

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedCurrentCompensation
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedZeroArrival
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedPreStopping
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonHermitianCovariation

/-- Unbounded optional integrability of the mixed holding defect.  The three
stopping hypotheses are exactly the ones used by the absolute-variation
criterion; none is silently discharged. -/
theorem integrable_stoppedHermitianHoldingDefectProcess
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    Integrable (stoppedValue (hermitianHoldingDefectProcess i j F ω start) τ)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  exact integrable_stoppedValue_of_summable_tail
    (martingale_hermitianHoldingDefectProcess i j F ω start) hτ hfin
    (hermitianHoldingDefectL1Bound_nonneg i j F ω start)
    (setIntegral_norm_hermitianHoldingDefectProcess_step_le i j F ω start) htail

/-- The stopped mixed holding defect has zero mean. -/
theorem integral_stoppedHermitianHoldingDefectProcess
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    (∫ z, stoppedValue (hermitianHoldingDefectProcess i j F ω start) τ z
      ∂dynkinQuenchedClockSkeletonLaw ω start) = 0 := by
  rw [integral_stoppedValue_of_summable_tail
    (martingale_hermitianHoldingDefectProcess i j F ω start) hτ hfin
    (hermitianHoldingDefectL1Bound_nonneg i j F ω start)
    (setIntegral_norm_hermitianHoldingDefectProcess_step_le i j F ω start) htail]
  simp [hermitianHoldingDefectProcess]

/-- The completed/holding residual sampled at one arbitrary discrete stopping
time is integrable under the shared hypotheses.  At a first-arrival time this
function is definitionally the actual real-time residual. -/
theorem integrable_stoppedHermitianCompletedHoldingResidual
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    Integrable (fun z =>
      stoppedValue (completedJumpCompensatedHermitianProduct i j F ω start) τ z -
        stoppedValue (hermitianHoldingDefectProcess i j F ω start) τ z)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  exact (integrable_stoppedCompensatedHermitianProduct i j F ω start hτ hfin htail).sub
    (integrable_stoppedHermitianHoldingDefectProcess i j F ω start hτ hfin htail)

/-- The optional mixed residual has the same mean as the compensated product;
the holding-defect contribution vanishes exactly. -/
theorem integral_stoppedHermitianCompletedHoldingResidual
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    (∫ z, stoppedValue (completedJumpCompensatedHermitianProduct i j F ω start) τ z -
        stoppedValue (hermitianHoldingDefectProcess i j F ω start) τ z
      ∂dynkinQuenchedClockSkeletonLaw ω start) =
    ∫ z, stoppedValue (completedJumpCompensatedHermitianProduct i j F ω start) τ z
      ∂dynkinQuenchedClockSkeletonLaw ω start := by
  rw [integral_sub
    (integrable_stoppedCompensatedHermitianProduct i j F ω start hτ hfin htail)
    (integrable_stoppedHermitianHoldingDefectProcess i j F ω start hτ hfin htail),
    integral_stoppedHermitianHoldingDefectProcess i j F ω start hτ hfin htail, sub_zero]

/-- First-arrival specialization on the original independent quenched law. -/
theorem integrable_hermitianHoldingDefectProcess_firstArrivalAfter
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Integrable (stoppedValue (hermitianHoldingDefectProcess i j F ω start)
      (firstArrivalAfter (s : ℝ))) (independentQuenchedLaw ω start) := by
  rw [independentQuenchedLaw_eq_dynkin]
  exact integrable_stoppedHermitianHoldingDefectProcess i j F ω start
    (isStoppingTime_firstArrivalAfter s.coe_nonneg)
    (firstArrivalAfter_ne_top_ae ω start s) (summable_tail_firstArrivalAfter ω start s)

/-- The first-arrival mixed holding defect integrates to zero. -/
theorem integral_hermitianHoldingDefectProcess_firstArrivalAfter
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    (∫ z, stoppedValue (hermitianHoldingDefectProcess i j F ω start)
      (firstArrivalAfter (s : ℝ)) z ∂independentQuenchedLaw ω start) = 0 := by
  rw [independentQuenchedLaw_eq_dynkin]
  exact integral_stoppedHermitianHoldingDefectProcess i j F ω start
    (isStoppingTime_firstArrivalAfter s.coe_nonneg)
    (firstArrivalAfter_ne_top_ae ω start s) (summable_tail_firstArrivalAfter ω start s)

/-- The mixed holding defect sampled at first arrivals is strongly adapted to
the completed-arrival real-time filtration. -/
theorem stronglyAdapted_stoppedHermitianHoldingDefectProcess
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    StronglyAdapted completedArrivalRealTimeFiltration
      (fun s => stoppedValue (hermitianHoldingDefectProcess i j F ω start)
        (firstArrivalAfter (s : ℝ))) := by
  intro s
  exact (measurable_stoppedValue
    (martingale_hermitianHoldingDefectProcess
      i j F ω start).stronglyAdapted.isStronglyProgressive_of_discrete
    (isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity))).stronglyMeasurable

/-- Fixed-time integrability of the actual completed/holding residual. -/
theorem integrable_hermitianCompletedHoldingResidual
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Integrable (hermitianCompletedHoldingResidual i j F ω start s)
      (independentQuenchedLaw ω start) := by
  exact (integrable_stoppedCompensatedHermitianProduct_firstArrivalAfter
    i j F ω start s).sub
      (integrable_hermitianHoldingDefectProcess_firstArrivalAfter i j F ω start s)

/-- The completed/holding residual is strongly adapted on every real time. -/
theorem stronglyAdapted_hermitianCompletedHoldingResidual
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    StronglyAdapted completedArrivalRealTimeFiltration
      (hermitianCompletedHoldingResidual i j F ω start) := by
  exact (stronglyAdapted_stoppedCompensatedHermitianProduct i j F ω start).sub
    (stronglyAdapted_stoppedHermitianHoldingDefectProcess i j F ω start)

/-- Real-line extension of the nonnegative-time residual, constant on negative
times.  This extension changes nothing at a nonnegative physical time. -/
noncomputable def hermitianCompletedHoldingResidualReal
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) (z : QuenchedSpace) : ℂ :=
  hermitianCompletedHoldingResidual i j F ω start s.toNNReal z

@[simp] theorem hermitianCompletedHoldingResidualReal_coe
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) :
    hermitianCompletedHoldingResidualReal i j F ω start (s : ℝ) z =
      hermitianCompletedHoldingResidual i j F ω start s z := by
  simp [hermitianCompletedHoldingResidualReal]

private lemma untopA_natCast' (k : ℕ) : (↑k : WithTop ℕ).untopA = k := by
  rw [WithTop.untopA_eq_untop (WithTop.natCast_ne_top k)]
  simp [WithTop.untop]

private lemma stoppedValue_firstArrival_eq_good
    {E : Type*} (f : ℕ → QuenchedSpace → E)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) (s : ℝ≥0) :
    stoppedValue f (firstArrivalAfter (s : ℝ)) z =
      f ((goodJumpClock z.1 hg).count (s : ℝ) + 1) z := by
  change f ((firstArrivalAfter (s : ℝ) z).untopA) z = _
  rw [firstArrivalAfter_eq_canonicalCount_add_one z hg s,
    ClockBridge.canonical_count_eq_goodJumpClock_count z.1 hg s, untopA_natCast']

private lemma goodCount_toNNReal
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) (s : ℝ) :
    (goodJumpClock z.1 hg).count ((s.toNNReal : ℝ≥0) : ℝ) =
      (goodJumpClock z.1 hg).count s := by
  by_cases hs : 0 ≤ s
  · rw [Real.coe_toNNReal s hs]
  · have hs0 : s ≤ 0 := (lt_of_not_ge hs).le
    rw [Real.toNNReal_of_nonpos hs0]
    simp only [NNReal.coe_zero]
    rw [((goodJumpClock z.1 hg).count_eq_zero_iff (0 : ℝ)).2
      (goodJumpClock z.1 hg).first_pos]
    exact ((goodJumpClock z.1 hg).count_eq_zero_iff s).2
      ((lt_of_not_ge hs).trans (goodJumpClock z.1 hg).first_pos) |>.symm

private lemma stoppedValue_realFirstArrival_eq_good
    {E : Type*} (f : ℕ → QuenchedSpace → E)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) (s : ℝ) :
    stoppedValue f (firstArrivalAfter ((s.toNNReal : ℝ≥0) : ℝ)) z =
      f ((goodJumpClock z.1 hg).count s + 1) z := by
  rw [stoppedValue_firstArrival_eq_good f z hg s.toNNReal, goodCount_toNNReal z hg s]

/-- First-arrival sampling is literally the good clock's `count + 1` sampling
for both components of the mixed residual. -/
theorem hermitianCompletedHoldingResidual_eq_good_count
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) (s : ℝ≥0) :
    hermitianCompletedHoldingResidual i j F ω start s z =
      completedJumpCompensatedHermitianProduct i j F ω start
        ((goodJumpClock z.1 hg).count (s : ℝ) + 1) z -
      hermitianHoldingDefectProcess i j F ω start
        ((goodJumpClock z.1 hg).count (s : ℝ) + 1) z := by
  unfold hermitianCompletedHoldingResidual
  rw [stoppedValue_firstArrival_eq_good _ z hg s,
    stoppedValue_firstArrival_eq_good _ z hg s]

/-- Every good clock gives a cadlag real-indexed representative of the mixed
completed/holding residual. -/
theorem isCadlagPath_hermitianCompletedHoldingResidualReal_of_good
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) :
    JumpClock.IsCadlagPath
      (fun s => hermitianCompletedHoldingResidualReal i j F ω start s z) := by
  let c := goodJumpClock z.1 hg
  have hQ := c.isCadlagPath_subordinate
    (fun n => completedJumpCompensatedHermitianProduct i j F ω start (n + 1) z)
  have hH := c.isCadlagPath_subordinate
    (fun n => hermitianHoldingDefectProcess i j F ω start (n + 1) z)
  simpa only [hermitianCompletedHoldingResidualReal,
    hermitianCompletedHoldingResidual, stoppedValue_realFirstArrival_eq_good _ z hg]
    using hQ.sub hH

/-- One common AE event supports both all-time cadlag regularity and the exact
actual two-axis product decomposition.  The current-jump occupation and every
unfinished self/cross residue remain on the right-hand side. -/
theorem ae_cadlag_and_realizedHermitianProduct_decomposition
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      JumpClock.IsCadlagPath
        (fun s => hermitianCompletedHoldingResidualReal i j F ω start s z) ∧
      ∀ s : ℝ≥0,
        realizedCorrectedVectorProcess F ω start s z i *
            conj (realizedCorrectedVectorProcess F ω start s z j) =
          fixedTimeHermitianOccupation i j F ω start s z +
            hermitianCurrentResidueCorrection i j F ω start s z +
            hermitianCompletedHoldingResidual i j F ω start s z := by
  rw [independentQuenchedLaw_eq_dynkin]
  filter_upwards [ae_goodRateTwoGaps_dynkin ω start] with z hg
  refine ⟨isCadlagPath_hermitianCompletedHoldingResidualReal_of_good
    i j F ω start z hg, fun s => ?_⟩
  apply realizedHermitianProduct_eq_fixedOccupation_currentResidue_add_residual_of_good
    z hg i j F ω start (mem_quenchedStraddle_count z hg s.coe_nonneg)
  exact firstArrivalHermitianOccupation_eq_fixed_add_current_of_good z hg i j F ω start s

end

end SquareIce.FullPlaneWalk.CorrectedNaturalCommonOptionalRepresentative
