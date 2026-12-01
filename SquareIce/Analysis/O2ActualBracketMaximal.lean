/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

The discrete L2 argument integrates Mathlib's weak maximal inequality by
layer cake and finishes with Cauchy--Schwarz.  No external proof code is used.
-/
import SquareIce.Probability.TiledCorrectorForwardCompletedBracket
import SquareIce.Probability.TiledCorrectorBackwardTrajectory
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Order.PartialSups

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Finite-skeleton L2 maximal control of the qfb bracket

The running maximum of the norm of a real discrete martingale is controlled by
four times its terminal second moment.  Applied to the actual qfb completed
process, the terminal compensated-square identity replaces that moment by the
literal cumulative qfb bracket.  No continuous-time supremum, unfinished
straddle estimate, or full `qcur` estimate is asserted here.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.Analysis.O2ActualBracketMaximal

noncomputable section

/-- The norm of a Banach-valued martingale is a real submartingale. -/
theorem submartingale_norm_of_martingale
    {Ω ι E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝒢 : Filtration ι m0} {X : ι → Ω → E} (hX : Martingale X 𝒢 μ) :
    Submartingale (fun t z => ‖X t z‖) 𝒢 μ := by
  refine ⟨fun t => (hX.stronglyAdapted t).norm, fun s t hst => ?_,
    fun t => (hX.integrable t).norm⟩
  filter_upwards [hX.condExp_ae_eq hst, norm_condExp_le (m := 𝒢 s) (X t)] with z he hle
  simpa only [he] using hle

/-- Discrete Doob L2 by integrating the weak maximal inequality with the
layer-cake formula, then applying Cauchy--Schwarz. -/
theorem integral_sq_partialSups_norm_le_four_of_martingale
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM : Martingale M 𝒢 μ) (hM2 : ∀ k, MemLp (M k) 2 μ) (N : ℕ) :
    ∫ z, (partialSups (fun k z => ‖M k z‖) N z) ^ 2 ∂μ ≤
      4 * ∫ z, (M N z) ^ 2 ∂μ := by
  let R : Ω → ℝ := partialSups (fun k z => ‖M k z‖) N
  let Y : Ω → ℝ := fun z => ‖M N z‖
  have hsub : Submartingale (fun k z => ‖M k z‖) 𝒢 μ :=
    submartingale_norm_of_martingale hM
  have hRm : Measurable R := by
    dsimp only [R]
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (fun _ ha _ hb => ha.sup hb)
      (fun k _ => ((hsub.stronglyAdapted k).mono (𝒢.le k)).measurable)
  have hYm : Measurable Y := ((hsub.stronglyAdapted N).mono (𝒢.le N)).measurable
  have hR0 (z : Ω) : 0 ≤ R z :=
    (norm_nonneg (M 0 z)).trans (le_partialSups_of_le (fun k z => ‖M k z‖) (Nat.zero_le N) z)
  have hRLp : MemLp R 2 μ := by
    dsimp only [R]
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (p := fun g => MemLp g 2 μ)
      (fun _ ha _ hb => ha.sup hb) (fun k _hk => (hM2 k).norm)
  have hYLp : MemLp Y 2 μ := (hM2 N).norm
  have hps (z : Ω) : R z = (Finset.range (N + 1)).sup'
      Finset.nonempty_range_add_one (fun k => ‖M k z‖) := by
    change (partialSups (fun k z => ‖M k z‖) N) z = _
    rw [partialSups_eq_sup'_range, Finset.sup'_apply]
  let w : Ω → ℝ≥0∞ := fun z => ENNReal.ofReal (Y z)
  let ν : Measure Ω := μ.withDensity w
  have hwm : Measurable w := hYm.ennreal_ofReal
  have hRme : Measurable (fun z => ENNReal.ofReal (R z)) := hRm.ennreal_ofReal
  have hdensity (t : ℝ) :
      ENNReal.ofReal (∫ z in {z | t ≤ R z}, Y z ∂μ) = ν {z | t ≤ R z} := by
    rw [ofReal_integral_eq_lintegral_ofReal (hYLp.integrable (by norm_num)).integrableOn
      (ae_of_all _ fun z => norm_nonneg (M N z))]
    exact (withDensity_apply w
      (measurableSet_le measurable_const hRm)).symm
  have hlayerR := lintegral_comp_eq_lintegral_meas_le_mul μ
    (f := R) (g := fun t : ℝ => t) (ae_of_all _ hR0) hRm.aemeasurable
    (fun _ _ => intervalIntegral.intervalIntegrable_id) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact ht.le)
  have hlayerY := lintegral_eq_lintegral_meas_le ν
    (f := R) (ae_of_all _ hR0) hRm.aemeasurable
  have htail : (∫⁻ t in Set.Ioi 0, μ {z | t ≤ R z} * ENNReal.ofReal t) ≤
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (∫ z in {z | t ≤ R z}, Y z ∂μ) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    let ε : ℝ≥0 := ⟨t, ht.le⟩
    have hmax := maximal_ineq hsub (fun n z => norm_nonneg (M n z)) (ε := ε) N
    rw [← ENNReal.ofReal_coe_nnreal] at hmax
    simp_rw [← hps] at hmax
    change ENNReal.ofReal t * μ {z | t ≤ R z} ≤
      ENNReal.ofReal (∫ z in {z | t ≤ R z}, Y z ∂μ) at hmax
    simpa [mul_comm] using hmax
  have hmain : (∫⁻ z, ENNReal.ofReal (R z ^ 2 / 2) ∂μ) ≤
      ∫⁻ z, ENNReal.ofReal (Y z * R z) ∂μ := by
    calc
      _ = ∫⁻ t in Set.Ioi 0, μ {z | t ≤ R z} * ENNReal.ofReal t := by
        simpa [integral_id] using hlayerR
      _ ≤ _ := htail
      _ = ∫⁻ _t in Set.Ioi 0, ν {z | _t ≤ R z} := by
        apply lintegral_congr_ae
        filter_upwards with t
        rw [hdensity]
      _ = ∫⁻ z, ENNReal.ofReal (R z) ∂ν := hlayerY.symm
      _ = _ := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hwm hRme]
        apply lintegral_congr
        intro z
        simp only [Pi.mul_apply, w]
        rw [← ENNReal.ofReal_mul (norm_nonneg (M N z))]
  have hYR : Integrable (fun z => Y z * R z) μ := hYLp.integrable_mul hRLp
  have hreal : (∫ z, R z ^ 2 / 2 ∂μ) ≤ ∫ z, Y z * R z ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hRLp.integrable_sq.div_const 2)
      (ae_of_all _ fun z => by positivity),
      ← ofReal_integral_eq_lintegral_ofReal hYR
      (ae_of_all _ fun z => mul_nonneg (norm_nonneg _) (hR0 z))] at hmain
    exact (ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun z => mul_nonneg (norm_nonneg _) (hR0 z))).mp hmain
  have hcs : (∫ z, Y z * R z ∂μ) ≤
      Real.sqrt (∫ z, Y z ^ 2 ∂μ) * Real.sqrt (∫ z, R z ^ 2 ∂μ) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
      (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
      (f := Y) (g := R) (ae_of_all _ fun z => norm_nonneg _)
      (ae_of_all _ hR0) (by simpa using hYLp) (by simpa using hRLp)
    norm_num [Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at h
    exact h
  let A : ℝ := ∫ z, R z ^ 2 ∂μ
  let B : ℝ := ∫ z, Y z ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun z => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun z => sq_nonneg _
  rw [integral_div] at hreal
  change A / 2 ≤ ∫ z, Y z * R z ∂μ at hreal
  change (∫ z, Y z * R z ∂μ) ≤ Real.sqrt B * Real.sqrt A at hcs
  have hroot : 0 ≤ Real.sqrt B * Real.sqrt A := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsquare : (Real.sqrt B * Real.sqrt A) ^ 2 = B * A := by
    rw [mul_pow, Real.sq_sqrt hB, Real.sq_sqrt hA]
  have htarget : A ≤ 4 * B := by
    by_cases hAz : A = 0
    · rw [hAz]
      positivity
    · have hApos : 0 < A := hA.lt_of_ne' hAz
      have hbound : (A / 2) ^ 2 ≤ (Real.sqrt B * Real.sqrt A) ^ 2 := by
        apply (sq_le_sq₀ (by positivity) hroot).2
        exact hreal.trans hcs
      rw [hsquare] at hbound
      nlinarith [sq_nonneg A, sq_nonneg B]
  dsimp only [A, B] at htarget
  simpa only [Y, R, Real.norm_eq_abs, sq_abs] using htarget

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Unconditional second moment of the initial adjoint qfb innovation. -/
def qfbBackwardInitialSecondMoment (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) : ℝ :=
  ∫ z, (qfbBackwardRawInnovation U V a start z 0) ^ 2
    ∂qfbAdjointClockSkeletonLaw U a start

/-- The initial adjoint energy is exactly half the initial backward bracket
density. -/
theorem qfbBackwardInitialSecondMoment_eq_half (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) :
    qfbBackwardInitialSecondMoment U V a start =
      qfbBackwardBracketDensity U V (jointTranslate U start a) / 2 := by
  let P := qfbAdjointClockSkeletonLaw U a start
  have heval : P.map (fun z : (ℕ → ℝ) × (ℕ → Choice) => (z.1 0, z.2 0)) =
      (expMeasure (2 : ℝ)).prod
        (qfbAdjointChoicePMF U (jointTranslate U start a)).toMeasure := by
    change (dynkinRateTwoGapLaw.prod (qfbAdjointSkeletonLaw U a start)).map
      (Prod.map (fun T : ℕ → ℝ => T 0) (fun C : ℕ → Choice => C 0)) = _
    rw [← Measure.map_prod_map dynkinRateTwoGapLaw (qfbAdjointSkeletonLaw U a start)
      (measurable_pi_apply 0) (measurable_pi_apply 0),
      (hasLaw_dynkinRateTwoGapLaw_apply 0).map_eq, qfbAdjointSkeletonLaw_map_zero]
  have hm : StronglyMeasurable (qfbBackwardCompletedInnovation U V
      (jointTranslate U start a)) := by
    unfold qfbBackwardCompletedInnovation
    apply StronglyMeasurable.add
    · exact ((measurable_of_countable (fun c : Choice =>
        qfbSignedJump V (jointTranslate U start a) c -
          qfbBackwardCompensator U V (jointTranslate U start a) / 2)).comp
          measurable_snd).stronglyMeasurable
    · exact (((measurable_const.sub measurable_id).comp
        measurable_fst).stronglyMeasurable).mul stronglyMeasurable_const
  have hHm : StronglyMeasurable (fun y =>
      (qfbBackwardCompletedInnovation U V (jointTranslate U start a) y) ^ 2) :=
    hm.measurable.pow_const 2 |>.stronglyMeasurable
  change (∫ z : (ℕ → ℝ) × (ℕ → Choice),
    (qfbBackwardCompletedInnovation U V (jointTranslate U start a)
      (z.1 0, z.2 0)) ^ 2 ∂P) = _
  rw [← integral_map (by fun_prop) hHm.aestronglyMeasurable, heval]
  exact integral_qfbBackwardCompletedInnovation_sq U V (jointTranslate U start a)

/-- Predictable backward qfb second-moment increment, including the separate
initial unconditional energy. -/
def qfbBackwardCompletedBracketDensity (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) : ℕ → QuenchedSpace → ℝ
  | 0, _ => qfbBackwardInitialSecondMoment U V a start
  | k + 1, z => qfbBackwardBracketDensity U V
      (tiledSkeletonState U a start (prefixChoices (completedJumpPrefix k z).2)
        (k + 1)) / 2

/-- Cumulative completed-prefix bracket of the adjoint qfb process. -/
def qfbBackwardCumulativeBracket (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) : QuenchedSpace → ℝ :=
  ∑ k ∈ Finset.range N, qfbBackwardCompletedBracketDensity U V a start k

@[simp] theorem qfbBackwardCumulativeBracket_zero (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace) :
    qfbBackwardCumulativeBracket U V a start 0 z = 0 := by
  simp [qfbBackwardCumulativeBracket]

theorem qfbBackwardCumulativeBracket_succ (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) (z : QuenchedSpace) :
    qfbBackwardCumulativeBracket U V a start (N + 1) z =
      qfbBackwardCumulativeBracket U V a start N z +
        qfbBackwardCompletedBracketDensity U V a start N z := by
  simp [qfbBackwardCumulativeBracket, Finset.sum_range_succ]

/-- Every backward bracket increment is nonnegative. -/
theorem qfbBackwardCompletedBracketDensity_nonneg (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) (z : QuenchedSpace) :
    0 ≤ qfbBackwardCompletedBracketDensity U V a start N z := by
  cases N with
  | zero => exact integral_nonneg fun z => sq_nonneg _
  | succ k => exact div_nonneg (qfbBackwardBracketDensity_nonneg U V _) (by norm_num)

/-- Integrability of the backward bracket increments follows from their literal
conditional second-moment identification. -/
theorem integrable_qfbBackwardCompletedBracketDensity (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ} (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    Integrable (qfbBackwardCompletedBracketDensity U V a start N)
      (qfbAdjointClockSkeletonLaw U a start) := by
  cases N with
  | zero => exact integrable_const _
  | succ k =>
      exact integrable_condExp.congr
        (condExp_qfbBackwardRawInnovation_sq_succ U V hV hB a start k)

/-- Finite cumulative backward brackets are integrable. -/
theorem integrable_qfbBackwardCumulativeBracket (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ} (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    Integrable (qfbBackwardCumulativeBracket U V a start N)
      (qfbAdjointClockSkeletonLaw U a start) := by
  unfold qfbBackwardCumulativeBracket
  exact integrable_finsetSum' _ fun k _ =>
    integrable_qfbBackwardCompletedBracketDensity U V hV hB a start k

/-- Square integrability of every finite adjoint qfb process. -/
theorem memLp_qfbBackwardRawProcess (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ} (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    MemLp (qfbBackwardRawProcess U V a start N) 2
      (qfbAdjointClockSkeletonLaw U a start) := by
  unfold qfbBackwardRawProcess
  apply memLp_finsetSum (Finset.range N) (p := 2)
  intro k _hk
  exact memLp_qfbBackwardRawInnovation U V hV hB a start k

/-- One-step conditional second-moment update of the adjoint qfb process. -/
theorem condExp_qfbBackwardRawProcess_sq_succ (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ} (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    (qfbAdjointClockSkeletonLaw U a start)[
      fun z => (qfbBackwardRawProcess U V a start (k + 2) z) ^ 2 |
        completedJumpFiltration (k + 1)] =ᵐ[qfbAdjointClockSkeletonLaw U a start]
      fun z => (qfbBackwardRawProcess U V a start (k + 1) z) ^ 2 +
        qfbBackwardCompletedBracketDensity U V a start (k + 1) z := by
  let P := qfbAdjointClockSkeletonLaw U a start
  let m : MeasurableSpace QuenchedSpace := completedJumpFiltration (k + 1)
  let M := qfbBackwardRawProcess U V a start (k + 1)
  let I := fun z : QuenchedSpace => qfbBackwardRawInnovation U V a start z (k + 1)
  have hdecomp (z : QuenchedSpace) :
      qfbBackwardRawProcess U V a start (k + 2) z = M z + I z := by
    simp [M, I, qfbBackwardRawProcess, Finset.sum_range_succ]
  have hM_m : StronglyMeasurable[m] M := adapted_qfbBackwardRawProcess U V a start (k + 1)
  have hM : MemLp M 2 P := memLp_qfbBackwardRawProcess U V hV hB a start (k + 1)
  have hI : MemLp I 2 P := memLp_qfbBackwardRawInnovation U V hV hB a start (k + 1)
  have hM2 : Integrable (fun z => (M z) ^ 2) P := hM.integrable_sq
  have hI2 : Integrable (fun z => (I z) ^ 2) P := hI.integrable_sq
  have hQ : Integrable (fun z => M z * I z) P := hM.integrable_mul hI
  have hIint : Integrable I P := hI.integrable one_le_two
  have hIzero : P[I | m] =ᵐ[P] 0 :=
    condExp_qfbBackwardRawInnovation_succ U V hV hB a start k
  have hpull := condExp_bilin_of_stronglyMeasurable_left
    (ContinuousLinearMap.mul ℝ ℝ) hM_m hQ hIint
  have hQzero : P[fun z => M z * I z | m] =ᵐ[P] 0 := by
    filter_upwards [hpull, hIzero] with z hz hIz
    change P[fun z => M z * I z | m] z = 0
    calc
      _ = M z * P[I | m] z := hz
      _ = 0 := by rw [hIz]; simp
  have hcrossInt : Integrable (fun z => 2 * (M z * I z)) P := hQ.const_mul 2
  have hcrossZero : P[fun z => 2 * (M z * I z) | m] =ᵐ[P] 0 := by
    have hsmul := condExp_smul (2 : ℝ) (fun z => M z * I z) m (μ := P)
    filter_upwards [hsmul, hQzero] with z hz hQz
    simp only [Pi.smul_apply, smul_eq_mul] at hz
    have heq : (fun z => 2 * (M z * I z)) = (2 : ℝ) • (fun z => M z * I z) := by
      funext w
      simp
    rw [heq, hz, hQz]
    simp
  have hMself : P[fun z => (M z) ^ 2 | m] = (fun z => (M z) ^ 2) :=
    condExp_of_stronglyMeasurable (completedJumpFiltration.le (k + 1)) (hM_m.pow 2) hM2
  have hISecond : P[fun z => (I z) ^ 2 | m] =ᵐ[P]
      qfbBackwardCompletedBracketDensity U V a start (k + 1) :=
    condExp_qfbBackwardRawInnovation_sq_succ U V hV hB a start k
  have haddOuter := condExp_add (μ := P) (hM2.add hI2) hcrossInt m
  have haddInner := condExp_add (μ := P) hM2 hI2 m
  change P[fun z => (qfbBackwardRawProcess U V a start (k + 2) z) ^ 2 | m] =ᵐ[P]
    fun z => (M z) ^ 2 + qfbBackwardCompletedBracketDensity U V a start (k + 1) z
  rw [show (fun z => (qfbBackwardRawProcess U V a start (k + 2) z) ^ 2) =
    (fun z => (M z) ^ 2 + (I z) ^ 2 + 2 * (M z * I z)) from funext fun z => by
      rw [hdecomp]
      ring]
  filter_upwards [haddOuter, haddInner, hISecond, hcrossZero] with z hout hin hI2z hcz
  simp only [Pi.add_apply] at hout hin ⊢
  change P[((fun z => (M z) ^ 2) + (fun z => (I z) ^ 2)) +
    (fun z => 2 * (M z * I z)) | m] z = _
  rw [hout, hin, hI2z, hcz, hMself]
  simp

/-- Unconditional second-moment recursion for the adjoint qfb process. -/
theorem integral_qfbBackwardRawProcess_sq_succ (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ} (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    (∫ z, (qfbBackwardRawProcess U V a start (N + 1) z) ^ 2
      ∂qfbAdjointClockSkeletonLaw U a start) =
    (∫ z, (qfbBackwardRawProcess U V a start N z) ^ 2
      ∂qfbAdjointClockSkeletonLaw U a start) +
      ∫ z, qfbBackwardCompletedBracketDensity U V a start N z
        ∂qfbAdjointClockSkeletonLaw U a start := by
  let P := qfbAdjointClockSkeletonLaw U a start
  cases N with
  | zero =>
      simp [qfbBackwardRawProcess, qfbBackwardCompletedBracketDensity,
        qfbBackwardInitialSecondMoment]
  | succ k =>
      have hstep := condExp_qfbBackwardRawProcess_sq_succ U V hV hB a start k
      calc
        _ = ∫ z, P[fun w => (qfbBackwardRawProcess U V a start (k + 2) w) ^ 2 |
            completedJumpFiltration (k + 1)] z ∂P :=
          (integral_condExp (completedJumpFiltration.le (k + 1))).symm
        _ = ∫ z, ((qfbBackwardRawProcess U V a start (k + 1) z) ^ 2 +
            qfbBackwardCompletedBracketDensity U V a start (k + 1) z) ∂P :=
          integral_congr_ae hstep
        _ = _ := integral_add
          (memLp_qfbBackwardRawProcess U V hV hB a start (k + 1)).integrable_sq
          (integrable_qfbBackwardCompletedBracketDensity U V hV hB a start (k + 1))

/-- The finite adjoint qfb second moment is exactly its cumulative backward
bracket. -/
theorem integral_qfbBackwardRawProcess_sq_eq_cumulativeBracket (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ} (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    (∫ z, (qfbBackwardRawProcess U V a start N z) ^ 2
      ∂qfbAdjointClockSkeletonLaw U a start) =
      ∫ z, qfbBackwardCumulativeBracket U V a start N z
        ∂qfbAdjointClockSkeletonLaw U a start := by
  let P := qfbAdjointClockSkeletonLaw U a start
  induction N with
  | zero => simp [qfbBackwardRawProcess]
  | succ N ih =>
      calc
        _ = (∫ z, (qfbBackwardRawProcess U V a start N z) ^ 2 ∂P) +
            ∫ z, qfbBackwardCompletedBracketDensity U V a start N z ∂P :=
          integral_qfbBackwardRawProcess_sq_succ U V hV hB a start N
        _ = (∫ z, qfbBackwardCumulativeBracket U V a start N z ∂P) +
            ∫ z, qfbBackwardCompletedBracketDensity U V a start N z ∂P := by rw [ih]
        _ = ∫ z, (qfbBackwardCumulativeBracket U V a start N z +
            qfbBackwardCompletedBracketDensity U V a start N z) ∂P :=
          (integral_add (integrable_qfbBackwardCumulativeBracket U V hV hB a start N)
            (integrable_qfbBackwardCompletedBracketDensity U V hV hB a start N)).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with z
          rw [qfbBackwardCumulativeBracket_succ]

/-- **Adjoint qfb finite-skeleton maximal bracket comparison.** -/
theorem integral_sq_partialSups_qfbBackwardRawProcess_le_four_bracket (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ} (hB : ∀ i a, |V i a| ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    (∫ z, (partialSups (fun k z => ‖qfbBackwardRawProcess U V a start k z‖) N z) ^ 2
      ∂qfbAdjointClockSkeletonLaw U a start) ≤
      4 * ∫ z, qfbBackwardCumulativeBracket U V a start N z
        ∂qfbAdjointClockSkeletonLaw U a start := by
  rw [← integral_qfbBackwardRawProcess_sq_eq_cumulativeBracket U V hV hB a start N]
  exact integral_sq_partialSups_norm_le_four_of_martingale
    (martingale_qfbBackwardRawProcess U V hV hB a start)
    (fun k => memLp_qfbBackwardRawProcess U V hV hB a start k) N

/-- The finite completed-prefix qfb second moment is exactly its cumulative
bracket.  This is the finite-horizon consequence of the accepted compensated
square martingale. -/
theorem integral_qfbRawCompletedProcess_sq_eq_cumulativeBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    (∫ z, (qfbRawCompletedProcess V a start N z) ^ 2
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) =
      ∫ z, qfbCumulativeBracket V a start N z ∂dynkinQuenchedClockSkeletonLaw a.1 start := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  have hmart := martingale_qfbCompensatedSquare V hB a start
  have heq := hmart.setIntegral_eq (μ := P) (show 0 ≤ N by omega)
    (show MeasurableSet[completedJumpFiltration 0] (Set.univ : Set QuenchedSpace) from
      MeasurableSet.univ)
  simp only [Measure.restrict_univ] at heq
  have hzero : (∫ z, qfbCompensatedSquare V a start N z ∂P) = 0 := by
    calc
      _ = ∫ z, qfbCompensatedSquare V a start 0 z ∂P := heq.symm
      _ = 0 := by simp [qfbCompensatedSquare_zero, P]
  have hsq : Integrable (fun z => (qfbRawCompletedProcess V a start N z) ^ 2) P :=
    (memLp_qfbRawCompletedProcess V hB a start N).integrable_sq
  have hbr : Integrable (qfbCumulativeBracket V a start N) P :=
    integrable_qfbCumulativeBracket V hB a start N
  change (∫ z, ((qfbRawCompletedProcess V a start N z) ^ 2 -
    qfbCumulativeBracket V a start N z) ∂P) = 0 at hzero
  rw [integral_sub hsq hbr] at hzero
  exact sub_eq_zero.mp hzero

/-- **Actual qfb finite-skeleton maximal bracket comparison.**  The running
maximum is over completed arrivals `0, ..., N`; its second moment is at most
four times the literal cumulative qfb bracket. -/
theorem integral_sq_partialSups_qfbRawCompletedProcess_le_four_bracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    (∫ z, (partialSups (fun k z => ‖qfbRawCompletedProcess V a start k z‖) N z) ^ 2
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
      4 * ∫ z, qfbCumulativeBracket V a start N z ∂dynkinQuenchedClockSkeletonLaw a.1 start := by
  rw [← integral_qfbRawCompletedProcess_sq_eq_cumulativeBracket V hB a start N]
  exact integral_sq_partialSups_norm_le_four_of_martingale
    (martingale_qfbRawCompletedProcess V hB a start)
    (fun k => memLp_qfbRawCompletedProcess V hB a start k) N

/-- Stopping-time form of the forward finite-skeleton maximal comparison.  The
truncated stopped process and bracket are the accepted pathwise objects; no
finite-tail assumption is needed at a fixed natural truncation. -/
theorem integral_sq_partialSups_qfbStoppedRawProcess_le_four_stoppedBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℕ} (hτ : IsStoppingTime completedJumpFiltration τ)
    (N : ℕ) :
    (∫ z, (partialSups (fun k z => ‖qfbStoppedRawProcess V a start τ k z‖) N z) ^ 2
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
      4 * ∫ z, qfbStoppedBracket V a start τ N z
        ∂dynkinQuenchedClockSkeletonLaw a.1 start := by
  rw [← integral_qfbStoppedRawProcess_sq V hB a start hτ N]
  exact integral_sq_partialSups_norm_le_four_of_martingale
    (CompletedArrival.OptionalL2.martingale_stoppedProcess_real
      (martingale_qfbRawCompletedProcess V hB a start) hτ)
    (fun k => memLp_stoppedProcess hτ (memLp_qfbRawCompletedProcess V hB a start) k) N

end

end SquareIce.Analysis.O2ActualBracketMaximal
