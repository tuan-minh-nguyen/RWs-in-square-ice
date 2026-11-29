/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorForwardCompletedBracket
import SquareIce.Probability.TiledCorrectorForwardRealTimeDefect
import SquareIce.Probability.TiledCorrectorForwardBackwardResidualIntegrability
import SquareIce.Probability.CanonicalJumpCondition

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# Fixed-time occupation bracket for the forward qfb residual

The stopped completed-prefix bracket is converted to genuine fixed-time
physical occupation by the centered completed-holding defect. That defect is
a martingale on the original completed-arrival filtration and has zero stopped
mean at the first arrival after a fixed time. No backward law is constructed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Centered holding times multiplied by the qfb predictable increment. -/
def qfbHoldingBracketDefectIncrement {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ)
    (z : QuenchedSpace) : ℝ :=
  centeredHoldingReal (z.1 k) * qfbCompletedBracketDensity V a start k z

lemma integrable_qfbHoldingBracketDefectIncrement {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    Integrable (qfbHoldingBracketDefectIncrement V a start k)
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  have hlaw : HasLaw (fun z : QuenchedSpace => z.1 k) (expMeasure (2 : ℝ)) P :=
    hasLaw_quenchedGap a.1 start k
  have hφ : Integrable (fun z : QuenchedSpace => centeredHoldingReal (z.1 k)) P := by
    exact ((hlaw.measurePreserving ((measurable_pi_apply k).comp measurable_fst)).integrable_comp
      measurable_centeredHoldingReal.aestronglyMeasurable).2 integrable_centeredHoldingReal
  have hd := (stronglyMeasurable_qfbCompletedBracketDensity V a start k).mono
    (completedJumpFiltration.le k)
  apply hφ.mul_bdd hd.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (qfbCompletedBracketDensity_nonneg V a start k z)]
  exact qfbCompletedBracketDensity_le_cap V hB a start k z

lemma stronglyMeasurable_qfbHoldingBracketDefectIncrement {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[completedJumpFiltration (k + 1)]
      (qfbHoldingBracketDefectIncrement V a start k) := by
  have hd := (stronglyMeasurable_qfbCompletedBracketDensity V a start k).mono
    (completedJumpFiltration.mono (Nat.le_succ k))
  cases k with
  | zero =>
      have hT0 : Measurable[Filtration.piLE 0 (X := fun _ : ℕ => ℝ)]
          (fun T : ℕ → ℝ => T 0) := measurable_eval_piLE 0 0 le_rfl
      have hEval : Measurable[(Filtration.piLE 0 (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE 0 (X := fun _ : ℕ => Choice))]
          (fun z : QuenchedSpace => z.1 0) :=
        hT0.comp (Measurable.of_comap_le le_sup_left)
      exact ((measurable_centeredHoldingReal.comp hEval).stronglyMeasurable).mul hd
  | succ j =>
      have hT0 : Measurable[Filtration.piLE (j + 1) (X := fun _ : ℕ => ℝ)]
          (fun T : ℕ → ℝ => T (j + 1)) := measurable_eval_piLE (j + 1) (j + 1) le_rfl
      have hEval : Measurable[(Filtration.piLE (j + 1) (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE (j + 1) (X := fun _ : ℕ => Choice))]
          (fun z : QuenchedSpace => z.1 (j + 1)) :=
        hT0.comp (Measurable.of_comap_le le_sup_left)
      exact ((measurable_centeredHoldingReal.comp hEval).stronglyMeasurable).mul hd

/-- Initial holding transform, using the original initial product law. -/
lemma integral_qfbInitialHoldingTransform {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (φ : ℝ → ℝ) (hφm : Measurable φ) :
    (∫ z, φ (z.1 0) * qfbInitialSecondMoment V a start
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) =
    qfbInitialSecondMoment V a start * ∫ r, φ r ∂expMeasure (2 : ℝ) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let Q := (expMeasure (2 : ℝ)).prod (choicePMF a.1 start).toMeasure
  let H : ℝ × Choice → ℝ := fun y => φ y.1 * qfbInitialSecondMoment V a start
  have hHm : StronglyMeasurable H :=
    ((hφm.comp measurable_fst).mul measurable_const).stronglyMeasurable
  have htransport := (hasLaw_initialHoldingChoice a.1 start).integral_comp
    (f := H) hHm.aestronglyMeasurable
  change (∫ z, H ((fun z : QuenchedSpace => (z.1 0, z.2 0)) z) ∂P) = _
  calc
    _ = ∫ y, H y ∂Q := htransport
    _ = (∫ y : ℝ × Choice, φ y.1 ∂Q) * qfbInitialSecondMoment V a start :=
      integral_mul_const _ _
    _ = (∫ r, φ r ∂expMeasure (2 : ℝ)) * qfbInitialSecondMoment V a start := by
      rw [integral_fun_fst, probReal_univ, one_smul]
    _ = _ := mul_comm _ _

/-- Conditional holding transform for a qfb successor increment. -/
lemma condExp_qfbNextHoldingTransform {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφi : Integrable φ (expMeasure (2 : ℝ)))
    (k : ℕ) :
    let P := dynkinQuenchedClockSkeletonLaw a.1 start
    P[fun z => φ (z.1 (k + 1)) * qfbNextBracketDensity V a start
        (completedJumpPrefix k z) |
      (Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
        (Filtration.piLE k (X := fun _ : ℕ => Choice))] =ᵐ[P]
    fun z => qfbNextBracketDensity V a start (completedJumpPrefix k z) *
      ∫ r, φ r ∂expMeasure (2 : ℝ) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let X := completedJumpPrefix k
  let Y := completedJumpNext k
  let H : (((j : Finset.Iic k) → ℝ) × ((j : Finset.Iic k) → Choice)) ×
      (ℝ × Choice) → ℝ := fun q => φ q.2.1 * qfbNextBracketDensity V a start q.1
  have hHm : Measurable H :=
    (hφm.comp measurable_snd.fst).mul
      ((measurable_qfbNextBracketDensity_aux V a start k).comp measurable_fst)
  have hfun : (fun z => φ (z.1 (k + 1)) *
      qfbNextBracketDensity V a start (completedJumpPrefix k z)) =
      fun z => H (X z, Y z) := rfl
  have hlaw : HasLaw (fun z : QuenchedSpace => z.1 (k + 1))
      (expMeasure (2 : ℝ)) P := hasLaw_quenchedGap a.1 start (k + 1)
  have hφP : Integrable (fun z : QuenchedSpace => φ (z.1 (k + 1))) P := by
    exact ((hlaw.measurePreserving ((measurable_pi_apply (k + 1)).comp measurable_fst)).integrable_comp
      hφm.aestronglyMeasurable).2 hφi
  have hdstrong : StronglyMeasurable (fun z =>
      qfbNextBracketDensity V a start (completedJumpPrefix k z)) :=
    (stronglyMeasurable_qfbCompletedBracketDensity V a start (k + 1)).mono
      (completedJumpFiltration.le (k + 1))
  have hdbound : ∀ᵐ z ∂P, ‖qfbNextBracketDensity V a start
      (completedJumpPrefix k z)‖ ≤ qfbBracketEnergyCap V B a start := by
    filter_upwards with z
    change ‖qfbCompletedBracketDensity V a start (k + 1) z‖ ≤ _
    rw [Real.norm_of_nonneg (qfbCompletedBracketDensity_nonneg V a start (k + 1) z)]
    exact qfbCompletedBracketDensity_le_cap V hB a start (k + 1) z
  have hfi : Integrable (fun z => H (X z, Y z)) P := by
    rw [← hfun]
    exact hφP.mul_bdd hdstrong.aestronglyMeasurable hdbound
  have hX : Measurable X := by unfold X completedJumpPrefix; fun_prop
  have hY : Measurable Y := by unfold Y completedJumpNext; fun_prop
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := P) (X := X) (Y := Y) (f := H) hX hY.aemeasurable
      hHm.stronglyMeasurable hfi
  have hdist : condDistrib Y X P =ᵐ[P.map X] completedJumpNextKernel a.1 start k :=
    condDistrib_completedJumpNext a.1 start k
  have hdist' : ∀ᵐ z ∂P, condDistrib Y X P (X z) =
      completedJumpNextKernel a.1 start k (X z) := ae_of_ae_map hX.aemeasurable hdist
  have hlocal (p : ((j : Finset.Iic k) → ℝ) × ((j : Finset.Iic k) → Choice)) :
      (∫ y, H (p, y) ∂completedJumpNextKernel a.1 start k p) =
        qfbNextBracketDensity V a start p * ∫ r, φ r ∂expMeasure (2 : ℝ) := by
    simp only [completedJumpNextKernel, Kernel.prod_apply, Kernel.const_apply,
      Kernel.prodMkLeft_apply, H]
    change (∫ y : ℝ × Choice, φ y.1 * qfbNextBracketDensity V a start p
      ∂(expMeasure (2 : ℝ)).prod (nextChoiceKernel a.1 start k p.2)) = _
    calc
      _ = (∫ y : ℝ × Choice, φ y.1
          ∂(expMeasure (2 : ℝ)).prod (nextChoiceKernel a.1 start k p.2)) *
          qfbNextBracketDensity V a start p := integral_mul_const _ _
      _ = (∫ r, φ r ∂expMeasure (2 : ℝ)) * qfbNextBracketDensity V a start p := by
        rw [integral_fun_fst, probReal_univ, one_smul]
      _ = _ := mul_comm _ _
  change P[fun z => φ (z.1 (k + 1)) *
    qfbNextBracketDensity V a start (completedJumpPrefix k z) |
    (Filtration.piLE k).prod (Filtration.piLE k)] =ᵐ[P] _
  rw [hfun, completedJumpPast_eq_comap_prefix]
  change P[fun z => H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[P] _
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk, hlocal]

lemma condExp_qfbHoldingBracketDefectIncrement {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    (dynkinQuenchedClockSkeletonLaw a.1 start)[
      qfbHoldingBracketDefectIncrement V a start k | completedJumpFiltration k]
      =ᵐ[dynkinQuenchedClockSkeletonLaw a.1 start] 0 := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  cases k with
  | zero =>
      have hcond := integral_qfbInitialHoldingTransform V a start centeredHoldingReal
        measurable_centeredHoldingReal
      change P[qfbHoldingBracketDefectIncrement V a start 0 | ⊥] =ᵐ[P] 0
      rw [condExp_bot]
      simp only [qfbHoldingBracketDefectIncrement, qfbCompletedBracketDensity] at hcond ⊢
      rw [hcond, integral_centeredHoldingReal, mul_zero]
      filter_upwards with z
      rfl
  | succ j =>
      have hcond := condExp_qfbNextHoldingTransform V hB a start centeredHoldingReal
        measurable_centeredHoldingReal integrable_centeredHoldingReal j
      change P[fun z => centeredHoldingReal (z.1 (j + 1)) *
        qfbNextBracketDensity V a start (completedJumpPrefix j z) |
        (Filtration.piLE j).prod (Filtration.piLE j)] =ᵐ[P] 0
      filter_upwards [hcond] with z hz
      simpa only [integral_centeredHoldingReal, mul_zero, Pi.zero_apply] using hz

lemma norm_qfbHoldingBracketDefectIncrement {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) (z : QuenchedSpace) :
    ‖qfbHoldingBracketDefectIncrement V a start k z‖ =
      |centeredHoldingReal (z.1 k)| * qfbCompletedBracketDensity V a start k z := by
  rw [qfbHoldingBracketDefectIncrement, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (qfbCompletedBracketDensity_nonneg V a start k z)]

lemma condExp_norm_qfbHoldingBracketDefectIncrement {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    (dynkinQuenchedClockSkeletonLaw a.1 start)[fun z =>
      ‖qfbHoldingBracketDefectIncrement V a start k z‖ | completedJumpFiltration k]
      =ᵐ[dynkinQuenchedClockSkeletonLaw a.1 start]
    fun z => qfbCompletedBracketDensity V a start k z *
      ∫ r, |centeredHoldingReal r| ∂expMeasure (2 : ℝ) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  have hφm : Measurable (fun r => |centeredHoldingReal r|) :=
    measurable_centeredHoldingReal.abs
  have hφi := integrable_abs_centeredHoldingReal
  simp_rw [norm_qfbHoldingBracketDefectIncrement]
  cases k with
  | zero =>
      change P[fun z => |centeredHoldingReal (z.1 0)| *
        qfbInitialSecondMoment V a start | ⊥] =ᵐ[P] _
      rw [condExp_bot]
      have hcond := integral_qfbInitialHoldingTransform V a start
        (fun r => |centeredHoldingReal r|) hφm
      filter_upwards with z
      exact hcond
  | succ j =>
      exact condExp_qfbNextHoldingTransform V hB a start
        (fun r => |centeredHoldingReal r|) hφm hφi j

/-- Cumulative qfb centered completed-holding defect. -/
def qfbHoldingBracketDefectProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (n : ℕ) :
    QuenchedSpace → ℝ :=
  ∑ k ∈ Finset.range n, qfbHoldingBracketDefectIncrement V a start k

lemma qfbHoldingBracketDefectProcess_succ {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (n : ℕ) (z : QuenchedSpace) :
    qfbHoldingBracketDefectProcess V a start (n + 1) z =
      qfbHoldingBracketDefectProcess V a start n z +
        qfbHoldingBracketDefectIncrement V a start n z := by
  simp [qfbHoldingBracketDefectProcess, Finset.sum_range_succ]

lemma adapted_qfbHoldingBracketDefectProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) :
    StronglyAdapted completedJumpFiltration (qfbHoldingBracketDefectProcess V a start) := by
  intro n
  unfold qfbHoldingBracketDefectProcess
  apply Finset.stronglyMeasurable_sum
  intro k hk
  apply (stronglyMeasurable_qfbHoldingBracketDefectIncrement V a start k).mono
  exact completedJumpFiltration.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))

lemma integrable_qfbHoldingBracketDefectProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (n : ℕ) :
    Integrable (qfbHoldingBracketDefectProcess V a start n)
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  unfold qfbHoldingBracketDefectProcess
  exact integrable_finsetSum' _ fun k _ =>
    integrable_qfbHoldingBracketDefectIncrement V hB a start k

/-- The cumulative centered completed-holding defect is a martingale. -/
theorem martingale_qfbHoldingBracketDefectProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) :
    Martingale (qfbHoldingBracketDefectProcess V a start) completedJumpFiltration
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  apply martingale_nat (adapted_qfbHoldingBracketDefectProcess V a start)
    (integrable_qfbHoldingBracketDefectProcess V hB a start)
  intro n
  have hadd := condExp_add (μ := P)
    (integrable_qfbHoldingBracketDefectProcess V hB a start n)
    (integrable_qfbHoldingBracketDefectIncrement V hB a start n) (completedJumpFiltration n)
  have hself := condExp_of_stronglyMeasurable (completedJumpFiltration.le n)
    (adapted_qfbHoldingBracketDefectProcess V a start n)
    (integrable_qfbHoldingBracketDefectProcess V hB a start n)
  have hzero := condExp_qfbHoldingBracketDefectIncrement V hB a start n
  apply EventuallyEq.symm
  filter_upwards [hadd, hzero] with z hzadd hzzero
  change P[qfbHoldingBracketDefectProcess V a start (n + 1) |
    completedJumpFiltration n] z = qfbHoldingBracketDefectProcess V a start n z
  rw [show qfbHoldingBracketDefectProcess V a start (n + 1) =
    qfbHoldingBracketDefectProcess V a start n +
      qfbHoldingBracketDefectIncrement V a start n from
        funext (qfbHoldingBracketDefectProcess_succ V a start n)]
  rw [hzadd]
  simp only [Pi.add_apply]
  rw [hself, hzzero]
  simp

/-- Uniform conditional stopped-variation constant for the qfb defect. -/
def qfbHoldingBracketDefectL1Bound {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (B : ℝ)
    (a : Environment × GridOffset U) (start : Lattice) : ℝ :=
  qfbBracketEnergyCap V B a start * ∫ r, |centeredHoldingReal r| ∂expMeasure (2 : ℝ)

lemma qfbHoldingBracketDefectL1Bound_nonneg {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (B : ℝ)
    (a : Environment × GridOffset U) (start : Lattice) :
    0 ≤ qfbHoldingBracketDefectL1Bound V B a start :=
  mul_nonneg (qfbBracketEnergyCap_nonneg V B a start)
    (integral_nonneg fun _ => abs_nonneg _)

/-- Set-restricted absolute conditional bound required by unbounded optional
stopping. -/
lemma setIntegral_norm_qfbHoldingBracketDefectIncrement_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ)
    (A : Set QuenchedSpace) (hA : MeasurableSet[completedJumpFiltration k] A) :
    (∫ z in A, ‖qfbHoldingBracketDefectIncrement V a start k z‖
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    qfbHoldingBracketDefectL1Bound V B a start *
      (dynkinQuenchedClockSkeletonLaw a.1 start).real A := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let L : ℝ := ∫ r, |centeredHoldingReal r| ∂expMeasure (2 : ℝ)
  have hcond := condExp_norm_qfbHoldingBracketDefectIncrement V hB a start k
  have hset := setIntegral_condExp (μ := P) (m := completedJumpFiltration k)
    (completedJumpFiltration.le k)
    (integrable_qfbHoldingBracketDefectIncrement V hB a start k).norm hA
  have hambient : MeasurableSet A := (completedJumpFiltration.le k) A hA
  calc
    _ = ∫ z in A, P[fun z => ‖qfbHoldingBracketDefectIncrement V a start k z‖ |
        completedJumpFiltration k] z ∂P := hset.symm
    _ = ∫ z in A, qfbCompletedBracketDensity V a start k z * L ∂P := by
      apply integral_congr_ae
      exact ae_restrict_of_ae hcond
    _ ≤ ∫ _z in A, qfbBracketEnergyCap V B a start * L ∂P := by
      apply setIntegral_mono_on
        ((integrable_qfbCompletedBracketDensity V hB a start k).mul_const L).integrableOn
        (integrable_const _).integrableOn hambient
      intro z _hz
      exact mul_le_mul_of_nonneg_right (qfbCompletedBracketDensity_le_cap V hB a start k z)
        (integral_nonneg fun _ => abs_nonneg _)
    _ = qfbHoldingBracketDefectL1Bound V B a start * P.real A := by
      rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
      dsimp [qfbHoldingBracketDefectL1Bound, L]
      ring

lemma setIntegral_norm_qfbHoldingBracketDefectProcess_step_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ)
    (A : Set QuenchedSpace) (hA : MeasurableSet[completedJumpFiltration k] A) :
    (∫ z in A, ‖qfbHoldingBracketDefectProcess V a start (k + 1) z -
      qfbHoldingBracketDefectProcess V a start k z‖
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    qfbHoldingBracketDefectL1Bound V B a start *
      (dynkinQuenchedClockSkeletonLaw a.1 start).real A := by
  simpa only [qfbHoldingBracketDefectProcess_succ, add_sub_cancel_left] using
    setIntegral_norm_qfbHoldingBracketDefectIncrement_le V hB a start k A hA

/-- The stopped holding defect is integrable under the same summable-tail
hypothesis already used by the completed qfb bracket. -/
theorem integrable_qfbHoldingBracketDefectProcess_firstArrivalAfter {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ≥0) :
    Integrable (stoppedValue (qfbHoldingBracketDefectProcess V a start)
      (firstArrivalAfter (s : ℝ))) (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  exact integrable_stoppedValue_of_summable_tail
    (martingale_qfbHoldingBracketDefectProcess V hB a start)
    (isStoppingTime_firstArrivalAfter s.coe_nonneg)
    (firstArrivalAfter_ne_top_ae a.1 start s)
    (qfbHoldingBracketDefectL1Bound_nonneg V B a start)
    (setIntegral_norm_qfbHoldingBracketDefectProcess_step_le V hB a start)
    (summable_tail_firstArrivalAfter a.1 start s)

/-- Optional stopping removes only the centered completed-holding defect, not
any actual occupation or unfinished residual term. -/
theorem integral_qfbHoldingBracketDefectProcess_firstArrivalAfter {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ≥0) :
    (∫ z, stoppedValue (qfbHoldingBracketDefectProcess V a start)
      (firstArrivalAfter (s : ℝ)) z ∂dynkinQuenchedClockSkeletonLaw a.1 start) = 0 := by
  rw [integral_stoppedValue_of_summable_tail
    (martingale_qfbHoldingBracketDefectProcess V hB a start)
    (isStoppingTime_firstArrivalAfter s.coe_nonneg)
    (firstArrivalAfter_ne_top_ae a.1 start s)
    (qfbHoldingBracketDefectL1Bound_nonneg V B a start)
    (setIntegral_norm_qfbHoldingBracketDefectProcess_step_le V hB a start)
    (summable_tail_firstArrivalAfter a.1 start s)]
  simp [qfbHoldingBracketDefectProcess]

/-- Every completed qfb bracket increment is one half of the outgoing forward
bracket density at the same skeleton state, including the initial increment. -/
lemma qfbCompletedBracketDensity_eq_half_skeleton {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) (z : QuenchedSpace) :
    qfbCompletedBracketDensity V a start k z =
      qfbSkeletonBracketDensity V a start z.2 k / 2 := by
  cases k with
  | zero =>
      change qfbInitialSecondMoment V a start = _
      rw [qfbInitialSecondMoment_eq_half]
      rfl
  | succ j =>
      have hw : walkState start (prefixChoices (frestrictLe j z.2)) (j + 1) =
          walkState start z.2 (j + 1) := by
        apply walkState_congr_of_choice_prefix
        intro l hl
        simp [prefixChoices, frestrictLe_apply, Nat.lt_succ_iff.mp hl]
      change qfbNextBracketDensity V a start (completedJumpPrefix j z) = _
      unfold qfbNextBracketDensity qfbSkeletonBracketDensity qfbPrefixState
        tiledSkeletonState completedJumpPrefix prefixState
      rw [hw]

lemma qfbCumulativeBracket_eq_sum_half_skeleton {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (n : ℕ) (z : QuenchedSpace) :
    qfbCumulativeBracket V a start n z =
      ∑ k ∈ Finset.range n, qfbSkeletonBracketDensity V a start z.2 k / 2 := by
  unfold qfbCumulativeBracket
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _hk
  exact qfbCompletedBracketDensity_eq_half_skeleton V a start k z

/-- Elementary rate-two centering identity, summed over completed intervals. -/
lemma qfb_half_add_centered_half_sum (n : ℕ) (h d : ℕ → ℝ) :
    (∑ k ∈ Finset.range n, d k / 2) +
      ∑ k ∈ Finset.range n, centeredHoldingReal (h k) * (d k / 2) =
    ∑ k ∈ Finset.range n, h k * d k := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _hk
  unfold centeredHoldingReal
  ring

/-- Exact good-stratum conversion between the stopped completed qfb bracket and
the actual fixed-time physical occupation. -/
theorem qfbCurrentOccupation_eq_stoppedBracket_add_defect_sub_overshoot {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ} {k : ℕ}
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) (hk : z ∈ quenchedStraddle s k) :
    qfbCurrentOccupation U (qfbForwardBracketDensity U V) a start s z =
      stoppedValue (qfbCumulativeBracket V a start) (firstArrivalAfter s) z +
      stoppedValue (qfbHoldingBracketDefectProcess V a start) (firstArrivalAfter s) z -
      quenchedOvershoot s k z * qfbSkeletonBracketDensity V a start z.2 k := by
  have hclock : realizedJumpClock z.1 = goodJumpClock z.1 hg := realizedJumpClock_of_good z.1 hg
  have hcount : (realizedJumpClock z.1).count s = k := by
    rw [hclock]
    exact goodJumpClock_count_eq_of_quenchedStraddle z hg hk
  have hs : 0 ≤ s := (show 0 ≤ SquareIce.PoissonRestart.arrival quenchedGap k z by
    unfold SquareIce.PoissonRestart.arrival
    exact Finset.sum_nonneg fun j _hj => (hg.positive j).le).trans hk.1
  have hh (j : ℕ) : (realizedJumpClock z.1).holdingTime j = z.1 j := by
    rw [hclock]
    exact DeterministicTime.goodJumpClock_holdingTime_eq_quenchedGap z hg j
  have hstart : (realizedJumpClock z.1).holdingStart k =
      SquareIce.PoissonRestart.arrival quenchedGap k z := by
    rw [hclock]
    exact goodJumpClock_holdingStart_eq_poissonArrival z hg k
  have hAge : s - (realizedJumpClock z.1).holdingStart k =
      z.1 k - quenchedOvershoot s k z := by
    rw [hstart]
    unfold quenchedOvershoot SquareIce.PoissonRestart.overshoot
    rw [SquareIce.PoissonRestart.arrival_succ]
    change s - SquareIce.PoissonRestart.arrival quenchedGap k z =
      z.1 k - (SquareIce.PoissonRestart.arrival quenchedGap k z + z.1 k - s)
    ring
  have hstopB : stoppedValue (qfbCumulativeBracket V a start) (firstArrivalAfter s) z =
      qfbCumulativeBracket V a start (k + 1) z := by
    rw [stoppedValue, firstArrivalAfter_eq_of_quenchedStraddle z hg hk]
    rfl
  have hstopD : stoppedValue (qfbHoldingBracketDefectProcess V a start)
      (firstArrivalAfter s) z = qfbHoldingBracketDefectProcess V a start (k + 1) z := by
    rw [stoppedValue, firstArrivalAfter_eq_of_quenchedStraddle z hg hk]
    rfl
  rw [qfbCurrentOccupation_eq_holdingSum U _ a start z hs, hcount]
  simp_rw [hh]
  rw [hstopB, hstopD, qfbCumulativeBracket_eq_sum_half_skeleton]
  unfold qfbHoldingBracketDefectProcess qfbHoldingBracketDefectIncrement
  rw [Finset.sum_apply]
  simp_rw [qfbCompletedBracketDensity_eq_half_skeleton]
  rw [qfb_half_add_centered_half_sum, Finset.sum_range_succ, hAge]
  simp only [smul_eq_mul]
  unfold qfbSkeletonBracketDensity
  ring

/-- Almost-everywhere form of the good-stratum occupation conversion on the
original independent quenched law. -/
theorem qfbCurrentOccupation_ae_eq_stoppedBracket_add_defect_sub_overshoot {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ≥0) :
    (fun z => qfbCurrentOccupation U (qfbForwardBracketDensity U V) a start (s : ℝ) z)
      =ᵐ[independentQuenchedLaw a.1 start]
    fun z => stoppedValue (qfbCumulativeBracket V a start) (firstArrivalAfter (s : ℝ)) z +
      stoppedValue (qfbHoldingBracketDefectProcess V a start) (firstArrivalAfter (s : ℝ)) z -
      qfbRealizedOvershootBracket V a start s z := by
  filter_upwards [ae_goodRateTwoGaps_independentQuenchedLaw a.1 start] with z hg
  let k := (goodJumpClock z.1 hg).count (s : ℝ)
  have hk : z ∈ quenchedStraddle (s : ℝ) k := mem_quenchedStraddle_count z hg s.coe_nonneg
  have hc : realTimeStratifiedCount s z = k :=
    realTimeStratifiedCount_eq_of_mem_goodStratum ⟨hk, hg⟩
  have h := qfbCurrentOccupation_eq_stoppedBracket_add_defect_sub_overshoot
    V a start z hg hk
  change _ = _ - qfbRealizedOvershootBracket V a start s z
  unfold qfbRealizedOvershootBracket
  rw [hc]
  exact h

/-- The residual square is the stopped completed square plus the accepted
self/cross/overshoot defect with its overshoot term removed. -/
theorem qfbForwardResidual_sq_ae_eq_stopped_add_defect_sub_overshoot {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ≥0) :
    (fun z => (qfbForwardResidual U V a start (s : ℝ) z) ^ 2)
      =ᵐ[independentQuenchedLaw a.1 start]
    fun z => (stoppedValue (qfbRawCompletedProcess V a start)
        (firstArrivalAfter (s : ℝ)) z) ^ 2 +
      (qfbRealizedSecondMomentDefect V a start s z -
        qfbRealizedOvershootBracket V a start s z) := by
  filter_upwards [ae_goodRateTwoGaps_independentQuenchedLaw a.1 start] with z hg
  let k := (goodJumpClock z.1 hg).count (s : ℝ)
  have hk : z ∈ quenchedStraddle (s : ℝ) k := mem_quenchedStraddle_count z hg s.coe_nonneg
  have hc : realTimeStratifiedCount s z = k :=
    realTimeStratifiedCount_eq_of_mem_goodStratum ⟨hk, hg⟩
  have hstop := qfbForwardResidual_eq_stopped_sub_straddleCorrection
    V a start z hg hk
  unfold qfbRealizedSecondMomentDefect qfbRealizedOvershootBracket
    qfbStraddleSecondMomentDefect
  rw [hc, hstop]
  ring

/-- **Exact conditional forward residual second moment.** No unfinished
self/cross residue survives: the audited straddle cancellation and the newly
constructed centered-holding martingale account for distinct defects. -/
theorem integral_qfbForwardResidual_sq_eq_occupation {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, (qfbForwardResidual U V a start (s : ℝ) z) ^ 2
      ∂independentQuenchedLaw a.1 start) =
    ∫ z, qfbCurrentOccupation U (qfbForwardBracketDensity U V) a start (s : ℝ) z
      ∂independentQuenchedLaw a.1 start := by
  let P := independentQuenchedLaw a.1 start
  let X := fun z => (qfbForwardResidual U V a start (s : ℝ) z) ^ 2
  let M := stoppedValue (qfbRawCompletedProcess V a start) (firstArrivalAfter (s : ℝ))
  let C := stoppedValue (qfbCumulativeBracket V a start) (firstArrivalAfter (s : ℝ))
  let H := stoppedValue (qfbHoldingBracketDefectProcess V a start) (firstArrivalAfter (s : ℝ))
  let W := qfbRealizedOvershootBracket V a start s
  let D := qfbRealizedSecondMomentDefect V a start s
  let O := qfbCurrentOccupation U (qfbForwardBracketDensity U V) a start (s : ℝ)
  have hsq : (fun z => X z) =ᵐ[P] fun z => (M z) ^ 2 + (D z - W z) := by
    exact qfbForwardResidual_sq_ae_eq_stopped_add_defect_sub_overshoot V a start s
  have hocc : (fun z => O z) =ᵐ[P] fun z => C z + H z - W z := by
    exact qfbCurrentOccupation_ae_eq_stoppedBracket_add_defect_sub_overshoot V a start s
  have hMtwo : MemLp M 2 P := memLp_qfbRawCompletedProcess_firstArrivalAfter_two V hB a start s
  have hMi : Integrable (fun z => (M z) ^ 2) P := hMtwo.integrable_sq
  have hCi : Integrable C P := by
    dsimp only [C, P]
    rw [independentQuenchedLaw_eq_dynkin]
    exact integrable_qfbBracket_firstArrivalAfter V hB a start s
  have hHi : Integrable H P := by
    dsimp only [H, P]
    rw [independentQuenchedLaw_eq_dynkin]
    exact integrable_qfbHoldingBracketDefectProcess_firstArrivalAfter V hB a start s
  have hWi : Integrable W P := integrable_qfbRealizedOvershootBracket V hB a start hs
  have hDi : Integrable D P := integrable_qfbRealizedSecondMomentDefect V hB a start hs
  have hOi : Integrable O P := by
    apply ((hCi.add hHi).sub hWi).congr
    filter_upwards [hocc] with z hz
    change C z + H z - W z = O z
    rw [hz]
  have hopt : (∫ z, (M z) ^ 2 ∂P) = ∫ z, C z ∂P := by
    dsimp only [M, C, P]
    rw [independentQuenchedLaw_eq_dynkin]
    exact integral_qfbRawCompletedProcess_firstArrivalAfter_sq V hB a start s
  have hDzero : (∫ z, D z ∂P) = 0 := integral_qfbRealizedSecondMomentDefect V hB a start hs
  have hHzero : (∫ z, H z ∂P) = 0 := by
    dsimp only [H, P]
    rw [independentQuenchedLaw_eq_dynkin]
    exact integral_qfbHoldingBracketDefectProcess_firstArrivalAfter V hB a start s
  have hbase : (∫ z, X z ∂P) = ∫ z, (C z - W z) ∂P := by
    calc
      _ = ∫ z, ((M z) ^ 2 + (D z - W z)) ∂P := integral_congr_ae hsq
      _ = (∫ z, (M z) ^ 2 ∂P) + ∫ z, (D z - W z) ∂P :=
        integral_add hMi (hDi.sub hWi)
      _ = (∫ z, (M z) ^ 2 ∂P) + ((∫ z, D z ∂P) - ∫ z, W z ∂P) := by
        rw [integral_sub hDi hWi]
      _ = (∫ z, C z ∂P) - ∫ z, W z ∂P := by rw [hopt, hDzero]; ring
      _ = _ := (integral_sub hCi hWi).symm
  change (∫ z, X z ∂P) = ∫ z, O z ∂P
  calc
    _ = ∫ z, (C z - W z) ∂P := hbase
    _ = ∫ z, (O z - H z) ∂P := by
      apply integral_congr_ae
      filter_upwards [hocc] with z hz
      rw [hz]
      ring
    _ = (∫ z, O z ∂P) - ∫ z, H z ∂P := integral_sub hOi hHi
    _ = _ := by rw [hHzero]; ring

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
