/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorForwardStraddleDefect
import SquareIce.Probability.CompletedJumpStoppedBracket
import SquareIce.Probability.PhysicalOccupationBracket

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Completed-prefix bracket of the forward qfb martingale

The qfb completed-prefix innovations have a literal predictable second-moment
bracket with a separate exact initial energy.  Its compensated square is a
martingale on the original completed clock/choice filtration.  This module
does not yet identify the bracket with a real-time occupation integral.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Exact unconditional second moment of the initial qfb innovation. -/
def qfbInitialSecondMoment {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) : ℝ :=
  ∫ z, (qfbRawCompletedInnovation V a start z 0) ^ 2
    ∂dynkinQuenchedClockSkeletonLaw a.1 start

/-- The initial energy is exactly half the initial forward bracket density. -/
theorem qfbInitialSecondMoment_eq_half {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) :
    qfbInitialSecondMoment V a start =
      qfbForwardBracketDensity U V (jointTranslate U start a) / 2 := by
  let X₀ : QuenchedSpace → ℝ × Choice := fun z => (z.1 0, z.2 0)
  let H : ℝ × Choice → ℝ := fun y => (qfbInitialRealTimeCorrection V a start y) ^ 2
  have hHm : StronglyMeasurable H :=
    (stronglyMeasurable_qfbInitialRealTimeCorrection V a start).measurable.pow_const 2 |>.stronglyMeasurable
  have htransport := (hasLaw_initialHoldingChoice a.1 start).integral_comp
    (f := H) hHm.aestronglyMeasurable
  have hraw : (∫ z, (qfbRawCompletedInnovation V a start z 0) ^ 2
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) = ∫ z, H (X₀ z)
      ∂dynkinQuenchedClockSkeletonLaw a.1 start := by
    apply integral_congr_ae
    filter_upwards with z
    rfl
  unfold qfbInitialSecondMoment
  rw [hraw]
  change (∫ z, H (X₀ z) ∂dynkinQuenchedClockSkeletonLaw a.1 start) = _
  rw [show (∫ z, H (X₀ z) ∂dynkinQuenchedClockSkeletonLaw a.1 start) = ∫ y, H y
    ∂(expMeasure (2 : ℝ)).prod (choicePMF a.1 start).toMeasure from htransport]
  exact integral_qfbInitialRealTimeCorrection_sq V a start

/-- Predictable qfb second-moment increment, including the separate initial
unconditional energy. -/
def qfbCompletedBracketDensity {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) : ℕ → QuenchedSpace → ℝ
  | 0, _ => qfbInitialSecondMoment V a start
  | k + 1, z => qfbNextBracketDensity V a start (completedJumpPrefix k z)

/-- Cumulative completed-prefix qfb bracket. -/
def qfbCumulativeBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) : QuenchedSpace → ℝ :=
  ∑ k ∈ Finset.range N, qfbCompletedBracketDensity V a start k

/-- Literal qfb compensated square at completed arrivals. -/
def qfbCompensatedSquare {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) (z : QuenchedSpace) : ℝ :=
  (qfbRawCompletedProcess V a start N z) ^ 2 - qfbCumulativeBracket V a start N z

@[simp] theorem qfbCumulativeBracket_zero {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace) :
    qfbCumulativeBracket V a start 0 z = 0 := by
  simp [qfbCumulativeBracket]

 theorem qfbCumulativeBracket_succ {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) (z : QuenchedSpace) :
    qfbCumulativeBracket V a start (N + 1) z = qfbCumulativeBracket V a start N z +
      qfbCompletedBracketDensity V a start N z := by
  simp [qfbCumulativeBracket, Finset.sum_range_succ]

@[simp] theorem qfbCompensatedSquare_zero {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace) :
    qfbCompensatedSquare V a start 0 z = 0 := by
  simp [qfbCompensatedSquare, qfbRawCompletedProcess]

/-- Every qfb predictable bracket increment is nonnegative. -/
theorem qfbCompletedBracketDensity_nonneg {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) (z : QuenchedSpace) :
    0 ≤ qfbCompletedBracketDensity V a start N z := by
  cases N with
  | zero => exact integral_nonneg fun z => sq_nonneg _
  | succ k =>
      exact div_nonneg (qfbForwardBracketDensity_nonneg U V _) (by norm_num)

/-- Prefix measurability of the local next bracket function. -/
theorem measurable_qfbNextBracketDensity_aux {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    Measurable (qfbNextBracketDensity V a start (k := k)) := by
  let g : ((j : Finset.Iic k) → Choice) → ℝ := fun h =>
    qfbNextBracketDensity V a start ((fun _ => 0), h)
  have hg : Measurable g := measurable_of_countable _
  convert hg.comp (measurable_snd : Measurable (fun p :
    ((j : Finset.Iic k) → ℝ) × ((j : Finset.Iic k) → Choice) => p.2)) using 1
  funext p
  rfl

/-- Predictability of each completed-prefix bracket density. -/
theorem stronglyMeasurable_qfbCompletedBracketDensity {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    StronglyMeasurable[completedJumpFiltration N]
      (qfbCompletedBracketDensity V a start N) := by
  cases N with
  | zero => exact stronglyMeasurable_const
  | succ k =>
      change StronglyMeasurable[(Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
        (Filtration.piLE k (X := fun _ : ℕ => Choice))]
        (fun z => qfbNextBracketDensity V a start (completedJumpPrefix k z))
      rw [completedJumpPast_eq_comap_prefix]
      exact ((measurable_qfbNextBracketDensity_aux V a start k).comp
        (Measurable.of_comap_le le_rfl)).stronglyMeasurable

/-- Integrability of every qfb bracket increment from its conditional second
moment, not from an assumed uniform-integrability premise. -/
theorem integrable_qfbCompletedBracketDensity {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    Integrable (qfbCompletedBracketDensity V a start N)
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  cases N with
  | zero => exact integrable_const _
  | succ k =>
      exact integrable_condExp.congr
        (condExp_qfbRawCompletedInnovation_sq_succ V hB a start k)

/-- Strong adaptation of the cumulative qfb bracket. -/
theorem stronglyMeasurable_qfbCumulativeBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    StronglyMeasurable[completedJumpFiltration N] (qfbCumulativeBracket V a start N) := by
  unfold qfbCumulativeBracket
  apply Finset.stronglyMeasurable_sum
  intro k hk
  apply (stronglyMeasurable_qfbCompletedBracketDensity V a start k).mono
  exact completedJumpFiltration.mono (Nat.le_of_lt (Finset.mem_range.mp hk))

/-- Finite completed-prefix brackets are integrable. -/
theorem integrable_qfbCumulativeBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    Integrable (qfbCumulativeBracket V a start N)
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  unfold qfbCumulativeBracket
  exact integrable_finsetSum' _ fun k _ => integrable_qfbCompletedBracketDensity V hB a start k

/-- The cumulative qfb bracket is nonnegative and monotone along each path. -/
theorem qfbCumulativeBracket_nonneg {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) (z : QuenchedSpace) :
    0 ≤ qfbCumulativeBracket V a start N z := by
  unfold qfbCumulativeBracket
  rw [Finset.sum_apply]
  exact Finset.sum_nonneg fun k _ => qfbCompletedBracketDensity_nonneg V a start k z

 theorem monotone_qfbCumulativeBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace) :
    Monotone (fun N => qfbCumulativeBracket V a start N z) := by
  apply monotone_nat_of_le_succ
  intro N
  rw [qfbCumulativeBracket_succ]
  exact le_add_of_nonneg_right (qfbCompletedBracketDensity_nonneg V a start N z)

/-- Adaptedness of the qfb compensated square. -/
theorem adapted_qfbCompensatedSquare {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) :
    StronglyAdapted completedJumpFiltration (qfbCompensatedSquare V a start) := by
  intro N
  exact ((adapted_qfbRawCompletedProcess V a start N).pow 2).sub
    (stronglyMeasurable_qfbCumulativeBracket V a start N)

/-- Every finite qfb compensated square is integrable. -/
theorem integrable_qfbCompensatedSquare {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    Integrable (qfbCompensatedSquare V a start N)
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  exact (memLp_qfbRawCompletedProcess V hB a start N).integrable_sq.sub
    (integrable_qfbCumulativeBracket V hB a start N)

/-- One-step second-moment update of the actual qfb completed process. -/
theorem condExp_qfbRawCompletedProcess_sq_succ {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    (dynkinQuenchedClockSkeletonLaw a.1 start)[
      fun z => (qfbRawCompletedProcess V a start (k + 2) z) ^ 2 |
        completedJumpFiltration (k + 1)] =ᵐ[dynkinQuenchedClockSkeletonLaw a.1 start]
      fun z => (qfbRawCompletedProcess V a start (k + 1) z) ^ 2 +
        qfbNextBracketDensity V a start (completedJumpPrefix k z) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let m : MeasurableSpace QuenchedSpace := completedJumpFiltration (k + 1)
  let M := qfbRawCompletedProcess V a start (k + 1)
  let I := fun z : QuenchedSpace => qfbRawCompletedInnovation V a start z (k + 1)
  have hdecomp (z : QuenchedSpace) :
      qfbRawCompletedProcess V a start (k + 2) z = M z + I z := by
    simp [M, I, qfbRawCompletedProcess, Finset.sum_range_succ]
  have hM_m : StronglyMeasurable[m] M := adapted_qfbRawCompletedProcess V a start (k + 1)
  have hM_full : StronglyMeasurable[(Prod.instMeasurableSpace :
      MeasurableSpace QuenchedSpace)] M :=
    StronglyMeasurable.mono (m := (Prod.instMeasurableSpace : MeasurableSpace QuenchedSpace))
      (m' := m) hM_m
      (completedJumpFiltration.le (k + 1))
  have hM : MemLp M 2 P := memLp_qfbRawCompletedProcess V hB a start (k + 1)
  have hI : MemLp I 2 P := memLp_qfbRawCompletedInnovation V hB a start (k + 1)
  have hM2 : Integrable (fun z => (M z) ^ 2) P := hM.integrable_sq
  have hI2 : Integrable (fun z => (I z) ^ 2) P := hI.integrable_sq
  have hQ : Integrable (fun z => M z * I z) P := hM.integrable_mul hI
  have hIint : Integrable I P := hI.integrable one_le_two
  have hIzero : P[I | m] =ᵐ[P] 0 := condExp_qfbRawCompletedInnovation_succ V hB a start k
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
      fun z => qfbNextBracketDensity V a start (completedJumpPrefix k z) :=
    condExp_qfbRawCompletedInnovation_sq_succ V hB a start k
  have haddOuter := condExp_add (μ := P) (hM2.add hI2) hcrossInt m
  have haddInner := condExp_add (μ := P) hM2 hI2 m
  change P[fun z => (qfbRawCompletedProcess V a start (k + 2) z) ^ 2 | m] =ᵐ[P]
    fun z => (M z) ^ 2 + qfbNextBracketDensity V a start (completedJumpPrefix k z)
  rw [show (fun z => (qfbRawCompletedProcess V a start (k + 2) z) ^ 2) =
    (fun z => (M z) ^ 2 + (I z) ^ 2 + 2 * (M z * I z)) from funext fun z => by
      rw [hdecomp]
      ring]
  filter_upwards [haddOuter, haddInner, hISecond, hcrossZero] with z hout hin hI2z hcz
  simp only [Pi.add_apply] at hout hin ⊢
  change P[((fun z => (M z) ^ 2) + (fun z => (I z) ^ 2)) +
    (fun z => 2 * (M z * I z)) | m] z = _
  rw [hout, hin, hI2z, hcz, hMself]
  simp

/-- One-step identity of the qfb compensated square. -/
theorem condExp_qfbCompensatedSquare_succ {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    (dynkinQuenchedClockSkeletonLaw a.1 start)[qfbCompensatedSquare V a start (N + 1) |
      completedJumpFiltration N] =ᵐ[dynkinQuenchedClockSkeletonLaw a.1 start]
      qfbCompensatedSquare V a start N := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  cases N with
  | zero =>
      have hI : Integrable (fun z => (qfbRawCompletedInnovation V a start z 0) ^ 2) P :=
        (memLp_qfbRawCompletedInnovation V hB a start 0).integrable_sq
      have hnext : qfbCompensatedSquare V a start 1 =
          (fun z => (qfbRawCompletedInnovation V a start z 0) ^ 2 -
            qfbInitialSecondMoment V a start) := by
        funext z
        simp [qfbCompensatedSquare, qfbCumulativeBracket,
          qfbCompletedBracketDensity, qfbRawCompletedProcess]
      change P[qfbCompensatedSquare V a start 1 | ⊥] =ᵐ[P]
        qfbCompensatedSquare V a start 0
      rw [hnext, condExp_bot, integral_sub hI (integrable_const _),
        integral_const, probReal_univ, one_smul]
      filter_upwards with z
      simp [P, qfbCompensatedSquare, qfbInitialSecondMoment, qfbRawCompletedProcess]
  | succ k =>
      let Q : QuenchedSpace → ℝ := fun z => (qfbRawCompletedProcess V a start (k + 2) z) ^ 2
      let A := qfbCumulativeBracket V a start (k + 1)
      let C := qfbCompletedBracketDensity V a start (k + 1)
      have hnext : qfbCompensatedSquare V a start (k + 2) = Q - (A + C) := by
        funext z
        dsimp only [Q, A, C, qfbCompensatedSquare]
        rw [qfbCumulativeBracket_succ]
        rfl
      have hQint : Integrable Q P := (memLp_qfbRawCompletedProcess V hB a start (k + 2)).integrable_sq
      have hAint : Integrable A P := integrable_qfbCumulativeBracket V hB a start (k + 1)
      have hCint : Integrable C P := integrable_qfbCompletedBracketDensity V hB a start (k + 1)
      have hsub := condExp_sub (μ := P) hQint (hAint.add hCint) (completedJumpFiltration (k + 1))
      have hadd := condExp_add (μ := P) hAint hCint (completedJumpFiltration (k + 1))
      have hstep : P[Q | completedJumpFiltration (k + 1)] =ᵐ[P] fun z =>
          (qfbRawCompletedProcess V a start (k + 1) z) ^ 2 + C z :=
        condExp_qfbRawCompletedProcess_sq_succ V hB a start k
      have hAself : P[A | completedJumpFiltration (k + 1)] = A :=
        condExp_of_stronglyMeasurable (completedJumpFiltration.le (k + 1))
          (stronglyMeasurable_qfbCumulativeBracket V a start (k + 1)) hAint
      have hCself : P[C | completedJumpFiltration (k + 1)] = C :=
        condExp_of_stronglyMeasurable (completedJumpFiltration.le (k + 1))
          (stronglyMeasurable_qfbCompletedBracketDensity V a start (k + 1)) hCint
      change P[qfbCompensatedSquare V a start (k + 2) | completedJumpFiltration (k + 1)] =ᵐ[P]
        qfbCompensatedSquare V a start (k + 1)
      rw [hnext]
      filter_upwards [hsub, hadd, hstep] with z hz_sub hz_add hz_step
      rw [hz_sub]
      change P[Q | completedJumpFiltration (k + 1)] z -
        P[A + C | completedJumpFiltration (k + 1)] z = _
      rw [hz_step, hz_add, hAself, hCself]
      dsimp only [qfbCompensatedSquare, A, C]
      simp only [Pi.add_apply]
      ring

/-- The qfb completed-prefix compensated square is a genuine martingale. -/
theorem martingale_qfbCompensatedSquare {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) :
    Martingale (qfbCompensatedSquare V a start) completedJumpFiltration
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  apply martingale_nat (adapted_qfbCompensatedSquare V a start)
    (integrable_qfbCompensatedSquare V hB a start)
  intro N
  exact (condExp_qfbCompensatedSquare_succ V hB a start N).symm

/-- A deterministic increment cap with the initial energy kept separately. -/
def qfbBracketEnergyCap {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (B : ℝ)
    (a : Environment × GridOffset U) (start : Lattice) : ℝ :=
  qfbInitialSecondMoment V a start + 2 * B ^ 2

/-- The increment cap is nonnegative. -/
theorem qfbBracketEnergyCap_nonneg {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (B : ℝ)
    (a : Environment × GridOffset U) (start : Lattice) :
    0 ≤ qfbBracketEnergyCap V B a start := by
  have hI : 0 ≤ qfbInitialSecondMoment V a start :=
    integral_nonneg fun z => sq_nonneg _
  unfold qfbBracketEnergyCap
  positivity

/-- Uniform bound on every qfb predictable bracket increment. -/
theorem qfbCompletedBracketDensity_le_cap {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) (z : QuenchedSpace) :
    qfbCompletedBracketDensity V a start N z ≤ qfbBracketEnergyCap V B a start := by
  have hI : 0 ≤ qfbInitialSecondMoment V a start :=
    integral_nonneg fun z => sq_nonneg _
  cases N with
  | zero =>
      unfold qfbCompletedBracketDensity qfbBracketEnergyCap
      nlinarith [sq_nonneg B]
  | succ k =>
      have hd : qfbForwardBracketDensity U V (qfbPrefixState U a start
          (completedJumpPrefix k z).2) / 2 ≤ 2 * B ^ 2 := by
        have h := qfbForwardBracketDensity_le_four_sq V hB
          (qfbPrefixState U a start (completedJumpPrefix k z).2)
        linarith
      change qfbNextBracketDensity V a start (completedJumpPrefix k z) ≤ _
      unfold qfbNextBracketDensity qfbBracketEnergyCap
      linarith

/-- Naturally truncated stopped qfb cumulative bracket. -/
def qfbStoppedBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (τ : QuenchedSpace → WithTop ℕ)
    (N : ℕ) : QuenchedSpace → ℝ :=
  stoppedProcess (qfbCumulativeBracket V a start) τ N

/-- Naturally truncated stopped qfb raw process. -/
def qfbStoppedRawProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (τ : QuenchedSpace → WithTop ℕ)
    (N : ℕ) : QuenchedSpace → ℝ :=
  stoppedProcess (qfbRawCompletedProcess V a start) τ N

/-- Exact indicator expansion of a truncated stopped qfb bracket. -/
theorem qfbStoppedBracket_eq_sum_indicator {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (τ : QuenchedSpace → WithTop ℕ) (N : ℕ) (z : QuenchedSpace) :
    qfbStoppedBracket V a start τ N z =
      ∑ k ∈ Finset.range N, {x | (k : WithTop ℕ) < τ x}.indicator
        (qfbCompletedBracketDensity V a start k) z := by
  let A := qfbCumulativeBracket V a start
  let C := qfbCompletedBracketDensity V a start
  let ρ : QuenchedSpace → WithTop ℕ := fun x => min (τ x) (N : WithTop ℕ)
  have hρfin : ρ z ≠ ⊤ := by
    apply ne_top_of_le_ne_top (WithTop.natCast_ne_top N)
    exact min_le_right _ _
  lift ρ z to ℕ using hρfin with m hm
  have hmn : m ≤ N := by
    have hle : ρ z ≤ (N : WithTop ℕ) := min_le_right _ _
    rw [← hm] at hle
    exact WithTop.coe_le_coe.mp hle
  have hstopped : qfbStoppedBracket V a start τ N z = stoppedValue A ρ z := by
    change stoppedValue A (fun x => min (N : WithTop ℕ) (τ x)) z = stoppedValue A ρ z
    congr 1
    funext x
    exact min_comm _ _
  rw [hstopped, stoppedValue_eq_initial_add_tsum_stoppedIncrement_of_eq hm.symm]
  have hzero : ∀ k ∉ Finset.range N, stoppedIncrement A ρ k z = 0 := by
    intro k hk
    have hnk : N ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
    rw [stoppedIncrement_of_eq hm.symm, if_neg (by omega)]
  rw [tsum_eq_sum hzero]
  have hAzero : A 0 z = 0 := qfbCumulativeBracket_zero V a start z
  rw [hAzero, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k < N := Finset.mem_range.mp hk
  have hiff : k < m ↔ (k : WithTop ℕ) < τ z := by
    constructor
    · intro hkm
      have hkρ : (k : WithTop ℕ) < ρ z := by
        rw [← hm]
        exact WithTop.coe_lt_coe.mpr hkm
      change (k : WithTop ℕ) < min (τ z) (N : WithTop ℕ) at hkρ
      exact (lt_min_iff.mp hkρ).1
    · intro hkτ
      have hkρ : (k : WithTop ℕ) < ρ z := by
        change (k : WithTop ℕ) < min (τ z) (N : WithTop ℕ)
        exact lt_min hkτ (by exact_mod_cast hkn)
      rw [← hm] at hkρ
      exact WithTop.coe_lt_coe.mp hkρ
  rw [stoppedIncrement_of_eq hm.symm]
  by_cases hkτ : (k : WithTop ℕ) < τ z
  · rw [if_pos (hiff.mpr hkτ), Set.indicator_of_mem
      (show z ∈ {x | (k : WithTop ℕ) < τ x} from hkτ)]
    dsimp only [A, C]
    simp only [Pi.sub_apply]
    rw [qfbCumulativeBracket_succ]
    ring
  · rw [if_neg (fun h => hkτ (hiff.mp h)), Set.indicator_of_notMem
      (show z ∉ {x | (k : WithTop ℕ) < τ x} from hkτ)]

/-- Integrability of a naturally truncated stopped bracket. -/
theorem integrable_qfbStoppedBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ) (N : ℕ) :
    Integrable (qfbStoppedBracket V a start τ N)
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  exact integrable_stoppedProcess hτ (integrable_qfbCumulativeBracket V hB a start) N

/-- Nonnegativity and pathwise monotonicity of truncated stopped brackets. -/
theorem qfbStoppedBracket_nonneg {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (τ : QuenchedSpace → WithTop ℕ) (N : ℕ) (z : QuenchedSpace) :
    0 ≤ qfbStoppedBracket V a start τ N z := by
  rw [qfbStoppedBracket_eq_sum_indicator]
  apply Finset.sum_nonneg
  intro k hk
  by_cases h : (k : WithTop ℕ) < τ z
  · rw [Set.indicator_of_mem (show z ∈ {x | (k : WithTop ℕ) < τ x} from h)]
    exact qfbCompletedBracketDensity_nonneg V a start k z
  · simp [Set.indicator_of_notMem (show z ∉ {x | (k : WithTop ℕ) < τ x} from h)]

 theorem monotone_qfbStoppedBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (τ : QuenchedSpace → WithTop ℕ) (z : QuenchedSpace) :
    Monotone (fun N => qfbStoppedBracket V a start τ N z) := by
  apply monotone_nat_of_le_succ
  intro N
  rw [qfbStoppedBracket_eq_sum_indicator, qfbStoppedBracket_eq_sum_indicator,
    Finset.sum_range_succ]
  apply le_add_of_nonneg_right
  by_cases h : (N : WithTop ℕ) < τ z
  · rw [Set.indicator_of_mem (show z ∈ {x | (N : WithTop ℕ) < τ x} from h)]
    exact qfbCompletedBracketDensity_nonneg V a start N z
  · simp [Set.indicator_of_notMem (show z ∉ {x | (N : WithTop ℕ) < τ x} from h)]

/-- Explicit sum of stopping-tail masses controlling stopped bracket energy. -/
def qfbBracketTailEnergy {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) (B : ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (τ : QuenchedSpace → WithTop ℕ) : ℝ :=
  qfbBracketEnergyCap V B a start * ∑' k : ℕ,
    (dynkinQuenchedClockSkeletonLaw a.1 start).real {z | (k : WithTop ℕ) < τ z}

/-- Uniform truncated stopped bracket bound from the stopping tail. -/
theorem integral_qfbStoppedBracket_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw a.1 start).real
      {z | (k : WithTop ℕ) < τ z}) (N : ℕ) :
    (∫ z, qfbStoppedBracket V a start τ N z ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
      qfbBracketTailEnergy V B a start τ := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let C := qfbBracketEnergyCap V B a start
  have hterm (k : ℕ) :
      (∫ z, {x | (k : WithTop ℕ) < τ x}.indicator
        (qfbCompletedBracketDensity V a start k) z ∂P) ≤
          C * P.real {z | (k : WithTop ℕ) < τ z} := by
    have hm : MeasurableSet {x | (k : WithTop ℕ) < τ x} :=
      completedJumpFiltration.le k _ (measurableSet_stopped_gt hτ k)
    rw [integral_indicator hm]
    calc
      (∫ z in {x | (k : WithTop ℕ) < τ x}, qfbCompletedBracketDensity V a start k z ∂P) ≤
          ∫ _z in {x | (k : WithTop ℕ) < τ x}, C ∂P := by
        exact integral_mono (integrable_qfbCompletedBracketDensity V hB a start k).integrableOn
          (integrable_const _).integrableOn (qfbCompletedBracketDensity_le_cap V hB a start k)
      _ = C * P.real {z | (k : WithTop ℕ) < τ z} := by
        rw [setIntegral_const]
        simp [mul_comm]
  calc
    (∫ z, qfbStoppedBracket V a start τ N z ∂P) =
        ∑ k ∈ Finset.range N, ∫ z, {x | (k : WithTop ℕ) < τ x}.indicator
          (qfbCompletedBracketDensity V a start k) z ∂P := by
      rw [integral_congr_ae (ae_of_all P fun z => qfbStoppedBracket_eq_sum_indicator V a start τ N z)]
      apply integral_finsetSum
      intro k hk
      exact (integrable_qfbCompletedBracketDensity V hB a start k).indicator
        (completedJumpFiltration.le k _ (measurableSet_stopped_gt hτ k))
    _ ≤ ∑ k ∈ Finset.range N, C * P.real {z | (k : WithTop ℕ) < τ z} :=
      Finset.sum_le_sum fun k _ => hterm k
    _ = C * ∑ k ∈ Finset.range N, P.real {z | (k : WithTop ℕ) < τ z} := by
      rw [Finset.mul_sum]
    _ ≤ C * ∑' k : ℕ, P.real {z | (k : WithTop ℕ) < τ z} := by
      apply mul_le_mul_of_nonneg_left _ (qfbBracketEnergyCap_nonneg V B a start)
      exact htail.sum_le_tsum (Finset.range N) (fun k _ => by positivity)

/-- The truncated stopped compensated square decomposes literally. -/
theorem qfbStoppedProcess_decomposition {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (τ : QuenchedSpace → WithTop ℕ) (N : ℕ) :
    stoppedProcess (qfbCompensatedSquare V a start) τ N =
      fun z => (qfbStoppedRawProcess V a start τ N z) ^ 2 -
        qfbStoppedBracket V a start τ N z := by
  rfl

/-- Every naturally truncated stopped qfb compensated square has zero mean. -/
theorem integral_stopped_qfbCompensatedSquare {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ) (N : ℕ) :
    (∫ z, stoppedProcess (qfbCompensatedSquare V a start) τ N z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) = 0 := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  have hmart := CompletedArrival.OptionalL2.martingale_stoppedProcess_real
    (martingale_qfbCompensatedSquare V hB a start) hτ
  have heq := hmart.setIntegral_eq (μ := P) (show 0 ≤ N by omega)
    (show MeasurableSet[completedJumpFiltration 0] (Set.univ : Set QuenchedSpace) from
      MeasurableSet.univ)
  simp only [Measure.restrict_univ] at heq
  calc
    _ = ∫ z, stoppedProcess (qfbCompensatedSquare V a start) τ 0 z ∂P := heq.symm
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with z
      simp [stoppedProcess]

/-- Exact truncated optional second-moment/bracket identity. -/
theorem integral_qfbStoppedRawProcess_sq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ) (N : ℕ) :
    (∫ z, (qfbStoppedRawProcess V a start τ N z) ^ 2
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) =
      ∫ z, qfbStoppedBracket V a start τ N z ∂dynkinQuenchedClockSkeletonLaw a.1 start := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  have hmem : MemLp (qfbStoppedRawProcess V a start τ N) 2 P :=
    memLp_stoppedProcess hτ (memLp_qfbRawCompletedProcess V hB a start) N
  have hsq : Integrable (fun z => (qfbStoppedRawProcess V a start τ N z) ^ 2) P :=
    hmem.integrable_sq
  have hbr := integrable_qfbStoppedBracket V hB a start hτ N
  have hzero := integral_stopped_qfbCompensatedSquare V hB a start hτ N
  rw [qfbStoppedProcess_decomposition] at hzero
  rw [integral_sub hsq hbr] at hzero
  exact sub_eq_zero.mp hzero

/-- Explicit second-moment bound at every natural truncation. -/
theorem integral_qfbStoppedRawProcess_sq_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw a.1 start).real
      {z | (k : WithTop ℕ) < τ z}) (N : ℕ) :
    (∫ z, (qfbStoppedRawProcess V a start τ N z) ^ 2
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤ qfbBracketTailEnergy V B a start τ := by
  rw [integral_qfbStoppedRawProcess_sq V hB a start hτ]
  exact integral_qfbStoppedBracket_le V hB a start hτ htail N

/-- Actual terminal stopped qfb raw process. -/
def qfbTerminalRawProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (τ : QuenchedSpace → WithTop ℕ) :
    QuenchedSpace → ℝ := stoppedValue (qfbRawCompletedProcess V a start) τ

/-- Actual terminal stopped qfb cumulative bracket. -/
def qfbTerminalBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (τ : QuenchedSpace → WithTop ℕ) :
    QuenchedSpace → ℝ := stoppedValue (qfbCumulativeBracket V a start) τ

/-- Almost-sure convergence of naturally truncated stopped raw values. -/
theorem ae_tendsto_qfbStoppedRawProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start, τ z ≠ ⊤) :
    ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start,
      Tendsto (fun N => qfbStoppedRawProcess V a start τ N z) atTop
        (𝓝 (qfbTerminalRawProcess V a start τ z)) := by
  filter_upwards [hfin] with z hz
  have h := tendsto_stoppedValue_min_const
    (f := qfbRawCompletedProcess V a start) (τ := τ) (ω := z) hz
  apply h.congr'
  filter_upwards with N
  simp [qfbStoppedRawProcess, stoppedProcess, min_comm]
  rfl

/-- Almost-sure convergence of naturally truncated stopped brackets. -/
theorem ae_tendsto_qfbStoppedBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start, τ z ≠ ⊤) :
    ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start,
      Tendsto (fun N => qfbStoppedBracket V a start τ N z) atTop
        (𝓝 (qfbTerminalBracket V a start τ z)) := by
  filter_upwards [hfin] with z hz
  have h := tendsto_stoppedValue_min_const
    (f := qfbCumulativeBracket V a start) (τ := τ) (ω := z) hz
  apply h.congr'
  filter_upwards with N
  simp [qfbStoppedBracket, stoppedProcess, min_comm]
  rfl

/-- Strong measurability of the terminal stopped raw process. -/
theorem stronglyMeasurable_qfbTerminalRawProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ) :
    StronglyMeasurable (qfbTerminalRawProcess V a start τ) := by
  exact (measurable_stoppedValue
    (martingale_qfbRawCompletedProcess V hB a start).stronglyAdapted.isStronglyProgressive_of_discrete
    hτ).stronglyMeasurable.mono hτ.measurableSpace_le

/-- Strong measurability of the terminal stopped bracket. -/
theorem stronglyMeasurable_qfbTerminalBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (_hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ) :
    StronglyMeasurable (qfbTerminalBracket V a start τ) := by
  apply ((measurable_stoppedValue _ hτ).stronglyMeasurable).mono hτ.measurableSpace_le
  have hadapted : StronglyAdapted completedJumpFiltration (qfbCumulativeBracket V a start) :=
    stronglyMeasurable_qfbCumulativeBracket V a start
  exact hadapted.isStronglyProgressive_of_discrete

/-- Uniform `L²` bound for every naturally truncated stopped raw value. -/
theorem eLpNorm_qfbStoppedRawProcess_two_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw a.1 start).real
      {z | (k : WithTop ℕ) < τ z}) (N : ℕ) :
    eLpNorm (qfbStoppedRawProcess V a start τ N) 2
      (dynkinQuenchedClockSkeletonLaw a.1 start) ≤
        ENNReal.ofReal ((qfbBracketTailEnergy V B a start τ) ^ (2 : ℝ)⁻¹) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let S := qfbBracketTailEnergy V B a start τ
  have hmem : MemLp (qfbStoppedRawProcess V a start τ N) 2 P :=
    memLp_stoppedProcess hτ (memLp_qfbRawCompletedProcess V hB a start) N
  have hbound : (∫ z, (qfbStoppedRawProcess V a start τ N z) ^ 2 ∂P) ≤ S :=
    integral_qfbStoppedRawProcess_sq_le V hB a start hτ htail N
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hnonneg : 0 ≤ ∫ z, (qfbStoppedRawProcess V a start τ N z) ^ 2 ∂P :=
    integral_nonneg fun _ => sq_nonneg _
  norm_num
  exact Real.rpow_le_rpow hnonneg hbound (by norm_num)

/-- Terminal stopped raw `L²` control derived from the summable stopping
 tail, not assumed as a new premise. -/
theorem memLp_qfbTerminalRawProcess {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw a.1 start).real
      {z | (k : WithTop ℕ) < τ z}) :
    MemLp (qfbTerminalRawProcess V a start τ) 2
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  refine ⟨(stronglyMeasurable_qfbTerminalRawProcess V hB a start hτ).aestronglyMeasurable, ?_⟩
  apply lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto
    (Eventually.of_forall fun N => eLpNorm_qfbStoppedRawProcess_two_le V hB a start hτ htail N)
    (fun N => (memLp_stoppedProcess hτ (memLp_qfbRawCompletedProcess V hB a start) N).1)
    (ae_tendsto_qfbStoppedRawProcess V a start hfin))
  exact ENNReal.ofReal_lt_top

/-- The terminal bracket is nonnegative. -/
theorem qfbTerminalBracket_nonneg {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (τ : QuenchedSpace → WithTop ℕ) (z : QuenchedSpace) :
    0 ≤ qfbTerminalBracket V a start τ z := by
  exact qfbCumulativeBracket_nonneg V a start (τ z).untopA z

/-- Truncated stopped brackets are controlled by the terminal bracket. -/
theorem ae_qfbStoppedBracket_le_terminal {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start, τ z ≠ ⊤) :
    ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start, ∀ N,
      qfbStoppedBracket V a start τ N z ≤ qfbTerminalBracket V a start τ z := by
  filter_upwards [ae_tendsto_qfbStoppedBracket V a start hfin] with z hz
  intro N
  apply ge_of_tendsto hz
  filter_upwards [eventually_ge_atTop N] with K hK
  exact monotone_qfbStoppedBracket V a start τ z hK

/-- Integrability of the actual terminal stopped bracket. -/
theorem integrable_qfbTerminalBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw a.1 start).real
      {z | (k : WithTop ℕ) < τ z}) :
    Integrable (qfbTerminalBracket V a start τ)
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let S := qfbBracketTailEnergy V B a start τ
  have hbound (N : ℕ) : eLpNorm (qfbStoppedBracket V a start τ N) 1 P ≤
      ENNReal.ofReal S := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    calc
      (∫⁻ z, ‖qfbStoppedBracket V a start τ N z‖ₑ ∂P) =
          ∫⁻ z, ENNReal.ofReal (qfbStoppedBracket V a start τ N z) ∂P := by
        apply lintegral_congr_ae
        filter_upwards with z
        rw [← ofReal_norm, Real.norm_of_nonneg (qfbStoppedBracket_nonneg V a start τ N z)]
      _ = ENNReal.ofReal (∫ z, qfbStoppedBracket V a start τ N z ∂P) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal (integrable_qfbStoppedBracket V hB a start hτ N)
          (ae_of_all P fun z => qfbStoppedBracket_nonneg V a start τ N z)
      _ ≤ ENNReal.ofReal S := ENNReal.ofReal_le_ofReal (integral_qfbStoppedBracket_le V hB a start hτ htail N)
  apply memLp_one_iff_integrable.mp
  refine ⟨(stronglyMeasurable_qfbTerminalBracket V hB a start hτ).aestronglyMeasurable, ?_⟩
  apply lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto
    (Eventually.of_forall hbound)
    (fun N => (integrable_qfbStoppedBracket V hB a start hτ N).aestronglyMeasurable)
    (ae_tendsto_qfbStoppedBracket V a start hfin))
  exact ENNReal.ofReal_lt_top

/-- The naturally truncated stopped raw martingale has the terminal stopped
value as conditional expectation.  This uses martingale convergence and its
explicit uniform second-moment bound. -/
theorem qfbStoppedRawProcess_eq_condExp_terminal {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw a.1 start).real
      {z | (k : WithTop ℕ) < τ z}) (N : ℕ) :
    qfbStoppedRawProcess V a start τ N =ᵐ[dynkinQuenchedClockSkeletonLaw a.1 start]
      (dynkinQuenchedClockSkeletonLaw a.1 start)[
        qfbTerminalRawProcess V a start τ | completedJumpFiltration N] := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let M : ℕ → QuenchedSpace → ℝ := qfbStoppedRawProcess V a start τ
  let G := qfbTerminalRawProcess V a start τ
  have hmart : Martingale M completedJumpFiltration P := by
    exact CompletedArrival.OptionalL2.martingale_stoppedProcess_real
      (martingale_qfbRawCompletedProcess V hB a start) hτ
  have hmeas : ∀ n, StronglyMeasurable (M n) := fun n =>
    (hmart.stronglyMeasurable n).mono (completedJumpFiltration.le n)
  have hsq : ∀ n, Integrable (fun z => ‖M n z‖ ^ 2) P := fun n =>
    (memLp_stoppedProcess hτ (memLp_qfbRawCompletedProcess V hB a start) n).integrable_norm_pow
      (by norm_num)
  have hS : 0 ≤ qfbBracketTailEnergy V B a start τ := by
    exact mul_nonneg (qfbBracketEnergyCap_nonneg V B a start)
      (tsum_nonneg fun k => measureReal_nonneg)
  have hbound : ∀ n, (∫ z, ‖M n z‖ ^ 2 ∂P) ≤ qfbBracketTailEnergy V B a start τ := by
    intro n
    simpa only [M, Real.norm_eq_abs, sq_abs] using
      (integral_qfbStoppedRawProcess_sq_le V hB a start hτ htail n)
  have hui : UniformIntegrable M 1 P :=
    CompletedArrival.OptionalL2.uniformIntegrable_one_of_integral_norm_sq_le
      M hmeas hsq hS hbound
  have hlim : Tendsto (fun n => eLpNorm (M n - completedJumpFiltration.limitProcess M P) 1 P)
      atTop (𝓝 0) := hmart.submartingale.tendsto_eLpNorm_one_limitProcess hui
  have hgint : Integrable (completedJumpFiltration.limitProcess M P) P := by
    have hR : ∃ R : ℝ, ∀ n, eLpNorm (M n) 1 P ≤ ENNReal.ofReal R := by
      obtain ⟨R, hR⟩ := hui.2.2
      exact ⟨R, fun n => by simpa only [ENNReal.ofReal_coe_nnreal] using hR n⟩
    obtain ⟨R, hR⟩ := hR
    exact (MeasureTheory.Filtration.memLp_limitProcess_of_eLpNorm_bdd hui.1 hR).integrable le_rfl
  have hrep := hmart.eq_condExp_of_tendsto_eLpNorm hgint hlim N
  have hgt : completedJumpFiltration.limitProcess M P =ᵐ[P] G := by
    filter_upwards [hmart.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui,
      ae_tendsto_qfbStoppedRawProcess V a start hfin] with z hlimz htermz
    exact tendsto_nhds_unique hlimz htermz
  exact hrep.trans (condExp_congr_ae hgt)

/-- Conditional-Jensen domination of each truncated stopped square. -/
theorem ae_qfbStoppedRawProcess_sq_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw a.1 start).real
      {z | (k : WithTop ℕ) < τ z}) (N : ℕ) :
    (fun z => (qfbStoppedRawProcess V a start τ N z) ^ 2) ≤ᵐ[
      dynkinQuenchedClockSkeletonLaw a.1 start]
      (dynkinQuenchedClockSkeletonLaw a.1 start)[
        fun z => ‖qfbTerminalRawProcess V a start τ z‖ ^ 2 | completedJumpFiltration N] := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  have hsq : Integrable (fun z => ‖qfbTerminalRawProcess V a start τ z‖ ^ 2) P :=
    (memLp_qfbTerminalRawProcess V hB a start hτ hfin htail).integrable_norm_pow (by norm_num)
  have hsq' : Integrable (fun z => ‖qfbTerminalRawProcess V a start τ z‖ ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_two] using hsq
  have hj := Integrable.norm_condExp_rpow_le
    (f := qfbTerminalRawProcess V a start τ) (m := completedJumpFiltration N)
    (p := (2 : ℝ)) (by norm_num) hsq'
  have hrep := qfbStoppedRawProcess_eq_condExp_terminal V hB a start hτ hfin htail N
  filter_upwards [hrep, hj] with z hz hjz
  rw [hz]
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hjz

/-- Uniform integrability of the truncated stopped squares. -/
theorem uniformIntegrable_qfbStoppedSquare {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw a.1 start).real
      {z | (k : WithTop ℕ) < τ z}) :
    UniformIntegrable (fun N z => (qfbStoppedRawProcess V a start τ N z) ^ 2) 1
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let g : ℕ → QuenchedSpace → ℝ := fun N =>
    P[fun z => ‖qfbTerminalRawProcess V a start τ z‖ ^ 2 | completedJumpFiltration N]
  have hsq : Integrable (fun z => ‖qfbTerminalRawProcess V a start τ z‖ ^ 2) P :=
    (memLp_qfbTerminalRawProcess V hB a start hτ hfin htail).integrable_norm_pow (by norm_num)
  have hg : UniformIntegrable g 1 P :=
    hsq.uniformIntegrable_condExp (fun N => completedJumpFiltration.le N)
  have hf : ∀ N, AEStronglyMeasurable (fun z => (qfbStoppedRawProcess V a start τ N z) ^ 2) P := by
    intro N
    have hm := memLp_stoppedProcess hτ (memLp_qfbRawCompletedProcess V hB a start) N
    exact hm.integrable_sq.aestronglyMeasurable
  apply CompletedArrival.OptionalL2.uniformIntegrable_one_of_dominated hg hf
  intro N
  have hle := ae_qfbStoppedRawProcess_sq_le V hB a start hτ hfin htail N
  have hnonneg : 0 ≤ᵐ[P] g N := condExp_nonneg (ae_of_all P fun z => sq_nonneg _)
  filter_upwards [hle, hnonneg] with z hz hn
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hn]
  exact hz

/-- Uniform integrability of the truncated stopped bracket family. -/
theorem uniformIntegrable_qfbStoppedBracket {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw a.1 start).real
      {z | (k : WithTop ℕ) < τ z}) :
    UniformIntegrable (qfbStoppedBracket V a start τ) 1
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  have hi := integrable_qfbTerminalBracket V hB a start hτ hfin htail
  have hg : UniformIntegrable (fun _ : ℕ => qfbTerminalBracket V a start τ) 1 P :=
    uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hi)
  apply CompletedArrival.OptionalL2.uniformIntegrable_one_of_dominated hg
    (fun N => (integrable_qfbStoppedBracket V hB a start hτ N).aestronglyMeasurable)
  intro N
  filter_upwards [ae_qfbStoppedBracket_le_terminal V a start hfin] with z hz
  rw [Real.norm_of_nonneg (qfbStoppedBracket_nonneg V a start τ N z),
    Real.norm_of_nonneg (qfbTerminalBracket_nonneg V a start τ z)]
  exact hz N

/-- Algebraic truncated stopped compensated square. -/
def qfbStoppedCompensatedSquare {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (τ : QuenchedSpace → WithTop ℕ) (N : ℕ) (z : QuenchedSpace) : ℝ :=
  (qfbStoppedRawProcess V a start τ N z) ^ 2 - qfbStoppedBracket V a start τ N z

/-- Algebraic terminal compensated square. -/
def qfbTerminalCompensatedSquare {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (τ : QuenchedSpace → WithTop ℕ) (z : QuenchedSpace) : ℝ :=
  (qfbTerminalRawProcess V a start τ z) ^ 2 - qfbTerminalBracket V a start τ z

/-- Uniform integrability of the stopped compensated squares. -/
theorem uniformIntegrable_qfbStoppedCompensatedSquare {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw a.1 start).real
      {z | (k : WithTop ℕ) < τ z}) :
    UniformIntegrable (qfbStoppedCompensatedSquare V a start τ) 1
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let Sq : ℕ → QuenchedSpace → ℝ := fun N z => (qfbStoppedRawProcess V a start τ N z) ^ 2
  let A := qfbStoppedBracket V a start τ
  have hs := uniformIntegrable_qfbStoppedSquare V hB a start hτ hfin htail
  have ha := uniformIntegrable_qfbStoppedBracket V hB a start hτ hfin htail
  change UniformIntegrable (Sq - A) 1 P
  refine ⟨fun N => (hs.1 N).sub (ha.1 N), hs.2.1.sub ha.2.1 le_rfl hs.1 ha.1, ?_⟩
  obtain ⟨Cs, hCs⟩ := hs.2.2
  obtain ⟨Ca, hCa⟩ := ha.2.2
  refine ⟨Cs + Ca, fun N => (eLpNorm_sub_le (hs.1 N) (ha.1 N) le_rfl).trans ?_⟩
  exact (add_le_add (hCs N) (hCa N)).trans_eq (ENNReal.coe_add _ _).symm

/-- Integrability of each stopped compensated square. -/
theorem integrable_qfbStoppedCompensatedSquare {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ) (N : ℕ) :
    Integrable (qfbStoppedCompensatedSquare V a start τ N)
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  have hs : Integrable (fun z => (qfbStoppedRawProcess V a start τ N z) ^ 2)
      (dynkinQuenchedClockSkeletonLaw a.1 start) :=
    (memLp_stoppedProcess hτ (memLp_qfbRawCompletedProcess V hB a start) N).integrable_sq
  exact hs.sub (integrable_qfbStoppedBracket V hB a start hτ N)

/-- Integrability of the terminal compensated square. -/
theorem integrable_qfbTerminalCompensatedSquare {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw a.1 start).real
      {z | (k : WithTop ℕ) < τ z}) :
    Integrable (qfbTerminalCompensatedSquare V a start τ)
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  have hs : Integrable (fun z => (qfbTerminalRawProcess V a start τ z) ^ 2)
      (dynkinQuenchedClockSkeletonLaw a.1 start) :=
    (memLp_qfbTerminalRawProcess V hB a start hτ hfin htail).integrable_sq
  exact hs.sub (integrable_qfbTerminalBracket V hB a start hτ hfin htail)

/-- AE convergence of stopped compensated squares to the terminal value. -/
theorem ae_tendsto_qfbStoppedCompensatedSquare {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start, τ z ≠ ⊤) :
    ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start,
      Tendsto (fun N => qfbStoppedCompensatedSquare V a start τ N z) atTop
        (𝓝 (qfbTerminalCompensatedSquare V a start τ z)) := by
  filter_upwards [ae_tendsto_qfbStoppedRawProcess V a start hfin,
    ae_tendsto_qfbStoppedBracket V a start hfin] with z hM hA
  exact (hM.pow 2).sub hA

/-- **Unbounded optional second-moment sampling of the qfb compensated
square.** -/
theorem integral_qfbTerminalCompensatedSquare {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw a.1 start).real
      {z | (k : WithTop ℕ) < τ z}) :
    (∫ z, qfbTerminalCompensatedSquare V a start τ z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) = 0 := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  have hlim : ∀ᵐ z ∂P, Tendsto (fun N => qfbStoppedCompensatedSquare V a start τ N z)
      atTop (𝓝 (qfbTerminalCompensatedSquare V a start τ z)) :=
    ae_tendsto_qfbStoppedCompensatedSquare V a start hfin
  have hui := uniformIntegrable_qfbStoppedCompensatedSquare V hB a start hτ hfin htail
  have hterm := integrable_qfbTerminalCompensatedSquare V hB a start hτ hfin htail
  have hLp : Tendsto (fun N => eLpNorm
      (qfbStoppedCompensatedSquare V a start τ N - qfbTerminalCompensatedSquare V a start τ) 1 P)
      atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hui.1
      (memLp_one_iff_integrable.mpr hterm) hui.2.1 hlim
  have hInt := CompletedArrival.OptionalL2.tendsto_integral_of_tendsto_eLpNorm_sub_one
    (f := qfbStoppedCompensatedSquare V a start τ)
    (g := qfbTerminalCompensatedSquare V a start τ) (μ := P)
    (integrable_qfbStoppedCompensatedSquare V hB a start hτ) hterm hLp
  have hzero (N : ℕ) : (∫ z, qfbStoppedCompensatedSquare V a start τ N z ∂P) = 0 := by
    change (∫ z, stoppedProcess (qfbCompensatedSquare V a start) τ N z ∂P) = 0
    exact integral_stopped_qfbCompensatedSquare V hB a start hτ N
  have hIntZero : Tendsto (fun N => ∫ z, qfbStoppedCompensatedSquare V a start τ N z ∂P)
      atTop (𝓝 0) := by
    simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact tendsto_nhds_unique hInt hIntZero

/-- **Exact unbounded stopped qfb second-moment/bracket identity.** -/
theorem integral_qfbTerminalRawProcess_sq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) {τ : QuenchedSpace → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw a.1 start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw a.1 start).real
      {z | (k : WithTop ℕ) < τ z}) :
    (∫ z, (qfbTerminalRawProcess V a start τ z) ^ 2
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) =
      ∫ z, qfbTerminalBracket V a start τ z ∂dynkinQuenchedClockSkeletonLaw a.1 start := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  have hzero := integral_qfbTerminalCompensatedSquare V hB a start hτ hfin htail
  have hs : Integrable (fun z => (qfbTerminalRawProcess V a start τ z) ^ 2) P :=
    (memLp_qfbTerminalRawProcess V hB a start hτ hfin htail).integrable_sq
  have hbr := integrable_qfbTerminalBracket V hB a start hτ hfin htail
  change (∫ z, ((qfbTerminalRawProcess V a start τ z) ^ 2 -
    qfbTerminalBracket V a start τ z) ∂P) = 0 at hzero
  rw [integral_sub hs hbr] at hzero
  exact sub_eq_zero.mp hzero

/-- Native first-arrival qfb stopped value is square integrable. -/
theorem memLp_qfbRawCompletedProcess_firstArrivalAfter_two {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ≥0) :
    MemLp (stoppedValue (qfbRawCompletedProcess V a start) (firstArrivalAfter (s : ℝ))) 2
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  exact memLp_qfbTerminalRawProcess V hB a start
    (isStoppingTime_firstArrivalAfter s.coe_nonneg)
    (firstArrivalAfter_ne_top_ae a.1 start s) (summable_tail_firstArrivalAfter a.1 start s)

/-- Native first-arrival qfb terminal bracket is integrable. -/
theorem integrable_qfbBracket_firstArrivalAfter {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ≥0) :
    Integrable (stoppedValue (qfbCumulativeBracket V a start) (firstArrivalAfter (s : ℝ)))
      (dynkinQuenchedClockSkeletonLaw a.1 start) := by
  exact integrable_qfbTerminalBracket V hB a start
    (isStoppingTime_firstArrivalAfter s.coe_nonneg)
    (firstArrivalAfter_ne_top_ae a.1 start s) (summable_tail_firstArrivalAfter a.1 start s)

/-- **First-arrival qfb optional second-moment identity.** -/
theorem integral_qfbRawCompletedProcess_firstArrivalAfter_sq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (s : ℝ≥0) :
    (∫ z, (stoppedValue (qfbRawCompletedProcess V a start)
        (firstArrivalAfter (s : ℝ)) z) ^ 2 ∂dynkinQuenchedClockSkeletonLaw a.1 start) =
      ∫ z, stoppedValue (qfbCumulativeBracket V a start)
        (firstArrivalAfter (s : ℝ)) z ∂dynkinQuenchedClockSkeletonLaw a.1 start := by
  exact integral_qfbTerminalRawProcess_sq V hB a start
    (isStoppingTime_firstArrivalAfter s.coe_nonneg)
    (firstArrivalAfter_ne_top_ae a.1 start s) (summable_tail_firstArrivalAfter a.1 start s)

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
