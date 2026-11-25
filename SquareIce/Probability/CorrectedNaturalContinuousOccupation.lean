import SquareIce.Probability.CorrectedNaturalOccupationAdaptation
import SquareIce.Probability.TauCetiUniformLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate
open SquareIce.FullPlaneWalk.PhysicalNaturalPrefixOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation

/-- The one common good-clock event identifies every reconstructed value with
its literal occupation, at all times simultaneously. -/
theorem correctedNaturalOccupationVersionProcess_eq_of_good
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    {z : QuenchedSpace} (hz : GoodRateTwoGaps z.1) (s : ℝ≥0) :
    correctedNaturalOccupationVersionProcess R s z =
      fixedTimePhysicalBracketOccupation i F ω start s z := by
  let k := (goodJumpClock z.1 hz).count (s : ℝ)
  have hk : z ∈ quenchedStraddle (s : ℝ) k :=
    mem_quenchedStraddle_count z hz s.coe_nonneg
  exact correctedNaturalOccupationVersion_eq_occupation_of_mem_goodStratum
    (R s) ⟨hk, hz⟩

/-- In particular the reconstructed process is indistinguishable from the
literal continuous occupation on one common almost-everywhere event. -/
theorem ae_correctedNaturalOccupationVersionProcess_eq
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ s : ℝ≥0,
      correctedNaturalOccupationVersionProcess R s z =
        fixedTimePhysicalBracketOccupation i F ω start s z := by
  filter_upwards [ae_goodRateTwoGaps_independentQuenchedLaw ω start] with z hz
  exact correctedNaturalOccupationVersionProcess_eq_of_good R hz

/-- The reconstructed natural version has almost-surely continuous paths.
This proof uses the common good-clock event, not an uncountable intersection
of separately selected fixed-time null sets. -/
theorem ae_continuous_correctedNaturalOccupationVersionProcess
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      Continuous (fun s => correctedNaturalOccupationVersionProcess R s z) := by
  filter_upwards [ae_goodRateTwoGaps_independentQuenchedLaw ω start] with z hz
  have heq : (fun s => correctedNaturalOccupationVersionProcess R s z) =
      (fun s => fixedTimePhysicalBracketOccupation i F ω start s z) := by
    funext s
    exact correctedNaturalOccupationVersionProcess_eq_of_good R hz s
  rw [heq]
  exact continuous_fixedTimePhysicalBracketOccupation i F ω start z

/-- Deterministic dilations approaching time from the past. -/
noncomputable def occupationTimeDilation (n : ℕ) : ℝ≥0 :=
  1 - (1 / 2 : ℝ≥0) ^ (n ^ 2 + 1)

lemma occupationTimeDilation_coe (n : ℕ) :
    (occupationTimeDilation n : ℝ) = 1 - (1 / 2 : ℝ) ^ (n ^ 2 + 1) := by
  unfold occupationTimeDilation
  rw [NNReal.coe_sub]
  · simp
  · exact pow_le_one₀ (by positivity) (by norm_num)

lemma occupationTimeDilation_le_one (n : ℕ) : occupationTimeDilation n ≤ 1 := by
  exact tsub_le_self

lemma occupationTimeDilation_mono : Monotone occupationTimeDilation := by
  intro a b hab
  unfold occupationTimeDilation
  apply tsub_le_tsub_left
  apply pow_le_pow_of_le_one (by norm_num : (0 : ℝ≥0) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
  exact Nat.add_le_add_right (Nat.pow_le_pow_left hab 2) 1

lemma occupationTimeDilation_sub_coe_le (n : ℕ) :
    (occupationTimeDilation (n + 1) : ℝ) - occupationTimeDilation n ≤
      (1 / 2 : ℝ) ^ (n ^ 2 + 1) := by
  rw [occupationTimeDilation_coe, occupationTimeDilation_coe]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ ((n + 1) ^ 2 + 1) := by positivity
  linarith

lemma tendsto_occupationTimeDilation :
    Tendsto occupationTimeDilation atTop (𝓝 1) := by
  rw [← NNReal.tendsto_coe]
  simp only [occupationTimeDilation_coe, NNReal.coe_one]
  have hexp : Tendsto (fun n : ℕ => n ^ 2 + 1) atTop atTop := by
    apply tendsto_atTop_mono (l := atTop) (f := id) _ tendsto_id
    intro n
    have hn : n ≤ n ^ 2 := by
      cases n with
      | zero => simp
      | succ n =>
          simp [pow_two]
    simp only [id_eq]
    omega
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp hexp
  simpa [Function.comp_def] using tendsto_const_nhds.sub hpow

/-- Genuine continuous-time approximants: the reconstructed version evaluated
at a deterministic past dilation. -/
noncomputable def correctedNaturalOccupationApproximant
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (n : ℕ) (t : ℝ≥0) (z : QuenchedSpace) : ℝ :=
  correctedNaturalOccupationVersionProcess R (occupationTimeDilation n * t) z

lemma correctedNaturalOccupationApproximant_eq_of_good
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    {z : QuenchedSpace} (hz : GoodRateTwoGaps z.1) (n : ℕ) (t : ℝ≥0) :
    correctedNaturalOccupationApproximant R n t z =
      fixedTimePhysicalBracketOccupation i F ω start (occupationTimeDilation n * t) z := by
  exact correctedNaturalOccupationVersionProcess_eq_of_good R hz _

/-- Past dilation preserves exact strong adaptation on the raw filtration. -/
theorem stronglyAdapted_correctedNaturalOccupationApproximant
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) (n : ℕ) :
    StronglyAdapted (correctedNaturalFiltration i F ω start)
      (correctedNaturalOccupationApproximant R n) := by
  intro t
  exact (stronglyAdapted_correctedNaturalOccupationVersionProcess R
    (occupationTimeDilation n * t)).mono
      ((correctedNaturalFiltration i F ω start).mono
        (mul_le_of_le_one_left t.2 (occupationTimeDilation_le_one n)))

/-- Every dilated approximant is almost-surely continuous, using the same good
clock event for every index and every horizon. -/
theorem ae_continuous_correctedNaturalOccupationApproximant
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) (n : ℕ) :
    ∀ᵐ z ∂independentQuenchedLaw ω start,
      Continuous (fun t => correctedNaturalOccupationApproximant R n t z) := by
  filter_upwards [ae_goodRateTwoGaps_independentQuenchedLaw ω start] with z hz
  have heq : (fun t => correctedNaturalOccupationApproximant R n t z) =
      (fun t => fixedTimePhysicalBracketOccupation i F ω start
        (occupationTimeDilation n * t) z) := by
    funext t
    exact correctedNaturalOccupationApproximant_eq_of_good R hz n t
  rw [heq]
  exact (continuous_fixedTimePhysicalBracketOccupation i F ω start z).comp
    (continuous_const.mul continuous_id)

/-- On the common good-clock event, successive approximants have a genuine
uniform Lipschitz increment bound on every bounded horizon. -/
theorem norm_correctedNaturalOccupationApproximant_succ_sub_le_of_good
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    {z : QuenchedSpace} (hz : GoodRateTwoGaps z.1) (n : ℕ) {t T : ℝ≥0}
    (ht : t ≤ T) :
    ‖correctedNaturalOccupationApproximant R (n + 1) t z -
      correctedNaturalOccupationApproximant R n t z‖ ≤
    2 * completedJumpEnergyCap i F ω start *
      ((1 / 2 : ℝ) ^ (n ^ 2 + 1)) * (T : ℝ) := by
  rw [correctedNaturalOccupationApproximant_eq_of_good R hz,
    correctedNaturalOccupationApproximant_eq_of_good R hz]
  have htime : occupationTimeDilation n * t ≤ occupationTimeDilation (n + 1) * t := by
    exact mul_le_mul_of_nonneg_right
      (occupationTimeDilation_mono (Nat.le_succ n)) t.2
  calc
    _ ≤ 2 * completedJumpEnergyCap i F ω start *
        (((occupationTimeDilation (n + 1) * t : ℝ≥0) : ℝ) -
          ((occupationTimeDilation n * t : ℝ≥0) : ℝ)) := by
      exact norm_fixedTimePhysicalBracketOccupation_sub_le i F ω start htime z
    _ ≤ 2 * completedJumpEnergyCap i F ω start *
        (((occupationTimeDilation (n + 1) * T : ℝ≥0) : ℝ) -
          ((occupationTimeDilation n * T : ℝ≥0) : ℝ)) := by
      simp only [NNReal.coe_mul]
      have htimeR : (occupationTimeDilation n : ℝ) ≤ occupationTimeDilation (n + 1) := by
        exact_mod_cast occupationTimeDilation_mono (Nat.le_succ n)
      have htR : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
      calc
        (2 : ℝ) * completedJumpEnergyCap i F ω start *
            (occupationTimeDilation (n + 1) * (t : ℝ) - occupationTimeDilation n * t) =
            2 * completedJumpEnergyCap i F ω start *
              ((occupationTimeDilation (n + 1) : ℝ) - occupationTimeDilation n) * t := by ring
        _ ≤ 2 * completedJumpEnergyCap i F ω start *
              ((occupationTimeDilation (n + 1) : ℝ) - occupationTimeDilation n) * T := by
          apply mul_le_mul_of_nonneg_left htR
          exact mul_nonneg (mul_nonneg (by norm_num)
            (completedJumpEnergyCap_nonneg i F ω start)) (sub_nonneg.mpr htimeR)
        _ = 2 * completedJumpEnergyCap i F ω start *
            (occupationTimeDilation (n + 1) * (T : ℝ) - occupationTimeDilation n * T) := by ring
    _ ≤ 2 * completedJumpEnergyCap i F ω start *
        ((1 / 2 : ℝ) ^ (n ^ 2 + 1)) * (T : ℝ) := by
      simp only [NNReal.coe_mul]
      calc
        (2 : ℝ) * completedJumpEnergyCap i F ω start *
            (occupationTimeDilation (n + 1) * (T : ℝ) - occupationTimeDilation n * T) =
            2 * completedJumpEnergyCap i F ω start *
              ((occupationTimeDilation (n + 1) : ℝ) - occupationTimeDilation n) * T := by ring
        _ = 2 * completedJumpEnergyCap i F ω start *
            (((occupationTimeDilation (n + 1) : ℝ) - occupationTimeDilation n) * T) := by ring
        _ ≤ 2 * completedJumpEnergyCap i F ω start *
            (((1 / 2 : ℝ) ^ (n ^ 2 + 1)) * T) := by
          apply mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (occupationTimeDilation_sub_coe_le n) T.2)
          exact mul_nonneg (by norm_num) (completedJumpEnergyCap_nonneg i F ω start)
        _ = 2 * completedJumpEnergyCap i F ω start *
            ((1 / 2 : ℝ) ^ (n ^ 2 + 1)) * (T : ℝ) := by ring

end

end SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupation

namespace SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate
open SquareIce.FullPlaneWalk.PhysicalNaturalPrefixOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation

/-- A finite measure series is finite when all sufficiently late terms have
outer measure zero.  No measurability of the exceptional sets is needed. -/
lemma tsum_measure_ne_top_of_eventually_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (A : ℕ → Set Ω) (hA : ∀ᶠ n in atTop, P (A n) = 0) :
    (∑' n, P (A n)) ≠ ∞ := by
  rw [eventually_atTop] at hA
  obtain ⟨N, hN⟩ := hA
  let a : ℕ → ℝ≥0 := fun n => (P (A n)).toNNReal
  have hzero : ∀ n, N ≤ n → a n = 0 := by
    intro n hn
    simp [a, hN n hn]
  have hfin : Function.HasFiniteSupport a := by
    apply (Set.finite_Iio N).subset
    intro n hn
    by_contra hnN
    exact hn (hzero n (by simpa using hnN))
  have hsum : Summable a := summable_of_hasFiniteSupport hfin
  have heq : (∑' n, P (A n)) = ∑' n, (a n : ℝ≥0∞) := by
    apply tsum_congr
    intro n
    exact (ENNReal.coe_toNNReal (measure_ne_top P (A n))).symm
  rw [heq, ENNReal.tsum_coe_ne_top_iff_summable]
  exact hsum

/-- On one good fibre, dilation evaluates the actual continuous occupation at
its dilated time and hence converges at every fixed time. -/
theorem tendsto_correctedNaturalOccupationApproximant_of_good
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    {z : QuenchedSpace} (hz : GoodRateTwoGaps z.1) (t : ℝ≥0) :
    Tendsto (fun n => correctedNaturalOccupationApproximant R n t z) atTop
      (𝓝 (fixedTimePhysicalBracketOccupation i F ω start t z)) := by
  have htime : Tendsto (fun n => occupationTimeDilation n * t) atTop (𝓝 t) := by
    simpa using tendsto_occupationTimeDilation.mul_const t
  have hcont := (continuous_fixedTimePhysicalBracketOccupation i F ω start z).tendsto t
  have hlim := hcont.comp htime
  simp_rw [correctedNaturalOccupationApproximant_eq_of_good R hz]
  exact hlim

/-- Fixed-time convergence in measure is a consequence of the common
good-clock event and ambient strong measurability of each approximant. -/
theorem tendstoInMeasure_correctedNaturalOccupationApproximant
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) (t : ℝ≥0) :
    TendstoInMeasure (independentQuenchedLaw ω start)
      (fun n => correctedNaturalOccupationApproximant R n t) atTop
      (fixedTimePhysicalBracketOccupation i F ω start t) := by
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    exact ((stronglyAdapted_correctedNaturalOccupationApproximant R n t).mono
      ((correctedNaturalFiltration i F ω start).le t)).aestronglyMeasurable
  · filter_upwards [ae_goodRateTwoGaps_independentQuenchedLaw ω start] with z hz
    exact tendsto_correctedNaturalOccupationApproximant_of_good R hz t

/-- Supergeometric past dilation makes the uniform error eventually smaller
than the summable geometric threshold on each fixed horizon. -/
theorem eventually_norm_correctedNaturalOccupationApproximant_succ_sub_le
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) (T : ℝ≥0) :
    ∀ᶠ n in atTop, ∀ {z : QuenchedSpace}, GoodRateTwoGaps z.1 →
      ∀ {t : ℝ≥0}, t ≤ T →
        ‖correctedNaturalOccupationApproximant R (n + 1) t z -
          correctedNaturalOccupationApproximant R n t z‖ ≤ (1 / 2 : ℝ) ^ n := by
  let K : ℝ := 2 * completedJumpEnergyCap i F ω start * (T : ℝ)
  have hK : 0 ≤ K := by
    exact mul_nonneg (mul_nonneg (by norm_num) (completedJumpEnergyCap_nonneg i F ω start)) T.2
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hKpow : Tendsto (fun n => K * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using hpow.const_mul K
  have hev : ∀ᶠ n in atTop, K * (1 / 2 : ℝ) ^ n ≤ 1 :=
    hKpow.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hev] with n hn
  intro z hz t ht
  have hexp : 2 * n ≤ n ^ 2 + 1 := by
    have hreal : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 + 1 := by
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    exact_mod_cast hreal
  have hpow_le : (1 / 2 : ℝ) ^ (n ^ 2 + 1) ≤ (1 / 2 : ℝ) ^ (2 * n) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
  calc
    _ ≤ 2 * completedJumpEnergyCap i F ω start *
        ((1 / 2 : ℝ) ^ (n ^ 2 + 1)) * (T : ℝ) :=
      norm_correctedNaturalOccupationApproximant_succ_sub_le_of_good R hz n ht
    _ = K * (1 / 2 : ℝ) ^ (n ^ 2 + 1) := by simp only [K]; ring
    _ ≤ K * (1 / 2 : ℝ) ^ (2 * n) := mul_le_mul_of_nonneg_left hpow_le hK
    _ = (K * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n := by
      rw [two_mul, pow_add]
      ring
    _ ≤ 1 * (1 / 2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (1 / 2 : ℝ) ^ n := one_mul _

/-- The literal summable uniform increment-error outer-measure premise.  On
each horizon all late exceptional sets lie in the common null bad-clock
fibre; earlier sets need no measurability or numerical probability bound. -/
theorem summableUniformError_correctedNaturalOccupationApproximant
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) :
    ∀ T : ℕ, (∑' n, (independentQuenchedLaw ω start)
      {z | ∃ t ≤ (T : ℝ≥0), (1 / 2 : ℝ) ^ n <
        ‖correctedNaturalOccupationApproximant R (n + 1) t z -
          correctedNaturalOccupationApproximant R n t z‖}) ≠ ∞ := by
  intro T
  apply tsum_measure_ne_top_of_eventually_eq_zero
  filter_upwards [eventually_norm_correctedNaturalOccupationApproximant_succ_sub_le
    R (T : ℝ≥0)] with n hn
  apply measure_mono_null _ (ae_iff.mp (ae_goodRateTwoGaps_independentQuenchedLaw ω start))
  intro z hz hzg
  obtain ⟨t, ht, hlt⟩ := hz
  exact (not_lt_of_ge (hn hzg ht)) hlt

/-- **Continuous corrected-natural occupation version from genuine
approximants.**  The reconstruction premise is unchanged and no natural null
completion is assumed.  Besides fixed-time versions, the selected process is
indistinguishable from the literal continuous occupation on one common AE
event, and it is the common-horizon uniform limit of the dilated approximants. -/
theorem exists_continuous_stronglyAdapted_occupationVersion
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) :
    ∃ Y : ℝ≥0 → QuenchedSpace → ℝ,
      StronglyAdapted (correctedNaturalFiltration i F ω start) Y ∧
      (∀ t, Y t =ᵐ[independentQuenchedLaw ω start]
        fixedTimePhysicalBracketOccupation i F ω start t) ∧
      (∀ᵐ z ∂independentQuenchedLaw ω start,
        Continuous (fun t => Y t z) ∧ ∀ T : ℝ≥0,
          TendstoUniformlyOn (fun n t => correctedNaturalOccupationApproximant R n t z)
            (fun t => Y t z) atTop (Set.Iic T)) ∧
      ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ t,
        Y t z = fixedTimePhysicalBracketOccupation i F ω start t z := by
  let P := independentQuenchedLaw ω start
  let N := correctedNaturalFiltration i F ω start
  let X := correctedNaturalOccupationApproximant R
  let O := fixedTimePhysicalBracketOccupation i F ω start
  obtain ⟨Y, hY, hversion, hlim⟩ :=
    TauCeti.Probability.exists_continuous_stronglyAdapted_version_of_summable
      (P := P) (ℱ := N) (X := X) (u := fun n => (1 / 2 : ℝ) ^ n)
      (stronglyAdapted_correctedNaturalOccupationApproximant R)
      (ae_continuous_correctedNaturalOccupationApproximant R)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      (summableUniformError_correctedNaturalOccupationApproximant R)
      (tendstoInMeasure_correctedNaturalOccupationApproximant R)
  refine ⟨Y, hY, hversion, hlim, ?_⟩
  filter_upwards [hlim, ae_goodRateTwoGaps_independentQuenchedLaw ω start] with z hlimz hz
  intro t
  exact tendsto_nhds_unique ((hlimz.2 t).tendsto_at (Set.mem_Iic.mpr le_rfl))
    (tendsto_correctedNaturalOccupationApproximant_of_good R hz t)

end

end SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupation
