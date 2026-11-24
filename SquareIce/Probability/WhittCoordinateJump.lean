import SquareIce.Probability.WhittCorrectedContinuousJump

set_option maxHeartbeats 1000000

/-!
# Coordinatewise continuous corrected jumps for Whitt

Whitt's Theorem 2.1(ii) has a separate expected maximal-squared-jump condition
for every real martingale coordinate. Wave 67 controls the squared Euclidean
norm of the two-dimensional continuous corrected jump. This module makes the
coordinate statistic literal and derives each coordinate condition from that
same estimate, including its integrability and measurability. The statistic
is evaluated on the actual continuous path at the realized clock, rather than
being identified with the completed-arrival stopped process.

No bracket, tightness, Brownian-limit or QIP hypothesis is introduced here.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.WhittCoordinateJump

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump
open SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump
open RealizedTrajectory RealizedTrajectory.Canonical

/-- Coordinate projection from the real planar `L²` space. -/
def planarCoordinate (i : Axis) (x : WithLp 2 (ℝ × ℝ)) : ℝ :=
  if i = 0 then x.fst else x.snd

private lemma nnnorm_planarCoordinate_le (i : Axis) (x : WithLp 2 (ℝ × ℝ)) :
    ‖planarCoordinate i x‖₊ ≤ ‖x‖₊ := by
  fin_cases i
  · simpa [planarCoordinate] using WithLp.nnnorm_fst_le ℝ x
  · simpa [planarCoordinate] using WithLp.nnnorm_snd_le ℝ x

/-- Largest squared jump of one real coordinate before a finite skeleton count. -/
noncomputable def maxSquaredCoordinateJump
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (q : ℕ × (ℕ → Choice)) (i : Axis) : ℝ :=
  ↑((Finset.range q.1).sup fun k =>
    ‖planarCoordinate i (correctedSkeletonJump u ω start q.2 k)‖₊ ^ 2)

private lemma maxSquaredCoordinateJump_le_maxSquaredJump
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (q : ℕ × (ℕ → Choice)) (i : Axis) :
    maxSquaredCoordinateJump u ω start q i ≤ maxSquaredJump u ω start q := by
  unfold maxSquaredCoordinateJump maxSquaredJump
  norm_cast
  apply Finset.sup_le
  intro k hk
  exact (pow_le_pow_left₀ bot_le (nnnorm_planarCoordinate_le i _) 2).trans
    (Finset.le_sup (f := fun k => ‖correctedSkeletonJump u ω start q.2 k‖₊ ^ 2) hk)

private lemma measurable_planarCoordinate (i : Axis) :
    Measurable (planarCoordinate i) := by
  fin_cases i
  · change Measurable (fun x : WithLp 2 (ℝ × ℝ) => x.fst)
    exact (WithLp.continuous_fst (p := (2 : ℝ≥0∞)) (α := ℝ) (β := ℝ)).measurable
  · change Measurable (fun x : WithLp 2 (ℝ × ℝ) => x.snd)
    exact (WithLp.continuous_snd (p := (2 : ℝ≥0∞)) (α := ℝ) (β := ℝ)).measurable

private lemma measurable_maxSquaredCoordinateJump
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) (i : Axis) :
    Measurable (fun q => maxSquaredCoordinateJump u ω start q i) := by
  let F : (ℕ → Choice) → ℕ → ℝ≥0 := fun C n =>
    (Finset.range n).sup fun k =>
      ‖planarCoordinate i (correctedSkeletonJump u ω start C k)‖₊ ^ 2
  have hF : Measurable F := measurable_pi_lambda _ (fun n => by
    apply measurable_finset_sup_nnreal
    intro k _hk
    exact ((measurable_planarCoordinate i).comp
      (measurable_correctedSkeletonJump hu ω start k)).nnnorm.pow_const 2)
  change Measurable (fun q : ℕ × (ℕ → Choice) => (F q.2 q.1 : ℝ))
  exact measurable_subtype_coe.comp (measurable_nat_eval.comp
    (measurable_fst.prodMk (hF.comp measurable_snd)))

/-- Normalized expected-coordinate statistic on the original canonical path. -/
noncomputable def canonicalNormalizedMaxSquaredCoordinateJump
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t a : ℝ)
    (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis) : ℝ :=
  maxSquaredCoordinateJump u ω start (countSkeletonAt realCount t z) i / a ^ 2

private lemma measurable_canonicalNormalizedMaxSquaredCoordinateJump
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) (t a : ℝ) (i : Axis) :
    Measurable (fun z => canonicalNormalizedMaxSquaredCoordinateJump u ω start t a z i) := by
  exact ((measurable_maxSquaredCoordinateJump hu ω start i).comp
    (measurable_countSkeletonAt realCount t (measurable_realCount t))).div_const _

/-- Largest squared coordinate jump at realized-clock arrivals through `t`,
including an arrival at the endpoint. -/
noncomputable def continuousMaxSquaredCoordinateJump
    (u : Environment → WithLp 2 (ℝ × ℝ)) (clock : JumpClock)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (t : ℝ) (i : Axis) : ℝ :=
  ↑((Finset.range (clock.count t)).sup fun k =>
    ‖planarCoordinate i (continuousCorrectedVectorJump u ω start C k)‖₊ ^ 2)

/-- The actual real-time coordinate statistic on the canonical path, with the
same inverse-square normalization as the vector Wave 67 statistic. -/
noncomputable def canonicalNormalizedContinuousMaxSquaredCoordinateJump
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t a : ℝ)
    (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis) : ℝ :=
  continuousMaxSquaredCoordinateJump u (realizedJumpClock z.1) ω start z.2 t i / a ^ 2

/-- The continuous coordinate maximum is dominated by the continuous Euclidean
maximum before normalization. -/
theorem continuousMaxSquaredCoordinateJump_le
    (u : Environment → WithLp 2 (ℝ × ℝ)) (clock : JumpClock)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (t : ℝ) (i : Axis) :
    continuousMaxSquaredCoordinateJump u clock ω start C t i ≤
      continuousMaxSquaredJump u clock ω start C t := by
  unfold continuousMaxSquaredCoordinateJump continuousMaxSquaredJump
  norm_cast
  apply Finset.sup_le
  intro k hk
  exact (pow_le_pow_left₀ bot_le (nnnorm_planarCoordinate_le i _) 2).trans
    (Finset.le_sup (f := fun k => ‖continuousCorrectedVectorJump u ω start C k‖₊ ^ 2) hk)

/-- Normalization preserves the coordinate/vector comparison, with no sign
assumption on `a`. -/
theorem canonicalNormalizedContinuousMaxSquaredCoordinateJump_le
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t a : ℝ)
    (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis) :
    canonicalNormalizedContinuousMaxSquaredCoordinateJump u ω start t a z i ≤
      canonicalNormalizedContinuousMaxSquaredJump u ω start t a z := by
  unfold canonicalNormalizedContinuousMaxSquaredCoordinateJump
    canonicalNormalizedContinuousMaxSquaredJump
  exact div_le_div_of_nonneg_right
    (continuousMaxSquaredCoordinateJump_le u _ ω start z.2 t i) (sq_nonneg a)

/-- Every normalized coordinate maximum is nonnegative. -/
theorem canonicalNormalizedContinuousMaxSquaredCoordinateJump_nonneg
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t a : ℝ)
    (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis) :
    0 ≤ canonicalNormalizedContinuousMaxSquaredCoordinateJump u ω start t a z i := by
  exact div_nonneg (NNReal.coe_nonneg _) (sq_nonneg a)

private lemma continuousMaxSquaredCoordinateJump_eq_skeleton_of_count
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t a : ℝ)
    (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis)
    (hcount : realCount z.1 t = (realizedJumpClock z.1).count t) :
    canonicalNormalizedContinuousMaxSquaredCoordinateJump u ω start t a z i =
      canonicalNormalizedMaxSquaredCoordinateJump u ω start t a z i := by
  unfold canonicalNormalizedContinuousMaxSquaredCoordinateJump
    continuousMaxSquaredCoordinateJump canonicalNormalizedMaxSquaredCoordinateJump
    maxSquaredCoordinateJump countSkeletonAt
  simp only [hcount]
  congr 3
  ext k
  rw [continuousCorrectedVectorJump_eq_correctedSkeletonJump]

/-- On the full-probability canonical/realized-count fibre, the real-time
coordinate statistic agrees exactly with its measurable skeleton representative. -/
theorem ae_canonicalNormalizedContinuousMaxSquaredCoordinateJump_eq_skeleton
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t a : ℝ) (i : Axis) :
    (fun z => canonicalNormalizedContinuousMaxSquaredCoordinateJump
      u ω start t a z i) =ᵐ[independentQuenchedLaw ω start]
      (fun z => canonicalNormalizedMaxSquaredCoordinateJump u ω start t a z i) := by
  have hcounts : ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ r : ℝ,
      realCount z.1 r = ClockBridge.realizedRealCount z.1 r :=
    Measure.quasiMeasurePreserving_fst.ae ClockBridge.ae_realCount_eq_realizedRealCount
  filter_upwards [hcounts] with z hz
  exact continuousMaxSquaredCoordinateJump_eq_skeleton_of_count
    u ω start t a z i (hz t)

/-- Integrability and the exact vector majorant for each real coordinate. The
only probabilistic input is the same completed fourth-jump energy used by
Wave 67. -/
theorem integrable_and_integral_canonicalNormalizedContinuousMaxSquaredCoordinateJump_le
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) (t a : ℝ) (ht : 0 ≤ t)
    (hcorr : Integrable (fun q : ℕ × (ℕ → Choice) =>
      correctorFourthJumpEnergy u ω start q)
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
        (TorusWalk.timeCut_nonneg t))) (i : Axis) :
    Integrable (fun z => canonicalNormalizedContinuousMaxSquaredCoordinateJump
      u ω start t a z i) (independentQuenchedLaw ω start) ∧
    (∫ z, canonicalNormalizedContinuousMaxSquaredCoordinateJump
      u ω start t a z i ∂independentQuenchedLaw ω start) ≤
      ∫ z, canonicalNormalizedContinuousMaxSquaredJump u ω start t a z
        ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  obtain ⟨hvectorInt, _hvectorBound⟩ :=
    integrable_and_integral_canonicalNormalizedContinuousMaxSquaredJump_le_sqrt
      hu ω start t a ht hcorr
  have heq := ae_canonicalNormalizedContinuousMaxSquaredCoordinateJump_eq_skeleton
    u ω start t a i
  have hbound : (fun z => ‖canonicalNormalizedMaxSquaredCoordinateJump
      u ω start t a z i‖) ≤ᵐ[P]
      (fun z => canonicalNormalizedContinuousMaxSquaredJump u ω start t a z) := by
    filter_upwards [heq] with z hz
    rw [← hz, Real.norm_eq_abs, abs_of_nonneg
      (canonicalNormalizedContinuousMaxSquaredCoordinateJump_nonneg u ω start t a z i)]
    exact canonicalNormalizedContinuousMaxSquaredCoordinateJump_le
      u ω start t a z i
  have hskeletonInt : Integrable
      (fun z => canonicalNormalizedMaxSquaredCoordinateJump u ω start t a z i) P :=
    hvectorInt.mono'
      (measurable_canonicalNormalizedMaxSquaredCoordinateJump hu ω start t a i).aestronglyMeasurable
      hbound
  have hInt : Integrable (fun z => canonicalNormalizedContinuousMaxSquaredCoordinateJump
      u ω start t a z i) P := hskeletonInt.congr heq.symm
  refine ⟨hInt, integral_mono hInt hvectorInt (fun z => ?_)⟩
  exact canonicalNormalizedContinuousMaxSquaredCoordinateJump_le u ω start t a z i

/-- **Whitt's coordinatewise process-jump input.** Vanishing normalized
fourth-jump moments imply that the expected maximal squared jump of either
actual real-time corrected coordinate tends to zero. -/
theorem tendsto_integral_canonicalNormalizedContinuousMaxSquaredCoordinateJump
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ))
    (hu : ∀ n, Measurable (U n)) (ω : Environment) (start : Lattice)
    (t a : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n)
    (hcorr : ∀ n, Integrable (fun q : ℕ × (ℕ → Choice) =>
      correctorFourthJumpEnergy (U n) ω start q)
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut (t n))
        (TorusWalk.timeCut_nonneg (t n))))
    (hmoment : Tendsto (fun n =>
      fullPlaneQuenchedCorrectedFourthJumpMoment (U n) ω start (t n) / a n ^ 4)
      atTop (𝓝 0)) (i : Axis) :
    Tendsto (fun n => ∫ z, canonicalNormalizedContinuousMaxSquaredCoordinateJump
      (U n) ω start (t n) (a n) z i ∂independentQuenchedLaw ω start) atTop (𝓝 0) := by
  have hvector := tendsto_integral_canonicalNormalizedContinuousMaxSquaredJump
    U hu ω start t a ht hcorr hmoment
  apply squeeze_zero (fun n => integral_nonneg fun z =>
    canonicalNormalizedContinuousMaxSquaredCoordinateJump_nonneg
      (U n) ω start (t n) (a n) z i) (fun n => ?_) hvector
  exact (integrable_and_integral_canonicalNormalizedContinuousMaxSquaredCoordinateJump_le
    (hu n) ω start (t n) (a n) (ht n) (hcorr n) i).2

end

end SquareIce.FullPlaneWalk.WhittCoordinateJump
