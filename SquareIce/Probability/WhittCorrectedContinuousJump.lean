import SquareIce.Probability.QuenchedChangingFieldFourthJump
import SquareIce.Probability.AEIncrementClockBridge

/-!
# Continuous-time corrected jumps for the Whitt interface

The fourth-jump estimates already control a finite skeleton supremum. Whitt's
FCLT instead concerns jumps of the real-time local martingale. This module
constructs the real two-component corrected path with an arbitrary continuous
compensator, identifies its left limit at every clock arrival, and proves that
the actual path jump is exactly `correctedSkeletonJump`. The compensator is
retained in the path and disappears only from the jump subtraction.

The canonical real-time maximal-square statistic uses the realized clock's
own count. On the full-probability fibre where the canonical and realized
counts agree it equals the older skeleton statistic. Consequently the
existing quenched fourth-moment estimates imply the same expected-maximal-
jump limit for the continuous-time path. This is only Whitt's process-jump
input: predictable brackets, tightness and the FCLT itself remain open.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump
open RealizedTrajectory RealizedTrajectory.Canonical

/-- Physical corrected displacement in one skeleton state. Unlike the old
algebraic jump definition, this state is next sampled at a real-time clock. -/
def continuousCorrectedVectorState
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    WithLp 2 (ℝ × ℝ) :=
  euclideanEmbed (displacement start C n) + u (environmentSeen ω start C n)

/-- A real-time corrected path with continuous compensator `H`. Subtracting
the initial corrector gives the same centered expression as in the paper;
`H` may be the negative Lebesgue occupation compensator. -/
def continuousCorrectedVectorPath
    (u : Environment → WithLp 2 (ℝ × ℝ)) (H : ℝ → WithLp 2 (ℝ × ℝ))
    (clock : JumpClock) (ω : Environment) (start : Lattice)
    (C : ℕ → Choice) (t : ℝ) : WithLp 2 (ℝ × ℝ) :=
  continuousCorrectedVectorState u ω start C (clock.count t) -
    u (environmentSeen ω start C 0) + H t

/-- The negative occupied-state Lebesgue primitive.  This supplies the
continuous compensator used in the corrected-martingale expression; its
occupied-state density is not asserted to be predictable here. -/
noncomputable def continuousOccupationCompensator
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (clock : JumpClock) (A : ℕ → E) (t : ℝ) : E :=
  -(∫ s in (0 : ℝ)..t, A (clock.count s))

/-- Occupied-state time integrals are continuous.  Thus they contribute no
jump either to the corrected process or to a continuous-time integral
bracket. -/
theorem continuous_continuousOccupationCompensator
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (clock : JumpClock) (A : ℕ → E) :
    Continuous (continuousOccupationCompensator clock A) := by
  exact (intervalIntegral.continuous_primitive
    (fun a b => clock.intervalIntegrable_subordinate A a b) 0).neg

/-- The explicit left-limit candidate at the `k`-th arrival. -/
def continuousCorrectedVectorLeftLimit
    (u : Environment → WithLp 2 (ℝ × ℝ)) (H : ℝ → WithLp 2 (ℝ × ℝ))
    (clock : JumpClock) (ω : Environment) (start : Lattice)
    (C : ℕ → Choice) (k : ℕ) : WithLp 2 (ℝ × ℝ) :=
  continuousCorrectedVectorState u ω start C k -
    u (environmentSeen ω start C 0) + H (clock.jumpTime k)

/-- The actual state discontinuity at the `k`-th arrival. -/
def continuousCorrectedVectorJump
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    WithLp 2 (ℝ × ℝ) :=
  continuousCorrectedVectorState u ω start C (k + 1) -
    continuousCorrectedVectorState u ω start C k

private lemma tendsto_count_nhdsLT_jumpTime (clock : JumpClock) (k : ℕ) :
    Tendsto clock.count (𝓝[<] clock.jumpTime k) (𝓝 k) := by
  apply (tendsto_congr' ?_).2 tendsto_const_nhds
  cases k with
  | zero =>
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (clock.count_eq_zero_iff s).2 hs
  | succ k =>
      filter_upwards [Ioo_mem_nhdsLT (clock.strictMono (Nat.lt_succ_self k))] with s hs
      exact (clock.count_eq_succ_iff s k).2 ⟨hs.1.le, hs.2⟩

/-- The real-time path is càdlàg whenever its compensator is continuous. -/
theorem isCadlagPath_continuousCorrectedVectorPath
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) (clock : JumpClock) (ω : Environment)
    (start : Lattice) (C : ℕ → Choice) :
    JumpClock.IsCadlagPath (continuousCorrectedVectorPath u H clock ω start C) := by
  exact ((clock.isCadlagPath_subordinate
    (continuousCorrectedVectorState u ω start C)).sub
      (JumpClock.IsCadlagPath.const (u (environmentSeen ω start C 0)))).add
        (JumpClock.isCadlagPath_of_continuous hH)

private lemma tendsto_count_nhds_of_ne_jumpTime (clock : JumpClock) (t : ℝ)
    (ht : ∀ k, t ≠ clock.jumpTime k) :
    Tendsto clock.count (𝓝 t) (𝓝 (clock.count t)) := by
  apply (tendsto_congr' ?_).2 tendsto_const_nhds
  cases hcount : clock.count t with
  | zero =>
      have ht0 : t < clock.jumpTime 0 := (clock.count_eq_zero_iff t).1 hcount
      filter_upwards [Iio_mem_nhds ht0] with s hs
      exact (clock.count_eq_zero_iff s).2 hs
  | succ k =>
      have hbounds := (clock.count_eq_succ_iff t k).1 hcount
      have hkt : clock.jumpTime k < t := hbounds.1.lt_of_ne (ht k).symm
      filter_upwards [Ioo_mem_nhds hkt hbounds.2] with s hs
      exact (clock.count_eq_succ_iff s k).2 ⟨hs.1.le, hs.2⟩

/-- Away from every clock arrival the corrected path is continuous, so its
only discontinuities are the arrival jumps measured below. -/
theorem continuousAt_continuousCorrectedVectorPath_of_ne_jumpTime
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) (clock : JumpClock) (ω : Environment)
    (start : Lattice) (C : ℕ → Choice) {t : ℝ}
    (ht : ∀ k, t ≠ clock.jumpTime k) :
    ContinuousAt (continuousCorrectedVectorPath u H clock ω start C) t := by
  have hA : Continuous (continuousCorrectedVectorState u ω start C) :=
    continuous_of_discreteTopology
  have hstate := hA.continuousAt.tendsto.comp (tendsto_count_nhds_of_ne_jumpTime clock t ht)
  unfold continuousCorrectedVectorPath
  exact (hstate.sub tendsto_const_nhds).add hH.continuousAt

/-- **Left limit at an arrival.** The limit is evaluated on the state before
the jump; continuity of `H` is used, but no continuity of the corrected path
is assumed. -/
theorem tendsto_continuousCorrectedVectorPath_nhdsLT_jumpTime
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) (clock : JumpClock) (ω : Environment)
    (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    Tendsto (continuousCorrectedVectorPath u H clock ω start C)
      (𝓝[<] clock.jumpTime k)
      (𝓝 (continuousCorrectedVectorLeftLimit u H clock ω start C k)) := by
  have hcount := tendsto_count_nhdsLT_jumpTime clock k
  have hA : Continuous (continuousCorrectedVectorState u ω start C) :=
    continuous_of_discreteTopology
  have hstate : Tendsto
      (fun s => continuousCorrectedVectorState u ω start C (clock.count s))
      (𝓝[<] clock.jumpTime k)
      (𝓝 (continuousCorrectedVectorState u ω start C k)) :=
    hA.continuousAt.tendsto.comp hcount
  have hcomp : Tendsto H (𝓝[<] clock.jumpTime k)
      (𝓝 (H (clock.jumpTime k))) :=
    hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  unfold continuousCorrectedVectorPath continuousCorrectedVectorLeftLimit
  exact (hstate.sub tendsto_const_nhds).add hcomp

@[simp] lemma continuousCorrectedVectorPath_jumpTime
    (u : Environment → WithLp 2 (ℝ × ℝ)) (H : ℝ → WithLp 2 (ℝ × ℝ))
    (clock : JumpClock) (ω : Environment) (start : Lattice)
    (C : ℕ → Choice) (k : ℕ) :
    continuousCorrectedVectorPath u H clock ω start C (clock.jumpTime k) =
      continuousCorrectedVectorState u ω start C (k + 1) -
        u (environmentSeen ω start C 0) + H (clock.jumpTime k) := by
  simp [continuousCorrectedVectorPath, clock.count_jumpTime]

/-- Subtracting the proved left limit from the value at the arrival gives the
actual path jump. The entire continuous compensator cancels exactly. -/
theorem continuousCorrectedVectorPath_sub_leftLimit
    (u : Environment → WithLp 2 (ℝ × ℝ)) (H : ℝ → WithLp 2 (ℝ × ℝ))
    (clock : JumpClock) (ω : Environment) (start : Lattice)
    (C : ℕ → Choice) (k : ℕ) :
    continuousCorrectedVectorPath u H clock ω start C (clock.jumpTime k) -
      continuousCorrectedVectorLeftLimit u H clock ω start C k =
    continuousCorrectedVectorJump u ω start C k := by
  rw [continuousCorrectedVectorPath_jumpTime]
  unfold continuousCorrectedVectorLeftLimit continuousCorrectedVectorJump
  abel

/-- The actual real-time path jump is precisely the algebraic corrected
skeleton jump used by the fourth-moment estimates. -/
theorem continuousCorrectedVectorJump_eq_correctedSkeletonJump
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    continuousCorrectedVectorJump u ω start C k =
      correctedSkeletonJump u ω start C k := by
  unfold continuousCorrectedVectorJump continuousCorrectedVectorState
    correctedSkeletonJump correctorSkeletonJump
  rw [displacement_succ]
  simp only [euclideanEmbed_add]
  abel

/-- Largest squared jump at arrivals up to real time `t`, including an
arrival at the endpoint. This is the finite form of Whitt's process-jump
quantity for the constructed càdlàg path. -/
noncomputable def continuousMaxSquaredJump
    (u : Environment → WithLp 2 (ℝ × ℝ)) (clock : JumpClock)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (t : ℝ) : ℝ :=
  ↑((Finset.range (clock.count t)).sup fun k =>
    ‖continuousCorrectedVectorJump u ω start C k‖₊ ^ 2)

lemma continuousMaxSquaredJump_eq_maxSquaredJump
    (u : Environment → WithLp 2 (ℝ × ℝ)) (clock : JumpClock)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (t : ℝ) :
    continuousMaxSquaredJump u clock ω start C t =
      maxSquaredJump u ω start (clock.count t, C) := by
  unfold continuousMaxSquaredJump maxSquaredJump
  congr 2
  ext k
  rw [continuousCorrectedVectorJump_eq_correctedSkeletonJump]

/-- Real-time process-jump statistic on the original canonical path. -/
noncomputable def canonicalNormalizedContinuousMaxSquaredJump
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t a : ℝ)
    (z : RateTwoClockSpace × (ℕ → Choice)) : ℝ :=
  continuousMaxSquaredJump u (realizedJumpClock z.1) ω start z.2 t / a ^ 2

lemma continuousMaxSquaredJump_nonneg
    (u : Environment → WithLp 2 (ℝ × ℝ)) (clock : JumpClock)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (t : ℝ) :
    0 ≤ continuousMaxSquaredJump u clock ω start C t := by
  rw [continuousMaxSquaredJump_eq_maxSquaredJump]
  exact maxSquaredJump_nonneg u ω start _

lemma canonicalNormalizedContinuousMaxSquaredJump_nonneg
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t a : ℝ)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    0 ≤ canonicalNormalizedContinuousMaxSquaredJump u ω start t a z := by
  exact div_nonneg (continuousMaxSquaredJump_nonneg u _ ω start z.2 t) (sq_nonneg a)

/-- On the good canonical-count fibre, the new real-time statistic and the
old terminal skeleton statistic are literally equal. -/
lemma canonicalNormalizedContinuousMaxSquaredJump_eq_skeleton_of_count
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t a : ℝ)
    (z : RateTwoClockSpace × (ℕ → Choice))
    (hcount : realCount z.1 t = (realizedJumpClock z.1).count t) :
    canonicalNormalizedContinuousMaxSquaredJump u ω start t a z =
      canonicalNormalizedMaxSquaredJump u ω start t a z := by
  unfold canonicalNormalizedContinuousMaxSquaredJump canonicalNormalizedMaxSquaredJump
  rw [continuousMaxSquaredJump_eq_maxSquaredJump]
  simp only [countSkeletonAt, hcount]

/-- The canonical/realized clock bridge transports the comparison to the
actual independent quenched law.  No agreement on the fallback fibre is
asserted. -/
theorem ae_canonicalNormalizedContinuousMaxSquaredJump_eq_skeleton
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t a : ℝ) :
    (fun z => canonicalNormalizedContinuousMaxSquaredJump u ω start t a z) =ᵐ[
      independentQuenchedLaw ω start]
      (fun z => canonicalNormalizedMaxSquaredJump u ω start t a z) := by
  have hcounts : ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ r : ℝ,
      realCount z.1 r = ClockBridge.realizedRealCount z.1 r :=
    Measure.quasiMeasurePreserving_fst.ae ClockBridge.ae_realCount_eq_realizedRealCount
  filter_upwards [hcounts] with z hz
  exact canonicalNormalizedContinuousMaxSquaredJump_eq_skeleton_of_count
    u ω start t a z (hz t)

/-- **Continuous-time Whitt jump estimate.**  The maximal squared jump is for
all realized clock arrivals through `t`; its expectation is controlled by the
same fourth-jump moment as the skeleton supremum. -/
theorem integrable_and_integral_canonicalNormalizedContinuousMaxSquaredJump_le_sqrt
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) (t a : ℝ) (ht : 0 ≤ t)
    (hcorr : Integrable (fun q : ℕ × (ℕ → Choice) =>
      correctorFourthJumpEnergy u ω start q)
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut t)
        (TorusWalk.timeCut_nonneg t))) :
    Integrable (canonicalNormalizedContinuousMaxSquaredJump u ω start t a)
      (independentQuenchedLaw ω start) ∧
    (∫ z, canonicalNormalizedContinuousMaxSquaredJump u ω start t a z
      ∂independentQuenchedLaw ω start) ≤
      Real.sqrt (fullPlaneQuenchedCorrectedFourthJumpMoment u ω start t / a ^ 4) := by
  have heq := ae_canonicalNormalizedContinuousMaxSquaredJump_eq_skeleton
    u ω start t a
  obtain ⟨hint, hbound⟩ := integral_canonicalNormalizedMaxSquaredJump_le_sqrt
    hu ω start t a ht hcorr
  refine ⟨hint.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq]
  exact hbound

/-- The expected maximal squared *continuous-time* jump tends to zero when
the normalized fourth-jump moments do.  This upgrades the old skeleton limit
without adding a new probabilistic premise. -/
theorem tendsto_integral_canonicalNormalizedContinuousMaxSquaredJump
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ))
    (hu : ∀ n, Measurable (U n)) (ω : Environment) (start : Lattice)
    (t a : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n)
    (hcorr : ∀ n, Integrable (fun q : ℕ × (ℕ → Choice) =>
      correctorFourthJumpEnergy (U n) ω start q)
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut (t n))
        (TorusWalk.timeCut_nonneg (t n))))
    (hmoment : Tendsto (fun n =>
      fullPlaneQuenchedCorrectedFourthJumpMoment (U n) ω start (t n) / a n ^ 4)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, canonicalNormalizedContinuousMaxSquaredJump
      (U n) ω start (t n) (a n) z ∂independentQuenchedLaw ω start) atTop (𝓝 0) := by
  have heq : (fun n => ∫ z, canonicalNormalizedContinuousMaxSquaredJump
      (U n) ω start (t n) (a n) z ∂independentQuenchedLaw ω start) =
      (fun n => ∫ z, canonicalNormalizedMaxSquaredJump
        (U n) ω start (t n) (a n) z ∂independentQuenchedLaw ω start) := by
    funext n
    exact integral_congr_ae
      (ae_canonicalNormalizedContinuousMaxSquaredJump_eq_skeleton
        (U n) ω start (t n) (a n))
  rw [heq]
  exact tendsto_integral_canonicalNormalizedMaxSquaredJump
    U hu ω start t a ht hcorr hmoment

/-- Annealed summable fourth-jump errors therefore give the continuous-time
maximal-jump limit on one common full-probability environment event.  This
consumes the existing changing-field Tonelli theorem rather than postulating
its quenched conclusion again. -/
theorem ae_tendsto_integral_canonicalNormalizedContinuousMaxSquaredJump_of_annealed
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ))
    (B : ℕ → ℝ) (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n) (start : Lattice) (t a : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ t n)
    (hsum : Summable (fun n =>
      fullPlaneAnnealedCorrectedFourthJumpMoment D (U n) start (t n) / a n ^ 4)) :
    ∀ᵐ ω ∂D.π, Tendsto (fun n => ∫ z,
      canonicalNormalizedContinuousMaxSquaredJump (U n) ω start (t n) (a n) z
      ∂independentQuenchedLaw ω start) atTop (𝓝 0) := by
  filter_upwards [
    QuenchedChangingField.ae_tendsto_integral_canonicalNormalizedMaxSquaredJump_of_annealed
      D U B hu hB hbound start t a hT hsum] with ω hω
  have heq : (fun n => ∫ z, canonicalNormalizedContinuousMaxSquaredJump
      (U n) ω start (t n) (a n) z ∂independentQuenchedLaw ω start) =
      (fun n => ∫ z, canonicalNormalizedMaxSquaredJump
        (U n) ω start (t n) (a n) z ∂independentQuenchedLaw ω start) := by
    funext n
    exact integral_congr_ae
      (ae_canonicalNormalizedContinuousMaxSquaredJump_eq_skeleton
        (U n) ω start (t n) (a n))
  rw [heq]
  exact hω

end

end SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump
