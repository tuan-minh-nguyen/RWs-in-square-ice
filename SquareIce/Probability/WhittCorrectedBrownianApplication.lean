import SquareIce.Probability.WhittCoordinateJump
import SquareIce.Probability.QuenchedJ1CorrectorRemoval
import Mathlib.Probability.Process.Predictable
import Mathlib.Topology.EMetricSpace.BoundedVariation

set_option maxHeartbeats 1000000

/-!
# A literal bounded-horizon Whitt application interface

This module writes the square-integrable specialization of Whitt's
multidimensional martingale FCLT, Theorem 2.1(ii), for the accelerated real
continuous corrected path. A supplied Whitt theorem is not applied to a bare
function called a bracket: `CorrectedPredictableCovariationCondition` requires
zero initial value, predictability, local finite variation, càdlàg paths, and
the compensating martingale identity for every coordinate product.

The ordinary proof obligation discharged here is the process-jump condition,
using `WhittCoordinateJump`. The final theorem concludes convergence in
distribution of the entire corrected path on every bounded `J₁` horizon. All
other Whitt inputs remain visible arguments. Neither the corrected Brownian
limit nor `qip` is an unconditioned premise of the native jump theorem.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump
open SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump
open SquareIce.FullPlaneWalk.WhittCoordinateJump
open RealizedTrajectory RealizedTrajectory.Canonical

/-- The real continuous corrected path, accelerated by `T` and normalized by
`a`. The raw continuous compensator is evaluated at the accelerated time. -/
noncomputable def normalizedAcceleratedCorrectedPath
    (u : Environment → WithLp 2 (ℝ × ℝ)) (H : ℝ → WithLp 2 (ℝ × ℝ))
    (T a : ℝ) (ω : Environment) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (t : ℝ) : WithLp 2 (ℝ × ℝ) :=
  a⁻¹ • continuousCorrectedVectorPath u H (realizedJumpClock z.1) ω start z.2 (T * t)

/-- Positive acceleration and a continuous compensator give a genuine real-time
càdlàg path after spatial normalization. -/
theorem isCadlagPath_normalizedAcceleratedCorrectedPath
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice) (z : RateTwoClockSpace × (ℕ → Choice)) :
    JumpClock.IsCadlagPath (normalizedAcceleratedCorrectedPath u H T a ω start z) := by
  have hcomp := isCadlagPath_comp_time_of_strictMono
    (isCadlagPath_continuousCorrectedVectorPath u hH
      (realizedJumpClock z.1) ω start z.2)
    (fun t => T * t) (by fun_prop) (fun _ _ h => mul_lt_mul_of_pos_left h hT)
  exact isCadlagPath_map_continuous _ (continuous_const_smul _) hcomp

/-- Whitt's zero-initial-value convention holds when the continuous raw
compensator starts at zero. -/
theorem normalizedAcceleratedCorrectedPath_zero
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : H 0 = 0) (T a : ℝ) (ω : Environment) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    normalizedAcceleratedCorrectedPath u H T a ω start z 0 = 0 := by
  have hcount : (realizedJumpClock z.1).count 0 = 0 :=
    ((realizedJumpClock z.1).count_eq_zero_iff 0).2 (realizedJumpClock z.1).first_pos
  simp [normalizedAcceleratedCorrectedPath, continuousCorrectedVectorPath,
    continuousCorrectedVectorState, hH, hcount, displacement_zero, SquareIce.euclideanEmbed_zero]

/-- Restriction of the accelerated corrected path to the literal bounded
`J₁` path space. -/
noncomputable def normalizedAcceleratedCorrectedBoundedPath
    (U : ℝ≥0) (u : Environment → WithLp 2 (ℝ × ℝ)) (H : ℝ → WithLp 2 (ℝ × ℝ))
    {T : ℝ} (hT : 0 < T) (a : ℝ) {Hcont : Continuous H}
    (ω : Environment) (start : Lattice) (z : RateTwoClockSpace × (ℕ → Choice)) :
    CadlagInterval U (WithLp 2 (ℝ × ℝ)) :=
  restrictRealPath U (normalizedAcceleratedCorrectedPath u H T a ω start z)
    (isCadlagPath_normalizedAcceleratedCorrectedPath u Hcont hT a ω start z)

/-- The maximum absolute jump of a real path on `0 < t ≤ T`, using Mathlib's
literal strict left limit. This is Whitt's `J(X,T)`, including the value at an
endpoint discontinuity. -/
noncomputable def realPathMaxJump (X : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ :=
  sSup (Set.range fun t : Set.Ioc (0 : ℝ≥0) T =>
    |X t.1 - Function.leftLim X t.1|)

private def IsCadlagNNReal {E : Type*} [TopologicalSpace E] (X : ℝ≥0 → E) : Prop :=
  (∀ t, ContinuousWithinAt X (Set.Ioi t) t) ∧
    (∀ t, ∃ l, Tendsto X (𝓝[<] t) (𝓝 l))

/-- The exact predictable-covariation interface used in the square-integrable
specialization of Whitt 2.1(ii). The last conjunct is not an expectation
identity: it requires the compensated coordinate-product process itself to be
a martingale for the same filtration. -/
def CorrectedPredictableCovariationCondition
    (N : ℕ → Filtration ℝ≥0 (inferInstance : MeasurableSpace (RateTwoClockSpace × (ℕ → Choice))))
    (B : ℕ → Axis → Axis → ℝ≥0 → (RateTwoClockSpace × (ℕ → Choice)) → ℝ)
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ))
    (H : ℕ → ℝ → WithLp 2 (ℝ × ℝ)) (T a : ℕ → ℝ)
    (ω : Environment) (start : Lattice) (P : Measure (RateTwoClockSpace × (ℕ → Choice))) : Prop :=
  ∀ n i j,
    (∀ t, Integrable (B n i j t) P) ∧
    IsStronglyPredictable (N n) (B n i j) ∧
    (∀ z, LocallyBoundedVariationOn (fun t => B n i j t z) Set.univ) ∧
    (∀ z, IsCadlagNNReal (fun t => B n i j t z)) ∧
    (∀ z, B n i j 0 z = 0) ∧
    Martingale (fun (t : ℝ≥0) z =>
      planarCoordinate i (normalizedAcceleratedCorrectedPath
          (U n) (H n) (T n) (a n) ω start z (t : ℝ)) *
        planarCoordinate j (normalizedAcceleratedCorrectedPath
          (U n) (H n) (T n) (a n) ω start z (t : ℝ)) - B n i j t z)
      (N n) P

/-- Expected maximal bracket jumps exist and are asymptotically negligible on
every fixed positive horizon and for every coordinate pair. -/
def CorrectedBracketJumpCondition
    (B : ℕ → Axis → Axis → ℝ≥0 → (RateTwoClockSpace × (ℕ → Choice)) → ℝ)
    (P : Measure (RateTwoClockSpace × (ℕ → Choice))) : Prop :=
  (∀ n i j T, Integrable (fun z => realPathMaxJump (fun t => B n i j t z) T) P) ∧
    ∀ (i j : Axis) (T : ℝ≥0), 0 < T → Tendsto (fun n =>
      ∫ z, realPathMaxJump (fun t => B n i j t z) T ∂P) atTop (𝓝 0)

/-- The actual continuous corrected coordinate maximal-squared-jump condition
for the accelerated path. At a fixed horizon `s`, acceleration reduces it to
the raw-time statistic at `T n * s`; this is the quantity proved below. -/
def CorrectedProcessJumpCondition
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ))
    (T a : ℕ → ℝ) (ω : Environment) (start : Lattice) : Prop :=
  (∀ n i s, 0 < s → Integrable (fun z =>
      canonicalNormalizedContinuousMaxSquaredCoordinateJump
        (U n) ω start (T n * (s : ℝ)) (a n) z i)
      (independentQuenchedLaw ω start)) ∧
    ∀ (i : Axis) (s : ℝ≥0), 0 < s → Tendsto (fun n => ∫ z,
      canonicalNormalizedContinuousMaxSquaredCoordinateJump
        (U n) ω start (T n * (s : ℝ)) (a n) z i
        ∂independentQuenchedLaw ω start) atTop (𝓝 0)

/-- Weak convergence of every predictable-covariation entry to the identity
Brownian covariance `if i = j then t else 0`. The limit is deterministic, so
its law is the unit mass on `Unit`; sample and limit measures are not confused. -/
def CorrectedBracketConvergence
    (B : ℕ → Axis → Axis → ℝ≥0 → (RateTwoClockSpace × (ℕ → Choice)) → ℝ)
    (P : Measure (RateTwoClockSpace × (ℕ → Choice))) [IsProbabilityMeasure P] : Prop :=
  ∀ (i j : Axis) (t : ℝ≥0), 0 < t → TendstoInDistribution
    (fun n z => B n i j t z) atTop
    (fun _ : Unit => if i = j then (t : ℝ) else 0)
    (fun _ => P) (Measure.dirac ())

/-- **Native discharge of Whitt's process-jump condition.** The fourth-moment
and corrector-integrability inputs are required on every fixed accelerated
horizon; none is relabelled as a bracket or tightness hypothesis. -/
theorem correctedProcessJumpCondition_of_fourthMoments
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ))
    (hu : ∀ n, Measurable (U n)) (T a : ℕ → ℝ)
    (hT : ∀ n, 0 < T n) (ω : Environment) (start : Lattice)
    (hcorr : ∀ n s, 0 < s → Integrable (fun q : ℕ × (ℕ → Choice) =>
      correctorFourthJumpEnergy (U n) ω start q)
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut (T n * (s : ℝ)))
        (TorusWalk.timeCut_nonneg (T n * (s : ℝ)))))
    (hmoment : ∀ s, 0 < s → Tendsto (fun n =>
      fullPlaneQuenchedCorrectedFourthJumpMoment (U n) ω start (T n * (s : ℝ)) /
        a n ^ 4) atTop (𝓝 0)) :
    CorrectedProcessJumpCondition U T a ω start := by
  constructor
  · intro n i s hs
    exact (integrable_and_integral_canonicalNormalizedContinuousMaxSquaredCoordinateJump_le
      (hu n) ω start (T n * (s : ℝ)) (a n)
      (mul_nonneg (hT n).le hs.le) (hcorr n s hs) i).1
  · intro i s hs
    apply tendsto_integral_canonicalNormalizedContinuousMaxSquaredCoordinateJump
      U hu ω start (fun n => T n * (s : ℝ)) a
    · intro n
      exact mul_nonneg (hT n).le hs.le
    · intro n
      exact hcorr n s hs
    · exact hmoment s hs

/-- Correct application of a supplied Whitt 2.1(ii) theorem to the actual
accelerated corrected path. The argument `whitt` is the external published
theorem in this square-integrable specialization; every source hypothesis is
an explicit function argument. The native process-jump theorem above can be
used to prove `hprocess`, but this application itself does not prove brackets,
local square-integrability or tightness. -/
theorem tendstoInDistribution_normalizedAcceleratedCorrectedBoundedPath_of_whitt
    (M : StandardPlanarBrownianModel)
    (U : ℕ → Environment → WithLp 2 (ℝ × ℝ))
    (H : ℕ → ℝ → WithLp 2 (ℝ × ℝ)) (T a : ℕ → ℝ)
    (N : ℕ → Filtration ℝ≥0 (inferInstance : MeasurableSpace (RateTwoClockSpace × (ℕ → Choice))))
    (B : ℕ → Axis → Axis → ℝ≥0 → (RateTwoClockSpace × (ℕ → Choice)) → ℝ)
    (ω : Environment) (start : Lattice)
    (hT : ∀ n, 0 < T n) (hH : ∀ n, Continuous (H n)) (hH0 : ∀ n, H n 0 = 0)
    (whitt :
      (∀ n z, normalizedAcceleratedCorrectedPath
          (U n) (H n) (T n) (a n) ω start z 0 = 0) →
      (∀ n z, JumpClock.IsCadlagPath (normalizedAcceleratedCorrectedPath
          (U n) (H n) (T n) (a n) ω start z)) →
      (∀ n i, Martingale (fun (t : ℝ≥0) z => planarCoordinate i
          (normalizedAcceleratedCorrectedPath (U n) (H n) (T n) (a n)
            ω start z (t : ℝ))) (N n) (independentQuenchedLaw ω start)) →
      (∀ n i (t : ℝ≥0), MemLp (fun z => planarCoordinate i
          (normalizedAcceleratedCorrectedPath (U n) (H n) (T n) (a n)
            ω start z (t : ℝ))) 2 (independentQuenchedLaw ω start)) →
      CorrectedPredictableCovariationCondition N B U H T a ω start
        (independentQuenchedLaw ω start) →
      CorrectedBracketJumpCondition B (independentQuenchedLaw ω start) →
      CorrectedProcessJumpCondition U T a ω start →
      CorrectedBracketConvergence B (independentQuenchedLaw ω start) →
      ∀ V : ℝ≥0, TendstoInDistribution
        (fun n z => normalizedAcceleratedCorrectedBoundedPath V
          (U n) (H n) (hT n) (a n) (Hcont := hH n) ω start z)
        atTop (M.path V) (fun _ => independentQuenchedLaw ω start) M.P)
    (hmart : ∀ n i, Martingale (fun (t : ℝ≥0) z => planarCoordinate i
        (normalizedAcceleratedCorrectedPath (U n) (H n) (T n) (a n)
          ω start z (t : ℝ))) (N n) (independentQuenchedLaw ω start))
    (hsquare : ∀ n i (t : ℝ≥0), MemLp (fun z => planarCoordinate i
        (normalizedAcceleratedCorrectedPath (U n) (H n) (T n) (a n)
          ω start z (t : ℝ))) 2 (independentQuenchedLaw ω start))
    (hcov : CorrectedPredictableCovariationCondition N B U H T a ω start
      (independentQuenchedLaw ω start))
    (hbracketJump : CorrectedBracketJumpCondition B (independentQuenchedLaw ω start))
    (hprocess : CorrectedProcessJumpCondition U T a ω start)
    (hbracket : CorrectedBracketConvergence B (independentQuenchedLaw ω start)) :
    ∀ V : ℝ≥0, TendstoInDistribution
      (fun n z => normalizedAcceleratedCorrectedBoundedPath V
        (U n) (H n) (hT n) (a n) (Hcont := hH n) ω start z)
      atTop (M.path V) (fun _ => independentQuenchedLaw ω start) M.P := by
  apply whitt
  · intro n z
    exact normalizedAcceleratedCorrectedPath_zero (U n) (hH0 n) (T n) (a n) ω start z
  · intro n z
    exact isCadlagPath_normalizedAcceleratedCorrectedPath
      (U n) (hH n) (hT n) (a n) ω start z
  · exact hmart
  · exact hsquare
  · exact hcov
  · exact hbracketJump
  · exact hprocess
  · exact hbracket

end

end SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
