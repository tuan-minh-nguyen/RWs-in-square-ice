import SquareIce.Probability.Occupation.GlobalUnfinishedJumpDeconditioning
import SquareIce.Probability.Martingale.CompletedArrivalOptionalStopping

/-!
# Fixed-time centring of the realized continuous corrected process

Optional stopping controls the completed-arrival term, while the global
straddle decomposition controls the unfinished jump.  Together they give
integrability and zero quenched expectation at every deterministic time.
The released clock is the original realized jump clock, with its explicitly
regular fallback outside the almost-everywhere good fibre.

This does not establish a continuous-time martingale property, a filtration
identity for two different times, an FCLT, `thm:main`, or `qip`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace SquareIce.FullPlaneWalk.DeterministicTime

open InfiniteVolume
open InfiniteVolume.StationaryModel
open CompletedArrival
open SquareIce.FixedTimePoisson


/-- The optional stopped completed-jump value is literally the process at the
canonical count plus one on a good fibre. -/
lemma stoppedValue_completedJumpRawProcess_eq_canonicalCount
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    stoppedValue (completedJumpRawProcess i F ω start)
      (firstArrivalAfter (s : ℝ)) z =
      completedJumpRawProcess i F ω start (count canonicalGap s z.1 + 1) z := by
  change completedJumpRawProcess i F ω start
    ((firstArrivalAfter (s : ℝ) z).untopA) z = _
  rw [firstArrivalAfter_eq_canonicalCount_add_one z hg s]
  rfl

lemma integrable_completedJumpRawProcess_atCanonicCount
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Integrable
      (fun z => completedJumpRawProcess i F ω start (count canonicalGap s z.1 + 1) z)
      (independentQuenchedLaw ω start) := by
  have hstop := integrable_completedJumpRawProcess_firstArrivalAfter i F ω start s
  rw [← independentQuenchedLaw_eq_dynkin ω start] at hstop
  apply hstop.congr
  filter_upwards [ae_goodRateTwoGaps_quenched ω start] with z hg
  exact stoppedValue_completedJumpRawProcess_eq_canonicalCount z hg i F ω start s

lemma integral_completedJumpRawProcess_atCanonicCount
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    (∫ z, completedJumpRawProcess i F ω start (count canonicalGap s z.1 + 1) z
      ∂independentQuenchedLaw ω start) = 0 := by
  have hstop := integral_completedJumpRawProcess_firstArrivalAfter i F ω start s
  rw [← independentQuenchedLaw_eq_dynkin ω start] at hstop
  rw [← hstop]
  apply integral_congr_ae
  filter_upwards [ae_goodRateTwoGaps_quenched ω start] with z hg
  exact (stoppedValue_completedJumpRawProcess_eq_canonicalCount z hg i F ω start s).symm

/-- The deterministic-time corrected process decomposes into the two separately
integrable, centred pieces, on the actual realized jump clock. -/
lemma realized_continuous_process_ae_eq_completed_add_unfinished
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    (fun z => completedJumpRawProcess i F ω start (count canonicalGap s z.1 + 1) z +
      realizedUnfinishedCorrection i F ω start s z) =ᵐ[independentQuenchedLaw ω start]
    (fun z => continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (s : ℝ)) := by
  filter_upwards [ae_goodRateTwoGaps_quenched ω start] with z hg
  rw [realizedJumpClock_of_good z.1 hg]
  exact (continuousCorrectedProcess_eq_completedJump_add_realizedCorrection
    z hg i F ω start s).symm

/-- **Global integrability of the actual fixed-time corrected process.** -/
theorem integrable_realized_continuousCorrectedProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Integrable
      (fun z => continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (s : ℝ))
      (independentQuenchedLaw ω start) := by
  have hc := integrable_completedJumpRawProcess_atCanonicCount i F ω start s
  have hr := integrable_realizedUnfinishedCorrection i F ω start s
  exact (hc.add hr).congr (realized_continuous_process_ae_eq_completed_add_unfinished
    i F ω start s)

/-- **Zero quenched expectation at deterministic real time**, for the literal
continuous corrected process on the explicit quenched product. -/
theorem integral_realized_continuousCorrectedProcess
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    (∫ z, continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (s : ℝ)
      ∂independentQuenchedLaw ω start) = 0 := by
  have hc := integrable_completedJumpRawProcess_atCanonicCount i F ω start s
  have hr := integrable_realizedUnfinishedCorrection i F ω start s
  rw [← integral_congr_ae (realized_continuous_process_ae_eq_completed_add_unfinished
    i F ω start s)]
  rw [integral_add hc hr, integral_completedJumpRawProcess_atCanonicCount,
    integral_realizedUnfinishedCorrection, add_zero]

end SquareIce.FullPlaneWalk.DeterministicTime
