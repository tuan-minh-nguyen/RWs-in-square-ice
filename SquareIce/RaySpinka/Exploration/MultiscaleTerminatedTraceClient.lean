import SquareIce.RaySpinka.Exploration.MultiscaleTerminatedTrace

set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-! Downstream clients for the genuinely stopped multiscale cone traces.  The
probability statement uses the actual original-colouring `multiscaleStopLaw`,
not a PMF on abstract histories and not a fuel-one trace. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.MultiscaleTerminatedTrace.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.UnconditionedStoppedReturn
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open SquareIce.RaySpinka.MultiscaleTerminatedTrace
open FiniteColoringModel LoopGeometry

noncomputable section

/-- Every successful finite-fibre sample has a genuinely stopped raw source
history at the explicit fuel `N+1`. -/
theorem multiscaleStop_isStoppedTrace (N : ℕ) (hN : 0 < N)
    (c : {c : Coloring (multiscaleStopModel (2 * N)) // MultiscaleStopEvent (2 * N) c}) :
    IsStoppedTrace (N + 1) (multiscaleConeParentOf (2 * N)
      (multiscaleStopHeight c) (multiscaleStopHeight_agrees c)) :=
  MultiscaleTerminatedTrace.multiscale_isStoppedTrace N hN (multiscaleStopHeight_agrees c)

/-- The existing canonical least stopped fuel is bounded by the explicit
terminating fuel; no additional termination premise is retained. -/
theorem multiscaleStop_firstStoppedFuel_le (N : ℕ) (hN : 0 < N)
    (c : {c : Coloring (multiscaleStopModel (2 * N)) // MultiscaleStopEvent (2 * N) c}) :
    firstStoppedFuel
      (multiscaleConeParentOf (2 * N) (multiscaleStopHeight c) (multiscaleStopHeight_agrees c))
      (multiscale_terminates N hN (multiscaleStopHeight_agrees c)) ≤ N + 1 := by
  apply firstStoppedFuel_le
  exact multiscaleStop_isStoppedTrace N hN c

/-- Actual downstream use of the Proposition-4.1 source statistics: after the
stopped fuel, both source counts are independent of every larger fuel bound. -/
theorem multiscaleStop_sourceCounts_stable (N : ℕ) (hN : 0 < N)
    (c : {c : Coloring (multiscaleStopModel (2 * N)) // MultiscaleStopEvent (2 * N) c})
    {n : ℕ} (hn : N + 1 ≤ n) (inner outer : Finset (ℤ × ℤ)) :
    annulusContainedCount inner outer (genuineEssentialTrace n
      (multiscaleConeParentOf (2 * N) (multiscaleStopHeight c) (multiscaleStopHeight_agrees c))) =
    annulusContainedCount inner outer (genuineEssentialTrace (N + 1)
      (multiscaleConeParentOf (2 * N) (multiscaleStopHeight c) (multiscaleStopHeight_agrees c))) ∧
    annulusIntersectionCount inner outer (genuineEssentialTrace n
      (multiscaleConeParentOf (2 * N) (multiscaleStopHeight c) (multiscaleStopHeight_agrees c))) =
    annulusIntersectionCount inner outer (genuineEssentialTrace (N + 1)
      (multiscaleConeParentOf (2 * N) (multiscaleStopHeight c) (multiscaleStopHeight_agrees c))) :=
  sourceCounts_eq_of_isStoppedTrace_of_le hn (multiscaleStop_isStoppedTrace N hN c) inner outer

/-- The complete native raw-history event on an original finite colouring.  Its
height witness is the same existential witness carried by `MultiscaleStopEvent`;
there is no default history outside the successful event. -/
def MultiscaleCompleteStoppedSample (N : ℕ)
    (c : Coloring (multiscaleStopModel (2 * N))) : Prop :=
  ∃ hc : MultiscaleStopEvent (2 * N) c,
    IsStoppedTrace (N + 1) (multiscaleConeParentOf (2 * N)
      (multiscaleStopHeight ⟨c, hc⟩) (multiscaleStopHeight_agrees ⟨c, hc⟩)) ∧
    (genuineEssentialTrace (N + 1) (multiscaleConeParentOf (2 * N)
      (multiscaleStopHeight ⟨c, hc⟩) (multiscaleStopHeight_agrees ⟨c, hc⟩))).length = N ∧
    genuineTraceLoss (N + 1) (multiscaleConeParentOf (2 * N)
      (multiscaleStopHeight ⟨c, hc⟩) (multiscaleStopHeight_agrees ⟨c, hc⟩)) =
      enclosedDyadicExponent (diamond (2 * N)) 0

/-- Under the actual stopped original-colouring law, almost every sample has a
complete genuinely stopped trace, exactly `N` children, and the full parent's
scale loss.  This is a finite conditional-law statement only. -/
theorem multiscaleStopLaw_completeStopped_ae (N : ℕ) (hN : 0 < N)
    (hEven : Even (2 * N)) (hR : ((2 * N : ℕ) : ZMod 3) ≠ 0) :
    (multiscaleStopLaw hEven).toOuterMeasure
      {c | MultiscaleCompleteStoppedSample N c} = 1 := by
  rw [multiscaleStopLaw_eq_map hEven hR, PMF.toOuterMeasure_map_apply]
  have hpre : (fun c : {c : Coloring (multiscaleStopModel (2 * N)) //
      MultiscaleStopEvent (2 * N) c} => c.1) ⁻¹'
      {c | MultiscaleCompleteStoppedSample N c} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro c
    change MultiscaleCompleteStoppedSample N c.1
    refine ⟨c.2, multiscaleStop_isStoppedTrace N hN c, ?_, ?_⟩
    · exact multiscale_complete_length N hN (multiscaleStopHeight_agrees c)
    · exact multiscale_complete_loss N hN (multiscaleStopHeight_agrees c)
  rw [hpre, PMF.toOuterMeasure_apply_eq_one_iff]
  exact Set.subset_univ _

/-- Real-valued probability form of the same complete stopped-history event. -/
theorem multiscaleStopLaw_completeStopped_probability (N : ℕ) (hN : 0 < N)
    (hEven : Even (2 * N)) (hR : ((2 * N : ℕ) : ZMod 3) ≠ 0) :
    Coupling.probability (multiscaleStopLaw hEven)
      {c | MultiscaleCompleteStoppedSample N c} = 1 := by
  rw [Coupling.probability_eq_toOuterMeasure_toReal,
    multiscaleStopLaw_completeStopped_ae N hN hEven hR]
  norm_num

/-- The explicit unbounded `amplifiedStoppedLaw` subfamily therefore supplies
actual finite stopped laws at arbitrarily large complete raw-history depth. -/
theorem amplifiedStoppedLaw_completeStopped_probability (k : ℕ) :
    Coupling.probability (amplifiedStoppedLaw k)
      {c | MultiscaleCompleteStoppedSample (3 * k + 2) c} = 1 := by
  exact multiscaleStopLaw_completeStopped_probability (3 * k + 2) (by omega)
    (amplifiedRadius_two_mul_even k) (amplifiedRadius_two_mul_color_ne_zero k)

end
end SquareIce.RaySpinka.MultiscaleTerminatedTrace.Client
