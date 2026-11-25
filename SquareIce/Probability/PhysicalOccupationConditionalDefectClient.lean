import SquareIce.Probability.PhysicalOccupationConditionalDefect

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefectClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect

/-- Non-wrapper convergence client: natural truncations of the actual stopped
compensated square converge in L¹ to its first-arrival value. The only inputs
are the already-proved finite-arrival and UI facts, not a moment or compensator
assumption. -/
theorem tendsto_eLpNorm_stoppedCompletedJumpCompensatedSquare_firstArrivalAfter
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Tendsto (fun n : ℕ => eLpNorm
      ((fun z => stoppedValue (completedJumpCompensatedSquare i F ω start)
        (fun x => min (firstArrivalAfter (s : ℝ) x) (n : WithTop ℕ)) z) -
        stoppedCompletedJumpCompensatedSquareProcess i F ω start s) 1
      (independentQuenchedLaw ω start)) atTop (𝓝 0) := by
  let P := independentQuenchedLaw ω start
  let τ := firstArrivalAfter (s : ℝ)
  let f := completedJumpCompensatedSquare i F ω start
  have hτ : IsStoppingTime completedJumpFiltration τ :=
    isStoppingTime_firstArrivalAfter (s := (s : ℝ)) (by positivity)
  have htruncate (n : ℕ) : Integrable (stoppedValue f (fun z => min (τ z) (n : WithTop ℕ))) P := by
    dsimp only [P, f, τ]
    exact integrable_stoppedValue ℕ (hτ.min_const n)
      (martingale_completedJumpCompensatedSquare i F ω start).integrable
      (fun _ => min_le_right _ _)
  have hlim : ∀ᵐ z ∂P, Tendsto (fun (n : ℕ) => stoppedValue f
      (fun x => min (τ x) (n : WithTop ℕ)) z) atTop (𝓝 (stoppedValue f τ z)) := by
    have hfin : ∀ᵐ z ∂P, τ z ≠ ⊤ := by
      dsimp only [P, τ]
      exact firstArrivalAfter_ne_top_ae ω start s
    filter_upwards [hfin] with z hz
    exact tendsto_stoppedValue_min_const (f := f) (τ := τ) (ω := z) hz
  have htarget : MemLp (stoppedCompletedJumpCompensatedSquareProcess i F ω start s) 1 P :=
    memLp_one_iff_integrable.mpr
      (integrable_stoppedCompletedJumpCompensatedSquareProcess i F ω start s)
  exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (htruncate n).1) htarget
    (uniformIntegrable_stoppedCompletedJumpCompensatedSquare_firstArrivalAfter i F ω start s).2.1
    hlim

end

end SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefectClient
