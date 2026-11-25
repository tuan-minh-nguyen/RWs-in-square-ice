import SquareIce.Probability.NormalizedContinuousRealObservationCutoff
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.ContinuousRealObservationCutoff

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

#check @SquareIce.FullPlaneWalk.ContinuousRealObservationCutoff.normalizedContinuousRealObservation
#print axioms SquareIce.FullPlaneWalk.ContinuousRealObservationCutoff.normalizedContinuousRealObservation
#check @SquareIce.FullPlaneWalk.ContinuousRealObservationCutoff.stoppedNormalizedContinuousRealObservation
#print axioms SquareIce.FullPlaneWalk.ContinuousRealObservationCutoff.stoppedNormalizedContinuousRealObservation
#check @SquareIce.FullPlaneWalk.ContinuousRealObservationCutoff.continuousWithinAt_stoppedNormalizedContinuousRealObservation_Ioi
#print axioms SquareIce.FullPlaneWalk.ContinuousRealObservationCutoff.continuousWithinAt_stoppedNormalizedContinuousRealObservation_Ioi
#check @SquareIce.FullPlaneWalk.ContinuousRealObservationCutoff.lintegral_iSup_stoppedNormalizedContinuousRealObservation_sub_le
#print axioms SquareIce.FullPlaneWalk.ContinuousRealObservationCutoff.lintegral_iSup_stoppedNormalizedContinuousRealObservation_sub_le
#check @SquareIce.FullPlaneWalk.ContinuousRealObservationCutoff.tendsto_lintegral_iSup_stoppedNormalizedContinuousRealObservation_sub
#print axioms SquareIce.FullPlaneWalk.ContinuousRealObservationCutoff.tendsto_lintegral_iSup_stoppedNormalizedContinuousRealObservation_sub

private noncomputable def reciprocalCutoff (t : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  t + 1 / ((n : ℝ≥0) + 1)

/-- Direct client with the explicit admissible cutoffs `t + 1/(n+1)` and
horizon `t+1`; no terminal smallness hypothesis is assumed. -/
example
    (a : ℝ) (L : ℂ →L[ℝ] ℝ) (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (t : ℝ≥0) :
    Tendsto (fun n => ∫⁻ z, ⨆ u ≤ t + 1, ENNReal.ofReal ‖
        stoppedNormalizedContinuousRealObservation a L i F ω start (reciprocalCutoff t n) u z -
        stoppedNormalizedContinuousRealObservation a L i F ω start t u z‖ ^ 2
      ∂independentQuenchedLaw ω start) atTop (𝓝 0) := by
  apply tendsto_lintegral_iSup_stoppedNormalizedContinuousRealObservation_sub
    a L i F ω start t (t + 1) (reciprocalCutoff t)
  · intro n
    exact lt_add_of_pos_right t (by positivity)
  · intro n
    change t + 1 / ((n : ℝ≥0) + 1) ≤ t + 1
    apply add_le_add (le_refl t)
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  · have ht : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
    have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := ht.add hz
    change Tendsto (fun n : ℕ => t + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 t)
    simpa only [add_zero] using h

end

end SquareIce.FullPlaneWalk.ContinuousRealObservationCutoff
