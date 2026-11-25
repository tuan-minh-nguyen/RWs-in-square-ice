/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ContinuousCorrectedNaturalStoppedClassDL

/-! # Native clients for bounded-horizon optional class DL -/

open Filter Function MeasurableSpace MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.QuenchedJ1

private lemma isStoppingTime_top_stoppedClassDLClient
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    IsStoppingTime (correctedNaturalFiltration i F ω start)
      (fun _ : QuenchedSpace => (⊤ : WithTop ℝ≥0)) := by
  intro t
  simp

/-- The new optional-UI theorem is nonempty at the genuinely unbounded outer
stopping time `τ = ⊤`, with every bounded random observation time allowed. -/
theorem uniformIntegrable_stoppedProcess_top_stoppedClassDLClient
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (T : ℝ≥0) :
    UniformIntegrable
      (fun (σ : CorrectedNaturalBoundedStoppingTime i F ω start T)
        (z : QuenchedSpace) => stoppedValue (stoppedProcess
          (fun (t : ℝ≥0) (z : QuenchedSpace) =>
            continuousCorrectedProcess (realizedJumpClock z.1)
              i F ω start z.2 (t : ℝ)) (fun _ => (⊤ : WithTop ℝ≥0))) σ.1 z)
      1 (independentQuenchedLaw ω start) :=
  uniformIntegrable_stoppedValue_stoppedProcess_realizedContinuousCorrectedProcess
    i F ω start (isStoppingTime_top_stoppedClassDLClient i F ω start) T

/-- At `τ = ⊤`, arbitrary bounded random observations retain fourth-power
integrability and the exact same deterministic-`T` budget. -/
theorem stoppedProcess_top_fourth_stoppedClassDLClient
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ : QuenchedSpace → WithTop ℝ≥0}
    (hσ : IsStoppingTime (correctedNaturalFiltration i F ω start) σ)
    {T : ℝ≥0} (hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0)) :
    Integrable (fun z => ‖stoppedValue (stoppedProcess
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) (fun _ => (⊤ : WithTop ℝ≥0))) σ z‖ ^ 4)
      (independentQuenchedLaw ω start) ∧
    (∫ z, ‖stoppedValue (stoppedProcess
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) (fun _ => (⊤ : WithTop ℝ≥0))) σ z‖ ^ 4
      ∂independentQuenchedLaw ω start) ≤ continuousCorrectedFourthMomentBudget F T := by
  exact ⟨integrable_stoppedValue_stoppedProcess_realizedContinuousCorrectedProcess_fourth
      i F ω start hσ (isStoppingTime_top_stoppedClassDLClient i F ω start) hσT,
    integral_stoppedValue_stoppedProcess_realizedContinuousCorrectedProcess_fourth_le
      i F ω start hσ (isStoppingTime_top_stoppedClassDLClient i F ω start) hσT⟩

/-- Stopping at `⊤` is a no-op under every bounded optional observation. -/
theorem stoppedValue_top_stoppedClassDLClient
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {σ : QuenchedSpace → WithTop ℝ≥0} {T : ℝ≥0}
    (hσT : ∀ z, σ z ≤ (T : WithTop ℝ≥0)) (z : QuenchedSpace) :
    stoppedValue (stoppedProcess
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) (fun _ => (⊤ : WithTop ℝ≥0))) σ z =
    stoppedValue
      (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) σ z := by
  rw [stoppedValue_stoppedProcess_realizedContinuousCorrectedProcess_arbitrary
    (τ := fun _ : QuenchedSpace => (⊤ : WithTop ℝ≥0)) i F ω start hσT]
  simp

end
end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
