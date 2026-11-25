import SquareIce.Probability.ContinuousCorrectedNaturalStoppedMartingale

/-!
# Explicit deterministic-stop client of the corrected stopped martingale
-/

open Filter Function MeasurableSpace MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment

private lemma stoppedProcess_eq_ite_const {Ω : Type*} (X : ℝ≥0 → Ω → ℂ)
    (T u : ℝ≥0) (z : Ω) :
    stoppedProcess X (fun _ => (T : WithTop ℝ≥0)) u z =
      if u ≤ T then X u z else X T z := by
  by_cases huT : u ≤ T
  · rw [if_pos huT]
    exact stoppedProcess_eq_of_le (u := X) (τ := fun _ => (T : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr huT)
  · have hTu : (T : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) :=
      WithTop.coe_le_coe.mpr (le_of_not_ge huT)
    rw [if_neg huT]
    rw [stoppedProcess_eq_of_ge (u := X) (τ := fun _ => (T : WithTop ℝ≥0)) hTu,
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

/-- A non-wrapper client: conditional expectations at deterministic stopping
`T` are computed for the explicit before/after-stop values of the literal
corrected process on the original natural filtration. -/
theorem deterministicStoppedProcess_condExp_client
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T s t : ℝ≥0) (hst : s ≤ t) :
    (independentQuenchedLaw ω start)[
      (fun z => if t ≤ T then
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)
        else continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (T : ℝ)) |
      correctedNaturalFiltration i F ω start s] =ᵐ[independentQuenchedLaw ω start]
    (fun z => if s ≤ T then
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (s : ℝ)
      else continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (T : ℝ)) := by
  let N := correctedNaturalFiltration i F ω start
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun u z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (u : ℝ)
  change P[(fun z => if t ≤ T then X t z else X T z) | N s] =ᵐ[P]
    (fun z => if s ≤ T then X s z else X T z)
  have hM : Martingale (stoppedProcess X (fun _ => (T : WithTop ℝ≥0))) N P :=
    martingale_stoppedProcess_realizedContinuousCorrectedProcess_arbitrary
      i F ω start (isStoppingTime_const N T)
  have hcond := hM.condExp_ae_eq hst
  have hpoint (u : ℝ≥0) :
      stoppedProcess X (fun _ => (T : WithTop ℝ≥0)) u =
        (fun z => if u ≤ T then X u z else X T z) := by
    funext z
    exact stoppedProcess_eq_ite_const X T u z
  rw [hpoint t, hpoint s] at hcond
  exact hcond

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
