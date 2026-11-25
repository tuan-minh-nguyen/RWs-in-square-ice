/-
Copyright (c) 2026 The Square Ice contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The stopped-process argument is new. It uses only the bounded arbitrary-range
optional sampling proved in `ContinuousCorrectedNaturalArbitraryOptionalSampling`.
-/
import SquareIce.Probability.ContinuousCorrectedNaturalArbitraryOptionalSampling

/-!
# The corrected natural process stopped at an arbitrary stopping time

Bounded optional sampling at `s` and a carefully capped piecewise stopping time
proves the martingale identity for the stopped process on the *original*
corrected natural filtration. The stopping time itself may be unbounded or take
the value `⊤`; each deterministic observation horizon remains finite.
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

/-- Stopping the actual corrected process at an arbitrary corrected-natural
stopping time gives a martingale on the original corrected natural filtration.
No finiteness or boundedness hypothesis is imposed on the stopping time. -/
theorem martingale_stoppedProcess_realizedContinuousCorrectedProcess_arbitrary
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ) :
    Martingale
      (stoppedProcess (fun (t : ℝ≥0) (z : QuenchedSpace) =>
        continuousCorrectedProcess (realizedJumpClock z.1)
          i F ω start z.2 (t : ℝ)) τ)
      (correctedNaturalFiltration i F ω start) (independentQuenchedLaw ω start) := by
  classical
  let N := correctedNaturalFiltration i F ω start
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  change Martingale (stoppedProcess X τ) N P
  have hτN : IsStoppingTime N τ := hτ
  have hprog : IsStronglyProgressive N X :=
    isStronglyProgressive_realizedContinuousCorrectedProcess i F ω start
  have hstopped_integrable {η : QuenchedSpace → WithTop ℝ≥0}
      (hη : IsStoppingTime N η) {T : ℝ≥0}
      (hηT : ∀ z, η z ≤ (T : WithTop ℝ≥0)) :
      Integrable (stoppedValue X η) P := by
    have hsamp := stoppedValue_realizedContinuousCorrectedProcess_ae_eq_condExp_arbitrary
      (τ := η) i F ω start hη hηT
    exact integrable_condExp.congr hsamp.symm
  have hprocint (u : ℝ≥0) : Integrable (stoppedProcess X τ u) P := by
    change Integrable (stoppedValue X (fun z => min (u : WithTop ℝ≥0) (τ z))) P
    exact hstopped_integrable ((isStoppingTime_const N u).min hτN)
      (fun _ => min_le_left _ _)
  refine ⟨hprog.stronglyAdapted_stoppedProcess hτN, fun s t hst => ?_⟩
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (N.le s) (hprocint t)
  · intro A hA hμA
    exact (hprocint s).integrableOn
  · intro A hA hμA
    let B : Set QuenchedSpace := A ∩ {z | (s : WithTop ℝ≥0) < τ z}
    have hB : MeasurableSet[N s] B := hA.inter (hτN.measurableSet_gt s)
    have hBμ : MeasurableSet B := N.le s B hB
    have hCμ : MeasurableSet (A \ B) := N.le s (A \ B) (hA.diff hB)
    let ξ : QuenchedSpace → WithTop ℝ≥0 := fun z =>
      max (s : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) (τ z))
    let η : QuenchedSpace → WithTop ℝ≥0 := B.piecewise ξ (fun _ => (s : WithTop ℝ≥0))
    have hξ : IsStoppingTime N ξ :=
      (isStoppingTime_const N s).max ((isStoppingTime_const N t).min hτN)
    have hη : IsStoppingTime N η := by
      exact hξ.piecewise_of_le (isStoppingTime_const N s)
        (fun _ => le_max_left _ _) (fun _ => le_rfl) hB
    have hsη : (fun _ => (s : WithTop ℝ≥0)) ≤ η := by
      intro z
      by_cases hz : z ∈ B
      · simp only [η, ξ, Set.piecewise, if_pos hz]
        exact le_max_left _ _
      · simp only [η, Set.piecewise, if_neg hz]
        exact le_rfl
    have hηt : ∀ z, η z ≤ (t : WithTop ℝ≥0) := by
      intro z
      by_cases hz : z ∈ B
      · simp only [η, ξ, Set.piecewise, if_pos hz]
        exact max_le (WithTop.coe_le_coe.mpr hst) (min_le_left _ _)
      · simp only [η, Set.piecewise, if_neg hz]
        exact WithTop.coe_le_coe.mpr hst
    have hsamp := stoppedValue_realizedContinuousCorrectedProcess_ae_eq_condExp_stoppedValue_arbitrary
      (σ := fun _ => (s : WithTop ℝ≥0)) (τ := η)
      i F ω start (isStoppingTime_const N s) hη hsη hηt
    rw [IsStoppingTime.measurableSpace_const, stoppedValue_const] at hsamp
    have hηeq (z : QuenchedSpace) (hz : z ∈ B) :
        η z = min (t : WithTop ℝ≥0) (τ z) := by
      simp only [η, ξ, Set.piecewise, if_pos hz]
      exact max_eq_right (le_min (WithTop.coe_le_coe.mpr hst) (le_of_lt hz.2))
    have hBeq : ∫ z in B, stoppedProcess X τ s z ∂P =
        ∫ z in B, stoppedProcess X τ t z ∂P := by
      calc
        ∫ z in B, stoppedProcess X τ s z ∂P = ∫ z in B, X s z ∂P := by
          apply setIntegral_congr_fun hBμ
          intro z hz
          exact stoppedProcess_eq_of_le (le_of_lt hz.2)
        _ = ∫ z in B, (P[stoppedValue X η | N s]) z ∂P := by
          exact setIntegral_congr_ae hBμ (hsamp.mono fun _ hz _ => hz)
        _ = ∫ z in B, stoppedValue X η z ∂P := by
          exact setIntegral_condExp (N.le s) (hstopped_integrable hη hηt) hB
        _ = ∫ z in B, stoppedProcess X τ t z ∂P := by
          apply setIntegral_congr_fun hBμ
          intro z hz
          rw [stoppedProcess_eq_stoppedValue_apply]
          simp only [stoppedValue, hηeq z hz]
    have hCeq : ∫ z in A \ B, stoppedProcess X τ s z ∂P =
        ∫ z in A \ B, stoppedProcess X τ t z ∂P := by
      apply setIntegral_congr_fun hCμ
      intro z hz
      have hτs : τ z ≤ (s : WithTop ℝ≥0) := by
        by_contra h
        exact hz.2 ⟨hz.1, lt_of_not_ge h⟩
      rw [stoppedProcess_eq_of_ge hτs,
        stoppedProcess_eq_of_ge (hτs.trans (WithTop.coe_le_coe.mpr hst))]
    have hdisj : Disjoint B (A \ B) := disjoint_sdiff_right
    have hsplit : B ∪ (A \ B) = A := union_sdiff_cancel (fun _ hz => hz.1)
    have hUs := setIntegral_union hdisj hCμ
      (hprocint s).integrableOn (hprocint s).integrableOn
    have hUt := setIntegral_union hdisj hCμ
      (hprocint t).integrableOn (hprocint t).integrableOn
    calc
      ∫ z in A, stoppedProcess X τ s z ∂P =
          (∫ z in B, stoppedProcess X τ s z ∂P) +
            ∫ z in A \ B, stoppedProcess X τ s z ∂P := by rw [← hUs, hsplit]
      _ = (∫ z in B, stoppedProcess X τ t z ∂P) +
            ∫ z in A \ B, stoppedProcess X τ t z ∂P := by rw [hBeq, hCeq]
      _ = ∫ z in A, stoppedProcess X τ t z ∂P := by rw [← hUt, hsplit]
  · exact (hprog.stronglyAdapted_stoppedProcess hτN s).aestronglyMeasurable

/-- At every deterministic horizon, the arbitrary-time stopped corrected
process has zero expectation. This is a consequence of the stopped-process
martingale, not an unbounded optional-sampling assertion at `τ` itself. -/
theorem integral_stoppedProcess_realizedContinuousCorrectedProcess_arbitrary
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    (t : ℝ≥0) :
    (∫ z, stoppedProcess (fun (u : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (u : ℝ)) τ t z ∂independentQuenchedLaw ω start) = 0 := by
  let N := correctedNaturalFiltration i F ω start
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun u z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (u : ℝ)
  change (∫ z, stoppedProcess X τ t z ∂P) = 0
  have hτN : IsStoppingTime N τ := hτ
  have hM : Martingale (stoppedProcess X τ) N P :=
    martingale_stoppedProcess_realizedContinuousCorrectedProcess_arbitrary
      i F ω start hτN
  have hcond := hM.condExp_ae_eq (show (0 : ℝ≥0) ≤ t from zero_le)
  calc
    (∫ z, stoppedProcess X τ t z ∂P) =
        ∫ z, (P[stoppedProcess X τ t | N 0]) z ∂P :=
      (integral_condExp (N.le 0)).symm
    _ = ∫ z, stoppedProcess X τ 0 z ∂P := integral_congr_ae hcond
    _ = 0 := by simp [stoppedProcess, X]

end

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
