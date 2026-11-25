/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.QuenchedJ1AnnealedEndpointFourth
import SquareIce.Probability.JointCorrectedNaturalMartingale

/-!
# Fixed-time fourth moments of the actual corrected process

The raw displacement, the bounded-observable corrector and the occupied-drift
primitive are estimated separately. The raw term uses the exact fourth moment
of the realized rate-two Poisson count, including the regular fallback clock.
The other two terms are deterministic bounds in terms of the observable and
the time horizon. No paper-scale uniformity or product uniform integrability
is asserted.
-/

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.QuenchedJ1

/-- Pointwise fourth-moment decomposition for the literal corrected process.
The first term is the raw walker count, the second is the corrector increment,
and the third is the entire occupied-drift primitive. -/
theorem norm_continuousCorrectedProcess_pow_four_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) (z : QuenchedSpace) :
    ‖continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ)‖ ^ 4 ≤
      8 * (realizedCount z.1 t : ℝ) ^ 4 +
        64 * (2 * F.bound) ^ 4 +
        64 * ((1 + 8 * F.bound) * (t : ℝ)) ^ 4 := by
  let a : ℂ := latticeCoordinate i
    (displacement start z.2 ((realizedJumpClock z.1).count (t : ℝ)))
  let b : ℂ := F.toFun (environmentSeen ω start z.2
    ((realizedJumpClock z.1).count (t : ℝ))) -
    F.toFun (environmentSeen ω start z.2 0)
  let c : ℂ := ∫ s in (0 : ℝ)..(t : ℝ),
    continuousCorrectedDrift i F ω start z.2 ((realizedJumpClock z.1).count s)
  have hdecomp : continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ) = a + (b - c) := by
    unfold continuousCorrectedProcess continuousCorrectedState
    dsimp [a, b, c]
    abel
  have ha : ‖a‖ ≤ (realizedCount z.1 t : ℝ) := by
    exact norm_latticeCoordinate_displacement_le i start z.2 (realizedCount z.1 t)
  have hb : ‖b‖ ≤ 2 * F.bound := by
    calc
      ‖b‖ ≤ ‖F.toFun (environmentSeen ω start z.2
          ((realizedJumpClock z.1).count (t : ℝ)))‖ +
          ‖F.toFun (environmentSeen ω start z.2 0)‖ := norm_sub_le _ _
      _ ≤ F.bound + F.bound := add_le_add (F.norm_le _) (F.norm_le _)
      _ = 2 * F.bound := by ring
  have hF : 0 ≤ F.bound :=
    (norm_nonneg (F.toFun (translate start ω))).trans (F.norm_le _)
  have hc : ‖c‖ ≤ (1 + 8 * F.bound) * (t : ℝ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (t : ℝ)) (C := 1 + 8 * F.bound)
      (f := fun s => continuousCorrectedDrift i F ω start z.2
        ((realizedJumpClock z.1).count s))
      (fun s _hs => norm_continuousCorrectedDrift_le i F ω start z.2
        ((realizedJumpClock z.1).count s))
    simpa only [c, sub_zero, abs_of_nonneg (by positivity : 0 ≤ (t : ℝ))] using h
  have ha4 : ‖a‖ ^ 4 ≤ (realizedCount z.1 t : ℝ) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) ha 4
  have hb4 : ‖b‖ ^ 4 ≤ (2 * F.bound) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) hb 4
  have hc4 : ‖c‖ ^ 4 ≤ ((1 + 8 * F.bound) * (t : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) hc 4
  rw [hdecomp]
  calc
    ‖a + (b - c)‖ ^ 4 ≤ 8 * (‖a‖ ^ 4 + ‖b - c‖ ^ 4) :=
      norm_add_pow_four_le_eight _ _
    _ ≤ 8 * (‖a‖ ^ 4 + 8 * (‖b‖ ^ 4 + ‖c‖ ^ 4)) := by
      have hbc : ‖b - c‖ ^ 4 ≤ 8 * (‖b‖ ^ 4 + ‖-c‖ ^ 4) := by
        simpa only [sub_eq_add_neg] using norm_add_pow_four_le_eight b (-c)
      rw [norm_neg] at hbc
      linarith
    _ ≤ 8 * (realizedCount z.1 t : ℝ) ^ 4 +
        64 * (2 * F.bound) ^ 4 +
        64 * ((1 + 8 * F.bound) * (t : ℝ)) ^ 4 := by
      nlinarith

/-- The actual corrected coordinate has an integrable fourth power at every
nonnegative deterministic time, without any corrector-band hypothesis. -/
theorem integrable_realizedContinuousCorrectedProcess_fourth
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    Integrable (fun z => ‖continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ)‖ ^ 4) (independentQuenchedLaw ω start) := by
  have hN : Integrable (fun z : QuenchedSpace =>
      (realizedCount z.1 t : ℝ) ^ 4) (independentQuenchedLaw ω start) :=
    (integrable_realizedCount_fourth t).comp_fst (skeletonLaw ω start)
  have hdom : Integrable (fun z : QuenchedSpace =>
      8 * (realizedCount z.1 t : ℝ) ^ 4 +
        64 * (2 * F.bound) ^ 4 +
        64 * ((1 + 8 * F.bound) * (t : ℝ)) ^ 4)
      (independentQuenchedLaw ω start) :=
    ((hN.const_mul 8).add (integrable_const _)).add (integrable_const _)
  apply hdom.mono'
    ((measurable_realized_continuousCorrectedProcess i F ω start t).norm.pow_const 4
      |>.aestronglyMeasurable)
  filter_upwards with z
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_continuousCorrectedProcess_pow_four_le i F ω start t z

/-- Fixed-time corrected fourth moment with the exact rate-two Poisson
polynomial kept separate from the corrector and occupied-drift budgets. -/
theorem integral_realizedContinuousCorrectedProcess_fourth_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    (∫ z, ‖continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ)‖ ^ 4 ∂independentQuenchedLaw ω start) ≤
      8 * ((2 * (t : ℝ)) ^ 4 + 6 * (2 * (t : ℝ)) ^ 3 +
        7 * (2 * (t : ℝ)) ^ 2 + 2 * (t : ℝ)) +
      64 * (2 * F.bound) ^ 4 +
      64 * ((1 + 8 * F.bound) * (t : ℝ)) ^ 4 := by
  have hN : Integrable (fun z : QuenchedSpace =>
      (realizedCount z.1 t : ℝ) ^ 4) (independentQuenchedLaw ω start) :=
    (integrable_realizedCount_fourth t).comp_fst (skeletonLaw ω start)
  have hdom : Integrable (fun z : QuenchedSpace =>
      8 * (realizedCount z.1 t : ℝ) ^ 4 +
        64 * (2 * F.bound) ^ 4 +
        64 * ((1 + 8 * F.bound) * (t : ℝ)) ^ 4)
      (independentQuenchedLaw ω start) :=
    ((hN.const_mul 8).add (integrable_const _)).add (integrable_const _)
  have hNint : (∫ z : QuenchedSpace, (realizedCount z.1 t : ℝ) ^ 4
      ∂independentQuenchedLaw ω start) =
      (2 * (t : ℝ)) ^ 4 + 6 * (2 * (t : ℝ)) ^ 3 +
        7 * (2 * (t : ℝ)) ^ 2 + 2 * (t : ℝ) := by
    rw [independentQuenchedLaw, integral_prod _ hN]
    simpa only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul] using
      (integral_realizedCount_fourth t)
  calc
    (∫ z, ‖continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)‖ ^ 4 ∂independentQuenchedLaw ω start) ≤
        ∫ z : QuenchedSpace, (8 * (realizedCount z.1 t : ℝ) ^ 4 +
          64 * (2 * F.bound) ^ 4 +
          64 * ((1 + 8 * F.bound) * (t : ℝ)) ^ 4)
          ∂independentQuenchedLaw ω start :=
      integral_mono (integrable_realizedContinuousCorrectedProcess_fourth
        i F ω start t) hdom (norm_continuousCorrectedProcess_pow_four_le
          i F ω start t)
    _ = (∫ z : QuenchedSpace, (8 * (realizedCount z.1 t : ℝ) ^ 4 +
          64 * (2 * F.bound) ^ 4) ∂independentQuenchedLaw ω start) +
        ∫ _z : QuenchedSpace, 64 * ((1 + 8 * F.bound) * (t : ℝ)) ^ 4
          ∂independentQuenchedLaw ω start :=
      integral_add ((hN.const_mul 8).add (integrable_const _)) (integrable_const _)
    _ = 8 * (∫ z : QuenchedSpace, (realizedCount z.1 t : ℝ) ^ 4
          ∂independentQuenchedLaw ω start) +
        (64 * (2 * F.bound) ^ 4 +
          64 * ((1 + 8 * F.bound) * (t : ℝ)) ^ 4) := by
      rw [integral_add (hN.const_mul 8) (integrable_const _), integral_const_mul,
        integral_const, integral_const]
      simp only [probReal_univ, smul_eq_mul]
      ring
    _ = _ := by rw [hNint]; ring

/-- The same estimate after arbitrary deterministic spatial normalization.
No nonzero-denominator premise is hidden: Lean's ordinary zero-division
convention is retained on both sides. -/
theorem integral_realizedContinuousCorrectedProcess_fourth_div_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) (a : ℝ) :
    (∫ z, ‖continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (t : ℝ)‖ ^ 4 / a ^ 4
      ∂independentQuenchedLaw ω start) ≤
      (8 * ((2 * (t : ℝ)) ^ 4 + 6 * (2 * (t : ℝ)) ^ 3 +
        7 * (2 * (t : ℝ)) ^ 2 + 2 * (t : ℝ)) +
        64 * (2 * F.bound) ^ 4 +
        64 * ((1 + 8 * F.bound) * (t : ℝ)) ^ 4) / a ^ 4 := by
  rw [integral_div]
  exact div_le_div_of_nonneg_right
    (integral_realizedContinuousCorrectedProcess_fourth_le i F ω start t)
    (by positivity)

end
end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
