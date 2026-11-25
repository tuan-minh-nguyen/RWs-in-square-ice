import SquareIce.Probability.RaySpinkaAdaptiveExteriorConditional
import SquareIce.Probability.RaySpinkaAdaptiveConcreteLoopProbability

/-!
# Nonconstant one-vertex exterior summaries on the actual diamond model

The observation reveals exactly `diamondOrigin`; it is not the empty
observation.  The explicit plus and minus colourings therefore give distinct
realized summaries.  The conditional second-expectation formula and the exact
positive point masses below exercise the generic disintegration on the native
`squareLatticeUniformLaw`.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance diamondExteriorConditionalClientPropDecidable1 (p : Prop) : Decidable p :=
  Classical.propDecidable p

local instance diamondConditionalUnitDecidableEq : DecidableEq Unit :=
  fun a b => adaptiveExteriorConditionalPropDecidable1 (a = b)

/-- Reveal the actual origin vertex on a single fixed branch. -/
def diamondCentreObservation : Unit → Unit → DiamondDomain :=
  fun _ _ => diamondOrigin

/-- The fixed branch carrying the one-vertex observation. -/
def diamondCentreStop : Coloring diamondModel → Unit := fun _ => ()

/-- Constant stopping is compatible with every observation, including this
nonempty one. -/
theorem diamondCentreStop_adaptive :
    AdaptiveObservationRule diamondCentreObservation diamondCentreStop := by
  intro _ _ _
  rfl

private noncomputable instance diamondConditionalColoringNonempty :
    Nonempty (Coloring diamondModel) :=
  squareLatticeColoringNonempty (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

/-- The second coordinate uses the literal finite square-lattice uniform law. -/
noncomputable def diamondAdaptiveExteriorSecondLaw : PMF (Coloring diamondModel) :=
  squareLatticeUniformLaw (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

/-- Actual adaptive exterior coupling for the nonempty origin observation. -/
noncomputable def diamondConditionalPairLaw :
    PMF (Coloring diamondModel × Coloring diamondModel) :=
  adaptiveExteriorIndependentCoupling diamondModel diamondModel
    diamondCentreObservation diamondCentreStop diamondAdaptiveExteriorSecondLaw

/-- A signed nonzero observable of the revealed origin colour. -/
def diamondCentreSignedTest (c : Coloring diamondModel) : ℝ :=
  if c.1 diamondOrigin = 1 then -1 else if c.1 diamondOrigin = 2 then 1 else 0

/-- The plus and minus configurations really have different origin summaries. -/
theorem diamondCentreSummary_plus_ne_minus :
    adaptiveExteriorSummary diamondCentreObservation diamondCentreStop diamondPlus_finite ≠
      adaptiveExteriorSummary diamondCentreObservation diamondCentreStop diamondMinus_finite := by
  intro hs
  have hp := (adaptiveExteriorSummary_eq_observedPattern_iff
    diamondCentreObservation diamondCentreStop diamondCentreStop_adaptive
    diamondPlus_finite diamondMinus_finite).mp hs
  have hv := congrArg (fun p : FeasiblePattern diamondModel
    (diamondCentreObservation ()) => p.1 ()) hp
  change diamondPlus_finite.1 diamondOrigin = diamondMinus_finite.1 diamondOrigin at hv
  change diamondPlusColor 0 = diamondMinusColor 0 at hv
  rw [diamondPlusColor_zero, diamondMinusColor_zero] at hv
  exact (by decide : (2 : ZMod 3) ≠ 1) hv

/-- Exact plus-summary mass on the literal diamond law. -/
theorem diamondCentre_plus_summary_probability :
    Coupling.probability (squareLatticeUniformLaw (diamond 3)
      (by decide : (0 : ZMod 3) ≠ 1))
      {c | adaptiveExteriorSummary diamondCentreObservation diamondCentreStop c =
        adaptiveExteriorSummary diamondCentreObservation diamondCentreStop diamondPlus_finite} =
      (Fintype.card (Extension diamondModel (diamondCentreObservation ())
        (restrict (diamondCentreObservation ()) diamondPlus_finite.1)) : ℝ) /
        (Fintype.card (Coloring diamondModel) : ℝ) := by
  exact adaptiveExteriorSummary_probability diamondCentreObservation diamondCentreStop
    diamondCentreStop_adaptive diamondPlus_finite

/-- The nontrivial realized summary has strictly positive probability. -/
theorem diamondCentre_plus_summary_mass_pos :
    0 < (Fintype.card (Extension diamondModel (diamondCentreObservation ())
      (restrict (diamondCentreObservation ()) diamondPlus_finite.1)) : ℝ) /
      (Fintype.card (Coloring diamondModel) : ℝ) := by
  exact adaptiveExteriorSummary_mass_pos diamondCentreObservation diamondCentreStop
    diamondPlus_finite

/-- The plus colouring has its exact positive reciprocal-cardinality mass in
its observed extension fibre. -/
theorem diamondCentre_plus_fiber_pointMass :
    fiberResamplingLaw diamondModel (diamondCentreObservation ())
      (observedPattern diamondModel (diamondCentreObservation ()) diamondPlus_finite)
      diamondPlus_finite =
      (Fintype.card (Extension diamondModel (diamondCentreObservation ())
        (restrict (diamondCentreObservation ()) diamondPlus_finite.1)) : ℝ≥0∞)⁻¹ := by
  exact fiberResamplingLaw_apply_observed diamondModel (diamondCentreObservation ())
    diamondPlus_finite

/-- The named first sample is genuinely charged by its extension fibre. -/
theorem diamondCentre_plus_fiber_pointMass_pos :
    0 < fiberResamplingLaw diamondModel (diamondCentreObservation ())
      (observedPattern diamondModel (diamondCentreObservation ()) diamondPlus_finite)
      diamondPlus_finite := by
  rw [diamondCentre_plus_fiber_pointMass]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- The second law charges the named minus colouring with exactly the
reciprocal total configuration cardinality. -/
theorem diamondAdaptiveExteriorSecondLaw_minus :
    diamondAdaptiveExteriorSecondLaw diamondMinus_finite =
      (Fintype.card (Coloring diamondModel) : ℝ≥0∞)⁻¹ := by
  exact squareLatticeUniformLaw_apply (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)
    diamondMinus_finite

/-- The named second sample is genuinely charged. -/
theorem diamondAdaptiveExteriorSecondLaw_minus_pos :
    0 < diamondAdaptiveExteriorSecondLaw diamondMinus_finite := by
  rw [diamondAdaptiveExteriorSecondLaw_minus]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- Native conditional second-expectation formula for the nonempty origin
observation and the actual square-lattice pair law. -/
theorem diamondAdaptiveExterior_normalized_conditional_second_expect
    (G : Coloring diamondModel → ℝ) :
    (Coupling.expect diamondConditionalPairLaw
        (fun z => if adaptiveExteriorSummary diamondCentreObservation diamondCentreStop z.1 =
          adaptiveExteriorSummary diamondCentreObservation diamondCentreStop diamondPlus_finite
          then G z.2 else 0)) /
      ((Fintype.card (Extension diamondModel (diamondCentreObservation ())
        (restrict (diamondCentreObservation ()) diamondPlus_finite.1)) : ℝ) /
        (Fintype.card (Coloring diamondModel) : ℝ)) =
      Coupling.expect diamondAdaptiveExteriorSecondLaw G := by
  simpa only [diamondConditionalPairLaw, diamondCentreStop] using
    (adaptiveExteriorIndependentCoupling_normalized_conditional_second_expect
      diamondModel diamondModel diamondCentreObservation diamondCentreStop
      diamondCentreStop_adaptive diamondAdaptiveExteriorSecondLaw diamondPlus_finite G)

/-- Full two-observable client: even a nonconstant observable of the hidden
first extension factors against every observable of the second colouring. -/
theorem diamondAdaptiveExterior_normalized_conditional_expect
    (F G : Coloring diamondModel → ℝ) :
    (Coupling.expect diamondConditionalPairLaw
        (fun z => if adaptiveExteriorSummary diamondCentreObservation diamondCentreStop z.1 =
          adaptiveExteriorSummary diamondCentreObservation diamondCentreStop diamondPlus_finite
          then F z.1 * G z.2 else 0)) /
      ((Fintype.card (Extension diamondModel (diamondCentreObservation ())
        (restrict (diamondCentreObservation ()) diamondPlus_finite.1)) : ℝ) /
        (Fintype.card (Coloring diamondModel) : ℝ)) =
      Coupling.expect (fiberResamplingLaw diamondModel (diamondCentreObservation ())
        (observedPattern diamondModel (diamondCentreObservation ()) diamondPlus_finite)) F *
        Coupling.expect diamondAdaptiveExteriorSecondLaw G := by
  simpa only [diamondConditionalPairLaw, diamondCentreStop] using
    (adaptiveExteriorIndependentCoupling_normalized_conditional_expect
      diamondModel diamondModel diamondCentreObservation diamondCentreStop
      diamondCentreStop_adaptive diamondAdaptiveExteriorSecondLaw diamondPlus_finite F G)

@[simp] theorem diamondCentreSignedTest_plus :
    diamondCentreSignedTest diamondPlus_finite = 1 := by
  change (if diamondPlusColor 0 = 1 then (-1 : ℝ) else
    if diamondPlusColor 0 = 2 then 1 else 0) = 1
  rw [diamondPlusColor_zero]
  simp [show (2 : ZMod 3) ≠ 1 by decide]

@[simp] theorem diamondCentreSignedTest_minus :
    diamondCentreSignedTest diamondMinus_finite = -1 := by
  change (if diamondMinusColor 0 = 1 then (-1 : ℝ) else
    if diamondMinusColor 0 = 2 then 1 else 0) = -1
  rw [diamondMinusColor_zero]
  norm_num

noncomputable def diamondCentreAlternating : Coloring diamondModel :=
  alternatingSquareLatticeColoring (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

@[simp] theorem diamondCentreSignedTest_alternating :
    diamondCentreSignedTest diamondCentreAlternating = 0 := by
  have ha : alternatingColor 0 1 (0 : ℤ × ℤ) = 0 := by
    norm_num [alternatingColor, EvenVertex, parity_simps]
  change (if alternatingColor 0 1 (0 : ℤ × ℤ) = 1 then (-1 : ℝ) else
    if alternatingColor 0 1 (0 : ℤ × ℤ) = 2 then 1 else 0) = 0
  rw [ha]
  simp [show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide]

/-- The three test values are distinct, so the client observables are not
constant or zero-only specializations. -/
theorem diamondCentreSignedTest_three_values :
    diamondCentreSignedTest diamondPlus_finite = 1 ∧
      diamondCentreSignedTest diamondMinus_finite = -1 ∧
      diamondCentreSignedTest diamondCentreAlternating = 0 := by
  exact ⟨diamondCentreSignedTest_plus, diamondCentreSignedTest_minus,
    diamondCentreSignedTest_alternating⟩

end

end SquareIce.RaySpinka
