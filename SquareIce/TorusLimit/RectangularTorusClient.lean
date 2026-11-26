import SquareIce.TorusLimit.RectangularTorus
import SquareIce.TorusLimit.BalancedPlaneHighProbability

/-!
# Concrete native `4 × 6` rectangular torus client

The sample below is an actual member of `RectIceEnvironment 4 6`. The client
checks its arrows, both lift periods, positive mass of two distinct states,
and exact translation/reversal invariance of its actual finite-volume law. It
also checks square reduction and an unequal-side diagonal specialization.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.RectangularTorusClient

open InfiniteVolume

/-- A concrete environment on the unequal native `ZMod 4 × ZMod 6` torus. -/
def sample46 : RectIceEnvironment 4 6 := rectAllForwardEnvironment 4 6

/-- The sample genuinely satisfies the rectangular ice predicate. -/
theorem sample46_ice : RectIceConfiguration sample46.1 := sample46.2

@[simp] theorem sample46_arrow (x : RectVertex 4 6) (i : Fin 2) :
    sample46.1.arrow x i = .forward := rfl

@[simp] theorem reverse_sample46_arrow (x : RectVertex 4 6) (i : Fin 2) :
    (rectReverse sample46).1.arrow x i = .backward := rfl

/-- Reversal gives a second, genuinely different actual configuration. -/
theorem reverse_sample46_ne : rectReverse sample46 ≠ sample46 := by
  intro h
  have ha := congrArg (fun ω : RectIceEnvironment 4 6 => ω.1.arrow 0 0) h
  change Arrow.backward = Arrow.forward at ha
  cases ha

/-- The horizontal lift period is exactly four on every axis and lattice point. -/
theorem sample46_horizontal_period (i : Axis) (x : Lattice) :
    arrow i (rectPeriodicLift sample46) (x + (4, 0)) =
      arrow i (rectPeriodicLift sample46) x :=
  rectPeriodicLift_horizontalPeriod 4 6 sample46 i x

/-- The vertical lift period is exactly six on every axis and lattice point. -/
theorem sample46_vertical_period (i : Axis) (x : Lattice) :
    arrow i (rectPeriodicLift sample46) (x + (0, 6)) =
      arrow i (rectPeriodicLift sample46) x :=
  rectPeriodicLift_verticalPeriod 4 6 sample46 i x

/-- A lifted horizontal arrow is the native integer value `+1`. -/
@[simp] theorem sample46_lift_horizontal (x : Lattice) :
    arrow 0 (rectPeriodicLift sample46) x = 1 := by
  simp [arrowIntValue]

/-- A lifted vertical arrow is the native integer value `+1`. -/
@[simp] theorem sample46_lift_vertical (x : Lattice) :
    arrow 1 (rectPeriodicLift sample46) x = 1 := by
  simp [arrowIntValue]

/-- Exact singleton mass under the actual `4 × 6` uniform finite law. -/
theorem sample46_singleton_mass :
    rectUniformMeasure 4 6 {sample46} =
      1 / Fintype.card (RectIceEnvironment 4 6) :=
  rectUniformMeasure_singleton 4 6 sample46

/-- The original sample has nonzero probability. -/
theorem sample46_singleton_pos : 0 < rectUniformMeasure 4 6 {sample46} :=
  rectUniformMeasure_singleton_pos 4 6 sample46

/-- Its distinct reversal also has nonzero probability. -/
theorem reverse_sample46_singleton_pos :
    0 < rectUniformMeasure 4 6 {rectReverse sample46} :=
  rectUniformMeasure_singleton_pos 4 6 (rectReverse sample46)

/-- A non-unit spatial translation preserves the actual rectangular cylinder law. -/
theorem sample46_translate_law :
    Measure.map (translate (1, -2)) (rectFiniteVolumeMeasure 4 6) =
      rectFiniteVolumeMeasure 4 6 :=
  rectFiniteVolumeMeasure_translate 4 6 (1, -2)

/-- Global reversal preserves the same actual rectangular cylinder law. -/
theorem sample46_reverse_law :
    Measure.map SquareIce.reverse (rectFiniteVolumeMeasure 4 6) =
      rectFiniteVolumeMeasure 4 6 :=
  rectFiniteVolumeMeasure_reverse 4 6

/-- Indices `3,5` in the filter family mean actual side lengths `4,6`. -/
theorem sample46_probability_toMeasure :
    (rectProbability 3 5 : Measure Environment) = rectFiniteVolumeMeasure 4 6 := rfl

/-- This actual unequal-size finite law is normalized. -/
instance sample46_probability_isProbability :
    IsProbabilityMeasure (rectProbability 3 5 : Measure Environment) := inferInstance

/-- Equal rectangular moduli identify the two native configuration constructions. -/
theorem square_sample_configuration :
    squareConfigurationEquiv 4 (rectAllForwardConfiguration 4 4) = allForward 4 := by
  apply Configuration.ext
  funext x i
  rfl

/-- Side-four square reduction identifies the pre-existing raw square family. -/
theorem square_sample_probability : rectProbability 3 3 = torusProbability 3 :=
  rectProbability_square 3

/-- The even-square index has actual side `2*(k+1)`, without an off-by-one shift. -/
theorem evenSquare_actual_side (k : ℕ) : (2 * k + 1) + 1 = 2 * (k + 1) := by omega

/-- An unequal-side diagonal with both side-index maps tending to infinity. -/
theorem asymmetric_diagonal (H : RectangularTorusLimitInput) :
    Tendsto (fun k => rectProbability (2 * k + 1) (k + 1)) atTop (𝓝 H.law) :=
  H.tendsto_along RectangularTorusLimitInput.tendsto_evenSquareIndex
    (tendsto_add_atTop_nat 1)

/-- The existing positive-even square family is a second concrete use of the input. -/
theorem evenSquare_diagonal (H : RectangularTorusLimitInput) :
    Tendsto evenTorusProbability atTop (𝓝 H.law) :=
  H.evenTorus_tendsto

/-- Direct connection to the applied high-probability package. The `hq` premise
is explicitly retained; this theorem does not prove square balancedness. -/
theorem balanced_diagonal_of_probability_tendsto_one (H : RectangularTorusLimitInput)
    (hq : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 1)) :
    Tendsto balancedProbability atTop (𝓝 H.law) :=
  balanced_tendsto_of_evenTorus_probability_tendsto_one H.law H.evenTorus_tendsto hq

/-- Modulus zero is the integer lattice on that axis, not a finite uniform torus. -/
theorem zero_modulus_carrier : RectVertex 0 6 = (ℤ × ZMod 6) := rfl

/-- The degenerate but legal positive modulus one has exactly one vertex. -/
theorem one_modulus_card : Fintype.card (RectVertex 1 1) = 1 := by simp

end SquareIce.TorusLimit.RectangularTorusClient
