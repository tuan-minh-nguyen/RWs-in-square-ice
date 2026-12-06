import SquareIce.Components.O1SpinFlipSourceInput
import SquareIce.TorusLimit.ZeroWindingTwoGauge

set_option warningAsError true

/-! # The actual square-ice two-gauge law realizes the source spin flip

This is a finite-source non-vacuity client for `O1SpinFlipSourceInput`, on the
existing uniform law over actual both-zero-winding configurations and their
two DKKLM spin gauges.  It is not a full-plane law, a torus-limit theorem, or
an `UnpinnedDKKLM.SourceInput` inhabitant.
-/

open scoped ENNReal
open MeasureTheory Set Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume OrderedRectangleCrossings UnpinnedDKKLM

noncomputable section

/-- Exchange the two declared source spin gauges without changing the actual
both-zero-winding configuration. -/
def twoGaugeSpinFlip {n : ℕ} [NeZero n] :
    ZeroWindingEnvironment n × Bool → ZeroWindingEnvironment n × Bool :=
  fun a => (a.1, !a.2)

lemma twoGaugeSpinFlip_involutive {n : ℕ} [NeZero n] :
    Function.Involutive (twoGaugeSpinFlip (n := n)) := by
  rintro ⟨ω, g⟩
  cases g <;> rfl

/-- The gauge involution really does reverse every even spin of the existing
unpinned source height. -/
lemma evenSpin_twoGaugeSpinFlip {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) (x : Lattice) :
    evenSpin (twoGaugeHeight (twoGaugeSpinFlip a)) x =
      -evenSpin (twoGaugeHeight a) x := by
  rcases a with ⟨ω, g⟩
  cases g
  · simp only [twoGaugeSpinFlip]
    unfold twoGaugeHeight twoGaugeOffset
    simpa [zeroWindingHeight_apply] using
      evenSpin_add_two (normalizedHeight (periodicLift ω.1)) x
  · simp only [twoGaugeSpinFlip]
    unfold twoGaugeHeight twoGaugeOffset
    simp [zeroWindingHeight_apply, evenSpin_add_two]


/-- The source spin flip is measure preserving on the actual uniform
both-zero-winding two-gauge law, not on a newly manufactured product law. -/
theorem measurePreserving_twoGaugeSpinFlip (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    MeasurePreserving (twoGaugeSpinFlip (n := n))
      (twoGaugeMeasure n) (twoGaugeMeasure n) := by
  let e : ZeroWindingEnvironment n × Bool ≃ ZeroWindingEnvironment n × Bool :=
    (Equiv.refl (ZeroWindingEnvironment n)).prodCongr Equiv.boolNot
  refine ⟨Measurable.of_discrete, ?_⟩
  change Measure.map e (PMF.uniformOfFintype
    (ZeroWindingEnvironment n × Bool)).toMeasure =
      (PMF.uniformOfFintype (ZeroWindingEnvironment n × Bool)).toMeasure
  exact uniformPmfMeasure_map_equiv e

/-- The arrow observable is unchanged by the source spin flip. -/
lemma periodicLift_twoGaugeSpinFlip {n : ℕ} [NeZero n]
    (a : ZeroWindingEnvironment n × Bool) :
    periodicLift (twoGaugeSpinFlip a).1.1 = periodicLift a.1.1 := rfl

/-- Exact equality of both ordered-rectangle orientation laws on the real
finite source ensemble. -/
theorem twoGaugeMeasure_hasOrderedCrossings_neg_one_eq_one
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (x : Lattice) (w : ℕ) (d : Fin 4) (m : ℕ) :
    (twoGaugeMeasure n) {a | HasOrderedCrossings (twoGaugeHeight a) x w d (-1) m} =
      (twoGaugeMeasure n) {a | HasOrderedCrossings (twoGaugeHeight a) x w d 1 m} :=
  measure_hasOrderedCrossings_neg_one_eq_one_of_spinFlip
    twoGaugeSpinFlip_involutive (measurePreserving_twoGaugeSpinFlip n)
    twoGaugeHeight evenSpin_twoGaugeSpinFlip x w d m

/-- Exact equality of both clipped real-radius arm orientation laws on the
same actual finite source ensemble. -/
theorem twoGaugeMeasure_continuousSignedK_swap
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (x : ℝ × ℝ) {r R : ℝ} (hshift : r + 1 ≤ R - 1) (m : ℕ) :
    (twoGaugeMeasure n)
      {a | m ≤ continuousSignedK (twoGaugeHeight a) x r R hshift (-1) 1} =
    (twoGaugeMeasure n)
      {a | m ≤ continuousSignedK (twoGaugeHeight a) x r R hshift 1 (-1)} :=
  measure_continuousSignedK_swap_of_spinFlip
    twoGaugeSpinFlip_involutive (measurePreserving_twoGaugeSpinFlip n)
    twoGaugeHeight evenSpin_twoGaugeSpinFlip x hshift m

end

end SquareIce.TorusLimit
