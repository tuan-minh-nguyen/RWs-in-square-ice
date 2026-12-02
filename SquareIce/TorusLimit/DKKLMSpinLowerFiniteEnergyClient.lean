import SquareIce.TorusLimit.DKKLMSpinLowerFiniteEnergy

set_option warningAsError true

/-!
# Native positivity consumer of spin-lower finite energy

The client removes both previous positivity premises from the projected
negative-circuit consumer.  It remains a fixed-list statement, not a
scale-uniform circuit-existence estimate.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open GeometricPartialCircuit
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior

/-- Positive mass of a prescribed negative open circuit on the actual
reveal-conditioned projected E8 law.  No separate negative-spin denominator
or period-specific supported witness is required. -/
theorem normalizedProjected_negativeFullOpenCircuit_pos {L : ℕ} [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) {R : EvenSpinReveal L}
    (hR : IsHomogeneousOpenReveal D R) (c : ℝ≥0) (hc : 1 ≤ c)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    {γ : List Lattice} (C : ObservationCircuitShape γ)
    (hsupp : InteriorObservationCircuitSupport D γ)
    (hfree : ∀ q ∈ circuitSquareIndices γ, q ∉ R.edgeSupport) :
    0 < (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
      (negativeFullOpenCircuitEvent γ) := by
  have hmain := inv_mul_pow_le_normalizedProjected_negativeFullOpenCircuit
    hL hR c hc h C hsupp hfree
  have hpos : 0 < ((32 * (c : ℝ) ^ 4) ^ (negativeSpinSet (L := L) γ).card)⁻¹ *
      ((c : ℝ)⁻¹) ^ (circuitSquareIndices (L := L) γ).card := by
    have hc0 : 0 < (c : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hc)
    positivity
  exact hpos.trans_le hmain

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower
