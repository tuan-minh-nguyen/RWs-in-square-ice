import SquareIce.DKKLM.FiniteEnergy.SpinLowerFiniteEnergy

set_option warningAsError true

/-!
# Direct both-zero transport of spin-lower circuit positivity

For an interior signed event, the homogeneous-window Markov identity identifies
its literal both-zero conditional ratio with its E8 reveal ratio.  The latter
is exactly the reveal-conditioned normalized projected mass.  Consequently
the spin-lower bound for a *whole* fixed negative open circuit transports to
the literal both-zero law without conditioning on the circuit's spins.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open GeometricPartialCircuit
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Exterior

variable {L : ℕ} [NeZero L]

private theorem measureReal_pmf {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (A : Set α) :
    μ.toMeasure.real A = (μ.toOuterMeasure A).toReal := by
  rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    (Set.toFinite _).measurableSet]

/-- **Fixed negative circuit on the literal both-zero law, conditional only
on the positive reveal.**  The only mass premise is positivity of that reveal
on the both-zero carrier.  In particular there is no negative-spin event,
negative-circuit positivity premise, or fixed supported completion here. -/
theorem inv_mul_pow_le_zeroWinding_negativeFullOpenCircuitConditionalProbability
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R)
    (c : ℝ≥0) (hc : 1 ≤ c)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    {γ : List Lattice} (C : ObservationCircuitShape γ)
    (hsupp : InteriorObservationCircuitSupport D γ)
    (hfree : ∀ q ∈ circuitSquareIndices γ, q ∉ R.edgeSupport)
    (hP : 0 < (zeroWindingPMF L c hc).toOuterMeasure
      (includeZeroWinding ⁻¹' e8OpenBoundaryEvent D R.edgeSupport)) :
    let U := e8SignedEvent (negativeFullOpenCircuitEvent γ)
    let P := e8OpenBoundaryEvent D R.edgeSupport
    ((32 * (c : ℝ) ^ 4) ^ (negativeSpinSet (L := L) γ).card)⁻¹ *
        ((c : ℝ)⁻¹) ^ (circuitSquareIndices (L := L) γ).card ≤
      (zeroWindingPMF L c hc).toMeasure.real (includeZeroWinding ⁻¹' (P ∩ U)) /
        (zeroWindingPMF L c hc).toMeasure.real (includeZeroWinding ⁻¹' P) := by
  dsimp only
  let U : Set (State L) := e8SignedEvent (negativeFullOpenCircuitEvent (L := L) γ)
  let P : Set (State L) := e8OpenBoundaryEvent D R.edgeSupport
  let μ := e8PMF L c hc
  have hcore := inv_mul_pow_le_normalizedProjected_negativeFullOpenCircuit
    hL hR c hc h C hsupp hfree
  have hmass : (normalizedProjectedTorusSignedPMF L hL c hc R h).toMeasure.real
      (negativeFullOpenCircuitEvent (L := L) γ) = (μ.toOuterMeasure (P ∩ U)).toReal /
        (μ.toOuterMeasure P).toReal := by
    rw [measureReal_pmf, normalizedProjected_toOuterMeasure_event_eq_e8
      hL hR c hc h, ENNReal.toReal_div]
  rw [hmass] at hcore
  have hU : IsE8WindowInteriorEvent D U :=
    isE8WindowInteriorEvent_negativeFullOpenCircuitEvent hL hsupp
  have hcond := zeroWindingPMF_openBoundary_conditional_eq_e8
    hL hD c hc R.edgeSupport hU hP
  change (zeroWindingPMF L c hc).toOuterMeasure (includeZeroWinding ⁻¹' (P ∩ U)) /
      (zeroWindingPMF L c hc).toOuterMeasure (includeZeroWinding ⁻¹' P) =
    μ.toOuterMeasure (P ∩ U) / μ.toOuterMeasure P at hcond
  rw [measureReal_pmf, measureReal_pmf, ← ENNReal.toReal_div, hcond,
    ENNReal.toReal_div]
  exact hcore

/-- The same bound in division-free form, for native fibre clients. -/
theorem inv_mul_pow_mul_zeroWinding_positiveReveal_le_negativeCircuit
    [Nonempty (ZeroWindingEnvironment L)]
    {D : PolarDomain L} (hL : Even L) (hD : InteriorInFundamentalSquare D)
    {R : EvenSpinReveal L} (hR : IsHomogeneousOpenReveal D R)
    (c : ℝ≥0) (hc : 1 ≤ c)
    (h : ∃ s ∈ R.event, s ∈ (spinPMF L c hc).support)
    {γ : List Lattice} (C : ObservationCircuitShape γ)
    (hsupp : InteriorObservationCircuitSupport D γ)
    (hfree : ∀ q ∈ circuitSquareIndices γ, q ∉ R.edgeSupport)
    (hP : 0 < (zeroWindingPMF L c hc).toOuterMeasure
      (includeZeroWinding ⁻¹' e8OpenBoundaryEvent D R.edgeSupport)) :
    let U := e8SignedEvent (negativeFullOpenCircuitEvent γ)
    let P := e8OpenBoundaryEvent D R.edgeSupport
    let δ := ((32 * (c : ℝ) ^ 4) ^ (negativeSpinSet (L := L) γ).card)⁻¹ *
        ((c : ℝ)⁻¹) ^ (circuitSquareIndices (L := L) γ).card
    δ * (zeroWindingPMF L c hc).toMeasure.real (includeZeroWinding ⁻¹' P) ≤
      (zeroWindingPMF L c hc).toMeasure.real (includeZeroWinding ⁻¹' (P ∩ U)) := by
  dsimp only
  apply (le_div_iff₀
    (CircuitBoundReduction.pmf_measureReal_pos_of_toOuterMeasure_pos _ _ hP)).mp
  exact inv_mul_pow_le_zeroWinding_negativeFullOpenCircuitConditionalProbability
    hL hD hR c hc h C hsupp hfree hP

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinLower
