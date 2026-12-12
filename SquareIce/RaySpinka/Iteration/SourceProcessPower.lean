import SquareIce.RaySpinka.Iteration.SourceProcessEstimate

set_option warningAsError true

/-! We prove a power bound on the probability of disagreement
on the observation box using the two conditional estimates of
Ray–Spinka, §4.2. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real
namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.ProtectedIteration.ProcessInputs
open SquareIce.RaySpinka.WholeInteriorLimit

noncomputable section
variable {Ω : Type*}

/-- Whole-region power using the source's two proved conditional
probability assertions (pp. 17--18). No desired whole-region estimate
is an input. The histories live on their original probability space. -/
theorem measureReal_finalDisagreement_le_power_of_cited_source
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : Lattice}
    {prime : ℕ → Ω → Option (Finset Lattice)}
    {success : ℕ → Ω → Prop}
    {colors : Ω → (Lattice → ZMod 3) × (Lattice → ZMod 3)}
    {I : Finset Lattice} {C₀ r q L rObs t : ℕ}
    {C c theta b epsilon ell K : ℝ}
    (hI : I ⊆ vertexBox v r)
    (hcommon : ∀ i ω D, success i ω → prime i ω = some D →
      ∀ z ∈ D, (colors ω).1 z = (colors ω).2 z)
    (hmono : ∀ i ω, sourceScale v (prime (i+1) ω) ≤ sourceScale v (prime i ω))
    (hinit : ∀ ω, ∃ D, prime 0 ω = some D ∧ vertexBox v (2 ^ (q+L)) ⊆ D)
    (hq : C₀ * r ≤ 2 ^ q) (hellLoss : ell ≤ (L : ℝ))
    (hΔ : ∀ i, StronglyMeasurable[ℱ (i+1)]
      (fun ω => (sourceLoss v prime i ω : ℝ)))
    (hC : 1 ≤ C) (hc : 0 < c) (hθ : 0 < theta) (hθc : theta < c/4)
    (hsource : ∀ i, ∀ᵐ ω ∂(μ.trim (ℱ.le i)), ∀ u : ℕ,
      (condExpKernel (mΩ := mΩ) μ (ℱ i) ω).real
        {ω' | 2*u+1 ≤ sourceLoss v prime i ω'} ≤ C * Real.exp (-c*u))
    (hsuccessMeasurable : ∀ n j, j ≤ n → MeasurableSet[ℱ n] {ω | success j ω})
    (hgateMeasurable : ∀ n j, j ≤ n →
      MeasurableSet[ℱ n] {ω | DyadicScaleGate v C₀ r (prime j ω)})
    (hstop : ∀ j, ∀ᵐ ω ∂(μ.restrict
        (protectedNonSuccessEvent v prime success C₀ r (2*j))),
      b ≤ (condExpKernel (mΩ := mΩ) μ (ℱ (2*j)) ω).real
        {ω' | protectedTau success (2*(j+1)) ω' ≤ 2*(j+1)})
    (hC₀ : 1 ≤ C₀) (hrObs : 0 < rObs) (hrt : rObs ≤ t)
    (hb0 : 0 < b) (hb1 : b < 1) (hepsilon : 0 < epsilon)
    (hepsM : epsilon * Real.log (1+(2*C*Real.exp c)*theta/(c/4-theta)) ≤ theta/2)
    (hell : 0 ≤ ell)
    (hscale : -Real.log ((rObs : ℝ)/t)/Real.log 2 ≤ ell+K) :
    μ.real {ω | colors ω ∈ interiorDisagreement I} ≤
      protectedPowerConstant theta b epsilon K *
      ((rObs : ℝ)/t) ^ protectedPowerAlpha theta b epsilon := by
  simpa only [Nat.zero_add, pow_zero, one_mul, protectedPowerConstant] using
    measureReal_finalDisagreement_le_power_after_initial_steps (initialSteps := 0)
      hI hcommon hmono hinit hq hellLoss hΔ hC hc hθ hθc hsource
      hsuccessMeasurable hgateMeasurable
      (by
        intro j
        let bound (i n : ℕ) : Prop :=
          ∀ᵐ ω ∂(μ.restrict (protectedNonSuccessEvent v prime success C₀ r i)),
            b ≤ (condExpKernel (mΩ := mΩ) μ (ℱ i) ω).real
              {ω' | protectedTau success n ω' ≤ n}
        change bound (0 + 2 * j) (0 + 2 * (j + 1))
        rw [Nat.zero_add, Nat.zero_add]
        exact hstop j) hC₀ hrObs hrt
      hb0 hb1 hepsilon hepsM hell hscale

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
