import SquareIce.Probability.RaySpinkaProtectedPowerArithmetic

open MeasureTheory Set
open SquareIce.RaySpinka.ProtectedIteration

/-- One initial scale loss costs one additional moment bound. The power has
the same exponent as for the subsequent two-step iterations. -/
theorem measureReal_le_protectedPower_after_one_initial_step
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    [IsProbabilityMeasure μ] {A scaleExit nonSuccess : Set Ω}
    {rho theta M b epsilon ell K : ℝ}
    (hsub : A ⊆ scaleExit ∪ nonSuccess)
    (hscaleExit : μ.real scaleExit ≤
      Real.exp (-theta * ell) * M ^ (protectedHorizon epsilon ell + 1))
    (hnonSuccess : μ.real nonSuccess ≤ (1 - b) ^ (protectedHorizon epsilon ell / 2))
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (htheta : 0 < theta) (hM : 1 ≤ M)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hepsilon : 0 < epsilon) (hepsM : epsilon * Real.log M ≤ theta / 2)
    (hell : 0 ≤ ell) (hscale : -Real.log rho / Real.log 2 ≤ ell + K) :
    μ.real A ≤ (M * Real.exp ((theta / 2) * K) +
      Real.exp ((-Real.log (1 - b)) + ((-Real.log (1 - b)) * epsilon / 2) * K)) *
      rho ^ protectedPowerAlpha theta b epsilon := by
  simpa only [pow_one] using
    measureReal_le_protectedPower_after_initial_steps (initialSteps := 1)
      hsub hscaleExit hnonSuccess hrho hrho1 htheta hM hb0 hb1 hepsilon hepsM hell hscale

#print axioms SquareIce.RaySpinka.ProtectedIteration.measureReal_le_protectedPower_after_initial_steps
#print axioms SquareIce.RaySpinka.ProtectedIteration.measureReal_le_protectedPower_of_two_tails
#print axioms measureReal_le_protectedPower_after_one_initial_step
