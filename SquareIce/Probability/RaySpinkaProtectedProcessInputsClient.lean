import SquareIce.Probability.RaySpinkaProtectedProcessInputs

set_option warningAsError true

/-!
# Protected finite power from the native process inputs

This is a client of `measureReal_protectedArrowSupportDisagreement_le_power`,
not another finite-power proof. The only retained probabilistic inputs are the
history-conditioned two-annulus estimates and the raw `tau ≤ 2*j+2` estimate.
The scale-loss inclusion and the even-history measurability are discharged.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.ProtectedIteration.ProcessInputs

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.NativeCellCovariance
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.WholeRegionCovariance

noncomputable section

/-- Native stopped-process client of the whole-arrow protected finite power.
The initial domain encloses `Q_{2^(q₀+L)}`, with `C₀*(r+1) ≤ 2^q₀` and
`ell ≤ L`; this is the actual initialization/scale relation used in the loss
inclusion. No scale-exit inclusion or history measurability is re-assumed. -/
theorem measureReal_protectedArrowSupportDisagreement_le_power_of_processInputs
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : ℤ × ℤ}
    {prime unprimed : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop}
    {state : ℕ → Ω → AdaptiveLoopState v}
    {high low : ℕ → Ω → (ℤ × ℤ → ℤ)}
    {colors : ℕ → Ω → M7.ProperColoring × M7.ProperColoring}
    {h h' : ℕ → Ω → ℤ × ℤ → ℤ} {s : ℕ → Ω → ℕ}
    {C₀ r q₀ L rObs t : ℕ} {C c theta b epsilon ell K : ℝ}
    (hprime : ∀ i ω, (state i ω).prime = prime i ω)
    (hsuccess : ∀ i ω, success i ω →
      CommonZeroHeightLoop (state i ω) (high i ω) (low i ω))
    (hcolors : ∀ i ω z,
      (colors i ω).1.1 z =
        (((commonZeroHeightPair (state i ω) (high i ω) (low i ω)).1 z : ℤ) : ZMod 3) ∧
      (colors i ω).2.1 z =
        (((commonZeroHeightPair (state i ω) (high i ω) (low i ω)).2 z : ℤ) : ZMod 3))
    (T : ∀ i ω, Equation47M5.StoppedStepSpec (h i ω) (h' i ω) v
      (prime i ω) (unprimed i ω) (prime (i + 1) ω))
    (hs : ∀ i ω D, prime i ω = some D → enclosedDyadicExponent D v = s i ω)
    (hbox : ∀ i ω D, prime i ω = some D → vertexBox v (2 ^ s i ω) ⊆ D)
    (hinit : ∀ ω, ∃ D, prime 0 ω = some D ∧
      vertexBox v (2 ^ (q₀ + L)) ⊆ D)
    (hthreshold : C₀ * (r + 1) ≤ 2 ^ q₀) (hellLoss : ell ≤ (L : ℝ))
    (hΔ : ∀ i, StronglyMeasurable[ℱ (i + 1)] (fun ω =>
      (Equation47M5.stoppedDyadicLoss (v := v) (prime i ω) (prime (i + 1) ω) : ℝ)))
    (hC : 1 ≤ C) (hc : 0 < c) (htheta : 0 < theta) (htc : theta < c / 4)
    (hfirst : ∀ i u : ℕ, ∀ᵐ ω ∂(μ.trim (ℱ.le i)),
      (condExpKernel (mΩ := mΩ) μ (ℱ i) ω).real
        {ω' | ¬ Equation47M5.DyadicSixLoop (h i ω') v (s i ω' - u) (s i ω')} ≤
          C * Real.exp (-c * u))
    (hsecond : ∀ i u : ℕ, ∀ᵐ ω ∂(μ.trim (ℱ.le i)),
      (condExpKernel (mΩ := mΩ) μ (ℱ i) ω).real
        {ω' | ¬ Equation47M5.DyadicSixLoop (h' i ω') v (s i ω' - 2 * u) (s i ω' - u)} ≤
          C * Real.exp (-c * u))
    (hsuccessMeasurable : ∀ n j, j ≤ n → MeasurableSet[ℱ n] {ω | success j ω})
    (hgateMeasurable : ∀ n j, j ≤ n →
      MeasurableSet[ℱ n] {ω | DyadicScaleGate v C₀ (r + 1) (prime j ω)})
    (hstop : ∀ j, ∀ᵐ ω ∂(μ.restrict
        (protectedNonSuccessEvent v prime success C₀ (r + 1) (2 * j))),
      b ≤ (condExpKernel (mΩ := mΩ) μ (ℱ (2 * j)) ω).real
        {ω' | protectedTau success (2 * (j + 1)) ω' ≤ 2 * (j + 1)})
    (hC₀ : 1 ≤ C₀) (hrObs : 0 < rObs) (hrt : rObs ≤ t)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hepsilon : 0 < epsilon)
    (hepsM : epsilon * Real.log (protectedStoppedMGFConstant C c theta) ≤ theta / 2)
    (hell : 0 ≤ ell)
    (hscale : -Real.log ((rObs : ℝ) / t) / Real.log 2 ≤ ell + K) :
    μ.real (protectedArrowSupportDisagreement success colors v r
      (protectedHorizon epsilon ell)) ≤
      protectedPowerConstant theta b epsilon K *
        ((rObs : ℝ) / t) ^ (protectedPowerAlpha theta b epsilon) := by
  let M := protectedStoppedMGFConstant C c theta
  have hM : 1 ≤ M := one_le_protectedStoppedMGFConstant hC htheta htc
  have hscaleExit : μ.real (protectedScaleExitEvent v prime success C₀ (r + 1)
      (protectedHorizon epsilon ell)) ≤
      Real.exp (-theta * ell) * M ^ (protectedHorizon epsilon ell) := by
    dsimp [M]
    exact measureReal_protectedScaleExit_le_exp_mul_pow_of_annulus
      T hs hbox hinit hthreshold hellLoss hΔ hC hc htheta htc hfirst hsecond
  have hB : ∀ j, MeasurableSet[ℱ (2 * j)]
      (protectedNonSuccessEvent v prime success C₀ (r + 1) (2 * j)) := by
    intro j
    exact measurableSet_protectedNonSuccessEvent
      (hsuccessMeasurable (2 * j)) (hgateMeasurable (2 * j))
  have hnext : ∀ j, MeasurableSet[ℱ (2 * (j + 1))]
      (protectedNonSuccessEvent v prime success C₀ (r + 1) (2 * (j + 1))) := by
    intro j
    exact measurableSet_protectedNonSuccessEvent
      (hsuccessMeasurable (2 * (j + 1))) (hgateMeasurable (2 * (j + 1)))
  have hcond : ∀ j, ∀ᵐ ω ∂(μ.restrict
      (protectedNonSuccessEvent v prime success C₀ (r + 1) (2 * j))),
      (condExpKernel (mΩ := mΩ) μ (ℱ (2 * j)) ω).real
        (protectedNonSuccessEvent v prime success C₀ (r + 1) (2 * (j + 1))) ≤ 1 - b := by
    intro j
    exact protectedNonSuccess_condExpKernel_le_one_sub_of_tau_le
      ((ℱ.le _) _ (hnext j)) (hstop j)
  exact measureReal_protectedArrowSupportDisagreement_le_power
    hprime hsuccess hcolors hB hcond hscaleExit hC₀ hrObs hrt htheta hM
    hb0 hb1 hepsilon hepsM hell hscale

end
end SquareIce.RaySpinka.ProtectedIteration.ProcessInputs
