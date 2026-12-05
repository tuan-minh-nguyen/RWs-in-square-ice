import SquareIce.Probability.RaySpinkaProtectedProcessInputs
import SquareIce.Probability.RaySpinkaGuardedAnnulusLoss

set_option warningAsError true

/-! Protected scale-exit estimate from the guarded live-annulus inputs. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.ProtectedIteration.ProcessInputs

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.ProtectedIteration

noncomputable section

variable {Ω : Type*}

theorem measureReal_protectedScaleExit_le_exp_mul_pow_of_guarded_annulus
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {v : ℤ × ℤ}
    {prime unprimed : ℕ → Ω → Option (Finset (ℤ × ℤ))}
    {success : ℕ → Ω → Prop} {h h' : ℕ → Ω → ℤ × ℤ → ℤ}
    {s : ℕ → Ω → ℕ} {C₀ r q₀ L m : ℕ} {C c theta ell : ℝ}
    (T : ∀ i ω, Equation47M5.StoppedStepSpec (h i ω) (h' i ω) v
      (prime i ω) (unprimed i ω) (prime (i + 1) ω))
    (hs : ∀ i ω D, prime i ω = some D → enclosedDyadicExponent D v = s i ω)
    (hbox : ∀ i ω D, prime i ω = some D → vertexBox v (2 ^ s i ω) ⊆ D)
    (hinit : ∀ ω, ∃ D, prime 0 ω = some D ∧
      vertexBox v (2 ^ (q₀ + L)) ⊆ D)
    (hthreshold : C₀ * r ≤ 2 ^ q₀) (hell : ell ≤ (L : ℝ))
    (hΔ : ∀ i, StronglyMeasurable[ℱ (i + 1)] (fun ω =>
      (Equation47M5.stoppedDyadicLoss (v := v) (prime i ω) (prime (i + 1) ω) : ℝ)))
    (hC : 1 ≤ C) (hc : 0 < c) (htheta : 0 < theta) (htc : theta < c / 4)
    (hfirst : ∀ i t : ℕ, ∀ᵐ ω ∂(μ.trim (ℱ.le i)),
      (condExpKernel (mΩ := mΩ) μ (ℱ i) ω).real
        {ω' | prime i ω' ≠ none ∧ 2 * t ≤ s i ω' ∧ ¬ Equation47M5.DyadicSixLoop (h i ω') v (s i ω' - t) (s i ω')} ≤
          C * Real.exp (-c * t))
    (hsecond : ∀ i t : ℕ, ∀ᵐ ω ∂(μ.trim (ℱ.le i)),
      (condExpKernel (mΩ := mΩ) μ (ℱ i) ω).real
        {ω' | prime i ω' ≠ none ∧ 2 * t ≤ s i ω' ∧ ¬ Equation47M5.DyadicSixLoop (h' i ω') v (s i ω' - 2 * t) (s i ω' - t)} ≤
          C * Real.exp (-c * t)) :
    μ.real (protectedScaleExitEvent v prime success C₀ r m) ≤
      Real.exp (-theta * ell) * protectedStoppedMGFConstant C c theta ^ m := by
  have hcond : ∀ i, Equation47M5.HasCondMGFBound (ℱ i) (ℱ.le i)
      (fun ω => (Equation47M5.stoppedDyadicLoss (v := v)
        (prime i ω) (prime (i + 1) ω) : ℝ)) theta
        (protectedStoppedMGFConstant C c theta) μ := by
    intro i
    exact Equation47M5.hasCondMGFBound_stopped_loss_of_guarded_annulus_estimates
      (ℱ.le i) (((hΔ i).mono (ℱ.le (i + 1))).measurable)
      hC hc htheta htc (T i) (hs i) (hbox i) (hfirst i) (hsecond i)
  calc
    μ.real (protectedScaleExitEvent v prime success C₀ r m) ≤
        μ.real {ω | ell ≤ ∑ i ∈ Finset.range m,
          (Equation47M5.stoppedDyadicLoss (v := v)
            (prime i ω) (prime (i + 1) ω) : ℝ)} :=
      measureReal_mono (protectedScaleExitEvent_subset_sum_stoppedDyadicLoss
        T hs hbox hinit hthreshold hell) (measure_ne_top _ _)
    _ ≤ Real.exp (-theta * ell) * protectedStoppedMGFConstant C c theta ^ m :=
      Equation47M5.measureReal_sum_loss_le_exp_mul_pow hΔ hcond ell htheta m

end
end SquareIce.RaySpinka.ProtectedIteration.ProcessInputs
