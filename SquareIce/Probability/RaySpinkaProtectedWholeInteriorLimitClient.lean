/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaWholeInteriorPower
import SquareIce.Probability.RaySpinkaProperLimitIdentification

/-!
# Protected finite power through the second resampling and plane limit

The finite inputs are the original adaptive protected-process hypotheses on
each actual finite joint PMF.  The theorem below adds only the genuine
exterior factorization, larger-domain convergence and exhaustion inputs.  It
does not posit a separate whole-region failure estimate.
-/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace SquareIce.RaySpinka.WholeInteriorPower

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.TorusLimit.CommonLimitConstruction
open SquareIce.TorusLimit.Entropy
open SquareIce.RaySpinka NativeCellCovariance NativeColoringCoupling
open SquareIce.RaySpinka.ProperLimitIdentification
open SquareIce.RaySpinka.WholeInteriorLimit
open SquareIce.RaySpinka.WholeRegionCovariance
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.SecondLargeDomain.Client

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Complete finite-protected/second-resample/full-plane composition at the
observation support radius.  The finite power is proved separately on each
actual joint PMF by the accepted protected engine. -/
theorem nonempty_properInteriorExteriorCoupling_of_protected_secondResampling
    {X Y : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]
    [∀ n, Nonempty (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace (Y n)]
    [∀ n, MeasurableSingletonClass (X n)] [∀ n, MeasurableSingletonClass (Y n)]
    (p : ∀ n, PMF (X n × Y n))
    (pad : ∀ n, X n → Lattice → ZMod 3)
    (hpad : ∀ n, Measurable (pad n)) (cmp : ∀ n, Y n → X n)
    (hproper : ∀ n x, IsProperColoring (pad n x))
    (ℱ : ∀ n, Filtration ℕ (inferInstance : MeasurableSpace (X n × Y n)))
    {v : Lattice}
    {prime : ∀ n, ℕ → X n × Y n → Option (Finset Lattice)}
    {success : ∀ n, ℕ → X n × Y n → Prop} {C₀ r : ℕ}
    {state : ∀ n, ℕ → X n × Y n → AdaptiveLoopState v}
    {high low : ∀ n, ℕ → X n × Y n → (Lattice → ℤ)}
    {rObs t : ℕ} {theta M b epsilon ell K : ℝ}
    (μ : ProbabilityMeasure ProperColoring) (D : ℕ → Set Lattice) (C : Set Lattice)
    (hμ : Tendsto (fun n =>
        (pmfProbabilityMeasure ((p n).map Prod.fst)).map (hpad n).aemeasurable)
      atTop (𝓝 (μ.map measurable_subtype_coe.aemeasurable)))
    (hD : ∀ s : Lattice, ∀ᶠ n in atTop, s ∈ D n)
    (hfactor : ∀ n, SecondLargeDomain.ExteriorFactorization (p n)
      (fun x (s : ↥(D n \ C)) => pad n x s.1))
    (hprime : ∀ n i ω, (state n i ω).prime = prime n i ω)
    (hsuccess : ∀ n i ω, success n i ω →
      CommonZeroHeightLoop (state n i ω) (high n i ω) (low n i ω))
    (hcolors : ∀ n i ω z,
      ((finiteProtectedColors (pad n) (cmp n) (hproper n) i ω).1.1 z =
        (((commonZeroHeightPair (state n i ω) (high n i ω) (low n i ω)).1 z : ℤ) :
          ZMod 3)) ∧
      ((finiteProtectedColors (pad n) (cmp n) (hproper n) i ω).2.1 z =
        (((commonZeroHeightPair (state n i ω) (high n i ω) (low n i ω)).2 z : ℤ) :
          ZMod 3)))
    (hB : ∀ n j, MeasurableSet[ℱ n (2 * j)]
      (protectedNonSuccessEvent v (prime n) (success n) C₀ (r + 1) (2 * j)))
    (hcond : ∀ n j, ∀ᵐ ω ∂((p n).toMeasure.restrict
        (protectedNonSuccessEvent v (prime n) (success n) C₀ (r + 1) (2 * j))),
      (condExpKernel (mΩ := inferInstance) (p n).toMeasure (ℱ n (2 * j)) ω).real
        (protectedNonSuccessEvent v (prime n) (success n) C₀ (r + 1)
          (2 * (j + 1))) ≤ 1 - b)
    (hscaleExit : ∀ n, (p n).toMeasure.real
      (protectedScaleExitEvent v (prime n) (success n) C₀ (r + 1)
        (protectedHorizon epsilon ell)) ≤
      Real.exp (-theta * ell) * M ^ (protectedHorizon epsilon ell))
    (hC : 1 ≤ C₀) (hrObs : 0 < rObs) (hrt : rObs ≤ t)
    (htheta : 0 < theta) (hM : 1 ≤ M)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hepsilon : 0 < epsilon) (hepsM : epsilon * Real.log M ≤ theta / 2)
    (hell : 0 ≤ ell)
    (hscale : -Real.log ((rObs : ℝ) / t) / Real.log 2 ≤ ell + K) :
    Nonempty (ProperInteriorExteriorCoupling μ (Set.univ \ C)
      ((arrowObservationBox v r).biUnion arrowColorSupport)
      (2 * (protectedPowerConstant theta b epsilon K *
        ((rObs : ℝ) / t) ^ (protectedPowerAlpha theta b epsilon)))) := by
  apply nonempty_properInteriorExteriorCoupling_of_secondResampling
    p pad hpad cmp μ D C
    ((arrowObservationBox v r).biUnion arrowColorSupport)
    (protectedPowerConstant theta b epsilon K *
      ((rObs : ℝ) / t) ^ (protectedPowerAlpha theta b epsilon))
    hμ hD hfactor
  filter_upwards [] with n
  rw [couplingProbability_finiteProtected_eq (p n) (success n) (pad n) (hpad n)
    (cmp n) (hproper n)]
  exact measureReal_protectedArrowSupportDisagreement_le_power
    (μ := (p n).toMeasure) (ℱ := ℱ n)
    (colors := finiteProtectedColors (pad n) (cmp n) (hproper n))
    (hprime n) (hsuccess n) (hcolors n) (hB n) (hcond n) (hscaleExit n)
    hC hrObs hrt htheta hM hb0 hb1 hepsilon hepsM hell hscale

/-- General-`q` covariance on the intended balanced native law.  The common
marginal is identified by the accepted maximal-entropy theorem, rather than
left as another measure equation. -/
theorem abs_covariance_le_of_properInteriorExteriorCoupling_balanced_q_power
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) {μ : ProbabilityMeasure ProperColoring}
    (hmax : IsMaxEntropyColoringLaw boxTopologicalEntropy μ)
    (S : Set Lattice) (K : Finset Lattice) (J : Finset (Axis × Lattice)) (ε : ℝ)
    (hJK : ∀ j ∈ J, j.2 ∈ K ∧ j.2 - arrowPrevious j.1 ∈ K)
    (c : ProperInteriorExteriorCoupling μ S K ε)
    (F G : Environment → ℝ)
    (He : (↥(Set.univ \ arrowUnsupportedBy S) → ℤ) → ℝ) (hHe : Measurable He)
    (hGdef : ∀ ω, G ω = He (fun j : ↥(Set.univ \ arrowUnsupportedBy S) =>
      arrow j.1.1 ω j.1.2))
    (hFmeas : Measurable F) {q C₀ ρ α : ℝ} (hq : 2 < q)
    (hC₀ : 0 ≤ C₀) (hρ : 0 ≤ ρ)
    (hFq : MemLp F (ENNReal.ofReal q) E.model.π)
    (hGq : MemLp G (ENNReal.ofReal q) E.model.π)
    (hlocal : ∀ ω η, (∀ j ∈ J, arrow j.1 ω j.2 = arrow j.1 η j.2) →
      F ω = F η)
    (hrate : ε ≤ C₀ * ρ ^ α) :
    |(∫ ω, F ω * G ω ∂E.model.π) - (∫ ω, F ω ∂E.model.π) *
        (∫ ω, G ω ∂E.model.π)| ≤
      2 * C₀ ^ (1 - 2 / q) * lpNorm F (ENNReal.ofReal q) E.model.π *
        lpNorm G (ENNReal.ofReal q) E.model.π * ρ ^ (α * (1 - 2 / q)) := by
  exact abs_covariance_le_of_properInteriorExteriorCoupling_q_power
    E.model μ (map_environmentOfColoring_eq_balancedModel H U E hmax)
    S K J ε hJK c F G He hHe hGdef hFmeas hq hC₀ hρ hFq hGq hlocal hrate

end

end SquareIce.RaySpinka.WholeInteriorPower
