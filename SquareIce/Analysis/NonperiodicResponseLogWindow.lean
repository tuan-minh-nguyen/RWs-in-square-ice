import SquareIce.Analysis.NonperiodicGreenLog

/-!
# Finite-range nonperiodic response windows with logarithmic constants

This file combines the genuine augmented Green covariance formula with the
proved fixed-coefficient heat-time cap.  The physical response conclusions are
upper bounds for finite-covariance-range base observables.  They are not lower
bounds, a dual-skew estimate, or a claim about the full cumulative field.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter
open Classical

namespace SquareIce.Analysis.NonperiodicWalkEnergy

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.ResolventDefect
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.MassiveHeat
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- Nonnegativity of the explicit Green-log cap. -/
theorem greenLogCap_nonneg {μ : ℝ} (hμ : 0 < μ) :
    0 ≤ 4 * (Real.log (1 + μ⁻¹) + 1) := by
  have hlog : 0 ≤ Real.log (1 + μ⁻¹) := by
    apply Real.log_nonneg
    have : 0 < μ⁻¹ := inv_pos.mpr hμ
    linarith
  positivity

/-- Absolute cumulative one-copy resolvent window at radius `2^N`. -/
theorem abs_cumulative_walkDualEnergy_le_logWindow (D : StationaryModel)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {μ : ℝ} (hμ : 0 < μ) (N : ℕ) :
    |walkDualEnergy D μ (cumulativeObservable D hfinite N)| ≤
      4 * (((2 * 2 ^ N + 1) ^ 2 : ℕ) : ℝ) *
        (Real.log (1 + μ⁻¹) + 1) * ‖cumulativeObservable D hfinite N‖ ^ 2 := by
  have h := abs_cumulative_walkDualEnergy_le D S hfinite hμ
    (greenLogCap_nonneg hμ) (massiveWalkKernel_le_four_mul_log_window hμ) N
  convert h using 1
  ring

/-- The cumulative resolvent energy itself obeys the same logarithmic window;
its nonnegativity is proved from the face-energy representation. -/
theorem cumulative_walkDualEnergy_le_logWindow (D : StationaryModel)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {μ : ℝ} (hμ : 0 < μ) (N : ℕ) :
    walkDualEnergy D μ (cumulativeObservable D hfinite N) ≤
      4 * (((2 * 2 ^ N + 1) ^ 2 : ℕ) : ℝ) *
        (Real.log (1 + μ⁻¹) + 1) * ‖cumulativeObservable D hfinite N‖ ^ 2 := by
  exact (le_abs_self _).trans (abs_cumulative_walkDualEnergy_le_logWindow
    D S hfinite hμ N)

/-- Reversible physical energy upper window on a finite-covariance-range base
observable.  The augmented walk mass remains `2*lambda`. -/
theorem hMinusEnergy_le_eight_logWindow_of_baseCovarianceRange
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (V : D.H) (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ Components.lInfinityDist z 0 →
      re ⟪V, D.translateL z V⟫_ℂ = 0) :
    D.dissipativeSkewPair.hMinusEnergy hlambda V ≤
      8 * (((2 * R + 1) ^ 2 : ℕ) : ℝ) *
        (Real.log (1 + (2 * lambda)⁻¹) + 1) * ‖V‖ ^ 2 := by
  have hmass : 0 < 2 * lambda := by positivity
  have h := hMinusEnergy_le_of_baseCovarianceRange D hlambda
    (greenLogCap_nonneg hmass) (massiveWalkKernel_le_four_mul_log_window hmass)
    V R hzero
  convert h using 1
  ring

/-- Actual nonreversible massive-response upper window.  No period, Bochner
spectral measure, small-mass asymptotic or dual-skew premise enters. -/
theorem massiveResponse_le_sixteen_logWindow_of_baseCovarianceRange
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (V : D.H) (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ Components.lInfinityDist z 0 →
      re ⟪V, D.translateL z V⟫_ℂ = 0) :
    D.massiveResponse hlambda V ≤
      16 * (((2 * R + 1) ^ 2 : ℕ) : ℝ) *
        (Real.log (1 + (2 * lambda)⁻¹) + 1) * ‖V‖ ^ 2 := by
  have hmass : 0 < 2 * lambda := by positivity
  have h := massiveResponse_le_of_baseCovarianceRange D hlambda
    (greenLogCap_nonneg hmass) (massiveWalkKernel_le_four_mul_log_window hmass)
    V R hzero
  convert h using 1
  ring

/-- Elementary comparison `log(1+(2λ)⁻¹) ≤ 2 log(λ⁻¹)` for `0<λ≤1/2`. -/
theorem log_one_add_inv_two_mul_le_two_log_inv {lambda : ℝ}
    (hlambda : 0 < lambda) (hlambdaHalf : lambda ≤ 1 / 2) :
    Real.log (1 + (2 * lambda)⁻¹) ≤ 2 * Real.log lambda⁻¹ := by
  have hx : 2 ≤ lambda⁻¹ := by
    have hx' := (inv_le_inv₀ (show 0 < (1 / 2 : ℝ) by norm_num) hlambda).2
      hlambdaHalf
    norm_num at hx'
    exact hx'
  have hid : (2 * lambda)⁻¹ = lambda⁻¹ / 2 := by
    field_simp [ne_of_gt hlambda]
  have hsquare : 1 + (2 * lambda)⁻¹ ≤ (lambda⁻¹) ^ 2 := by
    rw [hid]
    nlinarith [sq_nonneg lambda⁻¹]
  calc
    Real.log (1 + (2 * lambda)⁻¹) ≤ Real.log ((lambda⁻¹) ^ 2) := by
      apply Real.log_le_log (by positivity) hsquare
    _ = 2 * Real.log lambda⁻¹ := by
      rw [Real.log_pow]
      norm_num

/-- Small-mass form with the original `log(lambda⁻¹)` normalization and all
cutoff/norm factors retained. -/
theorem massiveResponse_le_sixteen_smallMass_of_baseCovarianceRange
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda)
    (hlambdaHalf : lambda ≤ 1 / 2) (V : D.H) (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ Components.lInfinityDist z 0 →
      re ⟪V, D.translateL z V⟫_ℂ = 0) :
    D.massiveResponse hlambda V ≤
      16 * (((2 * R + 1) ^ 2 : ℕ) : ℝ) *
        (1 + 2 * Real.log lambda⁻¹) * ‖V‖ ^ 2 := by
  have hmain := massiveResponse_le_sixteen_logWindow_of_baseCovarianceRange
    D hlambda V R hzero
  have hlog := log_one_add_inv_two_mul_le_two_log_inv hlambda hlambdaHalf
  let K : ℝ := 16 * (((2 * R + 1) ^ 2 : ℕ) : ℝ) * ‖V‖ ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  calc
    D.massiveResponse hlambda V ≤
        16 * (((2 * R + 1) ^ 2 : ℕ) : ℝ) *
          (Real.log (1 + (2 * lambda)⁻¹) + 1) * ‖V‖ ^ 2 := hmain
    _ = K * (Real.log (1 + (2 * lambda)⁻¹) + 1) := by
      dsimp [K]
      ring
    _ ≤ K * (2 * Real.log lambda⁻¹ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    _ = 16 * (((2 * R + 1) ^ 2 : ℕ) : ℝ) *
        (1 + 2 * Real.log lambda⁻¹) * ‖V‖ ^ 2 := by
      dsimp [K]
      ring

end

end SquareIce.Analysis.NonperiodicWalkEnergy
