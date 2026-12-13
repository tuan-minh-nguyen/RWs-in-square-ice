import SquareIce.Analysis.HeightSpectrum.NonperiodicEvenLiftResponse
import SquareIce.Analysis.Resolvent.FiniteCovarianceResolvent

set_option maxHeartbeats 800000

/-!
# Finite-covariance-range resolvent windows

The full covariance series on the actual nonperiodic carrier reduces to an
explicit symmetric integer box.  A per-coefficient cap therefore gives an
exact-cardinality response bound.  The logarithmic heat-kernel cap is supplied
in a separate module.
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
open SquareIce.Analysis.CumulativePhysicalCovarianceRange

noncomputable section

/-- The actual cumulative cutoff has the finite-box resolvent formula with
`R = 2^N`; all E3 and finite-component hypotheses remain explicit. -/
theorem cumulative_walkDualEnergy_eq_sum_covarianceBox (D : StationaryModel)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {μ : ℝ} (hμ : 0 < μ) (N : ℕ) :
    walkDualEnergy D μ (cumulativeObservable D hfinite N) =
      ∑ z ∈ covarianceBox (2 ^ N), massiveWalkKernel μ z *
        re ⟪cumulativeObservable D hfinite N,
          PhaseAugmented.translateLp D 2 z
            (cumulativeObservable D hfinite N)⟫_ℂ := by
  apply walkDualEnergy_eq_sum_covarianceBox D hμ _ _
  intro z hz
  have hz0 : (2 : ℝ) ^ N ≤ Components.lInfinityDist 0 z := by
    rw [show Components.lInfinityDist 0 z = Components.lInfinityDist z 0 by
      simp [Components.lInfinityDist]]
    exact_mod_cast hz
  have h := inner_translate_cumulative_eq_zero_of_lInfinityDist S hfinite N hz0
  simpa only [PhaseAugmented.translateLp_zero, map_zero] using congrArg re h

/-- The cumulative one-copy band obeys the same exact finite-window cap at
`R = 2^N`. -/
theorem abs_cumulative_walkDualEnergy_le (D : StationaryModel)
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {μ B : ℝ} (hμ : 0 < μ) (hB : 0 ≤ B)
    (hcoeff : ∀ z : Lattice, massiveWalkKernel μ z ≤ B) (N : ℕ) :
    |walkDualEnergy D μ (cumulativeObservable D hfinite N)| ≤
      ((2 * 2 ^ N + 1) ^ 2 : ℕ) * B *
        ‖cumulativeObservable D hfinite N‖ ^ 2 := by
  apply abs_walkDualEnergy_le_of_covarianceRange D hμ hB hcoeff _ _
  intro z hz
  have hz0 : (2 : ℝ) ^ N ≤ Components.lInfinityDist 0 z := by
    rw [show Components.lInfinityDist 0 z = Components.lInfinityDist z 0 by
      simp [Components.lInfinityDist]]
    exact_mod_cast hz
  have h := inner_translate_cumulative_eq_zero_of_lInfinityDist S hfinite N hz0
  simpa only [PhaseAugmented.translateLp_zero, map_zero] using congrArg re h

/-- Physical reversible upper window for a finite-covariance-range base
observable, with augmented mass `2*lambda`. -/
theorem hMinusEnergy_le_of_baseCovarianceRange (D : StationaryModel)
    {lambda B : ℝ} (hlambda : 0 < lambda) (hB : 0 ≤ B)
    (hcoeff : ∀ z : Lattice, massiveWalkKernel (2 * lambda) z ≤ B)
    (V : D.H) (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ Components.lInfinityDist z 0 →
      re ⟪V, D.translateL z V⟫_ℂ = 0) :
    D.dissipativeSkewPair.hMinusEnergy hlambda V ≤
      2 * (((2 * R + 1) ^ 2 : ℕ) * B * ‖V‖ ^ 2) := by
  rw [hMinusEnergy_eq_two_mul_walkDualEnergy_evenLift D hlambda]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  have hW := abs_walkDualEnergy_le_of_covarianceRange D
    (by positivity : 0 < 2 * lambda) hB hcoeff (evenLift D 2 V) R (by
      intro z hz
      rw [covariance_evenLift]
      exact hzero z hz)
  exact (le_abs_self _).trans (by simpa using hW)

/-- Actual nonreversible response upper window, retaining `2*lambda` and the
full one-copy norm. -/
theorem massiveResponse_le_of_baseCovarianceRange (D : StationaryModel)
    {lambda B : ℝ} (hlambda : 0 < lambda) (hB : 0 ≤ B)
    (hcoeff : ∀ z : Lattice, massiveWalkKernel (2 * lambda) z ≤ B)
    (V : D.H) (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ Components.lInfinityDist z 0 →
      re ⟪V, D.translateL z V⟫_ℂ = 0) :
    D.massiveResponse hlambda V ≤
      4 * (((2 * R + 1) ^ 2 : ℕ) * B * ‖V‖ ^ 2) := by
  have hresponse := massiveResponse_le_four_mul_walkDualEnergy_evenLift D hlambda V
  apply hresponse.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
  have hW := abs_walkDualEnergy_le_of_covarianceRange D
    (by positivity : 0 < 2 * lambda) hB hcoeff (evenLift D 2 V) R (by
      intro z hz
      rw [covariance_evenLift]
      exact hzero z hz)
  exact (le_abs_self _).trans (by simpa using hW)

end

end SquareIce.Analysis.NonperiodicWalkEnergy
