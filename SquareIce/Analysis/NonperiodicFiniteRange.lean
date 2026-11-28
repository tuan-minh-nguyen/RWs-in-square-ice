import SquareIce.Analysis.NonperiodicEvenLiftResponse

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

/-- The closed symmetric integer box of radius `R`.  Boundary covariances may
also vanish; retaining them does not change the finite sum. -/
def covarianceBox (R : ℕ) : Finset Lattice :=
  (Finset.Icc (-(R : ℤ)) (R : ℤ)).product (Finset.Icc (-(R : ℤ)) (R : ℤ))

/-- Exact cardinality `(2*R+1)^2`, without a floor or approximation. -/
@[simp] theorem covarianceBox_card (R : ℕ) :
    (covarianceBox R).card = (2 * R + 1) ^ 2 := by
  simp only [covarianceBox]
  norm_num
  have h : ((R : ℤ) + 1 + (R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [h]
  ring

/-- A coordinate outside the closed radius-`R` interval has absolute value
strictly larger than `R`. -/
theorem abs_gt_of_not_mem_covarianceInterval {R : ℕ} {x : ℤ}
    (hx : x ∉ Finset.Icc (-(R : ℤ)) (R : ℤ)) : (R : ℝ) < |(x : ℝ)| := by
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  by_cases hleft : -(R : ℤ) ≤ x
  · have hright : ¬x ≤ (R : ℤ) := by
      intro hle
      exact hx (Finset.mem_Icc.mpr ⟨hleft, hle⟩)
    have hxR : (R : ℤ) < x := lt_of_not_ge hright
    have hxR' : (R : ℝ) < (x : ℝ) := by exact_mod_cast hxR
    exact hxR'.trans_le (le_abs_self _)
  · have hxR : x < -(R : ℤ) := lt_of_not_ge hleft
    have hxR' : (x : ℝ) < -(R : ℝ) := by exact_mod_cast hxR
    have hxneg : (x : ℝ) < 0 := by linarith
    rw [abs_of_neg hxneg]
    linarith

/-- Outside `covarianceBox`, the physical `lInfinityDist` from zero is at
least `R`. -/
theorem covarianceRadius_le_dist_of_not_mem_box {R : ℕ} {z : Lattice}
    (hz : z ∉ covarianceBox R) : (R : ℝ) ≤ Components.lInfinityDist z 0 := by
  have hor : z.1 ∉ Finset.Icc (-(R : ℤ)) (R : ℤ) ∨
      z.2 ∉ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
    by_contra hnot
    push Not at hnot
    exact hz (Finset.mem_product.mpr ⟨hnot.1, hnot.2⟩)
  rcases hor with h | h
  · have habs := abs_gt_of_not_mem_covarianceInterval h
    have hdist : Components.lInfinityDist z 0 =
        max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
      simp [Components.lInfinityDist]
    calc
      (R : ℝ) ≤ |(z.1 : ℝ)| := habs.le
      _ ≤ Components.lInfinityDist z 0 := by
        rw [hdist]
        exact le_max_left _ _
  · have habs := abs_gt_of_not_mem_covarianceInterval h
    have hdist : Components.lInfinityDist z 0 =
        max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
      simp [Components.lInfinityDist]
    calc
      (R : ℝ) ≤ |(z.2 : ℝ)| := habs.le
      _ ≤ Components.lInfinityDist z 0 := by
        rw [hdist]
        exact le_max_right _ _

/-- The resolvent energy is a finite-box covariance sum under the exact range
hypothesis on the original augmented action. -/
theorem walkDualEnergy_eq_sum_covarianceBox (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (V : phaseH D) (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ Components.lInfinityDist z 0 →
      re ⟪V, PhaseAugmented.translateLp D 2 z V⟫_ℂ = 0) :
    walkDualEnergy D μ V = ∑ z ∈ covarianceBox R,
      massiveWalkKernel μ z * re ⟪V, PhaseAugmented.translateLp D 2 z V⟫_ℂ := by
  rw [walkDualEnergy_eq_tsum_real_covariance D hμ]
  apply tsum_eq_sum
  intro z hz
  rw [hzero z (covarianceRadius_le_dist_of_not_mem_box hz), mul_zero]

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

/-- Exact-cardinality finite-window bound from a nonnegative cap on every
fixed Green coefficient. -/
theorem abs_walkDualEnergy_le_of_covarianceRange (D : StationaryModel)
    {μ B : ℝ} (hμ : 0 < μ) (hB : 0 ≤ B)
    (hcoeff : ∀ z : Lattice, massiveWalkKernel μ z ≤ B)
    (V : phaseH D) (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ Components.lInfinityDist z 0 →
      re ⟪V, PhaseAugmented.translateLp D 2 z V⟫_ℂ = 0) :
    |walkDualEnergy D μ V| ≤
      ((2 * R + 1) ^ 2 : ℕ) * B * ‖V‖ ^ 2 := by
  rw [walkDualEnergy_eq_sum_covarianceBox D hμ V R hzero]
  calc
    |∑ z ∈ covarianceBox R, massiveWalkKernel μ z *
        re ⟪V, PhaseAugmented.translateLp D 2 z V⟫_ℂ| ≤
      ∑ z ∈ covarianceBox R, |massiveWalkKernel μ z *
        re ⟪V, PhaseAugmented.translateLp D 2 z V⟫_ℂ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ covarianceBox R, B * ‖V‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro z _hz
      have hcov : |re ⟪V, PhaseAugmented.translateLp D 2 z V⟫_ℂ| ≤ ‖V‖ ^ 2 := by
        calc
          |re ⟪V, PhaseAugmented.translateLp D 2 z V⟫_ℂ| ≤
              ‖⟪V, PhaseAugmented.translateLp D 2 z V⟫_ℂ‖ :=
            RCLike.abs_re_le_norm _
          _ ≤ ‖V‖ * ‖PhaseAugmented.translateLp D 2 z V‖ :=
            norm_inner_le_norm _ _
          _ = ‖V‖ ^ 2 := by rw [PhaseAugmented.norm_translateLp]; ring
      rw [abs_mul, abs_of_nonneg (massiveWalkKernel_nonneg μ z)]
      exact mul_le_mul (hcoeff z) hcov (abs_nonneg _) hB
    _ = ((2 * R + 1) ^ 2 : ℕ) * B * ‖V‖ ^ 2 := by
      simp only [Finset.sum_const, covarianceBox_card, nsmul_eq_mul]
      push_cast
      ring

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
