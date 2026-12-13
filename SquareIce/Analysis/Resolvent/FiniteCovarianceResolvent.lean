import SquareIce.Analysis.HeightSpectrum.NonperiodicWalkEnergy
import SquareIce.Components.Radius.Cutoff

/-! # Resolvent energy for a field of finite covariance range -/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory InnerProductSpace RCLike

namespace SquareIce.Analysis.NonperiodicWalkEnergy

open SquareIce.InfiniteVolume PhaseAugmented
open PhaseAugmented.StreamResolvent PhaseAugmented.StreamResolvent.ResolventDefect
open SquareIce.MassiveHeat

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

end

end SquareIce.Analysis.NonperiodicWalkEnergy
