import SquareIce.Analysis.Occupation.AugmentedField
import SquareIce.InfiniteVolume.NativeO3PotentialMoments

/-! # Eighth moment of the maximum of the local potential -/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial NativeO3PotentialMoments
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.CumulativeFairResidual

namespace SquareIce.FiniteCell.ShortInterval

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

private theorem localPotential_pow_eight_le (U : Rect) (g : Face U → ℝ) (P : Datum2) :
    ‖(localPotential U 1 one_pos g P).1‖ ^ 8 ≤ cellPotentialMaxSq U g P ^ 4 := by
  have h : ‖(localPotential U 1 one_pos g P).1‖ ≤ Real.sqrt (cellPotentialMaxSq U g P) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro x
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (cellPotential_pointwise_sq_le_max U g P x)
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Real.sq_sqrt (cellPotentialMaxSq_nonneg U g P)] at h₂
  rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) h₂ 4

/-- We pass from the fourth moment of the maximum of the sum of the two
squares to the eighth moment of the Dirichlet potential in Proposition 6.12. -/
theorem planar_localPotential_eighth_le (D : StationaryModel) (U : Rect) (R : ℝ) (P : Datum2)
    {C s : ℝ} (hC : 0 ≤ C) (hs : 1 ≤ s)
    (hmax : (∫ a, cellPotentialMaxSq U
      (augmentedCellFaceData (planarAugmentedFaceField R) U a 0) P ^ 4
        ∂(law D).prod (offsetLaw U)) ≤ C * (U.m : ℝ) ^ 8 * s ^ 24) :
    (∫ a, ‖(localPotential U 1 one_pos
      (augmentedCellFaceData (planarAugmentedFaceField R) U a 0) P).1‖ ^ 8
        ∂(law D).prod (offsetLaw U)) ^ (1 / 8 : ℝ) ≤ (1 + C) * (U.m : ℝ) * s ^ 3 := by
  let A := augmentedJointCellDataMapOfFiniteRange (planarAugmentedFaceField R)
    (planarAugmentedFaceField_finite_range R) U 0
  let f (g : Face U → ℝ) := ‖(localPotential U 1 one_pos g P).1‖ ^ 8
  let μ := (law D).prod (offsetLaw U)
  let I := ∫ a, f (A.toFun a) ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have hI' : I ≤ C * (U.m : ℝ) ^ 8 * s ^ 24 :=
    (integral_mono (A.integrable_comp (μ := μ) f)
      (A.integrable_comp (fun g => cellPotentialMaxSq U g P ^ 4))
      (fun a => localPotential_pow_eight_le U (A.toFun a) P)).trans hmax
  have hs₀ := zero_le_one.trans hs
  have hc : C ≤ (1 + C) ^ 8 :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right hC) (by decide))
  change I ^ (1 / 8 : ℝ) ≤ _
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hI _) (by positivity) (by decide : 8 ≠ 0)).mp
  rw [show (1 / 8 : ℝ) = ((8 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow hI (by decide : (8 : ℕ) ≠ 0), mul_pow, mul_pow, ← pow_mul]
  exact hI'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))

end SquareIce.FiniteCell.ShortInterval
