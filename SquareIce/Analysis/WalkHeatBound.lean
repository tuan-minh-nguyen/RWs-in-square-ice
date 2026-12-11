import SquareIce.Analysis.HeatCenter
import SquareIce.Analysis.ModifiedBesselOrder
import SquareIce.Analysis.MassiveGreenCoefficients

/-! # Pointwise bound for the classical walk in two dimensions -/

namespace SquareIce.Analysis.NonperiodicWalkEnergy

open SquareIce.InfiniteVolume SquareIce.MassiveHeat

/-- The centered one-dimensional walk kernel dominates every displacement. -/
theorem classicalWalkKernel_le_center {s : ℝ} (hs : 0 ≤ s) (k : ℤ) :
    classicalWalkKernel s k ≤ classicalWalkKernel s 0 := by
  unfold classicalWalkKernel
  simp only [Int.natAbs_zero]
  exact mul_le_mul_of_nonneg_left
    (modifiedBesselI_antitone (by positivity) (Nat.zero_le k.natAbs))
    (Real.exp_nonneg _)

/-- The two-dimensional product kernel has the explicit `4/(1+s)` window. -/
theorem productKernel_classicalWalkKernel_le_four_div_one_add {s : ℝ}
    (hs : 0 ≤ s) (z : Lattice) :
    productKernel (classicalWalkKernel s) z ≤ 4 / (1 + s) := by
  have hspos : 0 < 1 + s := by linarith
  have hroot : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.2 hspos
  have hk (k : ℤ) : classicalWalkKernel s k ≤ 2 / Real.sqrt (1 + s) := by
    calc
      classicalWalkKernel s k ≤ classicalWalkKernel s 0 :=
        classicalWalkKernel_le_center hs k
      _ = returnAmplitude s := classicalWalkKernel_zero_eq_returnAmplitude s
      _ ≤ 2 / Real.sqrt (1 + s) := returnAmplitude_le_two_div_sqrt_one_add hs
  calc
    productKernel (classicalWalkKernel s) z =
        classicalWalkKernel s z.1 * classicalWalkKernel s z.2 := rfl
    _ ≤ (2 / Real.sqrt (1 + s)) * (2 / Real.sqrt (1 + s)) := by
      exact mul_le_mul (hk z.1) (hk z.2)
        (classicalWalkKernel_nonneg hs z.2) (by positivity)
    _ = 4 / (1 + s) := by
      field_simp [ne_of_gt hroot]
      nlinarith [Real.sq_sqrt hspos.le]

end SquareIce.Analysis.NonperiodicWalkEnergy
