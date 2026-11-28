import SquareIce.Analysis.NonperiodicFiniteRange
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Explicit logarithmic cap for the massive Green coefficients

The one-dimensional Bessel order bound and the proved Gaussian return-window
estimate give `p_s(z) ≤ 2 / sqrt(1+s)`.  Product-kernel integration therefore
yields a fixed-coefficient logarithmic cap, without a spectral measure or a
periodic model.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology Real
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter Set
open Classical

namespace SquareIce.Analysis.NonperiodicWalkEnergy

open SquareIce SquareIce.InfiniteVolume
open SquareIce.MassiveHeat

noncomputable section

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

/-- Damped heat mass has the `exp(-μs)/(1+s)` envelope at every displacement. -/
theorem damped_product_le_four_exp_div_one_add {μ s : ℝ} (hs : 0 ≤ s)
    (z : Lattice) :
    Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) z ≤
      4 * Real.exp (-(μ * s)) / (1 + s) := by
  have hprod := productKernel_classicalWalkKernel_le_four_div_one_add hs z
  calc
    Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) z ≤
        Real.exp (-(μ * s)) * (4 / (1 + s)) :=
      mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _)
    _ = 4 * Real.exp (-(μ * s)) / (1 + s) := by ring

/-- On `0 ≤ s ≤ μ⁻¹`, the damped heat mass is bounded by `4/(1+s)`. -/
theorem damped_product_le_four_div_one_add_of_le_inv {μ s : ℝ}
    (hμ : 0 < μ) (hs : 0 ≤ s) (z : Lattice) :
    Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) z ≤
      4 / (1 + s) := by
  have hexp : Real.exp (-(μ * s)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg hμ.le hs)
  have hnonneg : 0 ≤ 4 / (1 + s) := by positivity
  calc
    Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) z ≤
        4 * Real.exp (-(μ * s)) / (1 + s) :=
      damped_product_le_four_exp_div_one_add hs z
    _ = Real.exp (-(μ * s)) * (4 / (1 + s)) := by ring
    _ ≤ 4 / (1 + s) := mul_le_of_le_one_left hnonneg hexp

/-- The finite-time integral is exactly `4*log(1+μ⁻¹)`. -/
theorem integral_initial_four_div_one_add {μ : ℝ} (hμ : 0 < μ) :
    (∫ s in (0 : ℝ)..μ⁻¹, 4 / (1 + s)) =
      4 * Real.log (1 + μ⁻¹) := by
  have hstart : (0 : ℝ) < 1 := zero_lt_one
  have hend : (0 : ℝ) < 1 + μ⁻¹ := by positivity
  calc
    (∫ s in (0 : ℝ)..μ⁻¹, 4 / (1 + s)) =
        4 * ∫ s in (0 : ℝ)..μ⁻¹, (1 + s)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _hs
      change 4 / (1 + s) = 4 * (1 + s)⁻¹
      rw [div_eq_mul_inv]
    _ = 4 * ∫ s in (1 : ℝ)..(1 + μ⁻¹), s⁻¹ := by
      rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) 1]
      simp
    _ = 4 * Real.log (1 + μ⁻¹) := by
      rw [integral_inv_of_pos hstart hend]
      simp

/-- The damped tail over `s > μ⁻¹` has exact majorant integral `4*exp(-1)`. -/
theorem integral_tail_majorant {μ : ℝ} (hμ : 0 < μ) :
    (∫ s in Set.Ioi μ⁻¹, 4 * μ * Real.exp (-(μ * s))) =
      4 * Real.exp (-1) := by
  rw [MeasureTheory.integral_const_mul]
  rw [show (fun s : ℝ => Real.exp (-(μ * s))) =
      (fun s : ℝ => Real.exp ((-μ) * s)) by
    funext s
    congr 1
    ring]
  rw [integral_exp_mul_Ioi (by linarith : -μ < 0) μ⁻¹]
  have hmul : μ * μ⁻¹ = 1 := by field_simp [ne_of_gt hμ]
  rw [show (-μ) * μ⁻¹ = -1 by
    rw [← hmul]
    ring]
  field_simp [ne_of_gt hμ]

/-- **Fixed Green-coefficient logarithmic cap.**  The constant and logarithm
are uniform in the lattice displacement. -/
theorem massiveWalkKernel_le_four_mul_log_window {μ : ℝ} (hμ : 0 < μ)
    (z : Lattice) :
    massiveWalkKernel μ z ≤ 4 * (Real.log (1 + μ⁻¹) + 1) := by
  let a : ℝ := μ⁻¹
  let f : ℝ → ℝ := fun s =>
    Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) z
  have ha : 0 < a := by dsimp [a]; positivity
  have hint0 : IntegrableOn f (Set.Ioi 0) := by
    exact integrableOn_damped_productKernel hμ z
  have hinta : IntegrableOn f (Set.Ioi a) :=
    hint0.mono_set (Set.Ioi_subset_Ioi ha.le)
  have hsplit : (∫ s in (0 : ℝ)..a, f s) + ∫ s in Set.Ioi a, f s =
      ∫ s in Set.Ioi 0, f s :=
    intervalIntegral.integral_interval_add_Ioi hint0 hinta
  have hfc : Continuous f := by
    exact continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_damped_productKernel μ s z).continuousAt
  have hgc : ContinuousOn (fun s : ℝ => 4 / (1 + s)) (Set.uIcc (0 : ℝ) a) := by
    apply ContinuousOn.div continuousOn_const
      (continuousOn_const.add continuousOn_id)
    intro s hs
    rw [Set.uIcc_of_le ha.le] at hs
    have hs0 : 0 ≤ s := hs.1
    exact ne_of_gt (by linarith : 0 < 1 + s)
  have hinitial : (∫ s in (0 : ℝ)..a, f s) ≤ 4 * Real.log (1 + μ⁻¹) := by
    calc
      (∫ s in (0 : ℝ)..a, f s) ≤ ∫ s in (0 : ℝ)..a, 4 / (1 + s) := by
        apply intervalIntegral.integral_mono_on ha.le (hfc.intervalIntegrable _ _)
          hgc.intervalIntegrable
        intro s hs
        exact damped_product_le_four_div_one_add_of_le_inv hμ hs.1 z
      _ = 4 * Real.log (1 + μ⁻¹) := by
        simpa [a] using integral_initial_four_div_one_add hμ
  have hmajor : IntegrableOn (fun s : ℝ => 4 * μ * Real.exp (-(μ * s)))
      (Set.Ioi a) := by
    have h := (integrableOn_exp_mul_Ioi (a := -μ) (by linarith) a).const_mul (4 * μ)
    change Integrable (fun s : ℝ => 4 * μ * Real.exp (-(μ * s)))
      (volume.restrict (Set.Ioi a))
    convert h using 1
    simp only [neg_mul]
  have htail : (∫ s in Set.Ioi a, f s) ≤ 4 * Real.exp (-1) := by
    calc
      (∫ s in Set.Ioi a, f s) ≤
          ∫ s in Set.Ioi a, 4 * μ * Real.exp (-(μ * s)) := by
        apply integral_mono_ae hinta hmajor
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs0 : 0 ≤ s := ha.le.trans hs.le
        have hrecip : (1 + s)⁻¹ ≤ μ := by
          have hle : μ⁻¹ ≤ 1 + s := by
            have : a ≤ s := hs.le
            dsimp [a] at this
            linarith
          have hanti := inv_anti₀ (by positivity : 0 < (μ⁻¹ : ℝ)) hle
          simpa using hanti
        calc
          f s ≤ 4 * Real.exp (-(μ * s)) / (1 + s) :=
            damped_product_le_four_exp_div_one_add hs0 z
          _ = (4 * Real.exp (-(μ * s))) * (1 + s)⁻¹ := by
            rw [div_eq_mul_inv]
          _ ≤ (4 * Real.exp (-(μ * s))) * μ := by
            exact mul_le_mul_of_nonneg_left hrecip
              (by positivity : 0 ≤ 4 * Real.exp (-(μ * s)))
          _ = 4 * μ * Real.exp (-(μ * s)) := by ring
      _ = 4 * Real.exp (-1) := by
        simpa [a] using integral_tail_majorant hμ
  have hm : massiveWalkKernel μ z = (∫ s in (0 : ℝ)..a, f s) +
      ∫ s in Set.Ioi a, f s := by
    rw [massiveWalkKernel]
    exact hsplit.symm
  rw [hm]
  calc
    (∫ s in (0 : ℝ)..a, f s) + ∫ s in Set.Ioi a, f s ≤
        4 * Real.log (1 + μ⁻¹) + 4 * Real.exp (-1) :=
      add_le_add hinitial htail
    _ ≤ 4 * Real.log (1 + μ⁻¹) + 4 := by
      have he : Real.exp (-1) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        norm_num
      linarith
    _ = 4 * (Real.log (1 + μ⁻¹) + 1) := by ring

end

end SquareIce.Analysis.NonperiodicWalkEnergy
