import SquareIce.Analysis.Multipliers.MassiveB1A2Transference

/-!
# A second-order Plancherel estimate for periodic Fourier kernels

The regular part of the singular Mikhlin argument only needs second-order
bounds if Plancherel is used on the genuinely mixed coefficients. This file
proves the coefficient identities and a Parseval interface for `periodicKernel2`.
No weak-type statement is made here.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal
open Filter MeasureTheory Set Complex AddCircle

namespace SquareIce.MassiveMultiplier

/-- Use the same normalized Haar measure as `MassiveMultiplierL2`. -/
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

noncomputable section

open DiscreteMikhlin

/-- One outer derivative transfers to the two-dimensional period kernel. -/
theorem periodicKernel2_eq_first_outer_secondOrder
    {m m₁ : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m))
    (hm₁ : Continuous (Function.uncurry m₁))
    (hp : ∀ y, Function.Periodic (fun x => m x y) 1)
    (_hp₁ : ∀ y, Function.Periodic (fun x => m₁ x y) 1)
    (hder : ∀ x y, HasDerivAt (fun x => m x y) (m₁ x y) x)
    (n : TwoIndex) (hn : n 0 ≠ 0) :
    periodicKernel2 m n = periodicKernel2 m₁ n /
      (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) := by
  rw [periodicKernel2_eq_swapped hm n, periodicKernel2_eq_swapped hm₁ n]
  rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro y _
  change periodicPhase (n 1) y * periodicKernel (fun x => m x y) (n 0) = _
  rw [fourierCoeffOn_eq_derivative (hp y) (fun x => hder x y)
    (continuous_left hm₁ y) hn]
  ring

/-- One inner derivative transfers to the two-dimensional period kernel. -/
theorem periodicKernel2_eq_first_inner_secondOrder
    {m m₁ : ℝ → ℝ → ℂ}
    (hp : ∀ x, Function.Periodic (m x) 1)
    (hder : ∀ x y, HasDerivAt (m x) (m₁ x y) y)
    (hm₁cont : ∀ x, Continuous (m₁ x)) (n : TwoIndex) (hn : n 1 ≠ 0) :
    periodicKernel2 m n = periodicKernel2 m₁ n /
      (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) := by
  unfold periodicKernel2
  rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x _
  change periodicPhase (n 0) x * periodicKernel (m x) (n 1) = _
  rw [fourierCoeffOn_eq_derivative (hp x) (hder x) (hm₁cont x) hn]
  ring

/-- Two inner derivatives transfer to the two-dimensional period kernel. -/
theorem periodicKernel2_eq_second_inner_secondOrder
    {m m₁ m₂ : ℝ → ℝ → ℂ}
    (hp : ∀ x, Function.Periodic (m x) 1)
    (hp₁ : ∀ x, Function.Periodic (m₁ x) 1)
    (hder : ∀ x y, HasDerivAt (m x) (m₁ x y) y)
    (hder₁ : ∀ x y, HasDerivAt (m₁ x) (m₂ x y) y)
    (hm₂cont : ∀ x, Continuous (m₂ x)) (n : TwoIndex) (hn : n 1 ≠ 0) :
    periodicKernel2 m n = periodicKernel2 m₂ n /
      (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ)) ^ 2 := by
  unfold periodicKernel2
  rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x _
  change periodicPhase (n 0) x * periodicKernel (m x) (n 1) = _
  rw [fourierCoeffOn_eq_second_derivative (hp x) (hp₁ x)
    (hder x) (hder₁ x) (hm₂cont x) hn]
  simp only [periodicKernel]
  ring

/-- Two outer derivatives transfer to the two-dimensional period kernel. -/
theorem periodicKernel2_eq_second_outer_secondOrder
    {m m₁ m₂ : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m))
    (hm₁ : Continuous (Function.uncurry m₁))
    (hm₂ : Continuous (Function.uncurry m₂))
    (hp : ∀ y, Function.Periodic (fun x => m x y) 1)
    (hp₁ : ∀ y, Function.Periodic (fun x => m₁ x y) 1)
    (hp₂ : ∀ y, Function.Periodic (fun x => m₂ x y) 1)
    (hder : ∀ x y, HasDerivAt (fun x => m x y) (m₁ x y) x)
    (hder₁ : ∀ x y, HasDerivAt (fun x => m₁ x y) (m₂ x y) x)
    (n : TwoIndex) (hn : n 0 ≠ 0) :
    periodicKernel2 m n = periodicKernel2 m₂ n /
      (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) ^ 2 := by
  rw [periodicKernel2_eq_first_outer_secondOrder hm hm₁ hp hp₁ hder n hn]
  rw [periodicKernel2_eq_first_outer_secondOrder hm₁ hm₂ hp₁ hp₂ hder₁ n hn]
  ring

/-- A mixed first derivative in each coordinate transfers to the period kernel. -/
theorem periodicKernel2_eq_first_mixed_secondOrder
    {m mx mxy : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m))
    (hmx : Continuous (Function.uncurry mx))
    (hpx : ∀ y, Function.Periodic (fun x => m x y) 1)
    (hpx1 : ∀ y, Function.Periodic (fun x => mx x y) 1)
    (hdx : ∀ x y, HasDerivAt (fun x => m x y) (mx x y) x)
    (hpy1 : ∀ x, Function.Periodic (mx x) 1)
    (hdy : ∀ x y, HasDerivAt (mx x) (mxy x y) y)
    (hmycont : ∀ x, Continuous (mxy x))
    (n : TwoIndex) (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0) :
    periodicKernel2 m n = periodicKernel2 mxy n /
      ((2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ)) *
        (2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ))) := by
  rw [periodicKernel2_eq_first_outer_secondOrder hm hmx hpx hpx1 hdx n hn0]
  rw [periodicKernel2_eq_first_inner_secondOrder hpy1 hdy hmycont n hn1]
  ring

/-- The representative of a torus point lies in the standard period cell. -/
lemma representative_mem_secondOrder (z : TwoTorus) (i : Fin 2) :
    representative z i ∈ Set.Ioc (0 : ℝ) 1 := by
  have h := (AddCircle.equivIoc 1 0 (z i)).property
  simpa only [zero_add, representative] using h

/-- Lift a separately measurable periodic symbol using the standard representatives. -/
def secondOrderTorusLift (m : ℝ → ℝ → ℂ) (z : TwoTorus) : ℂ :=
  m (representative z 0) (representative z 1)

lemma measurable_secondOrderTorusLift {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) : Measurable (secondOrderTorusLift m) := by
  exact hm.measurable.comp ((measurable_representative 0).prodMk
    (measurable_representative 1))

lemma periodicKernel2_eq_mFourierCoeff_secondOrderTorusLift
    {m : ℝ → ℝ → ℂ} (hm : Continuous (Function.uncurry m)) (n : TwoIndex) :
    periodicKernel2 m n = UnitAddTorus.mFourierCoeff (secondOrderTorusLift m) n := by
  exact periodicKernel2_eq_mFourierCoeff_lift hm n

/-- A period-rectangle bound also bounds the representative lift. -/
lemma norm_secondOrderTorusLift_le {m : ℝ → ℝ → ℂ} {C : ℝ}
    (hC : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ C)
    (z : TwoTorus) : ‖secondOrderTorusLift m z‖ ≤ C := by
  apply hC
  · simpa only [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      representative_mem_secondOrder z 0
  · simpa only [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      representative_mem_secondOrder z 1

/-- **Parseval for `periodicKernel2`, with a quantitative rectangle bound. -/
theorem summable_sq_periodicKernel2_and_tsum_le {m : ℝ → ℝ → ℂ}
    (hm : Continuous (Function.uncurry m)) {C : ℝ}
    (hC : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ C) :
    Summable (fun n : TwoIndex => ‖periodicKernel2 m n‖ ^ 2) ∧
      (∑' n : TwoIndex, ‖periodicKernel2 m n‖ ^ 2) ≤ C ^ 2 := by
  let F := secondOrderTorusLift m
  have hFbound : ∀ z, ‖F z‖ ≤ C := norm_secondOrderTorusLift_le hC
  have hFtop : MemLp F ∞ (volume : Measure TwoTorus) :=
    memLp_top_of_bound (measurable_secondOrderTorusLift hm).aestronglyMeasurable C
      (Filter.Eventually.of_forall hFbound)
  have hF2 : MemLp F 2 (volume : Measure TwoTorus) :=
    hFtop.mono_exponent (by norm_num)
  let V : TwoL2 := hF2.toLp F
  have hcoeff (n : TwoIndex) : periodicKernel2 m n =
      UnitAddTorus.mFourierCoeff (fun z => V z) n := by
    rw [periodicKernel2_eq_mFourierCoeff_secondOrderTorusLift hm]
    unfold UnitAddTorus.mFourierCoeff
    apply integral_congr_ae
    filter_upwards [hF2.coeFn_toLp] with z hz
    exact congrArg (fun w => UnitAddTorus.mFourier (-n) z • w) hz.symm
  have hp := UnitAddTorus.hasSum_sq_mFourierCoeff V
  have hcoefnorm : (fun n : TwoIndex => ‖periodicKernel2 m n‖ ^ 2) =
      (fun n => ‖UnitAddTorus.mFourierCoeff (fun z => V z) n‖ ^ 2) := by
    funext n
    rw [hcoeff]
  rw [hcoefnorm]
  constructor
  · exact hp.summable
  · rw [hp.tsum_eq]
    have hfi : Integrable (fun z : TwoTorus => ‖V z‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable V)).1 (Lp.memLp V)
    calc
      (∫ z, ‖V z‖ ^ 2) ≤ ∫ _z : TwoTorus, C ^ 2 := by
        apply integral_mono_ae hfi (integrable_const _)
        filter_upwards [hF2.coeFn_toLp] with z hz
        change ‖(hF2.toLp F : TwoTorus → ℂ) z‖ ^ 2 ≤ C ^ 2
        rw [hz]
        exact pow_le_pow_left₀ (norm_nonneg _) (hFbound z) 2
      _ = C ^ 2 := by simp

end
end SquareIce.MassiveMultiplier
