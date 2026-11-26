import SquareIce.Probability.RaySpinkaEquation47TailM5
import SquareIce.Probability.RaySpinkaEquation47MGFSumM5

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set Real

namespace SquareIce.RaySpinka.Equation47M5

noncomputable section

/-- Conditional odd-threshold estimates for a nonnegative integer loss give the
fixed-tilt conditional MGF package used by the adapted Chernoff theorem. -/
theorem hasCondMGFBound_of_nat_odd_threshold
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {N : Ω → ℕ}
    (hN : Measurable[mΩ] (fun ω => (N ω : ℝ))) {C c lam : ℝ}
    (hC : 1 ≤ C) (hc : 0 < c) (hlam : 0 < lam) (hlc : lam < c / 4)
    (hodd : ∀ᵐ ω ∂(μ.trim hm), ∀ t : ℕ,
      (condExpKernel (mΩ := mΩ) μ m ω).real {ω' | 2 * t + 1 ≤ N ω'} ≤
        C * Real.exp (-c * t)) :
    HasCondMGFBound m hm (fun ω => (N ω : ℝ)) lam
      (1 + (2 * C * Real.exp c) * lam / (c / 4 - lam)) μ := by
  let B : ℝ := 1 + (2 * C * Real.exp c) * lam / (c / 4 - lam)
  have hlamc : lam < c / 4 := by linarith
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hpoint : ∀ᵐ ω ∂(μ.trim hm),
      Integrable (fun x => Real.exp (lam * (N x : ℝ)))
          (condExpKernel (mΩ := mΩ) μ m ω) ∧
        mgf (fun x => (N x : ℝ)) (condExpKernel (mΩ := mΩ) μ m ω) lam ≤ B := by
    filter_upwards [hodd] with ω hω
    exact integrable_exp_mul_and_mgf_le_of_nat_odd_threshold
      (μ := condExpKernel (mΩ := mΩ) μ m ω) hN hC hc hlam hlamc hω
  have hmeas : Measurable[mΩ] (fun x => Real.exp (lam * (N x : ℝ))) :=
    Real.measurable_exp.comp (hN.const_mul lam)
  have hIntComp : Integrable (fun x => Real.exp (lam * (N x : ℝ)))
      ((condExpKernel (mΩ := mΩ) μ m) ∘ₘ (μ.trim hm)) := by
    rw [Measure.integrable_comp_iff (κ := condExpKernel (mΩ := mΩ) μ m)
      (μ := μ.trim hm) hmeas.aestronglyMeasurable]
    refine ⟨hpoint.mono fun ω hω => hω.1, ?_⟩
    have hkernel : StronglyMeasurable[m]
        (fun ω => ∫ x, ‖Real.exp (lam * (N x : ℝ))‖
          ∂(@condExpKernel Ω mΩ _ μ _ m ω)) :=
      @MeasureTheory.StronglyMeasurable.integral_kernel
        Ω Ω m mΩ (@condExpKernel Ω mΩ _ μ _ m) ℝ _ _
        (fun x => ‖Real.exp (lam * (N x : ℝ))‖)
        (show StronglyMeasurable[mΩ] (fun x => ‖Real.exp (lam * (N x : ℝ))‖) from
          hmeas.stronglyMeasurable.norm)
    refine Integrable.mono' (integrable_const B) hkernel.aestronglyMeasurable ?_
    filter_upwards [hpoint] with ω hω
    calc
      ‖∫ x, ‖Real.exp (lam * (N x : ℝ))‖
          ∂(condExpKernel (mΩ := mΩ) μ m ω)‖ =
          ∫ x, Real.exp (lam * (N x : ℝ)) ∂(condExpKernel (mΩ := mΩ) μ m ω) := by
        simp only [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.norm_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)
      _ = mgf (fun x => (N x : ℝ)) (condExpKernel (mΩ := mΩ) μ m ω) lam := rfl
      _ ≤ B := hω.2
  refine {
    measurable_X := hN
    nonneg_B := hB
    integrable_exp_mul := ?_
    mgf_le := hpoint.mono fun ω hω => hω.2 }
  simpa only [condExpKernel_comp_trim (μ := μ) (mΩ := mΩ) hm] using hIntComp

end

end SquareIce.RaySpinka.Equation47M5
