import SquareIce.InfiniteVolume.PhaseMassiveStreamResponse

/-!
# Convergence at fixed positive mass

We compare the massive correctors using the coercive energy estimate of
Section 4.1, and then take the limit in the response.
-/

open Filter MeasureTheory RCLike
open scoped Topology ENNReal InnerProduct ComplexConjugate

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent

variable (D : StationaryModel)

/-- A bounded almost sure limit of coefficients gives strong convergence
of the corresponding multiplication operators on the augmented law. -/
theorem tendsto_phaseMul_of_bounded {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (a : ι → Lp ℂ ∞ (law D)) (a₀ : Lp ℂ ∞ (law D))
    (f : ι → Ω → ℂ) (f₀ : Ω → ℂ)
    (hrep : ∀ i, a i =ᵐ[law D] f i) (hrep₀ : a₀ =ᵐ[law D] f₀)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, ∀ᵐ x ∂law D, ‖f i x - f₀ x‖ ≤ C)
    (hlim : ∀ᵐ x ∂law D, Tendsto (fun i => f i x) l (𝓝 (f₀ x))) (u : phaseH D) :
    Tendsto (fun i => phaseMul D (a i) u) l (𝓝 (phaseMul D a₀ u)) := by
  let v := fun i => phaseMul D (a i) u - phaseMul D a₀ u
  let g := fun i x => ‖(f i x - f₀ x) * u x‖ ^ 2
  have hv (i : ι) : v i =ᵐ[law D] fun x => (f i x - f₀ x) * u x := by
    filter_upwards [Lp.coeFn_sub (phaseMul D (a i) u) (phaseMul D a₀ u),
      coeFn_phaseMul D (a i) u, coeFn_phaseMul D a₀ u, hrep i, hrep₀] with x h₁ h₂ h₃ h₄ h₅
    simp only [v, h₁, Pi.sub_apply, h₂, h₃, h₄, h₅, sub_mul]
  have hg (i : ι) : AEStronglyMeasurable (g i) (law D) :=
    ((Lp.aestronglyMeasurable (v i)).norm.pow 2).congr ((hv i).mono fun _ h =>
      congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
  have hgi (i : ι) : ∀ᵐ x ∂law D, ‖g i x‖ ≤ C ^ 2 * ‖u x‖ ^ 2 := by
    filter_upwards [hbound i] with x hx
    simp only [g, Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hC).mpr hx) (sq_nonneg _)
  have hgi₀ : Integrable (fun x => C ^ 2 * ‖u x‖ ^ 2) (law D) :=
    ((Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _
  have hglim : ∀ᵐ x ∂law D, Tendsto (fun i => g i x) l (𝓝 ((0 : Ω → ℝ) x)) := by
    filter_upwards [hlim] with x hx
    simpa only [g, Pi.zero_apply, sub_self, zero_mul, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (((hx.sub (tendsto_const_nhds (x := f₀ x))).mul
        (tendsto_const_nhds (x := u x))).norm.pow 2)
  have hgint := tendsto_integral_filter_of_dominated_convergence
    (fun x => C ^ 2 * ‖u x‖ ^ 2) (Eventually.of_forall hg) (Eventually.of_forall hgi) hgi₀ hglim
  have hnorm (i : ι) : ‖v i‖ ^ 2 = ∫ x, g i x ∂law D := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ((hv i).mono fun x hx => ?_)
    change re (inner ℂ (v i x) (v i x)) = g i x
    rw [inner_self_eq_norm_sq, hx]
  have hvlim : Tendsto (fun i => ‖v i‖ ^ 2) l (𝓝 0) := by
    simpa only [hnorm, Pi.zero_apply, integral_zero] using hgint
  have hs : Tendsto (fun i => Real.sqrt (‖v i‖ ^ 2)) l (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hvlim
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, v] using hs

/-- Strong convergence of the stream operators and of the data implies
convergence of the correctors at every fixed positive mass. -/
theorem tendsto_phaseMassiveStreamCorrector {ι : Type*} {l : Filter ι}
    (B : ι → phaseH D →L[ℂ] phaseH D) (hB : ∀ i, (B i)† = -B i)
    (B₀ : phaseH D →L[ℂ] phaseH D) (hB₀ : B₀† = -B₀)
    {m : ℝ} (hm : 0 < m) (F : ι → phaseH D) (F₀ : phaseH D)
    (hBlim : ∀ u, Tendsto (fun i => B i u) l (𝓝 (B₀ u)))
    (hFlim : Tendsto F l (𝓝 F₀)) :
    Tendsto (fun i => phaseMassiveStreamCorrector D (B i) (hB i) hm (F i)) l
      (𝓝 (phaseMassiveStreamCorrector D B₀ hB₀ hm F₀)) := by
  let u := phaseMassiveStreamCorrector D B₀ hB₀ hm F₀
  let w := fun i => phaseMassiveStreamCorrector D (B i) (hB i) hm (F i) - u
  let r := fun i => F₀ - F i + (B₀ - B i) u
  have hr : Tendsto r l (𝓝 0) := by
    simpa only [r, sub_apply, sub_self, add_zero] using
      ((tendsto_const_nhds (x := F₀)).sub hFlim).add
        ((tendsto_const_nhds (x := B₀ u)).sub (hBlim u))
  have hnorm (i : ι) : ‖w i‖ ^ 2 ≤ (m⁻¹ * ‖r i‖) ^ 2 := by
    have h := phaseMassiveStreamCorrector_sub_energy_le D B₀ (B i) hB₀ (hB i) hm F₀ (F i)
    change m * ‖w i‖ ^ 2 + ‖phaseFaceMap D (w i)‖ ^ 2 ≤ m⁻¹ * ‖r i‖ ^ 2 at h
    have hle := (le_add_of_nonneg_right (sq_nonneg ‖phaseFaceMap D (w i)‖)).trans h
    calc
      _ = m⁻¹ * (m * ‖w i‖ ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
      _ ≤ m⁻¹ * (m⁻¹ * ‖r i‖ ^ 2) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hm.le)
      _ = _ := by ring
  have hr' : Tendsto (fun i => (m⁻¹ * ‖r i‖) ^ 2) l (𝓝 0) := by
    simpa only [norm_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hr.norm.const_mul m⁻¹).pow 2
  have hw := squeeze_zero (fun i => sq_nonneg ‖w i‖) hnorm hr'
  have hs : Tendsto (fun i => Real.sqrt (‖w i‖ ^ 2)) l (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hw
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, w, u] using hs

theorem tendsto_phaseMassiveStreamResponse {ι : Type*} {l : Filter ι}
    (B : ι → phaseH D →L[ℂ] phaseH D) (hB : ∀ i, (B i)† = -B i)
    (B₀ : phaseH D →L[ℂ] phaseH D) (hB₀ : B₀† = -B₀)
    {m : ℝ} (hm : 0 < m) (F : ι → phaseH D) (F₀ : phaseH D)
    (hBlim : ∀ u, Tendsto (fun i => B i u) l (𝓝 (B₀ u)))
    (hFlim : Tendsto F l (𝓝 F₀)) :
    Tendsto (fun i => phaseMassiveStreamResponse D (B i) (hB i) hm (F i)) l
      (𝓝 (phaseMassiveStreamResponse D B₀ hB₀ hm F₀)) := by
  let Φ := fun u : phaseH D => m * ‖u‖ ^ 2 + ‖phaseFaceMap D u‖ ^ 2
  have hΦ : Continuous Φ := by dsimp only [Φ]; fun_prop
  exact (hΦ.tendsto _).comp
    (tendsto_phaseMassiveStreamCorrector D B hB B₀ hB₀ hm F F₀ hBlim hFlim)

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
