import SquareIce.Analysis.Heat.BesselDerivativeRecurrence
import SquareIce.Analysis.Heat.MassiveGreenCoefficients

/-!
# Heat and resolvent equations for the actual massive walk kernel

This is the discrete heat-equation route. It does not use a complex Bessel
integral, a Jacobi--Anger expansion, or a substitute resolvent kernel.
-/

open scoped BigOperators Topology Real ENNReal
open Filter MeasureTheory Set

namespace SquareIce.MassiveHeat

noncomputable section

/-- The rate-four nearest-neighbour lattice Laplacian, with the same signs as
the continuous-time walk generator. -/
def walkLaplacian (f : ℤ × ℤ → ℝ) (z : ℤ × ℤ) : ℝ :=
  f (z.1 - 1, z.2) + f (z.1 + 1, z.2) +
    f (z.1, z.2 - 1) + f (z.1, z.2 + 1) - 4 * f z

/-- The product heat equation, directly from the actual one-dimensional
Skellam heat equation. -/
theorem hasDerivAt_productKernel_classicalWalkKernel (s : ℝ) (z : ℤ × ℤ) :
    HasDerivAt (fun t => productKernel (classicalWalkKernel t) z)
      (walkLaplacian (fun w => productKernel (classicalWalkKernel s) w) z) s := by
  have h₁ := hasDerivAt_classicalWalkKernel s z.1
  have h₂ := hasDerivAt_classicalWalkKernel s z.2
  have h := h₁.mul h₂
  change HasDerivAt (fun t => classicalWalkKernel t z.1 * classicalWalkKernel t z.2)
    (walkLaplacian (fun w => classicalWalkKernel s w.1 * classicalWalkKernel s w.2) z) s
  convert h using 1 <;> try rfl
  simp only [walkLaplacian]
  ring

/-- The two-dimensional walk starts at exactly the origin. -/
lemma productKernel_classicalWalkKernel_zero (z : ℤ × ℤ) :
    productKernel (classicalWalkKernel 0) z = if z = (0, 0) then 1 else 0 := by
  rcases z with ⟨k, l⟩
  by_cases hk : k = 0 <;> by_cases hl : l = 0 <;>
    simp [productKernel, classicalWalkKernel_zero, hk, hl]

/-- Integration commutes with the finite nearest-neighbour Laplacian. All
coefficient integrability hypotheses are explicit. -/
lemma integral_walkLaplacian_time {f : (ℤ × ℤ) → ℝ → ℝ}
    (hf : ∀ w, IntegrableOn (f w) (Ioi 0)) (z : ℤ × ℤ) :
    (∫ s in Ioi 0, walkLaplacian (fun w => f w s) z) =
      walkLaplacian (fun w => ∫ s in Ioi 0, f w s) z := by
  have h₁ := hf (z.1 - 1, z.2)
  have h₂ := hf (z.1 + 1, z.2)
  have h₃ := hf (z.1, z.2 - 1)
  have h₄ := hf (z.1, z.2 + 1)
  have h₀ := hf z
  simp only [walkLaplacian]
  have hadd₁ : (∫ s in Ioi 0, f (z.1 - 1, z.2) s + f (z.1 + 1, z.2) s) =
      (∫ s in Ioi 0, f (z.1 - 1, z.2) s) + ∫ s in Ioi 0, f (z.1 + 1, z.2) s :=
    integral_add h₁ h₂
  have hadd₂ : (∫ s in Ioi 0, (f (z.1 - 1, z.2) s + f (z.1 + 1, z.2) s) +
      f (z.1, z.2 - 1) s) =
      (∫ s in Ioi 0, f (z.1 - 1, z.2) s + f (z.1 + 1, z.2) s) +
        ∫ s in Ioi 0, f (z.1, z.2 - 1) s :=
    integral_add (h₁.add h₂) h₃
  have hadd₃ : (∫ s in Ioi 0, (f (z.1 - 1, z.2) s + f (z.1 + 1, z.2) s +
      f (z.1, z.2 - 1) s) + f (z.1, z.2 + 1) s) =
      (∫ s in Ioi 0, f (z.1 - 1, z.2) s + f (z.1 + 1, z.2) s +
        f (z.1, z.2 - 1) s) + ∫ s in Ioi 0, f (z.1, z.2 + 1) s :=
    integral_add ((h₁.add h₂).add h₃) h₄
  have hsub : (∫ s in Ioi 0, (f (z.1 - 1, z.2) s + f (z.1 + 1, z.2) s +
      f (z.1, z.2 - 1) s + f (z.1, z.2 + 1) s) - 4 * f z s) =
      (∫ s in Ioi 0, f (z.1 - 1, z.2) s + f (z.1 + 1, z.2) s +
        f (z.1, z.2 - 1) s + f (z.1, z.2 + 1) s) - ∫ s in Ioi 0, 4 * f z s :=
    integral_sub (((h₁.add h₂).add h₃).add h₄) (h₀.const_mul 4)
  rw [hsub, hadd₃, hadd₂, hadd₁, integral_const_mul]

lemma integrableOn_damped_walkLaplacian {μ : ℝ} (hμ : 0 < μ) (z : ℤ × ℤ) :
    IntegrableOn (fun s => Real.exp (-(μ * s)) *
      walkLaplacian (fun w => productKernel (classicalWalkKernel s) w) z) (Ioi 0) := by
  have h₁ := integrableOn_damped_productKernel hμ (z.1 - 1, z.2)
  have h₂ := integrableOn_damped_productKernel hμ (z.1 + 1, z.2)
  have h₃ := integrableOn_damped_productKernel hμ (z.1, z.2 - 1)
  have h₄ := integrableOn_damped_productKernel hμ (z.1, z.2 + 1)
  have h₀ := integrableOn_damped_productKernel hμ z
  apply ((((h₁.add h₂).add h₃).add h₄).sub (h₀.const_mul 4)).congr
  filter_upwards with s
  simp only [walkLaplacian, Pi.add_apply, Pi.sub_apply]
  ring

end
end SquareIce.MassiveHeat


namespace SquareIce.MassiveHeat

open Filter MeasureTheory Set

noncomputable section

lemma hasDerivAt_exp_neg_mul (μ s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-(μ * t)))
      (-μ * Real.exp (-(μ * s))) s := by
  convert ((hasDerivAt_id s).const_mul (-μ)).exp using 1 <;>
    simp only [id_eq, mul_one] <;> ring

/-- Ordinary derivative of one damped two-dimensional walk coefficient. -/
lemma hasDerivAt_damped_productKernel (μ : ℝ) (s : ℝ) (z : ℤ × ℤ) :
    HasDerivAt (fun t => Real.exp (-(μ * t)) * productKernel (classicalWalkKernel t) z)
      (-μ * (Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) z) +
        Real.exp (-(μ * s)) *
          walkLaplacian (fun w => productKernel (classicalWalkKernel s) w) z) s := by
  have h := (hasDerivAt_exp_neg_mul μ s).mul
    (hasDerivAt_productKernel_classicalWalkKernel s z)
  convert h using 1 <;> try rfl
  ring

lemma tendsto_damped_productKernel_atTop {μ : ℝ} (hμ : 0 < μ) (z : ℤ × ℤ) :
    Tendsto (fun s => Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) z)
      atTop (𝓝 0) := by
  have hexp : Tendsto (fun s : ℝ => Real.exp (-(μ * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hμ))
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact mul_nonneg (Real.exp_nonneg _) (productKernel_classicalWalkKernel_nonneg hs z)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    calc
      Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) z ≤
          Real.exp (-(μ * s)) * 1 :=
        mul_le_mul_of_nonneg_left (productKernel_classicalWalkKernel_le_one hs z)
          (Real.exp_nonneg _)
      _ = Real.exp (-(μ * s)) := mul_one _
  · exact hexp

/-- The improper FTC computation for the actual damped walk coefficient. -/
lemma integral_damped_productKernel_deriv {μ : ℝ} (hμ : 0 < μ) (z : ℤ × ℤ) :
    (∫ s in Ioi 0,
      -μ * (Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) z) +
        Real.exp (-(μ * s)) *
          walkLaplacian (fun w => productKernel (classicalWalkKernel s) w) z) =
      -(if z = (0, 0) then 1 else 0) := by
  have hint := ((integrableOn_damped_productKernel hμ z).const_mul (-μ)).add
    (integrableOn_damped_walkLaplacian hμ z)
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt
      (fun t => Real.exp (-(μ * t)) * productKernel (classicalWalkKernel t) z)
      (-μ * (Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) z) +
        Real.exp (-(μ * s)) *
          walkLaplacian (fun w => productKernel (classicalWalkKernel s) w) z) s :=
    fun s _ => hasDerivAt_damped_productKernel μ s z
  have hcont : ContinuousWithinAt
      (fun t => Real.exp (-(μ * t)) * productKernel (classicalWalkKernel t) z)
      (Ici 0) 0 :=
    (hasDerivAt_damped_productKernel μ 0 z).continuousAt.continuousWithinAt
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint
    (tendsto_damped_productKernel_atTop hμ z)
  simpa [productKernel_classicalWalkKernel_zero] using h

lemma integral_damped_walkLaplacian {μ : ℝ} (hμ : 0 < μ) (z : ℤ × ℤ) :
    (∫ s in Ioi 0, Real.exp (-(μ * s)) *
      walkLaplacian (fun w => productKernel (classicalWalkKernel s) w) z) =
      walkLaplacian (massiveWalkKernel μ) z := by
  calc
    (∫ s in Ioi 0, Real.exp (-(μ * s)) *
        walkLaplacian (fun w => productKernel (classicalWalkKernel s) w) z) =
      ∫ s in Ioi 0, walkLaplacian
        (fun w => Real.exp (-(μ * s)) * productKernel (classicalWalkKernel s) w) z := by
          apply integral_congr_ae
          filter_upwards with s
          simp only [walkLaplacian]
          ring
    _ = walkLaplacian (fun w => ∫ s in Ioi 0, Real.exp (-(μ * s)) *
        productKernel (classicalWalkKernel s) w) z :=
      integral_walkLaplacian_time (fun w => integrableOn_damped_productKernel hμ w) z
    _ = walkLaplacian (massiveWalkKernel μ) z := rfl

/-- The pointwise massive resolvent equation for the existing
`massiveWalkKernel`, proved by the heat equation rather than by a Fourier or
complex-Bessel identity. -/
theorem massiveWalkKernel_resolventEquation {μ : ℝ} (hμ : 0 < μ) (z : ℤ × ℤ) :
    μ * massiveWalkKernel μ z = walkLaplacian (massiveWalkKernel μ) z +
      (if z = (0, 0) then 1 else 0) := by
  have h := integral_damped_productKernel_deriv hμ z
  have hL := integral_damped_walkLaplacian hμ z
  rw [integral_add ((integrableOn_damped_productKernel hμ z).const_mul (-μ))
    (integrableOn_damped_walkLaplacian hμ z), integral_const_mul, hL] at h
  change -μ * massiveWalkKernel μ z + walkLaplacian (massiveWalkKernel μ) z = _ at h
  linarith

end
end SquareIce.MassiveHeat
