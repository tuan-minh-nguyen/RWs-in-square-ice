import Mathlib.MeasureTheory.Integral.Bochner.Set
import SquareIce.Analysis.CellShortInterval

/-!
# Expected energy across a protected change of cutoff

On the protected event the streams differ by a constant. The linear term
in the corresponding shear is centred. The quadratic term uses the flux
block, and Cauchy--Schwarz controls the contribution of the complement.
-/

open MeasureTheory
open scoped Matrix ENNReal

namespace SquareIce.FiniteCell.ShortInterval

open Perturbation

private theorem integral_restrict_le_l2_mul_sqrt_measure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 2 μ) {G : Set Ω} (hG : MeasurableSet G) :
    (∫ ω in G, f ω ∂μ) ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (μ.real G) := by
  let g : Ω → ℝ := G.indicator (fun _ => 1)
  have hg : MemLp g 2 μ := (memLp_const (1 : ℝ)).indicator hG
  have hpos : 0 ≤ᵐ[μ] g := ae_of_all _ fun ω => by
    by_cases hω : ω ∈ G <;> simp [g, hω]
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (f := fun ω => ‖f ω‖) (g := g) (ae_of_all _ fun ω => norm_nonneg (f ω)) hpos
    (by simpa only [ENNReal.ofReal_ofNat] using hf.norm)
    (by simpa only [ENNReal.ofReal_ofNat] using hg)
  have hprod : (fun ω => ‖f ω‖ * g ω) = G.indicator (fun ω => ‖f ω‖) := by
    funext ω
    by_cases hω : ω ∈ G <;> simp [g, hω]
  have hgpow : (fun ω => g ω ^ (2 : ℝ)) = g := by
    funext ω
    by_cases hω : ω ∈ G <;> simp [g, hω]
  have hgi : (∫ ω, g ω ∂μ) = μ.real G := integral_indicator_one hG
  rw [hprod, integral_indicator hG, hgpow, hgi, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow] at hcs
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hcs
  change (∫ ω in G, ‖f ω‖ ∂μ) ≤ _ at hcs
  exact (setIntegral_mono_ae (hf.integrable (by norm_num)).restrict
    (hf.norm.integrable (by norm_num)).restrict (ae_of_all _ fun ω => le_abs_self (f ω))).trans hcs

/-- The expected energy increment at the old normalization. The first term
is the quadratic contribution on the protected event, and the second term
uses the second moment of the full energy increment. -/
theorem integral_normalized_cutoff_quadratic_change_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (A A' : Ω → Mat) (c : Ω → ℝ) {G : Set Ω} (hG : MeasurableSet G)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (p q : Plane) :
    let x := datumCoord (normalizedDatum s p q)
    let L := fun ω => c ω * (star x ⬝ᵥ
      ((shearGeneratorᴴ * A ω + A ω * shearGenerator) *ᵥ x))
    let Δ := fun ω => star x ⬝ᵥ (A' ω *ᵥ x) - star x ⬝ᵥ (A ω *ᵥ x)
    (∀ ω ∈ G, A' ω = (shearMatrix (c ω))ᴴ * A ω * shearMatrix (c ω)) →
    (∀ ω ∈ G, ∀ v : Plane, star (fluxCoord v) ⬝ᵥ (A ω *ᵥ fluxCoord v) ≤
      ν⁻¹ * planeNormSq v) →
    Integrable L (μ.restrict G) → (∫ ω in G, L ω ∂μ) = 0 →
    MemLp c 2 μ → MemLp Δ 2 μ →
    (∫ ω, Δ ω ∂μ) ≤ (4 * ν⁻¹ / s) * planeNormSq p * (∫ ω, c ω ^ 2 ∂μ) +
      Real.sqrt (∫ ω, Δ ω ^ 2 ∂μ) * Real.sqrt (μ.real Gᶜ) := by
  intro x L Δ hA hqq hLi hL hc hΔ
  let K := (4 * ν⁻¹ / s) * planeNormSq p
  have hK : 0 ≤ K := mul_nonneg (by positivity) (planeNormSq_nonneg p)
  have hc2 := hc.integrable_sq
  have hΔi := hΔ.integrable (by norm_num)
  have hgood : (∫ ω in G, Δ ω ∂μ) ≤ K * (∫ ω, c ω ^ 2 ∂μ) := by
    calc
      _ ≤ ∫ ω in G, (L ω + K * c ω ^ 2) ∂μ := by
        apply setIntegral_mono_on hΔi.restrict (hLi.add (hc2.const_mul K).restrict) hG
        intro ω hω
        change star x ⬝ᵥ (A' ω *ᵥ x) - star x ⬝ᵥ (A ω *ᵥ x) ≤ L ω + K * c ω ^ 2
        rw [hA ω hω, gauged_dotProduct_expand, add_assoc, add_sub_cancel_left]
        have hQ := secondOrder_normalized_le hs (A ω) p q (hqq ω hω)
        have hmul := mul_le_mul_of_nonneg_left hQ (sq_nonneg (c ω))
        change c ω ^ 2 * (star x ⬝ᵥ ((shearGeneratorᴴ * A ω * shearGenerator) *ᵥ x)) ≤
          c ω ^ 2 * K at hmul
        exact add_le_add (le_refl (L ω)) (hmul.trans_eq (mul_comm _ _))
      _ = K * (∫ ω in G, c ω ^ 2 ∂μ) := by
        rw [integral_add hLi (hc2.const_mul K).restrict, hL, zero_add, integral_const_mul]
      _ ≤ K * (∫ ω, c ω ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hc2
          (ae_of_all _ fun ω => sq_nonneg (c ω))) hK
  rw [← integral_add_compl hG hΔi]
  exact add_le_add hgood (integral_restrict_le_l2_mul_sqrt_measure hΔ hG.compl)

end SquareIce.FiniteCell.ShortInterval
