import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Basic
import SquareIce.Components.Radius.Transverse
import SquareIce.Components.Moments.BandMoments

/-!
# Deterministic wide-cutoff comparison

Exact algebraic steps in `celwide`; probabilistic, circuit and spectral inputs
remain explicit. This is not a proof of `celwide` or `thm:main`.
-/

open scoped BigOperators InnerProductSpace
open Finset

namespace SquareIce
namespace WideInterval

theorem expect_eq_zero_of_odd [Fintype Ω] (e : Ω ≃ Ω) (f : Ω → ℝ)
    (hf : ∀ ω, f (e ω) = -f ω) : (𝔼 ω, f ω) = 0 := by
  have h := Fintype.expect_equiv e f (fun ω ↦ -f ω) (fun ω ↦ by
    rw [hf ω]
    ring)
  rw [Finset.expect_neg_distrib] at h
  linarith

section HodgeSymbols

noncomputable def laplacianSymbol (z₁ z₂ : ℂ) : ℂ :=
  (2 - z₁ - z₁⁻¹) + (2 - z₂ - z₂⁻¹)

noncomputable def gradientSymbolC (z₁ z₂ : ℂ) : ℂ × ℂ :=
  (z₁ - 1, z₂ - 1)

noncomputable def curlSymbolC (z₁ z₂ : ℂ) : ℂ × ℂ :=
  (1 - z₂⁻¹, z₁⁻¹ - 1)

noncomputable def gradientAdjSymbol (z₁ z₂ : ℂ) (F : ℂ × ℂ) : ℂ :=
  (z₁⁻¹ - 1) * F.1 + (z₂⁻¹ - 1) * F.2

noncomputable def curlAdjSymbol (z₁ z₂ : ℂ) (F : ℂ × ℂ) : ℂ :=
  -(z₂ - 1) * F.1 + (z₁ - 1) * F.2

theorem gradientAdj_curl (z₁ z₂ : ℂ) :
    gradientAdjSymbol z₁ z₂ (curlSymbolC z₁ z₂) = 0 := by
  unfold gradientAdjSymbol curlSymbolC
  ring

theorem gradientAdj_gradient (z₁ z₂ : ℂ) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    gradientAdjSymbol z₁ z₂ (gradientSymbolC z₁ z₂) = laplacianSymbol z₁ z₂ := by
  unfold gradientAdjSymbol gradientSymbolC laplacianSymbol
  field_simp
  ring

theorem curlAdj_curl (z₁ z₂ : ℂ) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    curlAdjSymbol z₁ z₂ (curlSymbolC z₁ z₂) = laplacianSymbol z₁ z₂ := by
  unfold curlAdjSymbol curlSymbolC laplacianSymbol
  field_simp
  ring

theorem hodge_decomposition_fst (z₁ z₂ : ℂ) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (F : ℂ × ℂ) :
    (z₁ - 1) * gradientAdjSymbol z₁ z₂ F +
        (1 - z₂⁻¹) * curlAdjSymbol z₁ z₂ F = laplacianSymbol z₁ z₂ * F.1 := by
  unfold gradientAdjSymbol curlAdjSymbol laplacianSymbol
  field_simp
  ring

theorem hodge_decomposition_snd (z₁ z₂ : ℂ) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (F : ℂ × ℂ) :
    (z₂ - 1) * gradientAdjSymbol z₁ z₂ F +
        (z₁⁻¹ - 1) * curlAdjSymbol z₁ z₂ F = laplacianSymbol z₁ z₂ * F.2 := by
  unfold gradientAdjSymbol curlAdjSymbol laplacianSymbol
  field_simp
  ring

end HodgeSymbols

section StationaryFields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure IsOrthogonalProjection (Pi : E →ₗ[ℝ] E) : Prop where
  idempotent : ∀ x, Pi (Pi x) = Pi x
  symmetric : ∀ x y, ⟪Pi x, y⟫_ℝ = ⟪x, Pi y⟫_ℝ

def IsSkew (K : E →ₗ[ℝ] E) : Prop :=
  ∀ x y, ⟪K x, y⟫_ℝ = -⟪x, K y⟫_ℝ

def projectedStream (Pi K : E →ₗ[ℝ] E) (p : E) : E := Pi (K p)

noncomputable def stationaryResidual (Pi K : E →ₗ[ℝ] E) (s : ℝ) (p q : E) : E :=
  q - s⁻¹ • projectedStream Pi K p + (s⁻¹ ^ 2) • K (projectedStream Pi K q)

noncomputable def stationaryTrialEnergy (Pi K : E →ₗ[ℝ] E) (s : ℝ) (p q : E) : ℝ :=
  ‖p - s⁻¹ • projectedStream Pi K q‖ ^ 2 + ‖stationaryResidual Pi K s p q‖ ^ 2

theorem stream_decomposition_inner (Pi K : E →ₗ[ℝ] E)
    (hPi : IsOrthogonalProjection Pi) (q : E) :
    ⟪K q - projectedStream Pi K q, projectedStream Pi K q⟫_ℝ = 0 := by
  unfold projectedStream
  rw [inner_sub_left, hPi.symmetric, hPi.idempotent]
  ring

theorem inner_stream_projected (Pi K : E →ₗ[ℝ] E)
    (hPi : IsOrthogonalProjection Pi) (hK : IsSkew K) (q : E) :
    ⟪q, K (projectedStream Pi K q)⟫_ℝ = -‖projectedStream Pi K q‖ ^ 2 := by
  have hdecomp := stream_decomposition_inner Pi K hPi q
  rw [inner_sub_left] at hdecomp
  have hskew := hK q (projectedStream Pi K q)
  have hproj : ⟪K q, projectedStream Pi K q⟫_ℝ =
      ‖projectedStream Pi K q‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    linarith
  linarith

theorem stationaryTrialEnergy_expand (Pi K : E →ₗ[ℝ] E) (s : ℝ) (p q : E) :
    stationaryTrialEnergy Pi K s p q =
      ‖p‖ ^ 2 + ‖q‖ ^ 2
        - 2 * s⁻¹ * (⟪p, projectedStream Pi K q⟫_ℝ +
            ⟪q, projectedStream Pi K p⟫_ℝ)
        + s⁻¹ ^ 2 * (‖projectedStream Pi K q‖ ^ 2 +
            ‖projectedStream Pi K p‖ ^ 2 +
            2 * ⟪q, K (projectedStream Pi K q)⟫_ℝ)
        - 2 * s⁻¹ ^ 3 * ⟪projectedStream Pi K p,
            K (projectedStream Pi K q)⟫_ℝ
        + s⁻¹ ^ 4 * ‖K (projectedStream Pi K q)‖ ^ 2 := by
  unfold stationaryTrialEnergy stationaryResidual
  simp only [← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm]
  ring

theorem stationaryTrialEnergy_reduce (Pi K : E →ₗ[ℝ] E)
    (hPi : IsOrthogonalProjection Pi) (hK : IsSkew K) (s : ℝ) (p q : E) :
    stationaryTrialEnergy Pi K s p q =
      ‖p‖ ^ 2 + ‖q‖ ^ 2
        - 2 * s⁻¹ * (⟪p, projectedStream Pi K q⟫_ℝ +
            ⟪q, projectedStream Pi K p⟫_ℝ)
        + s⁻¹ ^ 2 * (‖projectedStream Pi K p‖ ^ 2 -
            ‖projectedStream Pi K q‖ ^ 2)
        - 2 * s⁻¹ ^ 3 * ⟪projectedStream Pi K p,
            K (projectedStream Pi K q)⟫_ℝ
        + s⁻¹ ^ 4 * ‖K (projectedStream Pi K q)‖ ^ 2 := by
  rw [stationaryTrialEnergy_expand]
  rw [inner_stream_projected Pi K hPi hK]
  ring

theorem projectedStream_neg (Pi : E →ₗ[ℝ] E) {K : Ω → E →ₗ[ℝ] E}
    (e : Ω ≃ Ω) (hK : ∀ ω x, K (e ω) x = -K ω x) (ω : Ω) (p : E) :
    projectedStream Pi (K (e ω)) p = -projectedStream Pi (K ω) p := by
  simp [projectedStream, hK]

theorem expect_linear_terms_zero [Fintype Ω] (Pi : E →ₗ[ℝ] E)
    (K : Ω → E →ₗ[ℝ] E) (e : Ω ≃ Ω)
    (hK : ∀ ω x, K (e ω) x = -K ω x) (p q : E) :
    (𝔼 ω, (⟪p, projectedStream Pi (K ω) q⟫_ℝ +
      ⟪q, projectedStream Pi (K ω) p⟫_ℝ)) = 0 := by
  apply expect_eq_zero_of_odd e (fun ω ↦
    (⟪p, projectedStream Pi (K ω) q⟫_ℝ + ⟪q, projectedStream Pi (K ω) p⟫_ℝ))
  intro ω
  rw [projectedStream_neg Pi e hK, projectedStream_neg Pi e hK]
  simp
  ring

theorem expect_cubic_term_zero [Fintype Ω] (Pi : E →ₗ[ℝ] E)
    (K : Ω → E →ₗ[ℝ] E) (e : Ω ≃ Ω)
    (hK : ∀ ω x, K (e ω) x = -K ω x) (p q : E) :
    (𝔼 ω, ⟪projectedStream Pi (K ω) p,
      K ω (projectedStream Pi (K ω) q)⟫_ℝ) = 0 := by
  apply expect_eq_zero_of_odd e (fun ω ↦ ⟪projectedStream Pi (K ω) p,
    K ω (projectedStream Pi (K ω) q)⟫_ℝ)
  intro ω
  rw [projectedStream_neg Pi e hK, projectedStream_neg Pi e hK]
  simp only [hK, map_neg, inner_neg_left, inner_neg_right]
  ring

end StationaryFields

end WideInterval
end SquareIce


namespace SquareIce
namespace WideInterval

section ExpectedEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact mean energy of the stationary comparison fields.  Only
`V*‖p‖²` and `V*‖q‖²` remain to be identified if one further assumes the
square-symmetry isotropy identities. -/
theorem expect_stationaryTrialEnergy [Fintype Ω] [Nonempty Ω]
    (Pi : E →ₗ[ℝ] E) (K : Ω → E →ₗ[ℝ] E) (e : Ω ≃ Ω)
    (hsign : ∀ ω x, K (e ω) x = -K ω x)
    (hPi : IsOrthogonalProjection Pi) (hskew : ∀ ω, IsSkew (K ω))
    (s : ℝ) (p q : E) :
    (𝔼 ω, stationaryTrialEnergy Pi (K ω) s p q) =
      ‖p‖ ^ 2 + ‖q‖ ^ 2
        + s⁻¹ ^ 2 * ((𝔼 ω, ‖projectedStream Pi (K ω) p‖ ^ 2) -
            (𝔼 ω, ‖projectedStream Pi (K ω) q‖ ^ 2))
        + s⁻¹ ^ 4 * (𝔼 ω, ‖K ω (projectedStream Pi (K ω) q)‖ ^ 2) := by
  calc
    (𝔼 ω, stationaryTrialEnergy Pi (K ω) s p q) =
        𝔼 ω, (‖p‖ ^ 2 + ‖q‖ ^ 2
          - 2 * s⁻¹ * (⟪p, projectedStream Pi (K ω) q⟫_ℝ +
              ⟪q, projectedStream Pi (K ω) p⟫_ℝ)
          + s⁻¹ ^ 2 * (‖projectedStream Pi (K ω) p‖ ^ 2 -
              ‖projectedStream Pi (K ω) q‖ ^ 2)
          - 2 * s⁻¹ ^ 3 * ⟪projectedStream Pi (K ω) p,
              K ω (projectedStream Pi (K ω) q)⟫_ℝ
          + s⁻¹ ^ 4 * ‖K ω (projectedStream Pi (K ω) q)‖ ^ 2) := by
      apply Finset.expect_congr rfl
      intro ω hω
      exact stationaryTrialEnergy_reduce Pi (K ω) hPi (hskew ω) s p q
    _ = _ := by
      simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib,
        ← Finset.mul_expect, Fintype.expect_const]
      have hlinp : (𝔼 ω, ⟪p, projectedStream Pi (K ω) q⟫_ℝ) = 0 := by
        apply expect_eq_zero_of_odd e
        intro ω
        rw [projectedStream_neg Pi e hsign]
        simp
      have hlinq : (𝔼 ω, ⟪q, projectedStream Pi (K ω) p⟫_ℝ) = 0 := by
        apply expect_eq_zero_of_odd e
        intro ω
        rw [projectedStream_neg Pi e hsign]
        simp
      rw [hlinp, hlinq, expect_cubic_term_zero Pi K e hsign]
      ring

/-- Isotropic form of the exact stationary formula in `celwide`, with
`t=V/s²`. -/
theorem expect_stationaryTrialEnergy_isotropic [Fintype Ω] [Nonempty Ω]
    (Pi : E →ₗ[ℝ] E) (K : Ω → E →ₗ[ℝ] E) (e : Ω ≃ Ω)
    (hsign : ∀ ω x, K (e ω) x = -K ω x)
    (hPi : IsOrthogonalProjection Pi) (hskew : ∀ ω, IsSkew (K ω))
    (s V : ℝ) (p q : E)
    (hVp : (𝔼 ω, ‖projectedStream Pi (K ω) p‖ ^ 2) = V * ‖p‖ ^ 2)
    (hVq : (𝔼 ω, ‖projectedStream Pi (K ω) q‖ ^ 2) = V * ‖q‖ ^ 2) :
    (𝔼 ω, stationaryTrialEnergy Pi (K ω) s p q) =
      (1 + V * s⁻¹ ^ 2) * ‖p‖ ^ 2 + (1 - V * s⁻¹ ^ 2) * ‖q‖ ^ 2
        + s⁻¹ ^ 4 * (𝔼 ω, ‖K ω (projectedStream Pi (K ω) q)‖ ^ 2) := by
  rw [expect_stationaryTrialEnergy Pi K e hsign hPi hskew, hVp, hVq]
  ring

/-- The exact reciprocal conversion.  No approximate numerical constant is
needed in this step. -/
theorem inv_one_add_eq (t : ℝ) (ht : 0 ≤ t) :
    (1 + t)⁻¹ = 1 - t + t ^ 2 / (1 + t) := by
  have hpos : 0 < 1 + t := by linarith
  field_simp
  ring

/-- The reciprocal replacement costs exactly `t²/(1+t)` on the `q` block. -/
theorem reciprocal_block_gap (t : ℝ) (ht : 0 ≤ t) (qnorm : ℝ) :
    (1 + t)⁻¹ * qnorm - (1 - t) * qnorm =
      (t ^ 2 / (1 + t)) * qnorm := by
  rw [inv_one_add_eq t ht]
  ring

/-- The scalar reciprocal error is at most `t²`, with equality never needed in
the wide estimate. -/
theorem reciprocal_error_le (t : ℝ) (ht : 0 ≤ t) :
    (1 + t)⁻¹ - (1 - t) ≤ t ^ 2 := by
  rw [inv_one_add_eq t ht]
  have hpos : 0 < 1 + t := by linarith
  have hgap : 1 - t + t ^ 2 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by ring
  rw [hgap]
  apply (div_le_iff₀ hpos).2
  nlinarith [mul_nonneg (sq_nonneg t) ht]

 theorem reciprocal_block_le_of_quartic_bound [Fintype Ω] [Nonempty Ω]
    (Pi : E →ₗ[ℝ] E) (K : Ω → E →ₗ[ℝ] E) (e : Ω ≃ Ω)
    (hsign : ∀ ω x, K (e ω) x = -K ω x)
    (hPi : IsOrthogonalProjection Pi) (hskew : ∀ ω, IsSkew (K ω))
    (s V C : ℝ) (p q : E) (hs : 0 < s) (hV : 0 ≤ V)
    (hVp : (𝔼 ω, ‖projectedStream Pi (K ω) p‖ ^ 2) = V * ‖p‖ ^ 2)
    (hVq : (𝔼 ω, ‖projectedStream Pi (K ω) q‖ ^ 2) = V * ‖q‖ ^ 2)
    (hquartic : (𝔼 ω, ‖K ω (projectedStream Pi (K ω) q)‖ ^ 2) ≤ C) :
    (𝔼 ω, stationaryTrialEnergy Pi (K ω) s p q) ≤
      (1 + V * s⁻¹ ^ 2) * ‖p‖ ^ 2 + (1 + V / s ^ 2)⁻¹ * ‖q‖ ^ 2
        + s⁻¹ ^ 4 * C + (V / s ^ 2) ^ 2 * ‖q‖ ^ 2 := by
  rw [expect_stationaryTrialEnergy_isotropic Pi K e hsign hPi hskew s V p q hVp hVq]
  have ht : 0 ≤ V / s ^ 2 := div_nonneg hV (sq_nonneg s)
  have hgap := reciprocal_block_gap (V / s ^ 2) ht (‖q‖ ^ 2)
  have hs2 : V * s⁻¹ ^ 2 = V / s ^ 2 := by
    rw [div_eq_mul_inv, inv_pow]
  rw [hs2]
  have hmul : s⁻¹ ^ 4 * (𝔼 ω, ‖K ω (projectedStream Pi (K ω) q)‖ ^ 2) ≤
      s⁻¹ ^ 4 * C :=
    mul_le_mul_of_nonneg_left hquartic (by positivity)
  have hnonneg : 0 ≤ (V / s ^ 2) ^ 2 / (1 + V / s ^ 2) := by positivity
  nlinarith [sq_nonneg (V / s ^ 2), sq_nonneg ‖q‖]

/-- Sign reversal cancels the linear and cubic terms in the stationary trial
energy. The projection acts on the full Hilbert space of stationary fields. -/
theorem stationaryTrialEnergy_eq_of_sign_reversal
    (Pi K : E →ₗ[ℝ] E) (hPi : IsOrthogonalProjection Pi) (hK : IsSkew K)
    (σ : E ≃ₗᵢ[ℝ] E) (hcomm : ∀ x, σ (Pi x) = Pi (σ x))
    (hanti : ∀ x, σ (K x) = -K (σ x)) (s V : ℝ) (p q : E)
    (hp : σ p = p) (hq : σ q = q)
    (hVp : ‖projectedStream Pi K p‖ ^ 2 = V * ‖p‖ ^ 2)
    (hVq : ‖projectedStream Pi K q‖ ^ 2 = V * ‖q‖ ^ 2) :
    stationaryTrialEnergy Pi K s p q =
      (1 + V * s⁻¹ ^ 2) * ‖p‖ ^ 2 + (1 - V * s⁻¹ ^ 2) * ‖q‖ ^ 2 +
        s⁻¹ ^ 4 * ‖K (projectedStream Pi K q)‖ ^ 2 := by
  have hodd (x : E) (hx : σ x = x) :
      σ (projectedStream Pi K x) = -projectedStream Pi K x := by
    simp only [projectedStream, hcomm, hanti, hx, map_neg]
  have hlin (x y : E) (hx : σ x = x) (hy : σ y = y) :
      ⟪x, projectedStream Pi K y⟫_ℝ = 0 := by
    have h := σ.inner_map_map x (projectedStream Pi K y)
    rw [hx, hodd y hy, inner_neg_right] at h
    linarith
  have heven : σ (K (projectedStream Pi K q)) = K (projectedStream Pi K q) := by
    rw [hanti, hodd q hq, map_neg, neg_neg]
  have hcubic : ⟪projectedStream Pi K p, K (projectedStream Pi K q)⟫_ℝ = 0 := by
    have h := σ.inner_map_map (projectedStream Pi K p) (K (projectedStream Pi K q))
    rw [hodd p hp, heven, inner_neg_left] at h
    linarith
  rw [stationaryTrialEnergy_reduce Pi K hPi hK,
    hlin p q hp hq, hlin q p hq hp, hcubic, hVp, hVq]
  ring

/-- The upper bound for the stationary comparison fields, with the reciprocal
coefficient on the flux datum. -/
theorem stationaryTrialEnergy_le_of_sign_reversal
    (Pi K : E →ₗ[ℝ] E) (hPi : IsOrthogonalProjection Pi) (hK : IsSkew K)
    (σ : E ≃ₗᵢ[ℝ] E) (hcomm : ∀ x, σ (Pi x) = Pi (σ x))
    (hanti : ∀ x, σ (K x) = -K (σ x)) (s V C : ℝ) (p q : E)
    (hp : σ p = p) (hq : σ q = q) (hV : 0 ≤ V)
    (hVp : ‖projectedStream Pi K p‖ ^ 2 = V * ‖p‖ ^ 2)
    (hVq : ‖projectedStream Pi K q‖ ^ 2 = V * ‖q‖ ^ 2)
    (hfour : ‖K (projectedStream Pi K q)‖ ^ 2 ≤ C) :
    stationaryTrialEnergy Pi K s p q ≤
      (1 + V / s ^ 2) * ‖p‖ ^ 2 + (1 + V / s ^ 2)⁻¹ * ‖q‖ ^ 2 + C / s ^ 4 := by
  rw [stationaryTrialEnergy_eq_of_sign_reversal Pi K hPi hK σ hcomm hanti
    s V p q hp hq hVp hVq]
  rw [show V * s⁻¹ ^ 2 = V / s ^ 2 by rw [div_eq_mul_inv, inv_pow]]
  have hnonneg : 0 ≤ V / s ^ 2 := div_nonneg hV (sq_nonneg _)
  have hrecip : 1 - V / s ^ 2 ≤ (1 + V / s ^ 2)⁻¹ := by
    rw [inv_one_add_eq _ hnonneg]
    have hpos : 0 < 1 + V / s ^ 2 := by linarith
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hpos.le)
  have hq' := mul_le_mul_of_nonneg_right hrecip (sq_nonneg ‖q‖)
  have hC' := mul_le_mul_of_nonneg_left hfour (show 0 ≤ s⁻¹ ^ 4 by positivity)
  have hrew (x : ℝ) : s⁻¹ ^ 4 * x = x / s ^ 4 := by
    rw [div_eq_mul_inv, inv_pow, mul_comm]
  rw [hrew, hrew] at hC'
  rw [hrew]
  linarith only [hq', hC']

end ExpectedEnergy

section MassiveProjection

/-- The Fourier factor multiplying the mass error of the gradient or
solenoidal comparison field. -/
noncomputable def massErrorFactor (μ Λ : ℝ) : ℝ := μ / (μ + Λ)

/-- The massive resolvent projection identity, with finite-cell and
zero-mass gradient projections having the same `Λ`. -/
theorem one_sub_laplacian_div (μ Λ : ℝ) (hμ : 0 < μ) (hΛ : 0 ≤ Λ) :
    1 - Λ / (μ + Λ) = massErrorFactor μ Λ := by
  have hpos : 0 < μ + Λ := by linarith
  unfold massErrorFactor
  field_simp
  ring

theorem massErrorFactor_nonneg (μ Λ : ℝ) (hμ : 0 < μ) (hΛ : 0 ≤ Λ) :
    0 ≤ massErrorFactor μ Λ := by
  unfold massErrorFactor
  positivity

theorem massErrorFactor_le_one (μ Λ : ℝ) (hμ : 0 < μ) (hΛ : 0 ≤ Λ) :
    massErrorFactor μ Λ ≤ 1 := by
  have hpos : 0 < μ + Λ := by linarith
  exact (div_le_one hpos).2 (by linarith)

theorem massErrorFactor_sq_le_factor (μ Λ : ℝ) (hμ : 0 < μ) (hΛ : 0 ≤ Λ) :
    massErrorFactor μ Λ ^ 2 ≤ massErrorFactor μ Λ := by
  have h0 := massErrorFactor_nonneg μ Λ hμ hΛ
  have h1 := massErrorFactor_le_one μ Λ hμ hΛ
  nlinarith

/-- Finite spectral form of the mass error.  The weights are nonnegative
spectral weights of the projected stream; no measure-construction assertion is
made here. -/
noncomputable def massiveErrorSum (T : Finset Θ) (μ : ℝ) (Λ w : Θ → ℝ) : ℝ :=
  ∑ θ ∈ T, massErrorFactor μ (Λ θ) ^ 2 * w θ

 theorem massiveErrorSum_le_mass (T : Finset Θ) (μ : ℝ) (Λ w : Θ → ℝ)
    (hμ : 0 < μ) (hΛ : ∀ θ ∈ T, 0 ≤ Λ θ) (hw : ∀ θ ∈ T, 0 ≤ w θ) :
    massiveErrorSum T μ Λ w ≤ Transverse.massSum T w := by
  unfold massiveErrorSum Transverse.massSum
  apply Finset.sum_le_sum
  intro θ hθ
  have hf := massErrorFactor_sq_le_factor μ (Λ θ) hμ (hΛ θ hθ)
  have hf1 := massErrorFactor_le_one μ (Λ θ) hμ (hΛ θ hθ)
  have hf0 := massErrorFactor_nonneg μ (Λ θ) hμ (hΛ θ hθ)
  have hsquare : massErrorFactor μ (Λ θ) ^ 2 ≤ 1 := by nlinarith
  simpa using mul_le_mul_of_nonneg_right hsquare (hw θ hθ)

end MassiveProjection

end WideInterval
end SquareIce


namespace SquareIce
namespace WideInterval

open Transverse

section PhysicalSymbols

 theorem unitExp_inv (θ : ℝ) : (unitExp θ)⁻¹ = unitExp (-θ) := by
  unfold unitExp
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- The one-coordinate resolvent denominator is exactly the squared
first-difference symbol. -/
theorem laplacianTerm_unitExp (θ : ℝ) :
    2 - unitExp θ - (unitExp θ)⁻¹ =
      (Complex.normSq (unitExp θ - 1) : ℂ) := by
  rw [unitExp_inv, normSq_unitExp_sub_one]
  rw [unitExp_eq_cos_add_sin, unitExp_eq_cos_add_sin]
  simp only [Real.cos_neg, Real.sin_neg]
  have hcos := cos_eq_one_sub_two_sin_sq θ
  calc
    2 - ((Real.cos θ : ℂ) + Real.sin θ * Complex.I) -
        ((Real.cos θ : ℂ) + ((-Real.sin θ : ℝ) : ℂ) * Complex.I) =
        ((2 - 2 * Real.cos θ : ℝ) : ℂ) := by
      push_cast
      ring
    _ = ((4 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
      rw [hcos]
      ring

/-- The algebraic Hodge denominator agrees with the physical multiplier
normalization in `Components/Radius/Transverse.lean`. -/
theorem laplacianSymbol_unitExp (θ₁ θ₂ : ℝ) :
    laplacianSymbol (unitExp θ₁) (unitExp θ₂) =
      (complexGradientSymbol θ₁ θ₂ : ℂ) := by
  unfold laplacianSymbol complexGradientSymbol
  rw [laplacianTerm_unitExp, laplacianTerm_unitExp]
  norm_cast

 theorem unitExp_ne_zero (θ : ℝ) : unitExp θ ≠ 0 := by
  exact Complex.exp_ne_zero _

/-- Physical Hodge orthogonality, before integrating against any translation
spectral measure. -/
theorem physical_gradientAdj_curl (θ₁ θ₂ : ℝ) :
    gradientAdjSymbol (unitExp θ₁) (unitExp θ₂)
      (curlSymbolC (unitExp θ₁) (unitExp θ₂)) = 0 :=
  gradientAdj_curl _ _

 theorem physical_gradientAdj_gradient (θ₁ θ₂ : ℝ) :
    gradientAdjSymbol (unitExp θ₁) (unitExp θ₂)
      (gradientSymbolC (unitExp θ₁) (unitExp θ₂)) =
        (complexGradientSymbol θ₁ θ₂ : ℂ) := by
  rw [gradientAdj_gradient _ _ (unitExp_ne_zero _) (unitExp_ne_zero _),
    laplacianSymbol_unitExp]

 theorem physical_curlAdj_curl (θ₁ θ₂ : ℝ) :
    curlAdjSymbol (unitExp θ₁) (unitExp θ₂)
      (curlSymbolC (unitExp θ₁) (unitExp θ₂)) =
        (complexGradientSymbol θ₁ θ₂ : ℂ) := by
  rw [curlAdj_curl _ _ (unitExp_ne_zero _) (unitExp_ne_zero _),
    laplacianSymbol_unitExp]

end PhysicalSymbols

section TransverseAssembly

/-- The precise finite spectral sandwich used before the raw/regularized
comparison.  `M` is the raw second moment and `δ` is the supplied bound on one
half of the gradient spectral mass. -/
theorem physical_transverse_sandwich (T : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ)
    (M δ : ℝ) (hw : ∀ θ ∈ T, 0 ≤ w θ)
    (hs : ∀ θ ∈ T, 0 < Real.sin (θ.1 / 2) ^ 2 + Real.sin (θ.2 / 2) ^ 2)
    (hmass : Transverse.massSum T w = M)
    (hgradient : Transverse.physicalGradientMassSum T w ≤ 2 * δ) :
    4 * M - δ ≤ Transverse.physicalEnergySum T w ∧
      Transverse.physicalEnergySum T w ≤ 4 * M := by
  rcases Transverse.physicalEnergySum_bounds T w hw hs with ⟨hl, hu⟩
  constructor
  · rw [hmass] at hl
    nlinarith
  · rwa [hmass] at hu

/-- The same sandwich in the normalization appearing immediately before
`celV`: the gradient contribution is at most `C R^(-β)`. -/
theorem physical_transverse_sandwich_power {T : Finset (ℝ × ℝ)}
    {w : ℝ × ℝ → ℝ} {C R β M : ℝ}
    (hw : ∀ θ ∈ T, 0 ≤ w θ)
    (hs : ∀ θ ∈ T, 0 < Real.sin (θ.1 / 2) ^ 2 + Real.sin (θ.2 / 2) ^ 2)
    (hmass : Transverse.massSum T w = M)
    (hgradient : Transverse.physicalGradientMassSum T w ≤
      2 * (C * R ^ (-β))) :
    4 * M - C * R ^ (-β) ≤ Transverse.physicalEnergySum T w ∧
      Transverse.physicalEnergySum T w ≤ 4 * M :=
  physical_transverse_sandwich T w M (C * R ^ (-β)) hw hs hmass hgradient

/-- The mass-error factor with the physical lattice Laplacian. -/
noncomputable def physicalMassErrorFactor (μ : ℝ) (θ : ℝ × ℝ) : ℝ :=
  massErrorFactor μ (complexGradientSymbol θ.1 θ.2)

 theorem physicalMassErrorFactor_nonneg (μ : ℝ) (hμ : 0 < μ) (θ : ℝ × ℝ) :
    0 ≤ physicalMassErrorFactor μ θ := by
  apply massErrorFactor_nonneg _ _ hμ
  unfold complexGradientSymbol
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

 theorem physicalMassErrorFactor_le_one (μ : ℝ) (hμ : 0 < μ) (θ : ℝ × ℝ) :
    physicalMassErrorFactor μ θ ≤ 1 := by
  apply massErrorFactor_le_one _ _ hμ
  unfold complexGradientSymbol
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

end TransverseAssembly

end WideInterval
end SquareIce


namespace SquareIce
namespace WideInterval

section PhasePairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Symmetry of a bounded old-cell coefficient matrix. -/
def IsSymmetricC (M : E →L[ℝ] E) : Prop :=
  ∀ x y, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ

/-- Quadratic action of a bounded coefficient matrix. -/
def quadraticAction (M : E →L[ℝ] E) (z : E) : ℝ := ⟪z, M z⟫_ℝ

/-- The mean of the two relative checkerboard phases. -/
noncomputable def phaseAverage (M₀ M₁ : E →L[ℝ] E) : E →L[ℝ] E :=
  (2 : ℝ)⁻¹ • (M₀ + M₁)

/-- Half the difference of the two relative phases. -/
noncomputable def phaseHalfDifference (M₀ M₁ : E →L[ℝ] E) : E →L[ℝ] E :=
  (2 : ℝ)⁻¹ • (M₀ - M₁)

/-- Polarization of the phase difference on a pair of neighboring cells. -/
theorem phaseHalfDifference_pair (M₀ M₁ : E →L[ℝ] E)
    (hM₀ : IsSymmetricC M₀) (hM₁ : IsSymmetricC M₁) (z₀ z₁ : E) :
    ⟪z₀ - z₁, phaseHalfDifference M₀ M₁ (z₀ + z₁)⟫_ℝ =
      quadraticAction (phaseHalfDifference M₀ M₁) z₀ -
        quadraticAction (phaseHalfDifference M₀ M₁) z₁ := by
  have hcross₀ : ⟪z₁, M₀ z₀⟫_ℝ = ⟪z₀, M₀ z₁⟫_ℝ := by
    rw [real_inner_comm]
    exact hM₀ z₀ z₁
  have hcross₁ : ⟪z₁, M₁ z₀⟫_ℝ = ⟪z₀, M₁ z₁⟫_ℝ := by
    rw [real_inner_comm]
    exact hM₁ z₀ z₁
  unfold quadraticAction phaseHalfDifference
  simp only [smul_apply, sub_apply, map_add,
    real_inner_smul_right, inner_add_right, inner_sub_left, inner_sub_right]
  rw [hcross₀, hcross₁]
  ring

/-- Exact paired-cell phase discrepancy. -/
theorem paired_phase_discrepancy (M₀ M₁ : E →L[ℝ] E)
    (hM₀ : IsSymmetricC M₀) (hM₁ : IsSymmetricC M₁) (z₀ z₁ : E) :
    (quadraticAction M₀ z₀ + quadraticAction M₁ z₁) -
        (quadraticAction (phaseAverage M₀ M₁) z₀ +
          quadraticAction (phaseAverage M₀ M₁) z₁) =
      ⟪z₀ - z₁, phaseHalfDifference M₀ M₁ (z₀ + z₁)⟫_ℝ := by
  rw [phaseHalfDifference_pair M₀ M₁ hM₀ hM₁]
  unfold quadraticAction phaseAverage phaseHalfDifference
  simp only [smul_apply, add_apply, sub_apply,
    real_inner_smul_right, inner_add_right, inner_sub_right]
  ring

/-- Operator-norm control of the paired discrepancy, with the exact factor
`1/2` in the wide-cutoff proof. -/
theorem paired_phase_discrepancy_norm (M₀ M₁ : E →L[ℝ] E)
    (hM₀ : IsSymmetricC M₀) (hM₁ : IsSymmetricC M₁) (z₀ z₁ : E) :
    |(quadraticAction M₀ z₀ + quadraticAction M₁ z₁) -
        (quadraticAction (phaseAverage M₀ M₁) z₀ +
          quadraticAction (phaseAverage M₀ M₁) z₁)| ≤
      (1 / 2 : ℝ) * ‖M₀ - M₁‖ * ‖z₀ - z₁‖ * (‖z₀‖ + ‖z₁‖) := by
  rw [paired_phase_discrepancy M₀ M₁ hM₀ hM₁]
  calc
    |⟪z₀ - z₁, phaseHalfDifference M₀ M₁ (z₀ + z₁)⟫_ℝ| ≤
        ‖z₀ - z₁‖ * ‖phaseHalfDifference M₀ M₁ (z₀ + z₁)‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖z₀ - z₁‖ * (‖phaseHalfDifference M₀ M₁‖ * ‖z₀ + z₁‖) := by
      gcongr
      exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖z₀ - z₁‖ *
        (‖phaseHalfDifference M₀ M₁‖ * (‖z₀‖ + ‖z₁‖)) := by
      gcongr
      exact norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖M₀ - M₁‖ * ‖z₀ - z₁‖ * (‖z₀‖ + ‖z₁‖) := by
      unfold phaseHalfDifference
      rw [norm_smul]
      norm_num [Real.norm_eq_abs]
      ring

/-- If both opposite-phase quadratic actions are replaced by their phase
average, the slow-variation bound controls precisely their sum. -/
theorem paired_phase_sum_le (M₀ M₁ : E →L[ℝ] E)
    (hM₀ : IsSymmetricC M₀) (hM₁ : IsSymmetricC M₁) (z₀ z₁ : E)
    {δ N : ℝ} (hδ : 0 ≤ δ)
    (hz : ‖z₀ - z₁‖ ≤ δ) (hzsum : ‖z₀‖ + ‖z₁‖ ≤ N) :
    quadraticAction M₀ z₀ + quadraticAction M₁ z₁ ≤
      quadraticAction (phaseAverage M₀ M₁) z₀ +
        quadraticAction (phaseAverage M₀ M₁) z₁ +
          (1 / 2 : ℝ) * ‖M₀ - M₁‖ * δ * N := by
  have habs := paired_phase_discrepancy_norm M₀ M₁ hM₀ hM₁ z₀ z₁
  have hbound : (1 / 2 : ℝ) * ‖M₀ - M₁‖ * ‖z₀ - z₁‖ * (‖z₀‖ + ‖z₁‖) ≤
      (1 / 2 : ℝ) * ‖M₀ - M₁‖ * δ * N := by
    have hcoef : 0 ≤ (1 / 2 : ℝ) * ‖M₀ - M₁‖ := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hz hcoef) hzsum
      (add_nonneg (norm_nonneg z₀) (norm_nonneg z₁))
      (mul_nonneg hcoef hδ)
  have hupper := le_trans (le_abs_self _) habs
  linarith

end PhasePairing

end WideInterval
end SquareIce


namespace SquareIce
namespace WideInterval

section DualBlockPerturbation

/-- Exact inverse gap for a positive scalar reference. -/
theorem inv_sub_inv_add (A δ : ℝ) (hA : 0 < A) (hδ : 0 ≤ δ) :
    A⁻¹ - (A + δ)⁻¹ = δ / (A * (A + δ)) := by
  have hsum : A + δ ≠ 0 := by positivity
  field_simp [ne_of_gt hA, hsum]
  ring

/-- Sharp one-sided inverse perturbation, without a smallness assumption. -/
theorem inv_sub_inv_add_le (A δ : ℝ) (hA : 0 < A) (hδ : 0 ≤ δ) :
    A⁻¹ - (A + δ)⁻¹ ≤ δ / A ^ 2 := by
  calc
    A⁻¹ - (A + δ)⁻¹ = δ / (A * (A + δ)) := inv_sub_inv_add A δ hA hδ
    _ = (δ / A) / (A + δ) := by
      have hsum : A + δ ≠ 0 := by positivity
      field_simp [ne_of_gt hA, hsum]
    _ ≤ (δ / A) / A := by
      apply div_le_div_of_nonneg_left (div_nonneg hδ hA.le) hA
      linarith
    _ = δ / A ^ 2 := by
      field_simp [ne_of_gt hA]

/-- Lower form of the inverse perturbation used after mean duality. -/
theorem inv_sub_inv_add_lower (A δ : ℝ) (hA : 0 < A) (hδ : 0 ≤ δ) :
    A⁻¹ - δ / A ^ 2 ≤ (A + δ)⁻¹ := by
  have h := inv_sub_inv_add_le A δ hA hδ
  linarith

/-- Two-sided scalar block sandwich.  Here `x,y` are the two scalar blocks of
`B` after reduction by square symmetry.  The upper hypotheses are `B≤T+δI`;
the lower hypotheses are exactly `B≥S(T+δI)⁻¹S`. -/
theorem dual_block_sandwich {x y A δ : ℝ} (hA : 0 < A) (hδ : 0 ≤ δ)
    (hxu : x ≤ A + δ) (hyu : y ≤ A⁻¹ + δ)
    (hxl : (A⁻¹ + δ)⁻¹ ≤ x) (hyl : (A + δ)⁻¹ ≤ y) :
    |x - A| ≤ δ + δ / (A⁻¹) ^ 2 ∧
      |y - A⁻¹| ≤ δ + δ / A ^ 2 := by
  have hAi : 0 < A⁻¹ := inv_pos.mpr hA
  have hxinv := inv_sub_inv_add_lower A⁻¹ δ hAi hδ
  have hyinv := inv_sub_inv_add_lower A δ hA hδ
  rw [inv_inv] at hxinv
  have he1 : 0 ≤ δ / (A⁻¹) ^ 2 := by positivity
  have he2 : 0 ≤ δ / A ^ 2 := by positivity
  constructor
  · apply abs_le.mpr
    constructor <;> nlinarith
  · apply abs_le.mpr
    constructor <;> nlinarith

/-- Operator-norm form for a two-scalar diagonal matrix: its norm is the
maximum of the two diagonal errors. -/
theorem dual_block_max_error {x y A δ : ℝ} (hA : 0 < A) (hδ : 0 ≤ δ)
    (hxu : x ≤ A + δ) (hyu : y ≤ A⁻¹ + δ)
    (hxl : (A⁻¹ + δ)⁻¹ ≤ x) (hyl : (A + δ)⁻¹ ≤ y) :
    max |x - A| |y - A⁻¹| ≤
      δ + max (δ / A ^ 2) (δ / (A⁻¹) ^ 2) := by
  rcases dual_block_sandwich hA hδ hxu hyu hxl hyl with ⟨hx, hy⟩
  apply max_le
  · exact hx.trans (add_le_add le_rfl (le_max_right _ _))
  · exact hy.trans (add_le_add le_rfl (le_max_left _ _))

/-- Specialization to the exact wide reference
`diag((1+t)I₂,(1+t)⁻¹I₂)`. -/
theorem wide_reference_max_error {x y t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hxu : x ≤ 1 + t + δ) (hyu : y ≤ (1 + t)⁻¹ + δ)
    (hxl : ((1 + t)⁻¹ + δ)⁻¹ ≤ x) (hyl : (1 + t + δ)⁻¹ ≤ y) :
    max |x - (1 + t)| |y - (1 + t)⁻¹| ≤
      δ + max (δ / (1 + t) ^ 2) (δ / ((1 + t)⁻¹) ^ 2) := by
  exact dual_block_max_error (by positivity) hδ hxu hyu hxl hyl

end DualBlockPerturbation

end WideInterval
end SquareIce


namespace SquareIce
namespace WideInterval

open BandMoments

section CircuitMoments

/-- Uniform probability of an event in the exact finite outer interface. -/
noncomputable def uniformEventProbability [Fintype Ω] (G : Ω → Prop) : ℝ := by
  classical
  exact 𝔼 ω, if G ω then (1 : ℝ) else 0

 theorem uniformEventProbability_nonneg [Fintype Ω] (G : Ω → Prop) :
    0 ≤ uniformEventProbability G := by
  classical
  apply Finset.expect_nonneg
  intro ω hω
  by_cases hG : G ω <;> simp [hG]

/-- The fixed-ratio circuit-to-band-moment argument in `celwide`, after the
geometric coefficient bound has been proved on `G`.  The theorem does not
construct `G`; in the intended application it is the two-opposite-circuit
event and `c²` is its uniform probability lower bound. -/
theorem circuit_band_second_moment_lower [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (G : Ω → Prop) (s : Ω → Finset ι) (ρ : Ω → ι → ℝ) (a : Ω → ι → ℝ)
    (I : Set ℝ) (c : ℝ)
    (hG : ∀ ω, G ω → 4 ≤ energy (s ω) (ρ ω) I (a ω))
    (hprob : c ^ 2 ≤ uniformEventProbability G) :
    4 * c ^ 2 ≤ (𝔼 ω, 𝔼 ε : ι → Bool,
      (field (s ω) (ρ ω) I (a ω) ε) ^ 2) := by
  classical
  simp_rw [expect_field_sq]
  have hpoint (ω : Ω) :
      4 * (if G ω then (1 : ℝ) else 0) ≤ energy (s ω) (ρ ω) I (a ω) := by
    by_cases hω : G ω
    · simpa [hω] using hG ω hω
    · simp [hω, energy_nonneg']
  have havg := Finset.expect_le_expect (s := Finset.univ)
    (fun ω hω ↦ hpoint ω)
  have hprob4 : 4 * c ^ 2 ≤ 4 * uniformEventProbability G :=
    mul_le_mul_of_nonneg_left hprob (by norm_num)
  rw [← Finset.mul_expect] at havg
  exact hprob4.trans havg

/-- Conditional second moments add exactly across any finite pairwise-disjoint
family of component bands. -/
theorem expect_sum_band_sq [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (ρ : ι → ℝ) (a : ι → ℝ)
    (J : Finset α) (I : α → Set ℝ)
    (hdis : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (I i) (I j)) :
    (𝔼 ε : ι → Bool, (∑ i ∈ J, field s ρ (I i) a ε) ^ 2) =
      ∑ i ∈ J, energy s ρ (I i) a := by
  classical
  have hcross (i : α) (hi : i ∈ J) (j : α) (hj : j ∈ J) :
      (𝔼 ε : ι → Bool, field s ρ (I i) a ε * field s ρ (I j) a ε) =
        if i = j then energy s ρ (I i) a else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [if_pos, ← pow_two]
      exact expect_field_sq s ρ (I i) a
    · rw [if_neg hij]
      exact expect_field_mul_of_disjoint s ρ (hdis i hi j hj hij) a
  calc
    (𝔼 ε : ι → Bool, (∑ i ∈ J, field s ρ (I i) a ε) ^ 2) =
        𝔼 ε : ι → Bool, ∑ i ∈ J, ∑ j ∈ J,
          field s ρ (I i) a ε * field s ρ (I j) a ε := by
      apply Finset.expect_congr rfl
      intro ε hε
      rw [pow_two, Finset.sum_mul_sum]
    _ = ∑ i ∈ J, (𝔼 ε : ι → Bool, ∑ j ∈ J,
          field s ρ (I i) a ε * field s ρ (I j) a ε) := by
      exact Finset.expect_sum_comm _ _ _
    _ = ∑ i ∈ J, ∑ j ∈ J, (𝔼 ε : ι → Bool,
          field s ρ (I i) a ε * field s ρ (I j) a ε) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.expect_sum_comm]
    _ = ∑ i ∈ J, energy s ρ (I i) a := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_congr rfl (fun j hj ↦ hcross i hi j hj)]
      simp [hi]

/-- The fixed-ratio radii used to accumulate the logarithm in `celV`. -/
def circuitInterval (A : ℝ) (i : ℕ) : Set ℝ :=
  Set.Ioc (A * 128 ^ i) (A * 128 ^ (i + 1))

 theorem circuitInterval_disjoint {A : ℝ} (hA : 0 < A) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (circuitInterval A i) (circuitInterval A j) := by
  have aux : ∀ {m n : ℕ}, m < n →
      Disjoint (circuitInterval A m) (circuitInterval A n) := by
    intro m n hmn
    apply Set.disjoint_left.mpr
    intro x hxm hxn
    have hpow : (128 : ℝ) ^ (m + 1) ≤ 128 ^ n :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : A * 128 ^ (m + 1) ≤ A * 128 ^ n :=
      mul_le_mul_of_nonneg_left hpow hA.le
    rcases hxm with ⟨hxmlo, hxmhi⟩
    rcases hxn with ⟨hxnlo, hxnhi⟩
    linarith
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux h
  · exact (aux h).symm

/-- Logarithmic stacking, with the exact second-moment normalization.  If all
fixed-ratio bands have conditional/outer second moment at least `c`, then
`card J` disjoint bands have second moment at least `card J*c`.  The field in
the conclusion is the sum of those bands, as in the component decomposition;
identifying that sum with a larger single cutoff remains a separate exact
set-decomposition step. -/
theorem disjoint_band_second_moment_sum_lower [Fintype Ω] [Fintype ι]
    [DecidableEq ι] (s : Ω → Finset ι) (ρ : Ω → ι → ℝ) (a : Ω → ι → ℝ)
    (J : Finset α) (I : α → Set ℝ) (c : ℝ)
    (hdis : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (I i) (I j))
    (hlower : ∀ i ∈ J, c ≤ (𝔼 ω,
      energy (s ω) (ρ ω) (I i) (a ω))) :
    (J.card : ℝ) * c ≤ (𝔼 ω, 𝔼 ε : ι → Bool,
      (∑ i ∈ J, field (s ω) (ρ ω) (I i) (a ω) ε) ^ 2) := by
  classical
  calc
    (J.card : ℝ) * c = ∑ i ∈ J, c := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ J, (𝔼 ω, energy (s ω) (ρ ω) (I i) (a ω)) := by
      exact Finset.sum_le_sum hlower
    _ = (𝔼 ω, ∑ i ∈ J, energy (s ω) (ρ ω) (I i) (a ω)) := by
      rw [Finset.expect_sum_comm]
    _ = (𝔼 ω, 𝔼 ε : ι → Bool,
      (∑ i ∈ J, field (s ω) (ρ ω) (I i) (a ω) ε) ^ 2) := by
      apply Finset.expect_congr rfl
      intro ω hω
      rw [expect_sum_band_sq (s ω) (ρ ω) (a ω) J I hdis]

/-- Specialization to the geometric sequence of circuit intervals. -/
theorem circuit_interval_second_moment_sum_lower [Fintype Ω] [Fintype ι]
    [DecidableEq ι] (s : Ω → Finset ι) (ρ : Ω → ι → ℝ) (a : Ω → ι → ℝ)
    (A : ℝ) (hA : 0 < A) (N : ℕ) (c : ℝ)
    (hlower : ∀ i < N, c ≤ (𝔼 ω,
      energy (s ω) (ρ ω) (circuitInterval A i) (a ω))) :
    (N : ℝ) * c ≤ (𝔼 ω, 𝔼 ε : ι → Bool,
      (∑ i ∈ Finset.range N,
        field (s ω) (ρ ω) (circuitInterval A i) (a ω) ε) ^ 2) := by
  have hdis : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, i ≠ j →
      Disjoint (circuitInterval A i) (circuitInterval A j) := by
    intro i hi j hj hij
    exact circuitInterval_disjoint hA hij
  have H := disjoint_band_second_moment_sum_lower s ρ a (Finset.range N)
    (circuitInterval A) c hdis (fun i hi ↦ hlower i (Finset.mem_range.mp hi))
  simpa using H

end CircuitMoments

end WideInterval
end SquareIce


namespace SquareIce
namespace WideInterval

open BandMoments

section CircuitBandUnion

variable {ι : Type*}

 theorem selected_union [DecidableEq ι] (s : Finset ι) (ρ : ι → ℝ) (I J : Set ℝ) :
    selected s ρ (I ∪ J) = selected s ρ I ∪ selected s ρ J := by
  classical
  ext i
  simp only [mem_selected, Finset.mem_union, Set.mem_union]
  tauto

 theorem selected_disjoint (s : Finset ι) (ρ : ι → ℝ) {I J : Set ℝ}
    (hIJ : Disjoint I J) : Disjoint (selected s ρ I) (selected s ρ J) := by
  classical
  apply Finset.disjoint_left.mpr
  intro i hiI hiJ
  exact Set.disjoint_left.mp hIJ (mem_selected.mp hiI).2 (mem_selected.mp hiJ).2

/-- Disjoint component bands add, including their frozen coefficient
selection. -/
theorem field_union [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (ρ : ι → ℝ) (a : ι → ℝ) {I J : Set ℝ}
    (hIJ : Disjoint I J) (ε : ι → Bool) :
    field s ρ (I ∪ J) a ε = field s ρ I a ε + field s ρ J a ε := by
  rw [field, selected_union]
  exact ComponentSigns.band_union (selected_disjoint s ρ hIJ) a ε

 theorem energy_union [DecidableEq ι]
    (s : Finset ι) (ρ : ι → ℝ) (a : ι → ℝ) {I J : Set ℝ}
    (hIJ : Disjoint I J) :
    energy s ρ (I ∪ J) a = energy s ρ I a + energy s ρ J a := by
  unfold energy ComponentSigns.energy
  rw [selected_union]
  exact Finset.sum_union (selected_disjoint s ρ hIJ)

 theorem circuitInterval_union (A : ℝ) (hA : 0 < A) (N : ℕ) :
    Set.Ioc A (A * 128 ^ N) ∪ circuitInterval A N =
      Set.Ioc A (A * 128 ^ (N + 1)) := by
  have hp1 : 1 ≤ (128 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have h1 : A ≤ A * 128 ^ N := by nlinarith
  have hp : (128 : ℝ) ^ N ≤ 128 ^ (N + 1) := by
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 128) N]
  have h2 : A * 128 ^ N ≤ A * 128 ^ (N + 1) :=
    mul_le_mul_of_nonneg_left hp hA.le
  exact Set.Ioc_union_Ioc_eq_Ioc h1 h2

 theorem previous_circuitInterval_disjoint (A : ℝ) (N : ℕ) :
    Disjoint (Set.Ioc A (A * 128 ^ N)) (circuitInterval A N) := by
  apply Set.disjoint_left.mpr
  intro x hxprev hxcurr
  exact (not_lt_of_ge hxprev.2) hxcurr.1

/-- The sum of the first `N` fixed-ratio fields is exactly the single field on
`(A,A*128^N]`. -/
theorem sum_circuitInterval_field [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (ρ : ι → ℝ) (a : ι → ℝ) (A : ℝ) (hA : 0 < A)
    (N : ℕ) (ε : ι → Bool) :
    (∑ i ∈ Finset.range N, field s ρ (circuitInterval A i) a ε) =
      field s ρ (Set.Ioc A (A * 128 ^ N)) a ε := by
  induction N with
  | zero => simp [field, selected, ComponentSigns.band]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      rw [← field_union s ρ a (previous_circuitInterval_disjoint A N) ε]
      rw [circuitInterval_union A hA N]

/-- The unregularized moment lower bound for the whole geometric interval. -/
theorem circuit_whole_interval_second_moment_lower [Fintype Ω] [Fintype ι]
    [DecidableEq ι] (s : Ω → Finset ι) (ρ : Ω → ι → ℝ) (a : Ω → ι → ℝ)
    (A : ℝ) (hA : 0 < A) (N : ℕ) (c : ℝ)
    (hlower : ∀ i < N, c ≤ (𝔼 ω,
      energy (s ω) (ρ ω) (circuitInterval A i) (a ω))) :
    (N : ℝ) * c ≤ (𝔼 ω, 𝔼 ε : ι → Bool,
      (field (s ω) (ρ ω) (Set.Ioc A (A * 128 ^ N)) (a ω) ε) ^ 2) := by
  have h := circuit_interval_second_moment_sum_lower s ρ a A hA N c hlower
  apply le_trans h
  apply Finset.expect_le_expect
  intro ω hω
  apply Finset.expect_le_expect
  intro ε hε
  rw [sum_circuitInterval_field (s ω) (ρ ω) (a ω) A hA N ε]

 theorem log_geometric_interval (A : ℝ) (hA : 0 < A) (N : ℕ) :
    Real.log ((A * 128 ^ N) / A) = (N : ℝ) * Real.log 128 := by
  have hp : (128 : ℝ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [Real.log_div (mul_ne_zero (ne_of_gt hA) hp) (ne_of_gt hA),
    Real.log_mul (ne_of_gt hA) hp, Real.log_pow]
  ring

/-- logarithmic normalization of the whole fixed-ratio circuit estimate. -/
theorem circuit_log_second_moment_lower [Fintype Ω] [Fintype ι]
    [DecidableEq ι] (s : Ω → Finset ι) (ρ : Ω → ι → ℝ) (a : Ω → ι → ℝ)
    (A : ℝ) (hA : 0 < A) (N : ℕ) (c : ℝ)
    (hlower : ∀ i < N, c ≤ (𝔼 ω,
      energy (s ω) (ρ ω) (circuitInterval A i) (a ω))) :
    (c / Real.log 128) * Real.log ((A * 128 ^ N) / A) ≤
      (𝔼 ω, 𝔼 ε : ι → Bool,
        (field (s ω) (ρ ω) (Set.Ioc A (A * 128 ^ N)) (a ω) ε) ^ 2) := by
  have h := circuit_whole_interval_second_moment_lower s ρ a A hA N c hlower
  have hlog : Real.log 128 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [log_geometric_interval A hA N]
  convert h using 1
  field_simp

end CircuitBandUnion

end WideInterval
end SquareIce


namespace SquareIce
namespace WideInterval

section WideConditionalAssembly

/-- A complementary high-frequency pointwise estimate for the mass-error
multiplier. -/
theorem massErrorFactor_sq_le_mu_div (μ Λ : ℝ) (hμ : 0 < μ) (hΛ : 0 < Λ) :
    massErrorFactor μ Λ ^ 2 ≤ μ / Λ := by
  have hf0 := massErrorFactor_nonneg μ Λ hμ hΛ.le
  have hf1 := massErrorFactor_le_one μ Λ hμ hΛ.le
  have hfμ : massErrorFactor μ Λ ≤ μ / Λ := by
    unfold massErrorFactor
    apply div_le_div_of_nonneg_left hμ.le hΛ
    linarith
  calc
    massErrorFactor μ Λ ^ 2 = massErrorFactor μ Λ * massErrorFactor μ Λ := by ring
    _ ≤ (μ / Λ) * 1 := by
      exact mul_le_mul hfμ hf1 hf0 (by positivity)
    _ = μ / Λ := by ring

/-- High-frequency finite spectral counterpart of the massive resolvent
estimate. -/
theorem massiveErrorSum_le_mu_mul_inverse (T : Finset Θ) (μ : ℝ)
    (Λ w : Θ → ℝ) (hμ : 0 < μ)
    (hΛ : ∀ θ ∈ T, 0 < Λ θ) (hw : ∀ θ ∈ T, 0 ≤ w θ) :
    massiveErrorSum T μ Λ w ≤ μ * ∑ θ ∈ T, w θ / Λ θ := by
  unfold massiveErrorSum
  calc
    (∑ θ ∈ T, massErrorFactor μ (Λ θ) ^ 2 * w θ) ≤
        ∑ θ ∈ T, μ * (w θ / Λ θ) := by
      apply Finset.sum_le_sum
      intro θ hθ
      have h := mul_le_mul_of_nonneg_right
        (massErrorFactor_sq_le_mu_div μ (Λ θ) hμ (hΛ θ hθ)) (hw θ hθ)
      calc
        massErrorFactor μ (Λ θ) ^ 2 * w θ ≤ (μ / Λ θ) * w θ := h
        _ = μ * (w θ / Λ θ) := by
          field_simp [ne_of_gt (hΛ θ hθ)]
    _ = μ * ∑ θ ∈ T, w θ / Λ θ := by
      rw [Finset.mul_sum]

/-- Exact scalar assembly of `celV`.  `L` is the logarithmic radius width,
`M` and `Mreg` the raw/regularized point second moments, and `P=2V` identifies
the two coordinate projection energies.  This theorem does not supply any of
its input estimates; it prevents the regularization and transverse errors from
being silently absorbed into `V∼L`. -/
theorem projectedVariance_growth_sandwich
    {M Mreg P Preg V L c₀ C₀ δ ε C₁ C₂ : ℝ}
    (hraw : c₀ * L - C₀ ≤ M)
    (htrans : 4 * M - δ ≤ P)
    (hregclose : P - ε ≤ Preg)
    (hident : Preg = 2 * V)
    (htransupper : Preg ≤ 4 * Mreg)
    (hreg : Mreg ≤ C₁ * L + C₂) :
    2 * c₀ * L - (2 * C₀ + (δ + ε) / 2) ≤ V ∧
      V ≤ 2 * C₁ * L + 2 * C₂ := by
  constructor <;> nlinarith

/-- The same assembly with `L=log(R'/R)`, matching the notation of `celwide`.
All premises are named separately because they come from different parts of
the paper (circuits, transverse spectral integration and regularization). -/
theorem projectedVariance_growth_sandwich_natural_log
    {M Mreg P Preg V R R' c₀ C₀ δ ε C₁ C₂ : ℝ}
    (hraw : c₀ * Real.log (R' / R) - C₀ ≤ M)
    (htrans : 4 * M - δ ≤ P)
    (hregclose : P - ε ≤ Preg)
    (hident : Preg = 2 * V)
    (htransupper : Preg ≤ 4 * Mreg)
    (hreg : Mreg ≤ C₁ * Real.log (R' / R) + C₂) :
    2 * c₀ * Real.log (R' / R) - (2 * C₀ + (δ + ε) / 2) ≤ V ∧
      V ≤ 2 * C₁ * Real.log (R' / R) + 2 * C₂ := by
  exact projectedVariance_growth_sandwich hraw htrans hregclose hident
    htransupper hreg

end WideConditionalAssembly

end WideInterval
end SquareIce
