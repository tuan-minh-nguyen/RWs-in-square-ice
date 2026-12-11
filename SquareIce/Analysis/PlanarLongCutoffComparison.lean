import SquareIce.Analysis.CellCutoffBoundary
import SquareIce.Analysis.CellScalarTrialEnergy
import SquareIce.Analysis.PlanarLongStationaryComparison

/-! # Finite-cell comparison with the two stationary projections -/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open PhaseAugmented.FinitePVector
open PhaseAugmented.StreamResolvent.O2ForwardProjection
open PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open PhaseAugmented.StreamResolvent.O2HodgeProjection
open PhaseAugmented.StreamResolvent.O2StationaryComparison
open SquareIce.Analysis.O3CelwideScalarTrial O3CelwideScalarRealInput
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport

noncomputable section

private theorem norm_add_sq_le_two {V : Type*} [NormedAddCommGroup V] (x y : V) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith only [sq_nonneg (‖x‖ - ‖y‖)])

private theorem cutoff_to_projection_sq_le {D : StationaryModel} (U : Rect)
    (f : Ω → EdgeField U) (hf : MemLp f 2 (law D))
    (A B : PiLp 2 (fun _ : Fin 2 => phaseH D))
    (hreal : ∀ i, AeReal D ((A - B) i)) {E : ℝ}
    (hcut : (∫ ω, ‖f ω - stationaryRestriction D U A ω‖ ^ 2 ∂law D) ≤ E) :
    (∫ ω, ‖f ω - stationaryRestriction D U B ω‖ ^ 2 ∂law D) ≤ 2 * E + 2 * ‖A - B‖ ^ 2 := by
  let T := stationaryRestrictionLp D U
  let f₂ := hf.toLp f
  have hintegral (Y : PiLp 2 (fun _ : Fin 2 => phaseH D)) :
      (∫ ω, ‖f ω - stationaryRestriction D U Y ω‖ ^ 2 ∂law D) = ‖f₂ - T Y‖ ^ 2 := by
    rw [SquareIce.Analysis.norm_Lp_pow_eq_integral (by decide : 0 < (2 : ℕ))]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, coeFn_stationaryRestrictionLp D U Y, Lp.coeFn_sub f₂ (T Y)]
      with ω h₁ h₂ h₃
    rw [h₃, Pi.sub_apply, h₁]
    change ‖f ω - stationaryRestriction D U Y ω‖ ^ 2 = ‖f ω - (T Y) ω‖ ^ 2
    rw [h₂]
  rw [hintegral A] at hcut
  rw [hintegral B]
  have he : f₂ - T B = (f₂ - T A) + T (A - B) := by rw [map_sub]; abel
  rw [he]
  refine (norm_add_sq_le_two _ _).trans ?_
  rw [norm_sq_stationaryRestrictionLp D U (A - B) hreal]
  linarith only [hcut]

/-- For the first pure direction, the literal cutoff gradient and curl are
close to the negative gradient projection and the complementary current.
The boundary term is explicit and the mass errors use the same stationary
norms as the planar finite-covariance estimate. -/
theorem exists_integral_cutoffComparison_errors_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : StationaryModel) (U : Rect) (a : ℕ), 0 < a →
        ∀ {μ : ℝ}, 0 < μ → ∀ (ψ : phaseH D), AeReal D ψ →
        let Y := streamCurrentOne D ψ
        let P := (forwardGradient D).range.topologicalClosure.starProjection Y
        let v := comparisonV D 2 μ ψ 1 0
        let w := comparisonW D 2 μ ψ 1 0
        let f (ω : Ω) := smoothCutoffGradient U a (fun z => spatialReal D v z ω)
        let j (ω : Ω) := smoothCutoffCurl U a (fun z => spatialReal D w z ω)
        let M := ‖P - forwardGradient D (walkResolvent D 2 μ ((forwardGradient D).adjoint Y))‖ ^ 2 +
          ‖Y - P - curlGradient D w‖ ^ 2
        (∫ ω, ‖f ω - stationaryRestriction D U (-P) ω‖ ^ 2 ∂law D) +
            (∫ ω, ‖j ω - stationaryRestriction D U (Y - P) ω‖ ^ 2 ∂law D) ≤
          C * ((3 * a + 3 : ℕ) : ℝ) * ((U.m : ℝ) + U.n + 1) / area U *
            (1 + ((a : ℝ)⁻¹) ^ 2 * μ⁻¹) * ‖ψ‖ ^ 2 + 2 * M := by
  let A := ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant (2 : ℝ≥0)
  letI : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  let B := 4 + A
  let C := (8 * Real.sqrt Real.pi) ^ 2
  let K := A ^ 2 + B ^ 2 + 2 * C + 1
  have hK : 0 < K := by dsimp [K, C]; positivity
  refine ⟨16 * K, by positivity, ?_⟩
  intro D U a ha μ hμ ψ hψ Y P v w f j M
  have hV (i : Fin 2) : ‖differenceLp D 2 (step i) v‖ ^ 2 ≤ A ^ 2 * ‖ψ‖ ^ 2 := by
    have h := norm_difference_comparisonV_le D (2 : ℝ≥0) (by norm_num) hμ ψ 1 0 i
    simp only [norm_one, norm_zero, add_zero, mul_one] at h
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hW (i : Fin 2) : ‖differenceLp D 2 (-step i) w‖ ^ 2 ≤ B ^ 2 * ‖ψ‖ ^ 2 := by
    have h := norm_difference_comparisonW_le D (2 : ℝ≥0) (by norm_num) hμ ψ 1 0 i
    simp only [norm_one, norm_zero, add_zero, mul_one] at h
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hv : ‖v‖ ^ 2 ≤ C * μ⁻¹ * ‖ψ‖ ^ 2 := by
    have hx := norm_comparisonV_le D 2 hμ ψ 1 0
    simp only [norm_one, norm_zero, add_zero, mul_one] at hx
    refine (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq ?_
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hμ.le]
  have hw : ‖w‖ ^ 2 ≤ C * μ⁻¹ * ‖ψ‖ ^ 2 := by
    have hx := norm_comparisonW_le D 2 hμ ψ 1 0
    simp only [norm_one, norm_zero, add_zero, mul_one] at hx
    refine (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.pi / μ)]
    dsimp only [C]
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  have hvReal : AeReal D v := aeReal_comparisonV hμ hψ (fun i => if i = 0 then 1 else 0)
  have hwReal : AeReal D w := aeReal_comparisonW hμ hψ (fun i => if i = 0 then 1 else 0)
  have hP (i : Fin 2) : AeReal D (P i) := aeReal_forwardProjection_streamCurrentOne hψ i
  have hf : MemLp f 2 (law D) := memLp_edgeField_two_of_coordinates U f
    (memLp_smoothCutoffGradient_apply D U a v)
  have hj : MemLp j 2 (law D) := memLp_edgeField_two_of_coordinates U j
    (memLp_smoothCutoffCurl_apply D U a w)
  let z := 4 * ((3 * a + 3 : ℕ) : ℝ) * ((U.m : ℝ) + U.n + 1) / area U
  have hz : 0 ≤ z := div_nonneg (by positivity) (area_pos U).le
  have hF : (∫ ω, ‖f ω - stationaryRestriction D U (forwardGradient D v) ω‖ ^ 2 ∂law D) ≤
      z * (2 * (A ^ 2 * ‖ψ‖ ^ 2 + ((a : ℝ)⁻¹) ^ 2 * ‖v‖ ^ 2)) := by
    refine (le_of_eq ?_).trans (integral_norm_sq_smoothCutoffGradient_error_le D U ha v
      (by positivity) hV)
    apply integral_congr_ae
    filter_upwards [ae_stationaryRestriction_forwardGradient D U v] with ω hω
    rw [hω]
  have hJ : (∫ ω, ‖j ω - stationaryRestriction D U (curlGradient D w) ω‖ ^ 2 ∂law D) ≤
      z * (2 * (B ^ 2 * ‖ψ‖ ^ 2 + ((a : ℝ)⁻¹) ^ 2 * ‖w‖ ^ 2)) := by
    refine (le_of_eq ?_).trans (integral_norm_sq_smoothCutoffCurl_error_le D U ha w
      (by positivity) hW)
    apply integral_congr_ae
    filter_upwards [ae_stationaryRestriction_curlGradient D U w] with ω hω
    rw [hω]
  have h₁ := cutoff_to_projection_sq_le U f hf (forwardGradient D v) (-P)
    (fun i => by
      simp only [PiLp.sub_apply, PiLp.neg_apply]
      exact (aeReal_forwardGradient hvReal i).sub ((hP i).neg)) hF
  have h₂ := cutoff_to_projection_sq_le U j hj (curlGradient D w) (Y - P)
    (fun i => by
      simp only [PiLp.sub_apply]
      exact (aeReal_curlGradient hwReal i).sub ((aeReal_streamCurrentOne hψ i).sub (hP i))) hJ
  have hv' : v = -walkResolvent D 2 μ ((forwardGradient D).adjoint Y) := by
    rw [show v = comparisonV D 2 μ ψ 1 0 from rfl, comparisonV_eq_neg_resolvent_adjoint]
    simp only [streamCurrent, one_smul, zero_smul, add_zero, Y]
  rw [hv', map_neg, neg_sub_neg, ← hv'] at h₁
  rw [norm_sub_rev (curlGradient D w) (Y - P)] at h₂
  apply (add_le_add h₁ h₂).trans
  have hb : 0 ≤ ((a : ℝ)⁻¹) ^ 2 * μ⁻¹ := by positivity
  have hsum : A ^ 2 + B ^ 2 + 2 * C * (((a : ℝ)⁻¹) ^ 2 * μ⁻¹) ≤
      K * (1 + ((a : ℝ)⁻¹) ^ 2 * μ⁻¹) := by
    dsimp only [K]
    nlinarith only [hb, mul_nonneg (sq_nonneg A) hb, mul_nonneg (sq_nonneg B) hb,
      sq_nonneg C, show 0 ≤ C by dsimp [C]; positivity]
  have hsize := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hsum (sq_nonneg ‖ψ‖)) hz
  have heV := mul_le_mul_of_nonneg_left hv (mul_nonneg hz (sq_nonneg ((a : ℝ)⁻¹)))
  have heW := mul_le_mul_of_nonneg_left hw (mul_nonneg hz (sq_nonneg ((a : ℝ)⁻¹)))
  rw [show 16 * K * ((3 * a + 3 : ℕ) : ℝ) * ((U.m : ℝ) + U.n + 1) / area U =
    4 * K * z by dsimp only [z]; ring]
  dsimp only [M]
  linarith only [hsize, heV, heW]

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
