import SquareIce.Analysis.Comparison.LongCutoffComparison

/-! # The two scalar trial energies after replacing the core stream -/

set_option autoImplicit false

open MeasureTheory InnerProductSpace
open scoped ENNReal InnerProductSpace InnerProduct

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.FiniteCell.Perturbation
open SquareIce.InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open PhaseAugmented.StreamResolvent.O2StationaryComparison
open PhaseAugmented.StreamResolvent.O2ForwardProjection
open SquareIce.Analysis.O3CelwideScalarTrial O3CelwideScalarRealInput
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport

noncomputable section

theorem norm_streamCurrentOne_le (D : StationaryModel) (ψ : phaseH D) :
    ‖streamCurrentOne D ψ‖ ≤ 2 * ‖ψ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, streamCurrentOne_zero, streamCurrentOne_one,
    norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    _ ≤ ‖ψ‖ + ‖phaseTranslate D (-step 0) ψ‖ := norm_add_le _ _
    _ = _ := by
      change ‖ψ‖ + ‖translateLp D 2 (-step 0) ψ‖ = _
      rw [norm_translateLp, two_mul]

private theorem streamCurrentOne_sub (D : StationaryModel) (u v : phaseH D) :
    streamCurrentOne D (u - v) = streamCurrentOne D u - streamCurrentOne D v := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change streamCurrentOne D (u - v) 0 = streamCurrentOne D u 0 - streamCurrentOne D v 0
    simp only [streamCurrentOne_zero, sub_zero]
  · change streamCurrentOne D (u - v) 1 = streamCurrentOne D u 1 - streamCurrentOne D v 1
    simp only [streamCurrentOne_one, map_sub]
    abel

/-- Upper bounds for the pure primal and pure flux scalar trials at the
actual finite-cell stream. The upper radius interval contributes only its
second moment to the primal bound and no linear term to the flux bound. -/
theorem integral_cutoffTrial_pureEnergies_le
    (D : StationaryModel) (U : Rect) (a : ℕ) {μ s : ℝ} (hs : 0 < s)
    (ψ ψfull ψtail : phaseH D) (hψ : AeReal D ψ) (hfull : AeReal D ψfull)
    (htail : AeReal D ψtail) {εf εj Q : ℝ} (hεf : 0 ≤ εf) (hεj : 0 ≤ εj) :
    let Y := streamCurrentOne D ψ
    let P := (forwardGradient D).range.topologicalClosure.starProjection Y
    let T := streamCurrentOne D ψtail
    let V := ‖P‖ ^ 2
    let H := 4 * ‖ψtail‖ ^ 2
    let E := Real.sqrt (4 * ‖ψfull‖ ^ 2 / (U.m : ℝ)) + 2 * ‖ψfull - ψ - ψtail‖
    let v := comparisonV D 2 μ ψ 1 0
    let w := comparisonW D 2 μ ψ 1 0
    let f (ω : Ω) := smoothCutoffGradient U a (fun z => spatialReal D v z ω)
    let j (ω : Ω) := smoothCutoffCurl U a (fun z => spatialReal D w z ω)
    let e := constantField U ![1, 0]
    let g := stationaryFaceRestriction D U ψfull
    ⟪T, P⟫_ℂ = 0 →
    (∫ ω, ‖f ω - stationaryRestriction D U (-P) ω‖ ^ 2 ∂law D) ≤ εf ^ 2 →
    (∫ ω, ‖j ω - stationaryRestriction D U (Y - P) ω‖ ^ 2 ∂law D) ≤ εj ^ 2 →
    MemLp (fun ω => streamOperator U (g ω) (f ω)) 2 (law D) →
    (∫ ω, ‖streamOperator U (g ω) (f ω)‖ ^ 2 ∂law D) ≤ Q →
    (∫ ω, streamEnergy s (streamOperator U (g ω)) ((Real.sqrt s)⁻¹ • e)
      ((Real.sqrt s)⁻¹ • j ω) ∂law D) ≤
        1 + V / s ^ 2 + (H + 2 * (E + εj) * Real.sqrt (V + H) + (E + εj) ^ 2) / s ^ 2 ∧
    (∫ ω, streamEnergy s (streamOperator U (g ω)) ((Real.sqrt s)⁻¹ • (s⁻¹ • f ω))
      (Real.sqrt s • e) ∂law D) ≤
        (1 + V / s ^ 2)⁻¹ +
          ((E + εf) ^ 2 + 2 * (E + εf) * (E + ‖Y - P‖ + 2 * ‖ψtail‖ + Real.sqrt V)) / s ^ 2 +
          Q / s ^ 4 := by
  intro Y P T V H E v w f j e g hTP hf hj hK hQ
  let R := stationaryRestrictionLp D U
  let P₂ := R P
  let Y₂ := R Y
  let T₂ := R T
  have hP (i : Fin 2) : AeReal D (P i) := aeReal_forwardProjection_streamCurrentOne hψ i
  have hV : ‖P₂‖ ^ 2 = V := norm_sq_stationaryRestrictionLp D U P hP
  have hH : ‖T₂‖ ^ 2 ≤ H := by
    rw [norm_sq_stationaryRestrictionLp D U T (aeReal_streamCurrentOne htail)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_streamCurrentOne_le D ψtail) 2).trans_eq (by ring)
  have hPT : inner ℝ P₂ T₂ = 0 := by
    have he := inner_stationaryRestrictionLp D U T P (aeReal_streamCurrentOne htail)
    rw [hTP, Complex.zero_re] at he
    exact (real_inner_comm T₂ P₂).trans he
  have hPY : inner ℝ P₂ (Y₂ - P₂) = 0 := by
    change inner ℝ (R P) (R Y - R P) = 0
    rw [← map_sub, inner_stationaryRestrictionLp D U P (Y - P) hP]
    let K := (forwardGradient D).range.topologicalClosure
    have h : ⟪Y - P, P⟫_ℂ = 0 := K.starProjection_inner_eq_zero Y P (by dsimp [P, K]; simp)
    rw [← inner_conj_symm, h, map_zero, Complex.zero_re]
  let G (ω : Ω) := streamOperator U (g ω) e
  let hG := memLp_streamOperator_stationaryFace_first D U ψfull
  let G₂ := hG.toLp G
  let A₂ := G₂ - (Y₂ + T₂)
  have hE₀ : 0 ≤ E := by dsimp only [E]; positivity
  have hE : ‖A₂‖ ≤ E := by
    have he : A₂ = G₂ - R (streamCurrentOne D ψfull) +
        R (streamCurrentOne D (ψfull - ψ - ψtail)) := by
      dsimp only [A₂, Y₂, T₂, Y, T]
      simp only [streamCurrentOne_sub, map_sub]
      abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact Real.le_sqrt_of_sq_le (norm_sq_streamOperator_stationaryFace_first_sub_le D U ψfull)
    · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
      rw [norm_sq_stationaryRestrictionLp D U _ (aeReal_streamCurrentOne ((hfull.sub hψ).sub htail))]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_streamCurrentOne_le D _) 2
  have hf₂ : MemLp f 2 (law D) := memLp_edgeField_two_of_coordinates U f
    (memLp_smoothCutoffGradient_apply D U a v)
  have hj₂ : MemLp j 2 (law D) := memLp_edgeField_two_of_coordinates U j
    (memLp_smoothCutoffCurl_apply D U a w)
  have error {X : Ω → EdgeField U} (hX : MemLp X 2 (law D))
      (Z : PiLp 2 (fun _ : Fin 2 => phaseH D)) {ε : ℝ} (hε : 0 ≤ ε)
      (h : (∫ ω, ‖X ω - stationaryRestriction D U Z ω‖ ^ 2 ∂law D) ≤ ε ^ 2) :
      ‖hX.toLp X - R Z‖ ≤ ε := by
    have hZ := memLp_stationaryRestriction D U Z
    change (∫ ω, ‖(X - stationaryRestriction D U Z) ω‖ ^ 2 ∂law D) ≤ ε ^ 2 at h
    rw [integral_norm_sq_eq_norm_toLp_sq (hX.sub hZ), MemLp.toLp_sub hX hZ] at h
    exact (sq_le_sq₀ (norm_nonneg _) hε).1 h
  have hfa := error hf₂ (-P) hεf hf
  have hja := error hj₂ (Y - P) hεj hj
  change ‖hf₂.toLp f - R (-P)‖ ≤ _ at hfa
  change ‖hj₂.toLp j - R (Y - P)‖ ≤ _ at hja
  rw [map_neg, sub_neg_eq_add] at hfa
  rw [map_sub] at hja
  have he : ‖e‖ ^ 2 = 1 := by
    rw [constantField_norm_sq]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hres : MemLp (fun ω => j ω - streamOperator U (g ω) e) 2 (law D) := hj₂.sub hG
  have hPrimal : ‖hres.toLp _ + (P₂ + T₂)‖ ≤ E + εj := by
    have hh : hres.toLp _ + (P₂ + T₂) = (hj₂.toLp j - (Y₂ - P₂)) - A₂ := by
      change (hj₂.sub hG).toLp (j - G) + (P₂ + T₂) = _
      rw [MemLp.toLp_sub hj₂ hG]
      dsimp only [A₂, G₂]
      abel
    rw [hh]
    exact (norm_sub_le _ _).trans ((add_le_add hja hE).trans_eq (add_comm _ _))
  refine ⟨integral_streamEnergy_purePrimal_le U g e j he hs hres P₂ T₂ hPT
    hV hH (add_nonneg hE₀ hεj) hPrimal, ?_⟩
  let B := E + ‖Y - P‖ + 2 * ‖ψtail‖
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hz : G₂ - P₂ = (A₂ + R (Y - P)) + T₂ := by
    rw [map_sub]
    dsimp only [A₂, R, Y₂, P₂]
    abel
  have hsize : ‖G₂ - P₂‖ ≤ B := by
    rw [hz]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hE ?_)) ?_)
    · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      rw [norm_sq_stationaryRestrictionLp D U _ (fun i => by
        simp only [PiLp.sub_apply]
        exact (aeReal_streamCurrentOne hψ i).sub (hP i))]
    · exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (hH.trans_eq (by dsimp [H]; ring))
  have horth : |inner ℝ P₂ (G₂ - P₂)| ≤ (E + εf) * ‖P₂‖ := by
    rw [hz, inner_add_right, inner_add_right, hPT, add_zero, map_sub, hPY, add_zero]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hE.trans (le_add_of_nonneg_right hεf))
        (norm_nonneg _)).trans_eq (mul_comm _ _))
  exact integral_streamEnergy_pureFlux_le U g e f he hs hf₂ hG hK P₂ hV hB
    (add_nonneg hE₀ hεf) (hfa.trans (le_add_of_nonneg_left hE₀)) hsize horth hQ

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
