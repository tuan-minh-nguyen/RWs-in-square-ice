import SquareIce.Analysis.Comparison.TrialSymmetryEnergy

/-! # The energy of arbitrary planar trial data -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

open MeasureTheory Set InnerProductSpace
open scoped BigOperators ENNReal NNReal InnerProductSpace InnerProduct

namespace SquareIce.Analysis.RealPlanarRadiusSpectral.TrialSymmetry

open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Perturbation
open SquareIce.Components SquareIce.TorusLimit
open SquareIce.InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open PhaseAugmented.StreamResolvent.ResolventDefect O2StationaryComparison
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.CelisoReflection SquareIce.CelisoTranspose CelisoTranspose.BandResponse
open SquareIce.CelisoReflection.GridTranspose SquareIce.CelisoReflection.GridReflection
open SquareIce.FiniteCell.Grid
open NonperiodicWalkEnergy O2AveragingWeights O2ActualBandLowFrequency RealRadiusCutoffSpectral
open O3CelwideScalarTrial O3CelwideSmoothCutoff O3WideCorrectorMacroMoments

noncomputable section

variable {D : StationaryModel} {L : ℕ}
variable (D : StationaryModel) (U : Rect) (b n l : ℕ) (s : ℝ)

theorem E_integral (p : Fin 2 → ℝ) :
    (∫ ω, ‖E U s p ω‖ ^ 2 ∂law D) =
      ((p 0) ^ 2 + (p 1) ^ 2) * (∫ ω, ‖E U s ![1,0] ω‖ ^ 2 ∂law D) := by
  simp only [E, norm_smul, mul_pow, constantField_norm_sq, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_one, integral_const,
    probReal_univ, one_smul]
  ring

theorem X_pair (v u : phaseH D) (p : Fin 2 → ℝ) :
    ∀ᵐ ω ∂law D, X D U b s ((p 0 : ℂ) • v + (p 1 : ℂ) • u) ω =
      p 0 • X D U b s v ω + p 1 • X D U b s u ω := by
  filter_upwards [field_add v u (p 0) (p 1)] with ω h
  unfold X potentialGradient
  rw [h, gradient_pair]
  module

theorem Y_pair (w u : phaseH D) (p : Fin 2 → ℝ) :
    ∀ᵐ ω ∂law D, Y D U b n l s ((p 0 : ℂ) • w + (p 1 : ℂ) • u) p ω =
      p 0 • Y D U b n l s w ![1,0] ω + p 1 • Y D U b n l s u ![0,1] ω := by
  filter_upwards [field_add w u (p 0) (p 1)] with ω h
  unfold Y E potentialCurl
  rw [h, curl_pair, constant_pair U p]
  simp only [map_smul, map_add]
  module

theorem Z_pair (v u : phaseH D) (p : Fin 2 → ℝ) :
    ∀ᵐ ω ∂law D, Z D U b n l s ((p 0 : ℂ) • v + (p 1 : ℂ) • u) p ω =
      p 0 • Z D U b n l s v ![1,0] ω + p 1 • Z D U b n l s u ![0,1] ω := by
  filter_upwards [X_pair D U b s v u p] with ω h
  unfold Z
  rw [h, constant_pair U p]
  simp only [map_smul, map_add]
  module

theorem integral_axes {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X A B : Ω → V}
    (hA : MemLp A 2 (law D)) (hB : MemLp B 2 (law D))
    (ha : (∫ ω, ‖A ω‖ ^ 2 ∂law D) = ∫ ω, ‖B ω‖ ^ 2 ∂law D)
    (hab : (∫ ω, inner ℝ (A ω) (B ω) ∂law D) = 0) (p : Fin 2 → ℝ)
    (hX : ∀ᵐ ω ∂law D, X ω = p 0 • A ω + p 1 • B ω) :
    (∫ ω, ‖X ω‖ ^ 2 ∂law D) = ((p 0) ^ 2 + (p 1) ^ 2) * ∫ ω, ‖A ω‖ ^ 2 ∂law D := by
  change X =ᵐ[law D] (fun ω => p 0 • A ω + p 1 • B ω) at hX
  refine (integral_congr_ae (hX.fun_comp fun x => ‖x‖ ^ 2)).trans ?_
  simp only [Function.comp_apply]
  rw [norm_pair_integral hA hB hab, ← ha, add_mul]

theorem integral_energy {F J A B : Ω → EdgeField U} {g : Ω → Face U → ℝ}
    (hA : MemLp A 2 (law D)) (hB : MemLp B 2 (law D))
    (hF : ∀ ω, F ω = A ω)
    (hJ : ∀ ω, J ω - streamOperator U (g ω) (F ω) = B ω) :
    (∫ ω, streamEnergy s (streamOperator U (g ω)) (F ω) (J ω) ∂law D) =
      s * (∫ ω, ‖A ω‖ ^ 2 ∂law D) + s⁻¹ * (∫ ω, ‖B ω‖ ^ 2 ∂law D) := by
  simp_rw [streamEnergy, hJ, hF]
  rw [integral_add ((hA.integrable_norm_pow' (p := 2)).const_mul _)
    ((hB.integrable_norm_pow' (p := 2)).const_mul _), integral_const_mul, integral_const_mul]

end
end SquareIce.Analysis.RealPlanarRadiusSpectral.TrialSymmetry
namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open TrialSymmetry

open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Perturbation
open SquareIce.Components SquareIce.TorusLimit
open SquareIce.InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open PhaseAugmented.StreamResolvent.ResolventDefect O2StationaryComparison
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.CelisoReflection SquareIce.CelisoTranspose CelisoTranspose.BandResponse
open SquareIce.CelisoReflection.GridTranspose SquareIce.CelisoReflection.GridReflection
open SquareIce.FiniteCell.Grid
open NonperiodicWalkEnergy O2AveragingWeights O2ActualBandLowFrequency RealRadiusCutoffSpectral
open O3CelwideScalarTrial O3CelwideSmoothCutoff O3WideCorrectorMacroMoments

noncomputable section

/-- Reversal removes the mixed primal and flux terms. Reflection removes
the mixed terms between the two axes, and transposition identifies the
two diagonal entries of each block. -/
theorem integral_planar_trial_eq_pure (plane : E1.BalancedPlaneLimit)
    (a n m l : ℕ) {L : ℕ} (hL : 0 < L) (b : ℕ) {μ : ℝ} (hμ : 0 < μ) (s : ℝ) :
    let D := plane.model
    let U := smallSquare L hL
    let ψ := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
      weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
    let g := stationaryFaceRestriction D U (dyadicInterval D n l)
    let t := (Real.sqrt s)⁻¹
    let v (q : Fin 2 → ℝ) := comparisonV D 2 μ ψ (q 0) (q 1)
    let w (p : Fin 2 → ℝ) := comparisonW D 2 μ ψ (p 0) (p 1)
    let f (q : Fin 2 → ℝ) (ω : Ω) := smoothCutoffGradient U b (fun z => spatialReal D (v q) z ω)
    let j (p : Fin 2 → ℝ) (ω : Ω) := smoothCutoffCurl U b (fun z => spatialReal D (w p) z ω)
    let e := constantField U ![1, 0]
    ∀ p q : Fin 2 → ℝ,
    (∫ ω, streamEnergy s (streamOperator U (g ω))
      (t • constantField U p + t • (s⁻¹ • f q ω))
      (Real.sqrt s • constantField U q + t • j p ω) ∂law D) =
      ((p 0) ^ 2 + (p 1) ^ 2) * (∫ ω, streamEnergy s (streamOperator U (g ω))
        (t • e) (t • j ![1, 0] ω) ∂law D) +
      ((q 0) ^ 2 + (q 1) ^ 2) * (∫ ω, streamEnergy s (streamOperator U (g ω))
        (t • (s⁻¹ • f ![1, 0] ω)) (Real.sqrt s • e) ∂law D) := by
  intro D U ψ g t v w f j e p q
  let v₁ := comparisonV D 2 μ ψ 1 0
  let v₂ := comparisonV D 2 μ ψ 0 1
  let w₁ := comparisonW D 2 μ ψ 1 0
  let w₂ := comparisonW D 2 μ ψ 0 1
  let A := E U s p
  let B := X D U b s (v q)
  let C := Y D U b n l s (w p) p
  let H := Z D U b n l s (v q) q
  let B₁ := X D U b s v₁
  let B₂ := X D U b s v₂
  let C₁ := Y D U b n l s w₁ ![1,0]
  let C₂ := Y D U b n l s w₂ ![0,1]
  let H₁ := Z D U b n l s v₁ ![1,0]
  let H₂ := Z D U b n l s v₂ ![0,1]
  have hA : MemLp A 2 (law D) := memLp_const _
  have hB := mem_X D U b s (v q)
  have hC := mem_Y D U b n l s (w p) p
  have hH := mem_Z D U b n l s (v q) q
  obtain ⟨h₁, h₂⟩ := integral_sign_cross plane U b n l s p q (v := v q) (w := w p)
    (reverse_potentials plane hμ a n m (q 0) (q 1)).1 (reverse_potentials plane hμ a n m (p 0) (p 1)).2
  obtain ⟨hv, hw, hw'⟩ := transpose_potentials plane hμ a n m
  obtain ⟨hu, hu', hr, hr'⟩ := reflect_potentials plane hμ a n m
  obtain ⟨hB', hC', hH', hc⟩ := integral_axis_equal plane hL b n l s hv hw hw' hr hr'
  obtain ⟨hb, hh⟩ := integral_flux_cross plane U b n l s hu hu'
  let M (G : Ω → EdgeField U) := ∫ ω, ‖G ω‖ ^ 2 ∂law D
  have hb₀ : M B = ((q 0) ^ 2 + (q 1) ^ 2) * M B₁ := by
    refine integral_axes D (mem_X D U b s v₁) (mem_X D U b s v₂) hB' hb q ?_
    unfold B v
    rw [comparisonV_pair]
    exact X_pair D U b s v₁ v₂ q
  have hc₀ : M C = ((p 0) ^ 2 + (p 1) ^ 2) * M C₁ := by
    refine integral_axes D (mem_Y D U b n l s w₁ ![1,0]) (mem_Y D U b n l s w₂ ![0,1]) hC' hc p ?_
    unfold C w
    rw [comparisonW_pair]
    exact Y_pair D U b n l s w₁ w₂ p
  have hh₀ : M H = ((q 0) ^ 2 + (q 1) ^ 2) * M H₁ := by
    refine integral_axes D (mem_Z D U b n l s v₁ ![1,0]) (mem_Z D U b n l s v₂ ![0,1]) hH' hh q ?_
    unfold H v
    rw [comparisonV_pair]
    exact Z_pair D U b n l s v₁ v₂ q
  have he : M A = ((p 0) ^ 2 + (p 1) ^ 2) * M (E U s ![1,0]) := E_integral D U s p
  have hfull :
      (∫ ω, streamEnergy s (streamOperator U (g ω))
        (t • constantField U p + t • (s⁻¹ • f q ω))
        (Real.sqrt s • constantField U q + t • j p ω) ∂law D) =
        s * (M A + M B) + s⁻¹ * (M C + M H) := by
    have hmem : MemLp (fun ω => A ω + B ω) 2 (law D) := hA.add hB
    have hmem' : MemLp (fun ω => C ω + H ω) 2 (law D) := hC.add hH
    refine (integral_energy D U s (g := g) hmem hmem' (fun _ => rfl) ?_).trans ?_
    · intro ω
      change Real.sqrt s • constantField U q + t • j p ω - streamOperator U (g ω) (A ω + B ω) =
        (t • j p ω - streamOperator U (g ω) (A ω)) +
        (Real.sqrt s • constantField U q - streamOperator U (g ω) (B ω))
      rw [map_add]
      abel
    · exact congrArg₂ (· + ·) (congrArg (s * ·) h₁) (congrArg (s⁻¹ * ·) h₂)
  have hpr :
      (∫ ω, streamEnergy s (streamOperator U (g ω))
        (t • e) (t • j ![1,0] ω) ∂law D) =
      s * M (E U s ![1,0]) + s⁻¹ * M C₁ := by
    have hc₁ : MemLp C₁ 2 (law D) := mem_Y _ _ _ _ _ _ _ _
    have he₁ : MemLp (E U s ![1,0]) 2 (law D) := memLp_const _
    have hwe : w ![1,0] = w₁ := by simp only [w, w₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_one, Complex.ofReal_zero]
    dsimp only [j]
    rw [hwe]
    exact integral_energy D U s he₁ hc₁ (fun _ => rfl) (fun _ => rfl)
  have hfl :
      (∫ ω, streamEnergy s (streamOperator U (g ω))
        (t • (s⁻¹ • f ![1,0] ω)) (Real.sqrt s • e) ∂law D) =
      s * M B₁ + s⁻¹ * M H₁ := by
    have hb₁ : MemLp B₁ 2 (law D) := mem_X _ _ _ _ _
    have hh₁ : MemLp H₁ 2 (law D) := mem_Z _ _ _ _ _ _ _ _
    have hve : v ![1,0] = v₁ := by simp only [v, v₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_one, Complex.ofReal_zero]
    dsimp only [f]
    rw [hve]
    exact integral_energy D U s hb₁ hh₁ (fun _ => rfl) (fun _ => rfl)
  rw [hfull, hpr, hfl, he, hb₀, hc₀, hh₀]
  ring

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
