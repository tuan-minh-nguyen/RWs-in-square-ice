import SquareIce.Analysis.PlanarLongScalarComparison
import SquareIce.Analysis.CellScaleIteration

/-! # Uniform scalar comparison at the long-interval scales -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Set InnerProductSpace
open scoped BigOperators ENNReal NNReal InnerProduct

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Perturbation
open SquareIce.Components SquareIce.TorusLimit CelisoTranspose
open SquareIce.InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open PhaseAugmented.FinitePVector
open PhaseAugmented.StreamResolvent.O2ForwardProjection
open PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open PhaseAugmented.StreamResolvent.O2HodgeProjection
open PhaseAugmented.StreamResolvent.O2StationaryComparison
open ComponentBandBridge ComponentBandBridge.RealRadiusCutoff ComponentBandBridge.RealPlanarRadiusCutoff
open ComponentBandBridge.CompatibleO1.CoherentConsumer
open NonperiodicWalkEnergy O2AveragingWeights O2ActualBandLowFrequency RealRadiusCutoffSpectral
open SquareIce.Analysis.O3CelwideScalarTrial O3CelwideScalarRealInput

noncomputable section

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

open SquareIce.FiniteCell.ScaleIteration
open Real

private theorem exists_long_scalar_error_bounds
    {K C C₀ B : ℝ} (hK : 1 ≤ K) (hC : 0 < C) (hC₀ : 0 < C₀) (hB : 0 ≤ B) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ {s h V L w M I A u v u₄ v₄ t r : ℝ},
        1 ≤ s → 1 ≤ log s → 1 ≤ h → h ≤ 2 * s ^ 2 → V ≤ K * h →
        s ^ 4 ≤ L → 0 ≤ w → w / L ≤ (s ^ 4)⁻¹ → 0 ≤ M → M ≤ (s ^ 4)⁻¹ →
        0 ≤ I → I ≤ 144 → 0 ≤ A → A ≤ B →
        0 ≤ u → u ≤ C * sqrt (K * h) → 0 ≤ v → v ≤ C * sqrt (K * h) →
        0 ≤ u₄ → u₄ ≤ C * sqrt (K * h) → 0 ≤ v₄ → v₄ ≤ C * sqrt (K * h) →
        0 ≤ t → t ≤ C * sqrt (K * log s) → 0 ≤ r → r ≤ C / s →
        let H := 4 * t ^ 2
        let E := sqrt (4 * v ^ 2 / L) + 2 * r
        let ε := sqrt (C₀ * w * (2 * L + 1) / L ^ 2 * (1 + I) * u ^ 2 + 5184 * M * u ^ 2)
        let Q := 8 * v₄ ^ 2 * (A * u₄) ^ 2
        (H + 2 * (E + ε) * sqrt (V + H) + (E + ε) ^ 2) / s ^ 2 ≤
          C' * (log s / s ^ 2 + h ^ 2 / s ^ 4) ∧
        ((E + ε) ^ 2 + 2 * (E + ε) * (E + 2 * u + 2 * t + sqrt V)) / s ^ 2 + Q / s ^ 4 ≤
          C' * (log s / s ^ 2 + h ^ 2 / s ^ 4) := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let D := 2 * C * K
  let J := (4 + sqrt (435 * C₀ + 5184)) * D
  let P := 4 * C ^ 2 * K
  let Q₀ := 8 * C ^ 2 * K * (B ^ 2 * C ^ 2 * K)
  let T := K + D + J + P + Q₀
  have hD : 0 < D := by dsimp [D]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ₀ : 0 ≤ Q₀ := by dsimp [Q₀]; positivity
  have hKT : K ≤ T := by dsimp [T]; linarith only [hD, hJ, hP, hQ₀]
  have hDT : D ≤ T := by dsimp [T]; linarith only [hK₀, hJ, hP, hQ₀]
  have hJT : J ≤ T := by dsimp [T]; linarith only [hK₀, hD, hP, hQ₀]
  have hPT : P ≤ T := by dsimp [T]; linarith only [hK₀, hD, hJ, hQ₀]
  have hQT : Q₀ ≤ T := by dsimp [T]; linarith only [hK₀, hD, hJ, hP]
  have hT : 1 ≤ T := hK.trans hKT
  have hT₀ : 0 < T := hK₀.trans_le hKT
  refine ⟨20 * T ^ 2 + T, by positivity, ?_⟩
  intro s h V L w M I A u v u₄ v₄ t r hs hlog hh hhs hV hL hw hw' hM hM' hI hI' hA hA'
    hu hu' hv hv' hu₄ hu₄' hv₄ hv₄' ht ht' hr hr' H E ε Q
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have hlog₀ : 0 < log s := zero_lt_one.trans_le hlog
  have hlog' : log s ≤ 2 * s ^ 2 := by
    nlinarith only [log_le_sub_one_of_pos hs₀, sq_nonneg (s - 1), hs]
  have hroot (x : ℝ) (hx : x ≤ 2 * s ^ 2) : sqrt (K * x) ≤ 2 * K * s := by
    apply sqrt_le_iff.2
    refine ⟨by positivity, (mul_le_mul_of_nonneg_left hx hK₀.le).trans ?_⟩
    have hk : K ≤ K ^ 2 := by nlinarith only [hK]
    nlinarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg s), mul_nonneg hK₀.le (sq_nonneg s)]
  have hmul (x : ℝ) (hx : x ≤ 2 * s ^ 2) : C * sqrt (K * x) ≤ D * s := by
    exact (mul_le_mul_of_nonneg_left (hroot x hx) hC.le).trans_eq (by dsimp [D]; ring)
  have huD := hu'.trans (hmul h hhs)
  have hvD := hv'.trans (hmul h hhs)
  have htD := ht'.trans (hmul _ hlog')
  have hrD : r ≤ D / s := by
    apply hr'.trans
    apply div_le_div_of_nonneg_right _ hs₀.le
    dsimp [D]
    nlinarith only [hC, hK]
  have he : E + ε ≤ T / s :=
    (long_scalar_replacement_error_le hs hL hD.le hC₀.le hw hw' hM hM' hI hI' hu huD hv hvD hrD).trans
      (div_le_div_of_nonneg_right hJT hs₀.le)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hε : 0 ≤ ε := sqrt_nonneg _
  have hET : E ≤ T * s :=
    ((le_add_of_nonneg_right hε).trans he).trans
      ((div_le_self hT₀.le hs).trans (le_mul_of_one_le_right hT₀.le hs))
  have hH : H ≤ T * log s := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hPT hlog₀.le)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' 2) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
    dsimp [P]
    rw [mul_pow, sq_sqrt (by positivity : 0 ≤ K * log s)]
    ring
  have hQ : Q ≤ T * h ^ 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hQT (sq_nonneg _))
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv₄ hv₄' 2) (by norm_num : (0 : ℝ) ≤ 8)
    have h₂ := pow_le_pow_left₀ (mul_nonneg hA hu₄) (mul_le_mul hA' hu₄' hu₄ hB) 2
    refine (mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)).trans_eq ?_
    dsimp [Q₀]
    simp only [mul_pow, sq_sqrt (by positivity : 0 ≤ K * h)]
    ring
  have hVT : V ≤ 2 * T * s ^ 2 :=
    (hV.trans (mul_le_mul hKT hhs hh₀.le hT₀.le)).trans_eq (by ring)
  have hrootV : sqrt V ≤ 2 * T * s :=
    ((sqrt_le_sqrt hV).trans (hroot h hhs)).trans (by gcongr)
  have hDTs := mul_le_mul_of_nonneg_right hDT hs₀.le
  have hsum : E + 2 * u + 2 * t + sqrt V ≤ 8 * T * s := by
    linarith only [hET, huD, htD, hDTs, hrootV, mul_nonneg hT₀.le hs₀.le]
  exact long_scalar_trial_error_le hT hs hlog hVT hH (add_nonneg hE hε) he hsum hQ

/-- At the cutoff width and mass of Proposition 6.2, both pure scalar
energies have error of order $\log s/s^2+h^2/s^4$, uniformly in the
dyadic interval and the size of the square. -/
theorem exists_integral_planar_cutoffTrial_scalar_bounds
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : TorusLimit.O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (a : ℕ) (ha : 1 ≤ a) (hap : 16 ≤ (a : ℝ) * S.beta)
    (ht : MeasurePreserving transposeEnvironment D.π D.π) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧
      ∀ {n m l : ℕ}, N ≤ n → n ≤ m → m ≤ l →
      ∀ {L b : ℕ} (hL : 0 < L), 0 < b → ∀ {μ s h : ℝ},
        0 < μ → 1 ≤ s → 1 ≤ log s → s ≤ (n : ℝ) → 1 ≤ h → h ≤ 2 * s ^ 2 →
        2 + ((l - n : ℕ) : ℝ) ≤ K * h → 2 + ((l - m : ℕ) : ℝ) ≤ K * log s →
        s ^ 4 ≤ (L : ℝ) → μ * ((2 : ℝ) ^ m) ^ 2 ≤ (s ^ 4)⁻¹ →
        ((3 * b + 3 : ℕ) : ℝ) / L ≤ (s ^ 4)⁻¹ → ((b : ℝ)⁻¹) ^ 2 * μ⁻¹ ≤ 144 →
        let U := smallSquare L hL
        let ψ := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
          weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
        let V := transverseEnergy D ψ / 2
        V ≤ K * h →
        let ψfull := dyadicInterval D n l
        let v := comparisonV D 2 μ ψ 1 0
        let w := comparisonW D 2 μ ψ 1 0
        let f (ω : Ω) := smoothCutoffGradient U b (fun z => spatialReal D v z ω)
        let j (ω : Ω) := smoothCutoffCurl U b (fun z => spatialReal D w z ω)
        let e := constantField U ![1, 0]
        let g := stationaryFaceRestriction D U ψfull
        (∫ ω, streamEnergy s (streamOperator U (g ω)) ((Real.sqrt s)⁻¹ • e)
          ((Real.sqrt s)⁻¹ • j ω) ∂law D) ≤
            1 + V / s ^ 2 + C * (log s / s ^ 2 + h ^ 2 / s ^ 4) ∧
        (∫ ω, streamEnergy s (streamOperator U (g ω)) ((Real.sqrt s)⁻¹ • (s⁻¹ • f ω))
          (Real.sqrt s • e) ∂law D) ≤
            (1 + V / s ^ 2)⁻¹ + C * (log s / s ^ 2 + h ^ 2 / s ^ 4) := by
  let G := ‖(SquareIce.Stream.faceScale : ℂ)⁻¹‖ * streamGradientMassUniformConstant (4 : ℝ≥0)
  let B := G + (8 * sqrt Real.pi) * 12
  have hG : 0 ≤ G := mul_nonneg (norm_nonneg _) (streamGradientMassUniformConstant_nonneg _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨C₀, hC₀, htrials⟩ := exists_integral_planar_cutoffTrial_pureEnergies_le
    hS (ae_finiteComponentAt_of_source S) ht
  obtain ⟨C, hC, N, hN, hnorm⟩ := exists_planar_cutoffTrial_norm_bounds S E hcross hS a ha hap
  obtain ⟨C', hC', herr⟩ := exists_long_scalar_error_bounds hK hC hC₀ hB
  refine ⟨C', hC', N, hN, ?_⟩
  intro n m l hn hnm hml L b hL hb μ s h hμ hs hlog hsn hh hh' hfull htail hL' hM hw hI
    U ψ V hV ψfull v w f j e g
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hA : (sqrt μ)⁻¹ / (b : ℝ) ≤ 12 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [div_pow, inv_pow, sq_sqrt hμ.le, div_eq_mul_inv, mul_comm, ← inv_pow]
    exact hI.trans_eq (by norm_num)
  have hA' : G + (8 * sqrt Real.pi) * (sqrt μ)⁻¹ / b ≤ B := by
    rw [mul_div_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hA (by positivity)) _
  obtain ⟨hu, hu₄, hv, hv₄, ht', hr⟩ := hnorm hn hnm hml
  have hf : 2 + ((m - n : ℕ) : ℝ) ≤ K * h := by
    apply le_trans _ hfull
    gcongr
  have hf' := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hf) hC.le
  have hv' := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hfull) hC.le
  have ht'' := mul_le_mul_of_nonneg_left (sqrt_le_sqrt htail) hC.le
  have hr' := hr.trans (div_le_div_of_nonneg_left hC.le hs₀ hsn)
  have herrors := herr hs hlog hh hh' hV hL' (by positivity) hw (by positivity) hM
    (by positivity) hI (by positivity) hA' (norm_nonneg _) (hu.trans hf') (norm_nonneg _)
    (hv.trans hv') (norm_nonneg _) (hu₄.trans hf') (norm_nonneg _) (hv₄.trans hv')
    (norm_nonneg _) (ht'.trans ht'') (norm_nonneg _) hr'
  have hbound := htrials a n m l hnm hml U b hb hμ hs₀
  have hparea : area U = (L : ℝ) ^ 2 := (pow_two _).symm
  have hpsum : (U.m : ℝ) + U.n + 1 = 2 * (L : ℝ) + 1 := by
    change (L : ℝ) + L + 1 = _
    rw [two_mul]
  dsimp only at hbound
  rw [hparea, hpsum, mul_assoc 5184 μ, add_assoc ((1 + V / s ^ 2)⁻¹)] at hbound
  exact ⟨hbound.1.trans (add_le_add_right herrors.1 _), hbound.2.trans (add_le_add_right herrors.2 _)⟩

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
