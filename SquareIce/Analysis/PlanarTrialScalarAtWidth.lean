import SquareIce.Components.O1PhysicalCrossingInterface
import SquareIce.Analysis.PlanarTrialSymmetryScalar
import SquareIce.Analysis.PlanarLongLeading

/-! # The planar scalar comparison at prescribed admissible scales -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

open MeasureTheory Set InnerProductSpace
open scoped BigOperators ENNReal NNReal InnerProduct Matrix Matrix.Norms.L2Operator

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
open SquareIce.FiniteCell.ScaleIteration O2NativeCelwideFixedRatioProbability

noncomputable section

/-- We establish Lemma 6.4 for any intermediate dyadic radius and any
cutoff width satisfying the size estimates in the insertion argument. -/
theorem exists_planar_scalar_at_width
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model)
    (P : ActualUniformDKKLMCircuitInput plane.model)
    (a : ℕ) (ha : 1 ≤ a) (hpower : 16 ≤ (a : ℝ) * S.beta)
    (x B b : ℕ) (hB : 4 ≤ B) (hb : 4 * B + 4 ≤ 2 * b)
    {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ c C M s₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < M ∧ 0 < s₀ ∧
      ∀ {n m l w L : ℕ} {s : ℝ}, ∀ (hL : 0 < L), s₀ ≤ s → 1 ≤ Real.log s →
        let R : ℝ := 2 ^ n
        let R' : ℝ := 2 ^ l
        let h := Real.log (R' / R)
        c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log R → R' / L < 2 * s ^ x →
        M * Real.log s ≤ h → h ≤ 2 * s ^ (7 / 4 : ℝ) →
        n ≤ m → m ≤ l →
        (L : ℝ) / s ^ b / 2 ≤ (2 : ℝ) ^ m → (2 : ℝ) ^ m ≤ (L : ℝ) / s ^ b →
        0 < w → ((3 * w + 3 : ℕ) : ℝ) ≤ (L : ℝ) / s ^ B →
        let μ := (L : ℝ)⁻¹ ^ 2 * s ^ (4 * B)
        ((w : ℝ)⁻¹) ^ 2 * μ⁻¹ ≤ 144 →
        let D := plane.model
        let U := smallSquare L hL
        let ψ := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
          weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
        let V := transverseEnergy D ψ / 2
        c * h ≤ V ∧ V ≤ C * h ∧
        let g := stationaryFaceRestriction D U (dyadicInterval D n l)
        let t := (Real.sqrt s)⁻¹
        let v (q : Fin 2 → ℝ) := comparisonV D 2 μ ψ (q 0) (q 1)
        let u (p : Fin 2 → ℝ) := comparisonW D 2 μ ψ (p 0) (p 1)
        let f (q : Fin 2 → ℝ) (ω : Ω) :=
          smoothCutoffGradient U w (fun z => spatialReal D (v q) z ω)
        let j (p : Fin 2 → ℝ) (ω : Ω) :=
          smoothCutoffCurl U w (fun z => spatialReal D (u p) z ω)
        ∀ p q : Fin 2 → ℝ, ((p 0) ^ 2 + (p 1) ^ 2) + ((q 0) ^ 2 + (q 1) ^ 2) = 1 →
          (∫ ω, streamEnergy s (streamOperator U (g ω))
            (t • constantField U p + t • (s⁻¹ • f q ω))
            (Real.sqrt s • constantField U q + t • j p ω) ∂law D) ≤
          (1 + V / s ^ 2) * ((p 0) ^ 2 + (p 1) ^ 2) +
            (1 + V / s ^ 2)⁻¹ * ((q 0) ^ 2 + (q 1) ^ 2) +
            C * (h ^ 2 / s ^ 4 + Real.log s / s ^ 2) := by
  let E := UnpinnedDKKLM.toCrossingArmTails S
  have hcross := O1PhysicalNesting.CommonPlane.UnpinnedSource.aeInterface S
    (SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.ae_finiteComponentAt_of_source S)
  obtain ⟨c, C₀, hc, hC₀, hlead⟩ :=
    exists_uniform_planar_leading_bounds S E hcross hS P a ha (by linarith only [hpower])
  obtain ⟨s₁, M₁, _, _, hproj⟩ := hlead x b hc₁
  let H := Real.log 4 + (x : ℝ) + b
  let K := max C₀ (max (2 + 1 / Real.log 2) (2 + H / Real.log 2))
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK₁ : 2 + 1 / Real.log 2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : 2 + H / Real.log 2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 1 ≤ K := by linarith only [hK₁, one_div_pos.mpr h₂]
  obtain ⟨C₂, hC₂, N, _, hcmp⟩ :=
    exists_integral_planar_cutoffTrial_scalar_bounds S E hcross hS a ha hpower plane.measurePreserving_transpose hK
  let s₀ := max 12 (max s₁ (max (Real.exp 1) (max (N : ℝ) (((1 + Real.log 2) / c₁) ^ 2))))
  refine ⟨c, max C₀ C₂, max 1 M₁, s₀, hc, hC₀.trans_le (le_max_left _ _),
    zero_lt_one.trans_le (le_max_left _ _), (by norm_num : (0 : ℝ) < 12).trans_le (le_max_left _ _), ?_⟩
  intro n m l w L s hL hs hlog R R' h hscale hratio hlen hlen' hnm hml hm₀ hm₁ hw hwL μ hi D U ψ V
  have hs₁₂ : 12 ≤ s := (le_max_left _ _).trans hs
  have hs₁ : 1 ≤ s := by linarith
  have hs₀ : 0 < s := by linarith
  simp only [s₀, max_le_iff] at hs
  have hlog₀ : 0 ≤ Real.log s := zero_le_one.trans hlog
  have hh : 1 ≤ h := hlog.trans ((le_mul_of_one_le_left hlog₀ (le_max_left _ _)).trans hlen)
  have hpos : 0 ≤ h := zero_le_one.trans hh
  have hn := coeff_le_dyadic_index hc₁ hs₁ hs.2.2.2.2 hscale
  have hN : N ≤ n := by exact_mod_cast hs.2.2.2.1.trans hn
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast hL
  obtain ⟨hV₀, hV₁⟩ := hproj hs.2.1 hlog hL₀ hscale hnm hml hm₀ hratio
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hlog₀).trans hlen)
    (by change h / 2 ≤ h; linarith only [hh]) le_rfl
  have h₄ := Real.log_pos (show (1 : ℝ) < 4 by norm_num)
  have htail : Real.log ((2 : ℝ) ^ l / 2 ^ m) ≤ H * Real.log s := by
    have hq : (2 : ℝ) ^ l / 2 ^ m ≤ 4 * s ^ x * s ^ b := by
      rw [div_le_iff₀ (by positivity)]
      calc
        _ ≤ 2 * s ^ x * (L : ℝ) := (div_lt_iff₀ hL₀).mp hratio |>.le
        _ = 4 * s ^ x * s ^ b * ((L : ℝ) / s ^ b / 2) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hm₀ (by positivity)
    refine (Real.log_le_log (by positivity) hq).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    dsimp only [H]
    linarith only [le_mul_of_one_le_right h₄.le hlog]
  obtain ⟨hsize, hμ, hm, _⟩ := exists_long_trial_width hs₁₂ hB hb hm₁
  have hwidth : ((3 * w + 3 : ℕ) : ℝ) / L ≤ (s ^ 4)⁻¹ := by
    apply (div_le_iff₀ (by positivity : 0 < (L : ℝ))).2
    rw [← div_eq_inv_mul]
    exact hwL.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hs₁ hB))
  have hcount : 2 + ((l - n : ℕ) : ℝ) ≤ K * h := by
    apply (dyadic_count_le (hnm.trans hml) hh (H := 1) (by rw [one_mul])).trans
    exact mul_le_mul_of_nonneg_right hK₁ hpos
  have htcount : 2 + ((l - m : ℕ) : ℝ) ≤ K * Real.log s :=
    (dyadic_count_le hml hlog htail).trans (mul_le_mul_of_nonneg_right hK₂ hlog₀)
  have hlen₂ : h ≤ 2 * s ^ 2 := by
    refine hlen'.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hs₁ (by norm_num)
  have hV := hV₁.trans (mul_le_mul_of_nonneg_right (show C₀ ≤ K from le_max_left _ _) hpos)
  obtain ⟨hpr, hfl⟩ := hcmp hN hnm hml (show 0 < L by positivity) hw hμ hs₁ hlog hn hh
    hlen₂ hcount htcount hsize hm hwidth hi hV
  have herr := mul_le_mul_of_nonneg_right (le_max_right C₀ C₂)
    (show 0 ≤ Real.log s / s ^ 2 + h ^ 2 / s ^ 4 by positivity)
  refine ⟨hV₀, hV₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos), ?_⟩
  intro g t v u f j p q hpq
  have he := integral_planar_trial_eq_pure plane a n m l hL w hμ s p q
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_one] at he
  exact he.le.trans (weighted_trials (by positivity) (by positivity) hpq
    (hpr.trans (add_le_add_right herr _)) (hfl.trans (add_le_add_right herr _)))

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
