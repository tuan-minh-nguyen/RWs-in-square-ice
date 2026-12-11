import SquareIce.Analysis.PlanarLongScalarBounds
import SquareIce.Analysis.PlanarLongCellComparison

/-! # Scalar comparison at the long-interval scales -/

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

private theorem dyadic_count_le {n l : ℕ} (hn : n ≤ l) {t H : ℝ}
    (ht : 1 ≤ t) (hh : Real.log ((2 : ℝ) ^ l / 2 ^ n) ≤ H * t) :
    2 + ((l - n : ℕ) : ℝ) ≤ (2 + H / Real.log 2) * t := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, ← sub_mul] at hh
  rw [Nat.cast_sub hn, add_mul, div_mul_eq_mul_div]
  exact add_le_add (by linarith only [ht]) ((le_div_iff₀ h₂).2 hh)

private theorem coeff_le_dyadic_index {s c₁ : ℝ} {n : ℕ} (hc₁ : 0 < c₁)
    (hs : 1 ≤ s) (hs' : ((1 + Real.log 2) / c₁) ^ 2 ≤ s)
    (hR : c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log ((2 : ℝ) ^ n)) :
    s ≤ (n : ℝ) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₀ : 0 < s := zero_lt_one.trans_le hs
  have h := Real.sqrt_le_sqrt hs'
  rw [Real.sqrt_sq (by positivity)] at h
  have hx := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc₁).1 h) h₀.le
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add h₀, Real.rpow_one,
    ← Real.sqrt_eq_rpow, Real.log_pow] at hR
  apply le_of_mul_le_mul_right _ h₂
  nlinarith only [hR, hx, hs]

private theorem exists_long_trial_width {s L : ℝ} {B D m : ℕ} (hs : 12 ≤ s)
    (hB : 4 ≤ B) (hD : 4 * B + 4 ≤ 2 * D) (hm : (2 : ℝ) ^ m ≤ L / s ^ D) :
    let μ := L⁻¹ ^ 2 * s ^ (4 * B)
    s ^ 4 ≤ L ∧ 0 < μ ∧ μ * ((2 : ℝ) ^ m) ^ 2 ≤ (s ^ 4)⁻¹ ∧
    ∃ b : ℕ, 0 < b ∧ ((3 * b + 3 : ℕ) : ℝ) ≤ L / s ^ B ∧
      ((b : ℝ)⁻¹) ^ 2 * μ⁻¹ ≤ 144 / s ^ (2 * B) := by
  intro μ
  have hs₁ : 1 ≤ s := by linarith
  have hs₀ : 0 < s := by linarith
  have hL : s ^ D ≤ L := by
    simpa only [one_mul] using (le_div_iff₀ (by positivity : 0 < s ^ D)).1
      ((one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hm)
  have hL₀ := lt_of_lt_of_le (by positivity : 0 < s ^ D) hL
  have hLs : 12 * s ^ B ≤ L := by
    calc
      _ ≤ s * s ^ B := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = s ^ (B + 1) := (pow_succ' _ _).symm
      _ ≤ s ^ D := pow_le_pow_right₀ hs₁ (by omega)
      _ ≤ _ := hL
  obtain ⟨b, hb, hw, hi⟩ := exists_long_comparison_cutoff_width hs₁ B hLs
  exact ⟨(pow_le_pow_right₀ hs₁ (by omega : 4 ≤ D)).trans hL, by dsimp [μ]; positivity,
    long_comparison_mass_mul_radius_sq_le hs₁ hL₀ (by positivity) B D 4 hD hm,
    b, hb, hw, hi⟩

/-- We retain the bounds on the width, mass and intermediate radius at
the original exponents for the insertion of the cell correctors. -/
theorem exists_long_planar_scalar_comparison_with_width
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : TorusLimit.O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (P : ActualUniformDKKLMCircuitInput D)
    (ht : MeasurePreserving transposeEnvironment D.π D.π)
    (a : ℕ) (ha : 1 ≤ a) (hpower : 16 ≤ (a : ℝ) * S.beta)
    (x B b : ℕ) (hB : 4 ≤ B) (hb : 4 * B + 4 ≤ 2 * b)
    {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ c C s₀ M₀ : ℝ, 0 < c ∧ 0 < C ∧ 12 ≤ s₀ ∧ 1 ≤ M₀ ∧
      ∀ (k k' n l : ℕ) (s : ℝ), k ≤ k' → s₀ ≤ s →
        let r : ℕ := 3 ^ k
        let L : ℕ := 3 ^ k'
        let R : ℝ := 2 ^ n
        let R' : ℝ := 2 ^ l
        let h := Real.log (R' / R)
        c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log R →
        R / r ≤ 10 * s ^ x → s ^ x ≤ R' / L → R' / L < 2 * s ^ x →
        M₀ * Real.log s ≤ h → h ≤ 2 * s ^ (7 / 4 : ℝ) →
        ∃ m w : ℕ, n ≤ m ∧ m ≤ l ∧
          (L : ℝ) / s ^ b / 2 ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ (L : ℝ) / s ^ b ∧
          0 ≤ Real.log (R' / (2 : ℝ) ^ m) ∧
          Real.log (R' / (2 : ℝ) ^ m) ≤ ((x : ℝ) + b + 2) * Real.log s ∧
          s ≤ (n : ℝ) ∧ 0 < w ∧ ((3 * w + 3 : ℕ) : ℝ) ≤ (L : ℝ) / s ^ B ∧
          let μ := (L : ℝ)⁻¹ ^ 2 * s ^ (4 * B)
          let U := smallSquare L (by positivity)
          let ψ := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
            weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
          let V := transverseEnergy D ψ / 2
          let v := comparisonV D 2 μ ψ 1 0
          let u := comparisonW D 2 μ ψ 1 0
          let f (ω : Ω) := smoothCutoffGradient U w (fun z => spatialReal D v z ω)
          let j (ω : Ω) := smoothCutoffCurl U w (fun z => spatialReal D u z ω)
          let e := constantField U ![1, 0]
          let g := stationaryFaceRestriction D U (dyadicInterval D n l)
          0 < μ ∧ μ ≤ 1 ∧ ((w : ℝ)⁻¹) ^ 2 * μ⁻¹ ≤ 144 / s ^ (2 * B) ∧
          c * h ≤ V ∧ V ≤ C * h ∧
          (∫ ω, streamEnergy s (streamOperator U (g ω)) ((Real.sqrt s)⁻¹ • e)
            ((Real.sqrt s)⁻¹ • j ω) ∂law D) ≤
              1 + V / s ^ 2 + C * (Real.log s / s ^ 2 + h ^ 2 / s ^ 4) ∧
          (∫ ω, streamEnergy s (streamOperator U (g ω)) ((Real.sqrt s)⁻¹ • (s⁻¹ • f ω))
            (Real.sqrt s • e) ∂law D) ≤
              (1 + V / s ^ 2)⁻¹ + C * (Real.log s / s ^ 2 + h ^ 2 / s ^ 4) := by
  obtain ⟨c, C₀, s₁, M₁, hc, hC₀, _, _, hproj⟩ :=
    exists_long_planar_projectedVariance S E hcross hS P ht a ha
      (by linarith only [hpower]) x b hc₁
  let H : ℝ := x + (b : ℝ) + 2
  let K := max C₀ (max (2 + 1 / Real.log 2) (2 + H / Real.log 2))
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK₁ : 2 + 1 / Real.log 2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : 2 + H / Real.log 2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 1 ≤ K := by linarith only [hK₁, one_div_pos.mpr h₂]
  obtain ⟨C₂, hC₂, N, _, hcmp⟩ :=
    exists_integral_planar_cutoffTrial_scalar_bounds S E hcross hS a ha hpower ht hK
  let s₀ := max 12 (max s₁ (max (Real.exp 1) (max (N : ℝ) (((1 + Real.log 2) / c₁) ^ 2))))
  refine ⟨c, max C₀ C₂, s₀, max 1 M₁, hc, hC₀.trans_le (le_max_left _ _),
    le_max_left _ _, le_max_left _ _, ?_⟩
  intro k k' n l s hk hs r L R R' h hscale hratio hL₀ hL₁ hlen hlen'
  have hs₁₂ : 12 ≤ s := (le_max_left _ _).trans hs
  have hs₁ : 1 ≤ s := by linarith
  have hs₀ : 0 < s := by linarith
  simp only [s₀, max_le_iff] at hs
  have hlog : 1 ≤ Real.log s := (Real.le_log_iff_exp_le hs₀).2 hs.2.2.1
  have hlog₀ : 0 ≤ Real.log s := zero_le_one.trans hlog
  have hh : 1 ≤ h := hlog.trans ((le_mul_of_one_le_left hlog₀ (le_max_left _ _)).trans hlen)
  have hpos : 0 ≤ h := zero_le_one.trans hh
  have hn := coeff_le_dyadic_index hc₁ hs₁ hs.2.2.2.2 hscale
  have hN : N ≤ n := by exact_mod_cast hs.2.2.2.1.trans hn
  have hr : (r : ℝ) = 3 ^ k := by simp only [r, Nat.cast_pow, Nat.cast_ofNat]
  have hL : (L : ℝ) = 3 ^ k' := by simp only [L, Nat.cast_pow, Nat.cast_ofNat]
  rw [hr] at hratio
  rw [hL] at hL₀ hL₁
  obtain ⟨m, hnm, hml, hm₀, hm₁, htail₀, htail, hV₀, hV₁, _⟩ :=
    hproj k k' n l s hk hs.2.1 hscale hratio hL₀ hL₁
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) hlog₀).trans hlen)
  rw [← hL] at hm₀ hm₁
  obtain ⟨hsize, hμ, hm, w, hw, hwL, hi⟩ := exists_long_trial_width hs₁₂ hB hb hm₁
  have hwidth : ((3 * w + 3 : ℕ) : ℝ) / L ≤ (s ^ 4)⁻¹ := by
    apply (div_le_iff₀ (by positivity : 0 < (L : ℝ))).2
    rw [← div_eq_inv_mul]
    exact hwL.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hs₁ hB))
  have hmass := (le_mul_of_one_le_right hμ.le
    (one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))).trans
      (hm.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hs₁)))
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
    hlen₂ hcount htcount hsize hm hwidth (hi.trans (div_le_self (by norm_num) (one_le_pow₀ hs₁))) hV
  have herr := mul_le_mul_of_nonneg_right (le_max_right C₀ C₂)
    (show 0 ≤ Real.log s / s ^ 2 + h ^ 2 / s ^ 4 by positivity)
  exact ⟨m, w, hnm, hml, hm₀, hm₁, htail₀, htail, hn, hw, hwL, hμ, hmass, hi, hV₀,
    hV₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos),
    hpr.trans (add_le_add_right herr _), hfl.trans (add_le_add_right herr _)⟩

/-- The two pure scalar trials at the same intermediate radius, width and
mass. The constants and the lower threshold are uniform in both cell sizes.
We retain the bounds on the intermediate radius for the insertion argument. -/
theorem exists_long_planar_scalar_comparison
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : TorusLimit.O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (P : ActualUniformDKKLMCircuitInput D)
    (ht : MeasurePreserving transposeEnvironment D.π D.π)
    (a : ℕ) (ha : 1 ≤ a) (hpower : 16 ≤ (a : ℝ) * S.beta)
    (x B b : ℕ) (hB : 4 ≤ B) (hb : 4 * B + 4 ≤ 2 * b)
    {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ c C s₀ M₀ : ℝ, 0 < c ∧ 0 < C ∧ 12 ≤ s₀ ∧ 1 ≤ M₀ ∧
      ∀ (k k' n l : ℕ) (s : ℝ), k ≤ k' → s₀ ≤ s →
        let r : ℕ := 3 ^ k
        let L : ℕ := 3 ^ k'
        let R : ℝ := 2 ^ n
        let R' : ℝ := 2 ^ l
        let h := Real.log (R' / R)
        c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log R →
        R / r ≤ 10 * s ^ x → s ^ x ≤ R' / L → R' / L < 2 * s ^ x →
        M₀ * Real.log s ≤ h → h ≤ 2 * s ^ (7 / 4 : ℝ) →
        ∃ m w : ℕ, n ≤ m ∧ m ≤ l ∧
          (L : ℝ) / s ^ b / 2 ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ (L : ℝ) / s ^ b ∧
          0 < w ∧
          let μ := (L : ℝ)⁻¹ ^ 2 * s ^ (4 * B)
          let U := smallSquare L (by positivity)
          let ψ := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
            weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
          let V := transverseEnergy D ψ / 2
          let v := comparisonV D 2 μ ψ 1 0
          let u := comparisonW D 2 μ ψ 1 0
          let f (ω : Ω) := smoothCutoffGradient U w (fun z => spatialReal D v z ω)
          let j (ω : Ω) := smoothCutoffCurl U w (fun z => spatialReal D u z ω)
          let e := constantField U ![1, 0]
          let g := stationaryFaceRestriction D U (dyadicInterval D n l)
          ((w : ℝ)⁻¹) ^ 2 * μ⁻¹ ≤ 144 ∧ c * h ≤ V ∧ V ≤ C * h ∧
          (∫ ω, streamEnergy s (streamOperator U (g ω)) ((Real.sqrt s)⁻¹ • e)
            ((Real.sqrt s)⁻¹ • j ω) ∂law D) ≤
              1 + V / s ^ 2 + C * (Real.log s / s ^ 2 + h ^ 2 / s ^ 4) ∧
          (∫ ω, streamEnergy s (streamOperator U (g ω)) ((Real.sqrt s)⁻¹ • (s⁻¹ • f ω))
            (Real.sqrt s • e) ∂law D) ≤
              (1 + V / s ^ 2)⁻¹ + C * (Real.log s / s ^ 2 + h ^ 2 / s ^ 4) := by
  obtain ⟨c, C, s₀, M₀, hc, hC, hs₀, hM₀, hcomp⟩ :=
    exists_long_planar_scalar_comparison_with_width S E hcross hS P ht
      a ha hpower x B b hB hb hc₁
  refine ⟨c, C, s₀, M₀, hc, hC, hs₀, hM₀, ?_⟩
  intro k k' n l s hk hs r L R R' h hlo hratio hL₀ hL₁ hh₀ hh₁
  obtain ⟨m, w, hnm, hml, hm₀, hm₁, _, _, _, hw, _, _, _, hi, hV, hV', hpr, hfl⟩ :=
    hcomp k k' n l s hk hs hlo hratio hL₀ hL₁ hh₀ hh₁
  have hs₁ : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 12).trans (hs₀.trans hs)
  exact ⟨m, w, hnm, hml, hm₀, hm₁, hw, hi.trans (div_le_self (by norm_num) (one_le_pow₀ hs₁)),
    hV, hV', hpr, hfl⟩

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
