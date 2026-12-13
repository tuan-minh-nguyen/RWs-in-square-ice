import SquareIce.Components.Crossings.PhysicalCrossingInterface
import SquareIce.Analysis.Comparison.TrialSymmetry

/-! # The two planar scalar trials for arbitrary unit data (Lemma 6.4) -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

open MeasureTheory Set InnerProductSpace
open scoped BigOperators ENNReal NNReal InnerProduct Matrix Matrix.Norms.L2Operator

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open SquareIce.FiniteCell.ShortInterval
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
open SquareIce.FiniteCell.ScaleIteration

noncomputable section

theorem weighted_trials {p q A B t C u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p + q = 1) (hA : A ≤ 1 + t + C * (u + v)) (hB : B ≤ (1 + t)⁻¹ + C * (u + v)) :
    p * A + q * B ≤ (1 + t) * p + (1 + t)⁻¹ * q + C * (v + u) := by
  refine (add_le_add (mul_le_mul_of_nonneg_left hA hp)
    (mul_le_mul_of_nonneg_left hB hq)).trans ?_
  calc
    _ = (1 + t) * p + (1 + t)⁻¹ * q + C * (v + u) * (p + q) := by ring
    _ ≤ _ := by rw [h, mul_one]

/-- Lemma 6.4. We choose the intermediate radius, cutoff width and mass
independently of the unit data. The same transverse energy occurs in the
primal and dual coefficients. -/
theorem exists_long_planar_scalar_comparison_all_data
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model)
    (P : OppositeCircuitBound plane.model)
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
          let D := plane.model
          let μ := (L : ℝ)⁻¹ ^ 2 * s ^ (4 * B)
          let U := smallSquare L (by positivity)
          let ψ := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
            weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
          let V := transverseEnergy D ψ / 2
          0 < μ ∧ μ ≤ 1 ∧ ((w : ℝ)⁻¹) ^ 2 * μ⁻¹ ≤ 144 / s ^ (2 * B) ∧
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
  obtain ⟨c, C, s₀, M₀, hc, hC, hs₀, hM₀, hcomp⟩ :=
    exists_long_planar_scalar_comparison_with_width S E hcross hS P plane.measurePreserving_transpose
      a ha hpower x B b hB hb hc₁
  refine ⟨c, C, s₀, M₀, hc, hC, hs₀, hM₀, ?_⟩
  intro k k' n l s hk hs r L R R' h hlo hratio hL₀ hL₁ hh₀ hh₁
  obtain ⟨m, w, hnm, hml, hm₀, hm₁, htail₀, htail, hn, hw, hwL, hμ, hmass,
    hi, hV, hV', hpr, hfl⟩ :=
    hcomp k k' n l s hk hs hlo hratio hL₀ hL₁ hh₀ hh₁
  refine ⟨m, w, hnm, hml, hm₀, hm₁, htail₀, htail, hn, hw, hwL, hμ, hmass,
    hi, hV, hV', ?_⟩
  intro g t v u f j p q hpq
  have he := integral_planar_trial_eq_pure plane a n m l (show 0 < L by positivity) w hμ s p q
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_one] at he
  exact he.le.trans (weighted_trials (by positivity) (by positivity) hpq hpr hfl)

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
