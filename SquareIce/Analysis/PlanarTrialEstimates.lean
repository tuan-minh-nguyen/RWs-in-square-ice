import SquareIce.Analysis.PlanarTrialInsertion
import SquareIce.Analysis.PlanarTrialScalarAtWidth

/-! # Lemmas 6.4 and 6.5 at the same scales -/

set_option autoImplicit false
set_option maxHeartbeats 680000

open MeasureTheory Set InnerProductSpace
open scoped BigOperators InnerProductSpace ENNReal NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume StationaryCellTrial PhaseAugmented PhaseAugmented.StreamResolvent
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.Analysis SquareIce.Analysis.RealPlanarRadiusSpectral
open SquareIce.Analysis.O3CelwideScalarTrial SquareIce.Analysis.O3CelwideSmoothCutoff
open SquareIce.Analysis.O3WideCorrectorMacroMoments
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport
open SquareIce.Analysis.NonperiodicWalkEnergy SquareIce.Analysis.O2AveragingWeights
open SquareIce.Analysis.O2ActualBandLowFrequency O2StationaryComparison
open SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Components SquareIce.TorusLimit

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open TrialSymmetry
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability SquareIce.Analysis.RealRadiusCutoffSpectral
open scoped Matrix Matrix.Norms.L2Operator

/-- We choose one intermediate radius and one cutoff width for both estimates,
simultaneously for every unit datum. The variance is computed from the
regularised field starting at the original lower radius. -/
theorem exists_planar_scalar_and_insertion
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice plane.model.π)
    (hcross : O1AECount.AEInterface plane.model E) (hS : CoherentE3Input plane.model)
    (P : ActualUniformDKKLMCircuitInput plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    (a B b : ℕ) (ha : 1 ≤ a) (hap : 3296 ≤ (a : ℝ) * S.beta)
    (hB : 4 ≤ B) (hb : 4 * B + 4 ≤ 2 * b)
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀, ∃ c C C' M s₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < C' ∧ 0 < M ∧ 1 ≤ s₀ ∧
      ∀ (k n k' l : ℕ) {ν : ℝ} (hν : 1 ≤ ν),
        let r : ℕ := 3 ^ k
        let R : ℝ := 2 ^ n
        let L : ℕ := 3 ^ k'
        let R' : ℝ := 2 ^ l
        let h := Real.log (R' / R)
        let Q := smallSquare r (by positivity)
        let U := smallSquare L (by positivity)
        let hν₀ := zero_lt_one.trans_le hν
        let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) Q 0
        let g' := cellData (Iic (R' - 2)) ⌈R'⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R'])) U 0
        let A : Mat := fun i j => ∫ ω, rawCellMatrix4 Q (g.toFun ω) ν hν₀ i j ∂law plane.model
        let s := (A 2 2)⁻¹
        let d := 2 * (A 0 0 * A 2 2 - 1)
        let A' : Mat := fun i j => ∫ ω, normalizedCellMatrix4 U (g'.toFun ω) ν hν₀
          (Real.sqrt s)⁻¹ i j ∂law plane.model
        s₀ ≤ s → d ≤ 1 / 4 →
        c₁ * s ^ (3 / 2 : ℝ) ≤ 1 + Real.log R → 1 + Real.log R ≤ C₁ * s ^ 2 →
        s ^ x / 10 ≤ R / r → R / r ≤ 10 * s ^ x →
        s ^ x ≤ R' / L → R' / L < 2 * s ^ x →
        M * Real.log s ≤ h → h ≤ 2 * s ^ (7 / 4 : ℝ) →
        ∃ m w : ℕ, n ≤ m ∧ m ≤ l ∧
          (L : ℝ) / s ^ b / 2 ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ (L : ℝ) / s ^ b ∧
          0 < w ∧ ((3 * w + 3 : ℕ) : ℝ) ≤ (L : ℝ) / s ^ B ∧
          1 ≤ Real.log s ∧
          let μ := (L : ℝ)⁻¹ ^ 2 * s ^ (4 * B)
          0 < μ ∧ ((w : ℝ)⁻¹) ^ 2 * μ⁻¹ ≤ 144 / s ^ (2 * B) ∧
          let V := transverseEnergy plane.model (core plane.model a n m) / 2
          c * h ≤ V ∧ V ≤ C * h ∧
          ∀ p q : Fin 2 → ℝ, (p 0 ^ 2 + p 1 ^ 2) + (q 0 ^ 2 + q 1 ^ 2) = 1 →
            let z := ![p 0, p 1, q 0, q 1]
            let Y := planarTrialEnergy plane.model U a n m l w μ s p q
            Y ≤ (1 + V / s ^ 2) * (p 0 ^ 2 + p 1 ^ 2) +
                (1 + V / s ^ 2)⁻¹ * (q 0 ^ 2 + q 1 ^ 2) +
                C * (h ^ 2 / s ^ 4 + Real.log s / s ^ 2) ∧
            z ⬝ᵥ (A' *ᵥ z) ≤ Y + C' * (d + Real.log s / (ν * s)) := by
  obtain ⟨x₀,hi⟩ := exists_planar_trial_insertion plane S E hcross hS P hmix
    a B b ha hap hB hb hc₁ hC₁
  refine ⟨x₀,fun x hx => ?_⟩
  obtain ⟨C',M',s',hC',hM',hs',hins⟩ := hi x hx
  obtain ⟨c,C,M,s₀,hc,hC,hM,_,hscalar⟩ := exists_planar_scalar_at_width
    plane S E hcross hS P a ha (by linarith only [hap]) x B b hB hb hc₁
  refine ⟨c,C,C',max M M',max s₀ s',hc,hC,hC',hM.trans_le (le_max_left _ _),
    hs'.trans (le_max_right _ _),?_⟩
  intro k n k' l ν hν r R L R' h Q U hν₀ g g' A s d A' hs hd hscale hscale' hr hr' hL hL' hh hh'
  have hlog : 0 ≤ Real.log s := Real.log_nonneg (hs'.trans ((le_max_right _ _).trans hs))
  obtain ⟨m,w,hnm,hml,hm₀,hm₁,hw,hwL,hlog',hμ,hI,h₂⟩ :=
    hins k n k' l hν ((le_max_right _ _).trans hs) hd hscale hscale' hr hr' hL hL'
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) hlog).trans hh) hh'
  obtain ⟨hv,hv',h₁⟩ := hscalar (show 0 < L by positivity) ((le_max_left _ _).trans hs)
    hlog' hscale hL' ((mul_le_mul_of_nonneg_right (le_max_left _ _) hlog).trans hh) hh'
    hnm hml hm₀ hm₁ hw hwL
    (hI.trans (div_le_self (by norm_num) (one_le_pow₀ (hs'.trans ((le_max_right _ _).trans hs)))))
  exact ⟨m,w,hnm,hml,hm₀,hm₁,hw,hwL,hlog',hμ,hI,hv,hv',fun p q hpq =>
    ⟨h₁ p q hpq,h₂ p q hpq⟩⟩

end
end SquareIce.FiniteCell.ShortInterval
