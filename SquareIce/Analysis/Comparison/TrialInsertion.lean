import SquareIce.Components.Crossings.PhysicalCrossingInterface
import SquareIce.Analysis.Comparison.LongRadiusComparison
import SquareIce.Analysis.Comparison.TrialSymmetry
import SquareIce.Analysis.Comparison.TrialCutoffComparison

/-! # Insertion of the planar cell correctors for every unit datum -/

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

private theorem planar_mean_quadratic (plane : E1.BalancedPlaneLimit)
    {L : ℕ} (hL : 0 < L) (R : ℝ) {ν s : ℝ} (hν : 0 < ν) (p q : Fin 2 → ℝ) :
    let U := smallSquare L hL
    let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0
    let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 U (g.toFun ω) ν hν
      (Real.sqrt s)⁻¹ i j ∂law plane.model
    let z := ![p 0, p 1, q 0, q 1]
    z ⬝ᵥ (B *ᵥ z) = (p 0 ^ 2 + p 1 ^ 2) * B 0 0 + (q 0 ^ 2 + q 1 ^ 2) * B 2 2 := by
  intro U g B z
  obtain ⟨a,b,_,_,_,hmean⟩ :=
    cellData_raw_mean_scalar plane.measurePreserving_reflect plane.measurePreserving_transpose
      plane.measurePreserving_reverse (R - 2) ⌈R⌉₊ (by linarith [Nat.le_ceil R]) hL hν
  have hd := normalizedCellMatrix4_mean_eq_of_raw (μ := law plane.model) g
    (t := (Real.sqrt s)⁻¹) hν hmean
  change B = _ at hd
  rw [hd]
  simp [z, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.diagonal_apply]
  ring

private theorem replace_trial_entry {d s ν C K a u v : ℝ}
    (hν : 1 ≤ ν) (hνs : ν ≤ s) (hd : 0 ≤ d) (hC : 0 < C) (hK : 0 ≤ K)
    (ha : a ≤ u + C * (d + Real.log s / (ν * s)))
    (hu : u ≤ v + (C + K) * (Real.log s / s ^ 2)) :
    a ≤ v + (2 * C + K) * (d + Real.log s / (ν * s)) := by
  have h := mul_le_mul_of_nonneg_left (long_log_rate_le hν hνs) (add_nonneg hC.le hK)
  linarith only [h, ha, hu, mul_nonneg (add_nonneg hC.le hK) hd]

private theorem weighted_entries {a b v w x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x + y = 1) (ha : a ≤ v + t) (hb : b ≤ w + t) :
    x * a + y * b ≤ x * v + y * w + t := by
  linarith only [mul_le_mul_of_nonneg_left ha hx, mul_le_mul_of_nonneg_left hb hy,
    congrArg (· * t) h]

/-- The expected scalar energy of the cutoff fields in Lemmas 6.4 and 6.5. -/
def planarTrialEnergy (D : StationaryModel) (U : Rect) (a n m l w : ℕ) (μ s : ℝ)
    (p q : Fin 2 → ℝ) : ℝ :=
  let ψ := core D a n m
  let v := comparisonV D 2 μ ψ (q 0) (q 1)
  let u := comparisonW D 2 μ ψ (p 0) (p 1)
  let f (ω : Ω) := smoothCutoffGradient U w (fun z => spatialReal D v z ω)
  let j (ω : Ω) := smoothCutoffCurl U w (fun z => spatialReal D u z ω)
  let g := stationaryFaceRestriction D U (dyadicInterval D n l)
  let t := (Real.sqrt s)⁻¹
  ∫ ω, Perturbation.streamEnergy s (streamOperator U (g ω))
    (t • constantField U p + t • (s⁻¹ • f ω))
    (Real.sqrt s • constantField U q + t • j ω) ∂law D

/-- Lemma 6.5. The microscopic energy is compared to the trial at the
original lower radius for all unit data, uniformly in the viscosity. -/

theorem exists_planar_trial_insertion
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model)
    (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    (a B b : ℕ) (ha : 1 ≤ a) (hap : 3296 ≤ (a : ℝ) * S.beta)
    (hB : 4 ≤ B) (hb : 4 * B + 4 ≤ 2 * b)
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀, ∃ C M s₀ : ℝ, 0 < C ∧ 0 < M ∧ 1 ≤ s₀ ∧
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
          ∀ p q : Fin 2 → ℝ, (p 0 ^ 2 + p 1 ^ 2) + (q 0 ^ 2 + q 1 ^ 2) = 1 →
            let z := ![p 0, p 1, q 0, q 1]
            z ⬝ᵥ (A' *ᵥ z) ≤ planarTrialEnergy plane.model U a n m l w μ s p q +
              C * (d + Real.log s / (ν * s)) := by
  let E := UnpinnedDKKLM.toCrossingArmTails S
  have hcross := O1PhysicalNesting.CommonPlane.UnpinnedSource.aeInterface S
    (SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.ae_finiteComponentAt_of_source S)
  obtain ⟨N,hlower⟩ := exists_planar_trial_cutoff_comparison S E hcross hS a ha
    (by linarith only [hap])
  obtain ⟨_,_,_,_,hupper⟩ := exists_planar_long_radius_comparison_with_trials
    plane S E hcross hS P hmix a B b ha hap hB hb
  obtain ⟨x₀,hx₀⟩ := hupper hc₁ hC₁
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨C,M,H,s₀,hC,hM,hH,hs₀,hcmp⟩ := hx₀ x hx N
  obtain ⟨K,hK,hlo⟩ := hlower hH
  refine ⟨2*C + K,M,s₀,by positivity,hM,hs₀,?_⟩
  intro k n k' l ν hν r R L R' h Q U hν₀ g g' A s d A' hs hd hscale hscale' hr hr' hL hL' hh hh'
  obtain ⟨i,m,w,hn,hni,him,hml,hm₀,hm₁,hw,hwL,hlog,hνs,hd₀,hgap,hI,_,_,
    hpr,hfl,h₀,h₂,_⟩ := hcmp k n k' l hν hs hd hscale hscale' hr hr' hL hL' hh hh'
  let μ := (L : ℝ)⁻¹ ^ 2 * s ^ (4 * B)
  have hs' : 0 < s := hν₀.trans_le hνs
  have hμ : 0 < μ := by unfold μ; positivity
  obtain ⟨hp,hq⟩ := hlo hn hni him hml U hw hμ hs' hlog
    (hI.trans (div_le_self (by norm_num) (one_le_pow₀ (hν.trans hνs)))) hgap hpr hfl
  have ep := replace_trial_entry hν hνs hd₀ hC hK h₀ hp
  have eq := replace_trial_entry hν hνs hd₀ hC hK h₂ hq
  refine ⟨m,w,hni.trans him,hml,hm₀,hm₁,hw,hwL,hlog,hμ,hI,?_⟩
  intro p q hpq z
  have he := integral_planar_trial_eq_pure plane a n m l (show 0 < L by positivity) w hμ s p q
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_one] at he
  have hu := planar_mean_quadratic plane (s := s) (show 0 < L by positivity) R' hν₀ p q
  exact hu.le.trans ((weighted_entries (by positivity) (by positivity) hpq ep eq).trans_eq
    (congrArg (· + _) he.symm))

end
end SquareIce.FiniteCell.ShortInterval
