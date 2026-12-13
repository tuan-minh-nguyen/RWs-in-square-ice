import SquareIce.Components.Crossings.PhysicalCrossingInterface
import SquareIce.Analysis.Comparison.LongGauge
import SquareIce.Analysis.Comparison.LongIntermediateScales
import SquareIce.Analysis.Comparison.LongCellComparison

/-! # Comparison of the expected cell matrices at a common cutoff -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

open MeasureTheory Set InnerProductSpace
open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem single_quadratic (A : Mat) (i : Fin 4) :
    let x : Euc4 := EuclideanSpace.single i 1
    inner ℝ x (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) A x) = A i i := by
  intro x
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]
  simp [x, dotProduct, Matrix.mulVec, Pi.single_apply]

/-- We compare the two diagonal blocks at fixed side length and fixed
normalization by testing the gauge estimate on constant unit vectors. -/
theorem exists_planar_rate_gauge
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model)
    {C₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {r : ℕ} (hr : 0 < r) {R L : ℝ}, 1 ≤ R → R ≤ L →
      ∀ {ν s a : ℝ} (hν : 1 ≤ ν), ν ≤ s → Real.exp 1 ≤ s →
      1 + Real.log (2 + R) ≤ C₀ * s ^ 2 →
      4 ≤ (r : ℝ) → (r : ℝ) ≤ R / 16 →
      (BandMoments.bandJ R L : ℝ) ≤ C₁ * Real.log s →
      5 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ C₀ * s ^ 2 →
      (r : ℝ) / R ≤ 10 * s ^ (-a) → 3296 ≤ a * S.beta →
      let hν₀ : 0 < ν := zero_lt_one.trans_le hν
      let Q := smallSquare r hr
      let g (v : ℝ) := cellData (Iic (v - 2)) ⌈v⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil v])) Q 0
      let A : Mat := fun i j => ∫ ω, rawCellMatrix4 Q ((g R).toFun ω) ν hν₀ i j ∂law plane.model
      let u := (A 2 2)⁻¹
      let d := 2 * (A 0 0 * A 2 2 - 1)
      let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 Q ((g L).toFun ω) ν hν₀
        (Real.sqrt s)⁻¹ i j ∂law plane.model
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 / 2 → |s - u| ≤ ε * u → d ≤ ε →
        C * (Real.log s / (ν * s)) ≤ ε → ‖B - 1‖ ≤ 20 * ε := by
  have hf := RealPlanarRadiusCutoff.ae_finiteComponentAt_of_source S
  let E := UnpinnedDKKLM.toCrossingArmTails S
  have hcross := O1PhysicalNesting.CommonPlane.UnpinnedSource.aeInterface S hf
  obtain ⟨C, hC, hg⟩ := exists_integral_planarGauge_quadratic_le_of_scales S E hcross hS hf
    hC₀.le hC₁ (by linarith : 0 < C₀ + 12)
  refine ⟨C, hC, ?_⟩
  intro r hr R L hR hRL ν s a hν hνs hs hlog hr₄ hrR hJ hrlog hratio hβ
    hν₀ Q g A u d B ε hε hε' hu hd hc
  let D := plane.model
  have hs₀ := hν₀.trans_le hνs
  have ht : (Real.sqrt s)⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs₀.le]
  have hM : L - 2 ≤ (⌈L⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil L]
  have hK := (sub_le_sub_right hRL 2).trans hM
  let g₀ := cellData (Iic (R - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr hK) Q 0
  have he : g₀.toFun = (g R).toFun := by
    funext ω f
    exact value_eq_of_bounds _ (Iic_subset_Iic.mpr hK)
      (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R] : R - 2 ≤ (⌈R⌉₊ : ℝ) + 1))
      (0 + ((f.1.val : ℤ), (f.2.val : ℤ)) - phaseAnchor ω.2) (translate (phaseAnchor ω.2) ω.1)
  let F (v : ℝ) (ω : Ω) := normalizedCellMatrix4 Q ((g v).toFun ω) ν hν₀ (Real.sqrt s)⁻¹
  let B₀ : Mat := fun i j => ∫ ω, F R ω i j ∂law D
  have hinc (i : Fin 4) : B i i - B₀ i i ≤ ε := by
    let x : Euc4 := EuclideanSpace.single i 1
    have hrlog' : 17 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ (C₀ + 12) * s ^ 2 := by
      linarith only [hrlog, one_le_pow₀ (n := 2) (hν.trans hνs)]
    have h := hg hr 0 hR hRL hM hν hνs hs ht hlog hr₄ hrR hJ hrlog' hratio hβ
      (ι := Empty) (fun _ => ∅) (fun _ => 0) (fun i => nomatch i)
      (fun i => nomatch i) (fun i => nomatch i) (fun _ => x) (memLp_const _)
      (fun _ => ⟨fun _ => x, measurable_const, Filter.EventuallyEq.rfl⟩)
    have hn : ‖x‖ = 1 := by simp [x]
    change (∫ ω, inner ℝ x (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
      (F L ω - normalizedCellMatrix4 Q (g₀.toFun ω) ν hν₀ (Real.sqrt s)⁻¹) x) ∂law D) ≤
        C * (Real.log s / (ν * s)) * lpNorm (fun _ => x) 4 (law D) ^ 2 at h
    rw [he, lpNorm_const (by norm_num) (by exact NeZero.ne _),
      probReal_univ, Real.one_rpow, mul_one, hn, one_pow, mul_one] at h
    have hi (v : ℝ) : Integrable (fun ω => F v ω i i) (law D) :=
      (g v).integrable_comp (fun z => normalizedCellMatrix4 Q z ν hν₀ (Real.sqrt s)⁻¹ i i)
    change (∫ ω, F L ω i i ∂law D) - (∫ ω, F R ω i i ∂law D) ≤ _
    rw [← integral_sub (hi L) (hi R)]
    refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)))
      (h.trans hc)
    exact (single_quadratic (F L ω - F R ω) i).symm
  obtain ⟨hνu, hd₀, hraw⟩ := planar_long_old_mean plane hr R hν₀
  have hu₀ : 0 < u := hν₀.trans_le hνu
  have hmean := normalizedCellMatrix4_mean_eq_of_raw (μ := law D) (g R)
    (t := (Real.sqrt s)⁻¹) hν₀ hraw
  rw [inv_inv, Real.sq_sqrt hs₀.le, ht] at hmean
  change B₀ = Matrix.diagonal ![s⁻¹ * (u * (1 + d / 2)), s⁻¹ * (u * (1 + d / 2)),
    s * u⁻¹, s * u⁻¹] at hmean
  have h₀ : B₀ 0 0 ≤ 1 + 4 * ε := by
    rw [hmean]
    change s⁻¹ * (u * (1 + d / 2)) ≤ _
    rw [inv_mul_eq_div, div_le_iff₀ hs₀]
    have hl := (abs_le.mp hu).1
    have h₂ : u ≤ 2 * s := by linarith only [hl, mul_le_mul_of_nonneg_right hε' hu₀.le]
    linarith only [hl, mul_nonneg hε hs₀.le, mul_le_mul_of_nonneg_right hd hu₀.le, mul_le_mul_of_nonneg_left h₂ hε]
  have h₂ : B₀ 2 2 ≤ 1 + ε := by
    rw [hmean]
    change s * u⁻¹ ≤ _
    rw [← div_eq_mul_inv, div_le_iff₀ hu₀]
    linarith only [(abs_le.mp hu).2]
  have hb := norm_planar_mean_sub_long_reference_le plane L _ hM hr hν₀ hs₀
    (t := 0) le_rfl zero_le_one (show 0 ≤ 5 * ε by positivity)
    (show B 0 0 ≤ 1 + 0 + 5 * ε by linarith only [hinc 0, h₀])
    (show B 2 2 ≤ (1 + 0)⁻¹ + 5 * ε by
      rw [add_zero, inv_one]; linarith only [hinc 2, h₂, hε])
  have hid : Matrix.diagonal ![(1 : ℝ) + 0, 1 + 0, (1 + 0)⁻¹, (1 + 0)⁻¹] = (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply, Matrix.diagonal_apply]
  rw [hid, ← mul_assoc, show (4 : ℝ) * 5 = 20 by norm_num] at hb
  exact hb

end
end SquareIce.FiniteCell.ShortInterval
