import SquareIce.Components.O1PhysicalCrossingInterface
import SquareIce.Analysis.PlanarScaleIteration
import SquareIce.Analysis.PlanarLongInitial
import SquareIce.Analysis.PlanarLongRadiusComparison
import SquareIce.Analysis.PlanarShortRadiusComparison

/-! # Proposition 6.6. Finite-cell estimates at large scales -/

set_option autoImplicit false
set_option maxHeartbeats 1900000

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.ScaleIteration
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem initial_of_primal_bound {ν u d a : ℝ} (hν : 0 < ν)
    (hu : ν ≤ u) (hd : 0 ≤ d) (ha : u * (1 + d / 2) ≤ a) :
    u ≤ a ∧ d ≤ 2 * (a / ν - 1) := by
  have hu₀ := hν.trans_le hu
  have he := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1 + d / 2)
  refine ⟨(le_mul_of_one_le_right hu₀.le (by linarith)).trans ha, ?_⟩
  have h : 1 + d / 2 ≤ a / ν := (le_div_iff₀ hν).mpr (by linarith only [he, ha])
  linarith

/-- At each sufficiently large microscopic rate, we control the two
diagonal entries of the actual mean matrix at every large triadic side. -/
theorem exists_planar_eventually_cell_bounds
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model)
    (P : ActualUniformDKKLMCircuitInput plane.model) (hmix : RaySpinka.ConditionalLocalMixing plane.model) :
    ∀ xMin : ℕ, ∃ x ≥ xMin, ∃ ν₀ ≥ (1 : ℝ), ∀ {ν : ℝ} (hν : 1 ≤ ν), ν₀ ≤ ν →
      ∃ K > (0 : ℝ), ∃ k₁ : ℕ, ∀ k ≥ k₁, ∃ n : ℕ,
        let r : ℕ := 3 ^ k
        let R : ℝ := 2 ^ n
        let Q := smallSquare r (by positivity)
        let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) Q 0
        let A : Mat := fun i j => ∫ ω, rawCellMatrix4 Q (g.toFun ω) ν
          (zero_lt_one.trans_le hν) i j ∂law plane.model
        let u := (A 2 2)⁻¹
        let d := 2 * (A 0 0 * A 2 2 - 1)
        K⁻¹ * Real.sqrt (Real.log r) ≤ u ∧ u ≤ K * Real.sqrt (Real.log r) ∧
        K⁻¹ * u ^ x ≤ R / r ∧ R / r ≤ K * u ^ x ∧
        0 ≤ d ∧ d ≤ K * u ^ (-(1 / 2) : ℝ) := by
  intro xMin
  let D := plane.model
  have hf := ComponentBandBridge.RealPlanarRadiusCutoff.ae_finiteComponentAt_of_source S
  let E := UnpinnedDKKLM.toCrossingArmTails S
  have hcross := O1PhysicalNesting.CommonPlane.UnpinnedSource.aeInterface S hf
  obtain ⟨a, b, ha, hb, hl⟩ := exists_planar_long_radius_comparison_uniform plane S E hcross hS P hmix
  obtain ⟨c, C, hc, hC, hit⟩ := exists_uniform_scale_iteration ha hb
  obtain ⟨x₀, hx₀⟩ := hl hc (zero_lt_one.trans_le hC)
  obtain ⟨x, hx, M, hM, K, d₀, U, θ, hK, hd₀, _, hθ, hθ', hs⟩ :=
    exists_planar_short_radius_comparison_above S E hcross hS hf hmix
      (by positivity : 0 < c / 2) (by linarith : 0 < 4 * (C + 1)) (max x₀ xMin)
  obtain ⟨J, H, U', hJ, hH, _, hlong⟩ := hx₀ x ((le_max_left _ _).trans hx)
  obtain ⟨I, hI, hinit⟩ := exists_planar_initial_mean_le D E hcross hS hf
  obtain ⟨ν₀, hν₀, hit'⟩ := hit x M hM (S := U) (S' := U') hK hθ hθ' hd₀ hJ hH hI
  refine ⟨x, (le_max_right _ _).trans hx, ν₀, hν₀, ?_⟩
  intro ν hν hν'
  have hνp := zero_lt_one.trans_le hν
  let Q (k : ℕ) := smallSquare (3 ^ k) (by positivity)
  let g (k n : ℕ) := cellData (Iic ((2 : ℝ) ^ n - 2)) ⌈(2 : ℝ) ^ n⌉₊
    (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil ((2 : ℝ) ^ n)])) (Q k) 0
  let A (k n : ℕ) : Mat := fun i j => ∫ ω, rawCellMatrix4 (Q k) ((g k n).toFun ω) ν hνp i j ∂law D
  let u (k n : ℕ) := (A k n 2 2)⁻¹
  let d (k n : ℕ) := 2 * (A k n 0 0 * A k n 2 2 - 1)
  have hmean (k n : ℕ) : ν ≤ u k n ∧ 0 ≤ d k n ∧
      A k n = Matrix.diagonal ![u k n * (1 + d k n / 2), u k n * (1 + d k n / 2),
        (u k n)⁻¹, (u k n)⁻¹] :=
    planar_long_old_mean plane (show 0 < (3 : ℕ) ^ k by positivity) ((2 : ℝ) ^ n) hνp
  have hraw (k n : ℕ) : A k n = Matrix.diagonal ![A k n 0 0, A k n 0 0, A k n 2 2, A k n 2 2] := by
    rw [(hmean k n).2.2]
    rfl
  have hzero : InitialComparison u d I ν := by
    intro k n v
    obtain ⟨hu, hd, he⟩ := hmean k n
    have hi : A k n 0 0 ≤ v := hinit k n hν
    rw [he] at hi
    obtain ⟨h₁, h₂⟩ := initial_of_primal_bound (a := v) hνp hu hd hi
    exact ⟨hu, h₁, hd, h₂⟩
  have hshort : ShortComparison u d x M (c / 2) (4 * (C + 1)) K θ d₀ U := by
    intro k n j m v hv hd hc₁ hc₂ hr hr' hM₁ hM₂ hj hj'
    obtain ⟨hu, hd', he⟩ := hmean k n
    have h := hs k n j m (a := A j m 0 0) (b := A j m 2 2) hν hu hv hd' hd hc₁ hc₂
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    exact h hr hr' hM₁ hM₂ hj hj' he (hraw j m)
  have hwide : LongComparison u d x c C a b J H U' ν := by
    intro k n j m v h hv hd hc₁ hc₂ hr hr' hj hj' h₁ h₂
    have hcmp := hlong k n j m hν hv hd hc₁ hc₂
    obtain ⟨V, hVl, hVh, hnorm⟩ := hcmp
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hr)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hr')
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hj)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hj') h₁ h₂
    have hv₀ : 0 < v := hνp.trans_le (hmean k n).1
    have hn := normalizedCellMatrix4_mean_eq_of_raw (μ := law D) (g j m) hνp
      (t := (Real.sqrt v)⁻¹) (a := A j m 0 0) (b := A j m 2 2) (hraw j m)
    rw [inv_inv, Real.sq_sqrt hv₀.le, inv_pow, Real.sq_sqrt hv₀.le] at hn
    let t := V / v ^ 2
    change ‖(show Mat from fun i j' => ∫ ω, normalizedCellMatrix4 (Q j) ((g j m).toFun ω) ν hνp
      (Real.sqrt v)⁻¹ i j' ∂law D) - Matrix.diagonal ![1 + t, 1 + t, (1 + t)⁻¹, (1 + t)⁻¹]‖ ≤ _ at hnorm
    rw [hn] at hnorm
    refine ⟨V, v⁻¹ * A j m 0 0, v * A j m 2 2, hVl, hVh, ?_, ?_, ?_, ?_⟩
    · rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hv₀.ne', one_mul]
    · dsimp only [d]
      rw [show v⁻¹ * A j m 0 0 * (v * A j m 2 2) = A j m 0 0 * A j m 2 2 by
        field_simp]
    · exact (abs_matrix_entry_le_norm _ 0 0).trans hnorm
    · exact (abs_matrix_entry_le_norm _ 2 2).trans hnorm
  obtain ⟨L, hL, k₀, hres⟩ := hit' hν' u d hzero hshort hwide
  refine ⟨L, hL, k₀, ?_⟩
  intro k hk
  obtain ⟨n, hn⟩ := hres k hk
  refine ⟨n, ?_⟩
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact hn

end
end SquareIce.FiniteCell.ShortInterval
