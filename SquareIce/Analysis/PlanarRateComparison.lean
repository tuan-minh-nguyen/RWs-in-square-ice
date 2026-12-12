import SquareIce.Analysis.PlanarRateScales
import SquareIce.Analysis.PlanarRateGauge
import SquareIce.Analysis.PlanarOriginalRateBound

/-! # Proposition 6.9. The effective coefficient at the original rate -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open SquareIce.Analysis.RealPlanarTransverseScale
open Filter
open scoped Topology

/-- At a fixed cutoff we recover the coefficient ratio from the reciprocal
of the second block and the defect from the product of the two blocks. -/
theorem planar_rate_defect (plane : E1.BalancedPlaneLimit) {r : ℕ} (hr : 0 < r)
    (L : ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) :
    let Q := smallSquare r hr
    let g := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) Q 0
    let A : Mat := fun i j => ∫ ω, rawCellMatrix4 Q (g.toFun ω) 1 zero_lt_one i j ∂law plane.model
    let u := (A 2 2)⁻¹
    let d := 2 * (A 0 0 * A 2 2 - 1)
    let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 Q (g.toFun ω) 1 zero_lt_one
      (Real.sqrt s)⁻¹ i j ∂law plane.model
    ‖B - 1‖ ≤ ε → |u / s - 1| + d ≤ 10 * ε := by
  intro Q g A u d B hB
  obtain ⟨hu, hd, hraw⟩ := planar_long_old_mean plane hr L (zero_lt_one : (0 : ℝ) < 1)
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hd₀ : 0 ≤ d := hd
  have hmean := normalizedCellMatrix4_mean_eq_of_raw (μ := law plane.model) g
    (t := (Real.sqrt s)⁻¹) zero_lt_one hraw
  rw [inv_inv, Real.sq_sqrt hs.le, inv_pow, Real.sq_sqrt hs.le] at hmean
  change B = Matrix.diagonal ![s⁻¹ * (u * (1 + d / 2)), s⁻¹ * (u * (1 + d / 2)),
    s * u⁻¹, s * u⁻¹] at hmean
  have hdiag (i : Fin 4) : |B i i - 1| ≤ ε := by
    simpa only [Matrix.sub_apply, Matrix.one_apply_eq] using
      (abs_matrix_entry_le_norm (B - 1) i i).trans hB
  have h₀ : s⁻¹ * (u * (1 + d / 2)) ≤ 1 + ε := by
    have h := (abs_le.mp (hdiag 0)).2
    rw [hmean] at h
    exact (sub_le_iff_le_add.mp h).trans_eq (add_comm _ _)
  have h₂ : |s * u⁻¹ - 1| ≤ ε := by
    have h := hdiag 2
    rw [hmean] at h
    exact h
  have hu' : u / s ≤ 2 := by
    rw [← inv_mul_eq_div]
    refine le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hu₀.le
      (show 1 ≤ 1 + d / 2 by linarith only [hd₀])) (by positivity : 0 ≤ s⁻¹)) ?_
    linarith only [h₀, hε']
  have hr' : |u / s - 1| ≤ 2 * ε := by
    rw [show u / s - 1 = -(s * u⁻¹ - 1) * (u / s) by field_simp; ring,
      abs_mul, abs_neg, abs_of_pos (div_pos hu₀ hs), mul_comm]
    exact mul_le_mul hu' h₂ (abs_nonneg _) (by norm_num)
  have hp := mul_le_mul h₀
    (show s * u⁻¹ ≤ 1 + ε by linarith only [(abs_le.mp h₂).2]) (by positivity) (by positivity)
  rw [show s⁻¹ * (u * (1 + d / 2)) * (s * u⁻¹) = 1 + d / 2 by field_simp] at hp
  linarith only [hp, hr', hε, mul_le_mul_of_nonneg_left hε' hε]

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)

include S hS P hmix

/-- We first fix the exponent, the scale factor and the interval of rates.
At each sufficiently large side we then take the least admissible dyadic
integer, common to the whole interval. -/
theorem exists_planar_common_rate_bound_large :
    ∃ x : ℕ, 3296 / S.beta + 1 ≤ (x : ℝ) ∧ 1 ≤ x ∧ ∃ J ν₀ C : ℝ, 1 ≤ J ∧ 2 ≤ ν₀ ∧ 0 < C ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        let r : ℕ := 3 ^ k
        let s := Real.sqrt (planarCumulativeEnergy plane.model r)
        let ε := C * Real.log r ^ (-(1 / 8) : ℝ)
        0 < s ∧ 0 < ε ∧ ε ≤ 1 ∧ ∃ L : ℝ,
          IsLeast {v : ℝ | (∃ m : ℕ, v = 2 ^ m) ∧ J * r * s ^ x ≤ v} L ∧
          let Q := smallSquare r (by positivity)
          let g := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) Q 0
          ∀ ν ∈ Icc ν₀ (ν₀ + 1), ∀ hν : 0 < ν,
            let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 Q (g.toFun ω) ν hν
              (Real.sqrt s)⁻¹ i j ∂law plane.model
            ‖B - 1‖ ≤ ε := by
  let a := 3296 / S.beta
  have ha : 0 < a := div_pos (by norm_num) S.beta_pos
  have hβ : 3296 ≤ a * S.beta := (div_le_iff₀ S.beta_pos).1 le_rfl
  obtain ⟨y, hy⟩ := exists_nat_gt (a + 1)
  obtain ⟨x, hyx, ν₁, hν₁, hsel⟩ := exists_planar_uniform_cell_identification plane S hS P hmix y
  have hx : a + 1 ≤ (x : ℝ) := hy.le.trans (by exact_mod_cast hyx)
  have hx₁ : 1 ≤ x := by exact_mod_cast (show (1 : ℝ) ≤ x by linarith only [hx, ha])
  let ν₀ := ν₁ + 1
  have hν₀ : 2 ≤ ν₀ := by unfold ν₀; linarith only [hν₁]
  obtain ⟨K, hK, i, hi⟩ := hsel (ν₀ + 1) (by unfold ν₀; linarith)
  obtain ⟨H, hH, hincr⟩ := exists_planar_energy_increment S hS
  obtain ⟨J, C₀, C₁, hJ, hC₀, hC₁, hsc⟩ := exists_planar_rate_scales hK hH ha (ν₀ + 1) x hx
  obtain ⟨G, hG, hg⟩ := exists_planar_rate_gauge plane S hS hC₀ hC₁
  obtain ⟨B, hB, j, hj⟩ := hsc G hG
  refine ⟨x, hx, hx₁, J, ν₀, 20 * B, hJ, hν₀, by positivity, max i j, ?_⟩
  intro k hk r s ε
  let δ := B * Real.log r ^ (-(1 / 8) : ℝ)
  have hεδ : ε = 20 * δ := mul_assoc _ _ _
  obtain ⟨hδ, hsmall, hscale⟩ := hj k ((le_max_right _ _).trans hk)
  change 0 < δ at hδ
  change δ ≤ 1 / 20 at hsmall
  obtain ⟨m, hm, hm'⟩ := exists_least_rate_cutoff (J * r * s ^ x)
  let L := (2 : ℝ) ^ m
  have hL : J * r * s ^ x ≤ L := hm.1
  have hleast : IsLeast {v : ℝ | (∃ n : ℕ, v = 2 ^ n) ∧ J * r * s ^ x ≤ v} L := by
    refine ⟨⟨⟨m, rfl⟩, hL⟩, ?_⟩
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hm.2 (show n ∈ _ from hn))
  have hr : 0 < r := by dsimp only [r]; positivity
  let Q := smallSquare r hr
  let g := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) Q 0
  have hreal (ν : ℝ) (hν : ν ∈ Icc ν₀ (ν₀ + 1)) (hνp : 0 < ν) :
      0 < s ∧ ‖(show Mat from fun i j => ∫ ω, normalizedCellMatrix4 Q (g.toFun ω) ν hνp
        (Real.sqrt s)⁻¹ i j ∂law plane.model) - 1‖ ≤ ε := by
    have hν' : ν₁ ≤ ν := (show ν₁ ≤ ν₀ by unfold ν₀; linarith).trans hν.1
    have hν₁' := hν₁.trans hν'
    obtain ⟨n, hu, _, hlo, hhi, _, hd, hid⟩ :=
      hi k ((le_max_left _ _).trans hk) hν₁' hν' hν.2
    obtain ⟨hw, hνs, hs, hu', hd', hcost, hR, hlog, hr₄, hrR, hrlog, hratio, htarget, hcount⟩ :=
      hscale (n := n) (w := planarCumulativeEnergy plane.model r)
        hν₁' hν.2 hu hlo hhi hd hid (fun hr' hrR' => hincr hr' hrR')
    have hRL : (2 : ℝ) ^ n ≤ L := htarget.trans hL
    have hband := hcount L hL (hm' (hR.trans htarget))
    refine ⟨Real.sqrt_pos.2 hw, ?_⟩
    rw [hεδ]
    exact hg hr hR hRL hν₁' hνs hs hlog hr₄ hrR hband hrlog hratio hβ
      hδ.le (by linarith only [hsmall]) hu' hd' hcost
  exact ⟨(hreal ν₀ ⟨le_rfl, by linarith⟩ (by linarith only [hν₀])).1,
    by rw [hεδ]; positivity, by linarith only [hεδ, hsmall], L, hleast,
    fun ν hν hνp => (hreal ν hν hνp).2⟩

theorem exists_planar_common_rate_bound :
    ∃ x : ℕ, 1 ≤ x ∧ ∃ J ν₀ C : ℝ, 1 ≤ J ∧ 2 ≤ ν₀ ∧ 0 < C ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        let r : ℕ := 3 ^ k
        let s := Real.sqrt (planarCumulativeEnergy plane.model r)
        let ε := C * Real.log r ^ (-(1 / 8) : ℝ)
        0 < s ∧ 0 < ε ∧ ε ≤ 1 ∧ ∃ L : ℝ,
          IsLeast {v : ℝ | (∃ m : ℕ, v = 2 ^ m) ∧ J * r * s ^ x ≤ v} L ∧
          let Q := smallSquare r (by positivity)
          let g := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) Q 0
          ∀ ν ∈ Icc ν₀ (ν₀ + 1), ∀ hν : 0 < ν,
            let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 Q (g.toFun ω) ν hν
              (Real.sqrt s)⁻¹ i j ∂law plane.model
            ‖B - 1‖ ≤ ε := by
  obtain ⟨x, _, h⟩ := exists_planar_common_rate_bound_large plane S hS P hmix
  exact ⟨x, h⟩

/-- Proposition 6.9. At symmetric coefficient one, the normalized mean
matrix converges to the identity in operator norm. We also bound the
coefficient ratio and the defect at the same least dyadic cutoff. -/
theorem exists_planar_rate_one_large :
    ∃ x : ℕ, 3296 / S.beta + 1 ≤ (x : ℝ) ∧ 1 ≤ x ∧ ∃ C C₀ a : ℝ, 1 ≤ C ∧ 1 ≤ C₀ ∧ 0 < a ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        let r : ℕ := 3 ^ k
        let s := Real.sqrt (planarCumulativeEnergy plane.model r)
        0 < s ∧ ∃ L : ℝ,
          IsLeast {v : ℝ | (∃ m : ℕ, v = 2 ^ m) ∧ C₀ * r * s ^ x ≤ v} L ∧
          let Q := smallSquare r (by positivity)
          let g := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) Q 0
          let A : Mat := fun i j => ∫ ω, rawCellMatrix4 Q (g.toFun ω) 1 one_pos i j ∂law plane.model
          let u := (A 2 2)⁻¹
          let d := 2 * (A 0 0 * A 2 2 - 1)
          let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 Q (g.toFun ω) 1 one_pos
            (Real.sqrt s)⁻¹ i j ∂law plane.model
          ‖B - 1‖ ≤ C * Real.log r ^ (-a) ∧ |u / s - 1| + d ≤ C * Real.log r ^ (-a) := by
  obtain ⟨x, hxβ, hx, C₀, ν₀, D, hC₀, hν₀, hD, i, hi⟩ := exists_planar_common_rate_bound_large plane S hS P hmix
  obtain ⟨θ, K, hθ, hK, hcont⟩ := exists_planar_original_rate_bound plane hν₀
  let a := θ / 8
  let M := K * D ^ θ
  have ha : 0 < a := by dsimp only [a]; positivity
  have hM : 0 < M := mul_pos (zero_lt_one.trans_le hK) (Real.rpow_pos_of_pos hD _)
  have ht : Tendsto (fun k : ℕ => (((3 : ℕ) ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)
  have hlim := ((tendsto_rpow_neg_atTop ha).comp (Real.tendsto_log_atTop.comp ht)).const_mul M
  rw [mul_zero] at hlim
  obtain ⟨j, hj⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨x, hxβ, hx, 1 + 10 * M, C₀, a, by linarith, hC₀, ha, max i j, ?_⟩
  intro k hk r s
  obtain ⟨hs, hε, hε', L, hL, hreal⟩ := hi k ((le_max_left _ _).trans hk)
  refine ⟨hs, L, hL, ?_⟩
  intro Q g A u d B
  have hr : 0 < r := by dsimp only [r]; positivity
  have hl := Real.log_nonneg (show 1 ≤ (r : ℝ) by exact_mod_cast hr)
  have hδ : 0 ≤ Real.log r ^ (-a) := Real.rpow_nonneg hl _
  have hB : ‖B - 1‖ ≤ M * Real.log r ^ (-a) := by
    refine (hcont hr L hs hε hε' hreal).trans_eq ?_
    change K * (D * Real.log r ^ (-(1 / 8) : ℝ)) ^ θ = _
    rw [Real.mul_rpow hD.le (Real.rpow_nonneg hl _), ← Real.rpow_mul hl,
      show (-(1 / 8) : ℝ) * θ = -a by dsimp only [a]; ring]
    exact (mul_assoc _ _ _).symm
  have hsmall : M * Real.log r ^ (-a) ≤ 1 / 2 := hj k ((le_max_right _ _).trans hk)
  have hdef : |u / s - 1| + d ≤ 10 * (M * Real.log r ^ (-a)) :=
    planar_rate_defect plane hr L hs (mul_nonneg hM.le hδ) hsmall hB
  constructor
  · exact hB.trans (mul_le_mul_of_nonneg_right (by linarith only [hM]) hδ)
  · linarith only [hdef, hδ]

theorem exists_planar_rate_one :
    ∃ x : ℕ, 1 ≤ x ∧ ∃ C C₀ a : ℝ, 1 ≤ C ∧ 1 ≤ C₀ ∧ 0 < a ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        let r : ℕ := 3 ^ k
        let s := Real.sqrt (planarCumulativeEnergy plane.model r)
        0 < s ∧ ∃ L : ℝ,
          IsLeast {v : ℝ | (∃ m : ℕ, v = 2 ^ m) ∧ C₀ * r * s ^ x ≤ v} L ∧
          let Q := smallSquare r (by positivity)
          let g := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) Q 0
          let A : Mat := fun i j => ∫ ω, rawCellMatrix4 Q (g.toFun ω) 1 one_pos i j ∂law plane.model
          let u := (A 2 2)⁻¹
          let d := 2 * (A 0 0 * A 2 2 - 1)
          let B : Mat := fun i j => ∫ ω, normalizedCellMatrix4 Q (g.toFun ω) 1 one_pos
            (Real.sqrt s)⁻¹ i j ∂law plane.model
          ‖B - 1‖ ≤ C * Real.log r ^ (-a) ∧ |u / s - 1| + d ≤ C * Real.log r ^ (-a) := by
  obtain ⟨x, _, h⟩ := exists_planar_rate_one_large plane S hS P hmix
  exact ⟨x, h⟩


end
end SquareIce.FiniteCell.ShortInterval
