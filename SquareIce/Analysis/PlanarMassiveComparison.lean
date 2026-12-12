import SquareIce.Analysis.PlanarMassiveResolvent
import SquareIce.Analysis.PlanarMassiveResponseBound
import SquareIce.Analysis.PlanarMassiveEnergy
import SquareIce.Analysis.PlanarMassiveDiscrepancy

/-! # Proposition 6.7. Comparison of the cell and massive responses -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
open SquareIce.CelisoDuality.AEChangingCellResidual

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- We write the scaled response as the quadratic form of the inverse of
$mI-2(νS+A)$ applied to the full height forcing. The mass in the
generator resolvent is $m/2$, and the forcing is minus twice the drift. -/
theorem scaledMassiveResponse_eq_fullForcing_inverse (D : StationaryModel)
    {ν m : ℝ} (hν : 0 ≤ ν) (hm : 0 < m) :
    ∃ M : D.H ≃L[ℂ] D.H,
      (∀ v, M v = (m : ℂ) • v -
        (2 : ℂ) • ((ν : ℂ) • D.symmetricPart v + D.skewPart v)) ∧
      ∀ p : Fin 2 → ℝ, D.scaledMassiveResponse hν (half_pos hm) (D.driftXi p) =
        (inner ℂ (D.fullForcing p) (M.symm (D.fullForcing p))).re := by
  let P := D.dissipativeSkewPair.scaleSymmetric ν hν
  have he : D.scaledStreamMassiveOperator m ν = (2 : ℂ) • P.minus (m / 2) := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      D.scaledStreamMassiveOperator_two_lambda (lambda := m / 2) hν
  have hb : Function.Bijective (D.scaledStreamMassiveOperator m ν) := by
    rw [he]
    have h₂ : (2 : ℂ) ≠ 0 := by norm_num
    constructor
    · intro v w h
      exact (P.minus_bijective (half_pos hm)).1 (smul_right_injective D.H h₂ h)
    · intro w
      obtain ⟨v, hv⟩ := (P.minus_bijective (half_pos hm)).2 ((2 : ℂ)⁻¹ • w)
      exact ⟨v, by rw [smul_apply, hv, smul_inv_smul₀ h₂]⟩
  let M := ContinuousLinearEquiv.ofBijective (D.scaledStreamMassiveOperator m ν)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  refine ⟨M, ?_, ?_⟩
  · intro v
    change D.scaledStreamMassiveOperator m ν v = _
    rw [D.scaledStreamMassiveOperator_eq]
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    module
  · intro p
    let u := (P.minusEquiv (half_pos hm)).symm (D.driftXi p)
    have hu : P.minus (m / 2) u = D.driftXi p := P.minus_apply_inverse (half_pos hm) _
    have hw : M.symm (D.fullForcing p) = -u := by
      apply M.injective
      rw [M.apply_symm_apply, map_neg, D.fullForcing_eq_neg_two_driftXi]
      change _ = -D.scaledStreamMassiveOperator m ν u
      rw [he, smul_apply, hu, neg_smul]
    rw [hw, D.fullForcing_eq_neg_two_driftXi, inner_neg_right, inner_smul_left]
    change 2 * (inner ℂ (D.driftXi p) u).re = _
    simp

/-- Proposition 6.7 at any sufficiently large triadic side and any dyadic
cutoff satisfying the scale bounds of Proposition 6.6. We allow all unit
directions. The parameter of the generator resolvent is half the mass. -/
theorem exists_planar_massive_comparison
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice plane.model.π)
    (hcross : O1AECount.AEInterface plane.model E) (hS : CoherentE3Input plane.model)
    {K a : ℝ} (hK : 0 < K) (ha : 0 < a) (hβ : 824 ≤ a * S.beta)
    (x : ℕ) (hx : a + 1 ≤ (x : ℝ)) :
    ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (n : ℕ) {ν : ℝ} (hν : 1 ≤ ν),
      let D := plane.model
      let r : ℕ := 3 ^ k
      let R := (2 : ℝ) ^ n
      let U := smallSquare r (by positivity)
      let hν₀ := zero_lt_one.trans_le hν
      let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0
      let A : Mat := fun i j => ∫ b, rawCellMatrix4 U (g.toFun b) ν hν₀ i j ∂law D
      let s := (A 2 2)⁻¹
      let d := 2 * (A 0 0 * A 2 2 - 1)
      let m := ((r : ℝ) ^ 2 * s ^ 2)⁻¹
      K⁻¹ * Real.sqrt (Real.log r) ≤ s →
      K⁻¹ * s ^ x ≤ R / r → R / r ≤ K * s ^ x →
      d ≤ K * s ^ (-(1 / 2) : ℝ) →
      ∃ hm : 0 < m, ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ^ 2 = 1 →
        |D.scaledMassiveResponse hν₀.le (half_pos hm) (D.driftXi p.ofLp) - (s - ν)| ≤
          C * (s * Real.sqrt d + 1) := by
  have hf := RealPlanarRadiusCutoff.ae_finiteComponentAt_of_source S
  obtain ⟨M, hM, k₀, hscale⟩ := exists_planar_massive_scale_bounds hK ha x hx
  obtain ⟨B, hB, hdisc⟩ := exists_planar_massive_discrepancy plane S E hcross hS hf hM ha hβ
  obtain ⟨C, hC, hbound⟩ := exists_planar_massive_response_bound hB
  refine ⟨C, hC, k₀, ?_⟩
  intro k hk n ν hν D r R U hν₀ g A s d m hsize hlo hhi hd
  have hr : 0 < r := by positivity
  obtain ⟨hs, hd₁, _, hlog, hwidth⟩ := hscale k hk (n := n) hsize hlo hhi hd
  have hd₀ : 0 ≤ d := (planar_long_old_mean plane hr R hν₀).2.1
  have hs₀ := zero_lt_one.trans_le hs
  have hm : 0 < m := by dsimp only [m]; positivity
  refine ⟨hm, ?_⟩
  intro p hp
  let P := pair p (s • p)
  let u := fun b => (localPotential U ν hν₀ (g.toFun b) P).1
  have hu : VertexL2 D U u := fun z => g.memLp_comp 2 (fun f => (localPotential U ν hν₀ f P).1 z)
  have he : |massiveEnergy D U m ν u - (s - ν)| ≤ 2 * ν⁻¹ * s⁻¹ + s * Real.sqrt d :=
    (planar_massive_cell_energy plane hr R hν₀ p hp hd₁).2.2.2.2
  obtain ⟨v, hv, hres, hvE, hvlim⟩ := exists_planar_massive_resolvent D hf hm hν₀ p.ofLp
  have hV : massiveEnergy D U m ν (massiveTest U v) =
      D.scaledMassiveResponse hν₀.le (half_pos hm) (D.driftXi p.ofLp) := by
    rw [massiveEnergy, integral_massiveTest_vertex U hv, integral_massiveTest_gradient U hv, hvE]
  have hΔ := hdisc hr n hν p hp hd₁ hlog hwidth v hv hres hvlim
  have hcmp := abs_massiveEnergy_sub_le D U hm hν₀ (VertexL2.massiveTest U hv) hu
  rw [← hV]
  exact hbound hν hs hd₀ hd₁ (massiveEnergy_nonneg D U hm hν₀)
    (massiveEnergy_nonneg D U hm hν₀) (massiveEnergy_nonneg D U hm hν₀) he hcmp hΔ

/-- We can choose the same exponent, radii and matrices for the estimates
of Propositions 6.6 and 6.7 at every sufficiently large triadic side. -/
theorem exists_planar_eventually_massive_comparison
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice plane.model.π)
    (hcross : O1AECount.AEInterface plane.model E) (hS : CoherentE3Input plane.model)
    (P : ActualUniformDKKLMCircuitInput plane.model) (hmix : RaySpinka.ConditionalLocalMixing plane.model) :
    ∀ xMin : ℕ, ∃ x ≥ xMin, ∃ ν₀ ≥ (1 : ℝ), ∀ {ν : ℝ} (hν : 1 ≤ ν), ν₀ ≤ ν →
      ∃ K > (0 : ℝ), ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ n : ℕ,
        let D := plane.model
        let r : ℕ := 3 ^ k
        let R := (2 : ℝ) ^ n
        let U := smallSquare r (by positivity)
        let hν₀ := zero_lt_one.trans_le hν
        let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0
        let A : Mat := fun i j => ∫ b, rawCellMatrix4 U (g.toFun b) ν hν₀ i j ∂law D
        let s := (A 2 2)⁻¹
        let d := 2 * (A 0 0 * A 2 2 - 1)
        let m := ((r : ℝ) ^ 2 * s ^ 2)⁻¹
        K⁻¹ * Real.sqrt (Real.log r) ≤ s ∧ s ≤ K * Real.sqrt (Real.log r) ∧
        K⁻¹ * s ^ x ≤ R / r ∧ R / r ≤ K * s ^ x ∧
        0 ≤ d ∧ d ≤ K * s ^ (-(1 / 2) : ℝ) ∧
        ∃ hm : 0 < m, ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ^ 2 = 1 →
          |D.scaledMassiveResponse hν₀.le (half_pos hm) (D.driftXi p.ofLp) - (s - ν)| ≤
            C * (s * Real.sqrt d + 1) := by
  intro xMin
  let a := 824 / S.beta
  have ha : 0 < a := div_pos (by norm_num) S.beta_pos
  have hβ : 824 ≤ a * S.beta := (div_le_iff₀ S.beta_pos).1 le_rfl
  obtain ⟨x, hx, ν₀, hν₀, hcells⟩ :=
    exists_planar_eventually_cell_bounds plane S E hcross hS P hmix (max xMin ⌈a + 1⌉₊)
  have hx' : a + 1 ≤ (x : ℝ) :=
    (Nat.le_ceil (a + 1)).trans (by exact_mod_cast (le_max_right _ _).trans hx)
  refine ⟨x, (le_max_left _ _).trans hx, ν₀, hν₀, ?_⟩
  intro ν hν hν'
  obtain ⟨K, hK, k₁, hcell⟩ := hcells hν hν'
  obtain ⟨C, hC, k₂, hcmp⟩ := exists_planar_massive_comparison plane S E hcross hS hK ha hβ x hx'
  refine ⟨K, hK, C, hC, max k₁ k₂, ?_⟩
  intro k hk
  obtain ⟨hk₁, hk₂⟩ := max_le_iff.mp hk
  obtain ⟨n, hs, hs', hlo, hhi, hd, hd'⟩ := hcell k hk₁
  exact ⟨n, hs, hs', hlo, hhi, hd, hd', hcmp k hk₂ n hν hs hlo hhi hd'⟩

end
end SquareIce.FiniteCell.ShortInterval
