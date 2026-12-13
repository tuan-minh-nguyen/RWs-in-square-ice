import SquareIce.Analysis.MassiveResponse.MassiveIdentity
import SquareIce.Analysis.MassiveResponse.MassiveEstimate

/-! # Massive norm of the difference between the cell and stationary correctors -/

set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.CelisoDuality.AEChangingCellResidual

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem corner_error_le {s r A B V N : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hA : 0 < A) (hB : 0 < B) (hN : 0 ≤ N) (p : EuclideanSpace ℝ (Fin 2))
    (hp : ‖p‖ ^ 2 = 1) (h : N ≤ r * s * Real.sqrt V) :
    (|p.ofLp 0| + |p.ofLp 1|) * (B * s⁻¹ ^ 100) * N / r ≤
      (A + 2 * B) * s⁻¹ ^ 99 * Real.sqrt V := by
  have hp' : |p.ofLp 0| + |p.ofLp 1| ≤ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs] at hp
    nlinarith [sq_nonneg (|p.ofLp 0| - 1), sq_nonneg (|p.ofLp 1| - 1)]
  calc
    _ ≤ 2 * (B * s⁻¹ ^ 100) * (r * s * Real.sqrt V) / r := by gcongr
    _ = (2 * B) * s⁻¹ ^ 99 * Real.sqrt V := by
      rw [show (100 : ℕ) = 99 + 1 from rfl, pow_succ]
      field_simp
    _ ≤ _ := by gcongr; linarith

/-- The mean squared discrepancy in the massive energy, with the stationary
corrector characterized by convergence of its cutoff equations in $L^2$. -/
theorem exists_planar_massive_discrepancy
    (plane : E1.BalancedPlaneLimit) {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice plane.model.π)
    (hcross : O1AECount.AEInterface plane.model E) (hS : CoherentE3Input plane.model)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂plane.model.π, FiniteComponentAt i.1 ω)
    {K a : ℝ} (hK : 0 < K) (ha : 0 < a) (hβ : 824 ≤ a * S.beta) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℕ} (hr : 0 < r) (n : ℕ)
      {ν : ℝ} (hν : 1 ≤ ν) (p : EuclideanSpace ℝ (Fin 2)), ‖p‖ ^ 2 = 1 →
      let D := plane.model
      let R := (2 : ℝ) ^ n
      let U := smallSquare r hr
      let hν₀ := zero_lt_one.trans_le hν
      let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0
      let A : Mat := fun i k => ∫ ω, rawCellMatrix4 U (g.toFun ω) ν hν₀ i k ∂law D
      let s := (A 2 2)⁻¹
      let d := 2 * (A 0 0 * A 2 2 - 1)
      let P := pair p (s • p)
      let m := ((r : ℝ) ^ 2 * s ^ 2)⁻¹
      let u := fun b => (localPotential U ν hν₀ (g.toFun b) P).1
      d ≤ 1 → 1 + Real.log (2 + R) ≤ K * s ^ 2 →
      (∀ l : ℕ, r ≤ l → l ≤ r + 1 → 4 ≤ (l : ℝ) ∧ (l : ℝ) ≤ R / 16 ∧
        5 + Real.logb 2 (2 + (l : ℝ) ^ 2) ≤ K * s ^ 2 ∧ (l : ℝ) / R ≤ 10 * s ^ (-a)) →
      ∀ v : Ω → ℝ, MemLp v 2 (law D) → (∀ L, MemLp (massiveStencil m ν p.ofLp L v) 2 (law D)) →
      Tendsto (fun L : ℝ => lpNorm (massiveStencil m ν p.ofLp L v) 2 (law D)) atTop (𝓝 0) →
      let V := massiveEnergy D U m ν (massiveTest U v)
      let Δ := massiveEnergy D U m ν (fun b => massiveTest U v b - u b)
      Δ ≤ (Real.sqrt (2 * ν⁻¹ * s⁻¹) + (Real.sqrt (ν * (s * d / 2)) + C * s⁻¹ ^ 99) /
        Real.sqrt ν) * Real.sqrt Δ + C * s⁻¹ ^ 99 * Real.sqrt V := by
  obtain ⟨α, hα, hflux⟩ := exists_lpNorm_planar_massive_flux plane S E hcross hS hf hK ha hβ
  obtain ⟨β, hβ', hcorner⟩ := exists_integral_planar_massive_corner S E hcross hS hf hK ha hβ
  let C := α + 2 * β
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro r hr n ν hν p hp D R U hν₀ g A s d P m u hd hlog hsc v hv hres hlim V Δ
  have hνs : ν ≤ s := (planar_long_old_mean plane hr R hν₀).1
  have hs := hν₀.trans_le hνs
  have hm : 0 < m := by dsimp [m]; positivity
  let W := fun b => massiveTest U v b - u b
  have hu : VertexL2 D U u := fun x => g.memLp_comp _ (fun a => (localPotential U ν hν₀ a P).1 x)
  have hW : VertexL2 D U W := (VertexL2.massiveTest U hv).sub hu
  have hmass : m * (∫ b, vertexInner U (u b) (u b) ∂law D) ≤ 2 * ν⁻¹ * s⁻¹ := by
    have h := (planar_massive_cell_energy plane hr R hν₀ p hp hd).2.2.2.1
    change cellPotentialMoment U g (law D) ν hν₀ P ≤ 2 * ν⁻¹ * (r : ℝ) ^ 2 * s at h
    refine (mul_le_mul_of_nonneg_left h hm.le).trans_eq ?_
    dsimp only [m]
    field_simp
  have hU := massive_vertex_error_le hm hν₀ hW hu hmass
  have hV := massive_test_norm_le U (Nat.cast_pos.mpr hr) hs hν₀ hv
  have hsca := hsc r le_rfl (Nat.le_succ _)
  have hscb := hsc (r + 1) (Nat.le_succ _) le_rfl
  let Q := Real.sqrt (∫ b, vertexInner U (W b) (W b) ∂law D)
  let M := (Real.sqrt (2 * ν⁻¹ * s⁻¹) + (Real.sqrt (ν * (s * d / 2)) + C * s⁻¹ ^ 99) /
        Real.sqrt ν) * Real.sqrt Δ + C * s⁻¹ ^ 99 * Real.sqrt V
  have ht : Tendsto (fun j : ℕ => M + Q * lpNorm (massiveStencil m ν p.ofLp (2 ^ j) v) 2 (law D))
      atTop (𝓝 M) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      (tendsto_const_nhds (x := M)).add ((tendsto_const_nhds (x := Q)).mul
        (hlim.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))))
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop n] with j hj
  let L := (2 : ℝ) ^ j
  let g' := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) U 0
  let c := phaseField (Ioc (R - 2) (L - 2)) ⌈L⌉₊ (fun _ h =>
    (mem_Ioc.mp h).2.trans (by linarith [Nat.le_ceil L]))
  let c₀ := fun b : Ω => c.toFun b.2 b.1 0
  let F := fun b => massiveCellFlux U hν₀ (g.toFun b) (g'.toFun b) (c₀ b) P
  let B := fun b => inner ℝ (gradient U (massiveTest U v b))
    (constantField U (gaugeMap (c₀ b) p.ofLp))
  obtain ⟨hF, hF'⟩ := hflux hr hj hν p hp hd hsca.1 hsca.2.1 hlog hsca.2.2.1 hsca.2.2.2
  have hbound : lpNorm (fun b => ‖F b‖) 2 (law D) ≤ Real.sqrt (ν * (s * d / 2)) + C * s⁻¹ ^ 99 := by
    refine hF'.trans ?_
    have hac : α ≤ C := by dsimp only [C]; linarith
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hac (by positivity))
  have hJ := massive_gradient_error_le hm hν₀ hW (F := F) hF hbound
  obtain ⟨hB, hB'⟩ := hcorner hr hj (hν.trans hνs) hscb.1 hscb.2.1 hscb.2.2.1 hscb.2.2.2 hv p.ofLp
  have hcorn : |∫ b, B b ∂law D| ≤ C * s⁻¹ ^ 99 * Real.sqrt V :=
    hB'.trans (corner_error_le hs (Nat.cast_pos.mpr hr) hα hβ' lpNorm_nonneg p hp hV)
  have hR := massive_vertex_pairing_le hW (hres L)
  have he := massive_energy_difference_identity hv hr hν₀ m L P g c₀ hB
  change Δ = (∫ b, vertexInner U (W b) (massiveTest U (massiveStencil m ν p.ofLp L v) b) ∂law D) -
      m * (∫ b, vertexInner U (W b) (u b) ∂law D) -
      (∫ b, inner ℝ (gradient U (W b)) (F b) ∂law D) - ∫ b, B b ∂law D at he
  have hU' := mul_le_mul_of_nonneg_left (neg_le_abs (∫ b, vertexInner U (W b) (u b) ∂law D)) hm.le
  have hJ' := (neg_le_abs _).trans hJ
  have hB'' := (neg_le_abs _).trans hcorn
  have hR' := (le_abs_self _).trans hR
  change Δ ≤ M + Q * lpNorm (massiveStencil m ν p.ofLp L v) 2 (law D)
  dsimp only [M, Q]
  change m * |∫ b, vertexInner U (W b) (u b) ∂law D| ≤ _ * Real.sqrt Δ at hU
  change _ ≤ _ * Real.sqrt Δ at hJ'
  linarith only [he, hU', hU, hJ', hB'', hR']

end
end SquareIce.FiniteCell.ShortInterval
