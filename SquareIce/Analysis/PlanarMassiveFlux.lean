import SquareIce.Analysis.PlanarMassiveCellMoments
import SquareIce.Analysis.PlanarMassiveTail
import SquareIce.Analysis.PlanarShortCellAveraging

/-! # The weak residual of the planar cell at higher cutoffs

On a single cell we subtract the value of the omitted stream at the corner.
We keep the resulting constant flux explicitly in the weak identity.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped Matrix Matrix.Norms.L2Operator BigOperators InnerProductSpace ENNReal NNReal
open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.CelisoDuality.AEChangingCellResidual

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- The local flux after subtracting the constant stream $c$ from the increment. -/
def massiveCellFlux (U : Rect) {ν : ℝ} (hν : 0 < ν) (g g' : Face U → ℝ) (c : ℝ)
    (P : Datum2) : EdgeField U :=
  let F := localGradient U ν hν g P
  ν • (F - localResidual U ν hν g P) + streamOperator U (fun f => g' f - g f - c) F

/-- For every test function on all vertices of the cell, we identify the
constant part of the omitted stream. The test need not vanish on the boundary. -/
theorem massiveCellFlux_weak (U : Rect) {ν : ℝ} (hν : 0 < ν) (g g' : Face U → ℝ) (c : ℝ)
    (P : Datum2) (v : Vertex U → ℝ) :
    let F := localGradient U ν hν g P
    let u := localPotential U ν hν g P
    let G := gradient U v
    inner ℝ G (ν • dirichletGradient U u + streamOperator U g' F) =
      inner ℝ G (massiveCellFlux U hν g g' c P) +
      inner ℝ G (datumConstant U (WithLp.snd P) - ν • datumConstant U (WithLp.fst P)) +
      inner ℝ G (constantField U (gaugeMap c (WithLp.fst P).ofLp)) := by
  intro F u G
  have hF : F = datumConstant U (WithLp.fst P) + dirichletGradient U u :=
    gradient_localPotential U ν hν g P
  have hG : G ∈ pot U := ⟨v, rfl⟩
  have hJ : datumConstant U (WithLp.snd P) - localFlux U ν hν g P ∈ solZero U :=
    (localVariation_mem U ν hν g P).2
  have hj := (Submodule.mem_orthogonal _ _).mp hJ G hG
  rw [inner_sub_right, sub_eq_zero] at hj
  have hK := (Submodule.mem_orthogonal _ _).mp
    (streamOperator_const_dirichletGradient_solZero U c u) G hG
  have hc : inner ℝ G (streamOperator U (fun _ => c) F) =
      inner ℝ G (constantField U (gaugeMap c (WithLp.fst P).ofLp)) := by
    rw [hF, map_add, inner_add_right, hK, add_zero]
    exact congrArg (inner ℝ G) (streamOperator_const_constant U c (WithLp.fst P).ofLp)
  have hsplit : streamOperator U g' = streamOperator U g +
      (streamOperator U (fun f => g' f - g f - c) + streamOperator U (fun _ => c)) := by
    rw [← streamOperator_add, ← streamOperator_add]
    congr 1
    funext f
    ring
  have hr := local_residual_identity U ν hν g P
  change ν • F + streamOperator U g F - localFlux U ν hν g P =
    ν • (F - localResidual U ν hν g P) at hr
  change _ = inner ℝ G (ν • (F - localResidual U ν hν g P) +
    streamOperator U (fun f => g' f - g f - c) F) + _ + _
  rw [← hr, hsplit]
  simp only [LinearMap.add_apply, inner_add_right, inner_sub_right, real_inner_smul_right, hc, hj]
  have he : inner ℝ G F = inner ℝ G (datumConstant U (WithLp.fst P)) +
      inner ℝ G (dirichletGradient U u) := by rw [hF, inner_add_right]
  rw [he]
  ring

private theorem lpNorm_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 = ∫ ω, f ω ^ 2 ∂μ := by
  rw [← toReal_eLpNorm hf.aestronglyMeasurable, ← Lp.norm_toLp f hf,
    SquareIce.Analysis.norm_Lp_pow_eq_integral (by decide : 0 < 2)]
  simp only [Real.norm_eq_abs, sq_abs]
  exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun x => x ^ 2))

private theorem lpNorm_massiveCellFlux_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {U : Rect} {ν : ℝ} (hν : 0 < ν) (P : Datum2)
    (g : FiniteRangeMap α (Face U → ℝ)) (g' : α → Face U → ℝ) (c δ : α → ℝ)
    (hδ : ∀ ω f, |g' ω f - g.toFun ω f - c ω| ≤ δ ω) (hm : MemLp δ 4 μ)
    {s d A B : ℝ} (hs : 1 ≤ s) (hA : 1 ≤ A)
    (hd : ν * localDifferenceMoment U g μ ν hν P = s * d / 2)
    (hF : (∫ ω, ‖localGradient U ν hν (g.toFun ω) P‖ ^ 4 ∂μ) ≤ A * s ^ 4)
    (hB : lpNorm δ 4 μ ≤ B * s⁻¹ ^ 100) :
    lpNorm (fun ω => ‖massiveCellFlux U hν (g.toFun ω) (g' ω) (c ω) P‖) 2 μ ≤
      Real.sqrt (ν * (s * d / 2)) + (2 * B * A) * s⁻¹ ^ 99 := by
  let F := fun ω => ‖localGradient U ν hν (g.toFun ω) P‖
  let Z := fun ω => ‖localGradient U ν hν (g.toFun ω) P - localResidual U ν hν (g.toFun ω) P‖
  have hZ : MemLp Z 2 μ := g.memLp_comp _ (fun a =>
    ‖localGradient U ν hν a P - localResidual U ν hν a P‖)
  have hFm : MemLp F 4 μ := g.memLp_comp _ (fun a => ‖localGradient U ν hν a P‖)
  have hF₄ : lpNorm F 4 μ ≤ A * s := by
    apply (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) (by decide : 4 ≠ 0)).mp
    rw [lpNorm_fourth_pow hFm, mul_pow]
    simp only [F, Real.norm_of_nonneg (norm_nonneg _)]
    exact hF.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hA (by decide)) (by positivity))
  let _ : ENNReal.HolderTriple 4 4 2 := holderSame (p := 4) (q := 2) (by norm_num) (by norm_num)
  have h₁ : MemLp (ν • Z) 2 μ := hZ.const_smul ν
  have h₂ : MemLp ((2 : ℝ) • (δ * F)) 2 μ := (hFm.mul' hm).const_smul _
  refine (lpNorm_mono_real (h₁.add h₂) ?_).trans
    ((lpNorm_add_le h₁ (by norm_num)).trans (add_le_add ?_ ?_))
  · intro ω
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hν.le]
    exact add_le_add le_rfl ((streamOperator_norm_apply_le U _ _ (hδ ω)).trans_eq
      (mul_assoc _ _ _))
  · rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hν.le]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, lpNorm_two_sq hZ, ← hd, sq, mul_assoc]
    exact le_rfl
  · have hs₀ := zero_lt_one.trans_le hs
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine (mul_le_mul_of_nonneg_left ((lpNorm_mul_le hm hFm).trans
      (mul_le_mul hB hF₄ lpNorm_nonneg (lpNorm_nonneg.trans hB))) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    rw [show (100 : ℕ) = 99 + 1 from rfl, pow_succ]
    field_simp

/-- For the planar cell of side $r$ we control the weak residual in $L^2$
at every dyadic upper cutoff. Only the lower cutoff enters the hypotheses. -/
theorem exists_lpNorm_planar_massive_flux
    (plane : E1.BalancedPlaneLimit) {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice plane.model.π)
    (hcross : O1AECount.AEInterface plane.model E) (hS : CoherentE3Input plane.model)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂plane.model.π, FiniteComponentAt i.1 ω)
    {K a : ℝ} (hK : 0 < K) (ha : 0 < a) (hβ : 824 ≤ a * S.beta) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℕ} (hr : 0 < r) {n j : ℕ} (hnj : n ≤ j)
      {ν : ℝ} (hν : 1 ≤ ν) (p : EuclideanSpace ℝ (Fin 2)), ‖p‖ ^ 2 = 1 →
      let R := (2 : ℝ) ^ n
      let L := (2 : ℝ) ^ j
      let U := smallSquare r hr
      let hν₀ := zero_lt_one.trans_le hν
      let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0
      let g' := cellData (Iic (L - 2)) ⌈L⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L])) U 0
      let c := phaseField (Ioc (R - 2) (L - 2)) ⌈L⌉₊ (fun _ h =>
        (mem_Ioc.mp h).2.trans (by linarith [Nat.le_ceil L]))
      let A : Mat := fun i k => ∫ ω, rawCellMatrix4 U (g.toFun ω) ν hν₀ i k ∂law plane.model
      let s := (A 2 2)⁻¹
      let d := 2 * (A 0 0 * A 2 2 - 1)
      let P := pair p (s • p)
      let Z := fun b : Ω => ‖massiveCellFlux U hν₀ (g.toFun b) (g'.toFun b) (c.toFun b.2 b.1 0) P‖
      d ≤ 1 → 4 ≤ (r : ℝ) → (r : ℝ) ≤ R / 16 →
      1 + Real.log (2 + R) ≤ K * s ^ 2 →
      5 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ K * s ^ 2 →
      (r : ℝ) / R ≤ 10 * s ^ (-a) →
      MemLp Z 2 (law plane.model) ∧
        lpNorm Z 2 (law plane.model) ≤ Real.sqrt (ν * (s * d / 2)) + C * s⁻¹ ^ 99 := by
  obtain ⟨B, hB, htail⟩ := exists_lpNorm_planar_massive_tail_four S E hcross hS hf hK ha hβ
  obtain ⟨A₀, _, hcell⟩ := exists_planar_massive_cell_fourth E hcross hS hf hK
  have hA : 1 ≤ max 1 A₀ := le_max_left _ _
  refine ⟨2 * B * max 1 A₀, by positivity, ?_⟩
  intro r hr n j hnj ν hν p hp R L U hν₀ g g' c A s d P Z hd hr₄ hrR hlog hcard hratio
  have hνs : ν ≤ s := (planar_long_old_mean plane hr R hν₀).1
  have hs := hν.trans hνs
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRL : R ≤ L := pow_le_pow_right₀ (by norm_num) hnj
  have hM : L - 2 ≤ (⌈L⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil L]
  have hK' : R - 2 ≤ (⌈R⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil R]
  let T := planarChangedCellTileData Nat.one_pos hr 0 hRL hM
  let q : Fin 1 × Fin 1 := (0, 0)
  let z : Face U := (⟨0, hr⟩, ⟨0, hr⟩)
  have hold (b : Ω) : (T b).oldTile q = g.toFun b := by
    have hq : (((q.1.val : ℤ) * r), ((q.2.val : ℤ) * r)) = (0 : Lattice) := by
      ext <;> simp [q]
    simpa only [T, hq, g, U] using planarChangedCell_oldTile_eq Nat.one_pos hr hRL hM hK' b q
  have hnew (b : Ω) : (T b).newTile q = g'.toFun b := by
    funext f
    change phaseValue (Iic (L - 2)) ⌈L⌉₊ b.2 (0 + (((0 * r + f.1.val : ℕ) : ℤ),
      ((0 * r + f.2.val : ℕ) : ℤ))) b.1 = phaseValue (Iic (L - 2)) ⌈L⌉₊ b.2
      (0 + ((f.1.val : ℤ), (f.2.val : ℤ))) b.1
    simp
  have hcentre (b : Ω) : (T b).shearCentre q = c.toFun b.2 b.1 0 := by
    have h := planarChangedCellTileData_increment Nat.one_pos hr 0 hRL hM b q z
    change (planarChangedCellTileData Nat.one_pos hr 0 hRL hM b).increment q z = _
    simpa [tileFacePosition, tileFace, tileIndex, q, z, c, ← Prod.zero_eq_mk,
      RealPlanarRadiusCutoff.phaseField, RealPlanarRadiusCutoff.preimage_add_two_Ioc] using h
  constructor
  · let X := fun t : ChangedCellTileData 1 r Nat.one_pos hr =>
      ‖massiveCellFlux U hν₀ (t.oldTile q) (t.newTile q) (t.shearCentre q) P‖
    have he : Z = fun b => X (T b) := by
      funext b
      simp only [Z, X, hold, hnew, hcentre]
    rw [he]
    exact (planarChangedCellObservable Nat.one_pos hr 0 hRL hM X).memLp_comp 2 id
  · have hF := (hcell U hν hνs hR hlog p hp).1
    have he := (planar_massive_cell_energy plane hr R hν₀ p hp hd).2.1
    refine lpNorm_massiveCellFlux_le hν₀ P g g'.toFun (fun b => c.toFun b.2 b.1 0)
      (fun b => (T b).oscillation q) ?_
      (memLp_planarChangedCell_oscillation Nat.one_pos hr plane.model 0 q hRL hM 4) hs hA he
      (hF.trans (mul_le_mul_of_nonneg_right (le_max_right 1 A₀) (by positivity)))
      (htail Nat.one_pos hr 0 q hnj hM hs hr₄ hrR hcard hratio)
    intro ω f
    simpa only [ChangedCellTileData.increment, hnew, hold, hcentre] using
      (T ω).abs_increment_sub_centre_le_oscillation q f

end
end SquareIce.FiniteCell.ShortInterval
