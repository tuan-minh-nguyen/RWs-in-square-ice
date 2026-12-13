import SquareIce.Analysis.MassiveResponse.MassiveCellEnergy

/-! # Fourth moments for the planar minimizing fields at a positive symmetric rate -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Set
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private theorem localGradient_four_le (U : Rect) (g : Face U → ℝ)
    {ν s : ℝ} (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    ‖localGradient U ν (zero_lt_one.trans_le hν) g (pair p (s • p))‖ ^ 4 ≤
      18 * s ^ 4 + 128 * ((area U)⁻¹ * ∑ f : Face U, g f ^ 4) := by
  let hν₀ := zero_lt_one.trans_le hν
  let P := pair p (s • p)
  have he := cellCoarse_le_faceMeanSq U g ν hν₀ P
  have he' : inner ℝ P (CelisoDuality.cellCoarse U g ν hν₀ P) =
      ν * (‖localGradient U ν hν₀ g P‖ ^ 2 + ‖localResidual U ν hν₀ g P‖ ^ 2) :=
    Response.Grid.celmass_coarseEnergy U g ν hν₀ P
  rw [he'] at he
  have hp' : ‖WithLp.fst P‖ ^ 2 = 1 := hp
  have hq' : ‖WithLp.snd P‖ ^ 2 = s ^ 2 := by
    change ‖s • p‖ ^ 2 = s ^ 2
    rw [norm_smul, mul_pow, hp, Real.norm_eq_abs, sq_abs, mul_one]
  rw [hp', hq', mul_one] at he
  have hinv := inv_le_one_of_one_le₀ hν
  have hs₂ := le_self_pow₀ (hν.trans hνs) (by decide : 2 ≠ 0)
  have ha := cellFaceMeanSq_nonneg U g
  have h : ‖localGradient U ν hν₀ g P‖ ^ 2 ≤ 3 * s ^ 2 + 8 * cellFaceMeanSq U g := by
    refine (le_mul_of_one_le_left (sq_nonneg _) hν).trans ?_
    nlinarith only [he, hνs, hs₂, mul_nonneg hν₀.le (sq_nonneg ‖localResidual U ν hν₀ g P‖),
      mul_le_mul_of_nonneg_right hinv ha, mul_le_mul_of_nonneg_right hinv (sq_nonneg s)]
  have hsq := pow_le_pow_left₀ (sq_nonneg _) h 2
  have hJ := cellFaceMeanSq_pow_le_mean_even U g 1
  norm_num only [Nat.reduceAdd, Nat.reduceMul] at hJ
  change ‖localGradient U ν hν₀ g P‖ ^ 4 ≤ _
  nlinarith only [hsq, hJ, sq_nonneg (3 * s ^ 2 - 8 * cellFaceMeanSq U g)]

theorem localPotential_vertexInner_le_gradient (U : Rect) (g : Face U → ℝ)
    {ν : ℝ} (hν : 0 < ν) (P : Datum2) :
    let u := localPotential U ν hν g P
    0 ≤ vertexInner U u.1 u.1 ∧
    vertexInner U u.1 u.1 ≤ (U.m : ℝ) ^ 2 * ‖localGradient U ν hν g P‖ ^ 2 := by
  intro u
  constructor
  · unfold vertexInner
    apply mul_nonneg (inv_nonneg.mpr (area_pos U).le)
    apply Finset.sum_nonneg
    intro x _
    rw [mul_assoc, ← sq]
    exact mul_nonneg (vertexWeight_pos U x).le (sq_nonneg _)
  refine (Response.Grid.dirichlet_poincare_horizontal U u).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h : inner ℝ (datumConstant U (WithLp.fst P)) (dirichletGradient U u) = 0 := by
    rw [datum_constant_inner, datum_mean_potZero U _ ⟨_, rfl⟩, inner_zero_right]
  have he : localGradient U ν hν g P =
      datumConstant U (WithLp.fst P) + dirichletGradient U u := gradient_localPotential U ν hν g P
  rw [he, norm_add_sq_real, h]
  change ‖dirichletGradient U u‖ ^ 2 ≤ _
  linarith only [sq_nonneg ‖datumConstant U (WithLp.fst P)‖]

/-- Both fourth moments in the first step of the cell and massive
response comparison, uniformly in the square side and the symmetric rate. -/
theorem exists_planar_massive_cell_fourth {D : StationaryModel}
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Rect) {ν s R : ℝ} (hν : 1 ≤ ν), ν ≤ s → 1 ≤ R →
      1 + Real.log (2 + R) ≤ K * s ^ 2 →
      ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ^ 2 = 1 →
        let hν₀ := zero_lt_one.trans_le hν
        let P := pair p (s • p)
        let g := cellData (Iic (R - 2)) ⌈R⌉₊ (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) U 0
        let u := fun ω => (localPotential U ν hν₀ (g.toFun ω) P).1
        (∫ ω, ‖localGradient U ν hν₀ (g.toFun ω) P‖ ^ 4 ∂law D) ≤ C * s ^ 4 ∧
        (∫ ω, (vertexInner U (u ω) (u ω)) ^ 2 ∂law D) ≤ (U.m : ℝ) ^ 4 * (C * s ^ 4) := by
  obtain ⟨A, hA, _, hcut⟩ := RealPlanarRadiusCutoff.exists_planarBand_and_cutoff_moment_bounds
    D E hcross hS hf 2 (by norm_num)
  refine ⟨18 + 128 * (A * K ^ 2), by positivity, ?_⟩
  intro U ν s R hν hνs hR hlog p hp hν₀ P g u
  have hI : (fun r : ℝ => r + 2) ⁻¹' Iic R ⊆ Iic ((⌈R⌉₊ : ℝ) + 1) := by
    rw [RealPlanarRadiusCutoff.preimage_add_two_Iic]
    exact Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])
  have hmom (x : Lattice) :
      (∫ ω, RealPlanarRadiusCutoff.cylinder (Iic R) (candidates ⌈R⌉₊ x) x ω ^ 4 ∂D.π) ≤
        A * (K * s ^ 2) ^ 2 := by
    have h := hcut R hR x
    simp only [BandMoments.abs_pow_two_mul] at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by linarith [Real.log_nonneg (show 1 ≤ 2 + R by linarith)]) hlog 2) hA.le
  have hface (z : Face U) :
      (∫ ω, (g.toFun ω z) ^ 4 ∂law D) ≤ A * (K * s ^ 2) ^ 2 := by
    simpa only [g, cellData, zero_add, RealPlanarRadiusCutoff.phaseField_apply_eq_cylinder,
      RealPlanarRadiusCutoff.cylinder_Iic_eq_dual, phaseField, phaseValue, value] using
      RealPlanarRadiusCutoff.integral_phaseField_pow_le D (Iic R) ⌈R⌉₊ 4 hI hmom (z.1.val, z.2.val)
  let f (a : Face U → ℝ) := (area U)⁻¹ * ∑ z, a z ^ 4
  have hmean : (∫ ω, f (g.toFun ω) ∂law D) ≤ A * (K * s ^ 2) ^ 2 := by
    dsimp only [f]
    rw [integral_const_mul, integral_finsetSum _ (fun z _ => g.integrable_comp (fun a => a z ^ 4))]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hface z)
      (inv_nonneg.mpr (area_pos U).le)).trans_eq ?_
    have hcard : (Fintype.card (Face U) : ℝ) = area U := by simp [Face, area, Fintype.card_prod]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← mul_assoc,
      inv_mul_cancel₀ (area_ne_zero U), one_mul]
  have hi := g.integrable_comp (μ := law D) (fun a => ‖localGradient U ν hν₀ a P‖ ^ 4)
  have hF : (∫ ω, ‖localGradient U ν hν₀ (g.toFun ω) P‖ ^ 4 ∂law D) ≤
      (18 + 128 * (A * K ^ 2)) * s ^ 4 := by
    have h := integral_mono hi ((integrable_const (18 * s ^ 4)).add
      ((g.integrable_comp f).const_mul 128)) (fun ω => localGradient_four_le U (g.toFun ω) hν hνs p hp)
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_const _) ((g.integrable_comp f).const_mul _), integral_const_mul,
      integral_const] at h
    rw [integral_const_mul] at h
    simp only [probReal_univ, one_smul] at h
    linarith only [h, hmean]
  refine ⟨hF, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ (U.m : ℝ) ^ 4))
  rw [← integral_const_mul]
  refine integral_mono (g.integrable_comp (fun a => (vertexInner U
    (localPotential U ν hν₀ a P).1 (localPotential U ν hν₀ a P).1) ^ 2)) (hi.const_mul _) ?_
  intro ω
  obtain ⟨hlo, hhi⟩ := localPotential_vertexInner_le_gradient U (g.toFun ω) hν₀ P
  refine (pow_le_pow_left₀ hlo hhi 2).trans_eq ?_
  rw [mul_pow, ← pow_mul, ← pow_mul]

end
end SquareIce.FiniteCell.ShortInterval
