import SquareIce.Analysis.InvariancePrinciple.CovarianceComparison
import SquareIce.Analysis.Normalization.Normalization

/-! # Corollary 1.2 for the square-ice walk -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter MeasureTheory Set
open scoped ENNReal Topology NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open SquareIce.FullPlaneWalk.RealizedTrajectory.Canonical
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.Environment.Torus

private def dyadicIndex (t : ℝ≥0) := Nat.log 2 ⌊(t:ℝ)⌋₊

private lemma dyadic_bounds {t : ℝ≥0} (ht : 1 ≤ (t : ℝ)) :
    (2 : ℝ)^dyadicIndex t ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 * 2^dyadicIndex t := by
  let k := ⌊(t:ℝ)⌋₊
  have hk : 1 ≤ k := (Nat.le_floor_iff t.coe_nonneg).2 (by simpa using ht)
  have h₀ : (2:ℝ)^dyadicIndex t ≤ (k:ℝ) := by
    unfold dyadicIndex
    exact_mod_cast Nat.pow_log_le_self 2 (show k ≠ 0 by omega)
  have h₁ : (k:ℝ) + 1 ≤ ((2:ℕ)^(dyadicIndex t + 1) : ℕ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two k)
  push_cast at h₁
  rw [pow_succ, mul_comm] at h₁
  exact ⟨h₀.trans (Nat.floor_le t.coe_nonneg), (Nat.lt_floor_add_one (t:ℝ)).le.trans h₁⟩

private lemma dyadic_atTop : Tendsto dyadicIndex atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop ((2:ℝ≥0)^k)] with t ht
  exact Nat.le_log_of_pow_le Nat.one_lt_two ((Nat.le_floor_iff t.coe_nonneg).2
    (by exact_mod_cast ht))

private lemma annealed_projection (D : StationaryModel) (U : ℕ → Rect)
    (p : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t)
    (hi : Integrable (fun q => projectedPosition p t q.2 ^ 2) (commonQuenchedLaw D U 0))
    {m : Environment → ℝ} (hm : Measurable m)
    {f : Lattice → ℝ} {c : ℝ} (hf : ∀ z, f z = c * (p 0 * z.1 + p 1 * z.2) ^ 2)
    (he : ∀ ω, m ω = ∫ z, f z ∂timeDisplacementLaw ω 0
      (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)) :
    (∫ ω, m ω ∂D.π) = c * ∫ q, projectedPosition p t q.2 ^ 2 ∂commonQuenchedLaw D U 0 := by
  have hπ : MeasurePreserving (fun a : CommonEnvironment U => a.1.1) (commonLaw D U) D.π :=
    (show MeasurePreserving Prod.fst (law D) D.π from measurePreserving_fst).comp
      (show MeasurePreserving Prod.fst (commonLaw D U) (law D) from measurePreserving_fst)
  rw [← hπ.map_eq, integral_map hπ.measurable.aemeasurable hm.aestronglyMeasurable,
    commonQuenchedLaw, Measure.integral_compProd hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  rw [commonWalk_apply, he, timeDisplacementLaw]
  have hc := measurable_countSkeletonAt realCount t (measurable_realCount t)
  have hd := measurable_subordinatedDisplacement 0
  have hf' := measurable_of_countable f
  have ht' : TorusWalk.timeCut t = t := max_eq_left ht
  simp only [ht']
  rw [integral_map hd.aemeasurable hf'.aestronglyMeasurable,
    ← map_independentQuenchedLaw_realCountSkeletonAt a.1.1 0 t ht,
    integral_map (f := fun q => f (displacement 0 q.2 q.1)) hc.aemeasurable
      (hf'.comp hd).aestronglyMeasurable, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_goodRateTwoGaps_independentQuenchedLaw a.1.1 0] with z hz
  simp only [hf, displacement, sub_zero, countSkeletonAt, realCount,
    ClockBridge.canonicalCount_eq_realizedCount_of_good _ hz]
  rw [← ClockBridge.realizedRealCount_eq_toNNReal]
  rfl

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit)
    {μ₀ : Measure Ω₀} {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)

include S hS P hmix

private lemma dyadic_normalization (T₀ : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun t : ℝ≥0 => paperSpatialScale (planarAmplitude plane.model T₀) t ^ 2 /
      ((t : ℝ) * occupationScale plane.model A (dyadicIndex t))) atTop (𝓝 1) := by
  have h := tendstoUniformlyOn_planarSpatialScale_dyadic plane S hS P hmix T₀ hA
  rw [Metric.tendstoUniformlyOn_iff] at h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [dyadic_atTop.eventually (h ε hε), eventually_ge_atTop (1:ℝ≥0)] with t ht ht₁
  have hb := dyadic_bounds (t := t) (by exact_mod_cast ht₁)
  have hp : 0 < (2:ℝ)^dyadicIndex t := by positivity
  have hc : (t:ℝ) / 2^dyadicIndex t ∈ Icc (1:ℝ) 2 :=
    ⟨(one_le_div hp).mpr hb.1, (div_le_iff₀ hp).mpr hb.2⟩
  specialize ht _ hc
  rw [div_mul_cancel₀ _ hp.ne', dist_comm] at ht
  rw [paperSpatialScale_planarAmplitude]
  exact ht

private theorem projected_moment_limit (T₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2))
    (hp : ‖p‖ ^ 2 = 1) {m : ℝ → Environment → ℝ} (hm : ∀ t, Measurable (m t))
    {f : Lattice → ℝ} {c : ℝ} (hf : ∀ z, f z = c * (p 0 * z.1 + p 1 * z.2) ^ 2)
    (he : ∀ t ω, m t ω = ∫ z, f z ∂timeDisplacementLaw ω 0
      (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)) :
    Tendsto (fun t : ℝ≥0 => (paperSpatialScale (planarAmplitude plane.model T₀) t)⁻¹ ^ 2 *
      ∫ ω, m t ω ∂plane.model.π) atTop (𝓝 c) := by
  obtain ⟨x, _, _, C, C₀, a, K, hC, _, ha, hK, _, hparam⟩ :=
    exists_planar_occupation_parameters plane S hS P hmix
  let A := (x:ℝ) + 202
  have hA : 100 < 1/2 * (A - x) := by unfold A; linarith
  have hA₀ : 0 < A := by unfold A; positivity
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min ha (by norm_num : (0:ℝ) < 1/8))
  obtain ⟨hδa, hδ₁⟩ := lt_min_iff.mp hδ'
  have hγ : (0:ℝ) < 1/2 := by norm_num
  have hγ₁ : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨B, hB, hb⟩ := hparam hγ hγ₁ hA hδ hδa hδ₁ (show (0:ℝ) < 1 by norm_num)
  obtain ⟨W, hW, hw⟩ := exists_common_divergence_bound plane S hS hC hK hparam hγ hγ₁ hA hδ hδa hδ₁
  obtain ⟨V, hV, hv⟩ := exists_commonOmittedForcing_second plane S hS ha hK hparam hγ hγ₁ hA
  let U := occupationCells plane.model A
  let s (t) := occupationScale plane.model A (dyadicIndex t)
  let Y (t : ℝ≥0) := ∫ q, projectedPosition p t q.2 ^ 2 ∂commonQuenchedLaw plane.model U 0
  let L := 1 + 2 * (C*(10+2*B)) + 2 * (4 * (2*C^2*B + 2*C^2*B + 32*V + W))
  have h : ∀ᶠ t : ℝ≥0 in atTop, 0 < (t:ℝ) * s t ∧
      (∫ ω, m t ω ∂plane.model.π) = c * Y t ∧ |Y t - t * s t| ≤ L * (t * s t) * s t ^ (-δ/2) := by
    filter_upwards [dyadic_atTop.eventually hb, dyadic_atTop.eventually hv,
      dyadic_atTop.eventually hw, eventually_ge_atTop (1:ℝ≥0)] with t h₀ h₁ h₂ ht
    have hbnd := dyadic_bounds (t := t) (by exact_mod_cast ht)
    let n := dyadicIndex t
    obtain ⟨hT, _, hs, hε, hε', hrT, _, _, _, _, _, R, hR, _, _, _, _, _, _, hl, _⟩ := h₀
    have hloc := hl p (by nlinarith only [hp])
    have hcut : occupationCutoff plane.model x C₀ A n = R := hR.csInf_eq
    rw [← hcut] at hloc
    have hcomparison := projectedPosition_second_bound plane.model U n
      (occupationSide_pos plane.model A n) (occupationSide_odd plane.model A n) rfl hp
      (zero_lt_one.trans_le hT) hbnd.1 hs hB hC hV hW hδ hδ₁ hε hε' hrT hloc
      (h₁ p hp t t.coe_nonneg hbnd.2) (h₂ p hp t t.coe_nonneg)
    exact ⟨mul_pos (zero_lt_one.trans_le (hT.trans hbnd.1)) (zero_lt_one.trans_le hs),
      annealed_projection plane.model U p t.coe_nonneg hcomparison.1 (hm t) hf (he t), hcomparison.2⟩
  have hs : Tendsto s atTop atTop := (tendsto_occupationScale plane S hS P hmix hA₀).comp dyadic_atTop
  have hlim : Tendsto (fun t : ℝ≥0 => Y t / (t * s t)) atTop (𝓝 1) := by
    have hsmall := ((tendsto_rpow_neg_atTop (half_pos hδ)).comp hs).const_mul L
    rw [mul_zero] at hsmall
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h, hsmall.eventually (gt_mem_nhds hε)] with t ht hl
    rw [Real.dist_eq, div_sub_one ht.1.ne', abs_div, abs_of_pos ht.1]
    apply lt_of_le_of_lt _ hl
    rw [div_le_iff₀ ht.1]
    exact ht.2.2.trans_eq (by simp only [Function.comp_apply, neg_div]; ring)
  have hnorm := dyadic_normalization plane S hS P hmix T₀ hA₀
  have hratio := (hlim.div hnorm one_ne_zero).const_mul c
  rw [div_one, mul_one] at hratio
  refine hratio.congr' ?_
  filter_upwards [h] with t ht
  change c * (Y t / (t * s t) /
    (paperSpatialScale (planarAmplitude plane.model T₀) t ^ 2 / (t * s t))) = _
  rw [ht.2.1, div_div_div_cancel_right₀ ht.1.ne', inv_pow]
  ring

/-- Corollary 1.2. We compute the second moments in the two coordinate
directions and in the unit direction parallel to their sum. -/
theorem planar_normalized_identity_covariance (T₀ : ℝ) :
    NormalizedIdentityCovariance plane.model (planarAmplitude plane.model T₀) 0 := by
  apply normalizedIdentityCovariance_of_axis_and_diagonalSum
  · exact projected_moment_limit plane S hS P hmix T₀ (EuclideanSpace.single 0 1) (by simp)
      (fun t => measurable_fullPlaneQuenchedSecondMomentEntry 0 t 0 0)
      (f := displacementSecondMomentEntry 0 0)
      (by intro z; simp [displacementSecondMomentEntry, pow_two]) (fun _ _ => rfl)
  · exact projected_moment_limit plane S hS P hmix T₀ (EuclideanSpace.single 1 1) (by simp)
      (fun t => measurable_fullPlaneQuenchedSecondMomentEntry 0 t 1 1)
      (f := displacementSecondMomentEntry 1 1)
      (by intro z; simp [displacementSecondMomentEntry, pow_two]) (fun _ _ => rfl)
  · let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ => (Real.sqrt 2)⁻¹)
    have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hp : ‖p‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [p, inv_pow, h2]
    refine projected_moment_limit plane S hS P hmix T₀ p hp
      (fun t => measurable_fullPlaneQuenchedDiagonalSumSecondMoment 0 t)
      (f := displacementDiagonalSumSq) ?_ (fun _ _ => rfl)
    intro z
    change ((z.1:ℝ) + z.2) ^ 2 = 2 * ((Real.sqrt 2)⁻¹ * z.1 + (Real.sqrt 2)⁻¹ * z.2) ^ 2
    rw [← mul_add, mul_pow, inv_pow, h2]
    ring

end
end SquareIce.FiniteCell.ShortInterval
