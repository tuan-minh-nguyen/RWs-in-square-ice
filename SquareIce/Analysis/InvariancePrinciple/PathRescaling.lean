import SquareIce.Analysis.InvariancePrinciple.PathMapping
import SquareIce.Probability.J1.BoundedLaw
import SquareIce.Probability.Stopping.RealTimeCountDeconditioning

/-! # Rescaling the walk on a compact time interval

For ratios in $[1,2]$ we compare the paths on $[0,U]$ with the paths at
the earlier scale on $[0,2U]$. We prove convergence by uniform convergence
at continuous limiting paths. Both walk paths have the same jump clock.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology NNReal ENNReal
open SquareIce.InfiniteVolume
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- The process $B_{ct}/\sqrt c$ on the sample space of $B$. -/
def rescaledBrownian (M : StandardPlanarBrownianModel) {c : ℝ} (hc : 0 < c) :
    StandardPlanarBrownianModel where
  Ω := M.Ω
  P := M.P
  B := fun i t ω => (Real.sqrt c)⁻¹ * M.B i (c.toNNReal * t) ω
  isStandard := by
    constructor
    · exact (M.isStandard.gaussian.comp_right
        (fun p : Axis × ℝ≥0 => (p.1, c.toNNReal * p.2))).smul (fun _ => (Real.sqrt c)⁻¹)
    · intro i t
      rw [integral_const_mul, M.isStandard.mean, mul_zero]
    · intro i j s t
      rw [covariance_const_mul_left, covariance_const_mul_right, M.isStandard.covariance,
        ← mul_min_of_nonneg _ _ (show 0 ≤ c.toNNReal from zero_le)]
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij, NNReal.coe_mul, Real.coe_toNNReal _ hc.le,
          ← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hc.le, ← mul_assoc, inv_mul_cancel₀ hc.ne',
          one_mul]
      · simp [hij]
    · intro ω i
      exact continuous_const.mul ((M.isStandard.cont ω i).comp (continuous_const.mul continuous_id))

private def dilatedTime (U : ℝ≥0) {c : ℝ} (hc : c ∈ Icc (1:ℝ) 2)
    (t : Horizon U) : Horizon (2*U) :=
  ⟨c * t.1, mul_nonneg (zero_le_one.trans hc.1) t.2.1, by
    rw [NNReal.coe_mul, NNReal.coe_ofNat]
    exact mul_le_mul hc.2 t.2.2 t.2.1 (by norm_num)⟩

private lemma rescaledBrownian_apply (U : ℝ≥0) (M : StandardPlanarBrownianModel)
    {c : ℝ} (hc : c ∈ Icc (1:ℝ) 2) (ω : M.Ω) (t : Horizon U) :
    (rescaledBrownian M (zero_lt_one.trans_le hc.1)).path U ω t =
      (Real.sqrt c)⁻¹ • M.path (2*U) ω (dilatedTime U hc t) := by
  simp only [StandardPlanarBrownianModel.path, brownianPath_apply, rescaledBrownian,
    dilatedTime, Real.toNNReal_mul (zero_le_one.trans hc.1)]
  rfl

private lemma scaledSquareIcePath_dilatedTime (U : ℝ≥0) {d T : ℝ≥0}
    {c a b : ℝ} (hd : 0 < d) (hc : c ∈ Icc (1:ℝ) 2) (he : c * d = (T:ℝ))
    (ha : a ≠ 0) (start : Lattice) (z : QuenchedSpace) (t : Horizon U) :
    scaledSquareIcePath U T b start z t = (b / a)⁻¹ •
      scaledSquareIcePath (2*U) d a start z (dilatedTime U hc t) := by
  have hT : 0 < T := NNReal.coe_pos.mp
    (he ▸ mul_pos (zero_lt_one.trans_le hc.1) (NNReal.coe_pos.mpr hd))
  rw [scaledSquareIcePath_apply_of_ne_zero hT.ne', scaledSquareIcePath_apply_of_ne_zero hd.ne',
    inv_div, smul_smul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ ha, one_mul]
  rw [show (d:ℝ) * (dilatedTime U hc t).1 = (T:ℝ) * t.1 by
    change (d:ℝ) * (c * t.1) = _
    rw [mul_left_comm, ← mul_assoc, he]]

/-- We retain both accelerations and both spatial scales in the statement.
Only the ratio of the latter is needed in the limit. -/
theorem tendsto_scaledSquareIcePath_rescaled (U : ℝ≥0) (M : StandardPlanarBrownianModel)
    (ω : M.Ω) (start : Lattice) {d T : ℕ → ℝ≥0} {c a b : ℕ → ℝ} {r : ℝ}
    (hd : ∀ n, 0 < d n) (hc : ∀ n, c n ∈ Icc (1:ℝ) 2)
    (he : ∀ n, c n * d n = (T n : ℝ)) (hr : r ∈ Icc (1:ℝ) 2)
    (hcr : Tendsto c atTop (𝓝 r))
    (hratio : Tendsto (fun n => b n / a n) atTop (𝓝 (Real.sqrt r))) (z : ℕ → QuenchedSpace)
    (hX : Tendsto (fun n => scaledSquareIcePath (2*U) (d n) (a n) start (z n))
      atTop (𝓝 (M.path (2*U) ω))) :
    Tendsto (fun n => scaledSquareIcePath U (T n) (b n) start (z n)) atTop
      (𝓝 ((rescaledBrownian M (zero_lt_one.trans_le hr.1)).path U ω)) := by
  have hr₀ := Real.sqrt_pos.mpr (zero_lt_one.trans_le hr.1)
  let N := rescaledBrownian M (zero_lt_one.trans_le hr.1)
  apply tendsto_of_tendstoUniformly
  rw [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
    tendstoLocallyUniformly_iff_forall_tendsto]
  intro t
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 t
  have h₁ : Tendsto Prod.fst L atTop := tendsto_fst
  have h₂ : Tendsto Prod.snd L (𝓝 t) := tendsto_snd
  have htime : Tendsto (fun p : ℕ × Horizon U => dilatedTime U (hc p.1) p.2)
      L (𝓝 (dilatedTime U hr t)) := by
    rw [tendsto_subtype_rng]
    exact (hcr.comp h₁).mul (continuous_subtype_val.continuousAt.tendsto.comp h₂)
  have hX' := tendstoUniformly_of_tendsto_of_continuous (hX.comp h₁)
    (M.continuous_path (2*U) ω)
  have hv := hX'.tendsto_comp (M.continuous_path (2*U) ω).continuousAt htime
  have hY : Tendsto (fun p : ℕ × Horizon U =>
      scaledSquareIcePath U (T p.1) (b p.1) start (z p.1) p.2) L (𝓝 (N.path U ω t)) := by
    rw [show N.path U ω t = _ from rescaledBrownian_apply U M hr ω t]
    refine (((hratio.inv₀ hr₀.ne').comp h₁).smul hv).congr' ?_
    filter_upwards [(hratio.comp h₁).eventually (lt_mem_nhds hr₀)] with p hp
    have ha : a p.1 ≠ 0 := by
      change 0 < b p.1 / a p.1 at hp
      intro he'
      simp [he'] at hp
    exact (scaledSquareIcePath_dilatedTime U (hd p.1) (hc p.1) (he p.1) ha start (z p.1) p.2).symm
  exact (((N.continuous_path U ω).continuousAt.tendsto.comp h₂).prodMk_nhds hY).mono_right
    (nhds_le_uniformity _)

end
end SquareIce.FiniteCell.ShortInterval
