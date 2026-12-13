import SquareIce.Analysis.Occupation.OccupationScalesBase

/-! # Deterministic normalization in Section 6

We evaluate the transverse energy at radius $\sqrt T$ on the same
stationary law as the local correctors. Below the threshold for the
energy comparison we set the spatial scale to $\sqrt T(\log T)^{1/4}$.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Filter Set
open scoped Topology NNReal
open SquareIce.InfiniteVolume
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale
open SquareIce.Analysis.RealPlanarSourceNormalization
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- At radius $r$ we compare the corresponding time $r^2$ with the
threshold $T_0$. -/
def planarAmplitude (D : StationaryModel) (T₀ r : ℝ) : ℝ :=
  if T₀ ≤ r ^ 2 then transverseEnergyAmplitude (planarCumulativeEnergy D) r
  else Real.sqrt (Real.log (r ^ 2))

/-- The spatial scale $a_T$ of Theorem 1.1. -/
def planarSpatialScale (D : StationaryModel) (T₀ T : ℝ) : ℝ :=
  paperSpatialScale (planarAmplitude D T₀) (Real.toNNReal T)

theorem paperSpatialScale_planarAmplitude (D : StationaryModel) (T₀ : ℝ) (T : ℝ≥0) :
    paperSpatialScale (planarAmplitude D T₀) T = planarSpatialScale D T₀ T := by
  rw [planarSpatialScale, Real.toNNReal_coe]

theorem planarSpatialScale_eq (D : StationaryModel) {T₀ T : ℝ} (hT : 0 ≤ T) (ht : T₀ ≤ T) :
    planarSpatialScale D T₀ T =
      paperSpatialScale (transverseEnergyAmplitude (planarCumulativeEnergy D)) (Real.toNNReal T) := by
  simp only [planarSpatialScale, paperSpatialScale_eq, Real.coe_toNNReal _ hT,
    planarAmplitude, Real.sq_sqrt hT, if_pos ht]

theorem eventually_planarSpatialScale_eq (D : StationaryModel) (T₀ : ℝ) :
    ∀ᶠ T : ℝ in atTop, planarSpatialScale D T₀ T =
      paperSpatialScale (transverseEnergyAmplitude (planarCumulativeEnergy D)) (Real.toNNReal T) := by
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop T₀] with T hT ht
  exact planarSpatialScale_eq D hT ht

private theorem fourth_root_eq {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

theorem planarSpatialScale_of_lt (D : StationaryModel) {T₀ T : ℝ} (hT : 2 ≤ T) (ht : T < T₀) :
    planarSpatialScale D T₀ T = Real.sqrt T * Real.log T ^ (1 / 4 : ℝ) := by
  have h₀ : 0 ≤ T := by linarith
  rw [planarSpatialScale, paperSpatialScale_eq, Real.coe_toNNReal _ h₀, planarAmplitude,
    Real.sq_sqrt h₀, if_neg ht.not_ge, Real.sqrt_mul h₀, fourth_root_eq (Real.log_nonneg (by linarith))]

theorem planarSpatialScale_of_le (D : StationaryModel) {T₀ T : ℝ} (hT : 0 ≤ T)
    (ht : T₀ ≤ T) (hv : 0 ≤ planarCumulativeEnergy D (Real.sqrt T)) :
    planarSpatialScale D T₀ T =
      Real.sqrt T * planarCumulativeEnergy D (Real.sqrt T) ^ (1 / 4 : ℝ) := by
  rw [planarSpatialScale_eq D hT ht, paperSpatialScale_transverseEnergyAmplitude,
    manuscriptSpatialScale, Real.coe_toNNReal _ hT, fourth_root_eq hv]

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)

include S hS P hmix

/-- We choose the threshold once for all times $T\ge 2$. -/
theorem exists_planar_spatial_scale :
    ∃ T₀ C : ℝ, 2 ≤ T₀ ∧ 1 < C ∧ ∀ T : ℝ, 2 ≤ T →
      0 < planarSpatialScale plane.model T₀ T ∧
      C⁻¹ * Real.sqrt T * Real.log T ^ (1 / 4 : ℝ) ≤ planarSpatialScale plane.model T₀ T ∧
      planarSpatialScale plane.model T₀ T ≤ C * Real.sqrt T * Real.log T ^ (1 / 4 : ℝ) := by
  obtain ⟨B, hB, he⟩ := exists_planar_real_energy_bounds plane S hS P hmix
  obtain ⟨R, hR⟩ := eventually_atTop.1 he
  obtain ⟨c, C, t, hc, hC, hscale⟩ :=
    eventual_transverseSpatialScale_sq_bounds_of_log (planarCumulativeEnergy plane.model)
      (R := R) (inv_pos.mpr hB) hB (fun r hr =>
        ⟨(inv_mul_le_iff₀ hB).2 (hR r hr).2.1, (hR r hr).2.2⟩)
  let K := 2 + (Real.sqrt c)⁻¹ + Real.sqrt C
  have hK : 1 < K := by
    dsimp only [K]
    linarith only [show 0 ≤ (Real.sqrt c)⁻¹ by positivity, Real.sqrt_nonneg C]
  have hK₀ := zero_lt_one.trans hK
  have hK₁ := inv_le_one_of_one_le₀ hK.le
  refine ⟨max 2 t, K, le_max_left _ _, hK, ?_⟩
  intro T hT
  have hT₀ : 0 < T := by linarith
  have hlog := Real.log_pos (show 1 < T by linarith)
  rw [mul_assoc, mul_assoc K]
  have hl : 0 < Real.sqrt T * Real.log T ^ (1 / 4 : ℝ) := by positivity
  suffices hh : K⁻¹ * (Real.sqrt T * Real.log T ^ (1 / 4 : ℝ)) ≤
      planarSpatialScale plane.model (max 2 t) T ∧
      planarSpatialScale plane.model (max 2 t) T ≤ K * (Real.sqrt T * Real.log T ^ (1 / 4 : ℝ)) from
    ⟨(mul_pos (inv_pos.mpr hK₀) hl).trans_le hh.1, hh⟩
  rcases lt_or_ge T (max 2 t) with ht | ht
  · rw [planarSpatialScale_of_lt plane.model hT ht]
    exact ⟨mul_le_of_le_one_left hl.le hK₁, le_mul_of_one_le_left hl.le hK.le⟩
  rw [planarSpatialScale_eq plane.model hT₀.le ht]
  obtain ⟨hlo, hhi⟩ := hscale T ((le_max_right _ _).trans ht)
  have lo := Real.sqrt_le_sqrt hlo
  have hi := Real.sqrt_le_sqrt hhi
  have hn : 0 ≤ paperSpatialScale (transverseEnergyAmplitude (planarCumulativeEnergy plane.model))
      (Real.toNNReal T) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul hc.le, Real.sqrt_mul hT₀.le, fourth_root_eq hlog.le, Real.sqrt_sq hn] at lo
  rw [Real.sqrt_mul hC.le, Real.sqrt_mul hT₀.le, fourth_root_eq hlog.le, Real.sqrt_sq hn] at hi
  have ha : K⁻¹ ≤ Real.sqrt c := by
    rw [inv_le_comm₀ hK₀ (by positivity)]
    dsimp only [K]
    linarith only [Real.sqrt_nonneg C]
  have hb : Real.sqrt C ≤ K := le_add_of_nonneg_left (by positivity)
  exact ⟨(mul_le_mul_of_nonneg_right ha hl.le).trans lo,
    hi.trans (mul_le_mul_of_nonneg_right hb hl.le)⟩

omit S hS P hmix in
private theorem ratio_limit {ι : Type*} {l : Filter ι} {f g b : ι → ℝ} {B : ℝ}
    (hg : Tendsto g l atTop) (hb : Tendsto b l (𝓝 B))
    (h : ∀ᶠ i in l, |f i - g i| ≤ b i) : Tendsto (fun i => f i / g i) l (𝓝 1) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hg.eventually (eventually_gt_atTop 0), h,
    (hb.div_atTop hg).eventually (gt_mem_nhds hε)] with i hi he hu
  rw [Real.dist_eq, div_sub_one hi.ne', abs_div, abs_of_pos hi]
  exact (div_le_div_of_nonneg_right he hi.le).trans_lt hu

theorem tendsto_planar_energy :
    Tendsto (planarCumulativeEnergy plane.model) atTop atTop := by
  obtain ⟨C, hC, h⟩ := exists_planar_real_energy_bounds plane S hS P hmix
  refine tendsto_atTop.2 fun y => ?_
  filter_upwards [h, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (C * y))]
    with t ht hy
  exact le_of_mul_le_mul_left (hy.trans ht.2.1) hC

/-- We allow the ratio of the two observation times to vary with the
observation time. The limiting ratio must be strictly positive. -/
theorem tendsto_planar_energy_ratio {ι : Type*} {l : Filter ι}
    {T c : ι → ℝ} {a : ℝ} (hT : Tendsto T l atTop) (hc : Tendsto c l (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun i => planarCumulativeEnergy plane.model (Real.sqrt (c i * T i)) /
      planarCumulativeEnergy plane.model (Real.sqrt (T i))) l (𝓝 1) := by
  obtain ⟨H, hH, hincr⟩ := exists_planar_energy_increment S hS
  have ht := Real.tendsto_sqrt_atTop.comp hT
  have hu := Real.tendsto_sqrt_atTop.comp (hc.pos_mul_atTop ha hT)
  have hlog := (hc.sqrt.log (Real.sqrt_pos.2 ha).ne').abs
  have hb := (tendsto_const_nhds (x := H)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hlog)
  refine ratio_limit ((tendsto_planar_energy plane S hS P hmix).comp ht) hb ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 1), hu.eventually (eventually_ge_atTop 1),
    hc.eventually (lt_mem_nhds ha)] with i ht₁ hu₁ hi
  let t := Real.sqrt (T i)
  let u := Real.sqrt (c i * T i)
  change 1 ≤ t at ht₁
  change 1 ≤ u at hu₁
  have ht₀ := zero_lt_one.trans_le ht₁
  have he : u / t = Real.sqrt (c i) := by
    dsimp only [u]
    rw [Real.sqrt_mul hi.le, mul_div_cancel_right₀ _ ht₀.ne']
  rcases le_total t u with h | h
  · refine (hincr ht₁ h).trans ?_
    rw [he]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (le_abs_self _) _) hH.le
  · rw [abs_sub_comm]
    refine (hincr hu₁ h).trans ?_
    rw [← inv_div, he, Real.log_inv]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (neg_le_abs _) _) hH.le

theorem tendsto_planarSpatialScale_ratio (T₀ : ℝ) {ι : Type*} {l : Filter ι}
    {T c : ι → ℝ} {a : ℝ} (hT : Tendsto T l atTop) (hc : Tendsto c l (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun i => planarSpatialScale plane.model T₀ (c i * T i) /
      planarSpatialScale plane.model T₀ (T i)) l (𝓝 (Real.sqrt a)) := by
  have hct := hc.pos_mul_atTop ha hT
  have hratio := tendsto_planar_energy_ratio plane S hS P hmix hT hc ha
  have h := hc.sqrt.mul hratio.sqrt.sqrt
  rw [Real.sqrt_one, Real.sqrt_one, mul_one] at h
  have hV := (tendsto_planar_energy plane S hS P hmix).comp (Real.tendsto_sqrt_atTop.comp hT)
  refine h.congr' ?_
  filter_upwards [hT.eventually (eventually_planarSpatialScale_eq plane.model T₀),
    hct.eventually (eventually_planarSpatialScale_eq plane.model T₀),
    hT.eventually (eventually_gt_atTop 0), hc.eventually (lt_mem_nhds ha),
    hV.eventually (eventually_ge_atTop 0)] with i h₁ h₂ ht hi hv
  change 0 ≤ planarCumulativeEnergy plane.model (Real.sqrt (T i)) at hv
  rw [h₁, h₂, paperSpatialScale_transverseEnergyAmplitude,
    paperSpatialScale_transverseEnergyAmplitude, manuscriptSpatialScale, manuscriptSpatialScale,
    Real.coe_toNNReal _ ht.le, Real.coe_toNNReal _ (mul_pos hi ht).le,
    Real.sqrt_div' _ hv, Real.sqrt_div' _ (Real.sqrt_nonneg _)]
  conv_rhs => lhs; lhs; rw [Real.sqrt_mul hi.le]
  have ht₀ := Real.sqrt_pos.2 ht
  rw [mul_assoc, mul_div_assoc, mul_div_mul_left _ _ ht₀.ne']

/-- Regular variation of index $1/2$, uniformly on compact sets of
positive time ratios. -/
theorem tendstoUniformlyOn_planarSpatialScale_ratio (T₀ : ℝ) {K : Set ℝ}
    (hK : IsCompact K) (hk : K ⊆ Ioi 0) :
    TendstoUniformlyOn (fun T c => planarSpatialScale plane.model T₀ (c * T) /
      planarSpatialScale plane.model T₀ T) Real.sqrt atTop K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro a ha
  have hc : Tendsto Prod.snd ((atTop : Filter ℝ) ×ˢ 𝓝[K] a) (𝓝 a) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have h := tendsto_planarSpatialScale_ratio plane S hS P hmix T₀ tendsto_fst hc (hk ha)
  exact (hc.sqrt.prodMk_nhds h).mono_right (nhds_le_uniformity _)

/-- The normalization agrees asymptotically with the fourth root of
twice the second moment of the height increment at $\lfloor\sqrt T\rfloor e_1$. -/
theorem tendsto_planarSpatialScale_height (T₀ : ℝ) :
    Tendsto (fun T => planarSpatialScale plane.model T₀ T /
      (Real.sqrt T * manuscriptHeightEnergy plane.model.π (Real.sqrt T) ^ (1 / 4 : ℝ)))
      atTop (𝓝 1) := by
  obtain ⟨B, hB, hcomp⟩ := exists_qheight_planarCumulativeEnergy_of_source S hS
  let V (T : ℝ) := planarCumulativeEnergy plane.model (Real.sqrt T)
  let H (T : ℝ) := manuscriptHeightEnergy plane.model.π (Real.sqrt T)
  have hV : Tendsto V atTop atTop :=
    (tendsto_planar_energy plane S hS P hmix).comp Real.tendsto_sqrt_atTop
  have hb : ∀ᶠ T : ℝ in atTop, |H T - V T| ≤ B := by
    filter_upwards [Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop 4)] with T hT
    rw [abs_sub_comm]
    exact hcomp _ hT
  have h := (ratio_limit hV tendsto_const_nhds hb).inv₀ one_ne_zero
  rw [inv_one] at h
  have h' := h.sqrt.sqrt
  rw [Real.sqrt_one, Real.sqrt_one] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop T₀,
    hV.eventually (eventually_gt_atTop B), hb] with T ht ht₀ hv he
  have hv₀ := hB.trans_lt hv
  have hh₀ : 0 ≤ H T := by linarith only [hv, (abs_le.mp he).1]
  rw [inv_div, Real.sqrt_div hv₀.le, Real.sqrt_div (Real.sqrt_nonneg _),
    fourth_root_eq hv₀.le, fourth_root_eq hh₀, planarSpatialScale_of_le plane.model ht.le ht₀ hv₀.le,
    mul_div_mul_left _ _ (Real.sqrt_pos.mpr ht).ne']

/-- Normalization on the dyadic sequence in Proposition 6.13. -/
theorem tendsto_planarSpatialScale_dyadic (T₀ : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ n * occupationScale plane.model A n /
      planarSpatialScale plane.model T₀ (2 ^ n) ^ 2) atTop (𝓝 1) := by
  refine (tendsto_occupationSpatialScale_ratio plane S hS P hmix hA).congr' ?_
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [ht.eventually (eventually_planarSpatialScale_eq plane.model T₀)] with n hn
  rw [hn]

/-- Along the dyadic sequence we can divide by the spatial scale and
bound the ratio of the two normalizations by two. -/
theorem eventually_planarSpatialScale_bounds (T₀ : ℝ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, 0 < planarSpatialScale plane.model T₀ (2 ^ n) ∧
      (2 : ℝ) ^ n * occupationScale plane.model A n /
        planarSpatialScale plane.model T₀ (2 ^ n) ^ 2 ≤ 2 := by
  have hb := tendsto_planarSpatialScale_dyadic plane S hS P hmix T₀ hA
  filter_upwards [hb.eventually (lt_mem_nhds zero_lt_one),
    hb.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n h₁ h₂
  have h : 0 ≤ planarSpatialScale plane.model T₀ (2 ^ n) := Real.sqrt_nonneg _
  exact ⟨h.lt_of_ne fun he => by simp [← he] at h₁, h₂⟩

/-- For the covariance estimate we keep the cell side at $2^n$ while
the terminal time varies over $[2^n,2^{n+1}]$. -/
theorem tendstoUniformlyOn_planarSpatialScale_dyadic (T₀ : ℝ) {A : ℝ} (hA : 0 < A) :
    TendstoUniformlyOn (fun (n : ℕ) (c : ℝ) =>
      planarSpatialScale plane.model T₀ (c * 2 ^ n) ^ 2 /
        (c * 2 ^ n * occupationScale plane.model A n)) (fun _ => 1) atTop (Icc 1 2) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro a ha
  let l := (atTop : Filter ℕ) ×ˢ 𝓝[Icc 1 2] a
  have hc : Tendsto Prod.snd l (𝓝 a) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hn : Tendsto Prod.fst l atTop := tendsto_fst
  have ht : Tendsto (fun x : ℕ × ℝ => (2 : ℝ) ^ x.1) l atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hn
  have ha₀ := zero_lt_one.trans_le ha.1
  have h := tendsto_planar_energy_ratio plane S hS P hmix ht hc ha₀
  have hv := (tendsto_planar_energy plane S hS P hmix).comp (Real.tendsto_sqrt_atTop.comp ht)
  have hb := h.sqrt.div ((tendsto_occupationScale_ratio plane S hS P hmix hA).comp hn) one_ne_zero
  rw [Real.sqrt_one, div_one] at hb
  refine (tendsto_const_nhds.prodMk_nhds (hb.congr' ?_)).mono_right (nhds_le_uniformity _)
  have hct := hc.pos_mul_atTop ha₀ ht
  filter_upwards [hct.eventually (eventually_planarSpatialScale_eq plane.model T₀),
    hct.eventually (eventually_gt_atTop 0), hv.eventually (eventually_gt_atTop 0)]
    with x hx h₀ hV
  change 0 < planarCumulativeEnergy plane.model (Real.sqrt ((2 : ℝ) ^ x.1)) at hV
  change Real.sqrt (planarCumulativeEnergy plane.model (Real.sqrt (x.2 * 2 ^ x.1)) /
    planarCumulativeEnergy plane.model (Real.sqrt (2 ^ x.1))) /
    (occupationScale plane.model A x.1 / Real.sqrt (planarCumulativeEnergy plane.model (Real.sqrt (2 ^ x.1)))) = _
  rw [hx, paperSpatialScale_transverseEnergyAmplitude_sq, Real.coe_toNNReal _ h₀.le,
    mul_div_mul_left _ _ h₀.ne', Real.sqrt_div' _ hV.le,
    div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hV).ne']


end
end SquareIce.FiniteCell.ShortInterval
