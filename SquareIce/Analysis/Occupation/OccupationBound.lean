import SquareIce.Analysis.Occupation.OccupationCurrent
import SquareIce.Analysis.Occupation.OccupationTransport
import SquareIce.Analysis.Occupation.OccupationTruncation

/-! # The uniform occupation bound for nonnegative local densities -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

open scoped ENNReal
open MeasureTheory Set
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.ComponentBandBridge.O3LocalDependence
open SquareIce.RaySpinka NativeCellCovariance NativeColoringCoupling

open SquareIce.FullPlaneWalk TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

namespace Occupation

variable {U : Rect}

private lemma pathIntegral_decomposition
    (f b c F : Environment × GridOffset U → ℝ)
    (V W : Axis → Environment × GridOffset U → ℝ)
    (hf : ∀ a, f a = b a + qfbCurrentDivergence U V a)
    (hw : ∀ a, qfbCurrentDivergence U W a = c a - F a)
    (m k : ℝ) {u : ℝ} (hu : 0 ≤ u) (q) :
    pathIntegral f u q - u * m =
      pathIntegral (qfbCurrentDivergence U V) u q +
      (pathIntegral (fun a => b a - c a) u q - u * (m - k)) +
      pathIntegral (qfbCurrentDivergence U W) u q +
      pathIntegral (fun a => F a - k) u q := by
  have he : f = fun a => qfbCurrentDivergence U V a + (b a - c a) +
      qfbCurrentDivergence U W a + (F a - k) + k := by
    funext a
    rw [hf, hw]
    ring
  rw [he, pathIntegral_add, pathIntegral_add, pathIntegral_add, pathIntegral_add,
    pathIntegral_const k hu]
  ring

theorem exists_local_occupation_bound (D : StationaryModel) (hmix : ConditionalLocalMixing D)
    {γ : ℝ} (hγ : 0 < γ) (hαγ : γ < hmix.choose) :
    ∃ M > (0 : ℝ), ∀ {U : Rect} {m C K δ s T : ℝ} {r N L t J : ℕ},
      0 < m → 0 < C → 0 < K → δ < 1 / 8 → 1 ≤ s → 0 < T →
      (r : ℝ) ^ 2 / T ≤ K * s ^ (-29 : ℝ) →
      (4 * (N : ℝ) * t) ^ 2 ≤ K * T * s ^ (-28 : ℝ) →
      (((2 * L : ℕ) : ℝ) / t) ^ γ ≤ s ^ (-62 : ℝ) → s ^ 24 ≤ (N : ℝ) →
      0 < J → (J : ℝ) ≤ 2 * s ^ 2 → 1 ≤ L → U.m ≤ L → U.n ≤ L →
      2 * (2 * L) ≤ t → 0 < N →
      ∀ (f b : Environment × GridOffset U → ℝ)
        (V : Axis → Environment × GridOffset U → ℝ) (B : ℝ),
      (∀ a, 0 ≤ f a) → Measurable b → (∀ a, |b a| ≤ B) →
      (∀ i, Measurable (V i)) → (∀ i a, |V i a| ≤ B) →
      (∀ (θ : GridOffset U) {ω η}, BoxArrowAgreement L ω η → b (ω, θ) = b (η, θ)) →
      (∀ a, f a = b a + qfbCurrentDivergence U V a) →
      (∫ a, b a ^ 2 ∂jointLaw D U) ≤ C * s ^ 8 →
      (∫ a, qfbCurrentSquaredNorm V a ∂jointLaw D U) ≤ C * (r : ℝ) ^ 2 * s ^ 14 →
      let E := ∫ a, f a ∂jointLaw D U
      2 * m * T * E ≤ J * (T * s ^ (-δ)) →
      (tiledAugmentedQuenchedLaw D U 0).real
        {q | ∃ v ∈ Icc 0 m, |pathIntegral f (T * v) q - T * v * E| > T * s ^ (-δ)} ≤
      3 * fixedCost m C M K * s ^ (-12 : ℝ) := by
  obtain ⟨M, hM, hvar⟩ := exists_spatial_variance_bound D hmix hγ hαγ
  refine ⟨M, hM, ?_⟩
  intro U m C K δ s T r N L t J hm hC hK hδ hs hT hr hd hmix' hN hJ hJ' hL hmL hnL ht hN'
    f b V B hf hmb hb hmv hv hl he hb2 hv2 E hmesh
  have hs' : 0 < s := by linarith
  let μ := jointLaw D U
  have hI : Integrable b μ := Integrable.of_bound hmb.aestronglyMeasurable B (ae_of_all _ hb)
  have hE : E = ∫ a, b a ∂μ := integral_of_divergence D hmv hv hI he
  let c (a) := clip (s ^ 23) (b a)
  have hk : 0 < s ^ 23 := by positivity
  have hmc : Measurable c := measurable_clip _ hmb
  have hc (a) : |c a| ≤ s ^ 23 := abs_clip_le hk.le _
  have hIc : Integrable c μ := Integrable.of_bound hmc.aestronglyMeasurable _ (ae_of_all _ hc)
  have hc2 := (integral_clip_sq_le hmb (sq_int hmb hb) hk.le).trans hb2
  let k := ∫ a, c a ∂μ
  let F := shiftAverage (samplePoint N t) (shiftAverage (offsetPoint U) c)
  let : NeZero N := ⟨hN'.ne'⟩
  have hF : Measurable F := measurable_shiftAverage D _ (measurable_shiftAverage D _ hmc)
  have hFB (a) : |F a - k| ≤ s ^ 23 + |k| :=
    (abs_sub _ _).trans (add_le_add_left (abs_shiftAverage_le _ (abs_shiftAverage_le _ hc) a) _)
  have hloc (θ : GridOffset U) {ω η} (h : BoxArrowAgreement L ω η) : c (ω, θ) = c (η, θ) :=
    congrArg (clip (s ^ 23)) (hl θ h)
  obtain ⟨W, hmw, hw, hw', hw2⟩ := exists_transport_current D hmc hk.le hc
    (t := t) (by omega) (by omega) hN'
  refine occupation_uniform_le _ hm hC hM.le hK hδ hs hT hr hd hmix' hN
    (show 0 ≤ E from integral_nonneg hf) hJ hJ' hmesh (pathIntegral f)
    (fun q => (pathIntegral_mono hf q).monotoneOn _) ?_
  rintro u ⟨hu, _⟩
  have hD := divergence_second_moment D hmv hv hu
  have hZ := divergence_second_moment D hmw hw hu
  have hH := scalar_abs_moment D (hmb.sub hmc)
    (fun a => (abs_sub _ _).trans (add_le_add (hb a) (hc a))) hu
  have hY := scalar_second_moment D (hF.sub measurable_const) hFB hu
  refine ⟨_, _, _, _, ?_, hD.1, hH.1, hZ.1, hY.1, ?_, ?_, ?_, ?_⟩
  · apply ae_of_all
    intro q
    have hdif : (∫ a, (b - c) a ∂jointLaw D U) = E - k := by
      rw [hE]
      exact integral_sub hI hIc
    rw [hdif]
    exact pathIntegral_decomposition f b c F V W he hw' E k hu q
  · exact hD.2.trans ((mul_le_mul_of_nonneg_left hv2 (by positivity)).trans_eq (by ring))
  · have hi := (integral_abs_sub_clip_le hmb (sq_int hmb hb) hk).trans
      (div_le_div_of_nonneg_right hb2 hk.le)
    exact hH.2.trans ((mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by ring))
  · refine hZ.2.trans ((mul_le_mul_of_nonneg_left (hw2.trans
      (mul_le_mul_of_nonneg_left hc2 (by positivity))) (by positivity)).trans ?_)
    have h : 0 ≤ u * (4 * (N : ℝ) * t) ^ 2 * C * s ^ 8 := by positivity
    linarith
  · refine hY.2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    refine (hvar U L t N hL hmL hnL ht hN' c _ hk.le hmc hc hloc).trans ?_
    push_cast
    exact add_le_add_left (div_le_div_of_nonneg_right hc2 (by positivity)) _


end Occupation
end
end SquareIce.FiniteCell.ShortInterval
