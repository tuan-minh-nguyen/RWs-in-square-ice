import SquareIce.Analysis.Occupation.DivergenceMoment
import SquareIce.Analysis.Martingale.CommonBracket
import SquareIce.Analysis.Drift.DriftEstimate

/-! # Mean square of the integrated current in the corrected drift -/

set_option autoImplicit false
set_option maxHeartbeats 950000

open MeasureTheory Set Filter
open scoped ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.NativeO3VertexExtension
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.InfiniteVolume.NativeO3EdgeExtension
open SquareIce.FiniteCell.Grid
open SquareIce.Analysis.RealPlanarTransverseScale
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

theorem commonDensity_integrable (D : StationaryModel) (U : ℕ → Rect)
    (n : ℕ) (R : ℝ) (P : Datum2) (s : ℝ) (e : Bool) :
    Integrable (commonDensity U n R P s e) (commonLaw D U) := by
  let Φ : (Face (U n) → ℝ) → Vertex (U n) → ℝ :=
    if e then fun g => canonicalDifferenceDensity (U n) g P s
    else fun g => canonicalEnergyDensity (U n) g P
  obtain ⟨hm, K, hK⟩ := planar_vertex_measurable_bounded R (U n) Φ 0
  exact Integrable.of_bound (hm.comp (measurable_commonProjection U n)).aestronglyMeasurable
    K (ae_of_all _ fun _ => hK _)

/-- We estimate the two currents together before taking the divergence. -/
theorem common_drift_current_integral_le (D : StationaryModel) (U : ℕ → Rect)
    (n : ℕ) (ho : Odd (U n).m) (ho' : Odd (U n).n) (R : ℝ) (P : Datum2)
    {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    let c := commonDriftCurrent U n R P
    let V := commonResidual U n R P + c
    (∫⁻ q, ENNReal.ofReal (commonOccupation U (commonDivergence U V) q.1 0 u q.2 ^ 2)
      ∂commonQuenchedLaw D U 0) ≤ ENNReal.ofReal (16 * u *
        (2 * s * (∫ a, commonDensity U n R P s true a ∂commonLaw D U) +
          ∫ a, ∑ i, c i a ^ 2 ∂commonLaw D U)) := by
  intro c V
  let Z := commonResidual U n R P
  let G := fun g => localDifference (U n) 1 one_pos g P
  let F (i : Axis) (a : Ω × GridOffset (U n)) :=
    augmentedLocalEdgeValue (planarAugmentedFaceField R) (U n) G i a 0 +
      planarDriftCurrent R (U n) P i a
  have hf (i) : Measurable (F i) := (planar_edge_measurable_bounded R (U n) G i 0).1.add
    (measurable_planarDriftCurrent D R (U n) P i)
  have hb (i) : ∃ K, ∀ a, |F i a| ≤ K := by
    obtain ⟨B, hB⟩ := (planar_edge_measurable_bounded R (U n) G i 0).2
    obtain ⟨L, hL⟩ := bounded_planarDriftCurrent D R (U n) P i
    exact ⟨B + L, fun a => (abs_add_le _ _).trans (add_le_add (hB a) (hL a))⟩
  have he : (fun i => F i ∘ commonProjection U n) = V := by
    funext i a
    exact congrArg (· + c i a) (commonResidual_eq_edge U n R P i a 0).symm
  have h := common_divergence_second_moment D U n ho ho' F hf hb hu
  change (∫⁻ q, ENNReal.ofReal (commonOccupation U (commonDivergence U (fun i => F i ∘ commonProjection U n))
    q.1 0 u q.2 ^ 2) ∂commonQuenchedLaw D U 0) ≤
      ENNReal.ofReal (8 * u * ∫ a, ∑ i, (fun i => F i ∘ commonProjection U n) i a ^ 2 ∂commonLaw D U) at h
  rw [he] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hz (i) : MemLp (Z i) 2 (commonLaw D U) := commonResidual_memLp U n R P D i 2
  have hc (i) : MemLp (c i) 2 (commonLaw D U) := commonDriftCurrent_memLp U n R P D i 2
  have hi : Integrable (fun a => ∑ i, V i a ^ 2) (commonLaw D U) :=
    integrable_finsetSum _ fun i _ => ((hz i).add (hc i)).integrable_sq
  let g := commonDensity U n R P s true
  have hg : Integrable (fun a => 2 * s * g a) (commonLaw D U) :=
    (commonDensity_integrable D U n R P s true).const_mul _
  have hj : Integrable (fun a => ∑ i, c i a ^ 2) (commonLaw D U) :=
    integrable_finsetSum _ fun i _ => (hc i).integrable_sq
  have hk : (∫ a, ∑ i, V i a ^ 2 ∂commonLaw D U) ≤
      ∫ a, 2 * (2 * s * g a + ∑ i, c i a ^ 2) ∂commonLaw D U := by
    apply integral_mono hi ((hg.add hj).const_mul _)
    intro a
    have hz' : (∑ i, Z i a ^ 2) ≤ 2 * s * g a :=
      (Finset.sum_le_sum fun i _ => le_add_of_nonneg_right
        (sq_nonneg (Z i (commonTranslate U (-step i) a)))).trans (common_qz U n R P hs a)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (add_le_add_left hz' (∑ i, c i a ^ 2)) (by norm_num : (0:ℝ) ≤ 2))
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change (Z i a + c i a)^2 ≤ _
    nlinarith only [sq_nonneg (Z i a - c i a)]
  rw [integral_const_mul, integral_add hg hj, integral_const_mul] at hk
  refine (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 8 * u)).trans_eq ?_
  unfold g
  ring

/-- At each deterministic time the mean square of the integrated divergence
is bounded by the time multiplied by a quantity of order $s^{1-δ}$. -/
theorem exists_common_divergence_bound {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model)
    {C C₀ a K γ A δ : ℝ} {x : ℕ} (hC : 1 ≤ C) (hK : 0 < K)
    (hparam : PlanarOccupationParameters plane.model S.beta x C C₀ a K)
    (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hA : 100 < γ * (A - x)) (hδ : 0 < δ) (hδa : δ < a) (hδ' : δ < 1 / 8) :
    ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ^ 2 = 1 →
      ∀ u : ℝ, 0 ≤ u →
        let U := occupationCells plane.model A
        let s := occupationScale plane.model A n
        let R := occupationCutoff plane.model x C₀ A n
        let P := pair p (s • p)
        let V := commonResidual U n R P + commonDriftCurrent U n R P
        (∫⁻ q, ENNReal.ofReal (commonOccupation U (commonDivergence U V) q.1 0 u q.2 ^ 2)
          ∂commonQuenchedLaw plane.model U 0) ≤ ENNReal.ofReal (B * u * s ^ (1 - δ)) := by
  obtain ⟨D, hD, hbound⟩ := exists_commonDriftCurrent_bound S hS hK
  obtain ⟨B, hB, h⟩ := hparam hγ hγ₁ hA hδ hδa hδ' (show (0 : ℝ) < 1 by norm_num)
  have hC' : 0 < C := by linarith
  refine ⟨16 * (2 * C * B + D), by positivity, ?_⟩
  filter_upwards [h] with n hn
  intro p hp u hu U s R P V
  have hr₀ := occupationSide_pos plane.model A n
  have ho := occupationSide_odd plane.model A n
  obtain ⟨_, hr, hs, hε, hε', _, _, _, _, _, _, L, hL, _, hrL, hl, hL', hratio, _, hlocal, _⟩ := hn
  have hs' : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have he : R = L := hL.csInf_eq
  have hp' : ‖p‖ ≤ 2 := by nlinarith only [hp]
  have hz := (commonDensity_bounds plane.model U n hr₀ ho rfl hs hC hε hp' (hlocal p hp')).1
  have hc := hbound U n hr₀ rfl hL.1.1 hs hr hrL hl hL' hratio p hp
  refine (common_drift_current_integral_le plane.model U n ho ho R P hs' hu).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [he]
  have hsc : s⁻¹ ^ 100 ≤ s ^ (1 - δ) :=
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hs)).trans
      (Real.one_le_rpow hs (by linarith))
  have hz' := hz.trans (mul_le_mul_of_nonneg_left hε' hC'.le)
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hsc hD.le)
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hz' (show 0 ≤ 2 * s by positivity)) hc')
    (show 0 ≤ 16 * u by positivity)).trans_eq ?_
  change 16 * u * (2 * s * (C * (B * s ^ (-δ))) + D * s ^ (1 - δ)) = _
  rw [sub_eq_add_neg, Real.rpow_add hs', Real.rpow_one]
  ring

end
end SquareIce.FiniteCell.ShortInterval
