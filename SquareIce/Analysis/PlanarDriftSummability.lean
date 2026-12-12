import SquareIce.Analysis.PlanarDriftMaximal
import SquareIce.Analysis.PlanarCurrentSummability
import SquareIce.Analysis.PlanarCurrentDecay
import SquareIce.Analysis.PlanarOmittedSummability
import SquareIce.Analysis.PlanarJumpFourth

/-! # Summability of the maximal drift error in Theorem 1.1 -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

open MeasureTheory Filter Set
open scoped Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.TorusLimit SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

lemma commonJumpDrift_coordinate (U : ℕ → Rect) (n : ℕ) (R s : ℝ) (i : Axis) :
    commonJumpDrift U (commonGradient U n R (jumpDatum s i)) =
      fun a => commonDrift U i a + commonGenerator U (commonPotential U n R (jumpDatum s i)) a := by
  funext a
  rw [commonJumpDrift_eq]
  congr 1
  change (∑ j : Axis, (EuclideanSpace.single i (1 : ℝ)).ofLp j * commonDrift U j a) = _
  simp

/-- Equation (qerrsum). At each dyadic time we use the scale of the same
cell for the occupation event, both currents and the exponential bound. -/
theorem summable_planar_drift {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    {C C₀ a K γ A δ m ε : ℝ} {x : ℕ}
    (hC : 1 ≤ C) (hK : 0 < K)
    (hparam : PlanarOccupationParameters plane.model S.beta x C C₀ a K)
    (hocc : PlanarOccupationEstimate plane.model x C₀ a γ)
    (hd : PlanarDriftEstimate plane.model x C₀ γ)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hA : 100 < γ * (A - x))
    (hδ : 0 < δ) (hδa : δ < a) (hδ' : δ < 1 / 8) (hm : 0 < m) (hε : 0 < ε)
    (T₀ : ℝ) (i : Axis) :
    let D := plane.model
    let U := occupationCells D A
    Summable (fun n : ℕ =>
      let T := (2 : ℝ) ^ n
      let s := occupationScale D A n
      let R := occupationCutoff D x C₀ A n
      let F := commonJumpDrift U (commonGradient U n R (jumpDatum s i))
      (commonQuenchedLaw D U 0).real {q | ∃ t ∈ Icc 0 (m*T),
        ε * planarSpatialScale D T₀ T < |commonOccupation U F q.1 0 t q.2|}) := by
  intro D U
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
  have hp : ‖p‖ = 1 := by simp [p]
  have hA₀ : 0 < A := by
    have hdiff := pos_of_mul_pos_right
      (show 0 < γ * (A - (x : ℝ)) by linarith only [hA]) hγ.le
    linarith only [hdiff, Nat.cast_nonneg (α := ℝ) x]
  have hη : 0 < ε / 3 := by positivity
  obtain ⟨B, G, _, hG, hgood⟩ := hocc hA hδ hδa hδ' hm
  have hv := summable_planar_omitted_forcing plane S hS P hmix hd hA₀ hA hm hη T₀ i
  obtain ⟨hz, hc⟩ := summable_planar_current_tails plane S hS P hmix hC hK hparam
    hγ hγ₁ hA hδ hδa hδ' hm hη T₀ (p := p) (by rw [hp, one_pow])
  have hg := (summable_occupationScale_neg_twelve plane S hS P hmix hA₀).mul_left B
  have he := summable_planar_qfreed_energy plane S hS P hmix hA₀ hG hη hδ T₀
  have hscale := tendsto_planarSpatialScale_dyadic plane S hS P hmix T₀ hA₀
  have hs := tendsto_occupationScale plane S hS P hmix hA₀
  apply Summable.of_norm_bounded_eventually_nat ((((hv.add hz).add hg).add hc).add he)
  filter_upwards [hgood, hs.eventually (eventually_gt_atTop 0),
    hscale.eventually (lt_mem_nhds zero_lt_one)] with n hn hs₀ ha
  let T := (2 : ℝ) ^ n
  let s := occupationScale D A n
  let R := occupationCutoff D x C₀ A n
  let aT := planarSpatialScale D T₀ T
  have hT : 0 < T := by unfold T; positivity
  have haT : 0 < aT := by
    have hnn : 0 ≤ aT := Real.sqrt_nonneg _
    refine hnn.lt_of_ne fun h => ?_
    change 0 < T * s / aT ^ 2 at ha
    simp [← h] at ha
  have hs' : 0 < s := hs₀
  have ho := occupationSide_odd D A n
  have hprob := common_drift_max_probability D U n ho ho R i hs' (mul_pos hm hT).le
    (mul_pos haT (Real.rpow_pos_of_pos hs' (-δ))) (mul_pos hη haT)
    (by positivity : 0 < T*s*s^(-δ)) (by positivity : 0 ≤ G*T*s^(-δ))
  have hocc' := hn p (hp.trans_le (by norm_num)) true
  let g := commonDensity U n R (pair p (s • p)) s true
  have hbound : (commonQuenchedLaw D U 0).real
      {q | G*T*s^(-δ) < commonOccupation U g q.1 0 (m*T) q.2} ≤ B * s ^ (-12 : ℝ) := by
    refine (measureReal_mono ?_).trans hocc'.1
    intro q hq
    by_contra h
    rw [mul_comm m T] at hq
    exact not_le.mpr hq (hocc'.2 q h)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, commonJumpDrift_coordinate,
    show ε * planarSpatialScale D T₀ (2^n) = 3 * (ε / 3 * aT) by unfold aT T; ring]
  exact hprob.trans (add_le_add_left (add_le_add_left (add_le_add_right hbound _) _) _)

end
end SquareIce.FiniteCell.ShortInterval
