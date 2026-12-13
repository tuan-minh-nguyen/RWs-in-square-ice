import SquareIce.Analysis.Martingale.CommonDrift
import SquareIce.Analysis.Martingale.CommonPhase
import SquareIce.Analysis.Occupation.OccupationEvent

/-! # Lemma 6.14 on the common probability space -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Filter MeasureTheory Set
open scoped ENNReal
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

/-- The stationary decomposition and the two moment bounds of Lemma 6.14.
We choose the current and the lower threshold for `n` before fixing the horizon. -/
def PlanarDriftEstimate (D : StationaryModel) (x : ℕ) (C₀ γ : ℝ) : Prop :=
  ∀ {A : ℝ}, 100 < γ * (A - x) →
    let U := occupationCells D A
    ∃ C > (0 : ℝ), ∃ n₀ : ℕ, (∀ n ≥ n₀, ∀ i : Axis,
      let s := occupationScale D A n
      let R := occupationCutoff D x C₀ A n
      let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
      let P := pair p (s • p)
      let v := commonOmittedForcing U R p.ofLp
      let c := commonDriftCurrent U n R P
      MemLp v 8 (commonLaw D U) ∧ (∀ j, MemLp (c j) 2 (commonLaw D U)) ∧
      (∀ a, -2 * (commonDrift U i a + commonGenerator U (commonPotential U n R P) a) =
        v a + commonDivergence U (commonResidual U n R P + c) a) ∧
      (∫ a, ∑ j : Axis, c j a ^ 2 ∂commonLaw D U) ≤ C * s⁻¹ ^ 100) ∧
    ∀ {m : ℝ}, 0 < m → ∃ B > (0 : ℝ), ∀ n ≥ n₀, ∀ i : Axis,
      let s := occupationScale D A n
      let T := (2 : ℝ) ^ n
      let R := occupationCutoff D x C₀ A n
      let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
      let v := commonOmittedForcing U R p.ofLp
      (∫⁻ q, ⨆ t : Icc (0 : ℝ) (m * T), ENNReal.ofReal
        (commonOccupation U v q.1 0 t.val q.2 ^ 8) ∂commonQuenchedLaw D U 0) ≤
        ENNReal.ofReal (B * T ^ 4 * Real.log (2 + s) ^ 8)

theorem planar_drift_estimate {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model)
    {C C₀ a K γ : ℝ} {x : ℕ} (ha : 0 < a) (hK : 0 < K)
    (hparam : PlanarOccupationParameters plane.model S.beta x C C₀ a K)
    (hγ : 0 < γ) (hγ₁ : γ < 1) :
    PlanarDriftEstimate plane.model x C₀ γ := by
  intro A hA U
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min ha (by norm_num : (0 : ℝ) < 1/8))
  obtain ⟨B, hB, h⟩ := hparam hγ hγ₁ hA hδ (lt_min_iff.mp hδ').1 (lt_min_iff.mp hδ').2
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨n₀, hn⟩ := eventually_atTop.1 h
  obtain ⟨D, hD, hbound⟩ := exists_commonDriftCurrent_bound S hS hK
  have hp (i : Axis) : ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    simp
  refine ⟨D, hD, n₀, ?_, ?_⟩
  · intro n hnn i s R p P v c
    obtain ⟨_, hr, hs, _, _, _, _, _, _, _, _, L, hL, _, hrL, hl, hL', hratio, _⟩ := hn n hnn
    have he : R = L := hL.csInf_eq
    refine ⟨commonOmittedForcing_memLp U R plane.model p.ofLp 8,
      fun j => commonDriftCurrent_memLp U n R P plane.model j 2,
      common_drift_decomposition U n R s i, ?_⟩
    unfold c
    rw [he]
    exact hbound U n (occupationSide_pos plane.model A n) rfl hL.1.1 hs hr hrL hl hL' hratio p (hp i)
  · intro m hm
    obtain ⟨M, hM, hmax⟩ := exists_planarOmittedForcing_eighth S hS plane.measurePreserving_reverse
      (lt_max_of_lt_left hK : 0 < max K B) hm
    refine ⟨M, hM, ?_⟩
    intro n hnn i s T R p v
    obtain ⟨hT, _, hs, _, _, _, _, _, _, _, _, L, hL, hL₁, _, _, hl, _, hlog, _⟩ := hn n hnn
    have he : R = L := hL.csInf_eq
    have hlog' : 0 ≤ Real.log (2 + s) := Real.log_nonneg (by change 1 ≤ s at hs; linarith)
    unfold v commonOmittedForcing
    rw [he, common_phase_eighth plane.model U (planarOmittedForcing L p.ofLp)
      (measurable_planarOmittedForcing L p.ofLp) 0 (m*T)]
    exact hmax hL₁ hT hs (hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
      (hlog.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog')) p (hp i) 0

end
end SquareIce.FiniteCell.ShortInterval
