import SquareIce.Analysis.O2ActualManuscriptBudget

/-!
# The actual manuscript occupation budget at the `qtnorm` logarithmic scale

This is an additive scale corollary of the accepted whole-horizon estimate.
It changes neither the source nor the resolvent, and retains both original
norm bounds.  The only new step is the proved comparison
`manuscriptEll_le_qtnormLog`, raised to its eighth power.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace SquareIce.Analysis.O2ActualManuscriptLogScale

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.TorusLimit
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
open SquareIce.Analysis.O2ActualPhaseCurrent
open SquareIce.Analysis.O2ActualScalarOccupation
open SquareIce.Analysis.O2ActualJointOccupation
open SquareIce.Analysis.O2ActualManuscriptBudget
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.O2ActualBandLowFrequency
open SquareIce.Analysis.O2QLowEight
open SquareIce.Analysis.CumulativePhysicalOrthogonality

noncomputable section

private lemma one_le_manuscriptEll_at_scale (N : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    1 ≤ manuscriptEll N T := by
  have hone : (1 : ℝ) ≤ Real.log 4 := by
    have h := Real.le_log_one_add_of_nonneg (x := (3 : ℝ)) (by norm_num)
    norm_num at h
    linarith
  have hthree : (1 : ℝ) ≤ Real.log (3 + T) :=
    hone.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlog : 0 ≤ Real.log (Real.log (3 + T)) := Real.log_nonneg hthree
  have hmax : 0 ≤ max 0 (Real.log (Real.sqrt T / (2 : ℝ) ^ N)) :=
    le_max_left _ _
  unfold manuscriptEll
  linarith

/-- The actual summed low-frequency whole-horizon estimate specialized to
`Real.log (2 + s)`.  The returned constant is uniform in `N`, `T`, `s` and
`start`; in the construction it is exactly the accepted occupation constant
multiplied by `(7 + 9 * c) ^ 8`.  All source, right-inverse, norm and
real-source conclusions are unchanged. -/
theorem exists_actual_summed_lowFrequency_manuscript_joint_occupation_bounds_scale
    (D : StationaryModel) (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (a : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∃ N₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∃ C' : ℝ, 0 ≤ C' ∧ ∀ N ≥ N₀, ∀ i : Fin 2,
      ∀ T : ℝ, 1 ≤ T →
      (((a + 3 : ℕ) / Real.log 2 + 2 : ℝ) ^ a ≤ (1 + Real.log T)^2) →
      ∀ s : ℝ, 1 ≤ s →
      |Real.log (Real.sqrt T / (2 : ℝ) ^ N)| ≤ c * Real.log (2 + s) →
      (N : ℝ) ≤ c * s ^ 2 →
      ∀ start : Lattice,
      let f := fun k : ℕ => nativeForcing D i
        (regularizedNativeBandLp D hfinite a (N+k) 8)
      let v := ∑' k, f k
      let w := (2 : ℂ) • walkResolvent D 8 (2 / T) v
      Summable f ∧
        ((T⁻¹ : ℝ) : ℂ) • w + (1 / 2 : ℂ) • phaseDirichlet D 8 w = v ∧
        ‖w‖ ≤ K * Real.sqrt T * manuscriptEll N T ∧
        (∀ k : Fin 2, ‖translateLp D 8 (step k) w-w‖ ≤ K * manuscriptEll N T) ∧
        (fun x => (v x).re) =ᵐ[law D] massiveDirichletPhaseRep D w T ∧
        (∫⁻ q : (Environment × GridOffset phaseRect) × QuenchedSpace,
          ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
            (qfbCurrentOccupation phaseRect (massiveDirichletPhaseObservable D w T)
              q.1 start t.val q.2 ^ 8) ∂tiledAugmentedQuenchedLaw D phaseRect start) ≤
        ENNReal.ofReal (C' * (T ^ 4 * Real.log (2 + s) ^ 8)) := by
  obtain ⟨N₀, K, hK, C, hC, hbound⟩ :=
    exists_actual_summed_lowFrequency_manuscript_joint_occupation_bounds
      D hrev S E hcross hfinite a
  refine ⟨N₀, K, hK, C * (7 + 9 * c) ^ 8, by positivity, ?_⟩
  intro N hN i T hT hlarge s hs hscale hNs start
  dsimp only
  let w := (2 : ℂ) • walkResolvent D 8 (2 / T)
    (∑' k, nativeForcing D i (regularizedNativeBandLp D hfinite a (N+k) 8))
  obtain ⟨hsummable, hinverse, hw, hg, hreal, hocc⟩ :=
    hbound N hN i T hT hlarge start
  dsimp only at hsummable hinverse hw hg hreal hocc
  refine ⟨hsummable, hinverse, hw, hg, hreal, hocc.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hEll0 : 0 ≤ manuscriptEll N T :=
    zero_le_one.trans (one_le_manuscriptEll_at_scale N hT)
  have hEll := manuscriptEll_le_qtnormLog N hT hs hc hscale hNs
  have hpow : manuscriptEll N T ^ 8 ≤
      ((7 + 9 * c) * Real.log (2 + s)) ^ 8 :=
    pow_le_pow_left₀ hEll0 hEll 8
  calc
    C * (T ^ 4 * manuscriptEll N T ^ 8) ≤
        C * (T ^ 4 * ((7 + 9 * c) * Real.log (2 + s)) ^ 8) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (C * (7 + 9 * c) ^ 8) * (T ^ 4 * Real.log (2 + s) ^ 8) := by ring

end

end SquareIce.Analysis.O2ActualManuscriptLogScale
