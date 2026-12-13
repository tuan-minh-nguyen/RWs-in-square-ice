import SquareIce.Analysis.Drift.CurrentExponential
import SquareIce.Probability.Poisson.StoppedExponential

/-! # Maximal inequality over all arrival times -/

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open Probability Preorder

variable (U : Rect) (V : Axis → Environment × GridOffset U → ℝ) (θ : ℝ)
    (a : Environment × GridOffset U) (start : Lattice)

private abbrev History (k : ℕ) :=
  ((i : Finset.Iic k) → ℝ) × ((i : Finset.Iic k) → Choice)

/-- Only the first $k+1$ gaps and choices affect the sum up to arrival $k+1$. -/
private def historyScore (k : ℕ) (p : History k) (j : ℕ) :=
  currentScore U V θ a start
    ((fun i => if h : i ≤ k then p.1 ⟨i, Finset.mem_Iic.mpr h⟩ else 0), prefixChoices p.2) j

private theorem measurable_historyScore (k j : ℕ) :
    Measurable (fun p => historyScore U V θ a start k p j) := by
  unfold historyScore currentScore
  apply Finset.measurable_fun_sum
  intro i _
  have hg : Measurable (fun p : History k =>
      if h : i ≤ k then p.1 ⟨i, Finset.mem_Iic.mpr h⟩ else 0) := by
    by_cases h : i ≤ k
    · simp only [dif_pos h]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [dif_neg h]
      exact measurable_const
  exact ((measurable_of_countable (fun C : (i : Finset.Iic k) → Choice =>
    θ * qfbSignedJump V (tiledSkeletonState U a start (prefixChoices C) i)
      (prefixChoices C i))).comp measurable_snd).sub
    (hg.mul ((measurable_of_countable (fun C : (i : Finset.Iic k) → Choice =>
      θ * qfbForwardCompensator U V (tiledSkeletonState U a start (prefixChoices C) i) +
      θ ^ 2 * qfbForwardBracketDensity U V (tiledSkeletonState U a start (prefixChoices C) i)
    )).comp measurable_snd))

private theorem historyScore_eq (k : ℕ) (z : QuenchedSpace) (j : ℕ) (hj : j ≤ k+1) :
    currentScore U V θ a start z j =
      historyScore U V θ a start k (completedJumpPrefix k z) j := by
  unfold historyScore currentScore completedJumpPrefix
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ k := Nat.le_of_lt_succ ((Finset.mem_range.mp hi).trans_le hj)
  have hw : walkState start (prefixChoices (frestrictLe k z.2)) i = walkState start z.2 i := by
    apply walkState_congr_of_choice_prefix
    intro l hl
    simp [prefixChoices, frestrictLe_apply, hl.le.trans h]
  have he : prefixChoices (frestrictLe k z.2) i = z.2 i := by
    simp [prefixChoices, frestrictLe_apply, h]
  simp only [tiledSkeletonState, dif_pos h, frestrictLe_apply, hw, he]

private theorem measurable_history (k : ℕ) : Measurable (completedJumpPrefix k) :=
  ((measurable_frestrictLe k).comp measurable_fst).prodMk
    ((measurable_frestrictLe k).comp measurable_snd)

/-- We integrate over the next choice and gap conditional on the two
observed histories, with the outgoing rates at the current vertex. -/
theorem currentScore_crossing_le (hV : ∀ i b, |θ * V i b| ≤ 1) (h : ℝ) :
    (independentQuenchedLaw a.1 start).real {z | ∃ n, h < currentScore U V θ a start z n} ≤
      Real.exp (-h) := by
  apply exponential_crossing_le (currentScore U V θ a start) _
    (fun z => by simp [currentScore]) (currentScore_one_le U V θ a start hV) h
  · intro k
    let X := completedJumpPrefix k
    let Y := completedJumpNext k
    let μ := independentQuenchedLaw a.1 start
    let κ := completedJumpNextKernel a.1 start k
    have hY : Measurable Y := by unfold Y completedJumpNext; fun_prop
    have hxy : μ.map (fun z => (X z, Y z)) = μ.map X ⊗ₘ κ := by
      rw [← compProd_map_condDistrib hY.aemeasurable]
      exact Measure.compProd_congr (condDistrib_completedJumpNext a.1 start k)
    let B (C : (i : Finset.Iic k) → Choice) := qfbPrefixState U a start C
    let d (C : (i : Finset.Iic k) → Choice) :=
      θ * qfbForwardCompensator U V (B C) + θ ^ 2 * qfbForwardBracketDensity U V (B C)
    let L (p : History k × (ℝ × Choice)) :=
      θ * qfbSignedJump V (B p.1.2) p.2.2 - p.2.1 * d p.1.2
    refine stoppedExponential_step (measurable_history k) hY hxy h (k+1)
      _ (historyScore U V θ a start k) L (measurable_historyScore U V θ a start k)
      ?_ (historyScore_eq U V θ a start k) ?_ ?_
    · exact ((measurable_of_countable (fun p : ((i : Finset.Iic k) → Choice) × Choice =>
        θ * qfbSignedJump V (B p.1) p.2)).comp (measurable_fst.snd.prodMk measurable_snd.snd)).sub
        (measurable_snd.fst.mul ((measurable_of_countable d).comp measurable_fst.snd))
    · intro z
      rw [← historyScore_eq U V θ a start k z _ le_rfl, currentScore, Finset.sum_range_succ]
      have hw : walkState start (prefixChoices (frestrictLe k z.2)) (k+1) =
          walkState start z.2 (k+1) := by
        apply walkState_congr_of_choice_prefix
        intro j hj
        simp [prefixChoices, frestrictLe_apply, Nat.lt_succ_iff.mp hj]
      simp only [L, d, B, currentScore, qfbPrefixState, prefixState, tiledSkeletonState,
        completedJumpPrefix, Y, completedJumpNext, hw]
    · intro p
      simp only [κ, completedJumpNextKernel, Kernel.prod_apply, Kernel.const_apply,
        Kernel.prodMkLeft_apply]
      exact current_exponential_step U V θ (B p.2) hV (nextChoiceKernel a.1 start k p.2)
        (integral_qfbNextSignedJump V a start p.2) (integral_qfbNextSignedJump_sq V a start p.2)
  · intro j
    simp_rw [fun z => historyScore_eq U V θ a start j z j (Nat.le_succ _)]
    exact (measurable_historyScore U V θ a start j j).comp (measurable_history j)

end
end SquareIce.FiniteCell.ShortInterval
