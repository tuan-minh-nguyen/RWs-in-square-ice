import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Convergence in law under a varying transformation of paths

For each closed set in the target, we consider the closures of its inverse
images over the tails of the sequence. For the square-ice paths this permits
a different time change at each index and continuity only at the Brownian
paths. We need measurability of the random paths themselves.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace SquareIce.FiniteCell.ShortInterval

/-- We test convergence in law using arbitrary deterministic sequences of
points of the sample space. Along these sequences we only require continuity
at paths in the range of the limiting process. -/
theorem tendstoInDistribution_of_pathwise
    {E F Ω Ξ : Type*} [PseudoEMetricSpace E] [TopologicalSpace F] [MeasurableSpace E]
    [MeasurableSpace F] [OpensMeasurableSpace E] [OpensMeasurableSpace F]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → F} {Z : Ξ → E} {W : Ξ → F}
    (hX : TendstoInDistribution X atTop Z (fun _ => μ) ν)
    (hY : ∀ n, AEMeasurable (Y n) μ) (hW : AEMeasurable W ν)
    (h : ∀ (ω : Ξ) (k : ℕ → ℕ) (z : ℕ → Ω), Tendsto k atTop atTop →
      Tendsto (fun n => X (k n) (z n)) atTop (𝓝 (Z ω)) →
      Tendsto (fun n => Y (k n) (z n)) atTop (𝓝 (W ω))) :
    TendstoInDistribution Y atTop W (fun _ => μ) ν := by
  refine ⟨hY, hW, ?_⟩
  apply tendsto_of_forall_isClosed_limsup_le'
  intro A hA
  let C (m : ℕ) := closure {x | ∃ n ≥ m, ∃ z, X n z = x ∧ Y n z ∈ A}
  have hC (m : ℕ) : IsClosed (C m) := isClosed_closure
  have hanti : Antitone C := by
    intro i j hij
    apply closure_mono
    rintro x ⟨n, hn, hz⟩
    exact ⟨n, hij.trans hn, hz⟩
  change limsup (fun n => (μ.map (Y n)) A) atTop ≤ (ν.map W) A
  refine le_trans (b := (ν.map Z) (⋂ m, C m)) ?_ ?_
  · rw [hanti.measure_iInter (fun m => (hC m).measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun m => ?_
    have hlim : limsup (fun n => (μ.map (X n)) (C m)) atTop ≤ (ν.map Z) (C m) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto (hC m)
    refine le_trans (limsup_le_limsup ?_) hlim
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [Measure.map_apply_of_aemeasurable (hY n) hA.measurableSet,
      Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable n) (hC m).measurableSet]
    exact measure_mono (fun z hz => subset_closure ⟨n, hn, z, rfl, hz⟩)
  · rw [Measure.map_apply_of_aemeasurable hW hA.measurableSet,
      Measure.map_apply_of_aemeasurable hX.aemeasurable_limit
        (MeasurableSet.iInter fun n => (hC n).measurableSet)]
    apply measure_mono
    intro ω hω
    have hsel (m : ℕ) : ∃ n ≥ m, ∃ z, Y n z ∈ A ∧
        edist (X n z) (Z ω) < ENNReal.ofReal (1 / ((m:ℝ) + 1)) := by
      obtain ⟨x, ⟨n, hn, z, he, hz⟩, hd⟩ := EMetric.mem_closure_iff.mp
        (show Z ω ∈ C m from mem_iInter.mp hω m)
        (ENNReal.ofReal (1 / ((m:ℝ) + 1))) (by positivity)
      exact ⟨n, hn, z, hz, by rw [he, edist_comm]; exact hd⟩
    choose k hk z hz hd using hsel
    apply hA.mem_of_tendsto (h ω k z (tendsto_atTop_mono hk tendsto_id) ?_)
      (Eventually.of_forall hz)
    have h₀ := (ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [ENNReal.ofReal_zero] at h₀
    rw [EMetric.tendsto_nhds]
    intro ε hε
    filter_upwards [h₀.eventually (gt_mem_nhds hε)] with n hn
    exact (hd n).trans hn

end SquareIce.FiniteCell.ShortInterval
