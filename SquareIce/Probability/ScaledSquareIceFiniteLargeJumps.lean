/-
Native adaptation of Remy Degenne's finite-large-left-jump argument in
`BrownianMotion/StochasticIntegral/Cadlag.lean`, commit
8fd8dc52830cdd07cf9cc8eadd533e284425fa6f (Apache-2.0).
Source: https://github.com/RemyDegenne/brownian-motion.
The target here is the project's distinct `CadlagInterval` witness.
-/

import SquareIce.Probability.ScaledSquareIceEvaluationMeasurability
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.Compact

/-!
# Finite large-jump sets for bounded square-ice paths

This is a pathwise ingredient, not the missing `J₁`-valued strong-measurability
proof. The generic argument applies to the project's literal `CadlagInterval`:
on the compact horizon, jumps separated by a fixed uniform entourage cannot
accumulate. No identification of the `J₁` Borel algebra with a product algebra
is used.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume

noncomputable section

/-- Left-jump times of a path on the literal bounded horizon. -/
def intervalLeftJumpSet {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (x : CadlagInterval U E) : Set (Horizon U) :=
  {t | Function.leftLim x.1 t ≠ x t}

/-- For a literal bounded-horizon càdlàg path, the left-jump times are exactly
its discontinuity times. -/
theorem intervalLeftJumpSet_eq_discontinuitySet
    {U : ℝ≥0} {E : Type*} [TopologicalSpace E] [T2Space E]
    (x : CadlagInterval U E) :
    intervalLeftJumpSet x = {t | ¬ ContinuousAt x.1 t} := by
  ext t
  refine ⟨fun h hc => h (hc.continuousWithinAt.leftLim_eq), fun hc h => hc ?_⟩
  refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, x.property.1 t⟩
  simpa [ContinuousWithinAt, h] using tendsto_leftLim_of_tendsto (x.property.2 t)

/-- Left jumps which fail to lie in a prescribed uniform entourage. -/
def intervalLargeLeftJumpSet {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (x : CadlagInterval U E) (v : Set (E × E)) : Set (Horizon U) :=
  {t | (x t, Function.leftLim x.1 t) ∉ v}

/-- Left jumps of metric size at least `ε`. -/
def intervalMetricLargeLeftJumpSet {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x : CadlagInterval U E) (ε : ℝ) : Set (Horizon U) :=
  {t | ε ≤ dist (x t) (Function.leftLim x.1 t)}

private lemma not_accPt_intervalLargeLeftJumpSet
    {U : ℝ≥0} {E : Type*} [UniformSpace E] (x : CadlagInterval U E)
    {v : Set (E × E)} (hv : v ∈ uniformity E) (t : Horizon U) :
    ¬ AccPt t (𝓟 (intervalLargeLeftJumpSet x v)) := by
  obtain ⟨u, hu, husymm, huv⟩ := comp_comp_symm_mem_uniformity_sets hv
  intro ht
  have hsplit :
      (𝓝[<] t ⊓ 𝓟 (intervalLargeLeftJumpSet x v)).NeBot ∨
        (𝓝[>] t ⊓ 𝓟 (intervalLargeLeftJumpSet x v)).NeBot := by
    rw [← sup_neBot, ← inf_sup_right]
    simpa [AccPt, ← nhdsLT_sup_nhdsGT t] using ht
  refine hsplit.elim (fun h => ?_) (fun h => ?_)
  · have hnb : (𝓝[<] t).NeBot := h.mono inf_le_left
    rw [← frequently_mem_iff_neBot] at h
    contrapose! h
    have htt : ¬ IsBot t := by
      by_contra
      exact (not_neBot.2 <| nhdsLT_eq_bot_iff.2 (Or.inl this)) hnb
    obtain ⟨a, ha⟩ : ∃ a, a < t := by
      simpa only [IsBot, not_forall, not_le] using htt
    obtain ⟨b, hb⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ha).1 <|
      (Uniform.tendsto_nhds_left.1 <|
        (tendsto_leftLim_of_tendsto (x.property.2 t))).eventually_mem hu
    have h2 (s) (hs : s ∈ Set.Ioo b t) :
        ∃ r, r ∈ Set.Ioc b s ∧ (x.1 r, Function.leftLim x.1 s) ∈ u := by
      by_cases! hn : (𝓝[<] s).NeBot
      · exact ((eventually_mem_set.2 (Ioc_mem_nhdsLT hs.1)).and <|
          (Uniform.tendsto_nhds_left.1
            (tendsto_leftLim_of_tendsto (x.property.2 s))).eventually_mem hu).exists
      · rw [leftLim_eq_of_eq_bot x.1 hn]
        exact ⟨s, ⟨hs.1, refl s⟩, refl_mem_uniformity hu⟩
    refine eventually_of_mem (Ioo_mem_nhdsLT hb.1) fun s hs => ?_
    obtain ⟨r, hr⟩ := h2 s hs
    simpa [intervalLargeLeftJumpSet] using huv <| SetRel.prodMk_mem_comp
      (SetRel.prodMk_mem_comp (hb.2 hs)
        (SetRel.symm _ (hb.2 ⟨hr.1.1, hr.1.2.trans_lt hs.2⟩))) hr.2
  · have hnb : (𝓝[>] t).NeBot := h.mono inf_le_left
    rw [← frequently_mem_iff_neBot] at h
    contrapose! h
    have htt : ¬ IsTop t := by
      by_contra
      exact (not_neBot.2 <| nhdsGT_eq_bot_iff.2 (Or.inl this)) hnb
    obtain ⟨a, ha⟩ : ∃ a, t < a := by
      simpa only [IsTop, not_forall, not_le] using htt
    obtain ⟨b, hb⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ha).1 <|
      (Uniform.continuousWithinAt_iff'_left.1 <| x.property.1 t).eventually_mem hu
    have h2 (s) (hs : s ∈ Set.Ioo t b) :
        ∃ r, r ∈ Set.Ioc t s ∧ (x.1 r, Function.leftLim x.1 s) ∈ u := by
      by_cases! hn : (𝓝[<] s).NeBot
      · exact ((eventually_mem_set.2 (Ioc_mem_nhdsLT hs.1)).and <|
          (Uniform.tendsto_nhds_left.1
            (tendsto_leftLim_of_tendsto (x.property.2 s))).eventually_mem hu).exists
      · rw [leftLim_eq_of_eq_bot x.1 hn]
        exact ⟨s, ⟨hs.1, refl s⟩, refl_mem_uniformity hu⟩
    refine eventually_of_mem (Ioo_mem_nhdsGT hb.1) fun s hs => ?_
    obtain ⟨r, hr⟩ := h2 s hs
    simpa [intervalLargeLeftJumpSet] using huv <| SetRel.prodMk_mem_comp
      (SetRel.prodMk_mem_comp (hb.2 hs)
        (SetRel.symm _ (hb.2 ⟨hr.1.1, hr.1.2.trans_lt hs.2⟩))) hr.2

/-- On a compact bounded horizon, a càdlàg path has only finitely many left
jumps outside any fixed uniform entourage. -/
theorem finite_intervalLargeLeftJumpSet
    {U : ℝ≥0} {E : Type*} [UniformSpace E] (x : CadlagInterval U E)
    {v : Set (E × E)} (hv : v ∈ uniformity E) :
    (intervalLargeLeftJumpSet x v).Finite := by
  by_contra! h
  obtain ⟨t, ht⟩ := h.exists_accPt_principal
  exact not_accPt_intervalLargeLeftJumpSet x hv t ht

/-- In particular, for every positive metric threshold there are only finitely
many left jumps of size at least that threshold. -/
theorem finite_intervalMetricLargeLeftJumpSet
    {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x : CadlagInterval U E) {ε : ℝ} (hε : 0 < ε) :
    (intervalMetricLargeLeftJumpSet x ε).Finite := by
  let v : Set (E × E) := {p | dist p.1 p.2 < ε}
  have hv : v ∈ uniformity E := Metric.dist_mem_uniformity hε
  have heq : intervalMetricLargeLeftJumpSet x ε = intervalLargeLeftJumpSet x v := by
    ext t
    change ε ≤ dist (x t) (Function.leftLim x.1 t) ↔
      ¬ dist (x t) (Function.leftLim x.1 t) < ε
    exact not_lt.symm
  rw [heq]
  exact finite_intervalLargeLeftJumpSet x hv

/-- The actual scaled square-ice path, including its positive-time and regular
fallback cases, has finite uniform-entourage large-left-jump sets on every
bounded horizon. This is pointwise in the clock/skeleton sample. -/
theorem finite_largeLeftJumpSet_scaledSquareIcePath
    (U T : ℝ≥0) (a : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice))
    {v : Set (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ))}
    (hv : v ∈ uniformity (WithLp 2 (ℝ × ℝ))) :
    (intervalLargeLeftJumpSet (scaledSquareIcePath U T a start z) v).Finite :=
  finite_intervalLargeLeftJumpSet _ hv

/-- Metric-threshold specialization for the actual square-ice path. -/
theorem finite_metricLargeLeftJumpSet_scaledSquareIcePath
    (U T : ℝ≥0) (a : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) {ε : ℝ} (hε : 0 < ε) :
    (intervalMetricLargeLeftJumpSet (scaledSquareIcePath U T a start z) ε).Finite :=
  finite_intervalMetricLargeLeftJumpSet _ hε

end
end SquareIce.FullPlaneWalk.QuenchedJ1
