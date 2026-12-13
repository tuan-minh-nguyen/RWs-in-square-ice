import Mathlib.Probability.Process.Predictable
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Predictability of continuous adapted processes -/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace SquareIce.FullPlaneWalk

noncomputable section

private def leftIndex (n : ℕ) (t : ℝ≥0) : ℕ :=
  ⌈t * ((n : ℝ≥0) + 1)⌉₊ - 1

private def gridPoint (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / ((n : ℝ≥0) + 1)

private lemma mem_gridInterval (n k : ℕ) (t : ℝ≥0) :
    t ∈ Ioc (gridPoint n k) (gridPoint n (k + 1)) ↔
      ⌈t * ((n : ℝ≥0) + 1)⌉₊ = k + 1 := by
  have hn : 0 < (n : ℝ≥0) + 1 := by positivity
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k), mem_Ioc, gridPoint, gridPoint,
    div_lt_iff₀ hn, le_div_iff₀ hn, Nat.succ_sub_one]

private lemma leftIndex_spec (n : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    t ∈ Ioc (gridPoint n (leftIndex n t)) (gridPoint n (leftIndex n t + 1)) := by
  rw [mem_gridInterval, leftIndex, Nat.sub_add_cancel]
  exact Nat.ceil_pos.mpr (by positivity)

private lemma tendsto_leftIndex (t : ℝ≥0) :
    Tendsto (fun n => gridPoint n (leftIndex n t)) atTop (𝓝 t) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h | h
  · subst t
    simp [leftIndex, gridPoint]
  apply NNReal.tendsto_coe.mp
  have hi : Tendsto (fun n : ℕ => (t : ℝ) - 1 / (n + 1 : ℝ)) atTop (𝓝 (t : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds (x := (t : ℝ)) |>.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hi tendsto_const_nhds ?_ ?_
  · intro n
    have hh := NNReal.coe_le_coe.mpr (leftIndex_spec n h).2
    simp only [gridPoint, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one, Nat.cast_add, Nat.cast_one, add_div] at hh ⊢
    exact sub_le_iff_le_add.mpr hh
  · exact fun n => NNReal.coe_le_coe.mpr (leftIndex_spec n h).1.le

/-- Sampling at the left endpoints of the intervals $(k/(n+1),(k+1)/(n+1)]$,
we obtain predictable approximations converging along each continuous path. -/
theorem isStronglyPredictable_of_continuous
    {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (ha : StronglyAdapted ℱ X) (hc : ∀ z, Continuous (fun t => X t z)) :
    IsStronglyPredictable ℱ X := by
  let Y (n : ℕ) (p : ℝ≥0 × Ω) := X (gridPoint n (leftIndex n p.1)) p.2
  have hm (n : ℕ) : StronglyMeasurable[ℱ.predictable] (Y n) := by
    apply Measurable.stronglyMeasurable
    intro A hA
    have he : Y n ⁻¹' A = ({0} ×ˢ (X 0 ⁻¹' A)) ∪ ⋃ k : ℕ,
        Ioc (gridPoint n k) (gridPoint n (k + 1)) ×ˢ (X (gridPoint n k) ⁻¹' A) := by
      ext ⟨t, z⟩
      constructor
      · intro hz
        rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h | h
        · subst t
          exact Or.inl ⟨rfl, by simpa [Y, gridPoint, leftIndex] using hz⟩
        · exact Or.inr (mem_iUnion.mpr ⟨leftIndex n t, leftIndex_spec n h, hz⟩)
      · rintro (⟨ht, hz⟩ | h)
        · change t = 0 at ht
          subst t
          simpa [Y, gridPoint, leftIndex] using hz
        · obtain ⟨k, ht, hz⟩ := mem_iUnion.mp h
          have hk : leftIndex n t = k := by
            rw [leftIndex, (mem_gridInterval n k t).mp ht, Nat.add_sub_cancel]
          change X (gridPoint n (leftIndex n t)) z ∈ A
          rw [hk]
          exact hz
    rw [he]
    exact (measurableSet_predictable_singleton_bot_prod
      (𝓕 := ℱ) ((ha 0).measurable hA)).union (MeasurableSet.iUnion fun k =>
        measurableSet_predictable_Ioc_prod (𝓕 := ℱ) (gridPoint n k) (gridPoint n (k + 1)) ((ha (gridPoint n k)).measurable hA))
  apply stronglyMeasurable_of_tendsto (u := atTop) hm
  rw [tendsto_pi_nhds]
  exact fun p => ((hc p.2).tendsto p.1).comp (tendsto_leftIndex p.1)

end

end SquareIce.FullPlaneWalk
