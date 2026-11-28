import SquareIce.TorusLimit.CommonLimit.MaximalColoringEntropy
import SquareIce.TorusLimit.Entropy.PeriodicBoxCount
import SquareIce.TorusLimit.Entropy.PositiveBoxEntropy

/-!
# Absence of nonzero translation periods under maximal entropy

For any prescribed nonzero translation, we bound the probability of its
fixed-point event by comparing the entropy of a box with the count of
box restrictions of fixed colourings.
-/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory Set

namespace SquareIce.TorusLimit.FiniteEntropy

/-- If a set of at most `B` atoms has probability at least `p`, we bound
the entropy using weights with total mass at most one. -/
theorem probabilityEntropy_le_of_card_le_of_le_measureReal
    {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : ProbabilityMeasure α) (s : Finset α) (B : ℕ) (hB : 0 < B)
    (hcard : s.card ≤ B) {p : ℝ} (hp : p ≤ (ν : Measure α).real (s : Set α)) :
    probabilityEntropy ν ≤
      Real.log 2 + Real.log (B : ℝ) + (1 - p) * Real.log (Fintype.card α : ℝ) := by
  classical
  let q (a : α) : ℝ :=
    if a ∈ s then 1 / (2 * (B : ℝ)) else 1 / (2 * (Fintype.card α : ℝ))
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  have hCR : 0 < (Fintype.card α : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  have hqpos (a : α) : 0 < q a := by
    unfold q
    split_ifs <;> positivity
  have hsumS : (∑ a ∈ s, q a) = (s.card : ℝ) / (2 * (B : ℝ)) := by
    rw [Finset.sum_congr rfl (g := fun _ => 1 / (2 * (B : ℝ)))
      (fun a ha => if_pos ha)]
    simp [div_eq_mul_inv]
  have hsumC : (∑ a ∈ sᶜ, q a) = ((sᶜ).card : ℝ) / (2 * (Fintype.card α : ℝ)) := by
    rw [Finset.sum_congr rfl (g := fun _ => 1 / (2 * (Fintype.card α : ℝ)))
      (fun a ha => if_neg (Finset.mem_compl.mp ha))]
    simp [div_eq_mul_inv]
  have hqsum : ∑ a, q a ≤ 1 := by
    rw [← Finset.sum_add_sum_compl s q, hsumS, hsumC]
    have hS : (s.card : ℝ) / (2 * (B : ℝ)) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity)).2
      have h := show (s.card : ℝ) ≤ (B : ℝ) by exact_mod_cast hcard
      linarith
    have hC : ((sᶜ).card : ℝ) / (2 * (Fintype.card α : ℝ)) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity)).2
      have h : ((sᶜ).card : ℝ) ≤ (Fintype.card α : ℝ) := by
        exact_mod_cast (Finset.card_le_univ sᶜ)
      linarith
    linarith
  have hmassS : (∑ a ∈ s, measureMass ν a) = (ν : Measure α).real (s : Set α) :=
    sum_measureReal_singleton s
  have hmassC : (∑ a ∈ sᶜ, measureMass ν a) = 1 - (ν : Measure α).real (s : Set α) := by
    have h := Finset.sum_add_sum_compl s (measureMass ν)
    rw [hmassS, sum_measureMass] at h
    linarith
  have hcrossS : (∑ a ∈ s, measureMass ν a * Real.log (q a)) =
      (ν : Measure α).real (s : Set α) * (-Real.log (2 * (B : ℝ))) := by
    rw [Finset.sum_congr rfl (g := fun a => measureMass ν a * (-Real.log (2 * (B : ℝ))))
      (fun a ha => by simp only [q, if_pos ha, one_div, Real.log_inv]), ← Finset.sum_mul, hmassS]
  have hcrossC : (∑ a ∈ sᶜ, measureMass ν a * Real.log (q a)) =
      (1 - (ν : Measure α).real (s : Set α)) *
        (-Real.log (2 * (Fintype.card α : ℝ))) := by
    rw [Finset.sum_congr rfl (g := fun a =>
      measureMass ν a * (-Real.log (2 * (Fintype.card α : ℝ))))
      (fun a ha => by simp only [q, if_neg (Finset.mem_compl.mp ha), one_div, Real.log_inv]),
      ← Finset.sum_mul, hmassC]
  calc
    probabilityEntropy ν ≤ -∑ a, measureMass ν a * Real.log (q a) :=
      entropy_le_neg_sum_mul_log_of_sum_le_one (measureMass_nonneg ν)
        (fun a => (hqpos a).le) (sum_measureMass ν) hqsum (fun a _ => (hqpos a).ne')
    _ = Real.log 2 + (ν : Measure α).real (s : Set α) * Real.log (B : ℝ) +
        (1 - (ν : Measure α).real (s : Set α)) * Real.log (Fintype.card α : ℝ) := by
      rw [← Finset.sum_add_sum_compl s (fun a => measureMass ν a * Real.log (q a)),
        hcrossS, hcrossC, Real.log_mul (by norm_num) hBR.ne',
        Real.log_mul (by norm_num) hCR.ne']
      ring
    _ ≤ _ := by
      have hlogB : 0 ≤ Real.log (B : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ B from hB))
      have hlogC : 0 ≤ Real.log (Fintype.card α : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card α from Fintype.card_pos))
      have hS : (ν : Measure α).real (s : Set α) * Real.log (B : ℝ) ≤ Real.log (B : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right measureReal_le_one hlogB
      exact add_le_add (add_le_add_right hS _)
        (mul_le_mul_of_nonneg_right (sub_le_sub_left hp 1) hlogC)

end SquareIce.TorusLimit.FiniteEntropy

namespace SquareIce.TorusLimit.M7

open SquareIce Environment InfiniteVolume
open SquareIce.TorusLimit.Entropy SquareIce.TorusLimit.FiniteEntropy

private lemma boxRestriction_mem_periodicBoxColorings (n : ℕ) {z : Lattice}
    {c : ProperColoring} (hc : nativeColorTranslate z c = c) :
    boxRestriction n c ∈ periodicBoxColorings n z := by
  apply mem_periodicBoxColorings.mpr
  intro v w hw
  have h := congrArg (fun d : ProperColoring => d.1 w.1) hc
  change c.1 (w.1 + z) = c.1 w.1 at h
  rw [hw, sub_add_cancel] at h
  change c.1 w.1 = c.1 v.1
  rw [hw]
  exact h.symm

/-- A fixed nonzero translation preserves a set of colourings of measure
zero under any law with the maximal finite-box entropy bound. -/
theorem measure_fixedColorings_eq_zero_of_isMaxEntropyColoringLaw
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : IsMaxEntropyColoringLaw boxTopologicalEntropy μ)
    {z : Lattice} (hz : z ≠ 0) :
    (μ : Measure ProperColoring) {c | nativeColorTranslate z c = c} = 0 := by
  let p := (μ : Measure ProperColoring).real {c | nativeColorTranslate z c = c}
  let C : ℝ := (4 * (z.1.natAbs + z.2.natAbs) : ℕ) * Real.log 3
  have hle (n : ℕ) : boxTopologicalEntropy ≤
      Real.log 2 / ((n : ℝ) + 1) ^ 2 + C / ((n : ℝ) + 1) +
        (1 - p) * boxEntropyRatio n := by
    let s := periodicBoxColorings n z
    let B := 3 ^ (4 * (z.1.natAbs + z.2.natAbs) * (n + 1))
    have hp : p ≤ (boxLaw μ n : Measure (BoxColoring n)).real (s : Set (BoxColoring n)) := by
      rw [boxLaw_toMeasure, map_measureReal_apply (measurable_boxRestriction n)
        s.finite_toSet.measurableSet]
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro c hc
      exact boxRestriction_mem_periodicBoxColorings n hc
    have h := probabilityEntropy_le_of_card_le_of_le_measureReal (boxLaw μ n) s B
      (by dsimp [B]; positivity) (card_periodicBoxColorings_le n hz) hp
    have hlog : Real.log (B : ℝ) = C * ((n : ℝ) + 1) := by
      dsimp [B, C]
      push_cast
      rw [Real.log_pow]
      push_cast
      ring
    have hvol : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    calc
      boxTopologicalEntropy ≤ probabilityEntropy (boxLaw μ n) / ((n : ℝ) + 1) ^ 2 := by
        simpa only [Nat.cast_add, Nat.cast_one] using hμ.2 n
      _ ≤ (Real.log 2 + Real.log (B : ℝ) +
          (1 - p) * Real.log (Fintype.card (BoxColoring n) : ℝ)) /
          ((n : ℝ) + 1) ^ 2 := div_le_div_of_nonneg_right h hvol.le
      _ = _ := by
        rw [hlog]
        unfold boxEntropyRatio boxLogCount
        field_simp
  have h₁ : Tendsto (fun n : ℕ => Real.log 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_boxSide_atTop)
  have h₂ : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_boxSide_atTop
  have hlim := (h₁.add h₂).add (tendsto_boxEntropyRatio.const_mul (1 - p))
  have htop : boxTopologicalEntropy ≤ (1 - p) * boxTopologicalEntropy := by
    have h := ge_of_tendsto' hlim hle
    simpa only [add_zero, zero_add] using h
  have hp₀ : 0 ≤ p := measureReal_nonneg
  have hzero : p = 0 := by
    by_contra hne
    have hpos := mul_pos (lt_of_le_of_ne hp₀ (Ne.symm hne)) boxTopologicalEntropy_pos
    nlinarith
  exact (measureReal_eq_zero_iff (by finiteness)).mp hzero

/-- The full-plane colouring law is almost surely free of nonzero
translation periods. -/
theorem ae_no_translation_period_of_isMaxEntropyColoringLaw
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : IsMaxEntropyColoringLaw boxTopologicalEntropy μ) :
    ∀ᵐ c ∂(μ : Measure ProperColoring), ∀ z : Lattice,
      z ≠ 0 → nativeColorTranslate z c ≠ c := by
  rw [ae_all_iff]
  intro z
  by_cases hz : z = 0
  · simp [hz]
  · have hae : ∀ᵐ c ∂(μ : Measure ProperColoring), nativeColorTranslate z c ≠ c := by
      rw [ae_iff]
      simpa only [ne_eq, not_not] using measure_fixedColorings_eq_zero_of_isMaxEntropyColoringLaw hμ hz
    exact hae.mono (fun _ h _ => h)

end SquareIce.TorusLimit.M7
