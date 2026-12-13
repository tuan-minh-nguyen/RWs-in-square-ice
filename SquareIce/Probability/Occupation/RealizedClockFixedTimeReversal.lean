import SquareIce.Probability.Poisson.FixedTimeClockReversal
import SquareIce.Probability.Poisson.ClockBridge
import SquareIce.Probability.Poisson.ExponentialRestart

/-!
# Fixed-time reversal on the realized rate-two clock

We project the actual rate-two gap law onto the completed gaps and the
following full gap, and restrict it to the actual count at the horizon.
At a fixed time, the exceptional equality with an arrival has measure zero.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set

namespace SquareIce.FullPlaneWalk

open SquareIce.PoissonRestart

noncomputable section

/-- The first `k + 1` gaps and the full gap immediately following them. -/
def rateTwoClockPrefix (k : ℕ) (g : RateTwoClockSpace) : ClockPrefix k :=
  (fun i => g i, g (k + 1))

theorem measurable_rateTwoClockPrefix (k : ℕ) : Measurable (rateTwoClockPrefix k) := by
  unfold rateTwoClockPrefix
  have h (i : ℕ) : Measurable (fun g : RateTwoClockSpace => g i) := measurable_pi_apply i
  exact (measurable_pi_lambda _ (fun i : Fin (k + 1) => h i)).prodMk (h (k + 1))

theorem hasLaw_rateTwoClockPrefix (k : ℕ) :
    HasLaw (rateTwoClockPrefix k) (exponentialClockPrefix 2 k) rateTwoGapLaw := by
  let := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 2 by norm_num)
  let read (g : RateTwoClockSpace) (i : Fin (k + 2)) : ℝ := g i
  have hmeas : Measurable read := measurable_pi_lambda _ (fun i => measurable_pi_apply (i : ℕ))
  have hInd : iIndepFun (fun i : Fin (k + 2) => fun g : RateTwoClockSpace => g i) rateTwoGapLaw :=
    iIndepFun_rateTwoGap.precomp Fin.val_injective
  have hread : MeasurePreserving read rateTwoGapLaw
      (Measure.pi fun _ : Fin (k + 2) => expMeasure (2 : ℝ)) := by
    refine ⟨hmeas, ?_⟩
    change rateTwoGapLaw.map (fun g (i : Fin (k + 2)) => g i) = _
    have hmap := hInd.map_fun_eq_pi_map
      (fun i : Fin (k + 2) => (hasLaw_rateTwoGap (i : ℕ)).aemeasurable)
    rw [hmap]
    exact congrArg Measure.pi (funext fun i => (hasLaw_rateTwoGap (i : ℕ)).map_eq)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) (Fin.last (k + 1))
  have hsplit := measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 2) => expMeasure (2 : ℝ)) (Fin.last (k + 1))
  have h := (Measure.measurePreserving_swap (μ := expMeasure (2 : ℝ))
    (ν := Measure.pi fun _ : Fin (k + 1) => expMeasure (2 : ℝ))).comp (hsplit.comp hread)
  have heq : Prod.swap ∘ (e ∘ read) = rateTwoClockPrefix k := by
    funext g
    apply Prod.ext
    · funext i
      change g ((Fin.last (k + 1)).succAbove i : Fin (k + 2)) = g (i : ℕ)
      rw [Fin.succAbove_last]
      rfl
    · rfl
  change MeasurePreserving (Prod.swap ∘ (e ∘ read)) rateTwoGapLaw
    (exponentialClockPrefix 2 k) at h
  rw [heq] at h
  exact h.hasLaw

theorem sum_rateTwoClockPrefix (k : ℕ) (g : RateTwoClockSpace) :
    (∑ i, (rateTwoClockPrefix k g).1 i) = arrivalTime g k := by
  simp only [rateTwoClockPrefix, arrivalTime, Fin.sum_univ_eq_sum_range]

theorem ae_arrivalTime_ne (k : ℕ) (T : ℝ) :
    ∀ᵐ g ∂rateTwoGapLaw, arrivalTime g k ≠ T := by
  have h := hasLaw_arrival_gamma (P := rateTwoGapLaw)
    (T := fun i (g : RateTwoClockSpace) => g i) (show (0 : ℝ) < 2 by norm_num)
    hasLaw_rateTwoGap iIndepFun_rateTwoGap k
  rw [ae_iff]
  simp only [ne_eq, not_not]
  calc
    _ = gammaMeasure (k + 1) 2 {T} := h.measure_eq (measurableSet_singleton T)
    _ = 0 := (withDensity_absolutelyContinuous volume (gammaPDF (k + 1) 2))
      (measure_singleton T)

theorem ae_rateTwoClockPrefix_straddle_iff_count (k : ℕ) (T : ℝ) :
    (rateTwoClockPrefix k ⁻¹' clockPrefixStraddle T) =ᵐ[rateTwoGapLaw]
      {g | (realizedJumpClock g).count T = k + 1} := by
  filter_upwards [ClockBridge.ae_goodRateTwoGaps, ae_arrivalTime_ne k T] with g hg hne
  apply propext
  change rateTwoClockPrefix k g ∈ clockPrefixStraddle T ↔
    (realizedJumpClock g).count T = k + 1
  rw [realizedJumpClock_of_good g hg, JumpClock.count_eq_succ_iff]
  simp only [clockPrefixStraddle, mem_ofPred_eq, sum_rateTwoClockPrefix,
    goodJumpClock_jumpTime, arrivalTime_succ]
  exact ⟨fun h => ⟨h.2.1.le, h.2.2⟩,
    fun h => ⟨fun i => hg.positive i, lt_of_le_of_ne h.1 hne, h.2⟩⟩

/-- The clock prefix law restricted to the actual positive completed count. -/
theorem map_rateTwoClockPrefix_restrict_count (k : ℕ) (T : ℝ) :
    (rateTwoGapLaw.restrict {g | (realizedJumpClock g).count T = k + 1}).map
      (rateTwoClockPrefix k) = (exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T) := by
  rw [← Measure.restrict_congr_set (ae_rateTwoClockPrefix_straddle_iff_count k T),
    ← Measure.restrict_map (measurable_rateTwoClockPrefix k) (measurableSet_clockPrefixStraddle T),
    (hasLaw_rateTwoClockPrefix k).map_eq]

/-- Reversal preserves the exact joint law of the completed gaps and the
next full gap, on the count stratum of the realized clock. -/
theorem measurePreserving_reverseRateTwoClockPrefix_count (k : ℕ) (T : ℝ) :
    MeasurePreserving (reverseClockPrefix T)
      ((rateTwoGapLaw.restrict {g | (realizedJumpClock g).count T = k + 1}).map
        (rateTwoClockPrefix k))
      ((rateTwoGapLaw.restrict {g | (realizedJumpClock g).count T = k + 1}).map
        (rateTwoClockPrefix k)) := by
  rw [map_rateTwoClockPrefix_restrict_count]
  exact measurePreserving_reverseClockPrefix_exponential (by norm_num : (0 : ℝ) < 2) T

/-- On the actual count stratum, reversing the clock prefix and taking a
measurable observation of the independent marks gives the product of the
unchanged restricted clock law and the law of that observation. -/
theorem map_reversedRateTwoClockPrefix_prod_restrict_count
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] (μ : Measure E) [SFinite μ]
    {f : E → F} (hf : Measurable f) (k : ℕ) (T : ℝ) :
    ((rateTwoGapLaw.prod μ).restrict
      {w | (realizedJumpClock w.1).count T = k + 1}).map
        (fun w => (reverseClockPrefix T (rateTwoClockPrefix k w.1), f w.2)) =
      ((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod (μ.map f) := by
  let A : Set RateTwoClockSpace := {g | (realizedJumpClock g).count T = k + 1}
  have hset : {w : RateTwoClockSpace × E | (realizedJumpClock w.1).count T = k + 1} =
      A ×ˢ (univ : Set E) := by
    ext w
    simp only [A, mem_ofPred_eq, mem_prod, mem_univ, and_true]
  have hclock := measurePreserving_reverseClockPrefix_exponential (k := k)
    (by norm_num : (0 : ℝ) < 2) T
  have hpref := measurable_rateTwoClockPrefix k
  rw [hset, ← Measure.prod_restrict, Measure.restrict_univ]
  change ((rateTwoGapLaw.restrict A).prod μ).map
    (Prod.map (reverseClockPrefix T ∘ rateTwoClockPrefix k) f) = _
  rw [← Measure.map_prod_map _ _ (hclock.measurable.comp hpref) hf,
    ← Measure.map_map hclock.measurable hpref]
  change (Measure.map (reverseClockPrefix T)
    ((rateTwoGapLaw.restrict {g | (realizedJumpClock g).count T = k + 1}).map
      (rateTwoClockPrefix k))).prod (μ.map f) = _
  rw [map_rateTwoClockPrefix_restrict_count, hclock.map_eq]

/-- The reversed first gap is the actual unfinished holding time on the
original path. -/
theorem reverseRateTwoClockPrefix_first_holdingAge {k : ℕ} (T : ℝ)
    {g : RateTwoClockSpace} (hg : GoodRateTwoGaps g) :
    (reverseClockPrefix T (rateTwoClockPrefix k g)).1 0 =
      T - (realizedJumpClock g).holdingStart (k + 1) := by
  rw [reverseClockPrefix_first, sum_rateTwoClockPrefix, realizedJumpClock_of_good g hg,
    JumpClock.holdingStart, goodJumpClock_jumpTime]

end
end SquareIce.FullPlaneWalk
