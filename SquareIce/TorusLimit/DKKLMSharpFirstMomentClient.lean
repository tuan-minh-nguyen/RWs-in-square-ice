import SquareIce.TorusLimit.DKKLMSharpFirstMoment
import SquareIce.TorusLimit.OrderedRectangleCrossings

set_option warningAsError true

/-!
# Open-assumption-free client of the sharp crossing tail sum

The existing bounded-width start-counting estimate supplies an exponential
tail for every probability measure on `Environment`.  This yields an actual
integrability and first-moment bound for the literal published even crossing
counter.  The rate is weak and depends on the width bound; this is not DKKLM's
new exterior-conditioned estimate and no raw-limit assertion is made.
-/

open scoped ENNReal BigOperators ProbabilityTheory
open MeasureTheory Set Filter

namespace SquareIce.OrderedRectangleCrossings

open Components InfiniteVolume EnvironmentCompact TorusLimit
open SquareIce.DKKLMSharpFirstMoment

/-- Every bounded-width crossing counter is integrable, uniformly over all
probability measures on the actual full-plane environment. -/
theorem exists_actualOrderedCrossingZ_integrable_and_firstMoment_bound
    (B : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (μ : Measure Environment) [IsProbabilityMeasure μ]
      (x : Lattice) (t : ℝ) (d : Fin 4), crossingN t ≤ B →
      Integrable (fun ω => (actualOrderedCrossingZ ω x t d : ℝ)) μ ∧
        (∫ ω, (actualOrderedCrossingZ ω x t d : ℝ) ∂μ) ≤ K := by
  obtain ⟨q, hq0, hq1, htail⟩ :=
    TorusLimit.exists_orderedCrossing_tail_of_bounded_width B
  refine ⟨4 / (1 - q), by positivity, ?_⟩
  intro μ _ x t d hn
  let N : Environment → ℕ := fun ω => actualOrderedCrossingPairCount ω x t d
  have hN : Measurable N := measurable_actualOrderedCrossingPairCount_native x t d
  have hNtail : ∀ j : ℕ, μ {ω | j ≤ N ω} ≤ ENNReal.ofReal (2 * q ^ j) := by
    intro j
    have hs : {ω | j ≤ N ω} = {ω | 2 * j ≤ actualOrderedCrossingZ ω x t d} := by
      ext ω
      simp only [Set.mem_ofPred_eq, N, actualOrderedCrossingPairCount]
      omega
    rw [hs]
    exact htail μ x t d j hn
  have hiN : Integrable (fun ω => (N ω : ℝ)) μ :=
    integrable_natCast_of_geometric_tail hN (by norm_num) hq0.le hq1 hNtail
  have hi : Integrable (fun ω => (actualOrderedCrossingZ ω x t d : ℝ)) μ := by
    apply Integrable.congr (hiN.const_mul (2 : ℝ))
    filter_upwards [] with ω
    rw [actualOrderedCrossingZ_eq_two_mul_pairCount]
    push_cast
    ring
  refine ⟨hi, ?_⟩
  have hmean := integral_actualOrderedCrossingZ_native_le_two_mul_div_of_geometric_tail
    μ x t d (C := 2) (q := q) (by norm_num) hq0.le hq1 (by
      intro j
      exact htail μ x t d j hn)
  norm_num at hmean
  exact hmean

/-- A completely explicit width-two instance, still for every probability
measure and every centred rectangle of short-side parameter at most two. -/
theorem exists_actualOrderedCrossingZ_firstMoment_bound_width_two :
    ∃ K : ℝ, 0 < K ∧ ∀ (μ : Measure Environment) [IsProbabilityMeasure μ]
      (x : Lattice) (t : ℝ) (d : Fin 4), crossingN t ≤ 2 →
        (∫ ω, (actualOrderedCrossingZ ω x t d : ℝ) ∂μ) ≤ K := by
  obtain ⟨K, hK, hbound⟩ := exists_actualOrderedCrossingZ_integrable_and_firstMoment_bound 2
  exact ⟨K, hK, fun μ _ x t d hn => (hbound μ x t d hn).2⟩

end SquareIce.OrderedRectangleCrossings
