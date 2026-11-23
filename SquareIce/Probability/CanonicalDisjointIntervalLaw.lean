/-
Disjoint consecutive-interval count laws for the canonical arrival point measure.

The independent-increment premise is deliberately explicit: this module proves the
new count-cast/independence and finite-product transport, not the renewal prefix gate.
The Boolean-atom and finite-product point-process mechanisms in
`ElboimSly/Foundations/PPP/Law.lean` (scottnarmstrong/elboim-sly, commit
3191c5f9c55c0662ee0bc92b8c79ff27f22f7d46, Apache-2.0) were inspected as background.
The implementation below is independent and uses Mathlib's `iIndepFun.map_fun_eq_pi_map`.
No arbitrary-Borel PPP statement is made here.
-/
import SquareIce.Probability.CanonicalArrivalPointMeasure
import SquareIce.Probability.CanonicalIndependentIncrement

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace SquareIce.FullPlaneWalk.ArrivalPointProcess

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FixedTimePoisson.IncrementDeconditioning

/-- The literal canonical increment has its stationary Poisson law at every ordered
pair of nonnegative endpoints.  The zero-start case uses exact goodness of the first
arrival, the positive-start case uses the proved residual renewal law, and equal
endpoints are included without a separate strictness hypothesis. -/
theorem hasLaw_canonical_count_sub (s t : ℝ≥0) (hst : s ≤ t) :
    HasLaw (fun g : RateTwoClockSpace => count canonicalGap t g - count canonicalGap s g)
      (poissonMeasure ((2 : ℝ≥0) * (t - s))) rateTwoGapLaw := by
  by_cases hs : s = 0
  · subst s
    exact hasLaw_rateTwo_count_sub_zero t
  · exact hasLaw_canonical_count_sub_of_actual_residual_law (pos_of_ne_zero hs) hst

/-- Every half-open interval count has the finite-rate extended-Poisson law,
including an empty interval and an interval beginning at zero. -/
theorem hasLaw_pointMeasure_Ioc {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun g => pointMeasure g (Set.Ioc s t))
      ((poissonMeasure ((2 : ℝ≥0) * (t - s))).map (fun n : ℕ => (n : ℝ≥0∞)))
      rateTwoGapLaw := by
  have hcount := hasLaw_canonical_count_sub s t hst
  have hc : MeasurePreserving (fun n : ℕ => (n : ℝ≥0∞))
      (poissonMeasure ((2 : ℝ≥0) * (t - s)))
      ((poissonMeasure ((2 : ℝ≥0) * (t - s))).map (fun n : ℕ => (n : ℝ≥0∞))) :=
    ⟨measurable_of_countable _, rfl⟩
  apply (hc.hasLaw.fun_comp hcount).congr
  filter_upwards [ae_goodRateTwoGaps] with g hg
  exact pointMeasure_Ioc g hg hst

/-- The consecutive half-open intervals of a monotone time sequence are pairwise
disjoint.  Repeated endpoints give empty intervals and cause no exception. -/
theorem pairwise_disjoint_Ioc_succ {t : ℕ → ℝ≥0} (ht : Monotone t) :
    Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (t i) (t (i + 1)))) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij))).symm
  exact Set.Ioc_disjoint_Ioc_of_le (ht (Nat.succ_le_of_lt hlt))

/-- **Disjoint-set independence mechanism.**  Assuming the actual independent-increment
property of the canonical count, all consecutive-interval point-measure counts form a
mutually independent family.  The family is infinite, while its sets are the explicit
pairwise-disjoint Borel intervals above. -/
theorem iIndepFun_pointMeasure_Ioc_succ
    (hincrements : HasIndepIncrements
      (fun t (g : RateTwoClockSpace) => count canonicalGap t g) rateTwoGapLaw)
    (t : ℕ → ℝ≥0) (ht : Monotone t) :
    iIndepFun (fun i g => pointMeasure g (Set.Ioc (t i) (t (i + 1)))) rateTwoGapLaw := by
  have hnat : iIndepFun
      (fun i (g : RateTwoClockSpace) =>
        count canonicalGap (t (i + 1)) g - count canonicalGap (t i) g) rateTwoGapLaw :=
    hincrements.nat ht
  have hcast := hnat.comp (fun _ (n : ℕ) => (n : ℝ≥0∞))
    (fun _ => measurable_of_countable _)
  apply hcast.congr
  intro i
  filter_upwards [ae_goodRateTwoGaps] with g hg
  exact (pointMeasure_Ioc g hg (ht (Nat.le_succ i))).symm

/-- The joint law of any finite initial family of disjoint consecutive-interval counts
is exactly the product of their cast Poisson laws. -/
theorem map_pointMeasure_Ioc_succ_fin
    (hincrements : HasIndepIncrements
      (fun t (g : RateTwoClockSpace) => count canonicalGap t g) rateTwoGapLaw)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (n : ℕ) :
    rateTwoGapLaw.map (fun g (i : Fin n) => pointMeasure g (Set.Ioc (t i) (t (i + 1)))) =
      Measure.pi (fun i : Fin n =>
        ((poissonMeasure ((2 : ℝ≥0) * (t (i.1 + 1) - t i))).map
          (fun k : ℕ => (k : ℝ≥0∞)))) := by
  have hi : iIndepFun
      (fun (i : Fin n) g => pointMeasure g (Set.Ioc (t i) (t (i + 1)))) rateTwoGapLaw :=
    (iIndepFun_pointMeasure_Ioc_succ hincrements t ht).precomp Fin.val_injective
  rw [hi.map_fun_eq_pi_map (fun i => (measurable_pointMeasure_apply measurableSet_Ioc).aemeasurable)]
  congr 1
  funext i
  exact (hasLaw_pointMeasure_Ioc (ht (Nat.le_succ i.1))).map_eq

/-- `HasLaw` form of the finite disjoint-family product formula, exposing both global
measurability and the exact product measure for downstream PPP assembly. -/
theorem hasLaw_pointMeasure_Ioc_succ_fin
    (hincrements : HasIndepIncrements
      (fun t (g : RateTwoClockSpace) => count canonicalGap t g) rateTwoGapLaw)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (n : ℕ) :
    HasLaw
      (fun g (i : Fin n) => pointMeasure g (Set.Ioc (t i) (t (i + 1))))
      (Measure.pi (fun i : Fin n =>
        ((poissonMeasure ((2 : ℝ≥0) * (t (i.1 + 1) - t i))).map
          (fun k : ℕ => (k : ℝ≥0∞))))) rateTwoGapLaw := by
  refine ⟨?_, map_pointMeasure_Ioc_succ_fin hincrements t ht n⟩
  exact (measurable_pi_lambda _ fun _ => measurable_pointMeasure_apply measurableSet_Ioc).aemeasurable


/-- Independence of two arbitrary ordered disjoint half-open intervals.  There may be a
nontrivial untouched gap `(s,u]` between them; neither interval needs to start at zero. -/
theorem indepFun_pointMeasure_Ioc_of_le
    (hincrements : HasIndepIncrements
      (fun t (g : RateTwoClockSpace) => count canonicalGap t g) rateTwoGapLaw)
    {r s u v : ℝ≥0} (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) :
    IndepFun (fun g => pointMeasure g (Set.Ioc r s))
      (fun g => pointMeasure g (Set.Ioc u v)) rateTwoGapLaw := by
  let τ : ℕ → ℝ≥0
    | 0 => r
    | 1 => s
    | 2 => u
    | _ => v
  have hτ : Monotone τ := by
    apply monotone_nat_of_le_succ
    intro n
    cases n with
    | zero => exact hrs
    | succ n =>
        cases n with
        | zero => exact hsu
        | succ n =>
            cases n with
            | zero => exact huv
            | succ n => exact le_rfl
  have hi := (iIndepFun_pointMeasure_Ioc_succ hincrements τ hτ).indepFun
    (i := 0) (j := 2) (by norm_num)
  simpa [τ] using hi

/-- The two-interval product law, allowing both a separating gap and empty endpoints. -/
theorem map_pointMeasure_Ioc_pair_of_le
    (hincrements : HasIndepIncrements
      (fun t (g : RateTwoClockSpace) => count canonicalGap t g) rateTwoGapLaw)
    {r s u v : ℝ≥0} (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) :
    rateTwoGapLaw.map (fun g =>
        (pointMeasure g (Set.Ioc r s), pointMeasure g (Set.Ioc u v))) =
      (((poissonMeasure ((2 : ℝ≥0) * (s - r))).map (fun n : ℕ => (n : ℝ≥0∞))).prod
        ((poissonMeasure ((2 : ℝ≥0) * (v - u))).map (fun n : ℕ => (n : ℝ≥0∞)))) := by
  rw [(indepFun_pointMeasure_Ioc_of_le hincrements hrs hsu huv).map_prod_eq_prod_map_map
    (measurable_pointMeasure_apply measurableSet_Ioc).aemeasurable
    (measurable_pointMeasure_apply measurableSet_Ioc).aemeasurable]
  rw [(hasLaw_pointMeasure_Ioc hrs).map_eq, (hasLaw_pointMeasure_Ioc huv).map_eq]

end SquareIce.FullPlaneWalk.ArrivalPointProcess
