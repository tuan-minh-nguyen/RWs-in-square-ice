/-
Natural-number disjoint-interval product laws for the canonical arrival count.

The extended-valued point-measure laws in `CanonicalArbitraryIntervalLaw` are
transported through a measurable retract of `Nat.cast`.  The retract is used
only on the almost-surely good fibres, where the interval point mass is the
cast of the literal natural-number `Set.ncard` increment.  Thus exploding
fibres are not assigned a fictitious finite-count identity, while the actual
almost-everywhere law is genuinely joint and natural-number valued.

No stopping-time, spatial-future, skeleton-independence or continuous-path
statement is made here.
-/
import SquareIce.Probability.CanonicalArbitraryIntervalLaw

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace SquareIce.FullPlaneWalk.ArrivalPointProcess

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FixedTimePoisson.IncrementDeconditioning

/-- A measurable retract of the natural-number cast into `ℝ≥0∞`.  Its value
away from the range is irrelevant below; in particular no finiteness assertion
on bad paths is encoded in this total function. -/
private noncomputable def ennrealNatRetract : ℝ≥0∞ → ℕ :=
  Function.extend (fun n : ℕ => (n : ℝ≥0∞)) id (fun _ => 0)

private lemma measurable_ennrealNatRetract : Measurable ennrealNatRetract := by
  exact MeasurableEmbedding.natCast.measurable_extend measurable_id measurable_const

@[simp] private lemma ennrealNatRetract_natCast (n : ℕ) :
    ennrealNatRetract (n : ℝ≥0∞) = n := by
  exact (MeasurableEmbedding.natCast (α := ℝ≥0∞)).injective.extend_apply
    id (fun _ => 0) n

/-- On a good fibre, the extended interval mass retracts to exactly the
truncated natural-number count increment. -/
private lemma ennrealNatRetract_pointMeasure_Ioc
    (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ennrealNatRetract (pointMeasure g (Set.Ioc s t)) =
      count canonicalGap t g - count canonicalGap s g := by
  rw [pointMeasure_Ioc g hg hst, ennrealNatRetract_natCast]

/-- **Genuine natural-number joint independence.**  Any finite family of
pairwise-disjoint half-open intervals, in arbitrary order, has mutually
independent literal canonical count increments.  Equal endpoints are allowed. -/
theorem iIndepFun_canonical_count_sub_Ioc {n : ℕ} (a b : Fin n → ℝ≥0)
    (hab : ∀ i, a i ≤ b i)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    iIndepFun
      (fun i g => count canonicalGap (b i) g - count canonicalGap (a i) g)
      rateTwoGapLaw := by
  have hpoint : iIndepFun
      (fun i g => ennrealNatRetract (pointMeasure g (Set.Ioc (a i) (b i))))
      rateTwoGapLaw := by
    have h := (iIndepFun_pointMeasure_Ioc a b hd).comp
      (fun _ => ennrealNatRetract) (fun _ => measurable_ennrealNatRetract)
    simpa only [Function.comp_def] using h
  apply hpoint.congr
  intro i
  filter_upwards [ae_goodRateTwoGaps] with g hg
  exact ennrealNatRetract_pointMeasure_Ioc g hg (hab i)

/-- The joint law of an arbitrary finite disjoint interval family is the exact
product of its natural-number Poisson marginals. -/
theorem map_canonical_count_sub_Ioc {n : ℕ} (a b : Fin n → ℝ≥0)
    (hab : ∀ i, a i ≤ b i)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    rateTwoGapLaw.map (fun g i =>
      count canonicalGap (b i) g - count canonicalGap (a i) g) =
      Measure.pi (fun i => poissonMeasure ((2 : ℝ≥0) * (b i - a i))) := by
  calc
    _ = Measure.pi (fun i => rateTwoGapLaw.map (fun g =>
        count canonicalGap (b i) g - count canonicalGap (a i) g)) :=
      (iIndepFun_canonical_count_sub_Ioc a b hab hd).map_fun_eq_pi_map
        (fun i => ((measurable_canonicalCount _).sub
          (measurable_canonicalCount _)).aemeasurable)
    _ = _ := by
      congr 1
      funext i
      exact (hasLaw_canonical_count_sub (a i) (b i) (hab i)).map_eq

/-- `HasLaw` packaging of the finite natural-number interval product law. -/
theorem hasLaw_canonical_count_sub_Ioc {n : ℕ} (a b : Fin n → ℝ≥0)
    (hab : ∀ i, a i ≤ b i)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    HasLaw
      (fun g i => count canonicalGap (b i) g - count canonicalGap (a i) g)
      (Measure.pi (fun i => poissonMeasure ((2 : ℝ≥0) * (b i - a i))))
      rateTwoGapLaw := by
  refine ⟨?_, map_canonical_count_sub_Ioc a b hab hd⟩
  exact (measurable_pi_lambda _ fun _ =>
    (measurable_canonicalCount _).sub (measurable_canonicalCount _)).aemeasurable

/-- Two disjoint ordered intervals, with an optional separating gap, have
independent literal natural-number canonical increments. -/
theorem indepFun_canonical_count_sub_pair_of_le
    {r s u v : ℝ≥0} (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) :
    IndepFun
      (fun g => count canonicalGap s g - count canonicalGap r g)
      (fun g => count canonicalGap v g - count canonicalGap u g)
      rateTwoGapLaw := by
  have hpoint : IndepFun
      (fun g => ennrealNatRetract (pointMeasure g (Set.Ioc r s)))
      (fun g => ennrealNatRetract (pointMeasure g (Set.Ioc u v)))
      rateTwoGapLaw := by
    have h := (indepFun_pointMeasure_Ioc_of_le
      hasIndepIncrements_actual_rateTwo_canonicalCount hrs hsu huv).comp
      measurable_ennrealNatRetract measurable_ennrealNatRetract
    simpa only [Function.comp_def] using h
  apply hpoint.congr
  · filter_upwards [ae_goodRateTwoGaps] with g hg
    exact ennrealNatRetract_pointMeasure_Ioc g hg hrs
  · filter_upwards [ae_goodRateTwoGaps] with g hg
    exact ennrealNatRetract_pointMeasure_Ioc g hg huv

/-- Exact joint product law for two gapped, ordered, disjoint intervals. -/
theorem hasLaw_canonical_count_sub_pair_of_le
    {r s u v : ℝ≥0} (hrs : r ≤ s) (hsu : s ≤ u) (huv : u ≤ v) :
    HasLaw
      (fun g =>
        (count canonicalGap s g - count canonicalGap r g,
         count canonicalGap v g - count canonicalGap u g))
      ((poissonMeasure ((2 : ℝ≥0) * (s - r))).prod
        (poissonMeasure ((2 : ℝ≥0) * (v - u)))) rateTwoGapLaw := by
  exact (indepFun_canonical_count_sub_pair_of_le hrs hsu huv).hasLaw_prod
    (hasLaw_canonical_count_sub r s hrs) (hasLaw_canonical_count_sub u v huv)

/-- **Two equal-lag disjoint intervals.**  The canonical lag-`δ` counts on
`(r,r+δ]` and `(u,u+δ]` have the product of two copies of their common Poisson
law.  The hypothesis permits touching intervals and `δ = 0`; in the latter
case both natural subtractions and both rates are zero. -/
theorem hasLaw_canonical_fixedLag_pair {r u δ : ℝ≥0} (hru : r + δ ≤ u) :
    HasLaw
      (fun g =>
        (count canonicalGap (r + δ) g - count canonicalGap r g,
         count canonicalGap (u + δ) g - count canonicalGap u g))
      ((poissonMeasure ((2 : ℝ≥0) * δ)).prod
        (poissonMeasure ((2 : ℝ≥0) * δ))) rateTwoGapLaw := by
  have h := hasLaw_canonical_count_sub_pair_of_le
    (r := r) (s := r + δ) (u := u) (v := u + δ)
    (le_add_of_nonneg_right (by exact zero_le)) hru
    (le_add_of_nonneg_right (by exact zero_le))
  simpa only [add_tsub_cancel_left] using h


end SquareIce.FullPlaneWalk.ArrivalPointProcess
