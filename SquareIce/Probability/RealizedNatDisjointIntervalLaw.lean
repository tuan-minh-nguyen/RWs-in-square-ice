/-
Finite disjoint-interval product laws for the literal realized arrival count.

The canonical natural-number laws are transported across the single
all-times almost-everywhere equality with `realizedCount`.  On the quenched
product, independence is pulled back through the measured clock coordinate
and then transported across the same good-path equality.  The product law
instead pulls back directly through the already-proved quenched clock law.
No value is assigned to an exploding path and no fallback is changed.
-/
import SquareIce.Probability.CanonicalNatDisjointIntervalLaw
import SquareIce.Probability.AEIncrementClockBridge

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace SquareIce.FullPlaneWalk.ClockBridge

open InfiniteVolume
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.ArrivalPointProcess
open SquareIce.FullPlaneWalk.RealizedTrajectory.Canonical

/-- Any finite pairwise-disjoint family of half-open intervals has mutually
independent literal realized natural-number count increments.  Equal endpoints
and empty intervals are allowed; natural subtraction remains truncated. -/
theorem iIndepFun_realizedCount_sub_Ioc {n : ℕ} (a b : Fin n → ℝ≥0)
    (hab : ∀ i, a i ≤ b i)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    iIndepFun
      (fun i g => realizedCount g (b i) - realizedCount g (a i))
      rateTwoGapLaw := by
  apply (iIndepFun_canonical_count_sub_Ioc a b hab hd).congr
  intro i
  filter_upwards [ae_canonicalCount_eq_realizedCount] with g hg
  rw [hg (a i), hg (b i)]

/-- The joint law of a finite disjoint interval family for the literal
realized count is exactly the product of its natural-number Poisson laws. -/
theorem map_realizedCount_sub_Ioc {n : ℕ} (a b : Fin n → ℝ≥0)
    (hab : ∀ i, a i ≤ b i)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    rateTwoGapLaw.map (fun g i =>
      realizedCount g (b i) - realizedCount g (a i)) =
      Measure.pi (fun i => poissonMeasure ((2 : ℝ≥0) * (b i - a i))) := by
  have h := (hasLaw_canonical_count_sub_Ioc a b hab hd).congr (by
    filter_upwards [ae_canonicalCount_eq_realizedCount] with g hg
    funext i
    rw [hg (a i), hg (b i)])
  exact h.map_eq

/-- `HasLaw` packaging of the finite realized-count interval product law. -/
theorem hasLaw_realizedCount_sub_Ioc {n : ℕ} (a b : Fin n → ℝ≥0)
    (hab : ∀ i, a i ≤ b i)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    HasLaw
      (fun g i => realizedCount g (b i) - realizedCount g (a i))
      (Measure.pi (fun i => poissonMeasure ((2 : ℝ≥0) * (b i - a i))))
      rateTwoGapLaw := by
  apply (hasLaw_canonical_count_sub_Ioc a b hab hd).congr
  filter_upwards [ae_canonicalCount_eq_realizedCount] with g hg
  funext i
  rw [hg (a i), hg (b i)]

/-- On the independent quenched clock/skeleton product, the same finite family
of realized count increments is mutually independent.  The skeleton plays no
role in the statement. -/
theorem iIndepFun_quenchedRealizedCount_sub_Ioc
    (ω : Environment) (start : Lattice) {n : ℕ} (a b : Fin n → ℝ≥0)
    (hab : ∀ i, a i ≤ b i)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    iIndepFun
      (fun i (z : RateTwoClockSpace × (ℕ → Choice)) =>
        realizedCount z.1 (b i) - realizedCount z.1 (a i))
      (independentQuenchedLaw ω start) := by
  have hc : iIndepFun
      (fun i (z : RateTwoClockSpace × (ℕ → Choice)) =>
        count canonicalGap (b i) z.1 - count canonicalGap (a i) z.1)
      (independentQuenchedLaw ω start) :=
    iIndepFun_comp_measurePreserving
      (iIndepFun_canonical_count_sub_Ioc a b hab hd)
      (fun i => (RealizedTrajectory.Canonical.measurable_count (b i)).sub
        (RealizedTrajectory.Canonical.measurable_count (a i)))
      (measurePreserving_fst : MeasurePreserving Prod.fst
        (independentQuenchedLaw ω start) rateTwoGapLaw)
  apply hc.congr
  intro i
  have hgood : ∀ᵐ z ∂independentQuenchedLaw ω start, GoodRateTwoGaps z.1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_goodRateTwoGaps
  filter_upwards [hgood] with z hz
  rw [← canonicalCount_eq_realizedCount_of_good z.1 hz (a i),
    ← canonicalCount_eq_realizedCount_of_good z.1 hz (b i)]

/-- `HasLaw` packaging of the quenched finite realized-count interval law.
This is a direct product projection, not a positional or stopping-time
independence assumption. -/
theorem hasLaw_quenchedRealizedCount_sub_Ioc
    (ω : Environment) (start : Lattice) {n : ℕ} (a b : Fin n → ℝ≥0)
    (hab : ∀ i, a i ≤ b i)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    HasLaw
      (fun (z : RateTwoClockSpace × (ℕ → Choice)) i =>
        realizedCount z.1 (b i) - realizedCount z.1 (a i))
      (Measure.pi (fun i => poissonMeasure ((2 : ℝ≥0) * (b i - a i))))
      (independentQuenchedLaw ω start) := by
  simpa only [Function.comp_def] using
    (hasLaw_realizedCount_sub_Ioc a b hab hd).fun_comp
      (hasLaw_independentQuenched_clock ω start)

/-- The exact finite product law on the independent quenched product. -/
theorem map_quenchedRealizedCount_sub_Ioc
    (ω : Environment) (start : Lattice) {n : ℕ} (a b : Fin n → ℝ≥0)
    (hab : ∀ i, a i ≤ b i)
    (hd : Pairwise (Function.onFun Disjoint (fun i => Set.Ioc (a i) (b i)))) :
    (independentQuenchedLaw ω start).map
      (fun (z : RateTwoClockSpace × (ℕ → Choice)) i =>
        realizedCount z.1 (b i) - realizedCount z.1 (a i)) =
      Measure.pi (fun i => poissonMeasure ((2 : ℝ≥0) * (b i - a i))) := by
  exact (hasLaw_quenchedRealizedCount_sub_Ioc ω start a b hab hd).map_eq

end SquareIce.FullPlaneWalk.ClockBridge
