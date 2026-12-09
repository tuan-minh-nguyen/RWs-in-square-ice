import SquareIce.TorusLimit.DKKLME8ArrowLimit
import SquareIce.TorusLimit.DKKLMPlaneGaugeSymmetry

set_option autoImplicit false

/-!
# Arrow marginal of an E8 plane limit

The E8 plane states retain the unpinned spin gauge. We identify the arrow
marginal of every weak cluster of those states with the square-ice arrow
law, using the existing maximal-entropy uniqueness input.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

open InfiniteVolume EnvironmentCompact Entropy M7

/-- At square ice the arrows of the E8 plane law have the lifted uniform
sector law. -/
lemma map_fst_e8PlaneProbability_one (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] :
    Measure.map Prod.fst (e8PlaneProbability L 1 le_rfl : Measure PlaneSpinState) =
      (e8ArrowProbability L : Measure Environment) := by
  let a : State L → E8Environment L := fun s => s.1.1
  let f : E8Environment L → Environment := fun s => periodicLift s.1
  have hf : Measurable f := (measurable_periodicLift L).comp Measurable.of_discrete
  rw [e8PlaneProbability_toMeasure, e8PlanePMF,
    ← PMF.toMeasure_map planeOfState (e8PMF L 1 le_rfl) Measurable.of_discrete,
    Measure.map_map measurable_fst Measurable.of_discrete]
  change Measure.map (f ∘ a) (e8PMF L 1 le_rfl).toMeasure =
    (e8ArrowProbability L : Measure Environment)
  rw [← Measure.map_map hf (Measurable.of_discrete : Measurable a),
    PMF.toMeasure_map a _ Measurable.of_discrete, e8PMF_one_map_arrows]
  rfl

/-- Every subsequential limit of the original square-ice E8 plane laws has
the same arrow marginal as the unrestricted rectangular limit. -/
theorem map_fst_eq_of_e8Sequence_cluster (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    {P : ProbabilityMeasure PlaneSpinState} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hP : Tendsto (e8Sequence ∘ φ) atTop (𝓝 P)) :
    Measure.map Prod.fst (P : Measure PlaneSpinState) = (H.law : Measure Environment) := by
  have hproj := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (e8Sequence ∘ φ) P hP continuous_fst
  have heq (k : ℕ) : (e8Sequence k).map measurable_fst.aemeasurable = e8ArrowSequence k := by
    apply ProbabilityMeasure.toMeasure_injective
    exact map_fst_e8PlaneProbability_one (2 * (k + 1))
  have ht := hproj.congr (fun k => heq (φ k))
  have hlim := tendsto_nhds_unique ht ((tendsto_e8ArrowSequence H U).comp hφ.tendsto_atTop)
  exact congrArg ProbabilityMeasure.toMeasure hlim

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
