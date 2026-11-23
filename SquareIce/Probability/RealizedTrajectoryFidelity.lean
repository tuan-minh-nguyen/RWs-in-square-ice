/-
Fixed-time fidelity between a realized counting trajectory and the root's
square-ice clock/skeleton laws.

A clock sample space `Ξ`, a probability measure `μ`, and a counting function
`N : Ξ → ℝ → ℕ` are kept explicit.  The main quenched comparison
assumes only the fixed-time `HasLaw` statement at the time being compared.
It does not assert independent increments, a Poisson process, a path law, or
`qip`.  The annealed construction averages the original outgoing square-ice
skeleton conditionally on its environment; it is not an augmented-corrector
model.
-/
import SquareIce.Probability.FullPlaneContinuousMoments

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk.RealizedTrajectory

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Quenched source measure: the realized clock is the first coordinate and
exactly the root's original outgoing square-ice skeleton is the second. -/
noncomputable def quenchedPathMeasure (μ : Measure Ξ) (ω : Environment)
    (start : Lattice) : Measure (Ξ × (ℕ → Choice)) :=
  μ.prod (skeletonLaw ω start)

/-- The point of the actual subordinated displacement at real time `t`.
Only nonnegative times are compared with `timeDisplacementLaw` below. -/
def displacementAt (N : Ξ → ℝ → ℕ) (start : Lattice) (t : ℝ)
    (q : Ξ × (ℕ → Choice)) : Lattice :=
  displacement start q.2 (N q.1 t)

/-- Fixed-time point law induced by the realized quenched source measure. -/
noncomputable def quenchedDisplacementLaw (μ : Measure Ξ) (N : Ξ → ℝ → ℕ)
    (ω : Environment) (start : Lattice) (t : ℝ) : Measure Lattice :=
  (quenchedPathMeasure μ ω start).map (displacementAt N start t)

lemma measurable_displacementAt (N : Ξ → ℝ → ℕ) (start : Lattice)
    (t : ℝ) (hN : Measurable fun ξ => N ξ t) :
    Measurable (displacementAt N start t) := by
  exact (measurable_subordinatedDisplacement start).comp
    ((hN.comp measurable_fst).prodMk measurable_snd)

/-- The fixed-time count marginal agrees with the root rate-two Poisson
weights.  This is only a marginal formula, not a trajectory theorem. -/
theorem quenchedCount_real_singleton (μ : Measure Ξ) (N : Ξ → ℝ → ℕ)
    (t : ℝ) (ht : 0 ≤ t)
    (hNlaw : HasLaw (fun ξ => N ξ t) (Po(clockRate t ht)) μ) (k : ℕ) :
    (μ.map fun ξ => N ξ t).real {k} = rateTwoPoissonWeight t k := by
  rw [hNlaw.map_eq, poisson_clockRate_real_singleton]

/-- Exact fixed-time comparison with the root's original occupied-square-ice
point law.  The product order is the same count-then-skeleton order as
`jointClockSkeletonLaw`; independence at this fixed time is therefore supplied
by the concrete product, not inferred from marginal laws. -/
theorem quenchedDisplacementLaw_eq_timeDisplacementLaw (μ : Measure Ξ)
    (N : Ξ → ℝ → ℕ) (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (hN : Measurable fun ξ => N ξ t)
    (hNlaw : HasLaw (fun ξ => N ξ t) (Po(clockRate t ht)) μ) :
    quenchedDisplacementLaw μ N ω start t = timeDisplacementLaw ω start t ht := by
  let _ : IsProbabilityMeasure μ := hNlaw.isProbabilityMeasure
  let ev : ℕ × (ℕ → Choice) → Lattice := fun q => displacement start q.2 q.1
  let pm : Ξ × (ℕ → Choice) → ℕ × (ℕ → Choice) :=
    Prod.map (fun ξ => N ξ t) id
  have hmev : Measurable ev := measurable_subordinatedDisplacement start
  have hmpm : Measurable pm := hN.prodMap measurable_id
  have hfun : displacementAt N start t = ev ∘ pm := rfl
  have hprod : (μ.map (fun ξ => N ξ t)).prod (skeletonLaw ω start) =
      (μ.prod (skeletonLaw ω start)).map pm := by
    simpa only [pm, Measure.map_id] using
      Measure.map_prod_map μ (skeletonLaw ω start) hN measurable_id
  unfold quenchedDisplacementLaw quenchedPathMeasure
  rw [hfun]
  calc
    ((μ.prod (skeletonLaw ω start)).map (ev ∘ pm)) =
        (((μ.prod (skeletonLaw ω start)).map pm).map ev) := by
      rw [Measure.map_map hmev hmpm]
    _ = ((μ.map (fun ξ => N ξ t)).prod (skeletonLaw ω start)).map ev := by
      rw [hprod]
    _ = ((Po(clockRate t ht)).prod (skeletonLaw ω start)).map ev := by
      rw [hNlaw.map_eq]
    _ = timeDisplacementLaw ω start t ht := rfl

/-- Fixed-time second-moment fidelity, with the root's `timeCut` eliminated by
nonnegativity of `t`. -/
theorem integral_sqNorm_quenchedDisplacementLaw (μ : Measure Ξ)
    (N : Ξ → ℝ → ℕ) (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) (hN : Measurable fun ξ => N ξ t)
    (hNlaw : HasLaw (fun ξ => N ξ t) (Po(clockRate t ht)) μ) :
    (∫ z, sqNorm z ∂quenchedDisplacementLaw μ N ω start t) =
      fullPlaneQuenchedSecondMoment ω start t := by
  rw [quenchedDisplacementLaw_eq_timeDisplacementLaw μ N ω start t ht hN hNlaw]
  simp only [fullPlaneQuenchedSecondMoment, TorusWalk.timeCut_of_nonneg ht]

/-- The squared count of a realized clock at a fixed time. -/
def clockSq (N : Ξ → ℝ → ℕ) (t : ℝ) (ξ : Ξ) : ℝ := (N ξ t : ℝ) ^ 2

lemma measurable_clockSq (N : Ξ → ℝ → ℕ) (t : ℝ)
    (hN : Measurable fun ξ => N ξ t) : Measurable (clockSq N t) := by
  exact (measurable_of_countable fun n : ℕ => (n : ℝ) ^ 2).comp hN

/-- A fixed-time rate-two Poisson law supplies the second-moment integrability
needed by both quenched and annealed Fubini arguments. -/
lemma integrable_clockSq (μ : Measure Ξ) (N : Ξ → ℝ → ℕ)
    (t : ℝ) (ht : 0 ≤ t)
    (hNlaw : HasLaw (fun ξ => N ξ t) (Po(clockRate t ht)) μ) :
    Integrable (clockSq N t) μ := by
  have hs : AEStronglyMeasurable (fun n : ℕ => (n : ℝ) ^ 2)
      (μ.map fun ξ => N ξ t) := by
    rw [hNlaw.map_eq]
    exact (measurable_of_countable _).aestronglyMeasurable
  apply (integrable_map_measure hs hNlaw.aemeasurable).1
  rw [hNlaw.map_eq]
  exact integrable_nat_sq_clock t ht

/-- Integrability on the quenched clock/skeleton product follows from the
nearest-neighbour estimate, without any assumption on skeleton moments. -/
lemma integrable_sqNorm_quenchedPath (μ : Measure Ξ) (N : Ξ → ℝ → ℕ)
    (ω : Environment) (start : Lattice) (t : ℝ)
    (hN : Measurable fun ξ => N ξ t) (hNsq : Integrable (clockSq N t) μ) :
    Integrable (fun q => sqNorm (displacementAt N start t q))
      (quenchedPathMeasure μ ω start) := by
  have hdom : Integrable (fun q : Ξ × (ℕ → Choice) => clockSq N t q.1)
      (quenchedPathMeasure μ ω start) := hNsq.comp_fst (skeletonLaw ω start)
  apply hdom.mono'
    (((measurable_of_countable sqNorm).comp
      (measurable_displacementAt N start t hN)).aestronglyMeasurable)
  filter_upwards with q
  change ‖sqNorm (displacementAt N start t q)‖ ≤ (N q.1 t : ℝ) ^ 2
  rw [Real.norm_of_nonneg (sqNorm_nonneg _)]
  exact sqNorm_path_le (isUnitStepPath_displacement start q.2) (N q.1 t)

/-- Expectation on the concrete quenched source product, before mapping to the
point law, is exactly the root's continuous-time quenched second moment. -/
theorem integral_sqNorm_quenchedPath (μ : Measure Ξ) (N : Ξ → ℝ → ℕ)
    (ω : Environment) (start : Lattice) (t : ℝ) (ht : 0 ≤ t)
    (hN : Measurable fun ξ => N ξ t)
    (hNlaw : HasLaw (fun ξ => N ξ t) (Po(clockRate t ht)) μ) :
    (∫ q, sqNorm (displacementAt N start t q) ∂quenchedPathMeasure μ ω start) =
      fullPlaneQuenchedSecondMoment ω start t := by
  rw [← integral_sqNorm_quenchedDisplacementLaw μ N ω start t ht hN hNlaw]
  unfold quenchedDisplacementLaw
  rw [integral_map (measurable_displacementAt N start t hN).aemeasurable
    (measurable_of_countable sqNorm).aestronglyMeasurable]

/-! ## Conditional annealing of the same original skeleton -/

/-- On an environment/clock pair, the skeleton depends on the environment and
is independent of the clock conditionally on that environment. -/
noncomputable def environmentClockSkeletonKernel (start : Lattice) :
    Kernel (Environment × Ξ) (ℕ → Choice) where
  toFun z := skeletonLaw z.1 start
  measurable' := (measurable_skeletonLaw start).comp measurable_fst

@[simp] lemma environmentClockSkeletonKernel_apply (start : Lattice)
    (z : Environment × Ξ) :
    environmentClockSkeletonKernel (Ξ := Ξ) start z = skeletonLaw z.1 start := rfl

instance (start : Lattice) :
    IsMarkovKernel (environmentClockSkeletonKernel (Ξ := Ξ) start) where
  isProbabilityMeasure z := skeletonLaw_isProbability z.1 start

/-- Annealed source law in the exact sample order
`(environment × clock) × skeleton`.  The environment marginal is `D.π`, and
`environmentClockSkeletonKernel` preserves conditional skeleton sampling. -/
noncomputable def annealedPathMeasure (μ : Measure Ξ) (D : StationaryModel)
    (start : Lattice) : Measure ((Environment × Ξ) × (ℕ → Choice)) :=
  (D.π.prod μ) ⊗ₘ environmentClockSkeletonKernel (Ξ := Ξ) start

/-- Displacement at time `t` on the annealed source space. -/
def annealedDisplacementAt (N : Ξ → ℝ → ℕ) (start : Lattice) (t : ℝ)
    (q : (Environment × Ξ) × (ℕ → Choice)) : Lattice :=
  displacement start q.2 (N q.1.2 t)

/-- Fixed-time point law on the explicitly annealed source space. -/
noncomputable def annealedDisplacementLaw (μ : Measure Ξ) (N : Ξ → ℝ → ℕ)
    (D : StationaryModel) (start : Lattice) (t : ℝ) : Measure Lattice :=
  (annealedPathMeasure μ D start).map (annealedDisplacementAt N start t)

lemma measurable_annealedDisplacementAt (N : Ξ → ℝ → ℕ) (start : Lattice)
    (t : ℝ) (hN : Measurable fun ξ => N ξ t) :
    Measurable (annealedDisplacementAt N start t) := by
  exact (measurable_subordinatedDisplacement start).comp
    ((hN.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)

/-- The `N_t²` dominant is integrable after conditional annealing. -/
lemma integrable_clockSq_annealedPath (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (N : Ξ → ℝ → ℕ) (D : StationaryModel) (start : Lattice) (t : ℝ)
    (hN : Measurable fun ξ => N ξ t) (hNsq : Integrable (clockSq N t) μ) :
    Integrable (fun q : (Environment × Ξ) × (ℕ → Choice) => clockSq N t q.1.2)
      (annealedPathMeasure μ D start) := by
  have hm : Measurable (fun q : (Environment × Ξ) × (ℕ → Choice) => clockSq N t q.1.2) :=
    (measurable_clockSq N t hN).comp (measurable_snd.comp measurable_fst)
  apply (Measure.integrable_compProd_iff hm.aestronglyMeasurable).2
  constructor
  · filter_upwards with z
    exact integrable_const _
  · simpa [clockSq, Real.norm_of_nonneg (sq_nonneg _)] using hNsq.comp_snd D.π

/-- Square-ice nearest-neighbour domination makes the annealed second moment
integrable, with no mass-uniform or nonreversible estimate. -/
lemma integrable_sqNorm_annealedPath (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (N : Ξ → ℝ → ℕ) (D : StationaryModel) (start : Lattice) (t : ℝ)
    (hN : Measurable fun ξ => N ξ t) (hNsq : Integrable (clockSq N t) μ) :
    Integrable (fun q => sqNorm (annealedDisplacementAt N start t q))
      (annealedPathMeasure μ D start) := by
  have hdom := integrable_clockSq_annealedPath μ N D start t hN hNsq
  apply hdom.mono'
    (((measurable_of_countable sqNorm).comp
      (measurable_annealedDisplacementAt N start t hN)).aestronglyMeasurable)
  filter_upwards with q
  change ‖sqNorm (displacement start q.2 (N q.1.2 t))‖ ≤ (N q.1.2 t : ℝ) ^ 2
  rw [Real.norm_of_nonneg (sqNorm_nonneg _)]
  exact sqNorm_path_le (isUnitStepPath_displacement start q.2) (N q.1.2 t)

/-- The annealed fixed-time second moment of the actual source trajectory is
exactly the root's annealed moment.  The proof first integrates the conditional
skeleton, then the independent clock, and finally `D.π`; it does not replace
quenched means by unconditional ones. -/
theorem integral_sqNorm_annealedDisplacementLaw (μ : Measure Ξ) (N : Ξ → ℝ → ℕ)
    (D : StationaryModel) (start : Lattice) (t : ℝ) (ht : 0 ≤ t)
    (hN : Measurable fun ξ => N ξ t)
    (hNlaw : HasLaw (fun ξ => N ξ t) (Po(clockRate t ht)) μ) :
    (∫ z, sqNorm z ∂annealedDisplacementLaw μ N D start t) =
      fullPlaneAnnealedSecondMoment D start t := by
  let _ : IsProbabilityMeasure μ := hNlaw.isProbabilityMeasure
  have hNsq : Integrable (clockSq N t) μ := integrable_clockSq μ N t ht hNlaw
  have hInt : Integrable (fun q => sqNorm (annealedDisplacementAt N start t q))
      (annealedPathMeasure μ D start) :=
    integrable_sqNorm_annealedPath μ N D start t hN hNsq
  have hout : Integrable (fun z : Environment × Ξ =>
      ∫ C, sqNorm (annealedDisplacementAt N start t (z, C))
        ∂environmentClockSkeletonKernel (Ξ := Ξ) start z) (D.π.prod μ) := by
    exact hInt.integral_compProd
  unfold annealedDisplacementLaw
  rw [integral_map (measurable_annealedDisplacementAt N start t hN).aemeasurable
    (measurable_of_countable sqNorm).aestronglyMeasurable]
  change (∫ q, sqNorm (annealedDisplacementAt N start t q)
    ∂annealedPathMeasure μ D start) = _
  unfold annealedPathMeasure
  rw [Measure.integral_compProd hInt, integral_prod _ hout]
  change (∫ ω, ∫ ξ, ∫ C, sqNorm (displacement start C (N ξ t))
    ∂skeletonLaw ω start ∂μ ∂D.π) = _
  calc
    (∫ ω, ∫ ξ, ∫ C, sqNorm (displacement start C (N ξ t))
        ∂skeletonLaw ω start ∂μ ∂D.π) =
        ∫ ω, fullPlaneQuenchedSecondMoment ω start t ∂D.π := by
      apply integral_congr_ae
      filter_upwards with ω
      change (∫ ξ, ∫ C, sqNorm (displacementAt N start t (ξ, C))
        ∂skeletonLaw ω start ∂μ) = _
      rw [← integral_prod _ (integrable_sqNorm_quenchedPath μ N ω start t hN hNsq)]
      exact integral_sqNorm_quenchedPath μ N ω start t ht hN hNlaw
    _ = fullPlaneAnnealedSecondMoment D start t := rfl

end
end SquareIce.FullPlaneWalk.RealizedTrajectory
