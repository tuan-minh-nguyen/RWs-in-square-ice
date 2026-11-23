/-
Continuous-time delayed second moments of the actual full-plane walk.

The scalar path algebra and the identical independent Poisson-product formula
are imported from `TorusTauberian`; the environment and path laws in every new
moment definition are the full-plane laws.  In particular, no finite-torus
environment, surrogate displacement, quenched stationarity, or Gibbs law is
used.  The new Fubini steps use `skeletonKernel` and explicit Poisson-second-
moment dominants.
-/
import SquareIce.Probability.FullPlaneDelayedMoments
import SquareIce.Probability.FullPlaneFiniteJoint
import SquareIce.Probability.TorusTauberian
import SquareIce.Probability.TorusRenewal

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

set_option maxHeartbeats 800000

/-- Skeleton second moment of the genuine full-plane displacement. -/
noncomputable def fullPlaneSkeletonSecondMoment
    (ω : Environment) (start : Lattice) (k : ℕ) : ℝ :=
  ∫ C, sqNorm (displacement start C k) ∂skeletonLaw ω start

lemma fullPlaneSkeletonSecondMoment_nonneg
    (ω : Environment) (start : Lattice) (k : ℕ) :
    0 ≤ fullPlaneSkeletonSecondMoment ω start k := by
  exact integral_nonneg fun _ ↦ sqNorm_nonneg _

lemma measurable_fullPlaneSkeletonSecondMoment (start : Lattice) (k : ℕ) :
    Measurable (fun ω : Environment => fullPlaneSkeletonSecondMoment ω start k) := by
  have hf : StronglyMeasurable (fun C : ℕ → Choice =>
      sqNorm (displacement start C k)) :=
    ((measurable_of_countable sqNorm).comp (measurable_displacement start k)).stronglyMeasurable
  exact (hf.integral_kernel (κ := skeletonKernel start)).measurable

lemma integrable_fullPlaneSkeleton_sq (ω : Environment) (start : Lattice) (k : ℕ) :
    Integrable (fun C : ℕ → Choice => sqNorm (displacement start C k))
      (skeletonLaw ω start) := by
  apply Integrable.of_bound
    (((measurable_of_countable sqNorm).comp
      (measurable_displacement start k)).aestronglyMeasurable) ((k : ℝ) ^ 2)
  filter_upwards with C
  change ‖sqNorm (displacement start C k)‖ ≤ (k : ℝ) ^ 2
  rw [Real.norm_of_nonneg (sqNorm_nonneg _)]
  exact sqNorm_path_le (isUnitStepPath_displacement start C) k

lemma fullPlaneSkeletonSecondMoment_le (ω : Environment) (start : Lattice) (k : ℕ) :
    fullPlaneSkeletonSecondMoment ω start k ≤ (k : ℝ) ^ 2 := by
  calc
    fullPlaneSkeletonSecondMoment ω start k ≤
        ∫ _C : ℕ → Choice, (k : ℝ) ^ 2 ∂skeletonLaw ω start := by
      exact integral_mono (integrable_fullPlaneSkeleton_sq ω start k)
        (integrable_const _) (fun C => sqNorm_path_le (isUnitStepPath_displacement start C) k)
    _ = (k : ℝ) ^ 2 := by simp

lemma integrable_fullPlaneSkeletonSecondMoment
    (D : StationaryModel) (start : Lattice) (k : ℕ) :
    Integrable (fun ω => fullPlaneSkeletonSecondMoment ω start k) D.π := by
  apply Integrable.of_bound
    (measurable_fullPlaneSkeletonSecondMoment start k).aestronglyMeasurable ((k : ℝ) ^ 2)
  filter_upwards with ω
  rw [Real.norm_of_nonneg (fullPlaneSkeletonSecondMoment_nonneg ω start k)]
  exact fullPlaneSkeletonSecondMoment_le ω start k

/-- The continuous-time quenched second moment, extended by zero-time cutoff. -/
noncomputable def fullPlaneQuenchedSecondMoment
    (ω : Environment) (start : Lattice) (t : ℝ) : ℝ :=
  ∫ z, sqNorm z ∂timeDisplacementLaw ω start
    (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)

lemma fullPlaneQuenchedSecondMoment_eq_tsum
    (ω : Environment) (start : Lattice) (t : ℝ) :
    fullPlaneQuenchedSecondMoment ω start t = ∑' k : ℕ,
      rateTwoPoissonWeight (TorusWalk.timeCut t) k *
        fullPlaneSkeletonSecondMoment ω start k := by
  exact integral_sqNorm_timeDisplacementLaw ω start
    (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)

lemma fullPlaneQuenchedSecondMoment_nonneg
    (ω : Environment) (start : Lattice) (t : ℝ) :
    0 ≤ fullPlaneQuenchedSecondMoment ω start t := by
  exact integral_nonneg fun _ ↦ sqNorm_nonneg _

lemma fullPlaneQuenchedSecondMoment_le
    (ω : Environment) (start : Lattice) (t : ℝ) :
    fullPlaneQuenchedSecondMoment ω start t ≤
      (2 * TorusWalk.timeCut t) ^ 2 + 2 * TorusWalk.timeCut t := by
  exact quenched_sqNorm_le ω start _ (TorusWalk.timeCut_nonneg t)

lemma measurable_fullPlaneQuenchedSecondMoment (start : Lattice) (t : ℝ) :
    Measurable (fun ω : Environment => fullPlaneQuenchedSecondMoment ω start t) := by
  simp_rw [fullPlaneQuenchedSecondMoment_eq_tsum]
  exact Measurable.tsum fun k => measurable_const.mul
    (measurable_fullPlaneSkeletonSecondMoment start k)

lemma integrable_fullPlaneQuenchedSecondMoment
    (D : StationaryModel) (start : Lattice) (t : ℝ) :
    Integrable (fun ω => fullPlaneQuenchedSecondMoment ω start t) D.π := by
  let B : ℝ := (2 * TorusWalk.timeCut t) ^ 2 + 2 * TorusWalk.timeCut t
  apply Integrable.of_bound
    (measurable_fullPlaneQuenchedSecondMoment start t).aestronglyMeasurable B
  filter_upwards with ω
  rw [Real.norm_of_nonneg (fullPlaneQuenchedSecondMoment_nonneg ω start t)]
  exact fullPlaneQuenchedSecondMoment_le ω start t

/-- Actual annealed full-plane continuous-time squared Euclidean displacement. -/
noncomputable def fullPlaneAnnealedSecondMoment
    (D : StationaryModel) (start : Lattice) (t : ℝ) : ℝ :=
  ∫ ω, fullPlaneQuenchedSecondMoment ω start t ∂D.π

lemma fullPlaneAnnealedSecondMoment_nonneg
    (D : StationaryModel) (start : Lattice) (t : ℝ) :
    0 ≤ fullPlaneAnnealedSecondMoment D start t := by
  exact integral_nonneg fun ω => fullPlaneQuenchedSecondMoment_nonneg ω start t

lemma fullPlaneAnnealedSecondMoment_le
    (D : StationaryModel) (start : Lattice) (t : ℝ) :
    fullPlaneAnnealedSecondMoment D start t ≤
      (2 * TorusWalk.timeCut t) ^ 2 + 2 * TorusWalk.timeCut t := by
  let B : ℝ := (2 * TorusWalk.timeCut t) ^ 2 + 2 * TorusWalk.timeCut t
  calc
    fullPlaneAnnealedSecondMoment D start t ≤ ∫ _ω : Environment, B ∂D.π := by
      exact integral_mono (integrable_fullPlaneQuenchedSecondMoment D start t)
        (integrable_const _) (fun ω => fullPlaneQuenchedSecondMoment_le ω start t)
    _ = B := by simp

/-- Delayed skeleton second moment under one fixed environment, definitionally
the inner integral in `fullPlaneAnnealedDelayedSkeletonSecondMoment`. -/
noncomputable def fullPlaneQuenchedDelayedSkeletonSecondMoment
    (ω : Environment) (start : Lattice) (a b : ℕ) : ℝ :=
  ∫ C, sqNorm (displacement start C (a + b) - displacement start C a)
    ∂skeletonLaw ω start

lemma fullPlaneQuenchedDelayedSkeletonSecondMoment_nonneg
    (ω : Environment) (start : Lattice) (a b : ℕ) :
    0 ≤ fullPlaneQuenchedDelayedSkeletonSecondMoment ω start a b := by
  exact integral_nonneg fun _ ↦ sqNorm_nonneg _

lemma integrable_fullPlaneDelayedSkeleton_sq
    (ω : Environment) (start : Lattice) (a b : ℕ) :
    Integrable (fun C : ℕ → Choice =>
      sqNorm (displacement start C (a + b) - displacement start C a))
      (skeletonLaw ω start) := by
  apply Integrable.of_bound (((measurable_of_countable sqNorm).comp
    (measurable_delayedDisplacement_fullPlane start a b)).aestronglyMeasurable) ((b : ℝ) ^ 2)
  filter_upwards with C
  change ‖sqNorm (displacement start C (a + b) - displacement start C a)‖ ≤ (b : ℝ) ^ 2
  rw [Real.norm_of_nonneg (sqNorm_nonneg _)]
  exact sqNorm_delayedFullPlane_le start C a b

lemma fullPlaneQuenchedDelayedSkeletonSecondMoment_le
    (ω : Environment) (start : Lattice) (a b : ℕ) :
    fullPlaneQuenchedDelayedSkeletonSecondMoment ω start a b ≤ (b : ℝ) ^ 2 := by
  calc
    fullPlaneQuenchedDelayedSkeletonSecondMoment ω start a b ≤
        ∫ _C : ℕ → Choice, (b : ℝ) ^ 2 ∂skeletonLaw ω start :=
      integral_mono (integrable_fullPlaneDelayedSkeleton_sq ω start a b)
        (integrable_const _) (fun C => sqNorm_delayedFullPlane_le start C a b)
    _ = (b : ℝ) ^ 2 := by simp

lemma measurable_fullPlaneQuenchedDelayedSkeletonSecondMoment
    (start : Lattice) (a b : ℕ) :
    Measurable (fun ω : Environment =>
      fullPlaneQuenchedDelayedSkeletonSecondMoment ω start a b) := by
  have hf : StronglyMeasurable (fun C : ℕ → Choice =>
      sqNorm (displacement start C (a + b) - displacement start C a)) :=
    ((measurable_of_countable sqNorm).comp
      (measurable_delayedDisplacement_fullPlane start a b)).stronglyMeasurable
  exact (hf.integral_kernel (κ := skeletonKernel start)).measurable

lemma integrable_fullPlaneQuenchedDelayedSkeletonSecondMoment
    (D : StationaryModel) (start : Lattice) (a b : ℕ) :
    Integrable (fun ω => fullPlaneQuenchedDelayedSkeletonSecondMoment ω start a b) D.π := by
  apply Integrable.of_bound
    (measurable_fullPlaneQuenchedDelayedSkeletonSecondMoment start a b).aestronglyMeasurable
    ((b : ℝ) ^ 2)
  filter_upwards with ω
  rw [Real.norm_of_nonneg
    (fullPlaneQuenchedDelayedSkeletonSecondMoment_nonneg ω start a b)]
  exact fullPlaneQuenchedDelayedSkeletonSecondMoment_le ω start a b

lemma fullPlaneAnnealedDelayedSkeletonSecondMoment_eq_integral
    (D : StationaryModel) (start : Lattice) (a b : ℕ) :
    fullPlaneAnnealedDelayedSkeletonSecondMoment D start a b =
      ∫ ω, fullPlaneQuenchedDelayedSkeletonSecondMoment ω start a b ∂D.π := rfl

lemma fullPlaneAnnealedDelayedSkeletonSecondMoment_nonneg
    (D : StationaryModel) (start : Lattice) (a b : ℕ) :
    0 ≤ fullPlaneAnnealedDelayedSkeletonSecondMoment D start a b := by
  exact integral_nonneg fun ω =>
    fullPlaneQuenchedDelayedSkeletonSecondMoment_nonneg ω start a b

lemma fullPlaneAnnealedDelayedSkeletonSecondMoment_le
    (D : StationaryModel) (start : Lattice) (a b : ℕ) :
    fullPlaneAnnealedDelayedSkeletonSecondMoment D start a b ≤ (b : ℝ) ^ 2 := by
  rw [fullPlaneAnnealedDelayedSkeletonSecondMoment_eq_integral]
  calc
    (∫ ω, fullPlaneQuenchedDelayedSkeletonSecondMoment ω start a b ∂D.π) ≤
        ∫ _ω : Environment, (b : ℝ) ^ 2 ∂D.π :=
      integral_mono (integrable_fullPlaneQuenchedDelayedSkeletonSecondMoment D start a b)
        (integrable_const _) (fun ω =>
          fullPlaneQuenchedDelayedSkeletonSecondMoment_le ω start a b)
    _ = (b : ℝ) ^ 2 := by simp

/-- The one-clock mixture of initial delayed skeleton moments is the actual
continuous-time annealed moment.  The swap is justified by the `k²` dominant. -/
lemma integral_initialDelayedSecondMoment_clock
    (D : StationaryModel) (start : Lattice) (t : ℝ) :
    (∫ k, fullPlaneAnnealedDelayedSkeletonSecondMoment D start 0 k
      ∂Po(clockRate (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t))) =
      fullPlaneAnnealedSecondMoment D start t := by
  have hzero (ω : Environment) (k : ℕ) :
      fullPlaneQuenchedDelayedSkeletonSecondMoment ω start 0 k =
        fullPlaneSkeletonSecondMoment ω start k := by
    simp [fullPlaneQuenchedDelayedSkeletonSecondMoment,
      fullPlaneSkeletonSecondMoment, displacement_zero]
  have hint : Integrable (fun k => fullPlaneAnnealedDelayedSkeletonSecondMoment D start 0 k)
      (Po(clockRate (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t))) := by
    apply (integrable_nat_sq_clock (TorusWalk.timeCut t)
      (TorusWalk.timeCut_nonneg t)).mono' (measurable_of_countable _).aestronglyMeasurable
    filter_upwards with k
    rw [Real.norm_of_nonneg (fullPlaneAnnealedDelayedSkeletonSecondMoment_nonneg D start 0 k)]
    exact fullPlaneAnnealedDelayedSkeletonSecondMoment_le D start 0 k
  rw [ProbabilityTheory.integral_poissonMeasure' hint]
  simp_rw [smul_eq_mul]
  change (∑' k : ℕ, rateTwoPoissonWeight (TorusWalk.timeCut t) k *
    fullPlaneAnnealedDelayedSkeletonSecondMoment D start 0 k) = _
  have hFi (k : ℕ) : Integrable (fun ω => rateTwoPoissonWeight (TorusWalk.timeCut t) k *
      fullPlaneSkeletonSecondMoment ω start k) D.π :=
    (integrable_fullPlaneSkeletonSecondMoment D start k).const_mul _
  have hint_norm_bound (k : ℕ) :
      (∫ ω, ‖rateTwoPoissonWeight (TorusWalk.timeCut t) k *
        fullPlaneSkeletonSecondMoment ω start k‖ ∂D.π) ≤
        rateTwoPoissonWeight (TorusWalk.timeCut t) k * (k : ℝ) ^ 2 := by
    calc
      _ ≤ ∫ _ω : Environment, rateTwoPoissonWeight (TorusWalk.timeCut t) k *
          (k : ℝ) ^ 2 ∂D.π := by
        apply integral_mono (hFi k).norm (integrable_const _)
        intro ω
        dsimp only
        rw [norm_mul, Real.norm_of_nonneg
          (rateTwoPoissonWeight_nonneg (TorusWalk.timeCut_nonneg t) k),
          Real.norm_of_nonneg (fullPlaneSkeletonSecondMoment_nonneg ω start k)]
        exact mul_le_mul_of_nonneg_left (fullPlaneSkeletonSecondMoment_le ω start k)
          (rateTwoPoissonWeight_nonneg (TorusWalk.timeCut_nonneg t) k)
      _ = _ := by simp
  have hnorms : Summable (fun k : ℕ =>
      ∫ ω, ‖rateTwoPoissonWeight (TorusWalk.timeCut t) k *
        fullPlaneSkeletonSecondMoment ω start k‖ ∂D.π) := by
    apply Summable.of_nonneg_of_le
      (fun k => integral_nonneg fun ω => norm_nonneg _) hint_norm_bound
    exact (summable_nat_sq_mul_rateTwoPoissonWeight (TorusWalk.timeCut t)).congr
      (fun k => by ring)
  calc
    (∑' k : ℕ, rateTwoPoissonWeight (TorusWalk.timeCut t) k *
        fullPlaneAnnealedDelayedSkeletonSecondMoment D start 0 k) =
        ∑' k : ℕ, ∫ ω, rateTwoPoissonWeight (TorusWalk.timeCut t) k *
          fullPlaneSkeletonSecondMoment ω start k ∂D.π := by
      apply tsum_congr
      intro k
      rw [fullPlaneAnnealedDelayedSkeletonSecondMoment_eq_integral]
      simp_rw [hzero]
      exact (MeasureTheory.integral_const_mul _ _).symm
    _ = ∫ ω, ∑' k : ℕ, rateTwoPoissonWeight (TorusWalk.timeCut t) k *
        fullPlaneSkeletonSecondMoment ω start k ∂D.π :=
      integral_tsum_of_summable_integral_norm hFi hnorms
    _ = fullPlaneAnnealedSecondMoment D start t := by
      rw [fullPlaneAnnealedSecondMoment]
      apply integral_congr_ae
      filter_upwards with ω
      rw [fullPlaneQuenchedSecondMoment, integral_sqNorm_timeDisplacementLaw]
      rfl

end
end SquareIce.FullPlaneWalk

#print axioms SquareIce.FullPlaneWalk.measurable_fullPlaneSkeletonSecondMoment
#print axioms SquareIce.FullPlaneWalk.integrable_fullPlaneQuenchedSecondMoment
#print axioms SquareIce.FullPlaneWalk.integral_initialDelayedSecondMoment_clock

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

set_option maxHeartbeats 800000

/-- The two independent-Poisson implementations have the same literal product
formula, so the previously checked scalar clock identities transfer by
reduction.  No environment or path quantity is transferred. -/
lemma fullPlane_countThrough_succ {m : ℕ} (N : Fin (m + 1) → ℕ) (k : Fin m) :
    countThrough N k.succ = countThrough N k.castSucc + N k.succ := by
  change TorusWalk.countThrough N k.succ = TorusWalk.countThrough N k.castSucc + N k.succ
  exact TorusWalk.countThrough_succ N k

lemma fullPlane_countThrough_zero {m : ℕ} (N : Fin (m + 1) → ℕ) :
    countThrough N 0 = N 0 := by
  change TorusWalk.countThrough N 0 = N 0
  exact TorusWalk.countThrough_zero N

lemma fullPlane_totalCount_last {m : ℕ} (N : Fin (m + 1) → ℕ) :
    TorusWalk.totalCount N = countThrough N (Fin.last m) := by
  change TorusWalk.totalCount N = TorusWalk.countThrough N (Fin.last m)
  exact TorusWalk.totalCount_last N

lemma fullPlane_totalTime_last {m : ℕ} (d : Fin (m + 1) → ℝ) :
    (∑ j, d j) = elapsedTime d (Fin.last m) := by
  change (∑ j, d j) = TorusWalk.elapsedTime d (Fin.last m)
  exact TorusWalk.totalTime_last d

lemma fullPlane_incrementPoissonLaw_map_totalCount {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    (incrementPoissonLaw d hd).map TorusWalk.totalCount =
      Po(clockRate (∑ j, d j) (Finset.sum_nonneg fun j _ => hd j)) := by
  change (TorusWalk.incrementPoissonLaw d hd).map TorusWalk.totalCount = _
  exact TorusWalk.incrementPoissonLaw_map_totalCount d hd

lemma integrable_fullPlane_incrementClock_eval_sq {m : ℕ} (d : Fin m → ℝ)
    (hd : ∀ j, 0 ≤ d j) (k : Fin m) :
    Integrable (fun N : Fin m → ℕ => ((N k : ℕ) : ℝ) ^ 2)
      (incrementPoissonLaw d hd) := by
  change Integrable (fun N : Fin m → ℕ => ((N k : ℕ) : ℝ) ^ 2)
    (TorusWalk.incrementPoissonLaw d hd)
  exact TorusWalk.integrable_incrementClock_eval_sq d hd k

lemma integrable_fullPlane_countThrough_sq {m : ℕ} (d : Fin m → ℝ)
    (hd : ∀ j, 0 ≤ d j) (j : Fin m) :
    Integrable (fun N : Fin m → ℕ => (countThrough N j : ℝ) ^ 2)
      (incrementPoissonLaw d hd) := by
  change Integrable (fun N : Fin m → ℕ => (TorusWalk.countThrough N j : ℝ) ^ 2)
    (TorusWalk.incrementPoissonLaw d hd)
  exact TorusWalk.integrable_countThrough_sq d hd j

lemma integrable_fullPlane_finitePath_sq
    (ω : Environment) (start : Lattice) {m : ℕ}
    (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) (j : Fin m) :
    Integrable (fun q : (Fin m → ℕ) × (ℕ → Choice) =>
      sqNorm (finitePathDisplacement start q j)) (finiteJointLaw ω start d hd) := by
  have hdom := (integrable_fullPlane_countThrough_sq d hd j).comp_fst (skeletonLaw ω start)
  apply hdom.mono'
    (((measurable_of_countable sqNorm).comp
      (measurable_finitePathDisplacement_at start j)).aestronglyMeasurable)
  filter_upwards with q
  change ‖sqNorm (finitePathDisplacement start q j)‖ ≤ (countThrough q.1 j : ℝ) ^ 2
  rw [Real.norm_of_nonneg (sqNorm_nonneg _)]
  exact sqNorm_path_le (isUnitStepPath_displacement start q.2) (countThrough q.1 j)

lemma measurable_fullPlane_cylinderIncrement
    (start : Lattice) {m : ℕ} (j : Fin (m + 1)) :
    Measurable (fun q : (Fin (m + 1) → ℕ) × (ℕ → Choice) =>
      TorusWalk.incrementOfPath (finitePathDisplacement start q) j) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact measurable_finitePathDisplacement_at start 0
  · exact (measurable_finitePathDisplacement_at start k.succ).sub
      (measurable_finitePathDisplacement_at start k.castSucc)

lemma integrable_fullPlane_cylinderIncrement_sq
    (ω : Environment) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) (j : Fin (m + 1)) :
    Integrable (fun q : (Fin (m + 1) → ℕ) × (ℕ → Choice) =>
      sqNorm (TorusWalk.incrementOfPath (finitePathDisplacement start q) j))
      (finiteJointLaw ω start d hd) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact integrable_fullPlane_finitePath_sq ω start d hd 0
  · have h₁ := integrable_fullPlane_finitePath_sq ω start d hd k.succ
    have h₂ := integrable_fullPlane_finitePath_sq ω start d hd k.castSucc
    apply ((h₁.const_mul 2).add (h₂.const_mul 2)).mono'
      (((measurable_of_countable sqNorm).comp
        (measurable_fullPlane_cylinderIncrement start k.succ)).aestronglyMeasurable)
    filter_upwards with q
    change ‖sqNorm (TorusWalk.incrementOfPath (finitePathDisplacement start q) k.succ)‖ ≤
      2 * sqNorm (finitePathDisplacement start q k.succ) +
        2 * sqNorm (finitePathDisplacement start q k.castSucc)
    rw [Real.norm_of_nonneg (sqNorm_nonneg _)]
    exact TorusWalk.sqNorm_sub_le_two _ _

/-- Quenched second moment of one increment of the genuine full-plane finite
continuous-time path. -/
noncomputable def fullPlaneQuenchedCylinderIncrementMoment
    (ω : Environment) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) (j : Fin (m + 1)) : ℝ :=
  ∫ q, sqNorm (TorusWalk.incrementOfPath (finitePathDisplacement start q) j)
    ∂finiteJointLaw ω start d hd

/-- Quenched second moment of the final full-plane cylinder coordinate. -/
noncomputable def fullPlaneQuenchedCylinderEndpointMoment
    (ω : Environment) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) : ℝ :=
  ∫ q, sqNorm (finitePathDisplacement start q (Fin.last m))
    ∂finiteJointLaw ω start d hd

/-- Annealing is against the supplied stationary law `D.π`, not a torus or a
quenched assertion. -/
noncomputable def fullPlaneAnnealedCylinderIncrementMoment
    (D : StationaryModel) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) (j : Fin (m + 1)) : ℝ :=
  ∫ ω, fullPlaneQuenchedCylinderIncrementMoment ω start d hd j ∂D.π

noncomputable def fullPlaneAnnealedCylinderEndpointMoment
    (D : StationaryModel) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) : ℝ :=
  ∫ ω, fullPlaneQuenchedCylinderEndpointMoment ω start d hd ∂D.π

end
end SquareIce.FullPlaneWalk

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

set_option maxHeartbeats 800000

lemma fullPlane_countThrough_le_totalCount {m : ℕ} (N : Fin (m + 1) → ℕ)
    (j : Fin (m + 1)) : countThrough N j ≤ TorusWalk.totalCount N := by
  unfold countThrough TorusWalk.totalCount
  apply Finset.sum_le_sum
  intro k _
  by_cases h : k ≤ j <;> simp [h]

lemma fullPlane_finitePath_sq_le_totalCount_sq
    (start : Lattice) {m : ℕ}
    (q : (Fin (m + 1) → ℕ) × (ℕ → Choice)) (j : Fin (m + 1)) :
    sqNorm (finitePathDisplacement start q j) ≤
      (TorusWalk.totalCount q.1 : ℝ) ^ 2 := by
  apply (sqNorm_path_le (isUnitStepPath_displacement start q.2)
    (countThrough q.1 j)).trans
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by
    exact_mod_cast fullPlane_countThrough_le_totalCount q.1 j) 2

lemma fullPlane_cylinderIncrement_sq_le_totalCount
    (start : Lattice) {m : ℕ}
    (q : (Fin (m + 1) → ℕ) × (ℕ → Choice)) (j : Fin (m + 1)) :
    sqNorm (TorusWalk.incrementOfPath (finitePathDisplacement start q) j) ≤
      4 * (TorusWalk.totalCount q.1 : ℝ) ^ 2 := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact (fullPlane_finitePath_sq_le_totalCount_sq start q 0).trans (by
      nlinarith [sq_nonneg (TorusWalk.totalCount q.1 : ℝ)])
  · calc
      sqNorm (TorusWalk.incrementOfPath (finitePathDisplacement start q) k.succ) ≤
          2 * sqNorm (finitePathDisplacement start q k.succ) +
            2 * sqNorm (finitePathDisplacement start q k.castSucc) :=
        TorusWalk.sqNorm_sub_le_two _ _
      _ ≤ 2 * (TorusWalk.totalCount q.1 : ℝ) ^ 2 +
          2 * (TorusWalk.totalCount q.1 : ℝ) ^ 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_left (fullPlane_finitePath_sq_le_totalCount_sq start q k.succ)
            (by norm_num))
          (mul_le_mul_of_nonneg_left (fullPlane_finitePath_sq_le_totalCount_sq start q k.castSucc)
            (by norm_num))
      _ = 4 * (TorusWalk.totalCount q.1 : ℝ) ^ 2 := by ring

lemma integrable_fullPlane_totalCount_sq {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    Integrable (fun N : Fin (m + 1) → ℕ => (TorusWalk.totalCount N : ℝ) ^ 2)
      (incrementPoissonLaw d hd) := by
  have h := integrable_fullPlane_countThrough_sq d hd (Fin.last m)
  apply h.congr
  filter_upwards with N
  rw [fullPlane_totalCount_last]

lemma integrable_fullPlane_four_totalCount_sq {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    Integrable (fun N : Fin (m + 1) → ℕ => 4 * (TorusWalk.totalCount N : ℝ) ^ 2)
      (incrementPoissonLaw d hd) :=
  (integrable_fullPlane_totalCount_sq d hd).const_mul 4

lemma fullPlaneQuenchedCylinderIncrementMoment_eq_nested
    (ω : Environment) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) (j : Fin (m + 1)) :
    fullPlaneQuenchedCylinderIncrementMoment ω start d hd j =
      ∫ N, ∫ C, sqNorm (TorusWalk.incrementOfPath
        (finitePathDisplacement start (N, C)) j) ∂skeletonLaw ω start
        ∂incrementPoissonLaw d hd := by
  exact MeasureTheory.integral_prod _ (integrable_fullPlane_cylinderIncrement_sq ω start d hd j)

lemma measurable_fullPlaneQuenchedCylinderIncrementMoment
    (start : Lattice) {m : ℕ} (d : Fin (m + 1) → ℝ)
    (hd : ∀ j, 0 ≤ d j) (j : Fin (m + 1)) :
    Measurable (fun ω : Environment =>
      fullPlaneQuenchedCylinderIncrementMoment ω start d hd j) := by
  let B : Environment × (Fin (m + 1) → ℕ) → ℝ := fun z =>
    ∫ C, sqNorm (TorusWalk.incrementOfPath
      (finitePathDisplacement start (z.2, C)) j) ∂skeletonLaw z.1 start
  have hBfixed (N : Fin (m + 1) → ℕ) : Measurable (fun ω : Environment =>
      ∫ C, sqNorm (TorusWalk.incrementOfPath
        (finitePathDisplacement start (N, C)) j) ∂skeletonLaw ω start) := by
    have hm : Measurable (fun C : ℕ → Choice =>
        TorusWalk.incrementOfPath (finitePathDisplacement start (N, C)) j) :=
      (measurable_fullPlane_cylinderIncrement start j).comp measurable_prodMk_left
    have hf : StronglyMeasurable (fun C : ℕ → Choice => sqNorm
        (TorusWalk.incrementOfPath (finitePathDisplacement start (N, C)) j)) :=
      ((measurable_of_countable sqNorm).comp hm).stronglyMeasurable
    exact (hf.integral_kernel (κ := skeletonKernel start)).measurable
  have hB : Measurable B := measurable_from_prod_countable_left hBfixed
  rw [show (fun ω : Environment => fullPlaneQuenchedCylinderIncrementMoment ω start d hd j) =
      (fun ω => ∫ N, B (ω, N) ∂incrementPoissonLaw d hd) from by
    funext ω
    exact fullPlaneQuenchedCylinderIncrementMoment_eq_nested ω start d hd j]
  exact hB.stronglyMeasurable.integral_prod_right'.measurable

lemma fullPlaneQuenchedCylinderIncrementMoment_nonneg
    (ω : Environment) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) (j : Fin (m + 1)) :
    0 ≤ fullPlaneQuenchedCylinderIncrementMoment ω start d hd j := by
  exact integral_nonneg fun _ => sqNorm_nonneg _

lemma fullPlaneQuenchedCylinderIncrementMoment_le_clock
    (ω : Environment) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) (j : Fin (m + 1)) :
    fullPlaneQuenchedCylinderIncrementMoment ω start d hd j ≤
      ∫ N, 4 * (TorusWalk.totalCount N : ℝ) ^ 2 ∂incrementPoissonLaw d hd := by
  have hdom : Integrable (fun q : (Fin (m + 1) → ℕ) × (ℕ → Choice) =>
      4 * (TorusWalk.totalCount q.1 : ℝ) ^ 2) (finiteJointLaw ω start d hd) :=
    (integrable_fullPlane_four_totalCount_sq d hd).comp_fst (skeletonLaw ω start)
  calc
    fullPlaneQuenchedCylinderIncrementMoment ω start d hd j ≤
        ∫ q, 4 * (TorusWalk.totalCount q.1 : ℝ) ^ 2 ∂finiteJointLaw ω start d hd := by
      exact integral_mono (integrable_fullPlane_cylinderIncrement_sq ω start d hd j) hdom
        (fun q => fullPlane_cylinderIncrement_sq_le_totalCount start q j)
    _ = ∫ N, 4 * (TorusWalk.totalCount N : ℝ) ^ 2 ∂incrementPoissonLaw d hd := by
      rw [finiteJointLaw, MeasureTheory.integral_prod _ hdom]
      simp

lemma integrable_fullPlaneQuenchedCylinderIncrementMoment
    (D : StationaryModel) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) (j : Fin (m + 1)) :
    Integrable (fun ω => fullPlaneQuenchedCylinderIncrementMoment ω start d hd j) D.π := by
  let C : ℝ := ∫ N, 4 * (TorusWalk.totalCount N : ℝ) ^ 2 ∂incrementPoissonLaw d hd
  apply Integrable.of_bound
    (measurable_fullPlaneQuenchedCylinderIncrementMoment start d hd j).aestronglyMeasurable C
  filter_upwards with ω
  rw [Real.norm_of_nonneg (fullPlaneQuenchedCylinderIncrementMoment_nonneg ω start d hd j)]
  exact fullPlaneQuenchedCylinderIncrementMoment_le_clock ω start d hd j

lemma fullPlaneQuenchedCylinderEndpointMoment_nonneg
    (ω : Environment) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    0 ≤ fullPlaneQuenchedCylinderEndpointMoment ω start d hd := by
  exact integral_nonneg fun _ => sqNorm_nonneg _

lemma fullPlaneQuenchedCylinderEndpointMoment_le_clock
    (ω : Environment) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    fullPlaneQuenchedCylinderEndpointMoment ω start d hd ≤
      ∫ N, (TorusWalk.totalCount N : ℝ) ^ 2 ∂incrementPoissonLaw d hd := by
  have hdom : Integrable (fun q : (Fin (m + 1) → ℕ) × (ℕ → Choice) =>
      (TorusWalk.totalCount q.1 : ℝ) ^ 2) (finiteJointLaw ω start d hd) :=
    (integrable_fullPlane_totalCount_sq d hd).comp_fst (skeletonLaw ω start)
  calc
    fullPlaneQuenchedCylinderEndpointMoment ω start d hd ≤
        ∫ q, (TorusWalk.totalCount q.1 : ℝ) ^ 2 ∂finiteJointLaw ω start d hd := by
      exact integral_mono (integrable_fullPlane_finitePath_sq ω start d hd (Fin.last m)) hdom
        (fun q => fullPlane_finitePath_sq_le_totalCount_sq start q (Fin.last m))
    _ = ∫ N, (TorusWalk.totalCount N : ℝ) ^ 2 ∂incrementPoissonLaw d hd := by
      rw [finiteJointLaw, MeasureTheory.integral_prod _ hdom]
      simp

lemma measurable_fullPlaneQuenchedCylinderEndpointMoment
    (start : Lattice) {m : ℕ} (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    Measurable (fun ω : Environment =>
      fullPlaneQuenchedCylinderEndpointMoment ω start d hd) := by
  let B : Environment × (Fin (m + 1) → ℕ) → ℝ := fun z =>
    ∫ C, sqNorm (finitePathDisplacement start (z.2, C) (Fin.last m)) ∂skeletonLaw z.1 start
  have hBfixed (N : Fin (m + 1) → ℕ) : Measurable (fun ω : Environment =>
      ∫ C, sqNorm (finitePathDisplacement start (N, C) (Fin.last m)) ∂skeletonLaw ω start) := by
    have hm : Measurable (fun C : ℕ → Choice =>
        finitePathDisplacement start (N, C) (Fin.last m)) :=
      (measurable_finitePathDisplacement_at start (Fin.last m)).comp measurable_prodMk_left
    have hf : StronglyMeasurable (fun C : ℕ → Choice =>
        sqNorm (finitePathDisplacement start (N, C) (Fin.last m))) :=
      ((measurable_of_countable sqNorm).comp hm).stronglyMeasurable
    exact (hf.integral_kernel (κ := skeletonKernel start)).measurable
  have hB : Measurable B := measurable_from_prod_countable_left hBfixed
  have heq (ω : Environment) : fullPlaneQuenchedCylinderEndpointMoment ω start d hd =
      ∫ N, B (ω, N) ∂incrementPoissonLaw d hd := by
    exact MeasureTheory.integral_prod _ (integrable_fullPlane_finitePath_sq ω start d hd (Fin.last m))
  rw [show (fun ω : Environment => fullPlaneQuenchedCylinderEndpointMoment ω start d hd) =
      (fun ω => ∫ N, B (ω, N) ∂incrementPoissonLaw d hd) from funext heq]
  exact hB.stronglyMeasurable.integral_prod_right'.measurable

lemma integrable_fullPlaneQuenchedCylinderEndpointMoment
    (D : StationaryModel) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    Integrable (fun ω => fullPlaneQuenchedCylinderEndpointMoment ω start d hd) D.π := by
  let C : ℝ := ∫ N, (TorusWalk.totalCount N : ℝ) ^ 2 ∂incrementPoissonLaw d hd
  apply Integrable.of_bound
    (measurable_fullPlaneQuenchedCylinderEndpointMoment start d hd).aestronglyMeasurable C
  filter_upwards with ω
  rw [Real.norm_of_nonneg (fullPlaneQuenchedCylinderEndpointMoment_nonneg ω start d hd)]
  exact fullPlaneQuenchedCylinderEndpointMoment_le_clock ω start d hd

end
end SquareIce.FullPlaneWalk

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

set_option maxHeartbeats 800000

lemma fullPlaneCylinderIncrement_succ_eq_delayed
    (start : Lattice) {m : ℕ}
    (q : (Fin (m + 1) → ℕ) × (ℕ → Choice)) (k : Fin m) :
    TorusWalk.incrementOfPath (finitePathDisplacement start q) k.succ =
      displacement start q.2 (countThrough q.1 k.castSucc + q.1 k.succ) -
        displacement start q.2 (countThrough q.1 k.castSucc) := by
  rw [TorusWalk.incrementOfPath_succ]
  unfold finitePathDisplacement
  rw [fullPlane_countThrough_succ]

lemma fullPlaneQuenchedCylinderIncrementMoment_succ
    (ω : Environment) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) (k : Fin m) :
    fullPlaneQuenchedCylinderIncrementMoment ω start d hd k.succ =
      ∫ N, fullPlaneQuenchedDelayedSkeletonSecondMoment ω start
        (countThrough N k.castSucc) (N k.succ) ∂incrementPoissonLaw d hd := by
  rw [fullPlaneQuenchedCylinderIncrementMoment_eq_nested]
  apply integral_congr_ae
  filter_upwards with N
  unfold fullPlaneQuenchedDelayedSkeletonSecondMoment
  apply integral_congr_ae
  filter_upwards with C
  rw [fullPlaneCylinderIncrement_succ_eq_delayed]

lemma measurable_fullPlane_delayedClockIntegrand
    (start : Lattice) {m : ℕ} (k : Fin m) :
    Measurable (fun z : Environment × (Fin (m + 1) → ℕ) =>
      fullPlaneQuenchedDelayedSkeletonSecondMoment z.1 start
        (countThrough z.2 k.castSucc) (z.2 k.succ)) := by
  exact measurable_from_prod_countable_left fun N =>
    measurable_fullPlaneQuenchedDelayedSkeletonSecondMoment start
      (countThrough N k.castSucc) (N k.succ)

lemma integrable_fullPlane_delayedClockIntegrand
    (D : StationaryModel) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) (k : Fin m) :
    Integrable (fun z : Environment × (Fin (m + 1) → ℕ) =>
      fullPlaneQuenchedDelayedSkeletonSecondMoment z.1 start
        (countThrough z.2 k.castSucc) (z.2 k.succ))
      (D.π.prod (incrementPoissonLaw d hd)) := by
  have hdom : Integrable (fun z : Environment × (Fin (m + 1) → ℕ) =>
      ((z.2 k.succ : ℕ) : ℝ) ^ 2) (D.π.prod (incrementPoissonLaw d hd)) :=
    (integrable_fullPlane_incrementClock_eval_sq d hd k.succ).comp_snd D.π
  apply hdom.mono' (measurable_fullPlane_delayedClockIntegrand start k).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (fullPlaneQuenchedDelayedSkeletonSecondMoment_nonneg z.1 start
    (countThrough z.2 k.castSucc) (z.2 k.succ))]
  exact fullPlaneQuenchedDelayedSkeletonSecondMoment_le z.1 start
    (countThrough z.2 k.castSucc) (z.2 k.succ)

lemma integral_fullPlaneDelayedSecondMoment_eval
    (D : StationaryModel) (start : Lattice) {m : ℕ}
    (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j) (j : Fin m) :
    (∫ N, fullPlaneAnnealedDelayedSkeletonSecondMoment D start 0 (N j)
      ∂incrementPoissonLaw d hd) = fullPlaneAnnealedSecondMoment D start (d j) := by
  let μ : Fin m → Measure ℕ := fun k => Po(clockRate (d k) (hd k))
  have hmap : (incrementPoissonLaw d hd).map (fun N => N j) =
      Po(clockRate (d j) (hd j)) := by
    exact measurePreserving_eval μ j |>.map_eq
  calc
    (∫ N, fullPlaneAnnealedDelayedSkeletonSecondMoment D start 0 (N j)
        ∂incrementPoissonLaw d hd) =
      ∫ k, fullPlaneAnnealedDelayedSkeletonSecondMoment D start 0 k
        ∂(incrementPoissonLaw d hd).map (fun N => N j) := by
      symm
      apply integral_map (measurable_pi_apply j).aemeasurable
      exact (measurable_of_countable _).aestronglyMeasurable
    _ = ∫ k, fullPlaneAnnealedDelayedSkeletonSecondMoment D start 0 k
        ∂Po(clockRate (d j) (hd j)) := by rw [hmap]
    _ = fullPlaneAnnealedSecondMoment D start (d j) := by
      have h := integral_initialDelayedSecondMoment_clock D start (d j)
      simpa only [TorusWalk.timeCut_of_nonneg (hd j)] using h

/-- **Positive continuous-time increments have stationary annealed second
moments.**  The left side uses the actual independent-Poisson finite path and
the right side the actual one-time full-plane displacement law. -/
theorem fullPlaneAnnealedCylinderIncrementMoment_succ_stationarity
    (D : StationaryModel) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) (k : Fin m) :
    fullPlaneAnnealedCylinderIncrementMoment D start d hd k.succ =
      fullPlaneAnnealedSecondMoment D start (d k.succ) := by
  let B : Environment × (Fin (m + 1) → ℕ) → ℝ := fun z =>
    fullPlaneQuenchedDelayedSkeletonSecondMoment z.1 start
      (countThrough z.2 k.castSucc) (z.2 k.succ)
  have hBint : Integrable B (D.π.prod (incrementPoissonLaw d hd)) :=
    integrable_fullPlane_delayedClockIntegrand D start d hd k
  calc
    fullPlaneAnnealedCylinderIncrementMoment D start d hd k.succ =
        ∫ ω, ∫ N, B (ω, N) ∂incrementPoissonLaw d hd ∂D.π := by
      unfold fullPlaneAnnealedCylinderIncrementMoment
      apply integral_congr_ae
      filter_upwards with ω
      exact fullPlaneQuenchedCylinderIncrementMoment_succ ω start d hd k
    _ = ∫ N, ∫ ω, B (ω, N) ∂D.π ∂incrementPoissonLaw d hd :=
      MeasureTheory.integral_integral_swap hBint
    _ = ∫ N, fullPlaneAnnealedDelayedSkeletonSecondMoment D start
        (countThrough N k.castSucc) (N k.succ) ∂incrementPoissonLaw d hd := by
      rfl
    _ = ∫ N, fullPlaneAnnealedDelayedSkeletonSecondMoment D start 0 (N k.succ)
        ∂incrementPoissonLaw d hd := by
      apply integral_congr_ae
      filter_upwards with N
      exact fullPlaneAnnealedDelayedSkeletonSecondMoment_stationarity D start
        (countThrough N k.castSucc) (N k.succ)
    _ = fullPlaneAnnealedSecondMoment D start (d k.succ) :=
      integral_fullPlaneDelayedSecondMoment_eval D start d hd k.succ

end
end SquareIce.FullPlaneWalk

#print axioms SquareIce.FullPlaneWalk.fullPlaneQuenchedCylinderIncrementMoment_succ
#print axioms SquareIce.FullPlaneWalk.integrable_fullPlane_delayedClockIntegrand
#print axioms SquareIce.FullPlaneWalk.fullPlaneAnnealedCylinderIncrementMoment_succ_stationarity

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

set_option maxHeartbeats 800000

/-- The last finite-path coordinate has exactly the original one-time law. -/
theorem map_fullPlane_finiteJointLaw_last
    (ω : Environment) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) (hsum : 0 ≤ ∑ j, d j) :
    (finiteJointLaw ω start d hd).map
        (fun q => finitePathDisplacement start q (Fin.last m)) =
      timeDisplacementLaw ω start (∑ j, d j) hsum := by
  let ev : ℕ × (ℕ → Choice) → ℤ × ℤ := fun q => displacement start q.2 q.1
  let pm : ((Fin (m + 1) → ℕ) × (ℕ → Choice)) → ℕ × (ℕ → Choice) :=
    Prod.map TorusWalk.totalCount id
  have hmev : Measurable ev := measurable_subordinatedDisplacement start
  have hmpm : Measurable pm := TorusWalk.measurable_totalCount.prodMap measurable_id
  have hfun : (fun q => finitePathDisplacement start q (Fin.last m)) = ev ∘ pm := by
    funext q
    change displacement start q.2 (countThrough q.1 (Fin.last m)) =
      displacement start q.2 (TorusWalk.totalCount q.1)
    rw [fullPlane_totalCount_last]
  have hprod : ((incrementPoissonLaw d hd).map TorusWalk.totalCount).prod
      (skeletonLaw ω start) = (finiteJointLaw ω start d hd).map pm := by
    simpa only [finiteJointLaw, pm, Measure.map_id] using
      Measure.map_prod_map (incrementPoissonLaw d hd) (skeletonLaw ω start)
        TorusWalk.measurable_totalCount measurable_id
  rw [hfun]
  calc
    (finiteJointLaw ω start d hd).map (ev ∘ pm) =
        ((finiteJointLaw ω start d hd).map pm).map ev := by
      rw [Measure.map_map hmev hmpm]
    _ = (((incrementPoissonLaw d hd).map TorusWalk.totalCount).prod
        (skeletonLaw ω start)).map ev := by rw [hprod]
    _ = ((Po(clockRate (∑ j, d j) hsum)).prod (skeletonLaw ω start)).map ev := by
      rw [fullPlane_incrementPoissonLaw_map_totalCount d hd]
    _ = timeDisplacementLaw ω start (∑ j, d j) hsum := rfl

/-- The initial cylinder coordinate has exactly the one-time law at its own
Poisson duration; no stationarity is needed for this identity. -/
theorem map_fullPlane_finiteJointLaw_zero
    (ω : Environment) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    (finiteJointLaw ω start d hd).map (fun q => finitePathDisplacement start q 0) =
      timeDisplacementLaw ω start (d 0) (hd 0) := by
  let ev : ℕ × (ℕ → Choice) → ℤ × ℤ := fun q => displacement start q.2 q.1
  let first : (Fin (m + 1) → ℕ) → ℕ := fun N => N 0
  let pm : ((Fin (m + 1) → ℕ) × (ℕ → Choice)) → ℕ × (ℕ → Choice) :=
    Prod.map first id
  have hmev : Measurable ev := measurable_subordinatedDisplacement start
  have hmfirst : Measurable first := measurable_pi_apply 0
  have hmpm : Measurable pm := hmfirst.prodMap measurable_id
  have hfun : (fun q => finitePathDisplacement start q 0) = ev ∘ pm := by
    funext q
    change displacement start q.2 (countThrough q.1 0) =
      displacement start q.2 (first q.1)
    rw [fullPlane_countThrough_zero]
  have hprod : ((incrementPoissonLaw d hd).map first).prod (skeletonLaw ω start) =
      (finiteJointLaw ω start d hd).map pm := by
    simpa only [finiteJointLaw, pm, Measure.map_id] using
      Measure.map_prod_map (incrementPoissonLaw d hd) (skeletonLaw ω start)
        hmfirst measurable_id
  have hfirst : (incrementPoissonLaw d hd).map first =
      Po(clockRate (d 0) (hd 0)) := by
    exact measurePreserving_eval
      (fun j => Po(clockRate (d j) (hd j))) 0 |>.map_eq
  rw [hfun]
  calc
    (finiteJointLaw ω start d hd).map (ev ∘ pm) =
        ((finiteJointLaw ω start d hd).map pm).map ev := by
      rw [Measure.map_map hmev hmpm]
    _ = (((incrementPoissonLaw d hd).map first).prod (skeletonLaw ω start)).map ev := by
      rw [hprod]
    _ = ((Po(clockRate (d 0) (hd 0))).prod (skeletonLaw ω start)).map ev := by
      rw [hfirst]
    _ = timeDisplacementLaw ω start (d 0) (hd 0) := rfl

lemma fullPlaneQuenchedCylinderIncrementMoment_zero
    (ω : Environment) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    fullPlaneQuenchedCylinderIncrementMoment ω start d hd 0 =
      ∫ z, sqNorm z ∂timeDisplacementLaw ω start (d 0) (hd 0) := by
  change (∫ q, sqNorm (finitePathDisplacement start q 0)
    ∂finiteJointLaw ω start d hd) = _
  rw [← map_fullPlane_finiteJointLaw_zero ω start d hd,
    integral_map (measurable_finitePathDisplacement_at start 0).aemeasurable
      (measurable_of_countable sqNorm).aestronglyMeasurable]

lemma fullPlaneQuenchedCylinderEndpointMoment_eq_timeDisplacementLaw
    (ω : Environment) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    fullPlaneQuenchedCylinderEndpointMoment ω start d hd =
      ∫ z, sqNorm z ∂timeDisplacementLaw ω start (elapsedTime d (Fin.last m))
        (elapsedTime_nonneg hd (Fin.last m)) := by
  have hraw : fullPlaneQuenchedCylinderEndpointMoment ω start d hd =
      ∫ z, sqNorm z ∂timeDisplacementLaw ω start (∑ j, d j)
        (Finset.sum_nonneg fun j _ => hd j) := by
    unfold fullPlaneQuenchedCylinderEndpointMoment
    rw [← map_fullPlane_finiteJointLaw_last ω start d hd
      (Finset.sum_nonneg fun j _ => hd j),
      integral_map (measurable_finitePathDisplacement_at start (Fin.last m)).aemeasurable
        (measurable_of_countable sqNorm).aestronglyMeasurable]
  simpa only [fullPlane_totalTime_last d] using hraw

lemma fullPlaneAnnealedCylinderIncrementMoment_zero
    (D : StationaryModel) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    fullPlaneAnnealedCylinderIncrementMoment D start d hd 0 =
      fullPlaneAnnealedSecondMoment D start (d 0) := by
  unfold fullPlaneAnnealedCylinderIncrementMoment fullPlaneAnnealedSecondMoment
    fullPlaneQuenchedSecondMoment
  simp_rw [fullPlaneQuenchedCylinderIncrementMoment_zero,
    TorusWalk.timeCut_of_nonneg (hd 0)]

lemma fullPlaneAnnealedCylinderEndpointMoment_eq
    (D : StationaryModel) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    fullPlaneAnnealedCylinderEndpointMoment D start d hd =
      fullPlaneAnnealedSecondMoment D start (elapsedTime d (Fin.last m)) := by
  unfold fullPlaneAnnealedCylinderEndpointMoment fullPlaneAnnealedSecondMoment
    fullPlaneQuenchedSecondMoment
  simp_rw [fullPlaneQuenchedCylinderEndpointMoment_eq_timeDisplacementLaw,
    TorusWalk.timeCut_of_nonneg (elapsedTime_nonneg hd (Fin.last m))]

/-- Exact compatibility of every cylinder second moment, proved rather than
assumed: zero increments use their marginal and positive increments use the
new annealed stationary-block theorem. -/
theorem fullPlaneCylinderSecondMomentCompatibility
    (D : StationaryModel) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) (j : Fin (m + 1)) :
    fullPlaneAnnealedCylinderIncrementMoment D start d hd j =
      fullPlaneAnnealedSecondMoment D start (d j) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact fullPlaneAnnealedCylinderIncrementMoment_zero D start d hd
  · exact fullPlaneAnnealedCylinderIncrementMoment_succ_stationarity D start d hd k

end
end SquareIce.FullPlaneWalk

#print axioms SquareIce.FullPlaneWalk.map_fullPlane_finiteJointLaw_last
#print axioms SquareIce.FullPlaneWalk.map_fullPlane_finiteJointLaw_zero
#print axioms SquareIce.FullPlaneWalk.fullPlaneCylinderSecondMomentCompatibility

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

set_option maxHeartbeats 800000

/-- Integrated squared-triangle/Cauchy bound before using stationarity. -/
lemma fullPlaneQuenchedCylinderEndpointMoment_le
    (ω : Environment) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    fullPlaneQuenchedCylinderEndpointMoment ω start d hd ≤
      2 * (m : ℝ) * (∑ j : Fin m,
        fullPlaneQuenchedCylinderIncrementMoment ω start d hd j.castSucc) +
      2 * fullPlaneQuenchedCylinderIncrementMoment ω start d hd (Fin.last m) := by
  let X : Fin (m + 1) → ((Fin (m + 1) → ℕ) × (ℕ → Choice)) → ℤ × ℤ :=
    fun j q => finitePathDisplacement start q j
  let R : ((Fin (m + 1) → ℕ) × (ℕ → Choice)) → ℝ := fun q =>
    2 * (m : ℝ) * (∑ j : Fin m, sqNorm (TorusWalk.incrementOfPath (X · q) j.castSucc)) +
      2 * sqNorm (TorusWalk.incrementOfPath (X · q) (Fin.last m))
  have hint (j : Fin (m + 1)) : Integrable
      (fun q => sqNorm (TorusWalk.incrementOfPath (X · q) j))
      (finiteJointLaw ω start d hd) :=
    integrable_fullPlane_cylinderIncrement_sq ω start d hd j
  have hsum : Integrable (fun q => ∑ j : Fin m,
      sqNorm (TorusWalk.incrementOfPath (X · q) j.castSucc))
      (finiteJointLaw ω start d hd) :=
    integrable_finsetSum Finset.univ (fun j _ => hint j.castSucc)
  have hR : Integrable R (finiteJointLaw ω start d hd) :=
    (hsum.const_mul (2 * (m : ℝ))).add ((hint (Fin.last m)).const_mul 2)
  have hpoint (q : (Fin (m + 1) → ℕ) × (ℕ → Choice)) :
      sqNorm (X (Fin.last m) q) ≤ R q := by
    have htel := TorusWalk.sum_incrementOfPath (fun j => X j q)
    rw [Fin.sum_univ_castSucc] at htel
    dsimp only [R]
    calc
      sqNorm (X (Fin.last m) q) = sqNorm
          ((∑ j : Fin m, TorusWalk.incrementOfPath (X · q) j.castSucc) +
            TorusWalk.incrementOfPath (X · q) (Fin.last m)) := by rw [htel]
      _ ≤ 2 * sqNorm (∑ j : Fin m, TorusWalk.incrementOfPath (X · q) j.castSucc) +
          2 * sqNorm (TorusWalk.incrementOfPath (X · q) (Fin.last m)) :=
        TorusWalk.sqNorm_add_le_two _ _
      _ ≤ 2 * ((m : ℝ) * ∑ j : Fin m,
          sqNorm (TorusWalk.incrementOfPath (X · q) j.castSucc)) +
          2 * sqNorm (TorusWalk.incrementOfPath (X · q) (Fin.last m)) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (TorusWalk.sqNorm_sum_le_card
              (fun j : Fin m => TorusWalk.incrementOfPath (X · q) j.castSucc)) (by norm_num))
          (le_refl _)
      _ = R q := by dsimp only [R]; ring
  change (∫ q, sqNorm (X (Fin.last m) q) ∂finiteJointLaw ω start d hd) ≤ _
  calc
    (∫ q, sqNorm (X (Fin.last m) q) ∂finiteJointLaw ω start d hd) ≤
        ∫ q, R q ∂finiteJointLaw ω start d hd := by
      exact integral_mono (integrable_fullPlane_finitePath_sq ω start d hd (Fin.last m)) hR hpoint
    _ = 2 * (m : ℝ) * (∑ j : Fin m,
        fullPlaneQuenchedCylinderIncrementMoment ω start d hd j.castSucc) +
        2 * fullPlaneQuenchedCylinderIncrementMoment ω start d hd (Fin.last m) := by
      dsimp only [R]
      rw [integral_add (hsum.const_mul _) ((hint (Fin.last m)).const_mul 2),
        integral_const_mul, integral_const_mul,
        integral_finsetSum Finset.univ (fun j _ => hint j.castSucc)]
      rfl

/-- Annealed cylinder Cauchy bound, with every Fubini/linearity hypothesis
supplied by the `4*N_tot^2` estimates above. -/
lemma fullPlaneAnnealedCylinderEndpointMoment_le
    (D : StationaryModel) (start : Lattice) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) :
    fullPlaneAnnealedCylinderEndpointMoment D start d hd ≤
      2 * (m : ℝ) * (∑ j : Fin m,
        fullPlaneAnnealedCylinderIncrementMoment D start d hd j.castSucc) +
      2 * fullPlaneAnnealedCylinderIncrementMoment D start d hd (Fin.last m) := by
  let R : Environment → ℝ := fun ω =>
    2 * (m : ℝ) * (∑ j : Fin m,
      fullPlaneQuenchedCylinderIncrementMoment ω start d hd j.castSucc) +
    2 * fullPlaneQuenchedCylinderIncrementMoment ω start d hd (Fin.last m)
  have hint (j : Fin (m + 1)) : Integrable
      (fun ω => fullPlaneQuenchedCylinderIncrementMoment ω start d hd j) D.π :=
    integrable_fullPlaneQuenchedCylinderIncrementMoment D start d hd j
  have hsum : Integrable (fun ω => ∑ j : Fin m,
      fullPlaneQuenchedCylinderIncrementMoment ω start d hd j.castSucc) D.π :=
    integrable_finsetSum Finset.univ (fun j _ => hint j.castSucc)
  have hR : Integrable R D.π :=
    (hsum.const_mul (2 * (m : ℝ))).add ((hint (Fin.last m)).const_mul 2)
  calc
    fullPlaneAnnealedCylinderEndpointMoment D start d hd =
        ∫ ω, fullPlaneQuenchedCylinderEndpointMoment ω start d hd ∂D.π := rfl
    _ ≤ ∫ ω, R ω ∂D.π := by
      exact integral_mono (integrable_fullPlaneQuenchedCylinderEndpointMoment D start d hd)
        hR (fun ω => fullPlaneQuenchedCylinderEndpointMoment_le ω start d hd)
    _ = 2 * (m : ℝ) * (∑ j : Fin m,
        fullPlaneAnnealedCylinderIncrementMoment D start d hd j.castSucc) +
        2 * fullPlaneAnnealedCylinderIncrementMoment D start d hd (Fin.last m) := by
      dsimp only [R]
      rw [integral_add (hsum.const_mul _) ((hint (Fin.last m)).const_mul 2),
        integral_const_mul, integral_const_mul,
        integral_finsetSum Finset.univ (fun j _ => hint j.castSucc)]
      rfl

lemma fullPlane_elapsedTime_blockDurations {m : ℕ} (t s : ℝ) :
    elapsedTime (TorusWalk.blockDurations (m := m) t s) (Fin.last m) = (m : ℝ) * t + s := by
  change TorusWalk.elapsedTime (TorusWalk.blockDurations (m := m) t s) (Fin.last m) = _
  exact TorusWalk.elapsedTime_blockDurations t s

/-- **Block estimate for the actual annealed full-plane second moment.** -/
theorem fullPlaneAnnealedSecondMoment_block
    (D : StationaryModel) (start : Lattice) (m : ℕ) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    fullPlaneAnnealedSecondMoment D start ((m : ℝ) * t + s) ≤
      2 * (m : ℝ) ^ 2 * fullPlaneAnnealedSecondMoment D start t +
        2 * fullPlaneAnnealedSecondMoment D start s := by
  classical
  let d : Fin (m + 1) → ℝ := TorusWalk.blockDurations t s
  have hd : ∀ j, 0 ≤ d j := TorusWalk.blockDurations_nonneg ht hs
  have h := fullPlaneAnnealedCylinderEndpointMoment_le D start d hd
  have hc := fullPlaneCylinderSecondMomentCompatibility D start d hd
  rw [fullPlaneAnnealedCylinderEndpointMoment_eq,
    show elapsedTime d (Fin.last m) = (m : ℝ) * t + s from
      fullPlane_elapsedTime_blockDurations t s] at h
  simp_rw [hc] at h
  change fullPlaneAnnealedSecondMoment D start ((m : ℝ) * t + s) ≤ _ at h
  simp only [d, TorusWalk.blockDurations_castSucc, TorusWalk.blockDurations_last,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  convert h using 1 <;> ring

/-- Two-time squared-triangle estimate for `0 ≤ s ≤ t`. -/
theorem fullPlaneAnnealedSecondMoment_step
    (D : StationaryModel) (start : Lattice) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    fullPlaneAnnealedSecondMoment D start t ≤
      2 * fullPlaneAnnealedSecondMoment D start s +
        2 * fullPlaneAnnealedSecondMoment D start (t - s) := by
  have h := fullPlaneAnnealedSecondMoment_block D start 1 (sub_nonneg.mpr hst) hs
  norm_num at h
  simpa [add_comm] using h

end
end SquareIce.FullPlaneWalk

#print axioms SquareIce.FullPlaneWalk.fullPlaneQuenchedCylinderEndpointMoment_le
#print axioms SquareIce.FullPlaneWalk.fullPlaneAnnealedCylinderEndpointMoment_le
#print axioms SquareIce.FullPlaneWalk.fullPlaneAnnealedSecondMoment_block
#print axioms SquareIce.FullPlaneWalk.fullPlaneAnnealedSecondMoment_step

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

set_option maxHeartbeats 800000

lemma continuous_fullPlaneQuenchedSecondMoment
    (ω : Environment) (start : Lattice) :
    Continuous (fullPlaneQuenchedSecondMoment ω start) := by
  rw [show fullPlaneQuenchedSecondMoment ω start = (fun t => ∑' k : ℕ,
      rateTwoPoissonWeight (TorusWalk.timeCut t) k *
        fullPlaneSkeletonSecondMoment ω start k) from
    funext (fullPlaneQuenchedSecondMoment_eq_tsum ω start)]
  apply TorusWalk.continuous_tsum_clock_of_bound
  intro k
  rw [Real.norm_of_nonneg (fullPlaneSkeletonSecondMoment_nonneg ω start k)]
  exact fullPlaneSkeletonSecondMoment_le ω start k

lemma continuous_fullPlaneAnnealedSecondMoment
    (D : StationaryModel) (start : Lattice) :
    Continuous (fullPlaneAnnealedSecondMoment D start) := by
  rw [continuous_iff_continuousAt]
  intro x
  let T : ℝ := TorusWalk.timeCut x + 1
  let B : ℝ := (2 * T) ^ 2 + 2 * T
  have hT : TorusWalk.timeCut x < T := by dsimp [T]; linarith
  have htime : ∀ᶠ t in 𝓝 x, TorusWalk.timeCut t < T :=
    TorusWalk.continuous_timeCut.continuousAt.eventually (gt_mem_nhds hT)
  have hmeas : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable
      (fun ω => fullPlaneQuenchedSecondMoment ω start t) D.π := by
    filter_upwards with t
    exact (measurable_fullPlaneQuenchedSecondMoment start t).aestronglyMeasurable
  have hbound : ∃ C : ℝ, ∀ᶠ t in 𝓝 x, ∀ᵐ ω ∂D.π,
      ‖fullPlaneQuenchedSecondMoment ω start t‖ ≤ C := by
    refine ⟨B, ?_⟩
    filter_upwards [htime] with t ht
    filter_upwards with ω
    rw [Real.norm_of_nonneg (fullPlaneQuenchedSecondMoment_nonneg ω start t)]
    have hle := fullPlaneQuenchedSecondMoment_le ω start t
    have ht0 : 0 ≤ TorusWalk.timeCut t := TorusWalk.timeCut_nonneg t
    have hsq : (2 * TorusWalk.timeCut t) ^ 2 ≤ (2 * T) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity) _ 2
      have hx0 : 0 ≤ TorusWalk.timeCut x := TorusWalk.timeCut_nonneg x
      dsimp [T]
      linarith
    dsimp [B]
    linarith
  have hlim : ∀ᵐ ω ∂D.π, Tendsto (fun t => fullPlaneQuenchedSecondMoment ω start t)
      (𝓝 x) (𝓝 (fullPlaneQuenchedSecondMoment ω start x)) := by
    filter_upwards with ω
    exact (continuous_fullPlaneQuenchedSecondMoment ω start).continuousAt
  exact tendsto_integral_filter_of_norm_le_const hmeas hbound hlim

lemma intervalIntegrable_fullPlaneAnnealedSecondMoment
    (D : StationaryModel) (start : Lattice) (a b : ℝ) :
    IntervalIntegrable (fullPlaneAnnealedSecondMoment D start) volume a b :=
  (continuous_fullPlaneAnnealedSecondMoment D start).intervalIntegrable a b

open Asymptotics

/-- Laplace weights at every positive mass are integrable for the actual
full-plane moment; this is dominated convergence plus the rate-two clock,
not an assumption about the infrared exponent. -/
lemma integrableOn_exp_mul_fullPlaneAnnealedSecondMoment
    (D : StationaryModel) (start : Lattice) {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ => Real.exp (-lam * t) *
      fullPlaneAnnealedSecondMoment D start t) (Set.Ioi (0 : ℝ)) := by
  let b : ℝ := lam / 2
  have hb : 0 < b := by dsimp [b]; positivity
  let P : ℝ → ℝ := fun t => (2 * t) ^ 2 + 2 * t
  have hP : P =O[atTop] fun t => Real.exp (b * t) := TorusWalk.clockPolynomial_isBigO_exp hb
  have hweightedP : (fun t : ℝ => Real.exp (-lam * t) * P t) =O[atTop]
      fun t => Real.exp (-b * t) := by
    have h := (isBigO_refl (fun t : ℝ => Real.exp (-lam * t)) atTop).mul hP
    apply h.congr
    · intro t; rfl
    · intro t
      rw [← Real.exp_add]
      congr 1
      dsimp [b]
      ring
  have hbound : (fun t : ℝ => Real.exp (-lam * t) *
      fullPlaneAnnealedSecondMoment D start t) =O[atTop]
      fun t => Real.exp (-lam * t) * P t := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hN0 := fullPlaneAnnealedSecondMoment_nonneg D start t
    have hN := fullPlaneAnnealedSecondMoment_le D start t
    rw [TorusWalk.timeCut_of_nonneg ht] at hN
    have hP0 : 0 ≤ P t := by dsimp [P]; positivity
    simp only [one_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg hN0, Real.norm_of_nonneg hP0]
    exact mul_le_mul_of_nonneg_left hN (Real.exp_pos _).le
  apply integrable_of_isBigO_exp_neg hb
  · have hc : Continuous (fun _ : ℝ => lam) := continuous_const
    have he : Continuous (fun t : ℝ => Real.exp (-lam * t)) :=
      (hc.neg.mul continuous_id).rexp
    exact he.continuousOn.mul (continuous_fullPlaneAnnealedSecondMoment D start).continuousOn
  · exact hbound.trans hweightedP

/-- Complete scalar Tauberian input bundle for the genuine full-plane walk.
It contains no asymptotic variance formula and no quenched stationarity claim. -/
theorem fullPlane_tauberian_inputs
    (D : StationaryModel) (start : Lattice) :
    (∀ t : ℝ, 0 ≤ fullPlaneAnnealedSecondMoment D start t) ∧
    (∀ a b : ℝ, IntervalIntegrable (fullPlaneAnnealedSecondMoment D start) volume a b) ∧
    (∀ lam : ℝ, 0 < lam → IntegrableOn
      (fun t : ℝ => Real.exp (-lam * t) * fullPlaneAnnealedSecondMoment D start t)
      (Set.Ioi (0 : ℝ))) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → fullPlaneAnnealedSecondMoment D start t ≤
      2 * fullPlaneAnnealedSecondMoment D start s +
        2 * fullPlaneAnnealedSecondMoment D start (t - s)) ∧
    (∀ (m : ℕ) (t s : ℝ), 0 ≤ t → 0 ≤ s →
      fullPlaneAnnealedSecondMoment D start ((m : ℝ) * t + s) ≤
        2 * (m : ℝ) ^ 2 * fullPlaneAnnealedSecondMoment D start t +
          2 * fullPlaneAnnealedSecondMoment D start s) := by
  exact ⟨fullPlaneAnnealedSecondMoment_nonneg D start,
    intervalIntegrable_fullPlaneAnnealedSecondMoment D start,
    (fun _ hlam => integrableOn_exp_mul_fullPlaneAnnealedSecondMoment D start hlam),
    (fun _ _ hs hst => fullPlaneAnnealedSecondMoment_step D start hs hst),
    (fun m _ _ ht hs => fullPlaneAnnealedSecondMoment_block D start m ht hs)⟩

end
end SquareIce.FullPlaneWalk

#print axioms SquareIce.FullPlaneWalk.continuous_fullPlaneQuenchedSecondMoment
#print axioms SquareIce.FullPlaneWalk.continuous_fullPlaneAnnealedSecondMoment
#print axioms SquareIce.FullPlaneWalk.integrableOn_exp_mul_fullPlaneAnnealedSecondMoment
#print axioms SquareIce.FullPlaneWalk.fullPlane_tauberian_inputs
