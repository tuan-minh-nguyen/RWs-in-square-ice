/-
Clock integration of delayed skeleton stationarity.  This proves the actual
`CylinderPositiveIncrementStationarity` input for the finite-torus walk.
-/
import SquareIce.Probability.DelayedMoments
import SquareIce.Probability.TorusRenewal

noncomputable section
open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open SquareIce SquareIce.Analysis SquareIce.Analysis.FinitePoisson
open SquareIce.Environment

namespace SquareIce.TorusWalk
open Environment Environment.Torus

/-- The clock additive identity is imported from `TorusRenewal`, rather than
introduced again under the same global declaration name. -/

lemma cylinderIncrement_succ_eq_delayed (n : ℕ) [NeZero n]
    (start : Vertex n) {m : ℕ}
    (q : (Fin (m + 1) → ℕ) × (ℕ → Choice)) (k : Fin m) :
    incrementOfPath (finitePathDisplacement n start q) k.succ =
      displacement n start q.2 (countThrough q.1 k.castSucc + q.1 k.succ) -
        displacement n start q.2 (countThrough q.1 k.castSucc) := by
  rw [incrementOfPath_succ]
  unfold finitePathDisplacement
  rw [countThrough_succ]

/-- Product-law expansion of a strictly positive cylinder increment. -/
lemma quenchedCylinderIncrementMoment_succ (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) {m : ℕ}
    (d : Fin (m + 1) → ℝ) (hd : ∀ j, 0 ≤ d j) (k : Fin m) :
    quenchedCylinderIncrementMoment n ω start d hd k.succ =
      ∫ N, ∫ C, sqNorm
        (displacement n start C (countThrough N k.castSucc + N k.succ) -
          displacement n start C (countThrough N k.castSucc))
        ∂skeletonLaw n ω start ∂incrementPoissonLaw d hd := by
  unfold quenchedCylinderIncrementMoment
  rw [finiteJointLaw, MeasureTheory.integral_prod _
    (integrable_cylinderIncrement_sq n ω start d hd k.succ)]
  apply integral_congr_ae
  filter_upwards with N
  apply integral_congr_ae
  filter_upwards with C
  rw [← cylinderIncrement_succ_eq_delayed n start (N, C) k]

lemma quenchedSecondMoment_eq_integral_skeleton_clock (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) {t : ℝ} (ht : 0 ≤ t) :
    quenchedSecondMoment n ω start t =
      ∫ k, skeletonSecondMoment n ω start k ∂Po(clockRate t ht) := by
  simp only [quenchedSecondMoment, timeCut_of_nonneg ht]
  unfold skeletonSecondMoment
  change (∫ z, sqNorm z ∂(jointClockSkeletonLaw n ω start t ht).map
    (fun q => displacement n start q.2 q.1)) = _
  rw [integral_map (measurable_subordinatedDisplacement n start).aemeasurable
    (measurable_of_countable sqNorm).aestronglyMeasurable]
  rw [jointClockSkeletonLaw, integral_prod _
    (integrable_sqNorm_subordinated n ω start t ht)]

lemma integrable_skeletonSecondMoment_clock (n : ℕ) [NeZero n]
    (ω : IceEnvironment n) (start : Vertex n) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun k => skeletonSecondMoment n ω start k) Po(clockRate t ht) := by
  have h := (integrable_sqNorm_subordinated n ω start t ht).integral_prod_left
  simpa only [jointClockSkeletonLaw, skeletonSecondMoment] using h

lemma integral_delayedSecondMoment_eval (n : ℕ) [NeZero n]
    (start : Vertex n) {m : ℕ} (d : Fin m → ℝ) (hd : ∀ j, 0 ≤ d j)
    (j : Fin m) :
    (∫ N, annealedDelayedSkeletonSecondMoment n start 0 (N j)
      ∂incrementPoissonLaw d hd) = annealedSecondMoment n start (d j) := by
  let μ : Fin m → Measure ℕ := fun k => Po(clockRate (d k) (hd k))
  let S : IceEnvironment n → ℕ → ℝ := fun ω k => skeletonSecondMoment n ω start k
  have hzero (k : ℕ) : annealedDelayedSkeletonSecondMoment n start 0 k =
      ∑ ω : IceEnvironment n, (uniformData n).mass ω * S ω k := by
    simp only [annealedDelayedSkeletonSecondMoment, Nat.zero_add, displacement_zero,
      sub_zero, S, skeletonSecondMoment]
  have hmap : (incrementPoissonLaw d hd).map (fun N => N j) =
      Po(clockRate (d j) (hd j)) := by
    exact measurePreserving_eval μ j |>.map_eq
  calc
    (∫ N, annealedDelayedSkeletonSecondMoment n start 0 (N j)
        ∂incrementPoissonLaw d hd) =
      ∫ k, annealedDelayedSkeletonSecondMoment n start 0 k
        ∂(incrementPoissonLaw d hd).map (fun N => N j) := by
      symm
      apply integral_map (measurable_pi_apply j).aemeasurable
      exact (measurable_of_countable _).aestronglyMeasurable
    _ = ∫ k, annealedDelayedSkeletonSecondMoment n start 0 k
        ∂Po(clockRate (d j) (hd j)) := by rw [hmap]
    _ = ∫ k, ∑ ω : IceEnvironment n, (uniformData n).mass ω * S ω k
        ∂Po(clockRate (d j) (hd j)) := by simp_rw [hzero]
    _ = ∑ ω : IceEnvironment n, (uniformData n).mass ω *
        ∫ k, S ω k ∂Po(clockRate (d j) (hd j)) := by
      rw [MeasureTheory.integral_finset_sum Finset.univ]
      · apply Finset.sum_congr rfl
        intro ω _
        exact MeasureTheory.integral_const_mul _ _
      · intro ω _
        exact (integrable_skeletonSecondMoment_clock n ω start (hd j)).const_mul _
    _ = annealedSecondMoment n start (d j) := by
      unfold annealedSecondMoment
      apply Finset.sum_congr rfl
      intro ω _
      dsimp only [S]
      rw [← quenchedSecondMoment_eq_integral_skeleton_clock n ω start (hd j)]

/-- Strictly positive cylinder increments are the independent one-clock mixture
of initial delayed skeleton moments. -/
lemma annealedCylinderIncrementMoment_succ_eq_integral (n : ℕ) [NeZero n]
    (start : Vertex n) {m : ℕ} (d : Fin (m + 1) → ℝ)
    (hd : ∀ j, 0 ≤ d j) (k : Fin m) :
    annealedCylinderIncrementMoment n start d hd k.succ =
      ∫ N, annealedDelayedSkeletonSecondMoment n start 0 (N k.succ)
        ∂incrementPoissonLaw d hd := by
  let F : IceEnvironment n → ((Fin (m + 1) → ℕ) × (ℕ → Choice)) → ℝ := fun ω q =>
    sqNorm (incrementOfPath (finitePathDisplacement n start q) k.succ)
  let B : IceEnvironment n → (Fin (m + 1) → ℕ) → ℝ := fun ω N =>
    ∫ C, F ω (N, C) ∂skeletonLaw n ω start
  have hF (ω : IceEnvironment n) : Integrable (F ω) (finiteJointLaw n ω start d hd) :=
    integrable_cylinderIncrement_sq n ω start d hd k.succ
  have hB (ω : IceEnvironment n) : Integrable (B ω) (incrementPoissonLaw d hd) := by
    have h := (hF ω).integral_prod_left
    simpa only [finiteJointLaw, B] using h
  calc
    annealedCylinderIncrementMoment n start d hd k.succ =
        ∑ ω : IceEnvironment n, (uniformData n).mass ω *
          ∫ N, B ω N ∂incrementPoissonLaw d hd := by
      unfold annealedCylinderIncrementMoment
      apply Finset.sum_congr rfl
      intro ω _
      rw [quenchedCylinderIncrementMoment_succ]
      congr 1
      apply integral_congr_ae
      filter_upwards with N
      unfold B F
      apply integral_congr_ae
      filter_upwards with C
      rw [cylinderIncrement_succ_eq_delayed]
    _ = ∫ N, ∑ ω : IceEnvironment n, (uniformData n).mass ω * B ω N
        ∂incrementPoissonLaw d hd := by
      rw [MeasureTheory.integral_finset_sum Finset.univ]
      · apply Finset.sum_congr rfl
        intro ω _
        exact (MeasureTheory.integral_const_mul _ _).symm
      · intro ω _
        exact (hB ω).const_mul _
    _ = ∫ N, annealedDelayedSkeletonSecondMoment n start
        (countThrough N k.castSucc) (N k.succ) ∂incrementPoissonLaw d hd := by
      apply integral_congr_ae
      filter_upwards with N
      unfold annealedDelayedSkeletonSecondMoment B F
      apply Finset.sum_congr rfl
      intro ω _
      congr 1
      apply integral_congr_ae
      filter_upwards with C
      rw [cylinderIncrement_succ_eq_delayed]
    _ = ∫ N, annealedDelayedSkeletonSecondMoment n start 0 (N k.succ)
        ∂incrementPoissonLaw d hd := by
      apply integral_congr_ae
      filter_upwards with N
      exact annealedDelayedSkeletonSecondMoment_stationarity n start
        (countThrough N k.castSucc) (N k.succ)

/-- The actual positive-increment stationarity input, with no remaining
probabilistic hypothesis. -/
theorem prove_CylinderPositiveIncrementStationarity (n : ℕ) [NeZero n]
    (start : Vertex n) : CylinderPositiveIncrementStationarity n start := by
  intro m d hd j hj
  cases j using Fin.cases with
  | zero => exact (hj rfl).elim
  | succ k =>
      rw [annealedCylinderIncrementMoment_succ_eq_integral]
      exact integral_delayedSecondMoment_eval n start d hd k.succ

/-- The old compatibility hypothesis is now discharged for the constructed walk. -/
theorem actual_cylinderCompatibility (n : ℕ) [NeZero n] (start : Vertex n) :
    CylinderSecondMomentCompatibility n start :=
  cylinderCompatibility_of_positive n start
    (prove_CylinderPositiveIncrementStationarity n start)

/-- Unconditional two-time estimate for the actual finite-torus walk. -/
theorem actual_annealedSecondMoment_step (n : ℕ) [NeZero n] (start : Vertex n)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    annealedSecondMoment n start t ≤
      2 * annealedSecondMoment n start s +
        2 * annealedSecondMoment n start (t - s) :=
  annealedSecondMoment_step_of_positive_increment_stationarity n start
    (prove_CylinderPositiveIncrementStationarity n start) hs hst

/-- Unconditional block estimate for the actual finite-torus walk. -/
theorem actual_annealedSecondMoment_block (n : ℕ) [NeZero n]
    (start : Vertex n) (m : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    annealedSecondMoment n start ((m : ℝ) * t + s) ≤
      2 * (m : ℝ) ^ 2 * annealedSecondMoment n start t +
        2 * annealedSecondMoment n start s :=
  annealedSecondMoment_block_of_positive_increment_stationarity n start
    (prove_CylinderPositiveIncrementStationarity n start) m ht hs

end SquareIce.TorusWalk
