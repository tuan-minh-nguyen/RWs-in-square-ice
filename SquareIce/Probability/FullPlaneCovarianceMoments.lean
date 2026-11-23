/-
Uncentered covariance entries of the actual full-plane continuous-time walk.

The word `covariance` in the module name is shorthand for the second-moment
matrix `E[X Xᵀ]` occurring in `qcov`; no centring is performed. Every entry is
first defined quenched, using the genuine outgoing-edge skeleton and its
independent rate-two Poisson clock, and only afterwards integrated over the
supplied stationary environment law. Scalar `sqNorm` moments alone do not
identify the off-diagonal entry.
-/
import SquareIce.Probability.FullPlaneContinuousMoments

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel
open SquareIce.Environment
open SquareIce.Environment.Torus

set_option maxHeartbeats 800000

/-- One uncentred matrix entry of an integer displacement. -/
def displacementSecondMomentEntry (i j : Axis) (z : Lattice) : ℝ :=
  (displacementCoordinate i z : ℝ) * (displacementCoordinate j z : ℝ)

lemma displacementSecondMomentEntry_comm (i j : Axis) (z : Lattice) :
    displacementSecondMomentEntry i j z = displacementSecondMomentEntry j i z := by
  unfold displacementSecondMomentEntry
  ring

lemma displacementSecondMomentEntry_self (i : Axis) (z : Lattice) :
    displacementSecondMomentEntry i i z = (displacementCoordinate i z : ℝ) ^ 2 := by
  unfold displacementSecondMomentEntry
  ring

lemma displacementSecondMomentEntry_diagonal_sum (z : Lattice) :
    (∑ i : Axis, displacementSecondMomentEntry i i z) = sqNorm z := by
  rw [Fin.sum_univ_two]
  simp only [displacementSecondMomentEntry_self, displacementCoordinate_zero,
    displacementCoordinate_one, sqNorm]

/-- Cauchy--Schwarz in its elementary finite-dimensional form, before any
integration. This also shows why every matrix entry is square integrable if
`sqNorm` is. -/
lemma abs_displacementSecondMomentEntry_le_sqNorm (i j : Axis) (z : Lattice) :
    |displacementSecondMomentEntry i j z| ≤ sqNorm z := by
  rw [abs_le]
  have hi := sq_cast_displacementCoordinate_le_sqNorm i z
  have hj := sq_cast_displacementCoordinate_le_sqNorm j z
  have hplus := sq_nonneg ((displacementCoordinate i z : ℝ) +
    (displacementCoordinate j z : ℝ))
  have hminus := sq_nonneg ((displacementCoordinate i z : ℝ) -
    (displacementCoordinate j z : ℝ))
  unfold displacementSecondMomentEntry
  constructor <;> nlinarith

lemma measurable_displacementSecondMomentEntry (i j : Axis) :
    Measurable (displacementSecondMomentEntry i j) := measurable_of_countable _

/-- The `k`-step quenched second-moment matrix entry. -/
noncomputable def fullPlaneSkeletonSecondMomentEntry
    (ω : Environment) (start : Lattice) (k : ℕ) (i j : Axis) : ℝ :=
  ∫ C, displacementSecondMomentEntry i j (displacement start C k)
    ∂skeletonLaw ω start

lemma abs_skeletonCoordinate_le (i : Axis) (start : Lattice)
    (C : ℕ → Choice) (k : ℕ) :
    |(displacementCoordinate i (displacement start C k) : ℝ)| ≤ (k : ℝ) := by
  apply abs_le_of_sq_le_sq _ (Nat.cast_nonneg _)
  exact (sq_cast_displacementCoordinate_le_sqNorm i _).trans
    (sqNorm_path_le (isUnitStepPath_displacement start C) k)

lemma abs_displacementSecondMomentEntry_path_le (i j : Axis) (start : Lattice)
    (C : ℕ → Choice) (k : ℕ) :
    |displacementSecondMomentEntry i j (displacement start C k)| ≤ (k : ℝ) ^ 2 := by
  exact (abs_displacementSecondMomentEntry_le_sqNorm i j _).trans
    (sqNorm_path_le (isUnitStepPath_displacement start C) k)

lemma integrable_fullPlaneSkeletonSecondMomentEntry_integrand
    (ω : Environment) (start : Lattice) (k : ℕ) (i j : Axis) :
    Integrable (fun C : ℕ → Choice =>
      displacementSecondMomentEntry i j (displacement start C k))
      (skeletonLaw ω start) := by
  apply Integrable.of_bound
    (((measurable_displacementSecondMomentEntry i j).comp
      (measurable_displacement start k)).aestronglyMeasurable) ((k : ℝ) ^ 2)
  filter_upwards with C
  rw [Real.norm_eq_abs]
  exact abs_displacementSecondMomentEntry_path_le i j start C k

lemma abs_fullPlaneSkeletonSecondMomentEntry_le
    (ω : Environment) (start : Lattice) (k : ℕ) (i j : Axis) :
    |fullPlaneSkeletonSecondMomentEntry ω start k i j| ≤ (k : ℝ) ^ 2 := by
  have h := norm_integral_le_of_norm_le_const
    (μ := skeletonLaw ω start) (C := (k : ℝ) ^ 2) (f := fun C : ℕ → Choice =>
      displacementSecondMomentEntry i j (displacement start C k))
  specialize h (by
    filter_upwards with C
    rw [Real.norm_eq_abs]
    exact abs_displacementSecondMomentEntry_path_le i j start C k)
  simpa [Real.norm_eq_abs, fullPlaneSkeletonSecondMomentEntry] using h

lemma measurable_fullPlaneSkeletonSecondMomentEntry (start : Lattice) (k : ℕ) (i j : Axis) :
    Measurable (fun ω : Environment => fullPlaneSkeletonSecondMomentEntry ω start k i j) := by
  have hf : StronglyMeasurable (fun C : ℕ → Choice =>
      displacementSecondMomentEntry i j (displacement start C k)) :=
    (((measurable_displacementSecondMomentEntry i j).comp
      (measurable_displacement start k))).stronglyMeasurable
  exact (hf.integral_kernel (κ := skeletonKernel start)).measurable

/-- The genuine quenched continuous-time entry. `timeCut` is the same
zero-time extension used by `fullPlaneQuenchedSecondMoment`. -/
noncomputable def fullPlaneQuenchedSecondMomentEntry
    (ω : Environment) (start : Lattice) (t : ℝ) (i j : Axis) : ℝ :=
  ∫ z, displacementSecondMomentEntry i j z ∂timeDisplacementLaw ω start
    (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)

lemma integrable_displacementSecondMomentEntry_timeDisplacementLaw
    (ω : Environment) (start : Lattice) (t : ℝ) (i j : Axis) :
    Integrable (displacementSecondMomentEntry i j) (timeDisplacementLaw ω start
      (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)) := by
  apply (integrable_sqNorm_timeDisplacementLaw ω start
    (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)).mono'
    (measurable_displacementSecondMomentEntry i j).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact abs_displacementSecondMomentEntry_le_sqNorm i j z

lemma fullPlaneQuenchedSecondMomentEntry_eq_tsum
    (ω : Environment) (start : Lattice) (t : ℝ) (i j : Axis) :
    fullPlaneQuenchedSecondMomentEntry ω start t i j = ∑' k : ℕ,
      rateTwoPoissonWeight (TorusWalk.timeCut t) k *
        fullPlaneSkeletonSecondMomentEntry ω start k i j := by
  exact integral_timeDisplacementLaw ω start
    (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)
    (displacementSecondMomentEntry i j)
    (integrable_displacementSecondMomentEntry_timeDisplacementLaw ω start t i j)

lemma abs_fullPlaneQuenchedSecondMomentEntry_le
    (ω : Environment) (start : Lattice) (t : ℝ) (i j : Axis) :
    |fullPlaneQuenchedSecondMomentEntry ω start t i j| ≤
      (2 * TorusWalk.timeCut t) ^ 2 + 2 * TorusWalk.timeCut t := by
  rw [← Real.norm_eq_abs]
  calc
    ‖fullPlaneQuenchedSecondMomentEntry ω start t i j‖ ≤
        ∫ z, ‖displacementSecondMomentEntry i j z‖ ∂timeDisplacementLaw ω start
          (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t) := by
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ z, sqNorm z ∂timeDisplacementLaw ω start
          (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t) := by
      apply integral_mono
        (integrable_displacementSecondMomentEntry_timeDisplacementLaw
          ω start t i j).norm (integrable_sqNorm_timeDisplacementLaw _ _ _ _)
      intro z
      change ‖displacementSecondMomentEntry i j z‖ ≤ sqNorm z
      rw [Real.norm_eq_abs]
      exact abs_displacementSecondMomentEntry_le_sqNorm i j z
    _ ≤ (2 * TorusWalk.timeCut t) ^ 2 + 2 * TorusWalk.timeCut t :=
      quenched_sqNorm_le _ _ _ _

lemma fullPlaneQuenchedSecondMomentEntry_comm
    (ω : Environment) (start : Lattice) (t : ℝ) (i j : Axis) :
    fullPlaneQuenchedSecondMomentEntry ω start t i j =
      fullPlaneQuenchedSecondMomentEntry ω start t j i := by
  unfold fullPlaneQuenchedSecondMomentEntry
  apply integral_congr_ae
  filter_upwards with z
  exact displacementSecondMomentEntry_comm i j z

lemma fullPlaneQuenchedSecondMomentEntry_self_nonneg
    (ω : Environment) (start : Lattice) (t : ℝ) (i : Axis) :
    0 ≤ fullPlaneQuenchedSecondMomentEntry ω start t i i := by
  unfold fullPlaneQuenchedSecondMomentEntry
  apply integral_nonneg
  intro z
  rw [displacementSecondMomentEntry_self]
  positivity

lemma fullPlaneQuenchedSecondMomentEntry_trace
    (ω : Environment) (start : Lattice) (t : ℝ) :
    (∑ i : Axis, fullPlaneQuenchedSecondMomentEntry ω start t i i) =
      fullPlaneQuenchedSecondMoment ω start t := by
  rw [Fin.sum_univ_two]
  change fullPlaneQuenchedSecondMomentEntry ω start t 0 0 +
    fullPlaneQuenchedSecondMomentEntry ω start t 1 1 = _
  unfold fullPlaneQuenchedSecondMomentEntry fullPlaneQuenchedSecondMoment
  rw [← integral_add
    (integrable_displacementSecondMomentEntry_timeDisplacementLaw ω start t 0 0)
    (integrable_displacementSecondMomentEntry_timeDisplacementLaw ω start t 1 1)]
  apply integral_congr_ae
  filter_upwards with z
  have h := displacementSecondMomentEntry_diagonal_sum z
  rw [Fin.sum_univ_two] at h
  exact h

lemma measurable_fullPlaneQuenchedSecondMomentEntry (start : Lattice) (t : ℝ) (i j : Axis) :
    Measurable (fun ω : Environment => fullPlaneQuenchedSecondMomentEntry ω start t i j) := by
  simp_rw [fullPlaneQuenchedSecondMomentEntry_eq_tsum]
  exact Measurable.tsum fun k => measurable_const.mul
    (measurable_fullPlaneSkeletonSecondMomentEntry start k i j)

/-- The annealed second-moment matrix entry. This is not a covariance of two
independent environments: the same `ω` is used in each quenched entry. -/
noncomputable def fullPlaneAnnealedSecondMomentEntry
    (D : StationaryModel) (start : Lattice) (t : ℝ) (i j : Axis) : ℝ :=
  ∫ ω, fullPlaneQuenchedSecondMomentEntry ω start t i j ∂D.π

lemma integrable_fullPlaneQuenchedSecondMomentEntry
    (D : StationaryModel) (start : Lattice) (t : ℝ) (i j : Axis) :
    Integrable (fun ω => fullPlaneQuenchedSecondMomentEntry ω start t i j) D.π := by
  let B : ℝ := (2 * TorusWalk.timeCut t) ^ 2 + 2 * TorusWalk.timeCut t
  apply Integrable.of_bound
    (measurable_fullPlaneQuenchedSecondMomentEntry start t i j).aestronglyMeasurable B
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact abs_fullPlaneQuenchedSecondMomentEntry_le ω start t i j

lemma fullPlaneAnnealedSecondMomentEntry_comm
    (D : StationaryModel) (start : Lattice) (t : ℝ) (i j : Axis) :
    fullPlaneAnnealedSecondMomentEntry D start t i j =
      fullPlaneAnnealedSecondMomentEntry D start t j i := by
  unfold fullPlaneAnnealedSecondMomentEntry
  apply integral_congr_ae
  filter_upwards with ω
  exact fullPlaneQuenchedSecondMomentEntry_comm ω start t i j

lemma fullPlaneAnnealedSecondMomentEntry_self_nonneg
    (D : StationaryModel) (start : Lattice) (t : ℝ) (i : Axis) :
    0 ≤ fullPlaneAnnealedSecondMomentEntry D start t i i := by
  unfold fullPlaneAnnealedSecondMomentEntry
  exact integral_nonneg fun ω => fullPlaneQuenchedSecondMomentEntry_self_nonneg ω start t i

lemma fullPlaneAnnealedSecondMomentEntry_trace
    (D : StationaryModel) (start : Lattice) (t : ℝ) :
    (∑ i : Axis, fullPlaneAnnealedSecondMomentEntry D start t i i) =
      fullPlaneAnnealedSecondMoment D start t := by
  rw [Fin.sum_univ_two]
  change fullPlaneAnnealedSecondMomentEntry D start t 0 0 +
    fullPlaneAnnealedSecondMomentEntry D start t 1 1 = _
  unfold fullPlaneAnnealedSecondMomentEntry fullPlaneAnnealedSecondMoment
  rw [← integral_add (integrable_fullPlaneQuenchedSecondMomentEntry D start t 0 0)
    (integrable_fullPlaneQuenchedSecondMomentEntry D start t 1 1)]
  apply integral_congr_ae
  filter_upwards with ω
  have h := fullPlaneQuenchedSecondMomentEntry_trace ω start t
  rw [Fin.sum_univ_two] at h
  exact h

end
end SquareIce.FullPlaneWalk


namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel
open SquareIce.Environment
open SquareIce.Environment.Torus

/-- Skeleton entry after integration over the environment law. -/
noncomputable def fullPlaneAnnealedSkeletonSecondMomentEntry
    (D : StationaryModel) (start : Lattice) (k : ℕ) (i j : Axis) : ℝ :=
  ∫ ω, fullPlaneSkeletonSecondMomentEntry ω start k i j ∂D.π

lemma integrable_fullPlaneSkeletonSecondMomentEntry
    (D : StationaryModel) (start : Lattice) (k : ℕ) (i j : Axis) :
    Integrable (fun ω => fullPlaneSkeletonSecondMomentEntry ω start k i j) D.π := by
  apply Integrable.of_bound
    (measurable_fullPlaneSkeletonSecondMomentEntry start k i j).aestronglyMeasurable
    ((k : ℝ) ^ 2)
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact abs_fullPlaneSkeletonSecondMomentEntry_le ω start k i j

/-- The full annealed matrix entry also has an exact untruncated Poisson
expansion. The `k²` dominant justifies both exchanges, so this is not merely a
finite-clock-cutoff assertion. -/
theorem fullPlaneAnnealedSecondMomentEntry_eq_tsum
    (D : StationaryModel) (start : Lattice) (t : ℝ) (i j : Axis) :
    fullPlaneAnnealedSecondMomentEntry D start t i j = ∑' k : ℕ,
      rateTwoPoissonWeight (TorusWalk.timeCut t) k *
        fullPlaneAnnealedSkeletonSecondMomentEntry D start k i j := by
  let w : ℕ → ℝ := rateTwoPoissonWeight (TorusWalk.timeCut t)
  let f : ℕ → Environment → ℝ := fun k ω => w k *
    fullPlaneSkeletonSecondMomentEntry ω start k i j
  have hw (k : ℕ) : 0 ≤ w k := rateTwoPoissonWeight_nonneg (TorusWalk.timeCut_nonneg t) k
  have hFi (k : ℕ) : Integrable (f k) D.π :=
    (integrable_fullPlaneSkeletonSecondMomentEntry D start k i j).const_mul _
  have hint_norm_bound (k : ℕ) :
      (∫ ω, ‖f k ω‖ ∂D.π) ≤ w k * (k : ℝ) ^ 2 := by
    calc
      _ ≤ ∫ _ω : Environment, w k * (k : ℝ) ^ 2 ∂D.π := by
        apply integral_mono (hFi k).norm (integrable_const _)
        intro ω
        dsimp only [f]
        rw [norm_mul, Real.norm_of_nonneg (hw k), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (abs_fullPlaneSkeletonSecondMomentEntry_le ω start k i j) (hw k)
      _ = w k * (k : ℝ) ^ 2 := by simp
  have hnorms : Summable (fun k : ℕ => ∫ ω, ‖f k ω‖ ∂D.π) := by
    apply Summable.of_nonneg_of_le
      (fun k => integral_nonneg fun ω => norm_nonneg _) hint_norm_bound
    exact (summable_nat_sq_mul_rateTwoPoissonWeight (TorusWalk.timeCut t)).congr
      (fun k => by dsimp [w]; ring)
  calc
    fullPlaneAnnealedSecondMomentEntry D start t i j =
        ∫ ω, ∑' k : ℕ, f k ω ∂D.π := by
      unfold fullPlaneAnnealedSecondMomentEntry
      apply integral_congr_ae
      filter_upwards with ω
      simpa only [f, w] using fullPlaneQuenchedSecondMomentEntry_eq_tsum ω start t i j
    _ = ∑' k : ℕ, ∫ ω, f k ω ∂D.π :=
      (integral_tsum_of_summable_integral_norm hFi hnorms).symm
    _ = _ := by
      apply tsum_congr
      intro k
      dsimp only [f]
      rw [integral_const_mul]
      rfl

/-- Squared displacement in the `e₀ + e₁` direction. -/
def displacementDiagonalSumSq (z : Lattice) : ℝ :=
  ((displacementCoordinate 0 z : ℝ) + (displacementCoordinate 1 z : ℝ)) ^ 2

lemma displacementDiagonalSumSq_le_four_sqNorm (z : Lattice) :
    displacementDiagonalSumSq z ≤ 4 * sqNorm z := by
  have h0 := sq_cast_displacementCoordinate_le_sqNorm (0 : Axis) z
  have h1 := sq_cast_displacementCoordinate_le_sqNorm (1 : Axis) z
  have hm := sq_nonneg ((displacementCoordinate 0 z : ℝ) -
    (displacementCoordinate 1 z : ℝ))
  have hs := sqNorm_nonneg z
  unfold displacementDiagonalSumSq
  nlinarith

lemma displacementDiagonalSumSq_nonneg (z : Lattice) : 0 ≤ displacementDiagonalSumSq z := by
  unfold displacementDiagonalSumSq
  positivity

lemma measurable_displacementDiagonalSumSq : Measurable displacementDiagonalSumSq :=
  measurable_of_countable _

lemma integrable_displacementDiagonalSumSq_timeDisplacementLaw
    (ω : Environment) (start : Lattice) (t : ℝ) :
    Integrable displacementDiagonalSumSq (timeDisplacementLaw ω start
      (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)) := by
  apply ((integrable_sqNorm_timeDisplacementLaw ω start
    (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)).const_mul 4).mono'
    measurable_displacementDiagonalSumSq.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (displacementDiagonalSumSq_nonneg z)]
  exact displacementDiagonalSumSq_le_four_sqNorm z

/-- The quenched second moment in the diagonal `e₀ + e₁` direction. -/
noncomputable def fullPlaneQuenchedDiagonalSumSecondMoment
    (ω : Environment) (start : Lattice) (t : ℝ) : ℝ :=
  ∫ z, displacementDiagonalSumSq z ∂timeDisplacementLaw ω start
    (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)

lemma fullPlaneQuenchedDiagonalSumSecondMoment_nonneg
    (ω : Environment) (start : Lattice) (t : ℝ) :
    0 ≤ fullPlaneQuenchedDiagonalSumSecondMoment ω start t := by
  exact integral_nonneg fun _ => displacementDiagonalSumSq_nonneg _

/-- Exact polarization of the uncentred matrix. No symmetry of the walk or of
`D.π` is used. -/
theorem fullPlaneQuenchedDiagonalSumSecondMoment_polarization
    (ω : Environment) (start : Lattice) (t : ℝ) :
    fullPlaneQuenchedDiagonalSumSecondMoment ω start t =
      fullPlaneQuenchedSecondMomentEntry ω start t 0 0 +
        2 * fullPlaneQuenchedSecondMomentEntry ω start t 0 1 +
        fullPlaneQuenchedSecondMomentEntry ω start t 1 1 := by
  let μ := timeDisplacementLaw ω start (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)
  have h0 := integrable_displacementSecondMomentEntry_timeDisplacementLaw ω start t 0 0
  have h1 := integrable_displacementSecondMomentEntry_timeDisplacementLaw ω start t 0 1
  have h2 := integrable_displacementSecondMomentEntry_timeDisplacementLaw ω start t 1 1
  change (∫ z, displacementDiagonalSumSq z ∂μ) =
    (∫ z, displacementSecondMomentEntry 0 0 z ∂μ) +
      2 * (∫ z, displacementSecondMomentEntry 0 1 z ∂μ) +
      (∫ z, displacementSecondMomentEntry 1 1 z ∂μ)
  calc
    (∫ z, displacementDiagonalSumSq z ∂μ) = ∫ z,
        (displacementSecondMomentEntry 0 0 z +
          2 * displacementSecondMomentEntry 0 1 z) +
          displacementSecondMomentEntry 1 1 z ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      unfold displacementDiagonalSumSq displacementSecondMomentEntry
      ring
    _ = (∫ z, displacementSecondMomentEntry 0 0 z +
          2 * displacementSecondMomentEntry 0 1 z ∂μ) +
          (∫ z, displacementSecondMomentEntry 1 1 z ∂μ) :=
      integral_add (h0.add (h1.const_mul 2)) h2
    _ = _ := by rw [integral_add h0 (h1.const_mul 2), integral_const_mul]

/-- Annealed second moment in the `e₀ + e₁` direction, on the same path. -/
noncomputable def fullPlaneAnnealedDiagonalSumSecondMoment
    (D : StationaryModel) (start : Lattice) (t : ℝ) : ℝ :=
  ∫ ω, fullPlaneQuenchedDiagonalSumSecondMoment ω start t ∂D.π

lemma measurable_fullPlaneQuenchedDiagonalSumSecondMoment (start : Lattice) (t : ℝ) :
    Measurable (fun ω : Environment => fullPlaneQuenchedDiagonalSumSecondMoment ω start t) := by
  simp_rw [fullPlaneQuenchedDiagonalSumSecondMoment_polarization]
  exact ((measurable_fullPlaneQuenchedSecondMomentEntry start t 0 0).add
    (measurable_const.mul (measurable_fullPlaneQuenchedSecondMomentEntry start t 0 1))).add
      (measurable_fullPlaneQuenchedSecondMomentEntry start t 1 1)

lemma abs_fullPlaneQuenchedDiagonalSumSecondMoment_le
    (ω : Environment) (start : Lattice) (t : ℝ) :
    |fullPlaneQuenchedDiagonalSumSecondMoment ω start t| ≤
      4 * ((2 * TorusWalk.timeCut t) ^ 2 + 2 * TorusWalk.timeCut t) := by
  rw [← Real.norm_eq_abs]
  calc
    ‖fullPlaneQuenchedDiagonalSumSecondMoment ω start t‖ ≤
        ∫ z, ‖displacementDiagonalSumSq z‖ ∂timeDisplacementLaw ω start
          (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, 4 * sqNorm z ∂timeDisplacementLaw ω start
          (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t) := by
      apply integral_mono
        (integrable_displacementDiagonalSumSq_timeDisplacementLaw ω start t).norm
        ((integrable_sqNorm_timeDisplacementLaw _ _ _ _).const_mul 4)
      intro z
      change ‖displacementDiagonalSumSq z‖ ≤ 4 * sqNorm z
      rw [Real.norm_of_nonneg (displacementDiagonalSumSq_nonneg z)]
      exact displacementDiagonalSumSq_le_four_sqNorm z
    _ = 4 * ∫ z, sqNorm z ∂timeDisplacementLaw ω start
          (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t) := integral_const_mul _ _
    _ ≤ 4 * ((2 * TorusWalk.timeCut t) ^ 2 + 2 * TorusWalk.timeCut t) :=
      mul_le_mul_of_nonneg_left (quenched_sqNorm_le _ _ _ _) (by norm_num)

lemma integrable_fullPlaneQuenchedDiagonalSumSecondMoment
    (D : StationaryModel) (start : Lattice) (t : ℝ) :
    Integrable (fun ω => fullPlaneQuenchedDiagonalSumSecondMoment ω start t) D.π := by
  let B : ℝ := 4 * ((2 * TorusWalk.timeCut t) ^ 2 + 2 * TorusWalk.timeCut t)
  apply Integrable.of_bound
    (measurable_fullPlaneQuenchedDiagonalSumSecondMoment start t).aestronglyMeasurable B
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact abs_fullPlaneQuenchedDiagonalSumSecondMoment_le ω start t

theorem fullPlaneAnnealedDiagonalSumSecondMoment_polarization
    (D : StationaryModel) (start : Lattice) (t : ℝ) :
    fullPlaneAnnealedDiagonalSumSecondMoment D start t =
      fullPlaneAnnealedSecondMomentEntry D start t 0 0 +
        2 * fullPlaneAnnealedSecondMomentEntry D start t 0 1 +
        fullPlaneAnnealedSecondMomentEntry D start t 1 1 := by
  have h0 := integrable_fullPlaneQuenchedSecondMomentEntry D start t 0 0
  have h1 := integrable_fullPlaneQuenchedSecondMomentEntry D start t 0 1
  have h2 := integrable_fullPlaneQuenchedSecondMomentEntry D start t 1 1
  unfold fullPlaneAnnealedDiagonalSumSecondMoment fullPlaneAnnealedSecondMomentEntry
  calc
    _ = ∫ ω, (fullPlaneQuenchedSecondMomentEntry ω start t 0 0 +
        2 * fullPlaneQuenchedSecondMomentEntry ω start t 0 1) +
        fullPlaneQuenchedSecondMomentEntry ω start t 1 1 ∂D.π := by
      apply integral_congr_ae
      filter_upwards with ω
      exact fullPlaneQuenchedDiagonalSumSecondMoment_polarization ω start t
    _ = (∫ ω, fullPlaneQuenchedSecondMomentEntry ω start t 0 0 +
        2 * fullPlaneQuenchedSecondMomentEntry ω start t 0 1 ∂D.π) +
        (∫ ω, fullPlaneQuenchedSecondMomentEntry ω start t 1 1 ∂D.π) :=
      integral_add (h0.add (h1.const_mul 2)) h2
    _ = _ := by rw [integral_add h0 (h1.const_mul 2), integral_const_mul]

/-- Entry of the annealed matrix after the literal `a⁻¹ ^ 2` normalization used in
`qcov`. No scale positivity is needed for this algebraic definition. -/
def normalizedFullPlaneAnnealedSecondMomentEntry
    (D : StationaryModel) (start : Lattice) (a t : ℝ) (i j : Axis) : ℝ :=
  a⁻¹ ^ 2 * fullPlaneAnnealedSecondMomentEntry D start t i j

/-- The two axis moments and the diagonal moment determine the off-diagonal
limit by polarization. Thus isotropy is a three-scalar condition, not an extra
assumption that an unknown matrix already converges entrywise. -/
theorem tendsto_normalized_offDiagonal_of_axis_and_diagonalSum
    {ι : Type*} {l : Filter ι} (D : StationaryModel) (start : Lattice)
    (a T : ι → ℝ)
    (h0 : Tendsto (fun n => normalizedFullPlaneAnnealedSecondMomentEntry
      D start (a n) (T n) 0 0) l (𝓝 1))
    (h1 : Tendsto (fun n => normalizedFullPlaneAnnealedSecondMomentEntry
      D start (a n) (T n) 1 1) l (𝓝 1))
    (hdiag : Tendsto (fun n => (a n)⁻¹ ^ 2 *
      fullPlaneAnnealedDiagonalSumSecondMoment D start (T n)) l (𝓝 2)) :
    Tendsto (fun n => normalizedFullPlaneAnnealedSecondMomentEntry
      D start (a n) (T n) 0 1) l (𝓝 0) := by
  have hoff (n : ι) : normalizedFullPlaneAnnealedSecondMomentEntry
      D start (a n) (T n) 0 1 =
      ((a n)⁻¹ ^ 2 * fullPlaneAnnealedDiagonalSumSecondMoment D start (T n) -
        normalizedFullPlaneAnnealedSecondMomentEntry D start (a n) (T n) 0 0 -
        normalizedFullPlaneAnnealedSecondMomentEntry D start (a n) (T n) 1 1) / 2 := by
    have hp := fullPlaneAnnealedDiagonalSumSecondMoment_polarization D start (T n)
    unfold normalizedFullPlaneAnnealedSecondMomentEntry
    linear_combination (-(a n)⁻¹ ^ 2 / 2) * hp
  simp_rw [hoff]
  convert ((hdiag.sub h0).sub h1).div_const 2 using 1 <;> norm_num

/-- All four entries of the normalized uncentred matrix converge to `I₂` from
the three directional limits. The remaining `0,1` and `1,0` premises needed by
`qcov` are therefore discharged simultaneously; no independent off-diagonal
vanishing premise is hidden. -/
theorem tendsto_normalizedSecondMomentEntry_identity_of_axis_and_diagonalSum
    {ι : Type*} {l : Filter ι} (D : StationaryModel) (start : Lattice)
    (a T : ι → ℝ)
    (h0 : Tendsto (fun n => normalizedFullPlaneAnnealedSecondMomentEntry
      D start (a n) (T n) 0 0) l (𝓝 1))
    (h1 : Tendsto (fun n => normalizedFullPlaneAnnealedSecondMomentEntry
      D start (a n) (T n) 1 1) l (𝓝 1))
    (hdiag : Tendsto (fun n => (a n)⁻¹ ^ 2 *
      fullPlaneAnnealedDiagonalSumSecondMoment D start (T n)) l (𝓝 2))
    (i j : Axis) :
    Tendsto (fun n => normalizedFullPlaneAnnealedSecondMomentEntry
      D start (a n) (T n) i j) l (𝓝 (if i = j then 1 else 0)) := by
  have h01 := tendsto_normalized_offDiagonal_of_axis_and_diagonalSum D start a T h0 h1 hdiag
  fin_cases i <;> fin_cases j
  · simpa using h0
  · simpa using h01
  · have heq : (fun n => normalizedFullPlaneAnnealedSecondMomentEntry
        D start (a n) (T n) 1 0) = (fun n =>
        normalizedFullPlaneAnnealedSecondMomentEntry D start (a n) (T n) 0 1) := by
      funext n
      unfold normalizedFullPlaneAnnealedSecondMomentEntry
      rw [fullPlaneAnnealedSecondMomentEntry_comm]
    change Tendsto (fun n => normalizedFullPlaneAnnealedSecondMomentEntry
      D start (a n) (T n) 1 0) l (𝓝 (if (1 : Axis) = 0 then 1 else 0))
    rw [heq]
    simpa using h01
  · simpa using h1

end
end SquareIce.FullPlaneWalk
