/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ChangingFieldWhittIntervalSup

/-!
# Sharp two-axis interval-supremum control

The new pointwise ingredient is stronger than adding the two vector-majorant
estimates: the squares of the separate coordinate maxima are controlled by the
separate scalar fourth-jump sums, whose total is at most the Euclidean
fourth-jump energy.  Consequently the sum of the two maxima has the sharp
factor `2`, rather than `4`, in its second-moment bound.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

set_option maxHeartbeats 1000000

namespace SquareIce.FullPlaneWalk.ChangingFieldWhittPlanarIntervalSup

open InfiniteVolume
open InfiniteVolume.StationaryModel
open RealizedTrajectory RealizedTrajectory.Canonical
open SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump
open SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump
open SquareIce.FullPlaneWalk.WhittCoordinateJump
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
open SquareIce.FullPlaneWalk.ChangingFieldMaximalJump
open SquareIce.FullPlaneWalk.ChangingFieldRealPathMaxJump
open SquareIce.FullPlaneWalk.ChangingFieldWhittIntervalSup
open SquareIce.FullPlaneWalk.QuenchedChangingField
open SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

/-- Two coordinatewise finite maxima of squared jumps of a planar sequence. -/
noncomputable def planarFiniteMaxSquaredJump
    (v : ℕ → WithLp 2 (ℝ × ℝ)) (N : ℕ) : ℝ :=
  ∑ i : Axis, ((Finset.range N).sup fun k =>
    ‖planarCoordinate i (v k)‖₊ ^ 2 : ℝ≥0)

/-- The full Euclidean fourth-jump energy of a finite planar sequence. -/
noncomputable def planarFiniteFourthJumpEnergy
    (v : ℕ → WithLp 2 (ℝ × ℝ)) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, ‖v k‖ ^ 4

private lemma coordinateFiniteMaxSquaredJump_sq_le
    (v : ℕ → WithLp 2 (ℝ × ℝ)) (N : ℕ) (i : Axis) :
    (((Finset.range N).sup fun k => ‖planarCoordinate i (v k)‖₊ ^ 2 : ℝ≥0) : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.range N, (planarCoordinate i (v k)) ^ 4 := by
  by_cases hN : N = 0
  · simp [hN]
  have hne : (Finset.range N).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN)⟩
  obtain ⟨k, hk, hsup⟩ := (Finset.range N).exists_mem_eq_sup hne
    (fun k => ‖planarCoordinate i (v k)‖₊ ^ 2)
  rw [hsup]
  simp only [NNReal.coe_pow, coe_nnnorm]
  rw [Real.norm_eq_abs, sq_abs]
  have hsingle := Finset.single_le_sum
    (f := fun k => (planarCoordinate i (v k)) ^ 4)
    (fun j _ => by positivity) hk
  simpa only [← pow_mul, Nat.reduceMul] using hsingle

private lemma planarCoordinate_zero (v : WithLp 2 (ℝ × ℝ)) :
    planarCoordinate 0 v = v.ofLp.1 := rfl

private lemma planarCoordinate_one (v : WithLp 2 (ℝ × ℝ)) :
    planarCoordinate 1 v = v.ofLp.2 := rfl

private lemma coordinate_fourth_sum_le_norm_fourth (v : WithLp 2 (ℝ × ℝ)) :
    (∑ i : Axis, (planarCoordinate i v) ^ 4) ≤ ‖v‖ ^ 4 := by
  rw [Fin.sum_univ_two, planarCoordinate_zero, planarCoordinate_one,
    show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring, WithLp.prod_norm_sq_eq_of_L2,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  change v.ofLp.1 ^ 4 + v.ofLp.2 ^ 4 ≤
    (v.ofLp.1 ^ 2 + v.ofLp.2 ^ 2) ^ 2
  nlinarith [sq_nonneg (v.ofLp.1 * v.ofLp.2)]

/-- **Sharp two-axis finite-second-moment bound.**  Separate horizontal and
vertical maxima are retained; their maxima need not occur at the same jump. -/
theorem planarFiniteMaxSquaredJump_sq_le_two_energy
    (v : ℕ → WithLp 2 (ℝ × ℝ)) (N : ℕ) :
    (planarFiniteMaxSquaredJump v N) ^ 2 ≤
      2 * planarFiniteFourthJumpEnergy v N := by
  let m : Axis → ℝ := fun i => ((Finset.range N).sup fun k =>
    ‖planarCoordinate i (v k)‖₊ ^ 2 : ℝ≥0)
  have hm (i : Axis) : m i ^ 2 ≤ ∑ k ∈ Finset.range N, (planarCoordinate i (v k)) ^ 4 :=
    coordinateFiniteMaxSquaredJump_sq_le v N i
  have hsum : ∑ i : Axis, m i ^ 2 ≤ planarFiniteFourthJumpEnergy v N := by
    calc
      ∑ i : Axis, m i ^ 2 ≤ ∑ i : Axis, ∑ k ∈ Finset.range N,
          (planarCoordinate i (v k)) ^ 4 := Finset.sum_le_sum fun i _ => hm i
      _ = ∑ k ∈ Finset.range N, ∑ i : Axis, (planarCoordinate i (v k)) ^ 4 := by
        rw [Finset.sum_comm]
      _ ≤ ∑ k ∈ Finset.range N, ‖v k‖ ^ 4 := by
        exact Finset.sum_le_sum fun k _ => coordinate_fourth_sum_le_norm_fourth (v k)
      _ = planarFiniteFourthJumpEnergy v N := rfl
  change (∑ i : Axis, m i) ^ 2 ≤ 2 * planarFiniteFourthJumpEnergy v N
  rw [Fin.sum_univ_two]
  calc
    (m 0 + m 1) ^ 2 ≤ 2 * (m 0 ^ 2 + m 1 ^ 2) := by
      nlinarith [sq_nonneg (m 0 - m 1)]
    _ = 2 * ∑ i : Axis, m i ^ 2 := by rw [Fin.sum_univ_two]
    _ ≤ 2 * planarFiniteFourthJumpEnergy v N := mul_le_mul_of_nonneg_left hsum (by norm_num)

/-- The summed coordinate maximum on the actual corrected skeleton. -/
noncomputable def maxSquaredPlanarJump
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (q : ℕ × (ℕ → Choice)) : ℝ :=
  ∑ i : Axis, maxSquaredCoordinateJump u ω start q i

/-- The summed coordinate maximum with the same inverse-square normalization
as both existing coordinate statistics. -/
noncomputable def canonicalNormalizedMaxSquaredPlanarJump
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t a : ℝ)
    (z : RateTwoClockSpace × (ℕ → Choice)) : ℝ :=
  ∑ i : Axis, canonicalNormalizedMaxSquaredCoordinateJump u ω start t a z i

private lemma maxSquaredPlanarJump_eq_finite
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (q : ℕ × (ℕ → Choice)) :
    maxSquaredPlanarJump u ω start q =
      planarFiniteMaxSquaredJump (correctedSkeletonJump u ω start q.2) q.1 := rfl

/-- Exact corrected-skeleton form of the sharp planar bound. -/
theorem maxSquaredPlanarJump_sq_le_two_energy
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (q : ℕ × (ℕ → Choice)) :
    (maxSquaredPlanarJump u ω start q) ^ 2 ≤
      2 * correctedFourthJumpEnergy u ω start q := by
  rw [maxSquaredPlanarJump_eq_finite]
  exact planarFiniteMaxSquaredJump_sq_le_two_energy _ _

/-- Normalization preserves the sharp planar bound, including the usual
inverse-zero convention when `a = 0`. -/
theorem canonicalNormalizedMaxSquaredPlanarJump_sq_le_two_energy
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t a : ℝ)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    (canonicalNormalizedMaxSquaredPlanarJump u ω start t a z) ^ 2 ≤
      2 * canonicalNormalizedCorrectedFourthJumpEnergy u ω start t a z := by
  have h := maxSquaredPlanarJump_sq_le_two_energy u ω start (countSkeletonAt realCount t z)
  unfold canonicalNormalizedMaxSquaredPlanarJump
    canonicalNormalizedMaxSquaredCoordinateJump canonicalNormalizedCorrectedFourthJumpEnergy
  rw [← Finset.sum_div]
  change (maxSquaredPlanarJump u ω start (countSkeletonAt realCount t z) / a ^ 2) ^ 2 ≤
    2 * (correctedFourthJumpEnergy u ω start (countSkeletonAt realCount t z) / a ^ 4)
  rw [div_pow, show (a ^ 2) ^ 2 = a ^ 4 by ring, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by positivity)

private lemma measurable_planarCoordinate_planar (i : Axis) :
    Measurable (planarCoordinate i) := by
  fin_cases i
  · change Measurable (fun x : WithLp 2 (ℝ × ℝ) => x.fst)
    exact (WithLp.continuous_fst (p := (2 : ℝ≥0∞)) (α := ℝ) (β := ℝ)).measurable
  · change Measurable (fun x : WithLp 2 (ℝ × ℝ) => x.snd)
    exact (WithLp.continuous_snd (p := (2 : ℝ≥0∞)) (α := ℝ) (β := ℝ)).measurable

private lemma measurable_maxSquaredCoordinateJump_planar
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) (i : Axis) :
    Measurable (fun q => maxSquaredCoordinateJump u ω start q i) := by
  let F : (ℕ → Choice) → ℕ → ℝ≥0 := fun C n =>
    (Finset.range n).sup fun k =>
      ‖planarCoordinate i (correctedSkeletonJump u ω start C k)‖₊ ^ 2
  have hF : Measurable F := measurable_pi_lambda _ (fun n => by
    apply measurable_finset_sup_nnreal
    intro k _hk
    exact ((measurable_planarCoordinate_planar i).comp
      (measurable_correctedSkeletonJump hu ω start k)).nnnorm.pow_const 2)
  change Measurable (fun q : ℕ × (ℕ → Choice) => (F q.2 q.1 : ℝ))
  exact measurable_subtype_coe.comp (measurable_nat_eval.comp
    (measurable_fst.prodMk (hF.comp measurable_snd)))

private lemma measurable_canonicalNormalizedMaxSquaredCoordinateJump_planar
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) (t a : ℝ) (i : Axis) :
    Measurable (fun z => canonicalNormalizedMaxSquaredCoordinateJump u ω start t a z i) := by
  exact ((measurable_maxSquaredCoordinateJump_planar hu ω start i).comp
    (measurable_countSkeletonAt realCount t (measurable_realCount t))).div_const _

/-- Measurability of the actual normalized skeleton aggregate. -/
lemma measurable_canonicalNormalizedMaxSquaredPlanarJump
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (ω : Environment) (start : Lattice) (t a : ℝ) :
    Measurable (canonicalNormalizedMaxSquaredPlanarJump u ω start t a) := by
  apply Finset.measurable_sum
  intro i _hi
  exact measurable_canonicalNormalizedMaxSquaredCoordinateJump_planar hu ω start t a i

private lemma measurable_maxSquaredCoordinateJump_joint_planar
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (start : Lattice) (i : Axis) :
    Measurable (fun z : Environment × (ℕ × (ℕ → Choice)) =>
      maxSquaredCoordinateJump u z.1 start z.2 i) := by
  let F : (Environment × (ℕ → Choice)) → ℕ → ℝ≥0 := fun z n =>
    (Finset.range n).sup fun k =>
      ‖planarCoordinate i (correctedSkeletonJump u z.1 start z.2 k)‖₊ ^ 2
  have hF : Measurable F := measurable_pi_lambda _ (fun n => by
    apply measurable_finset_sup_nnreal
    intro k _hk
    exact ((measurable_planarCoordinate_planar i).comp
      (measurable_correctedSkeletonJump_joint hu start k)).nnnorm.pow_const 2)
  change Measurable (fun z : Environment × (ℕ × (ℕ → Choice)) =>
    (F (z.1, z.2.2) z.2.1 : ℝ))
  exact measurable_subtype_coe.comp (measurable_nat_eval.comp
    ((measurable_fst.comp measurable_snd).prodMk
      (hF.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))

private lemma measurable_canonicalNormalizedMaxSquaredCoordinateJump_joint_planar
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (start : Lattice) (t a : ℝ) (i : Axis) :
    Measurable (fun z : Environment × (RateTwoClockSpace × (ℕ → Choice)) =>
      canonicalNormalizedMaxSquaredCoordinateJump u z.1 start t a z.2 i) := by
  exact ((measurable_maxSquaredCoordinateJump_joint_planar hu start i).comp
    (measurable_fst.prodMk
      ((measurable_countSkeletonAt realCount t (measurable_realCount t)).comp
        measurable_snd))).div_const _

private lemma measurable_canonicalNormalizedMaxSquaredPlanarJump_joint
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    (start : Lattice) (t a : ℝ) :
    Measurable (fun z : Environment × (RateTwoClockSpace × (ℕ → Choice)) =>
      canonicalNormalizedMaxSquaredPlanarJump u z.1 start t a z.2) := by
  apply Finset.measurable_sum
  intro i _hi
  exact measurable_canonicalNormalizedMaxSquaredCoordinateJump_joint_planar hu start t a i

/-- The normalized skeleton aggregate is nonnegative. -/
lemma canonicalNormalizedMaxSquaredPlanarJump_nonneg
    (u : Environment → WithLp 2 (ℝ × ℝ))
    (ω : Environment) (start : Lattice) (t a : ℝ)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    0 ≤ canonicalNormalizedMaxSquaredPlanarJump u ω start t a z := by
  unfold canonicalNormalizedMaxSquaredPlanarJump
    canonicalNormalizedMaxSquaredCoordinateJump
  apply Finset.sum_nonneg
  intro i _hi
  exact div_nonneg (NNReal.coe_nonneg _) (sq_nonneg a)

/-- The sum of the two pathwise bounded-positive-interval squared-jump suprema.
Both suprema are taken before either integral. -/
noncomputable def realPathPlanarSquaredJumpIntervalSup
    (X : Axis → ℝ≥0 → ℝ) (q : ℝ≥0) : ℝ :=
  ∑ i : Axis, realPathSquaredJumpIntervalSup (X i) q

/-- The annealed expectation of the summed pathwise interval suprema. -/
noncomputable def annealedRealPathPlanarSquaredJumpIntervalSup
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ))
    (H : ℝ → WithLp 2 (ℝ × ℝ)) (T a : ℝ) (start : Lattice)
    (q : ℝ≥0) : ℝ :=
  ∫ ω, ∫ z, realPathPlanarSquaredJumpIntervalSup
    (fun i => normalizedAcceleratedCorrectedRealPath u H T a ω start z i) q
    ∂independentQuenchedLaw ω start ∂D.π

/-- The exact endpoint-arrival identity holds separately on both axes and
therefore for their sum, with the same raw endpoint `T*q` and normalization. -/
theorem realPathPlanarSquaredJumpIntervalSup_normalizedAcceleratedCorrectedRealPath_eq
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) {q : ℝ≥0} (hq : 0 < q) :
    realPathPlanarSquaredJumpIntervalSup
      (fun i => normalizedAcceleratedCorrectedRealPath u H T a ω start z i) q =
    ∑ i : Axis, canonicalNormalizedContinuousMaxSquaredCoordinateJump
      u ω start (T * (q : ℝ)) a z i := by
  unfold realPathPlanarSquaredJumpIntervalSup
  apply Finset.sum_congr rfl
  intro i _hi
  exact realPathSquaredJumpIntervalSup_normalizedAcceleratedCorrectedRealPath_eq
    u hH hT a ω start z i hq

/-- Both pathwise interval suprema, and hence their planar sum, are
nonnegative at every positive horizon. -/
lemma realPathPlanarSquaredJumpIntervalSup_normalizedAcceleratedCorrectedRealPath_nonneg
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) {q : ℝ≥0} (hq : 0 < q) :
    0 ≤ realPathPlanarSquaredJumpIntervalSup
      (fun i => normalizedAcceleratedCorrectedRealPath u H T a ω start z i) q := by
  rw [realPathPlanarSquaredJumpIntervalSup_normalizedAcceleratedCorrectedRealPath_eq
    u hH hT a ω start z hq]
  exact Finset.sum_nonneg fun i _ =>
    canonicalNormalizedContinuousMaxSquaredCoordinateJump_nonneg
      u ω start (T * (q : ℝ)) a z i

private lemma ae_realPathPlanarSquaredJumpIntervalSup_eq_skeleton
    (u : Environment → WithLp 2 (ℝ × ℝ)) {H : ℝ → WithLp 2 (ℝ × ℝ)}
    (hH : Continuous H) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (ω : Environment) (start : Lattice) {q : ℝ≥0} (hq : 0 < q) :
    (fun z => realPathPlanarSquaredJumpIntervalSup
      (fun i => normalizedAcceleratedCorrectedRealPath u H T a ω start z i) q) =ᵐ[
      independentQuenchedLaw ω start]
    (fun z => canonicalNormalizedMaxSquaredPlanarJump
      u ω start (T * (q : ℝ)) a z) := by
  have hcoord : ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ i : Axis,
      canonicalNormalizedContinuousMaxSquaredCoordinateJump
        u ω start (T * (q : ℝ)) a z i =
      canonicalNormalizedMaxSquaredCoordinateJump
        u ω start (T * (q : ℝ)) a z i := by
    exact ae_all_iff.2 fun i =>
      ae_canonicalNormalizedContinuousMaxSquaredCoordinateJump_eq_skeleton
        u ω start (T * (q : ℝ)) a i
  filter_upwards [hcoord] with z hz
  rw [realPathPlanarSquaredJumpIntervalSup_normalizedAcceleratedCorrectedRealPath_eq
    u hH hT a ω start z hq]
  unfold canonicalNormalizedMaxSquaredPlanarJump
  exact Finset.sum_congr rfl fun i _ => hz i

/-- **Quenched two-axis expected-supremum bound.**  The sharp factor `2`
comes from the separate scalar fourth-jump sums, not from applying the vector
maximum estimate twice. -/
theorem integrable_and_integral_realPathPlanarSquaredJumpIntervalSup_le_sqrt
    {u : Environment → WithLp 2 (ℝ × ℝ)} (hu : Measurable u)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    {H : ℝ → WithLp 2 (ℝ × ℝ)} (hH : Continuous H)
    {T : ℝ} (hT : 0 < T) (a : ℝ) (ω : Environment) (start : Lattice)
    {q : ℝ≥0} (hq : 0 < q) :
    Integrable (fun z => realPathPlanarSquaredJumpIntervalSup
      (fun i => normalizedAcceleratedCorrectedRealPath u H T a ω start z i) q)
      (independentQuenchedLaw ω start) ∧
    (∫ z, realPathPlanarSquaredJumpIntervalSup
      (fun i => normalizedAcceleratedCorrectedRealPath u H T a ω start z i) q
      ∂independentQuenchedLaw ω start) ≤
    Real.sqrt (2 * (fullPlaneQuenchedCorrectedFourthJumpMoment
      u ω start (T * (q : ℝ)) / a ^ 4)) := by
  let P := independentQuenchedLaw ω start
  let M : (RateTwoClockSpace × (ℕ → Choice)) → ℝ := fun z =>
    canonicalNormalizedMaxSquaredPlanarJump u ω start (T * (q : ℝ)) a z
  let E : (RateTwoClockSpace × (ℕ → Choice)) → ℝ := fun z =>
    2 * canonicalNormalizedCorrectedFourthJumpEnergy u ω start (T * (q : ℝ)) a z
  have ht : 0 ≤ T * (q : ℝ) := mul_nonneg hT.le q.2
  have hcorr : Integrable (fun q : ℕ × (ℕ → Choice) =>
      correctorFourthJumpEnergy u ω start q)
      (jointClockSkeletonLaw ω start (TorusWalk.timeCut (T * (q : ℝ)))
        (TorusWalk.timeCut_nonneg (T * (q : ℝ)))) :=
    integrable_correctorFourthJumpEnergy_of_bounded hu hB hbound ω start (T * (q : ℝ))
  have hEint : Integrable E P := by
    exact (integrable_canonicalNormalizedCorrectedFourthJumpEnergy_of_corrector
      hu ω start (T * (q : ℝ)) a ht hcorr).const_mul 2
  have hgen := integrable_and_integral_le_sqrt_of_sq_le P
    (measurable_canonicalNormalizedMaxSquaredPlanarJump hu ω start (T * (q : ℝ)) a)
    (canonicalNormalizedMaxSquaredPlanarJump_nonneg u ω start (T * (q : ℝ)) a)
    hEint (canonicalNormalizedMaxSquaredPlanarJump_sq_le_two_energy
      u ω start (T * (q : ℝ)) a)
  have hpath := ae_realPathPlanarSquaredJumpIntervalSup_eq_skeleton
    u hH hT a ω start hq
  refine ⟨hgen.1.congr hpath.symm, ?_⟩
  rw [integral_congr_ae hpath]
  calc
    (∫ z, M z ∂P) ≤ Real.sqrt (∫ z, E z ∂P) := hgen.2
    _ = Real.sqrt (2 * (fullPlaneQuenchedCorrectedFourthJumpMoment
        u ω start (T * (q : ℝ)) / a ^ 4)) := by
      congr 1
      simp only [E, integral_const_mul]
      rw [integral_canonicalNormalizedCorrectedFourthJumpEnergy
        hu ω start (T * (q : ℝ)) a ht]

/-- **Annealed two-axis expected-supremum bound.**  Both coordinate pathwise
suprema precede both integrals; the same `T*q` and `a` occur on both axes. -/
theorem integrable_and_annealedRealPathPlanarSquaredJumpIntervalSup_le_sqrt
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    (hu : Measurable u) {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    {H : ℝ → WithLp 2 (ℝ × ℝ)} (hH : Continuous H)
    {T : ℝ} (hT : 0 < T) (a : ℝ) (start : Lattice) {q : ℝ≥0} (hq : 0 < q) :
    Integrable (fun ω => ∫ z, realPathPlanarSquaredJumpIntervalSup
      (fun i => normalizedAcceleratedCorrectedRealPath u H T a ω start z i) q
      ∂independentQuenchedLaw ω start) D.π ∧
    annealedRealPathPlanarSquaredJumpIntervalSup D u H T a start q ≤
    Real.sqrt (2 * (fullPlaneAnnealedCorrectedFourthJumpMoment
      D u start (T * (q : ℝ)) / a ^ 4)) := by
  let M : Environment → ℝ := fun ω => ∫ z,
    canonicalNormalizedMaxSquaredPlanarJump u ω start (T * (q : ℝ)) a z
    ∂independentQuenchedLaw ω start
  let A : Environment → ℝ := fun ω => ∫ z, realPathPlanarSquaredJumpIntervalSup
    (fun i => normalizedAcceleratedCorrectedRealPath u H T a ω start z i) q
    ∂independentQuenchedLaw ω start
  let E : Environment → ℝ := fun ω =>
    2 * (fullPlaneQuenchedCorrectedFourthJumpMoment u ω start (T * (q : ℝ)) / a ^ 4)
  have hAM (ω : Environment) : A ω = M ω := by
    exact integral_congr_ae (ae_realPathPlanarSquaredJumpIntervalSup_eq_skeleton
      u hH hT a ω start hq)
  have hM : Measurable M := by
    have h := (measurable_canonicalNormalizedMaxSquaredPlanarJump_joint
      hu start (T * (q : ℝ)) a).stronglyMeasurable
      |>.integral_kernel_prod_right' (κ := quenchedClockSkeletonKernel start)
    simpa only [M, quenchedClockSkeletonKernel_apply] using h.measurable
  have hM0 (ω : Environment) : 0 ≤ M ω := by
    exact integral_nonneg (canonicalNormalizedMaxSquaredPlanarJump_nonneg
      u ω start (T * (q : ℝ)) a)
  have hE : Integrable E D.π := by
    exact (integrable_fullPlaneQuenchedCorrectedFourthJumpMoment
      D hu hB hbound start (T * (q : ℝ))).div_const _ |>.const_mul 2
  have hsq (ω : Environment) : M ω ^ 2 ≤ E ω := by
    have hinner := (integrable_and_integral_realPathPlanarSquaredJumpIntervalSup_le_sqrt
      hu hB hbound hH hT a ω start hq).2
    change A ω ≤ Real.sqrt (E ω) at hinner
    rw [hAM ω] at hinner
    have hE0 : 0 ≤ E ω := by
      exact mul_nonneg (by norm_num) (div_nonneg
        (fullPlaneQuenchedCorrectedFourthJumpMoment_nonneg u ω start (T * (q : ℝ)))
        (by positivity))
    calc
      M ω ^ 2 ≤ (Real.sqrt (E ω)) ^ 2 := pow_le_pow_left₀ (hM0 ω) hinner 2
      _ = E ω := Real.sq_sqrt hE0
  have hgen := integrable_and_integral_le_sqrt_of_sq_le D.π hM hM0 hE hsq
  have hAint : Integrable A D.π := hgen.1.congr (ae_of_all _ fun ω => (hAM ω).symm)
  refine ⟨hAint, ?_⟩
  change (∫ ω, A ω ∂D.π) ≤ Real.sqrt (2 *
    (fullPlaneAnnealedCorrectedFourthJumpMoment D u start (T * (q : ℝ)) / a ^ 4))
  rw [show A = M from funext hAM]
  calc
    (∫ ω, M ω ∂D.π) ≤ Real.sqrt (∫ ω, E ω ∂D.π) := hgen.2
    _ = Real.sqrt (2 * (fullPlaneAnnealedCorrectedFourthJumpMoment
        D u start (T * (q : ℝ)) / a ^ 4)) := by
      congr 1
      simp only [E, integral_const_mul]
      congr 1
      simpa only [fullPlaneAnnealedCorrectedFourthJumpMoment] using
        (integral_div (μ := D.π) (a ^ 4) (fun ω =>
          fullPlaneQuenchedCorrectedFourthJumpMoment u ω start (T * (q : ℝ))))

lemma annealedRealPathPlanarSquaredJumpIntervalSup_nonneg
    (D : StationaryModel) {u : Environment → WithLp 2 (ℝ × ℝ)}
    {H : ℝ → WithLp 2 (ℝ × ℝ)} (hH : Continuous H)
    {T : ℝ} (hT : 0 < T) (a : ℝ) (start : Lattice) {q : ℝ≥0} (hq : 0 < q) :
    0 ≤ annealedRealPathPlanarSquaredJumpIntervalSup D u H T a start q := by
  exact integral_nonneg fun ω => integral_nonneg fun z =>
    realPathPlanarSquaredJumpIntervalSup_normalizedAcceleratedCorrectedRealPath_nonneg
      u hH hT a ω start z hq

/-- Vanishing normalized fourth-jump moments control the summed two-axis
expected interval suprema. -/
theorem tendsto_annealedRealPathPlanarSquaredJumpIntervalSup_of_tendsto_moment
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (H : ℕ → ℝ → WithLp 2 (ℝ × ℝ)) (T a : ℕ → ℝ)
    (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n)
    (hT : ∀ n, 0 < T n) (hH : ∀ n, Continuous (H n)) (start : Lattice)
    {q : ℝ≥0} (hq : 0 < q)
    (hmoment : Tendsto (fun n => fullPlaneAnnealedCorrectedFourthJumpMoment
      D (U n) start (T n * (q : ℝ)) / a n ^ 4) atTop (𝓝 0)) :
    Tendsto (fun n => annealedRealPathPlanarSquaredJumpIntervalSup
      D (U n) (H n) (T n) (a n) start q) atTop (𝓝 0) := by
  apply squeeze_zero
  · intro n
    exact annealedRealPathPlanarSquaredJumpIntervalSup_nonneg
      D (hH n) (hT n) (a n) start hq
  · intro n
    exact (integrable_and_annealedRealPathPlanarSquaredJumpIntervalSup_le_sqrt
      D (hu n) (hB n) (hbound n) (hH n) (hT n) (a n) start hq).2
  · have htwo : Tendsto (fun n => 2 *
        (fullPlaneAnnealedCorrectedFourthJumpMoment
          D (U n) start (T n * (q : ℝ)) / a n ^ 4)) atTop (𝓝 (2 * 0)) :=
      hmoment.const_mul 2
    simpa using htwo.sqrt

end

end SquareIce.FullPlaneWalk.ChangingFieldWhittPlanarIntervalSup
