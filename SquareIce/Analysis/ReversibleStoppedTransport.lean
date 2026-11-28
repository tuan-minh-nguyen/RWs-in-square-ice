import SquareIce.Analysis.ReversibleGeometricLog
import SquareIce.Analysis.ReversibleHeightSource

/-!
# Stopped-walk transport from support-bounded observables

The generic geometric stopped-walk expansion is proved under a bound on the
support of each finite walk law.  This avoids replacing the canonical
Manhattan height estimate by an unproved global Euclidean estimate.  All
sum/integral exchanges occur after the corresponding integrability proof.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight
open SquareIce.Analysis.ReversibleGeometricLog

namespace SquareIce.Analysis.ReversibleStoppedTransport

noncomputable section

/-- Almost every point of a finite simple-walk PMF lies in its support. -/
theorem ae_mem_support_simpleWalkLaw (n : ℕ) :
    ∀ᵐ z ∂(simpleWalkLaw n).toMeasure, z ∈ (simpleWalkLaw n).support := by
  rw [MeasureTheory.ae_iff]
  change (simpleWalkLaw n).toMeasure ((simpleWalkLaw n).support)ᶜ = 0
  exact (PMF.toMeasure_apply_eq_zero_iff _
    (simpleWalkLaw n).support_countable.measurableSet.compl).2 disjoint_compl_right

/-- Integrability against the stopped measure follows from a scale-uniform
bound on each finite walk law's support.  No global bound on `Lattice` is
required. -/
theorem integrable_geometricStoppedWalkMeasure_of_support_bound
    {lambda C : ℝ} (hlambda : 0 < lambda) {v : Lattice → ℝ}
    (hv : ∀ (n : ℕ) (z : Lattice), z ∈ (simpleWalkLaw n).support →
      ‖v z‖ ≤ C * (n : ℝ) ^ 2) :
    Integrable v (geometricStoppedWalkMeasure lambda) := by
  let r := reversibleGeometricRatio lambda
  have hr : ‖r‖ < 1 := norm_reversibleGeometricRatio_lt_one hlambda
  have hweight : ∀ n, 0 ≤ geometricWeight r n := fun n =>
    geometricWeight_nonneg (reversibleGeometricRatio_nonneg hlambda)
      (reversibleGeometricRatio_lt_one hlambda).le n
  have hint : ∀ n, Integrable v (simpleWalkLaw n).toMeasure := by
    intro n
    exact integrable_pmf_of_bound (simpleWalkLaw n) v (C * (n : ℝ) ^ 2) (hv n)
  rw [geometricStoppedWalkMeasure, integrable_sum_measure_iff]
  refine ⟨fun n => (hint n).smul_measure (by simp), ?_⟩
  apply Summable.of_nonneg_of_le
    (fun n => integral_nonneg (fun z => norm_nonneg (v z)))
    (fun n => ?_)
    ((summable_geometricWeight_mul_nat_sq hr).mul_left C)
  have hcomp : (∫ z, ‖v z‖ ∂(simpleWalkLaw n).toMeasure) ≤ C * (n : ℝ) ^ 2 := by
    calc
      (∫ z, ‖v z‖ ∂(simpleWalkLaw n).toMeasure) ≤
          ∫ _z, C * (n : ℝ) ^ 2 ∂(simpleWalkLaw n).toMeasure := by
        apply integral_mono_ae (hint n).norm (integrable_const _)
        filter_upwards [ae_mem_support_simpleWalkLaw n] with z hz
        exact hv n z hz
      _ = C * (n : ℝ) ^ 2 := by simp
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hweight n), smul_eq_mul]
  calc
    geometricWeight r n * (∫ z, ‖v z‖ ∂(simpleWalkLaw n).toMeasure) ≤
        geometricWeight r n * (C * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hcomp (hweight n)
    _ = C * (geometricWeight r n * (n : ℝ) ^ 2) := by ring

/-- The stopped expectation of a support-bounded observable is exactly its
geometric series of finite-time expectations. -/
theorem integral_geometricStoppedWalkMeasure_eq_tsum_of_support_bound
    {lambda C : ℝ} (hlambda : 0 < lambda) {v : Lattice → ℝ}
    (hv : ∀ (n : ℕ) (z : Lattice), z ∈ (simpleWalkLaw n).support →
      ‖v z‖ ≤ C * (n : ℝ) ^ 2) :
    (∫ z, v z ∂geometricStoppedWalkMeasure lambda) =
      ∑' n : ℕ, geometricWeight (reversibleGeometricRatio lambda) n *
        ∫ z, v z ∂(simpleWalkLaw n).toMeasure := by
  have hint := integrable_geometricStoppedWalkMeasure_of_support_bound hlambda hv
  rw [geometricStoppedWalkMeasure] at hint ⊢
  rw [integral_sum_measure hint]
  apply tsum_congr
  intro n
  rw [integral_smul_measure, ENNReal.toReal_ofReal
    (geometricWeight_nonneg (reversibleGeometricRatio_nonneg hlambda)
      (reversibleGeometricRatio_lt_one hlambda).le n), smul_eq_mul]

/-- Cauchy--Schwarz for the two integer coordinates, in the exact normalization
used by `l1Distance` and `sqNorm`. -/
theorem l1Distance_sq_le_two_sqNorm (z : Lattice) :
    (l1Distance z 0 : ℝ) ^ 2 ≤ 2 * sqNorm z := by
  have hcast : ((l1Distance z 0 : ℕ) : ℝ) = |(z.1 : ℝ)| + |(z.2 : ℝ)| := by
    simp [l1Distance, Int.cast_abs]
  rw [hcast]
  have hx : |(z.1 : ℝ)| ^ 2 = (z.1 : ℝ) ^ 2 := sq_abs _
  have hy : |(z.2 : ℝ)| ^ 2 = (z.2 : ℝ) ^ 2 := sq_abs _
  simp only [sqNorm]
  nlinarith [sq_nonneg (|(z.1 : ℝ)| - |(z.2 : ℝ)|),
    mul_nonneg (abs_nonneg (z.1 : ℝ)) (abs_nonneg (z.2 : ℝ))]

/-- The actual canonical height second moment is dominated by twice the
Euclidean squared norm.  The factor two cannot be removed from the general
Manhattan-to-Euclidean comparison used here. -/
theorem norm_actualHeight_le_two_sqNorm (D : StationaryModel) (z : Lattice) :
    ‖V D z‖ ≤ 2 * sqNorm z := by
  rw [Real.norm_eq_abs, abs_of_nonneg (V_nonneg D z)]
  exact (V_le_l1Distance_sq D z).trans (l1Distance_sq_le_two_sqNorm z)

/-- The canonical height second moment is integrable against every positive-mass
geometric stopped-walk measure, using only its deterministic height bound. -/
theorem integrable_actualHeight_geometricStoppedWalkMeasure
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) :
    Integrable (V D) (geometricStoppedWalkMeasure lambda) := by
  apply integrable_geometricStoppedWalkMeasure_of_support_bound
    (C := 2) hlambda
  intro n z hz
  exact (norm_actualHeight_le_two_sqNorm D z).trans
    (mul_le_mul_of_nonneg_left (sqNorm_support_simpleWalkLaw_le hz) (by norm_num))

/-- Exact geometric expansion of the stopped expectation of the original
`ReversibleHeight.V D`.  Finite-time PMF expectations are intentionally left
unchanged; this is the remaining interface for the finite-path law bridge. -/
theorem integral_actualHeight_geometricStoppedWalkMeasure_eq_tsum
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) :
    (∫ z, V D z ∂geometricStoppedWalkMeasure lambda) =
      ∑' n : ℕ, geometricWeight (reversibleGeometricRatio lambda) n *
        ∫ z, V D z ∂(simpleWalkLaw n).toMeasure := by
  apply integral_geometricStoppedWalkMeasure_eq_tsum_of_support_bound
    (C := 2) hlambda
  intro n z hz
  exact (norm_actualHeight_le_two_sqNorm D z).trans
    (mul_le_mul_of_nonneg_left (sqNorm_support_simpleWalkLaw_le hz) (by norm_num))

end

end SquareIce.Analysis.ReversibleStoppedTransport
