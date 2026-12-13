import SquareIce.Analysis.Resolvent.FiniteCovarianceResolvent

/-!
# O2: regularized band differences and the actual drift forcing

All operators act on the augmented Lp space. The averaging coefficients
are reflected because spatial averaging uses T_{-z}. A finite support
and pointwise difference bound give the required first-difference norm.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory
open Classical

namespace SquareIce.Analysis.O2RegularizedCutoff

open SquareIce.InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent

noncomputable section

/-- Finite weighted average on the actual augmented action. The minus sign
agrees with the manuscript's spatial convolution. -/
def averageObservable (D : StationaryModel) (s : Finset Lattice)
    (η : Lattice → ℝ) (v : phaseH D) : phaseH D :=
  ∑ a ∈ s, (η a : ℂ) • translateLp D 2 (-a) v

end
end SquareIce.Analysis.O2RegularizedCutoff

namespace SquareIce.Analysis.O2AveragingDifference

open SquareIce SquareIce.InfiniteVolume
open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.Analysis.NonperiodicWalkEnergy
open SquareIce.MassiveHeat SquareIce.Analysis.O2RegularizedCutoff

noncomputable section

/-- Coefficients of the spatial average on the positive translation action. -/
def averagingCoefficient (s : Finset Lattice) (η : Lattice → ℝ)
    (z : Lattice) : ℂ :=
  if -z ∈ s then (η (-z) : ℂ) else 0

lemma summable_averagingCoefficient (s : Finset Lattice) (η : Lattice → ℝ) :
    Summable (averagingCoefficient s η) := by
  apply summable_of_ne_finset_zero (s := s.image fun z => -z)
  intro z hz
  have h : -z ∉ s := by
    intro hz'
    exact hz (Finset.mem_image.mpr ⟨-z, hz', neg_neg z⟩)
  simp [averagingCoefficient, h]

/-- The convolution operator agrees exactly with the finite spatial average,
at every exponent, not merely in L2. -/
theorem convolutionOperator_averagingCoefficient_apply
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : Finset Lattice) (η : Lattice → ℝ) (v : Lp ℂ p (law D)) :
    convolutionOperator D p (averagingCoefficient s η) v =
      ∑ a ∈ s, (η a : ℂ) • translateLp D p (-a) v := by
  rw [convolutionOperator_apply D p (summable_averagingCoefficient s η)]
  calc
    _ = ∑' a : Lattice, averagingCoefficient s η (-a) •
        translateLp D p (-a) v :=
      ((Equiv.neg Lattice).tsum_eq
        (fun z => averagingCoefficient s η z • translateLp D p z v)).symm
    _ = _ := by
      rw [tsum_eq_sum (s := s)]
      · apply Finset.sum_congr rfl
        intro a ha
        simp [averagingCoefficient, ha]
      · intro a ha
        simp [averagingCoefficient, ha]

theorem convolutionOperator_averagingCoefficient_two
    (D : StationaryModel) (s : Finset Lattice)
    (η : Lattice → ℝ) (v : phaseH D) :
    convolutionOperator D 2 (averagingCoefficient s η) v =
      averageObservable D s η v :=
  convolutionOperator_averagingCoefficient_apply D 2 s η v

/-- The actual average is a contraction for normalized nonnegative weights. -/
theorem norm_average_le (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : Finset Lattice) (η : Lattice → ℝ) (v : Lp ℂ p (law D))
    (hη : ∀ a ∈ s, 0 ≤ η a) (hsum : ∑ a ∈ s, η a = 1) :
    ‖convolutionOperator D p (averagingCoefficient s η) v‖ ≤ ‖v‖ := by
  rw [convolutionOperator_averagingCoefficient_apply]
  calc
    _ ≤ ∑ a ∈ s, ‖(η a : ℂ) • translateLp D p (-a) v‖ := norm_sum_le _ _
    _ = ∑ a ∈ s, η a * ‖v‖ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hη a ha), norm_translateLp]
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Difference of a finite average is the average with the exact translated
coefficient difference. -/
theorem translate_sub_convolutionOperator (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : Lattice)
    {K : Lattice → ℂ} (hK : Summable K) (v : Lp ℂ p (law D)) :
    translateLp D p a (convolutionOperator D p K v) -
      convolutionOperator D p K v =
    convolutionOperator D p (fun z => translatedCoefficient a K z - K z) v := by
  have ht := congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L v)
    (translate_comp_convolutionOperator D p a hK)
  have hs := congrArg (fun L : Lp ℂ p (law D) →L[ℂ] Lp ℂ p (law D) => L v)
    (convolutionOperator_sub D p (summable_translatedCoefficient hK a) hK)
  change translateLp D p a (convolutionOperator D p K v) =
    convolutionOperator D p (translatedCoefficient a K) v at ht
  rw [ht]
  exact (by simpa only [sub_apply] using hs.symm)

/-- A finite coefficient difference bounded on a symmetric integer box
has the exact cardinality bound required by the derivative estimate. -/
theorem norm_translate_sub_convolutionOperator_le
    (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : Lattice)
    {K : Lattice → ℂ} (hK : Summable K) (v : Lp ℂ p (law D))
    (A : ℕ) (B : ℝ)
    (hzero : ∀ z ∉ covarianceBox A, translatedCoefficient a K z - K z = 0)
    (hbound : ∀ z ∈ covarianceBox A, ‖translatedCoefficient a K z - K z‖ ≤ B) :
    ‖translateLp D p a (convolutionOperator D p K v) -
      convolutionOperator D p K v‖ ≤
      (((2 * A + 1) ^ 2 : ℕ) : ℝ) * B * ‖v‖ := by
  rw [translate_sub_convolutionOperator D p a hK v]
  apply (norm_convolutionOperator_apply_le D p
    ((summable_translatedCoefficient hK a).sub hK) v).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [tsum_eq_sum (s := covarianceBox A)]
  · calc
      _ ≤ ∑ _z ∈ covarianceBox A, B := Finset.sum_le_sum hbound
      _ = _ := by simp [nsmul_eq_mul]
  · intro z hz
    rw [hzero z hz, norm_zero]

/-- The first actual drift source is a sum of two backward differences
in direction e₂. -/
theorem phaseForcingOne_eq_backwardDifference (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p (law D)) :
    phaseForcingOne D p v =
      (translateLp D p (-step 1) v - v) +
      translateLp D p (-step 0) (translateLp D p (-step 1) v - v) := by
  simp only [phaseForcingOne, sub_apply, add_apply, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, map_sub, ← translateLp_add]
  rw [show -step 1 + -step 0 = -(step 0 + step 1) by abel]
  abel

/-- The second actual source is the negative sum of two backward
differences in direction e₁. -/
theorem phaseForcingTwo_eq_backwardDifference (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p (law D)) :
    phaseForcingTwo D p v =
      -((translateLp D p (-step 0) v - v) +
      translateLp D p (-step 1) (translateLp D p (-step 0) v - v)) := by
  simp only [phaseForcingTwo, sub_apply, add_apply, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, map_sub, ← translateLp_add]
  rw [show -step 0 + -step 1 = -(step 0 + step 1) by abel]
  abel

theorem norm_phaseForcingOne_le_backwardDifference (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p (law D)) :
    ‖phaseForcingOne D p v‖ ≤ 2 * ‖translateLp D p (-step 1) v - v‖ := by
  rw [phaseForcingOne_eq_backwardDifference]
  exact (norm_add_le _ _).trans_eq (by rw [norm_translateLp, two_mul])

theorem norm_phaseForcingTwo_le_backwardDifference (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Lp ℂ p (law D)) :
    ‖phaseForcingTwo D p v‖ ≤ 2 * ‖translateLp D p (-step 0) v - v‖ := by
  rw [phaseForcingTwo_eq_backwardDifference, norm_neg]
  exact (norm_add_le _ _).trans_eq (by rw [norm_translateLp, two_mul])

/-- The two sources of a regularized band are bounded by the first
difference of its averaging weights, at the actual exponent. -/
theorem norm_phaseForcing_average_le (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : Finset Lattice) (η : Lattice → ℝ)
    (v : Lp ℂ p (law D)) (A : ℕ) (B : ℝ)
    (hzero : ∀ i : Fin 2, ∀ z ∉ covarianceBox A,
      translatedCoefficient (-step i) (averagingCoefficient s η) z -
        averagingCoefficient s η z = 0)
    (hbound : ∀ i : Fin 2, ∀ z ∈ covarianceBox A,
      ‖translatedCoefficient (-step i) (averagingCoefficient s η) z -
        averagingCoefficient s η z‖ ≤ B) :
    let u := convolutionOperator D p (averagingCoefficient s η) v
    ‖phaseForcingOne D p u‖ ≤
        2 * ((((2 * A + 1) ^ 2 : ℕ) : ℝ) * B * ‖v‖) ∧
      ‖phaseForcingTwo D p u‖ ≤
        2 * ((((2 * A + 1) ^ 2 : ℕ) : ℝ) * B * ‖v‖) := by
  dsimp only
  have h (i : Fin 2) := norm_translate_sub_convolutionOperator_le
    D p (-step i) (summable_averagingCoefficient s η) v A B (hzero i) (hbound i)
  exact ⟨(norm_phaseForcingOne_le_backwardDifference D p _).trans
      (mul_le_mul_of_nonneg_left (h 1) (by norm_num)),
    (norm_phaseForcingTwo_le_backwardDifference D p _).trans
      (mul_le_mul_of_nonneg_left (h 0) (by norm_num))⟩

end

end SquareIce.Analysis.O2AveragingDifference
