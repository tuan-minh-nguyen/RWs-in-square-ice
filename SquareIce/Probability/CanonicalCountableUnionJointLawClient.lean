/-
Concrete time-disjoint countable-union clients.

Two genuine infinite geometric partitions are used.  Every interval has
positive length, the two time regions are separated, and the unshifted lengths
sum to one.  The client proves independence of the two literal infinite-union
counts and the exact `exp (-2)` void probability of the first one.  It does not
assert a countable-union Poisson marginal law.
-/
import SquareIce.Probability.CanonicalCountableUnionJointLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace SquareIce.FullPlaneWalk.ArrivalPointProcess.CountableUnionClient

/-- Left endpoint `(1/2)^(n+1)` of the `n`-th dyadic interval. -/
noncomputable def dyadicLeft (n : ℕ) : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ (n + 1)

/-- Right endpoint `(1/2)^n` of the `n`-th dyadic interval. -/
noncomputable def dyadicRight (n : ℕ) : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ n

/-- The infinite dyadic union `(1/2,1] ∪ (1/4,1/2] ∪ ...`. -/
def dyadicUnion : Set ℝ≥0 := ⋃ n, Set.Ioc (dyadicLeft n) (dyadicRight n)

/-- The same geometric partition shifted three time units to the right. -/
def shiftedDyadicUnion : Set ℝ≥0 :=
  ⋃ n, Set.Ioc (3 + dyadicLeft n) (3 + dyadicRight n)

lemma dyadicLeft_lt_right (n : ℕ) : dyadicLeft n < dyadicRight n := by
  unfold dyadicLeft dyadicRight
  rw [pow_succ']
  have h : (0 : ℝ≥0) < (2 : ℝ≥0)⁻¹ ^ n := by positivity
  have hi : (2 : ℝ≥0)⁻¹ < 1 := by norm_num
  nlinarith

lemma dyadicRight_le_one (n : ℕ) : dyadicRight n ≤ 1 := by
  unfold dyadicRight
  simpa using pow_le_pow_of_le_one (a := (2 : ℝ≥0)⁻¹)
    (by positivity) (by norm_num) (Nat.zero_le n)

lemma pairwise_disjoint_dyadicIoc :
    Pairwise (Function.onFun Disjoint
      (fun n => Set.Ioc (dyadicLeft n) (dyadicRight n))) := by
  intro m n hmn
  wlog hlt : m < n generalizing m n
  · exact (this hmn.symm
      (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hmn))).symm
  have hle : dyadicRight n ≤ dyadicLeft m := by
    unfold dyadicLeft dyadicRight
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
  exact (Set.Ioc_disjoint_Ioc_of_le hle).symm

lemma dyadic_disjoint_shifted (m n : ℕ) :
    Disjoint (Set.Ioc (dyadicLeft m) (dyadicRight m))
      (Set.Ioc (3 + dyadicLeft n) (3 + dyadicRight n)) := by
  apply Set.Ioc_disjoint_Ioc_of_le
  calc
    dyadicRight m ≤ 1 := dyadicRight_le_one m
    _ ≤ 3 := by norm_num
    _ ≤ 3 + dyadicLeft n := le_add_of_nonneg_right bot_le

/-- Every dyadic truncated length is exactly `(1/2)^(n+1)`. -/
lemma dyadic_length (n : ℕ) :
    dyadicRight n - dyadicLeft n = (2 : ℝ≥0)⁻¹ ^ (n + 1) := by
  apply (tsub_eq_iff_eq_add_of_le (dyadicLeft_lt_right n).le).2
  unfold dyadicLeft dyadicRight
  calc
    (2 : ℝ≥0)⁻¹ ^ n = (2 : ℝ≥0)⁻¹ ^ (n + 1) + (2 : ℝ≥0)⁻¹ ^ (n + 1) := by
      rw [pow_succ']
      have hinv : (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ = 1 := by norm_num
      calc
        (2 : ℝ≥0)⁻¹ ^ n = (2 : ℝ≥0)⁻¹ ^ n * ((2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹) := by
          rw [hinv, mul_one]
        _ = (2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ ^ n +
            (2 : ℝ≥0)⁻¹ * (2 : ℝ≥0)⁻¹ ^ n := by ring
    _ = _ := rfl

lemma summable_dyadic_length : Summable (fun n => dyadicRight n - dyadicLeft n) := by
  simp_rw [dyadic_length]
  simpa only [pow_succ'] using
    (NNReal.summable_geometric (by norm_num : (2 : ℝ≥0)⁻¹ < 1)).mul_left
      ((2 : ℝ≥0)⁻¹)

lemma tsum_dyadic_length : (∑' n, (dyadicRight n - dyadicLeft n)) = 1 := by
  simp_rw [dyadic_length, pow_succ']
  rw [tsum_mul_left, NNReal.tsum_geometric (by norm_num : (2 : ℝ≥0)⁻¹ < 1)]
  have hsub : (1 : ℝ≥0) - (2 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ := by
    apply (tsub_eq_iff_eq_add_of_le (by norm_num : (2 : ℝ≥0)⁻¹ ≤ 1)).2
    norm_num
  rw [hsub]
  norm_num

/-- A genuinely positive-finite-rate infinite-union void client: the total
truncated length is one and the canonical rate is two. -/
theorem prob_dyadicUnion_eq_zero :
    rateTwoGapLaw {g | pointMeasure g dyadicUnion = 0} =
      ENNReal.ofReal (Real.exp (-2)) := by
  have h := prob_pointMeasure_iUnion_Ioc_countable_eq_zero
    dyadicLeft dyadicRight pairwise_disjoint_dyadicIoc summable_dyadic_length
  rw [tsum_dyadic_length] at h
  norm_num only [mul_one, NNReal.coe_ofNat] at h
  exact h

/-- The two infinite geometric unions are time-disjoint and their literal
arrival counts are independent.  This is not a finite-list duplicate: each
side contains all countably many positive-length intervals. -/
theorem indepFun_dyadicUnion_shiftedDyadicUnion :
    IndepFun (fun g => pointMeasure g dyadicUnion)
      (fun g => pointMeasure g shiftedDyadicUnion) rateTwoGapLaw := by
  let a : Bool → ℕ → ℝ≥0 := fun i n =>
    if i then 3 + dyadicLeft n else dyadicLeft n
  let b : Bool → ℕ → ℝ≥0 := fun i n =>
    if i then 3 + dyadicRight n else dyadicRight n
  have hflat : Pairwise (Function.onFun Disjoint
      (fun p : (i : Bool) × ℕ => Set.Ioc (a p.1 p.2) (b p.1 p.2))) := by
    rintro ⟨i, m⟩ ⟨j, n⟩ hpq
    cases i <;> cases j
    · have hmn : m ≠ n := by
        intro h
        subst n
        exact hpq rfl
      simpa [a, b] using pairwise_disjoint_dyadicIoc hmn
    · simpa [a, b] using dyadic_disjoint_shifted m n
    · simpa [a, b] using (dyadic_disjoint_shifted n m).symm
    · have hmn : m ≠ n := by
        intro h
        subst n
        exact hpq rfl
      simpa [a, b] using pairwise_disjoint_dyadicIoc hmn
  have hi := iIndepFun_pointMeasure_iUnion_Ioc_countable a b hflat
  have hp := hi.indepFun (i := false) (j := true) (by decide)
  simpa [a, b, dyadicUnion, shiftedDyadicUnion] using hp

end SquareIce.FullPlaneWalk.ArrivalPointProcess.CountableUnionClient
