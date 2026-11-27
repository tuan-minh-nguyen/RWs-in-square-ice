/-
A concrete nonzero client of the joint finite-union law.

The first union is `(0,1] ∪ (2,3]`, of total length two; the second is
`(4,5] ∪ (6,8]`, of total length three. Their canonical counts therefore
have independent extended-Poisson laws of rates four and six.
-/
import SquareIce.Probability.CanonicalFiniteUnionJointLaw

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace SquareIce.FullPlaneWalk.ArrivalPointProcess

/-- Lower endpoints of the two concrete two-interval unions. -/
def twoUnionClientA : Fin 2 → Fin 2 → ℝ≥0 := ![![0, 2], ![4, 6]]

/-- Upper endpoints of the two concrete two-interval unions. -/
def twoUnionClientB : Fin 2 → Fin 2 → ℝ≥0 := ![![1, 3], ![5, 8]]

/-- The four client intervals are pairwise disjoint, including across blocks. -/
theorem twoUnionClient_disjoint :
    Pairwise (Function.onFun Disjoint (fun p : (_i : Fin 2) × Fin 2 =>
      Set.Ioc (twoUnionClientA p.1 p.2) (twoUnionClientB p.1 p.2))) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ hne
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all [Function.onFun, twoUnionClientA, twoUnionClientB,
      Set.disjoint_left, Set.mem_Ioc] <;>
    (intro a h1 h2 h3; linarith)

/-- The concrete client has the exact product of the rate-four and rate-six
extended-Poisson laws. Neither marginal is degenerate. -/
theorem hasLaw_pointMeasure_twoUnionClient :
    HasLaw
      (fun g i => pointMeasure g
        (⋃ j : Fin 2, Set.Ioc (twoUnionClientA i j) (twoUnionClientB i j)))
      (Measure.pi ![
        (poissonMeasure (4 : ℝ≥0)).map (fun k : ℕ => (k : ℝ≥0∞)),
        (poissonMeasure (6 : ℝ≥0)).map (fun k : ℕ => (k : ℝ≥0∞))])
      rateTwoGapLaw := by
  have h := hasLaw_pointMeasure_iUnion_Ioc_joint (n := fun _ => 2)
    twoUnionClientA twoUnionClientB twoUnionClient_disjoint
  have h32 : (3 : ℝ≥0) - 2 = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by norm_num)]
    norm_num
  have h54 : (5 : ℝ≥0) - 4 = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by norm_num)]
    norm_num
  have h86 : (8 : ℝ≥0) - 6 = 2 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by norm_num)]
    norm_num
  convert h using 1
  congr 1
  funext i
  fin_cases i <;>
    norm_num [twoUnionClientA, twoUnionClientB, Fin.sum_univ_two, h32, h54, h86]

end SquareIce.FullPlaneWalk.ArrivalPointProcess
