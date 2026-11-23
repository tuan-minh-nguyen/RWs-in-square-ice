/-
Compile-time checks for the dissipative/skew resolvent port.
This test is original to the SquareIce autoformalization swarm.
-/
import SquareIce.Analysis.DissipativeSkewOperator

noncomputable section

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct

namespace SquareIce.Analysis.DissipativeSkewPairTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A nonzero skew example: multiplication by `i` on the complex Hilbert
space `ℂ`. This also checks the adjoint's star-linear scalar convention. -/
def imaginarySkewPair : DissipativeSkewPair ℂ where
  S := 0
  A := Complex.I • ContinuousLinearMap.id ℂ ℂ
  selfAdjoint_S := by simp [IsSelfAdjoint]
  nonpositive_S := by simp
  skewAdjoint_A := by
    rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id]
    simp

example (x : ℂ) : re ⟪imaginarySkewPair.A x, x⟫_ℂ = 0 :=
  imaginarySkewPair.re_inner_A_self x

/-- The all-zero pair checks that the abstract structure is directly inhabitable. -/
def zeroPair : DissipativeSkewPair E where
  S := 0
  A := 0
  selfAdjoint_S := by simp [IsSelfAdjoint]
  nonpositive_S := by simp
  skewAdjoint_A := by simp

example {lambda : ℝ} (hlambda : 0 < lambda) (V g : E) :
    0 ≤ (zeroPair (E := E)).resolventQuadratic hlambda V ∧
      (zeroPair (E := E)).resolventQuadratic hlambda V ≤
        (zeroPair (E := E)).hEnergy lambda g +
          (zeroPair (E := E)).hMinusEnergy hlambda
            (V - (zeroPair (E := E)).A g) :=
  (zeroPair (E := E)).variational_bound hlambda V g

example {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    lambda * ‖((zeroPair (E := E)).minusEquiv hlambda).symm V‖ ^ 2 ≤
      (zeroPair (E := E)).resolventQuadratic hlambda V :=
  (zeroPair (E := E)).resolventQuadratic_lower hlambda V

end SquareIce.Analysis.DissipativeSkewPairTest

#print axioms SquareIce.Analysis.DissipativeSkewPair.plus_bijective
#print axioms SquareIce.Analysis.DissipativeSkewPair.minus_bijective
#print axioms SquareIce.Analysis.DissipativeSkewPair.H_bijective
#print axioms SquareIce.Analysis.DissipativeSkewPair.resolventQuadratic_eq_hEnergy
#print axioms SquareIce.Analysis.DissipativeSkewPair.resolventQuadratic_lower
#print axioms SquareIce.Analysis.DissipativeSkewPair.resolventQuadratic_nonneg
#print axioms SquareIce.Analysis.DissipativeSkewPair.resolventQuadratic_le
#print axioms SquareIce.Analysis.DissipativeSkewPair.variational_bound
#print axioms SquareIce.Analysis.DissipativeSkewPair.resolventQuadratic_le_hMinusEnergy
