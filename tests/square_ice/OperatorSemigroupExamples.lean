/-
Executable typechecking examples for the SquareIce bounded-generator API.
Original additions in this file are distributed under Apache License 2.0.
-/
import SquareIce.Analysis.OperatorBounds

noncomputable section

open MeasureTheory InnerProductSpace
open scoped InnerProduct

namespace SquareIce.Analysis

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The zero generator is a concrete value of the bundled interface. -/
def zeroGenerator (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    BoundedContractionGenerator E where
  generator := 0
  semigroup_contractive := by
    intro t ht
    simp only [operatorSemigroup, smul_zero, NormedSpace.exp_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simp)

/-- The zero generator has the expected resolvent inverse.  Besides testing
computation of the API, this checks the normalization of the Laplace integral:
the integral of `exp (-lambda * t)` over `(0, infinity)` is `lambda⁻¹`. -/
theorem zeroGenerator_inverse_apply {lambda : ℝ} (hlambda : 0 < lambda) (u : E) :
    (zeroGenerator E).inverse hlambda u = lambda⁻¹ • u := by
  rw [BoundedContractionGenerator.inverse_apply, laplaceVector]
  change (∫ t in Set.Ioi 0, dampedOrbit (0 : E →L[ℂ] E) lambda u t) = lambda⁻¹ • u
  have horbit : dampedOrbit (0 : E →L[ℂ] E) lambda u =
      fun t : ℝ => Real.exp (-lambda * t) • u := by
    funext t
    simp [dampedOrbit, operatorSemigroup]
  rw [horbit, integral_smul_const,
    integral_exp_mul_Ioi (by linarith : -lambda < 0)]
  congr 1
  field_simp
  simp

/-- The two inverse equations are directly usable at a concrete generator. -/
example {lambda : ℝ} (hlambda : 0 < lambda) (u : E) :
    (zeroGenerator E).resolvent lambda ((zeroGenerator E).inverse hlambda u) = u :=
  (zeroGenerator E).resolvent_inverse hlambda u

example {lambda : ℝ} (hlambda : 0 < lambda) (u : E) :
    (zeroGenerator E).inverse hlambda ((zeroGenerator E).resolvent lambda u) = u :=
  (zeroGenerator E).inverse_resolvent hlambda u

end SquareIce.Analysis
