import SquareIce.Analysis.SingularReciprocalFarField
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Exact skew-adjointness of the reciprocal operator

Original Lean code for this swarm.  This is a global Hilbert-space duality
identity for the existing Fourier-defined operator, not an `ℓp` or weak-`(1,1)`
claim.  The proof uses the exact matrix coefficients and density of the
canonical `ℓ²` Hilbert basis; no absolute summability of `1/n` is assumed.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin

noncomputable section

/-- Oddness of the genuine cut-off reciprocal kernel. -/
lemma reciprocalKernel_neg (n : ℤ) :
    reciprocalKernel (-n) = -reciprocalKernel n := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [reciprocalKernel, hn]

/-- The canonical orthonormal basis of `ℓ²(ℤ,ℂ)`. -/
def standardLpHilbertBasis : HilbertBasis ℤ ℂ (lp (fun _ : ℤ => ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

lemma standardLpHilbertBasis_apply (n : ℤ) :
    standardLpHilbertBasis n = lp.single 2 n (1 : ℂ) := by
  have h := standardLpHilbertBasis.repr_symm_single n
  exact h.symm

lemma lp_ext_inner_single {x y : lp (fun _ : ℤ => ℂ) 2}
    (h : ∀ n, ⟪lp.single 2 n (1 : ℂ), x⟫_ℂ =
      ⟪lp.single 2 n (1 : ℂ), y⟫_ℂ) : x = y := by
  apply standardLpHilbertBasis.repr.injective
  ext n
  rw [standardLpHilbertBasis.repr_apply_apply,
    standardLpHilbertBasis.repr_apply_apply, standardLpHilbertBasis_apply]
  exact h n

/-- The adjoint has the exact negative matrix coefficients on every basis
vector. -/
theorem reciprocalOperator_adjoint_single (m : ℤ) :
    reciprocalOperator.adjoint (lp.single 2 m (1 : ℂ)) =
      -reciprocalOperator (lp.single 2 m (1 : ℂ)) := by
  apply lp_ext_inner_single
  intro n
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [lp.inner_single_right, lp.inner_single_left]
  simp only [RCLike.inner_apply, map_one, one_mul, mul_one]
  change (starRingEnd ℂ) (reciprocalOperator (lp.single 2 n (1 : ℂ)) m) =
    -(reciprocalOperator (lp.single 2 m (1 : ℂ)) n)
  rw [reciprocalOperator_single, reciprocalOperator_single,
    show m - n = -(n - m) by abel, reciprocalKernel_neg]
  simp

/-- **The actual reciprocal Fourier multiplier is skew-adjoint on all of
`ℓ²(ℤ)`.**  In particular this is not merely a finite-support pairing
identity. -/
theorem reciprocalOperator_adjoint :
    reciprocalOperator.adjoint = -reciprocalOperator := by
  apply ContinuousLinearMap.ext_on (s := Set.range standardLpHilbertBasis)
  · rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
      standardLpHilbertBasis.dense_span]
    rfl
  · intro x hx
    rcases hx with ⟨m, rfl⟩
    rw [standardLpHilbertBasis_apply, reciprocalOperator_adjoint_single]
    rfl

/-- The equivalent global pairing form used in duality arguments. -/
theorem inner_reciprocalOperator (x y : lp (fun _ : ℤ => ℂ) 2) :
    ⟪reciprocalOperator x, y⟫_ℂ = -(⟪x, reciprocalOperator y⟫_ℂ) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, reciprocalOperator_adjoint]
  simp

#print axioms reciprocalKernel_neg
#print axioms reciprocalOperator_adjoint_single
#print axioms reciprocalOperator_adjoint
#print axioms inner_reciprocalOperator

end

end DiscreteMikhlin
