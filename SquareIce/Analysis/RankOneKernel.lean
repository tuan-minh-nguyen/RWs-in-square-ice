import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Oblique rank-one defects and one-dimensional matrix kernels

This is an independent implementation of the elementary algebraic mechanism
used in the odd-kernel part of the Colomo--Pronko ancillary archive. No
Colomo--Pronko definitions or source files are imported.

For vectors `u` and `ell` with `ell ⬝ᵥ u ≠ 0`, the matrix
`defectProjection u ell` is the oblique projection `x ↦
((ell ⬝ᵥ x) / (ell ⬝ᵥ u)) • u`. If `B * A = 1 - defectProjection u ell`
and `A *ᵥ u = 0`, then the kernel of `A` is exactly the span of `u`.
The candidate generalized inverse `B` and the defect identity are hypotheses;
this file neither constructs them nor assumes invertibility of `A`.
-/

namespace SquareIce.ZeroMode

open Matrix Finset
open scoped BigOperators

variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

/-- The rank-one projection associated to a right vector `u` and a left test
vector `ell`. It is generally oblique, not orthogonal. -/
def defectProjection (u ell : ι → 𝕜) : Matrix ι ι 𝕜 :=
  (ell ⬝ᵥ u)⁻¹ • Matrix.vecMulVec u ell

omit [DecidableEq ι] in
@[simp] lemma defectProjection_apply (u ell : ι → 𝕜) (i j : ι) :
    defectProjection u ell i j = u i * ell j / (ell ⬝ᵥ u) := by
  simp [defectProjection, Matrix.vecMulVec_apply, div_eq_mul_inv, mul_comm]

omit [DecidableEq ι] in
/-- The explicit action of `defectProjection`; no matrix inverse occurs. -/
lemma defectProjection_mulVec (u ell v : ι → 𝕜) :
    defectProjection u ell *ᵥ v = ((ell ⬝ᵥ v) / (ell ⬝ᵥ u)) • u := by
  ext i
  simp only [defectProjection, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ j, (ell ⬝ᵥ u)⁻¹ * (u i * ell j) * v j) =
        u i * (ell ⬝ᵥ u)⁻¹ * ∑ j, ell j * v j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ((∑ j, ell j * v j) / (ell ⬝ᵥ u)) * u i := by
      simp only [div_eq_mul_inv]
      ring

omit [DecidableEq ι] in
/-- The rank-one defect really is a projection onto the span of `u`. -/
lemma defectProjection_mul_self (u ell : ι → 𝕜) (hd : ell ⬝ᵥ u ≠ 0) :
    defectProjection u ell * defectProjection u ell = defectProjection u ell := by
  rw [defectProjection, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.vecMulVec_mul_vecMulVec]
  simp [smul_smul, hd]

omit [DecidableEq ι] in
/-- The projection fixes its defining right vector. -/
lemma defectProjection_mulVec_u (u ell : ι → 𝕜) (hd : ell ⬝ᵥ u ≠ 0) :
    defectProjection u ell *ᵥ u = u := by
  rw [defectProjection_mulVec, div_self hd, one_smul]

/-- A kernel vector is recovered from its left-test coordinate. This is the
only direction that uses the candidate left-generalized-inverse identity. -/
lemma eq_normalized_smul_of_mulVec_eq_zero
    (A B : Matrix ι ι 𝕜) (u ell v : ι → 𝕜)
    (hBA : B * A = 1 - defectProjection u ell)
    (hv : A *ᵥ v = 0) :
    v = ((ell ⬝ᵥ v) / (ell ⬝ᵥ u)) • u := by
  have hz : (1 - defectProjection u ell) *ᵥ v = 0 := by
    rw [← hBA, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hz
  have hp : v = defectProjection u ell *ᵥ v := sub_eq_zero.mp hz
  calc
    v = defectProjection u ell *ᵥ v := hp
    _ = ((ell ⬝ᵥ v) / (ell ⬝ᵥ u)) • u := defectProjection_mulVec u ell v

/-- **Carrier bridge for a one-dimensional zero mode.** The right zero mode,
left normalization and two-sided defect identity are all explicit inputs. -/
theorem kernel_eq_span_of_left_defect
    (A B : Matrix ι ι 𝕜) (u ell : ι → 𝕜)
    (hu : A *ᵥ u = 0)
    (hBA : B * A = 1 - defectProjection u ell) :
    LinearMap.ker A.mulVecLin = Submodule.span 𝕜 {u} := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Submodule.mem_span_singleton]
  constructor
  · intro hv
    exact ⟨_, (eq_normalized_smul_of_mulVec_eq_zero
      A B u ell v hBA hv).symm⟩
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, hu, smul_zero]

omit [DecidableEq ι] in
lemma rightVector_ne_zero (u ell : ι → 𝕜) (hd : ell ⬝ᵥ u ≠ 0) : u ≠ 0 := by
  intro hu
  subst u
  simp at hd

/-- The kernel has finrank one, without specializing the field or the finite
index type. -/
theorem finrank_kernel_eq_one_of_left_defect
    (A B : Matrix ι ι 𝕜) (u ell : ι → 𝕜)
    (hd : ell ⬝ᵥ u ≠ 0) (hu : A *ᵥ u = 0)
    (hBA : B * A = 1 - defectProjection u ell) :
    Module.finrank 𝕜 (LinearMap.ker A.mulVecLin) = 1 := by
  rw [kernel_eq_span_of_left_defect A B u ell hu hBA]
  exact finrank_span_singleton (rightVector_ne_zero u ell hd)

/-- Rank-nullity in the same generic carrier. -/
theorem rank_add_one_of_left_defect
    (A B : Matrix ι ι 𝕜) (u ell : ι → 𝕜)
    (hd : ell ⬝ᵥ u ≠ 0) (hu : A *ᵥ u = 0)
    (hBA : B * A = 1 - defectProjection u ell) :
    A.rank + 1 = Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [finrank_kernel_eq_one_of_left_defect A B u ell hd hu hBA,
    Module.finrank_pi] at h
  simpa [Matrix.rank] using h

end SquareIce.ZeroMode

#print axioms SquareIce.ZeroMode.defectProjection
#print axioms SquareIce.ZeroMode.defectProjection_apply
#print axioms SquareIce.ZeroMode.defectProjection_mulVec
#print axioms SquareIce.ZeroMode.defectProjection_mul_self
#print axioms SquareIce.ZeroMode.defectProjection_mulVec_u
#print axioms SquareIce.ZeroMode.eq_normalized_smul_of_mulVec_eq_zero
#print axioms SquareIce.ZeroMode.kernel_eq_span_of_left_defect
#print axioms SquareIce.ZeroMode.rightVector_ne_zero
#print axioms SquareIce.ZeroMode.finrank_kernel_eq_one_of_left_defect
#print axioms SquareIce.ZeroMode.rank_add_one_of_left_defect
