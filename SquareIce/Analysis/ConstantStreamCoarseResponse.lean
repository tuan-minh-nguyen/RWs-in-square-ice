/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.FiniteCellVariationalGap
import SquareIce.Analysis.CellGlobalAverage

/-!
# Full coarse response of a constant nonzero stream

The older constant-stream trial identifies only the quadratic shear.  This
module polarizes that quadratic and identifies the entire symmetric coarse
operator.  In particular, both mixed potential/flux blocks are retained.

The explicit matrix is in `datum2Basis`, followed by its `Fin 4` reindexing.
No identification with an arbitrarily chosen `stdOrthonormalBasis` is made.
The general operator theorem applies in that (and every other) orthonormal
basis instead.
-/

namespace SquareIce.FiniteCell.ConstantStreamResponse

noncomputable section

open scoped BigOperators InnerProductSpace Matrix
open SquareIce SquareIce.CellGrid SquareIce.FiniteCell
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.FiniteCell.CellIsotropy SquareIce.FiniteCell.Perturbation
open SquareIce.InfiniteVolume.StationaryCellTrial

/-- Convert a pair in the `L²` direct sum to the ordinary coordinate datum. -/
def datumOf (P : Datum2) : Datum :=
  (planeOf (WithLp.fst P), planeOf (WithLp.snd P))

@[simp] lemma pairOf_datumOf (P : Datum2) : pairOf (datumOf P) = P := by
  apply pair_ext <;> simp [datumOf, pairOf]

@[simp] lemma datumOf_pairOf (X : Datum) : datumOf (pairOf X) = X := by
  rcases X with ⟨⟨p₀, p₁⟩, ⟨q₀, q₁⟩⟩
  rfl

@[simp] lemma pairOf_add (X Y : Datum) : pairOf (X + Y) = pairOf X + pairOf Y := by
  apply pair_ext <;>
    · apply (WithLp.ext_iff 2).mpr
      funext i
      fin_cases i <;> rfl

/-- The ordinary-coordinate formula for the full constant-stream response.
Here `C_c(p₀,p₁)=(-2*c*p₁,2*c*p₀)`, so the upper component is
`ν*p+ν⁻¹*(C_c^*C_c*p+C_c*q)` and the lower component is `ν⁻¹*(q-C_c*p)`. -/
def responseData (ν c : ℝ) (X : Datum) : Datum :=
  (((ν + 4 * c ^ 2 * ν⁻¹) * X.1.1 - 2 * c * ν⁻¹ * X.2.2,
    (ν + 4 * c ^ 2 * ν⁻¹) * X.1.2 + 2 * c * ν⁻¹ * X.2.1),
   (ν⁻¹ * (X.2.1 + 2 * c * X.1.2),
    ν⁻¹ * (X.2.2 - 2 * c * X.1.1)))

/-- The full response on the native `L²` datum space. -/
def response (ν c : ℝ) (P : Datum2) : Datum2 := pairOf (responseData ν c (datumOf P))

/-- Polarization of the actual symmetric coarse operator, with its original
quadratic normalization and no extra factor. -/
lemma coarseOperator_two_inner_eq_polarization
    {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D]
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (P Q : PairSpace D) :
    2 * inner ℝ Q (coarseOperator ν hν K c U S P) =
      inner ℝ (P + Q) (coarseOperator ν hν K c U S (P + Q)) -
        inner ℝ P (coarseOperator ν hν K c U S P) -
        inner ℝ Q (coarseOperator ν hν K c U S Q) := by
  have hsymm : inner ℝ P (coarseOperator ν hν K c U S Q) =
      inner ℝ Q (coarseOperator ν hν K c U S P) := by
    calc
      _ = inner ℝ (coarseOperator ν hν K c U S Q) P := real_inner_comm _ _
      _ = _ := coarseOperator_isSymmetric ν hν K c U S Q P
  simp only [map_add, inner_add_left, inner_add_right]
  linarith

private lemma pairOf_inner_coordinates (X Y : Datum) :
    inner ℝ (pairOf Y) (pairOf X) =
      Y.1.1 * X.1.1 + Y.1.2 * X.1.2 +
        Y.2.1 * X.2.1 + Y.2.2 * X.2.2 := by
  rcases X with ⟨⟨p₀, p₁⟩, ⟨q₀, q₁⟩⟩
  rcases Y with ⟨⟨r₀, r₁⟩, ⟨s₀, s₁⟩⟩
  simp [pairOf, vectorOf, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma coarseOperator_pairOf_inner_response
    (R : Rect) (ν : ℝ) (hν : 0 < ν) (c : ℝ) (X Y : Datum) :
    inner ℝ (pairOf Y)
      (coarseOperator ν hν (Rect.streamOperator R (fun _ => c))
        (datumConstant R) (Rect.potZero R) (Rect.solZero R) (pairOf X)) =
    inner ℝ (pairOf Y) (pairOf (responseData ν c X)) := by
  have hp := coarseOperator_two_inner_eq_polarization ν hν
    (Rect.streamOperator R (fun _ => c)) (datumConstant R)
    (Rect.potZero R) (Rect.solZero R) (pairOf X) (pairOf Y)
  rw [← pairOf_add] at hp
  rw [constantStream_coarseQuadratic R ν hν c (X + Y),
    constantStream_coarseQuadratic R ν hν c X,
    constantStream_coarseQuadratic R ν hν c Y] at hp
  rcases X with ⟨⟨p₀, p₁⟩, ⟨q₀, q₁⟩⟩
  rcases Y with ⟨⟨r₀, r₁⟩, ⟨s₀, s₁⟩⟩
  rw [pairOf_inner_coordinates]
  simp only [responseData, Prod.mk_add_mk] at *
  simp only [vectorOf_norm_sq, constantData_apply, Prod.fst_sub, Prod.snd_sub] at hp
  ring_nf at hp ⊢
  linarith

/-- **Exact full coarse response.**  The native weighted rectangular cell at
constant stream `c` has the displayed response at every positive mass.  This
is an operator identity, not merely an equality of diagonal quadratic forms. -/
theorem grid_coarseOperator_constantStream
    (R : Rect) (ν : ℝ) (hν : 0 < ν) (c : ℝ) (P : Datum2) :
    coarseOperator ν hν (Rect.streamOperator R (fun _ => c))
      (datumConstant R) (Rect.potZero R) (Rect.solZero R) P = response ν c P := by
  apply ext_inner_left ℝ
  intro Q
  rw [response]
  have h := coarseOperator_pairOf_inner_response R ν hν c (datumOf P) (datumOf Q)
  simpa only [pairOf_datumOf] using h

/-- The full coarse matrix in the literal `Fin 4` indexing: potential
coordinates `0,1`, then flux coordinates `2,3`. -/
def constantStreamMatrix (ν c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![ν + 4 * c ^ 2 * ν⁻¹, 0, 0, -2 * c * ν⁻¹],
    ![0, ν + 4 * c ^ 2 * ν⁻¹, 2 * c * ν⁻¹, 0],
    ![0, 2 * c * ν⁻¹, ν⁻¹, 0],
    ![-2 * c * ν⁻¹, 0, 0, ν⁻¹]]

/-- The canonical product-basis matrix, transported through exactly the same
`finSumFinEquiv` as the existing `coarseMatrix4`. -/
theorem grid_coarseMatrix4_constantStream
    (R : Rect) (ν : ℝ) (hν : 0 < ν) (c : ℝ) :
    coarseMatrix4 ν hν (Rect.streamOperator R (fun _ => c))
      (datumConstant R) (Rect.potZero R) (Rect.solZero R) =
  constantStreamMatrix ν c := by
  ext i j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective j
  rw [coarseMatrix4_apply, grid_coarseOperator_constantStream]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Equiv.symm_apply_apply] <;>
    fin_cases i <;> fin_cases j <;>
    simp [constantStreamMatrix, response, responseData, datumOf, pairOf,
      vectorOf, planeOf, PiLp.inner_apply,
      finSumFinEquiv, datum2Basis_inl, datum2Basis_inr] <;> ring

/-- The constant stream itself is a nonzero signed cell operator whenever its
height is nonzero.  The proof evaluates it on a legitimate constant datum and
uses the area-normalized constant-field norm. -/
theorem streamOperator_const_ne_zero (R : Rect) {c : ℝ} (hc : c ≠ 0) :
    Rect.streamOperator R (fun _ => c) ≠ 0 := by
  intro hzero
  have hz := congrArg
    (fun K : Rect.EdgeField R →ₗ[ℝ] Rect.EdgeField R =>
      K (Rect.constantField R ![1, 0])) hzero
  rw [Rect.streamOperator_const_constant] at hz
  have hn := congrArg (fun F : Rect.EdgeField R => ‖F‖ ^ 2) hz
  rw [Rect.constantField_norm_sq] at hn
  norm_num [Rect.gaugeMap] at hn
  apply hc
  exact sq_eq_zero_iff.mp (by nlinarith)

/-- A representative mixed entry in the canonical physical basis, before the
`Fin 4` reindexing. -/
theorem grid_coarseMatrix_constantStream_pq_01
    (R : Rect) (ν : ℝ) (hν : 0 < ν) (c : ℝ) :
    coarseMatrix datum2Basis ν hν (Rect.streamOperator R (fun _ => c))
      (datumConstant R) (Rect.potZero R) (Rect.solZero R)
      (Sum.inl 0) (Sum.inr 1) = -2 * c * ν⁻¹ := by
  change inner ℝ (datum2Basis (Sum.inl 0))
    (coarseOperator ν hν (Rect.streamOperator R (fun _ => c))
      (datumConstant R) (Rect.potZero R) (Rect.solZero R)
      (datum2Basis (Sum.inr 1))) = _
  rw [grid_coarseOperator_constantStream]
  simp [response, responseData, datumOf, pairOf, planeOf, vectorOf,
    PiLp.inner_apply, datum2Basis_inl, datum2Basis_inr]

/-- In particular the zero-stream mixed-block calculation cannot be reused
for any nonzero constant stream. -/
theorem grid_coarseMatrix_constantStream_pq_01_ne_zero
    (R : Rect) (ν : ℝ) (hν : 0 < ν) {c : ℝ} (hc : c ≠ 0) :
    coarseMatrix datum2Basis ν hν (Rect.streamOperator R (fun _ => c))
      (datumConstant R) (Rect.potZero R) (Rect.solZero R)
      (Sum.inl 0) (Sum.inr 1) ≠ 0 := by
  rw [grid_coarseMatrix_constantStream_pq_01]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hc) (inv_ne_zero hν.ne')

/-- The actual coarse-source/corrector-flux equation with every actual
minimizing-field, source and weighted-boundary term still present. -/
theorem grid_celflux_constantStream
    (R : Rect) (ν : ℝ) (hν : 0 < ν) (c : ℝ) (P : Datum2) :
    datumMean R (correctorFlux ν (Rect.streamOperator R (fun _ => c))
      (primalMinimizer ν hν (Rect.streamOperator R (fun _ => c))
        (datumConstant R) (Rect.potZero R) (Rect.solZero R) P)) =
      WithLp.snd P - WithLp.fst (response ν c P) := by
  rw [SquareIce.FiniteCell.Response.Grid.grid_celflux,
    grid_coarseOperator_constantStream]

/-- The completing-the-square identity for the same cell.  The first term is
now the explicit full response, while the residual-transformed orthogonal
projection gap is retained literally and is not asserted to vanish. -/
theorem streamEnergy_constantStream_eq_response_add_gap
    (R : Rect) (ν : ℝ) (hν : 0 < ν) (c : ℝ) (P : Datum2)
    (Y v : PairSpace (Rect.EdgeField R))
    (hY : Y = constantMap (datumConstant R) P + v)
    (hv : v ∈ pairSubspace (Rect.potZero R) (Rect.solZero R)) :
    streamEnergy ν (Rect.streamOperator R (fun _ => c)) Y =
      inner ℝ P (response ν c P) +
        ‖residualTransform ν hν (Rect.streamOperator R (fun _ => c))
          (Y - primalMinimizer ν hν (Rect.streamOperator R (fun _ => c))
            (datumConstant R) (Rect.potZero R) (Rect.solZero R) P)‖ ^ 2 := by
  rw [VariationalGap.streamEnergy_competitor_eq_coarse_add_gap ν hν
    (Rect.streamOperator R (fun _ => c)) (datumConstant R)
    (Rect.potZero R) (Rect.solZero R) P Y v hY hv,
    grid_coarseOperator_constantStream]

end

end SquareIce.FiniteCell.ConstantStreamResponse
