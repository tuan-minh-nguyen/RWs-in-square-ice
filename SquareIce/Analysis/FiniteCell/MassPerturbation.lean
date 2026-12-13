/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.FiniteCell.CellResponse

/-!
# Explicit mass perturbation of the finite-cell coarse response

The minimized cell energies at two positive masses are compared by using each
minimizer as an affine competitor at the other mass.  The resulting bound is
entirely finite dimensional and uses the literal potential and residual norms;
no derivative, isotropy, scalar-response, or small-mass hypothesis is needed.
Polarization then gives an entrywise estimate for the real coarse matrix.
-/

namespace SquareIce.FiniteCell.MassPerturbation

noncomputable section

open scoped BigOperators InnerProductSpace
open SquareIce SquareIce.FiniteCell

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

/-- The explicit coefficient of `|ν - μ|` in the quadratic-form transport
bound.  It contains only the two masses and the energies of the constant datum,
not an inverse coarse operator or an unknown minimizer norm. -/
def coarseMassTransportBound (ν μ : ℝ) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (Q : PairSpace D) : ℝ :=
  ν⁻¹ * streamEnergy ν K (constantMap c Q) +
    μ⁻¹ * streamEnergy μ K (constantMap c Q) +
    (ν * μ)⁻¹ * (ν * streamEnergy ν K (constantMap c Q) +
      μ * streamEnergy μ K (constantMap c Q))

private lemma coarseQuadratic_sub_le_competitor (ν : ℝ) (hν : 0 < ν)
    (μ : ℝ) (hμ : 0 < μ) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) :
    inner ℝ Q (coarseOperator ν hν K c U S Q) -
      inner ℝ Q (coarseOperator μ hμ K c U S Q) ≤
      (ν - μ) * ‖WithLp.fst (primalMinimizer μ hμ K c U S Q)‖ ^ 2 +
      (ν⁻¹ - μ⁻¹) * ‖WithLp.snd (primalMinimizer μ hμ K c U S Q) -
        K (WithLp.fst (primalMinimizer μ hμ K c U S Q))‖ ^ 2 := by
  let Xμ := primalMinimizer μ hμ K c U S Q
  have hd := constant_sub_primalMinimizer_mem μ hμ K c U S Q
  have hv : Xμ - constantMap c Q ∈ pairSubspace U S := by
    have heq : Xμ - constantMap c Q = -(constantMap c Q - Xμ) := by abel
    rw [heq]
    exact (pairSubspace U S).neg_mem hd
  have hmin := primalMinimizer_energy_le ν hν K c U S Q
    (Xμ - constantMap c Q) hv
  rw [coarseOperator_energy ν hν, coarseOperator_energy μ hμ]
  calc
    streamEnergy ν K (primalMinimizer ν hν K c U S Q) - streamEnergy μ K Xμ ≤
        streamEnergy ν K (constantMap c Q + (Xμ - constantMap c Q)) -
          streamEnergy μ K Xμ := sub_le_sub_right hmin _
    _ = (ν - μ) * ‖WithLp.fst Xμ‖ ^ 2 +
        (ν⁻¹ - μ⁻¹) * ‖WithLp.snd Xμ - K (WithLp.fst Xμ)‖ ^ 2 := by
      have heq : constantMap c Q + (Xμ - constantMap c Q) = Xμ := by abel
      rw [heq]
      unfold streamEnergy
      ring

private lemma coarseQuadratic_sub_le_envelope (ν : ℝ) (hν : 0 < ν)
    (μ : ℝ) (hμ : 0 < μ) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) :
    inner ℝ Q (coarseOperator ν hν K c U S Q) -
      inner ℝ Q (coarseOperator μ hμ K c U S Q) ≤
      |ν - μ| *
        (‖WithLp.fst (primalMinimizer ν hν K c U S Q)‖ ^ 2 +
          ‖WithLp.fst (primalMinimizer μ hμ K c U S Q)‖ ^ 2) +
      |ν⁻¹ - μ⁻¹| *
        (‖WithLp.snd (primalMinimizer ν hν K c U S Q) -
          K (WithLp.fst (primalMinimizer ν hν K c U S Q))‖ ^ 2 +
        ‖WithLp.snd (primalMinimizer μ hμ K c U S Q) -
          K (WithLp.fst (primalMinimizer μ hμ K c U S Q))‖ ^ 2) := by
  have h := coarseQuadratic_sub_le_competitor ν hν μ hμ K c U S Q
  have hp : (ν - μ) * ‖WithLp.fst (primalMinimizer μ hμ K c U S Q)‖ ^ 2 ≤
      |ν - μ| * ‖WithLp.fst (primalMinimizer μ hμ K c U S Q)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self (ν - μ)) (sq_nonneg _)
  have hr : (ν⁻¹ - μ⁻¹) * ‖WithLp.snd (primalMinimizer μ hμ K c U S Q) -
      K (WithLp.fst (primalMinimizer μ hμ K c U S Q))‖ ^ 2 ≤
      |ν⁻¹ - μ⁻¹| * ‖WithLp.snd (primalMinimizer μ hμ K c U S Q) -
      K (WithLp.fst (primalMinimizer μ hμ K c U S Q))‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self (ν⁻¹ - μ⁻¹)) (sq_nonneg _)
  have hp0 : 0 ≤ |ν - μ| * ‖WithLp.fst (primalMinimizer ν hν K c U S Q)‖ ^ 2 :=
    mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hr0 : 0 ≤ |ν⁻¹ - μ⁻¹| *
      ‖WithLp.snd (primalMinimizer ν hν K c U S Q) -
        K (WithLp.fst (primalMinimizer ν hν K c U S Q))‖ ^ 2 :=
    mul_nonneg (abs_nonneg _) (sq_nonneg _)
  linarith

private lemma minimizer_potential_sq_le (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) :
    ‖WithLp.fst (primalMinimizer ν hν K c U S Q)‖ ^ 2 ≤
      ν⁻¹ * streamEnergy ν K (constantMap c Q) := by
  have hmin := primalMinimizer_energy_le ν hν K c U S Q 0
    (pairSubspace U S).zero_mem
  simp only [add_zero] at hmin
  have hnonneg : 0 ≤ ν⁻¹ * ‖WithLp.snd (primalMinimizer ν hν K c U S Q) -
      K (WithLp.fst (primalMinimizer ν hν K c U S Q))‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hν.le) (sq_nonneg _)
  have hcomp : ν * ‖WithLp.fst (primalMinimizer ν hν K c U S Q)‖ ^ 2 ≤
      streamEnergy ν K (constantMap c Q) := by
    exact (le_add_of_nonneg_right hnonneg).trans hmin
  apply le_of_mul_le_mul_left (a := ν) ?_ hν
  calc
    ν * ‖WithLp.fst (primalMinimizer ν hν K c U S Q)‖ ^ 2 ≤
        streamEnergy ν K (constantMap c Q) := hcomp
    _ = ν * (ν⁻¹ * streamEnergy ν K (constantMap c Q)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul]

private lemma minimizer_residual_sq_le (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) (Q : PairSpace D) :
    ‖WithLp.snd (primalMinimizer ν hν K c U S Q) -
      K (WithLp.fst (primalMinimizer ν hν K c U S Q))‖ ^ 2 ≤
      ν * streamEnergy ν K (constantMap c Q) := by
  have hmin := primalMinimizer_energy_le ν hν K c U S Q 0
    (pairSubspace U S).zero_mem
  simp only [add_zero] at hmin
  have hnonneg : 0 ≤ ν * ‖WithLp.fst (primalMinimizer ν hν K c U S Q)‖ ^ 2 :=
    mul_nonneg hν.le (sq_nonneg _)
  have hcomp : ν⁻¹ * ‖WithLp.snd (primalMinimizer ν hν K c U S Q) -
      K (WithLp.fst (primalMinimizer ν hν K c U S Q))‖ ^ 2 ≤
      streamEnergy ν K (constantMap c Q) := by
    exact (le_add_of_nonneg_left hnonneg).trans hmin
  apply le_of_mul_le_mul_left (a := ν⁻¹) ?_ (inv_pos.mpr hν)
  calc
    ν⁻¹ * ‖WithLp.snd (primalMinimizer ν hν K c U S Q) -
      K (WithLp.fst (primalMinimizer ν hν K c U S Q))‖ ^ 2 ≤
        streamEnergy ν K (constantMap c Q) := hcomp
    _ = ν⁻¹ * (ν * streamEnergy ν K (constantMap c Q)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul]

private lemma abs_inv_sub_inv (ν : ℝ) (hν : 0 < ν) (μ : ℝ) (hμ : 0 < μ) :
    |ν⁻¹ - μ⁻¹| = |ν - μ| * (ν * μ)⁻¹ := by
  have heq : ν⁻¹ - μ⁻¹ = (μ - ν) / (ν * μ) := by
    field_simp [hν.ne', hμ.ne']
  rw [heq, abs_div, abs_mul, abs_of_pos hν, abs_of_pos hμ, abs_sub_comm μ ν]
  rfl

/-- **Explicit mass transport of the native cell quadratic form.**  Both
sides use the same affine zero-boundary class.  The right-hand side is entirely
evaluated on the constant datum bounding the two minimizers. -/
theorem coarseQuadratic_abs_sub_le_transportBound (ν : ℝ) (hν : 0 < ν)
    (μ : ℝ) (hμ : 0 < μ) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) :
    |inner ℝ Q (coarseOperator ν hν K c U S Q) -
      inner ℝ Q (coarseOperator μ hμ K c U S Q)| ≤
      |ν - μ| * coarseMassTransportBound ν μ K c Q := by
  let Fν := ‖WithLp.fst (primalMinimizer ν hν K c U S Q)‖ ^ 2
  let Fμ := ‖WithLp.fst (primalMinimizer μ hμ K c U S Q)‖ ^ 2
  let Rν := ‖WithLp.snd (primalMinimizer ν hν K c U S Q) -
    K (WithLp.fst (primalMinimizer ν hν K c U S Q))‖ ^ 2
  let Rμ := ‖WithLp.snd (primalMinimizer μ hμ K c U S Q) -
    K (WithLp.fst (primalMinimizer μ hμ K c U S Q))‖ ^ 2
  let C := |ν - μ| * (Fν + Fμ) + |ν⁻¹ - μ⁻¹| * (Rν + Rμ)
  have hforward : inner ℝ Q (coarseOperator ν hν K c U S Q) -
      inner ℝ Q (coarseOperator μ hμ K c U S Q) ≤ C := by
    exact coarseQuadratic_sub_le_envelope ν hν μ hμ K c U S Q
  have hbackward : inner ℝ Q (coarseOperator μ hμ K c U S Q) -
      inner ℝ Q (coarseOperator ν hν K c U S Q) ≤ C := by
    have h := coarseQuadratic_sub_le_envelope μ hμ ν hν K c U S Q
    dsimp only [C, Fν, Fμ, Rν, Rμ]
    rw [abs_sub_comm μ ν, abs_sub_comm μ⁻¹ ν⁻¹] at h
    linarith
  have habs : |inner ℝ Q (coarseOperator ν hν K c U S Q) -
      inner ℝ Q (coarseOperator μ hμ K c U S Q)| ≤ C := abs_le.mpr ⟨by linarith, hforward⟩
  have hF : Fν + Fμ ≤ ν⁻¹ * streamEnergy ν K (constantMap c Q) +
      μ⁻¹ * streamEnergy μ K (constantMap c Q) := by
    exact add_le_add (minimizer_potential_sq_le ν hν K c U S Q)
      (minimizer_potential_sq_le μ hμ K c U S Q)
  have hR : Rν + Rμ ≤ ν * streamEnergy ν K (constantMap c Q) +
      μ * streamEnergy μ K (constantMap c Q) := by
    exact add_le_add (minimizer_residual_sq_le ν hν K c U S Q)
      (minimizer_residual_sq_le μ hμ K c U S Q)
  calc
    |inner ℝ Q (coarseOperator ν hν K c U S Q) -
      inner ℝ Q (coarseOperator μ hμ K c U S Q)| ≤ C := habs
    _ ≤ |ν - μ| * (ν⁻¹ * streamEnergy ν K (constantMap c Q) +
        μ⁻¹ * streamEnergy μ K (constantMap c Q)) +
        |ν⁻¹ - μ⁻¹| * (ν * streamEnergy ν K (constantMap c Q) +
          μ * streamEnergy μ K (constantMap c Q)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hF (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hR (abs_nonneg _))
    _ = |ν - μ| * coarseMassTransportBound ν μ K c Q := by
      rw [abs_inv_sub_inv ν hν μ hμ]
      unfold coarseMassTransportBound
      ring


/-- The entrywise transport constant obtained by polarization.  The two
constant-datum energies retain the actual pair-space inner product and do not
replace it by a matrix maximum norm. -/
def coarseMatrixMassTransportBound {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (PairSpace D)) (ν μ : ℝ) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (i j : ι) : ℝ :=
  (coarseMassTransportBound ν μ K c (b i + b j) +
    coarseMassTransportBound ν μ K c (b i - b j)) / 4

private lemma coarseOperator_inner_polarization (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E)
    (P Q : PairSpace D) :
    inner ℝ P (coarseOperator ν hν K c U S Q) =
      (inner ℝ (P + Q) (coarseOperator ν hν K c U S (P + Q)) -
        inner ℝ (P - Q) (coarseOperator ν hν K c U S (P - Q))) / 4 := by
  have hsymm : inner ℝ P (coarseOperator ν hν K c U S Q) =
      inner ℝ Q (coarseOperator ν hν K c U S P) := by
    calc
      inner ℝ P (coarseOperator ν hν K c U S Q) =
          inner ℝ (coarseOperator ν hν K c U S Q) P := real_inner_comm _ _
      _ = inner ℝ Q (coarseOperator ν hν K c U S P) :=
        Response.coarseOperator_isSymmetric ν hν K c U S Q P
  simp only [map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right]
  rw [hsymm]
  ring

/-- **Entrywise positive-mass Lipschitz estimate for the native coarse
matrix.**  No all-entry isotropy or comparison with the identity is assumed. -/
theorem coarseMatrix_entry_abs_sub_le_transportBound {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (PairSpace D)) (ν : ℝ) (hν : 0 < ν)
    (μ : ℝ) (hμ : 0 < μ) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (i j : ι) :
    |coarseMatrix b ν hν K c U S i j - coarseMatrix b μ hμ K c U S i j| ≤
      |ν - μ| * coarseMatrixMassTransportBound b ν μ K c i j := by
  have hplus := coarseQuadratic_abs_sub_le_transportBound
    ν hν μ hμ K c U S (b i + b j)
  have hminus := coarseQuadratic_abs_sub_le_transportBound
    ν hν μ hμ K c U S (b i - b j)
  have hpolν := coarseOperator_inner_polarization ν hν K c U S (b i) (b j)
  have hpolμ := coarseOperator_inner_polarization μ hμ K c U S (b i) (b j)
  change |inner ℝ (b i) (coarseOperator ν hν K c U S (b j)) -
    inner ℝ (b i) (coarseOperator μ hμ K c U S (b j))| ≤ _
  rw [hpolν, hpolμ]
  let x := inner ℝ (b i + b j) (coarseOperator ν hν K c U S (b i + b j)) -
    inner ℝ (b i + b j) (coarseOperator μ hμ K c U S (b i + b j))
  let y := inner ℝ (b i - b j) (coarseOperator ν hν K c U S (b i - b j)) -
    inner ℝ (b i - b j) (coarseOperator μ hμ K c U S (b i - b j))
  let Lx := |ν - μ| * coarseMassTransportBound ν μ K c (b i + b j)
  let Ly := |ν - μ| * coarseMassTransportBound ν μ K c (b i - b j)
  have hx : |x| ≤ Lx := hplus
  have hy : |y| ≤ Ly := hminus
  have htriangle : |(x - y) / 4| ≤ (Lx + Ly) / 4 := by
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    apply abs_le.mpr
    constructor <;> nlinarith
  calc
    |(inner ℝ (b i + b j) (coarseOperator ν hν K c U S (b i + b j)) -
        inner ℝ (b i - b j) (coarseOperator ν hν K c U S (b i - b j))) / 4 -
      (inner ℝ (b i + b j) (coarseOperator μ hμ K c U S (b i + b j)) -
        inner ℝ (b i - b j) (coarseOperator μ hμ K c U S (b i - b j))) / 4| =
        |(x - y) / 4| := by congr 1; dsimp [x, y]; ring
    _ ≤ (Lx + Ly) / 4 := htriangle
    _ = |ν - μ| * coarseMatrixMassTransportBound b ν μ K c i j := by
      unfold coarseMatrixMassTransportBound Lx Ly
      ring

open SquareIce.CellGrid

/-- The same estimate for the literal positive-mass rectangular square-ice
coarse minimizer, including arbitrary real face heights. -/
theorem grid_coarseMatrix_entry_abs_sub_le_transportBound
    (R : Rect) (h : R.Face → ℝ) (ν : ℝ) (hν : 0 < ν)
    (μ : ℝ) (hμ : 0 < μ)
    (i j : Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))) :
    |coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
      ν hν (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
      (Rect.potZero R) (Rect.solZero R) i j -
      coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
      μ hμ (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
      (Rect.potZero R) (Rect.solZero R) i j| ≤
      |ν - μ| * coarseMatrixMassTransportBound
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
        ν μ (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R) i j := by
  exact coarseMatrix_entry_abs_sub_le_transportBound
    (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
    ν hν μ hμ (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
    (Rect.potZero R) (Rect.solZero R) i j


/-- Weighted-entry form matching the normalization in the focal-slit
coefficient-one interface. -/
theorem grid_weightedCoarseMatrixEntry_abs_sub_le_transportBound
    (R : Rect) (h : R.Face → ℝ)
    (w : Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) → ℝ)
    (ν : ℝ) (hν : 0 < ν) (μ : ℝ) (hμ : 0 < μ)
    (i j : Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))) :
    |w i * coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
      ν hν (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
      (Rect.potZero R) (Rect.solZero R) i j * w j -
      w i * coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
      μ hμ (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
      (Rect.potZero R) (Rect.solZero R) i j * w j| ≤
      |w i * w j| * (|ν - μ| * coarseMatrixMassTransportBound
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
        ν μ (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R) i j) := by
  have hbound := grid_coarseMatrix_entry_abs_sub_le_transportBound
    R h ν hν μ hμ i j
  calc
    |w i * coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
      ν hν (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
      (Rect.potZero R) (Rect.solZero R) i j * w j -
      w i * coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
      μ hμ (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
      (Rect.potZero R) (Rect.solZero R) i j * w j| =
      |w i * w j| * |coarseMatrix
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
        ν hν (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j - coarseMatrix
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
        μ hμ (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j| := by
          rw [← abs_mul]
          congr 1
          ring
    _ ≤ |w i * w j| * (|ν - μ| * coarseMatrixMassTransportBound
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
        ν μ (Rect.streamOperator R h) (FiniteCell.Grid.datumConstant R) i j) :=
      mul_le_mul_of_nonneg_left hbound (abs_nonneg _)

end
end SquareIce.FiniteCell.MassPerturbation
