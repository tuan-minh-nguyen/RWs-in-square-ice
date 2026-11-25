/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.FiniteCellMassPerturbation

/-!
# Mass transport on an explicit unit-centred slit

On the positive interval `[1/2, 3/2]`, the constant-datum energy at `ν` is
at most twice its value at mass one.  Consequently the Wave 74 mass transport
coefficient is at most nine times that unit-mass energy.  We then estimate the
unit energy for the literal rectangular stream operator in terms of an
arbitrary bounded face-height field, and transport both quadratic forms and
matrix entries in the standard orthonormal basis.
-/

namespace SquareIce.FiniteCell.UnitSlitTransport

noncomputable section

open scoped BigOperators InnerProductSpace
open SquareIce SquareIce.FiniteCell
open SquareIce.FiniteCell.MassPerturbation

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

private lemma inv_le_two_of_half_le {ν : ℝ} (hν : (1 / 2 : ℝ) ≤ ν) :
    ν⁻¹ ≤ 2 := by
  have hpos : 0 < ν := lt_of_lt_of_le (by norm_num) hν
  exact (inv_le_iff_one_le_mul₀ hpos).mpr (by nlinarith)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
private lemma constantEnergy_le_two_unitEnergy
    (ν : ℝ) (hνlo : (1 / 2 : ℝ) ≤ ν) (hνhi : ν ≤ 3 / 2)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (Q : PairSpace D) :
    streamEnergy ν K (constantMap c Q) ≤
      2 * streamEnergy 1 K (constantMap c Q) := by
  have hinv : ν⁻¹ ≤ 2 := inv_le_two_of_half_le hνlo
  unfold streamEnergy
  simp only [inv_one, one_mul]
  have hp : 0 ≤ ‖c (WithLp.fst Q)‖ ^ 2 := sq_nonneg _
  have hr : 0 ≤ ‖c (WithLp.snd Q) - K (c (WithLp.fst Q))‖ ^ 2 := sq_nonneg _
  have hp' := mul_le_mul_of_nonneg_right hνhi hp
  have hr' := mul_le_mul_of_nonneg_right hinv hr
  nlinarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
private lemma transportBound_unit_formula (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (c : D →ₗ[ℝ] E) (Q : PairSpace D) :
    coarseMassTransportBound ν 1 K c Q =
      (1 + ν⁻¹) * (streamEnergy ν K (constantMap c Q) +
        streamEnergy 1 K (constantMap c Q)) := by
  unfold coarseMassTransportBound
  simp only [mul_one, inv_one, one_mul]
  field_simp [hν.ne']
  ring

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
private lemma constantEnergy_nonneg {ν : ℝ} (hν : 0 ≤ ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (Q : PairSpace D) :
    0 ≤ streamEnergy ν K (constantMap c Q) := by
  unfold streamEnergy
  exact add_nonneg
    (mul_nonneg hν (sq_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hν) (sq_nonneg _))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
/-- The Wave 74 transport coefficient compared with unit mass.  The slit is
explicit and has positive width; no estimate for masses near zero is claimed. -/
theorem coarseMassTransportBound_unit_le_nine
    (ν : ℝ) (hνlo : (1 / 2 : ℝ) ≤ ν) (hνhi : ν ≤ 3 / 2)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (Q : PairSpace D) :
    coarseMassTransportBound ν 1 K c Q ≤
      9 * streamEnergy 1 K (constantMap c Q) := by
  have hν : 0 < ν := lt_of_lt_of_le (by norm_num) hνlo
  have hinv : ν⁻¹ ≤ 2 := inv_le_two_of_half_le hνlo
  have henergy := constantEnergy_le_two_unitEnergy ν hνlo hνhi K c Q
  have hνnonneg : 0 ≤ streamEnergy ν K (constantMap c Q) :=
    constantEnergy_nonneg hν.le K c Q
  have h1nonneg : 0 ≤ streamEnergy 1 K (constantMap c Q) :=
    constantEnergy_nonneg zero_le_one K c Q
  rw [transportBound_unit_formula ν hν]
  have hfactor : 1 + ν⁻¹ ≤ 3 := by linarith
  have hsum : streamEnergy ν K (constantMap c Q) +
      streamEnergy 1 K (constantMap c Q) ≤
      3 * streamEnergy 1 K (constantMap c Q) := by linarith
  calc
    (1 + ν⁻¹) * (streamEnergy ν K (constantMap c Q) +
        streamEnergy 1 K (constantMap c Q)) ≤
        3 * (streamEnergy ν K (constantMap c Q) +
          streamEnergy 1 K (constantMap c Q)) :=
      mul_le_mul_of_nonneg_right hfactor (add_nonneg hνnonneg h1nonneg)
    _ ≤ 3 * (3 * streamEnergy 1 K (constantMap c Q)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 9 * streamEnergy 1 K (constantMap c Q) := by ring

/-- Quadratic-form mass transport compared with the same coarse response at
unit mass, with an explicit factor-nine constant-datum energy budget. -/
theorem coarseQuadratic_abs_sub_unit_le_nine
    (ν : ℝ) (hν : 0 < ν) (hνlo : (1 / 2 : ℝ) ≤ ν) (hνhi : ν ≤ 3 / 2)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) :
    |inner ℝ Q (coarseOperator ν hν K c U S Q) -
      inner ℝ Q (coarseOperator 1 one_pos K c U S Q)| ≤
      9 * |ν - 1| * streamEnergy 1 K (constantMap c Q) := by
  have htransport := MassPerturbation.coarseQuadratic_abs_sub_le_transportBound
    ν hν 1 one_pos K c U S Q
  have hbound := coarseMassTransportBound_unit_le_nine ν hνlo hνhi K c Q
  calc
    |inner ℝ Q (coarseOperator ν hν K c U S Q) -
        inner ℝ Q (coarseOperator 1 one_pos K c U S Q)| ≤
        |ν - 1| * coarseMassTransportBound ν 1 K c Q := htransport
    _ ≤ |ν - 1| * (9 * streamEnergy 1 K (constantMap c Q)) :=
      mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ = 9 * |ν - 1| * streamEnergy 1 K (constantMap c Q) := by ring

open SquareIce.CellGrid
open SquareIce.FiniteCell.Grid

private lemma datumConstant_unit_norm_sq (R : Rect)
    (d : EuclideanSpace ℝ (Fin 2)) :
    ‖datumConstant R d‖ ^ 2 = ‖d‖ ^ 2 := by
  change ‖Rect.constantField R d.ofLp‖ ^ 2 = ‖d‖ ^ 2
  rw [Rect.constantField_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Unit-mass constant-datum energy for the actual rectangular stream
operator.  The face data are arbitrary apart from the displayed finite bound. -/
theorem grid_unitEnergy_le_height_bound
    (R : Rect) (h : R.Face → ℝ) {δ : ℝ} (hδ : ∀ x, |h x| ≤ δ)
    (Q : PairSpace (EuclideanSpace ℝ (Fin 2))) :
    streamEnergy 1 (Rect.streamOperator R h)
        (constantMap (datumConstant R) Q) ≤
      (2 + 8 * δ ^ 2) * ‖Q‖ ^ 2 := by
  let c := datumConstant R
  let K := Rect.streamOperator R h
  let p := WithLp.fst Q
  let q := WithLp.snd Q
  have hK : ‖K (c p)‖ ≤ 2 * δ * ‖c p‖ :=
    Rect.streamOperator_norm_apply_le R h (c p) hδ
  have hsub : ‖c q - K (c p)‖ ≤ ‖c q‖ + 2 * δ * ‖c p‖ :=
    (norm_sub_le _ _).trans (add_le_add_right hK _)
  have hsq : ‖c q - K (c p)‖ ^ 2 ≤ (‖c q‖ + 2 * δ * ‖c p‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsub 2
  have hadd : (‖c q‖ + 2 * δ * ‖c p‖) ^ 2 ≤
      2 * (‖c q‖ ^ 2 + (2 * δ * ‖c p‖) ^ 2) := add_sq_le
  have hp : ‖c p‖ ^ 2 = ‖p‖ ^ 2 := datumConstant_unit_norm_sq R p
  have hq : ‖c q‖ ^ 2 = ‖q‖ ^ 2 := datumConstant_unit_norm_sq R q
  simp only [streamEnergy, inv_one, one_mul]
  change ‖c p‖ ^ 2 + ‖c q - K (c p)‖ ^ 2 ≤ (2 + 8 * δ ^ 2) * ‖Q‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖c p‖ ^ 2 + ‖c q - K (c p)‖ ^ 2 ≤
    (2 + 8 * δ ^ 2) * (‖p‖ ^ 2 + ‖q‖ ^ 2)
  nlinarith [sq_nonneg ‖p‖, sq_nonneg (δ * ‖q‖)]

/-- The actual rectangular coarse quadratic compared with the same response at
unit mass.  Both the positive slit and arbitrary bounded face data are retained. -/
theorem grid_coarseQuadratic_abs_sub_unit_le_height_bound
    (R : Rect) (h : R.Face → ℝ) {δ : ℝ} (hδ : ∀ x, |h x| ≤ δ)
    (ν : ℝ) (hν : 0 < ν) (hνlo : (1 / 2 : ℝ) ≤ ν) (hνhi : ν ≤ 3 / 2)
    (Q : PairSpace (EuclideanSpace ℝ (Fin 2))) :
    |inner ℝ Q (coarseOperator ν hν (Rect.streamOperator R h)
      (datumConstant R) (Rect.potZero R) (Rect.solZero R) Q) -
      inner ℝ Q (coarseOperator 1 one_pos (Rect.streamOperator R h)
      (datumConstant R) (Rect.potZero R) (Rect.solZero R) Q)| ≤
      9 * |ν - 1| * ((2 + 8 * δ ^ 2) * ‖Q‖ ^ 2) := by
  have htransport := coarseQuadratic_abs_sub_unit_le_nine
    ν hν hνlo hνhi (Rect.streamOperator R h) (datumConstant R)
    (Rect.potZero R) (Rect.solZero R) Q
  have henergy := grid_unitEnergy_le_height_bound R h hδ Q
  calc
    |inner ℝ Q (coarseOperator ν hν (Rect.streamOperator R h)
        (datumConstant R) (Rect.potZero R) (Rect.solZero R) Q) -
        inner ℝ Q (coarseOperator 1 one_pos (Rect.streamOperator R h)
        (datumConstant R) (Rect.potZero R) (Rect.solZero R) Q)| ≤
        9 * |ν - 1| * streamEnergy 1 (Rect.streamOperator R h)
          (constantMap (datumConstant R) Q) := htransport
    _ ≤ 9 * |ν - 1| * ((2 + 8 * δ ^ 2) * ‖Q‖ ^ 2) :=
      mul_le_mul_of_nonneg_left henergy
        (mul_nonneg (by norm_num) (abs_nonneg _))

private lemma grid_matrixTransportBound_unit_le_height_bound
    (R : Rect) (h : R.Face → ℝ) {δ : ℝ} (hδ : ∀ x, |h x| ≤ δ)
    (ν : ℝ) (hνlo : (1 / 2 : ℝ) ≤ ν) (hνhi : ν ≤ 3 / 2)
    (i j : Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))) :
    coarseMatrixMassTransportBound
      (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
      ν 1 (Rect.streamOperator R h) (datumConstant R) i j ≤
      9 * (2 + 8 * δ ^ 2) := by
  let b := stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))
  let K := Rect.streamOperator R h
  let c := datumConstant R
  let C := 2 + 8 * δ ^ 2
  have hplus : coarseMassTransportBound ν 1 K c (b i + b j) ≤
      9 * streamEnergy 1 K (constantMap c (b i + b j)) :=
    coarseMassTransportBound_unit_le_nine ν hνlo hνhi K c (b i + b j)
  have hminus : coarseMassTransportBound ν 1 K c (b i - b j) ≤
      9 * streamEnergy 1 K (constantMap c (b i - b j)) :=
    coarseMassTransportBound_unit_le_nine ν hνlo hνhi K c (b i - b j)
  have heplus : streamEnergy 1 K (constantMap c (b i + b j)) ≤
      C * ‖b i + b j‖ ^ 2 :=
    grid_unitEnergy_le_height_bound R h hδ (b i + b j)
  have heminus : streamEnergy 1 K (constantMap c (b i - b j)) ≤
      C * ‖b i - b j‖ ^ 2 :=
    grid_unitEnergy_le_height_bound R h hδ (b i - b j)
  have hpara : ‖b i + b j‖ ^ 2 + ‖b i - b j‖ ^ 2 = 4 := by
    rw [parallelogram_law_with_norm ℝ, b.norm_eq_one, b.norm_eq_one]
    norm_num
  have hBsum : coarseMassTransportBound ν 1 K c (b i + b j) +
      coarseMassTransportBound ν 1 K c (b i - b j) ≤
      9 * (streamEnergy 1 K (constantMap c (b i + b j)) +
        streamEnergy 1 K (constantMap c (b i - b j))) := by linarith
  have hEsum : streamEnergy 1 K (constantMap c (b i + b j)) +
      streamEnergy 1 K (constantMap c (b i - b j)) ≤ C * 4 := by
    calc
      streamEnergy 1 K (constantMap c (b i + b j)) +
          streamEnergy 1 K (constantMap c (b i - b j)) ≤
          C * ‖b i + b j‖ ^ 2 + C * ‖b i - b j‖ ^ 2 :=
        add_le_add heplus heminus
      _ = C * (‖b i + b j‖ ^ 2 + ‖b i - b j‖ ^ 2) := by ring
      _ = C * 4 := by rw [hpara]
  change (coarseMassTransportBound ν 1 K c (b i + b j) +
      coarseMassTransportBound ν 1 K c (b i - b j)) / 4 ≤ 9 * C
  nlinarith

/-- Entrywise transport of the literal rectangular coarse matrix against its
unit-mass value.  The parallelogram identity includes the diagonal case `i=j`;
no isotropy or comparison with an identity matrix is used. -/
theorem grid_coarseMatrix_entry_abs_sub_unit_le_height_bound
    (R : Rect) (h : R.Face → ℝ) {δ : ℝ} (hδ : ∀ x, |h x| ≤ δ)
    (ν : ℝ) (hν : 0 < ν) (hνlo : (1 / 2 : ℝ) ≤ ν) (hνhi : ν ≤ 3 / 2)
    (i j : Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))) :
    |coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
      ν hν (Rect.streamOperator R h) (datumConstant R)
      (Rect.potZero R) (Rect.solZero R) i j -
      coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
      1 one_pos (Rect.streamOperator R h) (datumConstant R)
      (Rect.potZero R) (Rect.solZero R) i j| ≤
      9 * (2 + 8 * δ ^ 2) * |ν - 1| := by
  have htransport := MassPerturbation.grid_coarseMatrix_entry_abs_sub_le_transportBound
    R h ν hν 1 one_pos i j
  have hbound := grid_matrixTransportBound_unit_le_height_bound
    R h hδ ν hνlo hνhi i j
  calc
    |coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
        ν hν (Rect.streamOperator R h) (datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j -
        coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
        1 one_pos (Rect.streamOperator R h) (datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j| ≤
        |ν - 1| * coarseMatrixMassTransportBound
          (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
          ν 1 (Rect.streamOperator R h) (datumConstant R) i j := htransport
    _ ≤ |ν - 1| * (9 * (2 + 8 * δ ^ 2)) :=
      mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ = 9 * (2 + 8 * δ ^ 2) * |ν - 1| := by ring

/-- An explicit positive-width mass window for a prescribed entrywise error.
The factor `+1` avoids dividing by the height-dependent energy coefficient. -/
theorem grid_coarseMatrix_entry_abs_sub_unit_le_epsilon
    (R : Rect) (h : R.Face → ℝ) {δ : ℝ} (hδ : ∀ x, |h x| ≤ δ)
    (ν : ℝ) (hν : 0 < ν) (hνlo : (1 / 2 : ℝ) ≤ ν) (hνhi : ν ≤ 3 / 2)
    (i j : Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))))
    (ε : ℝ) (hε : 0 < ε)
    (hclose : |ν - 1| ≤ ε / (9 * (2 + 8 * δ ^ 2) + 1)) :
    |coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
      ν hν (Rect.streamOperator R h) (datumConstant R)
      (Rect.potZero R) (Rect.solZero R) i j -
      coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
      1 one_pos (Rect.streamOperator R h) (datumConstant R)
      (Rect.potZero R) (Rect.solZero R) i j| ≤ ε := by
  let A := 9 * (2 + 8 * δ ^ 2)
  have hC : 0 ≤ 2 + 8 * δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hA : 0 ≤ A := mul_nonneg (by norm_num) hC
  have hden : 0 < A + 1 := by linarith
  have htransport : |coarseMatrix
      (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
      ν hν (Rect.streamOperator R h) (datumConstant R)
      (Rect.potZero R) (Rect.solZero R) i j -
      coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
      1 one_pos (Rect.streamOperator R h) (datumConstant R)
      (Rect.potZero R) (Rect.solZero R) i j| ≤ A * |ν - 1| :=
    grid_coarseMatrix_entry_abs_sub_unit_le_height_bound
      R h hδ ν hν hνlo hνhi i j
  change |ν - 1| ≤ ε / (A + 1) at hclose
  calc
    |coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
        ν hν (Rect.streamOperator R h) (datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j -
        coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
        1 one_pos (Rect.streamOperator R h) (datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j| ≤ A * |ν - 1| := htransport
    _ ≤ A * (ε / (A + 1)) := mul_le_mul_of_nonneg_left hclose hA
    _ = ε * A / (A + 1) := by ring
    _ ≤ ε := (div_le_iff₀ hden).mpr (by nlinarith)

/-- A self-contained explicit mass window.  The cap `1 / 2` in the radius
proves both slit inequalities internally; the other cap gives the prescribed
entrywise error.  The conclusion is uniform in the proof of positive mass used
to form `coarseMatrix`. -/
theorem grid_coarseMatrix_entry_abs_sub_unit_le_epsilon_of_close
    (R : Rect) (h : R.Face → ℝ) {δ : ℝ} (hδ : ∀ x, |h x| ≤ δ)
    (ν : ℝ)
    (i j : Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))))
    (ε : ℝ) (hε : 0 < ε)
    (hclose : |ν - 1| ≤ min (1 / 2 : ℝ)
      (ε / (9 * (2 + 8 * δ ^ 2) + 1))) :
    ∀ hν : 0 < ν,
      |coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
        ν hν (Rect.streamOperator R h) (datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j -
        coarseMatrix (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))
        1 one_pos (Rect.streamOperator R h) (datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j| ≤ ε := by
  have hhalf : |ν - 1| ≤ (1 / 2 : ℝ) := hclose.trans (min_le_left _ _)
  have hclose' : |ν - 1| ≤ ε / (9 * (2 + 8 * δ ^ 2) + 1) :=
    hclose.trans (min_le_right _ _)
  have hνlo : (1 / 2 : ℝ) ≤ ν := by
    have hlo := (abs_le.mp hhalf).1
    linarith
  have hνhi : ν ≤ (3 / 2 : ℝ) := by
    have hhi := (abs_le.mp hhalf).2
    linarith
  intro hν
  exact grid_coarseMatrix_entry_abs_sub_unit_le_epsilon
    R h hδ ν hν hνlo hνhi i j ε hε hclose'

end

end SquareIce.FiniteCell.UnitSlitTransport
