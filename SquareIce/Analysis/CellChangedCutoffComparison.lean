import SquareIce.Analysis.O3ChangingCellRecursion
import SquareIce.Analysis.CellShearOperatorBounds
import SquareIce.Analysis.CellGlobalAverage
import SquareIce.Analysis.O3ChangingCellOuterMoment
import SquareIce.Analysis.FiniteCellNormalizedFluxRateDerivative

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct
open Finset
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation

namespace SquareIce.FiniteCell.ShortInterval

set_option maxHeartbeats 800000

/-- The operator norm of a positive semidefinite matrix is at most its trace. -/
theorem posSemidef_l2_norm_le_trace {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) : ‖A‖ ≤ A.trace := by
  classical
  let h := hA.isHermitian
  rw [h.trace_eq_sum_eigenvalues]
  conv_lhs => rw [h.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (sum_nonneg fun i _ => by
    exact_mod_cast hA.eigenvalues_nonneg i)).2
  intro i
  change |h.eigenvalues i| ≤ _
  rw [abs_of_nonneg (hA.eigenvalues_nonneg i)]
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (mem_univ i)


open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.FiniteCell.CellIsotropy SquareIce.FiniteCell.ConstantStreamResponse
open SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment
open SquareIce.ComponentBandBridge.O3ChangingCellRecursion
open SquareIce.CelisoDuality.AEChangingCellResidual.ConstantShear

/-- Matrix of a datum-space operator in the canonical physical basis. -/
noncomputable def datum2OperatorMatrix4 (T : Datum2 →L[ℝ] Datum2) : Mat :=
  fun i j => inner ℝ (datum2Basis (finSumFinEquiv.symm i))
    (T (datum2Basis (finSumFinEquiv.symm j)))

/-- The actual normalized finite-cell response matrix. -/
noncomputable def normalizedCellMatrix4 (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) : Mat :=
  datum2OperatorMatrix4 (normalizedCellCoarse U g ν hν t)

/-- Coordinates of a datum in the literal four-dimensional matrix basis. -/
noncomputable def datum2Coordinates (Q : Datum2) : Fin 4 → ℝ := fun i =>
  (datum2Basis.repr Q) (finSumFinEquiv.symm i)

lemma datum2OperatorMatrix4_quadratic (T : Datum2 →L[ℝ] Datum2) (Q : Datum2) :
    star (datum2Coordinates Q) ⬝ᵥ (datum2OperatorMatrix4 T *ᵥ datum2Coordinates Q) =
      inner ℝ Q (T Q) := by
  let b := datum2Basis
  have hquad : inner ℝ Q (T Q) = ∑ i, ∑ j,
      (b.repr Q) i * inner ℝ (b i) (T (b j)) * (b.repr Q) j := by
    calc
      inner ℝ Q (T Q) = ∑ j, (b.repr Q) j * inner ℝ Q (T (b j)) := by
        have hsum : T Q = ∑ j, (b.repr Q) j • T (b j) := by
          calc
            T Q = T (∑ j, (b.repr Q) j • b j) := by rw [b.sum_repr]
            _ = _ := by simp
        rw [hsum, inner_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [real_inner_smul_right]
      _ = ∑ j, ∑ i, (b.repr Q) i * inner ℝ (b i) (T (b j)) * (b.repr Q) j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show inner ℝ Q (T (b j)) =
            inner ℝ (∑ i, (b.repr Q) i • b i) (T (b j)) by rw [b.sum_repr]]
        rw [sum_inner, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_smul_left]
        ring
      _ = _ := Finset.sum_comm
  rw [hquad]
  simp only [star_trivial, dotProduct, Matrix.mulVec, datum2OperatorMatrix4,
    datum2Coordinates, Finset.mul_sum]
  symm
  apply Fintype.sum_equiv finSumFinEquiv
  intro i
  apply Fintype.sum_equiv finSumFinEquiv
  intro j
  simp [b, mul_assoc]

lemma normalizedCellMatrix4_quadratic (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (Q : Datum2) :
    star (datum2Coordinates Q) ⬝ᵥ
      (normalizedCellMatrix4 U g ν hν t *ᵥ datum2Coordinates Q) =
        inner ℝ Q (normalizedCellCoarse U g ν hν t Q) := by
  exact datum2OperatorMatrix4_quadratic _ Q

lemma normalizedCellMatrix4_isSymm (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    (normalizedCellMatrix4 U g ν hν t).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  change inner ℝ (datum2Basis (finSumFinEquiv.symm j))
      (normalizedCellCoarse U g ν hν t (datum2Basis (finSumFinEquiv.symm i))) =
    inner ℝ (datum2Basis (finSumFinEquiv.symm i))
      (normalizedCellCoarse U g ν hν t (datum2Basis (finSumFinEquiv.symm j)))
  rw [real_inner_comm]
  exact normalizedCellCoarse_isSymmetric U g ν hν t _ _

lemma datum2Coordinates_eq_datumCoord (Q : Datum2) :
    datum2Coordinates Q = datumCoord (datumOf Q) := by
  funext i
  obtain ⟨j, hj⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective i
  rw [← hj]
  rcases j with k | k
  · change datumCoordinates
      (FiniteCell.pair (WithLp.fst Q) (WithLp.snd Q))
        ((finSumFinEquiv (m := 2) (n := 2)) (Sum.inl k)) = _
    rw [datumCoordinates_pair_inl]
    fin_cases k <;> rfl
  · change datumCoordinates
      (FiniteCell.pair (WithLp.fst Q) (WithLp.snd Q))
        ((finSumFinEquiv (m := 2) (n := 2)) (Sum.inr k)) = _
    rw [datumCoordinates_pair_inr]
    fin_cases k <;> rfl

lemma datum2Coordinates_pairOf (X : Datum) :
    datum2Coordinates (pairOf X) = datumCoord X := by
  rw [datum2Coordinates_eq_datumCoord, datumOf_pairOf]

lemma datum2Coordinates_surjective (x : Fin 4 → ℝ) :
    ∃ Q : Datum2, datum2Coordinates Q = x := by
  let X : Datum := ((x 0, x 1), (x 2, x 3))
  refine ⟨pairOf X, ?_⟩
  rw [datum2Coordinates_pairOf]
  funext i
  fin_cases i <;> simp [X, datumCoord]

lemma normalizedCellMatrix4_posSemidef (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    (normalizedCellMatrix4 U g ν hν t).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_iff_isSymm.mpr (normalizedCellMatrix4_isSymm U g ν hν t)
  · intro x
    obtain ⟨Q, rfl⟩ := datum2Coordinates_surjective x
    rw [normalizedCellMatrix4_quadratic, normalizedCellCoarse_quadratic]
    exact coarseOperator_quadratic_nonneg ν hν
      (streamOperator U g) (datumConstant U) (potZero U) (solZero U) _


/-- Constant-height gauging commutes with diagonal normalization; the normalized
shear amplitude is `c/s`. -/
lemma shearDatum_diagonalScale {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : t ≠ 0)
    (hts : t ^ 2 = s⁻¹) (c : ℝ) (X : Datum2) :
    shearDatum c (datumDiagonalScale t X) =
      datumDiagonalScale t (shearDatum (c / s) X) := by
  apply pair_ext
  · simp [shearDatum, datumDiagonalScale]
  · apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;>
      simp [shearDatum, datumDiagonalScale, vectorOf, planeOf, constantData] <;>
      field_simp [ht, hs.ne'] <;> rw [hts] <;> field_simp [hs.ne']

lemma datum2Coordinates_shearDatum (c : ℝ) (X : Datum2) :
    datum2Coordinates (shearDatum c X) = shearMatrix c *ᵥ datum2Coordinates X := by
  rw [datum2Coordinates_eq_datumCoord, datum2Coordinates_eq_datumCoord,
    shearDatum_eq_pairOf, datumOf_pairOf, shearMatrix_mulVec_datumCoord]

lemma sheared_normalizedCellMatrix4_quadratic (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t c : ℝ) (X : Datum2) :
    star (datum2Coordinates X) ⬝ᵥ
      (shearedCellMatrix (normalizedCellMatrix4 U g ν hν t) c *ᵥ
        datum2Coordinates X) =
      inner ℝ (shearDatum c X) (normalizedCellCoarse U g ν hν t (shearDatum c X)) := by
  rw [shearedCellMatrix, dotProduct_conjTranspose_mul_mul,
    ← datum2Coordinates_shearDatum, normalizedCellMatrix4_quadratic]

/-- The microscopic `celosc2` estimate transported to the actual normalized
finite-cell matrix coordinates. -/
theorem normalizedCellCoarse_add_oscillation_quadratic_le
    (U : Rect) {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ}
    (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹) (g ψ : Rect.Face U → ℝ)
    (c δ : ℝ) (hδ : ∀ x, |ψ x - c| ≤ δ) (X : Datum2) :
    inner ℝ X (normalizedCellCoarse U (fun x => g x + ψ x) ν hν t X) ≤
      (1 + (2 * δ) / ν) ^ 2 *
        inner ℝ (shearDatum (c / s) X)
          (normalizedCellCoarse U g ν hν t (shearDatum (c / s) X)) := by
  rw [normalizedCellCoarse_quadratic, normalizedCellCoarse_quadratic,
    ← shearDatum_diagonalScale hs ht hts]
  exact cellCoarse_add_oscillation_quadratic_le
    U hν g ψ c δ hδ (datumDiagonalScale t X)


lemma shearedCellMatrix_quadratic_le_gauge {s H : ℝ} (hs : 0 < s)
    (A : Mat) (c : ℝ) (hc : |c| ≤ H) (x : Euc4) :
    star x ⬝ᵥ (shearedCellMatrix A (c / s) *ᵥ x) ≤
      star x ⬝ᵥ (A *ᵥ x) +
        (4 * H / s + 4 * H ^ 2 / s ^ 2) * ‖A‖ * ‖x‖ ^ 2 := by
  have hH : 0 ≤ H := (abs_nonneg c).trans hc
  have hc2 : c ^ 2 ≤ H ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg c) hH).mpr hc
    simpa only [sq_abs] using h
  have h := normalized_gauged_dotProduct_le_add_operator_error hs A c x
  change star x ⬝ᵥ (shearedCellMatrix A (c / s) *ᵥ x) ≤ _ at h
  calc
    _ ≤ star x ⬝ᵥ (A *ᵥ x) +
        (4 * |c| / s + 4 * c ^ 2 / s ^ 2) * ‖A‖ * ‖x‖ ^ 2 := h
    _ ≤ _ := by
      have hcs : |c| / s ≤ H / s := by gcongr
      have hc2s : c ^ 2 / s ^ 2 ≤ H ^ 2 / s ^ 2 := by gcongr
      have hn : 0 ≤ ‖A‖ * ‖x‖ ^ 2 := mul_nonneg (norm_nonneg _) (sq_nonneg _)
      have hcoef : 4 * |c| / s + 4 * c ^ 2 / s ^ 2 ≤
          4 * H / s + 4 * H ^ 2 / s ^ 2 := by
        linear_combination 4 * hcs + 4 * hc2s
      have hmul := mul_le_mul_of_nonneg_right hcoef hn
      nlinarith

lemma shearedCellMatrix_quadratic_le_six {s H : ℝ} (hs : 0 < s)
    (A : Mat) (c : ℝ) (hc : |c| ≤ H) (x : Euc4) :
    star x ⬝ᵥ (shearedCellMatrix A (c / s) *ᵥ x) ≤
      6 * (1 + H ^ 2 / s ^ 2) * ‖A‖ * ‖x‖ ^ 2 := by
  have hH : 0 ≤ H := (abs_nonneg c).trans hc
  have hg := shearedCellMatrix_quadratic_le_gauge hs A c hc x
  have hb : star x ⬝ᵥ (A *ᵥ x) ≤ ‖A‖ * ‖x‖ ^ 2 := by
    calc
      star x ⬝ᵥ (A *ᵥ x) ≤ |star x ⬝ᵥ (A *ᵥ x)| := le_abs_self _
      _ ≤ ‖A‖ * ‖x‖ * ‖x‖ := abs_dotProduct_mulVec_le_l2 A x x
      _ = ‖A‖ * ‖x‖ ^ 2 := by ring
  have hsquare : 4 * H / s ≤ 2 + 2 * H ^ 2 / s ^ 2 := by
    calc
      4 * H / s = 4 * (H / s) := by ring
      _ ≤ 2 + 2 * (H / s) ^ 2 := by nlinarith [sq_nonneg (H / s - 1)]
      _ = 2 + 2 * H ^ 2 / s ^ 2 := by field_simp [hs.ne']
  have hn : 0 ≤ ‖A‖ * ‖x‖ ^ 2 := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hcoef : 4 * H / s + 4 * H ^ 2 / s ^ 2 ≤ 2 + 6 * H ^ 2 / s ^ 2 := by
    linear_combination hsquare
  have hmul := mul_le_mul_of_nonneg_right hcoef hn
  have hmul' : (4 * H / s + 4 * H ^ 2 / s ^ 2) * ‖A‖ * ‖x‖ ^ 2 ≤
      (2 + 6 * H ^ 2 / s ^ 2) * (‖A‖ * ‖x‖ ^ 2) := by
    calc
      _ = (4 * H / s + 4 * H ^ 2 / s ^ 2) * (‖A‖ * ‖x‖ ^ 2) := by ring
      _ ≤ _ := hmul
  calc
    _ ≤ star x ⬝ᵥ (A *ᵥ x) +
        (4 * H / s + 4 * H ^ 2 / s ^ 2) * ‖A‖ * ‖x‖ ^ 2 := hg
    _ ≤ ‖A‖ * ‖x‖ ^ 2 +
        (4 * H / s + 4 * H ^ 2 / s ^ 2) * ‖A‖ * ‖x‖ ^ 2 := by linarith
    _ ≤ ‖A‖ * ‖x‖ ^ 2 + (2 + 6 * H ^ 2 / s ^ 2) * (‖A‖ * ‖x‖ ^ 2) := by
      exact add_le_add (le_refl _) hmul'
    _ = (3 + 6 * H ^ 2 / s ^ 2) * (‖A‖ * ‖x‖ ^ 2) := by ring
    _ ≤ (6 + 6 * H ^ 2 / s ^ 2) * (‖A‖ * ‖x‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ hn
      linarith
    _ = 6 * (1 + H ^ 2 / s ^ 2) * ‖A‖ * ‖x‖ ^ 2 := by ring

/-- One actual cell of the changed-cutoff upper comparison in datum form. -/
theorem normalizedCellCoarse_add_oscillation_datum_le
    (U : Rect) {ν s H : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ}
    (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹) (g ψ : Rect.Face U → ℝ)
    (c δ : ℝ) (hδ : ∀ z, |ψ z - c| ≤ δ) (hc : |c| ≤ H) (X : Datum2) :
    let A := normalizedCellMatrix4 U g ν hν t
    let y : Euc4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm (datum2Coordinates X)
    inner ℝ X (normalizedCellCoarse U (fun z => g z + ψ z) ν hν t X) ≤
      inner ℝ X (normalizedCellCoarse U g ν hν t X) +
        ((4 * H / s + 4 * H ^ 2 / s ^ 2) * ‖A‖ +
          24 * (δ / ν + δ ^ 2 / ν ^ 2) * (1 + H ^ 2 / s ^ 2) * ‖A‖) * ‖y‖ ^ 2 := by
  dsimp only
  let A := normalizedCellMatrix4 U g ν hν t
  let y : Euc4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm (datum2Coordinates X)
  have hosc := normalizedCellCoarse_add_oscillation_quadratic_le
    U hν hs ht hts g ψ c δ hδ X
  rw [← sheared_normalizedCellMatrix4_quadratic U g ν hν t (c / s) X] at hosc
  have hg := shearedCellMatrix_quadratic_le_gauge hs A c hc y
  have hb := shearedCellMatrix_quadratic_le_six hs A c hc y
  have hδ0 : 0 ≤ δ := delta_nonneg_of_bound U hδ
  have hf : 0 ≤ (1 + (2 * δ) / ν) ^ 2 - 1 := by
    have hz : 0 ≤ 2 * δ / ν := by positivity
    nlinarith [sq_nonneg (2 * δ / ν)]
  have hmul := mul_le_mul_of_nonneg_left hb hf
  have hfac : (1 + (2 * δ) / ν) ^ 2 - 1 =
      4 * (δ / ν + δ ^ 2 / ν ^ 2) := by
    field_simp [hν.ne']
    ring
  change star y ⬝ᵥ (shearedCellMatrix A (c / s) *ᵥ y) ≤ _ at hg
  calc
    inner ℝ X (normalizedCellCoarse U (fun z => g z + ψ z) ν hν t X) ≤
        (1 + (2 * δ) / ν) ^ 2 *
          (star y ⬝ᵥ (shearedCellMatrix A (c / s) *ᵥ y)) := hosc
    _ = star y ⬝ᵥ (shearedCellMatrix A (c / s) *ᵥ y) +
        ((1 + (2 * δ) / ν) ^ 2 - 1) *
          (star y ⬝ᵥ (shearedCellMatrix A (c / s) *ᵥ y)) := by ring
    _ ≤ (star y ⬝ᵥ (A *ᵥ y) +
          (4 * H / s + 4 * H ^ 2 / s ^ 2) * ‖A‖ * ‖y‖ ^ 2) +
        ((1 + (2 * δ) / ν) ^ 2 - 1) *
          (6 * (1 + H ^ 2 / s ^ 2) * ‖A‖ * ‖y‖ ^ 2) :=
      add_le_add hg hmul
    _ = star y ⬝ᵥ (A *ᵥ y) +
      ((4 * H / s + 4 * H ^ 2 / s ^ 2) * ‖A‖ +
        24 * (δ / ν + δ ^ 2 / ν ^ 2) * (1 + H ^ 2 / s ^ 2) * ‖A‖) * ‖y‖ ^ 2 := by
      rw [hfac]
      ring
    _ = inner ℝ X (normalizedCellCoarse U g ν hν t X) +
      ((4 * H / s + 4 * H ^ 2 / s ^ 2) * ‖A‖ +
        24 * (δ / ν + δ ^ 2 / ν ^ 2) * (1 + H ^ 2 / s ^ 2) * ‖A‖) * ‖y‖ ^ 2 := by
      have hold : star y ⬝ᵥ (A *ᵥ y) =
          inner ℝ X (normalizedCellCoarse U g ν hν t X) := by
        change star (datum2Coordinates X) ⬝ᵥ
          (normalizedCellMatrix4 U g ν hν t *ᵥ datum2Coordinates X) = _
        exact normalizedCellMatrix4_quadratic U g ν hν t X
      rw [hold]

/-- Matrix form of the one-cell changed-cutoff comparison. -/
theorem normalizedCellCoarse_add_oscillation_matrix_quadratic_le
    (U : Rect) {ν s H : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ}
    (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹) (g ψ : Rect.Face U → ℝ)
    (c δ : ℝ) (hδ : ∀ z, |ψ z - c| ≤ δ) (hc : |c| ≤ H) (x : Euc4) :
    let A := normalizedCellMatrix4 U g ν hν t
    let B := normalizedCellMatrix4 U (fun z => g z + ψ z) ν hν t
    star x ⬝ᵥ (B *ᵥ x) ≤ star x ⬝ᵥ (A *ᵥ x) +
      ((4 * H / s + 4 * H ^ 2 / s ^ 2) * ‖A‖ +
        24 * (δ / ν + δ ^ 2 / ν ^ 2) * (1 + H ^ 2 / s ^ 2) * ‖A‖) * ‖x‖ ^ 2 := by
  dsimp only
  obtain ⟨X, hX⟩ := datum2Coordinates_surjective x
  let y : Euc4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm (datum2Coordinates X)
  have hy : y = x := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    exact congrFun hX i
  rw [← hy]
  have hnew : star y ⬝ᵥ
      (normalizedCellMatrix4 U (fun z => g z + ψ z) ν hν t *ᵥ y) =
      inner ℝ X (normalizedCellCoarse U (fun z => g z + ψ z) ν hν t X) := by
    change star (datum2Coordinates X) ⬝ᵥ
      (normalizedCellMatrix4 U (fun z => g z + ψ z) ν hν t *ᵥ
        datum2Coordinates X) = _
    exact normalizedCellMatrix4_quadratic U (fun z => g z + ψ z) ν hν t X
  have hold : star y ⬝ᵥ (normalizedCellMatrix4 U g ν hν t *ᵥ y) =
      inner ℝ X (normalizedCellCoarse U g ν hν t X) := by
    change star (datum2Coordinates X) ⬝ᵥ
      (normalizedCellMatrix4 U g ν hν t *ᵥ datum2Coordinates X) = _
    exact normalizedCellMatrix4_quadratic U g ν hν t X
  rw [hnew, hold]
  exact normalizedCellCoarse_add_oscillation_datum_le
    U hν hs ht hts g ψ c δ hδ hc X


lemma dotProduct_convexCombination {ι : Type*} (v : Finset ι) (w : ι → ℝ)
    (A : ι → Mat) (x : Fin 4 → ℝ) :
    star x ⬝ᵥ (convexCombination v w A *ᵥ x) =
      ∑ i ∈ v, w i * (star x ⬝ᵥ (A i *ᵥ x)) := by
  simp only [convexCombination, Matrix.sum_mulVec, dotProduct_sum,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma convexCombination_isSymm {ι : Type*} (v : Finset ι) (w : ι → ℝ)
    (A : ι → Mat) (hA : ∀ i ∈ v, (A i).IsSymm) :
    (convexCombination v w A).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [convexCombination, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [(hA k hk).apply]

lemma convexCombination_posSemidef {ι : Type*} (v : Finset ι) (w : ι → ℝ)
    (A : ι → Mat) (hw : ∀ i ∈ v, 0 ≤ w i) (hA : ∀ i ∈ v, (A i).PosSemidef) :
    (convexCombination v w A).PosSemidef := by
  exact Matrix.posSemidef_sum v (fun i hi => (hA i hi).smul (hw i hi))

/-- Normalized local-to-global subadditivity on the actual contiguous tiles. -/
theorem normalizedCellMatrix4_large_le_tileAverage
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (g : Rect.Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    let Q := smallSquare r hr
    let A := fun q : Fin N × Fin N => normalizedCellMatrix4 Q
      (restrictTileFace N r hN hr q g) ν hν t
    ((convexCombination Finset.univ (fun _ => tileMass N r hN hr) A) -
      normalizedCellMatrix4 (largeSquare N r hN hr) g ν hν t).PosSemidef := by
  dsimp only
  let U := largeSquare N r hN hr
  let Q := smallSquare r hr
  let A := fun q : Fin N × Fin N => normalizedCellMatrix4 Q
    (restrictTileFace N r hN hr q g) ν hν t
  have hnew : (normalizedCellMatrix4 U g ν hν t).IsSymm :=
    normalizedCellMatrix4_isSymm U g ν hν t
  have havg : (convexCombination Finset.univ (fun _ => tileMass N r hN hr) A).IsSymm :=
    convexCombination_isSymm _ _ _ (fun q _ => normalizedCellMatrix4_isSymm _ _ _ _ _)
  apply posSemidef_sub_of_dotProduct_le hnew havg
  intro x
  obtain ⟨X, rfl⟩ := datum2Coordinates_surjective x
  calc
    star (datum2Coordinates X) ⬝ᵥ
        (normalizedCellMatrix4 U g ν hν t *ᵥ datum2Coordinates X) =
      inner ℝ X (normalizedCellCoarse U g ν hν t X) :=
        normalizedCellMatrix4_quadratic U g ν hν t X
    _ = inner ℝ (datumDiagonalScale t X)
        (CelisoDuality.cellCoarse U g ν hν (datumDiagonalScale t X)) :=
      normalizedCellCoarse_quadratic U g ν hν t X
    _ ≤ ∑ q : Fin N × Fin N, tileMass N r hN hr *
        inner ℝ (datumDiagonalScale t X) (coarseOperator ν hν
          (streamOperator Q (restrictTileFace N r hN hr q g))
          (datumConstant Q) (potZero Q) (solZero Q) (datumDiagonalScale t X)) := by
      exact tile_coarse_quadratic_le N r hN hr g ν hν (datumDiagonalScale t X)
    _ = ∑ q : Fin N × Fin N, tileMass N r hN hr *
        inner ℝ X (normalizedCellCoarse Q (restrictTileFace N r hN hr q g) ν hν t X) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [normalizedCellCoarse_quadratic]
    _ = ∑ q : Fin N × Fin N, tileMass N r hN hr *
        (star (datum2Coordinates X) ⬝ᵥ (A q *ᵥ datum2Coordinates X)) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [normalizedCellMatrix4_quadratic]
    _ = star (datum2Coordinates X) ⬝ᵥ
        ((convexCombination Finset.univ (fun _ => tileMass N r hN hr) A) *ᵥ
          datum2Coordinates X) := by
      rw [dotProduct_convexCombination]





lemma datum2OperatorMatrix4_mulVec (T : Datum2 →L[ℝ] Datum2) (Q : Datum2) :
    datum2OperatorMatrix4 T *ᵥ datum2Coordinates Q =
      datum2Coordinates (T Q) := by
  let b := datum2Basis
  have hsum : T Q = ∑ j, (b.repr Q) j • T (b j) := by
    calc
      T Q = T (∑ j, (b.repr Q) j • b j) := by rw [b.sum_repr]
      _ = _ := by simp
  funext i
  let k := (finSumFinEquiv (m := 2) (n := 2)).symm i
  simp only [Matrix.mulVec, dotProduct, datum2OperatorMatrix4, datum2Coordinates]
  change (∑ j : Fin 4, inner ℝ (b k) (T (b ((finSumFinEquiv (m := 2) (n := 2)).symm j))) *
      (b.repr Q) ((finSumFinEquiv (m := 2) (n := 2)).symm j)) = (b.repr (T Q)) k
  rw [b.repr_apply_apply, hsum, inner_sum]
  simp_rw [real_inner_smul_right]
  symm
  apply Fintype.sum_equiv (finSumFinEquiv (m := 2) (n := 2))
  intro j
  simp [mul_comm]

/-- The genuine unnormalized cell operator as a continuous linear map. -/
noncomputable def rawCellCLM (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) : Datum2 →L[ℝ] Datum2 :=
  Module.End.toContinuousLinearMap (𝕜 := ℝ) Datum2
    (coarseOperator ν hν (streamOperator U g) (datumConstant U)
      (potZero U) (solZero U))

/-- Raw cell matrix in the same canonical coordinates as its normalized form. -/
noncomputable def rawCellMatrix4 (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) : Mat :=
  datum2OperatorMatrix4 (rawCellCLM U g ν hν)

lemma rawCellMatrix4_eq_coarseMatrix4 (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) :
    rawCellMatrix4 U g ν hν = coarseMatrix4 ν hν (streamOperator U g)
      (datumConstant U) (potZero U) (solZero U) := rfl

lemma rawCellMatrix4_quadratic (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    star (datum2Coordinates Q) ⬝ᵥ (rawCellMatrix4 U g ν hν *ᵥ datum2Coordinates Q) =
      inner ℝ Q (coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U) Q) := by
  exact datum2OperatorMatrix4_quadratic _ Q

lemma rawCellMatrix4_mulVec (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    rawCellMatrix4 U g ν hν *ᵥ datum2Coordinates Q =
      datum2Coordinates (coarseOperator ν hν (streamOperator U g)
        (datumConstant U) (potZero U) (solZero U) Q) := by
  exact datum2OperatorMatrix4_mulVec _ Q

lemma rawCellMatrix4_isSymm (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) :
    (rawCellMatrix4 U g ν hν).IsSymm := by
  rw [rawCellMatrix4_eq_coarseMatrix4]
  exact coarseMatrix4_isSymm _ _ _ _ _ _

lemma rawCellMatrix4_posDef (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) : (rawCellMatrix4 U g ν hν).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (rawCellMatrix4_isSymm U g ν hν))
  intro x hx
  obtain ⟨X, rfl⟩ := datum2Coordinates_surjective x
  have hX : X ≠ 0 := by
    intro hX
    apply hx
    rw [hX]
    funext i
    simp [datum2Coordinates]
  rw [rawCellMatrix4_quadratic]
  exact NormalizedFluxRateDerivative.grid_coarseQuadratic_pos_of_ne_zero
    U g hν X hX

/-- Physical potential/flux exchange in matrix coordinates. -/
def exchangeMatrix4 : Mat :=
  ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]]

lemma datum2Coordinates_exchange (Q : Datum2) :
    exchangeMatrix4 *ᵥ datum2Coordinates Q =
      datum2Coordinates (exchange (EuclideanSpace ℝ (Fin 2)) Q) := by
  rw [datum2Coordinates_eq_datumCoord, datum2Coordinates_eq_datumCoord]
  funext i
  fin_cases i <;>
    simp [exchangeMatrix4, datumCoord, datumOf, planeOf, exchange_apply_fst,
      exchange_apply_snd,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma exchangeMatrix4_mul_self : exchangeMatrix4 * exchangeMatrix4 = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  obtain ⟨Q, rfl⟩ := datum2Coordinates_surjective x
  rw [← Matrix.mulVec_mulVec, datum2Coordinates_exchange,
    datum2Coordinates_exchange, exchange_exchange, Matrix.one_mulVec]

lemma exchangeMatrix4_isSymm : exchangeMatrix4.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [exchangeMatrix4]

lemma exchangeMatrix4_conjTranspose : exchangeMatrix4ᴴ = exchangeMatrix4 := by
  exact exchangeMatrix4_isSymm

lemma exchangeMatrix4_dotProduct_self (x : Fin 4 → ℝ) :
    star (exchangeMatrix4 *ᵥ x) ⬝ᵥ (exchangeMatrix4 *ᵥ x) = star x ⬝ᵥ x := by
  have h := dotProduct_conjTranspose_mul_mul (1 : Mat) exchangeMatrix4 x
  rw [exchangeMatrix4_conjTranspose, Matrix.mul_one, exchangeMatrix4_mul_self,
    Matrix.one_mulVec] at h
  simp only [Matrix.one_mulVec] at h
  exact h.symm

/-- The diagonal datum normalization matrix. -/
noncomputable def scaleMatrix4 (t : ℝ) : Mat := Matrix.diagonal ![t, t, t⁻¹, t⁻¹]

lemma datum2Coordinates_diagonalScale (t : ℝ) (Q : Datum2) :
    scaleMatrix4 t *ᵥ datum2Coordinates Q =
      datum2Coordinates (datumDiagonalScale t Q) := by
  rw [datum2Coordinates_eq_datumCoord, datum2Coordinates_eq_datumCoord]
  funext i
  fin_cases i <;>
    simp [scaleMatrix4, datumCoord, datumOf, planeOf, datumDiagonalScale,
      Matrix.mulVec_diagonal]


lemma normalizedCellMatrix4_mulVec (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (Q : Datum2) :
    normalizedCellMatrix4 U g ν hν t *ᵥ datum2Coordinates Q =
      datum2Coordinates (normalizedCellCoarse U g ν hν t Q) := by
  exact datum2OperatorMatrix4_mulVec _ Q

lemma normalizedCellMatrix4_eq_scaleMatrix4_mul (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    normalizedCellMatrix4 U g ν hν t =
      scaleMatrix4 t * rawCellMatrix4 U g ν hν * scaleMatrix4 t := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  obtain ⟨X, rfl⟩ := datum2Coordinates_surjective x
  rw [normalizedCellMatrix4_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    datum2Coordinates_diagonalScale, rawCellMatrix4_mulVec,
    datum2Coordinates_diagonalScale]
  rfl

lemma normalizedCellMatrix4_inverse_eq (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    (normalizedCellMatrix4 U g ν hν t)⁻¹ =
      (scaleMatrix4 t)⁻¹ * (rawCellMatrix4 U g ν hν)⁻¹ * (scaleMatrix4 t)⁻¹ := by
  rw [normalizedCellMatrix4_eq_scaleMatrix4_mul, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev, Matrix.mul_assoc]

lemma scaleMatrix4_inverse {t : ℝ} (ht : t ≠ 0) :
    (scaleMatrix4 t)⁻¹ = scaleMatrix4 t⁻¹ := by
  apply Matrix.inv_eq_right_inv
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  obtain ⟨Q, rfl⟩ := datum2Coordinates_surjective x
  rw [← Matrix.mulVec_mulVec, datum2Coordinates_diagonalScale,
    datum2Coordinates_diagonalScale, Matrix.one_mulVec]
  congr 1
  apply pair_ext <;> simp [datumDiagonalScale, ht]

lemma datum2Coordinates_diagonalScale_inv {t : ℝ} (ht : t ≠ 0) (Q : Datum2) :
    (scaleMatrix4 t)⁻¹ *ᵥ datum2Coordinates Q =
      datum2Coordinates (datumDiagonalScale t⁻¹ Q) := by
  rw [scaleMatrix4_inverse ht, datum2Coordinates_diagonalScale]

lemma datumDiagonalScale_exchange (t : ℝ) (Q : Datum2) :
    datumDiagonalScale t (exchange (EuclideanSpace ℝ (Fin 2)) Q) =
      exchange (EuclideanSpace ℝ (Fin 2)) (datumDiagonalScale t⁻¹ Q) := by
  apply pair_ext <;> simp [datumDiagonalScale]

lemma exchangeMatrix4_mul_scaleMatrix4_inverse {t : ℝ} (ht : t ≠ 0) :
    exchangeMatrix4 * (scaleMatrix4 t)⁻¹ = scaleMatrix4 t * exchangeMatrix4 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  obtain ⟨Q, rfl⟩ := datum2Coordinates_surjective x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    datum2Coordinates_diagonalScale_inv ht, datum2Coordinates_exchange,
    datum2Coordinates_exchange, datum2Coordinates_diagonalScale,
    datumDiagonalScale_exchange]

lemma scaleMatrix4_inverse_mul_exchangeMatrix4 {t : ℝ} (ht : t ≠ 0) :
    (scaleMatrix4 t)⁻¹ * exchangeMatrix4 = exchangeMatrix4 * scaleMatrix4 t := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  obtain ⟨Q, rfl⟩ := datum2Coordinates_surjective x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    datum2Coordinates_exchange, datum2Coordinates_diagonalScale_inv ht,
    datum2Coordinates_diagonalScale, datum2Coordinates_exchange]
  have h := datumDiagonalScale_exchange t⁻¹ Q
  simp only [inv_inv] at h
  exact congrArg datum2Coordinates h

lemma datumDiagonalScale_eq_zero_iff {t : ℝ} (ht : t ≠ 0) (Q : Datum2) :
    datumDiagonalScale t Q = 0 ↔ Q = 0 := by
  constructor
  · intro h
    apply pair_ext
    · have hp := congrArg WithLp.fst h
      change t • WithLp.fst Q = 0 at hp
      exact (smul_eq_zero.mp hp).resolve_left ht
    · have hq := congrArg WithLp.snd h
      change t⁻¹ • WithLp.snd Q = 0 at hq
      exact (smul_eq_zero.mp hq).resolve_left (inv_ne_zero ht)
  · rintro rfl
    apply pair_ext <;> simp [datumDiagonalScale]

lemma normalizedCellMatrix4_posDef (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : t ≠ 0) :
    (normalizedCellMatrix4 U g ν hν t).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (normalizedCellMatrix4_isSymm U g ν hν t))
  intro x hx
  obtain ⟨X, rfl⟩ := datum2Coordinates_surjective x
  have hX : X ≠ 0 := by
    intro hX
    apply hx
    rw [hX]
    funext i
    simp [datum2Coordinates]
  rw [normalizedCellMatrix4_quadratic, normalizedCellCoarse_quadratic]
  exact NormalizedFluxRateDerivative.grid_coarseQuadratic_pos_of_ne_zero
    U g hν (datumDiagonalScale t X)
    (fun hzero => hX ((datumDiagonalScale_eq_zero_iff ht X).mp hzero))

/-- The coarse linear equivalence on the actual rectangular cell. -/
noncomputable def rawCellEquiv (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) : Datum2 ≃ₗ[ℝ] Datum2 :=
  coarseEquiv ν hν (streamOperator U g) (datumConstant U) (datumMean U)
    (potZero U) (solZero U) (datum_mean_constant U)
    (datum_mean_potZero U) (datum_mean_solZero U)

/-- The finite-cell dual operator on the same rectangle. -/
noncomputable def rawCellDualOperator (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) : Datum2 →ₗ[ℝ] Datum2 :=
  dualCoarseOperator ν hν (streamOperator U g) (datumConstant U) (datumMean U)
    (potZero U) (solZero U) (datum_mean_constant U)
    (datum_mean_potZero U) (datum_mean_solZero U)

/-- The finite-cell dual operator bundled as a continuous linear map. -/
noncomputable def rawCellDualCLM (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) : Datum2 →L[ℝ] Datum2 :=
  Module.End.toContinuousLinearMap (𝕜 := ℝ) Datum2 (rawCellDualOperator U g ν hν)

/-- Matrix of the finite-cell dual operator. -/
noncomputable def rawCellDualMatrix4 (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) : Mat :=
  datum2OperatorMatrix4 (rawCellDualCLM U g ν hν)

lemma rawCellMatrix4_inverse_mulVec (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    (rawCellMatrix4 U g ν hν)⁻¹ *ᵥ datum2Coordinates Q =
      datum2Coordinates ((rawCellEquiv U g ν hν).symm Q) := by
  let _ : Invertible (rawCellMatrix4 U g ν hν) :=
    (rawCellMatrix4_posDef U g ν hν).isUnit.invertible
  have hmul := rawCellMatrix4_mulVec U g ν hν ((rawCellEquiv U g ν hν).symm Q)
  have hval : rawCellMatrix4 U g ν hν *ᵥ
      datum2Coordinates ((rawCellEquiv U g ν hν).symm Q) = datum2Coordinates Q := by
    rw [hmul]
    exact congrArg datum2Coordinates ((rawCellEquiv U g ν hν).apply_symm_apply Q)
  rw [← hval, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]

lemma rawCellDualMatrix4_eq_exchange_inverse (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) :
    rawCellDualMatrix4 U g ν hν =
      exchangeMatrix4 * (rawCellMatrix4 U g ν hν)⁻¹ * exchangeMatrix4 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  obtain ⟨Q, rfl⟩ := datum2Coordinates_surjective x
  rw [rawCellDualMatrix4, datum2OperatorMatrix4_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, datum2Coordinates_exchange, rawCellMatrix4_inverse_mulVec,
    datum2Coordinates_exchange]
  rfl

lemma rawCellDualMatrix4_quadratic (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    star (datum2Coordinates Q) ⬝ᵥ
      (rawCellDualMatrix4 U g ν hν *ᵥ datum2Coordinates Q) =
        inner ℝ Q (rawCellDualOperator U g ν hν Q) := by
  exact datum2OperatorMatrix4_quadratic _ Q

lemma rawCellDual_quadratic_le (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    star (datum2Coordinates Q) ⬝ᵥ
      (rawCellDualMatrix4 U g ν hν *ᵥ datum2Coordinates Q) ≤
        star (datum2Coordinates Q) ⬝ᵥ (rawCellMatrix4 U g ν hν *ᵥ datum2Coordinates Q) := by
  rw [rawCellDualMatrix4_quadratic, rawCellMatrix4_quadratic]
  exact grid_dualCoarse_le_coarse U g ν hν Q

lemma scaleMatrix4_isSymm (t : ℝ) : (scaleMatrix4 t).IsSymm := by
  exact Matrix.isSymm_diagonal _

lemma scaleMatrix4_conjTranspose (t : ℝ) : (scaleMatrix4 t)ᴴ = scaleMatrix4 t := by
  exact scaleMatrix4_isSymm t

lemma normalizedDual_scale_factor (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : t ≠ 0) :
    exchangeMatrix4 * (normalizedCellMatrix4 U g ν hν t)⁻¹ * exchangeMatrix4 =
      scaleMatrix4 t * rawCellDualMatrix4 U g ν hν * scaleMatrix4 t := by
  rw [normalizedCellMatrix4_inverse_eq]
  calc
    exchangeMatrix4 * ((scaleMatrix4 t)⁻¹ * (rawCellMatrix4 U g ν hν)⁻¹ *
        (scaleMatrix4 t)⁻¹) * exchangeMatrix4 =
      (exchangeMatrix4 * (scaleMatrix4 t)⁻¹) * (rawCellMatrix4 U g ν hν)⁻¹ *
        ((scaleMatrix4 t)⁻¹ * exchangeMatrix4) := by
          simp only [Matrix.mul_assoc]
    _ = (scaleMatrix4 t * exchangeMatrix4) * (rawCellMatrix4 U g ν hν)⁻¹ *
        (exchangeMatrix4 * scaleMatrix4 t) := by
          rw [exchangeMatrix4_mul_scaleMatrix4_inverse ht,
            scaleMatrix4_inverse_mul_exchangeMatrix4 ht]
    _ = scaleMatrix4 t * rawCellDualMatrix4 U g ν hν * scaleMatrix4 t := by
          rw [rawCellDualMatrix4_eq_exchange_inverse]
          simp only [Matrix.mul_assoc]

lemma normalizedDual_quadratic_eq_scaled_raw (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : t ≠ 0) (Q : Datum2) :
    star (datum2Coordinates Q) ⬝ᵥ
      ((exchangeMatrix4 * (normalizedCellMatrix4 U g ν hν t)⁻¹ * exchangeMatrix4) *ᵥ
        datum2Coordinates Q) =
      star (datum2Coordinates (datumDiagonalScale t Q)) ⬝ᵥ
        (rawCellDualMatrix4 U g ν hν *ᵥ datum2Coordinates (datumDiagonalScale t Q)) := by
  rw [normalizedDual_scale_factor U g ν hν ht]
  have h := dotProduct_conjTranspose_mul_mul (rawCellDualMatrix4 U g ν hν)
    (scaleMatrix4 t) (datum2Coordinates Q)
  rw [scaleMatrix4_conjTranspose, datum2Coordinates_diagonalScale] at h
  exact h

/-- Finite-cell duality transported to the normalized exchange/inverse matrix. -/
theorem normalizedDual_quadratic_le (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : t ≠ 0) (Q : Datum2) :
    star (datum2Coordinates Q) ⬝ᵥ
      ((exchangeMatrix4 * (normalizedCellMatrix4 U g ν hν t)⁻¹ * exchangeMatrix4) *ᵥ
        datum2Coordinates Q) ≤
      star (datum2Coordinates Q) ⬝ᵥ
        (normalizedCellMatrix4 U g ν hν t *ᵥ datum2Coordinates Q) := by
  rw [normalizedDual_quadratic_eq_scaled_raw U g ν hν ht]
  calc
    _ ≤ star (datum2Coordinates (datumDiagonalScale t Q)) ⬝ᵥ
        (rawCellMatrix4 U g ν hν *ᵥ datum2Coordinates (datumDiagonalScale t Q)) :=
      rawCellDual_quadratic_le U g ν hν (datumDiagonalScale t Q)
    _ = star (datum2Coordinates Q) ⬝ᵥ
        (normalizedCellMatrix4 U g ν hν t *ᵥ datum2Coordinates Q) := by
      rw [rawCellMatrix4_quadratic, normalizedCellMatrix4_quadratic,
        normalizedCellCoarse_quadratic]

lemma posDef_inverse_sub_fenchel_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (x y : n → ℝ) :
    star y ⬝ᵥ (A⁻¹ *ᵥ y) -
        (2 * (star x ⬝ᵥ y) - star x ⬝ᵥ (A *ᵥ x)) =
      star (A⁻¹ *ᵥ y - x) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ y - x)) := by
  let _ : Invertible A := hA.isUnit.invertible
  have hAp : A *ᵥ (A⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hsym (u v : n → ℝ) : star u ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ (A *ᵥ u) := by
    have hT : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.1
    change u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u)
    calc
      u ⬝ᵥ (A *ᵥ v) = u ⬝ᵥ (Aᵀ *ᵥ v) := by rw [hT]
      _ = v ⬝ᵥ (A *ᵥ u) := Matrix.dotProduct_transpose_mulVec A u v
  have hp : star (A⁻¹ *ᵥ y) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ y)) = star y ⬝ᵥ (A⁻¹ *ᵥ y) := by
    rw [hAp]
    simp only [star_trivial]
    exact dotProduct_comm _ _
  have hcross1 : star (A⁻¹ *ᵥ y) ⬝ᵥ (A *ᵥ x) = star x ⬝ᵥ y := by
    have h := hsym (A⁻¹ *ᵥ y) x
    rw [hAp] at h
    exact h
  have hcross2 : star x ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ y)) = star x ⬝ᵥ y := by
    rw [hAp]
  simp only [Matrix.mulVec_sub, star_sub, dotProduct_sub, sub_dotProduct]
  rw [hp, hcross1, hcross2]
  ring


lemma posDef_two_sub_quadratic_le_inverse {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (x y : n → ℝ) :
    2 * (star x ⬝ᵥ y) - star x ⬝ᵥ (A *ᵥ x) ≤ star y ⬝ᵥ (A⁻¹ *ᵥ y) := by
  have hnon := hA.posSemidef.dotProduct_mulVec_nonneg (A⁻¹ *ᵥ y - x)
  rw [← posDef_inverse_sub_fenchel_eq hA x y] at hnon
  linarith

/-- Positive upper bounds give the corresponding inverse lower bounds by
completion of the square. -/
theorem posDef_inverse_quadratic_ge_of_upper {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (hupper : ∀ z, star z ⬝ᵥ (A *ᵥ z) ≤ lam * (star z ⬝ᵥ z)) (y : n → ℝ) :
    lam⁻¹ * (star y ⬝ᵥ y) ≤ star y ⬝ᵥ (A⁻¹ *ᵥ y) := by
  have hfen := posDef_two_sub_quadratic_le_inverse hA (lam⁻¹ • y) y
  have hu := mul_le_mul_of_nonneg_left (hupper y) (sq_nonneg lam⁻¹)
  have hsame : (lam⁻¹) ^ 2 * (lam * (star y ⬝ᵥ y)) = lam⁻¹ * (star y ⬝ᵥ y) := by
    field_simp [hlam.ne']
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, star_trivial] at hfen
  have hu' : (lam⁻¹) ^ 2 * (star y ⬝ᵥ (A *ᵥ y)) ≤ lam⁻¹ * (star y ⬝ᵥ y) :=
    hu.trans_eq hsame
  have hpow : lam⁻¹ * (lam⁻¹ * (y ⬝ᵥ (A *ᵥ y))) =
      (lam⁻¹) ^ 2 * (y ⬝ᵥ (A *ᵥ y)) := by ring
  simp only [star_trivial] at hfen hu' ⊢
  rw [hpow] at hfen
  nlinarith


lemma dotProduct_self_eq_norm_sq_euc4 (x : Euc4) :
    star x ⬝ᵥ x = ‖x‖ ^ 2 := by
  rw [show star x ⬝ᵥ x = star x ⬝ᵥ ((1 : Mat) *ᵥ x) by rw [Matrix.one_mulVec]]
  exact dotProduct_one_eq_norm_sq x

lemma quadratic_le_of_posSemidef_sub {A B : Mat}
    (h : (B - A).PosSemidef) (x : Fin 4 → ℝ) :
    star x ⬝ᵥ (A *ᵥ x) ≤ star x ⬝ᵥ (B *ᵥ x) := by
  have hn := h.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, dotProduct_sub] at hn
  linarith

/-- Rayleigh form of the exact lower bound on the inverse matrix. -/
theorem posDef_inverse_quadratic_ge_of_upper_euc
    {A : Mat} (hA : A.PosDef) {lam : ℝ} (hlam : 0 < lam)
    (hupper : ∀ x : Euc4, star x ⬝ᵥ (A *ᵥ x) ≤ lam * ‖x‖ ^ 2) (y : Euc4) :
    lam⁻¹ * ‖y‖ ^ 2 ≤ star y ⬝ᵥ (A⁻¹ *ᵥ y) := by
  have h := posDef_inverse_quadratic_ge_of_upper hA hlam (y := y) ?_
  · simpa only [dotProduct_self_eq_norm_sq_euc4] using h
  · intro z
    let ze : Euc4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm z
    have hone : star z ⬝ᵥ z = ‖ze‖ ^ 2 := dotProduct_self_eq_norm_sq_euc4 ze
    rw [hone]
    exact hupper ze

/-- Two actual stream fields on one aligned large cell, together with the
chosen constant shear centre on each contiguous tile. -/
structure ChangedCellTileData (N r : ℕ) (hN : 0 < N) (hr : 0 < r) where
  oldField : Rect.Face (largeSquare N r hN hr) → ℝ
  newField : Rect.Face (largeSquare N r hN hr) → ℝ
  shearCentre : Fin N × Fin N → ℝ

namespace ChangedCellTileData

variable {N r : ℕ} {hN : 0 < N} {hr : 0 < r}

/-- Old stream restricted to one tile. -/
def oldTile (D : ChangedCellTileData N r hN hr) (q : Fin N × Fin N) :
    Rect.Face (smallSquare r hr) → ℝ :=
  restrictTileFace N r hN hr q D.oldField

/-- New stream restricted to the same tile. -/
def newTile (D : ChangedCellTileData N r hN hr) (q : Fin N × Fin N) :
    Rect.Face (smallSquare r hr) → ℝ :=
  restrictTileFace N r hN hr q D.newField

/-- The actual new-minus-old stream increment on one tile. -/
def increment (D : ChangedCellTileData N r hN hr) (q : Fin N × Fin N)
    (z : Rect.Face (smallSquare r hr)) : ℝ :=
  D.newTile q z - D.oldTile q z

lemma oldTile_add_increment (D : ChangedCellTileData N r hN hr)
    (q : Fin N × Fin N) :
    (fun z => D.oldTile q z + D.increment q z) = D.newTile q := by
  funext z
  simp [increment]

/-- Maximum deviation of the actual increment from its tile centre. -/
noncomputable def oscillation (D : ChangedCellTileData N r hN hr)
    (q : Fin N × Fin N) : ℝ :=
  letI : Nonempty (Rect.Face (smallSquare r hr)) :=
    ⟨⟨⟨0, hr⟩, ⟨0, hr⟩⟩⟩
  Finset.sup' Finset.univ Finset.univ_nonempty fun z =>
    |D.increment q z - D.shearCentre q|

/-- Uniform bound on all tile-centre constants in the large cell. -/
noncomputable def cutoffHeight (D : ChangedCellTileData N r hN hr) : ℝ :=
  letI : Nonempty (Fin N × Fin N) :=
    ⟨⟨⟨0, hN⟩, ⟨0, hN⟩⟩⟩
  Finset.sup' Finset.univ Finset.univ_nonempty fun q => |D.shearCentre q|

lemma abs_increment_sub_centre_le_oscillation (D : ChangedCellTileData N r hN hr)
    (q : Fin N × Fin N) (z : Rect.Face (smallSquare r hr)) :
    |D.increment q z - D.shearCentre q| ≤ D.oscillation q := by
  unfold oscillation
  exact Finset.le_sup' (fun z => |D.increment q z - D.shearCentre q|)
    (Finset.mem_univ z)

lemma abs_shearCentre_le_cutoffHeight (D : ChangedCellTileData N r hN hr)
    (q : Fin N × Fin N) :
    |D.shearCentre q| ≤ D.cutoffHeight := by
  unfold cutoffHeight
  exact Finset.le_sup' (fun q => |D.shearCentre q|) (Finset.mem_univ q)

lemma oscillation_nonneg (D : ChangedCellTileData N r hN hr)
    (q : Fin N × Fin N) : 0 ≤ D.oscillation q := by
  let z : Rect.Face (smallSquare r hr) := (⟨0, hr⟩, ⟨0, hr⟩)
  exact (abs_nonneg (D.increment q z - D.shearCentre q)).trans
    (D.abs_increment_sub_centre_le_oscillation q z)

lemma cutoffHeight_nonneg (D : ChangedCellTileData N r hN hr) :
    0 ≤ D.cutoffHeight := by
  let q : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  exact (abs_nonneg (D.shearCentre q)).trans (D.abs_shearCentre_le_cutoffHeight q)

/-- Actual normalized old matrix on one contiguous tile. -/
noncomputable def oldMatrix (D : ChangedCellTileData N r hN hr)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (q : Fin N × Fin N) : Mat :=
  normalizedCellMatrix4 (smallSquare r hr) (D.oldTile q) ν hν t

/-- Actual normalized new matrix on one contiguous tile. -/
noncomputable def newMatrix (D : ChangedCellTileData N r hN hr)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (q : Fin N × Fin N) : Mat :=
  normalizedCellMatrix4 (smallSquare r hr) (D.newTile q) ν hν t

/-- `S_V`: the area-weighted old response on the contiguous tile partition. -/
noncomputable def oldAverage (D : ChangedCellTileData N r hN hr)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) : Mat :=
  convexCombination Finset.univ (fun _ => tileMass N r hN hr) (D.oldMatrix ν hν t)

/-- The residual term `e_V`, with the explicit universal constant `24`. -/
noncomputable def residualError (D : ChangedCellTileData N r hN hr)
    {ν : ℝ} (hν : 0 < ν) {s : ℝ} (t : ℝ) : ℝ :=
  ∑ q : Fin N × Fin N, tileMass N r hN hr *
    (24 * (D.oscillation q / ν + D.oscillation q ^ 2 / ν ^ 2) *
      (1 + D.cutoffHeight ^ 2 / s ^ 2) * ‖D.oldMatrix ν hν t q‖)

/-- The normalized changed-cutoff gauge coefficient multiplying `tr(S_V)I`. -/
noncomputable def gaugeError (D : ChangedCellTileData N r hN hr)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (t : ℝ) : ℝ :=
  4 * (D.cutoffHeight / s + D.cutoffHeight ^ 2 / s ^ 2) *
    (D.oldAverage ν hν t).trace



/-- Total changed-cutoff defect `u_V` used in the two-sided sandwich. -/
noncomputable def changedCellDefect (D : ChangedCellTileData N r hN hr)
    {ν : ℝ} (hν : 0 < ν) {s : ℝ} (t : ℝ) : ℝ :=
  ‖D.oldAverage ν hν t - 1‖ +
    24 * (D.cutoffHeight / s + D.cutoffHeight ^ 2 / s ^ 2) *
      (D.oldAverage ν hν t).trace + D.residualError (s := s) hν t

lemma gaugeError_nonneg (D : ChangedCellTileData N r hN hr)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (t : ℝ) :
    0 ≤ D.gaugeError (s := s) ν hν t := by
  have htrace : 0 ≤ (D.oldAverage ν hν t).trace :=
    (convexCombination_posSemidef _ _ _
      (fun _ _ => tileMass_nonneg N r hN hr)
      (fun q _ => normalizedCellMatrix4_posSemidef _ _ _ _ _)).trace_nonneg
  have hH := D.cutoffHeight_nonneg
  unfold gaugeError
  positivity

lemma residualError_nonneg (D : ChangedCellTileData N r hN hr)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (t : ℝ) :
    0 ≤ D.residualError (s := s) hν t := by
  unfold residualError
  apply Finset.sum_nonneg
  intro q _
  have hδ := D.oscillation_nonneg q
  have hw := tileMass_nonneg N r hN hr
  have hn := norm_nonneg (D.oldMatrix ν hν t q)
  positivity

lemma changedCellDefect_nonneg (D : ChangedCellTileData N r hN hr)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (t : ℝ) :
    0 ≤ D.changedCellDefect (s := s) hν t := by
  have htrace : 0 ≤ (D.oldAverage ν hν t).trace :=
    (convexCombination_posSemidef _ _ _
      (fun _ _ => tileMass_nonneg N r hN hr)
      (fun q _ => normalizedCellMatrix4_posSemidef _ _ _ _ _)).trace_nonneg
  have he := D.residualError_nonneg hν hs t
  have hH := D.cutoffHeight_nonneg
  have hn := norm_nonneg (D.oldAverage ν hν t - 1)
  unfold changedCellDefect
  positivity

/-- Cell majorant whose gauge part uses the exact positive-matrix trace and
whose oscillation part retains the genuine operator norm. -/
noncomputable def cellMajorant (D : ChangedCellTileData N r hN hr)
    {ν : ℝ} (hν : 0 < ν) {s : ℝ} (t : ℝ) (q : Fin N × Fin N) : Mat :=
  D.oldMatrix ν hν t q +
    ((4 * D.cutoffHeight / s + 4 * D.cutoffHeight ^ 2 / s ^ 2) *
        (D.oldMatrix ν hν t q).trace +
      24 * (D.oscillation q / ν + D.oscillation q ^ 2 / ν ^ 2) *
        (1 + D.cutoffHeight ^ 2 / s ^ 2) * ‖D.oldMatrix ν hν t q‖) • (1 : Mat)

lemma oldMatrix_posSemidef (D : ChangedCellTileData N r hN hr)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (q : Fin N × Fin N) :
    (D.oldMatrix ν hν t q).PosSemidef := by
  exact normalizedCellMatrix4_posSemidef _ _ _ _ _

lemma oldMatrix_isSymm (D : ChangedCellTileData N r hN hr)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (q : Fin N × Fin N) :
    (D.oldMatrix ν hν t q).IsSymm := by
  exact normalizedCellMatrix4_isSymm _ _ _ _ _

lemma newMatrix_isSymm (D : ChangedCellTileData N r hN hr)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (q : Fin N × Fin N) :
    (D.newMatrix ν hν t q).IsSymm := by
  exact normalizedCellMatrix4_isSymm _ _ _ _ _


/-- The actual new tile is below its old matrix, gauge trace term and
changed-cutoff residual term. -/
theorem newMatrix_le_cellMajorant (D : ChangedCellTileData N r hN hr)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ} (ht : t ≠ 0)
    (hts : t ^ 2 = s⁻¹) (q : Fin N × Fin N) :
    (D.cellMajorant (s := s) hν t q - D.newMatrix ν hν t q).PosSemidef := by
  have hMaj : (D.cellMajorant (s := s) hν t q).IsSymm := by
    exact (D.oldMatrix_isSymm ν hν t q).add ((by simp : (1 : Mat).IsSymm).smul _)
  apply posSemidef_sub_of_dotProduct_le (D.newMatrix_isSymm ν hν t q) hMaj
  intro y
  let x : Euc4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm y
  change star x ⬝ᵥ (D.newMatrix ν hν t q *ᵥ x) ≤
    star x ⬝ᵥ (D.cellMajorant (s := s) hν t q *ᵥ x)
  have h := normalizedCellCoarse_add_oscillation_matrix_quadratic_le
    (smallSquare r hr) hν hs ht hts (D.oldTile q) (D.increment q)
    (D.shearCentre q) (D.oscillation q)
    (D.abs_increment_sub_centre_le_oscillation q)
    (D.abs_shearCentre_le_cutoffHeight q) x
  rw [D.oldTile_add_increment q] at h
  have htr := posSemidef_l2_norm_le_trace (D.oldMatrix_posSemidef ν hν t q)
  have hcoef : 0 ≤ 4 * D.cutoffHeight / s + 4 * D.cutoffHeight ^ 2 / s ^ 2 := by
    have hH := D.cutoffHeight_nonneg
    positivity
  have hmul := mul_le_mul_of_nonneg_left htr hcoef
  have hmulx := mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖x‖)
  change star x ⬝ᵥ (D.newMatrix ν hν t q *ᵥ x) ≤
    star x ⬝ᵥ (D.oldMatrix ν hν t q *ᵥ x) + _ at h
  have hnew : star x ⬝ᵥ (D.newMatrix ν hν t q *ᵥ x) ≤
      star x ⬝ᵥ (D.oldMatrix ν hν t q *ᵥ x) +
        ((4 * D.cutoffHeight / s + 4 * D.cutoffHeight ^ 2 / s ^ 2) *
            ‖D.oldMatrix ν hν t q‖ +
          24 * (D.oscillation q / ν + D.oscillation q ^ 2 / ν ^ 2) *
            (1 + D.cutoffHeight ^ 2 / s ^ 2) * ‖D.oldMatrix ν hν t q‖) * ‖x‖ ^ 2 := h
  have hadd := add_le_add_left hmulx
    (star x ⬝ᵥ (D.oldMatrix ν hν t q *ᵥ x) +
      (24 * (D.oscillation q / ν + D.oscillation q ^ 2 / ν ^ 2) *
        (1 + D.cutoffHeight ^ 2 / s ^ 2) * ‖D.oldMatrix ν hν t q‖) * ‖x‖ ^ 2)
  have hfinal := hnew.trans (by
    convert hadd using 1
    all_goals first | rfl | ring)
  simp only [cellMajorant, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_one_eq_norm_sq, smul_eq_mul]
  calc
    _ ≤ _ := hfinal
    _ = _ := by ring



lemma oldAverage_posSemidef (D : ChangedCellTileData N r hN hr)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    (D.oldAverage ν hν t).PosSemidef := by
  exact convexCombination_posSemidef _ _ _
    (fun _ _ => tileMass_nonneg N r hN hr) (fun q _ => D.oldMatrix_posSemidef ν hν t q)


/-- The average of the cell majorants is exactly `S_V` plus the scalar gauge
and residual identity matrices. -/
lemma convexCombination_cellMajorant (D : ChangedCellTileData N r hN hr)
    {ν s : ℝ} (hν : 0 < ν) (t : ℝ) :
    convexCombination Finset.univ (fun _ => tileMass N r hN hr)
        (D.cellMajorant (s := s) hν t) =
      D.oldAverage ν hν t +
        (D.gaugeError (s := s) ν hν t + D.residualError (s := s) hν t) •
          (1 : Mat) := by
  let C : ℝ := 4 * D.cutoffHeight / s + 4 * D.cutoffHeight ^ 2 / s ^ 2
  let R : Fin N × Fin N → ℝ := fun q =>
    24 * (D.oscillation q / ν + D.oscillation q ^ 2 / ν ^ 2) *
      (1 + D.cutoffHeight ^ 2 / s ^ 2) * ‖D.oldMatrix ν hν t q‖
  have hg : (∑ q : Fin N × Fin N, tileMass N r hN hr *
      (C * (D.oldMatrix ν hν t q).trace)) =
      C * (∑ q : Fin N × Fin N, tileMass N r hN hr *
        (D.oldMatrix ν hν t q).trace) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hMaj (q : Fin N × Fin N) :
      D.cellMajorant (s := s) hν t q = D.oldMatrix ν hν t q +
        (C * (D.oldMatrix ν hν t q).trace) • (1 : Mat) + (R q) • (1 : Mat) := by
    simp only [cellMajorant, C, R, add_smul, add_assoc]
  have hfun : D.cellMajorant (s := s) hν t = fun q => D.oldMatrix ν hν t q +
      (C * (D.oldMatrix ν hν t q).trace) • (1 : Mat) + (R q) • (1 : Mat) :=
    funext hMaj
  rw [hfun]
  simp only [convexCombination, smul_add, smul_smul, Finset.sum_add_distrib]
  rw [gaugeError, residualError]
  have hCdef : 4 * (D.cutoffHeight / s + D.cutoffHeight ^ 2 / s ^ 2) = C := by
    dsimp only [C]
    ring
  rw [hCdef]
  have hRdef : (∑ q : Fin N × Fin N, tileMass N r hN hr *
      (24 * (D.oscillation q / ν + D.oscillation q ^ 2 / ν ^ 2) *
        (1 + D.cutoffHeight ^ 2 / s ^ 2) * ‖D.oldMatrix ν hν t q‖)) =
      ∑ q : Fin N × Fin N, tileMass N r hN hr * R q := rfl
  rw [hRdef]
  rw [oldAverage, trace_convexCombination, ← hg]
  simp only [add_smul]
  simp only [convexCombination, add_assoc, ← Finset.sum_smul]

/-- Exact weighted trace calculation used by `celnewup`. -/
theorem sum_tileMass_oldMatrix_norm_le_oldAverage_trace
    (D : ChangedCellTileData N r hN hr) (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    (∑ q : Fin N × Fin N, tileMass N r hN hr * ‖D.oldMatrix ν hν t q‖) ≤
      (D.oldAverage ν hν t).trace := by
  rw [oldAverage, trace_convexCombination]
  apply Finset.sum_le_sum
  intro q _
  exact mul_le_mul_of_nonneg_left
    (posSemidef_l2_norm_le_trace (D.oldMatrix_posSemidef ν hν t q))
    (tileMass_nonneg N r hN hr)


/-- The area average of the new tile matrices is below `S_V` and both
changed-cutoff errors. -/
theorem convexCombination_newMatrix_le_average_majorant
    (D : ChangedCellTileData N r hN hr) {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s)
    {t : ℝ} (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹) :
    ((D.oldAverage ν hν t +
        (D.gaugeError (s := s) ν hν t + D.residualError (s := s) hν t) •
          (1 : Mat)) -
      convexCombination Finset.univ (fun _ => tileMass N r hN hr)
        (D.newMatrix ν hν t)).PosSemidef := by
  rw [← D.convexCombination_cellMajorant (s := s) hν t]
  exact convexCombination_posSemidef_sub Finset.univ (fun _ => tileMass N r hN hr)
    (D.newMatrix ν hν t) (D.cellMajorant (s := s) hν t)
    (fun _ _ => tileMass_nonneg N r hN hr)
    (fun q _ => D.newMatrix_le_cellMajorant hν hs ht hts q)

/-- **Literal normalized changed-cutoff upper comparison on contiguous
aligned cells.** The fields, centres, oscillations and operator norms are the
actual finite-cell objects. The only analytic hypotheses are positivity and
the same datum normalization used by the contraction client. -/
theorem changedCell_normalized_upper_comparison
    (D : ChangedCellTileData N r hN hr) {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s)
    {t : ℝ} (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹) :
    ((D.oldAverage ν hν t +
        (D.gaugeError (s := s) ν hν t + D.residualError (s := s) hν t) •
          (1 : Mat)) -
      normalizedCellMatrix4 (largeSquare N r hN hr) D.newField ν hν t).PosSemidef := by
  have hlocal := D.convexCombination_newMatrix_le_average_majorant hν hs ht hts
  have hsub := normalizedCellMatrix4_large_le_tileAverage
    N r hN hr D.newField ν hν t
  have hsub' : (convexCombination Finset.univ (fun _ => tileMass N r hN hr)
      (D.newMatrix ν hν t) -
      normalizedCellMatrix4 (largeSquare N r hN hr) D.newField ν hν t).PosSemidef := by
    exact hsub
  have hsum := hlocal.add hsub'
  convert hsum using 1
  abel

/-- Common-constant `celnewup` form, with `C = 24` in both the gauge and
residual terms. -/
theorem changedCell_normalized_upper_comparison_celnewup
    (D : ChangedCellTileData N r hN hr) {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s)
    {t : ℝ} (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹) :
    ((D.oldAverage ν hν t +
        (24 * (D.cutoffHeight / s + D.cutoffHeight ^ 2 / s ^ 2) *
            (D.oldAverage ν hν t).trace + D.residualError (s := s) hν t) •
          (1 : Mat)) -
      normalizedCellMatrix4 (largeSquare N r hN hr) D.newField ν hν t).PosSemidef := by
  have hbase := D.changedCell_normalized_upper_comparison hν hs ht hts
  have htrace : 0 ≤ (D.oldAverage ν hν t).trace :=
    (D.oldAverage_posSemidef ν hν t).trace_nonneg
  have hnon : 0 ≤ 20 * (D.cutoffHeight / s + D.cutoffHeight ^ 2 / s ^ 2) *
      (D.oldAverage ν hν t).trace := by
    have hH := D.cutoffHeight_nonneg
    positivity
  have hextra : ((20 * (D.cutoffHeight / s + D.cutoffHeight ^ 2 / s ^ 2) *
      (D.oldAverage ν hν t).trace) • (1 : Mat)).PosSemidef := by
    exact Matrix.PosSemidef.one.smul hnon
  have hsum := hbase.add hextra
  convert hsum using 1
  simp only [gaugeError]
  module


/-- Upper Rayleigh bound with the total changed-cutoff defect. -/
theorem changedCell_upper_quadratic (D : ChangedCellTileData N r hN hr)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ} (ht : t ≠ 0)
    (hts : t ^ 2 = s⁻¹) (x : Euc4) :
    star x ⬝ᵥ (normalizedCellMatrix4 (largeSquare N r hN hr) D.newField ν hν t *ᵥ x) ≤
      (1 + D.changedCellDefect (s := s) hν t) * ‖x‖ ^ 2 := by
  let A := normalizedCellMatrix4 (largeSquare N r hN hr) D.newField ν hν t
  let S := D.oldAverage ν hν t
  let E := 24 * (D.cutoffHeight / s + D.cutoffHeight ^ 2 / s ^ 2) * S.trace +
    D.residualError (s := s) hν t
  have hcomp := D.changedCell_normalized_upper_comparison_celnewup hν hs ht hts
  have hu := quadratic_le_of_posSemidef_sub hcomp x
  have hn := abs_dotProduct_mulVec_le_l2 (S - 1) x x
  have hn' : star x ⬝ᵥ ((S - 1) *ᵥ x) ≤ ‖S - 1‖ * ‖x‖ * ‖x‖ :=
    (le_abs_self _).trans hn
  have hsub : star x ⬝ᵥ ((S - 1) *ᵥ x) = star x ⬝ᵥ (S *ᵥ x) - ‖x‖ ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_self_eq_norm_sq_euc4]
  rw [hsub] at hn'
  change star x ⬝ᵥ (A *ᵥ x) ≤ star x ⬝ᵥ ((S + E • (1 : Mat)) *ᵥ x) at hu
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_one_eq_norm_sq, smul_eq_mul] at hu
  calc
    _ ≤ star x ⬝ᵥ (S *ᵥ x) + E * ‖x‖ ^ 2 := hu
    _ ≤ (1 + ‖S - 1‖ + E) * ‖x‖ ^ 2 := by nlinarith
    _ = (1 + D.changedCellDefect (s := s) hν t) * ‖x‖ ^ 2 := by
      simp only [changedCellDefect, S, E]
      ring

/-- Plain-coordinate form of the changed-cutoff upper Rayleigh bound. -/
theorem changedCell_upper_dot (D : ChangedCellTileData N r hN hr)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ} (ht : t ≠ 0)
    (hts : t ^ 2 = s⁻¹) (x : Fin 4 → ℝ) :
    star x ⬝ᵥ (normalizedCellMatrix4 (largeSquare N r hN hr) D.newField ν hν t *ᵥ x) ≤
      (1 + D.changedCellDefect (s := s) hν t) * (star x ⬝ᵥ x) := by
  let xe : Euc4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm x
  have hone : star x ⬝ᵥ x = ‖xe‖ ^ 2 := dotProduct_self_eq_norm_sq_euc4 xe
  rw [hone]
  exact D.changedCell_upper_quadratic hν hs ht hts xe

lemma normalizedDual_quadratic_le_dot (U : Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : t ≠ 0) (x : Fin 4 → ℝ) :
    star x ⬝ᵥ ((exchangeMatrix4 * (normalizedCellMatrix4 U g ν hν t)⁻¹ *
      exchangeMatrix4) *ᵥ x) ≤ star x ⬝ᵥ (normalizedCellMatrix4 U g ν hν t *ᵥ x) := by
  obtain ⟨Q, rfl⟩ := datum2Coordinates_surjective x
  exact normalizedDual_quadratic_le U g ν hν ht Q

/-- Lower Rayleigh bound from the actual finite-cell dual operator. -/
theorem changedCell_lower_dot (D : ChangedCellTileData N r hN hr)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ} (ht : t ≠ 0)
    (hts : t ^ 2 = s⁻¹) (x : Fin 4 → ℝ) :
    (1 + D.changedCellDefect (s := s) hν t)⁻¹ * (star x ⬝ᵥ x) ≤
      star x ⬝ᵥ (normalizedCellMatrix4 (largeSquare N r hN hr) D.newField ν hν t *ᵥ x) := by
  let A := normalizedCellMatrix4 (largeSquare N r hN hr) D.newField ν hν t
  have hdef := D.changedCellDefect_nonneg hν hs t
  have hlam : 0 < 1 + D.changedCellDefect (s := s) hν t := by linarith
  have hup : ∀ z, star z ⬝ᵥ (A *ᵥ z) ≤
      (1 + D.changedCellDefect (s := s) hν t) * (star z ⬝ᵥ z) := by
    intro z
    exact D.changedCell_upper_dot hν hs ht hts z
  have hlow := posDef_inverse_quadratic_ge_of_upper
    (normalizedCellMatrix4_posDef _ _ _ _ ht) hlam hup (exchangeMatrix4 *ᵥ x)
  rw [exchangeMatrix4_dotProduct_self] at hlow
  have heq := dotProduct_conjTranspose_mul_mul A⁻¹ exchangeMatrix4 x
  rw [exchangeMatrix4_conjTranspose] at heq
  rw [← heq] at hlow
  exact hlow.trans (normalizedDual_quadratic_le_dot _ _ _ _ ht x)

/-- **Dual/operator-norm sandwich after the changed-cutoff comparison.** -/
theorem changedCell_normalized_operator_norm_le (D : ChangedCellTileData N r hN hr)
    {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ} (ht : t ≠ 0)
    (hts : t ^ 2 = s⁻¹) :
    ‖normalizedCellMatrix4 (largeSquare N r hN hr) D.newField ν hν t - 1‖ ≤
      D.changedCellDefect (s := s) hν t := by
  apply matrix_l2_norm_sub_one_le_of_sandwich
    (normalizedCellMatrix4 (largeSquare N r hN hr) D.newField ν hν t)
    (normalizedCellMatrix4_isSymm _ _ _ _ _)
    (D.changedCellDefect_nonneg hν hs t)
  · intro x
    exact D.changedCell_upper_quadratic hν hs ht hts x
  · intro x
    have h := D.changedCell_lower_dot hν hs ht hts x
    simpa only [dotProduct_self_eq_norm_sq_euc4] using h

end ChangedCellTileData

end SquareIce.FiniteCell.ShortInterval
