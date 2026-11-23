import SquareIce.InfiniteVolume.TiledResidualAreaUniform
import SquareIce.Analysis.CellSignSymmetry

/-!
# Globally averaged finite-cell response matrices

This module computes the expectation of the literal weighted-cell `4 × 4`
response matrix.  Translation identifies all lattice anchors, expectation
preserves symmetry and positive semidefiniteness, and the normalized quadratic
is expanded without dropping any mixed or anisotropic entry.

The results do **not** assert scalar diagonal blocks.  The remaining
anisotropy/mixed residual is deliberately retained.  A separate actual-band
section uses the proved reversal law to remove exactly the potential/flux
blocks, not the within-block off-diagonal entries.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.ComponentBandBridge SquareIce.CelisoSignSymmetry

noncomputable section

local instance globalAverageNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance globalAverageNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance globalAverageOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Interchange a finite matrix quadratic with integration, entry by entry. -/
lemma integral_dotProduct_mulVec {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] (μ : Measure α) (A : α → Matrix ι ι ℝ) (x : ι → ℝ)
    (hA : ∀ i j, Integrable (fun a => A a i j) μ) :
    (∫ a, x ⬝ᵥ (A a).mulVec x ∂μ) =
      x ⬝ᵥ (show Matrix ι ι ℝ from fun i j => ∫ a, A a i j ∂μ).mulVec x := by
  have hsum : (∫ a, ∑ i, ∑ j, x i * A a i j * x j ∂μ) =
      ∑ i, ∑ j, ∫ a, x i * A a i j * x j ∂μ := by
    rw [integral_finsetSum Finset.univ]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum Finset.univ]
      intro j _
      exact ((hA i j).const_mul (x i)).mul_const (x j)
    · intro i _
      exact integrable_finsetSum _ (fun j _ =>
        ((hA i j).const_mul (x i)).mul_const (x j))
  calc
    (∫ a, x ⬝ᵥ (A a).mulVec x ∂μ) =
        ∫ a, ∑ i, ∑ j, x i * A a i j * x j ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with a
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    _ = ∑ i, ∑ j, ∫ a, x i * A a i j * x j ∂μ := hsum
    _ = x ⬝ᵥ (show Matrix ι ι ℝ from
        fun i j => ∫ a, A a i j ∂μ).mulVec x := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, integral_const_mul,
        integral_mul_const, mul_assoc]

/-- The literal cell matrix at one environment/offset point and anchor. -/
def cellMatrix4 (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (a : Environment × GridOffset U) (x : Lattice) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  coarseMatrix4 ν hν (Rect.streamOperator U (fieldCellFaceData G U a x))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U)

/-- Entrywise expectation of `cellMatrix4` under the independent offset law. -/
noncomputable def meanCellMatrix4 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (x : Lattice) :
    Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  ∫ a, cellMatrix4 G U ν hν a x i j ∂jointLaw D U

lemma integrable_cellMatrix4 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (x : Lattice) (i j : Fin 4) :
    Integrable (fun a => cellMatrix4 G U ν hν a x i j) (jointLaw D U) := by
  exact (fieldCellDataMap G U x).integrable_comp (fun g =>
    coarseMatrix4 ν hν (Rect.streamOperator U g) (datumConstant U)
      (Rect.potZero U) (Rect.solZero U) i j)

/-- Global translation averaging makes every matrix entry anchor-independent. -/
theorem meanCellMatrix4_translate (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (x y : Lattice) :
    meanCellMatrix4 D G U ν hν x = meanCellMatrix4 D G U ν hν y := by
  ext i j
  calc
    meanCellMatrix4 D G U ν hν x i j = meanCellMatrix4 D G U ν hν 0 i j :=
      integral_fieldCellObservable_translate D G U (fun g =>
        coarseMatrix4 ν hν (Rect.streamOperator U g) (datumConstant U)
          (Rect.potZero U) (Rect.solZero U) i j) x
    _ = meanCellMatrix4 D G U ν hν y i j :=
      (integral_fieldCellObservable_translate D G U (fun g =>
        coarseMatrix4 ν hν (Rect.streamOperator U g) (datumConstant U)
          (Rect.potZero U) (Rect.solZero U) i j) y).symm

/-- Expectation preserves exact symmetry of the variational response. -/
theorem meanCellMatrix4_isSymm (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (x : Lattice) :
    (meanCellMatrix4 D G U ν hν x).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  apply integral_congr_ae
  filter_upwards [] with a
  exact (coarseMatrix4_isSymm ν hν
    (Rect.streamOperator U (fieldCellFaceData G U a x))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U)).apply i j

/-- The averaged matrix quadratic is the expectation of the realized one. -/
theorem integral_cellMatrix4_quadratic (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (x : Lattice) (z : Fin 4 → ℝ) :
    (∫ a, z ⬝ᵥ (cellMatrix4 G U ν hν a x).mulVec z ∂jointLaw D U) =
      z ⬝ᵥ (meanCellMatrix4 D G U ν hν x).mulVec z := by
  exact integral_dotProduct_mulVec (jointLaw D U)
    (fun a => cellMatrix4 G U ν hν a x) z
    (integrable_cellMatrix4 D G U ν hν x)

/-- Positive semidefiniteness survives global environment/offset averaging. -/
theorem meanCellMatrix4_posSemidef (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (x : Lattice) :
    (meanCellMatrix4 D G U ν hν x).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_iff_isSymm.mpr (meanCellMatrix4_isSymm D G U ν hν x)
  · intro z
    simp only [star_trivial]
    rw [← integral_cellMatrix4_quadratic D G U ν hν x z]
    apply integral_nonneg
    intro a
    exact (coarseMatrix4_posSemidef ν hν
      (Rect.streamOperator U (fieldCellFaceData G U a x))
      (datumConstant U) (Rect.potZero U) (Rect.solZero U)).dotProduct_mulVec_nonneg z


/-- Canonical product-basis vectors are the physical potential/flux axes. -/
@[simp] lemma datum2Basis_inl (k : Fin 2) :
    datum2Basis (Sum.inl k) = pair (EuclideanSpace.single k (1 : ℝ)) 0 := by
  rw [show datum2Basis (Sum.inl k) =
      (OrthonormalBasis.prod (EuclideanSpace.basisFun (Fin 2) ℝ)
        (EuclideanSpace.basisFun (Fin 2) ℝ)) (Sum.inl k) from rfl,
    OrthonormalBasis.prod_apply]
  apply pair_ext <;> simp [EuclideanSpace.basisFun_apply]

@[simp] lemma datum2Basis_inr (k : Fin 2) :
    datum2Basis (Sum.inr k) = pair 0 (EuclideanSpace.single k (1 : ℝ)) := by
  rw [show datum2Basis (Sum.inr k) =
      (OrthonormalBasis.prod (EuclideanSpace.basisFun (Fin 2) ℝ)
        (EuclideanSpace.basisFun (Fin 2) ℝ)) (Sum.inr k) from rfl,
    OrthonormalBasis.prod_apply]
  apply pair_ext <;> simp [EuclideanSpace.basisFun_apply]

/-- Coordinates of a datum in the literal `Fin 4` matrix indexing. -/
def datumCoordinates (Q : Datum2) : Fin 4 → ℝ := fun i =>
  (datum2Basis.repr Q) (finSumFinEquiv.symm i)

@[simp] lemma datumCoordinates_pair_inl (p q : EuclideanSpace ℝ (Fin 2))
    (k : Fin 2) :
    datumCoordinates (pair p q) (finSumFinEquiv (m := 2) (n := 2) (Sum.inl k)) = p.ofLp k := by
  simp only [datumCoordinates, Equiv.symm_apply_apply,
    OrthonormalBasis.repr_apply_apply, datum2Basis_inl, inner_pair,
    PiLp.inner_apply, PiLp.single_apply,
    RCLike.inner_apply, starRingEnd_apply, star_trivial]
  simp

@[simp] lemma datumCoordinates_pair_inr (p q : EuclideanSpace ℝ (Fin 2))
    (k : Fin 2) :
    datumCoordinates (pair p q) (finSumFinEquiv (m := 2) (n := 2) (Sum.inr k)) = q.ofLp k := by
  simp only [datumCoordinates, Equiv.symm_apply_apply,
    OrthonormalBasis.repr_apply_apply, datum2Basis_inr, inner_pair,
    inner_zero_left, zero_add, PiLp.inner_apply, PiLp.single_apply,
    RCLike.inner_apply, starRingEnd_apply, star_trivial]
  simp

/-- Exact normalized cell quadratic after global averaging.  The matrix on
the right retains every within-block and mixed residual entry. -/
theorem integral_coarseOperator_quadratic_eq_meanCellMatrix4
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice) (Q : Datum2) :
    (∫ a, inner ℝ Q
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a x))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U) Q) ∂jointLaw D U) =
      datumCoordinates Q ⬝ᵥ (meanCellMatrix4 D G U ν hν x).mulVec
        (datumCoordinates Q) := by
  rw [← integral_cellMatrix4_quadratic D G U ν hν x (datumCoordinates Q)]
  apply integral_congr_ae
  filter_upwards [] with a
  rw [coarseMatrix4_quadratic]
  simp only [dotProduct, Matrix.mulVec, cellMatrix4, datumCoordinates,
    Finset.mul_sum, mul_assoc]



/-- The exact four-block expansion of a datum quadratic. -/
lemma datumCoordinates_quadratic_blocks (A : Matrix (Fin 4) (Fin 4) ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    datumCoordinates (pair p q) ⬝ᵥ A.mulVec (datumCoordinates (pair p q)) =
      ((∑ k, ∑ l, p.ofLp k *
          A (finSumFinEquiv (m := 2) (n := 2) (Sum.inl k))
            (finSumFinEquiv (m := 2) (n := 2) (Sum.inl l)) * p.ofLp l) +
        (∑ k, ∑ l, p.ofLp k *
          A (finSumFinEquiv (m := 2) (n := 2) (Sum.inl k))
            (finSumFinEquiv (m := 2) (n := 2) (Sum.inr l)) * q.ofLp l)) +
      ((∑ k, ∑ l, q.ofLp k *
          A (finSumFinEquiv (m := 2) (n := 2) (Sum.inr k))
            (finSumFinEquiv (m := 2) (n := 2) (Sum.inl l)) * p.ofLp l) +
        (∑ k, ∑ l, q.ofLp k *
          A (finSumFinEquiv (m := 2) (n := 2) (Sum.inr k))
            (finSumFinEquiv (m := 2) (n := 2) (Sum.inr l)) * q.ofLp l)) := by
  let e := finSumFinEquiv (m := 2) (n := 2)
  let z := datumCoordinates (pair p q)
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  change (∑ i : Fin 4, ∑ j : Fin 4, z i * (A i j * z j)) = _
  calc
    (∑ i : Fin 4, ∑ j : Fin 4, z i * (A i j * z j)) =
        ∑ i : Fin 2 ⊕ Fin 2, ∑ j : Fin 2 ⊕ Fin 2,
          z (e i) * (A (e i) (e j) * z (e j)) := by
      symm
      apply Fintype.sum_equiv e
      intro i
      apply Fintype.sum_equiv e
      intro j
      rfl
    _ = _ := by
      simp only [Fintype.sum_sum_type, e, z,
        datumCoordinates_pair_inl, datumCoordinates_pair_inr, mul_assoc,
        Finset.sum_add_distrib]
      ring

lemma twoSum_right_factor (v w : Fin 2 → ℝ) (f : Fin 2 → Fin 2 → ℝ) (c : ℝ) :
    (∑ k, ∑ l, v k * f k l * (c * w l)) =
      c * (∑ k, ∑ l, v k * f k l * w l) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma twoSum_left_factor (v w : Fin 2 → ℝ) (f : Fin 2 → Fin 2 → ℝ) (c : ℝ) :
    (∑ k, ∑ l, (c * v k) * f k l * w l) =
      c * (∑ k, ∑ l, v k * f k l * w l) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma twoSum_both_factor (v w : Fin 2 → ℝ) (f : Fin 2 → Fin 2 → ℝ) (c : ℝ) :
    (∑ k, ∑ l, (c * v k) * f k l * (c * w l)) =
      c ^ 2 * (∑ k, ∑ l, v k * f k l * w l) := by
  rw [pow_two, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Literal normalized quadratic at `(p,s•p)`: all four residual blocks are
retained, with the exact powers of `s`. -/
theorem integral_normalized_coarseOperator_quadratic
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (x : Lattice) (s : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (∫ a, inner ℝ (pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a x))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
        (pair p (s • p))) ∂jointLaw D U) =
      ((∑ k, ∑ l, p.ofLp k *
          meanCellMatrix4 D G U ν hν x
            (finSumFinEquiv (m := 2) (n := 2) (Sum.inl k))
            (finSumFinEquiv (m := 2) (n := 2) (Sum.inl l)) * p.ofLp l) +
        s * (∑ k, ∑ l, p.ofLp k *
          meanCellMatrix4 D G U ν hν x
            (finSumFinEquiv (m := 2) (n := 2) (Sum.inl k))
            (finSumFinEquiv (m := 2) (n := 2) (Sum.inr l)) * p.ofLp l)) +
      (s * (∑ k, ∑ l, p.ofLp k *
          meanCellMatrix4 D G U ν hν x
            (finSumFinEquiv (m := 2) (n := 2) (Sum.inr k))
            (finSumFinEquiv (m := 2) (n := 2) (Sum.inl l)) * p.ofLp l) +
        s ^ 2 * (∑ k, ∑ l, p.ofLp k *
          meanCellMatrix4 D G U ν hν x
            (finSumFinEquiv (m := 2) (n := 2) (Sum.inr k))
            (finSumFinEquiv (m := 2) (n := 2) (Sum.inr l)) * p.ofLp l)) := by
  rw [integral_coarseOperator_quadratic_eq_meanCellMatrix4,
    datumCoordinates_quadratic_blocks]
  have hsmul (k : Fin 2) : (s • p).ofLp k = s * p.ofLp k := rfl
  simp_rw [hsmul]
  rw [twoSum_right_factor, twoSum_left_factor, twoSum_both_factor]
/-- Literal response matrix for an actual component band; no finite-global-range
realization is used. -/
def actualBandCellMatrix4 {ι : Type*} (B : ActualBandData ι) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (a : Environment × GridOffset U) (x : Lattice) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  coarseMatrix4 ν hν (Rect.streamOperator U (bandCellFaceData B U a.2 x a.1))
    (datumConstant U) (Rect.potZero U) (Rect.solZero U)

/-- Its entrywise expectation on the actual environment/offset law. -/
noncomputable def meanActualBandCellMatrix4 {ι : Type*} (B : ActualBandData ι)
    (D : StationaryModel) (U : Rect) (ν : ℝ) (hν : 0 < ν) (x : Lattice) :
    Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  ∫ a, actualBandCellMatrix4 B U ν hν a x i j ∂jointLaw D U

/-- Reversal removes exactly the flux-row/potential-column mixed block of the
actual-band matrix. -/
theorem meanActualBandCellMatrix4_qp_zero {ι : Type*} (B : ActualBandData ι)
    (D : StationaryModel) (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (x : Lattice) (k l : Fin 2) :
    meanActualBandCellMatrix4 B D U ν hν x
      (finSumFinEquiv (m := 2) (n := 2) (Sum.inr k)) (finSumFinEquiv (m := 2) (n := 2) (Sum.inl l)) = 0 := by
  simp only [meanActualBandCellMatrix4, actualBandCellMatrix4,
    coarseMatrix4_apply, Equiv.symm_apply_apply, datum2Basis_inr, datum2Basis_inl]
  exact integral_joint_bandCell_qp_reverse_eq_zero B D hrev U ν hν x
    (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ))

/-- Reversal also removes the opposite mixed block, without using any
within-block off-diagonal cancellation. -/
theorem meanActualBandCellMatrix4_pq_zero {ι : Type*} (B : ActualBandData ι)
    (D : StationaryModel) (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (x : Lattice) (k l : Fin 2) :
    meanActualBandCellMatrix4 B D U ν hν x
      (finSumFinEquiv (m := 2) (n := 2) (Sum.inl k)) (finSumFinEquiv (m := 2) (n := 2) (Sum.inr l)) = 0 := by
  simp only [meanActualBandCellMatrix4, actualBandCellMatrix4,
    coarseMatrix4_apply, Equiv.symm_apply_apply, datum2Basis_inl, datum2Basis_inr]
  exact integral_joint_bandCell_pq_reverse_eq_zero B D hrev U ν hν x
    (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ))

end

end SquareIce.InfiniteVolume.StationaryCellTrial
