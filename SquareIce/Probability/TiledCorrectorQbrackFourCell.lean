import SquareIce.Probability.TiledCorrectorQbrackResidual

/-!
# Offset-annealed four-cell assembly for `qbrack`

The uniform grid offset is the exact partition of unity for the tiled cells:
an interior bond has one incident cell, a seam bond has two with boundary
weights `1/2`, and a grid vertex has four incident cells. The cell edge forms
in `TiledCorrectorQbrackResidual` package those multiplicities. This file uses
that package to assemble *all* cell contributions in the annealed one-step
bracket, rather than estimating one cell at a time.

The main identity is

```
∫ bracket = ∫ ‖R_U‖² + 2 ∫ cellBracketError F R_U.
```

The left side is the literal outgoing-rate, rate-two one-step density. On the
right, `F` and `R_U` are the actual minimizing field and stream residual of
the cell selected by the environment and offset. The proof retains the
vertex-symmetric part and proves that the arrow-weighted backward divergence
has integral zero by joint stationarity. No time integration, martingale
construction, or diffusive limit is asserted.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance fourCellOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The vertex-symmetric part of the one-step predictable bracket. -/
def tiledSymmetricBracketDensity (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Axis,
    ((tiledMinimizingValue G U ν hν P i a x) ^ 2 +
      (tiledMinimizingValue G U ν hν P i a (x - step i)) ^ 2)

/-- The arrow-weighted squared full field at one lattice bond. We do not call
this a finite-range field on the whole lattice: the infinite arrow pattern is
not finite-range. Each fixed-bond evaluation is nevertheless bounded and
measurable, as proved below. -/
def tiledArrowWeightedSquare (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  (arrow i a.1 x : ℝ) * (tiledMinimizingValue G U ν hν P i a x) ^ 2

/-- Joint covariance of the arrow-weighted squared full field. -/
theorem tiledArrowWeightedSquare_covariant (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (z : Lattice)
    (a : Environment × GridOffset U) (x : Lattice) :
    tiledArrowWeightedSquare G U ν hν P i (jointTranslate U z a) (x - z) =
      tiledArrowWeightedSquare G U ν hν P i a x := by
  unfold tiledArrowWeightedSquare
  rw [tiledMinimizingValue_translate]
  change (arrow i (translate z a.1) (x - z) : ℝ) * _ = _
  rw [arrow_translate]
  congr 2
  abel_nf

namespace FiniteRangeJointField

/-- Fixed-point evaluation of a finite-range joint field is integrable under
any finite measure. -/
lemma integrable_apply (F : FiniteRangeJointField U) (x : Lattice)
    {μ : Measure (Environment × GridOffset U)} [IsFiniteMeasure μ] :
    Integrable (fun a => F.data.toFun a x) μ :=
  F.data.integrable_comp (fun H => H x)

end FiniteRangeJointField

/-- Joint stationarity identifies expectations at a bond and its backward
translate for any exactly covariant observable, without a finite-range claim. -/
theorem integral_jointBackward_of_covariant (D : StationaryModel) (U : Rect)
    (A : (Environment × GridOffset U) → Lattice → ℝ)
    (hA : ∀ z a x, A (jointTranslate U z a) (x - z) = A a x)
    (i : Axis) (x : Lattice) :
    (∫ a, A a (x - step i) ∂jointLaw D U) = ∫ a, A a x ∂jointLaw D U := by
  let e : (Environment × GridOffset U) ≃ᵐ (Environment × GridOffset U) :=
    { toFun := jointTranslate U (-step i)
      invFun := jointTranslate U (step i)
      left_inv := fun a => by
        rw [← jointTranslate_add]
        simp
      right_inv := fun a => by
        rw [← jointTranslate_add]
        simp
      measurable_toFun := (measurePreserving_jointTranslate D U (-step i)).measurable
      measurable_invFun := (measurePreserving_jointTranslate D U (step i)).measurable }
  calc
    (∫ a, A a (x - step i) ∂jointLaw D U) =
        ∫ a, A (e a) x ∂jointLaw D U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => by
        have h := hA (-step i) a (x - step i)
        change A a (x - step i) = A (jointTranslate U (-step i) a) x
        simpa only [sub_neg_eq_add, sub_add_cancel] using h.symm)
    _ = ∫ a, A a x ∂jointLaw D U := by
      exact (measurePreserving_jointTranslate D U (-step i)).integral_comp'
        (fun a => A a x)

/-- Fixed-bond evaluations of the arrow-weighted square are integrable under
every finite joint measure. -/
lemma integrable_tiledArrowWeightedSquare (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice)
    {μ : Measure (Environment × GridOffset U)} [IsFiniteMeasure μ] :
    Integrable (fun a => tiledArrowWeightedSquare G U ν hν P i a x) μ := by
  let F := (tiledMinimizingJointField G U ν hν P i).sq
  have hsq : Integrable (fun a => F.data.toFun a x) μ := F.integrable_apply x
  have hmarrow : Measurable (fun a : Environment × GridOffset U =>
      (arrow i a.1 x : ℝ)) := by
    exact (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      ((measurable_arrow i x).comp measurable_fst)
  apply hsq.bdd_mul (c := 1) hmarrow.aestronglyMeasurable
  exact ae_of_all _ (fun a => by
    rcases arrow_pm i a.1 x with h | h <;> simp [h])

/-- The annealed symmetric bracket is exactly the offset-averaged local
full-field energy. This is the global symmetric half of the four-cell
assembly, including every boundary half weight. -/
theorem integral_tiledSymmetricBracketDensity (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, tiledSymmetricBracketDensity G U ν hν P a 0 ∂jointLaw D U) =
      ∫ a, ‖localGradient U ν hν (fieldCellFaceData G U a 0) P‖ ^ 2
        ∂jointLaw D U := by
  let F : Axis → FiniteRangeJointField U := fun i =>
    (tiledMinimizingJointField G U ν hν P i).sq
  have hback (i : Axis) :
      (∫ a, (tiledMinimizingValue G U ν hν P i a (0 - step i)) ^ 2
          ∂jointLaw D U) =
        ∫ a, (tiledMinimizingValue G U ν hν P i a 0) ^ 2 ∂jointLaw D U := by
    exact integral_jointBackward_of_covariant D U (F i).data.toFun (F i).covariant i 0
  have hi (i : Axis) (x : Lattice) :
      Integrable (fun a => (tiledMinimizingValue G U ν hν P i a x) ^ 2)
        (jointLaw D U) := by
    exact (F i).integrable_apply x
  unfold tiledSymmetricBracketDensity
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_add (hi _ 0) (hi _ (0 - step _)), hback]
    rw [Fin.sum_univ_two]
    have hcell := integral_localMinimizing_energy D G U ν hν P
    rw [hcell]
    ring
  · intro i _hi
    exact (hi i 0).add (hi i (0 - step i))

/-- The complete arrow-weighted backward divergence has zero annealed integral.
This uses only joint stationarity, not transpose invariance. -/
theorem integral_arrowWeightedSquare_currentDivergence (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, currentDivergenceData
        (fun i => tiledArrowWeightedSquare G U ν hν P i a) 0 ∂jointLaw D U) = 0 := by
  have hi (i : Axis) (x : Lattice) := integrable_tiledArrowWeightedSquare G U ν hν P i x
    (μ := jointLaw D U)
  have hback (i : Axis) := integral_jointBackward_of_covariant D U
    (tiledArrowWeightedSquare G U ν hν P i)
    (tiledArrowWeightedSquare_covariant G U ν hν P i) i 0
  have h0 : Integrable (fun a =>
      tiledArrowWeightedSquare G U ν hν P 0 a (0 - step 0) -
        tiledArrowWeightedSquare G U ν hν P 0 a 0) (jointLaw D U) :=
    (hi 0 (0 - step 0)).sub (hi 0 0)
  have h1 : Integrable (fun a =>
      tiledArrowWeightedSquare G U ν hν P 1 a (0 - step 1) -
        tiledArrowWeightedSquare G U ν hν P 1 a 0) (jointLaw D U) :=
    (hi 1 (0 - step 1)).sub (hi 1 0)
  unfold currentDivergenceData
  calc
    _ = (∫ a, tiledArrowWeightedSquare G U ν hν P 0 a (0 - step 0) -
          tiledArrowWeightedSquare G U ν hν P 0 a 0 ∂jointLaw D U) +
        ∫ a, tiledArrowWeightedSquare G U ν hν P 1 a (0 - step 1) -
          tiledArrowWeightedSquare G U ν hν P 1 a 0 ∂jointLaw D U :=
      integral_add h0 h1
    _ = 0 := by
      rw [integral_sub (hi 0 (0 - step 0)) (hi 0 0),
        integral_sub (hi 1 (0 - step 1)) (hi 1 0), hback 0, hback 1]
      ring

/-- **Annealed four-cell `qbrack` assembly.** The literal one-step corrected
bracket decomposes into the actual local residual energy plus twice the
accepted cell error. All four cells at a grid vertex are accounted for by the
offset cell-edge partition; there is no extra boundary factor and no omitted
arrow-divergence expectation. -/
theorem integral_tiledPredictableBracketDensity_eq_residual_add_error
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, tiledPredictableBracketDensity G U ν hν P a 0 ∂jointLaw D U) =
      (∫ a, ‖localResidual U ν hν (fieldCellFaceData G U a 0) P‖ ^ 2
          ∂jointLaw D U) +
        2 * ∫ a, cellBracketError
          (localGradient U ν hν (fieldCellFaceData G U a 0) P)
          (localResidual U ν hν (fieldCellFaceData G U a 0) P) ∂jointLaw D U := by
  have hiR : Integrable
      (fun a => ‖localResidual U ν hν (fieldCellFaceData G U a 0) P‖ ^ 2)
      (jointLaw D U) := by
    simpa only [fieldCellDataMap_toFun] using
      (fieldCellDataMap G U 0).integrable_comp (μ := jointLaw D U)
        (fun g => ‖localResidual U ν hν g P‖ ^ 2)
  have hiError : Integrable (fun a => cellBracketError
      (localGradient U ν hν (fieldCellFaceData G U a 0) P)
      (localResidual U ν hν (fieldCellFaceData G U a 0) P)) (jointLaw D U) := by
    simpa only [fieldCellDataMap_toFun] using
      (fieldCellDataMap G U 0).integrable_comp (μ := jointLaw D U)
        (fun g => cellBracketError (localGradient U ν hν g P) (localResidual U ν hν g P))
  have hdecomp :
      (∫ a, ‖localGradient U ν hν (fieldCellFaceData G U a 0) P‖ ^ 2
          ∂jointLaw D U) =
        (∫ a, ‖localResidual U ν hν (fieldCellFaceData G U a 0) P‖ ^ 2
          ∂jointLaw D U) +
        2 * ∫ a, cellBracketError
          (localGradient U ν hν (fieldCellFaceData G U a 0) P)
          (localResidual U ν hν (fieldCellFaceData G U a 0) P) ∂jointLaw D U := by
    calc
      _ = ∫ a, (‖localResidual U ν hν (fieldCellFaceData G U a 0) P‖ ^ 2 +
          2 * cellBracketError
            (localGradient U ν hν (fieldCellFaceData G U a 0) P)
            (localResidual U ν hν (fieldCellFaceData G U a 0) P)) ∂jointLaw D U := by
        apply integral_congr_ae
        exact ae_of_all _ (fun a => by
          dsimp only
          rw [cellBracketError_eq_half_sq_sub]
          ring)
      _ = _ := by
        rw [integral_add hiR (hiError.const_mul 2), integral_const_mul]
  have hsplit (a : Environment × GridOffset U) :
      tiledPredictableBracketDensity G U ν hν P a 0 =
        tiledSymmetricBracketDensity G U ν hν P a 0 -
          (1 / 2 : ℝ) * currentDivergenceData
            (fun i => tiledArrowWeightedSquare G U ν hν P i a) 0 := by
    rw [show (fun i => tiledArrowWeightedSquare G U ν hν P i a) =
      (fun i y => (arrow i a.1 y : ℝ) *
        (tiledMinimizingValue G U ν hν P i a y) ^ 2) from rfl]
    simpa only [tiledSymmetricBracketDensity] using
      tiledPredictableBracketDensity_eq_symmetric_sub_divergence G U ν hν P a 0
  have hfi (i : Axis) (x : Lattice) :
      Integrable (fun a => (tiledMinimizingValue G U ν hν P i a x) ^ 2)
        (jointLaw D U) :=
    (tiledMinimizingJointField G U ν hν P i).sq.integrable_apply x
  have hiS : Integrable (fun a => tiledSymmetricBracketDensity G U ν hν P a 0)
      (jointLaw D U) := by
    unfold tiledSymmetricBracketDensity
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro i _hi
    exact (hfi i 0).add (hfi i (0 - step i))
  have ha (i : Axis) (x : Lattice) := integrable_tiledArrowWeightedSquare G U ν hν P i x
    (μ := jointLaw D U)
  have hiDiv : Integrable (fun a => currentDivergenceData
      (fun i => tiledArrowWeightedSquare G U ν hν P i a) 0) (jointLaw D U) := by
    unfold currentDivergenceData
    exact ((ha 0 (0 - step 0)).sub (ha 0 0)).add ((ha 1 (0 - step 1)).sub (ha 1 0))
  calc
    _ = ∫ a, (tiledSymmetricBracketDensity G U ν hν P a 0 -
        (1 / 2 : ℝ) * currentDivergenceData
          (fun i => tiledArrowWeightedSquare G U ν hν P i a) 0) ∂jointLaw D U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => hsplit a)
    _ = ∫ a, tiledSymmetricBracketDensity G U ν hν P a 0 ∂jointLaw D U := by
      rw [integral_sub hiS (hiDiv.const_mul (1 / 2 : ℝ)), integral_const_mul,
        integral_arrowWeightedSquare_currentDivergence]
      ring
    _ = _ := by
      rw [integral_tiledSymmetricBracketDensity]
      exact hdecomp

end

end SquareIce.InfiniteVolume.StationaryCellTrial
