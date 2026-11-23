import SquareIce.InfiniteVolume.JointCelmass2Comparison

/-!
# Raw local cell defects instead of a `celiso` premise

The quadratic `celiso` evaluation consumed by the massive-response comparison
is an exact variational identity at the fixed datum `(p,s*p)`.  If `delta` is
the genuinely averaged local `F-R` defect, that evaluation is `2*s+delta`.
Thus no cell scalarity, isotropy, sign symmetry, or small-defect assertion is
needed for the identity.  Smallness is used only afterwards, and the actual
nonreversible response bound retains both the raw local defect and the full
joint dual residual budget.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

local instance rawDefectNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance rawDefectNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance rawDefectOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The actual offset-averaged cell `F-R` defect, with its physical weight
`nu`.  This is a nonnegative moment, not a normalized scalarity parameter. -/
noncomputable def rawLocalDifferenceDefect (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) : ℝ :=
  ν * ∫ a, ‖localGradient U ν hν (fieldCellFaceData G U a 0) P -
    localResidual U ν hν (fieldCellFaceData G U a 0) P‖ ^ 2 ∂jointLaw D U

/-- The actual cell quadratic response at one fixed datum. -/
noncomputable def cellQuadraticResponse (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) : ℝ :=
  ∫ a, inner ℝ P
    (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
      (datumConstant U) (Rect.potZero U) (Rect.solZero U) P) ∂jointLaw D U

/-- The raw defect is nonnegative without any probabilistic hypothesis. -/
theorem rawLocalDifferenceDefect_nonneg (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    0 ≤ rawLocalDifferenceDefect D G U ν hν P := by
  unfold rawLocalDifferenceDefect
  exact mul_nonneg hν.le (integral_nonneg fun _ => sq_nonneg _)

/-- **Exact fixed-datum cell response identity.**  No `celiso` formula is
assumed: at `(p,s*p)` the coarse response is exactly `2*s` plus the literal
integrated local difference defect. -/
theorem cellQuadraticResponse_pair_eq (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    cellQuadraticResponse D G U ν hν (FiniteCell.pair p (s • p)) =
      2 * s + rawLocalDifferenceDefect D G U ν hν
        (FiniteCell.pair p (s • p)) := by
  dsimp only [cellQuadraticResponse, rawLocalDifferenceDefect]
  let Q : Datum2 := FiniteCell.pair p (s • p)
  let qform : (Environment × GridOffset U) → ℝ := fun a => inner ℝ Q
    (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
      (datumConstant U) (Rect.potZero U) (Rect.solZero U) Q)
  let denergy : (Environment × GridOffset U) → ℝ := fun a =>
    ‖localGradient U ν hν (fieldCellFaceData G U a 0) Q -
      localResidual U ν hν (fieldCellFaceData G U a 0) Q‖ ^ 2
  have hiQ : Integrable qform (jointLaw D U) := by
    exact (fieldCellDataMap G U 0).integrable_comp (fun g => inner ℝ Q
      (coarseOperator ν hν (Rect.streamOperator U g) (datumConstant U)
        (Rect.potZero U) (Rect.solZero U) Q))
  have hiD : Integrable denergy (jointLaw D U) := by
    exact (fieldCellDataMap G U 0).integrable_comp (fun g =>
      ‖localGradient U ν hν g Q - localResidual U ν hν g Q‖ ^ 2)
  have hpq : inner ℝ (WithLp.fst Q) (WithLp.snd Q) = s := by
    change inner ℝ p (s • p) = s
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    ring
  have hpoint (a : Environment × GridOffset U) :
      ν * denergy a = qform a - 2 * inner ℝ (WithLp.fst Q) (WithLp.snd Q) := by
    exact FiniteCell.Response.Grid.celmass_residual_sub_energy
      U (fieldCellFaceData G U a 0) ν hν Q
  have h : (∫ a, ν * denergy a ∂jointLaw D U) =
      ∫ a, (qform a - 2 * inner ℝ (WithLp.fst Q) (WithLp.snd Q)) ∂jointLaw D U :=
    integral_congr_ae (ae_of_all _ hpoint)
  rw [integral_sub hiQ (integrable_const _), integral_const] at h
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  change (∫ a, qform a ∂jointLaw D U) =
    2 * s + ν * ∫ a, denergy a ∂jointLaw D U
  rw [← integral_const_mul]
  rw [hpq] at h
  linarith

/-- The exact identity above supplies the historical `hceliso` input with
`d = 2*delta/s`.  Only the subsequent small-defect calculation uses `s > 0`;
the identity itself does not. -/
theorem cellQuadraticResponse_pair_eq_celiso (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    {s : ℝ} (hs : 0 < s) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    cellQuadraticResponse D G U ν hν (FiniteCell.pair p (s • p)) =
      2 * s + s * (2 * rawLocalDifferenceDefect D G U ν hν
        (FiniteCell.pair p (s • p)) / s) / 2 := by
  rw [cellQuadraticResponse_pair_eq D G U ν hν s p hp]
  field_simp


/-- **Nonreversible response comparison without a `celiso` hypothesis.**  The
cell datum, trial, residual current, omitted-stream moments, and forcing are
those of the actual joint tiled construction.  The sole local cell-smallness
input is `2*delta ≤ s`; the identity relating the coarse quadratic to
`2*s+delta` has just been proved.  The other two terms retain the exact primal
and full joint dual budgets. -/
theorem abs_scaledMassiveResponse_sub_cellDatum_le_rawDefect_upperPair
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 0 < s) (hνs : ν ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hsmall : 2 * rawLocalDifferenceDefect D G U ν hν
      (FiniteCell.pair p (s • p)) ≤ s) :
    |D.scaledMassiveResponse hν.le hlambda
        (D.driftXi (fun i => (WithLp.fst (FiniteCell.pair p (s • p))).ofLp i)) -
      (s - ν)| ≤
      2 * lambda * (U.m : ℝ) ^ 2 * celmass2CellGradient D G U ν hν
          (FiniteCell.pair p (s • p)) +
        Real.sqrt (2 * s * rawLocalDifferenceDefect D G U ν hν
          (FiniteCell.pair p (s • p))) +
        2 * Real.sqrt (celmass2Primal D G U ν hν
          (FiniteCell.pair p (s • p)) lambda *
          celmass2DualUpper D G U ν hν (FiniteCell.pair p (s • p)) lambda) +
        celmass2DualUpper D G U ν hν (FiniteCell.pair p (s • p)) lambda := by
  let P := FiniteCell.pair p (s • p)
  let δ := rawLocalDifferenceDefect D G U ν hν P
  let d := 2 * δ / s
  have hδ : 0 ≤ δ := rawLocalDifferenceDefect_nonneg D G U ν hν P
  have hd : 0 ≤ d := div_nonneg (mul_nonneg (by norm_num) hδ) hs.le
  have hd1 : d ≤ 1 := by
    dsimp [d]
    exact (div_le_one hs).2 hsmall
  have hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2 := by
    have h := cellQuadraticResponse_pair_eq_celiso D G U ν hν hs p hp
    simpa only [cellQuadraticResponse, P, δ, d] using h
  have hresponse := abs_scaledMassiveResponse_sub_celiso_le_celmass2_upperPair
    D G U ν hν hνs hd hd1 p hp hlambda hceliso
  have hsqrt : s * Real.sqrt d = Real.sqrt (2 * s * δ) := by
    calc
      s * Real.sqrt d = Real.sqrt (s ^ 2) * Real.sqrt d := by
        rw [Real.sqrt_sq hs.le]
      _ = Real.sqrt (s ^ 2 * d) := (Real.sqrt_mul (sq_nonneg s) _).symm
      _ = Real.sqrt (2 * s * δ) := by
        congr 1
        dsimp [d]
        field_simp
  dsimp only [celmass2CellError] at hresponse
  change |D.scaledMassiveResponse hν.le hlambda
      (D.driftXi (fun i => (WithLp.fst P).ofLp i)) - (s - ν)| ≤ _
  rw [show FiniteCell.pair p (s • p) = P from rfl] at hresponse
  rw [show s * Real.sqrt d = Real.sqrt (2 * s * δ) from hsqrt] at hresponse
  simpa only [P, δ] using hresponse


/-- Literal actual-cell-quadratic version of the preceding comparison.  The
comparator is `C/2 - nu`, where `C` is the averaged minimizing coarse energy
at `(p,s*p)`, not a scalarized matrix or a separately postulated response.
Its exact distance from `s-nu` is `delta/2`. -/
theorem abs_scaledMassiveResponse_sub_cellQuadratic_le_rawDefect_upperPair
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 0 < s) (hνs : ν ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hsmall : 2 * rawLocalDifferenceDefect D G U ν hν
      (FiniteCell.pair p (s • p)) ≤ s) :
    |D.scaledMassiveResponse hν.le hlambda
        (D.driftXi (fun i => (WithLp.fst (FiniteCell.pair p (s • p))).ofLp i)) -
      (cellQuadraticResponse D G U ν hν (FiniteCell.pair p (s • p)) / 2 - ν)| ≤
      2 * lambda * (U.m : ℝ) ^ 2 * celmass2CellGradient D G U ν hν
          (FiniteCell.pair p (s • p)) +
        Real.sqrt (2 * s * rawLocalDifferenceDefect D G U ν hν
          (FiniteCell.pair p (s • p))) +
        rawLocalDifferenceDefect D G U ν hν (FiniteCell.pair p (s • p)) / 2 +
        2 * Real.sqrt (celmass2Primal D G U ν hν
          (FiniteCell.pair p (s • p)) lambda *
          celmass2DualUpper D G U ν hν (FiniteCell.pair p (s • p)) lambda) +
        celmass2DualUpper D G U ν hν (FiniteCell.pair p (s • p)) lambda := by
  let P := FiniteCell.pair p (s • p)
  let δ := rawLocalDifferenceDefect D G U ν hν P
  let C := cellQuadraticResponse D G U ν hν P
  have hδ : 0 ≤ δ := rawLocalDifferenceDefect_nonneg D G U ν hν P
  have hC : C = 2 * s + δ := by
    simpa only [C, P, δ] using cellQuadraticResponse_pair_eq D G U ν hν s p hp
  have hmain := abs_scaledMassiveResponse_sub_cellDatum_le_rawDefect_upperPair
    D G U ν hν hs hνs p hp hlambda hsmall
  have htarget :
      |D.scaledMassiveResponse hν.le hlambda
          (D.driftXi (fun i => (WithLp.fst P).ofLp i)) - (C / 2 - ν)| ≤
        |D.scaledMassiveResponse hν.le hlambda
          (D.driftXi (fun i => (WithLp.fst P).ofLp i)) - (s - ν)| + δ / 2 := by
    calc
      _ = |(D.scaledMassiveResponse hν.le hlambda
          (D.driftXi (fun i => (WithLp.fst P).ofLp i)) - (s - ν)) - δ / 2| := by
        congr 1
        rw [hC]
        ring
      _ ≤ |D.scaledMassiveResponse hν.le hlambda
          (D.driftXi (fun i => (WithLp.fst P).ofLp i)) - (s - ν)| + |δ / 2| :=
        abs_sub _ _
      _ = _ := by rw [abs_of_nonneg (div_nonneg hδ (by norm_num))]
  change |D.scaledMassiveResponse hν.le hlambda
      (D.driftXi (fun i => (WithLp.fst P).ofLp i)) - (C / 2 - ν)| ≤ _
  rw [show FiniteCell.pair p (s • p) = P from rfl] at hmain
  dsimp only [P, δ, C] at htarget ⊢
  rw [show FiniteCell.pair p (s • p) = P from rfl] at htarget
  change |D.scaledMassiveResponse hν.le hlambda
      (D.driftXi (fun i => (WithLp.fst P).ofLp i)) - (s - ν)| ≤ _ at hmain
  dsimp only [P, δ] at hmain htarget
  linarith

end
end SquareIce.InfiniteVolume.StationaryCellTrial
