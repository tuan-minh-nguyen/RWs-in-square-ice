import SquareIce.InfiniteVolume.DefectFreeGeometricGluing
import SquareIce.InfiniteVolume.OffsetEnergy

/-!
# Exact tiled stream residual and its cell-difference estimates

The residual is the literal physical expression
`ν⁻¹ ((νI + K_H) F_R - J_R)`.  The defect-free gluing theorem identifies it
with the boundary-weighted average of `F-R`.  No omitted-stream term appears.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance residualEnergyNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance residualEnergyNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance residualEnergyOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- The literal physical stream residual `z_R`, before using its glued formula. -/
def tiledResidualZData (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (i : Axis) (θ : GridOffset U) (x : Lattice) : ℝ :=
  ν⁻¹ * (ν * tiledGradientData U ν hν P H i θ x +
    fullStreamData H (fun j y => tiledGradientData U ν hν P H j θ y) i x -
    tiledFluxData U ν hν P i H θ x)

/-- The exact residual/normal-form identity, with the physical `F_R`, `J_R`,
and `K_H` retained on the left. -/
theorem tiledResidualZData_eq (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (i : Axis) (θ : GridOffset U) (x : Lattice) :
    tiledResidualZData U ν hν P H i θ x =
      tiledGradientSubResidualData U ν hν P H i θ x := by
  exact tiled_residual_z U ν hν P H i θ x

/-- The residual is also a glued field, with no second local stream or residual
substituted for the physical one. -/
theorem tiledResidualZData_eq_gluedCellData (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (i : Axis) (θ : GridOffset U) (x : Lattice) :
    tiledResidualZData U ν hν P H i θ x =
      gluedCellData U (fun θ x => cellGradientData U ν hν P H θ x -
        cellResidualData U ν hν P H θ x) i θ x := by
  rw [tiledResidualZData_eq]
  rfl

/-- The squared horizontal residual is controlled by the two incident local
`F-R` values.  Away from a seam both values in the bound are the selected one;
on a seam they are precisely the lower and upper incident-cell values. -/
theorem tiledResidualZData_zero_sq_le (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    tiledResidualZData U ν hν P H 0 θ x ^ 2 ≤
      ((cellGradientData U ν hν P H θ x - cellResidualData U ν hν P H θ x)
          (Sum.inl (gridHEdge U θ x))) ^ 2 +
      (if localCoordinate θ.2 x.2 = 0 then
        ((cellGradientData U ν hν P H θ (x - step 1) -
          cellResidualData U ν hν P H θ (x - step 1))
            (Sum.inl (cellTopHEdge U θ x))) ^ 2
      else 0) := by
  rw [tiledResidualZData_eq_gluedCellData]
  by_cases hb : localCoordinate θ.2 x.2 = 0
  · have hw : Rect.coordWeight U.n (gridHEdge U θ x).2 = 1 / 2 := by
      simp [Rect.coordWeight, gridHEdge, localVertexCoordinate, hb]
    have ht : Rect.coordWeight U.n (cellTopHEdge U θ x).2 = 1 / 2 := by
      simp [Rect.coordWeight, cellTopHEdge]
    simp only [gluedCellData, gluedCellHorizontalData, hb, if_pos, hw, ht]
    let a := (cellGradientData U ν hν P H θ x - cellResidualData U ν hν P H θ x)
      (Sum.inl (gridHEdge U θ x))
    let b := (cellGradientData U ν hν P H θ (x - step 1) -
      cellResidualData U ν hν P H θ (x - step 1)) (Sum.inl (cellTopHEdge U θ x))
    change (1 / 2 * a + 1 / 2 * b) ^ 2 ≤ a ^ 2 + b ^ 2
    nlinarith [sq_nonneg (a - b)]
  · have hw : Rect.coordWeight U.n (gridHEdge U θ x).2 = 1 :=
      coordWeight_localVertex_eq_one θ.2 x.2 hb
    simp only [gluedCellData, gluedCellHorizontalData, hb, hw]
    let a := (cellGradientData U ν hν P H θ x - cellResidualData U ν hν P H θ x)
      (Sum.inl (gridHEdge U θ x))
    change (1 * a + 0) ^ 2 ≤ a ^ 2 + 0
    simp

/-- Vertical counterpart of the incident-cell residual bound. -/
theorem tiledResidualZData_one_sq_le (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    tiledResidualZData U ν hν P H 1 θ x ^ 2 ≤
      ((cellGradientData U ν hν P H θ x - cellResidualData U ν hν P H θ x)
          (Sum.inr (gridVEdge U θ x))) ^ 2 +
      (if localCoordinate θ.1 x.1 = 0 then
        ((cellGradientData U ν hν P H θ (x - step 0) -
          cellResidualData U ν hν P H θ (x - step 0))
            (Sum.inr (cellRightVEdge U θ x))) ^ 2
      else 0) := by
  rw [tiledResidualZData_eq_gluedCellData]
  by_cases hb : localCoordinate θ.1 x.1 = 0
  · have hw : Rect.coordWeight U.m (gridVEdge U θ x).1 = 1 / 2 := by
      simp [Rect.coordWeight, gridVEdge, localVertexCoordinate, hb]
    have ht : Rect.coordWeight U.m (cellRightVEdge U θ x).1 = 1 / 2 := by
      simp [Rect.coordWeight, cellRightVEdge]
    simp only [gluedCellData, gluedCellVerticalData, hb, if_pos, hw, ht]
    let a := (cellGradientData U ν hν P H θ x - cellResidualData U ν hν P H θ x)
      (Sum.inr (gridVEdge U θ x))
    let b := (cellGradientData U ν hν P H θ (x - step 0) -
      cellResidualData U ν hν P H θ (x - step 0)) (Sum.inr (cellRightVEdge U θ x))
    change (1 / 2 * a + 1 / 2 * b) ^ 2 ≤ a ^ 2 + b ^ 2
    nlinarith [sq_nonneg (a - b)]
  · have hw : Rect.coordWeight U.m (gridVEdge U θ x).1 = 1 :=
      coordWeight_localVertex_eq_one θ.1 x.1 hb
    simp only [gluedCellData, gluedCellVerticalData, hb, hw]
    let a := (cellGradientData U ν hν P H θ x - cellResidualData U ν hν P H θ x)
      (Sum.inr (gridVEdge U θ x))
    change (1 * a + 0) ^ 2 ≤ a ^ 2 + 0
    simp

/-- Every positive-bond weight is at least one half. -/
lemma one_half_le_edgeWeight (U : Rect) (e : Rect.Edge U) :
    (1 / 2 : ℝ) ≤ Rect.edgeWeight U e := by
  cases e <;> simp only [Rect.edgeWeight] <;>
    unfold Rect.coordWeight <;> split <;> norm_num

/-- A single coordinate is bounded by the normalized cell energy.  The factor
`2 |U|` is deliberately explicit; this lemma is not the offset-averaged
contraction which removes such a factor. -/
lemma edge_sq_le_two_area_norm_sq (U : Rect) (F : Rect.EdgeField U) (e : Rect.Edge U) :
    F e ^ 2 ≤ 2 * Rect.area U * ‖F‖ ^ 2 := by
  have hterm : Rect.edgeWeight U e * F e * F e ≤ Rect.unnormalizedEnergy U F := by
    unfold Rect.unnormalizedEnergy
    simpa only [mul_assoc] using Finset.single_le_sum (fun e' _ =>
      mul_nonneg (Rect.edgeWeight_pos U e').le (mul_self_nonneg (F e')))
      (Finset.mem_univ e)
  have hw := mul_le_mul_of_nonneg_right (one_half_le_edgeWeight U e) (sq_nonneg (F e))
  have hnorm : Rect.unnormalizedEnergy U F = Rect.area U * ‖F‖ ^ 2 := by
    rw [Rect.norm_sq_eq_unnormalizedEnergy]
    field_simp [Rect.area_ne_zero U]
  nlinarith

/-- Horizontal residual bound by the full local difference energies of the two
possible incident cells.  No integrability or stationarity is used here. -/
theorem tiledResidualZData_zero_sq_le_cellEnergy
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    tiledResidualZData U ν hν P H 0 θ x ^ 2 ≤
      2 * Rect.area U * ‖localGradient U ν hν (cellFaceData U θ x H) P -
        localResidual U ν hν (cellFaceData U θ x H) P‖ ^ 2 +
      2 * Rect.area U * ‖localGradient U ν hν (cellFaceData U θ (x - step 1) H) P -
        localResidual U ν hν (cellFaceData U θ (x - step 1) H) P‖ ^ 2 := by
  have h := tiledResidualZData_zero_sq_le U ν hν P H θ x
  have hc := edge_sq_le_two_area_norm_sq U
    (localGradient U ν hν (cellFaceData U θ x H) P -
      localResidual U ν hν (cellFaceData U θ x H) P) (Sum.inl (gridHEdge U θ x))
  have hp := edge_sq_le_two_area_norm_sq U
    (localGradient U ν hν (cellFaceData U θ (x - step 1) H) P -
      localResidual U ν hν (cellFaceData U θ (x - step 1) H) P)
      (Sum.inl (cellTopHEdge U θ x))
  by_cases hb : localCoordinate θ.2 x.2 = 0
  · simp only [hb, ↓reduceIte] at h
    exact h.trans (add_le_add hc hp)
  · simp only [hb, ↓reduceIte] at h
    change tiledResidualZData U ν hν P H 0 θ x ^ 2 ≤
      ((localGradient U ν hν (cellFaceData U θ x H) P -
        localResidual U ν hν (cellFaceData U θ x H) P)
          (Sum.inl (gridHEdge U θ x))) ^ 2 + 0 at h
    have hn : 0 ≤ 2 * Rect.area U * ‖localGradient U ν hν
        (cellFaceData U θ (x - step 1) H) P -
        localResidual U ν hν (cellFaceData U θ (x - step 1) H) P‖ ^ 2 := by
      exact mul_nonneg (mul_nonneg (by norm_num) (Rect.area_pos U).le) (sq_nonneg _)
    change tiledResidualZData U ν hν P H 0 θ x ^ 2 ≤ _
    nlinarith

/-- Vertical residual bound by the two possible incident-cell energies. -/
theorem tiledResidualZData_one_sq_le_cellEnergy
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (H : Lattice → ℝ) (θ : GridOffset U) (x : Lattice) :
    tiledResidualZData U ν hν P H 1 θ x ^ 2 ≤
      2 * Rect.area U * ‖localGradient U ν hν (cellFaceData U θ x H) P -
        localResidual U ν hν (cellFaceData U θ x H) P‖ ^ 2 +
      2 * Rect.area U * ‖localGradient U ν hν (cellFaceData U θ (x - step 0) H) P -
        localResidual U ν hν (cellFaceData U θ (x - step 0) H) P‖ ^ 2 := by
  have h := tiledResidualZData_one_sq_le U ν hν P H θ x
  have hc := edge_sq_le_two_area_norm_sq U
    (localGradient U ν hν (cellFaceData U θ x H) P -
      localResidual U ν hν (cellFaceData U θ x H) P) (Sum.inr (gridVEdge U θ x))
  have hp := edge_sq_le_two_area_norm_sq U
    (localGradient U ν hν (cellFaceData U θ (x - step 0) H) P -
      localResidual U ν hν (cellFaceData U θ (x - step 0) H) P)
      (Sum.inr (cellRightVEdge U θ x))
  by_cases hb : localCoordinate θ.1 x.1 = 0
  · simp only [hb, ↓reduceIte] at h
    exact h.trans (add_le_add hc hp)
  · simp only [hb, ↓reduceIte] at h
    change tiledResidualZData U ν hν P H 1 θ x ^ 2 ≤
      ((localGradient U ν hν (cellFaceData U θ x H) P -
        localResidual U ν hν (cellFaceData U θ x H) P)
          (Sum.inr (gridVEdge U θ x))) ^ 2 + 0 at h
    have hn : 0 ≤ 2 * Rect.area U * ‖localGradient U ν hν
        (cellFaceData U θ (x - step 0) H) P -
        localResidual U ν hν (cellFaceData U θ (x - step 0) H) P‖ ^ 2 := by
      exact mul_nonneg (mul_nonneg (by norm_num) (Rect.area_pos U).le) (sq_nonneg _)
    change tiledResidualZData U ν hν P H 1 θ x ^ 2 ≤ _
    nlinarith

/-- Offset expectation of the local difference energy under the literal
`celiso` quadratic evaluation at datum `(p,s p)`.  The subtraction identity is
`celj`; no response or omitted-stream statement is involved. -/
theorem integral_localDifference_sub_energy_of_celiso
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (y : Lattice)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a y))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    ν * (∫ a, ‖localGradient U ν hν (fieldCellFaceData G U a y)
        (FiniteCell.pair p (s • p)) -
        localResidual U ν hν (fieldCellFaceData G U a y)
          (FiniteCell.pair p (s • p))‖ ^ 2 ∂jointLaw D U) = s * d / 2 := by
  let Q : Datum2 := FiniteCell.pair p (s • p)
  let qform : (Environment × GridOffset U) → ℝ := fun a => inner ℝ Q
    (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a y))
      (datumConstant U) (Rect.potZero U) (Rect.solZero U) Q)
  let denergy : (Environment × GridOffset U) → ℝ := fun a =>
    ‖localGradient U ν hν (fieldCellFaceData G U a y) Q -
      localResidual U ν hν (fieldCellFaceData G U a y) Q‖ ^ 2
  have hiD : Integrable denergy (jointLaw D U) := by
    exact (fieldCellDataMap G U y).integrable_comp (fun g =>
      ‖localGradient U ν hν g Q - localResidual U ν hν g Q‖ ^ 2)
  have hiQ : Integrable qform (jointLaw D U) := by
    exact (fieldCellDataMap G U y).integrable_comp (fun g => inner ℝ Q
      (coarseOperator ν hν (Rect.streamOperator U g) (datumConstant U)
        (Rect.potZero U) (Rect.solZero U) Q))
  have hpq : inner ℝ (WithLp.fst Q) (WithLp.snd Q) = s := by
    change inner ℝ p (s • p) = s
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    ring
  have hceliso' : (∫ a, qform a ∂jointLaw D U) = 2 * s + s * d / 2 := hceliso
  calc
    ν * (∫ a, denergy a ∂jointLaw D U) = ∫ a, ν * denergy a ∂jointLaw D U := by
      rw [integral_const_mul]
    _ = ∫ a, (qform a - 2 * inner ℝ (WithLp.fst Q) (WithLp.snd Q))
        ∂jointLaw D U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => FiniteCell.Response.Grid.celmass_residual_sub_energy
        U (fieldCellFaceData G U a y) ν hν Q)
    _ = (∫ a, qform a ∂jointLaw D U) -
        2 * inner ℝ (WithLp.fst Q) (WithLp.snd Q) := by
      rw [integral_sub hiQ (integrable_const _), integral_const]
      simp
    _ = s * d / 2 := by rw [hceliso', hpq]; ring

/-- Environment/offset value of the same physical residual. -/
def tiledResidualZValue (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Environment × GridOffset U) (x : Lattice) : ℝ :=
  tiledResidualZData U ν hν P (G.data.toFun a.1) i a.2 x

/-- The joint environment/offset translation as a measurable equivalence. -/
def jointTranslateEquiv (D : StationaryModel) (U : Rect) (z : Lattice) :
    (Environment × GridOffset U) ≃ᵐ (Environment × GridOffset U) where
  toFun := jointTranslate U z
  invFun := jointTranslate U (-z)
  left_inv a := by
    rw [← jointTranslate_add]
    simp
  right_inv a := by
    rw [← jointTranslate_add]
    simp
  measurable_toFun := (measurePreserving_jointTranslate D U z).measurable
  measurable_invFun := (measurePreserving_jointTranslate D U (-z)).measurable

/-- Any scalar observable of the local cell data has the same joint expectation
at every lattice anchor.  This is the actual independent-offset stationarity,
not an extra isotropy assumption. -/
theorem integral_fieldCellObservable_translate
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (Φ : (Rect.Face U → ℝ) → ℝ) (y : Lattice) :
    (∫ a, Φ (fieldCellFaceData G U a y) ∂jointLaw D U) =
      ∫ a, Φ (fieldCellFaceData G U a 0) ∂jointLaw D U := by
  let e := jointTranslateEquiv D U y
  calc
    (∫ a, Φ (fieldCellFaceData G U a y) ∂jointLaw D U) =
        ∫ a, Φ (fieldCellFaceData G U (jointTranslateEquiv D U y a) 0)
          ∂jointLaw D U := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => by
        have h := fieldCellFaceData_translate G U y y a
        simp only [sub_self] at h
        exact congrArg Φ h.symm)
    _ = ∫ a, Φ (fieldCellFaceData G U a 0) ∂jointLaw D U := by
      exact (measurePreserving_jointTranslate D U y).integral_comp'
        (fun a => Φ (fieldCellFaceData G U a 0))

/-- Horizontal stationary residual bound from the named `celiso` quadratic
inputs on the selected and preceding cells.  The explicit rectangle-area
factor makes this a rough bound only; it is not `celres`. -/
theorem integral_residualZ_zero_sq_le_of_celiso
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (x : Lattice)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    ν * (∫ a, (tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p))
        0 a x) ^ 2 ∂jointLaw D U) ≤ 2 * Rect.area U * (s * d) := by
  have hceliso_all (y : Lattice) :
      (∫ a, inner ℝ (FiniteCell.pair p (s • p))
        (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a y))
          (datumConstant U) (Rect.potZero U) (Rect.solZero U)
            (FiniteCell.pair p (s • p))) ∂jointLaw D U) = 2 * s + s * d / 2 := by
    calc
      _ = ∫ a, inner ℝ (FiniteCell.pair p (s • p))
          (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
            (datumConstant U) (Rect.potZero U) (Rect.solZero U)
              (FiniteCell.pair p (s • p))) ∂jointLaw D U :=
        integral_fieldCellObservable_translate D G U
          (fun g => inner ℝ (FiniteCell.pair p (s • p))
            (coarseOperator ν hν (Rect.streamOperator U g) (datumConstant U)
              (Rect.potZero U) (Rect.solZero U) (FiniteCell.pair p (s • p)))) y
      _ = _ := hceliso
  let z : (Environment × GridOffset U) → ℝ := fun a =>
    (tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p)) 0 a x) ^ 2
  let dc : (Environment × GridOffset U) → ℝ := fun a =>
    ‖localGradient U ν hν (fieldCellFaceData G U a x) (FiniteCell.pair p (s • p)) -
      localResidual U ν hν (fieldCellFaceData G U a x)
        (FiniteCell.pair p (s • p))‖ ^ 2
  let dp : (Environment × GridOffset U) → ℝ := fun a =>
    ‖localGradient U ν hν (fieldCellFaceData G U a (x - step 1))
        (FiniteCell.pair p (s • p)) -
      localResidual U ν hν (fieldCellFaceData G U a (x - step 1))
        (FiniteCell.pair p (s • p))‖ ^ 2
  have hiZ : Integrable z (jointLaw D U) := by
    exact (fieldOffsetMap G U).integrable_comp (fun Hθ =>
      (tiledResidualZData U ν hν (FiniteCell.pair p (s • p)) Hθ.1 0 Hθ.2 x) ^ 2)
  have hiC : Integrable dc (jointLaw D U) := by
    exact (fieldCellDataMap G U x).integrable_comp (fun g =>
      ‖localGradient U ν hν g (FiniteCell.pair p (s • p)) -
        localResidual U ν hν g (FiniteCell.pair p (s • p))‖ ^ 2)
  have hiP : Integrable dp (jointLaw D U) := by
    exact (fieldCellDataMap G U (x - step 1)).integrable_comp (fun g =>
      ‖localGradient U ν hν g (FiniteCell.pair p (s • p)) -
        localResidual U ν hν g (FiniteCell.pair p (s • p))‖ ^ 2)
  have hiSum : Integrable (fun a => 2 * Rect.area U * dc a + 2 * Rect.area U * dp a)
      (jointLaw D U) := (hiC.const_mul _).add (hiP.const_mul _)
  have hInt : (∫ a, z a ∂jointLaw D U) ≤
      ∫ a, (2 * Rect.area U * dc a + 2 * Rect.area U * dp a) ∂jointLaw D U := by
    apply integral_mono hiZ hiSum
    intro a
    exact tiledResidualZData_zero_sq_le_cellEnergy U ν hν
      (FiniteCell.pair p (s • p)) (G.data.toFun a.1) a.2 x
  have hC := integral_localDifference_sub_energy_of_celiso D G U ν hν p hp x (hceliso_all x)
  have hP := integral_localDifference_sub_energy_of_celiso D G U ν hν p hp
    (x - step 1) (hceliso_all (x - step 1))
  change ν * (∫ a, z a ∂jointLaw D U) ≤ _
  calc
    ν * (∫ a, z a ∂jointLaw D U) ≤
        ν * (∫ a, (2 * Rect.area U * dc a + 2 * Rect.area U * dp a)
          ∂jointLaw D U) := mul_le_mul_of_nonneg_left hInt hν.le
    _ = ν * (2 * Rect.area U * (∫ a, dc a ∂jointLaw D U) +
        2 * Rect.area U * (∫ a, dp a ∂jointLaw D U)) := by
      rw [integral_add (hiC.const_mul _) (hiP.const_mul _),
        integral_const_mul, integral_const_mul]
    _ = 2 * Rect.area U * (ν * (∫ a, dc a ∂jointLaw D U)) +
        2 * Rect.area U * (ν * (∫ a, dp a ∂jointLaw D U)) := by ring
    _ = 2 * Rect.area U * (s * d) := by rw [hC, hP]; ring

/-- Vertical stationary residual bound under the same named `celiso` inputs. -/
theorem integral_residualZ_one_sq_le_of_celiso
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) (x : Lattice)
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    ν * (∫ a, (tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p))
        1 a x) ^ 2 ∂jointLaw D U) ≤ 2 * Rect.area U * (s * d) := by
  have hceliso_all (y : Lattice) :
      (∫ a, inner ℝ (FiniteCell.pair p (s • p))
        (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a y))
          (datumConstant U) (Rect.potZero U) (Rect.solZero U)
            (FiniteCell.pair p (s • p))) ∂jointLaw D U) = 2 * s + s * d / 2 := by
    calc
      _ = ∫ a, inner ℝ (FiniteCell.pair p (s • p))
          (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
            (datumConstant U) (Rect.potZero U) (Rect.solZero U)
              (FiniteCell.pair p (s • p))) ∂jointLaw D U :=
        integral_fieldCellObservable_translate D G U
          (fun g => inner ℝ (FiniteCell.pair p (s • p))
            (coarseOperator ν hν (Rect.streamOperator U g) (datumConstant U)
              (Rect.potZero U) (Rect.solZero U) (FiniteCell.pair p (s • p)))) y
      _ = _ := hceliso
  let z : (Environment × GridOffset U) → ℝ := fun a =>
    (tiledResidualZValue G U ν hν (FiniteCell.pair p (s • p)) 1 a x) ^ 2
  let dc : (Environment × GridOffset U) → ℝ := fun a =>
    ‖localGradient U ν hν (fieldCellFaceData G U a x) (FiniteCell.pair p (s • p)) -
      localResidual U ν hν (fieldCellFaceData G U a x)
        (FiniteCell.pair p (s • p))‖ ^ 2
  let dp : (Environment × GridOffset U) → ℝ := fun a =>
    ‖localGradient U ν hν (fieldCellFaceData G U a (x - step 0))
        (FiniteCell.pair p (s • p)) -
      localResidual U ν hν (fieldCellFaceData G U a (x - step 0))
        (FiniteCell.pair p (s • p))‖ ^ 2
  have hiZ : Integrable z (jointLaw D U) := by
    exact (fieldOffsetMap G U).integrable_comp (fun Hθ =>
      (tiledResidualZData U ν hν (FiniteCell.pair p (s • p)) Hθ.1 1 Hθ.2 x) ^ 2)
  have hiC : Integrable dc (jointLaw D U) := by
    exact (fieldCellDataMap G U x).integrable_comp (fun g =>
      ‖localGradient U ν hν g (FiniteCell.pair p (s • p)) -
        localResidual U ν hν g (FiniteCell.pair p (s • p))‖ ^ 2)
  have hiP : Integrable dp (jointLaw D U) := by
    exact (fieldCellDataMap G U (x - step 0)).integrable_comp (fun g =>
      ‖localGradient U ν hν g (FiniteCell.pair p (s • p)) -
        localResidual U ν hν g (FiniteCell.pair p (s • p))‖ ^ 2)
  have hiSum : Integrable (fun a => 2 * Rect.area U * dc a + 2 * Rect.area U * dp a)
      (jointLaw D U) := (hiC.const_mul _).add (hiP.const_mul _)
  have hInt : (∫ a, z a ∂jointLaw D U) ≤
      ∫ a, (2 * Rect.area U * dc a + 2 * Rect.area U * dp a) ∂jointLaw D U := by
    apply integral_mono hiZ hiSum
    intro a
    exact tiledResidualZData_one_sq_le_cellEnergy U ν hν
      (FiniteCell.pair p (s • p)) (G.data.toFun a.1) a.2 x
  have hC := integral_localDifference_sub_energy_of_celiso D G U ν hν p hp x (hceliso_all x)
  have hP := integral_localDifference_sub_energy_of_celiso D G U ν hν p hp
    (x - step 0) (hceliso_all (x - step 0))
  change ν * (∫ a, z a ∂jointLaw D U) ≤ _
  calc
    ν * (∫ a, z a ∂jointLaw D U) ≤
        ν * (∫ a, (2 * Rect.area U * dc a + 2 * Rect.area U * dp a)
          ∂jointLaw D U) := mul_le_mul_of_nonneg_left hInt hν.le
    _ = ν * (2 * Rect.area U * (∫ a, dc a ∂jointLaw D U) +
        2 * Rect.area U * (∫ a, dp a ∂jointLaw D U)) := by
      rw [integral_add (hiC.const_mul _) (hiP.const_mul _),
        integral_const_mul, integral_const_mul]
    _ = 2 * Rect.area U * (ν * (∫ a, dc a ∂jointLaw D U)) +
        2 * Rect.area U * (ν * (∫ a, dp a ∂jointLaw D U)) := by ring
    _ = 2 * Rect.area U * (s * d) := by rw [hC, hP]; ring

/-- Complex finite-range representative on the independent environment/offset law. -/
noncomputable def tiledResidualZL2 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (x : Lattice) : Lp ℂ 2 (jointLaw D U) :=
  (fieldOffsetMap G U).toLp (μ := jointLaw D U) 2 (fun Hθ =>
    (tiledResidualZData U ν hν P Hθ.1 i Hθ.2 x : ℂ))

lemma coeFn_tiledResidualZL2 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (x : Lattice) :
    tiledResidualZL2 D G U ν hν P i x =ᵐ[jointLaw D U] fun a =>
      (tiledResidualZValue G U ν hν P i a x : ℂ) :=
  (fieldOffsetMap G U).coeFn_toLp (μ := jointLaw D U) 2 _

/-- Horizontal glued data respects a common translation of its cell-indexed
field.  These are the original weights and predecessor, not a second gluing. -/
lemma gluedCellHorizontalData_translate_of_eq (U : Rect) (S T : CellIndexedField U)
    (z x : Lattice) (a : Environment × GridOffset U)
    (hST : ∀ y, S (a.2 - offsetCast U z) (y - z) = T a.2 y) :
    gluedCellHorizontalData U S (a.2 - offsetCast U z) (x - z) =
      gluedCellHorizontalData U T a.2 x := by
  have hp : x - z - step 1 = (x - step 1) - z := by abel
  have hb : localCoordinate (a.2 - offsetCast U z).2 (x - z).2 =
      localCoordinate a.2.2 x.2 := by
    change localCoordinate (a.2.2 - (z.2 : ZMod U.n)) (x.2 - z.2) = _
    exact localCoordinate_translate _ _ _
  unfold gluedCellHorizontalData
  rw [hST x, hp, hST (x - step 1), gridHEdge_translate,
    cellTopHEdge_translate, hb]

/-- Vertical counterpart of transported glued data. -/
lemma gluedCellVerticalData_translate_of_eq (U : Rect) (S T : CellIndexedField U)
    (z x : Lattice) (a : Environment × GridOffset U)
    (hST : ∀ y, S (a.2 - offsetCast U z) (y - z) = T a.2 y) :
    gluedCellVerticalData U S (a.2 - offsetCast U z) (x - z) =
      gluedCellVerticalData U T a.2 x := by
  have hp : x - z - step 0 = (x - step 0) - z := by abel
  have hb : localCoordinate (a.2 - offsetCast U z).1 (x - z).1 =
      localCoordinate a.2.1 x.1 := by
    change localCoordinate (a.2.1 - (z.1 : ZMod U.m)) (x.1 - z.1) = _
    exact localCoordinate_translate _ _ _
  unfold gluedCellVerticalData
  rw [hST x, hp, hST (x - step 0), gridVEdge_translate,
    cellRightVEdge_translate, hb]

/-- Exact joint translation covariance of the physical residual.  The proof
uses its defect-free glued formula, so no covariance of a replaced local
stream is being assumed. -/
theorem tiledResidualZValue_translate (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (z x : Lattice) (a : Environment × GridOffset U) :
    tiledResidualZValue G U ν hν P i (jointTranslate U z a) (x - z) =
      tiledResidualZValue G U ν hν P i a x := by
  have hoffset : (jointTranslate U z a).2 = a.2 - offsetCast U z := by
    rcases a with ⟨ω, θ⟩
    rfl
  have hdata (y : Lattice) :
      cellFaceData U (a.2 - offsetCast U z) (y - z)
          (G.data.toFun (translate z a.1)) =
        cellFaceData U a.2 y (G.data.toFun a.1) :=
    fieldCellFaceData_translate G U z y a
  let S : CellIndexedField U := fun θ x =>
    cellGradientData U ν hν P (G.data.toFun (translate z a.1)) θ x -
      cellResidualData U ν hν P (G.data.toFun (translate z a.1)) θ x
  let T : CellIndexedField U := fun θ x =>
    cellGradientData U ν hν P (G.data.toFun a.1) θ x -
      cellResidualData U ν hν P (G.data.toFun a.1) θ x
  have hST (y : Lattice) : S (a.2 - offsetCast U z) (y - z) = T a.2 y := by
    funext e
    exact congrArg₂ (· - ·)
      (congrArg (fun g => localGradient U ν hν g P e) (hdata y))
      (congrArg (fun g => localResidual U ν hν g P e) (hdata y))
  unfold tiledResidualZValue
  rw [tiledResidualZData_eq_gluedCellData, tiledResidualZData_eq_gluedCellData,
    show (jointTranslate U z a).1 = translate z a.1 from rfl, hoffset]
  change gluedCellData U S i (a.2 - offsetCast U z) (x - z) = gluedCellData U T i a.2 x
  fin_cases i
  · exact gluedCellHorizontalData_translate_of_eq U S T z x a hST
  · exact gluedCellVerticalData_translate_of_eq U S T z x a hST

/-- The residual as a covariant finite-range joint field. -/
def tiledResidualZJointField (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) : FiniteRangeJointField U where
  data := (fieldOffsetMap G U).map (fun Hθ x =>
    tiledResidualZData U ν hν P Hθ.1 i Hθ.2 x)
  covariant := by
    intro z a x
    exact tiledResidualZValue_translate G U ν hν P i z x a

lemma tiledResidualZJointField_toFun (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Environment × GridOffset U) (x : Lattice) :
    (tiledResidualZJointField G U ν hν P i).data.toFun a x =
      tiledResidualZValue G U ν hν P i a x := rfl

/-- The squared `L²` norm is exactly the stationary residual quadratic moment;
there is no concealed factor from the complex inclusion. -/
theorem norm_tiledResidualZL2_sq (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (x : Lattice) :
    ‖tiledResidualZL2 D G U ν hν P i x‖ ^ 2 =
      ∫ a, (tiledResidualZValue G U ν hν P i a x) ^ 2 ∂jointLaw D U := by
  let v := tiledResidualZL2 D G U ν hν P i x
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards [coeFn_tiledResidualZL2 D G U ν hν P i x] with a ha
  rw [ha]
  simp only [RCLike.inner_apply, Complex.conj_ofReal]
  simp [pow_two]

/-- Exact `L²` translation covariance of the physical residual representative. -/
theorem jointTranslateLp_tiledResidualZL2 (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (i : Axis) (z x : Lattice) :
    jointTranslateLp D U 2 z (tiledResidualZL2 D G U ν hν P i x) =
      tiledResidualZL2 D G U ν hν P i (x + z) := by
  apply Lp.ext
  filter_upwards [coeFn_jointTranslateLp D U 2 z (tiledResidualZL2 D G U ν hν P i x),
    coeFn_tiledResidualZL2 D G U ν hν P i (x + z),
    (measurePreserving_jointTranslate D U z).quasiMeasurePreserving.ae
      (coeFn_tiledResidualZL2 D G U ν hν P i x)] with a htrans hright hleft
  rw [htrans, hleft, hright]
  simpa only [add_sub_cancel_right] using congrArg (fun r : ℝ => (r : ℂ))
    (tiledResidualZValue_translate G U ν hν P i z (x + z) a)

end
end SquareIce.InfiniteVolume.StationaryCellTrial
