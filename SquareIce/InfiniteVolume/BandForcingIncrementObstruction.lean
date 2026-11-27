/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeSuccessorBandCoercivity
import SquareIce.InfiniteVolume.ActualBandOmittedBridge
import SquareIce.Analysis.ConstantStreamCommonScale
import SquareIce.Analysis.CelisoCornerCounterexample

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.IncrementObstruction

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale.ConstantStream
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.ConstantStreamResponse FiniteCell.CelisoCorner

noncomputable section

/-- The named `L²` exponent fact is kept explicit for the client audit. -/
local instance incrementObstructionFactOneLeTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
/-- The named `L⁴` exponent fact is kept explicit for the client audit. -/
local instance incrementObstructionFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Every increment of a constant covariant cutoff is the zero `Lᵖ` element. -/
lemma constantFaceField_increment_toLp_zero (D : StationaryModel)
    (c : ℝ) (z : Lattice) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ((StationaryModel.cutoffFace D (constantFaceField c)).increment z).toLp p = 0 := by
  apply Lp.ext
  filter_upwards [((StationaryModel.cutoffFace D (constantFaceField c)).increment z).coeFn_toLp p]
    with ω hω
  rw [hω]
  simp [StreamBoundedFace.complex_increment, constantFaceField]

/-- The literal three-increment native `L⁴` band amplitude is zero for a
constant covariant field, on every stationary model. -/
theorem constantFaceField_bandFaceL4_zero (D : StationaryModel) (c : ℝ) :
    bandFaceL4 D (StationaryModel.cutoffFace D (constantFaceField c)) = 0 := by
  unfold bandFaceL4
  rw [constantFaceField_increment_toLp_zero,
    constantFaceField_increment_toLp_zero,
    constantFaceField_increment_toLp_zero]
  norm_num

/-- The literal two-axis `L²` band forcing amplitude is also zero, with both
`xi₀+xi₁` and `xi₀-xi₁` channels retained. -/
theorem constantFaceField_bandAxisL2_zero (D : StationaryModel) (c : ℝ)
    (xi : Axis → ℝ) :
    bandAxisL2 D (StationaryModel.cutoffFace D (constantFaceField c)) xi = 0 := by
  unfold bandAxisL2
  rw [constantFaceField_increment_toLp_zero,
    constantFaceField_increment_toLp_zero,
    constantFaceField_increment_toLp_zero]
  norm_num

/-- Exact complete band source for an old zero stream and a new constant
stream.  The computation uses the actual old minimizer, both `Kb F₀` and
`Kb R₀`, and the rectangle's normalized weighted edge norm. -/
theorem constantStream_bandForcing_potentialDatum
    (U : Rect) (c : ℝ) (p : Fin 2 → ℝ) :
    let Q := potentialDatum p
    let X₀ := localPrimalMinimizer U 1 one_pos (fun _ => 0) Q
    ‖Rect.streamOperator U (fun _ => c) (WithLp.fst X₀)‖ ^ 2 +
        (1 : ℝ)⁻¹ ^ 2 * ‖Rect.streamOperator U (fun _ => c)
          (WithLp.snd X₀ - Rect.streamOperator U (fun _ => 0) (WithLp.fst X₀))‖ ^ 2 =
      4 * c ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by
  dsimp only
  have hold : localPrimalMinimizer U 1 one_pos (fun _ => 0) (potentialDatum p) =
      constantMap (datumConstant U) (potentialDatum p) :=
    FiniteCell.CellIsotropy.grid_primalMinimizer_zero U 1 one_pos (potentialDatum p)
  rw [hold]
  simp only [inv_one, one_pow, one_mul, potentialDatum, constantMap,
    withLp_fst_pair, withLp_snd_pair, LinearMap.coe_mk, AddHom.coe_mk]
  change ‖Rect.streamOperator U (fun _ => c) (Rect.constantField U p)‖ ^ 2 +
    ‖Rect.streamOperator U (fun _ => c)
      (0 - Rect.streamOperator U (fun _ => 0) (Rect.constantField U p))‖ ^ 2 = _
  rw [FiniteCell.CellIsotropy.streamOperator_zero]
  simp only [LinearMap.zero_apply, sub_zero, map_zero, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [Rect.streamOperator_const_constant, Rect.constantField_norm_sq]
  simp only [Rect.gaugeMap_zero, Rect.gaugeMap_one]
  ring

/-- At unit rate the old and new constant-stream minimizers have exactly the
same zero-boundary Dirichlet response.  This prevents mistaking positivity of
the coercive upper-bound source for positivity of the actual corrector. -/
theorem constantStream_dirichletDifference_zero
    (U : Rect) (c : ℝ) (Q : Datum2) :
    Rect.dirichletGradient U
      (localPotential U 1 one_pos (fun _f => (0 : ℝ) + c) Q -
        localPotential U 1 one_pos (fun _ => 0) Q) = 0 := by
  simp only [zero_add, map_sub, dirichletGradient_localPotential_constantStream,
    sub_self]

/-- **No common-scale increment-only bound on the complete band forcing.**
For every nonzero constant height and nonzero potential datum, the complete
old-potential/old-residual source is strictly positive, although both native
band amplitudes vanish.  Consequently no coefficient `C`, cell scales `r,s`,
or axis weights `xi` can make the displayed increment budget bound that
source.  The rate on both sides is one, so no `ν`-normalization is discarded. -/
theorem constantStream_bandForcing_not_le_commonScale_increment_budget
    (D : StationaryModel) (U : Rect) (c : ℝ) (p : Fin 2 → ℝ)
    (C r s : ℝ) (xi : Axis → ℝ)
    (hc : c ≠ 0) (hp : 0 < p 0 ^ 2 + p 1 ^ 2) :
    let Q := potentialDatum p
    let X₀ := localPrimalMinimizer U 1 one_pos (fun _ => 0) Q
    let N4 := bandFaceL4 D (StationaryModel.cutoffFace D (constantFaceField c))
    let N2 := bandAxisL2 D (StationaryModel.cutoffFace D (constantFaceField c)) xi
    ¬ (‖Rect.streamOperator U (fun _ => c) (WithLp.fst X₀)‖ ^ 2 +
        (1 : ℝ)⁻¹ ^ 2 * ‖Rect.streamOperator U (fun _ => c)
          (WithLp.snd X₀ - Rect.streamOperator U (fun _ => 0) (WithLp.fst X₀))‖ ^ 2 ≤
      C * ((256 / (1 : ℝ)) * (r * s * N4) ^ 2 + 4 * (r * s * N2) ^ 2)) := by
  dsimp only
  rw [constantFaceField_bandFaceL4_zero, constantFaceField_bandAxisL2_zero]
  have hsource := constantStream_bandForcing_potentialDatum U c p
  dsimp only at hsource
  rw [hsource]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hpos : 0 < 4 * c ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by positivity
  simpa using (not_le_of_gt hpos)

/-- The same finite-range field supplies both the old rectangular cell and the
literal next-band cell.  Its complete successor source is not controlled by
the common-scale native increment budgets. -/
theorem constantFaceField_successor_not_le_commonScale_increment_budget
    (D : StationaryModel) (U : Rect) (a : Environment × GridOffset U) (x : Lattice)
    (c : ℝ) (p : Fin 2 → ℝ) (C r s : ℝ) (xi : Axis → ℝ)
    (hc : c ≠ 0) (hp : 0 < p 0 ^ 2 + p 1 ^ 2) :
    let g₀ := fieldCellFaceData (constantFaceField 0) U a x
    let gb := fieldCellFaceData (constantFaceField c) U a x
    let Q := potentialDatum p
    let X₀ := localPrimalMinimizer U 1 one_pos g₀ Q
    let K₀ := Rect.streamOperator U g₀
    let Kb := Rect.streamOperator U gb
    let N4 := bandFaceL4 D (StationaryModel.cutoffFace D (constantFaceField c))
    let N2 := bandAxisL2 D (StationaryModel.cutoffFace D (constantFaceField c)) xi
    ¬ (‖Kb (WithLp.fst X₀)‖ ^ 2 +
        (1 : ℝ)⁻¹ ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2 ≤
      C * ((256 / (1 : ℝ)) * (r * s * N4) ^ 2 + 4 * (r * s * N2) ^ 2)) := by
  simpa only [constantFaceField_cellData] using
    (constantStream_bandForcing_not_le_commonScale_increment_budget
      D U c p C r s xi hc hp)

/-- Literal old-field/next-band form of the unit source evaluation. -/
theorem constantFaceField_unitPotential_bandForcing_eq_four
    (U : Rect) (a : Environment × GridOffset U) (x : Lattice) :
    let g₀ := fieldCellFaceData (constantFaceField 0) U a x
    let gb := fieldCellFaceData (constantFaceField 1) U a x
    let Q := potentialDatum ![1, 0]
    let X₀ := localPrimalMinimizer U 1 one_pos g₀ Q
    let K₀ := Rect.streamOperator U g₀
    let Kb := Rect.streamOperator U gb
    ‖Kb (WithLp.fst X₀)‖ ^ 2 +
      (1 : ℝ)⁻¹ ^ 2 * ‖Kb (WithLp.snd X₀ - K₀ (WithLp.fst X₀))‖ ^ 2 = 4 := by
  have h := constantStream_bandForcing_potentialDatum U 1 ![1, 0]
  norm_num at h
  simpa [constantFaceField_cellData] using h

/-- The actual old-plus-next-band Dirichlet difference vanishes even though
the complete source in the preceding theorem is nonzero. -/
theorem constantFaceField_successor_dirichletDifference_zero
    (U : Rect) (a : Environment × GridOffset U) (x : Lattice)
    (c : ℝ) (Q : Datum2) :
    let g₀ := fieldCellFaceData (constantFaceField 0) U a x
    let gb := fieldCellFaceData (constantFaceField c) U a x
    Rect.dirichletGradient U
      (localPotential U 1 one_pos (fun f => g₀ f + gb f) Q -
        localPotential U 1 one_pos g₀ Q) = 0 := by
  simpa only [constantFaceField_cellData] using
    (constantStream_dirichletDifference_zero U c Q)

/-- Unit-height, unit-potential specialization: all three native increments
and both native budgets vanish, while the complete source is exactly four. -/
theorem constantStream_unitPotential_bandForcing_eq_four (U : Rect) :
    let Q := potentialDatum ![1, 0]
    let X₀ := localPrimalMinimizer U 1 one_pos (fun _ => 0) Q
    ‖Rect.streamOperator U (fun _ => 1) (WithLp.fst X₀)‖ ^ 2 +
        (1 : ℝ)⁻¹ ^ 2 * ‖Rect.streamOperator U (fun _ => 1)
          (WithLp.snd X₀ - Rect.streamOperator U (fun _ => 0) (WithLp.fst X₀))‖ ^ 2 = 4 := by
  have h := constantStream_bandForcing_potentialDatum U 1 ![1, 0]
  norm_num at h ⊢
  exact h

end
end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.IncrementObstruction

open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.IncrementObstruction

#check @incrementObstructionFactOneLeTwo
#check @incrementObstructionFactOneLeFour
#check @constantFaceField_increment_toLp_zero
#check @constantFaceField_bandFaceL4_zero
#check @constantFaceField_bandAxisL2_zero
#check @constantStream_bandForcing_potentialDatum
#check @constantStream_dirichletDifference_zero
#check @constantStream_bandForcing_not_le_commonScale_increment_budget
#check @constantFaceField_successor_not_le_commonScale_increment_budget
#check @constantFaceField_unitPotential_bandForcing_eq_four
#check @constantFaceField_successor_dirichletDifference_zero
#check @constantStream_unitPotential_bandForcing_eq_four

#print axioms incrementObstructionFactOneLeTwo
#print axioms incrementObstructionFactOneLeFour
#print axioms constantFaceField_increment_toLp_zero
#print axioms constantFaceField_bandFaceL4_zero
#print axioms constantFaceField_bandAxisL2_zero
#print axioms constantStream_bandForcing_potentialDatum
#print axioms constantStream_dirichletDifference_zero
#print axioms constantStream_bandForcing_not_le_commonScale_increment_budget
#print axioms constantFaceField_successor_not_le_commonScale_increment_budget
#print axioms constantFaceField_unitPotential_bandForcing_eq_four
#print axioms constantFaceField_successor_dirichletDifference_zero
#print axioms constantStream_unitPotential_bandForcing_eq_four
