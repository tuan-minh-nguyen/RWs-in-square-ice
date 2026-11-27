/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAugmentedBoundedDirectPrimal
import SquareIce.Analysis.ConstantStreamCommonScale

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# The residual current omitted by the direct mass/stream budget

The direct bounded-augmented Poincare theorem controls a mass term and two
omitted-stream terms. This file constructs the literal physical residual
current on the same carrier and evaluates it for a constant covariant field.
The constant minimizer has zero Dirichlet corrector, but its skew residual is
nonzero. Hence the missing current cannot be inferred from that mass/stream
budget or from its zero cell-gradient input.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.CommonScale.ConstantStream
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid CellGrid.Rect

noncomputable section

local instance residualObstructionNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance residualObstructionNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance residualObstructionOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance residualObstructionJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- A constant field is a bounded covariant field on the original augmented
carrier. It is a test field, not an assertion about a normalized dyadic band. -/
def constantAugmentedField (c : ℝ) : AugmentedBoundedCovariantFaceField where
  toFun _ _ := c
  measurable_toFun _ := measurable_const
  bound := |c|
  norm_le _ _ := by rw [Real.norm_eq_abs]
  covariant _ _ _ := rfl

@[simp] theorem constantAugmentedField_apply (c : ℝ) (a : Ω) (x : Lattice) :
    (constantAugmentedField c).toFun a x = c := rfl

@[simp] theorem augmentedCellFaceData_constant (U : Rect)
    (a : Ω × GridOffset U) (x : Lattice) (c : ℝ) :
    augmentedCellFaceData (constantAugmentedField c) U a x = (fun _ => c) := by
  funext f
  rfl

/-- The literal physical residual `ν⁻¹((νI+K_H)F_R-J_R)`, evaluated on the
bounded augmented environment/phase/independent-offset carrier. -/
def augmentedResidualZValue (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (x : Lattice) : ℝ :=
  tiledResidualZData U ν hν P (G.toFun a.1) i a.2 x

/-- The two physical residual-current second moments at the origin. This is
the bounded-augmented counterpart of `celmass2CurrentSq`, without introducing
an `hEnergy` abstraction. -/
noncomputable def augmentedResidualCurrentSq (D : StationaryModel)
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : ℝ :=
  (∫ a, (augmentedResidualZValue G U ν hν P 0 a 0) ^ 2
      ∂(law D).prod (offsetLaw U)) +
    ∫ a, (augmentedResidualZValue G U ν hν P 1 a 0) ^ 2
      ∂(law D).prod (offsetLaw U)

/-- Expansion retaining the actual tiled minimizer, skew operator, flux,
boundary-gluing maps and `ν`; no omitted-stream term is included here. -/
theorem augmentedResidualZValue_eq_physical (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (x : Lattice) :
    augmentedResidualZValue G U ν hν P i a x =
      ν⁻¹ * (ν * tiledGradientData U ν hν P (G.toFun a.1) i a.2 x +
        fullStreamData (G.toFun a.1)
          (fun j y => tiledGradientData U ν hν P (G.toFun a.1) j a.2 y) i x -
        tiledFluxData U ν hν P i (G.toFun a.1) a.2 x) := rfl

/-- The same current is the positively boundary-weighted gluing of the actual
cell minimizer's potential component minus its residual. -/
theorem augmentedResidualZValue_eq_glued (G : AugmentedBoundedCovariantFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis)
    (a : Ω × GridOffset U) (x : Lattice) :
    augmentedResidualZValue G U ν hν P i a x =
      gluedCellData U (fun θ y =>
        cellGradientData U ν hν P (G.toFun a.1) θ y -
          cellResidualData U ν hν P (G.toFun a.1) θ y) i a.2 x := by
  exact tiledResidualZData_eq_gluedCellData U ν hν P (G.toFun a.1) i a.2 x

private lemma dirichletGradient_injective_aux (U : Rect) :
    Function.Injective (Rect.dirichletGradient U) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  apply Subtype.ext
  funext x
  have hsq := dirichlet_apply_sq_le_horizontal U u x.1 x.2
  have hz : Rect.gradient U u.1 = 0 := hu
  rw [hz] at hsq
  simp at hsq
  simpa using hsq

/-- The full zero-boundary potential, not just its gradient, vanishes for a
constant stream and arbitrary fixed datum. -/
theorem localPotential_constantStream_zero (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (c : ℝ) (P : Datum2) :
    localPotential U ν hν (fun _ => c) P = 0 := by
  apply dirichletGradient_injective_aux U
  rw [dirichletGradient_localPotential_constantStream]
  exact (Rect.dirichletGradient U).map_zero.symm

/-- Consequently the literal direct tiled representative is identically zero
for a constant bounded augmented field. -/
theorem augmentedTiledPotentialValue_constant_zero (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (c : ℝ) (P : Datum2)
    (a : Ω × GridOffset U) (x : Lattice) :
    augmentedTiledPotentialValue (constantAugmentedField c) U ν hν P a x = 0 := by
  unfold augmentedTiledPotentialValue
  rw [augmentedCellFaceData_constant, localPotential_constantStream_zero]
  rfl

/-- The stationary second moment of the direct representative also vanishes. -/
theorem integral_augmentedTiledPotential_constant_zero (D : StationaryModel)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (c : ℝ) (P : Datum2) :
    (∫ a, augmentedTiledPotentialValue (constantAugmentedField c) U ν hν P a 0 ^ 2
      ∂(law D).prod (offsetLaw U)) = 0 := by
  simp_rw [augmentedTiledPotentialValue_constant_zero]
  simp

/-- Its cell-gradient second moment is exactly zero as well. -/
theorem integral_dirichletGradient_constant_zero (D : StationaryModel) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (c : ℝ) (P : Datum2) :
    (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData (constantAugmentedField c) U a 0) P)‖ ^ 2
      ∂(law D).prod (offsetLaw U)) = 0 := by
  have heq : (fun a : Ω × GridOffset U =>
      ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData (constantAugmentedField c) U a 0) P)‖ ^ 2) =
      (fun _ => (0 : ℝ)) := by
    funext a
    rw [augmentedCellFaceData_constant,
      dirichletGradient_localPotential_constantStream]
    simp
  rw [heq]
  simp

private lemma localGradient_constantStream (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (c : ℝ) (P : Datum2) :
    localGradient U ν hν (fun _ => c) P =
      Rect.constantField U (WithLp.fst P).ofLp := by
  unfold localGradient
  rw [localPrimalMinimizer_constantStream]
  rfl

private lemma localResidual_unit_constantStream (U : Rect)
    (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    localResidual U 1 one_pos (fun _ => c) (FiniteCell.pair p p) =
      Rect.constantField U (p.ofLp - Rect.gaugeMap c p.ofLp) := by
  unfold localResidual FiniteCell.residual
  rw [localPrimalMinimizer_constantStream]
  change 1⁻¹ • (Rect.constantField U p.ofLp -
    Rect.streamOperator U (fun _ => c) (Rect.constantField U p.ofLp)) = _
  rw [Rect.streamOperator_const_constant]
  simp only [inv_one, one_smul]
  funext e
  cases e <;> rfl

private lemma localGradient_sub_localResidual_unit_constantStream (U : Rect)
    (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    localGradient U 1 one_pos (fun _ => c) (FiniteCell.pair p p) -
        localResidual U 1 one_pos (fun _ => c) (FiniteCell.pair p p) =
      Rect.constantField U (Rect.gaugeMap c p.ofLp) := by
  rw [localGradient_constantStream, localResidual_unit_constantStream]
  funext e
  cases e with
  | inl e =>
      change p.ofLp 0 - (p.ofLp - Rect.gaugeMap c p.ofLp) 0 =
        Rect.gaugeMap c p.ofLp 0
      simp only [Pi.sub_apply, Rect.gaugeMap_zero]
      ring
  | inr e =>
      change p.ofLp 1 - (p.ofLp - Rect.gaugeMap c p.ofLp) 1 =
        Rect.gaugeMap c p.ofLp 1
      simp only [Pi.sub_apply, Rect.gaugeMap_one]
      ring

private lemma gluedCellData_constant (U : Rect) (v : Fin 2 → ℝ)
    (i : Axis) (θ : GridOffset U) (x : Lattice) :
    gluedCellData U (fun _ _ => Rect.constantField U v) i θ x = v i := by
  fin_cases i
  · unfold gluedCellData gluedCellHorizontalData
    by_cases hb : localCoordinate θ.2 x.2 = 0
    · have hw : Rect.coordWeight U.n (gridHEdge U θ x).2 = 1 / 2 := by
        simp [Rect.coordWeight, gridHEdge, localVertexCoordinate, hb]
      have ht : Rect.coordWeight U.n (cellTopHEdge U θ x).2 = 1 / 2 := by
        simp [Rect.coordWeight, cellTopHEdge]
      simp [hb, hw, ht]
      ring
    · have hw : Rect.coordWeight U.n (gridHEdge U θ x).2 = 1 :=
        coordWeight_localVertex_eq_one θ.2 x.2 hb
      simp [hb, hw]
  · unfold gluedCellData gluedCellVerticalData
    by_cases hb : localCoordinate θ.1 x.1 = 0
    · have hw : Rect.coordWeight U.m (gridVEdge U θ x).1 = 1 / 2 := by
        simp [Rect.coordWeight, gridVEdge, localVertexCoordinate, hb]
      have ht : Rect.coordWeight U.m (cellRightVEdge U θ x).1 = 1 / 2 := by
        simp [Rect.coordWeight, cellRightVEdge]
      simp [hb, hw, ht]
      ring
    · have hw : Rect.coordWeight U.m (gridVEdge U θ x).1 = 1 :=
        coordWeight_localVertex_eq_one θ.1 x.1 hb
      simp [hb, hw]

/-- At unit rate, unit collinear flux datum and constant height `c`, the
literal residual current is the constant skew field `K_c p` at every point,
phase and offset. -/
theorem augmentedResidualZValue_unit_constant (U : Rect) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (i : Axis) (a : Ω × GridOffset U) (x : Lattice) :
    augmentedResidualZValue (constantAugmentedField c) U 1 one_pos
      (FiniteCell.pair p p) i a x = Rect.gaugeMap c p.ofLp i := by
  rw [augmentedResidualZValue_eq_glued]
  have hcell (θ : GridOffset U) (y : Lattice) :
      cellGradientData U 1 one_pos (FiniteCell.pair p p)
          ((constantAugmentedField c).toFun a.1) θ y -
        cellResidualData U 1 one_pos (FiniteCell.pair p p)
          ((constantAugmentedField c).toFun a.1) θ y =
        Rect.constantField U (Rect.gaugeMap c p.ofLp) := by
    exact localGradient_sub_localResidual_unit_constantStream U c p
  simp_rw [hcell]
  exact gluedCellData_constant U (Rect.gaugeMap c p.ofLp) i a.2 x

/-- Exact two-axis current moment. The factor four is the squared skew gain;
boundary weights integrate to one and are not dropped. -/
theorem augmentedResidualCurrentSq_unit_constant (D : StationaryModel) (U : Rect)
    (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    augmentedResidualCurrentSq D (constantAugmentedField c) U 1 one_pos
      (FiniteCell.pair p p) = 4 * c ^ 2 * ‖p‖ ^ 2 := by
  unfold augmentedResidualCurrentSq
  simp_rw [augmentedResidualZValue_unit_constant]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Rect.gaugeMap_zero, Rect.gaugeMap_one]
  ring

/-- In particular, a unit datum has current second moment exactly `4*c²`. -/
theorem augmentedResidualCurrentSq_unit_constant_of_unit (D : StationaryModel)
    (U : Rect) (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    augmentedResidualCurrentSq D (constantAugmentedField c) U 1 one_pos
      (FiniteCell.pair p p) = 4 * c ^ 2 := by
  rw [augmentedResidualCurrentSq_unit_constant, hp, mul_one]

/-- A literal common-scale obstruction to reading the direct mass/stream
budget as a full physical-current budget.  On the `1×1` cell take
`lambda=r=s=nu=1`, `d=0`, `N4=N2=CG=B4=C2=0`.  The direct expression and its
upper endpoint are zero, yet the omitted `8*nu*current` term is `32`. -/
theorem constantStream_commonScale_zero_directBudget_and_positive_current
    (D : StationaryModel) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    let U := squareRect 1 (by norm_num)
    let G := constantAugmentedField 1
    let P := FiniteCell.pair p p
    let directBudget :=
      4 * 1 * (∫ a, augmentedTiledPotentialValue G U 1 one_pos P a 0 ^ 2
          ∂(law D).prod (offsetLaw U)) +
        (8 * (((4 * Real.sqrt 2 * 0 *
          ‖augmentedTiledPotentialL4 G U 1 one_pos P 0
            (μ := (law D).prod (offsetLaw U))‖) ^ 2) / 1) +
          8 * ((2 * 1)⁻¹ * 0 ^ 2))
    let directUpper :=
      (4 * 0 + (4 * correctorGradientConstant 1 G.bound) * 0 + 0) *
        (1 * 0 + (1 : ℝ)⁻¹)
    directBudget = 0 ∧ directUpper = 0 ∧
      8 * 1 * augmentedResidualCurrentSq D G U 1 one_pos P = 32 ∧
      ¬ (directBudget + 8 * 1 * augmentedResidualCurrentSq D G U 1 one_pos P ≤
        directUpper) := by
  dsimp only
  have hmass := integral_augmentedTiledPotential_constant_zero
    D (squareRect 1 (by norm_num)) 1 one_pos 1 (FiniteCell.pair p p)
  have hcurrent := augmentedResidualCurrentSq_unit_constant_of_unit
    D (squareRect 1 (by norm_num)) 1 p hp
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · rw [hmass]
    norm_num
  · rw [hcurrent]
    norm_num
  · rw [hmass, hcurrent]
    norm_num

end

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4.DirectPrimal.ResidualObstruction

#check @residualObstructionNeZeroM
#check @residualObstructionNeZeroN
#check @residualObstructionOffsetProbability
#check @residualObstructionJointProbability
#check @constantAugmentedField
#check @constantAugmentedField_apply
#check @augmentedCellFaceData_constant
#check @augmentedResidualZValue
#check @augmentedResidualCurrentSq
#check @augmentedResidualZValue_eq_physical
#check @augmentedResidualZValue_eq_glued
#check @localPotential_constantStream_zero
#check @augmentedTiledPotentialValue_constant_zero
#check @integral_dirichletGradient_constant_zero
#check @augmentedResidualZValue_unit_constant
#check @augmentedResidualCurrentSq_unit_constant
#check @augmentedResidualCurrentSq_unit_constant_of_unit
#check @integral_augmentedTiledPotential_constant_zero
#check @constantStream_commonScale_zero_directBudget_and_positive_current
#check @dirichletGradient_injective_aux
#check @localGradient_constantStream
#check @localResidual_unit_constantStream
#check @localGradient_sub_localResidual_unit_constantStream
#check @gluedCellData_constant

#print axioms residualObstructionNeZeroM
#print axioms residualObstructionNeZeroN
#print axioms residualObstructionOffsetProbability
#print axioms residualObstructionJointProbability
#print axioms constantAugmentedField
#print axioms constantAugmentedField_apply
#print axioms augmentedCellFaceData_constant
#print axioms augmentedResidualZValue
#print axioms augmentedResidualCurrentSq
#print axioms augmentedResidualZValue_eq_physical
#print axioms augmentedResidualZValue_eq_glued
#print axioms localPotential_constantStream_zero
#print axioms augmentedTiledPotentialValue_constant_zero
#print axioms integral_dirichletGradient_constant_zero
#print axioms augmentedResidualZValue_unit_constant
#print axioms augmentedResidualCurrentSq_unit_constant
#print axioms augmentedResidualCurrentSq_unit_constant_of_unit

#print axioms integral_augmentedTiledPotential_constant_zero
#print axioms constantStream_commonScale_zero_directBudget_and_positive_current
#print axioms dirichletGradient_injective_aux
#print axioms localGradient_constantStream
#print axioms localResidual_unit_constantStream
#print axioms localGradient_sub_localResidual_unit_constantStream
#print axioms gluedCellData_constant
