/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeAugmentedBoundedCellTrial

set_option maxHeartbeats 800000

/-!
# Actual local response on the bounded augmented carrier

The finite-dimensional normal equation makes the local minimizer and gradient
measurable in the literal augmented cell data.  Constant-competitor bounds then
integrate over the independent uniform offset and the product checkerboard law.
No finite-range representative or `celiso` identity is introduced.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set
open SquareIce Components CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.Analysis.ComplexCellContinuation
open SquareIce.Analysis.GridComplexCellContinuation
open SquareIce.Analysis.GridRealCellIdentification

noncomputable section

namespace SquareIce.InfiniteVolume.StationaryCellTrial

local instance augNormalNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance augNormalNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

private def streamEval (U : Rect) (F : Rect.EdgeField U) :
    (Rect.Face U → ℝ) →ₗ[ℝ] Rect.EdgeField U where
  toFun g := Rect.streamOperator U g F
  map_add' g ψ := by
    apply ext_inner_left ℝ
    intro H
    rw [Rect.streamOperator_inner, inner_add_right,
      Rect.streamOperator_inner, Rect.streamOperator_inner]
    simp only [Rect.streamForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c g := by
    apply ext_inner_left ℝ
    intro H
    rw [Rect.streamOperator_inner, real_inner_smul_right, RingHom.id_apply,
      Rect.streamOperator_inner]
    unfold Rect.streamForm
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
end SquareIce.InfiniteVolume.StationaryCellTrial

end

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce.Analysis.GridComplexCellContinuation

noncomputable section

local instance augNormalNeZeroM₂ (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance augNormalNeZeroN₂ (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

private lemma continuous_cellResidualMatrix_streamOperator (U : Rect) :
    Continuous (fun g : Rect.Face U → ℝ =>
      cellResidualMatrix (Rect.streamOperator U g)) := by
  let b := stdOrthonormalBasis ℝ (PairSpace (Rect.EdgeField U))
  apply continuous_matrix
  intro i j
  unfold cellResidualMatrix
  simp only [LinearMap.toMatrix_apply]
  change Continuous (fun g : Rect.Face U → ℝ =>
    (b.toBasis.repr (residualPart (Rect.streamOperator U g) (b j))) i)
  simp only [OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  change Continuous (fun g : Rect.Face U → ℝ =>
    inner ℝ (WithLp.fst (b i)) 0 + inner ℝ (WithLp.snd (b i))
      (WithLp.snd (b j) - Rect.streamOperator U g (WithLp.fst (b j))))
  simp only [inner_zero_right, zero_add]
  exact continuous_const.inner (continuous_const.sub
    (streamEval U (WithLp.fst (b j))).continuous_of_finiteDimensional)

end
end SquareIce.InfiniteVolume.StationaryCellTrial

namespace SquareIce.Analysis.ComplexCellContinuation

noncomputable section

open Matrix

private lemma ContinuousAt.matrix_mul' {X m n p R : Type*}
    [TopologicalSpace X] [TopologicalSpace R] [Fintype n]
    [Mul R] [AddCommMonoid R] [ContinuousAdd R] [ContinuousMul R]
    {A : X → Matrix m n R} {B : X → Matrix n p R} {x : X}
    (hA : ContinuousAt A x) (hB : ContinuousAt B x) :
    ContinuousAt (fun x => A x * B x) x :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hA.prodMk hB)

private lemma continuousAt_responseMatrix
    {r₁ r₂ n k d : Type*} [Fintype r₁] [Fintype r₂] [Fintype n]
    [Fintype k] [Fintype d] [DecidableEq k] [DecidableEq d]
    (B : Matrix n k ℝ) (D : Matrix n d ℝ) (C₁ : Matrix r₁ n ℂ)
    (C₂ : Matrix r₂ n ℂ) (hB : Function.Injective (ofRealMatrix B).mulVec)
    (hKill : ∀ v : n → ℂ, C₁ *ᵥ v = 0 → C₂ *ᵥ v = 0 → v = 0)
    {z : ℂ} (hz : z ∈ rightHalfPlane) :
    ContinuousAt (fun X : Matrix r₂ n ℂ => responseMatrix B D C₁ X z) C₂ := by
  have hE : Continuous (fun X : Matrix r₂ n ℂ => energyMatrix C₁ X z) := by
    unfold energyMatrix
    fun_prop
  have hV : Continuous (fun X : Matrix r₂ n ℂ => variationMatrix B C₁ X z) := by
    unfold variationMatrix
    exact continuous_const.matrix_mul hE |>.matrix_mul continuous_const
  have hunit : IsUnit (variationMatrix B C₁ C₂ z) :=
    variationMatrix_isUnit B C₁ C₂ hB hKill hz
  have hdet : (variationMatrix B C₁ C₂ z).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hinv : ContinuousAt (fun X : Matrix r₂ n ℂ =>
      (variationMatrix B C₁ X z)⁻¹) C₂ :=
    (continuousAt_matrix_inv _ (by
      simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ hdet))).comp hV.continuousAt
  unfold responseMatrix
  exact continuousAt_const.sub
    ((continuousAt_const.matrix_mul' hinv).matrix_mul'
      ((continuousAt_const.matrix_mul' hE.continuousAt).matrix_mul' continuousAt_const))

end
end SquareIce.Analysis.ComplexCellContinuation

namespace SquareIce.Analysis.ComplexCellContinuation

noncomputable section

open Matrix

private lemma continuousAt_responseMatrix_ofReal
    {r₁ r₂ n k d : Type*} [Fintype r₁] [Fintype r₂] [Fintype n]
    [Fintype k] [Fintype d] [DecidableEq k] [DecidableEq d]
    (B : Matrix n k ℝ) (D : Matrix n d ℝ) (C₁ : Matrix r₁ n ℂ)
    (C₂ : Matrix r₂ n ℝ) (hB : Function.Injective (ofRealMatrix B).mulVec)
    (hKill : ∀ v : n → ℂ, C₁ *ᵥ v = 0 → (ofRealMatrix C₂) *ᵥ v = 0 → v = 0)
    {z : ℂ} (hz : z ∈ rightHalfPlane) :
    ContinuousAt (fun X : Matrix r₂ n ℝ => responseMatrix B D C₁ (ofRealMatrix X) z) C₂ := by
  have hmap : Continuous (fun X : Matrix r₂ n ℝ => ofRealMatrix X) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  exact (continuousAt_responseMatrix B D C₁ (ofRealMatrix C₂)
    hB hKill (z := z) hz).comp hmap.continuousAt

end
end SquareIce.Analysis.ComplexCellContinuation


namespace SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

open SquareIce.Analysis.ComplexCellContinuation
open SquareIce.Analysis.GridComplexCellContinuation
open SquareIce.Analysis.GridRealCellIdentification
open Matrix

private lemma continuous_primalMinimizerMatrix_streamOperator
    (U : Rect) (ν : ℝ) (hν : 0 < ν) :
    Continuous (fun g : Rect.Face U → ℝ =>
      primalMinimizerMatrix ν hν (Rect.streamOperator U g)
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)) := by
  have hcomplex : Continuous (fun g : Rect.Face U → ℝ =>
      continuedCellResponseMatrix (Rect.streamOperator U g)
        (datumConstant U) (Rect.potZero U) (Rect.solZero U) (ν : ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro g
    unfold continuedCellResponseMatrix
    exact ContinuousAt.comp
      (f := fun g : Rect.Face U → ℝ => cellResidualMatrix (Rect.streamOperator U g))
      (continuousAt_responseMatrix_ofReal
        (cellVariationMatrix (Rect.potZero U) (Rect.solZero U))
        (cellDatumMatrix (datumConstant U))
        (ofRealMatrix (cellPotentialMatrix (E := Rect.EdgeField U)))
        (cellResidualMatrix (Rect.streamOperator U g))
        (cellVariationMatrix_complex_injective _ _)
        (cell_commonKernel _) (z := (ν : ℂ))
        (by simpa only [rightHalfPlane, Set.mem_ofPred_eq, Complex.ofReal_re] using hν))
      (continuous_cellResidualMatrix_streamOperator U).continuousAt
  apply continuous_matrix
  intro i j
  have heq : (fun g : Rect.Face U → ℝ =>
      primalMinimizerMatrix ν hν (Rect.streamOperator U g)
        (datumConstant U) (Rect.potZero U) (Rect.solZero U) i j) =
      (fun g => (continuedCellResponseMatrix (Rect.streamOperator U g)
        (datumConstant U) (Rect.potZero U) (Rect.solZero U) (ν : ℂ) i j).re) := by
    funext g
    rw [continuedCellResponseMatrix_ofReal_eq_primalMinimizerMatrix]
    rfl
  rw [heq]
  exact Complex.continuous_re.comp (hcomplex.matrix_elem i j)

end
end SquareIce.InfiniteVolume.StationaryCellTrial


namespace SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

open SquareIce.Analysis.GridRealCellIdentification

private lemma continuous_localPrimalMinimizer_streamOperator
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Continuous (fun g : Rect.Face U → ℝ => localPrimalMinimizer U ν hν g P) := by
  let bD := stdOrthonormalBasis ℝ Datum2
  let bE := stdOrthonormalBasis ℝ (PairSpace (Rect.EdgeField U))
  have hmat := continuous_primalMinimizerMatrix_streamOperator U ν hν
  have hPi : Continuous (fun g : Rect.Face U → ℝ => fun i =>
      (bE.toBasis.repr (localPrimalMinimizer U ν hν g P)) i) := by
    have hprod := hmat.matrix_mulVec
      (continuous_const : Continuous (fun _ : Rect.Face U → ℝ => fun j =>
        (bD.toBasis.repr P) j))
    apply hprod.congr
    intro g
    exact LinearMap.toMatrix_mulVec_repr bD.toBasis bE.toBasis
      (primalMinimizerMap ν hν (Rect.streamOperator U g) (datumConstant U)
        (Rect.potZero U) (Rect.solZero U)) P
  have hE : Continuous (fun g : Rect.Face U → ℝ =>
      bE.repr (localPrimalMinimizer U ν hν g P)) := by
    apply ((PiLp.continuous_toLp 2 (fun _ => ℝ)).comp hPi).congr
    intro g
    apply (WithLp.ext_iff 2).2
    funext i
    exact OrthonormalBasis.coe_toBasis_repr_apply bE _ i
  apply (bE.repr.symm.continuous.comp hE).congr
  intro g
  exact bE.repr.symm_apply_apply _

end
end SquareIce.InfiniteVolume.StationaryCellTrial

namespace SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

private lemma continuous_localGradient_streamOperator
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Continuous (fun g : Rect.Face U → ℝ => localGradient U ν hν g P) := by
  have hm := continuous_localPrimalMinimizer_streamOperator U ν hν P
  have hp := (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).comp hm
  apply hp.congr
  intro g
  rfl

end
end SquareIce.InfiniteVolume.StationaryCellTrial

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial

open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.Probability
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response CellGrid.Rect
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeTiledTrialU4

noncomputable section

local instance augCellEdgeMeasurableSpace (U : Rect) :
    MeasurableSpace (Rect.EdgeField U) := borel _
local instance augCellEdgeBorelSpace (U : Rect) : BorelSpace (Rect.EdgeField U) := ⟨rfl⟩
local instance augCellPairMeasurableSpace (U : Rect) :
    MeasurableSpace (PairSpace (Rect.EdgeField U)) := borel _
local instance augCellPairBorelSpace (U : Rect) :
    BorelSpace (PairSpace (Rect.EdgeField U)) := ⟨rfl⟩
local instance augCellNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance augCellNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance augCellOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance augCellJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure ((law D).prod (offsetLaw U)) := by
  infer_instance

/-- The actual zero-boundary primal minimizer is jointly measurable in the
bounded augmented cell data. -/
theorem measurable_augmentedLocalPrimalMinimizer
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    Measurable (fun a : Ω × GridOffset U =>
      localPrimalMinimizer U ν hν (augmentedCellFaceData G U a 0) P) := by
  exact (continuous_localPrimalMinimizer_streamOperator U ν hν P).measurable.comp
    (measurable_augmentedCellFaceData_joint G U 0)

/-- The minimizing potential component is jointly measurable. -/
theorem measurable_augmentedLocalGradient
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    Measurable (fun a : Ω × GridOffset U =>
      localGradient U ν hν (augmentedCellFaceData G U a 0) P) := by
  exact (continuous_localGradient_streamOperator U ν hν P).measurable.comp
    (measurable_augmentedCellFaceData_joint G U 0)

/-- The minimizing flux is jointly measurable with the same fixed datum. -/
theorem measurable_augmentedLocalFlux
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    Measurable (fun a : Ω × GridOffset U =>
      localFlux U ν hν (augmentedCellFaceData G U a 0) P) := by
  have hm := measurable_augmentedLocalPrimalMinimizer G U ν hν P
  exact (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)).measurable.comp hm

/-- The zero-boundary gradient is measurable through its exact identification
with the minimizing potential component minus the fixed constant datum. -/
theorem measurable_augmentedDirichletGradient
    (G : AugmentedBoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    Measurable (fun a : Ω × GridOffset U => Rect.dirichletGradient U
      (localPotential U ν hν (augmentedCellFaceData G U a 0) P)) := by
  have heq : (fun a : Ω × GridOffset U => Rect.dirichletGradient U
      (localPotential U ν hν (augmentedCellFaceData G U a 0) P)) =
      (fun a => localGradient U ν hν (augmentedCellFaceData G U a 0) P -
        datumConstant U (WithLp.fst P)) := by
    funext a
    rw [dirichletGradient_localPotential_eq_celmassG]
    rfl
  rw [heq]
  exact (measurable_augmentedLocalGradient G U ν hν P).sub measurable_const

/-- The exact fixed-datum flux mean is an integrable constant observable on
every probability law; no stationarity or replacement law is used. -/
theorem integral_augmentedLocalFlux_mean {μ : Measure (Ω × GridOffset U)}
    [IsProbabilityMeasure μ] (G : AugmentedBoundedCovariantFaceField)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∫ a, datumMean U (localFlux U ν hν (augmentedCellFaceData G U a 0) P) ∂μ =
      WithLp.snd P := by
  have heq : (fun a : Ω × GridOffset U =>
      datumMean U (localFlux U ν hν (augmentedCellFaceData G U a 0) P)) =
      (fun _ => WithLp.snd P) := by
    funext a
    exact localFlux_mean U ν hν _ P
  rw [heq]
  simp

/-- Fourth-power constant-competitor estimate at every actual augmented sample. -/
theorem augmentedDirichletGradient_four_le
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 1 ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (a : Ω × GridOffset U) :
    ‖Rect.dirichletGradient U (localPotential U ν hν
      (augmentedCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 4 ≤
      4 * (correctorGradientConstant ν G.bound) ^ 2 * s ^ 4 := by
  rw [dirichletGradient_localPotential_eq_celmassG]
  exact celmassG_norm_four_le_four_const_sq_s_four U _
    (abs_augmentedCellFaceData_le G U a 0) ν hν hs p hp

/-- The literal fourth cell-gradient observable is integrable on the actual
augmented product law. -/
theorem integrable_augmentedDirichletGradient_four (D : StationaryModel)
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 1 ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    Integrable (fun a : Ω × GridOffset U =>
      ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 4)
      ((law D).prod (offsetLaw U)) := by
  have hm : Measurable (fun a : Ω × GridOffset U =>
      ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 4) :=
    (continuous_norm.pow 4).measurable.comp
      (measurable_augmentedDirichletGradient G U ν hν (FiniteCell.pair p (s • p)))
  apply Integrable.of_bound hm.aestronglyMeasurable
    (4 * (correctorGradientConstant ν G.bound) ^ 2 * s ^ 4)
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact augmentedDirichletGradient_four_le G U ν hν hs p hp a

/-- Integrated fourth-gradient budget on the literal augmented carrier. -/
theorem integral_augmentedDirichletGradient_four_le (D : StationaryModel)
    (G : AugmentedBoundedCovariantFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) {s : ℝ} (hs : 1 ≤ s)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    (∫ a : Ω × GridOffset U,
      ‖Rect.dirichletGradient U (localPotential U ν hν
        (augmentedCellFaceData G U a 0) (FiniteCell.pair p (s • p)))‖ ^ 4
      ∂((law D).prod (offsetLaw U))) ≤
      4 * (correctorGradientConstant ν G.bound) ^ 2 * s ^ 4 := by
  calc
    _ ≤ ∫ _a : Ω × GridOffset U,
        4 * (correctorGradientConstant ν G.bound) ^ 2 * s ^ 4
        ∂((law D).prod (offsetLaw U)) := by
      apply integral_mono (integrable_augmentedDirichletGradient_four D G U ν hν hs p hp)
        (integrable_const _)
      exact augmentedDirichletGradient_four_le G U ν hν hs p hp
    _ = _ := by simp

end

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial

open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.Analysis.ComplexCellContinuation
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial

#check @augNormalNeZeroM
#check @augNormalNeZeroN
#check @streamEval
#check @augNormalNeZeroM₂
#check @augNormalNeZeroN₂
#check @continuous_cellResidualMatrix_streamOperator
#check @ContinuousAt.matrix_mul'
#check @continuousAt_responseMatrix
#check @continuousAt_responseMatrix_ofReal
#check @continuous_primalMinimizerMatrix_streamOperator
#check @continuous_localPrimalMinimizer_streamOperator
#check @continuous_localGradient_streamOperator
#check @augCellEdgeMeasurableSpace
#check @augCellEdgeBorelSpace
#check @augCellPairMeasurableSpace
#check @augCellPairBorelSpace
#check @augCellNeZeroM
#check @augCellNeZeroN
#check @augCellOffsetProbability
#check @augCellJointProbability
#check @measurable_augmentedLocalPrimalMinimizer
#check @measurable_augmentedLocalGradient
#check @measurable_augmentedLocalFlux
#check @measurable_augmentedDirichletGradient
#check @integral_augmentedLocalFlux_mean
#check @augmentedDirichletGradient_four_le
#check @integrable_augmentedDirichletGradient_four
#check @integral_augmentedDirichletGradient_four_le

#print axioms augNormalNeZeroM
#print axioms augNormalNeZeroN
#print axioms streamEval
#print axioms augNormalNeZeroM₂
#print axioms augNormalNeZeroN₂
#print axioms continuous_cellResidualMatrix_streamOperator
#print axioms ContinuousAt.matrix_mul'
#print axioms continuousAt_responseMatrix
#print axioms continuousAt_responseMatrix_ofReal
#print axioms continuous_primalMinimizerMatrix_streamOperator
#print axioms continuous_localPrimalMinimizer_streamOperator
#print axioms continuous_localGradient_streamOperator
#print axioms augCellEdgeMeasurableSpace
#print axioms augCellEdgeBorelSpace
#print axioms augCellPairMeasurableSpace
#print axioms augCellPairBorelSpace
#print axioms augCellNeZeroM
#print axioms augCellNeZeroN
#print axioms augCellOffsetProbability
#print axioms augCellJointProbability
#print axioms measurable_augmentedLocalPrimalMinimizer
#print axioms measurable_augmentedLocalGradient
#print axioms measurable_augmentedLocalFlux
#print axioms measurable_augmentedDirichletGradient
#print axioms integral_augmentedLocalFlux_mean
#print axioms augmentedDirichletGradient_four_le
#print axioms integrable_augmentedDirichletGradient_four
#print axioms integral_augmentedDirichletGradient_four_le
