import SquareIce.Probability.NormalizedDyadicChangingCell
import SquareIce.Analysis.GridRealCellIdentification

/-!
# Integrated changing-cell moments for normalized dyadic bands

This module upgrades the Wave 69 pointwise changing-cell bound in two steps.
First, finite-dimensional normal-equation matrices prove continuity of the
actual local primal minimizer in its cell face data.  Finite discrete grid
offsets then give joint environment/offset measurability, without inventing a
`FiniteRangeFaceField`.  Second, the literal pointwise fourth-energy estimate
is integrated over the existing independent environment/offset probability
law.  The actual band's component-finiteness premise remains explicit.

No finite global range or support, scale series, qhtail, Moser iteration,
ungradiented summability, tightness, qip, or MainMomentStatement is claimed.
-/

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory
open SquareIce Components CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.Analysis.ComplexCellContinuation
open SquareIce.Analysis.GridComplexCellContinuation
open SquareIce.Analysis.GridRealCellIdentification

noncomputable section

namespace SquareIce.InfiniteVolume.StationaryCellTrial

local instance probeNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance probeNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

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

local instance probeNeZeroM₂ (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance probeNeZeroN₂ (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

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

private def edgeEvaluation (U : Rect) (e : Rect.Edge U) :
    Rect.EdgeField U →ₗ[ℝ] ℝ where
  toFun F := F e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma continuous_fourthEnergy_localGradient_at_one
    (U : Rect) (P : Datum2) :
    Continuous (fun g : Rect.Face U → ℝ =>
      Rect.fourthEnergy U (localGradient U 1 one_pos g P)) := by
  have hV := continuous_localGradient_streamOperator U 1 one_pos P
  unfold Rect.fourthEnergy Rect.horizontalFourthEnergy Rect.verticalFourthEnergy
  apply continuous_const.mul
  apply Continuous.add
  · apply continuous_finsetSum
    intro e _
    exact continuous_const.mul
      (((edgeEvaluation U (Sum.inl e)).continuous_of_finiteDimensional.comp hV).pow 4)
  · apply continuous_finsetSum
    intro e _
    exact continuous_const.mul
      (((edgeEvaluation U (Sum.inr e)).continuous_of_finiteDimensional.comp hV).pow 4)

end
end SquareIce.InfiniteVolume.StationaryCellTrial

namespace SquareIce.ComponentBandBridge.ComponentNormalized

open SquareIce.Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance changingNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance changingNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance changingEdgeMeasurableSpace (U : Rect) :
    MeasurableSpace (Rect.EdgeField U) := borel _
local instance changingEdgeBorelSpace (U : Rect) : BorelSpace (Rect.EdgeField U) := ⟨rfl⟩
local instance changingPairMeasurableSpace (U : Rect) :
    MeasurableSpace (PairSpace (Rect.EdgeField U)) := borel _
local instance changingPairBorelSpace (U : Rect) :
    BorelSpace (PairSpace (Rect.EdgeField U)) := ⟨rfl⟩

/-- Joint environment/offset measurability of the Wave 69 bounded changing-cell data. -/
theorem measurable_boundedCovariantCellFaceData_joint
    (G : BoundedCovariantFaceField) (U : Rect) (x : Lattice) :
    Measurable (fun a : Environment × GridOffset U =>
      boundedCovariantCellFaceData G U a x) := by
  classical
  apply measurable_pi_lambda
  intro f
  have heq : (fun a : Environment × GridOffset U =>
      boundedCovariantCellFaceData G U a x f) =
      (fun a => ∑ θ : GridOffset U, if a.2 = θ then
        boundedCovariantCellFaceData G U (a.1, θ) x f else 0) := by
    funext a
    simp
  rw [heq]
  apply Finset.measurable_sum
  intro θ _
  have hs : MeasurableSet {a : Environment × GridOffset U | a.2 = θ} := by
    change MeasurableSet ((Prod.snd : Environment × GridOffset U → GridOffset U) ⁻¹' {θ})
    exact (measurableSet_singleton θ).preimage measurable_snd
  exact Measurable.ite hs
    ((measurable_pi_apply f).comp
      ((measurable_boundedCovariantCellFaceData_fixedOffset G U θ x).comp measurable_fst))
    measurable_const

/-- The actual local primal minimizer is jointly measurable, via its finite-dimensional normal equation. -/
theorem measurable_boundedCovariantLocalPrimalMinimizer_joint
    (G : BoundedCovariantFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Measurable (fun a : Environment × GridOffset U =>
      localPrimalMinimizer U ν hν (boundedCovariantCellFaceData G U a 0) P) := by
  exact (continuous_localPrimalMinimizer_streamOperator U ν hν P).measurable.comp
    (measurable_boundedCovariantCellFaceData_joint G U 0)

/-- Joint measurability of the literal fourth energy of the changing-cell minimizing field. -/
theorem measurable_fourthEnergy_boundedCovariantCellData_at_one
    (G : BoundedCovariantFaceField) (U : Rect) (P : Datum2) :
    Measurable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U 1 one_pos
        (boundedCovariantCellFaceData G U a 0) P)) := by
  exact (continuous_fourthEnergy_localGradient_at_one U P).measurable.comp
    (measurable_boundedCovariantCellFaceData_joint G U 0)

end
end SquareIce.ComponentBandBridge.ComponentNormalized

namespace SquareIce.ComponentBandBridge.ComponentNormalized

open SquareIce.Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection.GridTranspose

noncomputable section

local instance changingNeZeroM₂ (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance changingNeZeroN₂ (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance changingOffsetProbability₂ (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance changingJointProbability₂ (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure (jointLaw D U) := by
  unfold jointLaw
  infer_instance

/-- The pointwise estimate makes the changing-cell fourth energy integrable under the independent joint law. -/
theorem integrable_fourthEnergy_boundedCovariantCellData_at_one
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (i : Axis) (s : ℝ) (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s) :
    Integrable (fun a : Environment × GridOffset U =>
      Rect.fourthEnergy U (localGradient U 1 one_pos
        (boundedCovariantCellFaceData G U a 0)
        (FullPlaneWalk.coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))))
      (jointLaw D U) := by
  apply Integrable.of_bound
    (measurable_fourthEnergy_boundedCovariantCellData_at_one G U _).aestronglyMeasurable
    (50 * Rect.area U * s ^ 4)
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (Rect.fourthEnergy_nonneg _ _)]
  exact fourthEnergy_boundedCovariantCellData_at_one_le_fifty_sq G U a i s hs hsC

/-- Integrated changing-cell fourth-moment/area bound at any admissible fixed amplitude. -/
theorem integral_fourthEnergy_boundedCovariantCellData_at_one_le
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (i : Axis) (s : ℝ) (hs : 1 ≤ s) (hsC : 2 * G.bound ≤ s) :
    (∫ a : Environment × GridOffset U,
      Rect.fourthEnergy U (localGradient U 1 one_pos
        (boundedCovariantCellFaceData G U a 0)
        (FullPlaneWalk.coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))))
      ∂jointLaw D U) ≤ 50 * Rect.area U * s ^ 4 := by
  calc
    _ ≤ ∫ _ : Environment × GridOffset U, 50 * Rect.area U * s ^ 4 ∂jointLaw D U := by
      apply integral_mono
        (integrable_fourthEnergy_boundedCovariantCellData_at_one D G U i s hs hsC)
        (integrable_const _)
      intro a
      exact fourthEnergy_boundedCovariantCellData_at_one_le_fifty_sq G U a i s hs hsC
    _ = _ := by
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- Integrated bound sourced from the actual normalized dyadic band at its canonical amplitude. -/
theorem integral_fourthEnergy_dyadicNormalizedCellData_canonicalAmplitude
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ)
    (U : Rect) (i : Axis) :
    (∫ a : Environment × GridOffset U,
      Rect.fourthEnergy U (localGradient U 1 one_pos
        (boundedCovariantCellFaceData (dyadicNormalizedFaceField D hfinite n) U a 0)
        (FullPlaneWalk.coordinateDatum i
          (dyadicCellAmplitude D hfinite n • EuclideanSpace.single i (1 : ℝ))))
      ∂jointLaw D U) ≤
        50 * Rect.area U * (dyadicCellAmplitude D hfinite n) ^ 4 := by
  exact integral_fourthEnergy_boundedCovariantCellData_at_one_le
    D (dyadicNormalizedFaceField D hfinite n) U i (dyadicCellAmplitude D hfinite n)
    (one_le_dyadicCellAmplitude D hfinite n)
    (two_mul_bound_le_dyadicCellAmplitude D hfinite n)

/-- Square-cell integrated bound with the literal area N² and the actual band amplitude. -/
theorem integral_fourthEnergy_dyadicNormalizedSquareCell_canonicalAmplitude
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n N : ℕ) (hN : 0 < N) (i : Axis) :
    (∫ a : Environment × GridOffset (squareRect N hN),
      Rect.fourthEnergy (squareRect N hN) (localGradient (squareRect N hN) 1 one_pos
        (boundedCovariantCellFaceData (dyadicNormalizedFaceField D hfinite n)
          (squareRect N hN) a 0)
        (FullPlaneWalk.coordinateDatum i
          (dyadicCellAmplitude D hfinite n • EuclideanSpace.single i (1 : ℝ))))
      ∂jointLaw D (squareRect N hN)) ≤
        50 * (N : ℝ) ^ 2 * (dyadicCellAmplitude D hfinite n) ^ 4 := by
  rw [← FullPlaneWalk.area_squareRect N hN]
  exact integral_fourthEnergy_dyadicNormalizedCellData_canonicalAmplitude
    D hfinite n (squareRect N hN) i

end
