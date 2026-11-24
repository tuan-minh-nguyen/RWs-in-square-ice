/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.NormalizedDyadicChangingCellIntegration
import SquareIce.Analysis.NormalizedGridRateOneCellBound

/-!
# Actual bounded-cell laws and compact local envelopes

This module pushes forward the independent environment/grid-offset law to the
finite stream-field space of an actual bounded covariant cell.  Joint
continuity of the literal finite-cell normal equations supplies entrywise
measurability and compact-local constant `L¹` envelopes for that law.  The
construction specializes to the literal normalized dyadic bands.

The remaining native slit estimate is not proved.  No Fubini, scale-uniform
bound, vanishing slit error, physical response, `qrate`, QIP, or moment claim
is made.
-/

set_option maxHeartbeats 800000

open Set Function Matrix Complex Filter
open scoped Topology BigOperators ComplexOrder InnerProductSpace
open MeasureTheory ProbabilityTheory
open SquareIce Components CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.Analysis.ComplexCellContinuation
open SquareIce.Analysis.GridComplexCellContinuation
open SquareIce.Analysis.NormalizedExpectedCellContinuation

noncomputable section

namespace SquareIce.Analysis.NormalizedDyadicCellEnvelopes

private lemma ContinuousAt.matrix_mul' {X m n p R : Type*}
    [TopologicalSpace X] [TopologicalSpace R] [Fintype n]
    [Mul R] [AddCommMonoid R] [ContinuousAdd R] [ContinuousMul R]
    {A : X → Matrix m n R} {B : X → Matrix n p R} {x : X}
    (hA : ContinuousAt A x) (hB : ContinuousAt B x) :
    ContinuousAt (fun x => A x * B x) x :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hA.prodMk hB)

/-- Joint continuity of the explicit normal-equation/coarse-matrix formula.
Only the positive real-part hypothesis at the base point is needed. -/
private lemma continuousAt_coarseMatrix
    {r₁ r₂ n k d : Type*} [Fintype r₁] [Fintype r₂] [Fintype n]
    [Fintype k] [Fintype d] [DecidableEq k] [DecidableEq d]
    (B : Matrix n k ℝ) (D : Matrix n d ℝ) (C₁ : Matrix r₁ n ℂ)
    (C₂ : Matrix r₂ n ℂ) (hB : Function.Injective (ofRealMatrix B).mulVec)
    (hKill : ∀ v : n → ℂ, C₁ *ᵥ v = 0 → C₂ *ᵥ v = 0 → v = 0)
    {z : ℂ} (hz : z ∈ rightHalfPlane) :
    ContinuousAt (fun p : ℂ × Matrix r₂ n ℂ =>
      coarseMatrix B D C₁ p.2 p.1) (z, C₂) := by
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    simp [rightHalfPlane] at hz
  have hE : ContinuousAt (fun p : ℂ × Matrix r₂ n ℂ =>
      energyMatrix C₁ p.2 p.1) (z, C₂) := by
    unfold energyMatrix
    fun_prop
  have hV : ContinuousAt (fun p : ℂ × Matrix r₂ n ℂ =>
      variationMatrix B C₁ p.2 p.1) (z, C₂) := by
    unfold variationMatrix
    exact ContinuousAt.matrix_mul'
      (ContinuousAt.matrix_mul' continuousAt_const hE) continuousAt_const
  have hunit : IsUnit (variationMatrix B C₁ C₂ z) :=
    variationMatrix_isUnit B C₁ C₂ hB hKill hz
  have hdet : (variationMatrix B C₁ C₂ z).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hinv : ContinuousAt (fun p : ℂ × Matrix r₂ n ℂ =>
      (variationMatrix B C₁ p.2 p.1)⁻¹) (z, C₂) :=
    (continuousAt_matrix_inv _ (by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)).comp hV
  have hR : ContinuousAt (fun p : ℂ × Matrix r₂ n ℂ =>
      responseMatrix B D C₁ p.2 p.1) (z, C₂) := by
    unfold responseMatrix
    exact continuousAt_const.sub
      (ContinuousAt.matrix_mul'
        (ContinuousAt.matrix_mul' continuousAt_const hinv)
        (ContinuousAt.matrix_mul'
          (ContinuousAt.matrix_mul' continuousAt_const hE) continuousAt_const))
  unfold ComplexCellContinuation.coarseMatrix
  exact ContinuousAt.matrix_mul'
    (ContinuousAt.matrix_mul'
      (continuous_id.matrix_transpose.continuousAt.comp hR) hE) hR

end SquareIce.Analysis.NormalizedDyadicCellEnvelopes

namespace SquareIce.Analysis.NormalizedDyadicCellEnvelopes

private abbrev cellDatumIndex :=
  Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))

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

private lemma continuous_ofReal_cellResidualMatrix_streamOperator (U : Rect) :
    Continuous (fun g : Rect.Face U → ℝ =>
      ofRealMatrix (cellResidualMatrix (Rect.streamOperator U g))) := by
  exact (continuous_cellResidualMatrix_streamOperator U).matrix_map
    Complex.continuous_ofReal

/-- Joint continuity of the literal cell continuation on the right half-plane. -/
private lemma continuousOn_gridCoarseContinuation (R : Rect) :
    ContinuousOn (fun p : ℂ × (R.Face → ℝ) =>
      gridCoarseContinuation R p.2 p.1) (rightHalfPlane ×ˢ Set.univ) := by
  intro p hp
  rcases p with ⟨z, h⟩
  have hz : z ∈ rightHalfPlane := hp.1
  have hparam : ContinuousAt (fun p : ℂ × (R.Face → ℝ) =>
      (p.1, ofRealMatrix (cellResidualMatrix
        (Rect.streamOperator R p.2)))) (z, h) :=
    continuousAt_fst.prodMk
      ((continuous_ofReal_cellResidualMatrix_streamOperator R).continuousAt.comp
        continuousAt_snd)
  unfold gridCoarseContinuation continuedCellCoarseMatrix
  exact (ContinuousAt.comp
    (f := fun p : ℂ × (R.Face → ℝ) =>
      (p.1, ofRealMatrix (cellResidualMatrix (Rect.streamOperator R p.2))))
    (x := (z, h))
    (continuousAt_coarseMatrix
      (cellVariationMatrix (Rect.potZero R) (Rect.solZero R))
      (cellDatumMatrix (FiniteCell.Grid.datumConstant R))
      (ofRealMatrix (cellPotentialMatrix (E := Rect.EdgeField R)))
      (ofRealMatrix (cellResidualMatrix (Rect.streamOperator R h)))
      (cellVariationMatrix_complex_injective _ _)
      (cell_commonKernel _) hz) hparam).continuousWithinAt

private lemma continuousOn_gridCoarseContinuation_entry (R : Rect)
    (i j : cellDatumIndex) :
    ContinuousOn (fun p : ℂ × (R.Face → ℝ) =>
      gridCoarseContinuation R p.2 p.1 i j) (rightHalfPlane ×ˢ Set.univ) := by
  exact (continuous_apply_apply i j).continuousOn.comp
    (continuousOn_gridCoarseContinuation R) (fun _ _ => Set.mem_univ _)

private lemma exists_bound_gridCoarseContinuation_on_compact_prod (R : Rect)
    (i j : cellDatumIndex) {K : Set ℂ}
    {S : Set (R.Face → ℝ)} (hK : IsCompact K) (hsub : K ⊆ rightHalfPlane)
    (hS : IsCompact S) :
    ∃ M : ℝ, ∀ z ∈ K, ∀ h ∈ S, ‖gridCoarseContinuation R h z i j‖ ≤ M := by
  have hcont : ContinuousOn (fun p : ℂ × (R.Face → ℝ) =>
      ‖gridCoarseContinuation R p.2 p.1 i j‖) (K ×ˢ S) :=
    (continuousOn_gridCoarseContinuation_entry R i j).norm.mono
      (Set.prod_mono hsub (Set.subset_univ _))
  obtain ⟨M, hM⟩ := (hK.prod hS).bddAbove_image hcont
  refine ⟨M, fun z hz h hh => hM ?_⟩
  exact ⟨(z, h), ⟨hz, hh⟩, rfl⟩

end SquareIce.Analysis.NormalizedDyadicCellEnvelopes

namespace SquareIce.ComponentBandBridge.ComponentNormalized

open SquareIce.Analysis.NormalizedDyadicCellEnvelopes
open SquareIce.Analysis.NormalizedGridRateOneCellBound
open SquareIce.Analysis.GridRealCellIdentification
open ComponentTranslation InfiniteVolume InfiniteVolume.PhaseAugmented

noncomputable section

private abbrev gridIndex :=
  Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))

local instance cellEnvelopeOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

local instance cellEnvelopeJointProbability (D : StationaryModel) (U : Rect) :
    IsProbabilityMeasure (jointLaw D U) := by
  unfold jointLaw
  infer_instance

/-- The law of the finite cell data sampled from the actual independent
stationary-environment/uniform-offset law, at cell anchor `x`. -/
noncomputable def boundedCovariantCellLaw (D : StationaryModel)
    (G : BoundedCovariantFaceField) (U : Rect) (x : Lattice) :
    Measure (U.Face → ℝ) :=
  (jointLaw D U).map (fun a => boundedCovariantCellFaceData G U a x)

/-- This sampled cell law is a genuine probability law; unlike an arbitrary
face-field measure, its randomness is exactly the existing joint model. -/
theorem isProbabilityMeasure_boundedCovariantCellLaw (D : StationaryModel)
    (G : BoundedCovariantFaceField) (U : Rect) (x : Lattice) :
    IsProbabilityMeasure (boundedCovariantCellLaw D G U x) := by
  exact Measure.isProbabilityMeasure_map
    (measurable_boundedCovariantCellFaceData_joint G U x).aemeasurable

private def coordinateBox (G : BoundedCovariantFaceField) (U : Rect) :
    Set (U.Face → ℝ) :=
  Set.univ.pi (fun _ : U.Face => Set.Icc (-G.bound) G.bound)

private lemma isCompact_coordinateBox (G : BoundedCovariantFaceField) (U : Rect) :
    IsCompact (coordinateBox G U) := by
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

private lemma boundedCovariantCellFaceData_mem_coordinateBox
    (G : BoundedCovariantFaceField) (U : Rect)
    (a : Environment × GridOffset U) (x : Lattice) :
    boundedCovariantCellFaceData G U a x ∈ coordinateBox G U := by
  simp only [coordinateBox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro f
  exact abs_le.mp (abs_boundedCovariantCellFaceData_le G U a x f)

private lemma ae_mem_coordinateBox (D : StationaryModel)
    (G : BoundedCovariantFaceField) (U : Rect) (x : Lattice) :
    ∀ᵐ h ∂boundedCovariantCellLaw D G U x, h ∈ coordinateBox G U := by
  unfold boundedCovariantCellLaw
  apply (MeasureTheory.ae_map_iff
    (measurable_boundedCovariantCellFaceData_joint G U x).aemeasurable
    (isCompact_coordinateBox G U).isClosed.measurableSet).2
  exact Filter.Eventually.of_forall
    (fun a => boundedCovariantCellFaceData_mem_coordinateBox G U a x)

private lemma continuous_gridCoarseContinuation_fixed (R : Rect) {z : ℂ}
    (hz : z ∈ rightHalfPlane) :
    Continuous (fun h : R.Face → ℝ => gridCoarseContinuation R h z) := by
  rw [← continuousOn_univ]
  have hcomp : ContinuousOn
      ((fun p : ℂ × (R.Face → ℝ) => gridCoarseContinuation R p.2 p.1) ∘
        (fun h : R.Face → ℝ => (z, h))) Set.univ :=
    (continuousOn_gridCoarseContinuation R).comp
      (f := fun h : R.Face → ℝ => (z, h)) (s := Set.univ)
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨hz, Set.mem_univ _⟩)
  simpa only [Function.comp_def] using hcomp

/-- Every complex right-half-plane entry is measurable for the actual sampled
cell law, by continuity in the finite stream data rather than by hypothesis. -/
theorem aestronglyMeasurable_gridCoarseContinuation_boundedCovariantCellLaw
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (x : Lattice) (i j : gridIndex) {z : ℂ} (hz : z ∈ rightHalfPlane) :
    AEStronglyMeasurable (fun h => gridCoarseContinuation U h z i j)
      (boundedCovariantCellLaw D G U x) := by
  exact ((continuous_gridCoarseContinuation_fixed U hz).matrix_elem i j).aestronglyMeasurable

/-- Compact-local constant `L¹` envelopes for the literal continued cell entry
under the actual sampled law.  The box bound is uniform in every environment
and offset, and compactness in `z` handles the normal-matrix inverse. -/
theorem compactL1Dominated_gridCoarseContinuation_boundedCovariantCellLaw
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (x : Lattice) (i j : gridIndex) :
    CompactL1Dominated (fun z h => gridCoarseContinuation U h z i j)
      (boundedCovariantCellLaw D G U x) rightHalfPlane := by
  let _ : IsProbabilityMeasure (boundedCovariantCellLaw D G U x) :=
    isProbabilityMeasure_boundedCovariantCellLaw D G U x
  intro K hK hsub
  obtain ⟨M, hM⟩ := exists_bound_gridCoarseContinuation_on_compact_prod
    U i j hK hsub (isCompact_coordinateBox G U)
  refine ⟨fun _ => M, integrable_const _, ?_⟩
  intro z hz
  filter_upwards [ae_mem_coordinateBox D G U x] with h hh
  exact hM z hz h hh

end
end SquareIce.ComponentBandBridge.ComponentNormalized

namespace SquareIce.ComponentBandBridge.ComponentNormalized

open SquareIce.Analysis.NormalizedDyadicCellEnvelopes
open SquareIce.Analysis.NormalizedGridRateOneCellBound
open SquareIce.Analysis.GridRealCellIdentification
open ComponentTranslation InfiniteVolume InfiniteVolume.PhaseAugmented

noncomputable section

private abbrev gridIndex₂ :=
  Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))

/-- The centered normalized expected entry has a compact-local envelope for
this actual model law, with the former `hdom` premise now proved. -/
theorem normalizedExpectedGridCoarseMatrix_sub_one_boundedOn_compact_boundedCovariantCellLaw
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (x : Lattice) (w : gridIndex₂ → ℝ) {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ rightHalfPlane) (i j : gridIndex₂) :
    ∃ M : ℝ, ∀ z ∈ K,
      ‖(normalizedExpectedGridCoarseMatrix U (boundedCovariantCellLaw D G U x)
        w z - (1 : Matrix gridIndex₂ gridIndex₂ ℂ)) i j‖ ≤ M := by
  let _ : IsProbabilityMeasure (boundedCovariantCellLaw D G U x) :=
    isProbabilityMeasure_boundedCovariantCellLaw D G U x
  exact normalizedExpectedGridCoarseMatrix_sub_one_boundedOn_compact
    U (boundedCovariantCellLaw D G U x) w hK hsub
    (fun i j => compactL1Dominated_gridCoarseContinuation_boundedCovariantCellLaw
      D G U x i j) i j

/-- Integration of a native-cell slit estimate evaluated on the actual sampled
cell data.  The premise quantifies over environment/offset pairs, not over an
arbitrary face-field measure or unrelated test law. -/
theorem normalizedExpectedGridCoarseMatrix_norm_sub_one_le_of_pointwise_boundedCovariantNativeCoarse
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (x : Lattice) (w : gridIndex₂ → ℝ) (i j : gridIndex₂) {y ε : ℝ}
    (hy : 0 < y)
    (hpoint : ∀ a : Environment × GridOffset U,
      |w i * FiniteCell.coarseMatrix
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) y hy
        (Rect.streamOperator U (boundedCovariantCellFaceData G U a x))
        (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U) i j * w j -
        (1 : Matrix gridIndex₂ gridIndex₂ ℝ) i j| ≤ ε) :
    ‖(normalizedExpectedGridCoarseMatrix U (boundedCovariantCellLaw D G U x)
      w (y : ℂ) - (1 : Matrix gridIndex₂ gridIndex₂ ℂ)) i j‖ ≤ ε := by
  classical
  let _ : IsProbabilityMeasure (jointLaw D U) := cellEnvelopeJointProbability D U
  let f : (U.Face → ℝ) → ℂ := fun h =>
    (w i : ℂ) * gridCoarseContinuation U h (y : ℂ) i j * (w j : ℂ)
  let δ : ℂ := (1 : Matrix gridIndex₂ gridIndex₂ ℂ) i j
  have hdata : Measurable (fun a : Environment × GridOffset U =>
      boundedCovariantCellFaceData G U a x) :=
    measurable_boundedCovariantCellFaceData_joint G U x
  have hyH : (y : ℂ) ∈ rightHalfPlane := by
    simpa only [rightHalfPlane, Set.mem_ofPred_eq, Complex.ofReal_re] using hy
  have hfcont : Continuous f := by
    exact (continuous_const.mul
      ((continuous_gridCoarseContinuation_fixed U hyH).matrix_elem i j)).mul
        continuous_const
  have hfmeas : AEStronglyMeasurable f (boundedCovariantCellLaw D G U x) :=
    hfcont.aestronglyMeasurable
  have hpointC (a : Environment × GridOffset U) :
      ‖f (boundedCovariantCellFaceData G U a x) - δ‖ ≤ ε := by
    have heq : f (boundedCovariantCellFaceData G U a x) - δ =
        ((w i * FiniteCell.coarseMatrix
          (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) y hy
          (Rect.streamOperator U (boundedCovariantCellFaceData G U a x))
          (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U) i j * w j -
          (1 : Matrix gridIndex₂ gridIndex₂ ℝ) i j : ℝ) : ℂ) := by
      dsimp only [f, δ]
      rw [gridCoarseContinuation_ofReal_eq_coarseMatrix y hy U]
      simp only [ofRealMatrix, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> norm_cast
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    exact hpoint a
  have hδ : ‖δ‖ ≤ 1 := by
    dsimp only [δ]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hfInt : Integrable (fun a : Environment × GridOffset U =>
      f (boundedCovariantCellFaceData G U a x)) (jointLaw D U) := by
    apply Integrable.of_bound
      (hfcont.measurable.comp hdata).aestronglyMeasurable (ε + 1)
    filter_upwards [] with a
    calc
      ‖f (boundedCovariantCellFaceData G U a x)‖ ≤
          ‖f (boundedCovariantCellFaceData G U a x) - δ‖ + ‖δ‖ := by
        simpa only [sub_add_cancel] using norm_add_le
          (f (boundedCovariantCellFaceData G U a x) - δ) δ
      _ ≤ ε + 1 := add_le_add (hpointC a) hδ
  let _ : IsProbabilityMeasure (boundedCovariantCellLaw D G U x) :=
    isProbabilityMeasure_boundedCovariantCellLaw D G U x
  change ‖(∫ h, f h ∂boundedCovariantCellLaw D G U x) - δ‖ ≤ ε
  unfold boundedCovariantCellLaw
  rw [MeasureTheory.integral_map hdata.aemeasurable hfmeas]
  calc
    ‖(∫ a : Environment × GridOffset U,
      f (boundedCovariantCellFaceData G U a x) ∂jointLaw D U) - δ‖ =
        ‖∫ a : Environment × GridOffset U,
          (f (boundedCovariantCellFaceData G U a x) - δ) ∂jointLaw D U‖ := by
      rw [MeasureTheory.integral_sub hfInt (integrable_const δ)]
      simp
    _ ≤ ε * (jointLaw D U).real Set.univ :=
      MeasureTheory.norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall hpointC)
    _ = ε := by simp

end
end SquareIce.ComponentBandBridge.ComponentNormalized

namespace SquareIce.ComponentBandBridge.ComponentNormalized

open SquareIce.Analysis.NormalizedGridRateOneCellBound
open SquareIce.Analysis.GridRealCellIdentification
open ComponentTranslation InfiniteVolume InfiniteVolume.PhaseAugmented

noncomputable section

private abbrev gridIndex₃ :=
  Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))

/-- The actual one-copy normalized dyadic band law on the cell anchored at
zero.  The almost-sure component-finiteness hypothesis remains explicit. -/
noncomputable def dyadicNormalizedCellLaw (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) (U : Rect) :
    Measure (U.Face → ℝ) :=
  boundedCovariantCellLaw D (dyadicNormalizedFaceField D hfinite n) U 0

/-- Probability normalization of the literal dyadic sampled-cell law. -/
theorem isProbabilityMeasure_dyadicNormalizedCellLaw (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) (U : Rect) :
    IsProbabilityMeasure (dyadicNormalizedCellLaw D hfinite n U) := by
  exact isProbabilityMeasure_boundedCovariantCellLaw
    D (dyadicNormalizedFaceField D hfinite n) U 0

/-- The compact-local envelope theorem instantiated at the literal dyadic law. -/
theorem compactL1Dominated_gridCoarseContinuation_dyadicNormalizedCellLaw
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) (U : Rect)
    (i j : gridIndex₃) :
    CompactL1Dominated (fun z h => gridCoarseContinuation U h z i j)
      (dyadicNormalizedCellLaw D hfinite n U) rightHalfPlane := by
  exact compactL1Dominated_gridCoarseContinuation_boundedCovariantCellLaw
    D (dyadicNormalizedFaceField D hfinite n) U 0 i j

/-- Centered normalized compact bounds for the actual normalized dyadic band. -/
theorem normalizedExpectedGridCoarseMatrix_sub_one_boundedOn_compact_dyadicNormalizedCellLaw
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) (U : Rect)
    (w : gridIndex₃ → ℝ) {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ rightHalfPlane) (i j : gridIndex₃) :
    ∃ M : ℝ, ∀ z ∈ K,
      ‖(normalizedExpectedGridCoarseMatrix U (dyadicNormalizedCellLaw D hfinite n U)
        w z - (1 : Matrix gridIndex₃ gridIndex₃ ℂ)) i j‖ ≤ M := by
  exact normalizedExpectedGridCoarseMatrix_sub_one_boundedOn_compact_boundedCovariantCellLaw
    D (dyadicNormalizedFaceField D hfinite n) U 0 w hK hsub i j

/-- Literal normalized-dyadic sampled-cell native slit integration.  This does
not assert that the displayed native estimate is small or holds at all scales. -/
theorem normalizedExpectedGridCoarseMatrix_norm_sub_one_le_of_pointwise_dyadicNativeCoarse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) (U : Rect)
    (w : gridIndex₃ → ℝ) (i j : gridIndex₃) {y ε : ℝ} (hy : 0 < y)
    (hpoint : ∀ a : Environment × GridOffset U,
      |w i * FiniteCell.coarseMatrix
        (stdOrthonormalBasis ℝ (PairSpace (EuclideanSpace ℝ (Fin 2)))) y hy
        (Rect.streamOperator U
          (boundedCovariantCellFaceData (dyadicNormalizedFaceField D hfinite n) U a 0))
        (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U) i j * w j -
        (1 : Matrix gridIndex₃ gridIndex₃ ℝ) i j| ≤ ε) :
    ‖(normalizedExpectedGridCoarseMatrix U (dyadicNormalizedCellLaw D hfinite n U)
      w (y : ℂ) - (1 : Matrix gridIndex₃ gridIndex₃ ℂ)) i j‖ ≤ ε := by
  exact normalizedExpectedGridCoarseMatrix_norm_sub_one_le_of_pointwise_boundedCovariantNativeCoarse
    D (dyadicNormalizedFaceField D hfinite n) U 0 w i j hy hpoint

end
end SquareIce.ComponentBandBridge.ComponentNormalized
