/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.NormalizedDyadicCellEnvelopes

/-!
# Rectangle Fubini for actual bounded-cell laws

Joint continuity of the finite-cell normal equations and the compact-local
envelopes from `NormalizedDyadicCellEnvelopes` imply product integrability on
every rectangle side in the right half-plane.  The sampled law is the literal
bounded-covariant pushforward law, with its normalized dyadic specialization.

The native slit estimate, scale-smallness, physical response and QIP remain
outside this module.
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

namespace SquareIce.Analysis.NormalizedExpectedCellContinuation

open MeasureTheory

/-- A compact parameter interval and a compact-local envelope give product
integrability for a jointly continuous parameterized side.  The parameter map
is continuous, and its closed-interval image stays in the domain. -/
private lemma integrable_side_of_continuousOn_compactL1Dominated
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : ℂ → Ω → ℂ} {s : Set ℂ}
    (hcont : ContinuousOn (uncurry F) (s ×ˢ Set.univ))
    (hdom : CompactL1Dominated F μ s) {a b : ℝ} {γ : ℝ → ℂ}
    (hγ : Continuous γ) (hγsub : γ '' Set.uIcc a b ⊆ s) :
    Integrable (uncurry (fun x ω => F (γ x) ω))
      ((volume.restrict (Set.uIoc a b)).prod μ) := by
  let _ : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    isFiniteMeasure_restrict.2 (by simp)
  let K : Set ℂ := γ '' Set.uIcc a b
  have hK : IsCompact K := IsCompact.image isCompact_uIcc hγ
  obtain ⟨B, hBint, hB⟩ := hdom K hK hγsub
  have hpair : ContinuousOn (fun p : ℝ × Ω => (γ p.1, p.2))
      (Set.uIoc a b ×ˢ Set.univ) :=
    (hγ.comp continuous_fst).continuousOn.prodMk continuous_snd.continuousOn
  have hcont' : ContinuousOn (uncurry (fun x ω => F (γ x) ω))
      (Set.uIoc a b ×ˢ Set.univ) := by
    apply hcont.comp hpair
    intro p hp
    refine ⟨hγsub ?_, Set.mem_univ _⟩
    exact ⟨p.1, Set.uIoc_subset_uIcc hp.1, rfl⟩
  have hmeas : AEStronglyMeasurable (uncurry (fun x ω => F (γ x) ω))
      ((volume.restrict (Set.uIoc a b)).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hcont'.aestronglyMeasurable (measurableSet_uIoc.prod MeasurableSet.univ)
  apply (MeasureTheory.integrable_prod_iff hmeas).2
  have hbound (x : ℝ) (hx : x ∈ Set.uIoc a b) :
      ∀ᵐ ω ∂μ, ‖F (γ x) ω‖ ≤ B ω := by
    apply hB
    exact ⟨x, Set.uIoc_subset_uIcc hx, rfl⟩
  constructor
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
      hmeas.prodMk_left] with x hx hfx
    exact hBint.mono' hfx (hbound x hx)
  · apply Integrable.of_bound hmeas.norm.integral_prod_right' (∫ ω, B ω ∂μ)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
      hmeas.prodMk_left] with x hx hfx
    have hint : Integrable (fun ω => F (γ x) ω) μ :=
      hBint.mono' hfx (hbound x hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact integral_mono_ae hint.norm hBint (hbound x hx)

/-- Joint continuity on `s × univ` and compact-local `L¹` envelopes discharge
all four rectangle-side Fubini premises for a probability law. -/
theorem rectangleFubiniIntegrable_of_continuousOn_compactL1Dominated
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : ℂ → Ω → ℂ} {s : Set ℂ}
    (hcont : ContinuousOn (uncurry F) (s ×ˢ Set.univ))
    (hdom : CompactL1Dominated F μ s) (z w : ℂ)
    (hzw : Rectangle z w ⊆ s) : RectangleFubiniIntegrable F μ z w := by
  have hhorizontal (c : ℝ) (hc : c ∈ Set.uIcc z.im w.im) :
      (fun x : ℝ => x + c * I) '' Set.uIcc z.re w.re ⊆ s := by
    apply Set.Subset.trans _ hzw
    intro q hq
    obtain ⟨x, hx, rfl⟩ := hq
    rw [Complex.Rectangle, mem_reProdIm]
    simpa using And.intro hx hc
  have hvertical (c : ℝ) (hc : c ∈ Set.uIcc z.re w.re) :
      (fun y : ℝ => c + y * I) '' Set.uIcc z.im w.im ⊆ s := by
    apply Set.Subset.trans _ hzw
    intro q hq
    obtain ⟨y, hy, rfl⟩ := hq
    rw [Complex.Rectangle, mem_reProdIm]
    simpa using And.intro hc hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact integrable_side_of_continuousOn_compactL1Dominated μ hcont hdom
      (by fun_prop) (hhorizontal z.im (by simp))
  · exact integrable_side_of_continuousOn_compactL1Dominated μ hcont hdom
      (by fun_prop) (hhorizontal w.im (by simp))
  · exact integrable_side_of_continuousOn_compactL1Dominated μ hcont hdom
      (by fun_prop) (hvertical w.re (by simp))
  · exact integrable_side_of_continuousOn_compactL1Dominated μ hcont hdom
      (by fun_prop) (hvertical z.re (by simp))

end SquareIce.Analysis.NormalizedExpectedCellContinuation

namespace SquareIce.ComponentBandBridge.ComponentNormalized

open SquareIce.Analysis.NormalizedDyadicCellEnvelopes
open SquareIce.Analysis.NormalizedGridRateOneCellBound
open SquareIce.Analysis.GridRealCellIdentification
open ComponentTranslation InfiniteVolume InfiniteVolume.PhaseAugmented

noncomputable section

private abbrev gridIndex :=
  Fin (Module.finrank ℝ (PairSpace (EuclideanSpace ℝ (Fin 2))))

/-- Every rectangle in the right half-plane has four product-integrable sides
for the actual bounded-covariant sampled-cell law. -/
theorem rectangleFubiniIntegrable_gridCoarseContinuation_boundedCovariantCellLaw
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (x : Lattice) (i j : gridIndex) (z₁ z₂ : ℂ)
    (hzw : Rectangle z₁ z₂ ⊆ rightHalfPlane) :
    RectangleFubiniIntegrable (fun z h => gridCoarseContinuation U h z i j)
      (boundedCovariantCellLaw D G U x) z₁ z₂ := by
  let _ : IsProbabilityMeasure (boundedCovariantCellLaw D G U x) :=
    isProbabilityMeasure_boundedCovariantCellLaw D G U x
  exact rectangleFubiniIntegrable_of_continuousOn_compactL1Dominated
    (boundedCovariantCellLaw D G U x)
    (F := fun z h => gridCoarseContinuation U h z i j)
    (by simpa only [Function.uncurry_def] using
      continuousOn_gridCoarseContinuation_entry U i j)
    (compactL1Dominated_gridCoarseContinuation_boundedCovariantCellLaw D G U x i j)
    z₁ z₂ hzw

/-- The expected normalized coarse matrix of the actual bounded-covariant cell
law is holomorphic on the right half-plane; no rectangle-Fubini premise remains. -/
theorem normalizedExpectedGridCoarseMatrix_differentiableOn_boundedCovariantCellLaw
    (D : StationaryModel) (G : BoundedCovariantFaceField) (U : Rect)
    (x : Lattice) (w : gridIndex → ℝ) :
    DifferentiableOn ℂ
      (normalizedExpectedGridCoarseMatrix U (boundedCovariantCellLaw D G U x) w)
      rightHalfPlane := by
  let _ : IsProbabilityMeasure (boundedCovariantCellLaw D G U x) :=
    isProbabilityMeasure_boundedCovariantCellLaw D G U x
  exact normalizedExpectedGridCoarseMatrix_differentiableOn U
    (boundedCovariantCellLaw D G U x) w
    (fun i j z hz =>
      aestronglyMeasurable_gridCoarseContinuation_boundedCovariantCellLaw
        D G U x i j hz)
    (fun i j => compactL1Dominated_gridCoarseContinuation_boundedCovariantCellLaw
      D G U x i j)
    (fun i j z₁ z₂ hzw =>
      rectangleFubiniIntegrable_gridCoarseContinuation_boundedCovariantCellLaw
        D G U x i j z₁ z₂ hzw)

/-- Literal normalized-dyadic sampled-cell rectangle Fubini, retaining the
almost-sure component-finiteness premise of the band construction. -/
theorem rectangleFubiniIntegrable_gridCoarseContinuation_dyadicNormalizedCellLaw
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) (U : Rect)
    (i j : gridIndex) (z₁ z₂ : ℂ)
    (hzw : Rectangle z₁ z₂ ⊆ rightHalfPlane) :
    RectangleFubiniIntegrable (fun z h => gridCoarseContinuation U h z i j)
      (dyadicNormalizedCellLaw D hfinite n U) z₁ z₂ := by
  exact rectangleFubiniIntegrable_gridCoarseContinuation_boundedCovariantCellLaw
    D (dyadicNormalizedFaceField D hfinite n) U 0 i j z₁ z₂ hzw

/-- Holomorphicity of the normalized expected matrix for the literal dyadic
sampled-cell law.  This supplies no slit-error or scale-uniform estimate. -/
theorem normalizedExpectedGridCoarseMatrix_differentiableOn_dyadicNormalizedCellLaw
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) (U : Rect)
    (w : gridIndex → ℝ) :
    DifferentiableOn ℂ
      (normalizedExpectedGridCoarseMatrix U (dyadicNormalizedCellLaw D hfinite n U) w)
      rightHalfPlane := by
  exact normalizedExpectedGridCoarseMatrix_differentiableOn_boundedCovariantCellLaw
    D (dyadicNormalizedFaceField D hfinite n) U 0 w

end
end SquareIce.ComponentBandBridge.ComponentNormalized
