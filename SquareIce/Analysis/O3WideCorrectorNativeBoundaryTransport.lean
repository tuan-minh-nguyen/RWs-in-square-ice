/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3WideCorrectorMacroMomentsClient
import SquareIce.Analysis.O3WideCorrectorSourceMoments

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

/-!
# Native, non-finite-range boundary transport for wide correctors

The accepted boundary client requires both source and macro fields to be
`FiniteRangeMap`s.  The actual scalar-wide resolvent trial is not finite range.
Here only the native cutoff source is finite range.  Coordinate `L⁴` control of
the macro primal and dual fields proves all of the integrability needed for the
exact expectation identity and for the complete `128/r` defect estimate.  No
finite-range replacement or independence hypothesis is introduced.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.TorusLimit
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.FiniteCell SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundarySupport
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundaryStatistics
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Moments
open SquareIce.Analysis.O3WideCorrectorMacroMoments

noncomputable section

/-- Coordinate a.e. strong measurability gives a.e. strong measurability of a
finite weighted edge field, despite its project-specific inner product. -/
theorem aestronglyMeasurable_edgeField_of_coordinates
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (U : Rect)
    (F : α → EdgeField U)
    (hF : ∀ e, AEStronglyMeasurable (fun a => F a e) μ) :
    AEStronglyMeasurable F μ := by
  let b := stdOrthonormalBasis ℝ (EdgeField U)
  have heq : F = fun a => ∑ i, inner ℝ (b i) (F a) • b i := by
    funext a
    exact (b.sum_repr' (F a)).symm
  rw [heq]
  have hsum : AEStronglyMeasurable
      (∑ i, fun a => inner ℝ (b i) (F a) • b i) μ := by
    apply Finset.aestronglyMeasurable_sum
    intro i _hi
    have hcoeff : AEStronglyMeasurable (fun a => inner ℝ (b i) (F a)) μ := by
      simp only [inner_eq_edgeInner, edgeInner]
      apply AEStronglyMeasurable.const_mul
      have he : AEStronglyMeasurable
          (∑ e : Edge U, fun x => edgeWeight U e * b i e * F x e) μ := by
        apply Finset.aestronglyMeasurable_sum
        intro e _he
        simpa only [mul_assoc] using
          (hF e).const_mul (edgeWeight U e * b i e)
      simpa only [Finset.sum_fn] using he
    exact hcoeff.smul aestronglyMeasurable_const
  simpa only [Finset.sum_fn] using hsum

/-- Evaluation of an a.e.-strongly-measurable weighted edge field. -/
theorem aestronglyMeasurable_edgeField_apply
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {U : Rect}
    {F : α → EdgeField U} (hF : AEStronglyMeasurable F μ) (e : Edge U) :
    AEStronglyMeasurable (fun a => F a e) μ := by
  let ev : EdgeField U →ₗ[ℝ] ℝ :=
    { toFun := fun H => H e
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact ev.continuous_of_finiteDimensional.comp_aestronglyMeasurable hF

/-- A finite-weight sum turns coordinate `L²` into integrability of the exact
weighted norm square. -/
theorem integrable_edgeField_norm_sq_of_memLp_two
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (U : Rect)
    (F : α → EdgeField U) (hF : ∀ e, MemLp (fun a => F a e) 2 μ) :
    Integrable (fun a => ‖F a‖ ^ 2) μ := by
  have hsum : Integrable (fun a => (area U)⁻¹ * ∑ e : Edge U,
      edgeWeight U e * F a e * F a e) μ := by
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro e _he
    have hi := (hF e).integrable_sq.const_mul (edgeWeight U e)
    simpa only [pow_two, mul_assoc] using hi
  simpa only [norm_sq_eq_unnormalizedEnergy, unnormalizedEnergy] using hsum

/-- Coordinate `L⁴` control suffices for weighted norm-square integrability. -/
theorem integrable_edgeField_norm_sq_of_memLp_four
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (U : Rect) (F : α → EdgeField U)
    (hF : ∀ e, MemLp (fun a => F a e) 4 μ) :
    Integrable (fun a => ‖F a‖ ^ 2) μ :=
  integrable_edgeField_norm_sq_of_memLp_two μ U F
    (fun e => (hF e).mono_exponent (by norm_num))

/-- The native stream operator is a.e. strongly measurable from a finite-range
source and coordinatewise-measurable macro coordinates. -/
theorem aestronglyMeasurable_streamOperator_finiteRange_source
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ : Measure α}
    (G : FiniteRangeMap α β) (U : Rect) (g : β → Face U → ℝ)
    (F : α → EdgeField U)
    (hF : ∀ e, AEStronglyMeasurable (fun a => F a e) μ) :
    AEStronglyMeasurable
      (fun a => streamOperator U (g (G.toFun a)) (F a)) μ := by
  let b := stdOrthonormalBasis ℝ (EdgeField U)
  let v : α → EdgeField U := fun a => streamOperator U (g (G.toFun a)) (F a)
  have heq : v = fun a => ∑ i, inner ℝ (b i) (v a) • b i := by
    funext a
    exact (b.sum_repr' (v a)).symm
  have hcoeff (i) : AEStronglyMeasurable (fun a => inner ℝ (b i) (v a)) μ := by
    have hf (f : Face U) :
        AEStronglyMeasurable (fun a => g (G.toFun a) f) μ :=
      ((measurable_pi_apply f).comp (G.measurable_comp g)).aestronglyMeasurable
    simp only [v, streamOperator_inner]
    unfold streamForm faceA faceB
    have hs : AEStronglyMeasurable (∑ x : Face U, fun a =>
        g (G.toFun a) x *
          ((b i (Sum.inl (x.1, x.2.castSucc)) + b i (Sum.inl (x.1, x.2.succ))) / 2 *
              ((F a (Sum.inr (x.1.castSucc, x.2)) +
                F a (Sum.inr (x.1.succ, x.2))) / 2) -
            (b i (Sum.inr (x.1.castSucc, x.2)) + b i (Sum.inr (x.1.succ, x.2))) / 2 *
              ((F a (Sum.inl (x.1, x.2.castSucc)) +
                F a (Sum.inl (x.1, x.2.succ))) / 2))) μ := by
      apply Finset.aestronglyMeasurable_sum
      intro x _hx
      apply (hf x).mul
      apply AEStronglyMeasurable.sub
      · apply AEStronglyMeasurable.mul aestronglyMeasurable_const
        have he := (hF (Sum.inr (x.1.castSucc, x.2))).add
          (hF (Sum.inr (x.1.succ, x.2)))
        simpa only [div_eq_mul_inv, Pi.add_apply, mul_comm] using he.const_mul (2 : ℝ)⁻¹
      · apply AEStronglyMeasurable.mul aestronglyMeasurable_const
        have he := (hF (Sum.inl (x.1, x.2.castSucc))).add
          (hF (Sum.inl (x.1, x.2.succ)))
        simpa only [div_eq_mul_inv, Pi.add_apply, mul_comm] using he.const_mul (2 : ℝ)⁻¹
    simpa only [Finset.sum_fn] using hs.const_mul (-(2 / area U))
  change AEStronglyMeasurable v μ
  rw [heq]
  have hsum : AEStronglyMeasurable
      (∑ i, fun a => inner ℝ (b i) (v a) • b i) μ :=
    Finset.aestronglyMeasurable_sum _
      (fun i _hi => (hcoeff i).smul aestronglyMeasurable_const)
  simpa only [Finset.sum_fn] using hsum

/-- The squared native cell-edge cap is a.e. strongly measurable under
coordinate `L⁴` control. -/
theorem aestronglyMeasurable_cellEdgeMaxSq_of_memLp_four
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (U : Rect) (F : α → EdgeField U)
    (hF : ∀ e, MemLp (fun a => F a e) 4 μ) :
    AEStronglyMeasurable (fun a => cellEdgeMaxSq U (F a)) μ := by
  have hsq := integrable_cellEdgeMaxSq_sq_of_memLp μ U F hF
  have hsqrt := hsq.aemeasurable.sqrt.aestronglyMeasurable
  convert hsqrt using 1
  funext a
  exact (Real.sqrt_sq (cellEdgeMaxSq_nonneg U (F a))).symm

/-- Integrability of the complete boundary defect for a native finite-range
source and a genuinely non-finite-range macro field. -/
theorem integrable_tileStreamBoundaryDefect_of_memLp_four
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (G : FiniteRangeMap α (Face (largeSquare N r hN hr) → ℝ))
    (F : α → EdgeField (largeSquare N r hN hr))
    (hF : ∀ e, MemLp (fun a => F a e) 4 μ) :
    Integrable (fun a => tileStreamBoundaryDefect N r hN hr
      (G.toFun a) (F a)) μ := by
  let U := largeSquare N r hN hr
  let H : α → ℝ := fun a => InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U (G.toFun a)
  let A : α → ℝ := fun a => cellEdgeMaxSq U (F a)
  have hHm : AEStronglyMeasurable H μ :=
    (G.measurable_comp (fun g => InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U g)).aestronglyMeasurable
  have hAm : AEStronglyMeasurable A μ :=
    aestronglyMeasurable_cellEdgeMaxSq_of_memLp_four μ U F hF
  have hHi : Integrable (fun a => H a ^ 2) μ :=
    G.integrable_comp (fun g => InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U g ^ 2)
  have hAi : Integrable (fun a => A a ^ 2) μ :=
    integrable_cellEdgeMaxSq_sq_of_memLp μ U F hF
  have hprod : Integrable (fun a => H a * A a) μ := by
    have hH2 : MemLp H 2 μ := (memLp_two_iff_integrable_sq hHm).2 hHi
    have hA2 : MemLp A 2 μ := (memLp_two_iff_integrable_sq hAm).2 hAi
    exact hH2.integrable_mul hA2
  have hmeas : AEStronglyMeasurable
      (fun a => tileStreamBoundaryDefect N r hN hr (G.toFun a) (F a)) μ := by
    unfold tileStreamBoundaryDefect
    have hsum : AEStronglyMeasurable (∑ q : Fin N × Fin N, fun a =>
        tileMass N r hN hr *
          ‖streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q (G.toFun a))
              (restrictTileEdge N r hN hr q (F a)) -
            restrictTileEdge N r hN hr q
              (streamOperator U (G.toFun a) (F a))‖ ^ 2) μ := by
      apply Finset.aestronglyMeasurable_sum
      intro q _hq
      apply AEStronglyMeasurable.const_mul
      apply AEStronglyMeasurable.pow
      apply AEStronglyMeasurable.norm
      have hFq : ∀ e, AEStronglyMeasurable
          (fun a => restrictTileEdge N r hN hr q (F a) e) μ := by
        intro e
        exact (hF (tileEdge N r hN hr q e)).aestronglyMeasurable
      have hlocal := aestronglyMeasurable_streamOperator_finiteRange_source
        (G := G) (μ := μ) (U := smallSquare r hr)
        (g := fun g => restrictTileFace N r hN hr q g)
        (fun a => restrictTileEdge N r hN hr q (F a)) hFq
      have hglobal := aestronglyMeasurable_streamOperator_finiteRange_source
        (G := G) (μ := μ) (U := U) (g := fun g => g) F
        (fun e => (hF e).aestronglyMeasurable)
      have hgq : AEStronglyMeasurable (fun a =>
          restrictTileEdge N r hN hr q
            (streamOperator U (G.toFun a) (F a))) μ := by
        apply aestronglyMeasurable_edgeField_of_coordinates
        intro e
        exact aestronglyMeasurable_edgeField_apply hglobal
          (tileEdge N r hN hr q e)
      exact hlocal.sub hgq
    simpa only [Finset.sum_fn, tileStreamBoundaryDefect, U] using hsum
  apply (hprod.const_mul (128 * (r : ℝ)⁻¹)).mono hmeas
  filter_upwards [] with a
  have hcap := tileStreamBoundaryDefect_le_of_caps N r hN hr
    (G.toFun a) (F a) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (fun z => abs_le_sqrt_cellFaceMaxSq _ _ z)
    (fun e => abs_le_sqrt_cellEdgeMaxSq _ _ e)
  rw [Real.sq_sqrt (InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq_nonneg U _),
    Real.sq_sqrt (cellEdgeMaxSq_nonneg U _)] at hcap
  have hnonneg : 0 ≤ 128 * (r : ℝ)⁻¹ * (H a * A a) :=
    mul_nonneg (by positivity)
      (mul_nonneg (InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq_nonneg U _)
        (cellEdgeMaxSq_nonneg U _))
  rw [Real.norm_of_nonneg (tileStreamBoundaryDefect_nonneg N r hN hr _ _),
    Real.norm_of_nonneg hnonneg]
  simpa only [H, A, mul_assoc] using hcap

/-- Global stream-energy integrability with no finite-range assumption on the
macro primal or dual.  The finite-range source supplies a uniform face cap. -/
theorem integrable_global_streamEnergy_of_memLp_four
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (U : Rect) (G : FiniteRangeMap α (Face U → ℝ))
    (F J : α → EdgeField U)
    (hF : ∀ e, MemLp (fun a => F a e) 4 μ)
    (hJ : ∀ e, MemLp (fun a => J a e) 4 μ) (s : ℝ) :
    Integrable (fun a => streamEnergy s (streamOperator U (G.toFun a))
      (FiniteCell.pair (F a) (J a))) μ := by
  have hFm : AEStronglyMeasurable F μ :=
    aestronglyMeasurable_edgeField_of_coordinates U F
      (fun e => (hF e).aestronglyMeasurable)
  have hJm : AEStronglyMeasurable J μ :=
    aestronglyMeasurable_edgeField_of_coordinates U J
      (fun e => (hJ e).aestronglyMeasurable)
  have hKm : AEStronglyMeasurable (fun a => streamOperator U (G.toFun a) (F a)) μ :=
    aestronglyMeasurable_streamOperator_finiteRange_source G U (fun g => g) F
      (fun e => (hF e).aestronglyMeasurable)
  have hFi : Integrable (fun a => ‖F a‖ ^ 2) μ :=
    integrable_edgeField_norm_sq_of_memLp_four μ U F hF
  have hJi : Integrable (fun a => ‖J a‖ ^ 2) μ :=
    integrable_edgeField_norm_sq_of_memLp_four μ U J hJ
  obtain ⟨C, hC⟩ := G.bound_comp (fun g =>
    InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U g)
  let C' := max C 0
  have hC0 : 0 ≤ C' := le_max_right _ _
  have hcap (a : α) : InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U (G.toFun a) ≤ C' := by
    have h := (show InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U (G.toFun a) ≤ C by
      simpa only [Real.norm_of_nonneg
        (InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq_nonneg U _)] using hC a)
    exact h.trans (le_max_left _ _)
  have hKi : Integrable (fun a => ‖streamOperator U (G.toFun a) (F a)‖ ^ 2) μ := by
    apply (hFi.const_mul (4 * C')).mono (hKm.norm.pow 2)
    filter_upwards [] with a
    have h := streamOperator_norm_sq_le_cellFaceMaxSq U (G.toFun a) (F a)
    have hmul := mul_le_mul_of_nonneg_left (hcap a) (sq_nonneg ‖F a‖)
    have h' := h.trans (by nlinarith [hmul] :
      4 * InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U (G.toFun a) * ‖F a‖ ^ 2 ≤
        4 * C' * ‖F a‖ ^ 2)
    rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) (sq_nonneg _))]
    exact h'
  have hres : Integrable (fun a =>
      ‖J a - streamOperator U (G.toFun a) (F a)‖ ^ 2) μ := by
    have hmajor := (hJi.const_mul 2).add (hKi.const_mul 2)
    apply hmajor.mono ((hJm.sub hKm).norm.pow 2)
    filter_upwards [] with a
    have htri := norm_sub_le (J a) (streamOperator U (G.toFun a) (F a))
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
    have harith : (‖J a‖ + ‖streamOperator U (G.toFun a) (F a)‖) ^ 2 ≤
        2 * ‖J a‖ ^ 2 + 2 * ‖streamOperator U (G.toFun a) (F a)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖J a‖ - ‖streamOperator U (G.toFun a) (F a)‖)]
    have h := hsq.trans harith
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (by norm_num) (sq_nonneg _)))]
    exact h
  change Integrable (fun a => s * ‖F a‖ ^ 2 + s⁻¹ *
    ‖J a - streamOperator U (G.toFun a) (F a)‖ ^ 2) μ
  exact (hFi.const_mul s).add (hres.const_mul s⁻¹)

/-- Exact expectation transport on the same native sample, beyond finite range. -/
theorem integral_tile_streamEnergy_eq_global_add_boundary_of_memLp_four
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (G : FiniteRangeMap α (Face (largeSquare N r hN hr) → ℝ))
    (F J : α → EdgeField (largeSquare N r hN hr))
    (hF : ∀ e, MemLp (fun a => F a e) 4 μ)
    (hJ : ∀ e, MemLp (fun a => J a e) 4 μ) (s : ℝ) :
    (∫ a, ∑ q : Fin N × Fin N, tileMass N r hN hr *
      streamEnergy s (streamOperator (smallSquare r hr)
        (restrictTileFace N r hN hr q (G.toFun a)))
      (FiniteCell.pair (restrictTileEdge N r hN hr q (F a))
        (restrictTileEdge N r hN hr q (J a))) ∂μ) =
    (∫ a, streamEnergy s (streamOperator (largeSquare N r hN hr) (G.toFun a))
      (FiniteCell.pair (F a) (J a)) ∂μ) +
    s⁻¹ * (∫ a, tileStreamBoundaryDefect N r hN hr (G.toFun a) (F a) ∂μ) := by
  have hglobal := integrable_global_streamEnergy_of_memLp_four
    (α := α) (β := Face (largeSquare N r hN hr) → ℝ) (μ := μ)
    (largeSquare N r hN hr) G F J hF hJ s
  have hdef := integrable_tileStreamBoundaryDefect_of_memLp_four
    (α := α) (β := Face (largeSquare N r hN hr) → ℝ) μ N r hN hr G F hF
  calc
    _ = ∫ a, (streamEnergy s (streamOperator (largeSquare N r hN hr) (G.toFun a))
          (FiniteCell.pair (F a) (J a)) +
        s⁻¹ * tileStreamBoundaryDefect N r hN hr (G.toFun a) (F a)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with a
      exact sum_tile_streamEnergy_eq_global_add_boundary N r hN hr
        (G.toFun a) (F a) (J a) s
    _ = _ := by
      rw [integral_add hglobal (hdef.const_mul s⁻¹), integral_const_mul]

/-- Joint fourth-moment boundary estimate for a finite-range source and an
arbitrary coordinate-`L⁴` macro field. -/
theorem integral_tileStreamBoundaryDefect_le_fourth_of_memLp_four
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (G : FiniteRangeMap α (Face (largeSquare N r hN hr) → ℝ))
    (F : α → EdgeField (largeSquare N r hN hr))
    (hF : ∀ e, MemLp (fun a => F a e) 4 μ) :
    (∫ a, tileStreamBoundaryDefect N r hN hr (G.toFun a) (F a) ∂μ) ≤
      128 * (r : ℝ)⁻¹ *
        (Real.sqrt (∫ a, InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq
            (largeSquare N r hN hr) (G.toFun a) ^ 2 ∂μ) *
         Real.sqrt (∫ a, cellEdgeMaxSq (largeSquare N r hN hr) (F a) ^ 2 ∂μ)) := by
  let U := largeSquare N r hN hr
  let H : α → ℝ := fun a => InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U (G.toFun a)
  let A : α → ℝ := fun a => cellEdgeMaxSq U (F a)
  have hHi : Integrable (fun a => H a ^ 2) μ :=
    G.integrable_comp (fun g => InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U g ^ 2)
  have hAi : Integrable (fun a => A a ^ 2) μ :=
    integrable_cellEdgeMaxSq_sq_of_memLp μ U F hF
  have hHm : AEStronglyMeasurable H μ :=
    (G.measurable_comp (fun g => InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U g)).aestronglyMeasurable
  have hAm : AEStronglyMeasurable A μ :=
    aestronglyMeasurable_cellEdgeMaxSq_of_memLp_four μ U F hF
  have hprod : Integrable (fun a => H a * A a) μ :=
    ((memLp_two_iff_integrable_sq hHm).2 hHi).integrable_mul
      ((memLp_two_iff_integrable_sq hAm).2 hAi)
  have hcap : (∫ a, tileStreamBoundaryDefect N r hN hr (G.toFun a) (F a) ∂μ) ≤
      128 * (r : ℝ)⁻¹ * ∫ a, H a * A a ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono
      (integrable_tileStreamBoundaryDefect_of_memLp_four
        (α := α) (β := Face (largeSquare N r hN hr) → ℝ) μ N r hN hr G F hF)
      (hprod.const_mul (128 * (r : ℝ)⁻¹))
    intro a
    have h := tileStreamBoundaryDefect_le_of_caps N r hN hr
      (G.toFun a) (F a) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (fun z => abs_le_sqrt_cellFaceMaxSq _ _ z)
      (fun e => abs_le_sqrt_cellEdgeMaxSq _ _ e)
    rw [Real.sq_sqrt (InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq_nonneg U _),
      Real.sq_sqrt (cellEdgeMaxSq_nonneg U _)] at h
    simpa only [H, A, mul_assoc] using h
  have hcs : |∫ a, H a * A a ∂μ| ≤
      Real.sqrt (∫ a, H a ^ 2 ∂μ) * Real.sqrt (∫ a, A a ^ 2 ∂μ) := by
    apply InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral
      (e := fun a => H a * A a) hHi hAi
      (ae_of_all _ (fun a => sq_nonneg _)) (ae_of_all _ (fun a => sq_nonneg _))
    filter_upwards [] with a
    have hH0 := InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq_nonneg U (G.toFun a)
    have hA0 := cellEdgeMaxSq_nonneg U (F a)
    rw [Real.sqrt_sq hH0, Real.sqrt_sq hA0, abs_of_nonneg (mul_nonneg hH0 hA0)]
  have hprod0 : 0 ≤ ∫ a, H a * A a ∂μ := integral_nonneg (fun a =>
    mul_nonneg (InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq_nonneg U _)
      (cellEdgeMaxSq_nonneg U _))
  rw [abs_of_nonneg hprod0] at hcs
  exact hcap.trans (mul_le_mul_of_nonneg_left hcs
    (by positivity : 0 ≤ 128 * (r : ℝ)⁻¹))

/-- The same estimate with explicit source and macro cap bounds. -/
theorem integral_tileStreamBoundaryDefect_le_bounds_of_memLp_four
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (G : FiniteRangeMap α (Face (largeSquare N r hN hr) → ℝ))
    (F : α → EdgeField (largeSquare N r hN hr))
    (hF : ∀ e, MemLp (fun a => F a e) 4 μ) {S₄ A₄ : ℝ}
    (hsource : (∫ a, InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq
      (largeSquare N r hN hr) (G.toFun a) ^ 2 ∂μ) ≤ S₄)
    (hmacro : (∫ a, cellEdgeMaxSq (largeSquare N r hN hr) (F a) ^ 2 ∂μ) ≤ A₄) :
    (∫ a, tileStreamBoundaryDefect N r hN hr (G.toFun a) (F a) ∂μ) ≤
      128 * (r : ℝ)⁻¹ * (Real.sqrt S₄ * Real.sqrt A₄) := by
  have h := integral_tileStreamBoundaryDefect_le_fourth_of_memLp_four
    (α := α) (β := Face (largeSquare N r hN hr) → ℝ) μ N r hN hr G F hF
  have hs := Real.sqrt_le_sqrt hsource
  have hA := Real.sqrt_le_sqrt hmacro
  have hprod := mul_le_mul hs hA (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_left hprod (by positivity))

end

end SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport
