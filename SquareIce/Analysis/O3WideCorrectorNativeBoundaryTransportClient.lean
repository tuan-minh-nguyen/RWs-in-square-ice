/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

/-!
# Native scalar-wide trial client of non-finite-range boundary transport

The macro maps below are literally `nativeTrialF` and `nativeTrialJ` on the
original phase-augmented law.  Their coordinates belong to `L⁴`; no finite-range
surrogate is constructed.  The final statement retains the sharp `hscale`
condition verbatim.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport.Client

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.TorusLimit
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.FiniteCell SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.O3CelwideScalarTrialClient
open SquareIce.Analysis.O3WideCorrectorMacroMoments
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundaryStatistics
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Moments.Client
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

noncomputable section

local instance fact_one_le_four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance fact_one_le_four_real : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The accepted finite-range native cutoff interval, evaluated at the phase
of the actual augmented sample. -/
noncomputable def nativeIntervalAugmentedCellDataMap
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M K : ℕ) (U : Rect) (θ : GridOffset U) (x : Lattice) :
    FiniteRangeMap Ω (Face U → ℝ) where
  toFun ω := (nativeIntervalCellDataMap D hfinite M K ω.2 U θ x).toFun ω.1
  measurable_toFun := by
    have hphase (τ : Phase) : τ = 0 ∨ τ = 1 := by
      fin_cases τ <;> first | exact Or.inl rfl | exact Or.inr rfl
    let G₀ := nativeIntervalCellDataMap D hfinite M K 0 U θ x
    let G₁ := nativeIntervalCellDataMap D hfinite M K 1 U θ x
    have heq : (fun ω : Ω =>
        (nativeIntervalCellDataMap D hfinite M K ω.2 U θ x).toFun ω.1) =
        (fun ω => if ω.2 = 0 then G₀.toFun ω.1 else G₁.toFun ω.1) := by
      funext ω
      rcases hphase ω.2 with h | h <;> simp [h, G₀, G₁]
    rw [heq]
    apply Measurable.ite
    · exact (measurableSet_singleton (0 : Phase)).preimage measurable_snd
    · exact G₀.measurable_toFun.comp measurable_fst
    · exact G₁.measurable_toFun.comp measurable_fst
  finite_range := by
    have hphase (τ : Phase) : τ = 0 ∨ τ = 1 := by
      fin_cases τ <;> first | exact Or.inl rfl | exact Or.inr rfl
    apply ((nativeIntervalCellDataMap D hfinite M K 0 U θ x).finite_range.union
      (nativeIntervalCellDataMap D hfinite M K 1 U θ x).finite_range).subset
    rintro _ ⟨ω, rfl⟩
    rcases hphase ω.2 with h | h
    · simp only [h]
      exact Or.inl ⟨ω.1, rfl⟩
    · simp only [h]
      exact Or.inr ⟨ω.1, rfl⟩

@[simp] theorem nativeIntervalAugmentedCellDataMap_apply
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M K : ℕ) (U : Rect) (θ : GridOffset U) (x : Lattice) (ω : Ω) :
    (nativeIntervalAugmentedCellDataMap D hfinite M K U θ x).toFun ω =
      (nativeIntervalCellDataMap D hfinite M K ω.2 U θ x).toFun ω.1 := rfl

/-- Every zero-extended cutoff multiple of a real spatial `L⁴` resolvent is in
`L⁴`.  The only nonzero branch is a fixed scalar multiple of one translate. -/
theorem memLp_extendVertices_cutoff_spatialReal
    (D : StationaryModel) (u : Lp ℂ 4 (law D)) (U : Rect)
    (χ : Vertex U → ℝ) (i j : ℕ) :
    MemLp (fun ω => extendVertices U
      (fun x => χ x * spatialReal D u (x.1.val, x.2.val) ω) i j) 4 (law D) := by
  unfold extendVertices
  split_ifs with hi hj
  · simpa using (memLp_spatialReal D u (i, j)).const_mul
      (χ (⟨i, hi⟩, ⟨j, hj⟩))
  all_goals exact memLp_const 0

/-- Every coordinate of the genuine dual scalar-wide trial is in real `L⁴`. -/
theorem memLp_nativeTrialJ_apply
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (U : Rect) (a : ℕ) (μ scoef : ℝ) (p : Fin 2 → ℝ) (e : Edge U) :
    MemLp (fun ω => nativeTrialJ D hfinite I s η U a μ scoef p ω e) 4 (law D) := by
  let w : (Vertex U → ℝ) → ℕ → ℕ → Ω → ℝ := fun χ i j ω =>
    extendVertices U (fun x => χ x *
      spatialReal D (nativeW D hfinite I s η μ p) (x.1.val, x.2.val) ω) i j
  have hw (i j : ℕ) : MemLp (fun ω =>
      w (restrictVertex U (latticePlateauCutoff U a)) i j ω) 4 (law D) :=
    memLp_extendVertices_cutoff_spatialReal D (nativeW D hfinite I s η μ p)
      U (restrictVertex U (latticePlateauCutoff U a)) i j
  cases e with
  | inl e =>
      have hc : MemLp (fun _ : Ω => scoef ^ (1 / 2 : ℝ) * p 0) 4 (law D) :=
        memLp_const _
      have h := hc.add (((hw e.1.val e.2.val).sub
        (hw e.1.val (e.2.val - 1))).const_mul (scoef ^ (-1 / 2 : ℝ)))
      apply (memLp_congr_ae (ae_of_all _ (fun ω => ?_))).2 h
      simp only [nativeTrialJ, trialJ, edgeField_add_apply, constantField_h,
        edgeField_smul_apply, finiteBackwardCurl, w, Pi.add_apply, Pi.sub_apply]
  | inr e =>
      have hc : MemLp (fun _ : Ω => scoef ^ (1 / 2 : ℝ) * p 1) 4 (law D) :=
        memLp_const _
      have h := hc.add (((hw (e.1.val - 1) e.2.val).sub
        (hw e.1.val e.2.val)).const_mul (scoef ^ (-1 / 2 : ℝ)))
      apply (memLp_congr_ae (ae_of_all _ (fun ω => ?_))).2 h
      simp only [nativeTrialJ, trialJ, edgeField_add_apply, constantField_v,
        edgeField_smul_apply, finiteBackwardCurl, w, Pi.add_apply, Pi.sub_apply]

/-- The accepted native macro `A₄` now controls the complete boundary defect
of the actual resolvent trial, without wrapping it as a `FiniteRangeMap`. -/
theorem native_trial_boundary_expectation_le_fourth
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M K : ℕ) (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (θ : GridOffset (largeSquare N r hN hr)) (x : Lattice)
    (I : Finset ℕ) (sreg : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (a : ℕ) (μ scoef : ℝ) (q : Fin 2 → ℝ) {S₄ A₄ : ℝ}
    (hsource : (∫ ω, InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq
      (largeSquare N r hN hr)
      ((nativeIntervalAugmentedCellDataMap D hfinite M K (largeSquare N r hN hr) θ x).toFun ω) ^ 2 ∂law D) ≤ S₄)
    (hmacro : (∫ ω, cellEdgeMaxSq (largeSquare N r hN hr)
      (nativeTrialF D hfinite I sreg η (largeSquare N r hN hr) a μ scoef q ω) ^ 2
      ∂law D) ≤ A₄) :
    (∫ ω, tileStreamBoundaryDefect N r hN hr
      ((nativeIntervalAugmentedCellDataMap D hfinite M K (largeSquare N r hN hr) θ x).toFun ω)
      (nativeTrialF D hfinite I sreg η (largeSquare N r hN hr) a μ scoef q ω) ∂law D) ≤
      128 * (r : ℝ)⁻¹ * (Real.sqrt S₄ * Real.sqrt A₄) := by
  exact integral_tileStreamBoundaryDefect_le_bounds_of_memLp_four
    (α := Ω) (β := Face (largeSquare N r hN hr) → ℝ)
    (law D) N r hN hr
    (nativeIntervalAugmentedCellDataMap D hfinite M K (largeSquare N r hN hr) θ x)
    (nativeTrialF D hfinite I sreg η (largeSquare N r hN hr) a μ scoef q)
    (fun e => memLp_nativeTrialF_apply D hfinite I sreg η
      (largeSquare N r hN hr) a μ scoef q e) hsource hmacro

/-- Exact macro/tile expectation identity for the genuine primal and dual
resolvent trials.  Both integrability obligations are proved internally. -/
theorem native_trial_macro_boundary_expectation_exact
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M K : ℕ) (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (θ : GridOffset (largeSquare N r hN hr)) (x : Lattice)
    (I : Finset ℕ) (sreg : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (a : ℕ) (μ scoef : ℝ) (p q : Fin 2 → ℝ) (s : ℝ) :
    (∫ ω, ∑ tile : Fin N × Fin N, tileMass N r hN hr *
      streamEnergy s (streamOperator (smallSquare r hr)
        (restrictTileFace N r hN hr tile
          ((nativeIntervalAugmentedCellDataMap D hfinite M K (largeSquare N r hN hr) θ x).toFun ω)))
      (FiniteCell.pair
        (restrictTileEdge N r hN hr tile
          (nativeTrialF D hfinite I sreg η (largeSquare N r hN hr) a μ scoef q ω))
        (restrictTileEdge N r hN hr tile
          (nativeTrialJ D hfinite I sreg η (largeSquare N r hN hr) a μ scoef p ω))) ∂law D) =
    (∫ ω, streamEnergy s (streamOperator (largeSquare N r hN hr)
      ((nativeIntervalAugmentedCellDataMap D hfinite M K (largeSquare N r hN hr) θ x).toFun ω))
      (FiniteCell.pair
        (nativeTrialF D hfinite I sreg η (largeSquare N r hN hr) a μ scoef q ω)
        (nativeTrialJ D hfinite I sreg η (largeSquare N r hN hr) a μ scoef p ω)) ∂law D) +
    s⁻¹ * (∫ ω, tileStreamBoundaryDefect N r hN hr
      ((nativeIntervalAugmentedCellDataMap D hfinite M K (largeSquare N r hN hr) θ x).toFun ω)
      (nativeTrialF D hfinite I sreg η (largeSquare N r hN hr) a μ scoef q ω) ∂law D) := by
  exact integral_tile_streamEnergy_eq_global_add_boundary_of_memLp_four
    (α := Ω) (β := Face (largeSquare N r hN hr) → ℝ)
    (law D) N r hN hr
    (nativeIntervalAugmentedCellDataMap D hfinite M K (largeSquare N r hN hr) θ x)
    (nativeTrialF D hfinite I sreg η (largeSquare N r hN hr) a μ scoef q)
    (nativeTrialJ D hfinite I sreg η (largeSquare N r hN hr) a μ scoef p)
    (fun e => memLp_nativeTrialF_apply D hfinite I sreg η
      (largeSquare N r hN hr) a μ scoef q e)
    (fun e => memLp_nativeTrialJ_apply D hfinite I sreg η
      (largeSquare N r hN hr) a μ scoef p e) s

/-- Literal native macro/tile logarithmic comparison for the actual primal and
dual trials.  The sharp cap-scale estimate remains an explicit hypothesis. -/
theorem native_trial_macro_boundary_log_client
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M K : ℕ) (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (θ : GridOffset (largeSquare N r hN hr)) (x : Lattice)
    (I : Finset ℕ) (sreg : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (a : ℕ) (μ scoef : ℝ) (p q : Fin 2 → ℝ)
    {c s L ν S₄ A₄ : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (hs3 : 3 ≤ s) (hsc : 24 / c ≤ s)
    (hwide : c * s ^ (3 / 2 : ℝ) ≤ Real.log (r : ℝ))
    (hsource : (∫ ω, InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq
      (largeSquare N r hN hr)
      ((nativeIntervalAugmentedCellDataMap D hfinite M K (largeSquare N r hN hr) θ x).toFun ω) ^ 2 ∂law D) ≤ S₄)
    (hmacro : (∫ ω, cellEdgeMaxSq (largeSquare N r hN hr)
      (nativeTrialF D hfinite I sreg η (largeSquare N r hN hr) a μ scoef q ω) ^ 2
      ∂law D) ≤ A₄)
    (hscale : 128 * (Real.sqrt S₄ * Real.sqrt A₄) ≤ L * s ^ 4) :
    (∫ ω, ∑ tile : Fin N × Fin N, tileMass N r hN hr *
      streamEnergy s (streamOperator (smallSquare r hr)
        (restrictTileFace N r hN hr tile
          ((nativeIntervalAugmentedCellDataMap D hfinite M K (largeSquare N r hN hr) θ x).toFun ω)))
      (FiniteCell.pair
        (restrictTileEdge N r hN hr tile
          (nativeTrialF D hfinite I sreg η (largeSquare N r hN hr) a μ scoef q ω))
        (restrictTileEdge N r hN hr tile
          (nativeTrialJ D hfinite I sreg η (largeSquare N r hN hr) a μ scoef p ω))) ∂law D) ≤
    (∫ ω, streamEnergy s (streamOperator (largeSquare N r hN hr)
      ((nativeIntervalAugmentedCellDataMap D hfinite M K (largeSquare N r hN hr) θ x).toFun ω))
      (FiniteCell.pair
        (nativeTrialF D hfinite I sreg η (largeSquare N r hN hr) a μ scoef q ω)
        (nativeTrialJ D hfinite I sreg η (largeSquare N r hN hr) a μ scoef p ω)) ∂law D) +
      (2 * L) * (Real.log s / (ν * s)) := by
  have hdef := native_trial_boundary_expectation_le_fourth
    D hfinite M K N r hN hr θ x I sreg η a μ scoef q hsource hmacro
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hB : (∫ ω, tileStreamBoundaryDefect N r hN hr
      ((nativeIntervalAugmentedCellDataMap D hfinite M K (largeSquare N r hN hr) θ x).toFun ω)
      (nativeTrialF D hfinite I sreg η (largeSquare N r hN hr) a μ scoef q ω) ∂law D) ≤
      L * s ^ 4 / (r : ℝ) := by
    apply hdef.trans
    have hmul := div_le_div_of_nonneg_right hscale hrR.le
    convert hmul using 1
    field_simp [hrR.ne']
  rw [native_trial_macro_boundary_expectation_exact
    D hfinite M K N r hN hr θ x I sreg η a μ scoef p q s]
  exact add_le_add (le_refl _)
    (add_scaled_boundary_le_log hc hL hrR hν hνs hs3 hsc hwide hB)

end

end SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport.Client
