/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransportClient
import SquareIce.Analysis.O3WideCorrectorMacroMomentsClient

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

/-!
# Actual source and macro-moment clients of native boundary transport

This module feeds the accepted fixed-phase interval maximum estimates and the
actual native scalar-wide macro `A₄` into the non-finite-range boundary client.
The phase source and macro fields always use one augmented sample.  The sharp
scale comparison remains visibly conditional.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.Analysis.O3WideCorrectorNativeMacroA4Client

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.TorusLimit
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.FiniteCell SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.O3CelwideScalarTrialClient
open SquareIce.Analysis.O3WideCorrectorMacroMoments
open SquareIce.Analysis.O3WideCorrectorMacroMomentsClient
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport.Client
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.BoundaryStatistics
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.SourceMoments
open SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion.GlobalGluing.Moments.Client
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

noncomputable section

/-- The translated native cell-face image has exactly the cell's face cardinal;
the checkerboard anchor only injects the same coordinates into the lattice. -/
theorem nativeFaceImage_card (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) :
    (nativeFaceImage σ U θ x).card = Fintype.card (Face U) := by
  unfold nativeFaceImage
  rw [Finset.card_image_of_injective]
  · simp
  · intro f g h
    have hfst : f.1.val = g.1.val := by
      have hh := congrArg Prod.fst h
      dsimp at hh
      omega
    have hsnd : f.2.val = g.2.val := by
      have hh := congrArg Prod.snd h
      dsimp at hh
      omega
    exact Prod.ext (Fin.ext hfst) (Fin.ext hsnd)

/-- A uniform bound for both fixed-phase source maxima integrates to exactly
the same bound on the actual augmented law. -/
theorem nativeIntervalAugmented_cellFaceMaxSq_sq_le_of_fixedPhase_bound
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M K : ℕ) (U : Rect) (θ : GridOffset U) (x : Lattice) {S₄ : ℝ}
    (hsource : ∀ σ : Phase,
      (∫ ω, InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U
        ((nativeIntervalCellDataMap D hfinite M K σ U θ x).toFun ω) ^ 2 ∂D.π) ≤ S₄) :
    (∫ a, InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U
      ((nativeIntervalAugmentedCellDataMap D hfinite M K U θ x).toFun a) ^ 2
      ∂law D) ≤ S₄ := by
  let G := nativeIntervalAugmentedCellDataMap D hfinite M K U θ x
  let f : Ω → ℝ := fun a =>
    InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U (G.toFun a) ^ 2
  have hi : Integrable f (law D) :=
    G.integrable_comp (fun g =>
      InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U g ^ 2)
  change (∫ a, f a ∂law D) ≤ S₄
  calc
    (∫ a, f a ∂law D) = ∫ σ, ∫ ω, f (ω, σ) ∂D.π ∂phaseLaw :=
      integral_prod_symm f hi
    _ ≤ ∫ _σ : Phase, S₄ ∂phaseLaw := by
      apply integral_mono hi.integral_prod_right (integrable_const S₄)
      intro σ
      exact hsource σ
    _ = S₄ := by simp

/-- The accepted arbitrary-radius interval maximum estimate on every fixed
phase gives an actual source-`S₄` bound on the augmented law. -/
theorem exists_nativeIntervalAugmented_cellFaceMaxSq_sq_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ {M K : ℕ}, M ≤ K →
      ∀ (U : Rect) (θ : GridOffset U) (x : Lattice),
      let hfinite := actualOddFiniteField D E hradius
      (∫ a, InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U
        ((nativeIntervalAugmentedCellDataMap D hfinite M K U θ x).toFun a) ^ 2
        ∂law D) ≤
        A * (B * (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ K) : ℝ)) ^ 2 *
          ((3 : ℝ) + Real.logb 2 (2 + (Fintype.card (Face U) : ℝ))) ^ 4 := by
  let hfinite := actualOddFiniteField D E hradius
  obtain ⟨A, B, hA, hB, hbound⟩ := exists_nativeInterval_cellFaceMaxSq_sq_bound
    D E hradius hcross S
  refine ⟨A, B, hA, hB, ?_⟩
  intro M K hMN U θ x
  apply nativeIntervalAugmented_cellFaceMaxSq_sq_le_of_fixedPhase_bound
  intro σ
  simpa only [nativeFaceImage_card] using hbound hMN σ U θ x

/-- Direct substitution of the accepted native macro `A₄` into the complete
boundary-defect bound on the same augmented sample. -/
theorem native_trial_macro_A4_boundary_client
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {μ : ℝ} (hμ : 0 < μ)
    (I : Finset ℕ) (sreg : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hI : ∀ j ∈ I, 2 ≤ j)
    (hη : ∀ j ∈ I, ∀ z ∈ sreg j, 0 ≤ η j z)
    (hsum : ∀ j ∈ I, ∑ z ∈ sreg j, η j z = 1)
    (M K N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (θ : GridOffset (largeSquare N r hN hr)) (x : Lattice)
    (a : ℕ) (ha : 0 < a) (scoef : ℝ) (q : Fin 2 → ℝ) {S₄ : ℝ}
    (hsource : (∫ a, InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq
      (largeSquare N r hN hr)
      ((nativeIntervalAugmentedCellDataMap D hfinite M K
        (largeSquare N r hN hr) θ x).toFun a) ^ 2 ∂law D) ≤ S₄) :
    ∃ C : ℝ, 0 < C ∧
      (∫ ω, tileStreamBoundaryDefect N r hN hr
        ((nativeIntervalAugmentedCellDataMap D hfinite M K
          (largeSquare N r hN hr) θ x).toFun ω)
        (nativeTrialF D hfinite I sreg η (largeSquare N r hN hr)
          a μ scoef q ω) ∂law D) ≤
      128 * (r : ℝ)⁻¹ *
        (Real.sqrt S₄ * Real.sqrt (∑ e : Edge (largeSquare N r hN hr),
          nativeMacroA4Summand a μ scoef C I q e)) := by
  obtain ⟨C, hC, hmacro⟩ := native_trial_macro_A4_client D S E hcross hfinite hμ
  refine ⟨C, hC, native_trial_boundary_expectation_le_fourth
    D hfinite M K N r hN hr θ x I sreg η a μ scoef q hsource
      (hmacro I sreg η hI hη hsum (largeSquare N r hN hr) a ha scoef q)⟩

/-- End-to-end native source/macro client.  The returned `C` is the actual
accepted macro-moment constant.  Supplying the sharp scale inequality yields
the full exact tile/global logarithmic energy comparison; the theorem does not
assert that scale inequality itself. -/
theorem native_trial_macro_A4_log_client
    (D : StationaryModel) (S : CoherentE3Input D)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : ActualSameScaleCrossingInterface D E)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {μ : ℝ} (hμ : 0 < μ)
    (I : Finset ℕ) (sreg : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (hI : ∀ j ∈ I, 2 ≤ j)
    (hη : ∀ j ∈ I, ∀ z ∈ sreg j, 0 ≤ η j z)
    (hsum : ∀ j ∈ I, ∑ z ∈ sreg j, η j z = 1)
    (M K N r : ℕ) (hN : 0 < N) (hr : 0 < r)
    (θ : GridOffset (largeSquare N r hN hr)) (x : Lattice)
    (a : ℕ) (ha : 0 < a) (scoef : ℝ) (p q : Fin 2 → ℝ)
    {c s L ν S₄ : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hν : 1 ≤ ν) (hνs : ν ≤ s)
    (hs3 : 3 ≤ s) (hsc : 24 / c ≤ s)
    (hwide : c * s ^ (3 / 2 : ℝ) ≤ Real.log (r : ℝ))
    (hsource : (∫ ω, InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq
      (largeSquare N r hN hr)
      ((nativeIntervalAugmentedCellDataMap D hfinite M K
        (largeSquare N r hN hr) θ x).toFun ω) ^ 2 ∂law D) ≤ S₄) :
    ∃ C : ℝ, (0 < C ∧
      ((128 * (Real.sqrt S₄ * Real.sqrt (∑ e : Edge (largeSquare N r hN hr),
          nativeMacroA4Summand a μ scoef C I q e)) ≤ L * s ^ 4) →
      (∫ ω, ∑ tile : Fin N × Fin N, tileMass N r hN hr *
        streamEnergy s (streamOperator (smallSquare r hr)
          (restrictTileFace N r hN hr tile
            ((nativeIntervalAugmentedCellDataMap D hfinite M K
              (largeSquare N r hN hr) θ x).toFun ω)))
        (FiniteCell.pair
          (restrictTileEdge N r hN hr tile
            (nativeTrialF D hfinite I sreg η (largeSquare N r hN hr)
              a μ scoef q ω))
          (restrictTileEdge N r hN hr tile
            (nativeTrialJ D hfinite I sreg η (largeSquare N r hN hr)
              a μ scoef p ω))) ∂law D) ≤
      (∫ ω, streamEnergy s (streamOperator (largeSquare N r hN hr)
        ((nativeIntervalAugmentedCellDataMap D hfinite M K
          (largeSquare N r hN hr) θ x).toFun ω))
        (FiniteCell.pair
          (nativeTrialF D hfinite I sreg η (largeSquare N r hN hr)
            a μ scoef q ω)
          (nativeTrialJ D hfinite I sreg η (largeSquare N r hN hr)
            a μ scoef p ω)) ∂law D) +
        (2 * L) * (Real.log s / (ν * s)))) := by
  obtain ⟨C, hC, hmacro⟩ := native_trial_macro_A4_client D S E hcross hfinite hμ
  refine ⟨C, hC, fun hscale => ?_⟩
  exact native_trial_macro_boundary_log_client
    D hfinite M K N r hN hr θ x I sreg η a μ scoef p q
    hc hL hν hνs hs3 hsc hwide hsource
    (hmacro I sreg η hI hη hsum (largeSquare N r hN hr) a ha scoef q) hscale

end

end SquareIce.Analysis.O3WideCorrectorNativeMacroA4Client
