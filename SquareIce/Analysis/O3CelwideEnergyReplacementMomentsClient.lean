import SquareIce.Analysis.O3CelwideEnergyReplacementMoments

/-!
# Native smooth-trial energy replacement in expectation

The actual regularized native sources are in `L⁴`; the corrected manuscript
sources are in `L²`.  Thus every term of the finite-cell replacement identity
is integrable on the original phase-augmented law.  No conditional
orthogonality, stationary-pair identification, or scale absorption is used.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory

namespace SquareIce.Analysis.O3CelwideEnergyReplacementMomentsClient

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.O3CelwideScalarTrialClient
open SquareIce.Analysis.O3CelwideScalarRealInputClient
open SquareIce.Analysis.O3CelwideSmoothCutoff
open SquareIce.Analysis.O3CelwideSmoothCutoffClient
open SquareIce.Analysis.O3CelwideEnergyReplacement
open SquareIce.Analysis.O3CelwideEnergyReplacementMoments

noncomputable section

local instance fact_one_le_four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance fact_one_le_four_real : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance fact_one_le_two_real : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Every edge coordinate of the actual smooth native primal trial is `L⁴`. -/
theorem memLp_smoothNativeTrialF_apply
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (support : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (U : Rect) (a : ℕ) (μ scoef : ℝ) (q : Fin 2 → ℝ) (e : Edge U) :
    MemLp (fun ω => smoothNativeTrialF D hfinite I support η U a μ scoef q ω e)
      4 (law D) := by
  exact memLp_spatial_trialF_apply D (nativeV D hfinite I support η μ q) U
    (restrictVertex U (latticeSmoothCutoff U a)) scoef q e

/-- Every edge coordinate of the actual smooth native dual trial is `L⁴`. -/
theorem memLp_smoothNativeTrialJ_apply
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (support : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (U : Rect) (a : ℕ) (μ scoef : ℝ) (p : Fin 2 → ℝ) (e : Edge U) :
    MemLp (fun ω => smoothNativeTrialJ D hfinite I support η U a μ scoef p ω e)
      4 (law D) := by
  exact memLp_spatial_trialJ_apply D (nativeW D hfinite I support η μ p) U
    (restrictVertex U (latticeSmoothCutoff U a)) scoef p e

/-- Every edge coordinate of the corrected-manuscript primal trial is `L²`. -/
theorem memLp_smoothManuscriptTrialF_apply
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (aCore n m width : ℕ) (μ scoef : ℝ) (U : Rect)
    (q : Fin 2 → ℝ) (e : Edge U) :
    MemLp (fun ω => smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω e)
      2 (law D) := by
  exact memLp_spatial_trialF_apply D (manuscriptV D hfinite aCore n m μ q) U
    (restrictVertex U (latticeSmoothCutoff U width)) scoef q e

/-- Every edge coordinate of the corrected-manuscript dual trial is `L²`. -/
theorem memLp_smoothManuscriptTrialJ_apply
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (aCore n m width : ℕ) (μ scoef : ℝ) (U : Rect)
    (p : Fin 2 → ℝ) (e : Edge U) :
    MemLp (fun ω => smoothManuscriptTrialJ D hfinite aCore n m width μ scoef U p ω e)
      2 (law D) := by
  exact memLp_spatial_trialJ_apply D (manuscriptW D hfinite aCore n m μ p) U
    (restrictVertex U (latticeSmoothCutoff U width)) scoef p e

/-- The complete replacement cross term between the actual native and
corrected-manuscript smooth trials is integrable on their common original law. -/
theorem native_to_manuscript_integrable_replacementCrossTerm
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (support : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (aCore n m width : ℕ) (μ scoef : ℝ) (U : Rect)
    (p q : Fin 2 → ℝ) (g₀ g : Face U → ℝ) (hs : 0 < scoef) :
    Integrable (fun ω => replacementCrossTerm U hs (streamOperator U g₀)
      (streamOperator U g)
      (smoothNativeTrialF D hfinite I support η U width μ scoef q ω)
      (smoothNativeTrialJ D hfinite I support η U width μ scoef p ω)
      (smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω)
      (smoothManuscriptTrialJ D hfinite aCore n m width μ scoef U p ω)) (law D) := by
  apply integrable_replacementCrossTerm_two U hs (streamOperator U g₀)
    (streamOperator U g)
  · exact memLp_edgeField_two_of_coordinates (law D) U _ (fun e =>
      (memLp_smoothNativeTrialF_apply D hfinite I support η U width μ scoef q e).mono_exponent
        (by norm_num))
  · exact memLp_edgeField_two_of_coordinates (law D) U _ (fun e =>
      (memLp_smoothNativeTrialJ_apply D hfinite I support η U width μ scoef p e).mono_exponent
        (by norm_num))
  · exact memLp_edgeField_two_of_coordinates (law D) U _ (fun e =>
      memLp_smoothManuscriptTrialF_apply D hfinite aCore n m width μ scoef U q e)
  · exact memLp_edgeField_two_of_coordinates (law D) U _ (fun e =>
      memLp_smoothManuscriptTrialJ_apply D hfinite aCore n m width μ scoef U p e)

/-- Expected native-to-corrected-manuscript energy replacement on the original
phase-augmented law.  The field defect, stream defect, and both factor-two
cross terms remain explicit and are each integrable. -/
theorem native_to_manuscript_expected_energy_replacement_eq_cosine
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (support : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (aCore n m width : ℕ) (μ scoef : ℝ) (U : Rect)
    (p q : Fin 2 → ℝ) (g₀ g : Face U → ℝ) (hs : 0 < scoef) :
    (∫ ω, FiniteCell.streamEnergy scoef (streamOperator U g)
      (FiniteCell.pair
        (smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω)
        (smoothManuscriptTrialJ D hfinite aCore n m width μ scoef U p ω)) ∂law D) =
    (∫ ω, FiniteCell.streamEnergy scoef (streamOperator U g₀)
      (FiniteCell.pair
        (smoothNativeTrialF D hfinite I support η U width μ scoef q ω)
        (smoothNativeTrialJ D hfinite I support η U width μ scoef p ω)) ∂law D) +
    (∫ ω, fieldReplacementDefect U scoef (streamOperator U g₀)
      (smoothNativeTrialF D hfinite I support η U width μ scoef q ω)
      (smoothNativeTrialJ D hfinite I support η U width μ scoef p ω)
      (smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω)
      (smoothManuscriptTrialJ D hfinite aCore n m width μ scoef U p ω) ∂law D) +
    (∫ ω, streamReplacementDefect U scoef (streamOperator U g₀)
      (streamOperator U g)
      (smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω) ∂law D) +
    (∫ ω, replacementCrossTerm U hs (streamOperator U g₀) (streamOperator U g)
      (smoothNativeTrialF D hfinite I support η U width μ scoef q ω)
      (smoothNativeTrialJ D hfinite I support η U width μ scoef p ω)
      (smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω)
      (smoothManuscriptTrialJ D hfinite aCore n m width μ scoef U p ω) ∂law D) := by
  apply integral_streamEnergy_field_and_stream_replacement_eq_cosine
    (law D) U hs (streamOperator U g₀) (streamOperator U g)
  · exact fun e =>
      (memLp_smoothNativeTrialF_apply D hfinite I support η U width μ scoef q e).mono_exponent
        (by norm_num)
  · exact fun e =>
      (memLp_smoothNativeTrialJ_apply D hfinite I support η U width μ scoef p e).mono_exponent
        (by norm_num)
  · exact fun e => memLp_smoothManuscriptTrialF_apply D hfinite aCore n m width μ scoef U q e
  · exact fun e => memLp_smoothManuscriptTrialJ_apply D hfinite aCore n m width μ scoef U p e


/-- Expected square-root bound for the same actual smooth-trial replacement.
The majorant is integrable, and no cross term is discarded or declared zero. -/
theorem native_to_manuscript_expected_energy_replacement_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (support : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (aCore n m width : ℕ) (μ scoef : ℝ) (U : Rect)
    (p q : Fin 2 → ℝ) (g₀ g : Face U → ℝ) (hs : 0 < scoef) :
    (∫ ω, FiniteCell.streamEnergy scoef (streamOperator U g)
      (FiniteCell.pair
        (smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω)
        (smoothManuscriptTrialJ D hfinite aCore n m width μ scoef U p ω)) ∂law D) ≤
      ∫ ω, (Real.sqrt (FiniteCell.streamEnergy scoef (streamOperator U g₀)
        (FiniteCell.pair
          (smoothNativeTrialF D hfinite I support η U width μ scoef q ω)
          (smoothNativeTrialJ D hfinite I support η U width μ scoef p ω))) +
        Real.sqrt (fieldReplacementDefect U scoef (streamOperator U g₀)
          (smoothNativeTrialF D hfinite I support η U width μ scoef q ω)
          (smoothNativeTrialJ D hfinite I support η U width μ scoef p ω)
          (smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω)
          (smoothManuscriptTrialJ D hfinite aCore n m width μ scoef U p ω)) +
        Real.sqrt (streamReplacementDefect U scoef (streamOperator U g₀)
          (streamOperator U g)
          (smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω))) ^ 2 ∂law D := by
  apply integral_streamEnergy_field_and_stream_replacement_le
    (law D) U hs (streamOperator U g₀) (streamOperator U g)
  · exact fun e =>
      (memLp_smoothNativeTrialF_apply D hfinite I support η U width μ scoef q e).mono_exponent
        (by norm_num)
  · exact fun e =>
      (memLp_smoothNativeTrialJ_apply D hfinite I support η U width μ scoef p e).mono_exponent
        (by norm_num)
  · exact fun e => memLp_smoothManuscriptTrialF_apply D hfinite aCore n m width μ scoef U q e
  · exact fun e => memLp_smoothManuscriptTrialJ_apply D hfinite aCore n m width μ scoef U p e

end
end SquareIce.Analysis.O3CelwideEnergyReplacementMomentsClient
