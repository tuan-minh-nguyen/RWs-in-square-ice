import SquareIce.Analysis.O3CelwideEnergyReplacement

/-!
# Downstream native scalar-wide energy-replacement client

The new field on the right is the accepted corrected-`manuscriptCore` smooth
trial, with native bands `j+1` and the original `rho_j` averaging data.  The
reference field is the accepted native regularized-cutoff smooth trial.  Both
stream operators are the literal rectangular `streamOperator`; no operator
norm or finite-range surrogate is introduced.  This is a deterministic exact
replacement client, not the missing stationary covariance calculation.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory

namespace SquareIce.Analysis.O3CelwideEnergyReplacementClient

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.O3CelwideSmoothCutoffClient
open SquareIce.Analysis.O3CelwideEnergyReplacement

noncomputable section

/-- Actual native-to-corrected-core energy replacement.  The native trial and
manuscript trial use the same smooth cutoff, mass and scalar normalization;
their resolvent sources remain exactly the two previously constructed sources.
The field defect is evaluated between those two fields, and the stream defect
is evaluated on the corrected-core primal field itself. -/
theorem native_to_manuscript_streamEnergy_replacement_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (support : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (aCore n m width : ℕ) (μ scoef : ℝ) (U : Rect)
    (p q : Fin 2 → ℝ) (g₀ g : Face U → ℝ) (hs : 0 < scoef) (ω : Ω) :
    FiniteCell.streamEnergy scoef (streamOperator U g)
        (FiniteCell.pair
          (smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω)
          (smoothManuscriptTrialJ D hfinite aCore n m width μ scoef U p ω)) ≤
      (Real.sqrt (FiniteCell.streamEnergy scoef (streamOperator U g₀)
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
          (smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω))) ^ 2 := by
  exact native_streamEnergy_field_and_stream_replacement_le U hs g₀ g _ _ _ _

/-- Exact native/corrected-core law-of-cosines identity for the same two
literal rectangular streams.  In particular, the displayed cross term is not
set to zero: conditional orthogonality and its moment hypotheses remain a
separate statistical obligation. -/
theorem native_to_manuscript_streamEnergy_replacement_eq_cosine
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (support : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (aCore n m width : ℕ) (μ scoef : ℝ) (U : Rect)
    (p q : Fin 2 → ℝ) (g₀ g : Face U → ℝ) (hs : 0 < scoef) (ω : Ω) :
    FiniteCell.streamEnergy scoef (streamOperator U g)
        (FiniteCell.pair
          (smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω)
          (smoothManuscriptTrialJ D hfinite aCore n m width μ scoef U p ω)) =
      FiniteCell.streamEnergy scoef (streamOperator U g₀)
          (FiniteCell.pair
            (smoothNativeTrialF D hfinite I support η U width μ scoef q ω)
            (smoothNativeTrialJ D hfinite I support η U width μ scoef p ω)) +
        fieldReplacementDefect U scoef (streamOperator U g₀)
          (smoothNativeTrialF D hfinite I support η U width μ scoef q ω)
          (smoothNativeTrialJ D hfinite I support η U width μ scoef p ω)
          (smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω)
          (smoothManuscriptTrialJ D hfinite aCore n m width μ scoef U p ω) +
        streamReplacementDefect U scoef (streamOperator U g₀)
          (streamOperator U g)
          (smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω) +
        replacementCrossTerm U hs (streamOperator U g₀) (streamOperator U g)
          (smoothNativeTrialF D hfinite I support η U width μ scoef q ω)
          (smoothNativeTrialJ D hfinite I support η U width μ scoef p ω)
          (smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω)
          (smoothManuscriptTrialJ D hfinite aCore n m width μ scoef U p ω) := by
  exact streamEnergy_field_and_stream_replacement_eq_cosine U hs _ _ _ _ _ _

/-- The same client with an unchanged stream.  The remaining error is only the
literal field defect between the native and corrected-core trials. -/
theorem native_to_manuscript_sameStream_energy_replacement_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (support : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (aCore n m width : ℕ) (μ scoef : ℝ) (U : Rect)
    (p q : Fin 2 → ℝ) (g : Face U → ℝ) (hs : 0 < scoef) (ω : Ω) :
    FiniteCell.streamEnergy scoef (streamOperator U g)
        (FiniteCell.pair
          (smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω)
          (smoothManuscriptTrialJ D hfinite aCore n m width μ scoef U p ω)) ≤
      (Real.sqrt (FiniteCell.streamEnergy scoef (streamOperator U g)
          (FiniteCell.pair
            (smoothNativeTrialF D hfinite I support η U width μ scoef q ω)
            (smoothNativeTrialJ D hfinite I support η U width μ scoef p ω))) +
        Real.sqrt (fieldReplacementDefect U scoef (streamOperator U g)
          (smoothNativeTrialF D hfinite I support η U width μ scoef q ω)
          (smoothNativeTrialJ D hfinite I support η U width μ scoef p ω)
          (smoothManuscriptTrialF D hfinite aCore n m width μ scoef U q ω)
          (smoothManuscriptTrialJ D hfinite aCore n m width μ scoef U p ω))) ^ 2 := by
  exact streamEnergy_field_replacement_le U hs (streamOperator U g) _ _ _ _

end

end SquareIce.Analysis.O3CelwideEnergyReplacementClient
