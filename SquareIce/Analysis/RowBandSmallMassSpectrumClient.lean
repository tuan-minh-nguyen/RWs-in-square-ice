/- Nontrivial exact small-mass client for the row-band physical spectrum. -/
import SquareIce.Analysis.RowBandSmallMassSpectrum

open ComplexConjugate InnerProductSpace RCLike MeasureTheory
open scoped ComplexConjugate InnerProduct BigOperators ENNReal

noncomputable section

namespace SquareIce.Analysis.RowBandSmallMassSpectrumClient

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.RowBandPhysicalResponse
open SquareIce.Analysis.RowBandSmallMassSpectrum
open SquareIce.Analysis.PeriodicPhysicalSpectral

/-- At the literal small mass `1/2`, the two exact physical energies evaluate
to `2‖phi 0‖²/3` and `8‖A(phi 0)‖²/27` respectively. -/
theorem rowModel_half_exact_energies :
    rowModel.dissipativeSkewPair.hMinusEnergy (by norm_num : (0 : ℝ) < 1 / 2)
        (rowModel.phi 0) = 2 * ‖rowModel.phi 0‖ ^ 2 / 3 ∧
      rowModel.dissipativeSkewPair.dualSkewEnergy (by norm_num : (0 : ℝ) < 1 / 2)
        (rowModel.phi 0) =
          8 * ‖rowModel.skewPart (rowModel.phi 0)‖ ^ 2 / 27 := by
  constructor
  · have h := rowModel_hMinusEnergy_phi_zero (lambda := 1 / 2) (by norm_num)
    norm_num at h ⊢
    convert h using 1
    ring
  · have h := rowModel_dualSkewEnergy_phi_zero (lambda := 1 / 2) (by norm_num)
    norm_num at h ⊢
    convert h using 1
    ring

/-- The exact small-mass source-window nonvanishing theorem is inhabited on the
actual period-four square-ice orbit, with no nonzero-mode hypothesis added. -/
theorem rowModel_half_positive_sourceWindow :
    (0 < ∑ q ∈ lowFrequencyWindow (n := 4) (1 / 2),
        sourceSpectralWeight rowModel (by norm_num : (0 : ℝ) < 1 / 2) q
          (rowModel.phi 0)) ∨
      ∃ j : ℕ, 0 < ∑ q ∈ dyadicFrequencyBand (n := 4) (1 / 2) j,
        sourceSpectralWeight rowModel (by norm_num : (0 : ℝ) < 1 / 2) q
          (rowModel.phi 0) :=
  rowModel_exists_positive_sourceWindow_phi_zero
    (lambda := 1 / 2) (by norm_num)

/-- At mass `1/2`, the actual full response has the same explicit positive and
finite bounds; the proof's positivity of both physical norms is nonvacuous. -/
theorem rowModel_half_massiveResponse_bounded :
    let p := ‖rowModel.phi 0‖ ^ 2
    let b := ‖rowModel.skewPart (rowModel.phi 0)‖ ^ 2
    2 * p ^ 2 / (4 * p + b) ≤
        rowModel.massiveResponse (by norm_num : (0 : ℝ) < 1 / 2)
          (rowModel.phi 0) ∧
      rowModel.massiveResponse (by norm_num : (0 : ℝ) < 1 / 2)
          (rowModel.phi 0) ≤ 2 * p :=
  rowModel_massiveResponse_bounded_phi_zero
    (lambda := 1 / 2) (by norm_num) (by norm_num)

#print axioms rowModel_half_exact_energies
#print axioms rowModel_half_positive_sourceWindow
#print axioms rowModel_half_massiveResponse_bounded

end SquareIce.Analysis.RowBandSmallMassSpectrumClient
