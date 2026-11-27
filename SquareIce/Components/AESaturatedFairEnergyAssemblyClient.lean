/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AESaturatedFairEnergyAssembly
import SquareIce.Components.AESaturatedFairPhysicalClient

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Nonzero finite-orbit client of the full massive assembly

The carrier is the actual dihedral/reversal-augmented finite-orbit law and the
band is its saturated all-odd level-zero band.  The common-scale mass is
`lambda = (4*s²)⁻¹` on a two-by-two cell.  No constant test field, `d ≤ 1`,
positive-defect, changing-scale, or physical-response premise is introduced.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.CelisoDuality.AEChangingCellResidual.FullMassiveAssembly.Client

open InfiniteVolume ComponentBandBridge Components TorusLimit FiniteOrbitExample
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralClient
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoDuality.AEChangingCellResidual.LocalMass
open SquareIce.CelisoDuality.AESaturatedFairLocalMass
open SquareIce.CelisoDuality.AESaturatedFairPhysical
open SquareIce.CelisoDuality.AESaturatedFairMeanCell
  (fairLocalEnergy fairLocalDifference)
open SquareIce.CelisoDuality.AEChangingCellResidual.FullMassiveAssembly

noncomputable section

/-- A nonempty native client on the original phase-augmented carrier.  The
identity retains current, seam and transverse terms, the estimate retains both
Cauchy radicands, and the actual source/minimizer data are proved nonzero. -/
theorem symmetricBand_zero_fullMassiveAssembly_client
    (i : Fin 2) (x : Lattice) :
    let B := symmetricBand 0
    let hN : 0 < 2 := by norm_num
    let ν : ℝ := 1
    let hν : 0 < ν := by dsimp [ν]; norm_num
    let s := fairSbar B hN ν hν
    let d := fairDefect B hN ν hν
    let p := ![AEObservableResponse.e0, AEObservableResponse.e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect 2 hN
    let A := augmentedPhaseJointCellDataMap B U 0
    let μ := (law symmetricModel).prod (offsetLaw U)
    let lambda := (4 * s ^ 2)⁻¹
    Nonempty OddFaceIndex ∧
    (∀ j : OddFaceIndex, ∀ᵐ ω ∂symmetricModel.π, FiniteComponentAt j.1 ω) ∧
    B.IsSeedSaturated ∧
    0 < ∫ ω, (actualBand.value seed ω) ^ 2 ∂symmetricModel.π ∧
    0 < fairLocalEnergy B hN ν hν P ∧
    0 < s ∧ 0 ≤ d ∧ 1 ≤ s ∧
    0 < lambda ∧ lambda * (2 : ℝ) ^ 2 * s ^ 2 = 1 ∧
    augmentedResidualFullSq B U ν hν P x =
      2 * localDifferenceMoment U A μ ν hν P ∧
    cellMassivePrimalMoment U A μ ν hν P lambda +
        ν * augmentedResidualCurrentSq B U ν hν P x =
      2 * lambda * cellPotentialMoment U A μ ν hν P + (s - ν) +
        5 * s * d / 4 +
        (1 / 2 : ℝ) * localPolarizationMoment U A μ ν hν P -
        ν * augmentedResidualSeamSq B U ν hν P x -
        ν * augmentedResidualTransverseSq B U ν hν P ∧
    |(cellMassivePrimalMoment U A μ ν hν P lambda +
          ν * augmentedResidualFullSq B U ν hν P x) -
        (2 * lambda * cellPotentialMoment U A μ ν hν P + (s - ν) +
          5 * s * d / 4)| ≤
      (1 / 2 : ℝ) * (Real.sqrt (s * d / 2) * Real.sqrt (4 * s + s * d / 2)) ∧
    0 < 4 * s + s * d / 2 := by
  dsimp only
  have hsat := symmetricBand_isSeedSaturated 0
  have hreflect := measurePreserving_reflect_symmetricModel
  have htrans := measurePreserving_transpose_symmetricModel
  have hrev := measurePreserving_reverse_symmetricModel
  have hspos := fairSbar_pos (symmetricBand 0) hreflect htrans
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have hs1 : 1 ≤ fairSbar (symmetricBand 0) (show (0 : ℕ) < 2 by norm_num)
      1 (by norm_num) := by
    exact nu_le_fairSbar (symmetricBand 0) hreflect htrans
      (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have hd := fairDefect_nonneg (symmetricBand 0) hsat hreflect htrans
    (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)
  have he := fairLocalEnergy_pair_axis_fairSbar_pos (symmetricBand 0)
    hsat hreflect htrans hrev (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) i
  have hlambda : 0 < (4 * (fairSbar (symmetricBand 0)
      (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)) ^ 2)⁻¹ := by
    positivity
  have hscale : (4 * (fairSbar (symmetricBand 0)
        (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)) ^ 2)⁻¹ *
      (2 : ℝ) ^ 2 * (fairSbar (symmetricBand 0)
        (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num)) ^ 2 = 1 := by
    have hs0 : fairSbar (symmetricBand 0) (show (0 : ℕ) < 2 by norm_num)
        1 (by norm_num) ≠ 0 := ne_of_gt hspos
    field_simp [hs0]
    ring
  have hdouble := augmentedResidualFullSq_eq_two_mul_localDifferenceMoment
    (symmetricBand 0) hsat (squareRect 2 (by norm_num)) 1 (by norm_num)
    (FiniteCell.pair (![AEObservableResponse.e0, AEObservableResponse.e1] i)
      (fairSbar (symmetricBand 0) (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) •
        ![AEObservableResponse.e0, AEObservableResponse.e1] i)) x
  have hcurrent := fairMatched_massivePrimal_add_current_eq (symmetricBand 0)
    hsat hreflect htrans hrev (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) i x
    ((4 * (fairSbar (symmetricBand 0) (show (0 : ℕ) < 2 by norm_num)
      1 (by norm_num)) ^ 2)⁻¹)
  have hbound := abs_fairMatched_massivePrimal_add_fullResidual_sub_le
    (symmetricBand 0) hsat hreflect htrans hrev (show (0 : ℕ) < 2 by norm_num)
    1 (by norm_num) i x
    ((4 * (fairSbar (symmetricBand 0) (show (0 : ℕ) < 2 by norm_num)
      1 (by norm_num)) ^ 2)⁻¹)
  dsimp only at hcurrent hbound
  refine ⟨(show Nonempty OddFaceIndex from
      ⟨⟨(1, 0), by norm_num [OddFace, Int.odd_iff]⟩⟩),
    symmetricOddFiniteField, hsat, augmented_actualBand_source_second_moment_pos,
    he, hspos, hd, hs1, hlambda, hscale, hdouble, hcurrent, hbound, ?_⟩
  have hsd : 0 ≤ fairSbar (symmetricBand 0) (show (0 : ℕ) < 2 by norm_num)
      1 (by norm_num) * fairDefect (symmetricBand 0)
        (show (0 : ℕ) < 2 by norm_num) 1 (by norm_num) :=
    mul_nonneg hspos.le hd
  nlinarith

end

end SquareIce.CelisoDuality.AEChangingCellResidual.FullMassiveAssembly.Client
