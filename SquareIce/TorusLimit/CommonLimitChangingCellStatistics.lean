/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.CommonLawNativeRealization
import SquareIce.InfiniteVolume.NativeO3QmomFourth
import SquareIce.Components.ActualSameScaleCrossingBridge

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option autoImplicit false

/-!
# Fair changing-cell statistics on the common intended limit

This module joins two existing results on one and the same full-plane law.
The common rectangular realization supplies the corrected coherent sign law;
the actual Jordan cut-arm record supplies the canonical radius finiteness
field.  The same field is used in the fair-phase `celiso` matrix and in the
stationary weighted primal/residual fourth-moment consumer below.

The aligned datum is `(p,s*p)`, where `s` is the fair inverse-flux scale at
the actual cutoff and square.  The resulting constant is independent of the
cutoff, square, mass, unit potential direction and extension point.  It may
depend on the fixed external geometric/statistical inputs and on `L`.  The
ordered-counter identification and ordered-path geometry remain explicit
inputs; cutoff contraction, mass-zero response and QIP are not asserted.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLimitChangingCellStatistics

open SquareIce SquareIce.Environment Components InfiniteVolume
open ComponentBandBridge ComponentNormalized ComponentConditionalOrthogonality
open CoherentConsumer CumulativeFairResidual
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization
open SquareIce.TorusLimit SquareIce.EnvironmentCompact
open SquareIce.OrderedRectangleCrossings
open SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge
open InfiniteVolume.NativeO3QmomFourth
open InfiniteVolume.NativeO3EdgeExtension
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.PhaseAugmented
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoDuality SquareIce.CelisoReflection
open SquareIce.CelisoReflection.GridTranspose

noncomputable section

/-- Full fair `celiso` and the stationary fourth-moment line of `qmom`, on
one common intended limit and with one canonical radius finiteness field.

The inputs beyond the common rectangular/entropy realization are its actual
cut-arm record, the literal ordered-counter identification, the ordered-path
geometry needed by the native crossing bridge, and the fixed scale-envelope
constant `L`. All three square symmetries and the corrected coherent sign law
are proved from the common realization rather than added as premises. -/
theorem commonLimit_fairAligned_changingCell_statistics
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r)
    (hZ : ∀ (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4),
      A.Z ω x t d = actualOrderedCrossingZ ω x t d)
    (hpaths : ∀ (ω : Environment) (x : Lattice) (t : ℝ), 32 ≤ t →
      ∃ (d : Fin 4) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
        HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d sign
          (sourceSameScaleCount (normalizedHeight ω) x t))
    (L : ℝ) (hL : 0 ≤ L) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
    ∃ C : ℝ, 0 < C ∧ ∀ (Ncut : ℕ) {Ncell : ℕ} (hNcell : 0 < Ncell)
      (ν : ℝ) (hν : 0 < ν) (_hν1 : 1 ≤ ν)
      (p : EuclideanSpace ℝ (Fin 2)) (_hp : ‖p‖ ^ 2 = 1) (x : Lattice),
      let G := cumulativeAugmentedFaceField E.model
        (actualOddFiniteField E.model A R) Ncut
      let M := fairPhaseMeanCellMatrix E.model G hNcell ν hν
      let s := RawCumulativeMeanCellCorrection.meanCellInverseFlux M
      let d := RawCumulativeMeanCellCorrection.meanCellDefect M
      (Ncut + 1 : ℝ) ≤ L * s ^ 2 →
        (0 ≤ d ∧ 0 < RawCumulativeMeanCellCorrection.meanCellQQ00 M ∧ ν ≤ s ∧
          M = CelisoDuality.AESaturatedSameField.fixedBandCelisoDiagonal s d) ∧
        (((∫ a, augmentedLocalEdgeValue G (squareRect Ncell hNcell)
            (fun g => nativePrimalField (squareRect Ncell hNcell) g
              (FiniteCell.pair p (s • p))) 0 a x ^ 4
            ∂(law E.model).prod (offsetLaw (squareRect Ncell hNcell))) +
          (∫ a, augmentedLocalEdgeValue G (squareRect Ncell hNcell)
            (fun g => nativePrimalField (squareRect Ncell hNcell) g
              (FiniteCell.pair p (s • p))) 1 a x ^ 4
            ∂(law E.model).prod (offsetLaw (squareRect Ncell hNcell)))) +
         ((∫ a, augmentedLocalEdgeValue G (squareRect Ncell hNcell)
            (fun g => nativeResidualField (squareRect Ncell hNcell) g
              (FiniteCell.pair p (s • p))) 0 a x ^ 4
            ∂(law E.model).prod (offsetLaw (squareRect Ncell hNcell))) +
          (∫ a, augmentedLocalEdgeValue G (squareRect Ncell hNcell)
            (fun g => nativeResidualField (squareRect Ncell hNcell) g
              (FiniteCell.pair p (s • p))) 1 a x ^ 4
            ∂(law E.model).prod (offsetLaw (squareRect Ncell hNcell))))) ≤
          C * (Ncell : ℝ) ^ 2 * s ^ 8 := by
  dsimp only
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
  obtain ⟨_hraw, _hbal, _hzero, _hflip, hE3, _hfinite, _hAE,
    _hcov, _hcrossSign, _hsign⟩ :=
      commonLimit_nativeRealization_of_actualJordanCutArmTails H U A hK
  let CROSS := actualSameScaleCrossingInterface_of_ordered_paths E.model A hZ hpaths
  obtain ⟨C, hC, hstat⟩ := exists_nativeQmomExtendedPrimalResidual_fourth_bound
    E.model A R CROSS hE3 L hL
  refine ⟨C, hC, ?_⟩
  intro Ncut Ncell hNcell ν hν hν1 p hp x hscale
  let hfinite := actualOddFiniteField E.model A R
  let G := cumulativeAugmentedFaceField E.model hfinite Ncut
  let M := fairPhaseMeanCellMatrix E.model G hNcell ν hν
  let s := RawCumulativeMeanCellCorrection.meanCellInverseFlux M
  let d := RawCumulativeMeanCellCorrection.meanCellDefect M
  let Ucell := squareRect Ncell hNcell
  let P := FiniteCell.pair p (s • p)
  obtain ⟨hd, hqq, hνs, hM⟩ := cumulativeNormalized_fairMeanCellMatrix_celiso
    E.model hfinite E.measurePreserving_reflect E.measurePreserving_transpose
      E.measurePreserving_reverse Ncut hNcell ν hν
  have hs : 1 ≤ s := hν1.trans hνs
  have hs0 : 0 < s := by linarith
  have hpnorm : ‖p‖ = 1 := by nlinarith [norm_nonneg p]
  have hp2 : ‖WithLp.fst P‖ ≤ 2 := by
    change ‖p‖ ≤ 2
    rw [hpnorm]
    norm_num
  have hq2 : ‖WithLp.snd P‖ ≤ 2 * s := by
    change ‖s • p‖ ≤ 2 * s
    rw [norm_smul, hpnorm, mul_one, Real.norm_eq_abs, abs_of_pos hs0]
    linarith
  have hb := hstat Ncut Ucell P s x rfl hs hscale hp2 hq2
  refine ⟨⟨hd, hqq, hνs, hM⟩, ?_⟩
  simpa only [E, R, hfinite, G, M, s, Ucell, P, squareRect] using hb

end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLimitChangingCellStatistics
