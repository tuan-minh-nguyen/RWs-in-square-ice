/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.CumulativeChangingCellProtection
import SquareIce.Components.AEChangingCellResidualConstantShear
import SquareIce.Components.ComponentNormalizedProtectiveTail
import SquareIce.Components.RawCumulativeMeanCellCorrection
import SquareIce.Analysis.HeightSpectrum.CumulativeQaddUpper

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Exact changing-cutoff cell gauge on native protective events

On one fixed phase, offset and cell anchor, consider the event that every
one-copy band added between two genuine cumulative cutoffs has the same
component potential at every face of that cell as at its anchor. The added
cumulative field is then one random constant on the cell. The exact
constant-height gauge consequently identifies the new-cutoff coarse response
with the old-cutoff response at the sheared datum. Polarization retains both
the term linear in that constant and its quadratic potential-only term.

This is a pointwise geometric covariance statement. It supplies neither the
protective-event probability, centered conditional signs, a moment estimate,
nor changing-cell contraction.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.CumulativeChangingCellGauge

open SquareIce Components InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.Analysis.CumulativeQaddUpper
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open SquareIce.CelisoDuality.AEChangingCellResidual.ConstantShear
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.CelisoReflection.AEObservableResponse
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation FiniteCell.ConstantStreamResponse FiniteCell.CellIsotropy

noncomputable section

/-- On the cell-constant event, changing the actual cumulative cutoff adds
precisely the anchor value of the signed cutoff interval to every cell face. -/
theorem cellFaceData_cumulativeNormalized_twoCutoffs_of_cellConstant
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) {ω : Environment}
    (hω : CumulativeCellConstantBetween D hfinite M N σ U θ x ω) :
    cellFaceData U θ x
        (fun y => cumulativeNormalizedPhaseObservable D hfinite N σ y ω) =
      cellFaceData U θ x
        (fun y => cumulativeNormalizedPhaseObservable D hfinite M σ y ω) +
      (fun _ => cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω) := by
  funext f
  let y : Lattice := cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ))
  let z : Lattice := cellAnchor U θ x
  have hb := cumulativeBandValue_eq_sum D hfinite hMN σ ω y
  have hc : (∑ n ∈ Finset.Ico (M + 1) (N + 1),
      normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ y ω) =
      cumulativeIntervalPhaseValue D hfinite M N σ z ω := by
    unfold cumulativeIntervalPhaseValue
    apply Finset.sum_congr rfl
    intro n hn
    exact normalizedPhaseValue_eq_of_phaseShellConstantBetween
      (AEActualBandData.dyadicBand D hfinite n) (hω n hn f)
  change (cumulativeNormalizedPhaseField D hfinite N).toFun σ ω y =
    (cumulativeNormalizedPhaseField D hfinite M).toFun σ ω y +
      cumulativeIntervalPhaseValue D hfinite M N σ z ω
  rw [← hc]
  linarith [hb]

/-- The potential-only datum generating the constant-height shear. -/
def potentialShearDatum (P : Datum2) : Datum2 :=
  FiniteCell.pair 0
    (vectorOf (constantData 1 (planeOf (WithLp.fst P))))

/-- Affine expansion of the exact shear in its constant height. -/
theorem shearDatum_eq_sub_smul_potentialShearDatum (c : ℝ) (P : Datum2) :
    shearDatum c P = P - c • potentialShearDatum P := by
  apply pair_ext
  · simp [shearDatum, potentialShearDatum]
  · apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;>
      simp [shearDatum, potentialShearDatum, vectorOf, planeOf, constantData] <;> ring

/-- Full polarization of a sheared coarse response. The cross term uses the
actual symmetric coarse operator and the quadratic term is evaluated on the
potential-only shear datum. -/
theorem observableCoarse_shearDatum_quadratic
    (H : FaceObservable) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (θ : GridOffset U) (x : Lattice) (ω : Environment) (c : ℝ) (P : Datum2) :
    inner ℝ (shearDatum c P)
        (observableCoarse H U ν hν θ x ω (shearDatum c P)) =
      inner ℝ P (observableCoarse H U ν hν θ x ω P) -
        2 * c * inner ℝ (potentialShearDatum P)
          (observableCoarse H U ν hν θ x ω P) +
        c ^ 2 * inner ℝ (potentialShearDatum P)
          (observableCoarse H U ν hν θ x ω (potentialShearDatum P)) := by
  let A := observableCoarse H U ν hν θ x ω
  let J := potentialShearDatum P
  have hsymm : inner ℝ J (A P) = inner ℝ P (A J) := by
    calc
      inner ℝ J (A P) = inner ℝ (A P) J := real_inner_comm _ _
      _ = inner ℝ P (A J) := by
        exact coarseOperator_isSymmetric ν hν
          (Rect.streamOperator U (cellFaceData U θ x (fun y => H y ω)))
          (datumConstant U) (Rect.potZero U) (Rect.solZero U) P J
  rw [shearDatum_eq_sub_smul_potentialShearDatum]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [← hsymm]
  ring

/-- **Changing-cutoff cell covariance.** On the native cell-constant event,
the new-cutoff response expands into the old-cutoff response, its exact linear
gauge covariance and the quadratic potential-only term. -/
theorem cumulativeNormalized_observableCoarse_twoCutoffs_of_cellConstant
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) {ω : Environment}
    (hω : CumulativeCellConstantBetween D hfinite M N σ U θ x ω)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    let c := cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω
    inner ℝ P (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite N σ)
        U ν hν θ x ω P) =
      inner ℝ P (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
        U ν hν θ x ω P) -
      2 * c * inner ℝ (potentialShearDatum P)
        (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
          U ν hν θ x ω P) +
      c ^ 2 * inner ℝ (potentialShearDatum P)
        (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
          U ν hν θ x ω (potentialShearDatum P)) := by
  dsimp only
  let c := cumulativeIntervalPhaseValue D hfinite M N σ (cellAnchor U θ x) ω
  have hdata := cellFaceData_cumulativeNormalized_twoCutoffs_of_cellConstant
    D hfinite hMN σ U θ x hω
  have hgauge :
      inner ℝ P (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite N σ)
          U ν hν θ x ω P) =
        inner ℝ (shearDatum c P)
          (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite M σ)
            U ν hν θ x ω (shearDatum c P)) := by
    unfold observableCoarse
    rw [hdata]
    exact cellCoarse_add_const_quadratic U
      (cellFaceData U θ x
        (fun y => cumulativeNormalizedPhaseObservable D hfinite M σ y ω))
      ν hν c P
  rw [hgauge]
  exact observableCoarse_shearDatum_quadratic
    (cumulativeNormalizedPhaseObservable D hfinite M σ) U ν hν θ x ω c P

end
end SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
