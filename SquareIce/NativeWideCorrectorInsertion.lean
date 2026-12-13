/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.HeightSpectrum.CumulativeQaddUpper
import SquareIce.Components.Residuals.ConstantShear
import SquareIce.Components.Residuals.CumulativeChangingCellProtection
import SquareIce.Components.CellSymmetry.RawCumulativeMeanCellCorrection

set_option maxHeartbeats 800000
set_option autoImplicit false
set_option warningAsError true

/-!
# Native corrector insertion for the wide changing-cell comparison

This file constructs the microscopic cell competitor used in the proof of
`lem:celwide.correctors`. The old cell minimizer supplies both its potential
corrector and its flux corrector. The added stream is applied to the whole
new potential field, including the old corrector. The solenoidal projection
correction is therefore retained explicitly rather than discarded.

All results are pointwise statements on the actual weighted rectangular cell.
There are no probability, isotropy, covariance, or scale hypotheses.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation

noncomputable section

/-- The zero-boundary part of the old minimizing potential field. -/
def oldCorrectorGradient (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) : Rect.EdgeField U :=
  localGradient U ν hν g P - datumConstant U (WithLp.fst P)

/-- The primal part of the macroscopic trial minus its cell datum. -/
def macroPrimalDefect (U : Rect) (P : Datum2)
    (F : Rect.EdgeField U) : Rect.EdgeField U :=
  F - datumConstant U (WithLp.fst P)

/-- The dual part of the macroscopic trial minus its cell datum. -/
def macroDualDefect (U : Rect) (P : Datum2)
    (J : Rect.EdgeField U) : Rect.EdgeField U :=
  J - datumConstant U (WithLp.snd P)

/-- The complete potential field obtained by inserting the old cell
corrector into the macroscopic trial. -/
def insertedPrimal (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2)
    (F : Rect.EdgeField U) : Rect.EdgeField U :=
  F + oldCorrectorGradient U ν hν g P

/-- The exact solenoidal correction to the old minimizing flux. -/
def insertedSolenoidalCorrection (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : Rect.Face U → ℝ) (P : Datum2) : Rect.EdgeField U :=
  solenoidalCorrection (Rect.pot U) (Rect.streamOperator U ψ)
    (oldCorrectorGradient U ν hν g P)

/-- The complete flux field after old-corrector insertion. -/
def insertedDual (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : Rect.Face U → ℝ) (P : Datum2)
    (J : Rect.EdgeField U) : Rect.EdgeField U :=
  localFlux U ν hν g P + macroDualDefect U P J +
    insertedSolenoidalCorrection U ν hν g ψ P

/-- The non-projected residual defect of the macroscopic trial. The added
stream acts on `F`, while the old stream acts on `F-p`. -/
def macroResidualDefect (U : Rect) (g ψ : Rect.Face U → ℝ)
    (P : Datum2) (F J : Rect.EdgeField U) : Rect.EdgeField U :=
  J - Rect.streamOperator U ψ F - datumConstant U (WithLp.snd P) -
    Rect.streamOperator U g (macroPrimalDefect U P F)

/-- The projected stream increment acting on the old cell corrector. -/
def projectedCorrectorDefect (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : Rect.Face U → ℝ) (P : Datum2) : Rect.EdgeField U :=
  (Rect.pot U).starProjection
    (Rect.streamOperator U ψ (oldCorrectorGradient U ν hν g P))

/-- Exact residual after corrector insertion. In the manuscript's notation,
the right side is the old unscaled residual plus `E_Q-D_Q`, before their
`ν⁻¹/²` normalization. -/
theorem insertedDual_sub_stream_insertedPrimal
    (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : Rect.Face U → ℝ) (P : Datum2)
    (F J : Rect.EdgeField U) :
    insertedDual U ν hν g ψ P J -
        Rect.streamOperator U (fun x => g x + ψ x)
          (insertedPrimal U ν hν g P F) =
      (localFlux U ν hν g P -
        Rect.streamOperator U g (localGradient U ν hν g P)) +
      macroResidualDefect U g ψ P F J -
      projectedCorrectorDefect U ν hν g ψ P := by
  rw [Rect.streamOperator_add]
  simp only [insertedDual, insertedPrimal, insertedSolenoidalCorrection,
    solenoidalCorrection, macroResidualDefect, projectedCorrectorDefect,
    oldCorrectorGradient, macroPrimalDefect, macroDualDefect,
    LinearMap.add_apply, map_add, map_sub]
  abel

/-- The old potential corrector is genuinely zero-boundary. -/
theorem oldCorrectorGradient_mem_potZero (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) :
    oldCorrectorGradient U ν hν g P ∈ Rect.potZero U := by
  refine ⟨localPotential U ν hν g P, ?_⟩
  unfold oldCorrectorGradient localGradient
  rw [gradient_localPotential U ν hν g P]
  abel

/-- The inserted primal variation is admissible whenever the macroscopic
primal variation is. -/
theorem insertedPrimal_sub_datum_mem_potZero
    (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) (F : Rect.EdgeField U)
    (hF : macroPrimalDefect U P F ∈ Rect.potZero U) :
    insertedPrimal U ν hν g P F - datumConstant U (WithLp.fst P) ∈
      Rect.potZero U := by
  have hu := oldCorrectorGradient_mem_potZero U ν hν g P
  have heq : insertedPrimal U ν hν g P F - datumConstant U (WithLp.fst P) =
      macroPrimalDefect U P F + oldCorrectorGradient U ν hν g P := by
    unfold insertedPrimal macroPrimalDefect
    abel
  rw [heq]
  exact (Rect.potZero U).add_mem hF hu

/-- The old minimizing flux minus its datum is zero-mean solenoidal. -/
theorem oldDual_sub_datum_mem_solZero (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g : Rect.Face U → ℝ) (P : Datum2) :
    localFlux U ν hν g P - datumConstant U (WithLp.snd P) ∈ Rect.solZero U := by
  have h := (localVariation_mem U ν hν g P).2
  change datumConstant U (WithLp.snd P) - localFlux U ν hν g P ∈
    Rect.solZero U at h
  simpa only [neg_sub] using (Rect.solZero U).neg_mem h

/-- The inserted dual variation is admissible whenever the macroscopic dual
variation is. Both the old flux corrector and the projected stream increment
are retained. -/
theorem insertedDual_sub_datum_mem_solZero
    (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : Rect.Face U → ℝ) (P : Datum2) (J : Rect.EdgeField U)
    (hJ : macroDualDefect U P J ∈ Rect.solZero U) :
    insertedDual U ν hν g ψ P J - datumConstant U (WithLp.snd P) ∈
      Rect.solZero U := by
  have hold := oldDual_sub_datum_mem_solZero U ν hν g P
  have hcorr : insertedSolenoidalCorrection U ν hν g ψ P ∈ Rect.solZero U := by
    exact solenoidalCorrection_mem (Rect.pot U) (Rect.streamOperator U ψ)
      (oldCorrectorGradient U ν hν g P)
  have heq : insertedDual U ν hν g ψ P J - datumConstant U (WithLp.snd P) =
      (localFlux U ν hν g P - datumConstant U (WithLp.snd P)) +
        macroDualDefect U P J + insertedSolenoidalCorrection U ν hν g ψ P := by
    unfold insertedDual macroDualDefect
    abel
  rw [heq]
  exact (Rect.solZero U).add_mem ((Rect.solZero U).add_mem hold hJ) hcorr

/-- **Native microscopic corrector insertion.** The constructed pair is an
admissible competitor for the actual new-stream cell problem. Consequently
its energy bounds the new coarse quadratic, with no omitted projection term. -/
theorem cellCoarse_le_insertedCompetitorEnergy
    (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : Rect.Face U → ℝ) (P : Datum2)
    (F J : Rect.EdgeField U)
    (hF : macroPrimalDefect U P F ∈ Rect.potZero U)
    (hJ : macroDualDefect U P J ∈ Rect.solZero U) :
    inner ℝ P (CelisoDuality.cellCoarse U (fun x => g x + ψ x) ν hν P) ≤
      streamEnergy ν (Rect.streamOperator U (fun x => g x + ψ x))
        (FiniteCell.pair (insertedPrimal U ν hν g P F)
          (insertedDual U ν hν g ψ P J)) := by
  let v : FiniteCell.PairSpace (Rect.EdgeField U) := FiniteCell.pair
    (insertedPrimal U ν hν g P F - datumConstant U (WithLp.fst P))
    (insertedDual U ν hν g ψ P J - datumConstant U (WithLp.snd P))
  have hv : v ∈ pairSubspace (Rect.potZero U) (Rect.solZero U) := by
    change insertedPrimal U ν hν g P F - datumConstant U (WithLp.fst P) ∈
        Rect.potZero U ∧
      insertedDual U ν hν g ψ P J - datumConstant U (WithLp.snd P) ∈
        Rect.solZero U
    exact ⟨insertedPrimal_sub_datum_mem_potZero U ν hν g P F hF,
      insertedDual_sub_datum_mem_solZero U ν hν g ψ P J hJ⟩
  have hle := primalMinimizer_energy_le ν hν
    (Rect.streamOperator U (fun x => g x + ψ x)) (datumConstant U)
    (Rect.potZero U) (Rect.solZero U) P v hv
  rw [← coarseOperator_energy ν hν] at hle
  have hpair : constantMap (datumConstant U) P + v =
      FiniteCell.pair (insertedPrimal U ν hν g P F)
        (insertedDual U ν hν g ψ P J) := by
    apply FiniteCell.pair_ext
    · change datumConstant U (WithLp.fst P) +
        (insertedPrimal U ν hν g P F - datumConstant U (WithLp.fst P)) =
          insertedPrimal U ν hν g P F
      abel
    · change datumConstant U (WithLp.snd P) +
        (insertedDual U ν hν g ψ P J - datumConstant U (WithLp.snd P)) =
          insertedDual U ν hν g ψ P J
      abel
  rw [hpair] at hle
  exact hle

end

end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion

namespace SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion

open SquareIce Components InfiniteVolume
open SquareIce.ComponentBandBridge
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.Perturbation
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativeQaddUpper
open SquareIce.CelisoReflection.AEObservableResponse

noncomputable section

/-- Projection of the added stream on the old corrector is norm-contractive. -/
theorem projectedCorrectorDefect_norm_le
    (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : Rect.Face U → ℝ) (P : Datum2) :
    ‖projectedCorrectorDefect U ν hν g ψ P‖ ≤
      ‖Rect.streamOperator U ψ (oldCorrectorGradient U ν hν g P)‖ := by
  exact (Rect.pot U).norm_starProjection_apply_le _

/-- Exact energy of the inserted competitor. The first two defect terms are
primal, the last two are dual. In particular the old/macro and old/projected
inner products are retained with their signs and normalizations. -/
theorem streamEnergy_insertedCompetitor_eq
    (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (g ψ : Rect.Face U → ℝ) (P : Datum2)
    (F J : Rect.EdgeField U) :
    streamEnergy ν (Rect.streamOperator U (fun x => g x + ψ x))
        (FiniteCell.pair (insertedPrimal U ν hν g P F)
          (insertedDual U ν hν g ψ P J)) =
      inner ℝ P (CelisoDuality.cellCoarse U g ν hν P) +
      (2 * ν * inner ℝ (localGradient U ν hν g P)
          (macroPrimalDefect U P F) +
        ν * ‖macroPrimalDefect U P F‖ ^ 2) +
      (2 * ν⁻¹ * inner ℝ
          (localFlux U ν hν g P -
            Rect.streamOperator U g (localGradient U ν hν g P))
          (macroResidualDefect U g ψ P F J -
            projectedCorrectorDefect U ν hν g ψ P) +
        ν⁻¹ * ‖macroResidualDefect U g ψ P F J -
          projectedCorrectorDefect U ν hν g ψ P‖ ^ 2) := by
  have hold := coarseOperator_energy ν hν (Rect.streamOperator U g)
    (datumConstant U) (Rect.potZero U) (Rect.solZero U) P
  change inner ℝ P (CelisoDuality.cellCoarse U g ν hν P) =
    ν * ‖localGradient U ν hν g P‖ ^ 2 + ν⁻¹ *
      ‖localFlux U ν hν g P -
        Rect.streamOperator U g (localGradient U ν hν g P)‖ ^ 2 at hold
  have hp : insertedPrimal U ν hν g P F =
      localGradient U ν hν g P + macroPrimalDefect U P F := by
    unfold insertedPrimal oldCorrectorGradient macroPrimalDefect
    abel
  have hr := insertedDual_sub_stream_insertedPrimal U ν hν g ψ P F J
  have hr' : insertedDual U ν hν g ψ P J -
      Rect.streamOperator U (fun x => g x + ψ x) (insertedPrimal U ν hν g P F) =
      (localFlux U ν hν g P -
        Rect.streamOperator U g (localGradient U ν hν g P)) +
        (macroResidualDefect U g ψ P F J -
          projectedCorrectorDefect U ν hν g ψ P) := by
    rw [hr]
    abel
  change ν * ‖insertedPrimal U ν hν g P F‖ ^ 2 + ν⁻¹ *
    ‖insertedDual U ν hν g ψ P J -
      Rect.streamOperator U (fun x => g x + ψ x)
        (insertedPrimal U ν hν g P F)‖ ^ 2 = _
  rw [hr', hp, norm_add_sq_real, norm_add_sq_real]
  linear_combination -hold

/-- The literal face field contributed between two native cumulative cutoffs.
No constancy or protective-event hypothesis is imposed. -/
def cumulativeIntervalFaceData
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ω : Environment) : Rect.Face U → ℝ :=
  cellFaceData U θ x
    (fun y => cumulativeIntervalPhaseValue D hfinite M N σ y ω)

/-- Exact cutoff subtraction on an arbitrary native cell. This is the full
nonconstant interval field used by the wide comparison, not its event-wise
constant approximation. -/
theorem cellFaceData_cumulativeNormalized_eq_old_add_interval
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ω : Environment) :
    cellFaceData U θ x
        (fun y => cumulativeNormalizedPhaseObservable D hfinite N σ y ω) =
      cellFaceData U θ x
        (fun y => cumulativeNormalizedPhaseObservable D hfinite M σ y ω) +
      cumulativeIntervalFaceData D hfinite M N σ U θ x ω := by
  funext f
  let y : Lattice := cellAnchor U θ x + ((f.1.val : ℤ), (f.2.val : ℤ))
  have hb := cumulativeBandValue_eq_sum D hfinite hMN σ ω y
  change (cumulativeNormalizedPhaseField D hfinite N).toFun σ ω y =
    (cumulativeNormalizedPhaseField D hfinite M).toFun σ ω y +
      ∑ n ∈ Finset.Ico (M + 1) (N + 1),
        normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ y ω
  linarith

/-- The insertion competitor bounds the actual new-cutoff native observable.
The left side is exactly `observableCoarse` at level `N`; the competitor uses
the old minimizer at level `M` and every face of the signed interval field. -/
theorem cumulativeNormalized_observableCoarse_le_insertedCompetitorEnergy
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {M N : ℕ} (hMN : M ≤ N) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (x : Lattice) (ω : Environment) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (F J : Rect.EdgeField U)
    (hF : macroPrimalDefect U P F ∈ Rect.potZero U)
    (hJ : macroDualDefect U P J ∈ Rect.solZero U) :
    let g := cellFaceData U θ x
      (fun y => cumulativeNormalizedPhaseObservable D hfinite M σ y ω)
    let ψ := cumulativeIntervalFaceData D hfinite M N σ U θ x ω
    inner ℝ P (observableCoarse (cumulativeNormalizedPhaseObservable D hfinite N σ)
        U ν hν θ x ω P) ≤
      streamEnergy ν (Rect.streamOperator U (fun f => g f + ψ f))
        (FiniteCell.pair (insertedPrimal U ν hν g P F)
          (insertedDual U ν hν g ψ P J)) := by
  dsimp only
  change inner ℝ P (CelisoDuality.cellCoarse U
    (cellFaceData U θ x
      (fun y => cumulativeNormalizedPhaseObservable D hfinite N σ y ω)) ν hν P) ≤ _
  rw [cellFaceData_cumulativeNormalized_eq_old_add_interval D hfinite hMN σ U θ x ω]
  exact cellCoarse_le_insertedCompetitorEnergy U ν hν _ _ P F J hF hJ

end

end SquareIce.CelisoDuality.AEChangingCellResidual.WideCorrectorInsertion
