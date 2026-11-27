/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeSuccessorCellCorrector
import SquareIce.Analysis.CelisoCornerCounterexample
import SquareIce.Analysis.CellIsotropicFiniteTrial
import SquareIce.InfiniteVolume.NativeCumulativePhaseFourierClient

set_option maxHeartbeats 1600000

/-!
# Clients of the successor-cutoff corrector system

The first part instantiates the literal native normalized successor data law on
the sixteen-environment square-ice orbit at positive cutoff one. Its next band
happens to vanish there; this is not used as a nonvanishing example.

The second part is a deterministic cell client of the Euler interface, with old
height zero and new-band height `cornerHeight`. The certified `2×2` corner
minimizer proves that the actual corrector-gradient difference is nonzero. The
corner height is a test datum, not a claimed higher dyadic square-ice band.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.Client

open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.Client
open SquareIce.FiniteOrbitExample
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.CelisoCorner

noncomputable section

/-- A concrete native phase/environment/offset sample on the `2×2` cell. -/
def orbitCellSample : Ω × GridOffset cell22 :=
  ((sampleEnv goodOrbitSample, 0), 0)

/-- Literal positive-cutoff native successor identity on the actual orbit. -/
theorem orbit_successor_cellData
    (f : Rect.Face cell22) :
    cumulativeNormalizedPhaseCellFaceData FiniteOrbitExample.model orbitOddFiniteField 1
        cell22 orbitCellSample 0 f =
      cumulativeNormalizedPhaseCellFaceData FiniteOrbitExample.model orbitOddFiniteField 0
        cell22 orbitCellSample 0 f +
      normalizedPhaseCellFaceData
        (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 1)
        0 cell22 0 0 (sampleEnv goodOrbitSample) f := by
  exact cumulativeNormalizedPhaseCellFaceData_succ_apply
    FiniteOrbitExample.model orbitOddFiniteField 0 cell22 orbitCellSample 0 f

/-- The native level-one band used by the preceding client is explicitly zero
on every face of this orbit sample. This does not trivialize the separate
nonzero deterministic Euler client below. -/
theorem orbit_nextBand_cellData_eq_zero
    (f : Rect.Face cell22) :
    normalizedPhaseCellFaceData
      (AEActualBandData.dyadicBand FiniteOrbitExample.model orbitOddFiniteField 1)
      0 cell22 0 0 (sampleEnv goodOrbitSample) f = 0 := by
  unfold normalizedPhaseCellFaceData cellFaceData
  exact normalizedPhaseValue_dyadic_one_sampleEnv 0 goodOrbitSample _

/-- The actual native positive-cutoff old and new data coincide here by a
proved band evaluation, not by a successor-cutoff renaming. -/
theorem orbit_successor_cellData_eq_old
    (f : Rect.Face cell22) :
    cumulativeNormalizedPhaseCellFaceData FiniteOrbitExample.model orbitOddFiniteField 1
        cell22 orbitCellSample 0 f =
      cumulativeNormalizedPhaseCellFaceData FiniteOrbitExample.model orbitOddFiniteField 0
        cell22 orbitCellSample 0 f := by
  rw [orbit_successor_cellData, orbit_nextBand_cellData_eq_zero, add_zero]

/-- The potential datum used in the nonzero finite-cell client. -/
noncomputable abbrev cornerDatum : Datum2 := potentialDatum ![1, 0]

/-- The zero-height local minimizer is the constant datum. -/
lemma corner_old_minimizer :
    localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum =
      constantMap (datumConstant cell22) cornerDatum := by
  exact FiniteCell.CellIsotropy.grid_primalMinimizer_zero cell22 1 one_pos cornerDatum

/-- The nonzero corner-height local minimizer is the library's certified
candidate `pair p0F p0J`. -/
lemma corner_new_minimizer :
    localPrimalMinimizer cell22 1 one_pos cornerHeight cornerDatum = pair p0F p0J := by
  exact p0_minimizer.symm

lemma corner_old_localGradient :
    localGradient cell22 1 one_pos (fun _ => 0) cornerDatum =
      datumConstant cell22 (WithLp.fst cornerDatum) := by
  unfold localGradient
  rw [corner_old_minimizer]
  rfl

lemma corner_new_localGradient :
    localGradient cell22 1 one_pos cornerHeight cornerDatum = p0F := by
  unfold localGradient
  rw [corner_new_minimizer]
  rfl

lemma corner_localGradient_ne :
    localGradient cell22 1 one_pos cornerHeight cornerDatum ≠
      localGradient cell22 1 one_pos (fun _ => 0) cornerDatum := by
  rw [corner_new_localGradient, corner_old_localGradient]
  intro hgrad
  change p0F = Rect.constantField cell22 ![1, 0] at hgrad
  have he := congrFun hgrad (Sum.inl ((0 : Fin 2), (1 : Fin 3)))
  norm_num [p0F, mkEdge, Rect.constantField] at he

/-- The zero-boundary corrector-gradient difference is nonzero. In particular,
the Euler-system client does not merely instantiate a no-op field update. -/
theorem corner_dirichletGradient_difference_ne_zero :
    Rect.dirichletGradient cell22
      (localPotential cell22 1 one_pos cornerHeight cornerDatum -
        localPotential cell22 1 one_pos (fun _ => 0) cornerDatum) ≠ 0 := by
  rw [dirichletGradient_localPotential_sub]
  intro hzero
  exact corner_localGradient_ne (sub_eq_zero.mp hzero)

/-- The old and new minimizing pairs themselves differ; the proof is certified
by the corrector-gradient difference, not by an inferred component count. -/
theorem corner_minimizer_difference_ne_zero :
    localPrimalMinimizer cell22 1 one_pos cornerHeight cornerDatum -
      localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum ≠ 0 := by
  intro hzero
  apply corner_localGradient_ne
  exact congrArg WithLp.fst (sub_eq_zero.mp hzero)

/-- The exact corner Euler-system statement, factored out so that replaying
its conjunction with the nonzero certificates stays small. -/
def cornerEulerSystemStatement : Prop :=
  inner ℝ (FiniteCell.pair centralGradient (0 : Rect.EdgeField cell22))
    (cellOperator 1
      (Rect.streamOperator cell22 (fun _ => 0) + Rect.streamOperator cell22 cornerHeight)
      (localPrimalMinimizer cell22 1 one_pos (fun f => (0 : ℝ) + cornerHeight f)
          cornerDatum -
        localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum) +
      bandMinimizerSource 1 (Rect.streamOperator cell22 (fun _ => 0))
        (Rect.streamOperator cell22 cornerHeight)
        (localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum)) = 0

/-- The corner data satisfy the exact weak system with central-gradient test. -/
theorem corner_euler_system : cornerEulerSystemStatement := by
  have hv : FiniteCell.pair centralGradient (0 : Rect.EdgeField cell22) ∈
      pairSubspace (Rect.potZero cell22) (Rect.solZero cell22) := by
    exact ⟨centralGradient_mem_potZero, (Rect.solZero cell22).zero_mem⟩
  unfold cornerEulerSystemStatement
  exact localPrimalMinimizer_sub_euler_add_cellData
    cell22 1 one_pos (fun _ => 0) cornerHeight cornerDatum _ hv

/-- A nonzero compatible client of the exact weak Euler interface. The first
conjunct is the system itself; the second certifies nonzero corrector and the
third nonzero minimizing-pair difference. No normalized-band or statistical
claim is attached to this deterministic corner datum. -/
theorem corner_nonzero_successor_euler_client :
    cornerEulerSystemStatement ∧
    Rect.dirichletGradient cell22
      (localPotential cell22 1 one_pos cornerHeight cornerDatum -
        localPotential cell22 1 one_pos (fun _ => 0) cornerDatum) ≠ 0 ∧
    localPrimalMinimizer cell22 1 one_pos cornerHeight cornerDatum -
      localPrimalMinimizer cell22 1 one_pos (fun _ => 0) cornerDatum ≠ 0 :=
  ⟨corner_euler_system, corner_dirichletGradient_difference_ne_zero,
    corner_minimizer_difference_ne_zero⟩

end
end SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.Client
