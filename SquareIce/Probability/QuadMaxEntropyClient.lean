import SquareIce.Probability.QuadMaxEntropy

set_option warningAsError true
set_option autoImplicit false

/-!
# Concrete clients for the reflected-source and full-plane symmetry results

These examples exercise the actual declarations.  They do not assert maximal
entropy, full even-torus convergence, or `MaxEntropyColoringUniquenessInput`.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.QuadMaxEntropy.Client

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.RaySpinka.QuadReflectedAlternating

noncomputable section

/-- A nonvacuous phase has a whole unit observation box inside one strict cell. -/
theorem explicit_good_phase :
    GoodPhase 4 1 (goodPhaseCandidate 4 1 ((0, 0), (0, 0))) := by
  exact goodPhaseCandidate_good 4 1 (by norm_num) 0 0 0 0

/-- The counting lower bound is positive on that phase family. -/
theorem explicit_good_phase_count :
    16 ≤ (goodPhaseFinset 4 1 (by norm_num)).card := by
  have h := card_goodPhase_ge 4 1 (by norm_num)
  norm_num at h ⊢
  exact h

/-- Selected-source observation is used at an actual cell and alternating
source, rather than only at the level of signature types. -/
theorem explicit_cell_observation (f : QuadSources 4) :
    quadSignedObservation 4 1 (by norm_num) 0 0
        (goodPhaseCandidate 4 1 ((0, 0), (0, 0))) f =
      sourceSignedObservation 4 1 0 0
        (goodPhaseCandidate 4 1 ((0, 0), (0, 0)))
        (f (quadCellAt 0 0)) := by
  have hcell : CellGood 4 1 0 0 (goodPhaseCandidate 4 1 ((0, 0), (0, 0))) :=
    goodPhaseCandidate_cellGood 4 1 (by norm_num) 0 0 0 0
  exact quadSignedObservation_eq_source 4 1 (by norm_num) 0 0 _ hcell f

/-- The source marginal is literally the ambient marginal of the local-mixing
finite field on its signed finite box. -/
theorem explicit_ambient_marginal :
    sourceSignedProbability 4 1 0 0
        (goodPhaseCandidate 4 1 ((0, 0), (0, 0))) =
      M7.FieldLaw.ambientMarginal
        ((extendedAlternatingColoringProbability
          (translateDomain (cellTranslate 4 0 0
            (goodPhaseCandidate 4 1 ((0, 0), (0, 0)))) (positiveSquare 4))
          (translatedEvenColor_ne_translatedOddColor (by decide : (0 : ZMod 3) ≠ 1)
            (cellTranslate 4 0 0
              (goodPhaseCandidate 4 1 ((0, 0), (0, 0)))))).map
          measurable_subtype_coe.aemeasurable)
        (signedBox 1 (cellSign 0) (cellSign 0)) := by
  exact sourceSignedProbability_eq_cellAmbientMarginal 4 1 0 0 _

/-- A full-plane equivariance client on any actual large-diamond limit. -/
theorem largeDiamond_x_reflection_client {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    MeasurePreserving (axisSignColoring true false)
      (μ : Measure ProperColoring) μ := by
  exact measurePreserving_axisSignColoring_largeDiamondLimit true false hμ

/-- The simultaneous two-coordinate reflection is also covered. -/
theorem largeDiamond_xy_reflection_client {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    MeasurePreserving (axisSignColoring true true)
      (μ : Measure ProperColoring) μ := by
  exact measurePreserving_axisSignColoring_largeDiamondLimit true true hμ

end

end SquareIce.RaySpinka.QuadMaxEntropy.Client
