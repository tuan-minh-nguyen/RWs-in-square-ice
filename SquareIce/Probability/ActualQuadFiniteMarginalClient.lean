import SquareIce.Probability.ActualQuadFiniteMarginal
import SquareIce.Probability.DeepCellPhaseAveraging

set_option warningAsError true
set_option autoImplicit false

/-!
# Actual deep-cell client of the fixed-phase finite-marginal identity

The explicit deep-phase family supplies the strict-cell hypothesis.  Thus the
finite-volume identification is instantiated on the same reflected cells used
by deep phase averaging, rather than on an unrelated finite colouring model.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus
open SquareIce.TorusLimit SquareIce.TorusLimit.M7
open SquareIce.RaySpinka SquareIce.RaySpinka.QuadReflectedAlternating
open SquareIce.RaySpinka.QuadMaxEntropy
open SquareIce.RaySpinka.TranslatedLocalMixing
open SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.AlternatingBoundaryCount

namespace SquareIce.RaySpinka.ActualQuadFiniteMarginalClient

open SquareIce.RaySpinka.ActualQuadFiniteMarginal

noncomputable section

/-- At every explicitly constructed deep phase, the actual fixed-phase
four-source proper-colouring marginal is exactly the one-source signed law.
The parameters `a,b` index genuine residual offsets in the two axes. -/
theorem actual_deepPhase_fixedPhaseSignedBoxLaw_client {M N n : ℕ}
    (hM : 2 * n + 2 ≤ M) (hNn : N ≤ n)
    (a b : Fin (M - 2 * n - 1)) :
    fixedPhaseSignedBoxLaw M N (by omega : 0 < M) (0 : ℤ) (0 : ℤ)
        (deepPhaseCandidate M n ((0, 0), (a, b))) =
      sourceSignedProbability M N (0 : ℤ) (0 : ℤ)
        (deepPhaseCandidate M n ((0, 0), (a, b))) := by
  apply fixedPhaseSignedBoxLaw_eq_sourceSignedProbability
  apply deepCellGood_cellGood hNn
  have hg := deepPhaseCandidate_deepCellGood hM (0 : Fin 2) (0 : Fin 2) a b
  simpa using hg

/-- At any strict cell, the same actual proper-colouring marginal is the
literal ambient finite `FieldLaw` marginal.  This closes the finite-volume
dictionary without assuming local mixing, an infinite-volume limit, or
maximal-entropy uniqueness. -/
theorem actual_fixedPhaseSignedBoxLaw_eq_cellAmbientMarginal_client
    (M N : ℕ) (hM : 0 < M) (i j : ℤ) (p : Vertex (2 * M))
    (hg : CellGood M N i j p) :
    fixedPhaseSignedBoxLaw M N hM i j p =
      M7.FieldLaw.ambientMarginal
        ((extendedAlternatingColoringProbability
          (translateDomain (cellTranslate M i j p) (positiveSquare M))
          (translatedEvenColor_ne_translatedOddColor
            (by decide : (0 : ZMod 3) ≠ 1) (cellTranslate M i j p))).map
          measurable_subtype_coe.aemeasurable)
        (signedBox N (cellSign i) (cellSign j)) := by
  rw [fixedPhaseSignedBoxLaw_eq_sourceSignedProbability M N hM i j p hg]
  exact sourceSignedProbability_eq_cellAmbientMarginal M N i j p

end

end SquareIce.RaySpinka.ActualQuadFiniteMarginalClient
