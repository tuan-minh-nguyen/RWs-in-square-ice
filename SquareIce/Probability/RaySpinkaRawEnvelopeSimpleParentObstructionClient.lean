import SquareIce.Probability.RaySpinkaRawEnvelopeSimpleParentObstruction
import SquareIce.Probability.RaySpinkaRawEnvelopeObstructionClient

set_option warningAsError true

/-!
# Finite-uniform support for the simple-parent raw-envelope countermodel

The underlying height is the already published radius-sixteen alternating-
boundary sample. This client combines its nonzero finite-uniform mass with the
sharper simple-parent statement. It remains a bounded raw-catalogue obstruction,
not a counterexample to source-simple children or a source-process theorem.
-/

namespace SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.RawSimpleCoverObstruction
open SquareIce.RaySpinka.RawEnvelopeObstruction
open SquareIce.RaySpinka.RawEnvelopeObstruction.Client
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction
open LoopGeometry

noncomputable section
local instance rawEnvelopeSimpleParentClientPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- One bounded package: the sample is in actual finite-uniform support, its
parent and both signed children are source simple, all intended simple-diagonal
geometry holds, and nevertheless the unqualified raw envelope and every
positive-depth raw descendant requirement fail. -/
theorem simpleEnvelopeParent_actual_finite_countermodel :
    envelopeHeight01 ∈ (uniformHeight01Law (diamond 16)
        diamondSixteen_finiteSimplyConnected).support ∧
      IsHeight envelopeHeight ∧
      SimpleDiagonalLoop (sourceDiamondGeometry 16) ∧
      EssentialChildGeometry envelopePositiveGeometry simpleEnvelopeParent ∧
      EssentialChildGeometry envelopeNegativeGeometry simpleEnvelopeParent ∧
      SimpleDiagonalChildGeometry nearGeometry simpleEnvelopeParent ∧
      SimpleDiagonalChildGeometry (sourceDiamondGeometry 6) simpleEnvelopeParent ∧
      SimpleDiagonalChildEnvelope simpleEnvelopeParent ∧
      SimpleDiagonalChildHeightUnique simpleEnvelopeParent ∧
      EssentialChildHeightUnique simpleEnvelopeParent ∧
      ¬ EssentialChildEnvelope simpleEnvelopeParent ∧
      ∀ n : ℕ, ¬ EssentialDescendantGeometry (n + 1) simpleEnvelopeParent := by
  refine ⟨envelopeHeight01_support, envelopeHeight_isHeight,
    sourceSimpleEnvelopeParentGeometry,
    envelopePositiveGeometry_simpleEnvelopeParentEligible,
    envelopeNegativeGeometry_simpleEnvelopeParentEligible,
    near_simpleEnvelopeParentChild,
    sourceDiamondSix_simpleEnvelopeParentChild,
    simpleEnvelopeParent_sourceSimpleEnvelope,
    simpleEnvelopeParent_sourceSimpleHeightUnique,
    simpleEnvelopeParent_rawHeightUnique,
    not_essentialChildEnvelope_simpleEnvelopeParent, ?_⟩
  exact not_essentialDescendantGeometry_succ_simpleEnvelopeParent

end
end SquareIce.RaySpinka.RawEnvelopeSimpleParentObstruction.Client
