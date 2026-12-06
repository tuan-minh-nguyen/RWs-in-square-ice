import SquareIce.Components.O1FullPlaneConditionalDKKLM
import SquareIce.TorusLimit.FiniteModelConditionalAssociationObstruction

set_option autoImplicit false
set_option warningAsError true

/-!
# Audited counterexample to a naive conditional source-statistics shortcut

The existing actual two-torus counterexample checks that conditioning need not
preserve the association inequality used by the large-width argument.  It is
not presented as a counterexample to DKKLM Lemma 19.1.  This audit also pins
the exact full-plane conditional projections against which the remaining
small-width, large-width and successive-pair dependencies were checked.
-/

open scoped ENNReal
open MeasureTheory Set
open scoped Classical

open SquareIce.UnpinnedDKKLM.FullPlaneConditional
open SquareIce.TorusLimit.DKKLMAuxiliary.FiniteModelObstruction

#check @SquareIce.UnpinnedDKKLM.FullPlaneConditional.ConditionalInput.rectangle
#check @SquareIce.UnpinnedDKKLM.FullPlaneConditional.ConditionalInput.arm
#check @SquareIce.TorusLimit.DKKLMAuxiliary.FiniteModelObstruction.actual_conditional_decreasing_association_fails
#print axioms actual_conditional_decreasing_association_fails
