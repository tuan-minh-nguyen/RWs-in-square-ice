import SquareIce.Components.ActualCircuitAnnulusContactAssembly
import SquareIce.Probability.ActualCutArmNonvacuous

/-!
# Literal clients and scale/center counterexamples

The two odd-tent diamonds supply a positive outer and negative inner circuit.
Both top windows have their end contact immediately before their start contact,
so these examples exercise the actual reverse-path branch. The transverse
bound is not supplied: both annuli have radius `15 ≤ 24*1`.

Two numerical examples also delimit the geometric theorem. Radius `25` at
scale `n=1` breaks the same-centre bound, and an unrelated centre breaks it
even when the annulus radius satisfies `1 ≤ 24*1`.
-/

namespace SquareIce.OrderedRectangleCrossings

open Components TorusLimit
open SquareIce.ActualCutArmNonvacuous

/-- Top exit-before-entry contacts of the positive radius-fifteen diamond. -/
def oddOuterTopContactWindow : RectangleContactWindow oddSeed 1 0 oddOuterCircuit where
  s := 14
  e := 13
  hs := by norm_num [oddOuterCircuit]
  he := by norm_num [oddOuterCircuit]
  hstart := by
    norm_num [oddOuterCircuit, crossingProgress, crossingStart, oddSeed]
  hend := by
    norm_num [oddOuterCircuit, crossingProgress, crossingStart, oddSeed]
  clean := by
    intro k hk hclean
    rcases hclean with hforward | hbackward
    · omega
    · have hk13 : k = 13 := by omega
      subst k
      norm_num [oddOuterCircuit, crossingProgress, crossingStart, oddSeed]

/-- Top exit-before-entry contacts of the negative radius-thirteen diamond. -/
def oddInnerTopContactWindow : RectangleContactWindow oddSeed 1 0 oddInnerCircuit where
  s := 12
  e := 11
  hs := by norm_num [oddInnerCircuit]
  he := by norm_num [oddInnerCircuit]
  hstart := by
    norm_num [oddInnerCircuit, crossingProgress, crossingStart, oddSeed]
  hend := by
    norm_num [oddInnerCircuit, crossingProgress, crossingStart, oddSeed]
  clean := by
    intro k hk hclean
    rcases hclean with hforward | hbackward
    · omega
    · have hk11 : k = 11 := by omega
      subst k
      norm_num [oddInnerCircuit, crossingProgress, crossingStart, oddSeed]

/-- The concrete positive start at height `14` precedes the concrete negative
start at height `12` in the east rectangle's top-to-bottom order. -/
theorem oddTopContactWindow_order :
    crossingOrder 0 (oddOuterCircuit[oddOuterTopContactWindow.s]'
        oddOuterTopContactWindow.hs - oddSeed) <
      crossingOrder 0 (oddInnerCircuit[oddInnerTopContactWindow.s]'
        oddInnerTopContactWindow.hs - oddSeed) := by
  norm_num [crossingOrder, oddOuterTopContactWindow, oddInnerTopContactWindow,
    oddOuterCircuit, oddInnerCircuit, oddSeed]

/-- Nondegenerate actual opposite-signed circuits produce two crossings using
only annulus support, literal contacts, and the proved transverse relation. -/
theorem oddTent_hasOrderedCrossings_two_of_annulus_contacts :
    HasOrderedCrossings oddTentHeight oddSeed 1 0 1 2 :=
  hasOrderedCrossings_two_of_annulus_contactWindows
    oddOuterCircuit_signed oddOuterCircuit_annulus oddOuterTopContactWindow
    oddInnerCircuit_signed oddInnerCircuit_annulus oddInnerTopContactWindow
    (by norm_num) oddTopContactWindow_order

/-- The same literal circuits charge the published ordered-count threshold. -/
theorem oddTent_two_le_orderedCrossingCount_of_annulus_contacts :
    2 ≤ orderedCrossingCount oddTentHeight oddSeed 1 0 :=
  two_le_orderedCrossingCount_of_annulus_contactWindows
    oddOuterCircuit_signed oddOuterCircuit_annulus oddOuterTopContactWindow
    oddInnerCircuit_signed oddInnerCircuit_annulus oddInnerTopContactWindow
    (by norm_num) oddTopContactWindow_order

/-- Evaluation on the literal actual environment at `t=8`, where
`crossingN 8 = 1`. -/
theorem oddTentEnvironment_two_le_actualOrderedCrossingZ_of_annulus_contacts :
    2 ≤ actualOrderedCrossingZ oddTentEnvironment oddSeed 8 0 := by
  change 2 ≤ orderedCrossingCount
    (normalizedHeight oddTentEnvironment) oddSeed (crossingN 8) 0
  rw [normalizedHeight_oddTentEnvironment]
  simpa [crossingN] using oddTent_two_le_orderedCrossingCount_of_annulus_contacts

/-- Same-centre annulus support cannot replace the scale inequality:
`R=25` and `n=1` give transverse coordinate `25`. -/
theorem annulus_transverse_counterexample_large_radius :
    CircuitInAnnulus (0 : ℤ × ℤ) 0 25 [(0, 25)] ∧
      ¬ (-(24 * ((1 : ℕ) : ℤ)) ≤ crossingOrder 0 ((0, 25) - 0) ∧
        crossingOrder 0 ((0, 25) - 0) ≤ 24 * ((1 : ℕ) : ℤ)) := by
  constructor
  · norm_num [CircuitInAnnulus, centeredFaceBox, latticeRadius]
  · norm_num [crossingOrder]

/-- Even `R=1 ≤ 24*1` is insufficient for an unrelated rectangle centre:
shifting that centre by twenty-five gives the same transverse failure. -/
theorem annulus_transverse_counterexample_shifted_center :
    CircuitInAnnulus (0 : ℤ × ℤ) 0 1 [(0, 0)] ∧ 1 ≤ 24 * (1 : ℕ) ∧
      ¬ (-(24 * ((1 : ℕ) : ℤ)) ≤ crossingOrder 0 ((0, 0) - (0, 25)) ∧
        crossingOrder 0 ((0, 0) - (0, 25)) ≤ 24 * ((1 : ℕ) : ℤ)) := by
  refine ⟨?_, by norm_num, ?_⟩
  · norm_num [CircuitInAnnulus, centeredFaceBox, latticeRadius]
  · norm_num [crossingOrder]

end SquareIce.OrderedRectangleCrossings
