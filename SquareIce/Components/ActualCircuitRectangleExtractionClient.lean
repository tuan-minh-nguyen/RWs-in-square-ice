import SquareIce.Components.ActualCircuitRectangleExtraction
import SquareIce.TorusLimit.WiredRadiusCalibration

/-!
# Nondegenerate client of canonical circuit-rectangle extraction

The explicit positive diamond leaves and re-enters the east rectangle.  From a
start contact at index `3` and an end contact at index `14`, canonical
extraction discards the entire intervening excursion and returns precisely the
two-vertex arc at indices `13` and `14`.  The reverse client uses an end contact
before a start contact.  These are finite actual signed-agreement facts, not a
probability, nested-family, or full crossing-count assertion.
-/

namespace SquareIce.OrderedRectangleCrossings

open Components TorusLimit

/-- A closed radius-four diamond on selected faces. -/
noncomputable def rectangleExtractionCircuit : List (ℤ × ℤ) :=
  [(4, 0), (3, 1), (2, 2), (1, 3), (0, 4), (-1, 3), (-2, 2), (-3, 1),
    (-4, 0), (-3, -1), (-2, -2), (-1, -3), (0, -4), (1, -3), (2, -2),
    (3, -1), (4, 0)]

/-- The diamond is an actual nondegenerate positive signed-agreement circuit. -/
theorem rectangleExtractionCircuit_signed :
    SignedAgreementCircuit flatOddHeight 1 rectangleExtractionCircuit := by
  norm_num [SignedAgreementCircuit, SignedAgreementPath, rectangleExtractionCircuit,
    AgreementDiagonal, flatOddHeight_apply, evenSpin, signPow,
    DiagonalAdjacent, EvenFace, Int.even_iff]

/-- Its transverse coordinates satisfy the width-one rectangle bound. -/
theorem rectangleExtractionCircuit_order (k : ℕ) (hk : k < rectangleExtractionCircuit.length) :
    -(24 * ((1 : ℕ) : ℤ)) ≤ crossingOrder 0 (rectangleExtractionCircuit[k]'hk - 0) ∧
      crossingOrder 0 (rectangleExtractionCircuit[k]'hk - 0) ≤ 24 * ((1 : ℕ) : ℤ) := by
  have hk' : k < 17 := by simpa [rectangleExtractionCircuit] using hk
  interval_cases k <;> norm_num [rectangleExtractionCircuit, crossingOrder]

/-- Canonical first/last-contact selection finds the explicit lower arc after
an eleven-index excursion, rather than retaining that excursion. -/
theorem rectangleExtractionCircuit_canonical_cut :
    ∃ arc, arc = [(1, -3), (2, -2)] ∧ arc <:+: rectangleExtractionCircuit ∧
      CrossesFrom (SignedAgreementPath flatOddHeight) 0 1 0 1 (1, -3) := by
  obtain ⟨i, j, z, w, arc, his, hij, hje, hjlen, hiz, hjw, harcdef,
      hzstart, hwend, hstart_max, hend_min, hcross⟩ :=
    exists_crossesFrom_of_signedAgreementCircuit_indices
      (h := flatOddHeight) (x := 0) (n := 1) (d := 0) (sign := 1)
      rectangleExtractionCircuit_signed (s := 3) (e := 14)
      (by norm_num [rectangleExtractionCircuit])
      (by norm_num [rectangleExtractionCircuit]) (by norm_num)
      (by norm_num [rectangleExtractionCircuit, crossingProgress, crossingStart])
      (by norm_num [rectangleExtractionCircuit, crossingProgress, crossingStart])
      rectangleExtractionCircuit_order
  have hj : j = 14 := by
    have hjlo : 3 ≤ j := by omega
    interval_cases j <;>
      norm_num [rectangleExtractionCircuit] at hjw ⊢ <;>
      rw [← hjw] at hwend <;>
      norm_num [crossingProgress, crossingStart] at hwend
  subst j
  have hi_cases : i = 3 ∨ i = 13 := by
    have hilo : 3 ≤ i := by omega
    have hihi : i ≤ 14 := by omega
    interval_cases i <;>
      norm_num [rectangleExtractionCircuit] at hiz ⊢ <;>
      rw [← hiz] at hzstart <;>
      norm_num [crossingProgress, crossingStart] at hzstart
  have hi : i = 13 := by
    rcases hi_cases with hi3 | hi13
    · subst i
      have hno := hstart_max 13 (by norm_num) (by omega) (1, -3)
        (by norm_num [rectangleExtractionCircuit])
      norm_num [crossingProgress, crossingStart] at hno
    · exact hi13
  subst i
  norm_num [rectangleExtractionCircuit] at hiz
  subst z
  norm_num [rectangleExtractionCircuit] at hjw
  subst w
  have harcinfix : arc <:+: rectangleExtractionCircuit := by
    rw [harcdef]
    exact (List.drop_suffix 13 (rectangleExtractionCircuit.take 15)).isInfix.trans
      (List.take_prefix 15 rectangleExtractionCircuit).isInfix
  exact ⟨arc, by rw [harcdef]; norm_num [rectangleExtractionCircuit], harcinfix, hcross⟩

/-- The same circuit handles an original end-before-start contact pair. -/
theorem rectangleExtractionCircuit_reverse_cut :
    ∃ z, CrossesFrom (SignedAgreementPath flatOddHeight) 0 1 0 1 z :=
  exists_crossesFrom_of_signedAgreementCircuit_reverse_indices
    (h := flatOddHeight) (x := 0) (n := 1) (d := 0) (sign := 1)
    rectangleExtractionCircuit_signed (s := 3) (e := 2)
    (by norm_num [rectangleExtractionCircuit])
    (by norm_num [rectangleExtractionCircuit]) (by norm_num)
    (by norm_num [rectangleExtractionCircuit, crossingProgress, crossingStart])
    (by norm_num [rectangleExtractionCircuit, crossingProgress, crossingStart])
    rectangleExtractionCircuit_order

end SquareIce.OrderedRectangleCrossings
