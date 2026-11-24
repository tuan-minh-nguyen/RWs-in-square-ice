import SquareIce.TorusLimit.BoundaryInsertionOuterMomentFourTorusAllPairsCertificate

/-!
# Original old-law outer moments: the complete four-torus pair classification

This module extends the single strict certificate in
`BoundaryInsertionOuterMomentFourTorus` to every ordered pair of vertices of the
four-torus, without replacing the original old law by an insertion-tilted law.
For every `u v`, the uniform average over the doubly positively wired signed
sector is at most the uniform average over the empty-boundary signed sector.
The two laws retain their own literal normalizations.

The exact equality classification is also proved. Equality holds precisely when
`u = v`, or when `u v` are adjacent and neither is the normalized origin.
Consequently strictness holds exactly for distinct pairs which are nonadjacent
or involve the origin. The origin cases need care: the new sector is empty, so
`Fintype.expect` and the formulas below use Lean's division-by-zero convention.
They are genuine strict comparisons `0 < oldAverage`, not cross-multiplied
equalities between empty-sector numerators.

The finite data arithmetic is certified by sixteen independent row-wise kernel `decide` checks. The transport from
that arithmetic to actual signed heights uses the same structural duplicate-free
`prunedData_nodup` proof as the one-pair certificate. No evaluator bypass,
foreign square-ice assertion, general-modulus claim or tightness claim occurs.

The proof-pattern comparison is the complete finite normalization body in
`nitromannitol/Lattice-Probability`, commit
`0b6994229ccf31047ae7b654ecbec59496594700`, and the complete finite
`Fintype.sum_equiv`, `Fintype.expect_eq_sum_div_card`, and list-to-finset
cardinality bodies in pinned Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. The mechanisms are independently
re-elaborated here; no external package or artifact is imported.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open FourOuterCertificate

namespace FourOuterAllPairs

noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The arbitrary-pair version of the actual larger boundary. -/
abbrev pairNewBoundary (u v : Vertex 4) : Set (Vertex 4) :=
  doubleWiredBoundary (∅ : Set (Vertex 4)) u v

/-- The actual arbitrary-pair wired signed sector is equivalent to its filtered
complete-data list. Both directions use the literal positive boundary event. -/
def fourWiredPairDataEquiv (u v : Vertex 4) :
    PositiveBoundaryHeight 4 (pairNewBoundary u v) ≃
      {d : FourData // d ∈ (pairWiredDataList u v).toFinset} where
  toFun h := by
    have hmem : FourData.dataOf h.1 ∈ FourData.prunedData :=
      FourData.mem_prunedData_of_mem_allData (FourData.allData_complete h.1)
    have hh := (positive_doubleWired_empty_iff u v h.1).mp h.2
    refine ⟨FourData.dataOf h.1, List.mem_toFinset.mpr ?_⟩
    apply List.mem_filter.mpr
    refine ⟨hmem, ?_⟩
    simpa only [decide_eq_true_eq, pairWiredData, FourData.value_dataOf,
      torusHeightAt] using hh
  invFun d := by
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp d.2)
    have hdvalid : FourData.Valid d.1 :=
      FourData.valid_of_mem_allData (FourData.mem_allData_of_mem_prunedData hmem.1)
    have hh : pairWiredData u v d.1 := by
      simpa only [decide_eq_true_eq] using hmem.2
    refine ⟨FourData.height d.1 hdvalid, ?_⟩
    apply (positive_doubleWired_empty_iff u v _).mpr
    simpa only [height_data_value, pairWiredData] using hh
  left_inv h := by
    apply Subtype.ext
    exact FourData.height_dataOf h.1
  right_inv d := by
    apply Subtype.ext
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp d.2)
    have hdvalid : FourData.Valid d.1 :=
      FourData.valid_of_mem_allData (FourData.mem_allData_of_mem_prunedData hmem.1)
    exact FourData.dataOf_height d.1 hdvalid

/-- The actual old numerator transported to the arbitrary-pair data sum. -/
lemma sum_pairOldMoment (u v : Vertex 4) :
    (∑ h : PositiveBoundaryHeight 4 (∅ : Set (Vertex 4)),
      boundaryHeightDifferenceSq u v h.1) = pairOldMomentSum u v := by
  calc
    _ = ∑ d : {d : FourData // d ∈ FourData.prunedData.toFinset},
        (((d.1.value u : ℝ) - (d.1.value v : ℝ)) ^ 2) := by
      apply Fintype.sum_equiv fourEmptyDataEquiv
      intro h
      change ((torusHeightAt h.1 u : ℝ) - (torusHeightAt h.1 v : ℝ)) ^ 2 =
        (((FourData.dataOf h.1).value u : ℝ) -
          ((FourData.dataOf h.1).value v : ℝ)) ^ 2
      simp only [FourData.value_dataOf, torusHeightAt]
    _ = (((∑ d : {d : FourData // d ∈ FourData.prunedData.toFinset},
        pairMomentData u v d.1) : ℤ) : ℝ) := by
      simp [pairMomentData]
    _ = pairOldMomentSum u v := by
      rw [sum_listToFinset_subtype prunedData_nodup]
      rfl

/-- The actual wired numerator transported to its own filtered data sum. -/
lemma sum_pairNewMoment (u v : Vertex 4) :
    (∑ h : PositiveBoundaryHeight 4 (pairNewBoundary u v),
      boundaryHeightDifferenceSq u v h.1) = pairNewMomentSum u v := by
  calc
    _ = ∑ d : {d : FourData // d ∈ (pairWiredDataList u v).toFinset},
        (((d.1.value u : ℝ) - (d.1.value v : ℝ)) ^ 2) := by
      apply Fintype.sum_equiv (fourWiredPairDataEquiv u v)
      intro h
      change ((torusHeightAt h.1 u : ℝ) - (torusHeightAt h.1 v : ℝ)) ^ 2 =
        (((FourData.dataOf h.1).value u : ℝ) -
          ((FourData.dataOf h.1).value v : ℝ)) ^ 2
      simp only [FourData.value_dataOf, torusHeightAt]
    _ = (((∑ d : {d : FourData // d ∈ (pairWiredDataList u v).toFinset},
        pairMomentData u v d.1) : ℤ) : ℝ) := by
      simp [pairMomentData]
    _ = pairNewMomentSum u v := by
      rw [sum_listToFinset_subtype (pairWiredDataList_nodup u v)]
      rfl

/-- The wired-sector cardinality, including the possible empty sector. -/
lemma card_pairNewSector (u v : Vertex 4) :
    Fintype.card (PositiveBoundaryHeight 4 (pairNewBoundary u v)) = pairNewCard u v := by
  rw [Fintype.card_congr (fourWiredPairDataEquiv u v),
    card_listToFinset_subtype (pairWiredDataList_nodup u v)]
  rfl

/-- Literal original old-law average for any pair, with denominator `990`. -/
theorem positiveBoundaryHeightAverage_pairOld (u v : Vertex 4) :
    positiveBoundaryHeightAverage (∅ : Set (Vertex 4))
      (fun h => boundaryHeightDifferenceSq u v h.1) =
        (pairOldMomentSum u v : ℝ) / 990 := by
  rw [positiveBoundaryHeightAverage, Fintype.expect_eq_sum_div_card,
    sum_pairOldMoment, card_outerOldSector]
  norm_num

/-- Literal new average for any pair, with its own normalization. If the new
sector is empty, both denominator and value follow Lean's `0 / 0 = 0` rule. -/
theorem positiveBoundaryHeightAverage_pairNew (u v : Vertex 4) :
    positiveBoundaryHeightAverage (pairNewBoundary u v)
      (fun h => boundaryHeightDifferenceSq u v h.1) =
        (pairNewMomentSum u v : ℝ) / (pairNewCard u v : ℝ) := by
  rw [positiveBoundaryHeightAverage, Fintype.expect_eq_sum_div_card,
    sum_pairNewMoment, card_pairNewSector]

set_option maxHeartbeats 20000000 in
private lemma arithmetic_certificate (u v : Vertex 4) : arithmeticAt u v := by
  have h00 := arithmetic_row_00 v
  have h10 := arithmetic_row_10 v
  have h20 := arithmetic_row_20 v
  have h30 := arithmetic_row_30 v
  have h01 := arithmetic_row_01 v
  have h11 := arithmetic_row_11 v
  have h21 := arithmetic_row_21 v
  have h31 := arithmetic_row_31 v
  have h02 := arithmetic_row_02 v
  have h12 := arithmetic_row_12 v
  have h22 := arithmetic_row_22 v
  have h32 := arithmetic_row_32 v
  have h03 := arithmetic_row_03 v
  have h13 := arithmetic_row_13 v
  have h23 := arithmetic_row_23 v
  have h33 := arithmetic_row_33 v
  fin_cases u <;> assumption

/-- The differently-normalized order, checked for all `256` ordered pairs. -/
lemma pairNewMomentSum_mul_oldCard_le (u v : Vertex 4) :
    pairNewMomentSum u v * 990 ≤ pairOldMomentSum u v * (pairNewCard u v : ℤ) :=
  (arithmetic_certificate u v).1

/-- The wired sector is empty exactly when positive wiring includes the
normalized origin (whose actual height is fixed to zero). -/
lemma pairNewCard_eq_zero_iff (u v : Vertex 4) :
    pairNewCard u v = 0 ↔ u = (0, 0) ∨ v = (0, 0) :=
  (arithmetic_certificate u v).2.1

/-- The old numerator vanishes exactly on the diagonal. -/
lemma pairOldMomentSum_pos_iff (u v : Vertex 4) :
    0 < pairOldMomentSum u v ↔ u ≠ v :=
  (arithmetic_certificate u v).2.2.1

/-- On nonempty new sectors, cross multiplication distinguishes the diagonal
and adjacent equalities from all strict cases. -/
lemma pair_cross_eq_iff_of_newCard_ne_zero (u v : Vertex 4)
    (hc : pairNewCard u v ≠ 0) :
    pairNewMomentSum u v * 990 = pairOldMomentSum u v * (pairNewCard u v : ℤ) ↔
      u = v ∨ FourData.DataAdj u v :=
  (arithmetic_certificate u v).2.2.2 hc

/-- The old average of a squared height difference is always nonnegative. -/
lemma pairOldAverage_nonneg (u v : Vertex 4) :
    0 ≤ positiveBoundaryHeightAverage (∅ : Set (Vertex 4))
      (fun h => boundaryHeightDifferenceSq u v h.1) := by
  rw [positiveBoundaryHeightAverage, Fintype.expect_eq_sum_div_card]
  apply div_nonneg
  · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · exact Nat.cast_nonneg _

/-- Off the diagonal the original old-law average is strictly positive. -/
lemma pairOldAverage_pos_of_ne {u v : Vertex 4} (huv : u ≠ v) :
    0 < positiveBoundaryHeightAverage (∅ : Set (Vertex 4))
      (fun h => boundaryHeightDifferenceSq u v h.1) := by
  rw [positiveBoundaryHeightAverage_pairOld]
  apply div_pos
  · exact_mod_cast (pairOldMomentSum_pos_iff u v).mpr huv
  · norm_num

/-- **Universal original old-law order on the actual four-torus.** The left and
right sides use their different literal normalizations; this is not the
insertion-tilted comparison from the predecessor module. -/
theorem positiveBoundaryHeightAverage_doubleWiring_le_old_fourTorus_allPairs
    (u v : Vertex 4) :
    positiveBoundaryHeightAverage (pairNewBoundary u v)
        (fun h => boundaryHeightDifferenceSq u v h.1) ≤
      positiveBoundaryHeightAverage (∅ : Set (Vertex 4))
        (fun h => boundaryHeightDifferenceSq u v h.1) := by
  by_cases hc : pairNewCard u v = 0
  · rw [positiveBoundaryHeightAverage_pairNew, hc]
    norm_num
    exact pairOldAverage_nonneg u v
  · have hcpos : (0 : ℝ) < (pairNewCard u v : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hc
    rw [positiveBoundaryHeightAverage_pairNew, positiveBoundaryHeightAverage_pairOld]
    apply (div_le_div_iff₀ hcpos (by norm_num : (0 : ℝ) < 990)).2
    exact_mod_cast pairNewMomentSum_mul_oldCard_le u v

/-- **Exact equality classification for the differently normalized laws.**
Non-origin adjacent pairs have constant squared difference one on their wired
sector; diagonal pairs have zero observable. Every other case is strict. -/
theorem positiveBoundaryHeightAverage_doubleWiring_eq_old_fourTorus_iff
    (u v : Vertex 4) :
    positiveBoundaryHeightAverage (pairNewBoundary u v)
        (fun h => boundaryHeightDifferenceSq u v h.1) =
      positiveBoundaryHeightAverage (∅ : Set (Vertex 4))
        (fun h => boundaryHeightDifferenceSq u v h.1) ↔
      u = v ∨ (FourData.DataAdj u v ∧ u ≠ (0, 0) ∧ v ≠ (0, 0)) := by
  constructor
  · intro heq
    by_cases huv : u = v
    · exact Or.inl huv
    by_cases hc : pairNewCard u v = 0
    · have hnew : positiveBoundaryHeightAverage (pairNewBoundary u v)
          (fun h => boundaryHeightDifferenceSq u v h.1) = 0 := by
        rw [positiveBoundaryHeightAverage_pairNew, hc]
        norm_num
      have hold := pairOldAverage_pos_of_ne huv
      rw [← heq, hnew] at hold
      exact False.elim (lt_irrefl 0 hold)
    · have hcne : (pairNewCard u v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
      have hcrossR : (pairNewMomentSum u v : ℝ) * 990 =
          (pairOldMomentSum u v : ℝ) * (pairNewCard u v : ℝ) := by
        apply (div_eq_div_iff hcne (by norm_num : (990 : ℝ) ≠ 0)).mp
        rw [← positiveBoundaryHeightAverage_pairNew,
          ← positiveBoundaryHeightAverage_pairOld]
        exact heq
      have hcross : pairNewMomentSum u v * 990 =
          pairOldMomentSum u v * (pairNewCard u v : ℤ) := by
        exact_mod_cast hcrossR
      have hadj := ((pair_cross_eq_iff_of_newCard_ne_zero u v hc).mp hcross).resolve_left huv
      have horigin := (pairNewCard_eq_zero_iff u v).not.mp hc
      exact Or.inr ⟨hadj, fun hu => horigin (Or.inl hu), fun hv => horigin (Or.inr hv)⟩
  · rintro (rfl | ⟨hadj, hu, hv⟩)
    · simp [positiveBoundaryHeightAverage, boundaryHeightDifferenceSq]
    · have hc : pairNewCard u v ≠ 0 := by
        intro hc0
        rcases (pairNewCard_eq_zero_iff u v).mp hc0 with hu0 | hv0
        · exact hu hu0
        · exact hv hv0
      have hcross : pairNewMomentSum u v * 990 =
          pairOldMomentSum u v * (pairNewCard u v : ℤ) :=
        (pair_cross_eq_iff_of_newCard_ne_zero u v hc).mpr (Or.inr hadj)
      have hcne : (pairNewCard u v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
      rw [positiveBoundaryHeightAverage_pairNew, positiveBoundaryHeightAverage_pairOld]
      apply (div_eq_div_iff hcne (by norm_num : (990 : ℝ) ≠ 0)).mpr
      exact_mod_cast hcross

/-- **Exact strictness classification.** In particular every nonadjacent
distinct pair has a strict original old-law inequality, including pairs for
which the new numerator is zero. Origin cases are strict off the diagonal even
though their new sector is empty. -/
theorem positiveBoundaryHeightAverage_doubleWiring_lt_old_fourTorus_iff
    (u v : Vertex 4) :
    positiveBoundaryHeightAverage (pairNewBoundary u v)
        (fun h => boundaryHeightDifferenceSq u v h.1) <
      positiveBoundaryHeightAverage (∅ : Set (Vertex 4))
        (fun h => boundaryHeightDifferenceSq u v h.1) ↔
      u ≠ v ∧ (¬ FourData.DataAdj u v ∨ u = (0, 0) ∨ v = (0, 0)) := by
  let newAvg := positiveBoundaryHeightAverage (pairNewBoundary u v)
    (fun h => boundaryHeightDifferenceSq u v h.1)
  let oldAvg := positiveBoundaryHeightAverage (∅ : Set (Vertex 4))
    (fun h => boundaryHeightDifferenceSq u v h.1)
  have hle : newAvg ≤ oldAvg :=
    positiveBoundaryHeightAverage_doubleWiring_le_old_fourTorus_allPairs u v
  have heq : newAvg = oldAvg ↔
      u = v ∨ (FourData.DataAdj u v ∧ u ≠ (0, 0) ∧ v ≠ (0, 0)) :=
    positiveBoundaryHeightAverage_doubleWiring_eq_old_fourTorus_iff u v
  change newAvg < oldAvg ↔ _
  constructor
  · intro h
    have hne : ¬(u = v ∨ (FourData.DataAdj u v ∧ u ≠ (0, 0) ∧ v ≠ (0, 0))) :=
      fun hc => (ne_of_lt h) (heq.mpr hc)
    refine ⟨fun huv => hne (Or.inl huv), ?_⟩
    by_cases hadj : FourData.DataAdj u v
    · by_cases hu : u = (0, 0)
      · exact Or.inr (Or.inl hu)
      by_cases hv : v = (0, 0)
      · exact Or.inr (Or.inr hv)
      exact False.elim (hne (Or.inr ⟨hadj, hu, hv⟩))
    · exact Or.inl hadj
  · rintro ⟨huv, hc⟩
    apply lt_of_le_of_ne hle
    intro heqNO
    rcases heq.mp heqNO with hdiag | ⟨hadj, hu, hv⟩
    · exact huv hdiag
    · rcases hc with hnadj | hu0 | hv0
      · exact hnadj hadj
      · exact hu hu0
      · exact hv hv0

end
end FourOuterAllPairs
end SquareIce.TorusLimit
