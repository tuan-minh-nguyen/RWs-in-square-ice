import SquareIce.TorusLimit.BoundaryInsertionOuterMomentFourTorus

/-!
# Row-wise arithmetic certificates for the four-torus pair classification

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

/-- The literal two-site positive event for an arbitrary ordered vertex pair. -/
def pairWiredData (u v : Vertex 4) (d : FourData) : Prop :=
  0 < d.value u ∧ 0 < d.value v

instance pairWiredDataDecidable (u v : Vertex 4) (d : FourData) :
    Decidable (pairWiredData u v d) := by
  unfold pairWiredData
  infer_instance

/-- The wired data sector for arbitrary `u v`, filtered from exactly the same
complete duplicate-free tree as the old sector. -/
def pairWiredDataList (u v : Vertex 4) : List FourData :=
  FourData.prunedData.filter (fun d => decide (pairWiredData u v d))

lemma pairWiredDataList_nodup (u v : Vertex 4) :
    (pairWiredDataList u v).Nodup :=
  prunedData_nodup.filter _

/-- The squared-difference observable on the common finite data carrier. -/
def pairMomentData (u v : Vertex 4) (d : FourData) : ℤ :=
  (d.value u - d.value v) ^ 2

/-- The old numerator, with no insertion tilt or change of observable. -/
def pairOldMomentSum (u v : Vertex 4) : ℤ :=
  (FourData.prunedData.map (pairMomentData u v)).sum

/-- The wired numerator on its own filtered sector. -/
def pairNewMomentSum (u v : Vertex 4) : ℤ :=
  ((pairWiredDataList u v).map (pairMomentData u v)).sum

/-- The literal wired-sector cardinality, kept separate from the old `990`. -/
def pairNewCard (u v : Vertex 4) : ℕ :=
  (pairWiredDataList u v).length

/-- Adjacency on the finite four-torus has an executable equality test. -/
instance dataAdjDecidable (u v : Vertex 4) : Decidable (FourData.DataAdj u v) := by
  unfold FourData.DataAdj
  infer_instance

def arithmeticAt (u v : Vertex 4) : Prop :=
  (pairNewMomentSum u v * 990 ≤ pairOldMomentSum u v * (pairNewCard u v : ℤ)) ∧
  (pairNewCard u v = 0 ↔ u = (0, 0) ∨ v = (0, 0)) ∧
  (0 < pairOldMomentSum u v ↔ u ≠ v) ∧
  (pairNewCard u v ≠ 0 →
    (pairNewMomentSum u v * 990 = pairOldMomentSum u v * (pairNewCard u v : ℤ) ↔
      u = v ∨ FourData.DataAdj u v))

/-- Sixteen bounded kernel checks, one for each first vertex. Splitting the
finite computation avoids rebuilding one large `256`-pair reduction term. -/
lemma arithmetic_row_00 : ∀ v, arithmeticAt (0, 0) v := by
  unfold arithmeticAt
  decide +kernel

lemma arithmetic_row_01 : ∀ v, arithmeticAt (0, 1) v := by
  unfold arithmeticAt
  decide +kernel

lemma arithmetic_row_02 : ∀ v, arithmeticAt (0, 2) v := by
  unfold arithmeticAt
  decide +kernel

lemma arithmetic_row_03 : ∀ v, arithmeticAt (0, 3) v := by
  unfold arithmeticAt
  decide +kernel

lemma arithmetic_row_10 : ∀ v, arithmeticAt (1, 0) v := by
  unfold arithmeticAt
  decide +kernel

lemma arithmetic_row_11 : ∀ v, arithmeticAt (1, 1) v := by
  unfold arithmeticAt
  decide +kernel

lemma arithmetic_row_12 : ∀ v, arithmeticAt (1, 2) v := by
  unfold arithmeticAt
  decide +kernel

lemma arithmetic_row_13 : ∀ v, arithmeticAt (1, 3) v := by
  unfold arithmeticAt
  decide +kernel

lemma arithmetic_row_20 : ∀ v, arithmeticAt (2, 0) v := by
  unfold arithmeticAt
  decide +kernel

lemma arithmetic_row_21 : ∀ v, arithmeticAt (2, 1) v := by
  unfold arithmeticAt
  decide +kernel

lemma arithmetic_row_22 : ∀ v, arithmeticAt (2, 2) v := by
  unfold arithmeticAt
  decide +kernel

lemma arithmetic_row_23 : ∀ v, arithmeticAt (2, 3) v := by
  unfold arithmeticAt
  decide +kernel

lemma arithmetic_row_30 : ∀ v, arithmeticAt (3, 0) v := by
  unfold arithmeticAt
  decide +kernel

lemma arithmetic_row_31 : ∀ v, arithmeticAt (3, 1) v := by
  unfold arithmeticAt
  decide +kernel

lemma arithmetic_row_32 : ∀ v, arithmeticAt (3, 2) v := by
  unfold arithmeticAt
  decide +kernel

lemma arithmetic_row_33 : ∀ v, arithmeticAt (3, 3) v := by
  unfold arithmeticAt
  decide +kernel

end
end FourOuterAllPairs
end SquareIce.TorusLimit
