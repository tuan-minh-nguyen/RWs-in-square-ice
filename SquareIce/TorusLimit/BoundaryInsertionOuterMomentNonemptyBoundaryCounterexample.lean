import SquareIce.TorusLimit.BoundaryInsertionOuterMomentFourTorus

/-!
# Original old-law insertion can reverse after nonempty initial wiring

The empty-boundary four-torus comparison does not extend verbatim to arbitrary
initial positive boundaries. On the actual four-torus, with initial positive
wiring at `(2,0)`, evaluation at `u = (1,0)` and `v = (2,2)` gives

* old sector cardinality `148` and squared-difference numerator `156`;
* doubly wired sector cardinality `84` and numerator `92`.

The differently normalized averages are `39 / 37` and `23 / 21`, respectively,
so the new average is strictly larger. Both evaluation vertices are non-origin
and nonadjacent, and both sectors are nonempty. This is a precise
counterexample to the naive all-initial-boundaries extension, not a
counterexample to the empty-boundary theorem or to the paper.

The finite computations are ordinary kernel checks on the existing complete
duplicate-free `990`-height list. The transport to actual signed `TorusHeight`
sectors uses a generic explicit-list boundary equivalence and the same
structural nodup proof as the earlier certificate. No insertion-tilted average
is substituted for either original normalized law.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume
open SquareIce.CrossingFirstMoment.OrbitFiniteEnergy
open FourOuterCertificate

namespace FourOuterNonemptyBoundary

noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The positive boundary described by an explicit finite vertex list. -/
def listBoundary (L : List (Vertex 4)) : Set (Vertex 4) :=
  {u | u ∈ L}

/-- Strict positivity of data values at every vertex in an explicit list. -/
def dataPositiveList (L : List (Vertex 4)) (d : FourData) : Prop :=
  ∀ u ∈ L, 0 < d.value u

instance dataPositiveListDecidable (L : List (Vertex 4)) (d : FourData) :
    Decidable (dataPositiveList L d) := by
  unfold dataPositiveList
  infer_instance

/-- The corresponding sector of the complete pruned four-torus data tree. -/
def listBoundaryData (L : List (Vertex 4)) : List FourData :=
  FourData.prunedData.filter (fun d => decide (dataPositiveList L d))

lemma listBoundaryData_nodup (L : List (Vertex 4)) :
    (listBoundaryData L).Nodup :=
  prunedData_nodup.filter _

/-- The integer squared-difference observable on the common data carrier. -/
def dataMoment (u v : Vertex 4) (d : FourData) : ℤ :=
  (d.value u - d.value v) ^ 2

/-- Actual positively wired heights indexed by their explicit-list data
sector. The two maps use exactly the original boundary condition. -/
def fourListBoundaryDataEquiv (L : List (Vertex 4)) :
    PositiveBoundaryHeight 4 (listBoundary L) ≃
      {d : FourData // d ∈ (listBoundaryData L).toFinset} where
  toFun h := by
    have hmem : FourData.dataOf h.1 ∈ FourData.prunedData :=
      FourData.mem_prunedData_of_mem_allData (FourData.allData_complete h.1)
    have hh : dataPositiveList L (FourData.dataOf h.1) := by
      intro u hu
      have hpos := h.2 u (show u ∈ listBoundary L from hu)
      simpa only [FourData.value_dataOf, torusHeightAt] using hpos
    refine ⟨FourData.dataOf h.1, List.mem_toFinset.mpr ?_⟩
    apply List.mem_filter.mpr
    refine ⟨hmem, ?_⟩
    simpa only [decide_eq_true_eq] using hh
  invFun d := by
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp d.2)
    have hdvalid : FourData.Valid d.1 :=
      FourData.valid_of_mem_allData (FourData.mem_allData_of_mem_prunedData hmem.1)
    have hh : dataPositiveList L d.1 := by
      simpa only [decide_eq_true_eq] using hmem.2
    refine ⟨FourData.height d.1 hdvalid, ?_⟩
    intro u hu
    have hpos := hh u (show u ∈ L from hu)
    simpa only [height_data_value] using hpos
  left_inv h := by
    apply Subtype.ext
    exact FourData.height_dataOf h.1
  right_inv d := by
    apply Subtype.ext
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp d.2)
    have hdvalid : FourData.Valid d.1 :=
      FourData.valid_of_mem_allData (FourData.mem_allData_of_mem_prunedData hmem.1)
    exact FourData.dataOf_height d.1 hdvalid

/-- The cardinality of an actual list-boundary sector is the length of its
filtered data list. -/
lemma card_listBoundarySector (L : List (Vertex 4)) :
    Fintype.card (PositiveBoundaryHeight 4 (listBoundary L)) =
      (listBoundaryData L).length := by
  rw [Fintype.card_congr (fourListBoundaryDataEquiv L),
    card_listToFinset_subtype (listBoundaryData_nodup L)]

/-- The squared-difference numerator on an actual list-boundary sector,
transported to integer list arithmetic without changing its observable. -/
lemma sum_listBoundaryMoment (L : List (Vertex 4)) (u v : Vertex 4) :
    (∑ h : PositiveBoundaryHeight 4 (listBoundary L),
      boundaryHeightDifferenceSq u v h.1) =
        (((listBoundaryData L).map (dataMoment u v)).sum : ℤ) := by
  calc
    _ = ∑ d : {d : FourData // d ∈ (listBoundaryData L).toFinset},
        (((d.1.value u : ℝ) - (d.1.value v : ℝ)) ^ 2) := by
      apply Fintype.sum_equiv (fourListBoundaryDataEquiv L)
      intro h
      change ((torusHeightAt h.1 u : ℝ) - (torusHeightAt h.1 v : ℝ)) ^ 2 =
        (((FourData.dataOf h.1).value u : ℝ) -
          ((FourData.dataOf h.1).value v : ℝ)) ^ 2
      simp only [FourData.value_dataOf, torusHeightAt]
    _ = (((∑ d : {d : FourData // d ∈ (listBoundaryData L).toFinset},
        dataMoment u v d.1) : ℤ) : ℝ) := by
      simp [dataMoment]
    _ = (((listBoundaryData L).map (dataMoment u v)).sum : ℤ) := by
      rw [sum_listToFinset_subtype (listBoundaryData_nodup L)]

/-- The nonempty initial boundary in the counterexample. -/
def counterOldBoundary : Set (Vertex 4) := listBoundary [(2, 0)]

/-- The first evaluation vertex: a neighbour of the origin. -/
def counterU : Vertex 4 := (1, 0)

/-- The second evaluation vertex: not a neighbour of the origin. -/
def counterV : Vertex 4 := (2, 2)

/-- The exact doubly wired boundary is also an explicit-list boundary. -/
lemma counterNewBoundary_eq_list :
    doubleWiredBoundary counterOldBoundary counterU counterV =
      listBoundary [counterV, counterU, (2, 0)] := by
  ext w
  unfold doubleWiredBoundary counterOldBoundary listBoundary Set.insert
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false]

/-- The complete finite arithmetic certificate. Its four conjuncts are kept
together so that one kernel reduction checks both sectors and both numerators. -/
lemma counter_data_certificate :
    (listBoundaryData [(2, 0)]).length = 148 ∧
      ((listBoundaryData [(2, 0)]).map
        (dataMoment counterU counterV)).sum = 156 ∧
      (listBoundaryData [counterV, counterU, (2, 0)]).length = 84 ∧
      ((listBoundaryData [counterV, counterU, (2, 0)]).map
        (dataMoment counterU counterV)).sum = 92 := by
  unfold listBoundaryData dataPositiveList counterU counterV
  decide +kernel

/-- There are exactly `148` old signed heights, not a tilted profile weight. -/
lemma card_counterOldSector :
    Fintype.card (PositiveBoundaryHeight 4 counterOldBoundary) = 148 := by
  rw [counterOldBoundary, card_listBoundarySector]
  exact counter_data_certificate.1

/-- There are exactly `84` doubly wired signed heights. -/
lemma card_counterNewSector :
    Fintype.card (PositiveBoundaryHeight 4
      (doubleWiredBoundary counterOldBoundary counterU counterV)) = 84 := by
  rw [counterNewBoundary_eq_list, card_listBoundarySector]
  exact counter_data_certificate.2.2.1

/-- The original old numerator is `156`. -/
lemma sum_counterOldMoment :
    (∑ h : PositiveBoundaryHeight 4 counterOldBoundary,
      boundaryHeightDifferenceSq counterU counterV h.1) = 156 := by
  rw [counterOldBoundary, sum_listBoundaryMoment]
  exact_mod_cast counter_data_certificate.2.1

/-- The new numerator is `92`, on the new sector itself. -/
lemma sum_counterNewMoment :
    (∑ h : PositiveBoundaryHeight 4
      (doubleWiredBoundary counterOldBoundary counterU counterV),
      boundaryHeightDifferenceSq counterU counterV h.1) = 92 := by
  rw [counterNewBoundary_eq_list, sum_listBoundaryMoment]
  exact_mod_cast counter_data_certificate.2.2.2

/-- Original old average, with denominator `148`. -/
theorem positiveBoundaryHeightAverage_counterOld :
    positiveBoundaryHeightAverage counterOldBoundary
      (fun h => boundaryHeightDifferenceSq counterU counterV h.1) = 39 / 37 := by
  rw [positiveBoundaryHeightAverage, Fintype.expect_eq_sum_div_card,
    sum_counterOldMoment, card_counterOldSector]
  norm_num

/-- Doubly wired average, with its genuinely different denominator `84`. -/
theorem positiveBoundaryHeightAverage_counterNew :
    positiveBoundaryHeightAverage
      (doubleWiredBoundary counterOldBoundary counterU counterV)
      (fun h => boundaryHeightDifferenceSq counterU counterV h.1) = 23 / 21 := by
  rw [positiveBoundaryHeightAverage, Fintype.expect_eq_sum_div_card,
    sum_counterNewMoment, card_counterNewSector]
  norm_num

/-- **Nonempty-boundary reversal of the naive original old-law order.** -/
theorem positiveBoundaryHeightAverage_old_lt_doubleWiring_counterexample :
    positiveBoundaryHeightAverage counterOldBoundary
        (fun h => boundaryHeightDifferenceSq counterU counterV h.1) <
      positiveBoundaryHeightAverage
        (doubleWiredBoundary counterOldBoundary counterU counterV)
        (fun h => boundaryHeightDifferenceSq counterU counterV h.1) := by
  rw [positiveBoundaryHeightAverage_counterOld,
    positiveBoundaryHeightAverage_counterNew]
  norm_num

/-- Both sides use nonempty sectors, so neither value is the `0 / 0`
convention for an empty average. -/
lemma counterOldSector_nonempty :
    Nonempty (PositiveBoundaryHeight 4 counterOldBoundary) := by
  apply Fintype.card_pos_iff.mp
  rw [card_counterOldSector]
  norm_num

/-- The new sector is likewise genuinely nonempty. -/
lemma counterNewSector_nonempty :
    Nonempty (PositiveBoundaryHeight 4
      (doubleWiredBoundary counterOldBoundary counterU counterV)) := by
  apply Fintype.card_pos_iff.mp
  rw [card_counterNewSector]
  norm_num

/-- The initial boundary is literally the singleton `(2,0)`. -/
lemma counterOldBoundary_eq_singleton :
    counterOldBoundary = ({(2, 0)} : Set (Vertex 4)) := by
  ext w
  simp [counterOldBoundary, listBoundary]

/-- The two evaluation vertices and the initial wired vertex are all distinct
from the normalized origin. -/
lemma counter_vertices_ne_origin :
    counterU ≠ (0 : Vertex 4) ∧ counterV ≠ (0 : Vertex 4) ∧
      ((2, 0) : Vertex 4) ≠ 0 := by
  decide

/-- The two evaluation vertices are nonadjacent on the actual torus graph. -/
lemma counter_pair_nonadjacent :
    ¬ (torusGraph 4).Adj counterU counterV := by
  rintro ⟨-, x, y, hxy, hx, hy⟩
  rcases hxy with hxy | hxy | hxy | hxy
  · subst y
    rw [vertexMod_add, hx] at hy
    norm_num [vertexMod, counterU, counterV] at hy
    revert hy
    decide
  · subst x
    rw [vertexMod_add, hy] at hx
    norm_num [vertexMod, counterU, counterV] at hx
    revert hx
    decide
  · subst y
    rw [vertexMod_add, hx] at hy
    norm_num [vertexMod, counterU, counterV] at hy
    revert hy
    decide
  · subst x
    rw [vertexMod_add, hy] at hx
    norm_num [vertexMod, counterU, counterV] at hx
    revert hx
    decide

/-- The same reversed comparison with the initial singleton written out in
full, without any local boundary abbreviation. -/
theorem positiveBoundaryHeightAverage_old_lt_doubleWiring_singleton :
    positiveBoundaryHeightAverage ({(2, 0)} : Set (Vertex 4))
        (fun h => boundaryHeightDifferenceSq counterU counterV h.1) <
      positiveBoundaryHeightAverage
        (doubleWiredBoundary ({(2, 0)} : Set (Vertex 4)) counterU counterV)
        (fun h => boundaryHeightDifferenceSq counterU counterV h.1) := by
  rw [← counterOldBoundary_eq_singleton]
  exact positiveBoundaryHeightAverage_old_lt_doubleWiring_counterexample

/-- **There is no universal original old-law order over arbitrary initial
positive boundaries on the actual four-torus.**  This negates only that
universal statement; the proved empty-boundary all-pairs theorem is untouched. -/
theorem not_original_old_law_order_all_initialBoundaries_fourTorus :
    ¬ ∀ (B : Set (Vertex 4)) (u v : Vertex 4),
      positiveBoundaryHeightAverage (doubleWiredBoundary B u v)
          (fun h => boundaryHeightDifferenceSq u v h.1) ≤
        positiveBoundaryHeightAverage B
          (fun h => boundaryHeightDifferenceSq u v h.1) := by
  intro huniversal
  have hle := huniversal counterOldBoundary counterU counterV
  exact (not_le_of_gt positiveBoundaryHeightAverage_old_lt_doubleWiring_counterexample) hle

end
end FourOuterNonemptyBoundary
end SquareIce.TorusLimit
