import SquareIce.Probability.DCKMOHighHeightCombinatorics

set_option warningAsError true

/-!
# Concrete finite clients for the DCKMO high-height combinatorics

The first client has eight distinct edges in two genuinely different path
pairs; the short-pair theorem must select the second pair.  The second has one
full-row long arc and `23` empty arcs in each of six systems, exercising the
nonempty-bad-set case of Lemma 4.3.
-/

open scoped BigOperators

namespace SquareIce.DCKMOHighHeightCombinatorics.Client

open SquareIce.DCKMOHighHeightCombinatorics

noncomputable section

local instance propDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- Long first left path and short second left path. -/
def clientLeft : Fin 2 → List (Fin 8)
  | 0 => [0, 1, 2]
  | 1 => [6]

/-- Long first right path and short second right path. -/
def clientRight : Fin 2 → List (Fin 8)
  | 0 => [3, 4, 5]
  | 1 => [7]

lemma client_total_pairedLength : (∑ i, pairedLength clientLeft clientRight i) = 8 := by
  decide

/-- The integer short-pair theorem selects the second pair; the first has
length six and violates the cleared bound `2*length ≤ 8`. -/
theorem client_short_pair_forced :
    ∃ i : Fin 2, 2 * pairedLength clientLeft clientRight i ≤ 8 ∧ i = 1 := by
  obtain ⟨i, hi⟩ := exists_pairedLength_mul_le (by omega : 0 < 2)
    clientLeft clientRight (B := 8) (by rw [client_total_pairedLength])
  refine ⟨i, hi, ?_⟩
  fin_cases i
  · exfalso
    norm_num [pairedLength, clientLeft, clientRight] at hi
  · rfl

lemma client_second_pair_length : pairedLength clientLeft clientRight 1 = 2 := by
  decide

/-- The full disjoint-edge corollary applies on the literal eight-edge ambient
set with `M=N=2`, and yields the nonvacuous real bound `length ≤ 4`. -/
theorem client_disjoint_short_pair :
    ∃ i, (pairedLength clientLeft clientRight i : ℝ) ≤
      (2 * 2 * 2 : ℕ) / (2 : ℝ) := by
  apply exists_pairedLength_le_div_of_disjoint (L := 2) (M := 2) (N := 2)
    (by omega) clientLeft clientRight Finset.univ
  · decide
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp_all [clientLeft, clientRight, List.disjoint_left]
  · intro i
    fin_cases i <;> simp [clientLeft, clientRight, List.disjoint_left]

/-- Six copies of a family with one full-row arc and all other arcs empty. -/
def clientArcs : Fin 6 → Fin 24 → Finset (Fin 24) := fun _ i =>
  if i = 0 then Finset.univ else ∅

lemma clientArcs_row_card : (Finset.univ : Finset (Fin 24)).card = 24 := by
  decide

/-- The full arc at index zero really crosses the strict `12*N/n` threshold. -/
lemma clientArcs_zero_long (k : Fin 6) : LongArc 24 24 (clientArcs k 0).card := by
  norm_num [LongArc, clientArcs]

/-- Consequently the majority client has an explicit index which is not tight;
its conclusion is not obtained from an empty bad set. -/
lemma clientArcs_zero_not_tight : ¬ TightTriple (N := 24) clientArcs 0 := by
  intro htight
  exact htight 0 (clientArcs_zero_long 0)

/-- With `N=n=24`, the full arc at index zero is long in each system, while all
other indices are tight.  The six-system theorem proves more than twelve good
indices without assuming that no arc is long. -/
theorem client_majority_with_long_arc :
    24 < 2 * (Finset.univ.filter (TightTriple (N := 24) clientArcs)).card := by
  apply lt_two_mul_card_tightTriple (N := 24) (n := 24) (by omega)
    clientArcs Finset.univ clientArcs_row_card
  · intro k i
    exact Finset.subset_univ _
  · intro k i _ j _ hij
    change Disjoint (clientArcs k i) (clientArcs k j)
    dsimp [clientArcs]
    split_ifs with hi hj
    · exact (hij (hi.trans hj.symm)).elim
    · simp
    · simp
    · simp

end

end SquareIce.DCKMOHighHeightCombinatorics.Client
