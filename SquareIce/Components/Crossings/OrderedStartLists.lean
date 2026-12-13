import SquareIce.Components.Crossings.ConditionalOrderedNextPairRefinement

set_option autoImplicit false
set_option warningAsError true

/-!
# Summation over every bounded odd highest-start list

For a fixed odd length `2 * j + 1`, the possible highest-start lists form an
honest finite type: their entries are strictly increasing and lie below
`orderedStartBound n`.  We encode such a list injectively as a finite tuple in
`Fin (orderedStartBound n)`.  The canonical path cells of the preceding module
can therefore be summed over all start lists, not merely over the paths for
one prescribed list.  Their union is the literal odd ordered-crossing event.

The next even event and the blocker retain their list-dependent positions.  In
particular, each blocker uses `NextStartLower 0 l`; no common lower endpoint or
terminal-search condition is substituted for it.  The resulting inequality is
an accounting bound only, with no uniform positive blocker ratio asserted.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory Set Topology
open SquareIce Environment Environment.Torus
open scoped Classical

namespace SquareIce.CrossingFirstMoment.OrderedNextPair.CanonicalRefinement.AllStartLists

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit AdaptiveStartSideBlocking OrderedPairDecrement
open SquareIce.TorusLimit.DKKLMPolarExplored
open SquareIce.CrossingFirstMoment.OrderedNextPair.CanonicalRefinement

noncomputable section

/-- The actual start lists of one fixed odd length which can occur in a
highest-start exploration.  Strict order and the entry bound are part of the
carrier, so this is not the infinite type `List ℕ`. -/
def BoundedOddStartPrefix (n j : ℕ) : Type :=
  {l : List ℕ // l.length = 2 * j + 1 ∧ l.SortedLT ∧
    ∀ k ∈ l, k < orderedStartBound n}

/-- Encode a bounded ordered list as a tuple of bounded entries. -/
def boundedOddStartPrefixCode {n j : ℕ} (l : BoundedOddStartPrefix n j) :
    Fin (2 * j + 1) → Fin (orderedStartBound n) :=
  fun i => ⟨l.1.get (Fin.cast l.2.1.symm i),
    l.2.2.2 _ (List.get_mem l.1 (Fin.cast l.2.1.symm i))⟩

/-- The finite-tuple code remembers every entry of the actual list. -/
theorem boundedOddStartPrefixCode_injective {n j : ℕ} :
    Function.Injective (boundedOddStartPrefixCode (n := n) (j := j)) := by
  intro a b hab
  apply Subtype.ext
  apply List.ext_get (a.2.1.trans b.2.1.symm)
  intro k hka hkb
  have hk : k < 2 * j + 1 := by rwa [← a.2.1]
  have hcode := congrFun hab ⟨k, hk⟩
  have hval := congrArg Fin.val hcode
  change a.1.get (Fin.cast a.2.1.symm ⟨k, hk⟩) =
    b.1.get (Fin.cast b.2.1.symm ⟨k, hk⟩) at hval
  have ha : Fin.cast a.2.1.symm ⟨k, hk⟩ = (⟨k, hka⟩ : Fin a.1.length) :=
    Fin.ext rfl
  have hb : Fin.cast b.2.1.symm ⟨k, hk⟩ = (⟨k, hkb⟩ : Fin b.1.length) :=
    Fin.ext rfl
  rwa [ha, hb] at hval

/-- The finite instance is obtained from the explicit tuple code above. -/
noncomputable instance boundedOddStartPrefixFintype (n j : ℕ) :
    Fintype (BoundedOddStartPrefix n j) :=
  Fintype.ofInjective boundedOddStartPrefixCode boundedOddStartPrefixCode_injective

/-- Package any genuine highest-start prefix of the prescribed odd length in
the finite catalogue. -/
def boundedOddStartPrefixOfHighest {h : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {d : Fin 4} {sign : ℤ} {l : List ℕ} (j : ℕ)
    (hl : l.length = 2 * j + 1) (hp : HighestStartPrefixFrom h x n d sign 0 l) :
    BoundedOddStartPrefix n j :=
  ⟨l, hl, sortedLT_of_highestStartPrefixFrom hp,
    fun _ hk => lt_orderedStartBound_of_mem_highestStartPrefixFrom hp hk⟩

@[simp] theorem boundedOddStartPrefixOfHighest_val {h : Lattice → ℤ} {x : Lattice}
    {n : ℕ} {d : Fin 4} {sign : ℤ} {l : List ℕ} (j : ℕ)
    (hl : l.length = 2 * j + 1) (hp : HighestStartPrefixFrom h x n d sign 0 l) :
    (boundedOddStartPrefixOfHighest j hl hp).1 = l := rfl

/-- The literal stage with `2 * j + 1` ordered crossings. -/
def oddOrderedCrossingEvent (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ)
    (j : ℕ) : Set Environment :=
  {ω | HasOrderedCrossings (normalizedHeight ω) x n d sign (2 * j + 1)}

/-- Different bounded lists of the same length give disjoint highest-start
prefix cells, by greedy-prefix uniqueness. -/
theorem disjoint_boundedOddStartPrefixEvent {x : Lattice} {n : ℕ} {d : Fin 4}
    {sign : ℤ} {j : ℕ} {l k : BoundedOddStartPrefix n j} (hlk : l ≠ k) :
    Disjoint (highestStartPrefixEvent x n d sign l.1)
      (highestStartPrefixEvent x n d sign k.1) := by
  apply Set.disjoint_left.mpr
  intro ω hωl hωk
  apply hlk
  apply Subtype.ext
  exact highestStartPrefixFrom_unique_of_length_eq hωl hωk (l.2.1.trans k.2.1.symm)

/-- All bounded start-list cells of one odd length exactly partition the
literal ordered-crossing event at that length. -/
theorem iUnion_boundedOddStartPrefixEvent (x : Lattice) (n : ℕ) (d : Fin 4)
    (sign : ℤ) (j : ℕ) :
    (⋃ l : BoundedOddStartPrefix n j,
      highestStartPrefixEvent x n d sign l.1) =
      oddOrderedCrossingEvent x n d sign j := by
  ext ω
  simp only [Set.mem_iUnion, highestStartPrefixEvent, oddOrderedCrossingEvent]
  constructor
  · rintro ⟨l, hp⟩
    have hm := hasOrderedCrossings_of_highestStartPrefixFrom hp
    rwa [l.2.1] at hm
  · intro hm
    obtain ⟨l, hl, hp⟩ :=
      (hasOrderedCrossings_iff_exists_highestStartPrefix
        (normalizedHeight ω) x n d sign (2 * j + 1)).mp hm
    exact ⟨boundedOddStartPrefixOfHighest j hl hp, hp⟩

/-- Refining every bounded start-list cell by its canonical finite path
catalogue still gives exactly the literal odd ordered-crossing event. -/
theorem iUnion_boundedOddStartPrefix_boxedCanonicalPrefixPathEvent
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (j : ℕ) :
    (⋃ l : BoundedOddStartPrefix n j, ⋃ p : BoxedPrefixPathFamily x n l.1,
      boxedCanonicalPrefixPathEvent x n d sign l.1 p) =
      oddOrderedCrossingEvent x n d sign j := by
  ext ω
  simp only [Set.mem_iUnion, boxedCanonicalPrefixPathEvent,
    canonicalPrefixPathEvent, oddOrderedCrossingEvent]
  constructor
  · rintro ⟨l, p, hcanon⟩
    have hp := (highestStartPrefixPathData_of_isCanonical hcanon).1
    have hm := hasOrderedCrossings_of_highestStartPrefixFrom hp
    rwa [l.2.1] at hm
  · intro hm
    obtain ⟨l, hl, hp⟩ :=
      (hasOrderedCrossings_iff_exists_highestStartPrefix
        (normalizedHeight ω) x n d sign (2 * j + 1)).mp hm
    obtain ⟨p, hcanon⟩ := exists_boxedCanonicalPrefixPathFamily hp
    exact ⟨boundedOddStartPrefixOfHighest j hl hp, p, hcanon⟩

/-- Exact finite measure summation over all bounded start-list cells, with
arbitrary measurable restrictions in their original positions. -/
theorem sum_measureReal_inter_boundedOddStartPrefixEvent
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (j : ℕ)
    (A E : Set Environment) (hA : MeasurableSet A) (hE : MeasurableSet E)
    (μ : Measure Environment) [IsFiniteMeasure μ] :
    (∑ l : BoundedOddStartPrefix n j,
      μ.real (A ∩ (highestStartPrefixEvent x n d sign l.1 ∩ E))) =
      μ.real (A ∩ (oddOrderedCrossingEvent x n d sign j ∩ E)) := by
  have hdis : Pairwise (Function.onFun Disjoint
      (fun l : BoundedOddStartPrefix n j =>
        A ∩ (highestStartPrefixEvent x n d sign l.1 ∩ E))) := by
    intro l k hlk
    exact (disjoint_boundedOddStartPrefixEvent
      (x := x) (n := n) (d := d) (sign := sign) hlk).mono
      (fun _ h => h.2.1) (fun _ h => h.2.1)
  have hmeas : ∀ l : BoundedOddStartPrefix n j,
      MeasurableSet (A ∩ (highestStartPrefixEvent x n d sign l.1 ∩ E)) := by
    intro l
    exact hA.inter ((isClopen_highestStartPrefixEvent x n d sign l.1).2.measurableSet.inter hE)
  calc
    _ = μ.real (⋃ l : BoundedOddStartPrefix n j,
        A ∩ (highestStartPrefixEvent x n d sign l.1 ∩ E)) :=
      (measureReal_iUnion_fintype hdis hmeas).symm
    _ = μ.real (A ∩ ((⋃ l : BoundedOddStartPrefix n j,
        highestStartPrefixEvent x n d sign l.1) ∩ E)) := by
      rw [Set.iUnion_inter, Set.inter_iUnion]
    _ = _ := by rw [iUnion_boundedOddStartPrefixEvent]

/-- Exact finite measure summation over the two-level finite catalogue of all
bounded start lists and all canonical path families on each list. -/
theorem sum_measureReal_inter_allStartListCanonicalPrefixPathEvent
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (j : ℕ)
    (A E : Set Environment) (hA : MeasurableSet A) (hE : MeasurableSet E)
    (μ : Measure Environment) [IsFiniteMeasure μ] :
    (∑ l : BoundedOddStartPrefix n j, ∑ p : BoxedPrefixPathFamily x n l.1,
      μ.real (A ∩ (boxedCanonicalPrefixPathEvent x n d sign l.1 p ∩ E))) =
      μ.real (A ∩ (oddOrderedCrossingEvent x n d sign j ∩ E)) := by
  calc
    _ = ∑ l : BoundedOddStartPrefix n j,
        μ.real (A ∩ (highestStartPrefixEvent x n d sign l.1 ∩ E)) := by
      apply Finset.sum_congr rfl
      intro l _
      exact sum_measureReal_inter_boxedCanonicalPrefixPathEvent
        x n d sign l.1 A E hA hE μ
    _ = _ := sum_measureReal_inter_boundedOddStartPrefixEvent
      x n d sign j A E hA hE μ

/-- Sum the literal next-even and list-dependent blocker bounds over every
bounded odd highest-start list and every canonical path family. -/
theorem sum_measureReal_allStartList_nextEven_add_prefixBlock_le_odd
    (x : Lattice) (n : ℕ) (d : Fin 4) (j : ℕ)
    (E : Set Environment) (hE : MeasurableSet E)
    (μ : Measure Environment) [IsFiniteMeasure μ] :
    (∑ l : BoundedOddStartPrefix n j, ∑ p : BoxedPrefixPathFamily x n l.1,
      μ.real ({ω | HasOrderedCrossings (normalizedHeight ω) x n d 1
          (2 * (j + 1))} ∩
        (boxedCanonicalPrefixPathEvent x n d 1 l.1 p ∩ E))) +
    (∑ l : BoundedOddStartPrefix n j, ∑ p : BoxedPrefixPathFamily x n l.1,
      μ.real (highestStartPrefixBlock x n d l.1 ∩
        (boxedCanonicalPrefixPathEvent x n d 1 l.1 p ∩ E))) ≤
      μ.real (oddOrderedCrossingEvent x n d 1 j ∩ E) := by
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ l : BoundedOddStartPrefix n j,
        μ.real (highestStartPrefixEvent x n d 1 l.1 ∩ E) := by
      apply Finset.sum_le_sum
      intro l _
      exact sum_measureReal_nextEven_add_prefixBlock_le_startPrefix
        j l.2.1 E hE μ
    _ = μ.real (Set.univ ∩ (oddOrderedCrossingEvent x n d 1 j ∩ E)) := by
      simpa only [Set.univ_inter] using
        sum_measureReal_inter_boundedOddStartPrefixEvent
          x n d 1 j Set.univ E MeasurableSet.univ hE μ
    _ = _ := by rw [Set.univ_inter]

/-- Positive-denominator conditional form of the all-start-list accounting
bound.  Both numerators retain every list and every canonical path family. -/
theorem sum_measureReal_allStartList_nextEven_ratio_add_prefixBlock_ratio_le_one
    (x : Lattice) (n : ℕ) (d : Fin 4) (j : ℕ)
    (E : Set Environment) (hE : MeasurableSet E)
    (μ : Measure Environment) [IsFiniteMeasure μ]
    (hden : 0 < μ.real (oddOrderedCrossingEvent x n d 1 j ∩ E)) :
    (∑ l : BoundedOddStartPrefix n j, ∑ p : BoxedPrefixPathFamily x n l.1,
      μ.real ({ω | HasOrderedCrossings (normalizedHeight ω) x n d 1
          (2 * (j + 1))} ∩
        (boxedCanonicalPrefixPathEvent x n d 1 l.1 p ∩ E))) /
      μ.real (oddOrderedCrossingEvent x n d 1 j ∩ E) +
    (∑ l : BoundedOddStartPrefix n j, ∑ p : BoxedPrefixPathFamily x n l.1,
      μ.real (highestStartPrefixBlock x n d l.1 ∩
        (boxedCanonicalPrefixPathEvent x n d 1 l.1 p ∩ E))) /
      μ.real (oddOrderedCrossingEvent x n d 1 j ∩ E) ≤ 1 := by
  have hsum := sum_measureReal_allStartList_nextEven_add_prefixBlock_le_odd
    x n d j E hE μ
  rw [← add_div, div_le_iff₀ hden]
  simpa using hsum

end
end SquareIce.CrossingFirstMoment.OrderedNextPair.CanonicalRefinement.AllStartLists
