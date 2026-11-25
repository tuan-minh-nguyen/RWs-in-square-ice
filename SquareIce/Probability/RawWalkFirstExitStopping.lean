import SquareIce.Probability.RawWalkFirstExitArrival

/-!
# Raw first exit is a skeleton stopping time

The least spatial exit `rawFirstExit` is a stopping time for the literal
position-generated filtration `tiledSkeletonFiltration`.  The proof uses only
positions through the current skeleton index.  It also gives the corresponding
statement for the native completed-choice filtration
`correctedSkeletonFiltration`; at index `n+1` that filtration contains exactly
the choices needed to decide exit by index `n+1`.

The `WithTop ℕ` value is unchanged: no exit means `⊤`, and no finite-hitting
assumption is made.  These are discrete skeleton results, not a stopping-time
construction for the real-time corrected natural filtration.
-/

open Function MeasureTheory Set
open scoped NNReal

namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryCellTrial

noncomputable section

/-- The exit-by-`n` fibre is precisely the existing bounded raw-exit event.
In particular, the `⊤` branch belongs to none of these fibres. -/
private lemma rawFirstExit_le_iff_mem_rawExitWithin_aux
    (a : ℝ) (start : Lattice) (n : ℕ) (C : ℕ → Choice) :
    rawFirstExit a start C ≤ (n : WithTop ℕ) ↔ C ∈ rawExitWithin a start n := by
  rw [mem_rawExitWithin_iff]
  cases h : rawFirstExit a start C with
  | top => simp
  | coe k => simp

/-- A position through index `k` determines the embedded displacement norm at
index `k`.  This is measurability for the actual position-generated past. -/
private lemma stronglyMeasurable_rawDisplacementNorm_natural_aux
    (start : Lattice) (k : ℕ) :
    StronglyMeasurable[tiledSkeletonFiltration start k]
      (fun C : ℕ → Choice =>
        ‖SquareIce.euclideanEmbed (displacement start C k)‖) := by
  have hp : StronglyMeasurable[tiledSkeletonFiltration start k]
      (tiledWalkPositionProcess start k) :=
    Filtration.stronglyAdapted_natural _ k
  have hd : Measurable[tiledSkeletonFiltration start k]
      (fun C : ℕ → Choice => displacement start C k) :=
    (measurable_of_countable (fun x : Lattice => x - start)).comp hp.measurable
  exact (measurable_norm.comp
    ((measurable_of_countable SquareIce.euclideanEmbed).comp hd)).stronglyMeasurable

/-- **Raw first spatial exit is an optional time for the actual lattice-position
filtration.**  Exit by `n` is visible from positions `0, …, n`; no exit remains
`⊤` and is never converted to a finite fallback. -/
theorem isStoppingTime_rawFirstExit_natural
    (a : ℝ) (start : Lattice) :
    IsStoppingTime (tiledSkeletonFiltration start) (rawFirstExit a start) := by
  intro n
  have hset : {C : ℕ → Choice | rawFirstExit a start C ≤ (n : WithTop ℕ)} =
      rawExitWithin a start n := by
    ext C
    exact rawFirstExit_le_iff_mem_rawExitWithin_aux a start n C
  change MeasurableSet[tiledSkeletonFiltration start n]
    {C : ℕ → Choice | rawFirstExit a start C ≤ (n : WithTop ℕ)}
  rw [hset]
  have hunion : rawExitWithin a start n =
      ⋃ k ∈ Finset.range (n + 1), {C : ℕ → Choice |
        a ≤ ‖SquareIce.euclideanEmbed (displacement start C k)‖} := by
    ext C
    simp [rawExitWithin]
  rw [hunion]
  apply MeasurableSet.biUnion (Set.to_countable _)
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (tiledSkeletonFiltration start).mono hkn _
    ((stronglyMeasurable_rawDisplacementNorm_natural_aux start k).measurable
      measurableSet_Ici)

/-- At completed-choice time `n+1`, every displacement norm through `n+1` is
measurable from choices `0, …, n`. -/
private lemma stronglyMeasurable_rawDisplacementNorm_prefix_aux
    (start : Lattice) {n k : ℕ} (hk : k ≤ n + 1) :
    StronglyMeasurable[Filtration.piLE n]
      (fun C : ℕ → Choice =>
        ‖SquareIce.euclideanEmbed (displacement start C k)‖) := by
  apply stronglyMeasurable_of_dependsOn_piLE
  intro C D hCD
  have hw : walkState start C k = walkState start D k := by
    apply walkState_congr_of_choice_prefix
    intro j hj
    exact hCD j (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le hj hk))
  simp only [displacement, hw]

/-- The same raw exit is a stopping time for the native completed-choice
filtration.  The zero-time fibre is constant; at successor times the strict
choice prefix contains exactly the required information. -/
theorem isStoppingTime_rawFirstExit_correctedSkeleton
    (a : ℝ) (start : Lattice) :
    IsStoppingTime correctedSkeletonFiltration (rawFirstExit a start) := by
  intro n
  have hset : {C : ℕ → Choice | rawFirstExit a start C ≤ (n : WithTop ℕ)} =
      rawExitWithin a start n := by
    ext C
    exact rawFirstExit_le_iff_mem_rawExitWithin_aux a start n C
  change MeasurableSet[correctedSkeletonFiltration n]
    {C : ℕ → Choice | rawFirstExit a start C ≤ (n : WithTop ℕ)}
  rw [hset]
  cases n with
  | zero =>
      have hzero : rawExitWithin a start 0 =
          if a ≤ 0 then (Set.univ : Set (ℕ → Choice)) else ∅ := by
        ext C
        simp [rawExitWithin, displacement_zero, SquareIce.euclideanEmbed_zero]
      change MeasurableSet[(⊥ : MeasurableSpace (ℕ → Choice))]
        (rawExitWithin a start 0)
      rw [hzero]
      split_ifs <;> simp
  | succ n =>
      change MeasurableSet[Filtration.piLE n] (rawExitWithin a start (n + 1))
      have hunion : rawExitWithin a start (n + 1) =
          ⋃ k ∈ Finset.range (n + 2), {C : ℕ → Choice |
            a ≤ ‖SquareIce.euclideanEmbed (displacement start C k)‖} := by
        ext C
        simp [rawExitWithin, Nat.lt_succ_iff]
      rw [hunion]
      apply MeasurableSet.biUnion (Set.to_countable _)
      intro k hk
      have hkn : k ≤ n + 1 := by
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact (stronglyMeasurable_rawDisplacementNorm_prefix_aux start hkn).measurable
        measurableSet_Ici

end
end SquareIce.FullPlaneWalk
