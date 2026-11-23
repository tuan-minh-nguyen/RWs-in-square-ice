import SquareIce.TorusLimit.OneSiteComponentMerging

/-!
# The profile-weighted local law for a one-site insertion

This file lifts the proved component-merging argument from conditional sign
averages to the literal `2^k` absolute-profile weights.  Let `B` be a positive
wiring set.  We assume that every old *free* component has a representative
adjacent to the inserted vertex `v`, and that the inserted component does not
meet `B`.  Old components already meeting `B` are unrestricted: insertion
cannot make them free.

Consequently the inserted profile has exactly one free component.  If the old
profile has `r` free components, its weight is `2^r` and the inserted profile's
weight is `2`.  The normalized mass of the old profile in the exact two-fiber
uniform mixture is therefore `2^r / (2^r + 2)`.  This is the no-new-boundary-
contact case of the local weight calculation in DCHLRR,
arXiv:1911.00092v2, Proposition 2.2, under the explicit further restriction
that there are no old free components away from the neighbours of `v`.

The two-fiber mixture is not an asserted outer law.  Full CBC/FKG, a general
`2^{k_v}` formula with unrelated free components, and an outer profile
comparison remain outside this module's scope.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance weightedAbsoluteHeightLocalLawPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 800000

/-- Positive wiring survives changing one value at a site outside the wired
 set, since all the other absolute heights are unchanged. -/
lemma positiveBoundaryCondition_insertion_of_not_mem {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B) :
    ∀ u ∈ B, 0 < torusHeightAt η.1 u := by
  intro u huB
  have huv : u ≠ v := by
    intro huv
    apply hvB
    rwa [← huv]
  rw [hins.eq_of_ne u huv]
  exact hB u huB

/-- An old component touching `B` still touches `B` after applying the actual
 insertion component map. -/
lemma touches_insertionComponentMap_of_touches {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (c : PositiveComponent ξ) (hc : ComponentTouches ξ B c) :
    ComponentTouches η B (insertionComponentMap hins c) := by
  obtain ⟨u, huB, hu⟩ := hc
  rw [← hu, insertionComponentMap_mk]
  exact ⟨insertionOldVertex hins u, huB, rfl⟩

/-- The existing merging theorem, restated for a free old component. -/
lemma insertion_component_eq_inserted_of_free_adj {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hnbr : ∀ c : FreeComponent ξ B, ∃ u : positiveSupport ξ,
      (positiveSupportGraph ξ).connectedComponentMk u = c.1 ∧
        (torusGraph n).Adj u.1 v)
    (c : FreeComponent ξ B) :
    insertionComponentMap hins c.1 = insertedComponent hins := by
  obtain ⟨u, hu, huv⟩ := hnbr c
  rw [← hu]
  exact insertionComponentMap_eq_insertedComponent_of_adj hins u huv

/-- A new component which avoids `B` is the inserted component.  If its
 representative were an old boundary-touching component, preservation of
 touching would contradict freeness; otherwise the all-free-adjacent hypothesis
 supplies an edge to the inserted vertex. -/
lemma connectedComponentMk_eq_inserted_of_not_touches {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hnbr : ∀ c : FreeComponent ξ B, ∃ u : positiveSupport ξ,
      (positiveSupportGraph ξ).connectedComponentMk u = c.1 ∧
        (torusGraph n).Adj u.1 v)
    (u : positiveSupport η)
    (huB : ¬ ComponentTouches η B
      ((positiveSupportGraph η).connectedComponentMk u)) :
    (positiveSupportGraph η).connectedComponentMk u = insertedComponent hins := by
  by_cases huv : u.1 = v
  · have hu : u = ⟨v, hins.new_pos⟩ := Subtype.ext huv
    rw [hu]
    rfl
  · have huold : 0 < torusHeightAt ξ.1 u.1 := by
      rw [← hins.eq_of_ne u.1 huv]
      exact u.2
    let u' : positiveSupport ξ := ⟨u.1, huold⟩
    let c : PositiveComponent ξ := (positiveSupportGraph ξ).connectedComponentMk u'
    have hu : insertionOldVertex hins u' = u := Subtype.ext rfl
    have hmap : insertionComponentMap hins c =
        (positiveSupportGraph η).connectedComponentMk u := by
      rw [insertionComponentMap_mk, hu]
    have hcB : ¬ ComponentTouches ξ B c := by
      intro hc
      apply huB
      rw [← hmap]
      exact touches_insertionComponentMap_of_touches hins B c hc
    let cfree : FreeComponent ξ B := ⟨c, hcB⟩
    have hm := insertion_component_eq_inserted_of_free_adj hins B hnbr cfree
    rw [hmap] at hm
    exact hm

/-- Every new free component is the inserted component. -/
theorem freeComponent_eq_inserted_of_all_free_adj {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hnbr : ∀ c : FreeComponent ξ B, ∃ u : positiveSupport ξ,
      (positiveSupportGraph ξ).connectedComponentMk u = c.1 ∧
        (torusGraph n).Adj u.1 v)
    (c : FreeComponent η B) :
    c.1 = insertedComponent hins := by
  exact SimpleGraph.ConnectedComponent.ind
    (fun u hu => connectedComponentMk_eq_inserted_of_not_touches
      hins B hnbr u hu) c.1 c.2

/-- Under the stated freeness hypotheses there is exactly one free component
 after insertion, namely the inserted component. -/
theorem card_freeComponent_inserted_eq_one {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hnbr : ∀ c : FreeComponent ξ B, ∃ u : positiveSupport ξ,
      (positiveSupportGraph ξ).connectedComponentMk u = c.1 ∧
        (torusGraph n).Adj u.1 v)
    (hnewfree : ¬ ComponentTouches η B (insertedComponent hins)) :
    Fintype.card (FreeComponent η B) = 1 := by
  rw [Fintype.card_eq_one_iff]
  let insertedFree : FreeComponent η B := ⟨insertedComponent hins, hnewfree⟩
  refine ⟨insertedFree, fun c => ?_⟩
  apply Subtype.ext
  exact freeComponent_eq_inserted_of_all_free_adj hins B hnbr c

/-- The real `2^k` profile weight is exactly the cardinality of the positively
 wired signed fiber. -/
lemma positiveBoundaryWeight_eq_card {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ξ : PositiveBoundaryProfile n B) :
    positiveBoundaryWeight ξ = (Fintype.card (BoundaryHeightFiber ξ.1 B) : ℝ) := by
  rw [positiveBoundaryWeight, card_boundaryHeightFiber ξ.1 B ξ.2]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- The disjoint union of two actual signed fibers over the same wiring set. -/
abbrev InsertionFiberSum {n : ℕ} [NeZero n] {B : Set (Vertex n)}
    (ξ η : PositiveBoundaryProfile n B) :=
  BoundaryHeightFiber ξ.1 B ⊕ BoundaryHeightFiber η.1 B

/-- The old-profile event on the disjoint union of the two signed fibers. -/
def insertionOldProfileIndicator {n : ℕ} [NeZero n] {B : Set (Vertex n)}
    (ξ η : PositiveBoundaryProfile n B) : InsertionFiberSum ξ η → ℝ
  | .inl _ => 1
  | .inr _ => 0

/-- Uniform expectation on the finite disjoint union of the two actual signed
 fibers. -/
noncomputable def insertionOldProfileAverage {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ξ η : PositiveBoundaryProfile n B) : ℝ :=
  𝔼 q : InsertionFiberSum ξ η, insertionOldProfileIndicator ξ η q

/-- The old-profile probability is literally the ratio of the two DCHLRR
 weights; no replacement sign or profile model is involved. -/
theorem insertionOldProfileAverage_eq_weight_ratio {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ξ η : PositiveBoundaryProfile n B) :
    insertionOldProfileAverage ξ η = positiveBoundaryWeight ξ /
      (positiveBoundaryWeight ξ + positiveBoundaryWeight η) := by
  have hsum : (∑ q : InsertionFiberSum ξ η,
      insertionOldProfileIndicator ξ η q) =
      (Fintype.card (BoundaryHeightFiber ξ.1 B) : ℝ) := by
    rw [Fintype.sum_sum_type]
    simp only [insertionOldProfileIndicator, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, mul_zero, add_zero]
  unfold insertionOldProfileAverage
  rw [Fintype.expect_eq_sum_div_card, hsum, Fintype.card_sum]
  simp only [Nat.cast_add]
  rw [positiveBoundaryWeight_eq_card ξ, positiveBoundaryWeight_eq_card η]

/-- **Exact profile weights for the one-site step.**  Both terms are the literal
 DCHLRR `2^k` weights on actual positively wired signed fibers. -/
theorem positiveBoundaryWeight_insertion_pair {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B)
    (hnbr : ∀ c : FreeComponent ξ B, ∃ u : positiveSupport ξ,
      (positiveSupportGraph ξ).connectedComponentMk u = c.1 ∧
        (torusGraph n).Adj u.1 v)
    (hnewfree : ¬ ComponentTouches η B (insertedComponent hins)) :
    let ξB : PositiveBoundaryProfile n B := ⟨ξ, hB⟩
    let ηB : PositiveBoundaryProfile n B :=
      ⟨η, positiveBoundaryCondition_insertion_of_not_mem hins B hB hvB⟩
    positiveBoundaryWeight ξB = (2 : ℝ) ^ Fintype.card (FreeComponent ξ B) ∧
      positiveBoundaryWeight ηB = 2 := by
  dsimp only
  refine ⟨rfl, ?_⟩
  rw [positiveBoundaryWeight,
    card_freeComponent_inserted_eq_one hins B hnbr hnewfree, pow_one]

/-- **Normalized two-fiber insertion probability.**  Conditional on the exact
 uniform union of the old and inserted positively wired absolute-profile
 fibers, the old profile has mass `2^r / (2^r + 2)`. -/
theorem insertion_oldProfile_weighted_probability {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B)
    (hnbr : ∀ c : FreeComponent ξ B, ∃ u : positiveSupport ξ,
      (positiveSupportGraph ξ).connectedComponentMk u = c.1 ∧
        (torusGraph n).Adj u.1 v)
    (hnewfree : ¬ ComponentTouches η B (insertedComponent hins)) :
    let ξB : PositiveBoundaryProfile n B := ⟨ξ, hB⟩
    let ηB : PositiveBoundaryProfile n B :=
      ⟨η, positiveBoundaryCondition_insertion_of_not_mem hins B hB hvB⟩
    positiveBoundaryWeight ξB /
        (positiveBoundaryWeight ξB + positiveBoundaryWeight ηB) =
      (2 : ℝ) ^ Fintype.card (FreeComponent ξ B) /
        ((2 : ℝ) ^ Fintype.card (FreeComponent ξ B) + 2) := by
  dsimp only
  obtain ⟨hold, hnew⟩ := positiveBoundaryWeight_insertion_pair
    hins B hB hvB hnbr hnewfree
  rw [hold, hnew]

/-- The same formula with DCHLRR's denominator order `2 + 2^r`. -/
theorem insertion_zero_probability_formula {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B)
    (hnbr : ∀ c : FreeComponent ξ B, ∃ u : positiveSupport ξ,
      (positiveSupportGraph ξ).connectedComponentMk u = c.1 ∧
        (torusGraph n).Adj u.1 v)
    (hnewfree : ¬ ComponentTouches η B (insertedComponent hins)) :
    let ξB : PositiveBoundaryProfile n B := ⟨ξ, hB⟩
    let ηB : PositiveBoundaryProfile n B :=
      ⟨η, positiveBoundaryCondition_insertion_of_not_mem hins B hB hvB⟩
    positiveBoundaryWeight ξB /
        (positiveBoundaryWeight ξB + positiveBoundaryWeight ηB) =
      (2 : ℝ) ^ Fintype.card (FreeComponent ξ B) /
        (2 + (2 : ℝ) ^ Fintype.card (FreeComponent ξ B)) := by
  dsimp only
  obtain ⟨hold, hnew⟩ := positiveBoundaryWeight_insertion_pair
    hins B hB hvB hnbr hnewfree
  rw [hold, hnew]
  congr 1
  exact add_comm _ _

/-- **Actual uniform signed-fiber probability.**  The old-profile indicator
 has expectation `2^r/(2+2^r)` on the disjoint union of the two genuine signed
 fibers. -/
theorem insertion_oldProfile_average_formula {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B)
    (hnbr : ∀ c : FreeComponent ξ B, ∃ u : positiveSupport ξ,
      (positiveSupportGraph ξ).connectedComponentMk u = c.1 ∧
        (torusGraph n).Adj u.1 v)
    (hnewfree : ¬ ComponentTouches η B (insertedComponent hins)) :
    let ξB : PositiveBoundaryProfile n B := ⟨ξ, hB⟩
    let ηB : PositiveBoundaryProfile n B :=
      ⟨η, positiveBoundaryCondition_insertion_of_not_mem hins B hB hvB⟩
    insertionOldProfileAverage ξB ηB =
      (2 : ℝ) ^ Fintype.card (FreeComponent ξ B) /
        (2 + (2 : ℝ) ^ Fintype.card (FreeComponent ξ B)) := by
  dsimp only
  rw [insertionOldProfileAverage_eq_weight_ratio]
  exact insertion_zero_probability_formula hins B hB hvB hnbr hnewfree

/-- If at least one old free component is merged, the old profile carries at
 least half the exact two-fiber mass. -/
theorem insertion_oldProfile_probability_ge_half {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B)
    (hnbr : ∀ c : FreeComponent ξ B, ∃ u : positiveSupport ξ,
      (positiveSupportGraph ξ).connectedComponentMk u = c.1 ∧
        (torusGraph n).Adj u.1 v)
    (hnewfree : ¬ ComponentTouches η B (insertedComponent hins))
    [Nonempty (FreeComponent ξ B)] :
    let ξB : PositiveBoundaryProfile n B := ⟨ξ, hB⟩
    let ηB : PositiveBoundaryProfile n B :=
      ⟨η, positiveBoundaryCondition_insertion_of_not_mem hins B hB hvB⟩
    (1 : ℝ) / 2 ≤ positiveBoundaryWeight ξB /
      (positiveBoundaryWeight ξB + positiveBoundaryWeight ηB) := by
  dsimp only
  obtain ⟨hold, hnew⟩ := positiveBoundaryWeight_insertion_pair
    hins B hB hvB hnbr hnewfree
  rw [hold, hnew]
  have hr : 1 ≤ Fintype.card (FreeComponent ξ B) := Fintype.card_pos
  have hp : (2 : ℝ) ≤ 2 ^ Fintype.card (FreeComponent ξ B) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr
  apply (le_div_iff₀ (by positivity : (0 : ℝ) <
    2 ^ Fintype.card (FreeComponent ξ B) + 2)).2
  nlinarith [show (0 : ℝ) < 2 ^ Fintype.card (FreeComponent ξ B) by positivity]

end
end SquareIce.TorusLimit
