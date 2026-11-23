import SquareIce.TorusLimit.BoundarySignProbability

/-!
# Positive-component merging under a one-site height insertion

Raising a zero-height torus vertex to height two forces all its neighbours to
have height one.  Thus the inserted positive vertex is adjacent in the genuine
positive-support graph to every old positive component next to it.  This file
proves the resulting component map and exact conditional sign-law comparison.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Raise exactly one torus vertex class by two in a nonnegative height. -/
def raisedHeightValue {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n) (x : Lattice) : ℤ :=
  ξ.1.1.1 x + if vertexMod n x = v then 2 else 0

lemma raisedHeightValue_period {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n) (x z : Lattice)
    (hz : vertexMod n z = 0) :
    raisedHeightValue ξ v (x + z) = raisedHeightValue ξ v x := by
  have hm : vertexMod n (x + z) = vertexMod n x := by
    rw [vertexMod_add, hz, add_zero]
  unfold raisedHeightValue
  rw [torusHeight_apply_of_vertexMod_eq n hm, hm]

/-- The one-site raise is again a periodic normalized height, provided the
origin is not the raised vertex and the old value there is zero. -/
def raisedTorusHeight {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n)
    (hv : torusHeightAt ξ.1 v = 0) (h0 : v ≠ vertexMod n 0) : TorusHeight n where
  val :=
    { val := raisedHeightValue ξ v
      property := by
        constructor
        · simp [raisedHeightValue, Ne.symm h0, ξ.1.1.2.1]
        · intro x y hxy
          have hstep := ξ.1.1.2.2 x y hxy
          by_cases hx : vertexMod n x = v
          · by_cases hy : vertexMod n y = v
            · simpa only [raisedHeightValue, if_pos hx, if_pos hy,
                add_sub_add_right_eq_sub] using hstep
            · have hx0 : ξ.1.1.1 x = 0 := by
                calc
                  ξ.1.1.1 x = torusHeightAt ξ.1 v :=
                    (torusHeightAt_eq_of_vertexMod ξ.1 hx).symm
                  _ = 0 := hv
              have hy1 : ξ.1.1.1 y = 1 := by
                rw [hx0, zero_sub, abs_neg, abs_of_nonneg (ξ.2 y)] at hstep
                exact hstep
              simp [raisedHeightValue, hx, hy, hx0, hy1]
          · by_cases hy : vertexMod n y = v
            · have hy0 : ξ.1.1.1 y = 0 := by
                calc
                  ξ.1.1.1 y = torusHeightAt ξ.1 v :=
                    (torusHeightAt_eq_of_vertexMod ξ.1 hy).symm
                  _ = 0 := hv
              have hx1 : ξ.1.1.1 x = 1 := by
                rw [hy0, sub_zero, abs_of_nonneg (ξ.2 x)] at hstep
                exact hstep
              simp [raisedHeightValue, hx, hy, hx1, hy0]
            · simpa [raisedHeightValue, hx, hy] using hstep }
  property x := by
    constructor
    · apply raisedHeightValue_period
      simp [vertexMod]
    · apply raisedHeightValue_period
      simp [vertexMod]

/-- The raised height as an object of the nonnegative-height lattice. -/
def raisedNonnegativeTorusHeight {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n)
    (hv : torusHeightAt ξ.1 v = 0) (h0 : v ≠ vertexMod n 0) :
    NonnegativeTorusHeight n :=
  ⟨raisedTorusHeight ξ v hv h0, fun x => by
    exact add_nonneg (ξ.2 x) (by split <;> norm_num)⟩

@[simp] lemma raisedNonnegativeTorusHeight_apply {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n)
    (hv : torusHeightAt ξ.1 v = 0) (h0 : v ≠ vertexMod n 0) (x : Lattice) :
    (raisedNonnegativeTorusHeight ξ v hv h0).1.1.1 x =
      ξ.1.1.1 x + if vertexMod n x = v then 2 else 0 := rfl

/-- Two actual absolute profiles related by inserting positivity at `v` and
changing no other vertex. -/
structure ProfileInsertion {n : ℕ} [NeZero n]
    (ξ η : NonnegativeTorusHeight n) (v : Vertex n) : Prop where
  old_zero : torusHeightAt ξ.1 v = 0
  new_pos : 0 < torusHeightAt η.1 v
  eq_of_ne : ∀ u, u ≠ v → torusHeightAt η.1 u = torusHeightAt ξ.1 u

/-- The explicit raise is a profile insertion. -/
theorem profileInsertion_raised {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n)
    (hv : torusHeightAt ξ.1 v = 0) (h0 : v ≠ vertexMod n 0) :
    ProfileInsertion ξ (raisedNonnegativeTorusHeight ξ v hv h0) v where
  old_zero := hv
  new_pos := by
    change 0 < (raisedNonnegativeTorusHeight ξ v hv h0).1.1.1
      (planeRepresentative v)
    rw [raisedNonnegativeTorusHeight_apply, vertexMod_planeRepresentative]
    have hp : ξ.1.1.1 (planeRepresentative v) = 0 := hv
    simp [hp]
  eq_of_ne u hu := by
    change (raisedNonnegativeTorusHeight ξ v hv h0).1.1.1
      (planeRepresentative u) = torusHeightAt ξ.1 u
    rw [raisedNonnegativeTorusHeight_apply, if_neg]
    · simp only [add_zero]
      rfl
    · rwa [vertexMod_planeRepresentative]

/-- Include an old positive vertex in the support after insertion. -/
def insertionOldVertex {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (u : positiveSupport ξ) : positiveSupport η :=
  ⟨u.1, by
    have huv : u.1 ≠ v := by
      intro huv
      have hu0 : torusHeightAt ξ.1 u.1 = 0 := by rw [huv]; exact hins.old_zero
      exact (ne_of_gt u.2) hu0
    change 0 < torusHeightAt η.1 u.1
    rw [hins.eq_of_ne u.1 huv]
    exact u.2⟩

@[simp] lemma insertionOldVertex_coe {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (u : positiveSupport ξ) :
    (insertionOldVertex hins u).1 = u.1 := rfl

/-- The support inclusion is a homomorphism of the actual induced
positive-support graphs. -/
def insertionGraphHom {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) :
    positiveSupportGraph ξ →g positiveSupportGraph η where
  toFun := insertionOldVertex hins
  map_rel' := by
    intro a b hab
    exact hab

/-- The canonical map from old positive components to their possibly merged
components after insertion. -/
def insertionComponentMap {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) :
    PositiveComponent ξ → PositiveComponent η :=
  SimpleGraph.ConnectedComponent.map (insertionGraphHom hins)

@[simp] lemma insertionComponentMap_mk {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (u : positiveSupport ξ) :
    insertionComponentMap hins ((positiveSupportGraph ξ).connectedComponentMk u) =
      (positiveSupportGraph η).connectedComponentMk (insertionOldVertex hins u) := rfl

/-- Every old positive component adjacent to the inserted site merges with the
new vertex's component. -/
theorem insertionComponentMap_eq_new_of_adj {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (u : positiveSupport ξ)
    (huv : (torusGraph n).Adj u.1 v) :
    insertionComponentMap hins ((positiveSupportGraph ξ).connectedComponentMk u) =
      (positiveSupportGraph η).connectedComponentMk ⟨v, hins.new_pos⟩ := by
  rw [insertionComponentMap_mk]
  apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
  exact huv

/-- The component containing the newly inserted positive vertex. -/
def insertedComponent {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) : PositiveComponent η :=
  (positiveSupportGraph η).connectedComponentMk ⟨v, hins.new_pos⟩

lemma insertionComponentMap_eq_insertedComponent_of_adj {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (u : positiveSupport ξ)
    (huv : (torusGraph n).Adj u.1 v) :
    insertionComponentMap hins ((positiveSupportGraph ξ).connectedComponentMk u) =
      insertedComponent hins :=
  insertionComponentMap_eq_new_of_adj hins u huv

lemma insertedComponent_touches {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) :
    ComponentTouches η ({v} : Set (Vertex n)) (insertedComponent hins) := by
  exact ⟨⟨v, hins.new_pos⟩, by simp, rfl⟩

lemma not_componentTouches_empty {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (c : PositiveComponent ξ) :
    ¬ ComponentTouches ξ (∅ : Set (Vertex n)) c := by
  rintro ⟨u, hu, -⟩
  simp at hu

/-- With no wired vertices, a collection of `r` components contributes exactly
`r` independent signs, even before any insertion takes place. -/
lemma card_freeComponentsIn_empty {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (S : Finset (PositiveComponent ξ)) :
    (freeComponentsIn ξ (∅ : Set (Vertex n)) S).card = S.card := by
  classical
  apply Finset.card_bij (fun c _hc => c.1)
  · intro c hc
    exact (Finset.mem_filter.mp hc).2
  · intro a _ha b _hb hab
    exact Subtype.ext hab
  · intro c hc
    let c' : FreeComponent ξ (∅ : Set (Vertex n)) :=
      ⟨c, not_componentTouches_empty ξ c⟩
    refine ⟨c', ?_, rfl⟩
    simp [freeComponentsIn, c', hc]

/-- Exact unconditional sign-cylinder probability on an absolute-height fiber. -/
theorem boundaryPositiveCylinderAverage_empty_boundary {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (S : Finset (PositiveComponent ξ)) :
    boundaryFiberAverage ξ (∅ : Set (Vertex n)) (fun h =>
        if (∀ c ∈ S, fiberSign h.1 c = true) then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ S.card)⁻¹ := by
  rw [boundaryPositiveCylinderAverage_eq ξ (∅ : Set (Vertex n)) (by simp) S,
    card_freeComponentsIn_empty]

/-- All selected old components adjacent to the inserted vertex collapse to
one component in the new positive-support graph. -/
lemma insertion_image_eq_singleton {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (S : Finset (PositiveComponent ξ))
    (hS0 : S.Nonempty)
    (hS : ∀ c ∈ S, ∃ u : positiveSupport ξ,
      (positiveSupportGraph ξ).connectedComponentMk u = c ∧
        (torusGraph n).Adj u.1 v) :
    S.image (insertionComponentMap hins) = {insertedComponent hins} := by
  classical
  ext d
  simp only [Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨u, rfl, huv⟩ := hS c hc
    exact insertionComponentMap_eq_insertedComponent_of_adj hins u huv
  · intro hd
    subst d
    obtain ⟨c, hc⟩ := hS0
    obtain ⟨u, hu, huv⟩ := hS c hc
    refine ⟨c, hc, ?_⟩
    rw [← hu]
    exact insertionComponentMap_eq_insertedComponent_of_adj hins u huv

/-- **Exact one-site component-merging probability comparison.**  If every
component in a nonempty family `S` has a representative adjacent to `v`, then
its unconditional positive cylinder has probability `2^(-|S|)`.  Raising and
positively wiring `v` merges the whole family with the inserted vertex, so the
corresponding positive cylinder has probability one.  Both averages are the
actual normalized conditional uniform laws on their respective signed fibers. -/
theorem insertion_merging_cylinder_probabilities {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (S : Finset (PositiveComponent ξ))
    (hS0 : S.Nonempty)
    (hS : ∀ c ∈ S, ∃ u : positiveSupport ξ,
      (positiveSupportGraph ξ).connectedComponentMk u = c ∧
        (torusGraph n).Adj u.1 v) :
    boundaryFiberAverage ξ (∅ : Set (Vertex n)) (fun h =>
        if (∀ c ∈ S, fiberSign h.1 c = true) then (1 : ℝ) else 0) =
          ((2 : ℝ) ^ S.card)⁻¹ ∧
      boundaryFiberAverage η ({v} : Set (Vertex n)) (fun h =>
        if (∀ c ∈ S.image (insertionComponentMap hins),
            fiberSign h.1 c = true) then (1 : ℝ) else 0) = 1 := by
  refine ⟨boundaryPositiveCylinderAverage_empty_boundary ξ S, ?_⟩
  have hv : ∀ u ∈ ({v} : Set (Vertex n)), 0 < torusHeightAt η.1 u := by
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact hins.new_pos
  rw [insertion_image_eq_singleton hins S hS0 hS]
  simpa only [Finset.mem_singleton, forall_eq] using
    boundaryPositiveSingletonAverage_eq_one_of_touches η ({v} : Set (Vertex n))
      hv (insertedComponent_touches hins)

/-- In particular, insertion increases the selected positive-cylinder
probability from `2^(-|S|)` to one. -/
theorem insertion_merging_cylinder_probability_le {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (S : Finset (PositiveComponent ξ))
    (hS0 : S.Nonempty)
    (hS : ∀ c ∈ S, ∃ u : positiveSupport ξ,
      (positiveSupportGraph ξ).connectedComponentMk u = c ∧
        (torusGraph n).Adj u.1 v) :
    boundaryFiberAverage ξ (∅ : Set (Vertex n)) (fun h =>
        if (∀ c ∈ S, fiberSign h.1 c = true) then (1 : ℝ) else 0) ≤
      boundaryFiberAverage η ({v} : Set (Vertex n)) (fun h =>
        if (∀ c ∈ S.image (insertionComponentMap hins),
            fiberSign h.1 c = true) then (1 : ℝ) else 0) := by
  obtain ⟨h0, h1⟩ := insertion_merging_cylinder_probabilities hins S hS0 hS
  rw [h0, h1]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

/-- Adjacent torus vertices also have unit height difference; this descends the
planar adjacency witnesses used by `torusGraph`. -/
lemma abs_torusHeightAt_sub_of_adj {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) {u v : Vertex n}
    (huv : (torusGraph n).Adj u v) :
    |torusHeightAt ξ.1 u - torusHeightAt ξ.1 v| = 1 := by
  obtain ⟨-, x, y, hxy, hx, hy⟩ := huv
  rw [torusHeightAt_eq_of_vertexMod ξ.1 hx,
    torusHeightAt_eq_of_vertexMod ξ.1 hy]
  exact ξ.1.1.2.2 x y hxy

/-- Every graph neighbour of a zero-height vertex has absolute height one and
hence belongs to the old positive support. -/
def adjacentZeroPositiveSupport {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) {v : Vertex n}
    (hv : torusHeightAt ξ.1 v = 0) {u : Vertex n}
    (huv : (torusGraph n).Adj u v) : positiveSupport ξ :=
  ⟨u, by
    change 0 < torusHeightAt ξ.1 u
    have hh := abs_torusHeightAt_sub_of_adj ξ huv
    have hu0 : 0 ≤ torusHeightAt ξ.1 u := ξ.2 (planeRepresentative u)
    rw [hv, sub_zero, abs_of_nonneg hu0] at hh
    omega⟩

@[simp] lemma adjacentZeroPositiveSupport_coe {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) {v : Vertex n}
    (hv : torusHeightAt ξ.1 v = 0) {u : Vertex n}
    (huv : (torusGraph n).Adj u v) :
    (adjacentZeroPositiveSupport ξ hv huv).1 = u := rfl

/-- The explicit zero-to-two raise, instantiated at one adjacent old
component: its fair sign becomes deterministic after insertion and wiring. -/
theorem raised_singleton_cylinder_probabilities {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n)
    (hv : torusHeightAt ξ.1 v = 0) (h0 : v ≠ vertexMod n 0)
    {u : Vertex n} (huv : (torusGraph n).Adj u v) :
    boundaryFiberAverage ξ (∅ : Set (Vertex n)) (fun h =>
        if (∀ c ∈ ({(positiveSupportGraph ξ).connectedComponentMk
          (adjacentZeroPositiveSupport ξ hv huv)} : Finset (PositiveComponent ξ)),
            fiberSign h.1 c = true) then (1 : ℝ) else 0) = (2 : ℝ)⁻¹ ∧
      boundaryFiberAverage (raisedNonnegativeTorusHeight ξ v hv h0)
        ({v} : Set (Vertex n)) (fun h =>
        if fiberSign h.1 (insertedComponent (profileInsertion_raised ξ v hv h0)) =
            true then (1 : ℝ) else 0) = 1 := by
  let u' : positiveSupport ξ := adjacentZeroPositiveSupport ξ hv huv
  have hins := profileInsertion_raised ξ v hv h0
  obtain ⟨hold, hnew⟩ := insertion_merging_cylinder_probabilities hins
    ({(positiveSupportGraph ξ).connectedComponentMk u'} : Finset (PositiveComponent ξ))
    (Finset.singleton_nonempty _) (by
      intro c hc
      rw [Finset.mem_singleton.mp hc]
      exact ⟨u', rfl, huv⟩)
  constructor
  · simpa only [Finset.card_singleton, pow_one] using hold
  · rw [insertion_image_eq_singleton hins _ (Finset.singleton_nonempty _) (by
        intro c hc
        rw [Finset.mem_singleton.mp hc]
        exact ⟨u', rfl, huv⟩)] at hnew
    simpa only [Finset.mem_singleton, forall_eq] using hnew

/-- If every selected component avoids the wired set, its signs contribute
exactly `S.card` independent coordinates. -/
lemma card_freeComponentsIn_of_all_free {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n))
    (S : Finset (PositiveComponent ξ))
    (hfree : ∀ c ∈ S, ¬ ComponentTouches ξ B c) :
    (freeComponentsIn ξ B S).card = S.card := by
  classical
  apply Finset.card_bij (fun c _hc => c.1)
  · intro c hc
    exact (Finset.mem_filter.mp hc).2
  · intro a _ha b _hb hab
    exact Subtype.ext hab
  · intro c hc
    let c' : FreeComponent ξ B := ⟨c, hfree c hc⟩
    refine ⟨c', ?_, rfl⟩
    simp [freeComponentsIn, c', hc]

/-- **One-site merging with arbitrary pre-existing positive wiring.**  The
selected old components are required to be free of `B` and adjacent to `v`.
After insertion all their images are wired through `B ∪ {v}`. -/
theorem insertion_merging_cylinder_probabilities_with_boundary {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (S : Finset (PositiveComponent ξ)) (hS0 : S.Nonempty)
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B)
    (hfree : ∀ c ∈ S, ¬ ComponentTouches ξ B c)
    (hS : ∀ c ∈ S, ∃ u : positiveSupport ξ,
      (positiveSupportGraph ξ).connectedComponentMk u = c ∧
        (torusGraph n).Adj u.1 v) :
    boundaryFiberAverage ξ B (fun h =>
        if (∀ c ∈ S, fiberSign h.1 c = true) then (1 : ℝ) else 0) =
          ((2 : ℝ) ^ S.card)⁻¹ ∧
      boundaryFiberAverage η (B ∪ {v}) (fun h =>
        if (∀ c ∈ S.image (insertionComponentMap hins),
            fiberSign h.1 c = true) then (1 : ℝ) else 0) = 1 := by
  have hBnew : ∀ u ∈ B ∪ {v}, 0 < torusHeightAt η.1 u := by
    intro u hu
    rcases hu with huB | huv
    · have huv : u ≠ v := by
        intro huv
        apply hvB
        rwa [← huv]
      rw [hins.eq_of_ne u huv]
      exact hB u huB
    · rw [Set.mem_singleton_iff.mp huv]
      exact hins.new_pos
  constructor
  · rw [boundaryPositiveCylinderAverage_eq ξ B hB S,
      card_freeComponentsIn_of_all_free ξ B S hfree]
  · rw [insertion_image_eq_singleton hins S hS0 hS]
    have ht : ComponentTouches η (B ∪ {v}) (insertedComponent hins) :=
      ComponentTouches.mono (show ({v} : Set (Vertex n)) ⊆ B ∪ {v} from
        Set.subset_union_right) (insertedComponent_touches hins)
    simpa only [Finset.mem_singleton, forall_eq] using
      boundaryPositiveSingletonAverage_eq_one_of_touches η (B ∪ {v}) hBnew ht

/-- Probability comparison form of the arbitrarily wired insertion theorem. -/
theorem insertion_merging_cylinder_probability_le_with_boundary {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (S : Finset (PositiveComponent ξ)) (hS0 : S.Nonempty)
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B)
    (hfree : ∀ c ∈ S, ¬ ComponentTouches ξ B c)
    (hS : ∀ c ∈ S, ∃ u : positiveSupport ξ,
      (positiveSupportGraph ξ).connectedComponentMk u = c ∧
        (torusGraph n).Adj u.1 v) :
    boundaryFiberAverage ξ B (fun h =>
        if (∀ c ∈ S, fiberSign h.1 c = true) then (1 : ℝ) else 0) ≤
      boundaryFiberAverage η (B ∪ {v}) (fun h =>
        if (∀ c ∈ S.image (insertionComponentMap hins),
            fiberSign h.1 c = true) then (1 : ℝ) else 0) := by
  obtain ⟨h0, h1⟩ := insertion_merging_cylinder_probabilities_with_boundary
    hins B S hS0 hB hvB hfree hS
  rw [h0, h1]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

end
end SquareIce.TorusLimit
