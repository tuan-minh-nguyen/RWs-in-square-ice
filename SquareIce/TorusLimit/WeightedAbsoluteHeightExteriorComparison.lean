import SquareIce.TorusLimit.WeightedAbsoluteHeightLocalLaw

/-!
# General one-site weights and ordered zero-height comparison

This module removes the two restrictive combinatorial hypotheses from
`WeightedAbsoluteHeightLocalLaw`: old free components away from the inserted
vertex are retained, and the inserted component may meet the wired set.  The
resulting two-fiber probabilities are DCHLRR's two formulas
`2^k/(2+2^k)` and `2^k/(1+2^k)`, with `k` counting only the free old
components adjacent to the inserted vertex.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance weightedExteriorComparisonPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

set_option maxHeartbeats 800000

/-- A positive component has a representative adjacent to `v`. -/
abbrev ComponentAdjacent {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n)
    (c : PositiveComponent ξ) : Prop :=
  ∃ u : positiveSupport ξ,
    (positiveSupportGraph ξ).connectedComponentMk u = c ∧
      (torusGraph n).Adj u.1 v

/-- The old free components counted by `k_v` in DCHLRR Proposition 2.2. -/
abbrev AdjacentFreeComponent {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n)) (v : Vertex n) :=
  {c : FreeComponent ξ B // ComponentAdjacent ξ v c.1}

/-- Old free components which are not adjacent to the inserted vertex. -/
abbrev RemoteFreeComponent {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n)) (v : Vertex n) :=
  {c : FreeComponent ξ B // ¬ ComponentAdjacent ξ v c.1}

/-- The new free components other than the inserted one. -/
abbrev NoninsertedFreeComponent {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n)) :=
  {c : FreeComponent η B // c.1 ≠ insertedComponent hins}

/-- New free components equal to the inserted one. -/
abbrev InsertedFreeComponent {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n)) :=
  {c : FreeComponent η B // c.1 = insertedComponent hins}

/-- Remove a newly positive vertex which is not the inserted one. -/
def insertionOldVertexOfNe {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (u : positiveSupport η)
    (hu : u.1 ≠ v) : positiveSupport ξ :=
  ⟨u.1, by
    change 0 < torusHeightAt ξ.1 u.1
    rw [← hins.eq_of_ne u.1 hu]
    exact u.2⟩

@[simp] lemma insertionOldVertexOfNe_coe {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (u : positiveSupport η)
    (hu : u.1 ≠ v) :
    (insertionOldVertexOfNe hins u hu).1 = u.1 := rfl

lemma insertionOldVertex_ne {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (u : positiveSupport ξ) :
    (insertionOldVertex hins u).1 ≠ v := by
  intro hu
  have hzero : torusHeightAt ξ.1 u.1 = 0 := by
    rw [show u.1 = v from hu]
    exact hins.old_zero
  exact (ne_of_gt u.2) hzero

/-- A walk avoiding the inserted vertex descends to the old positive-support
graph.  This proves that only adjacent old components can merge with the
inserted component. -/
lemma reachable_old_of_new_walk_avoid {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) {a b : positiveSupport η}
    (ha : a.1 ≠ v) (hb : b.1 ≠ v)
    (p : (positiveSupportGraph η).Walk a b)
    (hp : ∀ z ∈ p.support, z.1 ≠ v) :
    (positiveSupportGraph ξ).Reachable
      (insertionOldVertexOfNe hins a ha)
      (insertionOldVertexOfNe hins b hb) := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a c b hac p ih =>
      have hc : c.1 ≠ v := hp c (by simp)
      have htail : ∀ z ∈ p.support, z.1 ≠ v := by
        intro z hz
        exact hp z (by simp [hz])
      have holdadj : (positiveSupportGraph ξ).Adj
          (insertionOldVertexOfNe hins a ha)
          (insertionOldVertexOfNe hins c hc) := hac
      exact holdadj.reachable.trans (ih hc hb htail)

/-- Only an old component adjacent to the inserted vertex can be mapped to the
inserted component. -/
lemma componentAdjacent_of_map_eq_inserted {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (u : positiveSupport ξ)
    (hmap : insertionComponentMap hins
      ((positiveSupportGraph ξ).connectedComponentMk u) = insertedComponent hins) :
    ComponentAdjacent ξ v ((positiveSupportGraph ξ).connectedComponentMk u) := by
  have hr : (positiveSupportGraph η).Reachable
      (insertionOldVertex hins u) ⟨v, hins.new_pos⟩ :=
    SimpleGraph.ConnectedComponent.exact hmap
  apply hr.elim_path
  intro p
  have hne : insertionOldVertex hins u ≠ ⟨v, hins.new_pos⟩ := by
    intro h
    exact insertionOldVertex_ne hins u (congrArg Subtype.val h)
  have hnil : ¬p.1.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  have hadj : (positiveSupportGraph η).Adj p.1.penultimate ⟨v, hins.new_pos⟩ :=
    p.1.adj_penultimate hnil
  have hnot : (⟨v, hins.new_pos⟩ : positiveSupport η) ∉ p.1.dropLast.support := by
    have hp' : (p.1.dropLast.concat hadj).IsPath := by
      rw [p.1.concat_dropLast hadj]
      exact p.2
    exact ((SimpleGraph.Walk.concat_isPath_iff hadj).mp hp').2
  have havoid : ∀ z ∈ p.1.dropLast.support, z.1 ≠ v := by
    intro z hz hzv
    apply hnot
    have hz' : z = ⟨v, hins.new_pos⟩ := Subtype.ext hzv
    exact hz' ▸ hz
  have hw : p.1.penultimate.1 ≠ v := by
    intro hw
    apply hadj.ne
    exact Subtype.ext hw
  have hr_old := reachable_old_of_new_walk_avoid hins
    (insertionOldVertex_ne hins u) hw p.1.dropLast havoid
  let w : positiveSupport ξ :=
    insertionOldVertexOfNe hins p.1.penultimate hw
  refine ⟨w, ?_, hadj⟩
  apply SimpleGraph.ConnectedComponent.eq.mpr
  exact hr_old.symm

lemma insertionComponentMap_eq_inserted_iff {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (c : PositiveComponent ξ) :
    insertionComponentMap hins c = insertedComponent hins ↔
      ComponentAdjacent ξ v c := by
  constructor
  · intro hmap
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h u => exact componentAdjacent_of_map_eq_inserted hins u hmap
  · rintro ⟨u, rfl, huv⟩
    exact insertionComponentMap_eq_insertedComponent_of_adj hins u huv

@[simp] lemma insertionOldVertexOfNe_insertionOldVertex {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (u : positiveSupport ξ) :
    insertionOldVertexOfNe hins (insertionOldVertex hins u)
      (insertionOldVertex_ne hins u) = u := by
  exact Subtype.ext rfl

@[simp] lemma insertionComponentMap_oldOfNe {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (u : positiveSupport η) (hu : u.1 ≠ v) :
    insertionComponentMap hins
      ((positiveSupportGraph ξ).connectedComponentMk
        (insertionOldVertexOfNe hins u hu)) =
      (positiveSupportGraph η).connectedComponentMk u := by
  rw [insertionComponentMap_mk]
  congr 1

/-- Any walk between old vertices in a noninserted new component avoids `v`. -/
lemma new_walk_avoid_of_map_ne_inserted {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) {a b : positiveSupport ξ}
    (hne : insertionComponentMap hins
      ((positiveSupportGraph ξ).connectedComponentMk a) ≠ insertedComponent hins)
    (p : (positiveSupportGraph η).Walk
      (insertionOldVertex hins a) (insertionOldVertex hins b)) :
    ∀ z ∈ p.support, z.1 ≠ v := by
  intro z hz hzv
  apply hne
  rw [insertionComponentMap_mk]
  apply SimpleGraph.ConnectedComponent.sound
  have hr : (positiveSupportGraph η).Reachable (insertionOldVertex hins a) z :=
    (p.takeUntil z hz).reachable
  have hz' : z = ⟨v, hins.new_pos⟩ := Subtype.ext hzv
  rw [hz'] at hr
  exact hr

/-- The component map is injective on old components not mapped to the
inserted component. -/
lemma oldComponentMk_eq_of_map_eq_of_ne_inserted {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (a b : positiveSupport ξ)
    (hne : insertionComponentMap hins
      ((positiveSupportGraph ξ).connectedComponentMk a) ≠ insertedComponent hins)
    (hmap : insertionComponentMap hins
      ((positiveSupportGraph ξ).connectedComponentMk a) =
      insertionComponentMap hins
        ((positiveSupportGraph ξ).connectedComponentMk b)) :
    (positiveSupportGraph ξ).connectedComponentMk a =
      (positiveSupportGraph ξ).connectedComponentMk b := by
  have hr : (positiveSupportGraph η).Reachable
      (insertionOldVertex hins a) (insertionOldVertex hins b) :=
    SimpleGraph.ConnectedComponent.exact hmap
  apply hr.elim
  intro p
  apply SimpleGraph.ConnectedComponent.eq.mpr
  have hr_old := reachable_old_of_new_walk_avoid hins
    (insertionOldVertex_ne hins a) (insertionOldVertex_ne hins b) p
    (new_walk_avoid_of_map_ne_inserted hins hne p)
  simpa only [insertionOldVertexOfNe_insertionOldVertex] using hr_old

lemma oldComponent_eq_of_map_eq_of_ne_inserted {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (c d : PositiveComponent ξ)
    (hne : insertionComponentMap hins c ≠ insertedComponent hins)
    (hmap : insertionComponentMap hins c = insertionComponentMap hins d) :
    c = d := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h a =>
      induction d using SimpleGraph.ConnectedComponent.ind with
      | h b => exact oldComponentMk_eq_of_map_eq_of_ne_inserted hins a b hne hmap

lemma insertionComponentMap_ne_inserted_of_remote {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) {B : Set (Vertex n)}
    (c : RemoteFreeComponent ξ B v) :
    insertionComponentMap hins c.1.1 ≠ insertedComponent hins := by
  intro h
  exact c.2 ((insertionComponentMap_eq_inserted_iff hins c.1.1).mp h)

/-- Boundary contacts of a remote old component are exactly preserved by the
insertion.  The hypothesis `v ∉ B` is what prevents a new contact at the
inserted vertex itself. -/
lemma touches_old_of_map_touches_remote {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n)) (hvB : v ∉ B)
    (c : RemoteFreeComponent ξ B v)
    (ht : ComponentTouches η B (insertionComponentMap hins c.1.1)) :
    ComponentTouches ξ B c.1.1 := by
  obtain ⟨w, hwB, hw⟩ := ht
  have hwv : w.1 ≠ v := by
    intro hwv
    apply hvB
    rwa [← hwv]
  let b : positiveSupport ξ := insertionOldVertexOfNe hins w hwv
  have hmap : insertionComponentMap hins
      ((positiveSupportGraph ξ).connectedComponentMk b) =
      insertionComponentMap hins c.1.1 := by
    rw [insertionComponentMap_oldOfNe, hw]
  have hne : insertionComponentMap hins
      ((positiveSupportGraph ξ).connectedComponentMk b) ≠ insertedComponent hins := by
    rw [hmap]
    exact insertionComponentMap_ne_inserted_of_remote hins c
  exact ⟨b, hwB, oldComponent_eq_of_map_eq_of_ne_inserted hins _ _ hne hmap⟩

/-- Every noninserted new free component comes from a remote old free
component. -/
lemma exists_remote_free_of_new_component {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (d : PositiveComponent η) (hdfree : ¬ ComponentTouches η B d)
    (hdne : d ≠ insertedComponent hins) :
    ∃ c : RemoteFreeComponent ξ B v,
      insertionComponentMap hins c.1.1 = d := by
  induction d using SimpleGraph.ConnectedComponent.ind with
  | h u =>
      have huv : u.1 ≠ v := by
        intro huv
        apply hdne
        have hu : u = ⟨v, hins.new_pos⟩ := Subtype.ext huv
        rw [hu]
        rfl
      let a : positiveSupport ξ := insertionOldVertexOfNe hins u huv
      have hmap : insertionComponentMap hins
          ((positiveSupportGraph ξ).connectedComponentMk a) =
          (positiveSupportGraph η).connectedComponentMk u :=
        insertionComponentMap_oldOfNe hins u huv
      have hadj : ¬ ComponentAdjacent ξ v
          ((positiveSupportGraph ξ).connectedComponentMk a) := by
        intro ha
        apply hdne
        rw [← hmap]
        exact (insertionComponentMap_eq_inserted_iff hins _).mpr ha
      have hfree : ¬ ComponentTouches ξ B
          ((positiveSupportGraph ξ).connectedComponentMk a) := by
        intro ha
        apply hdfree
        rw [← hmap]
        exact touches_insertionComponentMap_of_touches hins B _ ha
      exact ⟨⟨⟨_, hfree⟩, hadj⟩, hmap⟩

/-- The inserted component meets the old wiring exactly when an adjacent old
component already met it. -/
lemma inserted_touches_iff_exists_adjacent_touches {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n)) (hvB : v ∉ B) :
    ComponentTouches η B (insertedComponent hins) ↔
      ∃ c : PositiveComponent ξ,
        ComponentAdjacent ξ v c ∧ ComponentTouches ξ B c := by
  constructor
  · rintro ⟨w, hwB, hw⟩
    have hwv : w.1 ≠ v := by
      intro hwv
      apply hvB
      rwa [← hwv]
    let b : positiveSupport ξ := insertionOldVertexOfNe hins w hwv
    have hmap : insertionComponentMap hins
        ((positiveSupportGraph ξ).connectedComponentMk b) = insertedComponent hins := by
      rw [insertionComponentMap_oldOfNe]
      exact hw
    exact ⟨(positiveSupportGraph ξ).connectedComponentMk b,
      (insertionComponentMap_eq_inserted_iff hins _).mp hmap, ⟨b, hwB, rfl⟩⟩
  · rintro ⟨c, hadj, htouch⟩
    rw [← (insertionComponentMap_eq_inserted_iff hins c).mpr hadj]
    exact touches_insertionComponentMap_of_touches hins B c htouch

/-- Send a remote old free component to the corresponding noninserted new
free component. -/
def insertionRemoteFreeMap {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n)) (hvB : v ∉ B)
    (c : RemoteFreeComponent ξ B v) : NoninsertedFreeComponent hins B :=
  ⟨⟨insertionComponentMap hins c.1.1, by
      intro ht
      exact c.1.2 (touches_old_of_map_touches_remote hins B hvB c ht)⟩,
    insertionComponentMap_ne_inserted_of_remote hins c⟩

lemma insertionRemoteFreeMap_injective {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n)) (hvB : v ∉ B) :
    Function.Injective (insertionRemoteFreeMap hins B hvB) := by
  intro c d hcd
  apply Subtype.ext
  apply Subtype.ext
  apply oldComponent_eq_of_map_eq_of_ne_inserted hins _ _
    (insertionComponentMap_ne_inserted_of_remote hins c)
  exact congrArg (fun z : NoninsertedFreeComponent hins B => z.1.1) hcd

lemma insertionRemoteFreeMap_surjective {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n)) (hvB : v ∉ B) :
    Function.Surjective (insertionRemoteFreeMap hins B hvB) := by
  intro d
  obtain ⟨c, hc⟩ := exists_remote_free_of_new_component hins B d.1.1 d.1.2 d.2
  refine ⟨c, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hc

/-- Remote old free components and noninserted new free components are in
actual component-preserving bijection. -/
noncomputable def insertionRemoteFreeEquiv {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n)) (hvB : v ∉ B) :
    RemoteFreeComponent ξ B v ≃ NoninsertedFreeComponent hins B :=
  Equiv.ofBijective (insertionRemoteFreeMap hins B hvB)
    ⟨insertionRemoteFreeMap_injective hins B hvB,
      insertionRemoteFreeMap_surjective hins B hvB⟩

lemma card_free_eq_adjacent_add_remote {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (B : Set (Vertex n)) (v : Vertex n) :
    Fintype.card (FreeComponent ξ B) =
      Fintype.card (AdjacentFreeComponent ξ B v) +
        Fintype.card (RemoteFreeComponent ξ B v) := by
  have h := Fintype.card_congr
    (Equiv.sumCompl (fun c : FreeComponent ξ B => ComponentAdjacent ξ v c.1))
  simpa only [Fintype.card_sum] using h.symm

lemma card_new_free_eq_inserted_add_remote {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n)) (hvB : v ∉ B) :
    Fintype.card (FreeComponent η B) =
      Fintype.card (InsertedFreeComponent hins B) +
        Fintype.card (RemoteFreeComponent ξ B v) := by
  have h := Fintype.card_congr
    (Equiv.sumCompl (fun c : FreeComponent η B => c.1 = insertedComponent hins))
  have hr := Fintype.card_congr (insertionRemoteFreeEquiv hins B hvB)
  simp only [Fintype.card_sum] at h
  change Fintype.card (InsertedFreeComponent hins B) +
    Fintype.card (NoninsertedFreeComponent hins B) =
      Fintype.card (FreeComponent η B) at h
  rw [← h, ← hr]

lemma card_insertedFree_eq_one {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hfree : ¬ ComponentTouches η B (insertedComponent hins)) :
    Fintype.card (InsertedFreeComponent hins B) = 1 := by
  rw [Fintype.card_eq_one_iff]
  let c : InsertedFreeComponent hins B := ⟨⟨insertedComponent hins, hfree⟩, rfl⟩
  refine ⟨c, ?_⟩
  intro d
  apply Subtype.ext
  apply Subtype.ext
  exact d.2

lemma card_insertedFree_eq_zero {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (htouch : ComponentTouches η B (insertedComponent hins)) :
    Fintype.card (InsertedFreeComponent hins B) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun c => c.1.2 ?_⟩
  rw [c.2]
  exact htouch

/-- The two possibilities for the exact free-component count after insertion.
There are no hypotheses on unrelated components. -/
lemma insertion_free_card_cases {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n)) (hvB : v ∉ B) :
    Fintype.card (FreeComponent ξ B) =
        Fintype.card (AdjacentFreeComponent ξ B v) +
          Fintype.card (RemoteFreeComponent ξ B v) ∧
      (ComponentTouches η B (insertedComponent hins) →
        Fintype.card (FreeComponent η B) =
          Fintype.card (RemoteFreeComponent ξ B v)) ∧
      (¬ ComponentTouches η B (insertedComponent hins) →
        Fintype.card (FreeComponent η B) =
          Fintype.card (RemoteFreeComponent ξ B v) + 1) := by
  refine ⟨card_free_eq_adjacent_add_remote ξ B v, ?_, ?_⟩
  · intro ht
    rw [card_new_free_eq_inserted_add_remote hins B hvB,
      card_insertedFree_eq_zero hins B ht, zero_add]
  · intro ht
    rw [card_new_free_eq_inserted_add_remote hins B hvB,
      card_insertedFree_eq_one hins B ht]
    omega

lemma insertion_power_ratio_no_contact (k r : ℕ) :
    (2 : ℝ) ^ (k + r) / ((2 : ℝ) ^ (k + r) + (2 : ℝ) ^ (r + 1)) =
      (2 : ℝ) ^ k / (2 + (2 : ℝ) ^ k) := by
  rw [pow_add, pow_add, pow_one]
  have hr : (2 : ℝ) ^ r ≠ 0 := by positivity
  calc
    2 ^ k * 2 ^ r / (2 ^ k * 2 ^ r + 2 ^ r * 2) =
        2 ^ k * 2 ^ r / ((2 ^ k + 2) * 2 ^ r) := by ring
    _ = 2 ^ k / (2 ^ k + 2) := mul_div_mul_right _ _ hr
    _ = 2 ^ k / (2 + 2 ^ k) := by rw [add_comm]

lemma insertion_power_ratio_contact (k r : ℕ) :
    (2 : ℝ) ^ (k + r) / ((2 : ℝ) ^ (k + r) + (2 : ℝ) ^ r) =
      (2 : ℝ) ^ k / (1 + (2 : ℝ) ^ k) := by
  rw [pow_add]
  have hr : (2 : ℝ) ^ r ≠ 0 := by positivity
  calc
    2 ^ k * 2 ^ r / (2 ^ k * 2 ^ r + 2 ^ r) =
        2 ^ k * 2 ^ r / ((2 ^ k + 1) * 2 ^ r) := by ring
    _ = 2 ^ k / (2 ^ k + 1) := mul_div_mul_right _ _ hr
    _ = 2 ^ k / (1 + 2 ^ k) := by rw [add_comm]

/-- **General no-contact one-site law.** Unrelated old free components remain
in both fibers and cancel from the ratio; `k` counts only free components
adjacent to the inserted vertex. -/
theorem insertion_oldProfile_average_no_contact_general {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B)
    (hfree : ¬ ComponentTouches η B (insertedComponent hins)) :
    let ξB : PositiveBoundaryProfile n B := ⟨ξ, hB⟩
    let ηB : PositiveBoundaryProfile n B :=
      ⟨η, positiveBoundaryCondition_insertion_of_not_mem hins B hB hvB⟩
    insertionOldProfileAverage ξB ηB =
      (2 : ℝ) ^ Fintype.card (AdjacentFreeComponent ξ B v) /
        (2 + (2 : ℝ) ^ Fintype.card (AdjacentFreeComponent ξ B v)) := by
  dsimp only
  rw [insertionOldProfileAverage_eq_weight_ratio]
  obtain ⟨hold, -, hnew⟩ := insertion_free_card_cases hins B hvB
  rw [positiveBoundaryWeight, positiveBoundaryWeight, hold, hnew hfree]
  exact insertion_power_ratio_no_contact _ _

/-- **General boundary-contact one-site law.** When the inserted component is
wired, its sign supplies no new factor, giving the denominator `1 + 2^k`. -/
theorem insertion_oldProfile_average_contact_general {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B)
    (htouch : ComponentTouches η B (insertedComponent hins)) :
    let ξB : PositiveBoundaryProfile n B := ⟨ξ, hB⟩
    let ηB : PositiveBoundaryProfile n B :=
      ⟨η, positiveBoundaryCondition_insertion_of_not_mem hins B hB hvB⟩
    insertionOldProfileAverage ξB ηB =
      (2 : ℝ) ^ Fintype.card (AdjacentFreeComponent ξ B v) /
        (1 + (2 : ℝ) ^ Fintype.card (AdjacentFreeComponent ξ B v)) := by
  dsimp only
  rw [insertionOldProfileAverage_eq_weight_ratio]
  obtain ⟨hold, hnew, -⟩ := insertion_free_card_cases hins B hvB
  rw [positiveBoundaryWeight, positiveBoundaryWeight, hold, hnew htouch]
  exact insertion_power_ratio_contact _ _

/-- Explicitly raising a zero height to two therefore has both DCHLRR local
laws, without a no-new-contact or all-components-adjacent premise. -/
theorem raised_oldProfile_average_cases_general {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n)
    (hv : torusHeightAt ξ.1 v = 0) (h0 : v ≠ vertexMod n 0)
    (B : Set (Vertex n)) (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (hvB : v ∉ B) :
    let hins := profileInsertion_raised ξ v hv h0
    let ξB : PositiveBoundaryProfile n B := ⟨ξ, hB⟩
    let ηB : PositiveBoundaryProfile n B :=
      ⟨raisedNonnegativeTorusHeight ξ v hv h0,
        positiveBoundaryCondition_insertion_of_not_mem hins B hB hvB⟩
    (¬ ComponentTouches (raisedNonnegativeTorusHeight ξ v hv h0) B
        (insertedComponent hins) →
      insertionOldProfileAverage ξB ηB =
        (2 : ℝ) ^ Fintype.card (AdjacentFreeComponent ξ B v) /
          (2 + (2 : ℝ) ^ Fintype.card (AdjacentFreeComponent ξ B v))) ∧
    (ComponentTouches (raisedNonnegativeTorusHeight ξ v hv h0) B
        (insertedComponent hins) →
      insertionOldProfileAverage ξB ηB =
        (2 : ℝ) ^ Fintype.card (AdjacentFreeComponent ξ B v) /
          (1 + (2 : ℝ) ^ Fintype.card (AdjacentFreeComponent ξ B v))) := by
  dsimp only
  exact ⟨insertion_oldProfile_average_no_contact_general
      (profileInsertion_raised ξ v hv h0) B hB hvB,
    insertion_oldProfile_average_contact_general
      (profileInsertion_raised ξ v hv h0) B hB hvB⟩

/-- Positive supports are monotone for pointwise-ordered nonnegative heights. -/
def positiveSupportOfHeightLe {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n}
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    (u : positiveSupport ξ) : positiveSupport η :=
  ⟨u.1, lt_of_lt_of_le u.2 (hξη u.1)⟩

/-- The inclusion of positive-support graphs induced by ordered heights. -/
def positiveSupportGraphHomOfHeightLe {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n}
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u) :
    positiveSupportGraph ξ →g positiveSupportGraph η where
  toFun := positiveSupportOfHeightLe hξη
  map_rel' := by
    intro a b hab
    exact hab

/-- The positive-component map associated with ordered heights. -/
def orderedComponentMap {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n}
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u) :
    PositiveComponent ξ → PositiveComponent η :=
  SimpleGraph.ConnectedComponent.map (positiveSupportGraphHomOfHeightLe hξη)

@[simp] lemma orderedComponentMap_mk {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n}
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    (u : positiveSupport ξ) :
    orderedComponentMap hξη ((positiveSupportGraph ξ).connectedComponentMk u) =
      (positiveSupportGraph η).connectedComponentMk
        (positiveSupportOfHeightLe hξη u) := rfl

lemma orderedComponentMap_touches {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n}
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    {Bξ Bη : Set (Vertex n)} (hBB : Bξ ⊆ Bη)
    {c : PositiveComponent ξ} (hc : ComponentTouches ξ Bξ c) :
    ComponentTouches η Bη (orderedComponentMap hξη c) := by
  obtain ⟨u, huB, rfl⟩ := hc
  exact ⟨positiveSupportOfHeightLe hξη u, hBB huB, rfl⟩

/-- Choose a representative witnessing adjacency of a component. -/
noncomputable def adjacentRepresentative {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {v : Vertex n} {c : PositiveComponent ξ}
    (hc : ComponentAdjacent ξ v c) : positiveSupport ξ :=
  Classical.choose hc

lemma adjacentRepresentative_spec {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {v : Vertex n} {c : PositiveComponent ξ}
    (hc : ComponentAdjacent ξ v c) :
    (positiveSupportGraph ξ).connectedComponentMk (adjacentRepresentative hc) = c ∧
      (torusGraph n).Adj (adjacentRepresentative hc).1 v :=
  Classical.choose_spec hc

/-- Select a lower-profile component corresponding to an adjacent component
of the higher profile.  The common-neighbour hypothesis is exactly the
all-neighbours-agree case in the DCHLRR one-site argument. -/
noncomputable def orderedComparisonComponentOf {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (_hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    (hnbr : ∀ u, (torusGraph n).Adj u v →
      0 < torusHeightAt η.1 u → 0 < torusHeightAt ξ.1 u)
    {c : PositiveComponent η} (hc : ComponentAdjacent η v c) :
    PositiveComponent ξ := by
  let u : positiveSupport ξ :=
    ⟨adjacentRepresentative hc,
      hnbr _ (adjacentRepresentative_spec hc).2 (adjacentRepresentative hc).2⟩
  exact (positiveSupportGraph ξ).connectedComponentMk u

lemma orderedComponentMap_orderedComparisonComponentOf {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    (hnbr : ∀ u, (torusGraph n).Adj u v →
      0 < torusHeightAt η.1 u → 0 < torusHeightAt ξ.1 u)
    {c : PositiveComponent η} (hc : ComponentAdjacent η v c) :
    orderedComponentMap hξη (orderedComparisonComponentOf hξη hnbr hc) = c := by
  rw [orderedComparisonComponentOf, orderedComponentMap_mk]
  exact (adjacentRepresentative_spec hc).1

lemma orderedComparisonComponentOf_adjacent {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    (hnbr : ∀ u, (torusGraph n).Adj u v →
      0 < torusHeightAt η.1 u → 0 < torusHeightAt ξ.1 u)
    {c : PositiveComponent η} (hc : ComponentAdjacent η v c) :
    ComponentAdjacent ξ v (orderedComparisonComponentOf hξη hnbr hc) := by
  let u : positiveSupport ξ :=
    ⟨adjacentRepresentative hc,
      hnbr _ (adjacentRepresentative_spec hc).2 (adjacentRepresentative hc).2⟩
  exact ⟨u, rfl, (adjacentRepresentative_spec hc).2⟩

/-- Map adjacent free components of the higher profile injectively into
adjacent free components of the lower profile. -/
noncomputable def orderedAdjacentFreeMap {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n} {Bξ Bη : Set (Vertex n)}
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    (hnbr : ∀ u, (torusGraph n).Adj u v →
      0 < torusHeightAt η.1 u → 0 < torusHeightAt ξ.1 u)
    (hBB : Bξ ⊆ Bη) (c : AdjacentFreeComponent η Bη v) :
    AdjacentFreeComponent ξ Bξ v := by
  let d := orderedComparisonComponentOf hξη hnbr c.2
  have hd : ComponentAdjacent ξ v d :=
    orderedComparisonComponentOf_adjacent hξη hnbr c.2
  have hfree : ¬ ComponentTouches ξ Bξ d := by
    intro ht
    apply c.1.2
    have hm := orderedComponentMap_touches hξη hBB ht
    rwa [orderedComponentMap_orderedComparisonComponentOf] at hm
  exact ⟨⟨d, hfree⟩, hd⟩

lemma orderedComponentMap_orderedAdjacentFreeMap {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n} {Bξ Bη : Set (Vertex n)}
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    (hnbr : ∀ u, (torusGraph n).Adj u v →
      0 < torusHeightAt η.1 u → 0 < torusHeightAt ξ.1 u)
    (hBB : Bξ ⊆ Bη) (c : AdjacentFreeComponent η Bη v) :
    orderedComponentMap hξη (orderedAdjacentFreeMap hξη hnbr hBB c).1.1 = c.1.1 := by
  exact orderedComponentMap_orderedComparisonComponentOf hξη hnbr c.2

lemma orderedAdjacentFreeMap_injective {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n} {Bξ Bη : Set (Vertex n)}
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    (hnbr : ∀ u, (torusGraph n).Adj u v →
      0 < torusHeightAt η.1 u → 0 < torusHeightAt ξ.1 u)
    (hBB : Bξ ⊆ Bη) :
    Function.Injective (orderedAdjacentFreeMap hξη hnbr hBB) := by
  intro c d hcd
  apply Subtype.ext
  apply Subtype.ext
  have heq : orderedComparisonComponentOf hξη hnbr c.2 =
      orderedComparisonComponentOf hξη hnbr d.2 := by
    exact congrArg (fun z : AdjacentFreeComponent ξ Bξ v => z.1.1) hcd
  calc
    c.1.1 = orderedComponentMap hξη (orderedComparisonComponentOf hξη hnbr c.2) :=
      (orderedComponentMap_orderedComparisonComponentOf hξη hnbr c.2).symm
    _ = orderedComponentMap hξη (orderedComparisonComponentOf hξη hnbr d.2) := by
      rw [heq]
    _ = d.1.1 := orderedComponentMap_orderedComparisonComponentOf hξη hnbr d.2

/-- **Ordered exterior component-count comparison.** Increasing the profile
and its positive wiring cannot increase `k_v`, provided the neighbours used
as representatives have the same positive support in both profiles. -/
theorem card_adjacentFree_le_of_ordered {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n} {Bξ Bη : Set (Vertex n)}
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    (hnbr : ∀ u, (torusGraph n).Adj u v →
      0 < torusHeightAt η.1 u → 0 < torusHeightAt ξ.1 u)
    (hBB : Bξ ⊆ Bη) :
    Fintype.card (AdjacentFreeComponent η Bη v) ≤
      Fintype.card (AdjacentFreeComponent ξ Bξ v) :=
  Fintype.card_le_of_injective _ (orderedAdjacentFreeMap_injective hξη hnbr hBB)

lemma orderedComparisonComponentOf_target_eq {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    (hnbr : ∀ u, (torusGraph n).Adj u v →
      0 < torusHeightAt η.1 u → 0 < torusHeightAt ξ.1 u)
    {c d : PositiveComponent η} (hc : ComponentAdjacent η v c)
    (hd : ComponentAdjacent η v d)
    (heq : orderedComparisonComponentOf hξη hnbr hc =
      orderedComparisonComponentOf hξη hnbr hd) : c = d := by
  calc
    c = orderedComponentMap hξη (orderedComparisonComponentOf hξη hnbr hc) :=
      (orderedComponentMap_orderedComparisonComponentOf hξη hnbr hc).symm
    _ = orderedComponentMap hξη (orderedComparisonComponentOf hξη hnbr hd) := by
      rw [heq]
    _ = d := orderedComponentMap_orderedComparisonComponentOf hξη hnbr hd

/-- In the no-lower-contact case, even the lower component corresponding to
a higher boundary-touching component remains free. -/
noncomputable def orderedTouchingFreeMap {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n} {Bξ : Set (Vertex n)}
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    (hnbr : ∀ u, (torusGraph n).Adj u v →
      0 < torusHeightAt η.1 u → 0 < torusHeightAt ξ.1 u)
    (hno : ∀ c : PositiveComponent ξ, ComponentAdjacent ξ v c →
      ¬ ComponentTouches ξ Bξ c)
    {c : PositiveComponent η} (hc : ComponentAdjacent η v c) :
    AdjacentFreeComponent ξ Bξ v := by
  let d := orderedComparisonComponentOf hξη hnbr hc
  have hd : ComponentAdjacent ξ v d :=
    orderedComparisonComponentOf_adjacent hξη hnbr hc
  exact ⟨⟨d, hno d hd⟩, hd⟩

/-- Extend the ordered free-component injection by the component responsible
for a newly acquired higher-profile boundary contact. -/
noncomputable def orderedStrictAdjacentMap {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n} {Bξ Bη : Set (Vertex n)}
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    (hnbr : ∀ u, (torusGraph n).Adj u v →
      0 < torusHeightAt η.1 u → 0 < torusHeightAt ξ.1 u)
    (hBB : Bξ ⊆ Bη)
    (hno : ∀ c : PositiveComponent ξ, ComponentAdjacent ξ v c →
      ¬ ComponentTouches ξ Bξ c)
    {c : PositiveComponent η} (hc : ComponentAdjacent η v c) :
    AdjacentFreeComponent η Bη v ⊕ Unit → AdjacentFreeComponent ξ Bξ v
  | .inl d => orderedAdjacentFreeMap hξη hnbr hBB d
  | .inr _ => orderedTouchingFreeMap hξη hnbr hno hc

lemma orderedStrictAdjacentMap_injective {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n} {Bξ Bη : Set (Vertex n)}
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    (hnbr : ∀ u, (torusGraph n).Adj u v →
      0 < torusHeightAt η.1 u → 0 < torusHeightAt ξ.1 u)
    (hBB : Bξ ⊆ Bη)
    (hno : ∀ c : PositiveComponent ξ, ComponentAdjacent ξ v c →
      ¬ ComponentTouches ξ Bξ c)
    {c : PositiveComponent η} (hc : ComponentAdjacent η v c)
    (hct : ComponentTouches η Bη c) :
    Function.Injective (orderedStrictAdjacentMap hξη hnbr hBB hno hc) := by
  intro x y hxy
  cases x with
  | inl a =>
      cases y with
      | inl b =>
          have hab := orderedAdjacentFreeMap_injective hξη hnbr hBB hxy
          rw [hab]
      | inr u =>
          exfalso
          have heq : orderedComparisonComponentOf hξη hnbr a.2 =
              orderedComparisonComponentOf hξη hnbr hc := by
            exact congrArg (fun z : AdjacentFreeComponent ξ Bξ v => z.1.1) hxy
          have hac : a.1.1 = c :=
            orderedComparisonComponentOf_target_eq hξη hnbr a.2 hc heq
          apply a.1.2
          rw [hac]
          exact hct
  | inr u =>
      cases y with
      | inl b =>
          exfalso
          have heq : orderedComparisonComponentOf hξη hnbr hc =
              orderedComparisonComponentOf hξη hnbr b.2 := by
            exact congrArg (fun z : AdjacentFreeComponent ξ Bξ v => z.1.1) hxy
          have hbc : b.1.1 = c :=
            orderedComparisonComponentOf_target_eq hξη hnbr b.2 hc heq.symm
          apply b.1.2
          rw [hbc]
          exact hct
      | inr w => rfl

/-- **Strict component-count drop across a new contact.** If the lower
profile has no adjacent wired component but the higher profile has one, then
the lower profile has at least one more adjacent free component.  This is the
exact strict case needed in the final branch of DCHLRR's ordered comparison. -/
theorem card_adjacentFree_add_one_le_of_ordered_cross {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n} {Bξ Bη : Set (Vertex n)}
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    (hnbr : ∀ u, (torusGraph n).Adj u v →
      0 < torusHeightAt η.1 u → 0 < torusHeightAt ξ.1 u)
    (hBB : Bξ ⊆ Bη)
    (hno : ∀ c : PositiveComponent ξ, ComponentAdjacent ξ v c →
      ¬ ComponentTouches ξ Bξ c)
    {c : PositiveComponent η} (hc : ComponentAdjacent η v c)
    (hct : ComponentTouches η Bη c) :
    Fintype.card (AdjacentFreeComponent η Bη v) + 1 ≤
      Fintype.card (AdjacentFreeComponent ξ Bξ v) := by
  have hcard := Fintype.card_le_of_injective
    (orderedStrictAdjacentMap hξη hnbr hBB hno hc)
    (orderedStrictAdjacentMap_injective hξη hnbr hBB hno hc hct)
  simpa only [Fintype.card_sum, Fintype.card_unit] using hcard

/-- The old zero-height mass in the no-contact case, as a function of the
number `k` of adjacent free components. -/
def insertionFreeZeroMass (k : ℕ) : ℝ :=
  (2 : ℝ) ^ k / (2 + (2 : ℝ) ^ k)

/-- The corresponding mass when an adjacent component is boundary-wired. -/
def insertionWiredZeroMass (k : ℕ) : ℝ :=
  (2 : ℝ) ^ k / (1 + (2 : ℝ) ^ k)

lemma insertionZeroMass_mono (d : ℝ) (hd : 0 ≤ d) {k l : ℕ} (hkl : k ≤ l) :
    (2 : ℝ) ^ k / (d + (2 : ℝ) ^ k) ≤
      (2 : ℝ) ^ l / (d + (2 : ℝ) ^ l) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hp : (2 : ℝ) ^ k ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hkl
  calc
    2 ^ k * (d + 2 ^ l) = 2 ^ k * d + 2 ^ k * 2 ^ l := by ring
    _ ≤ 2 ^ l * d + 2 ^ k * 2 ^ l :=
      add_le_add (mul_le_mul_of_nonneg_right hp hd) le_rfl
    _ = 2 ^ l * (d + 2 ^ k) := by ring

lemma insertionFreeZeroMass_mono {k l : ℕ} (hkl : k ≤ l) :
    insertionFreeZeroMass k ≤ insertionFreeZeroMass l := by
  exact insertionZeroMass_mono 2 (by norm_num) hkl

lemma insertionWiredZeroMass_mono {k l : ℕ} (hkl : k ≤ l) :
    insertionWiredZeroMass k ≤ insertionWiredZeroMass l := by
  exact insertionZeroMass_mono 1 (by norm_num) hkl

lemma insertionFreeZeroMass_le_wired (k : ℕ) :
    insertionFreeZeroMass k ≤ insertionWiredZeroMass k := by
  unfold insertionFreeZeroMass insertionWiredZeroMass
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  nlinarith

/-- Loss of one adjacent free component in the unwired formula exactly
compensates the wired denominator. -/
lemma insertionFreeZeroMass_succ_eq_wired (k : ℕ) :
    insertionFreeZeroMass (k + 1) = insertionWiredZeroMass k := by
  unfold insertionFreeZeroMass insertionWiredZeroMass
  rw [pow_add, pow_one]
  have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
  calc
    2 ^ k * 2 / (2 + 2 ^ k * 2) =
        2 ^ k * 2 / ((1 + 2 ^ k) * 2) := by ring
    _ = (2 : ℝ) ^ k / (1 + 2 ^ k) := by
      simpa using mul_div_mul_right (2 ^ k) (1 + 2 ^ k) (by norm_num : (2 : ℝ) ≠ 0)

/-- DCHLRR's numerical ordered one-site comparison.  If the counts are equal,
the only additional requirement is that there is not simultaneously a new
higher-profile contact and absence of a lower-profile contact; the graph
lemma `card_adjacentFree_add_one_le_of_ordered_cross` proves that this event
forces strict inequality. -/
theorem insertionZeroMass_ordered_comparison (kξ kη : ℕ)
    (Cξ Cη : Prop) [Decidable Cξ] [Decidable Cη]
    (hk : kη ≤ kξ)
    (hcross : kη = kξ → ¬ (¬ Cξ ∧ Cη)) :
    (if Cη then insertionWiredZeroMass kη else insertionFreeZeroMass kη) ≤
      (if Cξ then insertionWiredZeroMass kξ else insertionFreeZeroMass kξ) := by
  by_cases hlt : kη < kξ
  · have hnext : kη + 1 ≤ kξ := hlt
    calc
      (if Cη then insertionWiredZeroMass kη else insertionFreeZeroMass kη) ≤
          insertionWiredZeroMass kη := by
        split_ifs
        · exact le_rfl
        · exact insertionFreeZeroMass_le_wired kη
      _ = insertionFreeZeroMass (kη + 1) :=
        (insertionFreeZeroMass_succ_eq_wired kη).symm
      _ ≤ insertionFreeZeroMass kξ := insertionFreeZeroMass_mono hnext
      _ ≤ (if Cξ then insertionWiredZeroMass kξ else insertionFreeZeroMass kξ) := by
        split_ifs
        · exact insertionFreeZeroMass_le_wired kξ
        · exact le_rfl
  · have heq : kη = kξ := by omega
    subst kξ
    by_cases hξ : Cξ
    · by_cases hη : Cη
      · simp [hξ, hη]
      · simp [hξ, hη, insertionFreeZeroMass_le_wired]
    · by_cases hη : Cη
      · exact False.elim (hcross rfl ⟨hξ, hη⟩)
      · simp [hξ, hη]

/-- The actual old zero-height mass attached to an insertion pair. -/
noncomputable def insertionOldZeroMass {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B) : ℝ :=
  let ξB : PositiveBoundaryProfile n B := ⟨ξ, hB⟩
  let ηB : PositiveBoundaryProfile n B :=
    ⟨η, positiveBoundaryCondition_insertion_of_not_mem hins B hB hvB⟩
  insertionOldProfileAverage ξB ηB

lemma insertionOldZeroMass_eq_cases {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (hB : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B) :
    insertionOldZeroMass hins B hB hvB =
      if ComponentTouches η B (insertedComponent hins) then
        insertionWiredZeroMass (Fintype.card (AdjacentFreeComponent ξ B v))
      else insertionFreeZeroMass (Fintype.card (AdjacentFreeComponent ξ B v)) := by
  unfold insertionOldZeroMass
  dsimp only
  by_cases ht : ComponentTouches η B (insertedComponent hins)
  · rw [if_pos ht, insertionWiredZeroMass]
    exact insertion_oldProfile_average_contact_general hins B hB hvB ht
  · rw [if_neg ht, insertionFreeZeroMass]
    exact insertion_oldProfile_average_no_contact_general hins B hB hvB ht

/-- **Ordered comparison of actual one-site zero-height masses.** The second
insertion pair has the higher exterior profile in applications; hence its zero
mass is bounded by that of the first pair. -/
theorem insertionOldZeroMass_ordered_comparison {n : ℕ} [NeZero n]
    {ξ ξi η ηi : NonnegativeTorusHeight n} {v : Vertex n}
    (hinsξ : ProfileInsertion ξ ξi v) (hinsη : ProfileInsertion η ηi v)
    (Bξ Bη : Set (Vertex n))
    (hBξ : ∀ u ∈ Bξ, 0 < torusHeightAt ξ.1 u)
    (hBη : ∀ u ∈ Bη, 0 < torusHeightAt η.1 u)
    (hvBξ : v ∉ Bξ) (hvBη : v ∉ Bη)
    (hk : Fintype.card (AdjacentFreeComponent η Bη v) ≤
      Fintype.card (AdjacentFreeComponent ξ Bξ v))
    (hcross : Fintype.card (AdjacentFreeComponent η Bη v) =
        Fintype.card (AdjacentFreeComponent ξ Bξ v) →
      ¬ (¬ ComponentTouches ξi Bξ (insertedComponent hinsξ) ∧
        ComponentTouches ηi Bη (insertedComponent hinsη))) :
    insertionOldZeroMass hinsη Bη hBη hvBη ≤
      insertionOldZeroMass hinsξ Bξ hBξ hvBξ := by
  rw [insertionOldZeroMass_eq_cases, insertionOldZeroMass_eq_cases]
  exact insertionZeroMass_ordered_comparison _ _ _ _ hk hcross

/-- The new-contact case of the ordered comparison, with all numerical and
cardinality hypotheses derived from explicit ordered-support premises. -/
theorem insertionOldZeroMass_ordered_of_new_contact {n : ℕ} [NeZero n]
    {ξ ξi η ηi : NonnegativeTorusHeight n} {v : Vertex n}
    (hinsξ : ProfileInsertion ξ ξi v) (hinsη : ProfileInsertion η ηi v)
    (Bξ Bη : Set (Vertex n))
    (hBξ : ∀ u ∈ Bξ, 0 < torusHeightAt ξ.1 u)
    (hBη : ∀ u ∈ Bη, 0 < torusHeightAt η.1 u)
    (hvBξ : v ∉ Bξ) (hvBη : v ∉ Bη)
    (hξη : ∀ u, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    (hnbr : ∀ u, (torusGraph n).Adj u v →
      0 < torusHeightAt η.1 u → 0 < torusHeightAt ξ.1 u)
    (hBB : Bξ ⊆ Bη)
    (hno : ∀ c : PositiveComponent ξ, ComponentAdjacent ξ v c →
      ¬ ComponentTouches ξ Bξ c)
    {c : PositiveComponent η} (hc : ComponentAdjacent η v c)
    (hct : ComponentTouches η Bη c) :
    insertionOldZeroMass hinsη Bη hBη hvBη ≤
      insertionOldZeroMass hinsξ Bξ hBξ hvBξ := by
  have hstrict := card_adjacentFree_add_one_le_of_ordered_cross
    hξη hnbr hBB hno hc hct
  apply insertionOldZeroMass_ordered_comparison hinsξ hinsη Bξ Bη
    hBξ hBη hvBξ hvBη (by omega)
  intro heq
  omega

end
end SquareIce.TorusLimit
