import SquareIce.TorusLimit.WeightedAbsoluteHeightExteriorComparison
import SquareIce.TorusLimit.RootedPositiveComponents

/-!
# The absolute-profile outer law and the completed ordered one-site comparison

This module extends the rebuilt rescue-B development
(`WeightedAbsoluteHeightExteriorComparison`) in three directions that the
DCHLRR Proposition 2.2 argument requires and that the two-fiber calculation
alone does not supply.

1. **The two-fiber average is the actual conditional probability.**  Fix a
   positive wiring set `B` and a vertex `v ∉ B` at which the outside absolute
   profile has all neighbours equal to one.  Among all nonnegative profiles of
   the torus model that agree with a given profile `ξ` off `v`, there are
   exactly two: `ξ` itself (value `0` at `v`) and the raise `η` (value `2` at
   `v`).  Consequently the conditional mass of the lower profile, inside the
   conditioning class, *is* the ratio of the two `2^k` weights, i.e. the two
   DCHLRR formulas.  No unspecified "layer" of an outer conditional measure
   occurs: the class is exactly a two-point set in the explicit model.

2. **The equal-support branch.**  When the two local values are both strictly
   positive (`m-1` and `m+1` with `m ≥ 2`), the positive support and hence the
   free-component count `k` is unchanged, so the conditional mass is exactly
   `1/2`; this is the paper's "`k(ξ)` does not change if `ξ_v = m-1` or
   `m+1`" clause, and the ordered comparison in that branch is trivial.

3. **The ordered one-site comparison with no case hypotheses.**  The rescue
   module proves the numerical comparison from an explicit component-count
   inequality and an explicit exclusion of the "new contact" case.  Here both
   hypotheses are discharged from the ordered-profile hypotheses, so the
   comparison holds for *every* ordered pair of insertion points.

The compiled declarations are statements about the explicit finite torus
profile model and its ratio-transfer interface.  They supply neither general
`B_pos`/`B_sym` conditioning nor cross-law CBC.  Fixed-positive-wiring FKG is
proved separately in `AbsoluteProfileGlobalFKG.lean`.  The rejected
`actual_conditionalMass_cases` is deliberately not included in this module.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance absoluteProfileOuterSumWeightPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

set_option maxHeartbeats 1600000

/-! ### Equal positive support gives equal weight -/

/-- Two nonnegative profiles with the same positive support have the same
rooted positive-support graph.  The rooted graph lives on the fixed vertex type
`Option (Vertex n)`, so this equality is well typed even though the ordinary
positive supports are different subtypes. -/
lemma rootedPositiveGraph_eq_of_pos_iff {n : ℕ} {ξ η : NonnegativeTorusHeight n}
    (B : Set (Vertex n))
    (hpos : ∀ u : Vertex n, 0 < torusHeightAt ξ.1 u ↔ 0 < torusHeightAt η.1 u) :
    rootedPositiveGraph ξ B = rootedPositiveGraph η B := by
  ext x y
  cases x with
  | none =>
    cases y with
    | none => exact Iff.rfl
    | some v => exact and_congr Iff.rfl (hpos v)
  | some u =>
    cases y with
    | none => exact and_congr Iff.rfl (hpos u)
    | some v => exact and_congr Iff.rfl (and_congr (hpos u) (hpos v))

/-- Equal positive support gives equal zero-support counts. -/
lemma card_zeroSupport_eq_of_pos_iff {n : ℕ} {ξ η : NonnegativeTorusHeight n}
    (hpos : ∀ u : Vertex n, 0 < torusHeightAt ξ.1 u ↔ 0 < torusHeightAt η.1 u) :
    Nat.card (ZeroSupport ξ) = Nat.card (ZeroSupport η) := by
  have hnonnegξ : ∀ u : Vertex n, 0 ≤ torusHeightAt ξ.1 u :=
    fun u => ξ.2 (planeRepresentative u)
  have hnonnegη : ∀ u : Vertex n, 0 ≤ torusHeightAt η.1 u :=
    fun u => η.2 (planeRepresentative u)
  have hiff : ∀ u : Vertex n,
      (torusHeightAt ξ.1 u = 0) ↔ (torusHeightAt η.1 u = 0) := by
    intro u
    have hξ := hnonnegξ u
    have hη := hnonnegη u
    rw [show (torusHeightAt ξ.1 u = 0) ↔ ¬ (0 < torusHeightAt ξ.1 u) from by omega,
      hpos u,
      show ¬ (0 < torusHeightAt η.1 u) ↔ (torusHeightAt η.1 u = 0) from by omega]
  exact Nat.card_congr (Equiv.subtypeEquivRight hiff)

/-- Equal positive support gives equal free-component counts, hence equal
`2^k` profile weights. -/
lemma card_freeComponent_eq_of_pos_iff {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} (B : Set (Vertex n))
    (hpos : ∀ u : Vertex n, 0 < torusHeightAt ξ.1 u ↔ 0 < torusHeightAt η.1 u) :
    Fintype.card (FreeComponent ξ B) = Fintype.card (FreeComponent η B) := by
  have hroot := rootedPositiveGraph_eq_of_pos_iff B hpos
  have hξ := card_free_add_card_zero_add_one_eq_card_rooted ξ B
  have hη := card_free_add_card_zero_add_one_eq_card_rooted η B
  rw [hroot] at hξ
  have hzero := card_zeroSupport_eq_of_pos_iff hpos
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  omega

lemma positiveBoundaryWeight_eq_of_pos_iff {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} (B : Set (Vertex n))
    (hpos : ∀ u : Vertex n, 0 < torusHeightAt ξ.1 u ↔ 0 < torusHeightAt η.1 u)
    (hBξ : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (hBη : ∀ u ∈ B, 0 < torusHeightAt η.1 u) :
    positiveBoundaryWeight (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) =
      positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B) := by
  unfold positiveBoundaryWeight
  rw [card_freeComponent_eq_of_pos_iff B hpos]

/-- A one-site variation of a nonnegative profile at which both values are
strictly positive.  This is the `m-1` versus `m+1` pair of DCHLRR
Proposition 2.2 with `m ≥ 2`, which the insertion structure (old value zero)
cannot express. -/
structure PositiveProfileVariation {n : ℕ} (ξ η : NonnegativeTorusHeight n)
    (v : Vertex n) : Prop where
  old_pos : 0 < torusHeightAt ξ.1 v
  new_pos : 0 < torusHeightAt η.1 v
  eq_of_ne : ∀ u : Vertex n, u ≠ v → torusHeightAt η.1 u = torusHeightAt ξ.1 u

lemma PositiveProfileVariation.pos_iff {n : ℕ} {ξ η : NonnegativeTorusHeight n}
    {v : Vertex n} (hvar : PositiveProfileVariation ξ η v) :
    ∀ u : Vertex n, 0 < torusHeightAt ξ.1 u ↔ 0 < torusHeightAt η.1 u := by
  intro u
  by_cases hu : u = v
  · subst hu
    exact ⟨fun _ => hvar.new_pos, fun _ => hvar.old_pos⟩
  · rw [hvar.eq_of_ne u hu]

/-- **Equal-support branch of the one-site law.**  If the two local values are
both positive, the two signed fibers have the same free-component count, so the
old profile carries mass exactly `1/2` in the exact two-fiber average. -/
theorem insertionOldProfileAverage_eq_half_of_positiveVariation {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hvar : PositiveProfileVariation ξ η v) (B : Set (Vertex n))
    (hBξ : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (hBη : ∀ u ∈ B, 0 < torusHeightAt η.1 u) :
    insertionOldProfileAverage (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B)
      ⟨η, hBη⟩ = 1 / 2 := by
  rw [insertionOldProfileAverage_eq_weight_ratio]
  have hw := positiveBoundaryWeight_eq_of_pos_iff B hvar.pos_iff hBξ hBη
  rw [hw]
  have hne : positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B) ≠ 0 :=
    ne_of_gt (positiveBoundaryWeight_pos _)
  field_simp
  ring

/-! ### The ordered one-site comparison without case hypotheses -/

/-- The "no adjacent boundary contact" form of `¬ ComponentTouches η B
(insertedComponent hins)` used by the strict component-count lemma. -/
lemma forall_adjacent_not_touches_of_not_touches_inserted {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v) (B : Set (Vertex n))
    (h : ¬ ComponentTouches η B (insertedComponent hins)) :
    ∀ c : PositiveComponent ξ, ComponentAdjacent ξ v c →
      ¬ ComponentTouches ξ B c := by
  intro c hc hct
  apply h
  rw [← (insertionComponentMap_eq_inserted_iff hins c).mpr hc]
  exact touches_insertionComponentMap_of_touches hins B c hct

/-- **Ordered one-site comparison, all cases discharged.**  For two insertion
pairs whose old profiles are pointwise ordered, whose wirings are nested, and
whose neighbours of `v` are positive in the lower profile whenever they are
positive in the higher one, the old zero-height mass of the higher pair is at
most that of the lower pair.  This is DCHLRR (2.2)'s numerical conclusion in
the all-neighbours-equal-one branch, with the component-count inequality and
the new-contact exclusion both proved rather than assumed. -/
theorem insertionOldZeroMass_ordered_of_ordered {n : ℕ} [NeZero n]
    {ξ ξi η ηi : NonnegativeTorusHeight n} {v : Vertex n}
    (hinsξ : ProfileInsertion ξ ξi v) (hinsη : ProfileInsertion η ηi v)
    (Bξ Bη : Set (Vertex n))
    (hBξ : ∀ u ∈ Bξ, 0 < torusHeightAt ξ.1 u)
    (hBη : ∀ u ∈ Bη, 0 < torusHeightAt η.1 u)
    (hvBξ : v ∉ Bξ) (hvBη : v ∉ Bη)
    (hξη : ∀ u : Vertex n, torusHeightAt ξ.1 u ≤ torusHeightAt η.1 u)
    (hnbr : ∀ u : Vertex n, (torusGraph n).Adj u v →
      0 < torusHeightAt η.1 u → 0 < torusHeightAt ξ.1 u)
    (hBB : Bξ ⊆ Bη) :
    insertionOldZeroMass hinsη Bη hBη hvBη ≤
      insertionOldZeroMass hinsξ Bξ hBξ hvBξ := by
  refine insertionOldZeroMass_ordered_comparison hinsξ hinsη Bξ Bη
    hBξ hBη hvBξ hvBη (card_adjacentFree_le_of_ordered hξη hnbr hBB) ?_
  intro heq hcross
  obtain ⟨hnoC, hCη⟩ := hcross
  obtain ⟨c, hc, hct⟩ :=
    (inserted_touches_iff_exists_adjacent_touches hinsη Bη hvBη).mp hCη
  have hno := forall_adjacent_not_touches_of_not_touches_inserted hinsξ Bξ hnoC
  have hstrict := card_adjacentFree_add_one_le_of_ordered_cross
    hξη hnbr hBB hno hc hct
  omega


/-! ### The conditioning class is exactly two profiles

The rescue-B calculation identifies the two-fiber average with the ratio of the
two `2^k` weights.  What turns that average into an actual conditional
probability is the fact that, in the explicit model, the set of profiles
agreeing with `ξ` off `v` has exactly two elements when the neighbours of `v`
all have height one.  This is proved here, together with the resulting
conditional mass formula. -/

/-- Unit jumps of a periodic height across an edge of the torus graph. -/
lemma abs_torusHeightAt_adj {n : ℕ} [NeZero n] (h : TorusHeight n) {u v : Vertex n}
    (huv : (torusGraph n).Adj u v) :
    |torusHeightAt h u - torusHeightAt h v| = 1 := by
  obtain ⟨-, x, y, hxy, hx, hy⟩ := huv
  have h1 : torusHeightAt h u = h.1.1 x := by rw [← hx, torusHeightAt_vertexMod]
  have h2 : torusHeightAt h v = h.1.1 y := by rw [← hy, torusHeightAt_vertexMod]
  rw [h1, h2]
  exact h.1.2.2 x y hxy

/-- In the torus neighbourhood of `v` with all neighbour heights equal to one,
the value at `v` of any profile agreeing off `v` with `ξ` is `0` or `2`; hence
the profile is `ξ` or the raise `η`. -/
theorem eq_old_or_new_of_agree_off_neighbours_one {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v)
    (hnbr : ∀ u : Vertex n, (torusGraph n).Adj u v → torusHeightAt ξ.1 u = 1)
    (hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v)
    {ζ : NonnegativeTorusHeight n}
    (hζ : ∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1 u = torusHeightAt ξ.1 u) :
    ζ = ξ ∨ ζ = η := by
  classical
  -- the neighbours of `v` have height one in every profile of the class
  have hstep : ∀ u : Vertex n, (torusGraph n).Adj u v →
      |torusHeightAt ζ.1 v - 1| = 1 := by
    intro u huv
    have huv' : u ≠ v := huv.ne
    have h1 : torusHeightAt ζ.1 u = 1 := by
      rw [hζ u huv']; exact hnbr u huv
    have h2 : |torusHeightAt ζ.1 v - torusHeightAt ζ.1 u| = 1 :=
      (abs_sub_comm _ _).trans (abs_torusHeightAt_adj ζ.1 huv)
    rwa [h1] at h2
  obtain ⟨u0, hu0v⟩ := hu0
  have hval : torusHeightAt ζ.1 v = 0 ∨ torusHeightAt ζ.1 v = 2 := by
    have h := hstep u0 hu0v
    rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp h with h' | h' <;> omega
  -- the raise has value exactly two at `v`
  have hηv : torusHeightAt η.1 v = 2 := by
    have hpos : 0 < torusHeightAt η.1 v := hins.new_pos
    have h1 : torusHeightAt η.1 u0 = 1 := by
      rw [hins.eq_of_ne u0 hu0v.ne]; exact hnbr u0 hu0v
    have h2 : |torusHeightAt η.1 v - torusHeightAt η.1 u0| = 1 :=
      (abs_sub_comm _ _).trans (abs_torusHeightAt_adj η.1 hu0v)
    rw [h1] at h2
    rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp h2 with h' | h' <;> omega
  -- pointwise comparison of two profiles agreeing at every vertex class
  have key : ∀ {a b : NonnegativeTorusHeight n},
      torusHeightAt a.1 v = torusHeightAt b.1 v →
      (∀ u : Vertex n, u ≠ v → torusHeightAt a.1 u = torusHeightAt b.1 u) →
      a = b := by
    intro a b hv hoff
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext x
    by_cases hx : vertexMod n x = v
    · rw [← torusHeightAt_vertexMod a.1 x, ← torusHeightAt_vertexMod b.1 x, hx, hv]
    · rw [← torusHeightAt_vertexMod a.1 x, ← torusHeightAt_vertexMod b.1 x]
      exact hoff (vertexMod n x) hx
  rcases hval with h0 | h2
  · exact Or.inl (key (by rw [h0, hins.old_zero]) hζ)
  · exact Or.inr (key (by rw [h2, hηv]) (fun u hu => by rw [hζ u hu, hins.eq_of_ne u hu]))

/-- The conditioning class of an insertion at a vertex whose neighbours all
have height one is exactly the two-point set `{ξ, η}`. -/
theorem agree_off_iff_eq_old_or_new {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v)
    (hnbr : ∀ u : Vertex n, (torusGraph n).Adj u v → torusHeightAt ξ.1 u = 1)
    (hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v)
    (ζ : NonnegativeTorusHeight n) :
    (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1 u = torusHeightAt ξ.1 u) ↔
      (ζ = ξ ∨ ζ = η) := by
  constructor
  · intro hζ
    exact eq_old_or_new_of_agree_off_neighbours_one hins hnbr hu0 hζ
  · rintro (rfl | rfl)
    · exact fun _ _ => rfl
    · exact fun u hu => hins.eq_of_ne u hu

/-- **The conditional mass in the profile model.**  Given the insertion pair
`ξ → η` at `v`, in the weighted nonnegative-profile model with positive wiring
`B`, the conditional mass of the lower profile inside the conditioning class
"agrees with `ξ` off `v`" is exactly the ratio of the two `2^k` weights. -/
theorem conditional_profileMass_eq_weightRatio {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v)
    (hnbr : ∀ u : Vertex n, (torusGraph n).Adj u v → torusHeightAt ξ.1 u = 1)
    (hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v)
    (B : Set (Vertex n))
    (hBξ : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (hBη : ∀ u ∈ B, 0 < torusHeightAt η.1 u) :
    let ξB : PositiveBoundaryProfile n B := ⟨ξ, hBξ⟩
    let ηB : PositiveBoundaryProfile n B := ⟨η, hBη⟩
    (∑ ζ : PositiveBoundaryProfile n B,
        (if (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) ∧
            ζ.1 = ξ then positiveBoundaryWeight ζ else 0)) /
      (∑ ζ : PositiveBoundaryProfile n B,
        (if (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) then
          positiveBoundaryWeight ζ else 0)) =
      positiveBoundaryWeight ξB / (positiveBoundaryWeight ξB + positiveBoundaryWeight ηB) := by
  dsimp only
  classical
  set ξB : PositiveBoundaryProfile n B := ⟨ξ, hBξ⟩
  set ηB : PositiveBoundaryProfile n B := ⟨η, hBη⟩
  have hval : torusHeightAt ξ.1 v ≠ torusHeightAt η.1 v := by
    rw [hins.old_zero]
    exact ne_of_lt hins.new_pos
  have hne : ξB ≠ ηB := by
    intro h
    exact hval (congrArg (fun z : PositiveBoundaryProfile n B => torusHeightAt z.1.1 v) h)
  -- the conditioning class is exactly `{ξB, ηB}`
  have hclass : ∀ ζ : PositiveBoundaryProfile n B,
      ((∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) ↔
        (ζ = ξB ∨ ζ = ηB)) := by
    intro ζ
    have h := agree_off_iff_eq_old_or_new hins hnbr hu0 ζ.1
    constructor
    · intro hh
      rcases h.mp hh with h' | h'
      · exact Or.inl (Subtype.ext h')
      · exact Or.inr (Subtype.ext h')
    · rintro (h' | h')
      · exact h.mpr (Or.inl (congrArg Subtype.val h'))
      · exact h.mpr (Or.inr (congrArg Subtype.val h'))
  have hden : (∑ ζ : PositiveBoundaryProfile n B,
      (if (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) then
        positiveBoundaryWeight ζ else 0)) =
      positiveBoundaryWeight ξB + positiveBoundaryWeight ηB := by
    rw [← Finset.sum_filter]
    have hfilter : (Finset.univ.filter (fun ζ : PositiveBoundaryProfile n B =>
        (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u))) =
        ({ξB, ηB} : Finset (PositiveBoundaryProfile n B)) := by
      ext ζ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact hclass ζ
    rw [hfilter, Finset.sum_pair hne]
  have hnum : (∑ ζ : PositiveBoundaryProfile n B,
      (if (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) ∧
          ζ.1 = ξ then positiveBoundaryWeight ζ else 0)) =
      positiveBoundaryWeight ξB := by
    rw [← Finset.sum_filter]
    have hfilter : (Finset.univ.filter (fun ζ : PositiveBoundaryProfile n B =>
        (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) ∧
          ζ.1 = ξ)) = ({ξB} : Finset (PositiveBoundaryProfile n B)) := by
      ext ζ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h2⟩
        exact Subtype.ext h2
      · intro h
        subst h
        exact ⟨fun _ _ => rfl, rfl⟩
    rw [hfilter, Finset.sum_singleton]
  rw [hnum, hden]

/-- The same conditional mass in the two explicit DCHLRR forms, obtained from
the rescue-B no-contact and boundary-contact laws. -/
theorem conditional_profileMass_cases {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v)
    (hnbr : ∀ u : Vertex n, (torusGraph n).Adj u v → torusHeightAt ξ.1 u = 1)
    (hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v)
    (B : Set (Vertex n))
    (hBξ : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u) (hvB : v ∉ B) :
    (¬ ComponentTouches η B (insertedComponent hins) →
      (∑ ζ : PositiveBoundaryProfile n B,
          (if (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) ∧
              ζ.1 = ξ then positiveBoundaryWeight ζ else 0)) /
        (∑ ζ : PositiveBoundaryProfile n B,
          (if (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) then
            positiveBoundaryWeight ζ else 0)) =
        (2 : ℝ) ^ Fintype.card (AdjacentFreeComponent ξ B v) /
          (2 + (2 : ℝ) ^ Fintype.card (AdjacentFreeComponent ξ B v))) ∧
    (ComponentTouches η B (insertedComponent hins) →
      (∑ ζ : PositiveBoundaryProfile n B,
          (if (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) ∧
              ζ.1 = ξ then positiveBoundaryWeight ζ else 0)) /
        (∑ ζ : PositiveBoundaryProfile n B,
          (if (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) then
            positiveBoundaryWeight ζ else 0)) =
        (2 : ℝ) ^ Fintype.card (AdjacentFreeComponent ξ B v) /
          (1 + (2 : ℝ) ^ Fintype.card (AdjacentFreeComponent ξ B v))) := by
  constructor
  · intro hfree
    rw [conditional_profileMass_eq_weightRatio hins hnbr hu0 B hBξ
        (positiveBoundaryCondition_insertion_of_not_mem hins B hBξ hvB),
      ← insertionOldProfileAverage_eq_weight_ratio]
    exact insertion_oldProfile_average_no_contact_general hins B hBξ hvB hfree
  · intro htouch
    rw [conditional_profileMass_eq_weightRatio hins hnbr hu0 B hBξ
        (positiveBoundaryCondition_insertion_of_not_mem hins B hBξ hvB),
      ← insertionOldProfileAverage_eq_weight_ratio]
    exact insertion_oldProfile_average_contact_general hins B hBξ hvB htouch

/-! ### The conditional mass inside the actual positively wired Gibbs sector -/

/-- Multiplying by a `0`-`1` indicator. -/
lemma mul_indicator (P : Prop) [Decidable P] (w : ℝ) :
    w * (if P then (1 : ℝ) else 0) = if P then w else 0 := by
  split_ifs <;> ring

/-- Abstract ratio transfer: two pairs of sums with the same cross-multiplied
normalizations have the same ratio. -/
lemma ratio_transfer_abstract {p q a b Z N : ℝ} (hN : N ≠ 0) (hZ : Z ≠ 0)
    (h1 : a * Z = p * N) (h2 : b * Z = q * N) (hq : q ≠ 0) : p / q = a / b := by
  have hb : b ≠ 0 := by
    intro h
    rw [h, zero_mul] at h2
    rcases mul_eq_zero.mp h2.symm with h' | h'
    · exact hq h'
    · exact hN h'
  rw [div_eq_div_iff hq hb]
  have key : (p * b) * Z = (a * q) * Z := by
    calc (p * b) * Z = p * (b * Z) := by ring
      _ = p * (q * N) := by rw [h2]
      _ = (p * N) * q := by ring
      _ = (a * Z) * q := by rw [h1]
      _ = (a * q) * Z := by ring
  exact mul_right_cancel₀ hZ key

/-- **Ratio transfer.**  Conditional probabilities are ratios of sums, and the
exact absolute-height law of the positively wired Gibbs sector
(`positiveBoundaryZeroWinding_abs_average`) identifies the environment ratio
with the weighted profile ratio. -/
theorem profileRatio_eq_environmentRatio {n : ℕ} [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (F G : NonnegativeTorusHeight n → ℝ)
    (hG : (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ * G ξ.1) ≠ 0) :
    (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ * F ξ.1) /
        (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ * G ξ.1) =
      (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
          F (positiveBoundaryAbsoluteHeight ω)) /
        (∑ ω : PositiveBoundaryZeroWindingEnvironment n B,
          G (positiveBoundaryAbsoluteHeight ω)) := by
  have hN : (Fintype.card (PositiveBoundaryZeroWindingEnvironment n B) : ℝ) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero]
    exact Fintype.card_ne_zero
  have hZ : (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ) ≠ 0 :=
    ne_of_gt (positiveBoundaryWeight_sum_pos_of_zeroWinding n B)
  have h1 := positiveBoundaryZeroWinding_abs_average n B F
  have h2 := positiveBoundaryZeroWinding_abs_average n B G
  rw [div_eq_div_iff hN hZ] at h1
  rw [div_eq_div_iff hN hZ] at h2
  exact ratio_transfer_abstract hN hZ h1 h2 hG


/-- Sum of the profile weights over the conditioning class equals the sum of the
two fiber weights. -/
lemma sum_weight_class {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v)
    (hnbr : ∀ u : Vertex n, (torusGraph n).Adj u v → torusHeightAt ξ.1 u = 1)
    (hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v)
    (B : Set (Vertex n))
    (hBξ : ∀ u ∈ B, 0 < torusHeightAt ξ.1 u)
    (hBη : ∀ u ∈ B, 0 < torusHeightAt η.1 u) :
    (∑ ζ : PositiveBoundaryProfile n B,
        (if (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) then
          positiveBoundaryWeight ζ else 0)) =
      positiveBoundaryWeight (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) +
        positiveBoundaryWeight (⟨η, hBη⟩ : PositiveBoundaryProfile n B) := by
  classical
  have hval : torusHeightAt ξ.1 v ≠ torusHeightAt η.1 v := by
    rw [hins.old_zero]
    exact ne_of_lt hins.new_pos
  have hne : (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) ≠ ⟨η, hBη⟩ := by
    intro h
    exact hval (congrArg (fun z : PositiveBoundaryProfile n B => torusHeightAt z.1.1 v) h)
  have hclass : ∀ ζ : PositiveBoundaryProfile n B,
      ((∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u) ↔
        (ζ = ⟨ξ, hBξ⟩ ∨ ζ = ⟨η, hBη⟩)) := by
    intro ζ
    have h := agree_off_iff_eq_old_or_new hins hnbr hu0 ζ.1
    constructor
    · intro hh
      rcases h.mp hh with h' | h'
      · exact Or.inl (Subtype.ext h')
      · exact Or.inr (Subtype.ext h')
    · rintro (h' | h')
      · exact h.mpr (Or.inl (congrArg Subtype.val h'))
      · exact h.mpr (Or.inr (congrArg Subtype.val h'))
  rw [← Finset.sum_filter]
  have hfilter : (Finset.univ.filter (fun ζ : PositiveBoundaryProfile n B =>
      (∀ u : Vertex n, u ≠ v → torusHeightAt ζ.1.1 u = torusHeightAt ξ.1 u))) =
      ({⟨ξ, hBξ⟩, ⟨η, hBη⟩} : Finset (PositiveBoundaryProfile n B)) := by
    ext ζ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact hclass ζ
  rw [hfilter, Finset.sum_pair hne]

end
end SquareIce.TorusLimit
