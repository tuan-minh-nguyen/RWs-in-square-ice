import SquareIce.TorusLimit.AdaptedProfileCrossFibers

/-!
# Unequal common-neighbour adapted local CBC

The general two-fibre coupling is already available for arbitrary `m ≤ r`.
Here we discharge its two optional-support implications for genuinely unequal
heights under the exact endpoint guards which rule out a forbidden upper
candidate in the larger interval and a forbidden lower candidate in the
smaller positive interval. We also record a finite positive-interval trace
showing why these guards are needed.
-/


open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance adaptedProfileUnequalLocalCBCPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1600000

/-- The upper optional-support implication in a genuinely unequal
common-neighbour pair. The second argument is used only at `v`; away from
`v` the target candidates agree with the target lower profile. -/
theorem adaptedCondition_upper_of_ne_commonNeighbours
    {n : ℕ} [NeZero n]
    {ρ τ : NonnegativeTorusHeight n} {v : Vertex n} {r : ℤ}
    (D D' : AdaptedBoundaryData n)
    (hsame : D.boundary = D'.boundary)
    (hρv : torusHeightAt ρ.1 v = r - 1)
    (hτv : torusHeightAt τ.1 v = r + 1)
    (hτ : ∀ w : Vertex n, w ≠ v → torusHeightAt τ.1 w = torusHeightAt ρ.1 w)
    (hupper : v ∈ D.boundary → ((r + 1 : ℤ) : EInt) ≤ D'.upper v)
    (hρD' : AbsoluteAdaptedCondition D' ρ) :
    AbsoluteAdaptedCondition D' τ := by
  intro w hw
  by_cases hwv : w = v
  · subst w
    rw [hτv]
    have hvD : v ∈ D.boundary := by rwa [hsame]
    have hρval : (r - 1 : ℤ) ∈ D'.κ v := by
      have h := hρD' v hw
      rwa [hρv] at h
    constructor
    · exact hρval.1.trans (WithBotTop.coe_le_coe.mpr (by omega))
    · exact hupper hvD
  · rw [hτ w hwv]
    exact hρD' w hw

/-- The lower optional-support implication in a genuinely unequal
common-neighbour pair. On the symmetric piece the old lower bound is at most
zero, hence is at most `m - 1` for `m ≥ 2`. On the positive piece the explicit
guard states precisely that the lower candidate is not cut off below. -/
theorem adaptedCondition_lower_of_ne_commonNeighbours
    {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n} {m : ℤ}
    (D : AdaptedBoundaryData n)
    (hm : 2 ≤ m)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hlower : v ∈ D.Bpos → D.lower v ≤ ((m - 1 : ℤ) : EInt))
    (hηD : AbsoluteAdaptedCondition D η) :
    AbsoluteAdaptedCondition D ξ := by
  intro w hw
  by_cases hwv : w = v
  · subst w
    rw [hξv]
    have hηval : (m + 1 : ℤ) ∈ D.κ v := by
      have h := hηD v hw
      rwa [hηv] at h
    constructor
    · by_cases hp : v ∈ D.Bpos
      · exact hlower hp
      · have hs : v ∈ D.Bsym := hw.elim (fun h => (hp h).elim) (fun h => h)
        calc
          D.lower v ≤ 0 := lower_nonpos_of_Bsym_nonempty D hs ⟨m + 1, hηval⟩
          _ ≤ ((m - 1 : ℤ) : EInt) := by
            change ((0 : ℤ) : EInt) ≤ ((m - 1 : ℤ) : EInt)
            exact WithBotTop.coe_le_coe.mpr (by omega)
    · exact (WithBotTop.coe_le_coe.mpr (show m - 1 ≤ m + 1 by omega)).trans hηval.2
  · rw [← hη w hwv]
    exact hηD w hw

/-- Ordered adapted local comparison for genuinely unequal common-neighbour
heights. No component-count comparison is assumed: each `m ≥ 2` fibre still
uses the exact equal-weight theorem. The two guards concern only forbidden
candidates at `v`, and disappear in the equal-height branch. -/
def adaptedRaw_orderedCoupling_of_nonnegativeOrder_commonNeighbours_ne
    {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
    (D D' : AdaptedBoundaryData n)
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    (hm : 2 ≤ m) (hr : 2 ≤ r) (_hmr : m < r)
    (huv : (torusGraph n).Adj u v)
    (hξnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hρnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ρ.1 w = r)
    (hρv : torusHeightAt ρ.1 v = r - 1)
    (hτv : torusHeightAt τ.1 v = r + 1)
    (hτ : ∀ w : Vertex n, w ≠ v → torusHeightAt τ.1 w = torusHeightAt ρ.1 w)
    (hsource : ξ ≤ ρ)
    (hμ : AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η)
    (hν : AbsoluteAdaptedCondition D' ρ ∨ AbsoluteAdaptedCondition D' τ)
    (hupper : v ∈ D.boundary → ((r + 1 : ℤ) : EInt) ≤ D'.upper v)
    (hlower : v ∈ D.Bpos → D.lower v ≤ ((m - 1 : ℤ) : EInt)) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ := by
  apply adaptedRaw_orderedCoupling_commonNeighbours_ge_two D D' hm hr huv
    hξnbr hξv hηv hη hρnbr hρv hτv hτ hsource hμ hν
  · intro hηD
    rcases hν with hρD' | hτD'
    · exact adaptedCondition_upper_of_ne_commonNeighbours D D'
        horder.same_boundary hρv hτv hτ hupper hρD'
    · exact hτD'
  · intro _
    rcases hμ with hξD | hηD
    · exact hξD
    · exact adaptedCondition_lower_of_ne_commonNeighbours D hm hξv hηv hη hlower hηD

/-- All common-neighbour heights `m ≤ r`, deriving the height comparison from
pointwise order. The equal branch is unconditional under nonnegative boundary
order; in the strict branch the two hypotheses are exactly the candidate
admissibility guards used above. -/
def adaptedRaw_orderedCoupling_of_nonnegativeOrder_commonNeighbours_le
    {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
    (D D' : AdaptedBoundaryData n)
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    (hm : 2 ≤ m) (hr : 2 ≤ r)
    (huv : (torusGraph n).Adj u v)
    (hξnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hρnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ρ.1 w = r)
    (hρv : torusHeightAt ρ.1 v = r - 1)
    (hτv : torusHeightAt τ.1 v = r + 1)
    (hτ : ∀ w : Vertex n, w ≠ v → torusHeightAt τ.1 w = torusHeightAt ρ.1 w)
    (hsource : ξ ≤ ρ)
    (hμ : AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η)
    (hν : AbsoluteAdaptedCondition D' ρ ∨ AbsoluteAdaptedCondition D' τ)
    (hupper : m < r → v ∈ D.boundary → ((r + 1 : ℤ) : EInt) ≤ D'.upper v)
    (hlower : m < r → v ∈ D.Bpos → D.lower v ≤ ((m - 1 : ℤ) : EInt)) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ := by
  have hmr : m ≤ r := by
    have hv : torusHeightAt ξ.1 v ≤ torusHeightAt ρ.1 v :=
      hsource (planeRepresentative v)
    omega
  by_cases heq : m = r
  · subst r
    exact adaptedRaw_orderedCoupling_of_nonnegativeOrder_commonNeighbours_ge_two
      D D' horder hm huv hξnbr hξv hηv hη hρnbr hρv hτv hτ hsource hμ hν
  · have hlt : m < r := lt_of_le_of_ne hmr heq
    exact adaptedRaw_orderedCoupling_of_nonnegativeOrder_commonNeighbours_ne
      D D' horder hm hr hlt huv hξnbr hξv hηv hη hρnbr hρv hτv hτ
      hsource hμ hν (hupper hlt) (hlower hlt)

/-- Ordinary unconstrained-vertex geometry: all common-neighbour heights,
including genuinely unequal `m < r`, require no endpoint guard. The boundary
conditions still apply literally at every other vertex. -/
def adaptedRaw_orderedCoupling_of_nonnegativeOrder_commonNeighbours_of_not_mem
    {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
    (D D' : AdaptedBoundaryData n)
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    (hm : 2 ≤ m) (hr : 2 ≤ r)
    (huv : (torusGraph n).Adj u v)
    (hξnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hρnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ρ.1 w = r)
    (hρv : torusHeightAt ρ.1 v = r - 1)
    (hτv : torusHeightAt τ.1 v = r + 1)
    (hτ : ∀ w : Vertex n, w ≠ v → torusHeightAt τ.1 w = torusHeightAt ρ.1 w)
    (hsource : ξ ≤ ρ)
    (hμ : AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η)
    (hν : AbsoluteAdaptedCondition D' ρ ∨ AbsoluteAdaptedCondition D' τ)
    (hv : v ∉ D.boundary) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ := by
  apply adaptedRaw_orderedCoupling_of_nonnegativeOrder_commonNeighbours_le
    D D' horder hm hr huv hξnbr hξv hηv hη hρnbr hρv hτv hτ hsource hμ hν
  · intro _ hbd
    exact (hv hbd).elim
  · intro _ hp
    exact (hv (Or.inl hp)).elim

/-- A uniform positive interval counter-trace for the purely local endpoint
argument. With `m = 3`, `r = 8`, the source candidates give only the upper
point while the target gives both. Hence the optional lower masses are `0` and
`1/2`, with no north-west tail comparison. We do not construct full torus
profiles realizing this trace; additional global geometry may rule it out. -/
def positiveFourTenBoundaryData (n : ℕ) : AdaptedBoundaryData n where
  Bpos := Set.univ
  Bsym := ∅
  lower := fun _ => ((4 : ℤ) : EInt)
  upper := fun _ => ((10 : ℤ) : EInt)
  ordered := fun _ => by
    change ((4 : ℤ) : EInt) ≤ ((10 : ℤ) : EInt)
    exact WithBotTop.coe_le_coe.mpr (by norm_num)
  disjoint := by simp
  positive := by
    intro v _ z hz
    have hz4 : (4 : ℤ) ≤ z := WithBotTop.coe_le_coe.mp hz.1
    show (1 : ℤ) ≤ z
    omega
  symmetric := by simp

lemma positiveFourTenBoundaryData_order (n : ℕ) :
    AdaptedBoundaryNonnegativeOrder (positiveFourTenBoundaryData n)
      (positiveFourTenBoundaryData n) where
  same_boundary := rfl
  Bpos_nested := Set.Subset.rfl
  lower_le := fun _ _ => le_rfl
  upper_le := fun _ _ => le_rfl

lemma positiveFourTen_two_not_mem (n : ℕ) (v : Vertex n) :
    (2 : ℤ) ∉ (positiveFourTenBoundaryData n).κ v := by
  intro h
  have h4 : (4 : ℤ) ≤ 2 := WithBotTop.coe_le_coe.mp h.1
  omega

lemma positiveFourTen_four_mem (n : ℕ) (v : Vertex n) :
    (4 : ℤ) ∈ (positiveFourTenBoundaryData n).κ v := by
  constructor <;> exact WithBotTop.coe_le_coe.mpr (by norm_num)

lemma positiveFourTen_seven_mem (n : ℕ) (v : Vertex n) :
    (7 : ℤ) ∈ (positiveFourTenBoundaryData n).κ v := by
  constructor <;> exact WithBotTop.coe_le_coe.mpr (by norm_num)

lemma positiveFourTen_nine_mem (n : ℕ) (v : Vertex n) :
    (9 : ℤ) ∈ (positiveFourTenBoundaryData n).κ v := by
  constructor <;> exact WithBotTop.coe_le_coe.mpr (by norm_num)

/-- The numerical forbidden-candidate trace in the preceding interval model:
source `(2,4)` is `(forbidden,admissible)` and target `(7,9)` is
`(admissible,admissible)`. -/
theorem optionalLowerMass_counter_trace :
    optionalLowerMass False True = 0 ∧
    optionalLowerMass True True = (1 / 2 : ℝ) ∧
    ¬ optionalLowerMass True True ≤ optionalLowerMass False True := by
  norm_num [optionalLowerMass]

end
end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.adaptedCondition_upper_of_ne_commonNeighbours
#print axioms SquareIce.TorusLimit.adaptedCondition_lower_of_ne_commonNeighbours
#print axioms SquareIce.TorusLimit.adaptedRaw_orderedCoupling_of_nonnegativeOrder_commonNeighbours_ne
#print axioms SquareIce.TorusLimit.adaptedRaw_orderedCoupling_of_nonnegativeOrder_commonNeighbours_le
#print axioms SquareIce.TorusLimit.adaptedRaw_orderedCoupling_of_nonnegativeOrder_commonNeighbours_of_not_mem
#print axioms SquareIce.TorusLimit.positiveFourTenBoundaryData_order
#print axioms SquareIce.TorusLimit.optionalLowerMass_counter_trace
