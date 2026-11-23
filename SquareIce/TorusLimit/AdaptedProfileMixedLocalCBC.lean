import SquareIce.TorusLimit.AdaptedProfileNeighbourOneLocalCBC

/-!
# Mixed singleton/two-point adapted local CBC

Exact coupling constructors for a deterministic fibre on one side and a
common-neighbour or insertion fibre on the other. The source/target candidate
order is derived from the actual torus height geometry.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance adaptedProfileMixedLocalCBCPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1600000

/-- Coupling of a singleton source to a two-point target. -/
def singletonTwoPointWeight {Ω : Type*} (x x' y' : Ω) (q : ℝ) (r : Ω × Ω) : ℝ :=
  if r = (x, x') then q else if r = (x, y') then 1 - q else 0

lemma sum_singletonTwoPointWeight_row {Ω : Type*} [Fintype Ω]
    (x x' y' : Ω) (q : ℝ) (hx'y' : x' ≠ y') (z : Ω) :
    (∑ t, singletonTwoPointWeight x x' y' q (z, t)) = if z = x then 1 else 0 := by
  classical
  by_cases hzx : z = x
  · subst z
    unfold singletonTwoPointWeight
    simp only [Prod.mk.injEq, true_and]
    rw [show (∑ t, if t = x' then q else if t = y' then 1 - q else 0) =
      q + (1 - q) from sum_twoPoint_nested x' y' hx'y' q (1 - q)]
    ring_nf
    simp
  · simp [singletonTwoPointWeight, hzx]

/-- Exact singleton/two-point coupling. -/
def singletonTwoPointCoupling {Ω : Type*} [Fintype Ω] [LE Ω]
    (wμ wν : Ω → ℝ) (outsideμ outsideν : Ω → Ω → Prop)
    (x x' y' : Ω) (q : ℝ) (hx'y' : x' ≠ y')
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hxx' : x ≤ x') (hxy' : x ≤ y')
    (hμ : ∀ z, fiberKernel wμ outsideμ x z = if z = x then (1 : ℝ) else 0)
    (hν : ∀ z, fiberKernel wν outsideν x' z =
      if z = x' then q else if z = y' then 1 - q else 0) :
    LocalOrderedFiberCoupling wμ wν outsideμ outsideν x x' where
  weight := singletonTwoPointWeight x x' y' q
  nonneg r := by
    unfold singletonTwoPointWeight
    split_ifs <;> first | exact hq0 | exact sub_nonneg.mpr hq1 | exact le_rfl
  sum_weight := by
    rw [Fintype.sum_prod_type]
    simp_rw [sum_singletonTwoPointWeight_row x x' y' q hx'y']
    simp
  fst_margin z := by
    rw [sum_singletonTwoPointWeight_row x x' y' q hx'y', hμ z]
  snd_margin z := by
    classical
    by_cases hzx : z = x'
    · subst z
      rw [hν x']
      simp [singletonTwoPointWeight, hx'y']
    · by_cases hzy : z = y'
      · subst z
        rw [hν y']
        simp [singletonTwoPointWeight, hx'y', Ne.symm hx'y']
      · rw [hν z]
        simp [singletonTwoPointWeight, hzx, hzy]
  source_ordered := hxx'
  ordered r hr := by
    unfold singletonTwoPointWeight at hr
    split_ifs at hr with h0 h1
    · subst r
      exact hxx'
    · subst r
      exact hxy'
    · simp at hr

/-- Coupling of a two-point source to a singleton target. -/
def twoPointSingletonWeight {Ω : Type*} (x y x' : Ω) (p : ℝ) (r : Ω × Ω) : ℝ :=
  if r = (x, x') then p else if r = (y, x') then 1 - p else 0

lemma sum_twoPointSingletonWeight_column {Ω : Type*} [Fintype Ω]
    (x y x' : Ω) (p : ℝ) (hxy : x ≠ y) (z : Ω) :
    (∑ s, twoPointSingletonWeight x y x' p (s, z)) = if z = x' then 1 else 0 := by
  classical
  by_cases hzx : z = x'
  · subst z
    unfold twoPointSingletonWeight
    simp only [Prod.mk.injEq, and_true]
    rw [show (∑ s, if s = x then p else if s = y then 1 - p else 0) =
      p + (1 - p) from sum_twoPoint_nested x y hxy p (1 - p)]
    ring_nf
    simp
  · simp [twoPointSingletonWeight, hzx]

/-- Exact two-point/singleton coupling. -/
def twoPointSingletonCoupling {Ω : Type*} [Fintype Ω] [LE Ω]
    (wμ wν : Ω → ℝ) (outsideμ outsideν : Ω → Ω → Prop)
    (x y x' : Ω) (p : ℝ) (hxy : x ≠ y)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hxx' : x ≤ x') (hyx' : y ≤ x')
    (hμ : ∀ z, fiberKernel wμ outsideμ x z =
      if z = x then p else if z = y then 1 - p else 0)
    (hν : ∀ z, fiberKernel wν outsideν x' z = if z = x' then (1 : ℝ) else 0) :
    LocalOrderedFiberCoupling wμ wν outsideμ outsideν x x' where
  weight := twoPointSingletonWeight x y x' p
  nonneg r := by
    unfold twoPointSingletonWeight
    split_ifs <;> first | exact hp0 | exact sub_nonneg.mpr hp1 | exact le_rfl
  sum_weight := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [sum_twoPointSingletonWeight_column x y x' p hxy]
    simp
  fst_margin z := by
    classical
    by_cases hzx : z = x
    · subst z
      rw [hμ x]
      simp [twoPointSingletonWeight, hxy]
    · by_cases hzy : z = y
      · subst z
        rw [hμ y]
        simp [twoPointSingletonWeight, hxy, Ne.symm hxy]
      · rw [hμ z]
        simp [twoPointSingletonWeight, hzx, hzy]
  snd_margin z := by
    rw [sum_twoPointSingletonWeight_column x y x' p hxy, hν z]
  source_ordered := hxx'
  ordered r hr := by
    unfold twoPointSingletonWeight at hr
    split_ifs at hr with h0 h1
    · subst r
      exact hxx'
    · subst r
      exact hyx'
    · simp at hr

/-- A common-neighbour lower/upper pair is ordered whenever `m ≥ 2`. -/
lemma commonNeighbours_lower_le_upper {n : ℕ} [NeZero n]
    {ρ τ : NonnegativeTorusHeight n} {v : Vertex n} {r : ℤ}
    (_hr : 2 ≤ r)
    (hρv : torusHeightAt ρ.1 v = r - 1)
    (hτv : torusHeightAt τ.1 v = r + 1)
    (hτ : ∀ w : Vertex n, w ≠ v → torusHeightAt τ.1 w = torusHeightAt ρ.1 w) :
    ρ ≤ τ := by
  intro x
  change ρ.1.1.1 x ≤ τ.1.1.1 x
  rw [← torusHeightAt_vertexMod ρ.1 x, ← torusHeightAt_vertexMod τ.1 x]
  by_cases hx : vertexMod n x = v
  · rw [hx, hρv, hτv]
    omega
  · rw [hτ _ hx]

/-- If the lower profile has two unequal neighbours and the target has common
neighbours `r`, the fixed lower value is at most the target lower candidate. -/
lemma fixed_value_le_common_lower {n : ℕ} [NeZero n]
    {ξ ρ : NonnegativeTorusHeight n} {v u w : Vertex n} {r : ℤ}
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hne : torusHeightAt ξ.1 u ≠ torusHeightAt ξ.1 w)
    (hρnbr : ∀ z : Vertex n, (torusGraph n).Adj z v → torusHeightAt ρ.1 z = r)
    (hsource : ξ ≤ ρ) :
    torusHeightAt ξ.1 v + 1 ≤ r := by
  have hu := hsource (planeRepresentative u)
  have hw := hsource (planeRepresentative w)
  change torusHeightAt ξ.1 u ≤ torusHeightAt ρ.1 u at hu
  change torusHeightAt ξ.1 w ≤ torusHeightAt ρ.1 w at hw
  rw [hρnbr u huv] at hu
  rw [hρnbr w hwv] at hw
  rcases neighbour_values_of_ne huv hwv hne with h | h <;> omega

/-- Conversely, a common-neighbour upper candidate is below a fixed target
with unequal neighbours. -/
lemma common_upper_le_fixed_value {n : ℕ} [NeZero n]
    {ξ ρ : NonnegativeTorusHeight n} {v u w : Vertex n} {m : ℤ}
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hξnbr : ∀ z : Vertex n, (torusGraph n).Adj z v → torusHeightAt ξ.1 z = m)
    (hρne : torusHeightAt ρ.1 u ≠ torusHeightAt ρ.1 w)
    (hsource : ξ ≤ ρ) :
    m + 1 ≤ torusHeightAt ρ.1 v := by
  have hu := hsource (planeRepresentative u)
  have hw := hsource (planeRepresentative w)
  change torusHeightAt ξ.1 u ≤ torusHeightAt ρ.1 u at hu
  change torusHeightAt ξ.1 w ≤ torusHeightAt ρ.1 w at hw
  rw [hξnbr u huv] at hu
  rw [hξnbr w hwv] at hw
  rcases neighbour_values_of_ne huv hwv hρne with h | h <;> omega

/-- Pointwise order of profiles which differ only at `v`, using their two
local values. -/
lemma nonnegativeProfile_le_of_eq_off_of_value_le {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hv : torusHeightAt ξ.1 v ≤ torusHeightAt η.1 v) : ξ ≤ η := by
  intro x
  change ξ.1.1.1 x ≤ η.1.1.1 x
  rw [← torusHeightAt_vertexMod ξ.1 x, ← torusHeightAt_vertexMod η.1 x]
  by_cases hx : vertexMod n x = v
  · rw [hx]
    exact hv
  · rw [hη _ hx]


/-- With common neighbour height zero, nonnegativity removes the lower
candidate and leaves a singleton fibre. -/
theorem agree_off_iff_eq_of_commonNeighbours_eq_zero {n : ℕ} [NeZero n]
    {ξ ζ : NonnegativeTorusHeight n} {v u : Vertex n}
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = 0)
    (huv : (torusGraph n).Adj u v) :
    (∀ w : Vertex n, w ≠ v → torusHeightAt ζ.1 w = torusHeightAt ξ.1 w) ↔ ζ = ξ := by
  have value_one (a : NonnegativeTorusHeight n)
      (ha : ∀ w : Vertex n, w ≠ v → torusHeightAt a.1 w = torusHeightAt ξ.1 w) :
      torusHeightAt a.1 v = 1 := by
    rcases localValue_eq_sub_one_or_add_one hnbr huv ha with h | h
    · have hp : 0 ≤ torusHeightAt a.1 v := a.2 (planeRepresentative v)
      omega
    · exact h
  constructor
  · intro hoff
    exact nonnegativeProfile_ext_of_eq_at v
      ((value_one ζ hoff).trans (value_one ξ (fun _ _ => rfl)).symm) hoff
  · rintro rfl
    exact fun _ _ => rfl

/-- Exact raw adapted singleton kernel for common neighbour height zero. -/
theorem adaptedRaw_fiberKernel_of_commonNeighbours_eq_zero
    {n : ℕ} [NeZero n] {ξ : NonnegativeTorusHeight n} {v u : Vertex n}
    (D : AdaptedBoundaryData n)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = 0)
    (huv : (torusGraph n).Adj u v)
    (hξ : AbsoluteAdaptedCondition D ξ) (ζ : NonnegativeTorusHeight n) :
    fiberKernel (adaptedRawWeight D) (AdaptedSameOutside v) ξ ζ =
      if ζ = ξ then (1 : ℝ) else 0 := by
  have hclass : ∀ ζ : NonnegativeTorusHeight n,
      AdaptedSameOutside v ξ ζ ↔ ζ = ξ := by
    intro ζ
    have hc := agree_off_iff_eq_of_commonNeighbours_eq_zero hnbr huv (ζ := ζ)
    constructor
    · intro h
      apply hc.mp
      intro w hw
      exact (h w hw).symm
    · intro h w hw
      exact (hc.mpr h w hw).symm
  have hw := ne_of_gt ((adaptedRawWeight_pos_iff D ξ).mpr hξ)
  exact fiberKernel_eq_singleton (adaptedRawWeight D) (AdaptedSameOutside v)
    ξ hw hclass ζ

/-- Ordered local update in the common-zero/common-zero branch. -/
def adaptedRaw_orderedCoupling_of_commonNeighbours_eq_zero
    {n : ℕ} [NeZero n] {ξ ρ : NonnegativeTorusHeight n} {v u : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (hξnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = 0)
    (hρnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ρ.1 w = 0)
    (huv : (torusGraph n).Adj u v)
    (hξ : AbsoluteAdaptedCondition D ξ) (hρ : AbsoluteAdaptedCondition D' ρ)
    (hsource : ξ ≤ ρ) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ := by
  exact deterministicFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
    (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ hsource
    (adaptedRaw_fiberKernel_of_commonNeighbours_eq_zero D hξnbr huv hξ)
    (adaptedRaw_fiberKernel_of_commonNeighbours_eq_zero D' hρnbr huv hρ)

/-- Deterministic source against a common-neighbour target with `r ≥ 2`.
No optional-support comparison is needed because the fixed source is below both
candidates by the torus neighbour geometry. -/
def adaptedRaw_orderedCoupling_of_neighbour_ne_left_commonNeighbours_ge_two
    {n : ℕ} [NeZero n]
    {ξ ρ τ : NonnegativeTorusHeight n} {v u w : Vertex n} {r : ℤ}
    (D D' : AdaptedBoundaryData n)
    (hr : 2 ≤ r) (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hξne : torusHeightAt ξ.1 u ≠ torusHeightAt ξ.1 w)
    (hξD : AbsoluteAdaptedCondition D ξ)
    (hρnbr : ∀ z : Vertex n, (torusGraph n).Adj z v → torusHeightAt ρ.1 z = r)
    (hρv : torusHeightAt ρ.1 v = r - 1)
    (hτv : torusHeightAt τ.1 v = r + 1)
    (hτ : ∀ z : Vertex n, z ≠ v → torusHeightAt τ.1 z = torusHeightAt ρ.1 z)
    (hsource : ξ ≤ ρ)
    (hν : AbsoluteAdaptedCondition D' ρ ∨ AbsoluteAdaptedCondition D' τ) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ := by
  have hρτ : ρ ≤ τ := commonNeighbours_lower_le_upper hr hρv hτv hτ
  have hξτ : ξ ≤ τ := hsource.trans hρτ
  have hρτne : ρ ≠ τ := by
    intro h
    have hv := congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 v) h
    rw [hρv, hτv] at hv
    omega
  exact singletonTwoPointCoupling (adaptedRawWeight D) (adaptedRawWeight D')
    (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ τ
    (optionalLowerMass (AbsoluteAdaptedCondition D' ρ) (AbsoluteAdaptedCondition D' τ))
    hρτne optionalLowerMass_nonneg optionalLowerMass_le_one hsource hξτ
    (adaptedRaw_fiberKernel_of_neighbour_ne D huv hwv hξne hξD)
    (adaptedRaw_fiberKernel_commonNeighbours_ge_two D' hr hρnbr huv hρv hτv hτ hν)

/-- Common-neighbour source with `m ≥ 2` against a deterministic target. -/
def adaptedRaw_orderedCoupling_of_neighbour_ne_right_commonNeighbours_ge_two
    {n : ℕ} [NeZero n]
    {ξ η ρ : NonnegativeTorusHeight n} {v u w : Vertex n} {m : ℤ}
    (D D' : AdaptedBoundaryData n)
    (hm : 2 ≤ m) (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hξnbr : ∀ z : Vertex n, (torusGraph n).Adj z v → torusHeightAt ξ.1 z = m)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ z : Vertex n, z ≠ v → torusHeightAt η.1 z = torusHeightAt ξ.1 z)
    (hμ : AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η)
    (hρne : torusHeightAt ρ.1 u ≠ torusHeightAt ρ.1 w)
    (hρD : AbsoluteAdaptedCondition D' ρ)
    (hsource : ξ ≤ ρ) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ := by
  have hξηne : ξ ≠ η := by
    intro h
    have hv := congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 v) h
    rw [hξv, hηv] at hv
    omega
  have hcenter : torusHeightAt η.1 v ≤ torusHeightAt ρ.1 v := by
    rw [hηv]
    exact common_upper_le_fixed_value huv hwv hξnbr hρne hsource
  have hηρ : η ≤ ρ := by
    intro x
    change η.1.1.1 x ≤ ρ.1.1.1 x
    rw [← torusHeightAt_vertexMod η.1 x, ← torusHeightAt_vertexMod ρ.1 x]
    by_cases hx : vertexMod n x = v
    · rw [hx]
      exact hcenter
    · rw [hη _ hx]
      exact hsource (planeRepresentative (vertexMod n x))
  exact twoPointSingletonCoupling (adaptedRawWeight D) (adaptedRawWeight D')
    (AdaptedSameOutside v) (AdaptedSameOutside v) ξ η ρ
    (optionalLowerMass (AbsoluteAdaptedCondition D ξ) (AbsoluteAdaptedCondition D η))
    hξηne optionalLowerMass_nonneg optionalLowerMass_le_one hsource hηρ
    (adaptedRaw_fiberKernel_commonNeighbours_ge_two D hm hξnbr huv hξv hηv hη hμ)
    (adaptedRaw_fiberKernel_of_neighbour_ne D' huv hwv hρne hρD)



/-- The common-neighbour height of an actual nonnegative profile is nonnegative. -/
lemma zero_le_commonNeighbour_value {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {v u : Vertex n} {m : ℤ}
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (huv : (torusGraph n).Adj u v) : 0 ≤ m := by
  rw [← hnbr u huv]
  exact ξ.2 (planeRepresentative u)

/-- Exterior classification for an insertion, in the raw adapted relation. -/
lemma adaptedSameOutside_insertion_iff {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} {v : Vertex n}
    (hins : ProfileInsertion ξ η v)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = 1)
    (hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v)
    (ζ : NonnegativeTorusHeight n) :
    AdaptedSameOutside v ξ ζ ↔ ζ = ξ ∨ ζ = η := by
  have hc := agree_off_iff_eq_old_or_new hins hnbr hu0 ζ
  constructor
  · intro h
    apply hc.mp
    intro w hw
    exact (h w hw).symm
  · intro h w hw
    exact (hc.mpr h w hw).symm

/-- Deterministic source against a neighbour-one insertion target. -/
def adaptedRaw_orderedCoupling_of_neighbour_ne_left_neighbours_one
    {n : ℕ} [NeZero n]
    {ξ ρ τ : NonnegativeTorusHeight n} {v u w : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hξne : torusHeightAt ξ.1 u ≠ torusHeightAt ξ.1 w)
    (hξD : AbsoluteAdaptedCondition D ξ)
    (hinsρ : ProfileInsertion ρ τ v)
    (hρnbr : ∀ z : Vertex n, (torusGraph n).Adj z v → torusHeightAt ρ.1 z = 1)
    (hsource : ξ ≤ ρ)
    (hν : AbsoluteAdaptedCondition D' ρ ∨ AbsoluteAdaptedCondition D' τ) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ := by
  have hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v := ⟨u, huv⟩
  have hρτ : ρ ≤ τ := nonnegativeProfile_le_of_insertion hinsρ
  have hξτ : ξ ≤ τ := hsource.trans hρτ
  have hρτne : ρ ≠ τ := by
    intro h
    have hv := congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 v) h
    rw [hinsρ.old_zero] at hv
    exact (ne_of_gt hinsρ.new_pos) hv.symm
  exact singletonTwoPointCoupling (adaptedRawWeight D) (adaptedRawWeight D')
    (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ τ
    (adaptedRawLowerRatio D' ρ τ) hρτne
    (adaptedRawLowerRatio_nonneg D' ρ τ) (adaptedRawLowerRatio_le_one D' ρ τ hν)
    hsource hξτ (adaptedRaw_fiberKernel_of_neighbour_ne D huv hwv hξne hξD)
    (adaptedRaw_fiberKernel_of_twoPointClass D' ρ τ hρτne
      (adaptedSameOutside_insertion_iff hinsρ hρnbr hu0) hν)

/-- Neighbour-one insertion source against a deterministic target. -/
def adaptedRaw_orderedCoupling_of_neighbour_ne_right_neighbours_one
    {n : ℕ} [NeZero n]
    {ξ η ρ : NonnegativeTorusHeight n} {v u w : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hinsξ : ProfileInsertion ξ η v)
    (hξnbr : ∀ z : Vertex n, (torusGraph n).Adj z v → torusHeightAt ξ.1 z = 1)
    (hμ : AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η)
    (hρne : torusHeightAt ρ.1 u ≠ torusHeightAt ρ.1 w)
    (hρD : AbsoluteAdaptedCondition D' ρ)
    (hsource : ξ ≤ ρ) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ := by
  have hu0 : ∃ u : Vertex n, (torusGraph n).Adj u v := ⟨u, huv⟩
  have hξηne : ξ ≠ η := by
    intro h
    have hv := congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 v) h
    rw [hinsξ.old_zero] at hv
    exact (ne_of_gt hinsξ.new_pos) hv.symm
  have hηv := insertion_new_value_eq_two hinsξ hξnbr hu0
  have hcenter : torusHeightAt η.1 v ≤ torusHeightAt ρ.1 v := by
    rw [hηv]
    exact common_upper_le_fixed_value huv hwv hξnbr hρne hsource
  have hηρ : η ≤ ρ := by
    intro x
    change η.1.1.1 x ≤ ρ.1.1.1 x
    rw [← torusHeightAt_vertexMod η.1 x, ← torusHeightAt_vertexMod ρ.1 x]
    by_cases hx : vertexMod n x = v
    · rw [hx]
      exact hcenter
    · rw [hinsξ.eq_of_ne _ hx]
      exact hsource (planeRepresentative (vertexMod n x))
  exact twoPointSingletonCoupling (adaptedRawWeight D) (adaptedRawWeight D')
    (AdaptedSameOutside v) (AdaptedSameOutside v) ξ η ρ
    (adaptedRawLowerRatio D ξ η) hξηne
    (adaptedRawLowerRatio_nonneg D ξ η) (adaptedRawLowerRatio_le_one D ξ η hμ)
    hsource hηρ
    (adaptedRaw_fiberKernel_of_twoPointClass D ξ η hξηne
      (adaptedSameOutside_insertion_iff hinsξ hξnbr hu0) hμ)
    (adaptedRaw_fiberKernel_of_neighbour_ne D' huv hwv hρne hρD)

/-- Deterministic source against a common-zero singleton target. -/
def adaptedRaw_orderedCoupling_of_neighbour_ne_left_commonNeighbours_eq_zero
    {n : ℕ} [NeZero n] {ξ ρ : NonnegativeTorusHeight n} {v u w : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hξne : torusHeightAt ξ.1 u ≠ torusHeightAt ξ.1 w)
    (hξD : AbsoluteAdaptedCondition D ξ)
    (hρnbr : ∀ z : Vertex n, (torusGraph n).Adj z v → torusHeightAt ρ.1 z = 0)
    (hρD : AbsoluteAdaptedCondition D' ρ) (hsource : ξ ≤ ρ) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ := by
  exact deterministicFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
    (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ hsource
    (adaptedRaw_fiberKernel_of_neighbour_ne D huv hwv hξne hξD)
    (adaptedRaw_fiberKernel_of_commonNeighbours_eq_zero D' hρnbr huv hρD)

/-- Common-zero singleton source against a deterministic target. -/
def adaptedRaw_orderedCoupling_of_neighbour_ne_right_commonNeighbours_eq_zero
    {n : ℕ} [NeZero n] {ξ ρ : NonnegativeTorusHeight n} {v u w : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hξnbr : ∀ z : Vertex n, (torusGraph n).Adj z v → torusHeightAt ξ.1 z = 0)
    (hξD : AbsoluteAdaptedCondition D ξ)
    (hρne : torusHeightAt ρ.1 u ≠ torusHeightAt ρ.1 w)
    (hρD : AbsoluteAdaptedCondition D' ρ) (hsource : ξ ≤ ρ) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ := by
  exact deterministicFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
    (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ hsource
    (adaptedRaw_fiberKernel_of_commonNeighbours_eq_zero D hξnbr huv hξD)
    (adaptedRaw_fiberKernel_of_neighbour_ne D' huv hwv hρne hρD)


end
end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.singletonTwoPointCoupling
#print axioms SquareIce.TorusLimit.twoPointSingletonCoupling
#print axioms SquareIce.TorusLimit.fixed_value_le_common_lower
#print axioms SquareIce.TorusLimit.common_upper_le_fixed_value
#print axioms SquareIce.TorusLimit.adaptedRaw_orderedCoupling_of_commonNeighbours_eq_zero
#print axioms SquareIce.TorusLimit.adaptedRaw_orderedCoupling_of_neighbour_ne_left_commonNeighbours_ge_two
#print axioms SquareIce.TorusLimit.adaptedRaw_orderedCoupling_of_neighbour_ne_right_commonNeighbours_ge_two
#print axioms SquareIce.TorusLimit.adaptedRaw_orderedCoupling_of_neighbour_ne_left_neighbours_one
#print axioms SquareIce.TorusLimit.adaptedRaw_orderedCoupling_of_neighbour_ne_right_neighbours_one
