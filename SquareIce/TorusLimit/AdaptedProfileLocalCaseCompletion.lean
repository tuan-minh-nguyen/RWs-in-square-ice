import SquareIce.TorusLimit.AdaptedProfileUnequalLocalCBC
import SquareIce.TorusLimit.AdaptedProfileMixedLocalCBC

/-!
# Exact support completion for adapted two-point local couplings

The north-west coupling handles `q ≤ p`.  This module adds the complementary
south-east coupling, proves that its cross pair is necessary when `p < q`,
and applies the resulting exact criterion to the literal raw adapted
common-neighbour kernels.  No global coupling or convergence is asserted.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance adaptedLocalCaseCompletionPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1600000

/-- South-east coupling of two two-point laws.  The source lower mass is `p`,
the target lower mass is `q`, and here `p ≤ q`.  Unlike the north-west
coupling this puts positive mass on `(y,x')`, so it requires `y ≤ x'`. -/
def twoPointSouthEastWeight {Ω : Type*} (x y x' y' : Ω) (p q : ℝ)
    (r : Ω × Ω) : ℝ :=
  if r = (x, x') then p else
  if r = (y, x') then q - p else
  if r = (y, y') then 1 - q else 0

lemma sum_twoPointSouthEastWeight {Ω : Type*} [Fintype Ω]
    (x y x' y' : Ω) (p q : ℝ) (hxy : x ≠ y) (hx'y' : x' ≠ y') :
    ∑ r, twoPointSouthEastWeight x y x' y' p q r = p + (q - p) + (1 - q) := by
  classical
  unfold twoPointSouthEastWeight
  have hf : (Finset.univ.filter (fun r : Ω × Ω =>
      r = (x, x') ∨ r = (y, x') ∨ r = (y, y'))) =
      ({(x, x'), (y, x'), (y, y')} : Finset (Ω × Ω)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
  have heq : (∑ r, (if r = (x, x') then p else
      if r = (y, x') then q - p else if r = (y, y') then 1 - q else 0)) =
      ∑ r, (if r = (x, x') ∨ r = (y, x') ∨ r = (y, y') then
        (if r = (x, x') then p else
          if r = (y, x') then q - p else if r = (y, y') then 1 - q else 0)
        else 0) := by
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r = (x, x') ∨ r = (y, x') ∨ r = (y, y')
    · simp [hr]
    · push_neg at hr
      simp [hr]
  rw [heq, ← Finset.sum_filter, hf]
  have h00 : (x, x') ≠ (y, x') := by
    intro h
    exact hxy (congrArg Prod.fst h)
  have h01 : (x, x') ≠ (y, y') := by
    intro h
    exact hxy (congrArg Prod.fst h)
  have h10 : (y, x') ≠ (y, y') := by
    intro h
    exact hx'y' (congrArg Prod.snd h)
  rw [Finset.sum_insert (by simp [h00, h01]),
    Finset.sum_insert (by simp [h10]), Finset.sum_singleton]
  simp [hxy, Ne.symm hxy, hx'y', Ne.symm hx'y']

/-- Exact south-east finite coupling. -/
def twoPointSouthEastCoupling {Ω : Type*} [Fintype Ω] [LE Ω]
    (wμ wν : Ω → ℝ) (outsideμ outsideν : Ω → Ω → Prop)
    (x y x' y' : Ω) (p q : ℝ)
    (hxy : x ≠ y) (hx'y' : x' ≠ y')
    (hp0 : 0 ≤ p) (hq1 : q ≤ 1) (hpq : p ≤ q)
    (hxx' : x ≤ x') (hyx' : y ≤ x') (hyy' : y ≤ y')
    (hμ : ∀ z, fiberKernel wμ outsideμ x z =
      if z = x then p else if z = y then 1 - p else 0)
    (hν : ∀ z, fiberKernel wν outsideν x' z =
      if z = x' then q else if z = y' then 1 - q else 0) :
    LocalOrderedFiberCoupling wμ wν outsideμ outsideν x x' where
  weight := twoPointSouthEastWeight x y x' y' p q
  nonneg r := by
    unfold twoPointSouthEastWeight
    split_ifs <;> first | exact hp0 | exact sub_nonneg.mpr hpq |
      exact sub_nonneg.mpr hq1 | exact le_rfl
  sum_weight := by
    rw [sum_twoPointSouthEastWeight x y x' y' p q hxy hx'y']
    ring
  fst_margin z := by
    classical
    by_cases hzx : z = x
    · subst z
      rw [hμ x]
      simp [twoPointSouthEastWeight, hxy, hx'y']
    · by_cases hzy : z = y
      · subst z
        rw [hμ y]
        simp [twoPointSouthEastWeight, hxy, Ne.symm hxy, hx'y']
        rw [sum_twoPoint_nested x' y' hx'y']
        ring
      · rw [hμ z]
        simp [twoPointSouthEastWeight, hzx, hzy]
  snd_margin z := by
    classical
    by_cases hzx : z = x'
    · subst z
      rw [hν x']
      simp [twoPointSouthEastWeight, hxy, hx'y']
      rw [sum_twoPoint_nested x y hxy]
      ring
    · by_cases hzy : z = y'
      · subst z
        rw [hν y']
        simp [twoPointSouthEastWeight, hxy, Ne.symm hxy, hx'y', Ne.symm hx'y']
      · rw [hν z]
        simp [twoPointSouthEastWeight, hzx, hzy]
  source_ordered := hxx'
  ordered r hr := by
    unfold twoPointSouthEastWeight at hr
    split_ifs at hr with h00 h10 h11
    · subst r
      exact hxx'
    · subst r
      exact hyx'
    · subst r
      exact hyy'
    · simp at hr


/-- The complete existence alternative for two two-point fibre kernels.  The
three standard order comparisons omit only `y ≤ x'`; that missing comparison
is needed exactly in the south-east regime `p < q`. -/
def twoPointCoupling_of_tail_le_or_cross {Ω : Type*} [Fintype Ω] [LE Ω]
    (wμ wν : Ω → ℝ) (outsideμ outsideν : Ω → Ω → Prop)
    (x y x' y' : Ω) (p q : ℝ)
    (hxy : x ≠ y) (hx'y' : x' ≠ y')
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hxx' : x ≤ x') (hxy' : x ≤ y') (hyy' : y ≤ y')
    (hμ : ∀ z, fiberKernel wμ outsideμ x z =
      if z = x then p else if z = y then 1 - p else 0)
    (hν : ∀ z, fiberKernel wν outsideν x' z =
      if z = x' then q else if z = y' then 1 - q else 0)
    (hcase : q ≤ p ∨ y ≤ x') :
    LocalOrderedFiberCoupling wμ wν outsideμ outsideν x x' := by
  by_cases hqp : q ≤ p
  · exact twoPointNorthWestCoupling wμ wν outsideμ outsideν x y x' y' p q
      hxy hx'y' hp0 hp1 hq0 hqp hxx' hxy' hyy' hμ hν
  · have hpq : p ≤ q := le_of_lt (lt_of_not_ge hqp)
    exact twoPointSouthEastCoupling wμ wν outsideμ outsideν x y x' y' p q
      hxy hx'y' hp0 hq1 hpq hxx' (hcase.resolve_left hqp) hyy' hμ hν

/-- If `p < q` and the upper source point is not below the lower target
point, no ordered coupling with the stipulated two-point margins exists.
Indeed, the whole target lower column must lie in the source lower row. -/
theorem not_nonempty_twoPointCoupling_of_lt_of_not_le
    {Ω : Type*} [Fintype Ω] [LE Ω]
    {wμ wν : Ω → ℝ} {outsideμ outsideν : Ω → Ω → Prop}
    {x y x' y' : Ω} {p q : ℝ}
    (hxy : x ≠ y) (hx'y' : x' ≠ y') (hpq : p < q) (hyx' : ¬ y ≤ x')
    (hμ : ∀ z, fiberKernel wμ outsideμ x z =
      if z = x then p else if z = y then 1 - p else 0)
    (hν : ∀ z, fiberKernel wν outsideν x' z =
      if z = x' then q else if z = y' then 1 - q else 0) :
    ¬ Nonempty (LocalOrderedFiberCoupling wμ wν outsideμ outsideν x x') := by
  rintro ⟨C⟩
  have hy0 : C.weight (y, x') = 0 := by
    by_contra hne
    exact hyx' (C.ordered (y, x') hne)
  have hprow : (∑ t, C.weight (x, t)) = p := by
    rw [C.fst_margin, hμ x]
    simp [hxy]
  have hqcol : (∑ s, C.weight (s, x')) = q := by
    rw [C.snd_margin, hν x']
    simp
  have hcol : (∑ s, C.weight (s, x')) = C.weight (x, x') := by
    apply Finset.sum_eq_single x
    · intro s _ hsx
      by_cases hsy : s = y
      · subst s
        exact hy0
      · have hzero : (∑ t, C.weight (s, t)) = 0 := by
          rw [C.fst_margin, hμ s]
          simp [hsx, hsy]
        have hle : C.weight (s, x') ≤ ∑ t, C.weight (s, t) :=
          Finset.single_le_sum (fun t _ => C.nonneg (s, t)) (Finset.mem_univ x')
        rw [hzero] at hle
        exact le_antisymm hle (C.nonneg (s, x'))
    · simp
  have hqx : C.weight (x, x') = q := hcol.symm.trans hqcol
  have hle : C.weight (x, x') ≤ p := by
    rw [← hprow]
    exact Finset.single_le_sum (fun t _ => C.nonneg (x, t)) (Finset.mem_univ x')
  rw [hqx] at hle
  linarith



/-- Literal raw adapted common-neighbour coupling without endpoint guards.
Either the north-west tail inequality holds, or the upper source candidate is
below the lower target candidate (expressed here by `m + 2 ≤ r`). -/
def adaptedRaw_orderedCoupling_commonNeighbours_of_tail_le_or_gap
    {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
    (D D' : AdaptedBoundaryData n)
    (hm : 2 ≤ m) (hr : 2 ≤ r) (huv : (torusGraph n).Adj u v)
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
    (hcase : optionalLowerMass (AbsoluteAdaptedCondition D' ρ)
        (AbsoluteAdaptedCondition D' τ) ≤
      optionalLowerMass (AbsoluteAdaptedCondition D ξ)
        (AbsoluteAdaptedCondition D η) ∨ m + 2 ≤ r) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ := by
  have hmr : m ≤ r := by
    have hv := hsource (planeRepresentative v)
    change torusHeightAt ξ.1 v ≤ torusHeightAt ρ.1 v at hv
    omega
  have hxy : ξ ≠ η := by
    intro h
    have hv := congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 v) h
    rw [hξv, hηv] at hv
    omega
  have hx'y' : ρ ≠ τ := by
    intro h
    have hv := congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 v) h
    rw [hρv, hτv] at hv
    omega
  have hρτ : ρ ≤ τ := commonNeighbours_lower_le_upper hr hρv hτv hτ
  have hξτ : ξ ≤ τ := hsource.trans hρτ
  have hητ : η ≤ τ := by
    intro x
    change η.1.1.1 x ≤ τ.1.1.1 x
    rw [← torusHeightAt_vertexMod η.1 x, ← torusHeightAt_vertexMod τ.1 x]
    by_cases hx : vertexMod n x = v
    · rw [hx, hηv, hτv]
      omega
    · rw [hη _ hx, hτ _ hx]
      exact hsource (planeRepresentative (vertexMod n x))
  have hcross : optionalLowerMass (AbsoluteAdaptedCondition D' ρ)
        (AbsoluteAdaptedCondition D' τ) ≤
      optionalLowerMass (AbsoluteAdaptedCondition D ξ)
        (AbsoluteAdaptedCondition D η) ∨ η ≤ ρ := by
    rcases hcase with hq | hgap
    · exact Or.inl hq
    · right
      intro x
      change η.1.1.1 x ≤ ρ.1.1.1 x
      rw [← torusHeightAt_vertexMod η.1 x, ← torusHeightAt_vertexMod ρ.1 x]
      by_cases hx : vertexMod n x = v
      · rw [hx, hηv, hρv]
        omega
      · rw [hη _ hx]
        exact hsource (planeRepresentative (vertexMod n x))
  exact twoPointCoupling_of_tail_le_or_cross
    (adaptedRawWeight D) (adaptedRawWeight D')
    (AdaptedSameOutside v) (AdaptedSameOutside v) ξ η ρ τ
    (optionalLowerMass (AbsoluteAdaptedCondition D ξ)
      (AbsoluteAdaptedCondition D η))
    (optionalLowerMass (AbsoluteAdaptedCondition D' ρ)
      (AbsoluteAdaptedCondition D' τ))
    hxy hx'y' optionalLowerMass_nonneg optionalLowerMass_le_one
    optionalLowerMass_nonneg optionalLowerMass_le_one hsource hξτ hητ
    (adaptedRaw_fiberKernel_commonNeighbours_ge_two D hm hξnbr huv hξv hηv hη hμ)
    (adaptedRaw_fiberKernel_commonNeighbours_ge_two D' hr hρnbr huv hρv hτv hτ hν)
    hcross

/-- All support cases, including forbidden lower or upper candidates, are
coupled whenever the two common-neighbour heights differ by at least two. -/
def adaptedRaw_orderedCoupling_commonNeighbours_of_gap
    {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
    (D D' : AdaptedBoundaryData n)
    (hm : 2 ≤ m) (hr : 2 ≤ r) (huv : (torusGraph n).Adj u v)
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
    (hgap : m + 2 ≤ r) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ :=
  adaptedRaw_orderedCoupling_commonNeighbours_of_tail_le_or_gap D D' hm hr huv
    hξnbr hξv hηv hη hρnbr hρv hτv hτ hsource hμ hν (Or.inr hgap)

/-- Exact existence criterion for the literal raw adapted common-neighbour
branch.  In the complementary case `p < q` and `r < m + 2`, the upper source
value is strictly above the lower target value and the margin obstruction
above rules out every coupling, not merely the two explicit constructions. -/
theorem nonempty_adaptedRaw_orderedCoupling_commonNeighbours_iff
    {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
    (D D' : AdaptedBoundaryData n)
    (hm : 2 ≤ m) (hr : 2 ≤ r) (huv : (torusGraph n).Adj u v)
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
    (hν : AbsoluteAdaptedCondition D' ρ ∨ AbsoluteAdaptedCondition D' τ) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ) ↔
    optionalLowerMass (AbsoluteAdaptedCondition D' ρ)
        (AbsoluteAdaptedCondition D' τ) ≤
      optionalLowerMass (AbsoluteAdaptedCondition D ξ)
        (AbsoluteAdaptedCondition D η) ∨ m + 2 ≤ r := by
  let p : ℝ := optionalLowerMass (AbsoluteAdaptedCondition D ξ)
    (AbsoluteAdaptedCondition D η)
  let q : ℝ := optionalLowerMass (AbsoluteAdaptedCondition D' ρ)
    (AbsoluteAdaptedCondition D' τ)
  have hxy : ξ ≠ η := by
    intro h
    have hv := congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 v) h
    rw [hξv, hηv] at hv
    omega
  have hx'y' : ρ ≠ τ := by
    intro h
    have hv := congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 v) h
    rw [hρv, hτv] at hv
    omega
  have hkμ := adaptedRaw_fiberKernel_commonNeighbours_ge_two D hm hξnbr huv
    hξv hηv hη hμ
  have hkν := adaptedRaw_fiberKernel_commonNeighbours_ge_two D' hr hρnbr huv
    hρv hτv hτ hν
  constructor
  · rintro ⟨C⟩
    by_cases hcase : q ≤ p ∨ m + 2 ≤ r
    · exact hcase
    · push_neg at hcase
      have hpq : p < q := hcase.1
      have hgap : r < m + 2 := hcase.2
      have hyx' : ¬ η ≤ ρ := by
        intro h
        have hv := h (planeRepresentative v)
        change torusHeightAt η.1 v ≤ torusHeightAt ρ.1 v at hv
        rw [hηv, hρv] at hv
        omega
      exact ((not_nonempty_twoPointCoupling_of_lt_of_not_le hxy hx'y' hpq hyx'
        hkμ hkν) ⟨C⟩).elim
  · intro hcase
    exact ⟨adaptedRaw_orderedCoupling_commonNeighbours_of_tail_le_or_gap D D'
      hm hr huv hξnbr hξv hηv hη hρnbr hρv hτv hτ hsource hμ hν hcase⟩

/-- The three positive-mass entries in the `[4,10]` support pattern after
using the south-east constructor.  The lower source event has zero mass;
both positive events use the allowed upper source point. -/
theorem fourTen_southEast_support {Ω : Type*} (x y x' y' : Ω)
    (hxy : x ≠ y) (hx'y' : x' ≠ y') :
    twoPointSouthEastWeight x y x' y' 0 (1 / 2 : ℝ) (x, x') = 0 ∧
    twoPointSouthEastWeight x y x' y' 0 (1 / 2 : ℝ) (y, x') = 1 / 2 ∧
    twoPointSouthEastWeight x y x' y' 0 (1 / 2 : ℝ) (y, y') = 1 / 2 := by
  simp [twoPointSouthEastWeight, hxy, Ne.symm hxy, hx'y', Ne.symm hx'y']
  norm_num


end
end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.twoPointSouthEastCoupling
#print axioms SquareIce.TorusLimit.twoPointCoupling_of_tail_le_or_cross
#print axioms SquareIce.TorusLimit.not_nonempty_twoPointCoupling_of_lt_of_not_le
#print axioms SquareIce.TorusLimit.adaptedRaw_orderedCoupling_commonNeighbours_of_tail_le_or_gap
#print axioms SquareIce.TorusLimit.adaptedRaw_orderedCoupling_commonNeighbours_of_gap
#print axioms SquareIce.TorusLimit.nonempty_adaptedRaw_orderedCoupling_commonNeighbours_iff
#print axioms SquareIce.TorusLimit.fourTen_southEast_support
#print axioms SquareIce.TorusLimit.twoPointCoupling_of_tail_le_or_cross
#print axioms SquareIce.TorusLimit.not_nonempty_twoPointCoupling_of_lt_of_not_le
