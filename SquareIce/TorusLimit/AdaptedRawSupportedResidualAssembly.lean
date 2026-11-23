import SquareIce.TorusLimit.SupportedLocalFibreNormalForm

/-!
# Residual supported fibres in the raw adapted local coupling assembly

The insertion and common-neighbour two-point normal forms do not cover the
deterministic singleton fibres.  This file imports m3's actual sampled local
normal forms and reuses its `lowerCandidate`, `upperCandidate`, `lowerMass`,
support and kernel declarations without duplication.  Exact ordered-coupling
criteria are proved against both deterministic and two-point fibres.  The
criteria are endpoint-aware: an order comparison with a candidate is needed
only when that candidate has positive mass.  The joint law is anchored at the
actual supported samples, not at an artificial lower representative.

A zero-normalization fibre is degenerate.  It cannot support an ordered fibre
coupling on either side, and it cannot occur at an adapted-supported sample.
No global CBC or two-point/two-point table is asserted here; arbitrary-profile
fibre extraction remains the imported m3 result.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance adaptedRawSupportedResidualPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1600000

/-- In a coupling with singleton source margin, a target column is just its
entry in the unique possible source row. -/
lemma LocalOrderedFiberCoupling.fst_weight_of_singleton
    {Ω : Type*} [Fintype Ω] [LE Ω]
    {wμ wν : Ω → ℝ} {outsideμ outsideν : Ω → Ω → Prop} {x y : Ω}
    (C : LocalOrderedFiberCoupling wμ wν outsideμ outsideν x y)
    (hμ : ∀ z, fiberKernel wμ outsideμ x z = if z = x then (1 : ℝ) else 0)
    (z : Ω) :
    C.weight (x, z) = fiberKernel wν outsideν y z := by
  have hcol : (∑ a, C.weight (a, z)) = C.weight (x, z) := by
    apply Finset.sum_eq_single x
    · intro a _ hax
      have hrow : (∑ b, C.weight (a, b)) = 0 := by
        rw [C.fst_margin, hμ a]
        simp [hax]
      have hle : C.weight (a, z) ≤ ∑ b, C.weight (a, b) :=
        Finset.single_le_sum (fun b _ => C.nonneg (a, b)) (Finset.mem_univ z)
      rw [hrow] at hle
      exact le_antisymm hle (C.nonneg (a, z))
    · simp
  calc
    C.weight (x, z) = ∑ a, C.weight (a, z) := hcol.symm
    _ = fiberKernel wν outsideν y z := C.snd_margin z

/-- Dual column elimination for a singleton target margin. -/
lemma LocalOrderedFiberCoupling.snd_weight_of_singleton
    {Ω : Type*} [Fintype Ω] [LE Ω]
    {wμ wν : Ω → ℝ} {outsideμ outsideν : Ω → Ω → Prop} {x y : Ω}
    (C : LocalOrderedFiberCoupling wμ wν outsideμ outsideν x y)
    (hν : ∀ z, fiberKernel wν outsideν y z = if z = y then (1 : ℝ) else 0)
    (z : Ω) :
    C.weight (z, y) = fiberKernel wμ outsideμ x z := by
  have hrow : (∑ b, C.weight (z, b)) = C.weight (z, y) := by
    apply Finset.sum_eq_single y
    · intro b _ hby
      have hcol : (∑ a, C.weight (a, b)) = 0 := by
        rw [C.snd_margin, hν b]
        simp [hby]
      have hle : C.weight (z, b) ≤ ∑ a, C.weight (a, b) :=
        Finset.single_le_sum (fun a _ => C.nonneg (a, b)) (Finset.mem_univ z)
      rw [hcol] at hle
      exact le_antisymm hle (C.nonneg (z, b))
    · simp
  calc
    C.weight (z, y) = ∑ b, C.weight (z, b) := hrow.symm
    _ = fiberKernel wμ outsideμ x z := C.fst_margin z

/-- Singleton/two-point coupling at arbitrary sampled representatives.  Only
positive-mass target candidates impose an order constraint. -/
def singletonTwoPointSampleCoupling {Ω : Type*} [Fintype Ω] [LE Ω]
    (wμ wν : Ω → ℝ) (outsideμ outsideν : Ω → Ω → Prop)
    (s t x' y' : Ω) (q : ℝ) (hx'y' : x' ≠ y')
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hst : s ≤ t)
    (hlow : 0 < q → s ≤ x') (hupper : q < 1 → s ≤ y')
    (hμ : ∀ z, fiberKernel wμ outsideμ s z = if z = s then (1 : ℝ) else 0)
    (hν : ∀ z, fiberKernel wν outsideν t z =
      if z = x' then q else if z = y' then 1 - q else 0) :
    LocalOrderedFiberCoupling wμ wν outsideμ outsideν s t where
  weight := singletonTwoPointWeight s x' y' q
  nonneg r := by
    unfold singletonTwoPointWeight
    split_ifs <;> first | exact hq0 | exact sub_nonneg.mpr hq1 | exact le_rfl
  sum_weight := by
    rw [Fintype.sum_prod_type]
    simp_rw [sum_singletonTwoPointWeight_row s x' y' q hx'y']
    simp
  fst_margin z := by
    rw [sum_singletonTwoPointWeight_row s x' y' q hx'y', hμ z]
  snd_margin z := by
    classical
    by_cases hzx : z = x'
    · subst z
      rw [hν x']
      simp [singletonTwoPointWeight, hx'y']
    · by_cases hzy : z = y'
      · subst z
        rw [hν y']
        simp [singletonTwoPointWeight, Ne.symm hx'y']
      · rw [hν z]
        simp [singletonTwoPointWeight, hzx, hzy]
  source_ordered := hst
  ordered r hr := by
    unfold singletonTwoPointWeight at hr
    split_ifs at hr with h0 h1
    · subst r
      exact hlow (lt_of_le_of_ne hq0 (Ne.symm hr))
    · subst r
      apply hupper
      apply lt_of_le_of_ne hq1
      intro hq
      apply hr
      rw [hq]
      norm_num
    · simp at hr

/-- Exact singleton/two-point existence criterion, including nonexistence.
No total order or positivity of either two-point mass is assumed. -/
theorem nonempty_singletonTwoPointSampleCoupling_iff
    {Ω : Type*} [Fintype Ω] [LE Ω]
    {wμ wν : Ω → ℝ} {outsideμ outsideν : Ω → Ω → Prop}
    {s t x' y' : Ω} {q : ℝ}
    (hx'y' : x' ≠ y') (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hst : s ≤ t)
    (hμ : ∀ z, fiberKernel wμ outsideμ s z = if z = s then (1 : ℝ) else 0)
    (hν : ∀ z, fiberKernel wν outsideν t z =
      if z = x' then q else if z = y' then 1 - q else 0) :
    Nonempty (LocalOrderedFiberCoupling wμ wν outsideμ outsideν s t) ↔
      ((0 < q → s ≤ x') ∧ (q < 1 → s ≤ y')) := by
  constructor
  · rintro ⟨C⟩
    constructor
    · intro hq
      have hw : C.weight (s, x') = q := by
        rw [C.fst_weight_of_singleton hμ, hν x']
        simp
      exact C.ordered (s, x') (by rw [hw]; exact ne_of_gt hq)
    · intro hq
      have hw : C.weight (s, y') = 1 - q := by
        rw [C.fst_weight_of_singleton hμ, hν y']
        simp [Ne.symm hx'y']
      exact C.ordered (s, y') (by
        rw [hw]
        exact sub_ne_zero.mpr (Ne.symm (ne_of_lt hq)))
  · rintro ⟨hlow, hupper⟩
    exact ⟨singletonTwoPointSampleCoupling wμ wν outsideμ outsideν
      s t x' y' q hx'y' hq0 hq1 hst hlow hupper hμ hν⟩

/-- Two-point/singleton coupling at arbitrary sampled representatives. -/
def twoPointSingletonSampleCoupling {Ω : Type*} [Fintype Ω] [LE Ω]
    (wμ wν : Ω → ℝ) (outsideμ outsideν : Ω → Ω → Prop)
    (s t x y : Ω) (p : ℝ) (hxy : x ≠ y)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hst : s ≤ t)
    (hlow : 0 < p → x ≤ t) (hupper : p < 1 → y ≤ t)
    (hμ : ∀ z, fiberKernel wμ outsideμ s z =
      if z = x then p else if z = y then 1 - p else 0)
    (hν : ∀ z, fiberKernel wν outsideν t z = if z = t then (1 : ℝ) else 0) :
    LocalOrderedFiberCoupling wμ wν outsideμ outsideν s t where
  weight := twoPointSingletonWeight x y t p
  nonneg r := by
    unfold twoPointSingletonWeight
    split_ifs <;> first | exact hp0 | exact sub_nonneg.mpr hp1 | exact le_rfl
  sum_weight := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [sum_twoPointSingletonWeight_column x y t p hxy]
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
        simp [twoPointSingletonWeight, Ne.symm hxy]
      · rw [hμ z]
        simp [twoPointSingletonWeight, hzx, hzy]
  snd_margin z := by
    rw [sum_twoPointSingletonWeight_column x y t p hxy, hν z]
  source_ordered := hst
  ordered r hr := by
    unfold twoPointSingletonWeight at hr
    split_ifs at hr with h0 h1
    · subst r
      exact hlow (lt_of_le_of_ne hp0 (Ne.symm hr))
    · subst r
      apply hupper
      apply lt_of_le_of_ne hp1
      intro hp
      apply hr
      rw [hp]
      norm_num
    · simp at hr

/-- Exact two-point/singleton existence criterion, including nonexistence. -/
theorem nonempty_twoPointSingletonSampleCoupling_iff
    {Ω : Type*} [Fintype Ω] [LE Ω]
    {wμ wν : Ω → ℝ} {outsideμ outsideν : Ω → Ω → Prop}
    {s t x y : Ω} {p : ℝ}
    (hxy : x ≠ y) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hst : s ≤ t)
    (hμ : ∀ z, fiberKernel wμ outsideμ s z =
      if z = x then p else if z = y then 1 - p else 0)
    (hν : ∀ z, fiberKernel wν outsideν t z = if z = t then (1 : ℝ) else 0) :
    Nonempty (LocalOrderedFiberCoupling wμ wν outsideμ outsideν s t) ↔
      ((0 < p → x ≤ t) ∧ (p < 1 → y ≤ t)) := by
  constructor
  · rintro ⟨C⟩
    constructor
    · intro hp
      have hw : C.weight (x, t) = p := by
        rw [C.snd_weight_of_singleton hν, hμ x]
        simp
      exact C.ordered (x, t) (by rw [hw]; exact ne_of_gt hp)
    · intro hp
      have hw : C.weight (y, t) = 1 - p := by
        rw [C.snd_weight_of_singleton hν, hμ y]
        simp [Ne.symm hxy]
      exact C.ordered (y, t) (by
        rw [hw]
        exact sub_ne_zero.mpr (Ne.symm (ne_of_lt hp)))
  · rintro ⟨hlow, hupper⟩
    exact ⟨twoPointSingletonSampleCoupling wμ wν outsideμ outsideν
      s t x y p hxy hp0 hp1 hst hlow hupper hμ hν⟩

namespace SampledTwoPointFibre

variable {n : ℕ} [NeZero n] {s : NonnegativeTorusHeight n} {v : Vertex n}

/-- Endpoint bounds for m3's exact raw lower mass; the candidate, support and
kernel declarations themselves are imported, not redeclared here. -/
lemma lowerMass_nonneg (F : SampledTwoPointFibre s v) (D : AdaptedBoundaryData n) :
    0 ≤ F.lowerMass D := by
  cases F with
  | insertion F => exact adaptedRawLowerRatio_nonneg D F.oldProfile F.newProfile
  | common F => exact optionalLowerMass_nonneg

lemma lowerMass_le_one (F : SampledTwoPointFibre s v) (D : AdaptedBoundaryData n)
    (hsD : AbsoluteAdaptedCondition D s) : F.lowerMass D ≤ 1 := by
  cases F with
  | insertion F =>
      exact adaptedRawLowerRatio_le_one D F.oldProfile F.newProfile (F.support D hsD)
  | common F => exact optionalLowerMass_le_one

end SampledTwoPointFibre

/-- No two-point sample can be below a common-zero sample.  Insertion fibres
have neighbour value one, while common-neighbour fibres have a common value at
least two; the target has neighbour value zero. -/
lemma not_le_of_twoPoint_commonZero_sample {n : ℕ} [NeZero n]
    {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (F : SampledTwoPointFibre s v) (u : Vertex n)
    (huv : (torusGraph n).Adj u v)
    (htnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt t.1 w = 0) :
    ¬ s ≤ t := by
  intro hst
  have htzero : torusHeightAt t.1 u = 0 := htnbr u huv
  have hle := hst (planeRepresentative u)
  change torusHeightAt s.1 u ≤ torusHeightAt t.1 u at hle
  cases F with
  | insertion F =>
      have hsone : torusHeightAt s.1 u = 1 :=
        (F.outside u huv.ne).trans (F.hnbr u huv)
      omega
  | common F =>
      have hsm : torusHeightAt s.1 u = F.m :=
        (F.outside u huv.ne).trans (F.hnbr u huv)
      have hm := F.hm
      omega

/-- An unequal-neighbour sample cannot be below an insertion sample.  At the
two unequal neighbours, the insertion permits only value one; nonnegativity
and the exact `a-1`/`a+1` alternative are incompatible with that bound. -/
lemma not_le_of_unequalNeighbours_insertion_sample {n : ℕ} [NeZero n]
    {s t : NonnegativeTorusHeight n} {v u w : Vertex n}
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hne : torusHeightAt s.1 u ≠ torusHeightAt s.1 w)
    (G : SampledInsertionFibre t v) : ¬ s ≤ t := by
  intro hst
  have hu := hst (planeRepresentative u)
  have hw := hst (planeRepresentative w)
  change torusHeightAt s.1 u ≤ torusHeightAt t.1 u at hu
  change torusHeightAt s.1 w ≤ torusHeightAt t.1 w at hw
  rw [G.outside u huv.ne, G.hnbr u huv] at hu
  rw [G.outside w hwv.ne, G.hnbr w hwv] at hw
  have hsu0 : 0 ≤ torusHeightAt s.1 u := s.2 (planeRepresentative u)
  have hsw0 : 0 ≤ torusHeightAt s.1 w := s.2 (planeRepresentative w)
  rcases neighbour_values_of_ne huv hwv hne with h | h <;> omega

/-- Exact residual/two-point residual case.  A zero-mass candidate imposes no
order premise; a positive-mass candidate does. -/
def ResidualTwoPointCouplingCase {n : ℕ} [NeZero n]
    (D' : AdaptedBoundaryData n) (s : NonnegativeTorusHeight n)
    {t : NonnegativeTorusHeight n} {v : Vertex n}
    (G : SampledTwoPointFibre t v) : Prop :=
  (0 < G.lowerMass D' → s ≤ G.lowerCandidate) ∧ (G.lowerMass D' < 1 → s ≤ G.upperCandidate)

/-- Exact supported residual/two-point coupling criterion. -/
theorem nonempty_adaptedRaw_orderedCoupling_residual_twoPoint_iff
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (F : SampledDeterministicGeometry s v) (G : SampledTwoPointFibre t v)
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t)
    (hst : s ≤ t) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t) ↔
    ResidualTwoPointCouplingCase D' s G := by
  exact nonempty_singletonTwoPointSampleCoupling_iff
    G.lowerCandidate_ne_upperCandidate (G.lowerMass_nonneg D') (G.lowerMass_le_one D' htD) hst
    (F.kernel D hsD) (G.kernel D' htD)

/-- Common-zero singleton against an insertion fibre.  The upper insertion
candidate is always above the singleton.  The old zero candidate is not, so a
coupling exists exactly when the literal component-count ratio gives that old
candidate zero mass. -/
theorem nonempty_adaptedRaw_orderedCoupling_commonZero_insertion_iff
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (D D' : AdaptedBoundaryData n) (u : Vertex n)
    (huv : (torusGraph n).Adj u v)
    (hsnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt s.1 w = 0)
    (G : SampledInsertionFibre t v)
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t)
    (hst : s ≤ t) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t) ↔
    adaptedRawLowerRatio D' G.oldProfile G.newProfile = 0 := by
  let F : SampledDeterministicGeometry s v := .commonZero u huv hsnbr
  let H : SampledTwoPointFibre t v := .insertion G
  have hsone : torusHeightAt s.1 v = 1 := by
    rcases localValue_eq_sub_one_or_add_one hsnbr huv (fun _ _ => rfl) with h | h
    · have hnonneg : 0 ≤ torusHeightAt s.1 v := s.2 (planeRepresentative v)
      omega
    · omega
  have hsupper : s ≤ G.newProfile := by
    intro x
    change s.1.1.1 x ≤ G.newProfile.1.1.1 x
    rw [← torusHeightAt_vertexMod s.1 x, ← torusHeightAt_vertexMod G.newProfile.1 x]
    by_cases hx : vertexMod n x = v
    · rw [hx, hsone, G.new_v]
      norm_num
    · calc
        torusHeightAt s.1 (vertexMod n x) ≤ torusHeightAt t.1 (vertexMod n x) :=
          hst (planeRepresentative (vertexMod n x))
        _ = torusHeightAt G.oldProfile.1 (vertexMod n x) := G.outside _ hx
        _ = torusHeightAt G.newProfile.1 (vertexMod n x) := (G.hins.eq_of_ne _ hx).symm
  have hnotlower : ¬ s ≤ G.oldProfile := by
    intro h
    have hv := h (planeRepresentative v)
    change torusHeightAt s.1 v ≤ torusHeightAt G.oldProfile.1 v at hv
    rw [hsone, G.hins.old_zero] at hv
    omega
  constructor
  · intro h
    have hc := (nonempty_adaptedRaw_orderedCoupling_residual_twoPoint_iff
      D D' F H hsD htD hst).mp h
    change (0 < adaptedRawLowerRatio D' G.oldProfile G.newProfile → s ≤ G.oldProfile) ∧
      (adaptedRawLowerRatio D' G.oldProfile G.newProfile < 1 → s ≤ G.newProfile) at hc
    by_contra hq
    exact hnotlower (hc.1 (lt_of_le_of_ne
      (adaptedRawLowerRatio_nonneg D' G.oldProfile G.newProfile) (Ne.symm hq)))
  · intro hq
    apply (nonempty_adaptedRaw_orderedCoupling_residual_twoPoint_iff
      D D' F H hsD htD hst).mpr
    change (0 < adaptedRawLowerRatio D' G.oldProfile G.newProfile → s ≤ G.oldProfile) ∧
      (adaptedRawLowerRatio D' G.oldProfile G.newProfile < 1 → s ≤ G.newProfile)
    constructor
    · intro hp
      rw [hq] at hp
      exact (lt_irrefl 0 hp).elim
    · exact fun _ => hsupper

/-- Exact two-point/residual residual case. -/
def TwoPointResidualCouplingCase {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) {s : NonnegativeTorusHeight n} {v : Vertex n}
    (F : SampledTwoPointFibre s v) (t : NonnegativeTorusHeight n) : Prop :=
  (0 < F.lowerMass D → F.lowerCandidate ≤ t) ∧ (F.lowerMass D < 1 → F.upperCandidate ≤ t)

/-- Exact supported two-point/residual coupling criterion. -/
theorem nonempty_adaptedRaw_orderedCoupling_twoPoint_residual_iff
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (F : SampledTwoPointFibre s v) (G : SampledDeterministicGeometry t v)
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t)
    (hst : s ≤ t) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t) ↔
    TwoPointResidualCouplingCase D F t := by
  exact nonempty_twoPointSingletonSampleCoupling_iff
    F.lowerCandidate_ne_upperCandidate (F.lowerMass_nonneg D) (F.lowerMass_le_one D hsD) hst
    (F.kernel D hsD) (G.kernel D' htD)

/-- Two residual singleton fibres admit an ordered coupling exactly when the
actual samples are ordered. -/
theorem nonempty_adaptedRaw_orderedCoupling_residual_residual_iff
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (F : SampledDeterministicGeometry s v) (G : SampledDeterministicGeometry t v)
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t) ↔ s ≤ t := by
  constructor
  · rintro ⟨C⟩
    exact C.source_ordered
  · intro hst
    exact ⟨deterministicFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t hst
      (F.kernel D hsD) (G.kernel D' htD)⟩

/-- A zero-normalization source fibre has no ordered coupling at all: the
first margin forces the total joint mass to be zero. -/
theorem not_nonempty_localOrderedFiberCoupling_of_left_fiberNorm_eq_zero
    {Ω : Type*} [Fintype Ω] [LE Ω]
    {wμ wν : Ω → ℝ} {outsideμ outsideν : Ω → Ω → Prop} {s t : Ω}
    (hnorm : fiberNorm wμ outsideμ s = 0) :
    ¬ Nonempty (LocalOrderedFiberCoupling wμ wν outsideμ outsideν s t) := by
  rintro ⟨C⟩
  have hzero : (∑ q, C.weight q) = 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro a _
    rw [C.fst_margin]
    simp [fiberKernel, hnorm]
  have hone := C.sum_weight
  rw [hzero] at hone
  norm_num at hone

/-- The analogous obstruction for a zero-normalization target fibre. -/
theorem not_nonempty_localOrderedFiberCoupling_of_right_fiberNorm_eq_zero
    {Ω : Type*} [Fintype Ω] [LE Ω]
    {wμ wν : Ω → ℝ} {outsideμ outsideν : Ω → Ω → Prop} {s t : Ω}
    (hnorm : fiberNorm wν outsideν t = 0) :
    ¬ Nonempty (LocalOrderedFiberCoupling wμ wν outsideμ outsideν s t) := by
  rintro ⟨C⟩
  have hzero : (∑ q, C.weight q) = 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b _
    rw [C.snd_margin]
    simp [fiberKernel, hnorm]
  have hone := C.sum_weight
  rw [hzero] at hone
  norm_num at hone

/-- Supported adapted samples have strictly positive fibre normalization:
their own raw weight is one strictly positive summand. -/
lemma adaptedRaw_fiberNorm_pos_of_supported {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) {s : NonnegativeTorusHeight n} {v : Vertex n}
    (hsD : AbsoluteAdaptedCondition D s) :
    0 < fiberNorm (adaptedRawWeight D) (AdaptedSameOutside v) s := by
  apply Finset.sum_pos'
  · intro z _
    unfold fiberWeight
    split_ifs
    · exact adaptedRawWeight_nonneg D z
    · exact le_rfl
  · refine ⟨s, Finset.mem_univ s, ?_⟩
    simp [fiberWeight, AdaptedSameOutside.refl,
      (adaptedRawWeight_pos_iff D s).mpr hsD]

/-- The supported sample therefore cannot belong to the degenerate zero-fibre
case. -/
lemma adaptedRaw_fiberNorm_ne_zero_of_supported {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) {s : NonnegativeTorusHeight n} {v : Vertex n}
    (hsD : AbsoluteAdaptedCondition D s) :
    fiberNorm (adaptedRawWeight D) (AdaptedSameOutside v) s ≠ 0 :=
  ne_of_gt (adaptedRaw_fiberNorm_pos_of_supported D hsD)

end
end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.LocalOrderedFiberCoupling.fst_weight_of_singleton
#print axioms SquareIce.TorusLimit.LocalOrderedFiberCoupling.snd_weight_of_singleton
#print axioms SquareIce.TorusLimit.singletonTwoPointSampleCoupling
#print axioms SquareIce.TorusLimit.nonempty_singletonTwoPointSampleCoupling_iff
#print axioms SquareIce.TorusLimit.twoPointSingletonSampleCoupling
#print axioms SquareIce.TorusLimit.nonempty_twoPointSingletonSampleCoupling_iff
#print axioms SquareIce.TorusLimit.SampledTwoPointFibre.kernel
#print axioms SquareIce.TorusLimit.SampledDeterministicGeometry.mem_iff
#print axioms SquareIce.TorusLimit.no_sampledTwoPointFibre_of_singleton
#print axioms SquareIce.TorusLimit.SampledDeterministicGeometry.kernel
#print axioms SquareIce.TorusLimit.not_le_of_twoPoint_commonZero_sample
#print axioms SquareIce.TorusLimit.not_le_of_unequalNeighbours_insertion_sample
#print axioms SquareIce.TorusLimit.nonempty_adaptedRaw_orderedCoupling_residual_twoPoint_iff
#print axioms SquareIce.TorusLimit.nonempty_adaptedRaw_orderedCoupling_commonZero_insertion_iff
#print axioms SquareIce.TorusLimit.nonempty_adaptedRaw_orderedCoupling_twoPoint_residual_iff
#print axioms SquareIce.TorusLimit.nonempty_adaptedRaw_orderedCoupling_residual_residual_iff
#print axioms SquareIce.TorusLimit.not_nonempty_localOrderedFiberCoupling_of_left_fiberNorm_eq_zero
#print axioms SquareIce.TorusLimit.not_nonempty_localOrderedFiberCoupling_of_right_fiberNorm_eq_zero
#print axioms SquareIce.TorusLimit.adaptedRaw_fiberNorm_pos_of_supported
#print axioms SquareIce.TorusLimit.adaptedRaw_fiberNorm_ne_zero_of_supported
