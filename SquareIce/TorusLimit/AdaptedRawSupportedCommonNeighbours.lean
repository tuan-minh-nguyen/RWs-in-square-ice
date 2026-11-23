import SquareIce.TorusLimit.AdaptedProfileLocalCaseCompletion
import SquareIce.TorusLimit.AbsoluteProfileCouplingInduction

/-!
# Supported ordered pairs in the common-neighbour branch

The earlier exact criterion is based at the two lower candidates.  A raw
all-pairs theorem must instead start at the actual supported source and target
points.  This module rebases couplings on an exterior-equivalence class and
proves the exact criterion for every choice of actual supported points.

There is one additional point-mass case.  If only the lower source and only
the upper target are admissible, their deterministic coupling exists even
when the two lower candidates are not ordered.  Outside that case, `m ≤ r`
and the previously established tail/gap alternative are necessary.  No global
coupling or convergence is asserted.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance adaptedRawSupportedCommonNeighboursPropDecidable (p : Prop) :
    Decidable p := Classical.propDecidable p

set_option maxHeartbeats 1600000

/-- Heat-bath kernels are invariant under a change of base point in one
exterior-equivalence class. -/
lemma fiberKernel_congr_of_related {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} {outside : Ω → Ω → Prop}
    (hsymm : ∀ {x y}, outside x y → outside y x)
    (htrans : ∀ {x y z}, outside x y → outside y z → outside x z)
    {x y : Ω} (hxy : outside x y) (z : Ω) :
    fiberKernel w outside x z = fiberKernel w outside y z := by
  have hnorm : fiberNorm w outside x = fiberNorm w outside y :=
    fiberNorm_congr (w := w) (outside := outside) hsymm htrans hxy
  have hweight : fiberWeight w outside x z = fiberWeight w outside y z := by
    unfold fiberWeight
    by_cases hxz : outside x z
    · have hyz : outside y z := htrans (hsymm hxy) hxz
      simp [hxz, hyz]
    · have hyz : ¬ outside y z := fun hyz => hxz (htrans hxy hyz)
      simp [hxz, hyz]
  unfold fiberKernel
  rw [hweight, hnorm]

private lemma adaptedSameOutside_symm {n : ℕ} [NeZero n] {v : Vertex n}
    {ξ ζ : NonnegativeTorusHeight n} (h : AdaptedSameOutside v ξ ζ) :
    AdaptedSameOutside v ζ ξ := fun w hw => (h w hw).symm

private lemma adaptedSameOutside_trans {n : ℕ} [NeZero n] {v : Vertex n}
    {ξ η ζ : NonnegativeTorusHeight n}
    (hξη : AdaptedSameOutside v ξ η) (hηζ : AdaptedSameOutside v η ζ) :
    AdaptedSameOutside v ξ ζ := fun w hw => (hξη w hw).trans (hηζ w hw)

/-- Rebase a local coupling at any two points of the same two exterior
classes.  The new source order is supplied separately. -/
def LocalOrderedFiberCoupling.rebaseSupported {Ω : Type*} [Fintype Ω] [LE Ω]
    {wμ wν : Ω → ℝ} {outsideμ outsideν : Ω → Ω → Prop} {x y a b : Ω}
    (hsymmμ : ∀ {s t}, outsideμ s t → outsideμ t s)
    (htransμ : ∀ {s t u}, outsideμ s t → outsideμ t u → outsideμ s u)
    (hsymmν : ∀ {s t}, outsideν s t → outsideν t s)
    (htransν : ∀ {s t u}, outsideν s t → outsideν t u → outsideν s u)
    (C : LocalOrderedFiberCoupling wμ wν outsideμ outsideν x y)
    (hxa : outsideμ x a) (hyb : outsideν y b) (hab : a ≤ b) :
    LocalOrderedFiberCoupling wμ wν outsideμ outsideν a b where
  weight := C.weight
  nonneg := C.nonneg
  sum_weight := C.sum_weight
  fst_margin z := (C.fst_margin z).trans
    (fiberKernel_congr_of_related (w := wμ) (outside := outsideμ)
      hsymmμ htransμ hxa z)
  snd_margin z := (C.snd_margin z).trans
    (fiberKernel_congr_of_related (w := wν) (outside := outsideν)
      hsymmν htransν hyb z)
  source_ordered := hab
  ordered := C.ordered

/-- Exact support descriptions of the two endpoint masses. -/
lemma optionalLowerMass_eq_zero_iff {lower upper : Prop} :
    optionalLowerMass lower upper = 0 ↔ ¬ lower := by
  unfold optionalLowerMass
  by_cases hl : lower <;> by_cases hu : upper <;> simp [hl, hu] <;> norm_num

lemma optionalLowerMass_eq_one_iff {lower upper : Prop} :
    optionalLowerMass lower upper = 1 ↔ lower ∧ ¬ upper := by
  unfold optionalLowerMass
  by_cases hl : lower <;> by_cases hu : upper <;> simp [hl, hu] <;> norm_num

/-- If the upper source point has positive mass and is above both target
candidates, no ordered coupling exists. -/
theorem not_nonempty_twoPointCoupling_of_upper_above_targets
    {Ω : Type*} [Fintype Ω] [LE Ω]
    {wμ wν : Ω → ℝ} {outsideμ outsideν : Ω → Ω → Prop}
    {x y b x' y' : Ω} {p q : ℝ}
    (hxy : x ≠ y) (hp : 0 < 1 - p)
    (hyx' : ¬ y ≤ x') (hyy' : ¬ y ≤ y')
    (hμ : ∀ z, fiberKernel wμ outsideμ x z =
      if z = x then p else if z = y then 1 - p else 0)
    (hν : ∀ z, fiberKernel wν outsideν b z =
      if z = x' then q else if z = y' then 1 - q else 0) :
    ¬ Nonempty (LocalOrderedFiberCoupling wμ wν outsideμ outsideν x b) := by
  rintro ⟨C⟩
  have hrow : (∑ t, C.weight (y, t)) = 1 - p := by
    rw [C.fst_margin, hμ y]
    simp [hxy, Ne.symm hxy]
  have hzero : (∑ t, C.weight (y, t)) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    by_cases htx : t = x'
    · subst t
      by_contra hne
      exact hyx' (C.ordered (y, x') hne)
    · by_cases hty : t = y'
      · subst t
        by_contra hne
        exact hyy' (C.ordered (y, y') hne)
      · have hcol : (∑ s, C.weight (s, t)) = 0 := by
          rw [C.snd_margin, hν t]
          simp [htx, hty]
        have hle : C.weight (y, t) ≤ ∑ s, C.weight (s, t) :=
          Finset.single_le_sum (fun s _ => C.nonneg (s, t)) (Finset.mem_univ y)
        rw [hcol] at hle
        exact le_antisymm hle (C.nonneg (y, t))
  rw [hzero] at hrow
  linarith

/-- If the lower target point has positive mass and lies below both source
candidates, no ordered coupling exists. -/
theorem not_nonempty_twoPointCoupling_of_lower_below_sources
    {Ω : Type*} [Fintype Ω] [LE Ω]
    {wμ wν : Ω → ℝ} {outsideμ outsideν : Ω → Ω → Prop}
    {a x y b x' y' : Ω} {p q : ℝ}
    (hx'y' : x' ≠ y') (hq : 0 < q)
    (hxx' : ¬ x ≤ x') (hyx' : ¬ y ≤ x')
    (hμ : ∀ z, fiberKernel wμ outsideμ a z =
      if z = x then p else if z = y then 1 - p else 0)
    (hν : ∀ z, fiberKernel wν outsideν b z =
      if z = x' then q else if z = y' then 1 - q else 0) :
    ¬ Nonempty (LocalOrderedFiberCoupling wμ wν outsideμ outsideν a b) := by
  rintro ⟨C⟩
  have hcol : (∑ s, C.weight (s, x')) = q := by
    rw [C.snd_margin, hν x']
    simp [hx'y']
  have hzero : (∑ s, C.weight (s, x')) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    by_cases hsx : s = x
    · subst s
      by_contra hne
      exact hxx' (C.ordered (x, x') hne)
    · by_cases hsy : s = y
      · subst s
        by_contra hne
        exact hyx' (C.ordered (y, x') hne)
      · have hrow : (∑ t, C.weight (s, t)) = 0 := by
          rw [C.fst_margin, hμ s]
          simp [hsx, hsy]
        have hle : C.weight (s, x') ≤ ∑ t, C.weight (s, t) :=
          Finset.single_le_sum (fun t _ => C.nonneg (s, t)) (Finset.mem_univ x')
        rw [hrow] at hle
        exact le_antisymm hle (C.nonneg (s, x'))
  rw [hzero] at hcol
  linarith

private lemma supportedCommon_relation_left {n : ℕ} [NeZero n]
    {ξ η s : NonnegativeTorusHeight n} {v : Vertex n}
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hs : s = ξ ∨ s = η) : AdaptedSameOutside v ξ s := by
  rcases hs with hs | hs
  · subst s
    exact AdaptedSameOutside.refl v ξ
  · subst s
    exact fun w hw => (hη w hw).symm

private lemma supportedCommon_relation_right {n : ℕ} [NeZero n]
    {ρ τ t : NonnegativeTorusHeight n} {v : Vertex n}
    (hτ : ∀ w : Vertex n, w ≠ v → torusHeightAt τ.1 w = torusHeightAt ρ.1 w)
    (ht : t = ρ ∨ t = τ) : AdaptedSameOutside v ρ t := by
  rcases ht with ht | ht
  · subst t
    exact AdaptedSameOutside.refl v ρ
  · subst t
    exact fun w hw => (hτ w hw).symm

private lemma supportedCommon_support_left {n : ℕ} [NeZero n]
    {ξ η s : NonnegativeTorusHeight n} (D : AdaptedBoundaryData n)
    (hs : s = ξ ∨ s = η) (hsD : AbsoluteAdaptedCondition D s) :
    AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η := by
  rcases hs with rfl | rfl
  · exact Or.inl hsD
  · exact Or.inr hsD

private lemma supportedCommon_support_right {n : ℕ} [NeZero n]
    {ρ τ t : NonnegativeTorusHeight n} (D' : AdaptedBoundaryData n)
    (ht : t = ρ ∨ t = τ) (htD : AbsoluteAdaptedCondition D' t) :
    AbsoluteAdaptedCondition D' ρ ∨ AbsoluteAdaptedCondition D' τ := by
  rcases ht with rfl | rfl
  · exact Or.inl htD
  · exact Or.inr htD

/-- If actual supported bases are ordered and `m ≤ r`, then the lower
candidates are ordered too, regardless of which candidates are the bases. -/
private lemma lower_le_lower_of_supportedCommon_of_height_le
    {n : ℕ} [NeZero n]
    {ξ η ρ τ s t : NonnegativeTorusHeight n} {v : Vertex n} {m r : ℤ}
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hρv : torusHeightAt ρ.1 v = r - 1)
    (hτ : ∀ w : Vertex n, w ≠ v → torusHeightAt τ.1 w = torusHeightAt ρ.1 w)
    (hs : s = ξ ∨ s = η) (ht : t = ρ ∨ t = τ) (hst : s ≤ t)
    (hmr : m ≤ r) : ξ ≤ ρ := by
  intro x
  change ξ.1.1.1 x ≤ ρ.1.1.1 x
  rw [← torusHeightAt_vertexMod ξ.1 x, ← torusHeightAt_vertexMod ρ.1 x]
  by_cases hx : vertexMod n x = v
  · rw [hx, hξv, hρv]
    omega
  · have h := hst (planeRepresentative (vertexMod n x))
    change torusHeightAt s.1 (vertexMod n x) ≤
      torusHeightAt t.1 (vertexMod n x) at h
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · rwa [hs, ht] at h
    · rw [hs, ht, hτ _ hx] at h
      exact h
    · rw [hs, ht, hη _ hx] at h
      exact h
    · rw [hs, ht, hη _ hx, hτ _ hx] at h
      exact h

/-- Every ordered supported initial pair other than lower-source/upper-target
forces `m ≤ r`. -/
private lemma height_le_of_supportedCommon_of_not_lower_upper
    {n : ℕ} [NeZero n]
    {ξ η ρ τ s t : NonnegativeTorusHeight n} {v : Vertex n} {m r : ℤ}
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hρv : torusHeightAt ρ.1 v = r - 1)
    (hτv : torusHeightAt τ.1 v = r + 1)
    (hs : s = ξ ∨ s = η) (ht : t = ρ ∨ t = τ) (hst : s ≤ t)
    (hnot : ¬ (s = ξ ∧ t = τ)) : m ≤ r := by
  have h := hst (planeRepresentative v)
  change torusHeightAt s.1 v ≤ torusHeightAt t.1 v at h
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · rw [hs, ht, hξv, hρv] at h
    omega
  · exact (hnot ⟨hs, ht⟩).elim
  · rw [hs, ht, hηv, hρv] at h
    omega
  · rw [hs, ht, hηv, hτv] at h
    omega

/-- Exact positive supported-pair case, with changing component counts kept
inside the raw weights. -/
abbrev SupportedCommonNeighbourCouplingCase
    {n : ℕ} [NeZero n] (D D' : AdaptedBoundaryData n)
    (ξ η ρ τ : NonnegativeTorusHeight n) (m r : ℤ) : Prop :=
  (m ≤ r ∧
    (optionalLowerMass (AbsoluteAdaptedCondition D' ρ)
        (AbsoluteAdaptedCondition D' τ) ≤
      optionalLowerMass (AbsoluteAdaptedCondition D ξ)
        (AbsoluteAdaptedCondition D η) ∨ m + 2 ≤ r)) ∨
  (optionalLowerMass (AbsoluteAdaptedCondition D ξ)
        (AbsoluteAdaptedCondition D η) = 1 ∧
    optionalLowerMass (AbsoluteAdaptedCondition D' ρ)
        (AbsoluteAdaptedCondition D' τ) = 0)

/-- Construct an ordered raw coupling from the actual supported source and
target points, not from forbidden lower candidates. -/
def adaptedRaw_orderedCoupling_supportedCommonNeighbours_of_case
    {n : ℕ} [NeZero n]
    {ξ η ρ τ s t : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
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
    (hs : s = ξ ∨ s = η) (ht : t = ρ ∨ t = τ)
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t)
    (hst : s ≤ t)
    (hcase : SupportedCommonNeighbourCouplingCase D D' ξ η ρ τ m r) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t := by
  let p : ℝ := optionalLowerMass (AbsoluteAdaptedCondition D ξ)
    (AbsoluteAdaptedCondition D η)
  let q : ℝ := optionalLowerMass (AbsoluteAdaptedCondition D' ρ)
    (AbsoluteAdaptedCondition D' τ)
  have hμ := supportedCommon_support_left D hs hsD
  have hν := supportedCommon_support_right D' ht htD
  by_cases hdet : p = 1 ∧ q = 0
  · have hp' : p = 1 := hdet.1
    have hq' : q = 0 := hdet.2
    have hpSupport := optionalLowerMass_eq_one_iff.mp hp'
    have hqSupport := optionalLowerMass_eq_zero_iff.mp hq'
    have hse : s = ξ := by
      rcases hs with h | h
      · exact h
      · exact (hpSupport.2 (h ▸ hsD)).elim
    have hte : t = τ := by
      rcases ht with h | h
      · exact (hqSupport (h ▸ htD)).elim
      · exact h
    subst s
    subst t
    have hkμ : ∀ z, fiberKernel (adaptedRawWeight D) (AdaptedSameOutside v) ξ z =
        if z = ξ then (1 : ℝ) else 0 := by
      intro z
      rw [adaptedRaw_fiberKernel_commonNeighbours_ge_two D hm hξnbr huv
        hξv hηv hη hμ]
      change (if z = ξ then p else if z = η then 1 - p else 0) = _
      simp [hp']
    have hρτ : AdaptedSameOutside v ρ τ := fun w hw => (hτ w hw).symm
    have hρτne : ρ ≠ τ := by
      intro h
      have hv := congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 v) h
      rw [hρv, hτv] at hv
      omega
    have hkν : ∀ z, fiberKernel (adaptedRawWeight D') (AdaptedSameOutside v) τ z =
        if z = τ then (1 : ℝ) else 0 := by
      intro z
      have hcongr := fiberKernel_congr_of_related
        (w := adaptedRawWeight D') (outside := AdaptedSameOutside v)
        adaptedSameOutside_symm adaptedSameOutside_trans hρτ z
      rw [← hcongr]
      rw [adaptedRaw_fiberKernel_commonNeighbours_ge_two D' hr hρnbr huv
        hρv hτv hτ hν]
      change (if z = ρ then q else if z = τ then 1 - q else 0) = _
      by_cases hzρ : z = ρ
      · subst z
        simp [hq', hρτne]
      · by_cases hzτ : z = τ
        · subst z
          simp [hq', hzρ]
        · simp [hzρ, hzτ]
    exact deterministicFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ τ hst hkμ hkν
  · have hmain := hcase.resolve_right hdet
    have hmr : m ≤ r := hmain.1
    have hξρ : ξ ≤ ρ := lower_le_lower_of_supportedCommon_of_height_le
      hξv hη hρv hτ hs ht hst hmr
    let C := adaptedRaw_orderedCoupling_commonNeighbours_of_tail_le_or_gap
      D D' hm hr huv hξnbr hξv hηv hη hρnbr hρv hτv hτ hξρ hμ hν hmain.2
    exact C.rebaseSupported adaptedSameOutside_symm adaptedSameOutside_trans
      adaptedSameOutside_symm adaptedSameOutside_trans
      (supportedCommon_relation_left hη hs) (supportedCommon_relation_right hτ ht) hst

/-- Necessity of the supported-pair case. -/
theorem not_nonempty_supportedCommonNeighbours_of_not_case
    {n : ℕ} [NeZero n]
    {ξ η ρ τ s t : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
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
    (hs : s = ξ ∨ s = η) (ht : t = ρ ∨ t = τ)
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t)
    (hst : s ≤ t)
    (hcase : ¬ SupportedCommonNeighbourCouplingCase D D' ξ η ρ τ m r) :
    ¬ Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t) := by
  let p : ℝ := optionalLowerMass (AbsoluteAdaptedCondition D ξ)
    (AbsoluteAdaptedCondition D η)
  let q : ℝ := optionalLowerMass (AbsoluteAdaptedCondition D' ρ)
    (AbsoluteAdaptedCondition D' τ)
  have hμ := supportedCommon_support_left D hs hsD
  have hν := supportedCommon_support_right D' ht htD
  by_cases hmr : m ≤ r
  · have htail : ¬ (q ≤ p ∨ m + 2 ≤ r) := fun htail =>
      hcase (Or.inl ⟨hmr, htail⟩)
    have hξρ : ξ ≤ ρ := lower_le_lower_of_supportedCommon_of_height_le
      hξv hη hρv hτ hs ht hst hmr
    have hno : ¬ Nonempty (LocalOrderedFiberCoupling
        (adaptedRawWeight D) (adaptedRawWeight D')
        (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ) := by
      rw [nonempty_adaptedRaw_orderedCoupling_commonNeighbours_iff D D' hm hr huv
        hξnbr hξv hηv hη hρnbr hρv hτv hτ hξρ hμ hν]
      exact htail
    rintro ⟨C⟩
    apply hno
    exact ⟨C.rebaseSupported adaptedSameOutside_symm adaptedSameOutside_trans
      adaptedSameOutside_symm adaptedSameOutside_trans
      (adaptedSameOutside_symm (supportedCommon_relation_left hη hs))
      (adaptedSameOutside_symm (supportedCommon_relation_right hτ ht)) hξρ⟩
  · have hdet : ¬ (p = 1 ∧ q = 0) := fun hdet => hcase (Or.inr hdet)
    have hse : s = ξ := by
      rcases hs with h | h
      · exact h
      · exfalso
        have hv := hst (planeRepresentative v)
        change torusHeightAt s.1 v ≤ torusHeightAt t.1 v at hv
        rw [h, hηv] at hv
        rcases ht with ht | ht
        · rw [ht, hρv] at hv
          omega
        · rw [ht, hτv] at hv
          omega
    have hte : t = τ := by
      rcases ht with h | h
      · exfalso
        have hv := hst (planeRepresentative v)
        change torusHeightAt s.1 v ≤ torusHeightAt t.1 v at hv
        rw [h, hρv] at hv
        rcases hs with hs | hs
        · rw [hs, hξv] at hv
          omega
        · rw [hs, hηv] at hv
          omega
      · exact h
    subst s
    subst t
    have hkμ : ∀ z, fiberKernel (adaptedRawWeight D) (AdaptedSameOutside v) ξ z =
        if z = ξ then p else if z = η then 1 - p else 0 := by
      intro z
      exact adaptedRaw_fiberKernel_commonNeighbours_ge_two D hm hξnbr huv
        hξv hηv hη hμ z
    have hρτ : AdaptedSameOutside v ρ τ := fun w hw => (hτ w hw).symm
    have hkν : ∀ z, fiberKernel (adaptedRawWeight D') (AdaptedSameOutside v) τ z =
        if z = ρ then q else if z = τ then 1 - q else 0 := by
      intro z
      have hcongr := fiberKernel_congr_of_related
        (w := adaptedRawWeight D') (outside := AdaptedSameOutside v)
        adaptedSameOutside_symm adaptedSameOutside_trans hρτ z
      rw [← hcongr]
      exact adaptedRaw_fiberKernel_commonNeighbours_ge_two D' hr hρnbr huv
        hρv hτv hτ hν z
    have hxy : ξ ≠ η := by
      intro h
      have hv := congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 v) h
      rw [hξv, hηv] at hv
      omega
    have hρτne : ρ ≠ τ := by
      intro h
      have hv := congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 v) h
      rw [hρv, hτv] at hv
      omega
    by_cases hpUpper : 0 < 1 - p
    · have hyρ : ¬ η ≤ ρ := by
        intro h
        have hv := h (planeRepresentative v)
        change torusHeightAt η.1 v ≤ torusHeightAt ρ.1 v at hv
        rw [hηv, hρv] at hv
        omega
      have hyτ : ¬ η ≤ τ := by
        intro h
        have hv := h (planeRepresentative v)
        change torusHeightAt η.1 v ≤ torusHeightAt τ.1 v at hv
        rw [hηv, hτv] at hv
        omega
      exact not_nonempty_twoPointCoupling_of_upper_above_targets hxy hpUpper
        hyρ hyτ hkμ hkν
    · have hp1 : p ≤ 1 := optionalLowerMass_le_one
      have hp : p = 1 := by linarith
      have hq0 : 0 ≤ q := optionalLowerMass_nonneg
      have hq : 0 < q := by
        by_contra hqpos
        have hqz : q = 0 := le_antisymm (le_of_not_gt hqpos) hq0
        exact hdet ⟨hp, hqz⟩
      have hξρ : ¬ ξ ≤ ρ := by
        intro h
        have hv := h (planeRepresentative v)
        change torusHeightAt ξ.1 v ≤ torusHeightAt ρ.1 v at hv
        rw [hξv, hρv] at hv
        omega
      have hηρ : ¬ η ≤ ρ := by
        intro h
        have hv := h (planeRepresentative v)
        change torusHeightAt η.1 v ≤ torusHeightAt ρ.1 v at hv
        rw [hηv, hρv] at hv
        omega
      exact not_nonempty_twoPointCoupling_of_lower_below_sources hρτne hq
        hξρ hηρ hkμ hkν

/-- Exact ordered-coupling dichotomy at arbitrary supported common-neighbour
source and target points. -/
theorem nonempty_supportedCommonNeighbours_iff
    {n : ℕ} [NeZero n]
    {ξ η ρ τ s t : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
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
    (hs : s = ξ ∨ s = η) (ht : t = ρ ∨ t = τ)
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t)
    (hst : s ≤ t) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t) ↔
    SupportedCommonNeighbourCouplingCase D D' ξ η ρ τ m r := by
  constructor
  · intro h
    by_contra hc
    exact not_nonempty_supportedCommonNeighbours_of_not_case D D' hm hr huv
      hξnbr hξv hηv hη hρnbr hρv hτv hτ hs ht hsD htD hst hc h
  · intro hc
    exact ⟨adaptedRaw_orderedCoupling_supportedCommonNeighbours_of_case D D'
      hm hr huv hξnbr hξv hηv hη hρnbr hρv hτv hτ hs ht hsD htD hst hc⟩

end
end SquareIce.TorusLimit
