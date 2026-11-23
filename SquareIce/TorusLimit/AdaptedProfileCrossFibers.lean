import SquareIce.TorusLimit.AdaptedAbsoluteBoundary
import SquareIce.TorusLimit.AbsoluteProfileLocalFibers

/-!
# Cross-boundary one-site fibres for adapted absolute profiles

The two adapted laws are put on the common finite ambient type of all
nonnegative torus profiles. A profile outside an adapted sector has raw
weight zero; on the sector the weight is literally `2^k`. This file proves
exact optional-two-point kernels and ordered local couplings. No stationary
or global CBC conclusion is asserted.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance adaptedProfileCrossFibersPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1600000

/-- The absolute-profile exterior relation on the common ambient type. -/
def AdaptedSameOutside {n : ℕ} [NeZero n] (v : Vertex n) :
    NonnegativeTorusHeight n → NonnegativeTorusHeight n → Prop :=
  fun ξ ζ => ∀ w : Vertex n, w ≠ v →
    torusHeightAt ξ.1 w = torusHeightAt ζ.1 w

lemma AdaptedSameOutside.refl {n : ℕ} [NeZero n] (v : Vertex n)
    (ξ : NonnegativeTorusHeight n) : AdaptedSameOutside v ξ ξ :=
  fun _ _ => rfl

/-- The exact `2^k` raw weight on the common ambient profile space. -/
def adaptedRawWeight {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    (ξ : NonnegativeTorusHeight n) : ℝ :=
  if AbsoluteAdaptedCondition D ξ then
    2 ^ Fintype.card (FreeComponent ξ D.Bpos) else 0

lemma adaptedRawWeight_nonneg {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    (ξ : NonnegativeTorusHeight n) : 0 ≤ adaptedRawWeight D ξ := by
  unfold adaptedRawWeight
  split_ifs
  · positivity
  · exact le_rfl

lemma adaptedRawWeight_pos_iff {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    (ξ : NonnegativeTorusHeight n) :
    0 < adaptedRawWeight D ξ ↔ AbsoluteAdaptedCondition D ξ := by
  unfold adaptedRawWeight
  by_cases hξ : AbsoluteAdaptedCondition D ξ <;> simp [hξ]

lemma adaptedRawWeight_eq_zero_iff {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (ξ : NonnegativeTorusHeight n) :
    adaptedRawWeight D ξ = 0 ↔ ¬ AbsoluteAdaptedCondition D ξ := by
  constructor
  · intro hz hξ
    have hp := (adaptedRawWeight_pos_iff D ξ).mpr hξ
    rw [hz] at hp
    exact lt_irrefl 0 hp
  · intro hξ
    simp [adaptedRawWeight, hξ]

/-- The common ambient weight restricts to the subtype weight without
rescaling. -/
lemma adaptedRawWeight_toSubtype {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (ξ : AdaptedProfile n D) :
    adaptedRawWeight D ξ.1 = adaptedProfileWeight ξ := by
  simp [adaptedRawWeight, adaptedProfileWeight, ξ.2]

/-- A normalized kernel supported in a prescribed two-element fibre. -/
lemma fiberKernel_twoPoint_ratio {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (outside : Ω → Ω → Prop) (x y z : Ω)
    (hxy : x ≠ y) (hclass : ∀ t, outside x t ↔ t = x ∨ t = y)
    (hnorm : w x + w y ≠ 0) :
    fiberKernel w outside x z =
      if z = x ∨ z = y then w z / (w x + w y) else 0 := by
  have hsum : fiberNorm w outside x = w x + w y := by
    unfold fiberNorm fiberWeight
    rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter (fun t => outside x t)) = ({x, y} : Finset Ω) := by
      ext t
      simpa using hclass t
    rw [hf, Finset.sum_pair hxy]
  by_cases hz : z = x ∨ z = y
  · have hout : outside x z := (hclass z).mpr hz
    simp [fiberKernel, fiberWeight, hout, hsum, hz]
  · have hout : ¬ outside x z := fun h => hz ((hclass z).mp h)
    simp [fiberKernel, fiberWeight, hout, hz]

/-- Lower mass in an optional two-point law: `1`, `1/2`, or `0` according
as only the lower point, both points, or only the upper point is allowed. -/
def optionalLowerMass (lower upper : Prop) : ℝ :=
  if lower then if upper then 1 / 2 else 1 else 0

lemma optionalLowerMass_nonneg {lower upper : Prop} :
    0 ≤ optionalLowerMass lower upper := by
  unfold optionalLowerMass
  by_cases hl : lower <;> by_cases hu : upper <;> simp [hl, hu]

lemma optionalLowerMass_le_one {lower upper : Prop} :
    optionalLowerMass lower upper ≤ 1 := by
  unfold optionalLowerMass
  by_cases hl : lower <;> by_cases hu : upper <;> simp [hl, hu] <;> norm_num

lemma optionalLowerMass_target_le_source {lower upper lower' upper' : Prop}
    (hsource : lower ∨ upper) (htarget : lower' ∨ upper')
    (hupper : upper → upper') (hlower : lower' → lower) :
    optionalLowerMass lower' upper' ≤ optionalLowerMass lower upper := by
  unfold optionalLowerMass
  by_cases hl : lower <;> by_cases hu : upper <;>
    by_cases hl' : lower' <;> by_cases hu' : upper' <;>
    simp_all <;> norm_num

lemma optionalLowerMass_add_swap {lower upper : Prop}
    (hne : lower ∨ upper) :
    optionalLowerMass lower upper + optionalLowerMass upper lower = 1 := by
  unfold optionalLowerMass
  by_cases hl : lower <;> by_cases hu : upper <;> simp_all <;> norm_num

lemma sum_twoPoint_nested {Ω : Type*} [Fintype Ω]
    (a b : Ω) (hab : a ≠ b) (c d : ℝ) :
    (∑ t, if t = a then c else if t = b then d else 0) = c + d := by
  classical
  have heq : (fun t => if t = a then c else if t = b then d else 0) =
      (fun t => (if t = a then c else 0) + (if t = b then d else 0)) := by
    funext t
    by_cases hta : t = a
    · subst t
      simp [hab]
    · by_cases htb : t = b <;> simp [hta, htb, Ne.symm hab]
  rw [heq, Finset.sum_add_distrib]
  simp

/-- The ordered north-west coupling of two two-point laws. Its source lower
mass is `p`, its target lower mass is `q`, and later `q ≤ p`. The three
possibly nonzero events are lower/lower, lower/upper and upper/upper. -/
def twoPointNorthWestWeight {Ω : Type*} (x y x' y' : Ω) (p q : ℝ)
    (r : Ω × Ω) : ℝ :=
  if r = (x, x') then q else
  if r = (x, y') then p - q else
  if r = (y, y') then 1 - p else 0

lemma sum_twoPointNorthWestWeight {Ω : Type*} [Fintype Ω]
    (x y x' y' : Ω) (p q : ℝ) (hxy : x ≠ y) (hx'y' : x' ≠ y') :
    ∑ r, twoPointNorthWestWeight x y x' y' p q r = q + (p - q) + (1 - p) := by
  classical
  unfold twoPointNorthWestWeight
  have hf : (Finset.univ.filter (fun r : Ω × Ω =>
      r = (x, x') ∨ r = (x, y') ∨ r = (y, y'))) =
      ({(x, x'), (x, y'), (y, y')} : Finset (Ω × Ω)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
  -- Split the three-point support into a filter of the nested `if`s.
  have heq : (∑ r, (if r = (x, x') then q else
      if r = (x, y') then p - q else if r = (y, y') then 1 - p else 0)) =
      ∑ r, (if r = (x, x') ∨ r = (x, y') ∨ r = (y, y') then
        (if r = (x, x') then q else
          if r = (x, y') then p - q else if r = (y, y') then 1 - p else 0)
        else 0) := by
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r = (x, x') ∨ r = (x, y') ∨ r = (y, y')
    · simp [hr]
    · push_neg at hr
      simp [hr]
  rw [heq, ← Finset.sum_filter, hf]
  have h00 : (x, x') ≠ (x, y') := by
    intro h
    exact hx'y' (congrArg Prod.snd h)
  have h01 : (x, x') ≠ (y, y') := by
    intro h
    exact hxy (congrArg Prod.fst h)
  have h10 : (x, y') ≠ (y, y') := by
    intro h
    exact hxy (congrArg Prod.fst h)
  rw [Finset.sum_insert (by simp [h00, h01]),
    Finset.sum_insert (by simp [h10]), Finset.sum_singleton]
  simp [hxy, Ne.symm hxy, hx'y', Ne.symm hx'y']

/-- Exact finite coupling for arbitrary two-point normalized kernels. The
hypothesis `q ≤ p` is the lower-tail comparison that removes the reversed
upper/lower off-diagonal. -/
def twoPointNorthWestCoupling {Ω : Type*} [Fintype Ω] [LE Ω]
    (wμ wν : Ω → ℝ) (outsideμ outsideν : Ω → Ω → Prop)
    (x y x' y' : Ω) (p q : ℝ)
    (hxy : x ≠ y) (hx'y' : x' ≠ y')
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hqp : q ≤ p)
    (hxx' : x ≤ x') (hxy' : x ≤ y') (hyy' : y ≤ y')
    (hμ : ∀ z, fiberKernel wμ outsideμ x z =
      if z = x then p else if z = y then 1 - p else 0)
    (hν : ∀ z, fiberKernel wν outsideν x' z =
      if z = x' then q else if z = y' then 1 - q else 0) :
    LocalOrderedFiberCoupling wμ wν outsideμ outsideν x x' where
  weight := twoPointNorthWestWeight x y x' y' p q
  nonneg r := by
    unfold twoPointNorthWestWeight
    split_ifs <;> first | exact hq0 | exact sub_nonneg.mpr hqp |
      exact sub_nonneg.mpr hp1 | exact le_rfl
  sum_weight := by
    rw [sum_twoPointNorthWestWeight x y x' y' p q hxy hx'y']
    ring
  fst_margin z := by
    classical
    by_cases hzx : z = x
    · subst z
      rw [hμ x]
      simp [twoPointNorthWestWeight, hxy, hx'y']
      rw [sum_twoPoint_nested x' y' hx'y']
      ring
    · by_cases hzy : z = y
      · subst z
        rw [hμ y]
        simp [twoPointNorthWestWeight, hxy, Ne.symm hxy, hx'y']
      · rw [hμ z]
        simp [twoPointNorthWestWeight, hzx, hzy]
  snd_margin z := by
    classical
    by_cases hzx : z = x'
    · subst z
      rw [hν x']
      simp [twoPointNorthWestWeight, hxy, hx'y']
    · by_cases hzy : z = y'
      · subst z
        rw [hν y']
        simp [twoPointNorthWestWeight, hxy, hx'y', Ne.symm hx'y']
        rw [sum_twoPoint_nested x y hxy]
        ring
      · rw [hν z]
        simp [twoPointNorthWestWeight, hzx, hzy]
  source_ordered := hxx'
  ordered r hr := by
    unfold twoPointNorthWestWeight at hr
    split_ifs at hr with h00 h01 h11
    · subst r
      exact hxx'
    · subst r
      exact hxy'
    · subst r
      exact hyy'
    · simp at hr


/-- In the `m ≥ 2` common-neighbour branch, both admissible candidates have
exactly the same literal `2^k` adapted raw weight. -/
lemma adaptedRawWeight_eq_of_commonNeighbours_ge_two
    {n : ℕ} [NeZero n] {ξ η : NonnegativeTorusHeight n}
    {v u : Vertex n} {m : ℤ} (D : AdaptedBoundaryData n)
    (hm : 2 ≤ m)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (huv : (torusGraph n).Adj u v)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hcondξ : AbsoluteAdaptedCondition D ξ)
    (hcondη : AbsoluteAdaptedCondition D η) :
    adaptedRawWeight D ξ = adaptedRawWeight D η := by
  have hvar : PositiveProfileVariation ξ η v := by
    refine { old_pos := ?_, new_pos := ?_, eq_of_ne := hη } <;> omega
  have hBξ : ∀ w ∈ D.Bpos, 0 < torusHeightAt ξ.1 w := by
    intro w hw
    exact D.value_pos hw (hcondξ w (Or.inl hw))
  have hBη : ∀ w ∈ D.Bpos, 0 < torusHeightAt η.1 w := by
    intro w hw
    exact D.value_pos hw (hcondη w (Or.inl hw))
  have heq := positiveBoundaryWeight_eq_of_pos_iff D.Bpos hvar.pos_iff hBξ hBη
  simpa [adaptedRawWeight, adaptedProfileWeight, positiveBoundaryWeight,
    hcondξ, hcondη] using heq

/-- Exact adapted raw heat-bath kernel on the common-neighbour `m ≥ 2`
fibre. Interval restrictions can delete either candidate; normalization is
taken after that deletion and gives respectively lower mass `1`, `1/2`,
or `0`. -/
theorem adaptedRaw_fiberKernel_commonNeighbours_ge_two
    {n : ℕ} [NeZero n] {ξ η : NonnegativeTorusHeight n}
    {v u : Vertex n} {m : ℤ} (D : AdaptedBoundaryData n)
    (hm : 2 ≤ m)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (huv : (torusGraph n).Adj u v)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hsource : AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η)
    (ζ : NonnegativeTorusHeight n) :
    fiberKernel (adaptedRawWeight D) (AdaptedSameOutside v) ξ ζ =
      if ζ = ξ then optionalLowerMass (AbsoluteAdaptedCondition D ξ)
          (AbsoluteAdaptedCondition D η)
      else if ζ = η then 1 - optionalLowerMass (AbsoluteAdaptedCondition D ξ)
          (AbsoluteAdaptedCondition D η)
      else 0 := by
  have hne : ξ ≠ η := by
    intro h
    have hv := congrArg (fun t : NonnegativeTorusHeight n => torusHeightAt t.1 v) h
    rw [hξv, hηv] at hv
    omega
  have hclass : ∀ ζ : NonnegativeTorusHeight n,
      AdaptedSameOutside v ξ ζ ↔ ζ = ξ ∨ ζ = η := by
    intro ζ
    have hc := agree_off_iff_eq_lower_or_upper_of_commonNeighbours_ge_two
      hnbr huv hξv hηv hη ζ
    constructor
    · intro h
      apply hc.mp
      intro w hw
      exact (h w hw).symm
    · intro h w hw
      exact (hc.mpr h w hw).symm
  have hsumpos : 0 < adaptedRawWeight D ξ + adaptedRawWeight D η := by
    rcases hsource with hξ | hη
    · have hp := (adaptedRawWeight_pos_iff D ξ).mpr hξ
      have hnonneg := adaptedRawWeight_nonneg D η
      linarith
    · have hp := (adaptedRawWeight_pos_iff D η).mpr hη
      have hnonneg := adaptedRawWeight_nonneg D ξ
      linarith
  rw [fiberKernel_twoPoint_ratio (adaptedRawWeight D) (AdaptedSameOutside v)
    ξ η ζ hne hclass (ne_of_gt hsumpos)]
  by_cases hζξ : ζ = ξ
  · subst ζ
    simp only [Or.inl, if_pos, ↓reduceIte]
    by_cases hcondξ : AbsoluteAdaptedCondition D ξ <;>
      by_cases hcondη : AbsoluteAdaptedCondition D η
    · have heq := adaptedRawWeight_eq_of_commonNeighbours_ge_two D hm hnbr huv
        hξv hηv hη hcondξ hcondη
      have hp := (adaptedRawWeight_pos_iff D ξ).mpr hcondξ
      simp only [adaptedRawWeight, if_pos hcondξ, if_pos hcondη] at heq ⊢
      simp only [optionalLowerMass, if_pos hcondξ, if_pos hcondη]
      rw [heq]
      field_simp
      ring
    · have hp := (adaptedRawWeight_pos_iff D ξ).mpr hcondξ
      simp [adaptedRawWeight, optionalLowerMass, hcondξ, hcondη, ne_of_gt hp]
    · have hp := (adaptedRawWeight_pos_iff D η).mpr hcondη
      simp [adaptedRawWeight, optionalLowerMass, hcondξ, hcondη, ne_of_gt hp]
    · exact (hsource.elim hcondξ hcondη).elim
  · by_cases hζη : ζ = η
    · subst ζ
      simp only [Or.inr, if_pos, if_neg hζξ, ↓reduceIte]
      by_cases hcondξ : AbsoluteAdaptedCondition D ξ <;>
        by_cases hcondη : AbsoluteAdaptedCondition D η
      · have heq := adaptedRawWeight_eq_of_commonNeighbours_ge_two D hm hnbr huv
          hξv hηv hη hcondξ hcondη
        have hp := (adaptedRawWeight_pos_iff D η).mpr hcondη
        simp only [adaptedRawWeight, if_pos hcondξ, if_pos hcondη] at heq ⊢
        simp only [optionalLowerMass, if_pos hcondξ, if_pos hcondη]
        rw [← heq]
        field_simp
        ring
      · have hp := (adaptedRawWeight_pos_iff D ξ).mpr hcondξ
        simp [adaptedRawWeight, optionalLowerMass, hcondξ, hcondη, ne_of_gt hp]
      · have hp := (adaptedRawWeight_pos_iff D η).mpr hcondη
        simp [adaptedRawWeight, optionalLowerMass, hcondξ, hcondη, ne_of_gt hp]
      · exact (hsource.elim hcondξ hcondη).elim
    · simp [hζξ, hζη]


/-- A cross-boundary ordered heat-bath coupling in the literal common
neighbour `m, r ≥ 2` branches. The two ambient raw weights have different
supports and different free-component exponents. `hupper` and `hlower` are
precisely the two optional-support implications which imply the lower-tail
inequality; neither is a global coupling or stationarity assumption. -/
def adaptedRaw_orderedCoupling_commonNeighbours_ge_two
    {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
    (D D' : AdaptedBoundaryData n)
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
    (hupper : AbsoluteAdaptedCondition D η → AbsoluteAdaptedCondition D' τ)
    (hlower : AbsoluteAdaptedCondition D' ρ → AbsoluteAdaptedCondition D ξ) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ := by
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
  have hρτ : ρ ≤ τ := by
    intro x
    change ρ.1.1.1 x ≤ τ.1.1.1 x
    rw [← torusHeightAt_vertexMod ρ.1 x, ← torusHeightAt_vertexMod τ.1 x]
    by_cases hx : vertexMod n x = v
    · rw [hx, hρv, hτv]
      omega
    · rw [hτ _ hx]
  have hητ : η ≤ τ := by
    have hmr : m ≤ r := by
      have hv : torusHeightAt ξ.1 v ≤ torusHeightAt ρ.1 v :=
        hsource (planeRepresentative v)
      omega
    intro x
    change η.1.1.1 x ≤ τ.1.1.1 x
    rw [← torusHeightAt_vertexMod η.1 x, ← torusHeightAt_vertexMod τ.1 x]
    by_cases hx : vertexMod n x = v
    · rw [hx, hηv, hτv]
      omega
    · rw [hη _ hx, hτ _ hx]
      exact hsource (planeRepresentative (vertexMod n x))
  have hξτ : ξ ≤ τ := hsource.trans hρτ
  have hp := optionalLowerMass_nonneg
    (lower := AbsoluteAdaptedCondition D ξ) (upper := AbsoluteAdaptedCondition D η)
  have hp1 := optionalLowerMass_le_one
    (lower := AbsoluteAdaptedCondition D ξ) (upper := AbsoluteAdaptedCondition D η)
  have hq := optionalLowerMass_nonneg
    (lower := AbsoluteAdaptedCondition D' ρ) (upper := AbsoluteAdaptedCondition D' τ)
  have hqp := optionalLowerMass_target_le_source hμ hν hupper hlower
  exact twoPointNorthWestCoupling (adaptedRawWeight D) (adaptedRawWeight D')
    (AdaptedSameOutside v) (AdaptedSameOutside v) ξ η ρ τ
    (optionalLowerMass (AbsoluteAdaptedCondition D ξ)
      (AbsoluteAdaptedCondition D η))
    (optionalLowerMass (AbsoluteAdaptedCondition D' ρ)
      (AbsoluteAdaptedCondition D' τ))
    hxy hρτne hp hp1 hq hqp hsource hξτ hητ
    (adaptedRaw_fiberKernel_commonNeighbours_ge_two D hm hξnbr huv hξv hηv hη hμ)
    (adaptedRaw_fiberKernel_commonNeighbours_ge_two D' hr hρnbr huv hρv hτv hτ hν)


/-- Summing the common ambient raw law is exactly summing the already
verified adapted subtype law; every forbidden profile contributes zero. -/
theorem sum_adaptedRawWeight {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    (F : NonnegativeTorusHeight n → ℝ) :
    (∑ ξ : NonnegativeTorusHeight n, adaptedRawWeight D ξ * F ξ) =
      ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * F ξ.1 := by
  classical
  let P : NonnegativeTorusHeight n → Prop := fun ξ => AbsoluteAdaptedCondition D ξ
  letI : Fintype (Subtype P) := adaptedProfileFintype n D
  have hsub := Finset.sum_subtype (p := P) (F := adaptedProfileFintype n D) (Finset.univ.filter P)
    (fun ξ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, P])
    (fun ξ => adaptedRawWeight D ξ * F ξ)
  have hrestrict : (∑ ξ : AdaptedProfile n D, adaptedRawWeight D ξ.1 * F ξ.1) =
      ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * F ξ.1 := by
    apply Finset.sum_congr rfl
    intro ξ _
    rw [adaptedRawWeight_toSubtype]
  rw [← hrestrict]
  change (∑ ξ : NonnegativeTorusHeight n, adaptedRawWeight D ξ * F ξ) =
    ∑ ξ : Subtype P, adaptedRawWeight D ξ.1 * F ξ.1
  rw [← hsub, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ξ _
  by_cases hξ : P ξ
  · simp [P, hξ]
  · have hz := (adaptedRawWeight_eq_zero_iff D ξ).mpr hξ
    simp [P, hξ, hz]



/-- The nonnegative lower endpoint of an adapted interval. On `Bpos` this is
its original lower endpoint; on the symmetric piece it is zero. The latter
is meaningful whenever the interval is nonempty, as it is on any admissible
fibre. -/
def nonnegativeBoundaryLower {n : ℕ} (D : AdaptedBoundaryData n)
    (v : Vertex n) : EInt :=
  if v ∈ D.Bpos then D.lower v else 0

/-- DCHLRR's order between two `|h|`-adapted boundary conditions. The upper
endpoints and the nonnegative lower endpoints are ordered separately; raw
symmetric lower endpoints would run in the opposite direction. -/
structure AdaptedBoundaryNonnegativeOrder {n : ℕ}
    (D D' : AdaptedBoundaryData n) : Prop where
  same_boundary : D.boundary = D'.boundary
  Bpos_nested : D.Bpos ⊆ D'.Bpos
  lower_le : ∀ v ∈ D.boundary,
    nonnegativeBoundaryLower D v ≤ nonnegativeBoundaryLower D' v
  upper_le : ∀ v ∈ D.boundary, D.upper v ≤ D'.upper v

lemma lower_nonpos_of_Bsym_nonempty {n : ℕ}
    (D : AdaptedBoundaryData n) {v : Vertex n} (hv : v ∈ D.Bsym)
    (hne : ∃ z : ℤ, z ∈ D.κ v) : D.lower v ≤ 0 := by
  rcases hne with ⟨z, hz⟩
  rcases le_total 0 z with hz0 | hz0
  · have hneg := (D.neg_mem_κ hv hz).1
    calc
      D.lower v ≤ ((-z : ℤ) : EInt) := hneg
      _ ≤ 0 := by
        change ((-z : ℤ) : EInt) ≤ ((0 : ℤ) : EInt)
        exact WithBotTop.coe_le_coe.mpr (neg_nonpos.mpr hz0)
  · calc
      D.lower v ≤ (z : EInt) := hz.1
      _ ≤ 0 := by
        change (z : EInt) ≤ ((0 : ℤ) : EInt)
        exact WithBotTop.coe_le_coe.mpr hz0

/-- Membership of a nonnegative integer is detected by the nonnegative
endpoints. Nonemptiness is used only on `Bsym`, to obtain the raw lower bound
`lower ≤ 0`; it is supplied by a valid member of the local fibre below. -/
lemma nonneg_mem_κ_iff_endpoints {n : ℕ}
    (D : AdaptedBoundaryData n) {v : Vertex n} (hv : v ∈ D.boundary)
    (hne : ∃ z : ℤ, z ∈ D.κ v) {z : ℤ} (hz0 : 0 ≤ z) :
    z ∈ D.κ v ↔ nonnegativeBoundaryLower D v ≤ (z : EInt) ∧
      (z : EInt) ≤ D.upper v := by
  by_cases hp : v ∈ D.Bpos
  · simp [nonnegativeBoundaryLower, hp, AdaptedBoundaryData.κ_eq,
      boundaryInterval]
  · have hs : v ∈ D.Bsym := hv.elim (fun h => (hp h).elim) (fun h => h)
    have hlo := lower_nonpos_of_Bsym_nonempty D hs hne
    constructor
    · intro hz
      constructor
      · simp [nonnegativeBoundaryLower, hp]
        change ((0 : ℤ) : EInt) ≤ (z : EInt)
        exact WithBotTop.coe_le_coe.mpr hz0
      · exact hz.2
    · intro hz
      constructor
      · calc
          D.lower v ≤ 0 := hlo
          _ ≤ (z : EInt) := by
            change ((0 : ℤ) : EInt) ≤ (z : EInt)
            exact WithBotTop.coe_le_coe.mpr hz0
      · exact hz.2

/-- Literal ordered-boundary specialization for equal common-neighbour height
`m ≥ 2`. Both optional-support implications needed by the general coupling
are discharged from the nonnegative endpoint order and nonemptiness of the
two fibres. The nested `Bpos` and common constrained set are literal fields
of `AdaptedBoundaryNonnegativeOrder`; no cross-`D` stationary claim is made. -/
def adaptedRaw_orderedCoupling_of_nonnegativeOrder_commonNeighbours_ge_two
    {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} {v u : Vertex n} {m : ℤ}
    (D D' : AdaptedBoundaryData n)
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    (hm : 2 ≤ m) (huv : (torusGraph n).Adj u v)
    (hξnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hρnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ρ.1 w = m)
    (hρv : torusHeightAt ρ.1 v = m - 1)
    (hτv : torusHeightAt τ.1 v = m + 1)
    (hτ : ∀ w : Vertex n, w ≠ v → torusHeightAt τ.1 w = torusHeightAt ρ.1 w)
    (hsource : ξ ≤ ρ)
    (hμ : AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η)
    (hν : AbsoluteAdaptedCondition D' ρ ∨ AbsoluteAdaptedCondition D' τ) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ := by
  have hupper : AbsoluteAdaptedCondition D η → AbsoluteAdaptedCondition D' τ := by
    intro hηD
    rcases hν with hρD' | hτD'
    · intro w hw
      by_cases hwv : w = v
      · subst w
        rw [hτv]
        have hvD : v ∈ D.boundary := by
          rw [horder.same_boundary]
          exact hw
        have hηval : (m + 1 : ℤ) ∈ D.κ v := by
          have h := hηD v hvD
          rwa [hηv] at h
        have hρval : (m - 1 : ℤ) ∈ D'.κ v := by
          have h := hρD' v hw
          rwa [hρv] at h
        constructor
        · calc
            D'.lower v ≤ ((m - 1 : ℤ) : EInt) := hρval.1
            _ ≤ ((m + 1 : ℤ) : EInt) :=
              WithBotTop.coe_le_coe.mpr (by omega)
        · exact hηval.2.trans (horder.upper_le v hvD)
      · rw [hτ w hwv]
        exact hρD' w hw
    · exact hτD'
  have hlower : AbsoluteAdaptedCondition D' ρ → AbsoluteAdaptedCondition D ξ := by
    intro hρD'
    rcases hμ with hξD | hηD
    · exact hξD
    · intro w hw
      by_cases hwv : w = v
      · subst w
        rw [hξv]
        have hvD' : v ∈ D'.boundary := by
          rw [← horder.same_boundary]
          exact hw
        have hηval : (m + 1 : ℤ) ∈ D.κ v := by
          have h := hηD v hw
          rwa [hηv] at h
        have hρval : (m - 1 : ℤ) ∈ D'.κ v := by
          have h := hρD' v hvD'
          rwa [hρv] at h
        apply (nonneg_mem_κ_iff_endpoints D hw ⟨m + 1, hηval⟩ (by omega)).mpr
        constructor
        · calc
            nonnegativeBoundaryLower D v ≤ nonnegativeBoundaryLower D' v :=
              horder.lower_le v hw
            _ ≤ ((m - 1 : ℤ) : EInt) :=
              ((nonneg_mem_κ_iff_endpoints D' hvD' ⟨m - 1, hρval⟩
                (by omega)).mp hρval).1
        · exact (WithBotTop.coe_le_coe.mpr (show m - 1 ≤ m + 1 by omega)).trans
            hηval.2
      · rw [← hη w hwv]
        exact hηD w hw
  exact adaptedRaw_orderedCoupling_commonNeighbours_ge_two D D' hm hm huv
    hξnbr hξv hηv hη hρnbr hρv hτv hτ hsource hμ hν hupper hlower

/-- The exact deterministic adapted kernel in the unequal-neighbour branch.
Only the source admissibility is needed; normalization does not involve any
component-count comparison. -/
theorem adaptedRaw_fiberKernel_of_neighbour_ne
    {n : ℕ} [NeZero n] {ξ : NonnegativeTorusHeight n} {v u w : Vertex n}
    (D : AdaptedBoundaryData n)
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hne : torusHeightAt ξ.1 u ≠ torusHeightAt ξ.1 w)
    (hξ : AbsoluteAdaptedCondition D ξ) (ζ : NonnegativeTorusHeight n) :
    fiberKernel (adaptedRawWeight D) (AdaptedSameOutside v) ξ ζ =
      if ζ = ξ then (1 : ℝ) else 0 := by
  have hclass : ∀ ζ : NonnegativeTorusHeight n,
      AdaptedSameOutside v ξ ζ ↔ ζ = ξ := by
    intro ζ
    have hc := agree_off_iff_eq_of_neighbour_ne huv hwv hne ζ
    constructor
    · intro h
      apply hc.mp
      intro z hz
      exact (h z hz).symm
    · intro h z hz
      exact (hc.mpr h z hz).symm
  have hw := ne_of_gt ((adaptedRawWeight_pos_iff D ξ).mpr hξ)
  have hk := fiberKernel_eq_singleton (adaptedRawWeight D) (AdaptedSameOutside v)
    ξ hw hclass ζ
  rw [hk]

/-- Cross-boundary ordered coupling of two deterministic unequal-neighbour
updates. The actual adapted sources need not have the same boundary data. -/
def adaptedRaw_orderedCoupling_of_neighbour_ne
    {n : ℕ} [NeZero n] {ξ ρ : NonnegativeTorusHeight n} {v u w : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hξne : torusHeightAt ξ.1 u ≠ torusHeightAt ξ.1 w)
    (hρne : torusHeightAt ρ.1 u ≠ torusHeightAt ρ.1 w)
    (hξ : AbsoluteAdaptedCondition D ξ) (hρ : AbsoluteAdaptedCondition D' ρ)
    (hsource : ξ ≤ ρ) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ := by
  exact deterministicFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
    (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ hsource
    (adaptedRaw_fiberKernel_of_neighbour_ne D huv hwv hξne hξ)
    (adaptedRaw_fiberKernel_of_neighbour_ne D' huv hwv hρne hρ)


/-- Conditional increasing-observable comparison induced by an ordered local
fibre coupling. Both sides are the literal normalized heat-bath sums. -/
theorem LocalOrderedFiberCoupling.fiberKernel_sum_le
    {Ω : Type*} [Fintype Ω] [LE Ω]
    {wμ wν : Ω → ℝ} {outsideμ outsideν : Ω → Ω → Prop} {x y : Ω}
    (C : LocalOrderedFiberCoupling wμ wν outsideμ outsideν x y)
    {F : Ω → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b) :
    (∑ z, fiberKernel wμ outsideμ x z * F z) ≤
      ∑ z, fiberKernel wν outsideν y z * F z := by
  calc
    (∑ z, fiberKernel wμ outsideμ x z * F z) =
        ∑ q, C.weight q * F q.1 := by
      rw [sum_joint_fst]
      apply Finset.sum_congr rfl
      intro z _
      rw [C.fst_margin]
    _ ≤ ∑ q, C.weight q * F q.2 := C.increasing_sum_le hF
    _ = ∑ z, fiberKernel wν outsideν y z * F z := by
      rw [sum_joint_snd]
      apply Finset.sum_congr rfl
      intro z _
      rw [C.snd_margin]

end
end SquareIce.TorusLimit
