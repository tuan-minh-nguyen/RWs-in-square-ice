import SquareIce.TorusLimit.AbsoluteProfileSquareIceInterface
import SquareIce.TorusLimit.AbsoluteProfileOuterLawThroughSumWeight

/-!
# Remaining local fibers of the nonnegative absolute-profile model

This file treats the two deterministic local geometries left out by the
zero/two insertion calculation: a common neighbour height `m ≥ 2`, and two
neighbours on opposite sides of a height `a`. In the first case the one-site
fiber has two elements, both positive, and the literal `2^k` weights are equal
because the positive support (including every component count) is unchanged.
In the second case the fiber is a singleton. We prove the exact raw heat-bath
kernels and explicit ordered couplings for those local fibers. No global CBC
or comparison between different exterior laws is asserted.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume
open PositiveFiniteLaw

noncomputable section

local instance absoluteProfileLocalFibersPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1600000

/-- Equality of nonnegative torus profiles from equality at one torus vertex
and agreement away from it. -/
lemma nonnegativeProfile_ext_of_eq_at {n : ℕ} [NeZero n]
    {ξ η : NonnegativeTorusHeight n} (v : Vertex n)
    (hv : torusHeightAt ξ.1 v = torusHeightAt η.1 v)
    (hoff : ∀ u : Vertex n, u ≠ v → torusHeightAt ξ.1 u = torusHeightAt η.1 u) :
    ξ = η := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext x
  by_cases hx : vertexMod n x = v
  · rw [← torusHeightAt_vertexMod ξ.1 x, ← torusHeightAt_vertexMod η.1 x, hx, hv]
  · rw [← torusHeightAt_vertexMod ξ.1 x, ← torusHeightAt_vertexMod η.1 x]
    exact hoff (vertexMod n x) hx

/-- The two values separated by two from a common neighbour height. -/
lemma eq_sub_one_or_add_one_of_abs_sub_eq_one {x m : ℤ}
    (h : |m - x| = 1) : x = m - 1 ∨ x = m + 1 := by
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with h' | h' <;> omega

/-- The unique intermediate value forced by neighbours at `a-1` and `a+1`. -/
lemma eq_middle_of_abs_sub_eq_one {x a : ℤ}
    (hlo : |(a - 1) - x| = 1) (hhi : |(a + 1) - x| = 1) : x = a := by
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hlo with h' | h' <;>
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hhi with h'' | h'' <;> omega

/-- In the common-neighbour fibre the only two possible local values are
`m-1` and `m+1`. -/
lemma localValue_eq_sub_one_or_add_one {n : ℕ} [NeZero n]
    {ξ ζ : NonnegativeTorusHeight n} {v u : Vertex n} {m : ℤ}
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (huv : (torusGraph n).Adj u v)
    (hζ : ∀ w : Vertex n, w ≠ v → torusHeightAt ζ.1 w = torusHeightAt ξ.1 w) :
    torusHeightAt ζ.1 v = m - 1 ∨ torusHeightAt ζ.1 v = m + 1 := by
  apply eq_sub_one_or_add_one_of_abs_sub_eq_one
  have hstep := abs_torusHeightAt_adj ζ.1 huv
  rw [hζ u huv.ne, hnbr u huv] at hstep
  exact hstep

/-- Explicitly quantified forbidden values in a common-neighbour fibre:
nothing other than `m-1` or `m+1` can occur. -/
lemma localValue_forbidden_of_commonNeighbours {n : ℕ} [NeZero n]
    {ξ ζ : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (huv : (torusGraph n).Adj u v)
    (hζ : ∀ w : Vertex n, w ≠ v → torusHeightAt ζ.1 w = torusHeightAt ξ.1 w)
    (hrlo : r ≠ m - 1) (hrhi : r ≠ m + 1) :
    torusHeightAt ζ.1 v ≠ r := by
  intro hvr
  rcases localValue_eq_sub_one_or_add_one hnbr huv hζ with h | h
  · exact hrlo (hvr.symm.trans h)
  · exact hrhi (hvr.symm.trans h)

/-- In particular, for a nonpositive common neighbour height the mathematically
formal lower value `m-1` is forbidden by nonnegativity. -/
lemma nonnegativeProfileValue_ne_sub_one_of_nonpos {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {v : Vertex n} {m : ℤ}
    (hm : m ≤ 0) : torusHeightAt ξ.1 v ≠ m - 1 := by
  have hnonneg : 0 ≤ torusHeightAt ξ.1 v := ξ.2 (planeRepresentative v)
  omega

/-- The complete common-neighbour fibre for `m ≥ 2`. -/
theorem eq_lower_or_upper_of_commonNeighbours_ge_two {n : ℕ} [NeZero n]
    {ξ η ζ : NonnegativeTorusHeight n} {v u : Vertex n} {m : ℤ}
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (huv : (torusGraph n).Adj u v)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hζ : ∀ w : Vertex n, w ≠ v → torusHeightAt ζ.1 w = torusHeightAt ξ.1 w) :
    ζ = ξ ∨ ζ = η := by
  rcases localValue_eq_sub_one_or_add_one hnbr huv hζ with h | h
  · exact Or.inl (nonnegativeProfile_ext_of_eq_at v (h.trans hξv.symm) hζ)
  · exact Or.inr (nonnegativeProfile_ext_of_eq_at v (h.trans hηv.symm)
      (fun w hw => (hζ w hw).trans (hη w hw).symm))

/-- Membership form of the common-neighbour two-element fiber. -/
theorem agree_off_iff_eq_lower_or_upper_of_commonNeighbours_ge_two
    {n : ℕ} [NeZero n] {ξ η : NonnegativeTorusHeight n} {v u : Vertex n} {m : ℤ}
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (huv : (torusGraph n).Adj u v)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (ζ : NonnegativeTorusHeight n) :
    (∀ w : Vertex n, w ≠ v → torusHeightAt ζ.1 w = torusHeightAt ξ.1 w) ↔
      (ζ = ξ ∨ ζ = η) := by
  constructor
  · exact eq_lower_or_upper_of_commonNeighbours_ge_two hnbr huv hξv hηv hη
  · rintro (rfl | rfl)
    · exact fun _ _ => rfl
    · exact hη

/-- The deterministic unequal-neighbour fibre. -/
theorem eq_of_agree_off_of_unequalNeighbours {n : ℕ} [NeZero n]
    {ξ ζ : NonnegativeTorusHeight n} {v u w : Vertex n} {a : ℤ}
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hξu : torusHeightAt ξ.1 u = a - 1)
    (hξw : torusHeightAt ξ.1 w = a + 1)
    (hξv : torusHeightAt ξ.1 v = a)
    (hζ : ∀ z : Vertex n, z ≠ v → torusHeightAt ζ.1 z = torusHeightAt ξ.1 z) :
    ζ = ξ := by
  apply nonnegativeProfile_ext_of_eq_at v _ hζ
  have hlo := abs_torusHeightAt_adj ζ.1 huv
  have hhi := abs_torusHeightAt_adj ζ.1 hwv
  rw [hζ u huv.ne, hξu] at hlo
  rw [hζ w hwv.ne, hξw] at hhi
  exact (eq_middle_of_abs_sub_eq_one hlo hhi).trans hξv.symm

/-- Membership form of the unequal-neighbour singleton fiber. -/
theorem agree_off_iff_eq_of_unequalNeighbours {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {v u w : Vertex n} {a : ℤ}
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hξu : torusHeightAt ξ.1 u = a - 1)
    (hξw : torusHeightAt ξ.1 w = a + 1)
    (hξv : torusHeightAt ξ.1 v = a)
    (ζ : NonnegativeTorusHeight n) :
    (∀ z : Vertex n, z ≠ v → torusHeightAt ζ.1 z = torusHeightAt ξ.1 z) ↔
      ζ = ξ := by
  constructor
  · exact eq_of_agree_off_of_unequalNeighbours huv hwv hξu hξw hξv
  · rintro rfl
    exact fun _ _ => rfl

/-- Two unequal neighbours of `v` must be on opposite sides of the value at
`v`.  This is the exact `a-1`/`a+1` normal form, up to swapping. -/
lemma neighbour_values_of_ne {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {v u w : Vertex n}
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hne : torusHeightAt ξ.1 u ≠ torusHeightAt ξ.1 w) :
    (torusHeightAt ξ.1 u = torusHeightAt ξ.1 v - 1 ∧
        torusHeightAt ξ.1 w = torusHeightAt ξ.1 v + 1) ∨
      (torusHeightAt ξ.1 u = torusHeightAt ξ.1 v + 1 ∧
        torusHeightAt ξ.1 w = torusHeightAt ξ.1 v - 1) := by
  have huAbs := abs_torusHeightAt_adj ξ.1 huv
  have hwAbs := abs_torusHeightAt_adj ξ.1 hwv
  rw [abs_sub_comm] at huAbs hwAbs
  rcases eq_sub_one_or_add_one_of_abs_sub_eq_one huAbs with hu | hu <;>
    rcases eq_sub_one_or_add_one_of_abs_sub_eq_one hwAbs with hw | hw
  · exact False.elim (hne (hu.trans hw.symm))
  · exact Or.inl ⟨hu, hw⟩
  · exact Or.inr ⟨hu, hw⟩
  · exact False.elim (hne (hu.trans hw.symm))

/-- Direct form of the deterministic branch in Proposition 2.2: merely having
two different neighbour values forces the entire one-site fiber to be the
original profile. -/
theorem eq_of_agree_off_of_neighbour_ne {n : ℕ} [NeZero n]
    {ξ ζ : NonnegativeTorusHeight n} {v u w : Vertex n}
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hne : torusHeightAt ξ.1 u ≠ torusHeightAt ξ.1 w)
    (hζ : ∀ z : Vertex n, z ≠ v → torusHeightAt ζ.1 z = torusHeightAt ξ.1 z) :
    ζ = ξ := by
  rcases neighbour_values_of_ne huv hwv hne with ⟨hu, hw⟩ | ⟨hu, hw⟩
  · exact eq_of_agree_off_of_unequalNeighbours huv hwv hu hw rfl hζ
  · exact eq_of_agree_off_of_unequalNeighbours hwv huv hw hu rfl hζ

/-- Membership form of the direct unequal-neighbour singleton classification. -/
theorem agree_off_iff_eq_of_neighbour_ne {n : ℕ} [NeZero n]
    {ξ : NonnegativeTorusHeight n} {v u w : Vertex n}
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hne : torusHeightAt ξ.1 u ≠ torusHeightAt ξ.1 w)
    (ζ : NonnegativeTorusHeight n) :
    (∀ z : Vertex n, z ≠ v → torusHeightAt ζ.1 z = torusHeightAt ξ.1 z) ↔
      ζ = ξ := by
  constructor
  · exact eq_of_agree_off_of_neighbour_ne huv hwv hne
  · rintro rfl
    exact fun _ _ => rfl

/-- Exact normalized kernel of a positive-weight two-point fiber. The same
outside relation and all weights are retained; only the stated fiber
classification and equality of its two weights are used. -/
lemma fiberKernel_eq_twoPoint {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (outside : Ω → Ω → Prop) (x y : Ω)
    (hwpos : ∀ z, 0 < w z) (hxy : x ≠ y)
    (hclass : ∀ z, outside x z ↔ z = x ∨ z = y) (hweight : w x = w y)
    (z : Ω) :
    fiberKernel w outside x z = if z = x ∨ z = y then (1 / 2 : ℝ) else 0 := by
  have hnorm : fiberNorm w outside x = w x + w y := by
    unfold fiberNorm fiberWeight
    rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter (fun z => outside x z)) = ({x, y} : Finset Ω) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact hclass z
    rw [hf, Finset.sum_pair hxy]
  by_cases hxz : outside x z
  · have hz := (hclass z).mp hxz
    simp only [fiberKernel, fiberWeight, hxz, if_true, hnorm, hz]
    rcases hz with rfl | rfl
    · rw [hweight]
      have hne := ne_of_gt (hwpos y)
      field_simp
      ring
    · rw [← hweight]
      have hne := ne_of_gt (hwpos x)
      field_simp
      ring
  · have hz : ¬ (z = x ∨ z = y) := fun hz => hxz ((hclass z).mpr hz)
    simp [fiberKernel, fiberWeight, hxz, hz]

/-- Exact normalized kernel of a singleton fiber. -/
lemma fiberKernel_eq_singleton {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (outside : Ω → Ω → Prop) (x : Ω)
    (hwx : w x ≠ 0) (hclass : ∀ z, outside x z ↔ z = x) (z : Ω) :
    fiberKernel w outside x z = if z = x then (1 : ℝ) else 0 := by
  have hnorm : fiberNorm w outside x = w x := by
    unfold fiberNorm fiberWeight
    rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter (fun z => outside x z)) = ({x} : Finset Ω) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact hclass z
    rw [hf, Finset.sum_singleton]
  by_cases hxz : outside x z
  · have hz : z = x := (hclass z).mp hxz
    subst z
    simp [fiberKernel, fiberWeight, hnorm, hwx, (hclass x).mpr rfl]
  · have hz : z ≠ x := fun hz => hxz ((hclass z).mpr hz)
    simp [fiberKernel, fiberWeight, hxz, hz]

/-- The literal common-neighbour `m ≥ 2` heat-bath kernel is uniform on the
lower and upper profiles.  In particular the changing component counts cancel
exactly, rather than being bounded or held fixed as an extra assumption. -/
theorem positiveProfile_fiberKernel_eq_twoPoint_of_commonNeighbours_ge_two
    {n : ℕ} [NeZero n] {ξ η : NonnegativeTorusHeight n} {v u : Vertex n} {m : ℤ}
    (hm : 2 ≤ m)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (huv : (torusGraph n).Adj u v)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (B : Set (Vertex n))
    (hBξ : ∀ w ∈ B, 0 < torusHeightAt ξ.1 w)
    (hBη : ∀ w ∈ B, 0 < torusHeightAt η.1 w)
    (ζ : PositiveBoundaryProfile n B) :
    fiberKernel positiveBoundaryWeight (PositiveProfileSameOutside v)
        (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) ζ =
      if ζ = (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) ∨
          ζ = (⟨η, hBη⟩ : PositiveBoundaryProfile n B) then (1 / 2 : ℝ) else 0 := by
  let ξB : PositiveBoundaryProfile n B := ⟨ξ, hBξ⟩
  let ηB : PositiveBoundaryProfile n B := ⟨η, hBη⟩
  have hvar : PositiveProfileVariation ξ η v := by
    refine { old_pos := ?_, new_pos := ?_, eq_of_ne := hη } <;> omega
  have hne : ξB ≠ ηB := by
    intro h
    have hv := congrArg (fun z : PositiveBoundaryProfile n B => torusHeightAt z.1.1 v) h
    change torusHeightAt ξ.1 v = torusHeightAt η.1 v at hv
    rw [hξv, hηv] at hv
    omega
  have hclass : ∀ z : PositiveBoundaryProfile n B,
      PositiveProfileSameOutside v ξB z ↔ z = ξB ∨ z = ηB := by
    intro z
    change (∀ w : Vertex n, w ≠ v →
      torusHeightAt ξ.1 w = torusHeightAt z.1.1 w) ↔ z = ξB ∨ z = ηB
    constructor
    · intro hz
      have hz' : ∀ w : Vertex n, w ≠ v →
          torusHeightAt z.1.1 w = torusHeightAt ξ.1 w := fun w hw => (hz w hw).symm
      rcases (agree_off_iff_eq_lower_or_upper_of_commonNeighbours_ge_two
        hnbr huv hξv hηv hη z.1).mp hz' with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rintro (rfl | rfl)
      · exact fun _ _ => rfl
      · exact fun w hw => (hη w hw).symm
  have hweight : positiveBoundaryWeight ξB = positiveBoundaryWeight ηB := by
    exact positiveBoundaryWeight_eq_of_pos_iff B hvar.pos_iff hBξ hBη
  have hk := fiberKernel_eq_twoPoint positiveBoundaryWeight (PositiveProfileSameOutside v)
    ξB ηB positiveBoundaryWeight_pos hne hclass hweight ζ
  dsimp only [ξB, ηB] at hk
  rw [hk]
  by_cases hz : ζ = (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) ∨
      ζ = (⟨η, hBη⟩ : PositiveBoundaryProfile n B) <;> simp [hz]

/-- The literal unequal-neighbour heat-bath kernel is a point mass.  No equality
of the ambient component weights is required: normalization on the singleton
fiber gives mass one. -/
theorem positiveProfile_fiberKernel_eq_singleton_of_unequalNeighbours
    {n : ℕ} [NeZero n] {ξ : NonnegativeTorusHeight n} {v u w : Vertex n} {a : ℤ}
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hξu : torusHeightAt ξ.1 u = a - 1)
    (hξw : torusHeightAt ξ.1 w = a + 1)
    (hξv : torusHeightAt ξ.1 v = a)
    (B : Set (Vertex n)) (hBξ : ∀ z ∈ B, 0 < torusHeightAt ξ.1 z)
    (ζ : PositiveBoundaryProfile n B) :
    fiberKernel positiveBoundaryWeight (PositiveProfileSameOutside v)
        (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) ζ =
      if ζ = (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) then (1 : ℝ) else 0 := by
  let ξB : PositiveBoundaryProfile n B := ⟨ξ, hBξ⟩
  have hclass : ∀ z : PositiveBoundaryProfile n B,
      PositiveProfileSameOutside v ξB z ↔ z = ξB := by
    intro z
    change (∀ t : Vertex n, t ≠ v →
      torusHeightAt ξ.1 t = torusHeightAt z.1.1 t) ↔ z = ξB
    constructor
    · intro hz
      have hz' : ∀ t : Vertex n, t ≠ v →
          torusHeightAt z.1.1 t = torusHeightAt ξ.1 t := fun t ht => (hz t ht).symm
      exact Subtype.ext ((agree_off_iff_eq_of_unequalNeighbours
        huv hwv hξu hξw hξv z.1).mp hz')
    · rintro rfl
      exact fun _ _ => rfl
  have hk := fiberKernel_eq_singleton positiveBoundaryWeight (PositiveProfileSameOutside v)
    ξB (ne_of_gt (positiveBoundaryWeight_pos ξB)) hclass ζ
  dsimp only [ξB] at hk
  rw [hk]
  by_cases hz : ζ = (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) <;> simp [hz]

/-- Singleton heat-bath kernel from the paper's literal hypothesis that two
neighbour heights differ; no preliminary normal-form hypothesis is required. -/
theorem positiveProfile_fiberKernel_eq_singleton_of_neighbour_ne
    {n : ℕ} [NeZero n] {ξ : NonnegativeTorusHeight n} {v u w : Vertex n}
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hne : torusHeightAt ξ.1 u ≠ torusHeightAt ξ.1 w)
    (B : Set (Vertex n)) (hBξ : ∀ z ∈ B, 0 < torusHeightAt ξ.1 z)
    (ζ : PositiveBoundaryProfile n B) :
    fiberKernel positiveBoundaryWeight (PositiveProfileSameOutside v)
        (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) ζ =
      if ζ = (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) then (1 : ℝ) else 0 := by
  rcases neighbour_values_of_ne huv hwv hne with ⟨hu, hw⟩ | ⟨hu, hw⟩
  · exact positiveProfile_fiberKernel_eq_singleton_of_unequalNeighbours
      huv hwv hu hw rfl B hBξ ζ
  · exact positiveProfile_fiberKernel_eq_singleton_of_unequalNeighbours
      hwv huv hw hu rfl B hBξ ζ

/-- An ordered coupling of the two one-site fibers based at `x` and `y`.
Unlike `OrderedCoupledUpdate`, this is deliberately local: it says nothing
about unrelated source pairs or about a global stochastic order. -/
structure LocalOrderedFiberCoupling {Ω : Type*} [Fintype Ω] [LE Ω]
    (wμ wν : Ω → ℝ) (outsideμ outsideν : Ω → Ω → Prop) (x y : Ω) where
  weight : (Ω × Ω) → ℝ
  nonneg : ∀ q, 0 ≤ weight q
  sum_weight : ∑ q, weight q = 1
  fst_margin : ∀ z, (∑ t, weight (z, t)) = fiberKernel wμ outsideμ x z
  snd_margin : ∀ z, (∑ s, weight (s, z)) = fiberKernel wν outsideν y z
  source_ordered : x ≤ y
  ordered : ∀ q, weight q ≠ 0 → q.1 ≤ q.2

/-- The local ordered joint law compares every increasing real observable.
This is a finite-sum consequence of the supported coupling, not a comparison
of the two ambient stationary laws. -/
lemma LocalOrderedFiberCoupling.increasing_sum_le {Ω : Type*} [Fintype Ω] [LE Ω]
    {wμ wν : Ω → ℝ} {outsideμ outsideν : Ω → Ω → Prop} {x y : Ω}
    (C : LocalOrderedFiberCoupling wμ wν outsideμ outsideν x y)
    {F : Ω → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b) :
    (∑ q, C.weight q * F q.1) ≤ ∑ q, C.weight q * F q.2 := by
  apply Finset.sum_le_sum
  intro q _
  by_cases hq : C.weight q = 0
  · simp [hq]
  · exact mul_le_mul_of_nonneg_left (hF (C.ordered q hq)) (C.nonneg q)

lemma sum_twoPointIndicator {Ω : Type*} [Fintype Ω]
    (a b : Ω) (hab : a ≠ b) (c : ℝ) :
    (∑ q, if q = a ∨ q = b then c else 0) = c + c := by
  classical
  rw [← Finset.sum_filter]
  have hf : (Finset.univ.filter (fun q => q = a ∨ q = b)) = ({a, b} : Finset Ω) := by
    ext q
    simp
  rw [hf, Finset.sum_pair hab]

/-- Common-random-bit coupling of two uniform two-point fibers. -/
def synchronizedTwoPointWeight {Ω : Type*} (x y x' y' : Ω) (q : Ω × Ω) : ℝ :=
  if q = (x, x') ∨ q = (y, y') then (1 / 2 : ℝ) else 0

/-- The explicit common-random-bit coupling has the two prescribed fiber
kernels as marginals and preserves both lower/lower and upper/upper order. -/
def synchronizedTwoPointCoupling {Ω : Type*} [Fintype Ω] [LE Ω]
    (wμ wν : Ω → ℝ) (outsideμ outsideν : Ω → Ω → Prop)
    (x y x' y' : Ω) (hxy : x ≠ y) (hx'y' : x' ≠ y') (hxx' : x ≤ x') (hyy' : y ≤ y')
    (hμ : ∀ z, fiberKernel wμ outsideμ x z =
      if z = x ∨ z = y then (1 / 2 : ℝ) else 0)
    (hν : ∀ z, fiberKernel wν outsideν x' z =
      if z = x' ∨ z = y' then (1 / 2 : ℝ) else 0) :
    LocalOrderedFiberCoupling wμ wν outsideμ outsideν x x' where
  weight := synchronizedTwoPointWeight x y x' y'
  nonneg q := by unfold synchronizedTwoPointWeight; split_ifs <;> norm_num
  sum_weight := by
    classical
    have hp : (x, x') ≠ (y, y') := by
      intro h
      exact hxy (congrArg Prod.fst h)
    unfold synchronizedTwoPointWeight
    rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter (fun q => q = (x, x') ∨ q = (y, y'))) =
        ({(x, x'), (y, y')} : Finset (Ω × Ω)) := by
      ext q
      simp
    rw [hf, Finset.sum_pair hp]
    norm_num
  fst_margin z := by

    classical
    by_cases hzx : z = x
    · subst z
      rw [hμ x]
      simp [synchronizedTwoPointWeight, hxy]
    · by_cases hzy : z = y
      · subst z
        rw [hμ y]
        simp [synchronizedTwoPointWeight, Ne.symm hxy]
      · have hz : ¬ (z = x ∨ z = y) := fun h => h.elim hzx hzy
        rw [hμ z]
        simp [synchronizedTwoPointWeight, hzx, hzy]
  snd_margin z := by
    classical
    by_cases hzx : z = x'
    · subst z
      rw [hν x']
      simp [synchronizedTwoPointWeight, hx'y']
    · by_cases hzy : z = y'
      · subst z
        rw [hν y']
        simp [synchronizedTwoPointWeight, Ne.symm hx'y']
      · have hz : ¬ (z = x' ∨ z = y') := fun h => h.elim hzx hzy
        rw [hν z]
        simp [synchronizedTwoPointWeight, hzx, hzy]
  source_ordered := hxx'
  ordered q hq := by
    by_cases h : q = (x, x') ∨ q = (y, y')
    · rcases h with rfl | rfl
      · exact hxx'
      · exact hyy'
    · simp [synchronizedTwoPointWeight, h] at hq

/-- Diagonal mass on two singleton fibers. -/
def deterministicFiberWeight {Ω : Type*} (x y : Ω) (q : Ω × Ω) : ℝ :=
  if q = (x, y) then (1 : ℝ) else 0

/-- Ordered coupling of two singleton heat-bath fibers. -/
def deterministicFiberCoupling {Ω : Type*} [Fintype Ω] [LE Ω]
    (wμ wν : Ω → ℝ) (outsideμ outsideν : Ω → Ω → Prop) (x y : Ω) (hxy : x ≤ y)
    (hμ : ∀ z, fiberKernel wμ outsideμ x z = if z = x then (1 : ℝ) else 0)
    (hν : ∀ z, fiberKernel wν outsideν y z = if z = y then (1 : ℝ) else 0) :
    LocalOrderedFiberCoupling wμ wν outsideμ outsideν x y where
  weight := deterministicFiberWeight x y
  nonneg q := by unfold deterministicFiberWeight; split_ifs <;> norm_num
  sum_weight := by classical simp [deterministicFiberWeight]
  fst_margin z := by
    classical
    by_cases hz : z = x
    · subst z
      rw [hμ x]
      simp [deterministicFiberWeight]
    · rw [hμ z]
      simp [deterministicFiberWeight, hz]
  snd_margin z := by
    classical
    by_cases hz : z = y
    · subst z
      rw [hν y]
      simp [deterministicFiberWeight]
    · rw [hν z]
      simp [deterministicFiberWeight, hz]
  source_ordered := hxy
  ordered q hq := by
    by_cases h : q = (x, y)
    · subst q
      exact hxy
    · simp [deterministicFiberWeight, h] at hq

/-- Concrete common-neighbour ordered update on the literal nonnegative
absolute-profile model.  The two free-component counts inside each fiber are
recomputed by the kernel theorem above; they are not identified across the two
different source environments. -/
def positiveProfile_synchronizedTwoPointCoupling_commonNeighbours_ge_two
    {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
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
    (B : Set (Vertex n))
    (hBξ : ∀ w ∈ B, 0 < torusHeightAt ξ.1 w)
    (hBη : ∀ w ∈ B, 0 < torusHeightAt η.1 w)
    (hBρ : ∀ w ∈ B, 0 < torusHeightAt ρ.1 w)
    (hBτ : ∀ w ∈ B, 0 < torusHeightAt τ.1 w)
    (hsource : (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) ≤ ⟨ρ, hBρ⟩) :
    LocalOrderedFiberCoupling positiveBoundaryWeight positiveBoundaryWeight
      (PositiveProfileSameOutside v) (PositiveProfileSameOutside v)
      (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) ⟨ρ, hBρ⟩ := by
  have hmr : m ≤ r := by
    have hv : torusHeightAt ξ.1 v ≤ torusHeightAt ρ.1 v :=
      hsource (planeRepresentative v)
    omega
  have hupper : (⟨η, hBη⟩ : PositiveBoundaryProfile n B) ≤ ⟨τ, hBτ⟩ := by
    intro x
    change η.1.1.1 x ≤ τ.1.1.1 x
    rw [← torusHeightAt_vertexMod η.1 x, ← torusHeightAt_vertexMod τ.1 x]
    by_cases hx : vertexMod n x = v
    · rw [hx, hηv, hτv]
      omega
    · rw [hη _ hx, hτ _ hx]
      exact hsource (planeRepresentative (vertexMod n x))
  refine synchronizedTwoPointCoupling positiveBoundaryWeight positiveBoundaryWeight
    (PositiveProfileSameOutside v) (PositiveProfileSameOutside v)
    (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) ⟨η, hBη⟩ ⟨ρ, hBρ⟩ ⟨τ, hBτ⟩
    ?_ ?_ hsource hupper ?_ ?_
  · intro h
    have hv := congrArg (fun z : PositiveBoundaryProfile n B => torusHeightAt z.1.1 v) h
    rw [hξv, hηv] at hv
    omega
  · intro h
    have hv := congrArg (fun z : PositiveBoundaryProfile n B => torusHeightAt z.1.1 v) h
    rw [hρv, hτv] at hv
    omega
  · intro ζ
    rw [positiveProfile_fiberKernel_eq_twoPoint_of_commonNeighbours_ge_two
      hm hξnbr huv hξv hηv hη B hBξ hBη]
    by_cases hz : ζ = (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) ∨
        ζ = (⟨η, hBη⟩ : PositiveBoundaryProfile n B) <;> simp [hz]
  · intro ζ
    rw [positiveProfile_fiberKernel_eq_twoPoint_of_commonNeighbours_ge_two
      hr hρnbr huv hρv hτv hτ B hBρ hBτ]
    by_cases hz : ζ = (⟨ρ, hBρ⟩ : PositiveBoundaryProfile n B) ∨
        ζ = (⟨τ, hBτ⟩ : PositiveBoundaryProfile n B) <;> simp [hz]

/-- Concrete unequal-neighbour ordered update: both conditional laws keep the
source configuration fixed, so the ordered diagonal point mass is the actual
heat-bath coupling. -/
def positiveProfile_deterministicFiberCoupling_unequalNeighbours
    {n : ℕ} [NeZero n]
    {ξ ρ : NonnegativeTorusHeight n} {v u w : Vertex n} {a b : ℤ}
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hξu : torusHeightAt ξ.1 u = a - 1)
    (hξw : torusHeightAt ξ.1 w = a + 1)
    (hξv : torusHeightAt ξ.1 v = a)
    (hρu : torusHeightAt ρ.1 u = b - 1)
    (hρw : torusHeightAt ρ.1 w = b + 1)
    (hρv : torusHeightAt ρ.1 v = b)
    (B : Set (Vertex n))
    (hBξ : ∀ z ∈ B, 0 < torusHeightAt ξ.1 z)
    (hBρ : ∀ z ∈ B, 0 < torusHeightAt ρ.1 z)
    (hsource : (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) ≤ ⟨ρ, hBρ⟩) :
    LocalOrderedFiberCoupling positiveBoundaryWeight positiveBoundaryWeight
      (PositiveProfileSameOutside v) (PositiveProfileSameOutside v)
      (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) ⟨ρ, hBρ⟩ := by
  refine deterministicFiberCoupling positiveBoundaryWeight positiveBoundaryWeight
    (PositiveProfileSameOutside v) (PositiveProfileSameOutside v)
    (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) ⟨ρ, hBρ⟩ hsource ?_ ?_
  · intro ζ
    rw [positiveProfile_fiberKernel_eq_singleton_of_unequalNeighbours
      huv hwv hξu hξw hξv B hBξ]
    by_cases hz : ζ = (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) <;> simp [hz]
  · intro ζ
    rw [positiveProfile_fiberKernel_eq_singleton_of_unequalNeighbours
      huv hwv hρu hρw hρv B hBρ]
    by_cases hz : ζ = (⟨ρ, hBρ⟩ : PositiveBoundaryProfile n B) <;> simp [hz]

/-- Ordered singleton-fiber coupling under the literal `ξᵤ ≠ ξw` hypothesis
on each side. -/
def positiveProfile_deterministicFiberCoupling_of_neighbour_ne
    {n : ℕ} [NeZero n]
    {ξ ρ : NonnegativeTorusHeight n} {v u w : Vertex n}
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hξne : torusHeightAt ξ.1 u ≠ torusHeightAt ξ.1 w)
    (hρne : torusHeightAt ρ.1 u ≠ torusHeightAt ρ.1 w)
    (B : Set (Vertex n))
    (hBξ : ∀ z ∈ B, 0 < torusHeightAt ξ.1 z)
    (hBρ : ∀ z ∈ B, 0 < torusHeightAt ρ.1 z)
    (hsource : (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) ≤ ⟨ρ, hBρ⟩) :
    LocalOrderedFiberCoupling positiveBoundaryWeight positiveBoundaryWeight
      (PositiveProfileSameOutside v) (PositiveProfileSameOutside v)
      (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) ⟨ρ, hBρ⟩ := by
  refine deterministicFiberCoupling positiveBoundaryWeight positiveBoundaryWeight
    (PositiveProfileSameOutside v) (PositiveProfileSameOutside v)
    (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) ⟨ρ, hBρ⟩ hsource ?_ ?_
  · intro ζ
    rw [positiveProfile_fiberKernel_eq_singleton_of_neighbour_ne
      huv hwv hξne B hBξ]
    by_cases hz : ζ = (⟨ξ, hBξ⟩ : PositiveBoundaryProfile n B) <;> simp [hz]
  · intro ζ
    rw [positiveProfile_fiberKernel_eq_singleton_of_neighbour_ne
      huv hwv hρne B hBρ]
    by_cases hz : ζ = (⟨ρ, hBρ⟩ : PositiveBoundaryProfile n B) <;> simp [hz]

end
end SquareIce.TorusLimit
