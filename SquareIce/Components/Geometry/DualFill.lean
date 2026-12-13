import SquareIce.Components.Signs.EnvironmentFlip
import SquareIce.Components.Radius.Cutoff

/-!
# Finite dual fills for actual square-ice agreement components

The filled set below is defined from the deleted-edge face graph, not assumed
as geometric data.  A face belongs to it exactly when it cannot reach the
canonical exterior anchor after the active edges of the actual complementary
component have been deleted.  This is the discrete planar-duality form of the
fill used in the component representation.
-/

open Classical
namespace SquareIce

open Components

/-- The discrete filled region of a bounded actual complementary component.
Its complement consists of the faces having an active-edge-deleted path to the
canonical exterior anchor. -/
noncomputable def dualFill (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) : Set (ℤ × ℤ) :=
  {z | ¬ ZeroConnected
    (componentForm 1 (evenSpin h) (complementComponent h seed)) z
    (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).anchor}

lemma dualFill_subset_excluded (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) :
    dualFill h seed hC ⊆
      ((exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).excluded :
        Set (ℤ × ℤ)) := by
  intro z hz
  by_contra hout
  exact hz ((exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).path z hout)

lemma dualFill_finite (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) :
    (dualFill h seed hC).Finite :=
  (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).excluded.finite_toSet.subset
    (dualFill_subset_excluded h seed hC)

/-- Any primitive normalized at the exterior anchor is supported in the dual
fill.  No value-cover or external-circuit hypothesis is needed. -/
lemma support_subset_dualFill {h χ : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    (hC : (complementComponent h seed).Finite)
    (hχ : HasGradient χ
      (componentForm 1 (evenSpin h) (complementComponent h seed)))
    (hχ0 : χ (exteriorGeometryOfFinite
      (s := 1) (sigma := evenSpin h) hC).anchor = 0) :
    Function.support χ ⊆ dualFill h seed hC := by
  intro z hz hpath
  have heq := eq_of_zeroConnected hχ hpath
  rw [hχ0] at heq
  exact hz heq

lemma componentPotential_support_dualFill (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) :
    Function.support (componentPotential h seed hC) ⊆ dualFill h seed hC :=
  support_subset_dualFill hC (componentPotential_gradient h seed hC)
    (componentPotential_anchor h seed hC)

lemma mem_dualFill_of_componentPotential_ne_zero {h : ℤ × ℤ → ℤ}
    {seed x : ℤ × ℤ} (hC : (complementComponent h seed).Finite)
    (hx : componentPotential h seed hC x ≠ 0) : x ∈ dualFill h seed hC :=
  componentPotential_support_dualFill h seed hC hx

/-- The odd faces of an actual component lie in its dual fill.  This uses the
proved parity of its primitive, rather than adding a support axiom. -/
lemma complementComponent_subset_dualFill {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    (hseed : OddFace seed) (hC : (complementComponent h seed).Finite) :
    complementComponent h seed ⊆ dualFill h seed hC := by
  intro z hz
  apply mem_dualFill_of_componentPotential_ne_zero hC
  intro hzero
  have hodd := odd_componentPotential_of_mem h hseed hC hz
  rw [hzero] at hodd
  norm_num at hodd

/-- The canonical plane embedding of the discrete fill. -/
noncomputable def planeFill (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) : Set (ℝ × ℝ) :=
  integerToPlane '' dualFill h seed hC

lemma planeFill_finite (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) :
    (planeFill h seed hC).Finite :=
  (dualFill_finite h seed hC).image integerToPlane

lemma planeFill_bounded (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) :
    Bornology.IsBounded (planeFill h seed hC) :=
  (planeFill_finite h seed hC).isBounded

/-- Radius of the discrete filled component, with the same `1 + diam`
convention as the paper. -/
noncomputable def dualRadius (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) : ℝ :=
  1 + Metric.diam (planeFill h seed hC)

lemma one_le_dualRadius (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) : 1 ≤ dualRadius h seed hC := by
  unfold dualRadius
  linarith [Metric.diam_nonneg (s := planeFill h seed hC)]

/-- The diameter of the embedded dual fill is an integer in the supremum metric. -/
lemma planeFill_diam_eq_natFloor (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) :
    Metric.diam (planeFill h seed hC) = (⌊Metric.diam (planeFill h seed hC)⌋₊ : ℝ) := by
  let d := Metric.diam (planeFill h seed hC)
  have hd : 0 ≤ d := Metric.diam_nonneg
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (Nat.cast_nonneg _) ?_)
    (Nat.floor_le hd)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  let n := max (x.1 - y.1).natAbs (x.2 - y.2).natAbs
  have hn : dist (integerToPlane x) (integerToPlane y) = (n : ℝ) := by
    rw [dist_integerToPlane]
    simp only [n, lInfinityDist, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  have hxy : (n : ℝ) ≤ d := by
    rw [← hn]
    exact Metric.dist_le_diam_of_mem
      (planeFill_bounded h seed hC) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  rw [hn, Nat.cast_le]
  exact (Nat.le_floor_iff hd).2 hxy

/-- The real-valued radius of an actual finite component is a natural number. -/
theorem dualRadius_eq_natFloor (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) :
    dualRadius h seed hC = (⌊dualRadius h seed hC⌋₊ : ℝ) := by
  have hr : dualRadius h seed hC = ((1 + ⌊Metric.diam (planeFill h seed hC)⌋₊ : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, dualRadius, ← planeFill_diam_eq_natFloor]
  rw [hr, Nat.floor_natCast]

/-- Rounding a nonnegative cutoff down preserves membership in the exact
finite-component radius cutoff. -/
theorem dualRadius_le_iff_le_natFloor {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    (hC : (complementComponent h seed).Finite) {L : ℝ} (hL : 0 ≤ L) :
    dualRadius h seed hC ≤ L ↔ dualRadius h seed hC ≤ (⌊L⌋₊ : ℝ) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, dualRadius h seed hC = (n : ℝ) :=
    ⟨_, dualRadius_eq_natFloor h seed hC⟩
  rw [hn, Nat.cast_le, Nat.le_floor_iff hL]

lemma dualRadius_sub_one (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (hC : (complementComponent h seed).Finite) :
    dualRadius h seed hC - 1 = Metric.diam (planeFill h seed hC) := by
  simp [dualRadius]

lemma dist_le_dualRadius_sub_one {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}
    (hC : (complementComponent h seed).Finite) {x z : ℤ × ℤ}
    (hx : x ∈ dualFill h seed hC) (hz : z ∈ dualFill h seed hC) :
    dist (integerToPlane z) (integerToPlane x) ≤ dualRadius h seed hC - 1 := by
  rw [dualRadius_sub_one]
  exact Metric.dist_le_diam_of_mem (planeFill_bounded h seed hC)
    ⟨z, hz, rfl⟩ ⟨x, hx, rfl⟩

lemma planeFill_subset_closedBall_of_active {h : ℤ × ℤ → ℤ} {seed x : ℤ × ℤ}
    (hC : (complementComponent h seed).Finite)
    (hx : componentPotential h seed hC x ≠ 0) :
    planeFill h seed hC ⊆ Metric.closedBall (integerToPlane x)
      (dualRadius h seed hC - 1) := by
  rintro p ⟨z, hz, rfl⟩
  exact dist_le_dualRadius_sub_one hC
    (mem_dualFill_of_componentPotential_ne_zero hC hx) hz

/-- The exact metric step in the radius-tail argument: if a surrounding
circuit traps the fill in a ball of radius `L/8`, then the component radius is
at most `L`. -/
theorem dualRadius_le_of_planeFill_subset_closedBall {h : ℤ × ℤ → ℤ}
    {seed : ℤ × ℤ} (hC : (complementComponent h seed).Finite)
    {c : ℝ × ℝ} {L : ℝ} (hL : 4 ≤ L)
    (htrap : planeFill h seed hC ⊆ Metric.closedBall c (L / 8)) :
    dualRadius h seed hC ≤ L := by
  have hr : 0 ≤ L / 8 := by linarith
  have hdiam := Metric.diam_le_of_subset_closedBall hr htrap
  unfold dualRadius
  linarith

/-- A finite coordinate box centred at a face. -/
noncomputable def centeredFaceBox (x : ℤ × ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (x.1 - (n : ℤ)) (x.1 + (n : ℤ))) ×ˢ
    (Finset.Icc (x.2 - (n : ℤ)) (x.2 + (n : ℤ)))

@[simp] lemma mem_centeredFaceBox {x z : ℤ × ℤ} {n : ℕ} :
    z ∈ centeredFaceBox x n ↔
      (-(n : ℤ) ≤ z.1 - x.1 ∧ z.1 - x.1 ≤ (n : ℤ)) ∧
      (-(n : ℤ) ≤ z.2 - x.2 ∧ z.2 - x.2 ≤ (n : ℤ)) := by
  simp only [centeredFaceBox, Finset.mem_product, Finset.mem_Icc]
  omega

@[simp] lemma card_centeredFaceBox (x : ℤ × ℤ) (n : ℕ) :
    (centeredFaceBox x n).card = (2 * n + 1) ^ 2 := by
  have hcard (a : ℤ) :
      (Finset.Icc (a - (n : ℤ)) (a + (n : ℤ))).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [centeredFaceBox, Finset.card_product, hcard]
  ring

/-- An active representative of a component of radius at most `n+1` lies in
the centred box of radius `n` around every point where its potential is
nonzero. -/
lemma seed_mem_centeredFaceBox_of_active_of_dualRadius_le
    {h : ℤ × ℤ → ℤ} {seed x : ℤ × ℤ}
    (hseed : OddFace seed) (hC : (complementComponent h seed).Finite)
    (hx : componentPotential h seed hC x ≠ 0) {n : ℕ}
    (hr : dualRadius h seed hC ≤ (n : ℝ) + 1) :
    seed ∈ centeredFaceBox x n := by
  have hseedFill : seed ∈ dualFill h seed hC :=
    complementComponent_subset_dualFill hseed hC
      (seed_mem_complementComponent h seed)
  have hxFill : x ∈ dualFill h seed hC :=
    mem_dualFill_of_componentPotential_ne_zero hC hx
  have hd := dist_le_dualRadius_sub_one hC hseedFill hxFill
  rw [dist_integerToPlane] at hd
  rw [lInfinityDist] at hd
  push_cast at hd
  rw [abs_sub_comm (x.1 : ℝ) (seed.1 : ℝ),
    abs_sub_comm (x.2 : ℝ) (seed.2 : ℝ)] at hd
  have hmax : lInfinityDist seed x ≤ (n : ℝ) := by
    unfold lInfinityDist
    push_cast
    linarith
  unfold lInfinityDist at hmax
  push_cast at hmax
  have h1 : |(seed.1 : ℝ) - (x.1 : ℝ)| ≤ (n : ℝ) :=
    (le_max_left _ _).trans hmax
  have h2 : |(seed.2 : ℝ) - (x.2 : ℝ)| ≤ (n : ℝ) :=
    (le_max_right _ _).trans hmax
  have h1' : |seed.1 - x.1| ≤ (n : ℤ) := by exact_mod_cast h1
  have h2' : |seed.2 - x.2| ≤ (n : ℤ) := by exact_mod_cast h2
  rw [mem_centeredFaceBox]
  rw [abs_le] at h1' h2'
  omega

/-- Representatives selected from a radius band and active at one fixed face. -/
noncomputable def activeBand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℤ × ℤ → ℤ) (seed : ι → ℤ × ℤ)
    (hC : ∀ i, (complementComponent h (seed i)).Finite)
    (x : ℤ × ℤ) (n : ℕ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i =>
    componentPotential h (seed i) (hC i) x ≠ 0 ∧
      dualRadius h (seed i) (hC i) ≤ (n : ℝ) + 1

@[simp] lemma mem_activeBand {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℤ × ℤ → ℤ} {seed : ι → ℤ × ℤ}
    {hC : ∀ i, (complementComponent h (seed i)).Finite}
    {x : ℤ × ℤ} {n : ℕ} {i : ι} :
    i ∈ activeBand h seed hC x n ↔
      componentPotential h (seed i) (hC i) x ≠ 0 ∧
        dualRadius h (seed i) (hC i) ≤ (n : ℝ) + 1 := by
  simp [activeBand]

/-- Deterministic same-scale count bound.  It overcounts if two indices name
the same component, so no distinctness or independence assumption is hidden.
The bound is exactly the number of integer faces in the containing box. -/
theorem card_activeBand_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℤ × ℤ → ℤ} {seed : ι → ℤ × ℤ}
    (hseed : ∀ i, OddFace (seed i))
    (hseed_injective : Function.Injective seed)
    (hC : ∀ i, (complementComponent h (seed i)).Finite)
    (x : ℤ × ℤ) (n : ℕ) :
    (activeBand h seed hC x n).card ≤ (2 * n + 1) ^ 2 := by
  rw [← card_centeredFaceBox x n]
  apply Finset.card_le_card_of_injOn seed
  · intro i hi
    exact seed_mem_centeredFaceBox_of_active_of_dualRadius_le
      (hseed i) (hC i) (mem_activeBand.mp hi).1 (mem_activeBand.mp hi).2
  · intro i _ j _ hij
    exact hseed_injective hij


/-- Components active at `x` in the paper's same-scale band `t < r ≤ 2t`. -/
noncomputable def sameScaleComponents {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℤ × ℤ → ℤ) (seed : ι → ℤ × ℤ)
    (hC : ∀ i, (complementComponent h (seed i)).Finite)
    (x : ℤ × ℤ) (t : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i =>
    componentPotential h (seed i) (hC i) x ≠ 0 ∧
      t < dualRadius h (seed i) (hC i) ∧
      dualRadius h (seed i) (hC i) ≤ 2 * t

@[simp] lemma mem_sameScaleComponents {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℤ × ℤ → ℤ} {seed : ι → ℤ × ℤ}
    {hC : ∀ i, (complementComponent h (seed i)).Finite}
    {x : ℤ × ℤ} {t : ℝ} {i : ι} :
    i ∈ sameScaleComponents h seed hC x t ↔
      componentPotential h (seed i) (hC i) x ≠ 0 ∧
        t < dualRadius h (seed i) (hC i) ∧
        dualRadius h (seed i) (hC i) ≤ 2 * t := by
  simp [sameScaleComponents]

lemma sameScaleComponents_subset_activeBand {ι : Type*} [Fintype ι]
    [DecidableEq ι] {h : ℤ × ℤ → ℤ} {seed : ι → ℤ × ℤ}
    {hC : ∀ i, (complementComponent h (seed i)).Finite}
    {x : ℤ × ℤ} {t : ℝ} :
    sameScaleComponents h seed hC x t ⊆
      activeBand h seed hC x ⌈2 * t - 1⌉₊ := by
  intro i hi
  obtain ⟨hactive, hlow, hupp⟩ := mem_sameScaleComponents.mp hi
  apply mem_activeBand.mpr
  refine ⟨hactive, ?_⟩
  have hn : 2 * t - 1 ≤ (⌈2 * t - 1⌉₊ : ℝ) := Nat.le_ceil _
  linarith

/-- An explicit, fully deterministic bound for the actual same-scale count.
This is the finite-box part of `lem:interface.to.crossing`; it does not use or
assert the large-scale alternating-crossing estimate. -/
theorem card_sameScaleComponents_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℤ × ℤ → ℤ} {seed : ι → ℤ × ℤ}
    (hseed : ∀ i, OddFace (seed i))
    (hseed_injective : Function.Injective seed)
    (hC : ∀ i, (complementComponent h (seed i)).Finite)
    (x : ℤ × ℤ) {t : ℝ} :
    (sameScaleComponents h seed hC x t).card ≤
      (2 * ⌈2 * t - 1⌉₊ + 1) ^ 2 := by
  calc
    (sameScaleComponents h seed hC x t).card ≤
        (activeBand h seed hC x ⌈2 * t - 1⌉₊).card :=
      Finset.card_le_card (sameScaleComponents_subset_activeBand (hC := hC))
    _ ≤ (2 * ⌈2 * t - 1⌉₊ + 1) ^ 2 :=
      card_activeBand_le hseed hseed_injective hC x _

/-- The paper's small-scale interface, with an explicit uniform constant. -/
theorem card_sameScaleComponents_small {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℤ × ℤ → ℤ} {seed : ι → ℤ × ℤ}
    (hseed : ∀ i, OddFace (seed i))
    (hseed_injective : Function.Injective seed)
    (hC : ∀ i, (complementComponent h (seed i)).Finite)
    (x : ℤ × ℤ) {t : ℝ} (_ht : 1 ≤ t) (hts : t < 32) :
    (sameScaleComponents h seed hC x t).card ≤ 127 ^ 2 := by
  have hn : ⌈2 * t - 1⌉₊ ≤ 63 := by
    apply Nat.ceil_le.mpr
    norm_num
    linarith
  calc
    (sameScaleComponents h seed hC x t).card ≤
        (2 * ⌈2 * t - 1⌉₊ + 1) ^ 2 :=
      card_sameScaleComponents_le hseed hseed_injective hC x
    _ ≤ (2 * 63 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2


/-- The same-scale set without a finite-index or finite-volume assumption. -/
def sameScaleSet {ι : Type*} (h : ℤ × ℤ → ℤ) (seed : ι → ℤ × ℤ)
    (hC : ∀ i, (complementComponent h (seed i)).Finite)
    (x : ℤ × ℤ) (t : ℝ) : Set ι :=
  {i | componentPotential h (seed i) (hC i) x ≠ 0 ∧
    t < dualRadius h (seed i) (hC i) ∧
    dualRadius h (seed i) (hC i) ≤ 2 * t}

/-- Even in an infinite-volume index set, an injective component
representative map has finite same-scale fibre at a fixed face. -/
theorem sameScaleSet_finite {ι : Type*} {h : ℤ × ℤ → ℤ}
    {seed : ι → ℤ × ℤ} (hseed : ∀ i, OddFace (seed i))
    (hseed_injective : Function.Injective seed)
    (hC : ∀ i, (complementComponent h (seed i)).Finite)
    (x : ℤ × ℤ) (t : ℝ) :
    (sameScaleSet h seed hC x t).Finite := by
  apply Set.Finite.of_injOn (t := (centeredFaceBox x ⌈2 * t - 1⌉₊ : Set (ℤ × ℤ)))
  · intro i hi
    apply seed_mem_centeredFaceBox_of_active_of_dualRadius_le (hseed i) (hC i) hi.1
    have hn : 2 * t - 1 ≤ (⌈2 * t - 1⌉₊ : ℝ) := Nat.le_ceil _
    linarith [hi.2.2]
  · exact hseed_injective.injOn
  · exact (centeredFaceBox x ⌈2 * t - 1⌉₊).finite_toSet

/-- The explicit count bound also holds for an infinite ambient family; this
is the deterministic finiteness assertion used inside the full-plane proof. -/
theorem ncard_sameScaleSet_le {ι : Type*} {h : ℤ × ℤ → ℤ}
    {seed : ι → ℤ × ℤ} (hseed : ∀ i, OddFace (seed i))
    (hseed_injective : Function.Injective seed)
    (hC : ∀ i, (complementComponent h (seed i)).Finite)
    (x : ℤ × ℤ) (t : ℝ) :
    (sameScaleSet h seed hC x t).ncard ≤ (2 * ⌈2 * t - 1⌉₊ + 1) ^ 2 := by
  rw [← card_centeredFaceBox x ⌈2 * t - 1⌉₊, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn seed
  · intro i hi
    apply seed_mem_centeredFaceBox_of_active_of_dualRadius_le (hseed i) (hC i) hi.1
    have hn : 2 * t - 1 ≤ (⌈2 * t - 1⌉₊ : ℝ) := Nat.le_ceil _
    linarith [hi.2.2]
  · exact hseed_injective.injOn

end SquareIce
