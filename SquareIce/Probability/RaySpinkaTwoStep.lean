import SquareIce.Probability.RaySpinkaAdaptiveEssentialFactorization

set_option maxHeartbeats 800000

/-!
# A genuine two-step essential trace on an explicit unit-step height

The radius-four and radius-two Manhattan diamonds and the origin give three
nested certified even level loops for `coneHeight`.  Their heights are `0,2,4`.
We prove that the domain-complete outermost construction really chooses the
middle two loops, without assuming pairwise nesting of all eligible children.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel SquareIce LoopGeometry

noncomputable section

local instance twoStepPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

private lemma twoStepColoringStep_symm {z w : ℤ × ℤ} (h : ColoringAdjacent z w) :
    ColoringAdjacent w z := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

private lemma twoStepAvoidingStep_symm {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : AvoidingColoringStep C z w) : AvoidingColoringStep C w z :=
  ⟨twoStepColoringStep_symm h.1, h.2.2, h.2.1⟩

private lemma twoStepAvoidingReach_symm {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) w z := by
  induction h with
  | refl => exact .refl
  | tail hzw hxy ih => exact Relation.ReflTransGen.head (twoStepAvoidingStep_symm hxy) ih

private lemma twoStepEastReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (n : ℕ)
    (h : ∀ k : ℕ, k ≤ n → (z.1 + (k : ℤ), z.2) ∉ C) :
    Relation.ReflTransGen (AvoidingColoringStep C) z (z.1 + (n : ℤ), z.2) := by
  induction n with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ n ih =>
      have p := ih fun k hk => h k (hk.trans (Nat.le_succ n))
      have hz : (z.1 + (n : ℤ), z.2) ∉ C := h n (Nat.le_succ n)
      have hw : (z.1 + ((n + 1 : ℕ) : ℤ), z.2) ∉ C := h (n + 1) le_rfl
      have hstep : AvoidingColoringStep C (z.1 + (n : ℤ), z.2)
          (z.1 + ((n + 1 : ℕ) : ℤ), z.2) := by
        refine ⟨?_, hz, hw⟩
        exact Or.inl (by simp [east, Nat.cast_add, Nat.cast_one, add_assoc])
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using p.tail hstep

private lemma twoStepNorthReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (n : ℕ)
    (h : ∀ k : ℕ, k ≤ n → (z.1, z.2 + (k : ℤ)) ∉ C) :
    Relation.ReflTransGen (AvoidingColoringStep C) z (z.1, z.2 + (n : ℤ)) := by
  induction n with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ n ih =>
      have p := ih fun k hk => h k (hk.trans (Nat.le_succ n))
      have hz : (z.1, z.2 + (n : ℤ)) ∉ C := h n (Nat.le_succ n)
      have hw : (z.1, z.2 + ((n + 1 : ℕ) : ℤ)) ∉ C := h (n + 1) le_rfl
      have hstep : AvoidingColoringStep C (z.1, z.2 + (n : ℤ))
          (z.1, z.2 + ((n + 1 : ℕ) : ℤ)) := by
        refine ⟨?_, hz, hw⟩
        exact Or.inr (Or.inr (Or.inl (by
          simp [north, Nat.cast_add, Nat.cast_one, add_assoc])))
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using p.tail hstep

private lemma twoStepHorizontalReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (x : ℤ)
    (h : ∀ y : ℤ, min z.1 x ≤ y → y ≤ max z.1 x → (y, z.2) ∉ C) :
    Relation.ReflTransGen (AvoidingColoringStep C) z (x, z.2) := by
  by_cases hx : z.1 ≤ x
  · let n := (x - z.1).toNat
    have hn : z.1 + (n : ℤ) = x := by
      dsimp [n]; rw [Int.toNat_of_nonneg (by omega)]; ring
    have p := twoStepEastReach (C := C) z n (by
      intro k hk
      apply h
      · simp only [min_eq_left hx]; omega
      · simp only [max_eq_right hx]
        have hkn : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
        dsimp [n] at hkn ⊢; omega)
    rw [hn] at p
    exact p
  · have hxz : x ≤ z.1 := by omega
    let n := (z.1 - x).toNat
    have hn : x + (n : ℤ) = z.1 := by
      dsimp [n]; rw [Int.toNat_of_nonneg (by omega)]; ring
    have p := twoStepEastReach (C := C) (x, z.2) n (by
      intro k hk
      apply h
      · simp only [min_eq_right hxz]; omega
      · simp only [max_eq_left hxz]
        have hkn : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
        dsimp [n] at hkn ⊢; omega)
    rw [hn] at p
    exact twoStepAvoidingReach_symm p

private lemma twoStepVerticalReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (y : ℤ)
    (h : ∀ x : ℤ, min z.2 y ≤ x → x ≤ max z.2 y → (z.1, x) ∉ C) :
    Relation.ReflTransGen (AvoidingColoringStep C) z (z.1, y) := by
  by_cases hy : z.2 ≤ y
  · let n := (y - z.2).toNat
    have hn : z.2 + (n : ℤ) = y := by
      dsimp [n]; rw [Int.toNat_of_nonneg (by omega)]; ring
    have p := twoStepNorthReach (C := C) z n (by
      intro k hk
      apply h
      · simp only [min_eq_left hy]; omega
      · simp only [max_eq_right hy]
        have hkn : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
        dsimp [n] at hkn ⊢
        omega)
    rw [hn] at p
    exact p
  · have hyz : y ≤ z.2 := by omega
    let n := (z.2 - y).toNat
    have hn : y + (n : ℤ) = z.2 := by
      dsimp [n]; rw [Int.toNat_of_nonneg (by omega)]; ring
    have p := twoStepNorthReach (C := C) (z.1, y) n (by
      intro k hk
      apply h
      · simp only [min_eq_right hyz]; omega
      · simp only [max_eq_left hyz]
        have hkn : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
        dsimp [n] at hkn ⊢
        omega)
    rw [hn] at p
    exact twoStepAvoidingReach_symm p

/-- Membership in a diamond is equivalent to its defining Manhattan-radius bound. -/
lemma mem_diamond_iff_radius {n : ℕ} {z : ℤ × ℤ} :
    z ∈ diamond n ↔ z.1.natAbs + z.2.natAbs ≤ n := by
  rw [mem_diamond]
  constructor
  · exact fun h => h.2
  · intro hr
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, hr⟩

lemma not_mem_diamond_of_radius_lt {n : ℕ} {z : ℤ × ℤ}
    (hr : n < z.1.natAbs + z.2.natAbs) : z ∉ diamond n := by
  exact fun hz => (Nat.not_lt.mpr ((mem_diamond_iff_radius).mp hz)) hr

/-- The complete radius-four Manhattan boundary.  Consecutive vertices differ
by `(1,1)` or `(1,-1)`, so this is an adjacency-free ×-loop, not a vertex path
with consecutive square-lattice edges. -/
def outerDiamondCircuit : List (ℤ × ℤ) :=
  [(0, -4), (1, -3), (2, -2), (3, -1), (4, 0), (3, 1), (2, 2), (1, 3),
    (0, 4), (-1, 3), (-2, 2), (-3, 1), (-4, 0), (-3, -1), (-2, -2), (-1, -3)]

lemma mem_diamond_four_of_mem_outerDiamondCircuit {z : ℤ × ℤ}
    (hz : z ∈ outerDiamondCircuit) : z ∈ diamond 4 := by
  simp only [outerDiamondCircuit, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num [mem_diamond]

lemma not_mem_outerDiamondCircuit_of_not_mem_diamond_four {z : ℤ × ℤ}
    (hz : z ∉ diamond 4) : z ∉ outerDiamondCircuit :=
  fun hc => hz (mem_diamond_four_of_mem_outerDiamondCircuit hc)

lemma mem_outerDiamondCircuit_of_inside_outside {z w : ℤ × ℤ}
    (hz : z ∈ diamond 4) (hw : w ∉ diamond 4) (hzw : ColoringAdjacent z w) :
    z ∈ outerDiamondCircuit := by
  rcases z with ⟨x, y⟩
  rw [mem_diamond] at hz
  rcases hz with ⟨⟨hxl, hxu, hyl, hyu⟩, hxy⟩
  rcases hzw with h | h | h | h
  · subst w
    interval_cases x <;> interval_cases y <;>
      norm_num [east, outerDiamondCircuit, mem_diamond] at *
  · have hw' : w = (x - 1, y) := by
      apply Prod.ext <;> simp [east, Prod.ext_iff] at h ⊢ <;> omega
    subst w
    interval_cases x <;> interval_cases y <;>
      norm_num [east, outerDiamondCircuit, mem_diamond] at *
  · subst w
    interval_cases x <;> interval_cases y <;>
      norm_num [north, outerDiamondCircuit, mem_diamond] at *
  · have hw' : w = (x, y - 1) := by
      apply Prod.ext <;> simp [north, Prod.ext_iff] at h ⊢ <;> omega
    subst w
    interval_cases x <;> interval_cases y <;>
      norm_num [north, outerDiamondCircuit, mem_diamond] at *

private lemma mem_diamond_four_of_adjacent_of_not_circuit {z w : ℤ × ℤ}
    (hz : z ∈ diamond 4) (hzc : z ∉ outerDiamondCircuit)
    (hzw : ColoringAdjacent z w) : w ∈ diamond 4 := by
  by_contra hw
  exact hzc (mem_outerDiamondCircuit_of_inside_outside hz hw hzw)

private lemma mem_diamond_four_of_outside_reach {z w : ℤ × ℤ}
    (hz : z ∈ diamond 4) (hzc : z ∉ outerDiamondCircuit)
    (h : Relation.ReflTransGen (AvoidingColoringStep outerDiamondCircuit) z w) :
    w ∈ diamond 4 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hz
  | @head a b hab hbw ih =>
      exact ih (mem_diamond_four_of_adjacent_of_not_circuit hz hzc hab.1) hab.2.2

/-- Every exterior point reaches `(6,6)` without touching the complete
radius-four circuit: first move horizontally away from the origin to `|x|=5`,
then use coordinate lines on which the Manhattan radius exceeds four. -/
lemma reach_exterior_of_not_mem_diamond_four {z : ℤ × ℤ} (hz : z ∉ diamond 4) :
    Relation.ReflTransGen (AvoidingColoringStep outerDiamondCircuit) z (6, 6) := by
  have hr : 4 < z.1.natAbs + z.2.natAbs := by
    by_contra! hn
    exact hz (mem_diamond_iff_radius.mpr hn)
  have hout5 (s y : ℤ) (hs : 5 ≤ s.natAbs) : (s, y) ∉ outerDiamondCircuit := by
    apply not_mem_outerDiamondCircuit_of_not_mem_diamond_four
    apply not_mem_diamond_of_radius_lt
    omega
  have hout6 (x : ℤ) : (x, 6) ∉ outerDiamondCircuit := by
    apply not_mem_outerDiamondCircuit_of_not_mem_diamond_four
    apply not_mem_diamond_of_radius_lt
    have hx : 0 ≤ x.natAbs := Nat.zero_le _
    norm_num
  have hfinish (s : ℤ) (hs : 5 ≤ s.natAbs) :
      Relation.ReflTransGen (AvoidingColoringStep outerDiamondCircuit) (s, z.2) (6, 6) := by
    have pv := twoStepVerticalReach (C := outerDiamondCircuit) (s, z.2) 6 (by
      intro y _ _; exact hout5 s y hs)
    have ph := twoStepHorizontalReach (C := outerDiamondCircuit) (s, 6) 6 (by
      intro x _ _; exact hout6 x)
    exact pv.trans ph
  by_cases hx : 0 ≤ z.1
  · let x := max z.1 5
    have hzx : z.1 ≤ x := le_max_left _ _
    have hx5 : 5 ≤ x := le_max_right _ _
    have hx0 : 0 ≤ x := by omega
    have hxabs : 5 ≤ x.natAbs := by
      have hc := Int.natAbs_of_nonneg hx0
      omega
    have ph := twoStepHorizontalReach (C := outerDiamondCircuit) z x (by
      intro y hyl hyu
      rw [min_eq_left hzx] at hyl
      rw [max_eq_right hzx] at hyu
      apply not_mem_outerDiamondCircuit_of_not_mem_diamond_four
      apply not_mem_diamond_of_radius_lt
      have hy0 : 0 ≤ y := hx.trans hyl
      have habs : z.1.natAbs ≤ y.natAbs := by omega
      omega)
    exact ph.trans (hfinish x hxabs)
  · have hx' : z.1 ≤ 0 := by omega
    let x := min z.1 (-5)
    have hxz : x ≤ z.1 := min_le_left _ _
    have hx5 : x ≤ -5 := min_le_right _ _
    have hxabs : 5 ≤ x.natAbs := by
      have hc := Int.natAbs_of_nonneg (a := -x) (by omega)
      rw [Int.natAbs_neg] at hc
      omega
    have ph := twoStepHorizontalReach (C := outerDiamondCircuit) z x (by
      intro y hyl hyu
      rw [min_eq_right hxz] at hyl
      rw [max_eq_left hxz] at hyu
      apply not_mem_outerDiamondCircuit_of_not_mem_diamond_four
      apply not_mem_diamond_of_radius_lt
      have hy0 : y ≤ 0 := hyu.trans hx'
      have hnon : 0 ≤ -z.1 := by omega
      have hle : -z.1 ≤ -y := by omega
      have habs : z.1.natAbs ≤ y.natAbs := by
        have h := show (-z.1).natAbs ≤ (-y).natAbs by omega
        simpa using h
      omega)
    exact ph.trans (hfinish x hxabs)

/-- The actual radius-four separating loop certificate. -/
def outerDiamondGeometry : LoopGeometry 0 where
  circuit := outerDiamondCircuit
  enclosed := diamond 4
  exterior := (6, 6)
  target_mem := by norm_num [mem_diamond]
  circuit_subset := fun _ hz => mem_diamond_four_of_mem_outerDiamondCircuit hz
  exterior_not_mem := by norm_num [mem_diamond]
  exterior_not_circuit := by norm_num [outerDiamondCircuit]
  separates z := by
    constructor
    · intro hz
      by_cases hzc : z ∈ outerDiamondCircuit
      · exact Or.inl hzc
      · apply Or.inr
        intro hreach
        have he := mem_diamond_four_of_outside_reach hz hzc hreach
        norm_num [mem_diamond] at he
    · intro hz
      rcases hz with hzc | hnreach
      · exact mem_diamond_four_of_mem_outerDiamondCircuit hzc
      · by_contra hzD
        exact hnreach (reach_exterior_of_not_mem_diamond_four hzD)
  level := by intro z hz; simp
  circuit_ne := by simp [outerDiamondCircuit]

/-- An explicit full-plane unit-step height with nested levels zero, two, four. -/
def coneHeight (z : ℤ × ℤ) : ℤ :=
  4 - (z.1.natAbs : ℤ) - (z.2.natAbs : ℤ)

lemma abs_abs_add_one_sub (x : ℤ) : |(|x + 1| - |x|)| = 1 := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg (by omega : 0 ≤ x + 1), abs_of_nonneg hx]
    norm_num
  · by_cases hx' : x + 1 ≤ 0
    · rw [abs_of_nonpos hx', abs_of_nonpos (by omega : x ≤ 0)]
      norm_num
    · have hxeq : x = -1 := by omega
      subst x
      norm_num

theorem coneHeight_isHeight : IsHeight coneHeight := by
  intro z
  constructor
  · simp only [coneHeight, east, Int.natCast_natAbs]
    have heq : 4 - |z.1 + 1| - |z.2| - (4 - |z.1| - |z.2|) =
        -(|z.1 + 1| - |z.1|) := by ring
    rw [heq, abs_neg]
    exact abs_abs_add_one_sub z.1
  · simp only [coneHeight, north, Int.natCast_natAbs]
    have heq : 4 - |z.1| - |z.2 + 1| - (4 - |z.1| - |z.2|) =
        -(|z.2 + 1| - |z.2|) := by ring
    rw [heq, abs_neg]
    exact abs_abs_add_one_sub z.2

@[simp] lemma coneHeight_origin : coneHeight 0 = 4 := by norm_num [coneHeight]

lemma coneHeight_on_outerDiamondCircuit {z : ℤ × ℤ}
    (hz : z ∈ outerDiamondCircuit) : coneHeight z = 0 := by
  simp only [outerDiamondCircuit, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num [coneHeight]

lemma coneHeight_on_diamondCircuit {z : ℤ × ℤ}
    (hz : z ∈ diamondCircuit) : coneHeight z = 2 := by
  simp only [diamondCircuit, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [coneHeight]

lemma cone_outerDiamondCircuit_adjacency_free {z w : ℤ × ℤ}
    (hz : z ∈ outerDiamondCircuit) (hw : w ∈ outerDiamondCircuit) :
    ¬ ColoringAdjacent z w := by
  intro hzw
  have habs := (isHeight_iff_adjacent coneHeight).mp coneHeight_isHeight z w hzw
  rw [coneHeight_on_outerDiamondCircuit hz, coneHeight_on_outerDiamondCircuit hw] at habs
  norm_num at habs

lemma cone_middleDiamondCircuit_adjacency_free {z w : ℤ × ℤ}
    (hz : z ∈ diamondCircuit) (hw : w ∈ diamondCircuit) :
    ¬ ColoringAdjacent z w := by
  intro hzw
  have habs := (isHeight_iff_adjacent coneHeight).mp coneHeight_isHeight z w hzw
  rw [coneHeight_on_diamondCircuit hz, coneHeight_on_diamondCircuit hw] at habs
  norm_num at habs

/-- A signed cone gives both reflection orientations. -/
def signedConeHeight (s : ℤ) (z : ℤ × ℤ) : ℤ := s * coneHeight z

lemma signedConeHeight_isHeight {s : ℤ} (hs : s = 1 ∨ s = -1) :
    IsHeight (signedConeHeight s) := by
  rcases hs with rfl | rfl
  · change IsHeight (fun z => (1 : ℤ) * coneHeight z)
    simpa using coneHeight_isHeight
  · intro z
    have h := coneHeight_isHeight z
    constructor
    · have heq : signedConeHeight (-1) (east z) - signedConeHeight (-1) z =
          -(coneHeight (east z) - coneHeight z) := by
        simp only [signedConeHeight]
        ring
      rw [heq, abs_neg]
      exact h.1
    · have heq : signedConeHeight (-1) (north z) - signedConeHeight (-1) z =
          -(coneHeight (north z) - coneHeight z) := by
        simp only [signedConeHeight]
        ring
      rw [heq, abs_neg]
      exact h.2

lemma abs_signedConeHeight {s : ℤ} (hs : s = 1 ∨ s = -1) (z : ℤ × ℤ) :
    |signedConeHeight s z| = |coneHeight z| := by
  rcases hs with rfl | rfl <;> simp [signedConeHeight]


/-- Maximum-domain selection needs no pairwise-nesting premise when one
eligibile domain contains every eligible domain. -/
lemma outermostEssentialGeometry?_enclosed_eq_of_maximum {h : ℤ × ℤ → ℤ}
    {G : Finset (LoopGeometry 0)} {parent : EssentialLoopDatum h 0}
    {θ γ : LoopGeometry 0}
    (hθ : θ ∈ essentialChildren G parent)
    (hmax : ∀ δ ∈ essentialChildren G parent, δ.enclosed ⊆ θ.enclosed)
    (hγ : outermostEssentialGeometry? G parent = some γ) :
    γ.enclosed = θ.enclosed := by
  unfold outermostEssentialGeometry? at hγ
  split at hγ
  · rename_i hC
    have hspec := Classical.choose_spec ((essentialChildren G parent).exists_max_image
      (fun δ => δ.enclosed.card) hC)
    simp only [Option.some.injEq] at hγ
    subst γ
    exact Finset.eq_of_subset_of_card_le (hmax _ hspec.1) (hspec.2 θ hθ)
  · contradiction

lemma genuineOutermostEssentialGeometry?_enclosed_eq_of_maximum {h : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h 0} {θ γ : LoopGeometry 0}
    (hθ : EssentialChildGeometry θ parent)
    (hmax : ∀ δ : LoopGeometry 0, EssentialChildGeometry δ parent →
      δ.enclosed ⊆ θ.enclosed)
    (hγ : genuineOutermostEssentialGeometry? parent = some γ) :
    γ.enclosed = θ.enclosed := by
  obtain ⟨ε, hε, hdom⟩ := completeEssentialChildren_domainExhaustive parent θ hθ
  rw [hdom]
  exact outermostEssentialGeometry?_enclosed_eq_of_maximum hε (by
    intro δ hδ
    rw [← hdom]
    exact hmax δ (essentialChildGeometry_of_mem_completeEssentialChildren
      (mem_essentialChildren.mp hδ).1)) hγ

/-- The radius-four parent at signed height zero. -/
def signedConeParent (s : ℤ) (hs : s = 1 ∨ s = -1) :
    EssentialLoopDatum (signedConeHeight s) 0 where
  certificate := outerDiamondGeometry.recertify (signedConeHeight s) (by
    intro z hz
    rw [signedConeHeight, coneHeight_on_outerDiamondCircuit hz]
    norm_num)
  height := 0
  exact_level := by
    intro z hz
    rw [signedConeHeight, coneHeight_on_outerDiamondCircuit hz]
    norm_num

@[simp] lemma signedConeParent_height (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (signedConeParent s hs).height = 0 := rfl

@[simp] lemma signedConeParent_enclosed (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (signedConeParent s hs).certificate.enclosed = diamond 4 := rfl

lemma middle_child_signed (s : ℤ) (hs : s = 1 ∨ s = -1) :
    EssentialChildGeometry diamondParentGeometry (signedConeParent s hs) := by
  have hlevel : ∀ z ∈ diamondCircuit, signedConeHeight s z = 2 * s := by
    intro z hz
    rw [signedConeHeight, coneHeight_on_diamondCircuit hz]
    ring
  have hc : circuitHeight diamondParentGeometry (signedConeHeight s) = 2 * s :=
    hlevel _ (List.head_mem _)
  refine ⟨diamond_mono (by omega), ?_, ?_⟩
  · change |circuitHeight diamondParentGeometry (signedConeHeight s) - 0| = 2
    rw [hc]
    rcases hs with rfl | rfl <;> norm_num
  · intro z hz
    change z ∈ diamondCircuit at hz
    exact (hlevel z hz).trans hc.symm

lemma centre_child_signed {s : ℤ} (hs : s = 1 ∨ s = -1)
    (mid : EssentialLoopDatum (signedConeHeight s) 0)
    (hmiddle : mid.height = 2 * s) (hdom : mid.certificate.enclosed = diamond 2) :
    EssentialChildGeometry diamondCentreGeometry mid := by
  have hc : circuitHeight diamondCentreGeometry (signedConeHeight s) = 4 * s := by
    change signedConeHeight s 0 = 4 * s
    simp [signedConeHeight]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [diamondCentreGeometry, Finset.mem_singleton] at hz
    subst z
    rw [hdom]
    norm_num [mem_diamond]
  · change |circuitHeight diamondCentreGeometry (signedConeHeight s) - mid.height| = 2
    rw [hc, hmiddle]
    rcases hs with rfl | rfl <;> norm_num
  · intro z hz
    simp only [diamondCentreGeometry, List.mem_singleton] at hz
    subst z
    change signedConeHeight s 0 = circuitHeight diamondCentreGeometry (signedConeHeight s)
    rw [hc]
    simp [signedConeHeight]
    ring

lemma mem_diamondCircuit_of_abs_two_of_mem_four {z : ℤ × ℤ}
    (hz : z ∈ diamond 4) (habs : |coneHeight z| = 2) : z ∈ diamondCircuit := by
  have hrle : z.1.natAbs + z.2.natAbs ≤ 4 := mem_diamond_iff_radius.mp hz
  have hnonneg : 0 ≤ coneHeight z := by
    dsimp [coneHeight]
    omega
  rw [abs_of_nonneg hnonneg] at habs
  have hr : z.1.natAbs + z.2.natAbs = 2 := by
    dsimp [coneHeight] at habs
    omega
  rcases z with ⟨x, y⟩
  have hxl : -2 ≤ x := by omega
  have hxu : x ≤ 2 := by omega
  have hyl : -2 ≤ y := by omega
  have hyu : y ≤ 2 := by omega
  interval_cases x <;> interval_cases y <;> norm_num [diamondCircuit] at *

lemma first_eligible_circuit_mem_middle {s : ℤ} (hs : s = 1 ∨ s = -1)
    {δ : LoopGeometry 0} (hδ : EssentialChildGeometry δ (signedConeParent s hs))
    {z : ℤ × ℤ} (hz : z ∈ δ.circuit) : z ∈ diamondCircuit := by
  apply mem_diamondCircuit_of_abs_two_of_mem_four (hδ.1 (δ.circuit_subset z hz))
  have htwo := hδ.2.1
  change |circuitHeight δ (signedConeHeight s) - 0| = 2 at htwo
  have hconst := hδ.2.2 z hz
  calc
    |coneHeight z| = |signedConeHeight s z| := (abs_signedConeHeight hs z).symm
    _ = |circuitHeight δ (signedConeHeight s)| := congrArg abs hconst
    _ = 2 := by simpa using htwo

/-- Interior points of the radius-two diamond reach the origin without
encountering its complete boundary. -/
lemma reach_origin_of_mem_diamond_two_not_circuit {z : ℤ × ℤ}
    (hz : z ∈ diamond 2) (hzc : z ∉ diamondCircuit) :
    Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) z 0 := by
  rcases inner_diamond_cases hz with rfl | hcross | hcirc
  · exact Relation.ReflTransGen.refl
  · simp only [unitCross, Finset.mem_insert, Finset.mem_singleton] at hcross
    rcases hcross with rfl | rfl | rfl | rfl
    · exact Relation.ReflTransGen.single ⟨Or.inr (Or.inl rfl), by decide, by decide⟩
    · exact Relation.ReflTransGen.single ⟨Or.inl rfl, by decide, by decide⟩
    · exact Relation.ReflTransGen.single ⟨Or.inr (Or.inr (Or.inr rfl)), by decide, by decide⟩
    · exact Relation.ReflTransGen.single ⟨Or.inr (Or.inr (Or.inl rfl)), by decide, by decide⟩
  · exact (hzc hcirc).elim

private lemma avoiding_diamondCircuit_to_subcircuit {δ : LoopGeometry 0}
    (hc : ∀ z ∈ δ.circuit, z ∈ diamondCircuit) {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) z w) :
    Relation.ReflTransGen (AvoidingColoringStep δ.circuit) z w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih =>
      apply ih.tail
      refine ⟨hbc.1, ?_, ?_⟩
      · intro hzδ
        exact hbc.2.1 (hc _ hzδ)
      · intro hwδ
        exact hbc.2.2 (hc _ hwδ)

lemma exists_adjacent_outside_diamond_two_of_mem_circuit {z : ℤ × ℤ}
    (hz : z ∈ diamondCircuit) :
    ∃ w : ℤ × ℤ, w ∉ diamond 2 ∧ ColoringAdjacent w z := by
  simp only [diamondCircuit, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0, -3), by norm_num [mem_diamond], by norm_num [ColoringAdjacent, east, north]⟩
  · exact ⟨(1, -2), by norm_num [mem_diamond], by norm_num [ColoringAdjacent, east, north]⟩
  · exact ⟨(3, 0), by norm_num [mem_diamond], by norm_num [ColoringAdjacent, east, north]⟩
  · exact ⟨(1, 2), by norm_num [mem_diamond], by norm_num [ColoringAdjacent, east, north]⟩
  · exact ⟨(0, 3), by norm_num [mem_diamond], by norm_num [ColoringAdjacent, east, north]⟩
  · exact ⟨(-1, 2), by norm_num [mem_diamond], by norm_num [ColoringAdjacent, east, north]⟩
  · exact ⟨(-3, 0), by norm_num [mem_diamond], by norm_num [ColoringAdjacent, east, north]⟩
  · exact ⟨(-1, -2), by norm_num [mem_diamond], by norm_num [ColoringAdjacent, east, north]⟩

/-- Every eligible first-child domain is contained in the middle diamond. -/
lemma first_eligible_enclosed_subset {s : ℤ} (hs : s = 1 ∨ s = -1)
    {δ : LoopGeometry 0} (hδ : EssentialChildGeometry δ (signedConeParent s hs)) :
    δ.enclosed ⊆ diamond 2 := by
  have hc : ∀ z ∈ δ.circuit, z ∈ diamondCircuit := fun z hz =>
    first_eligible_circuit_mem_middle hs hδ hz
  have hno_interior_exterior : δ.exterior ∉ diamond 2 ∨ δ.exterior ∈ diamondCircuit := by
    by_cases hec : δ.exterior ∈ diamondCircuit
    · exact Or.inr hec
    · apply Or.inl
      intro he
      have hp := twoStepAvoidingReach_symm
        (avoiding_diamondCircuit_to_subcircuit hc
          (reach_origin_of_mem_diamond_two_not_circuit he hec))
      have htarget := (δ.separates 0).mp δ.target_mem
      rcases htarget with h0 | hn
      · have hc0 := hc 0 h0
        norm_num [diamondCircuit, Prod.ext_iff] at hc0
      · exact hn hp
  have hreach (z : ℤ × ℤ) (hzD : z ∉ diamond 2) :
      Relation.ReflTransGen (AvoidingColoringStep δ.circuit) z δ.exterior := by
    have h₁ := avoiding_diamondCircuit_to_subcircuit hc
      (reach_exterior_of_not_mem_diamond_two hzD)
    by_cases he : δ.exterior ∉ diamond 2
    · have h₂ := twoStepAvoidingReach_symm
        (avoiding_diamondCircuit_to_subcircuit hc
          (reach_exterior_of_not_mem_diamond_two he))
      exact h₁.trans h₂
    · have heD : δ.exterior ∈ diamond 2 := by simpa using he
      have hec : δ.exterior ∈ diamondCircuit := hno_interior_exterior.resolve_left he
      obtain ⟨w, hwD, hwadj⟩ := exists_adjacent_outside_diamond_two_of_mem_circuit hec
      have h₂ := twoStepAvoidingReach_symm
        (avoiding_diamondCircuit_to_subcircuit hc
          (reach_exterior_of_not_mem_diamond_two hwD))
      have hstep : AvoidingColoringStep δ.circuit w δ.exterior := by
        refine ⟨hwadj, ?_, δ.exterior_not_circuit⟩
        intro hw
        exact hwD (mem_circuit_of_mem_unitCross_add (hc w hw))
      exact (h₁.trans h₂).tail hstep
  intro z hz
  by_contra hzD
  have hn := ((δ.separates z).mp hz).resolve_left (by
    intro hzc
    exact hzD (mem_circuit_of_mem_unitCross_add (hc z hzc)))
  exact hn (hreach z hzD)

/-- An eligible grandchild of any middle parent can only use the origin. -/
lemma second_eligible_circuit_eq_zero {s : ℤ} (hs : s = 1 ∨ s = -1)
    {mid : EssentialLoopDatum (signedConeHeight s) 0}
    (hmiddle : mid.height = 2 * s) (hdom : mid.certificate.enclosed = diamond 2)
    {δ : LoopGeometry 0} (hδ : EssentialChildGeometry δ mid)
    {z : ℤ × ℤ} (hz : z ∈ δ.circuit) : z = 0 := by
  have hz2 : z ∈ diamond 2 := by
    rw [← hdom]
    exact hδ.1 (δ.circuit_subset z hz)
  have hr : z.1.natAbs + z.2.natAbs ≤ 2 := mem_diamond_iff_radius.mp hz2
  have htwo := hδ.2.1
  rw [hmiddle] at htwo
  have hconst := hδ.2.2 z hz
  rcases hs with rfl | rfl
  · simp only [mul_one] at hmiddle htwo
    simp only [signedConeHeight, one_mul] at hconst
    rw [← hconst] at htwo
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 2)).mp htwo with hup | hdown
    · have hr0 : z.1.natAbs + z.2.natAbs = 0 := by
        dsimp [coneHeight] at hup
        omega
      apply Prod.ext <;> dsimp <;> omega
    · dsimp [coneHeight] at hdown
      omega
  · norm_num at htwo
    simp only [signedConeHeight, neg_one_mul] at hconst
    rw [← hconst] at htwo
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 2)).mp htwo with hup | hdown
    · dsimp [coneHeight] at hup
      omega
    · have hr0 : z.1.natAbs + z.2.natAbs = 0 := by
        dsimp [coneHeight] at hdown
        omega
      apply Prod.ext <;> dsimp <;> omega

lemma second_eligible_enclosed_singleton {s : ℤ} (hs : s = 1 ∨ s = -1)
    {mid : EssentialLoopDatum (signedConeHeight s) 0}
    (hmiddle : mid.height = 2 * s) (hdom : mid.certificate.enclosed = diamond 2)
    {δ : LoopGeometry 0} (hδ : EssentialChildGeometry δ mid) :
    δ.enclosed = {0} := by
  have hall : ∀ z ∈ δ.circuit, z = 0 := fun z hz =>
    second_eligible_circuit_eq_zero hs hmiddle hdom hδ hz
  have hzero : (0 : ℤ × ℤ) ∈ δ.circuit := by
    have hm := List.head_mem δ.circuit_ne
    have heq := hall _ hm
    rw [heq] at hm
    exact hm
  exact enclosed_singleton_of_circuit_origin δ hzero hall


lemma first_selected_enclosed_middle {s : ℤ} (hs : s = 1 ∨ s = -1)
    {γ : LoopGeometry 0}
    (hγ : genuineOutermostEssentialGeometry? (signedConeParent s hs) = some γ) :
    γ.enclosed = diamond 2 :=
  genuineOutermostEssentialGeometry?_enclosed_eq_of_maximum
    (middle_child_signed s hs) (fun _ hδ => first_eligible_enclosed_subset hs hδ) hγ

lemma first_selected_height {s : ℤ} (hs : s = 1 ∨ s = -1)
    {γ : LoopGeometry 0}
    (hγ : genuineOutermostEssentialGeometry? (signedConeParent s hs) = some γ) :
    circuitHeight γ (signedConeHeight s) = 2 * s := by
  have hδ := genuineOutermostEssentialGeometry?_eligible hγ
  have hz := first_eligible_circuit_mem_middle hs hδ (List.head_mem γ.circuit_ne)
  change signedConeHeight s (γ.circuit.head γ.circuit_ne) = 2 * s
  rw [signedConeHeight, coneHeight_on_diamondCircuit hz]
  ring

lemma second_selected_height {s : ℤ} (hs : s = 1 ∨ s = -1)
    {mid : EssentialLoopDatum (signedConeHeight s) 0}
    (hmiddle : mid.height = 2 * s) (hdom : mid.certificate.enclosed = diamond 2)
    {δ : LoopGeometry 0} (hδ : genuineOutermostEssentialGeometry? mid = some δ) :
    circuitHeight δ (signedConeHeight s) = 4 * s := by
  have he := genuineOutermostEssentialGeometry?_eligible hδ
  have hz := second_eligible_circuit_eq_zero hs hmiddle hdom he (List.head_mem δ.circuit_ne)
  change signedConeHeight s (δ.circuit.head δ.circuit_ne) = 4 * s
  rw [hz]
  simp [signedConeHeight]
  ring

/-- The literal domain-complete recursion has a genuinely nonconstant prefix of
length two for both signs. -/
theorem signedCone_genuineEssentialTrace_two (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ child grandchild : EssentialLoopDatum (signedConeHeight s) 0,
      genuineEssentialTrace 2 (signedConeParent s hs) = [child, grandchild] ∧
      child.certificate.enclosed = diamond 2 ∧
      grandchild.certificate.enclosed = {0} ∧
      child.height = 2 * s ∧ grandchild.height = 4 * s := by
  cases hfirst : genuineOutermostEssentialGeometry? (signedConeParent s hs) with
  | none =>
      have hno := (genuineOutermostEssentialGeometry?_none_iff
        (signedConeParent s hs)).mp hfirst
      exact (hno diamondParentGeometry (middle_child_signed s hs)).elim
  | some γ =>
      have hγ := genuineOutermostEssentialGeometry?_eligible hfirst
      let child := EssentialLoopDatum.ofGeometry γ (signedConeParent s hs) hγ
      have hchildHeight : child.height = 2 * s := first_selected_height hs hfirst
      have hchildDom : child.certificate.enclosed = diamond 2 :=
        first_selected_enclosed_middle hs hfirst
      cases hsecond : genuineOutermostEssentialGeometry? child with
      | none =>
          have hno := (genuineOutermostEssentialGeometry?_none_iff child).mp hsecond
          exact (hno diamondCentreGeometry
            (centre_child_signed hs child hchildHeight hchildDom)).elim
      | some δ =>
          have hδ := genuineOutermostEssentialGeometry?_eligible hsecond
          let grandchild := EssentialLoopDatum.ofGeometry δ child hδ
          have hgrandHeight : grandchild.height = 4 * s :=
            second_selected_height hs hchildHeight hchildDom hsecond
          have hgrandDom : grandchild.certificate.enclosed = {0} :=
            second_eligible_enclosed_singleton hs hchildHeight hchildDom hδ
          refine ⟨child, grandchild, ?_, hchildDom, hgrandDom, hchildHeight, hgrandHeight⟩
          rw [genuineEssentialTrace_eq_cons (fuel := 1) hfirst]
          rw [genuineEssentialTrace_eq_cons (fuel := 0) hsecond,
            genuineEssentialTrace_zero]

@[simp] theorem signedCone_genuineDomainTrace_two (s : ℤ) (hs : s = 1 ∨ s = -1) :
    genuineDomainTrace 2 (signedConeParent s hs) = [diamond 2, {0}] := by
  obtain ⟨child, grandchild, ht, hcd, hgd, _⟩ := signedCone_genuineEssentialTrace_two s hs
  unfold genuineDomainTrace
  rw [ht]
  simp [essentialDomains, hcd, hgd]

lemma singleton_ssubset_diamond_two :
    ({0} : Finset (ℤ × ℤ)) ⊂ diamond 2 := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_singleton] at hz
    subst z
    norm_num [mem_diamond]
  · intro heq
    have hm : ((1, 0) : ℤ × ℤ) ∈ diamond 2 := by norm_num [mem_diamond]
    rw [← heq] at hm
    norm_num at hm

/-- No strict dyadic-loss claim is smuggled into the geometric two-step result:
both selected domains have enclosed exponent zero at the origin. -/
lemma enclosedDyadicExponent_diamond_two :
    enclosedDyadicExponent (diamond 2) 0 = 0 := by
  unfold enclosedDyadicExponent
  apply Nat.findGreatest_eq_zero_iff.mpr
  intro n hn _hncard hsub
  have hp : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hpZ : (2 : ℤ) ≤ (2 : ℤ) ^ n := by exact_mod_cast hp
  have hz : ((2, 2) : ℤ × ℤ) ∈ vertexBox 0 (2 ^ n) := by
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
    norm_num [Nat.cast_pow]
    omega
  have hz' := hsub hz
  norm_num [mem_diamond] at hz'

lemma enclosedDyadicExponent_singleton_zero :
    enclosedDyadicExponent ({0} : Finset (ℤ × ℤ)) 0 = 0 := by
  unfold enclosedDyadicExponent
  apply Nat.findGreatest_eq_zero_iff.mpr
  intro n hn _hncard hsub
  have hp : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hpZ : (2 : ℤ) ≤ (2 : ℤ) ^ n := by exact_mod_cast hp
  have hz : ((-2, 0) : ℤ × ℤ) ∈ vertexBox 0 (2 ^ n) := by
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
    norm_num [Nat.cast_pow]
    omega
  have hz' := hsub hz
  norm_num at hz'


/-- The two reflection orientations as a finite sample.  This is an actual
unit-step-height sample, not a sampled fair bit substituted for a height. -/
def twoStepSign (b : Bool) : ℤ := if b then 1 else -1

lemma twoStepSign_mem (b : Bool) : twoStepSign b = 1 ∨ twoStepSign b = -1 := by
  cases b <;> simp [twoStepSign]

def twoStepHeight (b : Bool) : ℤ × ℤ → ℤ := signedConeHeight (twoStepSign b)

lemma twoStepHeight_isHeight (b : Bool) : IsHeight (twoStepHeight b) :=
  signedConeHeight_isHeight (twoStepSign_mem b)

/-- Negation is the Ray--Spinka reflection about the initial level zero. -/
lemma twoStepHeight_reflected (b : Bool) :
    twoStepHeight (Equiv.boolNot b) = -twoStepHeight b := by
  funext z
  cases b <;> simp [twoStepHeight, twoStepSign, signedConeHeight]

def twoStepParent (b : Bool) : EssentialLoopDatum (twoStepHeight b) 0 :=
  signedConeParent (twoStepSign b) (twoStepSign_mem b)

/-- The first and second entries of the literal genuine two-step trace. -/
noncomputable def twoStepFirst (b : Bool) : EssentialLoopDatum (twoStepHeight b) 0 :=
  (genuineEssentialTrace 2 (twoStepParent b)).headD (twoStepParent b)

noncomputable def twoStepSecond (b : Bool) : EssentialLoopDatum (twoStepHeight b) 0 :=
  ((genuineEssentialTrace 2 (twoStepParent b)).tail).headD (twoStepFirst b)

theorem twoStep_genuineEssentialTrace (b : Bool) :
    genuineEssentialTrace 2 (twoStepParent b) = [twoStepFirst b, twoStepSecond b] := by
  obtain ⟨child, grandchild, ht, _⟩ :=
    signedCone_genuineEssentialTrace_two (twoStepSign b) (twoStepSign_mem b)
  have hf : twoStepFirst b = child := by simp [twoStepFirst, twoStepParent, twoStepHeight, ht]
  have hg : twoStepSecond b = grandchild := by
    simp [twoStepSecond, twoStepFirst, twoStepParent, twoStepHeight, ht]
  simpa [twoStepParent, twoStepHeight, hf, hg] using ht

theorem twoStep_children_spec (b : Bool) :
    (twoStepFirst b).certificate.enclosed = diamond 2 ∧
      (twoStepSecond b).certificate.enclosed = {0} ∧
      (twoStepFirst b).height = 2 * twoStepSign b ∧
      (twoStepSecond b).height = 4 * twoStepSign b := by
  obtain ⟨child, grandchild, ht, hcd, hgd, hch, hgh⟩ :=
    signedCone_genuineEssentialTrace_two (twoStepSign b) (twoStepSign_mem b)
  have hf : twoStepFirst b = child := by simp [twoStepFirst, twoStepParent, twoStepHeight, ht]
  have hg : twoStepSecond b = grandchild := by
    simp [twoStepSecond, twoStepFirst, twoStepParent, twoStepHeight, ht]
  exact ⟨by simpa [twoStepHeight, hf] using hcd,
    by simpa [twoStepHeight, hg] using hgd,
    by simpa [twoStepHeight, hf] using hch,
    by simpa [twoStepHeight, hg] using hgh⟩

/-- The full explored domain history, including both strict domain changes. -/
def twoStepGenuineHistory (B : Finset (ℤ × ℤ)) (b : Bool) : EssentialHistory B where
  domains := genuineDomainTrace 2 (twoStepParent b)
  nested := genuineDomainTrace_nested 2 (twoStepParent b)

lemma twoStepGenuineHistory_domains (B : Finset (ℤ × ℤ)) (b : Bool) :
    (twoStepGenuineHistory B b).domains = [diamond 2, {0}] := by
  exact signedCone_genuineDomainTrace_two (twoStepSign b) (twoStepSign_mem b)

lemma twoStepGenuineHistory_reflected (B : Finset (ℤ × ℤ)) (b : Bool) :
    twoStepGenuineHistory B (Equiv.boolNot b) = twoStepGenuineHistory B b := by
  apply EssentialHistory.ext
  rw [twoStepGenuineHistory_domains, twoStepGenuineHistory_domains]

/-- Actual essential signs of the first and second transitions. -/
def twoStepFirstSign (b : Bool) : Bool :=
  essentialIncrementSign (twoStepParent b) (twoStepFirst b)

def twoStepSecondSign (b : Bool) : Bool :=
  essentialIncrementSign (twoStepFirst b) (twoStepSecond b)

lemma twoStepFirstSign_value (b : Bool) :
    twoStepFirstSign b = decide (0 < 2 * twoStepSign b) := by
  have hc := twoStep_children_spec b
  change decide (0 < (twoStepFirst b).height - (twoStepParent b).height) = _
  rw [hc.2.2.1]
  change decide (0 < 2 * twoStepSign b - 0) = _
  rw [sub_zero]

lemma twoStepSecondSign_value (b : Bool) :
    twoStepSecondSign b = decide (0 < 2 * twoStepSign b) := by
  have hc := twoStep_children_spec b
  change decide (0 < (twoStepSecond b).height - (twoStepFirst b).height) = _
  rw [hc.2.2.2, hc.2.2.1]
  congr 2
  ring

lemma twoStepFirstSign_reflected (b : Bool) :
    twoStepFirstSign (Equiv.boolNot b) = !twoStepFirstSign b := by
  rw [twoStepFirstSign_value, twoStepFirstSign_value]
  cases b <;> norm_num [twoStepSign]

lemma twoStepSecondSign_reflected (b : Bool) :
    twoStepSecondSign (Equiv.boolNot b) = !twoStepSecondSign b := by
  rw [twoStepSecondSign_value, twoStepSecondSign_value]
  cases b <;> norm_num [twoStepSign]

/-- Both actual transitions have the same sign for each cone.  We deliberately
do not assert independence between the two signs. -/
lemma twoStepSecondSign_eq_first (b : Bool) :
    twoStepSecondSign b = twoStepFirstSign b := by
  rw [twoStepSecondSign_value, twoStepFirstSign_value]

/-- Conditional on the entire nonconstant two-domain history, the first
actual essential increment sign is fair on the two-height uniform sample. -/
theorem twoStep_genuine_first_history_factorization
    (B : Finset (ℤ × ℤ)) (G : EssentialHistory B → ℝ) (F : Bool → ℝ) :
    (𝔼 b : Bool, G (twoStepGenuineHistory B b) * F (twoStepFirstSign b)) =
      (𝔼 b : Bool, G (twoStepGenuineHistory B b)) * ((F false + F true) / 2) := by
  exact expect_history_mul_sign_of_equiv Equiv.boolNot
    (twoStepGenuineHistory B) twoStepFirstSign
    (twoStepGenuineHistory_reflected B) twoStepFirstSign_reflected G F

/-- The same factorization for the actual second transition. -/
theorem twoStep_genuine_second_history_factorization
    (B : Finset (ℤ × ℤ)) (G : EssentialHistory B → ℝ) (F : Bool → ℝ) :
    (𝔼 b : Bool, G (twoStepGenuineHistory B b) * F (twoStepSecondSign b)) =
      (𝔼 b : Bool, G (twoStepGenuineHistory B b)) * ((F false + F true) / 2) := by
  exact expect_history_mul_sign_of_equiv Equiv.boolNot
    (twoStepGenuineHistory B) twoStepSecondSign
    (twoStepGenuineHistory_reflected B) twoStepSecondSign_reflected G F

/-- A normalized finite measure on the two actual height configurations. -/
def twoStepUniformLaw : PMF Bool := PMF.uniformOfFintype Bool

theorem twoStepUniformLaw_first_history_factorization
    (B : Finset (ℤ × ℤ)) (G : EssentialHistory B → ℝ) (F : Bool → ℝ) :
    (Coupling.expect twoStepUniformLaw fun b =>
      G (twoStepGenuineHistory B b) * F (twoStepFirstSign b)) =
      (Coupling.expect twoStepUniformLaw fun b => G (twoStepGenuineHistory B b)) *
        ((F false + F true) / 2) := by
  simpa only [twoStepUniformLaw, expect_uniformOfFintype] using
    twoStep_genuine_first_history_factorization B G F

theorem twoStepUniformLaw_second_history_factorization
    (B : Finset (ℤ × ℤ)) (G : EssentialHistory B → ℝ) (F : Bool → ℝ) :
    (Coupling.expect twoStepUniformLaw fun b =>
      G (twoStepGenuineHistory B b) * F (twoStepSecondSign b)) =
      (Coupling.expect twoStepUniformLaw fun b => G (twoStepGenuineHistory B b)) *
        ((F false + F true) / 2) := by
  simpa only [twoStepUniformLaw, expect_uniformOfFintype] using
    twoStep_genuine_second_history_factorization B G F

end
end SquareIce.RaySpinka
