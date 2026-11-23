import SquareIce.Probability.RaySpinkaTwoStepScale

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-!
# Positive loss at the second genuine outermost child

The radius-four signed cone has genuine domain trace `[diamond 2, {0}]` and
successive scale losses `1,0`. This file uses the different radius-six cone
`z ↦ 6 - |z₁| - |z₂|`. Its genuine domain trace starts with
`[diamond 4, diamond 2]`, hence its two successive losses are `0,1`. In
particular, the second actual outermost child has positive loss, rather than
only the total old-parent/terminal comparison being positive.

The geometric proof uses complete Manhattan-boundary circuits and the actual
`genuineOutermostEssentialGeometry?` recursion. No non-unit-step height,
non-nested rectangular circuit, or manually supplied chain is used.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka
open FiniteColoringModel SquareIce LoopGeometry
noncomputable section

local instance secondChildPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Manhattan distance to the origin, as a natural number. -/
def latticeRadius (z : ℤ × ℤ) : ℕ := z.1.natAbs + z.2.natAbs

lemma mem_diamond_iff_latticeRadius {n : ℕ} {z : ℤ × ℤ} :
    z ∈ diamond n ↔ latticeRadius z ≤ n := mem_diamond_iff_radius

private lemma secondChildColoringAdjacent_symm {z w : ℤ × ℤ}
    (h : ColoringAdjacent z w) : ColoringAdjacent w z := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

private lemma secondChildAvoidingReach_symm {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) w z := by
  induction h with
  | refl => exact .refl
  | tail hzw hxy ih =>
      exact Relation.ReflTransGen.head
        ⟨secondChildColoringAdjacent_symm hxy.1, hxy.2.2, hxy.2.1⟩ ih

/-- Avoidance of a larger list implies avoidance of every subcircuit. -/
private lemma avoidingReach_of_circuit_subset {C D : List (ℤ × ℤ)}
    (hDC : ∀ z ∈ D, z ∈ C) {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep D) z w := by
  induction h with
  | refl => exact .refl
  | tail hab hbc ih =>
      apply ih.tail
      exact ⟨hbc.1, fun hz => hbc.2.1 (hDC _ hz),
        fun hw => hbc.2.2 (hDC _ hw)⟩

/-- A nonzero lattice point has an inward neighbour whose radius drops by one. -/
lemma exists_adjacent_toOrigin_of_ne_zero {z : ℤ × ℤ} (hz : z ≠ 0) :
    ∃ w, ColoringAdjacent z w ∧ latticeRadius w + 1 = latticeRadius z := by
  rcases z with ⟨x, y⟩
  by_cases hxpos : 0 < x
  · refine ⟨(x - 1, y), Or.inr (Or.inl (by simp [east])), ?_⟩
    simp only [latticeRadius]
    omega
  by_cases hxneg : x < 0
  · refine ⟨(x + 1, y), Or.inl (by simp [east]), ?_⟩
    simp only [latticeRadius]
    omega
  have hx : x = 0 := by omega
  subst x
  by_cases hypos : 0 < y
  · refine ⟨(0, y - 1), Or.inr (Or.inr (Or.inr (by simp [north]))), ?_⟩
    simp only [latticeRadius]
    omega
  by_cases hyneg : y < 0
  · refine ⟨(0, y + 1), Or.inr (Or.inr (Or.inl (by simp [north]))), ?_⟩
    simp only [latticeRadius]
    omega
  have hy : y = 0 := by omega
  subst y
  exact (hz rfl).elim

/-- Every lattice point has an outward neighbour whose radius grows by one. -/
lemma exists_adjacent_fromOrigin (z : ℤ × ℤ) :
    ∃ w, ColoringAdjacent z w ∧ latticeRadius z + 1 = latticeRadius w := by
  rcases z with ⟨x, y⟩
  by_cases hx : 0 ≤ x
  · refine ⟨(x + 1, y), Or.inl rfl, ?_⟩
    simp only [latticeRadius, east]
    omega
  · have hx' : x < 0 := by omega
    refine ⟨(x - 1, y), Or.inr (Or.inl (by simp [east])), ?_⟩
    simp only [latticeRadius, east]
    omega

/-- The complete radius-four Manhattan boundary, characterized without
re-enumerating its vertices. -/
lemma mem_outerDiamondCircuit_iff_latticeRadius {z : ℤ × ℤ} :
    z ∈ outerDiamondCircuit ↔ latticeRadius z = 4 := by
  constructor
  · intro hz
    simp only [outerDiamondCircuit, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> norm_num [latticeRadius]
  · intro hr
    rcases z with ⟨x, y⟩
    change x.natAbs + y.natAbs = 4 at hr
    have hx : x.natAbs ≤ 4 := by omega
    have hy : y.natAbs ≤ 4 := by omega
    have hxlo : -4 ≤ x := by omega
    have hxhi : x ≤ 4 := by omega
    have hylo : -4 ≤ y := by omega
    have hyhi : y ≤ 4 := by omega
    interval_cases x <;> interval_cases y <;>
      norm_num [outerDiamondCircuit] at *

/-- The complete radius-two Manhattan boundary, characterized by its radius. -/
lemma mem_diamondCircuit_iff_latticeRadius {z : ℤ × ℤ} :
    z ∈ diamondCircuit ↔ latticeRadius z = 2 := by
  constructor
  · intro hz
    simp only [diamondCircuit, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [latticeRadius]
  · intro hr
    rcases z with ⟨x, y⟩
    change x.natAbs + y.natAbs = 2 at hr
    have hx : x.natAbs ≤ 2 := by omega
    have hy : y.natAbs ≤ 2 := by omega
    have hxlo : -2 ≤ x := by omega
    have hxhi : x <= 2 := by omega
    have hylo : -2 ≤ y := by omega
    have hyhi : y ≤ 2 := by omega
    interval_cases x <;> interval_cases y <;>
      norm_num [diamondCircuit] at *

/-- Inward motion reaches the origin while staying below the initial radius. -/
lemma reach_origin_avoiding_outer_of_radius_lt {z : ℤ × ℤ}
    (hz : latticeRadius z < 4) :
    Relation.ReflTransGen (AvoidingColoringStep outerDiamondCircuit) z 0 := by
  induction hr : latticeRadius z using Nat.strong_induction_on generalizing z with
  | h r ih =>
      by_cases hz0 : z = 0
      · subst z
        exact Relation.ReflTransGen.refl
      obtain ⟨w, hzw, hrw⟩ := exists_adjacent_toOrigin_of_ne_zero hz0
      have hrwlt : latticeRadius w < 4 := by omega
      have hznot : z ∉ outerDiamondCircuit := by
        rw [mem_outerDiamondCircuit_iff_latticeRadius]
        omega
      have hwnot : w ∉ outerDiamondCircuit := by
        rw [mem_outerDiamondCircuit_iff_latticeRadius]
        omega
      apply Relation.ReflTransGen.head ⟨hzw, hznot, hwnot⟩
      exact ih (latticeRadius w) (by omega) hrwlt rfl

/-- Every interior point of the radius-four diamond reaches the origin without
meeting its complete boundary. -/
lemma reach_origin_of_mem_diamond_four_not_circuit {z : ℤ × ℤ}
    (hz : z ∈ diamond 4) (hzc : z ∉ outerDiamondCircuit) :
    Relation.ReflTransGen (AvoidingColoringStep outerDiamondCircuit) z 0 := by
  apply reach_origin_avoiding_outer_of_radius_lt
  have hr := mem_diamond_iff_latticeRadius.mp hz
  rw [mem_outerDiamondCircuit_iff_latticeRadius] at hzc
  omega

/-- Every boundary point of the radius-four diamond has an adjacent point
immediately outside that diamond. -/
lemma exists_adjacent_outside_diamond_four_of_mem_outerCircuit {z : ℤ × ℤ}
    (hz : z ∈ outerDiamondCircuit) :
    ∃ w, w ∉ diamond 4 ∧ ColoringAdjacent w z := by
  obtain ⟨w, hzw, hr⟩ := exists_adjacent_fromOrigin z
  refine ⟨w, ?_, secondChildColoringAdjacent_symm hzw⟩
  rw [mem_outerDiamondCircuit_iff_latticeRadius] at hz
  rw [mem_diamond_iff_latticeRadius]
  omega

/-- The complete radius-six circuit, represented as a finite filtered list. -/
def outerSixCircuit : List (ℤ × ℤ) :=
  ((diamond 6).filter fun z => latticeRadius z = 6).toList

lemma mem_outerSixCircuit_iff_latticeRadius {z : ℤ × ℤ} :
    z ∈ outerSixCircuit ↔ latticeRadius z = 6 := by
  simp only [outerSixCircuit, Finset.mem_toList, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨mem_diamond_iff_latticeRadius.mpr h.le, h⟩

lemma mem_diamond_six_of_mem_outerSixCircuit {z : ℤ × ℤ}
    (hz : z ∈ outerSixCircuit) : z ∈ diamond 6 := by
  rw [mem_outerSixCircuit_iff_latticeRadius] at hz
  exact mem_diamond_iff_latticeRadius.mpr hz.le

lemma not_mem_outerSixCircuit_of_not_mem_diamond_six {z : ℤ × ℤ}
    (hz : z ∉ diamond 6) : z ∉ outerSixCircuit :=
  fun hc => hz (mem_diamond_six_of_mem_outerSixCircuit hc)

/-- Adjacent lattice steps change Manhattan radius by exactly one. -/
lemma latticeRadius_adjacent {z w : ℤ × ℤ} (h : ColoringAdjacent z w) :
    latticeRadius w + 1 = latticeRadius z ∨
      latticeRadius z + 1 = latticeRadius w := by
  rcases z with ⟨x, y⟩
  rcases h with h | h | h | h
  · subst w
    simp only [latticeRadius, east]
    by_cases hx : 0 ≤ x
    · right
      omega
    · left
      omega
  · have hw : w = (x - 1, y) := by
      apply Prod.ext <;> simp [east, Prod.ext_iff] at h ⊢ <;> omega
    subst w
    simp only [latticeRadius, east]
    by_cases hx : 0 < x
    · left
      omega
    by_cases hx' : x < 0
    · right
      omega
    have hx0 : x = 0 := by omega
    subst x
    right
    omega
  · subst w
    simp only [latticeRadius, north]
    by_cases hy : 0 ≤ y
    · right
      omega
    · left
      omega
  · have hw : w = (x, y - 1) := by
      apply Prod.ext <;> simp [north, Prod.ext_iff] at h ⊢ <;> omega
    subst w
    simp only [latticeRadius, north]
    by_cases hy : 0 < y
    · left
      omega
    by_cases hy' : y < 0
    · right
      omega
    have hy0 : y = 0 := by omega
    subst y
    right
    omega

/-- A nearest-neighbour edge crossing out of the radius-six diamond starts on
its complete Manhattan boundary. -/
lemma mem_outerSixCircuit_of_inside_outside {z w : ℤ × ℤ}
    (hz : z ∈ diamond 6) (hw : w ∉ diamond 6) (hzw : ColoringAdjacent z w) :
    z ∈ outerSixCircuit := by
  have hr := mem_diamond_iff_latticeRadius.mp hz
  have hrw := mt mem_diamond_iff_latticeRadius.mpr hw
  rcases latticeRadius_adjacent hzw with h | h <;>
    rw [mem_outerSixCircuit_iff_latticeRadius] <;> omega

private lemma mem_diamond_six_of_adjacent_of_not_circuit {z w : ℤ × ℤ}
    (hz : z ∈ diamond 6) (hzc : z ∉ outerSixCircuit)
    (hzw : ColoringAdjacent z w) : w ∈ diamond 6 := by
  by_contra hw
  exact hzc (mem_outerSixCircuit_of_inside_outside hz hw hzw)

private lemma mem_diamond_six_of_outside_reach {z w : ℤ × ℤ}
    (hz : z ∈ diamond 6) (hzc : z ∉ outerSixCircuit)
    (h : Relation.ReflTransGen (AvoidingColoringStep outerSixCircuit) z w) :
    w ∈ diamond 6 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hz
  | @head a b hab hbw ih =>
      exact ih (mem_diamond_six_of_adjacent_of_not_circuit hz hzc hab.1) hab.2.2

private lemma secondChildEastReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (n : ℕ)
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

private lemma secondChildNorthReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (n : ℕ)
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
        exact Or.inr (Or.inr (Or.inl (by simp [north, Nat.cast_add, Nat.cast_one, add_assoc])))
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using p.tail hstep

private lemma secondChildHorizontalReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (x : ℤ)
    (h : ∀ y : ℤ, min z.1 x ≤ y → y ≤ max z.1 x → (y, z.2) ∉ C) :
    Relation.ReflTransGen (AvoidingColoringStep C) z (x, z.2) := by
  by_cases hx : z.1 ≤ x
  · let n := (x - z.1).toNat
    have hn : z.1 + (n : ℤ) = x := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have p := secondChildEastReach (C := C) z n (by
      intro k hk
      apply h
      · simp only [min_eq_left hx]
        omega
      · simp only [max_eq_right hx]
        have hkn : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
        dsimp [n] at hkn ⊢
        omega)
    rw [hn] at p
    exact p
  · have hxz : x ≤ z.1 := by omega
    let n := (z.1 - x).toNat
    have hn : x + (n : ℤ) = z.1 := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have p := secondChildEastReach (C := C) (x, z.2) n (by
      intro k hk
      apply h
      · simp only [min_eq_right hxz]
        omega
      · simp only [max_eq_left hxz]
        have hkn : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
        dsimp [n] at hkn ⊢
        omega)
    rw [hn] at p
    exact secondChildAvoidingReach_symm p

private lemma secondChildVerticalReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (y : ℤ)
    (h : ∀ x : ℤ, min z.2 y ≤ x → x ≤ max z.2 y → (z.1, x) ∉ C) :
    Relation.ReflTransGen (AvoidingColoringStep C) z (z.1, y) := by
  by_cases hy : z.2 ≤ y
  · let n := (y - z.2).toNat
    have hn : z.2 + (n : ℤ) = y := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have p := secondChildNorthReach (C := C) z n (by
      intro k hk
      apply h
      · simp only [min_eq_left hy]
        omega
      · simp only [max_eq_right hy]
        have hkn : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
        dsimp [n] at hkn ⊢
        omega)
    rw [hn] at p
    exact p
  · have hyz : y ≤ z.2 := by omega
    let n := (z.2 - y).toNat
    have hn : y + (n : ℤ) = z.2 := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have p := secondChildNorthReach (C := C) (z.1, y) n (by
      intro k hk
      apply h
      · simp only [min_eq_right hyz]
        omega
      · simp only [max_eq_left hyz]
        have hkn : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
        dsimp [n] at hkn ⊢
        omega)
    rw [hn] at p
    exact secondChildAvoidingReach_symm p

/-- Every exterior point reaches `(8,8)` without touching the complete
radius-six circuit. -/
lemma reach_exterior_of_not_mem_diamond_six {z : ℤ × ℤ} (hz : z ∉ diamond 6) :
    Relation.ReflTransGen (AvoidingColoringStep outerSixCircuit) z (8, 8) := by
  have hr : 6 < latticeRadius z := by
    by_contra! hn
    exact hz (mem_diamond_iff_latticeRadius.mpr hn)
  change 6 < z.1.natAbs + z.2.natAbs at hr
  have hout7 (s y : ℤ) (hs : 7 ≤ s.natAbs) : (s, y) ∉ outerSixCircuit := by
    apply not_mem_outerSixCircuit_of_not_mem_diamond_six
    rw [mem_diamond_iff_latticeRadius]
    simp only [latticeRadius]
    omega
  have hout8 (x : ℤ) : (x, 8) ∉ outerSixCircuit := by
    apply not_mem_outerSixCircuit_of_not_mem_diamond_six
    rw [mem_diamond_iff_latticeRadius]
    simp only [latticeRadius]
    omega
  have hfinish (s : ℤ) (hs : 7 ≤ s.natAbs) :
      Relation.ReflTransGen (AvoidingColoringStep outerSixCircuit) (s, z.2) (8, 8) := by
    have pv := secondChildVerticalReach (C := outerSixCircuit) (s, z.2) 8 (by
      intro y _ _
      exact hout7 s y hs)
    have ph := secondChildHorizontalReach (C := outerSixCircuit) (s, 8) 8 (by
      intro x _ _
      exact hout8 x)
    exact pv.trans ph
  by_cases hx : 0 ≤ z.1
  · let x := max z.1 7
    have hzx : z.1 ≤ x := le_max_left _ _
    have hx7 : 7 ≤ x := le_max_right _ _
    have hx0 : 0 ≤ x := by omega
    have hxabs : 7 ≤ x.natAbs := by
      have hc := Int.natAbs_of_nonneg hx0
      omega
    have ph := secondChildHorizontalReach (C := outerSixCircuit) z x (by
      intro y hyl hyu
      rw [min_eq_left hzx] at hyl
      rw [max_eq_right hzx] at hyu
      apply not_mem_outerSixCircuit_of_not_mem_diamond_six
      rw [mem_diamond_iff_latticeRadius]
      simp only [latticeRadius]
      have hy0 : 0 ≤ y := hx.trans hyl
      have habs : z.1.natAbs ≤ y.natAbs := by omega
      omega)
    exact ph.trans (hfinish x hxabs)
  · have hx' : z.1 ≤ 0 := by omega
    let x := min z.1 (-7)
    have hxz : x ≤ z.1 := min_le_left _ _
    have hx7 : x ≤ -7 := min_le_right _ _
    have hxabs : 7 ≤ x.natAbs := by
      have hc := Int.natAbs_of_nonneg (a := -x) (by omega)
      rw [Int.natAbs_neg] at hc
      omega
    have ph := secondChildHorizontalReach (C := outerSixCircuit) z x (by
      intro y hyl hyu
      rw [min_eq_right hxz] at hyl
      rw [max_eq_left hxz] at hyu
      apply not_mem_outerSixCircuit_of_not_mem_diamond_six
      rw [mem_diamond_iff_latticeRadius]
      simp only [latticeRadius]
      have hy0 : y ≤ 0 := hyu.trans hx'
      have hle : -z.1 ≤ -y := by omega
      have habs : z.1.natAbs ≤ y.natAbs := by
        have ht := show (-z.1).natAbs ≤ (-y).natAbs by omega
        simpa using ht
      omega)
    exact ph.trans (hfinish x hxabs)

/-- The actual radius-six separating loop certificate. -/
def outerSixGeometry : LoopGeometry 0 where
  circuit := outerSixCircuit
  enclosed := diamond 6
  exterior := (8, 8)
  target_mem := by norm_num [mem_diamond]
  circuit_subset := fun _ hz => mem_diamond_six_of_mem_outerSixCircuit hz
  exterior_not_mem := by norm_num [mem_diamond]
  exterior_not_circuit := by
    rw [mem_outerSixCircuit_iff_latticeRadius]
    norm_num [latticeRadius]
  separates z := by
    constructor
    · intro hz
      by_cases hzc : z ∈ outerSixCircuit
      · exact Or.inl hzc
      · apply Or.inr
        intro hreach
        have he := mem_diamond_six_of_outside_reach hz hzc hreach
        norm_num [mem_diamond] at he
    · intro hz
      rcases hz with hzc | hnreach
      · exact mem_diamond_six_of_mem_outerSixCircuit hzc
      · by_contra hzD
        exact hnreach (reach_exterior_of_not_mem_diamond_six hzD)
  level := by intro z hz; simp
  circuit_ne := by
    apply List.ne_nil_of_mem (a := (6, 0))
    rw [mem_outerSixCircuit_iff_latticeRadius]
    norm_num [latticeRadius]

/-- The unit-step radius-six Manhattan cone. -/
def sixConeHeight (z : ℤ × ℤ) : ℤ := coneHeight z + 2

lemma sixConeHeight_isHeight : IsHeight sixConeHeight := by
  intro z
  constructor
  · simpa only [sixConeHeight, add_sub_add_right_eq_sub] using (coneHeight_isHeight z).1
  · simpa only [sixConeHeight, add_sub_add_right_eq_sub] using (coneHeight_isHeight z).2

lemma sixConeHeight_eq (z : ℤ × ℤ) :
    sixConeHeight z = 6 - (z.1.natAbs : ℤ) - (z.2.natAbs : ℤ) := by
  simp [sixConeHeight, coneHeight]
  ring

lemma sixConeHeight_origin : sixConeHeight 0 = 6 := by
  norm_num [sixConeHeight, coneHeight]

lemma sixConeHeight_on_outerSixCircuit {z : ℤ × ℤ}
    (hz : z ∈ outerSixCircuit) : sixConeHeight z = 0 := by
  rw [mem_outerSixCircuit_iff_latticeRadius] at hz
  rw [sixConeHeight_eq]
  change z.1.natAbs + z.2.natAbs = 6 at hz
  omega

lemma sixConeHeight_on_outerDiamondCircuit {z : ℤ × ℤ}
    (hz : z ∈ outerDiamondCircuit) : sixConeHeight z = 2 := by
  simp [sixConeHeight, coneHeight_on_outerDiamondCircuit hz]

lemma sixConeHeight_on_diamondCircuit {z : ℤ × ℤ}
    (hz : z ∈ diamondCircuit) : sixConeHeight z = 4 := by
  simp [sixConeHeight, coneHeight_on_diamondCircuit hz]

/-- The radius-six parent at exact level zero. -/
def sixConeParent : EssentialLoopDatum sixConeHeight 0 where
  certificate := outerSixGeometry.recertify sixConeHeight (by
    intro z hz
    rw [sixConeHeight_on_outerSixCircuit hz]
    norm_num)
  height := 0
  exact_level := by
    intro z hz
    exact sixConeHeight_on_outerSixCircuit hz

@[simp] lemma sixConeParent_enclosed :
    sixConeParent.certificate.enclosed = diamond 6 := rfl

lemma sixConeHeight_nonneg_of_mem_diamond_six {z : ℤ × ℤ}
    (hz : z ∈ diamond 6) : 0 ≤ sixConeHeight z := by
  have hr := mem_diamond_iff_latticeRadius.mp hz
  rw [sixConeHeight_eq]
  change latticeRadius z ≤ 6 at hr
  simp only [latticeRadius] at hr
  omega

lemma two_le_sixConeHeight_of_mem_diamond_four {z : ℤ × ℤ}
    (hz : z ∈ diamond 4) : 2 ≤ sixConeHeight z := by
  have hr := mem_diamond_iff_latticeRadius.mp hz
  rw [sixConeHeight_eq]
  change latticeRadius z ≤ 4 at hr
  simp only [latticeRadius] at hr
  omega

lemma firstSix_eligible_circuit_mem_outer {δ : LoopGeometry 0}
    (hδ : EssentialChildGeometry δ sixConeParent)
    {z : ℤ × ℤ} (hz : z ∈ δ.circuit) : z ∈ outerDiamondCircuit := by
  have hz6 : z ∈ diamond 6 := hδ.1 (δ.circuit_subset z hz)
  have htwo := hδ.2.1
  change |circuitHeight δ sixConeHeight - 0| = 2 at htwo
  have hconst := hδ.2.2 z hz
  have habs : |sixConeHeight z| = 2 := by
    rw [hconst]
    simpa using htwo
  rw [abs_of_nonneg (sixConeHeight_nonneg_of_mem_diamond_six hz6)] at habs
  rw [mem_outerDiamondCircuit_iff_latticeRadius]
  rw [sixConeHeight_eq] at habs
  change z.1.natAbs + z.2.natAbs = 4
  change (6 : ℤ) - (z.1.natAbs : ℤ) - (z.2.natAbs : ℤ) = 2 at habs
  omega

/-- Every eligible child of the radius-six parent is enclosed in the
radius-four diamond. -/
lemma firstSix_eligible_enclosed_subset {δ : LoopGeometry 0}
    (hδ : EssentialChildGeometry δ sixConeParent) : δ.enclosed ⊆ diamond 4 := by
  have hc : ∀ z ∈ δ.circuit, z ∈ outerDiamondCircuit := fun z hz =>
    firstSix_eligible_circuit_mem_outer hδ hz
  have hno_interior_exterior : δ.exterior ∉ diamond 4 ∨
      δ.exterior ∈ outerDiamondCircuit := by
    by_cases hec : δ.exterior ∈ outerDiamondCircuit
    · exact Or.inr hec
    · apply Or.inl
      intro he
      have hp := secondChildAvoidingReach_symm
        (avoidingReach_of_circuit_subset hc
          (reach_origin_of_mem_diamond_four_not_circuit he hec))
      have htarget := (δ.separates 0).mp δ.target_mem
      rcases htarget with h0 | hn
      · have hc0 := hc 0 h0
        rw [mem_outerDiamondCircuit_iff_latticeRadius] at hc0
        norm_num [latticeRadius] at hc0
      · exact hn hp
  have hreach (z : ℤ × ℤ) (hzD : z ∉ diamond 4) :
      Relation.ReflTransGen (AvoidingColoringStep δ.circuit) z δ.exterior := by
    have h₁ := avoidingReach_of_circuit_subset hc
      (reach_exterior_of_not_mem_diamond_four hzD)
    by_cases he : δ.exterior ∉ diamond 4
    · have h₂ := secondChildAvoidingReach_symm
        (avoidingReach_of_circuit_subset hc
          (reach_exterior_of_not_mem_diamond_four he))
      exact h₁.trans h₂
    · have heD : δ.exterior ∈ diamond 4 := by simpa using he
      have hec : δ.exterior ∈ outerDiamondCircuit :=
        hno_interior_exterior.resolve_left he
      obtain ⟨w, hwD, hwadj⟩ :=
        exists_adjacent_outside_diamond_four_of_mem_outerCircuit hec
      have h₂ := secondChildAvoidingReach_symm
        (avoidingReach_of_circuit_subset hc
          (reach_exterior_of_not_mem_diamond_four hwD))
      have hstep : AvoidingColoringStep δ.circuit w δ.exterior := by
        refine ⟨hwadj, ?_, δ.exterior_not_circuit⟩
        intro hw
        exact hwD (mem_diamond_four_of_mem_outerDiamondCircuit (hc w hw))
      exact (h₁.trans h₂).tail hstep
  intro z hz
  by_contra hzD
  have hn := ((δ.separates z).mp hz).resolve_left (by
    intro hzc
    have hm := hc z hzc
    exact hzD (mem_diamond_iff_latticeRadius.mpr
      (mem_outerDiamondCircuit_iff_latticeRadius.mp hm).le))
  exact hn (hreach z hzD)

/-- The radius-four loop is an eligible child of the radius-six parent. -/
lemma outerDiamond_child_sixCone :
    EssentialChildGeometry outerDiamondGeometry sixConeParent := by
  have hc : circuitHeight outerDiamondGeometry sixConeHeight = 2 :=
    sixConeHeight_on_outerDiamondCircuit (List.head_mem _)
  refine ⟨diamond_mono (by omega), ?_, ?_⟩
  · change |circuitHeight outerDiamondGeometry sixConeHeight - 0| = 2
    rw [hc]
    norm_num
  · intro z hz
    exact (sixConeHeight_on_outerDiamondCircuit hz).trans hc.symm

lemma firstSix_selected_enclosed_middle {γ : LoopGeometry 0}
    (hγ : genuineOutermostEssentialGeometry? sixConeParent = some γ) :
    γ.enclosed = diamond 4 :=
  genuineOutermostEssentialGeometry?_enclosed_eq_of_maximum
    outerDiamond_child_sixCone (fun _ hδ => firstSix_eligible_enclosed_subset hδ) hγ

lemma firstSix_selected_height {γ : LoopGeometry 0}
    (hγ : genuineOutermostEssentialGeometry? sixConeParent = some γ) :
    circuitHeight γ sixConeHeight = 2 := by
  have hδ := genuineOutermostEssentialGeometry?_eligible hγ
  exact sixConeHeight_on_outerDiamondCircuit
    (firstSix_eligible_circuit_mem_outer hδ (List.head_mem γ.circuit_ne))

lemma circuitHeight_sixCone (δ : LoopGeometry 0) :
    circuitHeight δ sixConeHeight = circuitHeight δ coneHeight + 2 := rfl

lemma secondSix_circuitHeight_eq_four {mid : EssentialLoopDatum sixConeHeight 0}
    (hmid : mid.height = 2) (hdom : mid.certificate.enclosed = diamond 4)
    {δ : LoopGeometry 0} (hδ : EssentialChildGeometry δ mid) :
    circuitHeight δ sixConeHeight = 4 := by
  let z := δ.circuit.head δ.circuit_ne
  have hz : z ∈ δ.circuit := List.head_mem δ.circuit_ne
  have hz4 : z ∈ diamond 4 := by
    rw [← hdom]
    exact hδ.1 (δ.circuit_subset z hz)
  have htwo := hδ.2.1
  rw [hmid] at htwo
  have hconst := hδ.2.2 z hz
  change sixConeHeight z = circuitHeight δ sixConeHeight at hconst
  rw [← hconst] at htwo
  have hge := two_le_sixConeHeight_of_mem_diamond_four hz4
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 2)).mp htwo with hup | hdown
  · omega
  · omega

/-- Transfer an eligible child of the radius-four middle parent to the
existing radius-four signed-cone argument by subtracting the height shift. -/
lemma secondSix_eligible_enclosed_subset {mid : EssentialLoopDatum sixConeHeight 0}
    (hmid : mid.height = 2) (hdom : mid.certificate.enclosed = diamond 4)
    {δ : LoopGeometry 0} (hδ : EssentialChildGeometry δ mid) :
    δ.enclosed ⊆ diamond 2 := by
  apply first_eligible_enclosed_subset (s := 1) (Or.inl rfl)
  have hc4 := secondSix_circuitHeight_eq_four hmid hdom hδ
  have hcCone : circuitHeight δ coneHeight = 2 := by
    rw [circuitHeight_sixCone] at hc4
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [signedConeParent_enclosed, ← hdom]
    exact hδ.1
  · have hc1 : circuitHeight δ (signedConeHeight 1) = 2 := by
      change (1 : ℤ) * coneHeight (δ.circuit.head δ.circuit_ne) = 2
      rw [one_mul]
      exact hcCone
    rw [signedConeParent_height, hc1]
    norm_num
  · intro z hz
    have hc := hδ.2.2 z hz
    change sixConeHeight z = circuitHeight δ sixConeHeight at hc
    change coneHeight z + 2 = circuitHeight δ coneHeight + 2 at hc
    have hc0 : coneHeight z = circuitHeight δ coneHeight := add_right_cancel hc
    change (1 : ℤ) * coneHeight z =
      1 * coneHeight (δ.circuit.head δ.circuit_ne)
    simpa only [one_mul, LoopGeometry.circuitHeight] using hc0

/-- The radius-two loop is an eligible second child once the first selected
child has its forced height and domain. -/
lemma diamondTwo_child_sixCone {mid : EssentialLoopDatum sixConeHeight 0}
    (hmid : mid.height = 2) (hdom : mid.certificate.enclosed = diamond 4) :
    EssentialChildGeometry diamondParentGeometry mid := by
  have hc : circuitHeight diamondParentGeometry sixConeHeight = 4 :=
    sixConeHeight_on_diamondCircuit (List.head_mem _)
  refine ⟨?_, ?_, ?_⟩
  · rw [hdom]
    exact diamond_mono (by omega)
  · change |circuitHeight diamondParentGeometry sixConeHeight - mid.height| = 2
    rw [hc, hmid]
    norm_num
  · intro z hz
    exact (sixConeHeight_on_diamondCircuit hz).trans hc.symm

lemma secondSix_selected_enclosed_middle {mid : EssentialLoopDatum sixConeHeight 0}
    (hmid : mid.height = 2) (hdom : mid.certificate.enclosed = diamond 4)
    {δ : LoopGeometry 0}
    (hδ : genuineOutermostEssentialGeometry? mid = some δ) :
    δ.enclosed = diamond 2 :=
  genuineOutermostEssentialGeometry?_enclosed_eq_of_maximum
    (diamondTwo_child_sixCone hmid hdom)
    (fun _ hε => secondSix_eligible_enclosed_subset hmid hdom hε) hδ

lemma secondSix_selected_height {mid : EssentialLoopDatum sixConeHeight 0}
    (hmid : mid.height = 2) (hdom : mid.certificate.enclosed = diamond 4)
    {δ : LoopGeometry 0}
    (hδ : genuineOutermostEssentialGeometry? mid = some δ) :
    circuitHeight δ sixConeHeight = 4 :=
  secondSix_circuitHeight_eq_four hmid hdom
    (genuineOutermostEssentialGeometry?_eligible hδ)

/-- The literal domain-complete recursion has the two-step radius-six prefix
`diamond 4`, `diamond 2`, with exact heights `2`, `4`. -/
theorem sixCone_genuineEssentialTrace_two :
    ∃ child grandchild : EssentialLoopDatum sixConeHeight 0,
      genuineEssentialTrace 2 sixConeParent = [child, grandchild] ∧
      child.certificate.enclosed = diamond 4 ∧
      grandchild.certificate.enclosed = diamond 2 ∧
      child.height = 2 ∧ grandchild.height = 4 := by
  cases hfirst : genuineOutermostEssentialGeometry? sixConeParent with
  | none =>
      have hno := (genuineOutermostEssentialGeometry?_none_iff sixConeParent).mp hfirst
      exact (hno outerDiamondGeometry outerDiamond_child_sixCone).elim
  | some γ =>
      have hγ := genuineOutermostEssentialGeometry?_eligible hfirst
      let child := EssentialLoopDatum.ofGeometry γ sixConeParent hγ
      have hchildHeight : child.height = 2 := firstSix_selected_height hfirst
      have hchildDom : child.certificate.enclosed = diamond 4 :=
        firstSix_selected_enclosed_middle hfirst
      cases hsecond : genuineOutermostEssentialGeometry? child with
      | none =>
          have hno := (genuineOutermostEssentialGeometry?_none_iff child).mp hsecond
          exact (hno diamondParentGeometry
            (diamondTwo_child_sixCone hchildHeight hchildDom)).elim
      | some δ =>
          have hδ := genuineOutermostEssentialGeometry?_eligible hsecond
          let grandchild := EssentialLoopDatum.ofGeometry δ child hδ
          have hgrandHeight : grandchild.height = 4 :=
            secondSix_selected_height hchildHeight hchildDom hsecond
          have hgrandDom : grandchild.certificate.enclosed = diamond 2 :=
            secondSix_selected_enclosed_middle hchildHeight hchildDom hsecond
          refine ⟨child, grandchild, ?_, hchildDom, hgrandDom,
            hchildHeight, hgrandHeight⟩
          rw [genuineEssentialTrace_eq_cons (fuel := 1) hfirst]
          rw [genuineEssentialTrace_eq_cons (fuel := 0) hsecond,
            genuineEssentialTrace_zero]

@[simp] theorem sixCone_genuineDomainTrace_two :
    genuineDomainTrace 2 sixConeParent = [diamond 4, diamond 2] := by
  obtain ⟨child, grandchild, ht, hcd, hgd, _⟩ := sixCone_genuineEssentialTrace_two
  unfold genuineDomainTrace
  rw [ht]
  simp [essentialDomains, hcd, hgd]

/-- The first and second entries of the actual selected two-step prefix. -/
noncomputable def sixConeFirst : EssentialLoopDatum sixConeHeight 0 :=
  (genuineEssentialTrace 2 sixConeParent).headD sixConeParent

noncomputable def sixConeSecond : EssentialLoopDatum sixConeHeight 0 :=
  ((genuineEssentialTrace 2 sixConeParent).tail).headD sixConeFirst

theorem sixCone_genuineEssentialTrace :
    genuineEssentialTrace 2 sixConeParent = [sixConeFirst, sixConeSecond] := by
  obtain ⟨child, grandchild, ht, _⟩ := sixCone_genuineEssentialTrace_two
  have hf : sixConeFirst = child := by simp [sixConeFirst, ht]
  have hg : sixConeSecond = grandchild := by
    simp [sixConeSecond, sixConeFirst, ht]
  simpa [hf, hg] using ht

theorem sixCone_children_spec :
    sixConeFirst.certificate.enclosed = diamond 4 ∧
      sixConeSecond.certificate.enclosed = diamond 2 ∧
      sixConeFirst.height = 2 ∧ sixConeSecond.height = 4 := by
  obtain ⟨child, grandchild, ht, hcd, hgd, hch, hgh⟩ := sixCone_genuineEssentialTrace_two
  have hf : sixConeFirst = child := by simp [sixConeFirst, ht]
  have hg : sixConeSecond = grandchild := by
    simp [sixConeSecond, sixConeFirst, ht]
  exact ⟨by simpa [hf] using hcd, by simpa [hg] using hgd,
    by simpa [hf] using hch, by simpa [hg] using hgh⟩

/-- The radius-two dyadic box is contained in the radius-six diamond. -/
lemma vertexBox_two_subset_diamond_six :
    vertexBox 0 (2 ^ 1) ⊆ diamond 6 := by
  intro z hz
  rw [mem_diamond_iff_latticeRadius]
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc] at hz
  norm_num at hz
  simp only [latticeRadius]
  omega

/-- The exponent-zero base box is contained in the radius-six diamond. -/
lemma vertexBox_one_subset_diamond_six :
    vertexBox 0 (2 ^ 0) ⊆ diamond 6 := by
  intro z hz
  rw [mem_diamond_iff_latticeRadius]
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc] at hz
  norm_num at hz
  simp only [latticeRadius]
  omega

/-- No box of exponent at least two is contained in the radius-six diamond. -/
lemma not_vertexBox_subset_diamond_six_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ¬ vertexBox 0 (2 ^ n) ⊆ diamond 6 := by
  intro hbox
  have hz : ((4, 4) : ℤ × ℤ) ∈ vertexBox 0 (2 ^ n) := by
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
    norm_num
    have hp : (2 : ℕ) ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    have hpZ : (4 : ℤ) ≤ (2 : ℤ) ^ n := by exact_mod_cast hp
    omega
  have hm := hbox hz
  norm_num [mem_diamond, latticeRadius] at hm

/-- The radius-six old parent has enclosed exponent exactly one. -/
theorem enclosedDyadicExponent_diamond_six :
    enclosedDyadicExponent (diamond 6) 0 = 1 := by
  apply Nat.le_antisymm
  · by_contra hn
    have hge : 2 ≤ enclosedDyadicExponent (diamond 6) 0 := by omega
    exact not_vertexBox_subset_diamond_six_of_two_le hge
      (vertexBox_enclosedDyadicExponent
        (D := diamond 6) (v := 0) vertexBox_one_subset_diamond_six)
  · exact le_enclosedDyadicExponent vertexBox_two_subset_diamond_six

/-- Loss from the actual old parent to its first genuine selected child. -/
def sixConeFirstScaleLoss : ℕ :=
  dyadicRadiusDecrement sixConeParent.certificate.enclosed
    sixConeFirst.certificate.enclosed 0

/-- Loss from the first genuine selected child to the second. -/
def sixConeSecondScaleLoss : ℕ :=
  dyadicRadiusDecrement sixConeFirst.certificate.enclosed
    sixConeSecond.certificate.enclosed 0

/-- Total loss from the old parent through both genuine transitions. -/
def sixConeTotalScaleLoss : ℕ :=
  dyadicRadiusDecrement sixConeParent.certificate.enclosed
    sixConeSecond.certificate.enclosed 0

/-- The first selected transition has zero dyadic loss. -/
theorem sixConeFirstScaleLoss_eq_zero : sixConeFirstScaleLoss = 0 := by
  rw [sixConeFirstScaleLoss, sixConeParent_enclosed,
    (sixCone_children_spec).1, dyadicRadiusDecrement,
    enclosedDyadicExponent_diamond_six, enclosedDyadicExponent_diamond_four]

/-- The second selected transition itself has positive loss exactly one. -/
theorem sixConeSecondScaleLoss_eq_one : sixConeSecondScaleLoss = 1 := by
  rw [sixConeSecondScaleLoss, (sixCone_children_spec).1,
    (sixCone_children_spec).2.1, dyadicRadiusDecrement,
    enclosedDyadicExponent_diamond_four, enclosedDyadicExponent_diamond_two]

/-- The total old-parent/second-child loss is also exactly one. -/
theorem sixConeTotalScaleLoss_eq_one : sixConeTotalScaleLoss = 1 := by
  rw [sixConeTotalScaleLoss, sixConeParent_enclosed,
    (sixCone_children_spec).2.1, dyadicRadiusDecrement,
    enclosedDyadicExponent_diamond_six, enclosedDyadicExponent_diamond_two]

/-- The two genuine decrements telescope, with the positive contribution in
the second summand rather than merely in the total. -/
theorem sixConeScaleLoss_telescopes :
    sixConeFirstScaleLoss + sixConeSecondScaleLoss = sixConeTotalScaleLoss := by
  rw [sixConeFirstScaleLoss_eq_zero, sixConeSecondScaleLoss_eq_one,
    sixConeTotalScaleLoss_eq_one]

/-- Positive scale loss at the literal second outermost child. -/
theorem sixCone_secondScaleLoss_pos : 0 < sixConeSecondScaleLoss := by
  rw [sixConeSecondScaleLoss_eq_one]
  exact Nat.zero_lt_one

end
end SquareIce.RaySpinka
