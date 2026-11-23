import SquareIce.Probability.RaySpinkaPositiveSecondChildTrace

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-!
# Repeated positive loss in the genuine outermost recursion

A radius-ten unit-step Manhattan cone has four forced domain-complete
outermost children, with domains `8, 6, 4, 2`.  Their successive dyadic
losses are `0, 1, 0, 1`.  The proof first constructs complete Manhattan
circuits and proves the maximum-domain statement for every eligible child;
it does not supply a preferred nested chain to the selector.

The finite-probability companion will put this trace on a non-singleton
stopped proper-three-colouring fibre.  No scale-uniform recursion or
infinite-volume conclusion is asserted here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka
open FiniteColoringModel SquareIce LoopGeometry
noncomputable section

local instance repeatedLossPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The complete Manhattan boundary of the radius-`n` diamond. -/
def repeatedCircuit (n : ℕ) : List (ℤ × ℤ) :=
  ((diamond n).filter fun z => latticeRadius z = n).toList

@[simp] lemma mem_repeatedCircuit_iff {n : ℕ} {z : ℤ × ℤ} :
    z ∈ repeatedCircuit n ↔ latticeRadius z = n := by
  simp only [repeatedCircuit, Finset.mem_toList, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨mem_diamond_iff_latticeRadius.mpr h.le, h⟩

lemma repeatedCircuit_subset_diamond {n : ℕ} {z : ℤ × ℤ}
    (hz : z ∈ repeatedCircuit n) : z ∈ diamond n := by
  rw [mem_repeatedCircuit_iff] at hz
  exact mem_diamond_iff_latticeRadius.mpr hz.le

lemma not_mem_repeatedCircuit_of_not_mem_diamond {n : ℕ} {z : ℤ × ℤ}
    (hz : z ∉ diamond n) : z ∉ repeatedCircuit n :=
  fun hc => hz (repeatedCircuit_subset_diamond hc)

/-- A nearest-neighbour edge leaving a diamond starts on its complete
Manhattan boundary. -/
lemma mem_repeatedCircuit_of_inside_outside {n : ℕ} {z w : ℤ × ℤ}
    (hz : z ∈ diamond n) (hw : w ∉ diamond n) (hzw : ColoringAdjacent z w) :
    z ∈ repeatedCircuit n := by
  have hr := mem_diamond_iff_latticeRadius.mp hz
  have hrw := mt mem_diamond_iff_latticeRadius.mpr hw
  rcases latticeRadius_adjacent hzw with h | h <;>
    rw [mem_repeatedCircuit_iff] <;> omega

private lemma repeated_mem_diamond_of_adjacent_of_not_circuit {n : ℕ} {z w : ℤ × ℤ}
    (hz : z ∈ diamond n) (hzc : z ∉ repeatedCircuit n)
    (hzw : ColoringAdjacent z w) : w ∈ diamond n := by
  by_contra hw
  exact hzc (mem_repeatedCircuit_of_inside_outside hz hw hzw)

private lemma repeated_mem_diamond_of_outside_reach {n : ℕ} {z w : ℤ × ℤ}
    (hz : z ∈ diamond n) (hzc : z ∉ repeatedCircuit n)
    (h : Relation.ReflTransGen (AvoidingColoringStep (repeatedCircuit n)) z w) :
    w ∈ diamond n := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hz
  | @head a b hab hbw ih =>
      exact ih (repeated_mem_diamond_of_adjacent_of_not_circuit hz hzc hab.1) hab.2.2

private lemma repeatedColoringAdjacent_symm {z w : ℤ × ℤ}
    (h : ColoringAdjacent z w) : ColoringAdjacent w z := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

private lemma repeatedAvoidingReach_symm {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) w z := by
  induction h with
  | refl => exact .refl
  | tail hzw hxy ih =>
      exact Relation.ReflTransGen.head
        ⟨repeatedColoringAdjacent_symm hxy.1, hxy.2.2, hxy.2.1⟩ ih

private lemma avoidingRepeatedReach_of_circuit_subset {n : ℕ} {C : List (ℤ × ℤ)}
    (hDC : ∀ z ∈ C, z ∈ repeatedCircuit n) {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep (repeatedCircuit n)) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) z w := by
  induction h with
  | refl => exact .refl
  | tail hab hbc ih =>
      apply ih.tail
      exact ⟨hbc.1, fun hz => hbc.2.1 (hDC _ hz),
        fun hw => hbc.2.2 (hDC _ hw)⟩

/-- Inward motion reaches the origin while avoiding the complete boundary. -/
lemma reach_origin_avoiding_repeatedCircuit_of_radius_lt {n : ℕ} {z : ℤ × ℤ}
    (hz : latticeRadius z < n) :
    Relation.ReflTransGen (AvoidingColoringStep (repeatedCircuit n)) z 0 := by
  induction hr : latticeRadius z using Nat.strong_induction_on generalizing z with
  | h r ih =>
      by_cases hz0 : z = 0
      · subst z
        exact Relation.ReflTransGen.refl
      obtain ⟨w, hzw, hrw⟩ := exists_adjacent_toOrigin_of_ne_zero hz0
      have hrwlt : latticeRadius w < n := by omega
      have hznot : z ∉ repeatedCircuit n := by
        rw [mem_repeatedCircuit_iff]
        omega
      have hwnot : w ∉ repeatedCircuit n := by
        rw [mem_repeatedCircuit_iff]
        omega
      apply Relation.ReflTransGen.head ⟨hzw, hznot, hwnot⟩
      exact ih (latticeRadius w) (by omega) hrwlt rfl

lemma reach_origin_of_mem_diamond_not_repeatedCircuit {n : ℕ} {z : ℤ × ℤ}
    (hz : z ∈ diamond n) (hzc : z ∉ repeatedCircuit n) :
    Relation.ReflTransGen (AvoidingColoringStep (repeatedCircuit n)) z 0 := by
  apply reach_origin_avoiding_repeatedCircuit_of_radius_lt
  have hr := mem_diamond_iff_latticeRadius.mp hz
  rw [mem_repeatedCircuit_iff] at hzc
  omega

/-- Every complete-boundary point has an outward neighbour outside the diamond. -/
lemma exists_adjacent_outside_diamond_of_mem_repeatedCircuit {n : ℕ} {z : ℤ × ℤ}
    (hz : z ∈ repeatedCircuit n) :
    ∃ w, w ∉ diamond n ∧ ColoringAdjacent w z := by
  obtain ⟨w, hzw, hr⟩ := exists_adjacent_fromOrigin z
  refine ⟨w, ?_, repeatedColoringAdjacent_symm hzw⟩
  rw [mem_repeatedCircuit_iff] at hz
  rw [mem_diamond_iff_latticeRadius]
  omega

private lemma repeatedEastReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (n : ℕ)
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

private lemma repeatedNorthReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (n : ℕ)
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

private lemma repeatedHorizontalReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (x : ℤ)
    (h : ∀ y : ℤ, min z.1 x ≤ y → y ≤ max z.1 x → (y, z.2) ∉ C) :
    Relation.ReflTransGen (AvoidingColoringStep C) z (x, z.2) := by
  by_cases hx : z.1 ≤ x
  · let n := (x - z.1).toNat
    have hn : z.1 + (n : ℤ) = x := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have p := repeatedEastReach (C := C) z n (by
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
    have p := repeatedEastReach (C := C) (x, z.2) n (by
      intro k hk
      apply h
      · simp only [min_eq_right hxz]
        omega
      · simp only [max_eq_left hxz]
        have hkn : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
        dsimp [n] at hkn ⊢
        omega)
    rw [hn] at p
    exact repeatedAvoidingReach_symm p

private lemma repeatedVerticalReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (y : ℤ)
    (h : ∀ x : ℤ, min z.2 y ≤ x → x ≤ max z.2 y → (z.1, x) ∉ C) :
    Relation.ReflTransGen (AvoidingColoringStep C) z (z.1, y) := by
  by_cases hy : z.2 ≤ y
  · let n := (y - z.2).toNat
    have hn : z.2 + (n : ℤ) = y := by
      dsimp [n]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have p := repeatedNorthReach (C := C) z n (by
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
    have p := repeatedNorthReach (C := C) (z.1, y) n (by
      intro x hx
      apply h
      · simp only [min_eq_right hyz]
        omega
      · simp only [max_eq_left hyz]
        have hxn : (x : ℤ) ≤ (n : ℤ) := by exact_mod_cast hx
        dsimp [n] at hxn ⊢
        omega)
    rw [hn] at p
    exact repeatedAvoidingReach_symm p

/-- The exterior of every complete diamond circuit is connected to its fixed
exterior anchor without touching the circuit. -/
lemma reach_repeated_exterior_of_not_mem_diamond {n : ℕ} {z : ℤ × ℤ}
    (hz : z ∉ diamond n) :
    Relation.ReflTransGen (AvoidingColoringStep (repeatedCircuit n)) z
      ((n : ℤ) + 1, (n : ℤ) + 1) := by
  have hr : n < latticeRadius z := by
    by_contra! hn
    exact hz (mem_diamond_iff_latticeRadius.mpr hn)
  change n < z.1.natAbs + z.2.natAbs at hr
  have hn0 : (0 : ℤ) ≤ (n : ℤ) + 1 := by positivity
  have hnabs : ((n : ℤ) + 1).natAbs = n + 1 := by
    have hc := Int.natAbs_of_nonneg hn0
    exact_mod_cast hc
  have houtX (s y : ℤ) (hs : n + 1 ≤ s.natAbs) : (s, y) ∉ repeatedCircuit n := by
    apply not_mem_repeatedCircuit_of_not_mem_diamond
    rw [mem_diamond_iff_latticeRadius]
    simp only [latticeRadius]
    omega
  have houtY (x : ℤ) : (x, (n : ℤ) + 1) ∉ repeatedCircuit n := by
    apply not_mem_repeatedCircuit_of_not_mem_diamond
    rw [mem_diamond_iff_latticeRadius]
    simp only [latticeRadius, hnabs]
    omega
  have hfinish (s : ℤ) (hs : n + 1 ≤ s.natAbs) :
      Relation.ReflTransGen (AvoidingColoringStep (repeatedCircuit n))
        (s, z.2) ((n : ℤ) + 1, (n : ℤ) + 1) := by
    have pv := repeatedVerticalReach (C := repeatedCircuit n) (s, z.2)
      ((n : ℤ) + 1) (by
        intro y _ _
        exact houtX s y hs)
    have ph := repeatedHorizontalReach (C := repeatedCircuit n)
      (s, (n : ℤ) + 1) ((n : ℤ) + 1) (by
        intro x _ _
        exact houtY x)
    exact pv.trans ph
  by_cases hx : 0 ≤ z.1
  · let x := max z.1 ((n : ℤ) + 1)
    have hzx : z.1 ≤ x := le_max_left _ _
    have hxn : (n : ℤ) + 1 ≤ x := le_max_right _ _
    have hx0 : 0 ≤ x := hn0.trans hxn
    have hxabs : n + 1 ≤ x.natAbs := by
      have hcast : (n : ℤ) + 1 ≤ (x.natAbs : ℤ) := by
        rw [Int.natAbs_of_nonneg hx0]
        exact hxn
      exact_mod_cast hcast
    have ph := repeatedHorizontalReach (C := repeatedCircuit n) z x (by
      intro y hyl hyu
      rw [min_eq_left hzx] at hyl
      rw [max_eq_right hzx] at hyu
      apply not_mem_repeatedCircuit_of_not_mem_diamond
      rw [mem_diamond_iff_latticeRadius]
      simp only [latticeRadius]
      have hy0 : 0 ≤ y := hx.trans hyl
      have habs : z.1.natAbs ≤ y.natAbs := by omega
      omega)
    exact ph.trans (hfinish x hxabs)
  · have hx' : z.1 ≤ 0 := by omega
    let x := min z.1 (-((n : ℤ) + 1))
    have hxz : x ≤ z.1 := min_le_left _ _
    have hxn : x ≤ -((n : ℤ) + 1) := min_le_right _ _
    have hxabs : n + 1 ≤ x.natAbs := by
      have hxnonneg : 0 ≤ -x := by omega
      have hcast : (n : ℤ) + 1 ≤ ((-x).natAbs : ℤ) := by
        rw [Int.natAbs_of_nonneg hxnonneg]
        omega
      rw [Int.natAbs_neg] at hcast
      exact_mod_cast hcast
    have ph := repeatedHorizontalReach (C := repeatedCircuit n) z x (by
      intro y hyl hyu
      rw [min_eq_right hxz] at hyl
      rw [max_eq_left hxz] at hyu
      apply not_mem_repeatedCircuit_of_not_mem_diamond
      rw [mem_diamond_iff_latticeRadius]
      simp only [latticeRadius]
      have hy0 : y ≤ 0 := hyu.trans hx'
      have habs : z.1.natAbs ≤ y.natAbs := by
        have ht := show (-z.1).natAbs ≤ (-y).natAbs by omega
        simpa using ht
      omega)
    exact ph.trans (hfinish x hxabs)

/-- A certified complete Manhattan-boundary geometry for every radius. -/
def repeatedGeometry (n : ℕ) : LoopGeometry 0 where
  circuit := repeatedCircuit n
  enclosed := diamond n
  exterior := ((n : ℤ) + 1, (n : ℤ) + 1)
  target_mem := by simp [mem_diamond_iff_latticeRadius, latticeRadius]
  circuit_subset := fun _ hz => repeatedCircuit_subset_diamond hz
  exterior_not_mem := by
    rw [mem_diamond_iff_latticeRadius]
    have hn0 : (0 : ℤ) ≤ (n : ℤ) + 1 := by positivity
    have hnabs : ((n : ℤ) + 1).natAbs = n + 1 := by
      have hc := Int.natAbs_of_nonneg hn0
      exact_mod_cast hc
    simp only [latticeRadius, hnabs]
    omega
  exterior_not_circuit := by
    rw [mem_repeatedCircuit_iff]
    have hn0 : (0 : ℤ) ≤ (n : ℤ) + 1 := by positivity
    have hnabs : ((n : ℤ) + 1).natAbs = n + 1 := by
      have hc := Int.natAbs_of_nonneg hn0
      exact_mod_cast hc
    simp only [latticeRadius, hnabs]
    omega
  separates z := by
    constructor
    · intro hz
      by_cases hzc : z ∈ repeatedCircuit n
      · exact Or.inl hzc
      · apply Or.inr
        intro hreach
        have he := repeated_mem_diamond_of_outside_reach hz hzc hreach
        rw [mem_diamond_iff_latticeRadius] at he
        have hn0 : (0 : ℤ) ≤ (n : ℤ) + 1 := by positivity
        have hnabs : ((n : ℤ) + 1).natAbs = n + 1 := by
          have hc := Int.natAbs_of_nonneg hn0
          exact_mod_cast hc
        simp only [latticeRadius, hnabs] at he
        omega
    · intro hz
      rcases hz with hzc | hnreach
      · exact repeatedCircuit_subset_diamond hzc
      · by_contra hzD
        exact hnreach (reach_repeated_exterior_of_not_mem_diamond hzD)
  level := by intro z hz; simp
  circuit_ne := by
    apply List.ne_nil_of_mem (a := ((n : ℤ), 0))
    rw [mem_repeatedCircuit_iff]
    simp [latticeRadius]

/-- A certified geometry whose circuit is part of the complete radius-`n`
boundary encloses a subset of that diamond. -/
lemma repeated_enclosed_subset_of_circuit_mem {n : ℕ} (hn : 0 < n)
    {δ : LoopGeometry 0}
    (hc : ∀ z ∈ δ.circuit, z ∈ repeatedCircuit n) : δ.enclosed ⊆ diamond n := by
  have hno_interior_exterior : δ.exterior ∉ diamond n ∨
      δ.exterior ∈ repeatedCircuit n := by
    by_cases hec : δ.exterior ∈ repeatedCircuit n
    · exact Or.inr hec
    · apply Or.inl
      intro he
      have hp := repeatedAvoidingReach_symm
        (avoidingRepeatedReach_of_circuit_subset hc
          (reach_origin_of_mem_diamond_not_repeatedCircuit he hec))
      have htarget := (δ.separates 0).mp δ.target_mem
      rcases htarget with h0 | hnreach
      · have hc0 := hc 0 h0
        rw [mem_repeatedCircuit_iff] at hc0
        simp [latticeRadius] at hc0
        omega
      · exact hnreach hp
  have hreach (z : ℤ × ℤ) (hzD : z ∉ diamond n) :
      Relation.ReflTransGen (AvoidingColoringStep δ.circuit) z δ.exterior := by
    have h₁ := avoidingRepeatedReach_of_circuit_subset hc
      (reach_repeated_exterior_of_not_mem_diamond hzD)
    by_cases he : δ.exterior ∉ diamond n
    · have h₂ := repeatedAvoidingReach_symm
        (avoidingRepeatedReach_of_circuit_subset hc
          (reach_repeated_exterior_of_not_mem_diamond he))
      exact h₁.trans h₂
    · have heD : δ.exterior ∈ diamond n := by simpa using he
      have hec : δ.exterior ∈ repeatedCircuit n := hno_interior_exterior.resolve_left he
      obtain ⟨w, hwD, hwadj⟩ := exists_adjacent_outside_diamond_of_mem_repeatedCircuit hec
      have h₂ := repeatedAvoidingReach_symm
        (avoidingRepeatedReach_of_circuit_subset hc
          (reach_repeated_exterior_of_not_mem_diamond hwD))
      have hstep : AvoidingColoringStep δ.circuit w δ.exterior := by
        refine ⟨hwadj, ?_, δ.exterior_not_circuit⟩
        intro hw
        exact hwD (repeatedCircuit_subset_diamond (hc w hw))
      exact (h₁.trans h₂).tail hstep
  intro z hz
  by_contra hzD
  have hnreach := ((δ.separates z).mp hz).resolve_left (by
    intro hzc
    exact hzD (repeatedCircuit_subset_diamond (hc z hzc)))
  exact hnreach (hreach z hzD)

/-- The unit-step Manhattan cone with centre height `R`. -/
def repeatedConeHeight (R : ℕ) (z : ℤ × ℤ) : ℤ :=
  (R : ℤ) - (z.1.natAbs : ℤ) - (z.2.natAbs : ℤ)

lemma repeatedConeHeight_isHeight (R : ℕ) : IsHeight (repeatedConeHeight R) := by
  intro z
  constructor
  · simp only [repeatedConeHeight, east, Int.natCast_natAbs]
    have heq : (R : ℤ) - |z.1 + 1| - |z.2| -
        ((R : ℤ) - |z.1| - |z.2|) = -(|z.1 + 1| - |z.1|) := by ring
    rw [heq, abs_neg]
    exact abs_abs_add_one_sub z.1
  · simp only [repeatedConeHeight, north, Int.natCast_natAbs]
    have heq : (R : ℤ) - |z.1| - |z.2 + 1| -
        ((R : ℤ) - |z.1| - |z.2|) = -(|z.2 + 1| - |z.2|) := by ring
    rw [heq, abs_neg]
    exact abs_abs_add_one_sub z.2

lemma repeatedConeHeight_eq (R : ℕ) (z : ℤ × ℤ) :
    repeatedConeHeight R z = (R : ℤ) - (latticeRadius z : ℤ) := by
  simp only [repeatedConeHeight, latticeRadius, Nat.cast_add, Int.natCast_natAbs]
  ring

lemma repeatedConeHeight_on_circuit {R n : ℕ} {z : ℤ × ℤ}
    (hz : z ∈ repeatedCircuit n) :
    repeatedConeHeight R z = (R : ℤ) - (n : ℤ) := by
  rw [mem_repeatedCircuit_iff] at hz
  rw [repeatedConeHeight_eq, hz]

lemma repeatedConeHeight_on_own_circuit {R : ℕ} {z : ℤ × ℤ}
    (hz : z ∈ repeatedCircuit R) : repeatedConeHeight R z = 0 := by
  rw [repeatedConeHeight_on_circuit hz]
  simp

/-- Agreement on the radius-ten observation, with no constraint on the
height outside the revealed finite volume. -/
def RepeatedConeAgreement (h : ℤ × ℤ → ℤ) : Prop :=
  ∀ z, z ∈ diamond 10 → h z = repeatedConeHeight 10 z

/-- The complete radius-`n` circuit is an eligible child of any parent with
radius `n+2` and the corresponding Manhattan-cone level. -/
lemma repeatedGeometry_child {R n : ℕ} {h : ℤ × ℤ → ℤ}
    {mid : EssentialLoopDatum h 0}
    (hdom : mid.certificate.enclosed = diamond (n + 2))
    (hheight : mid.height = (R : ℤ) - (n : ℤ) - 2)
    (hcone : ∀ z ∈ mid.certificate.enclosed, h z = repeatedConeHeight R z) :
    EssentialChildGeometry (repeatedGeometry n) mid := by
  have hc : circuitHeight (repeatedGeometry n) h = (R : ℤ) - (n : ℤ) := by
    change h ((repeatedCircuit n).head (repeatedGeometry n).circuit_ne) = _
    have hzsmall : (repeatedCircuit n).head (repeatedGeometry n).circuit_ne ∈
        repeatedCircuit n := List.head_mem _
    rw [hcone _ (by
      rw [hdom]
      exact diamond_mono (by omega) (repeatedCircuit_subset_diamond hzsmall))]
    exact repeatedConeHeight_on_circuit (List.head_mem _)
  refine ⟨?_, ?_, ?_⟩
  · rw [hdom]
    exact diamond_mono (by omega)
  · rw [hc, hheight]
    have heq : (R : ℤ) - (n : ℤ) - ((R : ℤ) - (n : ℤ) - 2) = 2 := by ring
    rw [heq]
    norm_num
  · intro z hz
    change z ∈ repeatedCircuit n at hz
    have hzD : z ∈ mid.certificate.enclosed := by
      rw [hdom]
      exact diamond_mono (by omega) (repeatedCircuit_subset_diamond hz)
    rw [hcone z hzD, repeatedConeHeight_on_circuit hz]
    exact hc.symm

/-- Every eligible circuit at the radius-`n+2` cone level is forced onto the
complete radius-`n` boundary. -/
lemma repeated_eligible_circuit_mem {R n : ℕ} {h : ℤ × ℤ → ℤ}
    {mid : EssentialLoopDatum h 0}
    (hdom : mid.certificate.enclosed = diamond (n + 2))
    (hheight : mid.height = (R : ℤ) - (n : ℤ) - 2)
    (hcone : ∀ z ∈ mid.certificate.enclosed, h z = repeatedConeHeight R z)
    {δ : LoopGeometry 0} (hδ : EssentialChildGeometry δ mid)
    {z : ℤ × ℤ} (hz : z ∈ δ.circuit) : z ∈ repeatedCircuit n := by
  have hzD : z ∈ diamond (n + 2) := by
    rw [← hdom]
    exact hδ.1 (δ.circuit_subset z hz)
  have hrle : latticeRadius z ≤ n + 2 := mem_diamond_iff_latticeRadius.mp hzD
  have hrleZ : (latticeRadius z : ℤ) ≤ (n : ℤ) + 2 := by exact_mod_cast hrle
  have hconst := hδ.2.2 z hz
  have htwo := hδ.2.1
  have hzmid : z ∈ mid.certificate.enclosed := by rw [hdom]; exact hzD
  rw [hcone z hzmid] at hconst
  rw [← hconst, hheight, repeatedConeHeight_eq] at htwo
  have heq : ((R : ℤ) - (latticeRadius z : ℤ)) -
      ((R : ℤ) - (n : ℤ) - 2) = (n : ℤ) + 2 - (latticeRadius z : ℤ) := by ring
  rw [heq, abs_of_nonneg (by omega)] at htwo
  rw [mem_repeatedCircuit_iff]
  have hr : (latticeRadius z : ℤ) = (n : ℤ) := by omega
  exact_mod_cast hr

lemma repeated_eligible_enclosed_subset {R n : ℕ} (hn : 0 < n) {h : ℤ × ℤ → ℤ}
    {mid : EssentialLoopDatum h 0}
    (hdom : mid.certificate.enclosed = diamond (n + 2))
    (hheight : mid.height = (R : ℤ) - (n : ℤ) - 2)
    (hcone : ∀ z ∈ mid.certificate.enclosed, h z = repeatedConeHeight R z)
    {δ : LoopGeometry 0} (hδ : EssentialChildGeometry δ mid) :
    δ.enclosed ⊆ diamond n := by
  apply repeated_enclosed_subset_of_circuit_mem hn
  exact fun z hz => repeated_eligible_circuit_mem hdom hheight hcone hδ hz

/-- One actual fresh domain-complete selection, transported to any height
that agrees with the radius-ten cone on the observation.  Both the selected
geometry and its exact next level are determined. -/
theorem repeated_next_of_agrees {n : ℕ} (hn : 0 < n) (hsub : n + 2 ≤ 10)
    {h : ℤ × ℤ → ℤ} (hh : RepeatedConeAgreement h)
    {mid : EssentialLoopDatum h 0}
    (hdom : mid.certificate.enclosed = diamond (n + 2))
    (hheight : mid.height = (10 : ℤ) - (n : ℤ) - 2)
    (hlevel : ((10 : ℤ) - (n : ℤ) - 2) % 2 = 0) :
    ∃ γ : LoopGeometry 0, genuineOutermostEssentialGeometry? mid = some γ ∧
      γ.enclosed = diamond n ∧ circuitHeight γ h = (10 : ℤ) - (n : ℤ) := by
  let standard : EssentialLoopDatum (repeatedConeHeight 10) 0 := {
    certificate := (repeatedGeometry (n + 2)).recertify (repeatedConeHeight 10) (by
      intro z hz
      rw [repeatedConeHeight_on_circuit hz]
      have hval : (10 : ℤ) - (((n + 2 : ℕ) : ℤ)) = (10 : ℤ) - (n : ℤ) - 2 := by
        push_cast
        ring
      norm_num only [Nat.cast_ofNat]
      rw [hval]
      exact hlevel)
    height := (10 : ℤ) - (n : ℤ) - 2
    exact_level := by
      intro z hz
      rw [repeatedConeHeight_on_circuit hz]
      push_cast
      ring }
  have hstdDom : standard.certificate.enclosed = diamond (n + 2) := rfl
  have hstdHeight : standard.height = (10 : ℤ) - (n : ℤ) - 2 := rfl
  have hagreeMid : ∀ z ∈ mid.certificate.enclosed, h z = repeatedConeHeight 10 z := by
    intro z hz
    apply hh
    apply diamond_mono hsub
    rwa [← hdom]
  have hagreeStd : ∀ z ∈ standard.certificate.enclosed,
      repeatedConeHeight 10 z = h z := by
    intro z hz
    symm
    apply hh
    apply diamond_mono hsub
    exact hz
  have toStandard {δ : LoopGeometry 0} (hδ : EssentialChildGeometry δ mid) :
      EssentialChildGeometry δ standard :=
    essentialChildGeometry_of_localAgreement (p := mid) (q := standard)
      hdom hheight hagreeMid hδ
  have fromStandard {δ : LoopGeometry 0} (hδ : EssentialChildGeometry δ standard) :
      EssentialChildGeometry δ mid :=
    essentialChildGeometry_of_localAgreement (p := standard) (q := mid)
      (hstdDom.trans hdom.symm) hheight.symm hagreeStd hδ
  have hconeStd : ∀ z ∈ standard.certificate.enclosed,
      repeatedConeHeight 10 z = repeatedConeHeight 10 z := fun _ _ => rfl
  have hcandidateStd : EssentialChildGeometry (repeatedGeometry n) standard :=
    repeatedGeometry_child hstdDom hstdHeight hconeStd
  have hcandidate : EssentialChildGeometry (repeatedGeometry n) mid :=
    fromStandard hcandidateStd
  cases hnext : genuineOutermostEssentialGeometry? mid with
  | none =>
      have hno := (genuineOutermostEssentialGeometry?_none_iff mid).mp hnext
      exact (hno (repeatedGeometry n) hcandidate).elim
  | some γ =>
      refine ⟨γ, rfl, ?_, ?_⟩
      · exact genuineOutermostEssentialGeometry?_enclosed_eq_of_maximum
          hcandidate (fun δ hδ => repeated_eligible_enclosed_subset hn hstdDom
            hstdHeight hconeStd (toStandard hδ)) hnext
      · have hγ := genuineOutermostEssentialGeometry?_eligible hnext
        have hγstd := toStandard hγ
        have hzhead : (γ.circuit.head γ.circuit_ne) ∈ repeatedCircuit n :=
          repeated_eligible_circuit_mem hstdDom hstdHeight hconeStd hγstd
            (List.head_mem γ.circuit_ne)
        have hzparent : (γ.circuit.head γ.circuit_ne) ∈ mid.certificate.enclosed :=
          hγ.1 (γ.circuit_subset _ (List.head_mem γ.circuit_ne))
        change h (γ.circuit.head γ.circuit_ne) = (10 : ℤ) - (n : ℤ)
        rw [hagreeMid _ hzparent]
        exact repeatedConeHeight_on_circuit hzhead

/-- The radius-ten parent carried by any locally agreeing full-plane height. -/
noncomputable def repeatedConeParentOf (h : ℤ × ℤ → ℤ)
    (hh : RepeatedConeAgreement h) : EssentialLoopDatum h 0 where
  certificate := (repeatedGeometry 10).recertify h (by
    intro z hz
    rw [hh _ (repeatedCircuit_subset_diamond hz), repeatedConeHeight_on_own_circuit hz]
    norm_num)
  height := 0
  exact_level := by
    intro z hz
    rw [hh _ (repeatedCircuit_subset_diamond hz)]
    exact repeatedConeHeight_on_own_circuit hz

@[simp] lemma repeatedConeParentOf_enclosed (h : ℤ × ℤ → ℤ)
    (hh : RepeatedConeAgreement h) :
    (repeatedConeParentOf h hh).certificate.enclosed = diamond 10 := rfl

/-- Four fresh selections form the exact radius-ten prefix.  In particular,
this is not a list of manually certified geometries: every cons comes from
`genuineEssentialTrace_eq_cons` applied to the preceding genuine maximum. -/
theorem repeated_genuineEssentialTrace_four (h : ℤ × ℤ → ℤ)
    (hh : RepeatedConeAgreement h) :
    ∃ a b c d : EssentialLoopDatum h 0,
      genuineEssentialTrace 4 (repeatedConeParentOf h hh) = [a, b, c, d] ∧
      a.certificate.enclosed = diamond 8 ∧ b.certificate.enclosed = diamond 6 ∧
      c.certificate.enclosed = diamond 4 ∧ d.certificate.enclosed = diamond 2 ∧
      a.height = 2 ∧ b.height = 4 ∧ c.height = 6 ∧ d.height = 8 := by
  obtain ⟨γ, hγ, hγdom, hγheight⟩ := repeated_next_of_agrees
    (n := 8) (by omega) (by omega) hh (mid := repeatedConeParentOf h hh)
    rfl (by norm_num [repeatedConeParentOf]) (by norm_num)
  let a := EssentialLoopDatum.ofGeometry γ (repeatedConeParentOf h hh)
    (genuineOutermostEssentialGeometry?_eligible hγ)
  have haDom : a.certificate.enclosed = diamond 8 := hγdom
  have haHeight : a.height = 2 := by
    change circuitHeight γ h = 2
    norm_num at hγheight ⊢
    exact hγheight
  obtain ⟨δ, hδ, hδdom, hδheight⟩ := repeated_next_of_agrees
    (n := 6) (by omega) (by omega) hh (mid := a) haDom
    (by norm_num; exact haHeight) (by norm_num)
  let b := EssentialLoopDatum.ofGeometry δ a
    (genuineOutermostEssentialGeometry?_eligible hδ)
  have hbDom : b.certificate.enclosed = diamond 6 := hδdom
  have hbHeight : b.height = 4 := by
    change circuitHeight δ h = 4
    norm_num at hδheight ⊢
    exact hδheight
  obtain ⟨ε, hε, hεdom, hεheight⟩ := repeated_next_of_agrees
    (n := 4) (by omega) (by omega) hh (mid := b) hbDom
    (by norm_num; exact hbHeight) (by norm_num)
  let c := EssentialLoopDatum.ofGeometry ε b
    (genuineOutermostEssentialGeometry?_eligible hε)
  have hcDom : c.certificate.enclosed = diamond 4 := hεdom
  have hcHeight : c.height = 6 := by
    change circuitHeight ε h = 6
    norm_num at hεheight ⊢
    exact hεheight
  obtain ⟨ζ, hζ, hζdom, hζheight⟩ := repeated_next_of_agrees
    (n := 2) (by omega) (by omega) hh (mid := c) hcDom
    (by norm_num; exact hcHeight) (by norm_num)
  let d := EssentialLoopDatum.ofGeometry ζ c
    (genuineOutermostEssentialGeometry?_eligible hζ)
  have hdDom : d.certificate.enclosed = diamond 2 := hζdom
  have hdHeight : d.height = 8 := by
    change circuitHeight ζ h = 8
    norm_num at hζheight ⊢
    exact hζheight
  refine ⟨a, b, c, d, ?_, haDom, hbDom, hcDom, hdDom,
    haHeight, hbHeight, hcHeight, hdHeight⟩
  rw [genuineEssentialTrace_eq_cons (fuel := 3) hγ]
  rw [genuineEssentialTrace_eq_cons (fuel := 2) hδ]
  rw [genuineEssentialTrace_eq_cons (fuel := 1) hε]
  rw [genuineEssentialTrace_eq_cons (fuel := 0) hζ,
    genuineEssentialTrace_zero]

/-- Domain-only form of the same genuine four-stage trace. -/
theorem repeated_genuineDomainTrace_four (h : ℤ × ℤ → ℤ)
    (hh : RepeatedConeAgreement h) :
    genuineDomainTrace 4 (repeatedConeParentOf h hh) =
      [diamond 8, diamond 6, diamond 4, diamond 2] := by
  obtain ⟨a, b, c, d, ht, ha, hb, hc, hd, _⟩ :=
    repeated_genuineEssentialTrace_four h hh
  unfold genuineDomainTrace
  rw [ht]
  simp [essentialDomains, ha, hb, hc, hd]

/-- A centered closed square box is contained in a Manhattan diamond exactly
when its corner is contained. -/
lemma vertexBox_subset_diamond_iff (r n : ℕ) :
    vertexBox 0 r ⊆ diamond n ↔ 2 * r ≤ n := by
  constructor
  · intro hsub
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := by positivity
    have hz : (((r : ℤ), (r : ℤ)) : ℤ × ℤ) ∈ vertexBox 0 r := by
      simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
      norm_num
    have hm := hsub hz
    rw [mem_diamond_iff_latticeRadius] at hm
    simp only [latticeRadius, Int.natAbs_natCast] at hm
    omega
  · intro hr z hz
    rw [mem_diamond_iff_latticeRadius]
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc] at hz
    norm_num only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hz
    have hx : z.1.natAbs ≤ r := by omega
    have hy : z.2.natAbs ≤ r := by omega
    simp only [latticeRadius]
    omega

/-- Compute an enclosed exponent from the last admissible corner and the
first inadmissible one. -/
lemma enclosedDyadicExponent_diamond_of_bounds {n k : ℕ}
    (hk : 2 * 2 ^ k ≤ n) (hnext : n < 2 * 2 ^ (k + 1)) :
    enclosedDyadicExponent (diamond n) 0 = k := by
  have hbox : vertexBox 0 (2 ^ k) ⊆ diamond n :=
    (vertexBox_subset_diamond_iff (2 ^ k) n).mpr hk
  unfold enclosedDyadicExponent
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨enclosed_dyadic_exponent_le_card hbox, (by intro _; exact hbox), ?_⟩
  intro m hkm _hncard hsub
  have hpow : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hkm
  have hn : n < 2 * 2 ^ m := hnext.trans_le (Nat.mul_le_mul_left 2 hpow)
  have hm := (vertexBox_subset_diamond_iff (2 ^ m) n).mp hsub
  omega

theorem enclosedDyadicExponent_diamond_ten :
    enclosedDyadicExponent (diamond 10) 0 = 2 :=
  enclosedDyadicExponent_diamond_of_bounds (k := 2) (by norm_num) (by norm_num)

theorem enclosedDyadicExponent_diamond_eight :
    enclosedDyadicExponent (diamond 8) 0 = 2 :=
  enclosedDyadicExponent_diamond_of_bounds (k := 2) (by norm_num) (by norm_num)

theorem enclosedDyadicExponent_diamond_six_new :
    enclosedDyadicExponent (diamond 6) 0 = 1 :=
  enclosedDyadicExponent_diamond_of_bounds (k := 1) (by norm_num) (by norm_num)

/-- The four actual entries of any locally agreeing height's radius-ten trace. -/
noncomputable def repeatedFirstOf (h : ℤ × ℤ → ℤ) (hh : RepeatedConeAgreement h) :
    EssentialLoopDatum h 0 :=
  (genuineEssentialTrace 4 (repeatedConeParentOf h hh)).headD (repeatedConeParentOf h hh)

noncomputable def repeatedSecondOf (h : ℤ × ℤ → ℤ) (hh : RepeatedConeAgreement h) :
    EssentialLoopDatum h 0 :=
  ((genuineEssentialTrace 4 (repeatedConeParentOf h hh)).tail).headD
    (repeatedFirstOf h hh)

noncomputable def repeatedThirdOf (h : ℤ × ℤ → ℤ) (hh : RepeatedConeAgreement h) :
    EssentialLoopDatum h 0 :=
  (((genuineEssentialTrace 4 (repeatedConeParentOf h hh)).tail).tail).headD
    (repeatedSecondOf h hh)

noncomputable def repeatedFourthOf (h : ℤ × ℤ → ℤ) (hh : RepeatedConeAgreement h) :
    EssentialLoopDatum h 0 :=
  ((((genuineEssentialTrace 4 (repeatedConeParentOf h hh)).tail).tail).tail).headD
    (repeatedThirdOf h hh)

theorem repeated_genuineEssentialTrace (h : ℤ × ℤ → ℤ)
    (hh : RepeatedConeAgreement h) :
    genuineEssentialTrace 4 (repeatedConeParentOf h hh) =
      [repeatedFirstOf h hh, repeatedSecondOf h hh,
        repeatedThirdOf h hh, repeatedFourthOf h hh] := by
  obtain ⟨a, b, c, d, ht, _⟩ := repeated_genuineEssentialTrace_four h hh
  have ha : repeatedFirstOf h hh = a := by simp [repeatedFirstOf, ht]
  have hb : repeatedSecondOf h hh = b := by
    simp [repeatedSecondOf, repeatedFirstOf, ht]
  have hc : repeatedThirdOf h hh = c := by
    simp [repeatedThirdOf, repeatedSecondOf, repeatedFirstOf, ht]
  have hd : repeatedFourthOf h hh = d := by
    simp [repeatedFourthOf, repeatedThirdOf, repeatedSecondOf, repeatedFirstOf, ht]
  simpa [ha, hb, hc, hd] using ht

theorem repeated_children_spec (h : ℤ × ℤ → ℤ) (hh : RepeatedConeAgreement h) :
    (repeatedFirstOf h hh).certificate.enclosed = diamond 8 ∧
      (repeatedSecondOf h hh).certificate.enclosed = diamond 6 ∧
      (repeatedThirdOf h hh).certificate.enclosed = diamond 4 ∧
      (repeatedFourthOf h hh).certificate.enclosed = diamond 2 ∧
      (repeatedFirstOf h hh).height = 2 ∧ (repeatedSecondOf h hh).height = 4 ∧
      (repeatedThirdOf h hh).height = 6 ∧ (repeatedFourthOf h hh).height = 8 := by
  obtain ⟨a, b, c, d, ht, haD, hbD, hcD, hdD, haH, hbH, hcH, hdH⟩ :=
    repeated_genuineEssentialTrace_four h hh
  have ha : repeatedFirstOf h hh = a := by simp [repeatedFirstOf, ht]
  have hb : repeatedSecondOf h hh = b := by
    simp [repeatedSecondOf, repeatedFirstOf, ht]
  have hc : repeatedThirdOf h hh = c := by
    simp [repeatedThirdOf, repeatedSecondOf, repeatedFirstOf, ht]
  have hd : repeatedFourthOf h hh = d := by
    simp [repeatedFourthOf, repeatedThirdOf, repeatedSecondOf, repeatedFirstOf, ht]
  exact ⟨by simpa [ha] using haD, by simpa [hb] using hbD,
    by simpa [hc] using hcD, by simpa [hd] using hdD,
    by simpa [ha] using haH, by simpa [hb] using hbH,
    by simpa [hc] using hcH, by simpa [hd] using hdH⟩

/-- The four consecutive literal dyadic decrements. -/
def repeatedFirstScaleLoss (h : ℤ × ℤ → ℤ) (hh : RepeatedConeAgreement h) : ℕ :=
  dyadicRadiusDecrement (repeatedConeParentOf h hh).certificate.enclosed
    (repeatedFirstOf h hh).certificate.enclosed 0

def repeatedSecondScaleLoss (h : ℤ × ℤ → ℤ) (hh : RepeatedConeAgreement h) : ℕ :=
  dyadicRadiusDecrement (repeatedFirstOf h hh).certificate.enclosed
    (repeatedSecondOf h hh).certificate.enclosed 0

def repeatedThirdScaleLoss (h : ℤ × ℤ → ℤ) (hh : RepeatedConeAgreement h) : ℕ :=
  dyadicRadiusDecrement (repeatedSecondOf h hh).certificate.enclosed
    (repeatedThirdOf h hh).certificate.enclosed 0

def repeatedFourthScaleLoss (h : ℤ × ℤ → ℤ) (hh : RepeatedConeAgreement h) : ℕ :=
  dyadicRadiusDecrement (repeatedThirdOf h hh).certificate.enclosed
    (repeatedFourthOf h hh).certificate.enclosed 0

theorem repeatedFirstScaleLoss_eq_zero (h : ℤ × ℤ → ℤ)
    (hh : RepeatedConeAgreement h) : repeatedFirstScaleLoss h hh = 0 := by
  rw [repeatedFirstScaleLoss, repeatedConeParentOf_enclosed,
    (repeated_children_spec h hh).1, dyadicRadiusDecrement,
    enclosedDyadicExponent_diamond_ten, enclosedDyadicExponent_diamond_eight]

theorem repeatedSecondScaleLoss_eq_one (h : ℤ × ℤ → ℤ)
    (hh : RepeatedConeAgreement h) : repeatedSecondScaleLoss h hh = 1 := by
  rw [repeatedSecondScaleLoss, (repeated_children_spec h hh).1,
    (repeated_children_spec h hh).2.1, dyadicRadiusDecrement,
    enclosedDyadicExponent_diamond_eight, enclosedDyadicExponent_diamond_six]

theorem repeatedThirdScaleLoss_eq_zero (h : ℤ × ℤ → ℤ)
    (hh : RepeatedConeAgreement h) : repeatedThirdScaleLoss h hh = 0 := by
  rw [repeatedThirdScaleLoss, (repeated_children_spec h hh).2.1,
    (repeated_children_spec h hh).2.2.1, dyadicRadiusDecrement,
    enclosedDyadicExponent_diamond_six, enclosedDyadicExponent_diamond_four]

theorem repeatedFourthScaleLoss_eq_one (h : ℤ × ℤ → ℤ)
    (hh : RepeatedConeAgreement h) : repeatedFourthScaleLoss h hh = 1 := by
  rw [repeatedFourthScaleLoss, (repeated_children_spec h hh).2.2.1,
    (repeated_children_spec h hh).2.2.2.1, dyadicRadiusDecrement,
    enclosedDyadicExponent_diamond_four, enclosedDyadicExponent_diamond_two]

/-- The sum of the four consecutive decrements is exactly two, with positive
contributions at the second and fourth genuine transitions. -/
theorem repeatedScaleLosses_sum_eq_two (h : ℤ × ℤ → ℤ)
    (hh : RepeatedConeAgreement h) :
    repeatedFirstScaleLoss h hh + repeatedSecondScaleLoss h hh +
      repeatedThirdScaleLoss h hh + repeatedFourthScaleLoss h hh = 2 := by
  rw [repeatedFirstScaleLoss_eq_zero, repeatedSecondScaleLoss_eq_one,
    repeatedThirdScaleLoss_eq_zero, repeatedFourthScaleLoss_eq_one]

end
end SquareIce.RaySpinka
