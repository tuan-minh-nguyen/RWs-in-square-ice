import SquareIce.RaySpinka.Finite.ActualReflection
import SquareIce.RaySpinka.Finite.LatticeDiamonds

set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-!
# Essential domains of Manhattan cones

For the height $R-|x|-|y|$ on the diamond of radius $n+2$, we prove
that each eligible child lies in the diamond of radius $n$ when $n>0$.
-/

namespace SquareIce.RaySpinka
open SquareIce LoopGeometry
noncomputable section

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
    simp only [latticeRadius]
    omega
  · have hx' : x < 0 := by omega
    refine ⟨(x - 1, y), Or.inr (Or.inl (by simp [east])), ?_⟩
    simp only [latticeRadius]
    omega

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

private lemma repeatedAvoidingReach_symm {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) w z := by
  induction h with
  | refl => exact .refl
  | tail hzw hxy ih =>
      exact Relation.ReflTransGen.head
        ⟨coloringAdjacent_symm hxy.1, hxy.2.2, hxy.2.1⟩ ih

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
  refine ⟨w, ?_, coloringAdjacent_symm hzw⟩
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

lemma repeatedConeHeight_eq (R : ℕ) (z : ℤ × ℤ) :
    repeatedConeHeight R z = (R : ℤ) - (latticeRadius z : ℤ) := by
  simp only [repeatedConeHeight, latticeRadius, Nat.cast_add, Int.natCast_natAbs]
  ring

lemma repeatedConeHeight_isHeight (R : ℕ) : IsHeight (repeatedConeHeight R) := by
  rw [isHeight_iff_adjacent]
  intro z w h
  rw [repeatedConeHeight_eq, repeatedConeHeight_eq, abs_eq (by decide : (0 : ℤ) ≤ 1)]
  rcases latticeRadius_adjacent h with h | h <;> omega

lemma repeatedConeHeight_on_circuit {R n : ℕ} {z : ℤ × ℤ}
    (hz : z ∈ repeatedCircuit n) :
    repeatedConeHeight R z = (R : ℤ) - (n : ℤ) := by
  rw [mem_repeatedCircuit_iff] at hz
  rw [repeatedConeHeight_eq, hz]

lemma repeatedConeHeight_on_own_circuit {R : ℕ} {z : ℤ × ℤ}
    (hz : z ∈ repeatedCircuit R) : repeatedConeHeight R z = 0 := by
  rw [repeatedConeHeight_on_circuit hz]
  simp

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

/-- Transport eligibility between two locally identical heights and parents.
Only enclosed domains, parent heights, and circuit values enter. -/
lemma essentialChildGeometry_of_localAgreement
    {h k : ℤ × ℤ → ℤ} {p : EssentialLoopDatum h 0}
    {q : EssentialLoopDatum k 0}
    (hpq : p.certificate.enclosed = q.certificate.enclosed)
    (hheight : p.height = q.height)
    (hagree : ∀ z ∈ p.certificate.enclosed, h z = k z)
    {γ : LoopGeometry 0} (hγ : EssentialChildGeometry γ p) :
    EssentialChildGeometry γ q := by
  have hc : circuitHeight γ h = circuitHeight γ k := by
    apply hagree
    exact hγ.1 (γ.circuit_subset _ (List.head_mem γ.circuit_ne))
  refine ⟨hpq ▸ hγ.1, ?_, ?_⟩
  · rw [← hc, ← hheight]
    exact hγ.2.1
  · intro z hz
    have hzp : z ∈ p.certificate.enclosed :=
      hγ.1 (γ.circuit_subset z hz)
    rw [← hagree z hzp, hγ.2.2 z hz, hc]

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

end
end SquareIce.RaySpinka
