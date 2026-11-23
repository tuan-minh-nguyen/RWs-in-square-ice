import SquareIce.Probability.RaySpinkaGenuineTrace

/-!
# Eligible-child nesting requires genuine loop geometry

This module tests `AllEligibleChildrenNested` against the literal certified
objects.  The only paths used below are nearest-neighbour lattice paths.
-/

open scoped BigOperators
namespace SquareIce.RaySpinka

open FiniteColoringModel
open LoopGeometry

noncomputable section

local instance eligibleNestingPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

private lemma coloringStep_symm {z w : ℤ × ℤ} (h : ColoringAdjacent z w) :
    ColoringAdjacent w z := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

private lemma avoidingStep_symm {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : AvoidingColoringStep C z w) : AvoidingColoringStep C w z := by
  rcases h with ⟨hzw, hz, hw⟩
  exact ⟨coloringStep_symm hzw, hw, hz⟩

private lemma avoidingReach_symm {C : List (ℤ × ℤ)} {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep C) z w) :
    Relation.ReflTransGen (AvoidingColoringStep C) w z := by
  induction h with
  | refl => exact .refl
  | tail hzw hxy ih => exact Relation.ReflTransGen.head (avoidingStep_symm hxy) ih

private lemma eastReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (n : ℕ)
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

private lemma northReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (n : ℕ)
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

private lemma horizontalReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (x : ℤ)
    (h : ∀ y : ℤ, min z.1 x ≤ y → y ≤ max z.1 x → (y, z.2) ∉ C) :
    Relation.ReflTransGen (AvoidingColoringStep C) z (x, z.2) := by
  by_cases hx : z.1 ≤ x
  · let n := (x - z.1).toNat
    have hn : z.1 + (n : ℤ) = x := by dsimp [n]; rw [Int.toNat_of_nonneg (by omega)]; ring
    have p := eastReach (C := C) z n (by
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
    have hn : x + (n : ℤ) = z.1 := by dsimp [n]; rw [Int.toNat_of_nonneg (by omega)]; ring
    have p := eastReach (C := C) (x, z.2) n (by
      intro k hk
      apply h
      · simp only [min_eq_right hxz]
        omega
      · simp only [max_eq_left hxz]
        have hkn : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
        dsimp [n] at hkn ⊢
        omega)
    rw [hn] at p
    exact avoidingReach_symm p

private lemma verticalReach {C : List (ℤ × ℤ)} (z : ℤ × ℤ) (y : ℤ)
    (h : ∀ x : ℤ, min z.2 y ≤ x → x ≤ max z.2 y → (z.1, x) ∉ C) :
    Relation.ReflTransGen (AvoidingColoringStep C) z (z.1, y) := by
  by_cases hy : z.2 ≤ y
  · let n := (y - z.2).toNat
    have hn : z.2 + (n : ℤ) = y := by dsimp [n]; rw [Int.toNat_of_nonneg (by omega)]; ring
    have p := northReach (C := C) z n (by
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
    have hn : y + (n : ℤ) = z.2 := by dsimp [n]; rw [Int.toNat_of_nonneg (by omega)]; ring
    have p := northReach (C := C) (z.1, y) n (by
      intro k hk
      apply h
      · simp only [min_eq_right hyz]
        omega
      · simp only [max_eq_left hyz]
        have hkn : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
        dsimp [n] at hkn ⊢
        omega)
    rw [hn] at p
    exact avoidingReach_symm p


/-- The closed square used as an enclosed domain. -/
def rectangularBox (c : ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ) := vertexBox c r

/-- Its internal nearest-neighbour boundary. -/
def rectangularBoundary (c : ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ) :=
  (rectangularBox c r).filter fun z =>
    z.1 = c.1 - (r : ℤ) ∨ z.1 = c.1 + (r : ℤ) ∨
      z.2 = c.2 - (r : ℤ) ∨ z.2 = c.2 + (r : ℤ)

/-- An exterior anchor strictly northeast of the square. -/
def rectangularExterior (c : ℤ × ℤ) (r : ℕ) : ℤ × ℤ :=
  (c.1 + (r : ℤ) + 2, c.2 + (r : ℤ) + 2)

lemma mem_rectangularBox_iff {c z : ℤ × ℤ} {r : ℕ} :
    z ∈ rectangularBox c r ↔
      (c.1 - (r : ℤ) ≤ z.1 ∧ z.1 ≤ c.1 + (r : ℤ)) ∧
        (c.2 - (r : ℤ) ≤ z.2 ∧ z.2 ≤ c.2 + (r : ℤ)) := by
  simp [rectangularBox, vertexBox, Finset.mem_product, Finset.mem_Icc]

lemma mem_rectangularBoundary_iff {c z : ℤ × ℤ} {r : ℕ} :
    z ∈ rectangularBoundary c r ↔ z ∈ rectangularBox c r ∧
      (z.1 = c.1 - (r : ℤ) ∨ z.1 = c.1 + (r : ℤ) ∨
        z.2 = c.2 - (r : ℤ) ∨ z.2 = c.2 + (r : ℤ)) := by
  simp [rectangularBoundary]

lemma rectangularBoundary_subset (c : ℤ × ℤ) (r : ℕ) :
    rectangularBoundary c r ⊆ rectangularBox c r := by
  intro z hz
  exact (mem_rectangularBoundary_iff.mp hz).1

lemma rectangularExterior_not_mem (c : ℤ × ℤ) (r : ℕ) :
    rectangularExterior c r ∉ rectangularBox c r := by
  rw [mem_rectangularBox_iff]
  simp only [rectangularExterior]
  omega

lemma not_mem_rectangularBoundary_of_not_mem_box {c z : ℤ × ℤ} {r : ℕ}
    (hz : z ∉ rectangularBox c r) : z ∉ (rectangularBoundary c r).toList := by
  simp only [Finset.mem_toList]
  intro hzb
  exact hz (rectangularBoundary_subset c r hzb)

private lemma rectangularBoundary_ne (c : ℤ × ℤ) (r : ℕ) :
    (rectangularBoundary c r).toList ≠ [] := by
  apply List.ne_nil_of_mem (a := (c.1 - (r : ℤ), c.2 - (r : ℤ)))
  have hr : (0 : ℤ) ≤ (r : ℤ) := by positivity
  simp [mem_rectangularBoundary_iff, mem_rectangularBox_iff]
  omega

private lemma mem_rectangularBox_of_adjacent_of_not_boundary {c z w : ℤ × ℤ}
    {r : ℕ} (hz : z ∈ rectangularBox c r)
    (hzb : z ∉ (rectangularBoundary c r).toList)
    (hzw : ColoringAdjacent z w) : w ∈ rectangularBox c r := by
  have hzb' : ¬ (z.1 = c.1 - (r : ℤ) ∨ z.1 = c.1 + (r : ℤ) ∨
      z.2 = c.2 - (r : ℤ) ∨ z.2 = c.2 + (r : ℤ)) := by
    intro heq
    apply hzb
    exact Finset.mem_toList.mpr (mem_rectangularBoundary_iff.mpr ⟨hz, heq⟩)
  push Not at hzb'
  rw [mem_rectangularBox_iff] at hz ⊢
  rcases hzw with h | h | h | h
  · subst w
    simp only [east] at hz ⊢
    omega
  · subst z
    simp only [east] at hz hzb' ⊢
    omega
  · subst w
    simp only [north] at hz ⊢
    omega
  · subst z
    simp only [north] at hz hzb' ⊢
    omega

private lemma mem_rectangularBox_of_avoidingReach {c z w : ℤ × ℤ} {r : ℕ}
    (hz : z ∈ rectangularBox c r)
    (hzb : z ∉ (rectangularBoundary c r).toList)
    (h : Relation.ReflTransGen (AvoidingColoringStep
      (rectangularBoundary c r).toList) z w) : w ∈ rectangularBox c r := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hz
  | @head a b hab hbw ih =>
      exact ih (mem_rectangularBox_of_adjacent_of_not_boundary hz hzb hab.1) hab.2.2

/-- Every vertex outside a closed square reaches its northeast exterior anchor
without touching the square boundary. -/
lemma rectangularExterior_reachable_of_not_mem {c z : ℤ × ℤ} {r : ℕ}
    (hz : z ∉ rectangularBox c r) :
    Relation.ReflTransGen (AvoidingColoringStep (rectangularBoundary c r).toList)
      z (rectangularExterior c r) := by
  by_cases hleft : z.1 < c.1 - (r : ℤ)
  · have pv := verticalReach (C := (rectangularBoundary c r).toList) z
        (rectangularExterior c r).2 (by
      intro y _hmin _hmax
      apply not_mem_rectangularBoundary_of_not_mem_box
      rw [mem_rectangularBox_iff]
      simp only
      omega)
    have ph := horizontalReach (C := (rectangularBoundary c r).toList)
        (z.1, (rectangularExterior c r).2) (rectangularExterior c r).1 (by
      intro x _hmin _hmax
      apply not_mem_rectangularBoundary_of_not_mem_box
      rw [mem_rectangularBox_iff]
      simp only [rectangularExterior]
      omega)
    exact pv.trans ph
  · have ph := horizontalReach (C := (rectangularBoundary c r).toList) z
        (rectangularExterior c r).1 (by
      intro x hmin hmax
      apply not_mem_rectangularBoundary_of_not_mem_box
      intro hx
      rw [mem_rectangularBox_iff] at hx hz
      simp only [rectangularExterior] at hmin hmax
      omega)
    have pv := verticalReach (C := (rectangularBoundary c r).toList)
        ((rectangularExterior c r).1, z.2) (rectangularExterior c r).2 (by
      intro y _hmin _hmax
      apply not_mem_rectangularBoundary_of_not_mem_box
      rw [mem_rectangularBox_iff]
      simp only [rectangularExterior]
      omega)
    exact ph.trans pv

/-- A closed square with its internal boundary is a certified separating
geometry whenever it contains the target. -/
def rectangularGeometry (c : ℤ × ℤ) (r : ℕ) (v : ℤ × ℤ)
    (hv : v ∈ rectangularBox c r) : LoopGeometry v where
  circuit := (rectangularBoundary c r).toList
  enclosed := rectangularBox c r
  exterior := rectangularExterior c r
  target_mem := hv
  circuit_subset := by
    intro z hz
    exact rectangularBoundary_subset c r (Finset.mem_toList.mp hz)
  exterior_not_mem := rectangularExterior_not_mem c r
  exterior_not_circuit := by
    simp only [Finset.mem_toList]
    intro he
    exact rectangularExterior_not_mem c r (rectangularBoundary_subset c r he)
  separates := by
    intro z
    constructor
    · intro hz
      by_cases hzb : z ∈ (rectangularBoundary c r).toList
      · exact Or.inl hzb
      · right
        intro hreach
        have he := mem_rectangularBox_of_avoidingReach hz hzb hreach
        exact rectangularExterior_not_mem c r he
    · intro hz
      rcases hz with hzb | hnreach
      · exact rectangularBoundary_subset c r (Finset.mem_toList.mp hzb)
      · by_contra hzbox
        exact hnreach (rectangularExterior_reachable_of_not_mem hzbox)
  level := by intro z hz; simp
  circuit_ne := rectangularBoundary_ne c r


/-- The particular parent and two overlapping child geometries used below. -/
def nonnestingParentGeometry : LoopGeometry (0 : ℤ × ℤ) :=
  rectangularGeometry 0 4 0 (by norm_num [mem_rectangularBox_iff])

def nonnestingLeftGeometry : LoopGeometry (0 : ℤ × ℤ) :=
  rectangularGeometry (-1, 0) 2 0 (by norm_num [mem_rectangularBox_iff])

def nonnestingRightGeometry : LoopGeometry (0 : ℤ × ℤ) :=
  rectangularGeometry (1, 0) 2 0 (by norm_num [mem_rectangularBox_iff])

/-- Zero on the parent circuit and two everywhere else.  In particular both
child circuits have exact height two and the parent/child difference is two.
No `IsHeight` premise occurs in `EssentialChildGeometry`; this non-unit-step
function makes that missing hypothesis explicit. -/
def nonnestingHeight (z : ℤ × ℤ) : ℤ :=
  if z ∈ (rectangularBoundary (0 : ℤ × ℤ) 4).toList then 0 else 2

lemma nonnestingHeight_even (z : ℤ × ℤ) : nonnestingHeight z % 2 = 0 := by
  unfold nonnestingHeight
  split <;> norm_num

/-- An actual essential parent for the current model. -/
def nonnestingParent : EssentialLoopDatum nonnestingHeight (0 : ℤ × ℤ) where
  certificate := nonnestingParentGeometry.recertify nonnestingHeight
    (fun z _hz => nonnestingHeight_even z)
  height := 0
  exact_level := by
    intro z hz
    change z ∈ (rectangularBoundary (0 : ℤ × ℤ) 4).toList at hz
    simp [nonnestingHeight, hz]

private lemma nonnestingHeight_eq_two {z : ℤ × ℤ}
    (hz : z ∉ (rectangularBoundary (0 : ℤ × ℤ) 4).toList) :
    nonnestingHeight z = 2 := by simp [nonnestingHeight, hz]

private lemma nonnestingLeft_not_parent {z : ℤ × ℤ}
    (hz : z ∈ nonnestingLeftGeometry.circuit) :
    z ∉ (rectangularBoundary (0 : ℤ × ℤ) 4).toList := by
  change z ∈ (rectangularBoundary ((-1, 0) : ℤ × ℤ) 2).toList at hz
  intro hp
  have hl := rectangularBoundary_subset ((-1, 0) : ℤ × ℤ) 2
    (Finset.mem_toList.mp hz)
  have hp' := mem_rectangularBoundary_iff.mp (Finset.mem_toList.mp hp)
  rw [mem_rectangularBox_iff] at hl
  rw [mem_rectangularBox_iff] at hp'
  rcases hp' with ⟨_, hp⟩
  norm_num at hl hp
  omega

private lemma nonnestingRight_not_parent {z : ℤ × ℤ}
    (hz : z ∈ nonnestingRightGeometry.circuit) :
    z ∉ (rectangularBoundary (0 : ℤ × ℤ) 4).toList := by
  change z ∈ (rectangularBoundary ((1, 0) : ℤ × ℤ) 2).toList at hz
  intro hp
  have hr := rectangularBoundary_subset ((1, 0) : ℤ × ℤ) 2
    (Finset.mem_toList.mp hz)
  have hp' := mem_rectangularBoundary_iff.mp (Finset.mem_toList.mp hp)
  rw [mem_rectangularBox_iff] at hr
  rw [mem_rectangularBox_iff] at hp'
  rcases hp' with ⟨_, hp⟩
  norm_num at hr hp
  omega

/-- The left overlapping rectangle is an exact eligible essential child. -/
theorem nonnestingLeft_eligible :
    EssentialChildGeometry nonnestingLeftGeometry nonnestingParent := by
  have hval : ∀ z ∈ nonnestingLeftGeometry.circuit, nonnestingHeight z = 2 := by
    intro z hz
    exact nonnestingHeight_eq_two (nonnestingLeft_not_parent hz)
  have hcheight : circuitHeight nonnestingLeftGeometry nonnestingHeight = 2 :=
    hval _ (List.head_mem nonnestingLeftGeometry.circuit_ne)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    change z ∈ rectangularBox ((-1, 0) : ℤ × ℤ) 2 at hz
    change z ∈ rectangularBox (0 : ℤ × ℤ) 4
    rw [mem_rectangularBox_iff] at hz ⊢
    norm_num at hz ⊢
    omega
  · change |circuitHeight nonnestingLeftGeometry nonnestingHeight - 0| = 2
    rw [hcheight]
    norm_num
  · intro z hz
    exact (hval z hz).trans hcheight.symm

/-- The right overlapping rectangle is an exact eligible essential child. -/
theorem nonnestingRight_eligible :
    EssentialChildGeometry nonnestingRightGeometry nonnestingParent := by
  have hval : ∀ z ∈ nonnestingRightGeometry.circuit, nonnestingHeight z = 2 := by
    intro z hz
    exact nonnestingHeight_eq_two (nonnestingRight_not_parent hz)
  have hcheight : circuitHeight nonnestingRightGeometry nonnestingHeight = 2 :=
    hval _ (List.head_mem nonnestingRightGeometry.circuit_ne)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    change z ∈ rectangularBox ((1, 0) : ℤ × ℤ) 2 at hz
    change z ∈ rectangularBox (0 : ℤ × ℤ) 4
    rw [mem_rectangularBox_iff] at hz ⊢
    norm_num at hz ⊢
    omega
  · change |circuitHeight nonnestingRightGeometry nonnestingHeight - 0| = 2
    rw [hcheight]
    norm_num
  · intro z hz
    exact (hval z hz).trans hcheight.symm

lemma nonnestingLeft_not_subset_right :
    ¬ nonnestingLeftGeometry.enclosed ⊆ nonnestingRightGeometry.enclosed := by
  intro hsub
  have hl : ((-3, 0) : ℤ × ℤ) ∈ nonnestingLeftGeometry.enclosed := by
    change ((-3, 0) : ℤ × ℤ) ∈ rectangularBox ((-1, 0) : ℤ × ℤ) 2
    norm_num [mem_rectangularBox_iff]
  have hr := hsub hl
  change ((-3, 0) : ℤ × ℤ) ∈ rectangularBox ((1, 0) : ℤ × ℤ) 2 at hr
  norm_num [mem_rectangularBox_iff] at hr

lemma nonnestingRight_not_subset_left :
    ¬ nonnestingRightGeometry.enclosed ⊆ nonnestingLeftGeometry.enclosed := by
  intro hsub
  have hr : ((3, 0) : ℤ × ℤ) ∈ nonnestingRightGeometry.enclosed := by
    change ((3, 0) : ℤ × ℤ) ∈ rectangularBox ((1, 0) : ℤ × ℤ) 2
    norm_num [mem_rectangularBox_iff]
  have hl := hsub hr
  change ((3, 0) : ℤ × ℤ) ∈ rectangularBox ((-1, 0) : ℤ × ℤ) 2 at hl
  norm_num [mem_rectangularBox_iff] at hl

/-- `AllEligibleChildrenNested` is false for the literal current class.  The
obstruction is not a pair of arbitrary finsets: both witnesses above are
actual certified separating geometries and proved eligible children of the
same actual parent. -/
theorem nonnestingParent_not_allEligibleChildrenNested :
    ¬ AllEligibleChildrenNested nonnestingParent := by
  intro hnested
  rcases hnested nonnestingLeftGeometry nonnestingRightGeometry
      nonnestingLeft_eligible nonnestingRight_eligible with hlr | hrl
  · exact nonnestingLeft_not_subset_right hlr
  · exact nonnestingRight_not_subset_left hrl

/-- Package the executable certified counterexample in an existential form. -/
theorem eligible_certified_children_need_not_be_nested :
    ∃ (h : ℤ × ℤ → ℤ) (parent : EssentialLoopDatum h (0 : ℤ × ℤ))
      (γ δ : LoopGeometry (0 : ℤ × ℤ)),
      EssentialChildGeometry γ parent ∧ EssentialChildGeometry δ parent ∧
        ¬ γ.enclosed ⊆ δ.enclosed ∧ ¬ δ.enclosed ⊆ γ.enclosed := by
  exact ⟨nonnestingHeight, nonnestingParent, nonnestingLeftGeometry,
    nonnestingRightGeometry, nonnestingLeft_eligible, nonnestingRight_eligible,
    nonnestingLeft_not_subset_right, nonnestingRight_not_subset_left⟩



/-- A genuine unit-step height forces every eligible circuit to be
adjacency-free, since the height is constant on that circuit. -/
theorem no_adjacent_pair_on_eligible_circuit_of_isHeight {h : ℤ × ℤ → ℤ}
    {v : ℤ × ℤ} {parent : EssentialLoopDatum h v} {γ : LoopGeometry v}
    (hγ : EssentialChildGeometry γ parent) (hh : IsHeight h)
    {z w : ℤ × ℤ} (hz : z ∈ γ.circuit) (hw : w ∈ γ.circuit) :
    ¬ ColoringAdjacent z w := by
  intro hzw
  have habs := (isHeight_iff_adjacent h).mp hh z w hzw
  rw [hγ.2.2 z hz, hγ.2.2 w hw] at habs
  norm_num at habs

/-- The concrete counterexample uses the nonphysical freedom in the current
class.  Two adjacent vertices on the bottom of the parent circuit both have
height zero, which a unit-step square-ice height forbids. -/
theorem nonnestingHeight_not_isHeight : ¬ IsHeight nonnestingHeight := by
  intro hh
  have hz : ((0, -4) : ℤ × ℤ) ∈
      (rectangularBoundary (0 : ℤ × ℤ) 4).toList := by
    simp only [Finset.mem_toList, mem_rectangularBoundary_iff,
      mem_rectangularBox_iff]
    norm_num
  have hw : ((1, -4) : ℤ × ℤ) ∈
      (rectangularBoundary (0 : ℤ × ℤ) 4).toList := by
    simp only [Finset.mem_toList, mem_rectangularBoundary_iff,
      mem_rectangularBox_iff]
    norm_num
  have hzero : nonnestingHeight (0, -4) = 0 := by
    simp [nonnestingHeight, hz]
  have hone : nonnestingHeight (1, -4) = 0 := by
    simp [nonnestingHeight, hw]
  have hadj : ColoringAdjacent ((0, -4) : ℤ × ℤ) (1, -4) := by
    exact Or.inl (by norm_num [east])
  have habs := (isHeight_iff_adjacent nonnestingHeight).mp hh _ _ hadj
  rw [hzero, hone] at habs
  norm_num at habs

/-- The obstruction applies to the proposed global nesting gate, not merely
to one insufficient proof attempt. -/
theorem not_globally_allEligibleChildrenNested :
    ¬ ∀ (h : ℤ × ℤ → ℤ) (parent : EssentialLoopDatum h (0 : ℤ × ℤ)),
      AllEligibleChildrenNested parent := by
  intro hall
  exact nonnestingParent_not_allEligibleChildrenNested
    (hall nonnestingHeight nonnestingParent)

end
end SquareIce.RaySpinka
