import SquareIce.Probability.RaySpinkaProposition41AnnulusGeometry

set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-! We compare the diamond and the square in the annulus estimates of Ray and Spinka, Proposition 4.1. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Proposition41NativeAnnulus

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open SquareIce.RaySpinka.Proposition41AnnulusGeometry
open LoopGeometry

noncomputable section

local instance nativeAnnulusPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Membership in a centred `vertexBox` in coordinate `natAbs` form. -/
lemma mem_vertexBox_zero_iff_natAbs {z : ℤ × ℤ} {r : ℕ} :
    z ∈ vertexBox 0 r ↔ z.1.natAbs ≤ r ∧ z.2.natAbs ≤ r := by
  constructor
  · intro hz
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc,
      Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add] at hz
    omega
  · intro hz
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc,
      Prod.fst_zero, Prod.snd_zero, zero_sub, zero_add]
    omega

/-- The east extreme point is on the complete Manhattan boundary. -/
lemma east_mem_repeatedCircuit (n : ℕ) :
    ((n : ℤ), 0) ∈ repeatedCircuit n := by
  rw [mem_repeatedCircuit_iff]
  simp [latticeRadius]

/-- An east extreme point belongs to every sufficiently large centred box. -/
lemma east_mem_vertexBox_zero {n r : ℕ} (hnr : n ≤ r) :
    ((n : ℤ), 0) ∈ vertexBox 0 r := by
  rw [mem_vertexBox_zero_iff_natAbs]
  simp only [Int.natAbs_natCast, Int.natAbs_zero]
  omega

/-- An east extreme point is outside every strictly smaller centred box. -/
lemma east_not_mem_vertexBox_zero {n k : ℕ} (hkn : k < n) :
    ((n : ℤ), 0) ∉ vertexBox 0 k := by
  rw [mem_vertexBox_zero_iff_natAbs]
  simp only [Int.natAbs_natCast, Int.natAbs_zero]
  omega

/-- A sufficiently large centred square is not contained in a diamond. -/
lemma not_vertexBox_zero_subset_diamond {n r : ℕ} (hnr : n < 2 * r) :
    ¬vertexBox 0 r ⊆ diamond n := by
  intro hsub
  have hzbox : ((r : ℤ), (r : ℤ)) ∈ vertexBox 0 r := by
    rw [mem_vertexBox_zero_iff_natAbs]
    simp
  have hz := hsub hzbox
  rw [mem_diamond_iff_latticeRadius] at hz
  simp only [latticeRadius, Int.natAbs_natCast] at hz
  omega

/-- The complete diamond cannot lie in a strictly smaller centred square. -/
lemma not_diamond_subset_vertexBox_zero {n k : ℕ} (hkn : k < n) :
    ¬diamond n ⊆ vertexBox 0 k := by
  intro hsub
  exact east_not_mem_vertexBox_zero hkn
    (hsub (repeatedCircuit_subset_diamond (east_mem_repeatedCircuit n)))

/-- Every boundary point of a certified loop with the same diamond enclosure
is on its circuit. The converse inclusion is the input `hcircuit`; this proof
uses Jordan separation and an outward neighbour, not circuit simplicity. -/
theorem mem_circuit_of_mem_repeatedCircuit_of_enclosed_eq_diamond
    {n : ℕ} {γ : LoopGeometry 0}
    (hdom : γ.enclosed = diamond n)
    (hcircuit : ∀ z ∈ γ.circuit, z ∈ repeatedCircuit n)
    {z : ℤ × ℤ} (hz : z ∈ repeatedCircuit n) : z ∈ γ.circuit := by
  by_contra hzc
  have hzD : z ∈ γ.enclosed := by
    rw [hdom]
    exact repeatedCircuit_subset_diamond hz
  obtain ⟨w, hwD, hwz⟩ := exists_adjacent_outside_diamond_of_mem_repeatedCircuit hz
  have hzw : ColoringAdjacent z w := coloringAdjacent_symm hwz
  have hwC : w ∉ γ.circuit := by
    intro hw
    exact hwD (repeatedCircuit_subset_diamond (hcircuit w hw))
  have hwE : w ∉ γ.enclosed := by
    rw [hdom]
    exact hwD
  have hwReach : Relation.ReflTransGen (AvoidingColoringStep γ.circuit) w γ.exterior := by
    by_contra hnreach
    exact hwE ((γ.separates w).mpr (Or.inr hnreach))
  have hzReach : Relation.ReflTransGen (AvoidingColoringStep γ.circuit) z γ.exterior :=
    Relation.ReflTransGen.head ⟨hzw, hzc, hwC⟩ hwReach
  exact (((γ.separates z).mp hzD).resolve_left hzc) hzReach

/-- Exact vertex-set equivalence for a circuit forced onto a complete diamond
boundary and having the corresponding full diamond enclosure. -/
theorem mem_circuit_iff_mem_repeatedCircuit_of_enclosed_eq_diamond
    {n : ℕ} {γ : LoopGeometry 0}
    (hdom : γ.enclosed = diamond n)
    (hcircuit : ∀ z ∈ γ.circuit, z ∈ repeatedCircuit n)
    {z : ℤ × ℤ} : z ∈ γ.circuit ↔ z ∈ repeatedCircuit n :=
  ⟨hcircuit z, mem_circuit_of_mem_repeatedCircuit_of_enclosed_eq_diamond
    hdom hcircuit⟩

/-- Unit addition increases integer `natAbs` by at most one. -/
lemma natAbs_add_one_le_succ (x : ℤ) : (x + 1).natAbs ≤ x.natAbs + 1 := by
  simpa using Int.natAbs_add_le x 1

/-- Unit subtraction increases integer `natAbs` by at most one. -/
lemma natAbs_sub_one_le_succ (x : ℤ) : (x - 1).natAbs ≤ x.natAbs + 1 := by
  simpa using Int.natAbs_sub_le x 1

/-- Each coordinate changes by at most one across a diagonal edge. -/
lemma diagonalAdjacent_natAbs_le {a b : ℤ × ℤ} (hab : DiagonalAdjacent a b) :
    a.1.natAbs ≤ b.1.natAbs + 1 ∧ a.2.natAbs ≤ b.2.natAbs + 1 := by
  rcases hab with h | h | h | h
  · have hx : b.1 = a.1 + 1 := by rw [h]; rfl
    have hy : b.2 = a.2 + 1 := by rw [h]; rfl
    constructor
    · have he : a.1 = b.1 - 1 := by omega
      rw [he]
      exact natAbs_sub_one_le_succ _
    · have he : a.2 = b.2 - 1 := by omega
      rw [he]
      exact natAbs_sub_one_le_succ _
  · have hx : b.1 = a.1 - 1 := by rw [h]; rfl
    have hy : b.2 = a.2 - 1 := by rw [h]; rfl
    constructor
    · have he : a.1 = b.1 + 1 := by omega
      rw [he]
      exact natAbs_add_one_le_succ _
    · have he : a.2 = b.2 + 1 := by omega
      rw [he]
      exact natAbs_add_one_le_succ _
  · have hx : b.1 = a.1 + 1 := by rw [h]; rfl
    have hy : b.2 = a.2 - 1 := by rw [h]; rfl
    constructor
    · have he : a.1 = b.1 - 1 := by omega
      rw [he]
      exact natAbs_sub_one_le_succ _
    · have he : a.2 = b.2 + 1 := by omega
      rw [he]
      exact natAbs_add_one_le_succ _
  · have hx : b.1 = a.1 - 1 := by rw [h]; rfl
    have hy : b.2 = a.2 + 1 := by rw [h]; rfl
    constructor
    · have he : a.1 = b.1 + 1 := by omega
      rw [he]
      exact natAbs_add_one_le_succ _
    · have he : a.2 = b.2 - 1 := by omega
      rw [he]
      exact natAbs_sub_one_le_succ _

/-- A one-coordinate buffer gives the exact no-jump premise for diagonal
circuits between two centred vertex boxes. -/
theorem no_outer_to_inner_jump_diagonal_vertexBox_zero {inner outer : ℕ}
    (hgap : inner + 2 ≤ outer) :
    ∀ a b, DiagonalAdjacent a b →
      a ∉ vertexBox 0 outer → b ∈ vertexBox 0 inner → False := by
  intro a b hab ha hb
  rw [mem_vertexBox_zero_iff_natAbs] at ha hb
  have hstep := diagonalAdjacent_natAbs_le hab
  have h₁ : a.1.natAbs ≤ inner + 1 := by omega
  have h₂ : a.2.natAbs ≤ inner + 1 := by omega
  have ha' : outer < a.1.natAbs ∨ outer < a.2.natAbs := by
    by_cases h₁ : a.1.natAbs ≤ outer
    · by_cases h₂ : a.2.natAbs ≤ outer
      · exact (ha ⟨h₁, h₂⟩).elim
      · exact Or.inr (Nat.lt_of_not_ge h₂)
    · exact Or.inl (Nat.lt_of_not_ge h₁)
  rcases ha' with ha' | ha' <;> omega

end
end SquareIce.RaySpinka.Proposition41NativeAnnulus
