import SquareIce.Probability.RaySpinkaProposition41AnnulusGeometryClient

set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-!
# Actual native one-scale annulus applicability

The accepted counterexample to the unrestricted count comparison uses an outer
box contained in the selected loop domain. This file tests the complementary
regime on the same genuine selected multiscale-cone trace. At the literal
source scale `a = 3`, the root does not contain the outer box. We prove that
the selected circuit has the complete diamond boundary as its vertex set and
exhibit an actual circuit vertex in the annulus.

The fuel-one trace is not asserted to be stopped. No all-scale comparison,
complete-loop-count mass, source probability estimate, or protected return is
claimed.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Proposition41NativeAnnulus

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open SquareIce.RaySpinka.Proposition41AnnulusGeometry
open SquareIce.RaySpinka.Proposition41AnnulusGeometry.Client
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

/-- At source aspect ratio `a = 3`, the outer square is not contained in the
actual parent domain. -/
theorem sourceScaleObstruction_root_not_contains_a_three (k : ℕ) (hk : 0 < k) :
    ¬vertexBox 0 (2 ^ 3 * k) ⊆ (sourceScaleObstructionRoot k).certificate.enclosed := by
  change ¬vertexBox 0 (2 ^ 3 * k) ⊆ diamond (4 * k + 4)
  have hp : 2 ^ 3 * k = 8 * k := by ring
  rw [hp]
  apply not_vertexBox_zero_subset_diamond
  omega

/-- The actual selected first child meets the `a = 3` annulus at its east
boundary vertex. -/
theorem sourceScaleObstruction_annulusIntersection_a_three (k : ℕ) (hk : 0 < k) :
    ∃ (γ : LoopGeometry 0)
      (hElig : EssentialChildGeometry γ (sourceScaleObstructionRoot k)),
      genuineEssentialTrace 1 (sourceScaleObstructionRoot k) =
        [EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k) hElig] ∧
      LoopIntersectsAnnulus (vertexBox 0 k) (vertexBox 0 (2 ^ 3 * k))
        (EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k) hElig) := by
  obtain ⟨γ, hElig, htrace, hdom, hcircuit⟩ :=
    exists_sourceScaleObstruction_first_loop k hk
  refine ⟨γ, hElig, htrace, ?_⟩
  let e : ℤ × ℤ := (((4 * k + 2 : ℕ) : ℤ), 0)
  have heboundary : e ∈ repeatedCircuit (4 * k + 2) :=
    east_mem_repeatedCircuit (4 * k + 2)
  have he : e ∈ γ.circuit :=
    mem_circuit_of_mem_repeatedCircuit_of_enclosed_eq_diamond
      hdom hcircuit heboundary
  refine ⟨e, he, ?_, ?_⟩
  · have hp : 2 ^ 3 * k = 8 * k := by ring
    rw [hp]
    exact east_mem_vertexBox_zero (by omega)
  · exact east_not_mem_vertexBox_zero (by omega)

/-- The valid root-non-enclosure regime really does repair the one-scale
comparison on the actual native trace used by the old counterexample. -/
theorem sourceScaleObstruction_outsideCount_le_annulusIntersectionCount_a_three
    (k : ℕ) (hk : 200 ≤ k) :
    outsideCount (vertexBox 0 k)
        (genuineDomainTrace 1 (sourceScaleObstructionRoot k)) ≤
      annulusIntersectionCount (vertexBox 0 k) (vertexBox 0 (2 ^ 3 * k))
        (genuineEssentialTrace 1 (sourceScaleObstructionRoot k)) := by
  obtain ⟨γ, hElig, htrace, hcross⟩ :=
    sourceScaleObstruction_annulusIntersection_a_three k (by omega)
  apply outsideCount_le_annulusIntersectionCount_of_root_not_contains
    (vertexBox 0 k) (vertexBox 0 (2 ^ 3 * k)) 1 (sourceScaleObstructionRoot k)
    (sourceScaleObstruction_root_not_contains_a_three k (by omega))
  intro δ hδ _hout _hnouter
  rw [htrace] at hδ
  simp only [List.mem_singleton] at hδ
  subst δ
  exact hcross

/-- The same selected child is an outside loop and contributes exactly one to
both counts at the valid scale. -/
theorem sourceScaleObstruction_counts_eq_one_a_three (k : ℕ) (hk : 0 < k) :
    ∃ (γ : LoopGeometry 0)
      (hElig : EssentialChildGeometry γ (sourceScaleObstructionRoot k)),
      genuineEssentialTrace 1 (sourceScaleObstructionRoot k) =
        [EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k) hElig] ∧
      outsideCount (vertexBox 0 k)
        (essentialDomains [EssentialLoopDatum.ofGeometry γ
          (sourceScaleObstructionRoot k) hElig]) = 1 ∧
      annulusIntersectionCount (vertexBox 0 k) (vertexBox 0 (2 ^ 3 * k))
        [EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k) hElig] = 1 := by
  obtain ⟨γ, hElig, htrace, hdom, hcircuit⟩ :=
    exists_sourceScaleObstruction_first_loop k hk
  have hout : ¬(EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k)
      hElig).certificate.enclosed ⊆ vertexBox 0 k := by
    change ¬γ.enclosed ⊆ vertexBox 0 k
    rw [hdom]
    exact not_diamond_subset_vertexBox_zero (by omega)
  let e : ℤ × ℤ := (((4 * k + 2 : ℕ) : ℤ), 0)
  have he : e ∈ γ.circuit :=
    mem_circuit_of_mem_repeatedCircuit_of_enclosed_eq_diamond
      hdom hcircuit (east_mem_repeatedCircuit (4 * k + 2))
  have hcross : LoopIntersectsAnnulus (vertexBox 0 k) (vertexBox 0 (2 ^ 3 * k))
      (EssentialLoopDatum.ofGeometry γ (sourceScaleObstructionRoot k) hElig) := by
    refine ⟨e, he, ?_, east_not_mem_vertexBox_zero (by omega)⟩
    have hp : 2 ^ 3 * k = 8 * k := by ring
    rw [hp]
    exact east_mem_vertexBox_zero (by omega)
  refine ⟨γ, hElig, htrace, ?_, ?_⟩
  · rw [outsideCount_essentialDomains]
    simp only [List.countP_cons, List.countP_nil, hout]
    norm_num
  · simp only [annulusIntersectionCount, List.countP_cons, List.countP_nil,
      hcross]
    norm_num

end
end SquareIce.RaySpinka.Proposition41NativeAnnulus
