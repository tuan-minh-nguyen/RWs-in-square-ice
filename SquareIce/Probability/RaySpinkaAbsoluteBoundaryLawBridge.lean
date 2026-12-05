import SquareIce.Probability.RaySpinkaExactObservationRecursion

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! The common bounded carrier does not impose any additional bound on an
admissible finite exact absolute-boundary law. -/
open SquareIce InfiniteVolume ProbabilityTheory
namespace SquareIce.RaySpinka.ExactAbsoluteObservation
open SquareIce.RaySpinkaPlanarFKG
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {D : Set Lattice} [Fintype D]

abbrev AbsoluteBoundaryHeight (S : Set D) (a : D → ℤ) :=
  {h : PlanarHeight D // ∀ v ∈ S, |h.1 v| = a v}

/-- A finite admissible law is contained in a common bounded ambient law. -/
theorem exists_absoluteBoundary_bound (S : Set D) (a : D → ℤ)
    [Finite (AbsoluteBoundaryHeight S a)] :
    ∃ M : ℕ, ∀ h : AbsoluteBoundaryHeight S a, ∀ v, |h.1.1 v| ≤ (M : ℤ) := by
  let _ : Fintype (AbsoluteBoundaryHeight S a) := Fintype.ofFinite _
  let f : AbsoluteBoundaryHeight S a × D → ℕ := fun p => (p.1.1.1 p.2).natAbs
  let M := (Finset.univ : Finset (AbsoluteBoundaryHeight S a × D)).sup f
  refine ⟨M, ?_⟩
  intro h v
  have hle : f (h,v) ≤ M := Finset.le_sup (Finset.mem_univ (h,v))
  change (h.1.1 v).natAbs ≤ M at hle
  rw [← Int.natCast_natAbs]
  exact_mod_cast hle

theorem exists_common_absoluteBoundary_bound (S : Set D) (a b : D → ℤ)
    [Finite (AbsoluteBoundaryHeight S a)] [Finite (AbsoluteBoundaryHeight S b)] :
    ∃ M : ℕ,
      (∀ h : AbsoluteBoundaryHeight S a, ∀ v, |h.1.1 v| ≤ (M : ℤ)) ∧
      (∀ h : AbsoluteBoundaryHeight S b, ∀ v, |h.1.1 v| ≤ (M : ℤ)) := by
  obtain ⟨A,hA⟩ := exists_absoluteBoundary_bound S a
  obtain ⟨B,hB⟩ := exists_absoluteBoundary_bound S b
  refine ⟨max A B, ?_, ?_⟩
  · intro h v
    have hh := hA h v
    omega
  · intro h v
    have hh := hB h v
    omega

/-- The actual admissible finite height set and the bounded observation
fibre have exactly the same elements. -/
def absoluteBoundary_equiv (S : Set D) (a : D → ℤ) (M : ℕ)
    (hM : ∀ h : AbsoluteBoundaryHeight S a, ∀ v, |h.1.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := D) M)] :
    AbsoluteBoundaryHeight S a ≃ ExactSignedFibre (boundedSignedData M) S a where
  toFun h := ⟨⟨h.1, (boundedSignedCondition_iff M h.1).mpr (hM h)⟩, h.2⟩
  invFun h := ⟨h.1.1, h.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

omit [Fintype D] in
/-- The uniform law is transported with no reweighting. -/
theorem absoluteBoundary_uniform_map (S : Set D) (a : D → ℤ) (M : ℕ)
    [Fintype (AbsoluteBoundaryHeight S a)] [Nonempty (AbsoluteBoundaryHeight S a)]
    (hM : ∀ h : AbsoluteBoundaryHeight S a, ∀ v, |h.1.1 v| ≤ (M : ℤ))
    [Admissible (boundedSignedData (D := D) M)]
    [Nonempty (ExactSignedFibre (boundedSignedData (D := D) M) S a)] :
    (PMF.uniformOfFintype (AbsoluteBoundaryHeight S a)).map
      (absoluteBoundary_equiv S a M hM) =
        PMF.uniformOfFintype (ExactSignedFibre (boundedSignedData M) S a) :=
  map_uniform_equiv (absoluteBoundary_equiv S a M hM)

end
end SquareIce.RaySpinka.ExactAbsoluteObservation
