import SquareIce.TorusLimit.TorusHeightFKG

/-!
# Holley comparison for finite torus heights with ordered exterior data

This file proves a finite stochastic-comparison step on the same periodic
height lattice that is equivalent to the zero-winding square-ice torus.
No logarithmic moment estimate is assumed or claimed.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

/-- Holley comparison of two normalized uniform weights on finite subsets of
a finite distributive lattice.  The mixed meet/join hypothesis is the actual
Holley lattice condition, not a monotonicity assumption on the weights. -/
lemma uniform_holley_finset {α : Type*} [DistribLattice α] [Fintype α]
    (s t : Finset α) (hs : s.Nonempty) (ht : t.Nonempty)
    (hst : ∀ a ∈ s, ∀ b ∈ t, a ⊓ b ∈ s ∧ a ⊔ b ∈ t)
    (F : α → ℝ) (hF₀ : 0 ≤ F) (hF : Monotone F) :
    (∑ a ∈ s, F a) / s.card ≤ (∑ a ∈ t, F a) / t.card := by
  classical
  let f : α → ℝ := fun a => if a ∈ s then (s.card : ℝ)⁻¹ else 0
  let g : α → ℝ := fun a => if a ∈ t then (t.card : ℝ)⁻¹ else 0
  have hs0 : (0 : ℝ) < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hs
  have ht0 : (0 : ℝ) < (t.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ht
  have hf : ∑ a, f a = 1 := by
    simp [f, Finset.sum_ite_mem, mul_inv_cancel₀ (ne_of_gt hs0)]
  have hg : ∑ a, g a = 1 := by
    simp [g, Finset.sum_ite_mem, mul_inv_cancel₀ (ne_of_gt ht0)]
  have hfg : ∀ a b, f a * g b ≤ f (a ⊓ b) * g (a ⊔ b) := by
    intro a b
    by_cases ha : a ∈ s
    · by_cases hb : b ∈ t
      · obtain ⟨hab₁, hab₂⟩ := hst a ha b hb
        simp [f, g, ha, hb, hab₁, hab₂]
      · simp [f, g, hb]
        positivity
    · simp [f, ha]
      positivity
  have h := holley f g F hF₀
    (fun _ => by positivity) (fun _ => by positivity) hF (hf.trans hg.symm) hfg
  have hleft : (∑ a, F a * f a) = (∑ a ∈ s, F a) / s.card := by
    simp [f, Finset.sum_ite_mem, div_eq_mul_inv, Finset.sum_mul]
  have hright : (∑ a, F a * g a) = (∑ a ∈ t, F a) / t.card := by
    simp [g, Finset.sum_ite_mem, div_eq_mul_inv, Finset.sum_mul]
  rwa [hleft, hright] at h

/-- Fixed values outside a domain.  The functions `ξ` and the domain `D`
are data; no admissibility is asserted until the nonemptiness hypotheses of
the comparison theorem below. -/
def ExteriorBoundary {n : ℕ} [NeZero n] (D : Set Lattice)
    (ξ : Lattice → ℤ) (h : TorusHeight n) : Prop :=
  ∀ x, x ∉ D → h.1.1 x = ξ x

/-- The finite set of periodic heights with prescribed exterior data. -/
def exteriorBoundaryFinset (n : ℕ) [NeZero n] (D : Set Lattice)
    (ξ : Lattice → ℤ) : Finset (TorusHeight n) := by
  classical
  exact Finset.univ.filter fun h => ExteriorBoundary D ξ h

@[simp] lemma mem_exteriorBoundaryFinset {n : ℕ} [NeZero n]
    {D : Set Lattice} {ξ : Lattice → ℤ} {h : TorusHeight n} :
    h ∈ exteriorBoundaryFinset n D ξ ↔ ExteriorBoundary D ξ h := by
  classical
  simp [exteriorBoundaryFinset]

/-- Holley comparison of the uniform periodic-height laws with two ordered
exterior boundary conditions.  Both boundary-conditioned configuration sets
must be nonempty.  The conclusion is an exact finite expectation comparison
for every nonnegative increasing observable. -/
theorem torusHeight_exteriorBoundary_holley (n : ℕ) [NeZero n]
    (D : Set Lattice) (ξ η : Lattice → ℤ)
    (hξ : ∃ h : TorusHeight n, ExteriorBoundary D ξ h)
    (hη : ∃ h : TorusHeight n, ExteriorBoundary D η h)
    (hξη : ∀ x, x ∉ D → ξ x ≤ η x)
    (F : TorusHeight n → ℝ) (hF₀ : 0 ≤ F) (hF : Monotone F) :
    (∑ h ∈ exteriorBoundaryFinset n D ξ, F h) /
        (exteriorBoundaryFinset n D ξ).card ≤
      (∑ h ∈ exteriorBoundaryFinset n D η, F h) /
        (exteriorBoundaryFinset n D η).card := by
  classical
  have hs : (exteriorBoundaryFinset n D ξ).Nonempty := by
    obtain ⟨h, hh⟩ := hξ
    exact ⟨h, mem_exteriorBoundaryFinset.mpr hh⟩
  have ht : (exteriorBoundaryFinset n D η).Nonempty := by
    obtain ⟨h, hh⟩ := hη
    exact ⟨h, mem_exteriorBoundaryFinset.mpr hh⟩
  refine uniform_holley_finset _ _ hs ht ?_ F hF₀ hF
  intro a ha b hb
  rw [mem_exteriorBoundaryFinset] at ha hb
  constructor
  · rw [mem_exteriorBoundaryFinset]
    intro x hx
    simp only [torusHeight_inf_apply]
    rw [ha x hx, hb x hx, min_eq_left (hξη x hx)]
  · rw [mem_exteriorBoundaryFinset]
    intro x hx
    simp only [torusHeight_sup_apply]
    rw [ha x hx, hb x hx, max_eq_right (hξη x hx)]

/-- The same exterior-data sets, represented by their actual zero-winding
square-ice environments through the existing height/environment equivalence. -/
def exteriorBoundaryEnvironmentFinset (n : ℕ) [NeZero n]
    (D : Set Lattice) (ξ : Lattice → ℤ) : Finset (ZeroWindingEnvironment n) :=
  (exteriorBoundaryFinset n D ξ).map (zeroWindingHeightEquiv n).symm.toEmbedding

/-- Holley comparison on actual zero-winding square-ice environments.  The
finite sums are normalized by the cardinalities of the two admissible
boundary sectors, hence are their uniform expectations. -/
theorem zeroWinding_exteriorBoundary_holley (n : ℕ) [NeZero n]
    (D : Set Lattice) (ξ η : Lattice → ℤ)
    (hξ : ∃ h : TorusHeight n, ExteriorBoundary D ξ h)
    (hη : ∃ h : TorusHeight n, ExteriorBoundary D η h)
    (hξη : ∀ x, x ∉ D → ξ x ≤ η x)
    (F : TorusHeight n → ℝ) (hF₀ : 0 ≤ F) (hF : Monotone F) :
    (∑ ω ∈ exteriorBoundaryEnvironmentFinset n D ξ,
        F (zeroWindingHeight ω)) /
        (exteriorBoundaryEnvironmentFinset n D ξ).card ≤
      (∑ ω ∈ exteriorBoundaryEnvironmentFinset n D η,
        F (zeroWindingHeight ω)) /
        (exteriorBoundaryEnvironmentFinset n D η).card := by
  classical
  have heq (h : TorusHeight n) :
      zeroWindingHeight ((zeroWindingHeightEquiv n).symm h) = h :=
    (zeroWindingHeightEquiv n).apply_symm_apply h
  simpa [exteriorBoundaryEnvironmentFinset, heq] using
    torusHeight_exteriorBoundary_holley n D ξ η hξ hη hξη F hF₀ hF

@[simp] lemma mem_exteriorBoundaryEnvironmentFinset {n : ℕ} [NeZero n]
    {D : Set Lattice} {ξ : Lattice → ℤ} {ω : ZeroWindingEnvironment n} :
    ω ∈ exteriorBoundaryEnvironmentFinset n D ξ ↔
      ExteriorBoundary D ξ (zeroWindingHeight ω) := by
  classical
  constructor
  · intro hω
    rw [exteriorBoundaryEnvironmentFinset, Finset.mem_map] at hω
    obtain ⟨h, hh, hω⟩ := hω
    subst ω
    have heq : zeroWindingHeight ((zeroWindingHeightEquiv n).symm h) = h :=
      (zeroWindingHeightEquiv n).apply_symm_apply h
    change ExteriorBoundary D ξ
      (zeroWindingHeight ((zeroWindingHeightEquiv n).symm h))
    rw [heq]
    exact mem_exteriorBoundaryFinset.mp hh
  · intro hω
    rw [exteriorBoundaryEnvironmentFinset, Finset.mem_map]
    exact ⟨zeroWindingHeight ω, mem_exteriorBoundaryFinset.mpr hω,
      (zeroWindingHeightEquiv n).symm_apply_apply ω⟩

/-- The probability of a single-site lower threshold event increases with
ordered exterior boundary data, under the two finite uniform zero-winding
square-ice laws. -/
theorem zeroWinding_exteriorBoundary_threshold_holley (n : ℕ) [NeZero n]
    (D : Set Lattice) (ξ η : Lattice → ℤ)
    (hξ : ∃ h : TorusHeight n, ExteriorBoundary D ξ h)
    (hη : ∃ h : TorusHeight n, ExteriorBoundary D η h)
    (hξη : ∀ x, x ∉ D → ξ x ≤ η x) (x : Lattice) (k : ℤ) :
    (∑ ω ∈ exteriorBoundaryEnvironmentFinset n D ξ,
        if k ≤ (zeroWindingHeight ω).1.1 x then (1 : ℝ) else 0) /
        (exteriorBoundaryEnvironmentFinset n D ξ).card ≤
      (∑ ω ∈ exteriorBoundaryEnvironmentFinset n D η,
        if k ≤ (zeroWindingHeight ω).1.1 x then (1 : ℝ) else 0) /
        (exteriorBoundaryEnvironmentFinset n D η).card := by
  classical
  refine zeroWinding_exteriorBoundary_holley n D ξ η hξ hη hξη
    (fun a => if k ≤ a.1.1 x then (1 : ℝ) else 0) ?_ ?_
  · intro a
    by_cases ha : k ≤ a.1.1 x <;> simp [ha]
  · intro a b hab
    by_cases ha : k ≤ a.1.1 x
    · have hxx : a.1.1 x ≤ b.1.1 x := hab x
      have hb : k ≤ b.1.1 x := ha.trans hxx
      simp [ha, hb]
    · by_cases hb : k ≤ b.1.1 x <;> simp [ha, hb]

end
end SquareIce.TorusLimit
