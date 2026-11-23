import SquareIce.TorusLimit.ZeroWindingFiniteDLR

/-!
# Nested finite-volume DLR consistency for zero-winding square ice

The finite-volume exterior-height kernels form a consistent family: freezing
less data outside a larger domain and then resampling the smaller domain gives
back the larger-domain exterior fibre law.  The proof uses the exact cardinal
normalizations of the literal zero-winding environment fibres.

This is a nested finite-volume statement about the original kernels.  It does
not construct an infinite-volume kernel or prove thermodynamic DLR, DKKLM
exterior control, or uniqueness of a Gibbs limit.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

local instance nestedDLRPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Uniform relation-fibre kernels are consistent under refinement.  Here `s`
refines `r`: the larger `r`-fibre law followed by an `s`-fibre resampling is
again the original `r`-fibre law. -/
theorem uniformRelationFiberLaw_bind_of_refinement {α : Type*} [Fintype α]
    {r s : α → α → Prop}
    (hr_refl : ∀ x, r x x)
    (hr_symm : ∀ {x y}, r x y → r y x)
    (hr_trans : ∀ {x y z}, r x y → r y z → r x z)
    (hs_refl : ∀ x, s x x)
    (hs_symm : ∀ {x y}, s x y → s y x)
    (hs_trans : ∀ {x y z}, s x y → s y z → s x z)
    (hrefine : ∀ {x y}, s x y → r x y) (x : α) :
    (uniformRelationFiberLaw r hr_refl x).bind
        (uniformRelationFiberLaw s hs_refl) =
      uniformRelationFiberLaw r hr_refl x := by
  classical
  apply PMF.ext
  intro z
  rw [PMF.bind_apply, tsum_fintype]
  simp_rw [uniformRelationFiberLaw_apply hr_refl hr_symm hr_trans,
    uniformRelationFiberLaw_apply hs_refl hs_symm hs_trans]
  by_cases hzx : r z x
  · rw [if_pos hzx]
    have hterm (y : α) :
        (if r y x then (Fintype.card (RelationFiber r y) : ℝ≥0∞)⁻¹ else 0) *
            (if s z y then (Fintype.card (RelationFiber s z) : ℝ≥0∞)⁻¹ else 0) =
          if s z y then
            (Fintype.card (RelationFiber r z) : ℝ≥0∞)⁻¹ *
              (Fintype.card (RelationFiber s z) : ℝ≥0∞)⁻¹
          else 0 := by
      by_cases hzy : s z y
      · have hrzy : r z y := hrefine hzy
        have hryx : r y x := hr_trans (hr_symm hrzy) hzx
        have hcard : Fintype.card (RelationFiber r y) =
            Fintype.card (RelationFiber r z) :=
          Fintype.card_congr
            (relationFiberEquiv (r := r) hr_symm hr_trans (hr_symm hrzy))
        simp only [hryx, hzy, if_true]
        rw [hcard]
      · simp only [hzy, if_false, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcardS : (Finset.univ.filter fun y : α => s z y).card =
        Fintype.card (RelationFiber s z) := by
      rw [← Fintype.card_subtype]
    rw [hcardS]
    let S := Fintype.card (RelationFiber s z)
    have hSpos : 0 < S := by
      exact Fintype.card_pos_iff.mpr ⟨⟨z, hs_refl z⟩⟩
    have hS0 : (S : ℝ≥0∞) ≠ 0 := by exact_mod_cast hSpos.ne'
    have hStop : (S : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top S
    calc
      (S : ℝ≥0∞) * ((Fintype.card (RelationFiber r z) : ℝ≥0∞)⁻¹ * (S : ℝ≥0∞)⁻¹) =
          (Fintype.card (RelationFiber r z) : ℝ≥0∞)⁻¹ * ((S : ℝ≥0∞) * (S : ℝ≥0∞)⁻¹) := by
        ac_rfl
      _ = (Fintype.card (RelationFiber r z) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel hS0 hStop, mul_one]
  · rw [if_neg hzx]
    apply Finset.sum_eq_zero
    intro y hy
    by_cases hzy : s z y
    · have hrzy : r z y := hrefine hzy
      have hryx : ¬ r y x := fun h => hzx (hr_trans hrzy h)
      simp only [hryx, if_false, zero_mul]
    · simp only [hzy, if_false, mul_zero]

/-- Enlarging the resampled domain coarsens the exterior-height relation. -/
lemma sameZeroWindingExterior_mono {n : ℕ} [NeZero n]
    {D Δ : Set Lattice} (hΔD : Δ ⊆ D) {ω η : ZeroWindingEnvironment n}
    (h : SameZeroWindingExterior Δ ω η) : SameZeroWindingExterior D ω η := by
  intro x hxD
  exact h x (fun hxΔ => hxD (hΔD hxΔ))

/-- **Nested finite-volume DLR consistency of the actual exterior kernels.**
Resampling first in the larger domain `D` and then in `Δ ⊆ D` gives the same
law as the larger-domain resampling alone. -/
theorem zeroWindingExteriorConditionalLaw_bind_of_subset {n : ℕ} [NeZero n]
    {D Δ : Set Lattice} (hΔD : Δ ⊆ D) (ω : ZeroWindingEnvironment n) :
    (zeroWindingExteriorConditionalLaw n D ω).bind
        (zeroWindingExteriorConditionalLaw n Δ) =
      zeroWindingExteriorConditionalLaw n D ω := by
  exact uniformRelationFiberLaw_bind_of_refinement
    (r := SameZeroWindingExterior D) (s := SameZeroWindingExterior Δ)
    (sameZeroWindingExterior_refl D) sameZeroWindingExterior_symm
    sameZeroWindingExterior_trans (sameZeroWindingExterior_refl Δ)
    sameZeroWindingExterior_symm sameZeroWindingExterior_trans
    (fun h => sameZeroWindingExterior_mono hΔD h) ω

/-- Measure-kernel form of nested DLR consistency for the original normalized
zero-winding height fibres. -/
theorem zeroWindingExteriorConditionalMeasure_bind_of_subset {n : ℕ} [NeZero n]
    {D Δ : Set Lattice} (hΔD : Δ ⊆ D) (ω : ZeroWindingEnvironment n) :
    (zeroWindingExteriorConditionalLaw n D ω).toMeasure.bind
        (fun η => (zeroWindingExteriorConditionalLaw n Δ η).toMeasure) =
      (zeroWindingExteriorConditionalLaw n D ω).toMeasure := by
  calc
    (zeroWindingExteriorConditionalLaw n D ω).toMeasure.bind
        (fun η => (zeroWindingExteriorConditionalLaw n Δ η).toMeasure) =
      ((zeroWindingExteriorConditionalLaw n D ω).bind
        (zeroWindingExteriorConditionalLaw n Δ)).toMeasure :=
      pmf_toMeasure_bind _ _
    _ = (zeroWindingExteriorConditionalLaw n D ω).toMeasure :=
      congrArg PMF.toMeasure (zeroWindingExteriorConditionalLaw_bind_of_subset hΔD ω)

end
end SquareIce.TorusLimit
