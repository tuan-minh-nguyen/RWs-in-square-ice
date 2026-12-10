import SquareIce.Probability.DCKMOBoundaryTraceLaw
import SquareIce.Probability.DCKMOStripComparison

/-!
# Integrating an inner estimate over an exterior observation

For each realized signed boundary trace, replacing the inner height
preserves observations of the exterior and the trace. The finite
spatial Markov factorization can therefore be averaged over the
signed traces in the observation.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Set MeasureTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.SignedCrossingSign SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private theorem real_inter_boundaryTrace_eq_mul {D E : Set Lattice} [Fintype E]
    {C : PlanarBoundaryData E} [Admissible C] (hDE : D ⊆ E) (B : Set D) (H : SignedHom C)
    (hsep : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ B)
    (houter : ∀ u : D, Set.inclusion hDE u ∈ C.boundary → u ∈ B)
    (F : Set (SignedHom C))
    (hF : ∀ g h : SignedHom C, (∀ v : E, v.1 ∉ D → g.1.1 v = h.1.1 v) →
      (∀ u ∈ B, g.1.1 (Set.inclusion hDE u) = h.1.1 (Set.inclusion hDE u)) → (g ∈ F ↔ h ∈ F))
    (P : (D → ℤ) → Prop) :
    let μ := planarSignedUniformMeasure C
    let A := {k : BoundaryTraceHom hDE B H.1 | P k.1.1}
    let G := {g : SignedHom C | P (g.1.1 ∘ Set.inclusion hDE)}
    μ.real ((G ∩ F) ∩ boundaryTraceEvent hDE B H) =
      ((Nat.card A : ℝ) / Nat.card (BoundaryTraceHom hDE B H.1)) *
        μ.real (F ∩ boundaryTraceEvent hDE B H) := by
  classical
  intro μ A G
  let Z := boundaryTraceEvent hDE B H
  let e := boundaryTraceEquiv hDE B H hsep houter
  let W := {g : boundaryTraceExterior hDE B H | g.1.1 ∈ F}
  have hmem (g : Z) : g.1 ∈ F ↔ (e g).2 ∈ W := by
    exact hF g.1 (e g).2.1.1 (fun v hv =>
      (replaceBoundaryTraceInterior_apply_outside hDE B H hsep houter g
        (restrictBoundaryTrace hDE B H (boundaryTraceReference hDE B H)) v hv).symm)
      (fun x hx => (g.2 x hx).trans ((e g).2.1.2 x hx).symm)
  have hin : Subtype.val '' (e ⁻¹' (A ×ˢ W)) = (G ∩ F) ∩ Z := by
    ext g
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨⟨hh.1, (hmem h).mpr hh.2⟩, h.2⟩
    · rintro ⟨⟨hg, hF'⟩, hz⟩
      exact ⟨⟨g, hz⟩, ⟨hg, (hmem ⟨g, hz⟩).mp hF'⟩, rfl⟩
  have hout : Subtype.val '' (e ⁻¹' (Set.univ ×ˢ W)) = F ∩ Z := by
    ext g
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨(hmem h).mpr hh.2, h.2⟩
    · rintro ⟨hf, hz⟩
      exact ⟨⟨g, hz⟩, ⟨Set.mem_univ _, (hmem ⟨g, hz⟩).mp hf⟩, rfl⟩
  have h₁ := boundaryTrace_joint_real hDE B H hsep houter A W
  have h₂ := boundaryTrace_joint_real hDE B H hsep houter Set.univ W
  change μ.real (Subtype.val '' (e ⁻¹' (A ×ˢ W))) / μ.real Z = _ at h₁
  change μ.real (Subtype.val '' (e ⁻¹' (Set.univ ×ˢ W))) / μ.real Z = _ at h₂
  let _ : Nonempty (BoundaryTraceHom hDE B H.1) :=
    ⟨restrictBoundaryTrace hDE B H (boundaryTraceReference hDE B H)⟩
  let _ : Finite (BoundaryTraceHom hDE B H.1) := finite_boundaryTraceHom hDE B H hsep houter
  have hcard : (Nat.card (BoundaryTraceHom hDE B H.1) : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast Nat.card_pos)
  rw [hin] at h₁
  rw [hout, Nat.card_congr (Equiv.Set.univ _), div_self hcard, one_mul] at h₂
  rw [← h₂, ← mul_div_assoc] at h₁
  exact (div_left_inj' (boundaryTraceEvent_probability_pos hDE B H).ne').mp h₁

/-- An inner lower bound on every signed trace realized by an
exterior event integrates to a joint probability on that event. -/
theorem real_mul_le_joint_of_boundaryTrace_lower {D E : Set Lattice} [Fintype E]
    {C : PlanarBoundaryData E} [Admissible C] (hDE : D ⊆ E) (B : Set D)
    (hsep : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ B)
    (houter : ∀ u : D, Set.inclusion hDE u ∈ C.boundary → u ∈ B)
    (F : Set (SignedHom C))
    (hF : ∀ g h : SignedHom C, (∀ v : E, v.1 ∉ D → g.1.1 v = h.1.1 v) →
      (∀ u ∈ B, g.1.1 (Set.inclusion hDE u) = h.1.1 (Set.inclusion hDE u)) → (g ∈ F ↔ h ∈ F))
    (P : (D → ℤ) → Prop) {c : ℝ}
    (hP : ∀ (H : SignedHom C), H ∈ F →
      c ≤ (Nat.card {g : BoundaryTraceHom hDE B H.1 // P g.1.1} : ℝ) /
        Nat.card (BoundaryTraceHom hDE B H.1)) :
    let μ := planarSignedUniformMeasure C
    c * μ.real F ≤ μ.real ({g : SignedHom C | P (g.1.1 ∘ Set.inclusion hDE)} ∩ F) := by
  classical
  intro μ
  let G := {g : SignedHom C | P (g.1.1 ∘ Set.inclusion hDE)}
  let f := boundaryTraceValues (C := C) hDE B
  let _ : Fintype (Set.range f) := Fintype.ofFinite _
  change c * μ.real F ≤ μ.real (G ∩ F)
  rw [planarSignedUniformMeasure_real_eq_sum_boundaryTrace hDE B F,
    planarSignedUniformMeasure_real_eq_sum_boundaryTrace hDE B (G ∩ F), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  let T := f ⁻¹' {z.1}
  change c * μ.real (F ∩ T) ≤ μ.real ((G ∩ F) ∩ T)
  by_cases h : (F ∩ T).Nonempty
  · obtain ⟨H, hH⟩ := h
    have he : boundaryTraceEvent hDE B H = T := by
      rw [boundaryTraceEvent_eq_preimage]
      exact congrArg (fun x => f ⁻¹' {x}) hH.2
    rw [← he, real_inter_boundaryTrace_eq_mul hDE B H hsep houter F hF P]
    exact mul_le_mul_of_nonneg_right (hP H hH.1) measureReal_nonneg
  · have hz : F ∩ T = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [hz, measureReal_empty, mul_zero]
    exact measureReal_nonneg

end SquareIce.RaySpinka.DCKMOBoundaryPushing
