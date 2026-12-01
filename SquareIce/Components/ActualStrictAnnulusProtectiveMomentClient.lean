import SquareIce.Components.ActualStrictAnnulusProtectiveMoment

/-!
# Two-face client of whole-region enclosing-circuit protection

The region has two distinct adjacent faces.  One common exceptional event
controls both anchor increments, and the displayed conclusion is evaluated at
the non-anchor face.  The strict cut-arm tail and fourth-moment cap remain the
actual inputs; no protective-event probability is supplied separately.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set Classical

namespace SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit

open SquareIce Components InfiniteVolume TorusLimit
open SquareIce.ComponentBandBridge

noncomputable section

/-- At inner radius four and outer radius eight, the two-face rooted region
has second-moment scale factor exactly `(1/2)^(beta/2)`. -/
theorem integral_twoFace_normalizedIncrementBetween_sq_le_one_half
    {D : StationaryModel} {ι : Type*} [Countable ι]
    (B : AEActualBandData D ι)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (a : Lattice) (hscale : 33 ≤ B.scale) {M : ℝ}
    (hM : ∀ x ∈ ({a, a + (1, 0)} : Set Lattice),
      (∫ ω, normalizedIncrementBetween B a x ω ^ 4 ∂D.π) ≤ M) :
    (∫ ω, normalizedIncrementBetween B a (a + (1, 0)) ω ^ 2 ∂D.π) ≤
      Real.sqrt (2 * M) * ((1 : ℝ) / 2) ^ (E.beta / 2) := by
  let S : Set Lattice := {a, a + (1, 0)}
  have haS : a ∈ S := by simp [S]
  have hxS : a + (1, 0) ∈ S := by simp [S]
  have hstep : Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a (a + (1, 0)) :=
    Relation.ReflTransGen.tail Relation.ReflTransGen.refl
      ⟨Or.inl rfl, haS, hxS⟩
  have hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w := by
    intro w hw
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact hstep
  have hinner : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊(4 : ℝ)⌋₊ := by
    intro w hw
    norm_num
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · simp
    · simp only [Prod.fst_add, Prod.snd_add]
      omega
  have houter : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊(8 : ℝ)⌋₊ := by
    intro w hw
    norm_num
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · simp
    · simp only [Prod.fst_add, Prod.snd_add]
      omega
  have hs : 1 + 4 * (⌊(8 : ℝ)⌋₊ : ℝ) ≤ B.scale := by
    norm_num
    exact hscale
  have hmain := integral_normalizedIncrementBetween_sq_le_of_strictJordanCutArmTails_rpow
    B E hK (a := a) (R := (8 : ℝ)) (r := (4 : ℝ)) (M := M)
    (by norm_num) (by norm_num) S hinner houter hroot hs
    (by simpa only [S] using hM)
  have hx := hmain (a + (1, 0)) hxS
  norm_num at hx ⊢
  exact hx

end
end SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit
