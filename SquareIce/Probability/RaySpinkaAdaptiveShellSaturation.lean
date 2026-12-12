import SquareIce.Probability.RaySpinkaSimpleDiagonalGeometry

/-! We prove that resampling the interior of a loop preserves its level
and the height difference from its parent (Ray–Spinka, Section 4.1). -/

open scoped BigOperators
namespace SquareIce.RaySpinka.AdaptiveShellSaturation

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.GenuineExplorationLawM2
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Exterior values and the exact old circuit level are fixed; every other
interior value may change. -/
def ShellResampling (δ : LoopGeometry v) (h h' : ℤ × ℤ → ℤ) : Prop :=
  (∀ z, z ∉ δ.enclosed → h' z = h z) ∧
    ∀ z ∈ δ.circuit, h' z = circuitHeight δ h

private lemma circuitHeight_eq_of_shellResampling {δ : LoopGeometry v}
    {h h' : ℤ × ℤ → ℤ} (hR : ShellResampling δ h h') :
    circuitHeight δ h' = circuitHeight δ h := by
  exact hR.2 _ (List.head_mem δ.circuit_ne)

/-- The revealed circuit remains an exact `±2` eligible child after any
interior resampling. -/
theorem essentialChildGeometry_shellResampling {h h' : ℤ × ℤ → ℤ}
    {parent : EssentialLoopDatum h v} {parent' : EssentialLoopDatum h' v}
    {δ : LoopGeometry v} (hδ : EssentialChildGeometry δ parent)
    (hdomains : parent'.certificate.enclosed = parent.certificate.enclosed)
    (hheight : parent'.height = parent.height)
    (hR : ShellResampling δ h h') : EssentialChildGeometry δ parent' := by
  have hc := circuitHeight_eq_of_shellResampling hR
  refine ⟨?_, ?_, ?_⟩
  · rw [hdomains]
    exact hδ.1
  · rw [hc, hheight]
    exact hδ.2.1
  · intro z hz
    rw [hR.2 z hz, hc]

/-- The integrated fixed-child `ShellFiber` is literally a shell-resampling
fibre of actual initial-domain extensions. -/
theorem shellResampling_of_shellFiber {γ δ : LoopGeometry v}
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (h₀ : InteriorExtension γ a H)
    (hδ : EssentialChildGeometry δ (interiorRoot γ a H hH h₀))
    (h : ShellFiber γ δ a H hH h₀ hδ) :
    ShellResampling δ (extendedHeight γ h₀) (extendedHeight γ h.1) := by
  constructor
  · intro z hz
    by_cases hzγ : z ∈ γ.enclosed
    · let zz : (γ.enclosed : Set (ℤ × ℤ)) := ⟨z, hzγ⟩
      have heq := h.2.1 zz hz
      simpa [zz, extendedHeight, extendInterior, hzγ] using heq
    · simp [extendedHeight, extendInterior, hzγ]
  · intro z hz
    have hzγ : z ∈ γ.enclosed := hδ.1 (δ.circuit_subset z hz)
    let zz : (γ.enclosed : Set (ℤ × ℤ)) := ⟨z, hzγ⟩
    have heq := h.2.2 zz hz
    simpa [zz, extendedHeight, extendInterior, hzγ, childLevel] using heq

end
end SquareIce.RaySpinka.AdaptiveShellSaturation
