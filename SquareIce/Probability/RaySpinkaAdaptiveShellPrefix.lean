import SquareIce.Probability.RaySpinkaAdaptiveShellSaturation
import SquareIce.Probability.RaySpinkaGenuineExplorationHistory

set_option maxHeartbeats 800000

/-!
# First-stage adaptive prefix saturation

This module connects the general outermost-shell resampling theorem to the
existing arbitrary-fuel genuine-history interface. On a surviving history of
positive fuel, stage-one reflection is precisely a resampling of the actual
first selected shell. Therefore the literal domain and integer level in the
first prefix trace are fixed.

Only the first nonempty prefix is treated here. A deeper-prefix theorem must
also establish that reflection inside a descendant fixes every earlier
circuit; no such extra assertion is introduced as a premise.
-/

open scoped BigOperators
namespace SquareIce.RaySpinka.AdaptiveShellSaturation

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- At a surviving first stage, the actual history reflection is a shell
resampling of the literally selected first child. -/
theorem shellResampling_stageReflection_one (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hstrict : StrictStageInterior γ a H hH n 1)
    (h : SurvivingExtension γ a H hH n) {δ : LoopGeometry v}
    (hselect : genuineOutermostEssentialGeometry?
      (interiorRoot γ a H hH h.1) = some δ) :
    ShellResampling δ (extendedHeight γ h.1)
      (extendedHeight γ (stageReflection γ a ha H hH n 1 hstrict h)) := by
  let root := interiorRoot γ a H hH h.1
  have hδ := genuineOutermostEssentialGeometry?_eligible hselect
  let child := EssentialLoopDatum.ofGeometry δ root hδ
  have htrace : genuineEssentialTrace 1 root = [child] := by
    simpa [child] using genuineEssentialTrace_eq_cons (fuel := 0) hselect
  have hparent : stageParent root 1 = child := by
    simp [stageParent, htrace]
  constructor
  · intro z hz
    rw [extendedHeight_stageReflection γ a ha H hH n 1 hstrict h]
    apply stageReflectedHeight_of_not_mem
    rwa [hparent]
  · intro z hz
    rw [extendedHeight_stageReflection γ a ha H hH n 1 hstrict h]
    have hzparent : z ∈ (stageParent root 1).certificate.enclosed := by
      rw [hparent]
      exact δ.circuit_subset z hz
    rw [stageReflectedHeight_of_mem γ a H hH 1 h.1 hzparent, hparent]
    change 2 * circuitHeight δ (extendedHeight γ h.1) - extendedHeight γ h.1 z =
      circuitHeight δ (extendedHeight γ h.1)
    rw [hδ.2.2 z hz]
    ring

/-- Historical raw-list first-prefix identity, not nonterminal source
saturation.  By `SourceLoopCatalogueObstruction`, `hS h.1` forces the raw
selector to stop; hence the surviving nonterminal fibre is empty.  A valid
statement requires a source-simple catalogue rather than this raw predicate. -/
theorem prefixStageSaturation_one (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ) (hn : 1 ≤ n)
    (hstrict : StrictStageInterior γ a H hH n 1)
    (hS : ∀ h : InteriorExtension γ a H,
      SimpleDiagonalChildrenOnly (interiorRoot γ a H hH h)) :
    PrefixStageSaturation γ a ha H hH n 1 hstrict := by
  intro h
  cases hselect : genuineOutermostEssentialGeometry?
      (interiorRoot γ a H hH h.1) with
  | none =>
      have hnil : genuineEssentialTrace n (interiorRoot γ a H hH h.1) = [] := by
        cases n with
        | zero => omega
        | succ n => exact genuineEssentialTrace_eq_nil_of_none hselect
      have hlen := h.2
      rw [hnil] at hlen
      simp at hlen
      omega
  | some δ =>
      have hR := shellResampling_stageReflection_one γ a ha H hH n hstrict h hselect
      exact genuineEssentialTrace_one_shellResampling
        (parent := interiorRoot γ a H hH h.1)
        (parent' := interiorRoot γ a H hH
          (stageReflection γ a ha H hH n 1 hstrict h))
        (δ := δ) (hS h.1)
        (hS (stageReflection γ a ha H hH n 1 hstrict h))
        hselect rfl rfl rfl hR

end
end SquareIce.RaySpinka.AdaptiveShellSaturation
