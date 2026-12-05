import SquareIce.Components.O1FlatOrbitSourceObstruction

set_option autoImplicit false
set_option warningAsError true

/-!
# Flat-orbit source obstruction client

This packages non-inhabitation as an ordinary proposition and exposes the
exact counter computation without asserting any fact about DKKLM's intended
full-plane spin law.
-/

open scoped ENNReal ProbabilityTheory
open MeasureTheory
namespace SquareIce.FlatOrbitSourceObstruction.Client

open SquareIce.FlatOrbitSourceObstruction
open Components InfiniteVolume TorusLimit Environment Environment.Torus

/-- No source inhabitant can be produced on this concrete stationary model. -/
theorem no_unpinnedSourceInput :
    ¬ Nonempty (UnpinnedDKKLM.SourceInput
      FlatOrbitSourceObstruction.model FlatOrbitSourceObstruction.model.π id normalizedHeight) := by
  rintro ⟨S⟩
  exact FlatOrbitSourceObstruction.unpinnedSourceInput_absurd S

/-- The refuting arm event holds at every literal orbit index, before taking
its uniform pushforward. -/
theorem one_le_actualContinuousK_sampleEnv (z : Vertex 2) :
    1 ≤ actualContinuousK (FlatOrbitSourceObstruction.sampleEnv z)
      (0 : ℝ × ℝ) 4 8 (by norm_num) := by
  rw [FlatOrbitSourceObstruction.actualContinuousK_sampleEnv z
    (0 : ℝ × ℝ) (by norm_num)]

end SquareIce.FlatOrbitSourceObstruction.Client
