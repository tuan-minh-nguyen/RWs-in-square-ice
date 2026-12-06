import SquareIce.Probability.RaySpinkaSourceSimpleConePath

set_option warningAsError true

/-!
# Concrete arbitrary-depth cone paths and reflected suffixes

The exact radius-`2*N` Manhattan cone realizes `N-1` positive source-simple
stages. At `N=5`, these are four genuine transitions with domains
`8,6,4,2`, not a stopped one- or two-step example. The literal whole-root
reflection reverses every one of those exact `+2` increments while preserving
all recursive domains.
-/

namespace SquareIce.RaySpinka.SourceSimpleConePath.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursiveReflection
open SquareIce.RaySpinka.SourceSimpleConePath

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The literal radius-`2*N` source cone height. -/
abbrev exactConeHeight (N : ℕ) : ℤ × ℤ → ℤ := repeatedConeHeight (2 * N)

/-- Agreement of the exact cone with itself on its observed domain. -/
theorem exactConeAgreement (N : ℕ) :
    MultiscaleConeAgreement (2 * N) (exactConeHeight N) :=
  fun _ _ => rfl

/-- The actual zero-normalized initial current of the exact cone. -/
noncomputable def exactConeCurrent (N : ℕ) : ShiftedCurrent 0 :=
  coneInitialCurrent (2 * N) (exactConeHeight N) (exactConeAgreement N)

/-- Every exact cone supplies the arbitrary positive-stage selected-path
premise through its literal final positive radius two. -/
theorem exactCone_selectedPathGeometry (N : ℕ) (hN : 0 < N) :
    SelectedPathGeometry (N - 1) (exactConeCurrent N) := by
  exact cone_selectedPathGeometry (N - 1) (2 * N) (by omega)
    ⟨N, by omega⟩ (coneInitialCurrent_view (2 * N) (exactConeHeight N)
      (exactConeAgreement N))

/-- The exact cone's full positive source-simple trace. -/
theorem exactCone_sourceSimpleShiftedTrace (N : ℕ) (hN : 0 < N) :
    (sourceSimpleShiftedTrace (N - 1) (exactConeCurrent N)).map
        (fun t => t.root.certificate.enclosed) = inwardDiamonds (2 * N) (N - 1) ∧
      sourceSimpleLevelSequence (exactConeCurrent N)
        (sourceSimpleShiftedTrace (N - 1) (exactConeCurrent N)) =
          List.replicate (N - 1) 2 ∧
      sourceSimpleSignSequence (exactConeCurrent N)
        (sourceSimpleShiftedTrace (N - 1) (exactConeCurrent N)) =
          List.replicate (N - 1) true := by
  exact cone_sourceSimpleShiftedTrace (N - 1) (2 * N) (by omega)
    ⟨N, by omega⟩ (coneInitialCurrent_view (2 * N) (exactConeHeight N)
      (exactConeAgreement N))

/-- The exact positive path has `N-1` realized transitions. -/
theorem exactCone_sourceSimpleShiftedTrace_length (N : ℕ) (hN : 0 < N) :
    (sourceSimpleShiftedTrace (N - 1) (exactConeCurrent N)).length = N - 1 := by
  exact cone_sourceSimpleShiftedTrace_length (N - 1) (2 * N) (by omega)
    ⟨N, by omega⟩ (coneInitialCurrent_view (2 * N) (exactConeHeight N)
      (exactConeAgreement N))

/-- Literal source reflection of the exact cone inside its original root. -/
noncomputable def exactConeReflectedCurrent (N : ℕ) : ShiftedCurrent 0 :=
  ShiftedCurrent.ofRoot (reflectedRoot
    (multiscaleConeParentOf (2 * N) (exactConeHeight N) (exactConeAgreement N))
    (-exactConeHeight N) (by
      intro z _hz
      rw [multiscaleConeParentOf_height]
      change -exactConeHeight N z = 2 * (0 : ℤ) - exactConeHeight N z
      ring))

/-- The literal reflected current is a current reflection after zero
normalization, with no identification of values outside the root. -/
theorem exactCone_currentReflection (N : ℕ) :
    CurrentReflection (exactConeCurrent N) (exactConeReflectedCurrent N) := by
  exact currentReflection_ofRoot_reflectedRoot
    (multiscaleConeParentOf (2 * N) (exactConeHeight N) (exactConeAgreement N))
    (-exactConeHeight N) (by
      intro z _hz
      rw [multiscaleConeParentOf_height]
      change -exactConeHeight N z = 2 * (0 : ℤ) - exactConeHeight N z
      ring)

/-- Reflection of any exact cone current preserves all `N-1` recursive domains
and turns every actual `+2` increment and positive sign into `-2` and false. -/
theorem exactCone_reflected_sourceSimpleShiftedTrace (N : ℕ) (hN : 0 < N)
    {u : ShiftedCurrent 0} (hR : CurrentReflection (exactConeCurrent N) u) :
    (sourceSimpleShiftedTrace (N - 1) u).map
        (fun t => t.root.certificate.enclosed) = inwardDiamonds (2 * N) (N - 1) ∧
      sourceSimpleLevelSequence u (sourceSimpleShiftedTrace (N - 1) u) =
        List.replicate (N - 1) (-2) ∧
      sourceSimpleSignSequence u (sourceSimpleShiftedTrace (N - 1) u) =
        List.replicate (N - 1) false := by
  have hgeom := exactCone_selectedPathGeometry N hN
  have horig := exactCone_sourceSimpleShiftedTrace N hN
  have hdom := (sourceSimpleShiftedTrace_reflect_covariance (N - 1) hR hgeom).1
  have hlevel := (sourceSimpleShiftedTrace_reflect_covariance (N - 1) hR hgeom).2
  have hsign := sourceSimpleSignSequence_reflect_covariance (N - 1) hR hgeom
  refine ⟨hdom.trans horig.1, ?_, ?_⟩
  · rw [hlevel, horig.2.1]
    simp
  · rw [hsign, horig.2.2]
    simp

/-- The literal reflected cone has the exact negative full suffix. -/
theorem exactConeReflectedCurrent_sourceSimpleShiftedTrace (N : ℕ) (hN : 0 < N) :
    sourceSimpleLevelSequence (exactConeReflectedCurrent N)
        (sourceSimpleShiftedTrace (N - 1) (exactConeReflectedCurrent N)) =
      List.replicate (N - 1) (-2) ∧
    sourceSimpleSignSequence (exactConeReflectedCurrent N)
        (sourceSimpleShiftedTrace (N - 1) (exactConeReflectedCurrent N)) =
      List.replicate (N - 1) false := by
  exact (exactCone_reflected_sourceSimpleShiftedTrace N hN
    (exactCone_currentReflection N)).2

/-- Four genuinely realized later transitions on the radius-ten cone. -/
theorem exactConeTen_domainTrace_four :
    (sourceSimpleShiftedTrace 4 (exactConeCurrent 5)).map
      (fun t => t.root.certificate.enclosed) =
        [diamond 8, diamond 6, diamond 4, diamond 2] := by
  simpa [inwardDiamonds] using (exactCone_sourceSimpleShiftedTrace 5 (by omega)).1

/-- The same four transitions have actual normalized increments `+2,+2,+2,+2`. -/
theorem exactConeTen_levelSequence_four :
    sourceSimpleLevelSequence (exactConeCurrent 5)
      (sourceSimpleShiftedTrace 4 (exactConeCurrent 5)) = [2, 2, 2, 2] := by
  simpa using (exactCone_sourceSimpleShiftedTrace 5 (by omega)).2.1

/-- Their literal reflected increments are all exactly `-2`. -/
theorem exactConeTen_reflected_levelSequence_four :
    sourceSimpleLevelSequence (exactConeReflectedCurrent 5)
      (sourceSimpleShiftedTrace 4 (exactConeReflectedCurrent 5)) = [-2, -2, -2, -2] := by
  simpa using (exactConeReflectedCurrent_sourceSimpleShiftedTrace 5 (by omega)).1

/-- The concrete path has length four; it is not an already-stopped trace. -/
theorem exactConeTen_length_four :
    (sourceSimpleShiftedTrace 4 (exactConeCurrent 5)).length = 4 := by
  simpa using exactCone_sourceSimpleShiftedTrace_length 5 (by omega)

end
end SquareIce.RaySpinka.SourceSimpleConePath.Client
