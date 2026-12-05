import SquareIce.Probability.RaySpinkaSourceSimpleRecursiveReflection
import SquareIce.Probability.RaySpinkaSourceSimpleCatalogueClient
import SquareIce.Probability.RaySpinkaSourceSimpleNextLaw
import SquareIce.Probability.RaySpinkaTwoStepDeepHistory

set_option warningAsError true

/-!
# Concrete source client for recursive reflection

The verified radius-six/radius-four source current satisfies the one-step
selected-path premise through its genuine raw-outermost certificate. The
reflected current below is obtained by the literal reflection of that actual
extended source height inside the radius-six parent. No toy height or new
probability law is introduced.
-/

namespace SquareIce.RaySpinka.SourceSimpleRecursiveReflection.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.InitialLoopPosterior.Client
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleCatalogue.Client
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw
open SquareIce.RaySpinka.SourceSimpleRecursiveReflection
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The actual initial source current used by the verified revealed-fibre
client. -/
abbrev SixInitialCurrent : ShiftedCurrent 0 :=
  initialSourceCurrent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
    outerSix_initialBoundaryCircuit sixConeInitialHeight

/-- The actual extended height before any source-simple normalization. -/
abbrev SixInitialHeight : ℤ × ℤ → ℤ :=
  extendedHeight closedSixGeometry
    (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
      outerSix_initialBoundaryCircuit sixConeInitialHeight)

/-- The literal source reflection inside the actual radius-six parent. -/
def sixReflectedHeight : ℤ × ℤ → ℤ :=
  reflectHeightWithin closedSixGeometry.enclosed 0 SixInitialHeight

lemma sixReflectedHeight_of_mem {z : ℤ × ℤ}
    (hz : z ∈ closedSixGeometry.enclosed) :
    sixReflectedHeight z = -SixInitialHeight z := by
  rw [sixReflectedHeight, reflectHeightWithin_of_mem hz]
  ring

/-- The reflected root and its exact zero normalization. -/
noncomputable def sixReflectedCurrent : ShiftedCurrent 0 :=
  ShiftedCurrent.ofRoot (reflectedRoot SixSourceParent sixReflectedHeight (by
    intro z hz
    rw [sixReflectedHeight_of_mem hz]
    change -SixInitialHeight z = 2 * (0 : ℤ) - SixInitialHeight z
    ring))

/-- On radius four, the existing raw maximum supplies exactly the intended
source-simple outermost premise for every selected representative. -/
theorem sixInitial_selectedPathGeometry_one :
    SelectedPathGeometry 1 SixInitialCurrent := by
  intro γ hγ
  constructor
  · have hθ : SimpleDiagonalChildGeometry closedFourGeometry SixInitialCurrent.root :=
      closedFour_initial_sourceSimpleGeometry
    have hmax : ∀ η : LoopGeometry 0,
        SimpleDiagonalChildGeometry η SixInitialCurrent.root →
          η.enclosed ⊆ closedFourGeometry.enclosed := by
      intro η hη
      exact closedFour_initial_rawOutermost.2 η hη.1
    exact sourceSimpleOutermostChild_of_selection_of_maximum hθ hmax hγ
  · exact selectedPathGeometry_zero _

/-- The actual source reflection is a current reflection after zero
normalization; values outside the radius-six root are irrelevant. -/
theorem sixInitial_currentReflection :
    CurrentReflection SixInitialCurrent sixReflectedCurrent := by
  refine ⟨?_, ?_⟩
  · calc
      sixReflectedCurrent.root.certificate.enclosed =
          SixSourceParent.certificate.enclosed := by
        simp [sixReflectedCurrent]
      _ = SixInitialCurrent.root.certificate.enclosed := rfl
  · intro z hz
    have hz' : z ∈ closedSixGeometry.enclosed := by
      simpa [SixInitialCurrent, initialSourceCurrent, SixSourceParent,
        initialParent, interiorRoot] using hz
    unfold sixReflectedCurrent
    rw [shiftedCurrentOfRoot_apply]
    change sixReflectedHeight z - 0 = -SixInitialHeight z
    rw [sixReflectedHeight_of_mem hz']
    ring

/-- The first source-simple domain is fixed by actual reflection and its first
sign is reversed, on the verified initial source current. -/
theorem sixInitial_signSequence_reflected :
    sourceSimpleSignSequence sixReflectedCurrent
        (sourceSimpleShiftedTrace 1 sixReflectedCurrent) =
      (sourceSimpleSignSequence SixInitialCurrent
        (sourceSimpleShiftedTrace 1 SixInitialCurrent)).map not :=
  sourceSimpleSignSequence_reflect_covariance 1 sixInitial_currentReflection
    sixInitial_selectedPathGeometry_one

/-- The corresponding nested-domain trace is fixed literally. -/
theorem sixInitial_domains_reflected :
    (sourceSimpleShiftedTrace 1 sixReflectedCurrent).map
        (fun t => t.root.certificate.enclosed) =
      (sourceSimpleShiftedTrace 1 SixInitialCurrent).map
        (fun t => t.root.certificate.enclosed) :=
  (sourceSimpleShiftedTrace_reflect_covariance 1 sixInitial_currentReflection
    sixInitial_selectedPathGeometry_one).1

end
end SquareIce.RaySpinka.SourceSimpleRecursiveReflection.Client

namespace SquareIce.RaySpinka.SourceSimpleRecursiveReflection.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior.Client
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleCatalogue.Client
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursiveReflection
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The unreflected first source-simple trace is exactly the verified radius
four domain. -/
theorem sixInitial_domainTrace_one :
    (sourceSimpleShiftedTrace 1 SixInitialCurrent).map
      (fun t => t.root.certificate.enclosed) = [diamond 4] := by
  cases hγ : sourceSimpleOutermostChild? SixInitialCurrent.root with
  | none => exact (closedFour_initial_sourceSimpleOutermost_ne_none hγ).elim
  | some γ =>
      have hθ : SimpleDiagonalChildGeometry closedFourGeometry SixInitialCurrent.root :=
        closedFour_initial_sourceSimpleGeometry
      have hmax : ∀ η : LoopGeometry 0,
          SimpleDiagonalChildGeometry η SixInitialCurrent.root →
            η.enclosed ⊆ closedFourGeometry.enclosed := by
        intro η hη
        exact closedFour_initial_rawOutermost.2 η hη.1
      have hdom := sourceSimpleOutermostChild?_enclosed_eq_of_maximum hθ hmax hγ
      have hnext : sourceSimpleNext? SixInitialCurrent =
          some (shiftedCurrentOfSelection SixInitialCurrent γ) := by
        simp [sourceSimpleNext?, hγ]
      rw [sourceSimpleShiftedTrace_eq_cons hnext]
      simp only [List.map_cons, shiftedCurrentOfSelection_enclosed,
        sourceSimpleShiftedTrace_zero, List.map_nil, List.cons.injEq]
      exact ⟨hdom, trivial⟩

/-- The exact unshifted first level is `+2`, as in the verified six-cone
source configuration. -/
theorem sixInitial_levelSequence_one :
    sourceSimpleLevelSequence SixInitialCurrent
      (sourceSimpleShiftedTrace 1 SixInitialCurrent) = [2] := by
  cases hγ : sourceSimpleOutermostChild? SixInitialCurrent.root with
  | none => exact (closedFour_initial_sourceSimpleOutermost_ne_none hγ).elim
  | some γ =>
      have hθ : SimpleDiagonalChildGeometry closedFourGeometry SixInitialCurrent.root :=
        closedFour_initial_sourceSimpleGeometry
      have hmax : ∀ η : LoopGeometry 0,
          SimpleDiagonalChildGeometry η SixInitialCurrent.root →
            η.enclosed ⊆ closedFourGeometry.enclosed := by
        intro η hη
        exact closedFour_initial_rawOutermost.2 η hη.1
      have hlevel := sourceSimpleOutermostChild?_height_eq_of_maximum hθ hmax hγ
      have hnext : sourceSimpleNext? SixInitialCurrent =
          some (shiftedCurrentOfSelection SixInitialCurrent γ) := by
        simp [sourceSimpleNext?, hγ]
      rw [sourceSimpleShiftedTrace_eq_cons hnext]
      simp only [sourceSimpleLevelSequence, sourceSimpleShiftedTrace_zero,
        List.cons.injEq]
      refine ⟨?_, trivial⟩
      change circuitHeight γ.1 SixInitialCurrent.currentHeight = 2
      exact hlevel.trans closedFour_circuitHeight_reference

/-- The old first sign is positive, hence its literal reflected sign is
negative. -/
theorem sixInitial_signSequence_one :
    sourceSimpleSignSequence SixInitialCurrent
      (sourceSimpleShiftedTrace 1 SixInitialCurrent) = [true] := by
  rw [sourceSimpleSignSequence, sixInitial_levelSequence_one]
  decide

theorem sixInitial_reflected_domainTrace_one :
    (sourceSimpleShiftedTrace 1 sixReflectedCurrent).map
      (fun t => t.root.certificate.enclosed) = [diamond 4] := by
  rw [sixInitial_domains_reflected, sixInitial_domainTrace_one]

theorem sixInitial_reflected_signSequence_one :
    sourceSimpleSignSequence sixReflectedCurrent
      (sourceSimpleShiftedTrace 1 sixReflectedCurrent) = [false] := by
  rw [sixInitial_signSequence_reflected, sixInitial_signSequence_one]
  decide

end
end SquareIce.RaySpinka.SourceSimpleRecursiveReflection.Client

namespace SquareIce.RaySpinka.SourceSimpleRecursiveReflection.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior.Client
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleCatalogue.Client
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursiveReflection
open SquareIce.RaySpinka.RawSimpleCoverObstruction
open SquareIce.RaySpinka.TwoStepDeepHistory
open SquareIce.RaySpinka.InitialLoopPosterior
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Every actual first selected representative has the same radius-four
normalized current view as the canonical six-cone reference successor. -/
theorem sixInitial_shiftedSelection_view {γ : SourceSimpleEligibleChild SixInitialCurrent.root}
    (hγ : sourceSimpleOutermostChild? SixInitialCurrent.root = some γ) :
    (shiftedCurrentOfSelection SixInitialCurrent γ).root.certificate.enclosed =
        diamond 4 ∧
      ∀ z ∈ (shiftedCurrentOfSelection SixInitialCurrent γ).root.certificate.enclosed,
        (shiftedCurrentOfSelection SixInitialCurrent γ).currentHeight z =
          sixConeHeight z - 2 := by
  have hθ : SimpleDiagonalChildGeometry closedFourGeometry SixInitialCurrent.root :=
    closedFour_initial_sourceSimpleGeometry
  have hmax : ∀ η : LoopGeometry 0,
      SimpleDiagonalChildGeometry η SixInitialCurrent.root →
        η.enclosed ⊆ closedFourGeometry.enclosed := by
    intro η hη
    exact closedFour_initial_rawOutermost.2 η hη.1
  have hdom := sourceSimpleOutermostChild?_enclosed_eq_of_maximum hθ hmax hγ
  have hdom4 : γ.1.enclosed = diamond 4 := hdom
  have hlevel := sourceSimpleOutermostChild?_height_eq_of_maximum hθ hmax hγ
  have hlevel2 : circuitHeight γ.1 SixInitialCurrent.currentHeight = 2 :=
    hlevel.trans closedFour_circuitHeight_reference
  refine ⟨by simpa only [shiftedCurrentOfSelection_enclosed] using hdom4, ?_⟩
  intro z hz
  have hzγ : z ∈ γ.1.enclosed := by
    simpa only [shiftedCurrentOfSelection_enclosed] using hz
  have hz6 : z ∈ diamond 6 := by
    apply diamond_mono (show 4 ≤ 6 by omega)
    rw [← hdom4]
    exact hzγ
  rw [shiftedCurrentOfSelection_apply]
  change SixInitialHeight z - circuitHeight γ.1 SixInitialCurrent.currentHeight =
    sixConeHeight z - 2
  rw [hlevel2]
  exact congrArg (fun q => q - 2) (extended_sixConeInitial_of_mem hz6)

/-- The second intended source-simple maximum exists after every possible
first selected representative, not merely at the canonical reference one. -/
theorem sixInitial_selectedPathGeometry_two :
    SelectedPathGeometry 2 SixInitialCurrent := by
  intro γ hγ
  have hθ : SimpleDiagonalChildGeometry closedFourGeometry SixInitialCurrent.root :=
    closedFour_initial_sourceSimpleGeometry
  have hmax : ∀ η : LoopGeometry 0,
      SimpleDiagonalChildGeometry η SixInitialCurrent.root →
        η.enclosed ⊆ closedFourGeometry.enclosed := by
    intro η hη
    exact closedFour_initial_rawOutermost.2 η hη.1
  constructor
  · exact sourceSimpleOutermostChild_of_selection_of_maximum hθ hmax hγ
  · intro ε hε
    have hview := sixInitial_shiftedSelection_view hγ
    have hraw : SourceOutermostChild nearGeometry
        (shiftedCurrentOfSelection SixInitialCurrent γ).root :=
      nearGeometry_rawOutermost_of_normalizedView
        (shiftedCurrentOfSelection SixInitialCurrent γ) hview.1 hview.2
    have hθε : SimpleDiagonalChildGeometry nearGeometry
        (shiftedCurrentOfSelection SixInitialCurrent γ).root :=
      ⟨hraw.1, near_simpleDiagonalLoop⟩
    have hmaxε : ∀ η : LoopGeometry 0,
        SimpleDiagonalChildGeometry η (shiftedCurrentOfSelection SixInitialCurrent γ).root →
          η.enclosed ⊆ nearGeometry.enclosed := by
      intro η hη
      exact hraw.2 η hη.1
    constructor
    · exact sourceSimpleOutermostChild_of_selection_of_maximum hθε hmaxε hε
    · exact selectedPathGeometry_zero _

/-- Two actual source-simple suffix steps therefore have exactly reversed
signs and identical nested domains under the literal initial reflection. -/
theorem sixInitial_signSequence_reflected_two :
    sourceSimpleSignSequence sixReflectedCurrent
        (sourceSimpleShiftedTrace 2 sixReflectedCurrent) =
      (sourceSimpleSignSequence SixInitialCurrent
        (sourceSimpleShiftedTrace 2 SixInitialCurrent)).map not :=
  sourceSimpleSignSequence_reflect_covariance 2 sixInitial_currentReflection
    sixInitial_selectedPathGeometry_two

/-- The literal two-step suffix domain trace starts at the verified radius
four and radius two source loops. -/
theorem sixInitial_domainTrace_two :
    (sourceSimpleShiftedTrace 2 SixInitialCurrent).map
      (fun t => t.root.certificate.enclosed) = [diamond 4, diamond 2] := by
  cases hγ : sourceSimpleOutermostChild? SixInitialCurrent.root with
  | none => exact (closedFour_initial_sourceSimpleOutermost_ne_none hγ).elim
  | some γ =>
      have hview := sixInitial_shiftedSelection_view hγ
      have hnext : sourceSimpleNext? SixInitialCurrent =
          some (shiftedCurrentOfSelection SixInitialCurrent γ) := by
        simp [sourceSimpleNext?, hγ]
      rw [sourceSimpleShiftedTrace_eq_cons hnext]
      have hraw : SourceOutermostChild nearGeometry
          (shiftedCurrentOfSelection SixInitialCurrent γ).root :=
        nearGeometry_rawOutermost_of_normalizedView
          (shiftedCurrentOfSelection SixInitialCurrent γ) hview.1 hview.2
      have hθε : SimpleDiagonalChildGeometry nearGeometry
          (shiftedCurrentOfSelection SixInitialCurrent γ).root :=
        ⟨hraw.1, near_simpleDiagonalLoop⟩
      cases hε : sourceSimpleOutermostChild?
          (shiftedCurrentOfSelection SixInitialCurrent γ).root with
      | none =>
          exact ((sourceSimpleOutermostChild?_none_iff
            (shiftedCurrentOfSelection SixInitialCurrent γ).root).mp hε
              nearGeometry hθε).elim
      | some ε =>
          have hmaxε : ∀ η : LoopGeometry 0,
              SimpleDiagonalChildGeometry η
                  (shiftedCurrentOfSelection SixInitialCurrent γ).root →
                η.enclosed ⊆ nearGeometry.enclosed := by
            intro η hη
            exact hraw.2 η hη.1
          have hdomε := sourceSimpleOutermostChild?_enclosed_eq_of_maximum hθε hmaxε hε
          have hnextε : sourceSimpleNext? (shiftedCurrentOfSelection SixInitialCurrent γ) =
              some (shiftedCurrentOfSelection (shiftedCurrentOfSelection SixInitialCurrent γ) ε) := by
            simp [sourceSimpleNext?, hε]
          rw [sourceSimpleShiftedTrace_eq_cons hnextε]
          simp only [List.map_cons, shiftedCurrentOfSelection_enclosed,
            sourceSimpleShiftedTrace_zero, List.map_nil, List.cons.injEq]
          exact ⟨hview.1, hdomε, trivial⟩

theorem sixInitial_reflected_domainTrace_two :
    (sourceSimpleShiftedTrace 2 sixReflectedCurrent).map
      (fun t => t.root.certificate.enclosed) = [diamond 4, diamond 2] := by
  rw [(sourceSimpleShiftedTrace_reflect_covariance 2 sixInitial_currentReflection
    sixInitial_selectedPathGeometry_two).1, sixInitial_domainTrace_two]

end
end SquareIce.RaySpinka.SourceSimpleRecursiveReflection.Client

namespace SquareIce.RaySpinka.SourceSimpleRecursiveReflection.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.InitialLoopPosterior.Client
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.AdaptiveShellSaturation
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleCatalogue.Client
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursiveReflection
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Keep an exact zero-level root circuit and change its ambient height. -/
def zeroCurrentOfHeight {h : ℤ × ℤ → ℤ} (parent : EssentialLoopDatum h v)
    (h' : ℤ × ℤ → ℤ)
    (hzero : ∀ z ∈ parent.certificate.circuit, h' z = 0) : ShiftedCurrent v where
  currentHeight := h'
  root :=
    { certificate := (essentialGeometry parent).recertify h' (by
        intro z hz
        rw [hzero z hz]
        norm_num)
      height := 0
      exact_level := hzero }
  root_height := rfl

/-- The actual stage-one operation: reflect only the selected radius-four
interior about its exact old level `2`, leaving the radius-six root fixed. -/
def sixStageOneHeight : ℤ × ℤ → ℤ :=
  reflectHeightWithin closedFourGeometry.enclosed 2 SixInitialHeight

/-- The unchanged radius-six root with the stage-one reflected ambient
height. -/
noncomputable def sixStageOneCurrent : ShiftedCurrent 0 :=
  zeroCurrentOfHeight SixSourceParent sixStageOneHeight (by
    intro z hz
    have hz4 : z ∉ closedFourGeometry.enclosed := by
      apply outerSix_circuit_avoids_closedFour z
      exact hz
    rw [sixStageOneHeight, reflectHeightWithin_of_not_mem hz4]
    exact SixSourceParent.exact_level z hz)

/-- The literal stage-one map is a shell resampling of the verified first
source-simple child, with the exact old level `2`. -/
theorem sixStageOne_shellResampling :
    ShellResampling closedFourGeometry SixInitialCurrent.currentHeight
      sixStageOneCurrent.currentHeight := by
  constructor
  · intro z hz
    exact reflectHeightWithin_of_not_mem hz
  · intro z hz
    have hzD : z ∈ closedFourGeometry.enclosed := closedFourGeometry.circuit_subset z hz
    change reflectHeightWithin closedFourGeometry.enclosed 2 SixInitialHeight z =
      circuitHeight closedFourGeometry SixInitialHeight
    rw [reflectHeightWithin_of_mem hzD]
    have hconst := closedFour_child_initial.2.2 z hz
    change SixInitialHeight z = circuitHeight closedFourGeometry SixInitialHeight at hconst
    rw [hconst, closedFour_circuitHeight_reference]
    norm_num

/-- The stage-one reflection has the exact `2H-h` formula inside the selected
shell. -/
theorem sixStageOne_reflectionFormula {z : ℤ × ℤ}
    (hz : z ∈ closedFourGeometry.enclosed) :
    sixStageOneCurrent.currentHeight z =
      2 * circuitHeight closedFourGeometry SixInitialCurrent.currentHeight -
        SixInitialCurrent.currentHeight z := by
  change reflectHeightWithin closedFourGeometry.enclosed 2 SixInitialHeight z = _
  rw [reflectHeightWithin_of_mem hz,
    show circuitHeight closedFourGeometry SixInitialCurrent.currentHeight = 2 from
      closedFour_circuitHeight_reference]
  rfl

/-- Concrete two-window return geometry: the radius-four/radius-two domains
are fixed, the first sign is fixed, and the second sign is reversed. -/
theorem sixStageOne_twoWindows :
    (sourceSimpleShiftedTrace 2 sixStageOneCurrent).map
        (fun t => t.root.certificate.enclosed) =
      (sourceSimpleShiftedTrace 2 SixInitialCurrent).map
        (fun t => t.root.certificate.enclosed) ∧
    sourceSimpleLevelSequence sixStageOneCurrent
        (sourceSimpleShiftedTrace 2 sixStageOneCurrent) =
      (sourceSimpleLevelSequence SixInitialCurrent
        (sourceSimpleShiftedTrace 2 SixInitialCurrent)).take 1 ++
        ((sourceSimpleLevelSequence SixInitialCurrent
          (sourceSimpleShiftedTrace 2 SixInitialCurrent)).drop 1).map (fun q => -q) ∧
    sourceSimpleSignSequence sixStageOneCurrent
        (sourceSimpleShiftedTrace 2 sixStageOneCurrent) =
      (sourceSimpleSignSequence SixInitialCurrent
        (sourceSimpleShiftedTrace 2 SixInitialCurrent)).take 1 ++
        ((sourceSimpleSignSequence SixInitialCurrent
          (sourceSimpleShiftedTrace 2 SixInitialCurrent)).drop 1).map not := by
  have hform : ∀ z ∈ closedFourGeometry.enclosed,
      sixStageOneCurrent.currentHeight z =
        2 * circuitHeight closedFourGeometry SixInitialCurrent.currentHeight -
          SixInitialCurrent.currentHeight z := by
    intro z hz
    exact sixStageOne_reflectionFormula hz
  exact sourceSimpleStageOne_shellReflection
    (s := SixInitialCurrent) (u := sixStageOneCurrent) (δ := closedFourGeometry)
    1 closedFour_initial_rawOutermost closedFour_simpleDiagonalLoop rfl rfl
    sixStageOne_shellResampling hform sixInitial_selectedPathGeometry_two

/-- The stage-one domain sequence has the same explicit values as the old
one. -/
theorem sixStageOne_domainTrace_two :
    (sourceSimpleShiftedTrace 2 sixStageOneCurrent).map
      (fun t => t.root.certificate.enclosed) = [diamond 4, diamond 2] := by
  rw [sixStageOne_twoWindows.1, sixInitial_domainTrace_two]

end
end SquareIce.RaySpinka.SourceSimpleRecursiveReflection.Client

namespace SquareIce.RaySpinka.SourceSimpleRecursiveReflection.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.InitialLoopPosterior.Client
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleCatalogue.Client
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursiveReflection
open SquareIce.RaySpinka.RawSimpleCoverObstruction
open SquareIce.RaySpinka.TwoStepDeepHistory
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The second unshifted normalized level is `+2` after every possible first
selected representative. -/
theorem sixInitial_second_level {γ : SourceSimpleEligibleChild SixInitialCurrent.root}
    {ε : SourceSimpleEligibleChild (shiftedCurrentOfSelection SixInitialCurrent γ).root}
    (hγ : sourceSimpleOutermostChild? SixInitialCurrent.root = some γ)
    (hε : sourceSimpleOutermostChild?
      (shiftedCurrentOfSelection SixInitialCurrent γ).root = some ε) :
    circuitHeight ε.1 (shiftedCurrentOfSelection SixInitialCurrent γ).currentHeight = 2 := by
  have hview := sixInitial_shiftedSelection_view hγ
  have hraw : SourceOutermostChild nearGeometry
      (shiftedCurrentOfSelection SixInitialCurrent γ).root :=
    nearGeometry_rawOutermost_of_normalizedView
      (shiftedCurrentOfSelection SixInitialCurrent γ) hview.1 hview.2
  have hθε : SimpleDiagonalChildGeometry nearGeometry
      (shiftedCurrentOfSelection SixInitialCurrent γ).root :=
    ⟨hraw.1, near_simpleDiagonalLoop⟩
  have hmaxε : ∀ η : LoopGeometry 0,
      SimpleDiagonalChildGeometry η (shiftedCurrentOfSelection SixInitialCurrent γ).root →
        η.enclosed ⊆ nearGeometry.enclosed := by
    intro η hη
    exact hraw.2 η hη.1
  have hlevel := sourceSimpleOutermostChild?_height_eq_of_maximum hθε hmaxε hε
  have hnear : circuitHeight nearGeometry
      (shiftedCurrentOfSelection SixInitialCurrent γ).currentHeight = 2 := by
    let z := nearGeometry.circuit.head nearGeometry.circuit_ne
    have hzNear : z ∈ nearGeometry.circuit := List.head_mem nearGeometry.circuit_ne
    have hz2 : z ∈ diamond 2 := nearGeometry.circuit_subset z hzNear
    have hz4 : z ∈ (shiftedCurrentOfSelection SixInitialCurrent γ).root.certificate.enclosed := by
      rw [hview.1]
      exact diamond_mono (show 2 ≤ 4 by omega) hz2
    change (shiftedCurrentOfSelection SixInitialCurrent γ).currentHeight z = 2
    rw [hview.2 z hz4]
    have hc : sixConeHeight z = 4 :=
      sixConeHeight_on_diamondCircuit (mem_nearCircuit.mp hzNear)
    rw [hc]
    norm_num
  exact hlevel.trans hnear

/-- Both original unshifted levels in the concrete two-window history are
positive. -/
theorem sixInitial_levelSequence_two :
    sourceSimpleLevelSequence SixInitialCurrent
      (sourceSimpleShiftedTrace 2 SixInitialCurrent) = [2, 2] := by
  cases hγ : sourceSimpleOutermostChild? SixInitialCurrent.root with
  | none => exact (closedFour_initial_sourceSimpleOutermost_ne_none hγ).elim
  | some γ =>
      have hθ : SimpleDiagonalChildGeometry closedFourGeometry SixInitialCurrent.root :=
        closedFour_initial_sourceSimpleGeometry
      have hmax : ∀ η : LoopGeometry 0,
          SimpleDiagonalChildGeometry η SixInitialCurrent.root →
            η.enclosed ⊆ closedFourGeometry.enclosed := by
        intro η hη
        exact closedFour_initial_rawOutermost.2 η hη.1
      have hlevel := sourceSimpleOutermostChild?_height_eq_of_maximum hθ hmax hγ
      have hnext : sourceSimpleNext? SixInitialCurrent =
          some (shiftedCurrentOfSelection SixInitialCurrent γ) := by
        simp [sourceSimpleNext?, hγ]
      rw [sourceSimpleShiftedTrace_eq_cons hnext]
      have hraw : SourceOutermostChild nearGeometry
          (shiftedCurrentOfSelection SixInitialCurrent γ).root :=
        nearGeometry_rawOutermost_of_normalizedView
          (shiftedCurrentOfSelection SixInitialCurrent γ)
          (sixInitial_shiftedSelection_view hγ).1 (sixInitial_shiftedSelection_view hγ).2
      have hθε : SimpleDiagonalChildGeometry nearGeometry
          (shiftedCurrentOfSelection SixInitialCurrent γ).root :=
        ⟨hraw.1, near_simpleDiagonalLoop⟩
      cases hε : sourceSimpleOutermostChild?
          (shiftedCurrentOfSelection SixInitialCurrent γ).root with
      | none =>
          exact ((sourceSimpleOutermostChild?_none_iff
            (shiftedCurrentOfSelection SixInitialCurrent γ).root).mp hε
              nearGeometry hθε).elim
      | some ε =>
          have hnextε : sourceSimpleNext? (shiftedCurrentOfSelection SixInitialCurrent γ) =
              some (shiftedCurrentOfSelection (shiftedCurrentOfSelection SixInitialCurrent γ) ε) := by
            simp [sourceSimpleNext?, hε]
          rw [sourceSimpleShiftedTrace_eq_cons hnextε]
          simp only [sourceSimpleLevelSequence, sourceSimpleShiftedTrace_zero,
            List.cons.injEq]
          refine ⟨?_, ?_, trivial⟩
          · change circuitHeight γ.1 SixInitialCurrent.currentHeight = 2
            exact hlevel.trans closedFour_circuitHeight_reference
          · exact sixInitial_second_level hγ hε

theorem sixInitial_signSequence_two :
    sourceSimpleSignSequence SixInitialCurrent
      (sourceSimpleShiftedTrace 2 SixInitialCurrent) = [true, true] := by
  rw [sourceSimpleSignSequence, sixInitial_levelSequence_two]
  decide

/-- Whole-root reflection reverses both concrete signs. -/
theorem sixInitial_reflected_signSequence_two :
    sourceSimpleSignSequence sixReflectedCurrent
      (sourceSimpleShiftedTrace 2 sixReflectedCurrent) = [false, false] := by
  rw [sixInitial_signSequence_reflected_two, sixInitial_signSequence_two]
  decide

/-- Stage-one reflection preserves the first concrete sign and reverses only
the second. -/
theorem sixStageOne_signSequence_two :
    sourceSimpleSignSequence sixStageOneCurrent
      (sourceSimpleShiftedTrace 2 sixStageOneCurrent) = [true, false] := by
  rw [sixStageOne_twoWindows.2.2, sixInitial_signSequence_two]
  decide

end
end SquareIce.RaySpinka.SourceSimpleRecursiveReflection.Client
