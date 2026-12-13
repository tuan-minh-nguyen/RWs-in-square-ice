import SquareIce.Components.Annuli.FirstDefect
import SquareIce.Components.Annuli.UnpinnedContinuousNesting

set_option autoImplicit false
set_option warningAsError true

/-!
# Native normalized first defect from a genuine unpinned source

This file constructs the actual `O1FirstDefect.Inputs` interface from an
existing `UnpinnedDKKLM.SourceInput`.  It neither constructs that source record
nor weakens its two continuous-orientation estimates.  The normalized circuit
support remains `(⌊r⌋₊ + 1, ⌊R⌋₊)`, and the event is the union of the
`(+1,-1)` and `(-1,+1)` orientations.

The auxiliary `circuitFailure` is only a zero-one normalized first-defect
indicator.  No equality with the full continuous arm counter is asserted.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory Set Classical

namespace SquareIce.UnpinnedDKKLM

open SquareIce Components InfiniteVolume TorusLimit ComponentBandBridge
open SquareIce.O1FirstDefect
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
variable {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}

/-- Package the two native normalized probability inputs supplied by one
 genuine unpinned source.  The first field is the continuous-to-normalized
 nesting theorem; the second is definitionally the actual ordered counter. -/
noncomputable def SourceInput.toFirstDefectInputs
    (S : SourceInput D μ arrows height) : O1FirstDefect.Inputs D where
  beta := S.beta
  beta_pos := S.beta_pos
  q := S.q
  q_pos := S.q_pos
  q_lt_one := S.q_lt_one
  firstDefect := fun a _R _r hr hrR =>
    measure_twoOrientationNestedCircuit_compl_le_of_source S a hr hrR
  crossing := (toCrossingArmTails S).rectangle_crossing_tail

@[simp] theorem SourceInput.toFirstDefectInputs_beta
    (S : SourceInput D μ arrows height) :
    (S.toFirstDefectInputs).beta = S.beta := rfl

@[simp] theorem SourceInput.toFirstDefectInputs_q
    (S : SourceInput D μ arrows height) :
    (S.toFirstDefectInputs).q = S.q := rfl

/-- The source bound is exactly a tail estimate for the native zero-one
 first-defect indicator at threshold one. -/
theorem measure_circuitFailure_one_le_of_source
    (S : SourceInput D μ arrows height)
    (seed : Lattice) {r R : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2) :
    D.π {ω | 1 ≤ circuitFailure ω seed R r} ≤
      ENNReal.ofReal (2 * (r / R) ^ S.beta) := by
  rw [one_le_circuitFailure_set]
  exact measure_twoOrientationNestedCircuit_compl_le_of_source S seed hr hrR

/-- At thresholds at least two the auxiliary first-defect indicator has no
 mass.  This is its bounded zero-one definition, not a higher-arm theorem. -/
theorem measure_circuitFailure_two_eq_zero
    (D : StationaryModel) (seed : Lattice) (R r : ℝ) :
    D.π {ω | 2 ≤ circuitFailure ω seed R r} = 0 := by
  have hempty : {ω | 2 ≤ circuitFailure ω seed R r} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    constructor
    · intro hω
      have hle := circuitFailure_le_one ω seed R r
      omega
    · exact False.elim
  rw [hempty, measure_empty]

/-- The source-packaged zero-one indicator supplies the actual radius interface
 used by the native component field. -/
theorem SourceInput.firstDefectRadiusInterface
    (S : SourceInput D μ arrows height) :
    ActualRadiusCircuitInterface D S.toFirstDefectInputs.toAuxiliaryTails :=
  S.toFirstDefectInputs.radiusInterface

/-- Whole-region rooted protection from the genuine source, retaining the
 exact strict inner and closed outer support of the normalized circuit event. -/
theorem rootedProtection_of_source
    (S : SourceInput D μ arrows height)
    {ι : Type*} (B : AEActualBandData D ι)
    {a : Lattice} {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (T : Set Lattice)
    (hinner : ∀ w ∈ T, w ∈ centeredFaceBox a ⌊r⌋₊)
    (houter : ∀ w ∈ T, w ∈ centeredFaceBox a ⌊R⌋₊)
    (hroot : ∀ w ∈ T, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ T ∧ v ∈ T) a w)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ B.scale) :
    D.π {ω | RootedShellConstant B a T ω}ᶜ ≤
      ENNReal.ofReal (2 * (r / R) ^ S.beta) := by
  exact S.toFirstDefectInputs.rootedProtection B hr hrR T hinner houter hroot hscale

end

end SquareIce.UnpinnedDKKLM
