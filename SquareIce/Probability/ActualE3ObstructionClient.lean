import SquareIce.Probability.ActualE3Obstruction
import SquareIce.Probability.SelectedFieldFlatPairSigns
import SquareIce.TorusLimit.ZeroWindingAEPhaseCellTranspose

/-!
# An actual finite stationary model refuting the unrestricted E3 record

The two-torus zero-winding law charges the all-plus physical flat pair at
`(1,0)` and `(0,1)`.  The exact finite sign-fibre identity gives its mass as a
positive quarter of the unsigned flat-pair mass.  Hence this is not an
abstract or zero-probability counterexample.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.ComponentBandBridge.CompatibleO1.SelectedFieldE3

open Components InfiniteVolume
open ComponentConditionalOrthogonality
open TorusLimit TorusLimit.FlatStar

noncomputable section

local instance : Nonempty (ZeroWindingEnvironment 2) :=
  zeroWindingEnvironment_nonempty 0

/-- The first concrete odd centre. -/
def obstructionX : Lattice := (1, 0)

/-- The second concrete odd centre. -/
def obstructionY : Lattice := (0, 1)

lemma oddFace_obstructionX : OddFace obstructionX := by
  norm_num [obstructionX, OddFace, Int.odd_iff]

lemma oddFace_obstructionY : OddFace obstructionY := by
  norm_num [obstructionY, OddFace, Int.odd_iff]

lemma obstructionX_ne_obstructionY : obstructionX ≠ obstructionY := by
  norm_num [obstructionX, obstructionY]

lemma obstruction_residue_ne_two :
    vertexMod 2 obstructionX ≠ vertexMod 2 obstructionY := by
  intro h
  have hx := congrArg Prod.fst h
  norm_num [obstructionX, obstructionY, vertexMod] at hx

lemma finiteFlatPairEvent_two :
    FiniteFlatPairEvent 2 obstructionX obstructionY =
      FlatPairEvent obstructionX obstructionY := by
  ext ω
  simp [FiniteFlatPairEvent, FlatPairEvent, obstruction_residue_ne_two]

lemma finiteFlatSignedEvent_two :
    FiniteFlatSignedEvent 2 obstructionX obstructionY plusPair =
      FlatSignedEvent obstructionX obstructionY plusPair := by
  ext ω
  simp [FiniteFlatSignedEvent, FlatSignedEvent, obstruction_residue_ne_two]

/-- The exact all-plus physical sign cylinder is charged by the actual
stationary zero-winding two-torus model. -/
theorem measureReal_zeroWinding_two_flatSigned_plusPair_pos :
    0 < (zeroWindingFiniteVolumeStationaryModel 2).π.real
      (FlatSignedEvent obstructionX obstructionY plusPair) := by
  have hpair : 0 < (zeroWindingFiniteVolumeMeasure 2).real
      (FlatPairEvent obstructionX obstructionY) :=
    measureReal_zeroWindingFiniteVolumeMeasure_flatPair_pos 1
      oddFace_obstructionX oddFace_obstructionY
  have hsign := measureReal_zeroWinding_finiteFlatSigned_eq_quarter_flatPair
    2 obstructionX obstructionY plusPair
  rw [finiteFlatSignedEvent_two, finiteFlatPairEvent_two] at hsign
  change 0 < (zeroWindingFiniteVolumeMeasure 2).real
    (FlatSignedEvent obstructionX obstructionY plusPair)
  rw [hsign]
  exact mul_pos (by norm_num) hpair

/-- **Unconditional actual-model obstruction.** The literal universal E3
interface is false for the genuine stationary uniform zero-winding two-torus。
The counterexample is not an empty event, a non-integrable integral, an
independent auxiliary sign model, or a failure of the finite fair-sign law. -/
theorem zeroWindingFiniteVolumeStationaryModel_two_not_E3 :
    ¬ E3PhysicalComponentSignInput (zeroWindingFiniteVolumeStationaryModel 2) :=
  not_E3PhysicalComponentSignInput_of_flatSigned_pos
    oddFace_obstructionX oddFace_obstructionY
    measureReal_zeroWinding_two_flatSigned_plusPair_pos

/-- The fair four-sign identity nevertheless holds on this same charged
sector, isolating the unrestricted observable quantifier—not the physical
sign-fibre calculation—as the source of the contradiction. -/
theorem zeroWinding_two_flatSigned_mass_eq_quarter :
    (zeroWindingFiniteVolumeStationaryModel 2).π.real
        (FlatSignedEvent obstructionX obstructionY plusPair) =
      (1 / 4 : ℝ) * (zeroWindingFiniteVolumeStationaryModel 2).π.real
        (FlatPairEvent obstructionX obstructionY) := by
  have hsign := measureReal_zeroWinding_finiteFlatSigned_eq_quarter_flatPair
    2 obstructionX obstructionY plusPair
  rw [finiteFlatSignedEvent_two, finiteFlatPairEvent_two] at hsign
  exact hsign

/-- A concrete physical environment in the charged two-torus sector. -/
noncomputable def obstructionFlatOdd : ZeroWindingEnvironment 2 :=
  zeroWindingEnvironmentOfHeight 2 (flatOddTorusHeight 1)

noncomputable def obstructionSample : Environment := periodicLift obstructionFlatOdd.1

lemma normalizedHeight_obstructionSample :
    normalizedHeight obstructionSample = flatOddHeight := by
  unfold obstructionSample obstructionFlatOdd
  rw [normalizedHeight_periodicLift_eq_zeroWindingHeight,
    zeroWindingHeight_environmentOfHeight]
  rfl

lemma flatPair_obstructionSample :
    FlatPairAtHeight (normalizedHeight obstructionSample) obstructionX obstructionY := by
  rw [normalizedHeight_obstructionSample]
  exact ⟨flatStarAt_flatOddHeight oddFace_obstructionX,
    flatStarAt_flatOddHeight oddFace_obstructionY⟩

/-- The concrete marked good-seed proof used in the following component count. -/
theorem obstructionGoodSeeds :
    GoodSeeds {⟨obstructionX, oddFace_obstructionX⟩,
      ⟨obstructionY, oddFace_obstructionY⟩} obstructionSample :=
  SquareIce.TorusLimit.SelectedFieldE3.goodSeeds_flatPair_full
    oddFace_obstructionX oddFace_obstructionY flatPair_obstructionSample

/-- At the explicit sample the E3 varying component family really has two
physical components. -/
theorem card_obstructionSample_physicalComponents :
    (physicalComponents {⟨obstructionX, oddFace_obstructionX⟩,
      ⟨obstructionY, oddFace_obstructionY⟩} obstructionGoodSeeds).card = 2 :=
  SquareIce.TorusLimit.SelectedFieldE3.card_physicalComponents_flatPair_full
    oddFace_obstructionX oddFace_obstructionY obstructionX_ne_obstructionY
    flatPair_obstructionSample obstructionGoodSeeds

/-- Both actual odd signs at the concrete flat-odd sample are plus. -/
lemma physicalSigns_obstructionSample :
    PhysicalSignsAt (normalizedHeight obstructionSample) obstructionX obstructionY =
      plusPair := by
  rw [normalizedHeight_obstructionSample]
  funext b
  cases b <;>
    norm_num [PhysicalSignsAt, plusPair, oddSpin, HeightEnsemble.spinBool,
      flatOddHeight_apply, obstructionX, obstructionY, OddFace, EvenFace,
      Int.odd_iff, Int.even_iff, signPow]

/-- The first literal E3 `actualComponentSigns` coordinate is therefore plus,
not an auxiliary independent label. -/
theorem obstructionSample_actualComponentSigns_first :
    actualComponentSigns obstructionGoodSeeds
      (componentIndex obstructionGoodSeeds
        (⟨⟨obstructionX, oddFace_obstructionX⟩, by simp⟩ :
          ({⟨obstructionX, oddFace_obstructionX⟩,
            ⟨obstructionY, oddFace_obstructionY⟩} : Finset OddFaceIndex))) = true := by
  rw [SquareIce.TorusLimit.SelectedFieldE3.actualComponentSigns_flatPair_first_full
    oddFace_obstructionX oddFace_obstructionY obstructionGoodSeeds _ rfl,
    physicalSigns_obstructionSample]
  rfl

end

end SquareIce.ComponentBandBridge.CompatibleO1.SelectedFieldE3
