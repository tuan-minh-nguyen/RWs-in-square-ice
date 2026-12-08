import SquareIce.TorusLimit.DKKLMGeneralExteriorFiniteEnergy
import SquareIce.TorusLimit.DKKLMRectangleExteriorFiniteEnergyClient

set_option warningAsError true

/-!
# Two charged atoms of a general canonical exterior event

The two DKKLM gauges of the existing period-32 configuration give opposite
spin observations and are both square-ice supported.  We condition on the
union of their two canonical exterior cells.  This is a genuinely varying,
nonhomogeneous observation, unlike a single exact buffered reveal.  The
original-E8 denominator includes both cells; the target remains the unread
one-site set in the actual rectangle.  This finite client is not a full-plane
law or an adaptive rectangle estimate.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.General.Client

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open SquareIce.UnpinnedDKKLM.FullPlaneConditional
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise
open SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.Client
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry

noncomputable section

/-- The same period-32 configuration in the other DKKLM gauge. -/
noncomputable def oppositeState : State 32 :=
  includeZeroWinding (squareIceAuxiliaryState (finiteEnvironment, true))

/-- The two genuinely different canonical exterior observations. -/
noncomputable def twoGaugePatterns :
    Set (rectangleExteriorVertexSupport (L := 32) finiteSeed 1 0 → Bool) :=
  {exteriorSpinObservation finiteSeed 1 0 (includeZeroWinding finiteState),
    exteriorSpinObservation finiteSeed 1 0 oppositeState}

/-- The other gauge is a supported original-E8 square-ice atom. -/
theorem oppositeState_e8_support : oppositeState ∈ (e8PMF 32 1 le_rfl).support := by
  have hw : stateWeight 1 oppositeState = 1 := by
    simp [stateWeight, oppositeState, includeZeroWinding, squareIceAuxiliaryState,
      ofZeroWinding, auxiliaryWeight_one (evenAgreements_union_oddAgreements _) _]
  rw [PMF.mem_support_iff, e8PMF_apply, hw]
  exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.coe_ne_top⟩

/-- Adding the second gauge reverses the actual positive exterior spin. -/
theorem oppositeState_positiveFace_spin :
    torusSpin oppositeState.1 (vertexMod 32 positiveFace) = false := by
  have htwo : twoGaugeHeight (squareIceAuxiliaryState (finiteEnvironment, true)).1 =
      fun z => twoGaugeHeight finiteState.1 z + 2 := by
    funext z
    simp [finiteState, squareIceAuxiliaryState, twoGaugeHeight, twoGaugeOffset]
  have hface : faceSpin
      (twoGaugeHeight (squareIceAuxiliaryState (finiteEnvironment, true)).1)
      positiveFace = -1 := by
    simp only [faceSpin, if_pos positiveFace_even]
    rw [htwo]
    change evenSpin (fun z => twoGaugeHeight finiteState.1 z + 2) positiveFace = -1
    rw [evenSpin_add_two, twoGaugeHeight_finiteState,
      evenSpin_finiteHeight_of_even positiveFace_even,
      finiteSpin_of_mem_outer positiveFace (by simp [positiveFace, outerCircuit])]
    norm_num
  have ha := torusSpin_vertexMod (L := 32) (by decide)
    (includeZeroWinding (squareIceAuxiliaryState (finiteEnvironment, true))).1 positiveFace
  rw [gaugeHeight_includeZeroWinding_eq_twoGaugeHeight, hface] at ha
  have hfinal : torusSpin (includeZeroWinding
      (squareIceAuxiliaryState (finiteEnvironment, true))).1
      (vertexMod 32 positiveFace) = false := by
    cases hspin : torusSpin (includeZeroWinding
      (squareIceAuxiliaryState (finiteEnvironment, true))).1
      (vertexMod 32 positiveFace) <;> simp [hspin] at ha ⊢
  exact hfinal

/-- The two canonical exterior patterns differ at the positive exterior face. -/
theorem twoGaugePatterns_ne :
    exteriorSpinObservation finiteSeed 1 0 (includeZeroWinding finiteState) ≠
      exteriorSpinObservation finiteSeed 1 0 oppositeState := by
  let v : rectangleExteriorVertexSupport (L := 32) finiteSeed 1 0 :=
    ⟨vertexMod 32 positiveFace,
      mem_rectangleExteriorVertexSupport.mpr positiveFace_mem_rectangleExteriorSupport⟩
  intro heq
  have hv := congrFun heq v
  have hbase : torusSpin (includeZeroWinding finiteState).1
      (vertexMod 32 positiveFace) = true := by
    rw [torusSpin_finiteState_vertexMod positiveFace_even]
    exact finiteSpin_of_mem_outer positiveFace (by simp [positiveFace, outerCircuit])
  change torusSpin (includeZeroWinding finiteState).1 (vertexMod 32 positiveFace) =
    torusSpin oppositeState.1 (vertexMod 32 positiveFace) at hv
  rw [hbase, oppositeState_positiveFace_spin] at hv
  contradiction

/-- The original gauge belongs to the union of the two exterior cells. -/
theorem finiteState_mem_twoGaugePatternEvent :
    includeZeroWinding finiteState ∈
      exteriorPatternEvent finiteSeed 1 0 twoGaugePatterns := by
  change exteriorSpinObservation finiteSeed 1 0 (includeZeroWinding finiteState) ∈
    twoGaugePatterns
  simp [twoGaugePatterns]

/-- The opposite gauge also belongs to that same union. -/
theorem oppositeState_mem_twoGaugePatternEvent :
    oppositeState ∈ exteriorPatternEvent finiteSeed 1 0 twoGaugePatterns := by
  change exteriorSpinObservation finiteSeed 1 0 oppositeState ∈ twoGaugePatterns
  simp [twoGaugePatterns]

/-- The combined conditioning event has strictly positive original-E8 real
mass; the exhibited supported original-gauge atom is included in it. -/
theorem twoGaugePatternEvent_e8_pos :
    0 < (e8PMF 32 1 le_rfl).toMeasure.real
      (exteriorPatternEvent finiteSeed 1 0 twoGaugePatterns) := by
  let a := includeZeroWinding finiteState
  have hatom : 0 < (e8PMF 32 1 le_rfl).toMeasure.real {a} := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
    exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp finiteState_e8_support)
      (PMF.apply_ne_top _ _)
  exact hatom.trans_le (measureReal_mono
    (Set.singleton_subset_iff.mpr finiteState_mem_twoGaugePatternEvent))

/-- The general construction retains the literal rectangle-exterior sigma
field for the two-cell event. -/
theorem twoGaugePatternEvent_measurable :
    MeasurableSet[rectangleExteriorSigma (fun a : State 32 => gaugeHeight a.1)
      finiteSeed 1 0] (exteriorPatternEvent finiteSeed 1 0 twoGaugePatterns) :=
  measurableSet_exteriorPatternEvent (by decide) finiteSeed 1 0 twoGaugePatterns

/-- The exact `1/32` all-plus lower bound now conditions on both distinct,
charged gauge cells at once, using their combined original-E8 mass. -/
theorem one_div_32_le_twoGaugePatternEvent_targetAllPlus :
    (1 : ℝ) / 32 ≤
      (e8PMF 32 1 le_rfl).toMeasure.real
        (exteriorPatternEvent finiteSeed 1 0 twoGaugePatterns ∩
          e8SignedEvent (signedPositiveSetEvent targetSet)) /
      (e8PMF 32 1 le_rfl).toMeasure.real
        (exteriorPatternEvent finiteSeed 1 0 twoGaugePatterns) := by
  have hmain := inv_mul_le_e8_exteriorPatternEvent_positiveSpinConditionalProbability
    (L := 32) (by decide) 1 le_rfl finiteSeed 1 0 twoGaugePatterns
    twoGaugePatternEvent_e8_pos targetSet targetSet_not_mem_rectangleExteriorSupport
    targetSet_even
  rw [targetSet_card] at hmain
  norm_num at hmain ⊢
  exact hmain

end

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.General.Client
