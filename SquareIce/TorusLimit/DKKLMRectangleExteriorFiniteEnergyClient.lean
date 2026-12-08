import SquareIce.TorusLimit.DKKLMRectangleExteriorFiniteEnergy
import SquareIce.TorusLimit.DKKLMPeriodicExteriorObstruction
import SquareIce.TorusLimit.ProtectiveFiniteFibre
import SquareIce.TorusLimit.AdaptiveGeometricConditioning

set_option warningAsError true

/-!
# A supported mixed-sign canonical exterior cylinder

On the existing period-32 E8 state, the east unit rectangle based at `(16,16)`
contains `(18,16)` but has `(24,16)` and `(28,16)` beyond its `1/5` buffer.
The canonical-representative exterior cylinder is therefore supported and
has both a negative and a positive prescribed spin. Its all-plus estimate at `(18,16)`
has exact E8 denominator and lower bound `1/32`. No homogeneous reveal can
represent this conditioning event.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.Client

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open GeometricPartialCircuit ProtectiveFiniteFibre
open SquareIce.UnpinnedDKKLM.FullPlaneConditional
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.Projected
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit.HighestEnvelope.AdaptiveGeometry

noncomputable section

/-- The unread target in the literal east rectangle. -/
def targetFace : Lattice := (18, 16)

/-- A negative-spin exterior face on the existing inner circuit. -/
def negativeFace : Lattice := (24, 16)

/-- A positive-spin exterior face on the existing outer circuit. -/
def positiveFace : Lattice := (28, 16)

/-- The one-site all-plus target. -/
noncomputable def targetSet : Finset (Vertex 32) := {vertexMod 32 targetFace}

/-- The actual spins of the supported period-32 state, fixed at every torus
residue whose canonical representative is beyond the rectangle buffer. -/
noncomputable def mixedBufferedReveal : EvenSpinReveal 32 :=
  bufferedExteriorReveal finiteSeed 1 0
    (torusSpin (includeZeroWinding finiteState).1)

lemma targetFace_even : EvenFace targetFace := by
  norm_num [targetFace, EvenFace, Int.even_iff]

lemma negativeFace_even : EvenFace negativeFace := by
  norm_num [negativeFace, EvenFace, Int.even_iff]

lemma positiveFace_even : EvenFace positiveFace := by
  norm_num [positiveFace, EvenFace, Int.even_iff]

lemma vertexRep_targetFace : vertexRep 32 (vertexMod 32 targetFace) = targetFace := by
  apply vertexRep_vertexMod_of_coords <;> norm_num [targetFace]

lemma vertexRep_negativeFace : vertexRep 32 (vertexMod 32 negativeFace) = negativeFace := by
  apply vertexRep_vertexMod_of_coords <;> norm_num [negativeFace]

lemma vertexRep_positiveFace : vertexRep 32 (vertexMod 32 positiveFace) = positiveFace := by
  apply vertexRep_vertexMod_of_coords <;> norm_num [positiveFace]

/-- The target lies in the actual east crossing rectangle `[17,18]×[-8,40]`. -/
theorem targetFace_mem_crossingRectangle :
    Pick.toReal targetFace ∈ crossingRectangle finiteSeed 1 0 := by
  norm_num [targetFace, finiteSeed, crossingRectangle, crossingRectangleE,
    mem_translatedRectangle, Components.integerToPlane, Pick.toReal]

theorem targetFace_infDist :
    Metric.infDist (Pick.toReal targetFace) (crossingRectangle finiteSeed 1 0) = 0 :=
  Metric.infDist_zero_of_mem targetFace_mem_crossingRectangle

/-- The target is omitted by the canonical-representative mask. A remote
periodic lift is observed by the full-plane field; see below. -/
theorem targetFace_not_mem_rectangleExteriorSupport :
    targetFace ∉ rectangleExteriorSupport finiteSeed 1 0 := by
  intro h
  have hd := h.2
  rw [targetFace_infDist] at hd
  norm_num at hd

/-- The negative face is at distance at least six from the actual rectangle. -/
theorem six_le_negativeFace_infDist :
    (6 : ℝ) ≤ Metric.infDist (Pick.toReal negativeFace)
      (crossingRectangle finiteSeed 1 0) := by
  apply (Metric.le_infDist ⟨Pick.toReal targetFace, targetFace_mem_crossingRectangle⟩).mpr
  intro y hy
  have hy' := hy
  norm_num [finiteSeed, crossingRectangle, crossingRectangleE,
    mem_translatedRectangle, Components.integerToPlane] at hy'
  have hfirst : (6 : ℝ) ≤ dist (24 : ℝ) y.1 := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hy'.1.2])]
    linarith [hy'.1.2]
  norm_num [negativeFace, Pick.toReal, Prod.dist_eq]
  exact Or.inl hfirst

/-- The positive face is at distance at least ten from the actual rectangle. -/
theorem ten_le_positiveFace_infDist :
    (10 : ℝ) ≤ Metric.infDist (Pick.toReal positiveFace)
      (crossingRectangle finiteSeed 1 0) := by
  apply (Metric.le_infDist ⟨Pick.toReal targetFace, targetFace_mem_crossingRectangle⟩).mpr
  intro y hy
  have hy' := hy
  norm_num [finiteSeed, crossingRectangle, crossingRectangleE,
    mem_translatedRectangle, Components.integerToPlane] at hy'
  have hfirst : (10 : ℝ) ≤ dist (28 : ℝ) y.1 := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hy'.1.2])]
    linarith [hy'.1.2]
  norm_num [positiveFace, Pick.toReal, Prod.dist_eq]
  exact Or.inl hfirst

theorem negativeFace_mem_rectangleExteriorSupport :
    negativeFace ∈ rectangleExteriorSupport finiteSeed 1 0 := by
  refine ⟨negativeFace_even, ?_⟩
  have h := (by norm_num : (1 : ℝ) / 5 ≤ 6).trans six_le_negativeFace_infDist
  simpa only [Nat.cast_one] using h

theorem positiveFace_mem_rectangleExteriorSupport :
    positiveFace ∈ rectangleExteriorSupport finiteSeed 1 0 := by
  refine ⟨positiveFace_even, ?_⟩
  simpa only [Nat.cast_one] using
    (by norm_num : (1 : ℝ) / 5 ≤ 10).trans ten_le_positiveFace_infDist

theorem negativeVertex_mem_mixedBufferedReveal :
    vertexMod 32 negativeFace ∈ mixedBufferedReveal.spinSupport := by
  apply mem_bufferedExteriorReveal_spinSupport.mpr
  rw [vertexRep_negativeFace]
  exact negativeFace_mem_rectangleExteriorSupport

theorem positiveVertex_mem_mixedBufferedReveal :
    vertexMod 32 positiveFace ∈ mixedBufferedReveal.spinSupport := by
  apply mem_bufferedExteriorReveal_spinSupport.mpr
  rw [vertexRep_positiveFace]
  exact positiveFace_mem_rectangleExteriorSupport

theorem targetSet_not_mem_rectangleExteriorSupport :
    ∀ v ∈ targetSet, vertexRep 32 v ∉ rectangleExteriorSupport finiteSeed 1 0 := by
  intro v hv
  simp only [targetSet, Finset.mem_singleton] at hv
  subst v
  rw [vertexRep_targetFace]
  exact targetFace_not_mem_rectangleExteriorSupport

theorem targetSet_even :
    ∀ v ∈ targetSet, EvenFace (vertexRep 32 v) := by
  intro v hv
  simp only [targetSet, Finset.mem_singleton] at hv
  subst v
  rw [vertexRep_targetFace]
  exact targetFace_even

lemma targetSet_card : targetSet.card = 1 := by
  simp [targetSet]

/-- On even faces, the existing period-32 state has exactly the prescribed
`finiteSpin` values when read through the original E8 gauge-height map. -/
theorem torusSpin_finiteState_vertexMod {z : Lattice} (hz : EvenFace z) :
    torusSpin (includeZeroWinding finiteState).1 (vertexMod 32 z) = finiteSpin (vertexMod 32 z) := by
  have ha := torusSpin_vertexMod (L := 32) (by decide) (includeZeroWinding finiteState).1 z
  rw [gaugeHeight_includeZeroWinding_eq_twoGaugeHeight, twoGaugeHeight_finiteState] at ha
  have hb := faceSpin_evenSpinHeight (L := 32) (by decide) finiteSpin z
  have hrep : EvenFace (vertexRep 32 (vertexMod 32 z)) :=
    (evenFace_vertexMod_iff (L := 32) (by decide)
      (vertexMod_vertexRep 32 (vertexMod 32 z)).symm).mp hz
  have hn : evenSpinRepresentative finiteSpin (vertexMod 32 z) =
      finiteSpin (vertexMod 32 z) := by
    simp [evenSpinRepresentative, hrep]
  rw [hn] at hb
  have heq : (if torusSpin (includeZeroWinding finiteState).1 (vertexMod 32 z)
      then (1 : ℤ) else -1) =
      (if finiteSpin (vertexMod 32 z) then (1 : ℤ) else -1) := ha.trans hb.symm
  have hinj : Function.Injective (fun b : Bool => if b then (1 : ℤ) else -1) := by
    intro a b hab
    cases a <;> cases b <;> simp_all
  exact hinj heq

theorem mixedBufferedReveal_negativeValue :
    mixedBufferedReveal.spinValue (vertexMod 32 negativeFace) = false := by
  change torusSpin (includeZeroWinding finiteState).1 (vertexMod 32 negativeFace) = false
  rw [torusSpin_finiteState_vertexMod negativeFace_even,
    finiteSpin_of_mem_inner negativeFace (by simp [negativeFace, innerCircuit])]

theorem mixedBufferedReveal_positiveValue :
    mixedBufferedReveal.spinValue (vertexMod 32 positiveFace) = true := by
  change torusSpin (includeZeroWinding finiteState).1 (vertexMod 32 positiveFace) = true
  rw [torusSpin_finiteState_vertexMod positiveFace_even,
    finiteSpin_of_mem_outer positiveFace (by simp [positiveFace, outerCircuit])]

/-- In particular, the homogeneous positive-open-boundary transport cannot
represent this exterior fibre, for any polar domain. -/
theorem mixedBufferedReveal_not_homogeneous (D : PolarDomain 32) :
    ¬ IsHomogeneousOpenReveal D mixedBufferedReveal :=
  not_isHomogeneousOpenReveal_of_negative negativeVertex_mem_mixedBufferedReveal
    mixedBufferedReveal_negativeValue

/-- The actual included zero-winding state is supported in the E8 law. -/
theorem finiteState_e8_support :
    includeZeroWinding finiteState ∈ (e8PMF 32 1 le_rfl).support := by
  have hw : stateWeight 1 (includeZeroWinding finiteState) = 1 := by
    simp [stateWeight, includeZeroWinding, finiteState, squareIceAuxiliaryState,
      ofZeroWinding, auxiliaryWeight_one (evenAgreements_union_oddAgreements _) _]
  rw [PMF.mem_support_iff, e8PMF_apply, hw]
  exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.coe_ne_top⟩

theorem finiteState_spinPMF_support :
    toSpinState (includeZeroWinding finiteState) ∈ (spinPMF 32 1 le_rfl).support := by
  change toSpinState (includeZeroWinding finiteState) ∈
    ((e8PMF 32 1 le_rfl).map toSpinState).support
  exact (PMF.mem_support_map_iff toSpinState (e8PMF 32 1 le_rfl)
    (toSpinState (includeZeroWinding finiteState))).mpr
      ⟨includeZeroWinding finiteState, finiteState_e8_support, rfl⟩

/-- The same state belongs to the full mixed-sign exterior fibre. -/
theorem finiteState_mem_mixedBufferedReveal :
    toSpinState (includeZeroWinding finiteState) ∈ mixedBufferedReveal.event := by
  unfold mixedBufferedReveal
  rw [bufferedExteriorReveal_event_eq_spinEvent]
  intro v _hv
  rfl

theorem mixedBufferedReveal_supported :
    ∃ s ∈ mixedBufferedReveal.event, s ∈ (spinPMF 32 1 le_rfl).support :=
  ⟨toSpinState (includeZeroWinding finiteState), finiteState_mem_mixedBufferedReveal,
    finiteState_spinPMF_support⟩

/-- The canonical-representative cylinder is measurable for the exact
rectangle exterior sigma field on the original E8 gauge-height carrier. -/
theorem mixedBufferedReveal_measurable :
    MeasurableSet[rectangleExteriorSigma (fun a : State 32 => gaugeHeight a.1)
      finiteSeed 1 0] (toSpinState ⁻¹' mixedBufferedReveal.event) :=
  measurableSet_toSpinState_bufferedExteriorReveal_event (by decide) finiteSeed 1 0 _

/-- Its original E8 conditioning denominator is strictly positive. -/
theorem mixedBufferedReveal_e8_denominator_pos :
    0 < (e8PMF 32 1 le_rfl).toOuterMeasure (toSpinState ⁻¹' mixedBufferedReveal.event) :=
  e8_preimage_reveal_pos 1 le_rfl mixedBufferedReveal mixedBufferedReveal_supported

/-- The exact all-plus lower bound on the original E8 conditional ratio. -/
theorem one_div_32_le_mixedBufferedReveal_target_allPlus :
    let U := e8SignedEvent (signedPositiveSetEvent targetSet)
    let P := toSpinState ⁻¹' mixedBufferedReveal.event
    (1 : ℝ) / 32 ≤ (e8PMF 32 1 le_rfl).toMeasure.real (P ∩ U) /
      (e8PMF 32 1 le_rfl).toMeasure.real P := by
  dsimp only
  have hmain := inv_mul_le_e8_bufferedExterior_positiveSpinConditionalProbability
    (L := 32) (by decide) 1 le_rfl finiteSeed 1 0
    (torusSpin (includeZeroWinding finiteState).1) mixedBufferedReveal_supported
    targetSet targetSet_not_mem_rectangleExteriorSupport targetSet_even
  rw [targetSet_card] at hmain
  norm_num at hmain ⊢
  exact hmain


/-- One explicit period translate of the target. -/
def remoteTargetFace : Lattice := targetFace + ((32 : ℤ), 0)

lemma remoteTargetFace_even : EvenFace remoteTargetFace := by
  norm_num [remoteTargetFace, targetFace, EvenFace, Int.even_iff]

/-- This is the same torus residue, although its planar first coordinate is 50. -/
theorem remoteTargetFace_vertexMod :
    vertexMod 32 remoteTargetFace = vertexMod 32 targetFace := by
  decide +kernel

/-- The remote target coordinate is at distance at least 32 from the same
source rectangle, hence belongs to the literal `1/5` exterior support. -/
theorem remoteTargetFace_mem_rectangleExteriorSupport :
    remoteTargetFace ∈ rectangleExteriorSupport finiteSeed 1 0 := by
  have hdist : (32 : ℝ) ≤ Metric.infDist (Pick.toReal remoteTargetFace)
      (crossingRectangle finiteSeed 1 0) := by
    apply (Metric.le_infDist ⟨Pick.toReal targetFace, targetFace_mem_crossingRectangle⟩).mpr
    intro y hy
    have hy' := hy
    norm_num [finiteSeed, crossingRectangle, crossingRectangleE,
      mem_translatedRectangle, Components.integerToPlane] at hy'
    have hfirst : (32 : ℝ) ≤ dist (50 : ℝ) y.1 := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hy'.1.2])]
      linarith [hy'.1.2]
    norm_num [remoteTargetFace, targetFace, Pick.toReal, Prod.dist_eq]
    exact Or.inl hfirst
  refine ⟨remoteTargetFace_even, ?_⟩
  simpa only [Nat.cast_one] using
    (by norm_num : (1 : ℝ) / 5 ≤ 32).trans hdist

/-- The actual one-spin cylinder at the canonically internal target is
nevertheless measurable for the genuine full exterior sigma field. -/
theorem targetSpin_measurable_for_full_rectangleExteriorSigma :
    MeasurableSet[rectangleExteriorSigma (fun a : State 32 => gaugeHeight a.1)
      finiteSeed 1 0]
      {a : State 32 | torusSpin a.1 (vertexMod 32 targetFace) = true} := by
  apply PeriodicObstruction.measurableSet_torusSpin_eq (by decide) finiteSeed 1 0
  rw [vertexRep_targetFace]
  exact targetFace_even


/-- The signed all-plus target used in the E8 ratio is exactly the one-spin
cylinder above. -/
theorem e8SignedEvent_targetSet :
    e8SignedEvent (signedPositiveSetEvent targetSet) =
      {a : State 32 | torusSpin a.1 (vertexMod 32 targetFace) = true} := by
  ext a
  change (∀ x ∈ targetSet, evenSpinRepresentative (torusSpin a.1) x = true) ↔
    torusSpin a.1 (vertexMod 32 targetFace) = true
  simp only [targetSet, Finset.mem_singleton, forall_eq]
  have hrep : EvenFace (vertexRep 32 (vertexMod 32 targetFace)) := by
    rw [vertexRep_targetFace]
    exact targetFace_even
  simp [evenSpinRepresentative, hrep]

/-- Consequently the actual all-plus target is itself determined by the full
buffered exterior on the periodic carrier. -/
theorem targetAllPlus_measurable_for_full_rectangleExteriorSigma :
    MeasurableSet[rectangleExteriorSigma (fun a : State 32 => gaugeHeight a.1)
      finiteSeed 1 0] (e8SignedEvent (signedPositiveSetEvent targetSet)) := by
  rw [e8SignedEvent_targetSet]
  exact targetSpin_measurable_for_full_rectangleExteriorSigma

end

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.Client
