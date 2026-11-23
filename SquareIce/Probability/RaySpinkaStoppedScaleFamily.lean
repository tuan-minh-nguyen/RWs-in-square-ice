import SquareIce.Probability.RaySpinkaRepeatedOuterLossFiber

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-!
# Two genuine finite stopped scales with positive outermost loss

This module combines the radius-six and radius-ten successful adaptive fibres
into one dependently indexed family.  The indices are not interchangeable
formal labels: their stopped domains are respectively `diamond 6` and
`diamond 10`, and their positive second transitions are respectively
`diamond 4 → diamond 2` and `diamond 8 → diamond 6`.

At each scale the law below is the actual saturated adaptive reveal-and-
resample law on the original finite proper-three-colouring space.  I compute
its point masses on two distinct successful extensions, prove that its second
scale loss is positive with outer-measure one, and retain the strictly positive
mass of the successful event under the original finite-volume uniform law.

This is a two-scale finite mechanism only.  It does not construct a joint law
across scales, prove independence, iterate over an unbounded scale sequence,
or assert an arm estimate in infinite volume.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel SquareIce LoopGeometry

noncomputable section

/-- The two completed finite radii for which the actual stopped extension
fibres and positive second losses have been constructed. -/
inductive StoppedLossScale where
  | radiusSix
  | radiusTen
  deriving DecidableEq, Repr

/-- The finite vertex type at each scale. -/
abbrev stoppedScaleVertex : StoppedLossScale → Type
  | .radiusSix => PositiveSecondDomain
  | .radiusTen => RepeatedLossDomain

instance stoppedScaleVertexFintype : ∀ s : StoppedLossScale,
    Fintype (stoppedScaleVertex s)
  | .radiusSix => (inferInstance : Fintype PositiveSecondDomain)
  | .radiusTen => (inferInstance : Fintype RepeatedLossDomain)

/-- The original finite square-lattice model at each scale. -/
noncomputable abbrev stoppedScaleModel : ∀ s : StoppedLossScale,
    FiniteColoringModel (stoppedScaleVertex s)
  | .radiusSix => positiveSecondModel
  | .radiusTen => repeatedLossModel

instance stoppedScaleColoringNonempty : ∀ s : StoppedLossScale,
    Nonempty (Coloring (stoppedScaleModel s))
  | .radiusSix => squareLatticeColoringNonempty (diamond 8) (by decide : (0 : ZMod 3) ≠ 1)
  | .radiusTen => squareLatticeColoringNonempty (diamond 12) (by decide : (0 : ZMod 3) ≠ 1)

/-- The successful saturated event at each scale. -/
abbrev StoppedScaleEvent : ∀ s : StoppedLossScale,
    Coloring (stoppedScaleModel s) → Prop
  | .radiusSix => PositiveSecondEvent
  | .radiusTen => RepeatedLossEvent

/-- A successful finite colouring, carrying its proof of membership. -/
abbrev StoppedScaleFiber (s : StoppedLossScale) :=
  {c : Coloring (stoppedScaleModel s) // StoppedScaleEvent s c}

noncomputable instance stoppedScaleFiberFintype : ∀ s : StoppedLossScale,
    Fintype (StoppedScaleFiber s)
  | .radiusSix => positiveSecondFiberFintype
  | .radiusTen => repeatedLossFiberFintype

noncomputable instance stoppedScaleFiberNonempty : ∀ s : StoppedLossScale,
    Nonempty (StoppedScaleFiber s)
  | .radiusSix => positiveSecondFiberNonempty
  | .radiusTen => repeatedLossFiberNonempty

/-- The actual adaptive observation embedding at each scale. -/
abbrev stoppedScaleObservationEmbedding : ∀ s : StoppedLossScale,
    Bool → stoppedScaleVertex s → stoppedScaleVertex s
  | .radiusSix => positiveSecondObservationEmbedding
  | .radiusTen => repeatedLossObservationEmbedding

/-- The actual stopping branch at each scale. -/
abbrev stoppedScaleStoppingBranch : ∀ s : StoppedLossScale,
    Coloring (stoppedScaleModel s) → Bool
  | .radiusSix => positiveSecondStoppingBranch
  | .radiusTen => repeatedLossStoppingBranch

/-- Both branch rules are genuine adaptive observation rules. -/
theorem stoppedScaleStoppingBranch_adaptive (s : StoppedLossScale) :
    AdaptiveObservationRule (stoppedScaleObservationEmbedding s)
      (stoppedScaleStoppingBranch s) := by
  cases s
  · exact positiveSecondStoppingBranch_adaptive
  · exact repeatedLossStoppingBranch_adaptive

/-- Both successful events are stable on every selected extension fibre. -/
theorem stoppedScaleEvent_saturated (s : StoppedLossScale) :
    SaturatedAdaptiveEvent (stoppedScaleObservationEmbedding s)
      (stoppedScaleStoppingBranch s) (StoppedScaleEvent s) := by
  cases s
  · exact positiveSecondEvent_saturated
  · exact repeatedLossEvent_saturated

/-- The stopped conditional extension law, kept on the original finite
colouring space rather than identified with an abstract event type. -/
noncomputable def stoppedScaleConditionalLaw (s : StoppedLossScale) :
    PMF (Coloring (stoppedScaleModel s)) :=
  saturatedAdaptiveResamplingLaw
    (stoppedScaleObservationEmbedding s)
    (stoppedScaleStoppingBranch s)
    (StoppedScaleEvent s)

/-- The original finite-volume square-lattice uniform law at each scale. -/
noncomputable def stoppedScaleFiniteLaw (s : StoppedLossScale) :
    PMF (Coloring (stoppedScaleModel s)) :=
  match s with
  | .radiusSix => squareLatticeUniformLaw (diamond 8) (by decide : (0 : ZMod 3) ≠ 1)
  | .radiusTen => squareLatticeUniformLaw (diamond 12) (by decide : (0 : ZMod 3) ≠ 1)

/-- The second dyadic-loss statistic, extended by zero outside the successful
event.  At radius ten this is the first coordinate of the proved pair `(1,1)`;
the separate fourth loss is not needed by this two-scale comparison. -/
noncomputable def stoppedScaleResampledSecondLoss : ∀ s : StoppedLossScale,
    Coloring (stoppedScaleModel s) → ℕ
  | .radiusSix => positiveSecondResampledSecondScaleLoss
  | .radiusTen => fun c => (repeatedResampledLossPair c).1

/-- The stopped domain function at each scale. -/
def stoppedScaleStoppedDomain : ∀ s : StoppedLossScale,
    Coloring (stoppedScaleModel s) → Finset (ℤ × ℤ)
  | .radiusSix => positiveSecondStoppedDomain
  | .radiusTen => repeatedLossStoppedDomain

/-- Radius of the old parent at each scale. -/
def stoppedScaleParentRadius : StoppedLossScale → ℕ
  | .radiusSix => 6
  | .radiusTen => 10

/-- Radius of the first genuine selected child at each scale. -/
def stoppedScaleFirstRadius : StoppedLossScale → ℕ
  | .radiusSix => 4
  | .radiusTen => 8

/-- Radius of the second genuine selected child at each scale. -/
def stoppedScaleSecondRadius : StoppedLossScale → ℕ
  | .radiusSix => 2
  | .radiusTen => 6

@[simp] theorem stoppedScaleResampledSecondLoss_of_event
    {s : StoppedLossScale} {c : Coloring (stoppedScaleModel s)}
    (hc : StoppedScaleEvent s c) : stoppedScaleResampledSecondLoss s c = 1 := by
  cases s
  · exact positiveSecondResampledSecondScaleLoss_of_event hc
  · change (repeatedResampledLossPair c).1 = 1
    rw [repeatedResampledLossPair_of_event hc]

/-- The two parent radii and the two positive second transitions are literally
distinct; this is not one event with two names. -/
theorem stoppedScale_secondTransition_distinct :
    stoppedScaleParentRadius .radiusSix ≠ stoppedScaleParentRadius .radiusTen ∧
      (stoppedScaleFirstRadius .radiusSix, stoppedScaleSecondRadius .radiusSix) ≠
        (stoppedScaleFirstRadius .radiusTen, stoppedScaleSecondRadius .radiusTen) := by
  norm_num [stoppedScaleParentRadius, stoppedScaleFirstRadius, stoppedScaleSecondRadius]

/-- The displayed second transition loses exactly one literal dyadic exponent
at each scale. -/
theorem stoppedScale_secondTransition_dyadicLoss (s : StoppedLossScale) :
    dyadicRadiusDecrement (diamond (stoppedScaleFirstRadius s))
      (diamond (stoppedScaleSecondRadius s)) 0 = 1 := by
  cases s
  · rw [stoppedScaleFirstRadius, stoppedScaleSecondRadius, dyadicRadiusDecrement,
      enclosedDyadicExponent_diamond_four, enclosedDyadicExponent_diamond_two]
  · rw [stoppedScaleFirstRadius, stoppedScaleSecondRadius, dyadicRadiusDecrement,
      enclosedDyadicExponent_diamond_eight, enclosedDyadicExponent_diamond_six_new]

/-- On every successful sample the stopped domain is the corresponding old
parent domain. -/
theorem stoppedScaleStoppedDomain_of_event {s : StoppedLossScale}
    (c : StoppedScaleFiber s) :
    stoppedScaleStoppedDomain s c.1 = diamond (stoppedScaleParentRadius s) := by
  cases s
  · exact positiveSecondStoppedDomain_of_event c
  · exact repeatedLossStoppedDomain_of_event c

/-- Exact disintegration of the actual stopped law at both scales. -/
theorem stoppedScaleConditionalLaw_eq_map (s : StoppedLossScale) :
    stoppedScaleConditionalLaw s =
      (PMF.uniformOfFintype (StoppedScaleFiber s)).map (fun c => c.1) := by
  cases s
  · simpa only [stoppedScaleConditionalLaw, stoppedScaleObservationEmbedding,
      stoppedScaleStoppingBranch, StoppedScaleEvent, StoppedScaleFiber,
      positiveSecondUniformLaw] using positiveSecondStoppedResampling_conditional
  · simpa only [stoppedScaleConditionalLaw, stoppedScaleObservationEmbedding,
      stoppedScaleStoppingBranch, StoppedScaleEvent, StoppedScaleFiber,
      repeatedLossUniformLaw] using repeatedLossStoppedResampling_conditional

/-- The successful event has strictly positive mass before conditioning, at
both distinct finite radii. -/
theorem stoppedScaleFiniteLaw_event_mass_pos (s : StoppedLossScale) :
    0 < (stoppedScaleFiniteLaw s).toOuterMeasure
      {c | StoppedScaleEvent s c} := by
  cases s
  · exact positiveSecond_event_mass_pos
  · exact repeatedLoss_event_mass_pos

/-- Strict positivity is already visible in the original finite-volume law,
before conditioning on a stopped extension fibre. -/
theorem stoppedScaleFiniteLaw_secondLoss_pos (s : StoppedLossScale) :
    0 < (stoppedScaleFiniteLaw s).toOuterMeasure
      {c | 0 < stoppedScaleResampledSecondLoss s c} := by
  apply (stoppedScaleFiniteLaw_event_mass_pos s).trans_le
  apply (stoppedScaleFiniteLaw s).toOuterMeasure.mono
  intro c hc
  change 0 < stoppedScaleResampledSecondLoss s c
  rw [stoppedScaleResampledSecondLoss_of_event hc]
  exact Nat.zero_lt_one

/-- At both scales the actual stopped conditional law assigns outer-measure
one to strict positivity of the second genuine dyadic loss. -/
theorem stoppedScaleConditionalLaw_secondLoss_pos (s : StoppedLossScale) :
    (stoppedScaleConditionalLaw s).toOuterMeasure
      {c | 0 < stoppedScaleResampledSecondLoss s c} = 1 := by
  rw [stoppedScaleConditionalLaw_eq_map, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_eq_one_iff]
  intro c _hc
  change 0 < stoppedScaleResampledSecondLoss s c.1
  rw [stoppedScaleResampledSecondLoss_of_event c.2]
  exact Nat.zero_lt_one

/-- A base successful extension at each scale. -/
noncomputable def stoppedScaleBase : ∀ s : StoppedLossScale, StoppedScaleFiber s
  | .radiusSix => ⟨positiveSecondBaseColoring, positiveSecondFiberWitness.2⟩
  | .radiusTen => ⟨repeatedLossBaseColoring, repeatedLossFiberWitness.2⟩

/-- A different successful extension with the same stopped observation. -/
noncomputable def stoppedScaleVariant : ∀ s : StoppedLossScale, StoppedScaleFiber s
  | .radiusSix => ⟨positiveSecondVariantColoring, positiveSecondVariant_event⟩
  | .radiusTen => ⟨repeatedLossVariantColoring, repeatedLossVariant_event⟩

/-- The two named extensions are different at both scales. -/
theorem stoppedScaleBase_ne_variant (s : StoppedLossScale) :
    (stoppedScaleBase s).1 ≠ (stoppedScaleVariant s).1 := by
  cases s
  · exact fun h => positiveSecondVariant_ne_base h.symm
  · exact fun h => repeatedLossVariant_ne_base h.symm

/-- The base and variant have literally the same observation at their actual
stopping branches.  Thus their distinct positive masses are nondegeneracy
within one stopped fibre, not merely across a mixture of different fibres. -/
theorem stoppedScaleBase_variant_sameStoppedObservation (s : StoppedLossScale) :
    restrict (stoppedScaleObservationEmbedding s
      (stoppedScaleStoppingBranch s (stoppedScaleBase s).1)) (stoppedScaleBase s).1.1 =
    restrict (stoppedScaleObservationEmbedding s
      (stoppedScaleStoppingBranch s (stoppedScaleVariant s).1))
      (stoppedScaleVariant s).1.1 := by
  cases s
  · have hb : positiveSecondStoppingBranch positiveSecondBaseColoring = false := by
      simp only [positiveSecondStoppingBranch, decide_eq_false_iff_not]
      exact positiveSecondEvent_probe_ne_zero positiveSecondFiberWitness.2
    have hv : positiveSecondStoppingBranch positiveSecondVariantColoring = false := by
      simp only [positiveSecondStoppingBranch, decide_eq_false_iff_not]
      exact positiveSecondEvent_probe_ne_zero positiveSecondVariant_event
    change restrict (positiveSecondObservationEmbedding
        (positiveSecondStoppingBranch positiveSecondBaseColoring))
        positiveSecondBaseColoring.1 =
      restrict (positiveSecondObservationEmbedding
        (positiveSecondStoppingBranch positiveSecondVariantColoring))
        positiveSecondVariantColoring.1
    rw [hb, hv]
    exact positiveSecond_two_extensions.2.symm
  · have hb : repeatedLossStoppingBranch repeatedLossBaseColoring = false := by
      simp only [repeatedLossStoppingBranch, decide_eq_false_iff_not]
      exact repeatedLossEvent_origin_ne_zero repeatedLossFiberWitness.2
    have hv : repeatedLossStoppingBranch repeatedLossVariantColoring = false := by
      simp only [repeatedLossStoppingBranch, decide_eq_false_iff_not]
      exact repeatedLossEvent_origin_ne_zero repeatedLossVariant_event
    change restrict (repeatedLossObservationEmbedding
        (repeatedLossStoppingBranch repeatedLossBaseColoring))
        repeatedLossBaseColoring.1 =
      restrict (repeatedLossObservationEmbedding
        (repeatedLossStoppingBranch repeatedLossVariantColoring))
        repeatedLossVariantColoring.1
    rw [hb, hv]
    exact repeatedLoss_two_extensions.2.symm

/-- Both stopping rules take two values on their original finite model. -/
theorem stoppedScaleStoppingBranch_nonconstant (s : StoppedLossScale) :
    ∃ c d : Coloring (stoppedScaleModel s),
      stoppedScaleStoppingBranch s c ≠ stoppedScaleStoppingBranch s d := by
  cases s
  · exact positiveSecondStoppingBranch_nonconstant
  · exact repeatedLossStoppingBranch_nonconstant

/-- Uniform successful-fibre mass pushed into the original finite colouring
space has the expected exact point mass. -/
lemma uniformStoppedFiberMap_apply
    {α : Type*} [Fintype α] {S : α → Prop}
    [Fintype {c // S c}] [Nonempty {c // S c}] (c : {c // S c}) :
    ((PMF.uniformOfFintype {c // S c}).map (fun c => c.1)) c.1 =
      (Fintype.card {c // S c} : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.map_apply, tsum_eq_single c]
  · rw [if_pos rfl, PMF.uniformOfFintype_apply]
  · intro b hb
    have hne : c.1 ≠ b.1 := by
      intro h
      apply hb
      exact Subtype.ext h.symm
    rw [if_neg hne]

/-- Exact stopped-law mass of the base extension. -/
theorem stoppedScaleConditionalLaw_base_apply (s : StoppedLossScale) :
    stoppedScaleConditionalLaw s (stoppedScaleBase s).1 =
      (Fintype.card (StoppedScaleFiber s) : ℝ≥0∞)⁻¹ := by
  rw [stoppedScaleConditionalLaw_eq_map]
  exact uniformStoppedFiberMap_apply (stoppedScaleBase s)

/-- Exact stopped-law mass of the second successful extension. -/
theorem stoppedScaleConditionalLaw_variant_apply (s : StoppedLossScale) :
    stoppedScaleConditionalLaw s (stoppedScaleVariant s).1 =
      (Fintype.card (StoppedScaleFiber s) : ℝ≥0∞)⁻¹ := by
  rw [stoppedScaleConditionalLaw_eq_map]
  exact uniformStoppedFiberMap_apply (stoppedScaleVariant s)

/-- Nondegeneracy: at each scale the actual stopped law positively charges two
distinct full finite colourings, and both carry the positive second loss. -/
theorem stoppedScaleConditionalLaw_two_positive_loss_extensions
    (s : StoppedLossScale) :
    ∃ c d : Coloring (stoppedScaleModel s), c ≠ d ∧
      0 < stoppedScaleConditionalLaw s c ∧
      0 < stoppedScaleConditionalLaw s d ∧
      0 < stoppedScaleResampledSecondLoss s c ∧
      0 < stoppedScaleResampledSecondLoss s d := by
  refine ⟨(stoppedScaleBase s).1, (stoppedScaleVariant s).1,
    stoppedScaleBase_ne_variant s, ?_, ?_, ?_, ?_⟩
  · rw [stoppedScaleConditionalLaw_base_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  · rw [stoppedScaleConditionalLaw_variant_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  · rw [stoppedScaleResampledSecondLoss_of_event (stoppedScaleBase s).2]
    exact Nat.zero_lt_one
  · rw [stoppedScaleResampledSecondLoss_of_event (stoppedScaleVariant s).2]
    exact Nat.zero_lt_one

end

end SquareIce.RaySpinka
