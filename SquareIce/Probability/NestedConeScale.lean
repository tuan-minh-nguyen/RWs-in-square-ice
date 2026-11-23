import SquareIce.Probability.GenuineStoppingExploration
import SquareIce.Probability.RaySpinkaTwoStepScale

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-!
# A saturated stopped history with positive core scale loss

The stopped diamond history has parent `diamond 2`, so it cannot inherit the
`diamond 4 -> diamond 2` loss of the separate two-step example. This module
puts that larger parent into an actual adaptive finite square-lattice event.

A successful colouring has a full-plane unit-step height witness agreeing
with it on `diamond 4`, with centre height four, outer-circuit height zero,
and middle-circuit height two. Revealing `diamond 4` preserves precisely this
event. The observation and certified core form `[diamond 4, diamond 2, {0}]`.
The core decrements are one and zero, with conditional probability one.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel SquareIce LoopGeometry

noncomputable section

local instance nestedConePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- One-site buffer outside the radius-four parent. -/
abbrev NestedConeDomain := diamond 5

/-- The literal finite square-lattice model on that buffer. -/
noncomputable def nestedConeModel : FiniteColoringModel NestedConeDomain :=
  squareLatticeModel (diamond 5) 0 1

local instance nestedConeModelNonempty : Nonempty (Coloring nestedConeModel) :=
  squareLatticeColoringNonempty (diamond 5) (by decide : (0 : ZMod 3) ≠ 1)

/-- The centre, as a vertex of the radius-five model. -/
def nestedConeOrigin : NestedConeDomain :=
  ⟨(0, 0), by norm_num [mem_diamond]⟩

lemma nestedConeOrigin_mem_diamond_four :
    (nestedConeOrigin : ℤ × ℤ) ∈ diamond 4 := by
  norm_num [nestedConeOrigin, mem_diamond]

lemma nestedCone_subset_five {z : ℤ × ℤ} (hz : z ∈ diamond 4) :
    z ∈ diamond 5 :=
  diamond_mono (by omega) hz

/-- Embed a point of the parent domain in the finite model. -/
def nestedConeVertex (z : ℤ × ℤ) (hz : z ∈ diamond 4) : NestedConeDomain :=
  ⟨z, nestedCone_subset_five hz⟩

@[simp] lemma nestedConeVertex_val (z : ℤ × ℤ) (hz : z ∈ diamond 4) :
    (nestedConeVertex z hz : ℤ × ℤ) = z := rfl

/-- `true` is the zero-centre fallback; `false` reveals the whole parent. -/
def nestedConeStoppingBranch (c : Coloring nestedConeModel) : Bool :=
  decide (c.1 nestedConeOrigin = 0)

/-- On the successful branch the observation repeats the centre outside the
parent domain. The fallback reveals every vertex. -/
def nestedConeObservationEmbedding (b : Bool)
    (v : NestedConeDomain) : NestedConeDomain :=
  if b then v else if v.1 ∈ diamond 4 then v else nestedConeOrigin

lemma nestedConeObservationEmbedding_of_mem {v : NestedConeDomain}
    (hv : v.1 ∈ diamond 4) :
    nestedConeObservationEmbedding false v = v := by
  simp [nestedConeObservationEmbedding, hv]

lemma nestedConeObservationEmbedding_origin (b : Bool) :
    nestedConeObservationEmbedding b nestedConeOrigin = nestedConeOrigin := by
  cases b <;> simp [nestedConeObservationEmbedding, nestedConeOrigin_mem_diamond_four]

/-- The zero/nonzero branch is stopping-compatible with its observation. -/
theorem nestedConeStoppingBranch_adaptive :
    AdaptiveObservationRule nestedConeObservationEmbedding
      nestedConeStoppingBranch := by
  intro c d hcd
  by_cases hc : c.1 nestedConeOrigin = 0
  · have hfull : c.1 = d.1 := by
      funext v
      have hv := congrFun hcd v
      simpa [nestedConeStoppingBranch, hc, restrict,
        nestedConeObservationEmbedding, Function.comp_def] using hv
    have h : c = d := Subtype.ext hfull
    rw [h]
  · have hv := congrFun hcd nestedConeOrigin
    have horigin : c.1 nestedConeOrigin = d.1 nestedConeOrigin := by
      simpa [nestedConeStoppingBranch, hc, restrict,
        nestedConeObservationEmbedding, nestedConeOrigin_mem_diamond_four,
        Function.comp_def] using hv
    have hd : d.1 nestedConeOrigin ≠ 0 := by
      rw [← horigin]
      exact hc
    simp [nestedConeStoppingBranch, hc, hd]

/-- The same nonconstant stop preserves the full finite uniform law. -/
theorem nestedConeStoppedResampling_unconditional :
    adaptiveExplorationResamplingLaw nestedConeModel nestedConeObservationEmbedding
        nestedConeStoppingBranch = PMF.uniformOfFintype (Coloring nestedConeModel) := by
  exact adaptiveExplorationResamplingLaw_eq_uniform nestedConeModel
    nestedConeObservationEmbedding nestedConeStoppingBranch
    nestedConeStoppingBranch_adaptive

/-- Membership of the actual boundary circuit implies even parity. -/
lemma evenVertex_of_mem_outerDiamondCircuit {z : ℤ × ℤ}
    (hz : z ∈ outerDiamondCircuit) : EvenVertex z := by
  simp only [outerDiamondCircuit, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num [EvenVertex]

lemma alternatingColor_zero_of_mem_outerDiamondCircuit {z : ℤ × ℤ}
    (hz : z ∈ outerDiamondCircuit) : alternatingColor 0 1 z = 0 := by
  simp [alternatingColor, evenVertex_of_mem_outerDiamondCircuit hz]

lemma alternatingColor_one_of_adjacent_outerDiamondCircuit {z w : ℤ × ℤ}
    (hz : z ∈ outerDiamondCircuit) (hzw : ColoringAdjacent z w) :
    alternatingColor 0 1 w = 1 := by
  have hp := (evenVertex_iff_not_of_adjacent hzw).mp
    (evenVertex_of_mem_outerDiamondCircuit hz)
  simp [alternatingColor, hp]

/-- The positive cone inside the parent, extended by the frozen alternating
colouring outside it. -/
noncomputable def nestedConeGlobalColor : ℤ × ℤ → ZMod 3 := fun z =>
  if z ∈ diamond 4 then (coneHeight z : ZMod 3) else alternatingColor 0 1 z

lemma nestedConeGlobalColor_proper : IsProperColoring nestedConeGlobalColor := by
  rw [isProperColoring_iff_adjacent]
  intro z w hzw
  by_cases hz : z ∈ diamond 4
  · by_cases hw : w ∈ diamond 4
    · simpa only [nestedConeGlobalColor, if_pos hz, if_pos hw] using
        (isProperColoring_iff_adjacent _).mp
          (height_isProperColoring _ coneHeight_isHeight) z w hzw
    · have hc : z ∈ outerDiamondCircuit :=
        mem_outerDiamondCircuit_of_inside_outside hz hw hzw
      have hz0 : coneHeight z = 0 := coneHeight_on_outerDiamondCircuit hc
      simp only [nestedConeGlobalColor, if_pos hz, if_neg hw]
      rw [hz0, alternatingColor_one_of_adjacent_outerDiamondCircuit hc hzw]
      decide
  · by_cases hw : w ∈ diamond 4
    · have hc : w ∈ outerDiamondCircuit :=
        mem_outerDiamondCircuit_of_inside_outside hw hz (coloringAdjacent_symm hzw)
      have hw0 : coneHeight w = 0 := coneHeight_on_outerDiamondCircuit hc
      simp only [nestedConeGlobalColor, if_neg hz, if_pos hw]
      rw [hw0, alternatingColor_one_of_adjacent_outerDiamondCircuit hc
        (coloringAdjacent_symm hzw)]
      decide
    · simpa only [nestedConeGlobalColor, if_neg hz, if_neg hw] using
        alternatingColor_ne_of_adjacent (by decide : (0 : ZMod 3) ≠ 1) hzw

lemma nestedConeGlobalColor_of_mem {z : ℤ × ℤ} (hz : z ∈ diamond 4) :
    nestedConeGlobalColor z = (coneHeight z : ZMod 3) := by
  simp [nestedConeGlobalColor, hz]

/-- A successful-fibre representative with the literal frozen boundary. -/
noncomputable def nestedConeColoring : Coloring nestedConeModel where
  val v := nestedConeGlobalColor v.1
  property := by
    constructor
    · intro v w hvw
      exact proper_on_squareLattice_of_fullPlane nestedConeGlobalColor_proper
        v w hvw
    · intro v hv
      change v ∈ internalBoundary (diamond 5) at hv
      have hnot : v.1 ∉ diamond 4 := by
        intro hmem
        rw [mem_internalBoundary] at hv
        rw [mem_diamond] at hmem
        rcases hv with he | hn | hw | hs
        · apply he
          simp only [east, mem_diamond]
          omega
        · apply hn
          simp only [north, mem_diamond]
          omega
        · apply hw
          simp only [west, mem_diamond]
          omega
        · apply hs
          simp only [south, mem_diamond]
          omega
      simp [nestedConeGlobalColor, hnot]
      rfl

/-- A second actual model colouring, on the zero-centre fallback. -/
noncomputable def nestedAlternatingColoring : Coloring nestedConeModel :=
  alternatingSquareLatticeColoring (diamond 5) (by decide : (0 : ZMod 3) ≠ 1)

/-- The stopping rule is nonconstant on the literal finite model. -/
theorem nestedConeStoppingBranch_nonconstant :
    ∃ c d : Coloring nestedConeModel,
      nestedConeStoppingBranch c ≠ nestedConeStoppingBranch d := by
  refine ⟨nestedAlternatingColoring, nestedConeColoring, ?_⟩
  have hz : nestedAlternatingColoring.1 nestedConeOrigin = 0 := by
    simp [nestedAlternatingColoring, alternatingSquareLatticeColoring,
      alternatingColor, nestedConeOrigin, EvenVertex, parity_simps]
  have hc : nestedConeColoring.1 nestedConeOrigin = 1 := by
    rw [show nestedConeColoring.1 nestedConeOrigin =
      nestedConeGlobalColor 0 from rfl]
    rw [nestedConeGlobalColor_of_mem (by norm_num [mem_diamond])]
    norm_num [coneHeight]
    decide
  simp [nestedConeStoppingBranch, hz, hc]

/-- The actual successful event. Only values in `diamond 4` occur, which is
what makes this event stable under the parent observation. -/
def NestedConeEvent (c : Coloring nestedConeModel) : Prop :=
  ∃ h : ℤ × ℤ → ℤ, IsHeight h ∧ h 0 = 4 ∧
    (∀ z (hz : z ∈ diamond 4),
      ((h z : ℤ) : ZMod 3) = c.1 (nestedConeVertex z hz)) ∧
    (∀ z ∈ outerDiamondCircuit, h z = 0) ∧
    (∀ z ∈ diamondCircuit, h z = 2)

/-- The positive cone certifies nonemptiness on the actual finite model. -/
def nestedConeFiberWitness : {c : Coloring nestedConeModel // NestedConeEvent c} :=
  ⟨nestedConeColoring, coneHeight, coneHeight_isHeight, coneHeight_origin,
    (by
      intro z hz
      change (coneHeight z : ZMod 3) = nestedConeGlobalColor z
      exact (nestedConeGlobalColor_of_mem hz).symm),
    (fun z hz => coneHeight_on_outerDiamondCircuit hz),
    (fun z hz => coneHeight_on_diamondCircuit hz)⟩

noncomputable instance nestedConeFiberFintype : Fintype {c // NestedConeEvent c} := by
  classical
  exact Subtype.fintype _

noncomputable instance nestedConeFiberNonempty : Nonempty {c // NestedConeEvent c} :=
  ⟨nestedConeFiberWitness⟩

lemma nestedConeEvent_origin_nonzero {c : Coloring nestedConeModel}
    (hc : NestedConeEvent c) : c.1 nestedConeOrigin ≠ 0 := by
  obtain ⟨h, _hh, h0, hmatch, _houter, _hmiddle⟩ := hc
  have hv := hmatch 0 (by norm_num [mem_diamond])
  rw [h0] at hv
  have heq : nestedConeVertex 0 (by norm_num [mem_diamond]) = nestedConeOrigin := rfl
  rw [heq] at hv
  rw [← hv]
  decide

/-- Equality of successful observations gives equality of all colours in the
actual parent domain. -/
lemma nestedCone_eq_on_parent {c d : Coloring nestedConeModel}
    (hc : NestedConeEvent c)
    (hcd : restrict (nestedConeObservationEmbedding (nestedConeStoppingBranch c)) c.1 =
      restrict (nestedConeObservationEmbedding (nestedConeStoppingBranch c)) d.1)
    {z : ℤ × ℤ} (hz : z ∈ diamond 4) :
    c.1 (nestedConeVertex z hz) = d.1 (nestedConeVertex z hz) := by
  have hn := nestedConeEvent_origin_nonzero hc
  have h := congrFun hcd (nestedConeVertex z hz)
  simpa [nestedConeStoppingBranch, hn, restrict,
    nestedConeObservationEmbedding, hz, Function.comp_def] using h

/-- The successful event is saturated by the parent observation: the same
full-plane height witness works for every resampled extension. -/
theorem nestedConeEvent_saturated :
    SaturatedAdaptiveEvent nestedConeObservationEmbedding
      nestedConeStoppingBranch NestedConeEvent := by
  rintro c ⟨h, hh, h0, hmatch, houter, hmiddle⟩ d hcd
  refine ⟨h, hh, h0, ?_, houter, hmiddle⟩
  intro z hz
  rw [hmatch z hz]
  exact nestedCone_eq_on_parent ⟨h, hh, h0, hmatch, houter, hmiddle⟩ hcd hz

/-- Uniform normalized law on the successful finite event. -/
noncomputable def nestedConeUniformLaw : PMF {c // NestedConeEvent c} :=
  PMF.uniformOfFintype _

/-- Exact preservation of the conditional law by parent-history resampling. -/
theorem nestedConeStoppedResampling_conditional :
    saturatedAdaptiveResamplingLaw nestedConeObservationEmbedding
      nestedConeStoppingBranch NestedConeEvent =
      nestedConeUniformLaw.map (fun c => c.1) := by
  exact saturatedAdaptiveResamplingLaw_eq_map nestedConeObservationEmbedding
    nestedConeStoppingBranch NestedConeEvent nestedConeStoppingBranch_adaptive
    nestedConeEvent_saturated

/-- The observed domain on the successful fibre is exactly the old parent. -/
def nestedConeStoppedDomain (c : Coloring nestedConeModel) : Finset (ℤ × ℤ) :=
  if nestedConeStoppingBranch c then diamond 5 else diamond 4

@[simp] theorem nestedConeStoppedDomain_of_event (c : {c // NestedConeEvent c}) :
    nestedConeStoppedDomain c.1 = diamond 4 := by
  simp [nestedConeStoppedDomain, nestedConeStoppingBranch,
    nestedConeEvent_origin_nonzero c.2]

/-- Chosen full-plane height witness for a successful sample. -/
noncomputable def nestedConeHeight (c : {c // NestedConeEvent c}) : ℤ × ℤ → ℤ :=
  Classical.choose c.2

lemma nestedConeHeight_spec (c : {c // NestedConeEvent c}) :
    IsHeight (nestedConeHeight c) ∧ nestedConeHeight c 0 = 4 ∧
    (∀ z (hz : z ∈ diamond 4),
      ((nestedConeHeight c z : ℤ) : ZMod 3) = c.1.1 (nestedConeVertex z hz)) ∧
    (∀ z ∈ outerDiamondCircuit, nestedConeHeight c z = 0) ∧
    (∀ z ∈ diamondCircuit, nestedConeHeight c z = 2) :=
  Classical.choose_spec c.2

/-- The radius-four outer parent at level zero. -/
noncomputable def nestedConeParent (c : {c // NestedConeEvent c}) :
    EssentialLoopDatum (nestedConeHeight c) 0 where
  certificate := outerDiamondGeometry.recertify (nestedConeHeight c) (by
    intro z hz
    rw [(nestedConeHeight_spec c).2.2.2.1 z hz]
    norm_num)
  height := 0
  exact_level := by
    intro z hz
    exact (nestedConeHeight_spec c).2.2.2.1 z hz

@[simp] theorem nestedConeParent_enclosed (c : {c // NestedConeEvent c}) :
    (nestedConeParent c).certificate.enclosed = diamond 4 := rfl

lemma nestedCone_middle_eligible (c : {c // NestedConeEvent c}) :
    EssentialChildGeometry diamondParentGeometry (nestedConeParent c) := by
  have hc : circuitHeight diamondParentGeometry (nestedConeHeight c) = 2 :=
    (nestedConeHeight_spec c).2.2.2.2 _ (List.head_mem _)
  refine ⟨diamond_mono (by omega), ?_, ?_⟩
  · change |circuitHeight diamondParentGeometry (nestedConeHeight c) - 0| = 2
    rw [hc]
    norm_num
  · intro z hz
    change z ∈ diamondCircuit at hz
    exact ((nestedConeHeight_spec c).2.2.2.2 z hz).trans hc.symm

/-- The actual first certified core child. -/
noncomputable def nestedConeMiddle (c : {c // NestedConeEvent c}) :
    EssentialLoopDatum (nestedConeHeight c) 0 :=
  EssentialLoopDatum.ofGeometry diamondParentGeometry (nestedConeParent c)
    (nestedCone_middle_eligible c)

@[simp] theorem nestedConeMiddle_enclosed (c : {c // NestedConeEvent c}) :
    (nestedConeMiddle c).certificate.enclosed = diamond 2 := rfl

@[simp] theorem nestedConeMiddle_height (c : {c // NestedConeEvent c}) :
    (nestedConeMiddle c).height = 2 := by
  change circuitHeight diamondParentGeometry (nestedConeHeight c) = 2
  exact (nestedConeHeight_spec c).2.2.2.2 _ (List.head_mem _)

lemma nestedCone_centre_eligible (c : {c // NestedConeEvent c}) :
    EssentialChildGeometry diamondCentreGeometry (nestedConeMiddle c) := by
  have hc : circuitHeight diamondCentreGeometry (nestedConeHeight c) = 4 := by
    change nestedConeHeight c 0 = 4
    exact (nestedConeHeight_spec c).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [diamondCentreGeometry, Finset.mem_singleton] at hz
    subst z
    norm_num [mem_diamond]
  · change |circuitHeight diamondCentreGeometry (nestedConeHeight c) -
      (nestedConeMiddle c).height| = 2
    rw [hc, nestedConeMiddle_height]
    norm_num
  · intro z hz
    simp only [diamondCentreGeometry, List.mem_singleton] at hz
    subst z
    change nestedConeHeight c 0 = circuitHeight diamondCentreGeometry (nestedConeHeight c)
    rw [hc]
    exact (nestedConeHeight_spec c).2.1

/-- The actual singleton second core child. -/
noncomputable def nestedConeCentre (c : {c // NestedConeEvent c}) :
    EssentialLoopDatum (nestedConeHeight c) 0 :=
  EssentialLoopDatum.ofGeometry diamondCentreGeometry (nestedConeMiddle c)
    (nestedCone_centre_eligible c)

@[simp] theorem nestedConeCentre_enclosed (c : {c // NestedConeEvent c}) :
    (nestedConeCentre c).certificate.enclosed = {0} := rfl

@[simp] theorem nestedConeCentre_height (c : {c // NestedConeEvent c}) :
    (nestedConeCentre c).height = 4 := by
  change circuitHeight diamondCentreGeometry (nestedConeHeight c) = 4
  change nestedConeHeight c 0 = 4
  exact (nestedConeHeight_spec c).2.1

/-- Both core entries are literal essential transitions, not only nested
finsets. -/
theorem nestedCone_core_isChain (c : {c // NestedConeEvent c}) :
    List.IsChain EssentialLoopStep
      [nestedConeParent c, nestedConeMiddle c, nestedConeCentre c] := by
  apply List.isChain_cons_cons.mpr
  refine ⟨EssentialLoopDatum.ofGeometry_step _ _ _, ?_⟩
  apply List.isChain_cons_cons.mpr
  exact ⟨EssentialLoopDatum.ofGeometry_step _ _ _, by simp⟩

/-- Parent observation followed by the two actual certified core domains. -/
noncomputable def nestedConeEssentialHistory (B : Finset (ℤ × ℤ))
    (c : {c // NestedConeEvent c}) : EssentialHistory B where
  domains := [nestedConeStoppedDomain c.1,
    (nestedConeMiddle c).certificate.enclosed,
    (nestedConeCentre c).certificate.enclosed]
  nested := by
    rw [nestedConeStoppedDomain_of_event, nestedConeMiddle_enclosed,
      nestedConeCentre_enclosed]
    refine ⟨?_, ⟨?_, ⟨by simp, trivial⟩⟩⟩
    · intro E hE
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl
      · exact diamond_mono (by omega)
      · exact (by
          intro z hz
          simp only [Finset.mem_singleton] at hz
          subst z
          norm_num [mem_diamond])
    · intro E hE
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hE
      subst E
      exact (by
        intro z hz
        simp only [Finset.mem_singleton] at hz
        subst z
        norm_num [mem_diamond])

@[simp] theorem nestedConeEssentialHistory_domains (B : Finset (ℤ × ℤ))
    (c : {c // NestedConeEvent c}) :
    (nestedConeEssentialHistory B c).domains = [diamond 4, diamond 2, {0}] := by
  change [nestedConeStoppedDomain c.1,
    (nestedConeMiddle c).certificate.enclosed,
    (nestedConeCentre c).certificate.enclosed] = _
  simp

/-- Observation does not change the old-parent scale. -/
def nestedConeObservationLoss (c : {c // NestedConeEvent c}) : ℕ :=
  dyadicRadiusDecrement (nestedConeParent c).certificate.enclosed
    (nestedConeStoppedDomain c.1) 0

/-- The first core transition is the positive one. -/
def nestedConeCoreLoss (c : {c // NestedConeEvent c}) : ℕ :=
  dyadicRadiusDecrement (nestedConeParent c).certificate.enclosed
    (nestedConeMiddle c).certificate.enclosed 0

/-- The following singleton transition has zero additional loss. -/
def nestedConeContinuationLoss (c : {c // NestedConeEvent c}) : ℕ :=
  dyadicRadiusDecrement (nestedConeMiddle c).certificate.enclosed
    (nestedConeCentre c).certificate.enclosed 0

theorem nestedConeObservationLoss_eq_zero (c : {c // NestedConeEvent c}) :
    nestedConeObservationLoss c = 0 := by
  rw [nestedConeObservationLoss, nestedConeParent_enclosed,
    nestedConeStoppedDomain_of_event]
  exact dyadicRadiusDecrement_of_eq rfl 0

theorem nestedConeCoreLoss_eq_one (c : {c // NestedConeEvent c}) :
    nestedConeCoreLoss c = 1 := by
  rw [nestedConeCoreLoss, nestedConeParent_enclosed, nestedConeMiddle_enclosed,
    dyadicRadiusDecrement, enclosedDyadicExponent_diamond_four,
    enclosedDyadicExponent_diamond_two]

theorem nestedConeContinuationLoss_eq_zero (c : {c // NestedConeEvent c}) :
    nestedConeContinuationLoss c = 0 := by
  rw [nestedConeContinuationLoss, nestedConeMiddle_enclosed,
    nestedConeCentre_enclosed, dyadicRadiusDecrement,
    enclosedDyadicExponent_diamond_two, enclosedDyadicExponent_singleton_zero]

/-- The conditional positive-success event has real probability one. -/
theorem nestedConeUniformLaw_probability_positive_coreLoss :
    Coupling.probability nestedConeUniformLaw
      {c | 0 < nestedConeCoreLoss c} = 1 := by
  have hevent : {c | 0 < nestedConeCoreLoss c} = Set.univ := by
    ext c
    simp [nestedConeCoreLoss_eq_one]
  rw [hevent, Coupling.probability_univ]

/-- The same statement without converting to real-valued probability. -/
theorem nestedConeUniformLaw_toOuterMeasure_positive_coreLoss :
    nestedConeUniformLaw.toOuterMeasure {c | 0 < nestedConeCoreLoss c} = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro c _hc
  change 0 < nestedConeCoreLoss c
  rw [nestedConeCoreLoss_eq_one]
  exact Nat.zero_lt_one

/-- Extend the core statistic to full colourings, assigning zero outside the
successful event. On the event this is the actual parent/middle decrement. -/
noncomputable def nestedConeResampledCoreLoss (c : Coloring nestedConeModel) : ℕ :=
  if hc : NestedConeEvent c then nestedConeCoreLoss ⟨c, hc⟩ else 0

@[simp] theorem nestedConeResampledCoreLoss_of_event {c : Coloring nestedConeModel}
    (hc : NestedConeEvent c) : nestedConeResampledCoreLoss c = 1 := by
  simp only [nestedConeResampledCoreLoss, dif_pos hc]
  exact nestedConeCoreLoss_eq_one ⟨c, hc⟩

/-- Every stopped-resampled colouring lies in the successful event modulo a
null set; this uses the exact map law, not merely preservation of support. -/
theorem nestedConeStoppedResampling_toOuterMeasure_event :
    (saturatedAdaptiveResamplingLaw nestedConeObservationEmbedding
      nestedConeStoppingBranch NestedConeEvent).toOuterMeasure
        {c | NestedConeEvent c} = 1 := by
  rw [nestedConeStoppedResampling_conditional, PMF.toOuterMeasure_map_apply]
  have hpre : (fun c : {c // NestedConeEvent c} => c.1) ⁻¹'
      {c | NestedConeEvent c} = Set.univ := by
    ext c
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact c.2
  rw [hpre, PMF.toOuterMeasure_apply_eq_one_iff]
  exact Set.subset_univ _

/-- The positive core decrement has outer-measure one after the actual
stopped resampling, on full finite colourings rather than on the event subtype. -/
theorem nestedConeStoppedResampling_toOuterMeasure_positive_coreLoss :
    (saturatedAdaptiveResamplingLaw nestedConeObservationEmbedding
      nestedConeStoppingBranch NestedConeEvent).toOuterMeasure
        {c | 0 < nestedConeResampledCoreLoss c} = 1 := by
  rw [nestedConeStoppedResampling_conditional, PMF.toOuterMeasure_map_apply]
  have hpre : (fun c : {c // NestedConeEvent c} => c.1) ⁻¹'
      {c | 0 < nestedConeResampledCoreLoss c} = Set.univ := by
    ext c
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    rw [nestedConeResampledCoreLoss_of_event c.2]
    exact Nat.zero_lt_one
  rw [hpre, PMF.toOuterMeasure_apply_eq_one_iff]
  exact Set.subset_univ _

/-- Real-valued form of the preceding post-resampling statement. -/
theorem nestedConeStoppedResampling_probability_positive_coreLoss :
    Coupling.probability
      (saturatedAdaptiveResamplingLaw nestedConeObservationEmbedding
        nestedConeStoppingBranch NestedConeEvent)
      {c | 0 < nestedConeResampledCoreLoss c} = 1 := by
  rw [Coupling.probability_eq_toOuterMeasure_toReal,
    nestedConeStoppedResampling_toOuterMeasure_positive_coreLoss]
  norm_num

/-- The expected positive decrement is exactly one, under the conditional
law preserved by the stopped resampling. -/
theorem nestedConeUniformLaw_expect_coreLoss :
    Coupling.expect nestedConeUniformLaw
      (fun c => (nestedConeCoreLoss c : ℝ)) = 1 := by
  simp [Coupling.expect, nestedConeCoreLoss_eq_one, nestedConeUniformLaw,
    PMF.uniformOfFintype_apply]

end

end SquareIce.RaySpinka
