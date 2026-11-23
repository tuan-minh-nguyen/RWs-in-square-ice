import SquareIce.Probability.RaySpinkaRepeatedOuterLoss

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-!
# A non-singleton conditional fibre with two later outermost losses

This module promotes the radius-ten deterministic trace to the literal finite
square-lattice proper-three-colouring model on `diamond 12`.  Revealing the
radius-ten cone determines all four successive global-cardinality maxima for
each sample's own full-plane unit-step height.  A third-colour update at the
unrevealed site `(11,0)` supplies a second genuine extension.

The normalized uniform successful fibre has probability one for the pair of
second/fourth decrements `(1,1)`.  The actual stopped extension-fibre
resampling law preserves the conditional law exactly.  This is a fixed finite
positive event, not a scale-uniform estimate or an assertion of independence.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka
open FiniteColoringModel SquareIce LoopGeometry
noncomputable section

local instance repeatedFiberPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Two lattice sites of buffer outside the radius-ten parent. -/
abbrev RepeatedLossDomain := diamond 12

noncomputable def repeatedLossModel : FiniteColoringModel RepeatedLossDomain :=
  squareLatticeModel (diamond 12) 0 1

local instance repeatedLossModelNonempty : Nonempty (Coloring repeatedLossModel) :=
  squareLatticeColoringNonempty (diamond 12) (by decide : (0 : ZMod 3) ≠ 1)

/-- The centre selects the fallback; successful cone height ten is nonzero mod three. -/
def repeatedLossOrigin : RepeatedLossDomain :=
  ⟨(0, 0), by norm_num [mem_diamond]⟩

/-- The unrevealed site at which a second extension differs. -/
def repeatedLossFreeSite : ℤ × ℤ := (11, 0)

def repeatedLossFreeVertex : RepeatedLossDomain :=
  ⟨repeatedLossFreeSite, by norm_num [repeatedLossFreeSite, mem_diamond]⟩

lemma repeatedLoss_subset_twelve {z : ℤ × ℤ} (hz : z ∈ diamond 10) :
    z ∈ diamond 12 := diamond_mono (by omega) hz

def repeatedLossVertex (z : ℤ × ℤ) (hz : z ∈ diamond 10) : RepeatedLossDomain :=
  ⟨z, repeatedLoss_subset_twelve hz⟩

@[simp] lemma repeatedLossVertex_val (z : ℤ × ℤ) (hz : z ∈ diamond 10) :
    (repeatedLossVertex z hz : ℤ × ℤ) = z := rfl

lemma repeatedLossOrigin_mem :
    (repeatedLossOrigin : ℤ × ℤ) ∈ diamond 10 := by
  norm_num [repeatedLossOrigin, mem_diamond]

lemma repeatedLossFreeSite_not_mem :
    repeatedLossFreeSite ∉ diamond 10 := by
  norm_num [repeatedLossFreeSite, mem_diamond]

/-- `true` reveals the whole volume as fallback; `false` reveals exactly the
radius-ten parent. -/
def repeatedLossStoppingBranch (c : Coloring repeatedLossModel) : Bool :=
  decide (c.1 repeatedLossOrigin = 0)

def repeatedLossObservationEmbedding (b : Bool)
    (v : RepeatedLossDomain) : RepeatedLossDomain :=
  if b then v else if v.1 ∈ diamond 10 then v else repeatedLossOrigin

lemma repeatedLossObservationEmbedding_of_mem {v : RepeatedLossDomain}
    (hv : v.1 ∈ diamond 10) :
    repeatedLossObservationEmbedding false v = v := by
  simp [repeatedLossObservationEmbedding, hv]

lemma repeatedLossObservationEmbedding_origin (b : Bool) :
    repeatedLossObservationEmbedding b repeatedLossOrigin = repeatedLossOrigin := by
  cases b <;> simp [repeatedLossObservationEmbedding, repeatedLossOrigin_mem]

/-- The centre/fallback rule is determined by its own revealed pattern. -/
theorem repeatedLossStoppingBranch_adaptive :
    AdaptiveObservationRule repeatedLossObservationEmbedding
      repeatedLossStoppingBranch := by
  intro c d hcd
  by_cases hc : c.1 repeatedLossOrigin = 0
  · have hfull : c.1 = d.1 := by
      funext v
      have hv := congrFun hcd v
      simpa [repeatedLossStoppingBranch, hc, restrict,
        repeatedLossObservationEmbedding, Function.comp_def] using hv
    have h : c = d := Subtype.ext hfull
    rw [h]
  · have hv := congrFun hcd repeatedLossOrigin
    have horigin : c.1 repeatedLossOrigin = d.1 repeatedLossOrigin := by
      simpa [repeatedLossStoppingBranch, hc, restrict,
        repeatedLossObservationEmbedding, repeatedLossOrigin_mem,
        Function.comp_def] using hv
    have hd : d.1 repeatedLossOrigin ≠ 0 := by
      rw [← horigin]
      exact hc
    simp [repeatedLossStoppingBranch, hc, hd]

/-- Exact unconditional preservation by this nonconstant adaptive rule. -/
theorem repeatedLossStoppedResampling_unconditional :
    adaptiveExplorationResamplingLaw repeatedLossModel
        repeatedLossObservationEmbedding repeatedLossStoppingBranch =
      PMF.uniformOfFintype (Coloring repeatedLossModel) := by
  exact adaptiveExplorationResamplingLaw_eq_uniform repeatedLossModel
    repeatedLossObservationEmbedding repeatedLossStoppingBranch
    repeatedLossStoppingBranch_adaptive

/-- Every radius-ten circuit vertex has even checkerboard parity. -/
lemma evenVertex_of_mem_repeatedCircuit_ten {z : ℤ × ℤ}
    (hz : z ∈ repeatedCircuit 10) : EvenVertex z := by
  rw [mem_repeatedCircuit_iff] at hz
  rcases z with ⟨x, y⟩
  change x.natAbs + y.natAbs = 10 at hz
  have hsum : Even (x.natAbs + y.natAbs) := by rw [hz]; decide
  simpa only [EvenVertex, Nat.even_add, Int.natAbs_even, Int.even_add] using hsum

lemma alternatingColor_zero_of_mem_repeatedCircuit_ten {z : ℤ × ℤ}
    (hz : z ∈ repeatedCircuit 10) : alternatingColor 0 1 z = 0 := by
  simp [alternatingColor, evenVertex_of_mem_repeatedCircuit_ten hz]

lemma alternatingColor_one_of_adjacent_repeatedCircuit_ten {z w : ℤ × ℤ}
    (hz : z ∈ repeatedCircuit 10) (hzw : ColoringAdjacent z w) :
    alternatingColor 0 1 w = 1 := by
  have hp := (evenVertex_iff_not_of_adjacent hzw).mp
    (evenVertex_of_mem_repeatedCircuit_ten hz)
  simp [alternatingColor, hp]

/-- The positive radius-ten cone inside the observed domain, extended by the
actual frozen alternating colouring outside it. -/
noncomputable def repeatedLossGlobalColor : ℤ × ℤ → ZMod 3 := fun z =>
  if z ∈ diamond 10 then (repeatedConeHeight 10 z : ZMod 3) else alternatingColor 0 1 z

lemma repeatedLossGlobalColor_proper : IsProperColoring repeatedLossGlobalColor := by
  rw [isProperColoring_iff_adjacent]
  intro z w hzw
  by_cases hz : z ∈ diamond 10
  · by_cases hw : w ∈ diamond 10
    · simpa only [repeatedLossGlobalColor, if_pos hz, if_pos hw] using
        (isProperColoring_iff_adjacent _).mp
          (height_isProperColoring _ (repeatedConeHeight_isHeight 10)) z w hzw
    · have hc : z ∈ repeatedCircuit 10 :=
        mem_repeatedCircuit_of_inside_outside hz hw hzw
      have hz0 : repeatedConeHeight 10 z = 0 :=
        repeatedConeHeight_on_own_circuit hc
      simp only [repeatedLossGlobalColor, if_pos hz, if_neg hw]
      rw [hz0, alternatingColor_one_of_adjacent_repeatedCircuit_ten hc hzw]
      decide
  · by_cases hw : w ∈ diamond 10
    · have hc : w ∈ repeatedCircuit 10 :=
        mem_repeatedCircuit_of_inside_outside hw hz (coloringAdjacent_symm hzw)
      have hw0 : repeatedConeHeight 10 w = 0 :=
        repeatedConeHeight_on_own_circuit hc
      simp only [repeatedLossGlobalColor, if_neg hz, if_pos hw]
      rw [hw0, alternatingColor_one_of_adjacent_repeatedCircuit_ten hc
        (coloringAdjacent_symm hzw)]
      decide
    · simpa only [repeatedLossGlobalColor, if_neg hz, if_neg hw] using
        alternatingColor_ne_of_adjacent (by decide : (0 : ZMod 3) ≠ 1) hzw

lemma repeatedLossGlobalColor_of_mem {z : ℤ × ℤ} (hz : z ∈ diamond 10) :
    repeatedLossGlobalColor z = (repeatedConeHeight 10 z : ZMod 3) := by
  simp [repeatedLossGlobalColor, hz]

/-- A successful-fibre representative with the literal frozen boundary. -/
noncomputable def repeatedLossBaseColoring : Coloring repeatedLossModel where
  val v := repeatedLossGlobalColor v.1
  property := by
    constructor
    · intro v w hvw
      exact proper_on_squareLattice_of_fullPlane repeatedLossGlobalColor_proper
        v w hvw
    · intro v hv
      change v ∈ internalBoundary (diamond 12) at hv
      have hnot : v.1 ∉ diamond 10 := by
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
      simp [repeatedLossGlobalColor, hnot]
      rfl

/-- The third-colour update at an unrevealed, non-boundary site. -/
noncomputable def repeatedLossVariantColor : ℤ × ℤ → ZMod 3 :=
  Function.update repeatedLossGlobalColor repeatedLossFreeSite 2

lemma repeatedLossGlobalColor_freeSite :
    repeatedLossGlobalColor repeatedLossFreeSite = 1 := by
  norm_num [repeatedLossGlobalColor, repeatedLossFreeSite, mem_diamond,
    alternatingColor, EvenVertex, parity_simps]

lemma repeatedLossGlobalColor_eq_zero_of_adjacent_freeSite {w : ℤ × ℤ}
    (hw : ColoringAdjacent repeatedLossFreeSite w) :
    repeatedLossGlobalColor w = 0 := by
  by_cases hmem : w ∈ diamond 10
  · have hc : w ∈ repeatedCircuit 10 := mem_repeatedCircuit_of_inside_outside hmem
      repeatedLossFreeSite_not_mem (coloringAdjacent_symm hw)
    rw [repeatedLossGlobalColor_of_mem hmem,
      repeatedConeHeight_on_own_circuit hc]
    decide
  · have hp : EvenVertex w := by
      have hsite : ¬ EvenVertex repeatedLossFreeSite := by
        norm_num [repeatedLossFreeSite, EvenVertex, parity_simps]
      by_contra hnw
      exact hsite ((evenVertex_iff_not_of_adjacent hw).mpr hnw)
    simp [repeatedLossGlobalColor, hmem, alternatingColor, hp]

lemma repeatedLossVariantColor_proper : IsProperColoring repeatedLossVariantColor := by
  rw [isProperColoring_iff_adjacent]
  intro z w hzw
  by_cases hz : z = repeatedLossFreeSite
  · subst z
    by_cases hw : w = repeatedLossFreeSite
    · subst w
      have hr := latticeRadius_adjacent hzw
      norm_num [repeatedLossFreeSite, latticeRadius] at hr
    · rw [repeatedLossVariantColor, Function.update_self]
      rw [Function.update_of_ne hw]
      rw [repeatedLossGlobalColor_eq_zero_of_adjacent_freeSite hzw]
      decide
  · by_cases hw : w = repeatedLossFreeSite
    · subst w
      rw [repeatedLossVariantColor, Function.update_self]
      rw [Function.update_of_ne hz]
      rw [repeatedLossGlobalColor_eq_zero_of_adjacent_freeSite
        (coloringAdjacent_symm hzw)]
      decide
    · simpa only [repeatedLossVariantColor, Function.update_of_ne hz,
        Function.update_of_ne hw] using
        (isProperColoring_iff_adjacent _).mp repeatedLossGlobalColor_proper z w hzw

lemma repeatedLossFreeVertex_not_boundary :
    repeatedLossFreeVertex ∉ internalBoundary (diamond 12) := by
  norm_num [repeatedLossFreeVertex, repeatedLossFreeSite, mem_internalBoundary,
    east, north, west, south, mem_diamond]

/-- A second actual finite colouring with the same radius-ten observation. -/
noncomputable def repeatedLossVariantColoring : Coloring repeatedLossModel where
  val v := repeatedLossVariantColor v.1
  property := by
    constructor
    · intro v w hvw
      exact proper_on_squareLattice_of_fullPlane repeatedLossVariantColor_proper
        v w hvw
    · intro v hv
      have hne : v.1 ≠ repeatedLossFreeSite := by
        intro heq
        have hb : repeatedLossFreeVertex ∈ internalBoundary (diamond 12) := by
          have hv' : v = repeatedLossFreeVertex := by
            apply Subtype.ext
            exact heq
          rw [← hv']
          exact hv
        exact repeatedLossFreeVertex_not_boundary hb
      change repeatedLossVariantColor v.1 = alternatingColor 0 1 v.1
      rw [repeatedLossVariantColor, Function.update_of_ne hne]
      exact repeatedLossBaseColoring.2.2 v hv

lemma repeatedLossVariant_eq_base_of_mem {z : ℤ × ℤ} (hz : z ∈ diamond 10) :
    repeatedLossVariantColor z = repeatedLossGlobalColor z := by
  apply Function.update_of_ne
  intro heq
  subst z
  exact repeatedLossFreeSite_not_mem hz

lemma repeatedLossVariant_ne_base :
    repeatedLossVariantColoring ≠ repeatedLossBaseColoring := by
  intro h
  have hv := congrArg (fun c : Coloring repeatedLossModel =>
    c.1 repeatedLossFreeVertex) h
  change repeatedLossVariantColor repeatedLossFreeSite =
    repeatedLossGlobalColor repeatedLossFreeSite at hv
  rw [repeatedLossVariantColor, Function.update_self,
    repeatedLossGlobalColor_freeSite] at hv
  exact (by decide : (2 : ZMod 3) ≠ 1) hv

/-- The successful saturated event.  Its height is a genuine global unit-step
height agreeing exactly with the radius-ten cone on the revealed domain. -/
def RepeatedLossEvent (c : Coloring repeatedLossModel) : Prop :=
  ∃ h : ℤ × ℤ → ℤ, IsHeight h ∧
    ∀ z (hz : z ∈ diamond 10), h z = repeatedConeHeight 10 z ∧
      ((h z : ℤ) : ZMod 3) = c.1 (repeatedLossVertex z hz)

/-- The spliced representative belongs to the successful event. -/
def repeatedLossFiberWitness : {c : Coloring repeatedLossModel //
    RepeatedLossEvent c} :=
  ⟨repeatedLossBaseColoring, repeatedConeHeight 10, repeatedConeHeight_isHeight 10, by
    intro z hz
    refine ⟨rfl, ?_⟩
    exact (repeatedLossGlobalColor_of_mem hz).symm⟩

noncomputable instance repeatedLossFiberFintype :
    Fintype {c : Coloring repeatedLossModel // RepeatedLossEvent c} := by
  classical
  exact Subtype.fintype _

noncomputable instance repeatedLossFiberNonempty :
    Nonempty {c : Coloring repeatedLossModel // RepeatedLossEvent c} :=
  ⟨repeatedLossFiberWitness⟩

lemma repeatedLossEvent_origin_ne_zero {c : Coloring repeatedLossModel}
    (hc : RepeatedLossEvent c) : c.1 repeatedLossOrigin ≠ 0 := by
  obtain ⟨h, _hh, hspec⟩ := hc
  have hp := (hspec 0 repeatedLossOrigin_mem).2
  rw [(hspec 0 repeatedLossOrigin_mem).1] at hp
  have hv : repeatedLossVertex 0 repeatedLossOrigin_mem = repeatedLossOrigin := rfl
  rw [hv] at hp
  rw [← hp]
  norm_num [repeatedConeHeight]
  decide

lemma repeatedLoss_eq_on_parent {c d : Coloring repeatedLossModel}
    (hc : RepeatedLossEvent c)
    (hcd : restrict (repeatedLossObservationEmbedding
      (repeatedLossStoppingBranch c)) c.1 =
      restrict (repeatedLossObservationEmbedding
        (repeatedLossStoppingBranch c)) d.1)
    {z : ℤ × ℤ} (hz : z ∈ diamond 10) :
    c.1 (repeatedLossVertex z hz) = d.1 (repeatedLossVertex z hz) := by
  have hn := repeatedLossEvent_origin_ne_zero hc
  have h := congrFun hcd (repeatedLossVertex z hz)
  simpa [repeatedLossStoppingBranch, hn, restrict,
    repeatedLossObservationEmbedding, hz, Function.comp_def] using h

/-- The successful event is saturated under its actual stopped observation. -/
theorem repeatedLossEvent_saturated :
    SaturatedAdaptiveEvent repeatedLossObservationEmbedding
      repeatedLossStoppingBranch RepeatedLossEvent := by
  rintro c ⟨h, hh, hspec⟩ d hcd
  refine ⟨h, hh, ?_⟩
  intro z hz
  refine ⟨(hspec z hz).1, ?_⟩
  rw [(hspec z hz).2]
  exact repeatedLoss_eq_on_parent ⟨h, hh, hspec⟩ hcd hz

/-- The variant is a second member of the same successful event. -/
theorem repeatedLossVariant_event : RepeatedLossEvent repeatedLossVariantColoring := by
  apply repeatedLossEvent_saturated repeatedLossBaseColoring
    repeatedLossFiberWitness.2 repeatedLossVariantColoring
  have hn : repeatedLossStoppingBranch repeatedLossBaseColoring = false := by
    simp only [repeatedLossStoppingBranch, decide_eq_false_iff_not]
    exact repeatedLossEvent_origin_ne_zero repeatedLossFiberWitness.2
  rw [hn]
  funext v
  by_cases hv : v.1 ∈ diamond 10
  · simp only [restrict, repeatedLossObservationEmbedding, if_pos hv,
      Function.comp_def]
    exact (repeatedLossVariant_eq_base_of_mem hv).symm
  · simp only [restrict, repeatedLossObservationEmbedding, if_neg hv,
      Function.comp_def]
    exact (repeatedLossVariant_eq_base_of_mem repeatedLossOrigin_mem).symm

/-- The two successful representatives have literally the same stopped
observation but are different finite colourings. -/
theorem repeatedLoss_two_extensions :
    repeatedLossVariantColoring ≠ repeatedLossBaseColoring ∧
      restrict (repeatedLossObservationEmbedding false) repeatedLossVariantColoring.1 =
      restrict (repeatedLossObservationEmbedding false) repeatedLossBaseColoring.1 := by
  refine ⟨repeatedLossVariant_ne_base, ?_⟩
  funext v
  by_cases hv : v.1 ∈ diamond 10
  · simp only [repeatedLossObservationEmbedding, if_pos hv, restrict,
      Function.comp_def]
    exact repeatedLossVariant_eq_base_of_mem hv
  · simp only [repeatedLossObservationEmbedding, if_neg hv, restrict,
      Function.comp_def]
    exact repeatedLossVariant_eq_base_of_mem repeatedLossOrigin_mem

/-- Normalized uniform law on the successful finite fibre. -/
noncomputable def repeatedLossUniformLaw : PMF {c : Coloring repeatedLossModel //
    RepeatedLossEvent c} := PMF.uniformOfFintype _

/-- Exact preservation of the conditional law by stopped extension-fibre
resampling. -/
theorem repeatedLossStoppedResampling_conditional :
    saturatedAdaptiveResamplingLaw repeatedLossObservationEmbedding
      repeatedLossStoppingBranch RepeatedLossEvent =
      repeatedLossUniformLaw.map (fun c => c.1) := by
  exact saturatedAdaptiveResamplingLaw_eq_map repeatedLossObservationEmbedding
    repeatedLossStoppingBranch RepeatedLossEvent repeatedLossStoppingBranch_adaptive
    repeatedLossEvent_saturated

/-- The successful event has strictly positive mass in the actual normalized
finite-volume square-lattice uniform law. -/
theorem repeatedLoss_event_mass_pos :
    0 < (squareLatticeUniformLaw (diamond 12) (by decide : (0 : ZMod 3) ≠ 1)).toOuterMeasure
      {c | RepeatedLossEvent c} := by
  let μ := squareLatticeUniformLaw (diamond 12) (by decide : (0 : ZMod 3) ≠ 1)
  have hpoint : 0 < μ repeatedLossBaseColoring := by
    change 0 < (PMF.uniformOfFintype (Coloring repeatedLossModel))
      repeatedLossBaseColoring
    rw [PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hsingle : μ repeatedLossBaseColoring = μ.toOuterMeasure
      {repeatedLossBaseColoring} :=
    (PMF.toOuterMeasure_apply_singleton _ _).symm
  have hle : μ.toOuterMeasure {repeatedLossBaseColoring} ≤
      μ.toOuterMeasure {c | RepeatedLossEvent c} :=
    μ.toOuterMeasure.mono (Set.singleton_subset_iff.mpr repeatedLossFiberWitness.2)
  rw [← hsingle] at hle
  exact hpoint.trans_le hle

/-- The fallback alternating colouring is not successful. -/
theorem repeatedLoss_alternating_not_event :
    ¬ RepeatedLossEvent
      (alternatingSquareLatticeColoring (diamond 12) (by decide : (0 : ZMod 3) ≠ 1)) := by
  intro hc
  have hn := repeatedLossEvent_origin_ne_zero hc
  apply hn
  norm_num [repeatedLossOrigin, alternatingSquareLatticeColoring,
    alternatingColor, EvenVertex, parity_simps]

/-- A full-plane unit-step height is determined locally by its anchor and its
colours on `diamond 10`. -/
lemma eq_repeatedConeHeight_on_diamond_ten {h : ℤ × ℤ → ℤ} (hh : IsHeight h)
    (hzero : h 0 = 10)
    (hcolor : ∀ z, z ∈ diamond 10 →
      ((h z : ℤ) : ZMod 3) = ((repeatedConeHeight 10 z : ℤ) : ZMod 3))
    {z : ℤ × ℤ} (hz : z ∈ diamond 10) : h z = repeatedConeHeight 10 z := by
  induction hr : latticeRadius z using Nat.strong_induction_on generalizing z with
  | h r ih =>
      by_cases hz0 : z = 0
      · subst z
        rw [hzero]
        norm_num [repeatedConeHeight]
      obtain ⟨w, hzw, hrw⟩ := exists_adjacent_toOrigin_of_ne_zero hz0
      have hzr : latticeRadius z ≤ 10 := mem_diamond_iff_latticeRadius.mp hz
      have hw : w ∈ diamond 10 := mem_diamond_iff_latticeRadius.mpr (by omega)
      have hwEq : h w = repeatedConeHeight 10 w := ih (latticeRadius w) (by omega) hw rfl
      have hstep_h := (isHeight_iff_adjacent h).mp hh z w hzw
      have hstep_s := (isHeight_iff_adjacent (repeatedConeHeight 10)).mp
        (repeatedConeHeight_isHeight 10) z w hzw
      have hstep : h z - h w = repeatedConeHeight 10 z - repeatedConeHeight 10 w :=
        eq_of_abs_one_of_cast_eq hstep_h hstep_s (by
          simp only [Int.cast_sub, hcolor z hz, hcolor w hw])
      rw [hwEq] at hstep
      omega

/-- The alternative's own global height, lifted from its third-colour update. -/
noncomputable def repeatedLossVariantHeight : ℤ × ℤ → ℤ :=
  lift repeatedLossVariantColor 10

lemma repeatedLossVariantHeight_anchor :
    ((10 : ℤ) : ZMod 3) = repeatedLossVariantColor 0 := by
  rw [repeatedLossVariant_eq_base_of_mem (by norm_num [mem_diamond]),
    repeatedLossGlobalColor_of_mem (by norm_num [mem_diamond])]
  norm_num [repeatedConeHeight]

lemma repeatedLossVariantHeight_isHeight : IsHeight repeatedLossVariantHeight :=
  lift_isHeight _ repeatedLossVariantColor_proper _

lemma repeatedLossVariantHeight_origin : repeatedLossVariantHeight 0 = 10 :=
  lift_origin _ _

lemma repeatedLossVariantHeight_color (z : ℤ × ℤ) :
    ((repeatedLossVariantHeight z : ℤ) : ZMod 3) = repeatedLossVariantColor z :=
  lift_color _ repeatedLossVariantColor_proper _ repeatedLossVariantHeight_anchor z

lemma repeatedLossVariantHeight_agrees :
    RepeatedConeAgreement repeatedLossVariantHeight := by
  intro z hz
  apply eq_repeatedConeHeight_on_diamond_ten repeatedLossVariantHeight_isHeight
    repeatedLossVariantHeight_origin _ hz
  intro w hw
  rw [repeatedLossVariantHeight_color, repeatedLossVariant_eq_base_of_mem hw,
    repeatedLossGlobalColor_of_mem hw]

/-- The alternative has its own global unit-step height and its own genuine
four-stage recursion, not merely a trace borrowed from the base colouring. -/
theorem repeatedLossVariant_genuineEssentialTrace_four :
    ∃ a b c d : EssentialLoopDatum repeatedLossVariantHeight 0,
      genuineEssentialTrace 4 (repeatedConeParentOf repeatedLossVariantHeight
        repeatedLossVariantHeight_agrees) = [a, b, c, d] ∧
      a.certificate.enclosed = diamond 8 ∧ b.certificate.enclosed = diamond 6 ∧
      c.certificate.enclosed = diamond 4 ∧ d.certificate.enclosed = diamond 2 ∧
      a.height = 2 ∧ b.height = 4 ∧ c.height = 6 ∧ d.height = 8 :=
  repeated_genuineEssentialTrace_four repeatedLossVariantHeight
    repeatedLossVariantHeight_agrees

/-- Chosen full-plane height witness of a successful sample. -/
noncomputable def repeatedLossHeight (c : {c : Coloring repeatedLossModel //
    RepeatedLossEvent c}) : ℤ × ℤ → ℤ := Classical.choose c.2

lemma repeatedLossHeight_isHeight (c : {c : Coloring repeatedLossModel //
    RepeatedLossEvent c}) : IsHeight (repeatedLossHeight c) :=
  (Classical.choose_spec c.2).1

lemma repeatedLossHeight_spec (c : {c : Coloring repeatedLossModel //
    RepeatedLossEvent c}) (z : ℤ × ℤ) (hz : z ∈ diamond 10) :
    repeatedLossHeight c z = repeatedConeHeight 10 z ∧
      ((repeatedLossHeight c z : ℤ) : ZMod 3) =
        c.1.1 (repeatedLossVertex z hz) :=
  (Classical.choose_spec c.2).2 z hz

lemma repeatedLossHeight_agrees (c : {c : Coloring repeatedLossModel //
    RepeatedLossEvent c}) : RepeatedConeAgreement (repeatedLossHeight c) := by
  intro z hz
  exact (repeatedLossHeight_spec c z hz).1

/-- The literal genuine recursion on each successful sample's own height. -/
theorem repeatedLoss_genuineEssentialTrace
    (c : {c : Coloring repeatedLossModel // RepeatedLossEvent c}) :
    genuineEssentialTrace 4 (repeatedConeParentOf (repeatedLossHeight c)
      (repeatedLossHeight_agrees c)) =
      [repeatedFirstOf (repeatedLossHeight c) (repeatedLossHeight_agrees c),
        repeatedSecondOf (repeatedLossHeight c) (repeatedLossHeight_agrees c),
        repeatedThirdOf (repeatedLossHeight c) (repeatedLossHeight_agrees c),
        repeatedFourthOf (repeatedLossHeight c) (repeatedLossHeight_agrees c)] :=
  repeated_genuineEssentialTrace (repeatedLossHeight c) (repeatedLossHeight_agrees c)

/-- The two positive loss statistics, evaluated on each sample's own height. -/
def repeatedFiberSecondLoss (c : {c : Coloring repeatedLossModel //
    RepeatedLossEvent c}) : ℕ :=
  repeatedSecondScaleLoss (repeatedLossHeight c) (repeatedLossHeight_agrees c)

def repeatedFiberFourthLoss (c : {c : Coloring repeatedLossModel //
    RepeatedLossEvent c}) : ℕ :=
  repeatedFourthScaleLoss (repeatedLossHeight c) (repeatedLossHeight_agrees c)

/-- All four losses and their exact sum on the successful fibre. -/
def repeatedFiberTotalLoss (c : {c : Coloring repeatedLossModel //
    RepeatedLossEvent c}) : ℕ :=
  repeatedFirstScaleLoss (repeatedLossHeight c) (repeatedLossHeight_agrees c) +
    repeatedFiberSecondLoss c +
    repeatedThirdScaleLoss (repeatedLossHeight c) (repeatedLossHeight_agrees c) +
    repeatedFiberFourthLoss c

theorem repeatedFiberSecondLoss_eq_one (c : {c : Coloring repeatedLossModel //
    RepeatedLossEvent c}) : repeatedFiberSecondLoss c = 1 :=
  repeatedSecondScaleLoss_eq_one _ _

theorem repeatedFiberFourthLoss_eq_one (c : {c : Coloring repeatedLossModel //
    RepeatedLossEvent c}) : repeatedFiberFourthLoss c = 1 :=
  repeatedFourthScaleLoss_eq_one _ _

theorem repeatedFiberTotalLoss_eq_two (c : {c : Coloring repeatedLossModel //
    RepeatedLossEvent c}) : repeatedFiberTotalLoss c = 2 :=
  repeatedScaleLosses_sum_eq_two _ _

/-- Conditional probability one for two separate later positive losses. -/
theorem repeatedLossUniformLaw_probability_lossPair :
    Coupling.probability repeatedLossUniformLaw
      {c | repeatedFiberSecondLoss c = 1 ∧ repeatedFiberFourthLoss c = 1} = 1 := by
  have hevent : {c | repeatedFiberSecondLoss c = 1 ∧
      repeatedFiberFourthLoss c = 1} = Set.univ := by
    ext c
    simp [repeatedFiberSecondLoss_eq_one, repeatedFiberFourthLoss_eq_one]
  rw [hevent, Coupling.probability_univ]

/-- The expected total decrement under the normalized successful-fibre law is
exactly two. -/
theorem repeatedLossUniformLaw_expect_totalLoss :
    Coupling.expect repeatedLossUniformLaw
      (fun c => (repeatedFiberTotalLoss c : ℝ)) = 2 := by
  rw [repeatedLossUniformLaw, expect_uniformOfFintype]
  simp only [repeatedFiberTotalLoss_eq_two, Nat.cast_ofNat, Fintype.expect_const]

/-- Extension of the pair to all finite colourings, with zero outside the
successful event. -/
noncomputable def repeatedResampledLossPair
    (c : Coloring repeatedLossModel) : ℕ × ℕ :=
  if hc : RepeatedLossEvent c then
    (repeatedFiberSecondLoss ⟨c, hc⟩, repeatedFiberFourthLoss ⟨c, hc⟩)
  else (0, 0)

@[simp] theorem repeatedResampledLossPair_of_event
    {c : Coloring repeatedLossModel} (hc : RepeatedLossEvent c) :
    repeatedResampledLossPair c = (1, 1) := by
  simp only [repeatedResampledLossPair, dif_pos hc]
  rw [repeatedFiberSecondLoss_eq_one, repeatedFiberFourthLoss_eq_one]

/-- The pair of losses is `(1,1)` with outer-measure one after the actual
stopped extension-fibre resampling, on the original finite colourings. -/
theorem repeatedLossStoppedResampling_toOuterMeasure_lossPair :
    (saturatedAdaptiveResamplingLaw repeatedLossObservationEmbedding
      repeatedLossStoppingBranch RepeatedLossEvent).toOuterMeasure
        {c | repeatedResampledLossPair c = (1, 1)} = 1 := by
  rw [repeatedLossStoppedResampling_conditional, PMF.toOuterMeasure_map_apply]
  have hpre : (fun c : {c : Coloring repeatedLossModel // RepeatedLossEvent c} =>
      c.1) ⁻¹' {c | repeatedResampledLossPair c = (1, 1)} = Set.univ := by
    ext c
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact repeatedResampledLossPair_of_event c.2
  rw [hpre, PMF.toOuterMeasure_apply_eq_one_iff]
  exact Set.subset_univ _

/-- The alternative has strictly positive mass in the base colouring's actual
uniform stopped extension fibre. -/
theorem repeatedLossVariant_fiber_mass_pos :
    0 < fiberResamplingLaw repeatedLossModel
      (repeatedLossObservationEmbedding false)
      (observedPattern repeatedLossModel (repeatedLossObservationEmbedding false)
        repeatedLossBaseColoring) repeatedLossVariantColoring := by
  have hobs : observedPattern repeatedLossModel (repeatedLossObservationEmbedding false)
      repeatedLossVariantColoring = observedPattern repeatedLossModel
        (repeatedLossObservationEmbedding false) repeatedLossBaseColoring := by
    apply Subtype.ext
    exact repeatedLoss_two_extensions.2
  rw [fiberResamplingLaw_apply_observed_of, if_pos hobs]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- The stopping rule takes both values on the actual finite model. -/
theorem repeatedLossStoppingBranch_nonconstant :
    ∃ c d : Coloring repeatedLossModel,
      repeatedLossStoppingBranch c ≠ repeatedLossStoppingBranch d := by
  let alt : Coloring repeatedLossModel :=
    alternatingSquareLatticeColoring (diamond 12) (by decide : (0 : ZMod 3) ≠ 1)
  refine ⟨alt, repeatedLossBaseColoring, ?_⟩
  have ha : repeatedLossStoppingBranch alt = true := by
    simp [repeatedLossStoppingBranch, alt, repeatedLossOrigin,
      alternatingSquareLatticeColoring, alternatingColor, EvenVertex, parity_simps]
  have hb : repeatedLossStoppingBranch repeatedLossBaseColoring = false := by
    simp only [repeatedLossStoppingBranch, decide_eq_false_iff_not]
    exact repeatedLossEvent_origin_ne_zero repeatedLossFiberWitness.2
  rw [ha, hb]
  decide

/-- The stopped observation on the successful fibre is exactly `diamond 10`;
the four selected children are strictly inside it, so the displayed prefix is
not an already exhausted singleton history. -/
def repeatedLossStoppedDomain (c : Coloring repeatedLossModel) : Finset (ℤ × ℤ) :=
  if repeatedLossStoppingBranch c then diamond 12 else diamond 10

@[simp] theorem repeatedLossStoppedDomain_of_event
    (c : {c : Coloring repeatedLossModel // RepeatedLossEvent c}) :
    repeatedLossStoppedDomain c.1 = diamond 10 := by
  simp [repeatedLossStoppedDomain, repeatedLossStoppingBranch,
    repeatedLossEvent_origin_ne_zero c.2]

end
end SquareIce.RaySpinka
