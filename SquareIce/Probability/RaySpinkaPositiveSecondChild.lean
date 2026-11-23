import SquareIce.Probability.GenuineStoppingExploration
import SquareIce.Probability.RaySpinkaSecondChildScale

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-!
# A positive adaptive fibre retaining the genuine second-child scale loss

The deterministic radius-six trace is promoted to a non-singleton stopped
finite-colouring fibre.  On the successful branch all colours in `diamond 6`
are revealed; the fallback is selected by the colour at `(2, 0)`.  A cone /
alternating splice and a third-colour update at `(7, 0)` give two distinct
extensions with the same revealed pattern.

Every successful colouring carries a full-plane unit-step height agreeing with
`sixConeHeight` on `diamond 6`.  Below we prove that this local agreement is
sufficient to transfer the actual domain-complete outermost selector.  No
uniform-scale recursion is asserted.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka
open FiniteColoringModel SquareIce LoopGeometry
noncomputable section

local instance positiveSecondPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Two lattice sites of buffer outside the radius-six parent. -/
abbrev PositiveSecondDomain := diamond 8

/-- The literal finite square-lattice model. -/
noncomputable def positiveSecondModel : FiniteColoringModel PositiveSecondDomain :=
  squareLatticeModel (diamond 8) 0 1

local instance positiveSecondModelNonempty : Nonempty (Coloring positiveSecondModel) :=
  squareLatticeColoringNonempty (diamond 8) (by decide : (0 : ZMod 3) ≠ 1)

/-- The probe which selects the fallback; the successful cone has colour one here. -/
def positiveSecondProbe : PositiveSecondDomain :=
  ⟨(2, 0), by norm_num [mem_diamond]⟩

/-- The unrevealed site at which a second extension differs. -/
def positiveSecondFreeSite : ℤ × ℤ := (7, 0)

/-- The free site viewed in the finite volume. -/
def positiveSecondFreeVertex : PositiveSecondDomain :=
  ⟨positiveSecondFreeSite, by norm_num [positiveSecondFreeSite, mem_diamond]⟩

lemma positiveSecond_subset_eight {z : ℤ × ℤ} (hz : z ∈ diamond 6) :
    z ∈ diamond 8 := diamond_mono (by omega) hz

/-- Embed a revealed lattice point in the finite model. -/
def positiveSecondVertex (z : ℤ × ℤ) (hz : z ∈ diamond 6) : PositiveSecondDomain :=
  ⟨z, positiveSecond_subset_eight hz⟩

@[simp] lemma positiveSecondVertex_val (z : ℤ × ℤ) (hz : z ∈ diamond 6) :
    (positiveSecondVertex z hz : ℤ × ℤ) = z := rfl

lemma positiveSecondProbe_mem :
    (positiveSecondProbe : ℤ × ℤ) ∈ diamond 6 := by
  norm_num [positiveSecondProbe, mem_diamond]

lemma positiveSecondFreeSite_not_mem :
    positiveSecondFreeSite ∉ diamond 6 := by
  norm_num [positiveSecondFreeSite, mem_diamond]

/-- `true` is the fallback and reveals the whole volume; `false` is the
successful branch and reveals exactly the radius-six parent. -/
def positiveSecondStoppingBranch (c : Coloring positiveSecondModel) : Bool :=
  decide (c.1 positiveSecondProbe = 0)

/-- The finite observation associated with the stopping rule. -/
def positiveSecondObservationEmbedding (b : Bool)
    (v : PositiveSecondDomain) : PositiveSecondDomain :=
  if b then v else if v.1 ∈ diamond 6 then v else positiveSecondProbe

lemma positiveSecondObservationEmbedding_of_mem {v : PositiveSecondDomain}
    (hv : v.1 ∈ diamond 6) :
    positiveSecondObservationEmbedding false v = v := by
  simp [positiveSecondObservationEmbedding, hv]

lemma positiveSecondObservationEmbedding_probe (b : Bool) :
    positiveSecondObservationEmbedding b positiveSecondProbe = positiveSecondProbe := by
  cases b <;> simp [positiveSecondObservationEmbedding, positiveSecondProbe_mem]

/-- The probe/fallback rule is determined by its own revealed pattern. -/
theorem positiveSecondStoppingBranch_adaptive :
    AdaptiveObservationRule positiveSecondObservationEmbedding
      positiveSecondStoppingBranch := by
  intro c d hcd
  by_cases hc : c.1 positiveSecondProbe = 0
  · have hfull : c.1 = d.1 := by
      funext v
      have hv := congrFun hcd v
      simpa [positiveSecondStoppingBranch, hc, restrict,
        positiveSecondObservationEmbedding, Function.comp_def] using hv
    have h : c = d := Subtype.ext hfull
    rw [h]
  · have hv := congrFun hcd positiveSecondProbe
    have hprobe : c.1 positiveSecondProbe = d.1 positiveSecondProbe := by
      simpa [positiveSecondStoppingBranch, hc, restrict,
        positiveSecondObservationEmbedding, positiveSecondProbe_mem,
        Function.comp_def] using hv
    have hd : d.1 positiveSecondProbe ≠ 0 := by
      rw [← hprobe]
      exact hc
    simp [positiveSecondStoppingBranch, hc, hd]

/-- Exact unconditional preservation by this nonconstant adaptive rule. -/
theorem positiveSecondStoppedResampling_unconditional :
    adaptiveExplorationResamplingLaw positiveSecondModel
        positiveSecondObservationEmbedding positiveSecondStoppingBranch =
      PMF.uniformOfFintype (Coloring positiveSecondModel) := by
  exact adaptiveExplorationResamplingLaw_eq_uniform positiveSecondModel
    positiveSecondObservationEmbedding positiveSecondStoppingBranch
    positiveSecondStoppingBranch_adaptive

/-- Every radius-six circuit vertex has even checkerboard parity. -/
lemma evenVertex_of_mem_outerSixCircuit {z : ℤ × ℤ}
    (hz : z ∈ outerSixCircuit) : EvenVertex z := by
  rw [mem_outerSixCircuit_iff_latticeRadius] at hz
  rcases z with ⟨x, y⟩
  change x.natAbs + y.natAbs = 6 at hz
  have hsum : Even (x.natAbs + y.natAbs) := by rw [hz]; decide
  simpa only [EvenVertex, Nat.even_add, Int.natAbs_even, Int.even_add] using hsum

lemma alternatingColor_zero_of_mem_outerSixCircuit {z : ℤ × ℤ}
    (hz : z ∈ outerSixCircuit) : alternatingColor 0 1 z = 0 := by
  simp [alternatingColor, evenVertex_of_mem_outerSixCircuit hz]

lemma alternatingColor_one_of_adjacent_outerSixCircuit {z w : ℤ × ℤ}
    (hz : z ∈ outerSixCircuit) (hzw : ColoringAdjacent z w) :
    alternatingColor 0 1 w = 1 := by
  have hp := (evenVertex_iff_not_of_adjacent hzw).mp
    (evenVertex_of_mem_outerSixCircuit hz)
  simp [alternatingColor, hp]

/-- The positive six-cone inside the observed domain, extended by the actual
frozen alternating colouring outside it. -/
noncomputable def positiveSecondGlobalColor : ℤ × ℤ → ZMod 3 := fun z =>
  if z ∈ diamond 6 then (sixConeHeight z : ZMod 3) else alternatingColor 0 1 z

lemma positiveSecondGlobalColor_proper : IsProperColoring positiveSecondGlobalColor := by
  rw [isProperColoring_iff_adjacent]
  intro z w hzw
  by_cases hz : z ∈ diamond 6
  · by_cases hw : w ∈ diamond 6
    · simpa only [positiveSecondGlobalColor, if_pos hz, if_pos hw] using
        (isProperColoring_iff_adjacent _).mp
          (height_isProperColoring _ sixConeHeight_isHeight) z w hzw
    · have hc : z ∈ outerSixCircuit :=
        mem_outerSixCircuit_of_inside_outside hz hw hzw
      have hz0 : sixConeHeight z = 0 := sixConeHeight_on_outerSixCircuit hc
      simp only [positiveSecondGlobalColor, if_pos hz, if_neg hw]
      rw [hz0, alternatingColor_one_of_adjacent_outerSixCircuit hc hzw]
      decide
  · by_cases hw : w ∈ diamond 6
    · have hc : w ∈ outerSixCircuit :=
        mem_outerSixCircuit_of_inside_outside hw hz (coloringAdjacent_symm hzw)
      have hw0 : sixConeHeight w = 0 := sixConeHeight_on_outerSixCircuit hc
      simp only [positiveSecondGlobalColor, if_neg hz, if_pos hw]
      rw [hw0, alternatingColor_one_of_adjacent_outerSixCircuit hc
        (coloringAdjacent_symm hzw)]
      decide
    · simpa only [positiveSecondGlobalColor, if_neg hz, if_neg hw] using
        alternatingColor_ne_of_adjacent (by decide : (0 : ZMod 3) ≠ 1) hzw

lemma positiveSecondGlobalColor_of_mem {z : ℤ × ℤ} (hz : z ∈ diamond 6) :
    positiveSecondGlobalColor z = (sixConeHeight z : ZMod 3) := by
  simp [positiveSecondGlobalColor, hz]

/-- A successful-fibre representative with the literal frozen boundary. -/
noncomputable def positiveSecondBaseColoring : Coloring positiveSecondModel where
  val v := positiveSecondGlobalColor v.1
  property := by
    constructor
    · intro v w hvw
      exact proper_on_squareLattice_of_fullPlane positiveSecondGlobalColor_proper
        v w hvw
    · intro v hv
      change v ∈ internalBoundary (diamond 8) at hv
      have hnot : v.1 ∉ diamond 6 := by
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
      simp [positiveSecondGlobalColor, hnot]
      rfl

/-- The third-colour update at an unrevealed, non-boundary site. -/
noncomputable def positiveSecondVariantColor : ℤ × ℤ → ZMod 3 :=
  Function.update positiveSecondGlobalColor positiveSecondFreeSite 2

lemma positiveSecondGlobalColor_freeSite :
    positiveSecondGlobalColor positiveSecondFreeSite = 1 := by
  norm_num [positiveSecondGlobalColor, positiveSecondFreeSite, mem_diamond,
    alternatingColor, EvenVertex, parity_simps]

/-- Every neighbour of the free site has base colour zero. -/
lemma positiveSecondGlobalColor_eq_zero_of_adjacent_freeSite {w : ℤ × ℤ}
    (hw : ColoringAdjacent positiveSecondFreeSite w) :
    positiveSecondGlobalColor w = 0 := by
  by_cases hmem : w ∈ diamond 6
  · have hc : w ∈ outerSixCircuit := mem_outerSixCircuit_of_inside_outside hmem
      positiveSecondFreeSite_not_mem (coloringAdjacent_symm hw)
    rw [positiveSecondGlobalColor_of_mem hmem,
      sixConeHeight_on_outerSixCircuit hc]
    decide
  · have hp : EvenVertex w := by
      have hsite : ¬ EvenVertex positiveSecondFreeSite := by
        norm_num [positiveSecondFreeSite, EvenVertex, parity_simps]
      by_contra hnw
      exact hsite ((evenVertex_iff_not_of_adjacent hw).mpr hnw)
    simp [positiveSecondGlobalColor, hmem, alternatingColor, hp]

lemma positiveSecondVariantColor_proper : IsProperColoring positiveSecondVariantColor := by
  rw [isProperColoring_iff_adjacent]
  intro z w hzw
  by_cases hz : z = positiveSecondFreeSite
  · subst z
    by_cases hw : w = positiveSecondFreeSite
    · subst w
      have hr := latticeRadius_adjacent hzw
      norm_num [positiveSecondFreeSite, latticeRadius] at hr
    · rw [positiveSecondVariantColor, Function.update_self]
      rw [Function.update_of_ne hw]
      rw [positiveSecondGlobalColor_eq_zero_of_adjacent_freeSite hzw]
      decide
  · by_cases hw : w = positiveSecondFreeSite
    · subst w
      rw [positiveSecondVariantColor, Function.update_self]
      rw [Function.update_of_ne hz]
      rw [positiveSecondGlobalColor_eq_zero_of_adjacent_freeSite
        (coloringAdjacent_symm hzw)]
      decide
    · simpa only [positiveSecondVariantColor, Function.update_of_ne hz,
        Function.update_of_ne hw] using
        (isProperColoring_iff_adjacent _).mp positiveSecondGlobalColor_proper z w hzw

lemma positiveSecondFreeVertex_not_boundary :
    positiveSecondFreeVertex ∉ internalBoundary (diamond 8) := by
  norm_num [positiveSecondFreeVertex, positiveSecondFreeSite, mem_internalBoundary,
    east, north, west, south, mem_diamond]

/-- A second actual finite colouring with the same radius-six observation. -/
noncomputable def positiveSecondVariantColoring : Coloring positiveSecondModel where
  val v := positiveSecondVariantColor v.1
  property := by
    constructor
    · intro v w hvw
      exact proper_on_squareLattice_of_fullPlane positiveSecondVariantColor_proper
        v w hvw
    · intro v hv
      have hne : v.1 ≠ positiveSecondFreeSite := by
        intro heq
        have hb : positiveSecondFreeVertex ∈ internalBoundary (diamond 8) := by
          have hv' : v = positiveSecondFreeVertex := by
            apply Subtype.ext
            exact heq
          rw [← hv']
          exact hv
        exact positiveSecondFreeVertex_not_boundary hb
      change positiveSecondVariantColor v.1 = alternatingColor 0 1 v.1
      rw [positiveSecondVariantColor, Function.update_of_ne hne]
      exact positiveSecondBaseColoring.2.2 v hv

lemma positiveSecondVariant_eq_base_of_mem {z : ℤ × ℤ} (hz : z ∈ diamond 6) :
    positiveSecondVariantColor z = positiveSecondGlobalColor z := by
  apply Function.update_of_ne
  intro heq
  subst z
  exact positiveSecondFreeSite_not_mem hz

lemma positiveSecondVariant_ne_base :
    positiveSecondVariantColoring ≠ positiveSecondBaseColoring := by
  intro h
  have hv := congrArg (fun c : Coloring positiveSecondModel =>
    c.1 positiveSecondFreeVertex) h
  change positiveSecondVariantColor positiveSecondFreeSite =
    positiveSecondGlobalColor positiveSecondFreeSite at hv
  rw [positiveSecondVariantColor, Function.update_self,
    positiveSecondGlobalColor_freeSite] at hv
  exact (by decide : (2 : ZMod 3) ≠ 1) hv

/-- The successful saturated event.  The height witness is global and unit
step, while only its restriction to the observed domain is constrained. -/
def PositiveSecondEvent (c : Coloring positiveSecondModel) : Prop :=
  ∃ h : ℤ × ℤ → ℤ, IsHeight h ∧
    ∀ z (hz : z ∈ diamond 6), h z = sixConeHeight z ∧
      ((h z : ℤ) : ZMod 3) = c.1 (positiveSecondVertex z hz)

/-- The spliced representative belongs to the successful event. -/
def positiveSecondFiberWitness : {c : Coloring positiveSecondModel //
    PositiveSecondEvent c} :=
  ⟨positiveSecondBaseColoring, sixConeHeight, sixConeHeight_isHeight, by
    intro z hz
    refine ⟨rfl, ?_⟩
    exact (positiveSecondGlobalColor_of_mem hz).symm⟩

noncomputable instance positiveSecondFiberFintype :
    Fintype {c : Coloring positiveSecondModel // PositiveSecondEvent c} := by
  classical
  exact Subtype.fintype _

noncomputable instance positiveSecondFiberNonempty :
    Nonempty {c : Coloring positiveSecondModel // PositiveSecondEvent c} :=
  ⟨positiveSecondFiberWitness⟩

lemma positiveSecondEvent_probe_ne_zero {c : Coloring positiveSecondModel}
    (hc : PositiveSecondEvent c) : c.1 positiveSecondProbe ≠ 0 := by
  obtain ⟨h, _hh, hspec⟩ := hc
  have hp := (hspec (2, 0) positiveSecondProbe_mem).2
  rw [(hspec (2, 0) positiveSecondProbe_mem).1] at hp
  have hv : positiveSecondVertex (2, 0) positiveSecondProbe_mem =
      positiveSecondProbe := rfl
  rw [hv] at hp
  rw [← hp]
  norm_num [sixConeHeight_eq, latticeRadius]
  decide

/-- Equality of successful observations gives equality throughout `diamond 6`. -/
lemma positiveSecond_eq_on_parent {c d : Coloring positiveSecondModel}
    (hc : PositiveSecondEvent c)
    (hcd : restrict (positiveSecondObservationEmbedding
      (positiveSecondStoppingBranch c)) c.1 =
      restrict (positiveSecondObservationEmbedding
        (positiveSecondStoppingBranch c)) d.1)
    {z : ℤ × ℤ} (hz : z ∈ diamond 6) :
    c.1 (positiveSecondVertex z hz) = d.1 (positiveSecondVertex z hz) := by
  have hn := positiveSecondEvent_probe_ne_zero hc
  have h := congrFun hcd (positiveSecondVertex z hz)
  simpa [positiveSecondStoppingBranch, hn, restrict,
    positiveSecondObservationEmbedding, hz, Function.comp_def] using h

/-- The successful event is saturated under its actual stopped observation. -/
theorem positiveSecondEvent_saturated :
    SaturatedAdaptiveEvent positiveSecondObservationEmbedding
      positiveSecondStoppingBranch PositiveSecondEvent := by
  rintro c ⟨h, hh, hspec⟩ d hcd
  refine ⟨h, hh, ?_⟩
  intro z hz
  refine ⟨(hspec z hz).1, ?_⟩
  rw [(hspec z hz).2]
  exact positiveSecond_eq_on_parent ⟨h, hh, hspec⟩ hcd hz

/-- The variant is a second member of the same successful event. -/
theorem positiveSecondVariant_event : PositiveSecondEvent positiveSecondVariantColoring := by
  apply positiveSecondEvent_saturated positiveSecondBaseColoring
    positiveSecondFiberWitness.2 positiveSecondVariantColoring
  have hn : positiveSecondStoppingBranch positiveSecondBaseColoring = false := by
    simp only [positiveSecondStoppingBranch, decide_eq_false_iff_not]
    exact positiveSecondEvent_probe_ne_zero positiveSecondFiberWitness.2
  rw [hn]
  funext v
  by_cases hv : v.1 ∈ diamond 6
  · simp only [restrict, positiveSecondObservationEmbedding, if_pos hv,
      Function.comp_def]
    exact (positiveSecondVariant_eq_base_of_mem hv).symm
  · simp only [restrict, positiveSecondObservationEmbedding, if_neg hv,
      Function.comp_def]
    exact (positiveSecondVariant_eq_base_of_mem positiveSecondProbe_mem).symm

/-- The two successful representatives have literally the same stopped
observation but are different finite colourings. -/
theorem positiveSecond_two_extensions :
    positiveSecondVariantColoring ≠ positiveSecondBaseColoring ∧
      restrict (positiveSecondObservationEmbedding false) positiveSecondVariantColoring.1 =
      restrict (positiveSecondObservationEmbedding false) positiveSecondBaseColoring.1 := by
  refine ⟨positiveSecondVariant_ne_base, ?_⟩
  funext v
  by_cases hv : v.1 ∈ diamond 6
  · simp only [positiveSecondObservationEmbedding, if_pos hv, restrict,
      Function.comp_def]
    exact positiveSecondVariant_eq_base_of_mem hv
  · simp only [positiveSecondObservationEmbedding, if_neg hv, restrict,
      Function.comp_def]
    exact positiveSecondVariant_eq_base_of_mem positiveSecondProbe_mem

/-- Normalized uniform law on the successful finite fibre. -/
noncomputable def positiveSecondUniformLaw : PMF {c : Coloring positiveSecondModel //
    PositiveSecondEvent c} := PMF.uniformOfFintype _

/-- Exact preservation of the conditional law by stopped extension-fibre
resampling. -/
theorem positiveSecondStoppedResampling_conditional :
    saturatedAdaptiveResamplingLaw positiveSecondObservationEmbedding
      positiveSecondStoppingBranch PositiveSecondEvent =
      positiveSecondUniformLaw.map (fun c => c.1) := by
  exact saturatedAdaptiveResamplingLaw_eq_map positiveSecondObservationEmbedding
    positiveSecondStoppingBranch PositiveSecondEvent positiveSecondStoppingBranch_adaptive
    positiveSecondEvent_saturated

/-- The successful event has strictly positive mass in the actual normalized
finite-volume square-lattice uniform law. -/
theorem positiveSecond_event_mass_pos :
    0 < (squareLatticeUniformLaw (diamond 8) (by decide : (0 : ZMod 3) ≠ 1)).toOuterMeasure
      {c | PositiveSecondEvent c} := by
  let μ := squareLatticeUniformLaw (diamond 8) (by decide : (0 : ZMod 3) ≠ 1)
  have hpoint : 0 < μ positiveSecondBaseColoring := by
    change 0 < (PMF.uniformOfFintype (Coloring positiveSecondModel))
      positiveSecondBaseColoring
    rw [PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hsingle : μ positiveSecondBaseColoring = μ.toOuterMeasure
      {positiveSecondBaseColoring} :=
    (PMF.toOuterMeasure_apply_singleton _ _).symm
  have hle : μ.toOuterMeasure {positiveSecondBaseColoring} ≤
      μ.toOuterMeasure {c | PositiveSecondEvent c} :=
    μ.toOuterMeasure.mono (Set.singleton_subset_iff.mpr positiveSecondFiberWitness.2)
  rw [← hsingle] at hle
  exact hpoint.trans_le hle

/-- The fallback alternating colouring is not in the successful event, so the
condition is nontrivial as well as nonempty. -/
theorem positiveSecond_alternating_not_event :
    ¬ PositiveSecondEvent
      (alternatingSquareLatticeColoring (diamond 8) (by decide : (0 : ZMod 3) ≠ 1)) := by
  intro hc
  have hn := positiveSecondEvent_probe_ne_zero hc
  apply hn
  norm_num [positiveSecondProbe, alternatingSquareLatticeColoring,
    alternatingColor, EvenVertex, parity_simps]

/-- Chosen full-plane height witness of a successful sample. -/
noncomputable def positiveSecondHeight (c : {c : Coloring positiveSecondModel //
    PositiveSecondEvent c}) : ℤ × ℤ → ℤ := Classical.choose c.2

lemma positiveSecondHeight_isHeight (c : {c : Coloring positiveSecondModel //
    PositiveSecondEvent c}) : IsHeight (positiveSecondHeight c) :=
  (Classical.choose_spec c.2).1

lemma positiveSecondHeight_spec (c : {c : Coloring positiveSecondModel //
    PositiveSecondEvent c}) (z : ℤ × ℤ) (hz : z ∈ diamond 6) :
    positiveSecondHeight c z = sixConeHeight z ∧
      ((positiveSecondHeight c z : ℤ) : ZMod 3) =
        c.1.1 (positiveSecondVertex z hz) :=
  (Classical.choose_spec c.2).2 z hz

/-- The stopped observation on the successful fibre is exactly `diamond 6`. -/
def positiveSecondStoppedDomain (c : Coloring positiveSecondModel) : Finset (ℤ × ℤ) :=
  if positiveSecondStoppingBranch c then diamond 8 else diamond 6

@[simp] theorem positiveSecondStoppedDomain_of_event
    (c : {c : Coloring positiveSecondModel // PositiveSecondEvent c}) :
    positiveSecondStoppedDomain c.1 = diamond 6 := by
  simp [positiveSecondStoppedDomain, positiveSecondStoppingBranch,
    positiveSecondEvent_probe_ne_zero c.2]

end
end SquareIce.RaySpinka
