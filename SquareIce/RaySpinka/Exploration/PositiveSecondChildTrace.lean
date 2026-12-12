import SquareIce.RaySpinka.Exploration.PositiveSecondChild

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-!
# Genuine selector invariance on the positive second-child fibre

This file supplies the selector argument missing from a merely certified
nested history.  Eligibility is transported between a successful height and
`sixConeHeight` using only their agreement on the relevant enclosed domain.
The genuine domain-complete selector therefore has the same two domains and
heights after extension-fibre resampling.  The exact finite conditional PMF
then assigns probability one to second dyadic loss one.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka
open FiniteColoringModel SquareIce LoopGeometry
noncomputable section

local instance positiveSecondTracePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- A full-plane height having the literal six-cone values on the observed domain. -/
def AgreesOnSixCone (h : ℤ × ℤ → ℤ) : Prop :=
  ∀ z, z ∈ diamond 6 → h z = sixConeHeight z

/-- The radius-six parent for any locally agreeing height. -/
noncomputable def positiveSecondParentOf (h : ℤ × ℤ → ℤ)
    (hh : AgreesOnSixCone h) : EssentialLoopDatum h 0 where
  certificate := outerSixGeometry.recertify h (by
    intro z hz
    rw [hh z (mem_diamond_six_of_mem_outerSixCircuit hz),
      sixConeHeight_on_outerSixCircuit hz]
    norm_num)
  height := 0
  exact_level := by
    intro z hz
    rw [hh z (mem_diamond_six_of_mem_outerSixCircuit hz),
      sixConeHeight_on_outerSixCircuit hz]

@[simp] lemma positiveSecondParentOf_enclosed (h : ℤ × ℤ → ℤ)
    (hh : AgreesOnSixCone h) :
    (positiveSecondParentOf h hh).certificate.enclosed = diamond 6 := rfl

@[simp] lemma positiveSecondParentOf_height (h : ℤ × ℤ → ℤ)
    (hh : AgreesOnSixCone h) : (positiveSecondParentOf h hh).height = 0 := rfl

/-- Transport eligibility between two locally identical heights and parents.
Only enclosed domains, parent heights, and circuit values enter. -/
lemma essentialChildGeometry_of_localAgreement
    {h k : ℤ × ℤ → ℤ} {p : EssentialLoopDatum h 0}
    {q : EssentialLoopDatum k 0}
    (hpq : p.certificate.enclosed = q.certificate.enclosed)
    (hheight : p.height = q.height)
    (hagree : ∀ z ∈ p.certificate.enclosed, h z = k z)
    {γ : LoopGeometry 0} (hγ : EssentialChildGeometry γ p) :
    EssentialChildGeometry γ q := by
  have hc : circuitHeight γ h = circuitHeight γ k := by
    apply hagree
    exact hγ.1 (γ.circuit_subset _ (List.head_mem γ.circuit_ne))
  refine ⟨hpq ▸ hγ.1, ?_, ?_⟩
  · rw [← hc, ← hheight]
    exact hγ.2.1
  · intro z hz
    have hzp : z ∈ p.certificate.enclosed :=
      hγ.1 (γ.circuit_subset z hz)
    rw [← hagree z hzp, hγ.2.2 z hz, hc]

lemma positiveSecond_eligible_to_sixParent {h : ℤ × ℤ → ℤ}
    (hh : AgreesOnSixCone h) {δ : LoopGeometry 0}
    (hδ : EssentialChildGeometry δ (positiveSecondParentOf h hh)) :
    EssentialChildGeometry δ sixConeParent := by
  exact essentialChildGeometry_of_localAgreement
    (p := positiveSecondParentOf h hh) (q := sixConeParent) rfl rfl
    (fun z hz => hh z hz) hδ

lemma positiveSecond_eligible_of_sixParent {h : ℤ × ℤ → ℤ}
    (hh : AgreesOnSixCone h) {δ : LoopGeometry 0}
    (hδ : EssentialChildGeometry δ sixConeParent) :
    EssentialChildGeometry δ (positiveSecondParentOf h hh) := by
  exact essentialChildGeometry_of_localAgreement
    (p := sixConeParent) (q := positiveSecondParentOf h hh) rfl rfl
    (fun z hz => (hh z hz).symm) hδ

/-- The first genuine selection for every locally agreeing height is forced
onto the radius-four circuit. -/
lemma positiveSecond_first_selected {h : ℤ × ℤ → ℤ} (hh : AgreesOnSixCone h)
    {γ : LoopGeometry 0}
    (hγ : genuineOutermostEssentialGeometry? (positiveSecondParentOf h hh) = some γ) :
    γ.enclosed = diamond 4 ∧ circuitHeight γ h = 2 := by
  have hθ : EssentialChildGeometry outerDiamondGeometry
      (positiveSecondParentOf h hh) :=
    positiveSecond_eligible_of_sixParent hh outerDiamond_child_sixCone
  have hdom : γ.enclosed = diamond 4 := by
    apply genuineOutermostEssentialGeometry?_enclosed_eq_of_maximum hθ
      (fun δ hδ => firstSix_eligible_enclosed_subset
        (positiveSecond_eligible_to_sixParent hh hδ)) hγ
  refine ⟨hdom, ?_⟩
  have hγsix := positiveSecond_eligible_to_sixParent hh
    (genuineOutermostEssentialGeometry?_eligible hγ)
  have hzouter : γ.circuit.head γ.circuit_ne ∈ outerDiamondCircuit :=
    firstSix_eligible_circuit_mem_outer hγsix (List.head_mem γ.circuit_ne)
  have hz : γ.circuit.head γ.circuit_ne ∈ diamond 6 :=
    (genuineOutermostEssentialGeometry?_eligible hγ).1
      (γ.circuit_subset _ (List.head_mem γ.circuit_ne))
  change h (γ.circuit.head γ.circuit_ne) = 2
  rw [hh _ hz, sixConeHeight_on_outerDiamondCircuit hzouter]

/-- Transport a child of a radius-four, height-two parent to the actual
selected six-cone middle parent. -/
lemma positiveSecond_eligible_to_sixFirst {h : ℤ × ℤ → ℤ}
    (hh : AgreesOnSixCone h) {mid : EssentialLoopDatum h 0}
    (hmid : mid.height = 2) (hdom : mid.certificate.enclosed = diamond 4)
    {δ : LoopGeometry 0} (hδ : EssentialChildGeometry δ mid) :
    EssentialChildGeometry δ sixConeFirst := by
  apply essentialChildGeometry_of_localAgreement
    (p := mid) (q := sixConeFirst)
    (hdom.trans (sixCone_children_spec.1).symm)
    (hmid.trans (sixCone_children_spec.2.2.1).symm) _ hδ
  intro z hz
  apply hh
  exact diamond_mono (show 4 ≤ 6 by omega) (hdom ▸ hz)

lemma positiveSecond_eligible_of_sixFirst {h : ℤ × ℤ → ℤ}
    (hh : AgreesOnSixCone h) {mid : EssentialLoopDatum h 0}
    (hmid : mid.height = 2) (hdom : mid.certificate.enclosed = diamond 4)
    {δ : LoopGeometry 0} (hδ : EssentialChildGeometry δ sixConeFirst) :
    EssentialChildGeometry δ mid := by
  apply essentialChildGeometry_of_localAgreement
    (p := sixConeFirst) (q := mid)
    (sixCone_children_spec.1.trans hdom.symm)
    (sixCone_children_spec.2.2.1.trans hmid.symm) _ hδ
  intro z hz
  symm
  apply hh
  exact diamond_mono (show 4 ≤ 6 by omega) (sixCone_children_spec.1 ▸ hz)

/-- The second genuine selection is forced onto the radius-two circuit. -/
lemma positiveSecond_second_selected {h : ℤ × ℤ → ℤ} (hh : AgreesOnSixCone h)
    {mid : EssentialLoopDatum h 0}
    (hmid : mid.height = 2) (hdom : mid.certificate.enclosed = diamond 4)
    {δ : LoopGeometry 0} (hδ : genuineOutermostEssentialGeometry? mid = some δ) :
    δ.enclosed = diamond 2 ∧ circuitHeight δ h = 4 := by
  have hθ : EssentialChildGeometry diamondParentGeometry mid :=
    positiveSecond_eligible_of_sixFirst hh hmid hdom
      (diamondTwo_child_sixCone sixCone_children_spec.2.2.1 sixCone_children_spec.1)
  have hdomδ : δ.enclosed = diamond 2 := by
    apply genuineOutermostEssentialGeometry?_enclosed_eq_of_maximum hθ
      (fun ε hε => secondSix_eligible_enclosed_subset sixCone_children_spec.2.2.1
        sixCone_children_spec.1 (positiveSecond_eligible_to_sixFirst hh hmid hdom hε)) hδ
  refine ⟨hdomδ, ?_⟩
  have hδsix := positiveSecond_eligible_to_sixFirst hh hmid hdom
    (genuineOutermostEssentialGeometry?_eligible hδ)
  have hc := secondSix_circuitHeight_eq_four sixCone_children_spec.2.2.1
    sixCone_children_spec.1 hδsix
  have hz : δ.circuit.head δ.circuit_ne ∈ mid.certificate.enclosed :=
    (genuineOutermostEssentialGeometry?_eligible hδ).1
      (δ.circuit_subset _ (List.head_mem δ.circuit_ne))
  have hc' : circuitHeight δ h = circuitHeight δ sixConeHeight := by
    change h (δ.circuit.head δ.circuit_ne) = sixConeHeight (δ.circuit.head δ.circuit_ne)
    apply hh
    exact diamond_mono (show 4 ≤ 6 by omega) (hdom ▸ hz)
  exact hc'.trans hc

/-- Local agreement is enough for the complete two-step genuine recursion,
including the actual recursive second selection rather than two manually
certified loops. -/
theorem positiveSecond_genuineEssentialTrace_two (h : ℤ × ℤ → ℤ)
    (hh : AgreesOnSixCone h) :
    ∃ child grandchild : EssentialLoopDatum h 0,
      genuineEssentialTrace 2 (positiveSecondParentOf h hh) = [child, grandchild] ∧
      child.certificate.enclosed = diamond 4 ∧
      grandchild.certificate.enclosed = diamond 2 ∧
      child.height = 2 ∧ grandchild.height = 4 := by
  cases hfirst : genuineOutermostEssentialGeometry? (positiveSecondParentOf h hh) with
  | none =>
      have hno := (genuineOutermostEssentialGeometry?_none_iff
        (positiveSecondParentOf h hh)).mp hfirst
      exact (hno outerDiamondGeometry
        (positiveSecond_eligible_of_sixParent hh outerDiamond_child_sixCone)).elim
  | some γ =>
      have hγ := genuineOutermostEssentialGeometry?_eligible hfirst
      let child := EssentialLoopDatum.ofGeometry γ (positiveSecondParentOf h hh) hγ
      obtain ⟨hchildDom, hchildCircuit⟩ := positiveSecond_first_selected hh hfirst
      have hchildHeight : child.height = 2 := hchildCircuit
      cases hsecond : genuineOutermostEssentialGeometry? child with
      | none =>
          have hno := (genuineOutermostEssentialGeometry?_none_iff child).mp hsecond
          exact (hno diamondParentGeometry
            (positiveSecond_eligible_of_sixFirst hh hchildHeight hchildDom
              (diamondTwo_child_sixCone sixCone_children_spec.2.2.1
                sixCone_children_spec.1))).elim
      | some δ =>
          have hδ := genuineOutermostEssentialGeometry?_eligible hsecond
          let grandchild := EssentialLoopDatum.ofGeometry δ child hδ
          obtain ⟨hgrandDom, hgrandCircuit⟩ := positiveSecond_second_selected hh
            hchildHeight hchildDom hsecond
          have hgrandHeight : grandchild.height = 4 := hgrandCircuit
          refine ⟨child, grandchild, ?_, hchildDom, hgrandDom,
            hchildHeight, hgrandHeight⟩
          rw [genuineEssentialTrace_eq_cons (fuel := 1) hfirst]
          rw [genuineEssentialTrace_eq_cons (fuel := 0) hsecond,
            genuineEssentialTrace_zero]

/-- A full-plane unit-step height is determined locally by its anchor and its
colours on `diamond 6`.  The proof follows inward neighbours, so no assertion
about the colours outside the observed domain is made. -/
lemma eq_sixConeHeight_on_diamond_six {h : ℤ × ℤ → ℤ} (hh : IsHeight h)
    (hzero : h 0 = 6)
    (hcolor : ∀ z, z ∈ diamond 6 →
      ((h z : ℤ) : ZMod 3) = ((sixConeHeight z : ℤ) : ZMod 3))
    {z : ℤ × ℤ} (hz : z ∈ diamond 6) : h z = sixConeHeight z := by
  induction hr : latticeRadius z using Nat.strong_induction_on generalizing z with
  | h r ih =>
      by_cases hz0 : z = 0
      · subst z
        rw [hzero, sixConeHeight_origin]
      obtain ⟨w, hzw, hrw⟩ := exists_adjacent_toOrigin_of_ne_zero hz0
      have hzr : latticeRadius z ≤ 6 := mem_diamond_iff_latticeRadius.mp hz
      have hw : w ∈ diamond 6 := mem_diamond_iff_latticeRadius.mpr (by omega)
      have hwEq : h w = sixConeHeight w := ih (latticeRadius w) (by omega) hw rfl
      have hstep_h := (isHeight_iff_adjacent h).mp hh z w hzw
      have hstep_s := (isHeight_iff_adjacent sixConeHeight).mp
        sixConeHeight_isHeight z w hzw
      have hstep : h z - h w = sixConeHeight z - sixConeHeight w :=
        eq_of_abs_one_of_cast_eq hstep_h hstep_s (by
          simp only [Int.cast_sub, hcolor z hz, hcolor w hw])
      rw [hwEq] at hstep
      omega

/-- The alternative's own global height, lifted from its third-colour update. -/
noncomputable def positiveSecondVariantHeight : ℤ × ℤ → ℤ :=
  lift positiveSecondVariantColor 6

lemma positiveSecondVariantHeight_anchor :
    ((6 : ℤ) : ZMod 3) = positiveSecondVariantColor 0 := by
  rw [positiveSecondVariant_eq_base_of_mem (by norm_num [mem_diamond]),
    positiveSecondGlobalColor_of_mem (by norm_num [mem_diamond]),
    sixConeHeight_origin]

lemma positiveSecondVariantHeight_isHeight : IsHeight positiveSecondVariantHeight :=
  lift_isHeight _ positiveSecondVariantColor_proper _

lemma positiveSecondVariantHeight_origin : positiveSecondVariantHeight 0 = 6 :=
  lift_origin _ _

lemma positiveSecondVariantHeight_color (z : ℤ × ℤ) :
    ((positiveSecondVariantHeight z : ℤ) : ZMod 3) = positiveSecondVariantColor z :=
  lift_color _ positiveSecondVariantColor_proper _ positiveSecondVariantHeight_anchor z

lemma positiveSecondVariantHeight_agrees : AgreesOnSixCone positiveSecondVariantHeight := by
  intro z hz
  apply eq_sixConeHeight_on_diamond_six positiveSecondVariantHeight_isHeight
    positiveSecondVariantHeight_origin _ hz
  intro w hw
  rw [positiveSecondVariantHeight_color, positiveSecondVariant_eq_base_of_mem hw,
    positiveSecondGlobalColor_of_mem hw]

/-- The alternative has a full-plane unit-step height, matches its actual
proper colouring everywhere, and has the same forced local values. -/
theorem positiveSecondVariant_global_height_spec :
    IsHeight positiveSecondVariantHeight ∧ positiveSecondVariantHeight 0 = 6 ∧
      AgreesOnSixCone positiveSecondVariantHeight ∧
      ∀ z : ℤ × ℤ, ((positiveSecondVariantHeight z : ℤ) : ZMod 3) =
        positiveSecondVariantColor z :=
  ⟨positiveSecondVariantHeight_isHeight, positiveSecondVariantHeight_origin,
    positiveSecondVariantHeight_agrees, positiveSecondVariantHeight_color⟩

/-- The genuine two-step selector applies directly to the alternative's own
height, not merely to an unrelated fixed witness. -/
theorem positiveSecondVariant_genuineEssentialTrace_two :
    ∃ child grandchild : EssentialLoopDatum positiveSecondVariantHeight 0,
      genuineEssentialTrace 2 (positiveSecondParentOf positiveSecondVariantHeight
        positiveSecondVariantHeight_agrees) = [child, grandchild] ∧
      child.certificate.enclosed = diamond 4 ∧
      grandchild.certificate.enclosed = diamond 2 ∧
      child.height = 2 ∧ grandchild.height = 4 :=
  positiveSecond_genuineEssentialTrace_two positiveSecondVariantHeight
    positiveSecondVariantHeight_agrees

/-- The chosen successful height has the exact local agreement premise. -/
lemma positiveSecondHeight_agrees (c : {c : Coloring positiveSecondModel //
    PositiveSecondEvent c}) : AgreesOnSixCone (positiveSecondHeight c) := by
  intro z hz
  exact (positiveSecondHeight_spec c z hz).1

/-- The radius-six parent carried by a successful finite-colouring sample. -/
noncomputable def positiveSecondParent (c : {c : Coloring positiveSecondModel //
    PositiveSecondEvent c}) : EssentialLoopDatum (positiveSecondHeight c) 0 :=
  positiveSecondParentOf (positiveSecondHeight c) (positiveSecondHeight_agrees c)

@[simp] theorem positiveSecondParent_enclosed (c : {c : Coloring positiveSecondModel //
    PositiveSecondEvent c}) : (positiveSecondParent c).certificate.enclosed = diamond 6 := rfl

/-- The two actual entries of the successful sample's genuine recursion. -/
noncomputable def positiveSecondFirst (c : {c : Coloring positiveSecondModel //
    PositiveSecondEvent c}) : EssentialLoopDatum (positiveSecondHeight c) 0 :=
  (genuineEssentialTrace 2 (positiveSecondParent c)).headD (positiveSecondParent c)

noncomputable def positiveSecondSecond (c : {c : Coloring positiveSecondModel //
    PositiveSecondEvent c}) : EssentialLoopDatum (positiveSecondHeight c) 0 :=
  ((genuineEssentialTrace 2 (positiveSecondParent c)).tail).headD
    (positiveSecondFirst c)

theorem positiveSecond_genuineEssentialTrace (c : {c : Coloring positiveSecondModel //
    PositiveSecondEvent c}) :
    genuineEssentialTrace 2 (positiveSecondParent c) =
      [positiveSecondFirst c, positiveSecondSecond c] := by
  obtain ⟨child, grandchild, ht, _⟩ := positiveSecond_genuineEssentialTrace_two
    (positiveSecondHeight c) (positiveSecondHeight_agrees c)
  have hf : positiveSecondFirst c = child := by simp [positiveSecondFirst,
    positiveSecondParent, ht]
  have hg : positiveSecondSecond c = grandchild := by
    simp [positiveSecondSecond, positiveSecondFirst, positiveSecondParent, ht]
  simpa [hf, hg, positiveSecondParent] using ht

theorem positiveSecond_children_spec (c : {c : Coloring positiveSecondModel //
    PositiveSecondEvent c}) :
    (positiveSecondFirst c).certificate.enclosed = diamond 4 ∧
      (positiveSecondSecond c).certificate.enclosed = diamond 2 ∧
      (positiveSecondFirst c).height = 2 ∧ (positiveSecondSecond c).height = 4 := by
  obtain ⟨child, grandchild, ht, hcd, hgd, hch, hgh⟩ :=
    positiveSecond_genuineEssentialTrace_two (positiveSecondHeight c)
      (positiveSecondHeight_agrees c)
  have hf : positiveSecondFirst c = child := by simp [positiveSecondFirst,
    positiveSecondParent, ht]
  have hg : positiveSecondSecond c = grandchild := by
    simp [positiveSecondSecond, positiveSecondFirst, positiveSecondParent, ht]
  exact ⟨by simpa [hf] using hcd, by simpa [hg] using hgd,
    by simpa [hf] using hch, by simpa [hg] using hgh⟩

/-- First and second literal dyadic decrements on the successful fibre. -/
def positiveSecondFirstScaleLoss (c : {c : Coloring positiveSecondModel //
    PositiveSecondEvent c}) : ℕ :=
  dyadicRadiusDecrement (positiveSecondParent c).certificate.enclosed
    (positiveSecondFirst c).certificate.enclosed 0

def positiveSecondSecondScaleLoss (c : {c : Coloring positiveSecondModel //
    PositiveSecondEvent c}) : ℕ :=
  dyadicRadiusDecrement (positiveSecondFirst c).certificate.enclosed
    (positiveSecondSecond c).certificate.enclosed 0

/-- The first genuine transition retains the exponent. -/
theorem positiveSecondFirstScaleLoss_eq_zero (c : {c : Coloring positiveSecondModel //
    PositiveSecondEvent c}) : positiveSecondFirstScaleLoss c = 0 := by
  rw [positiveSecondFirstScaleLoss, positiveSecondParent_enclosed,
    (positiveSecond_children_spec c).1, dyadicRadiusDecrement,
    enclosedDyadicExponent_diamond_six, enclosedDyadicExponent_diamond_four]

/-- The second genuine transition itself loses exactly one exponent. -/
theorem positiveSecondSecondScaleLoss_eq_one (c : {c : Coloring positiveSecondModel //
    PositiveSecondEvent c}) : positiveSecondSecondScaleLoss c = 1 := by
  rw [positiveSecondSecondScaleLoss, (positiveSecond_children_spec c).1,
    (positiveSecond_children_spec c).2.1, dyadicRadiusDecrement,
    enclosedDyadicExponent_diamond_four, enclosedDyadicExponent_diamond_two]

/-- Conditional positive second loss under the normalized successful-fibre law. -/
theorem positiveSecondUniformLaw_probability_secondLoss :
    Coupling.probability positiveSecondUniformLaw
      {c | 0 < positiveSecondSecondScaleLoss c} = 1 := by
  have hevent : {c | 0 < positiveSecondSecondScaleLoss c} = Set.univ := by
    ext c
    simp [positiveSecondSecondScaleLoss_eq_one]
  rw [hevent, Coupling.probability_univ]

/-- The extension of the second loss to all finite colourings, zero off the event. -/
noncomputable def positiveSecondResampledSecondScaleLoss
    (c : Coloring positiveSecondModel) : ℕ :=
  if hc : PositiveSecondEvent c then positiveSecondSecondScaleLoss ⟨c, hc⟩ else 0

@[simp] theorem positiveSecondResampledSecondScaleLoss_of_event
    {c : Coloring positiveSecondModel} (hc : PositiveSecondEvent c) :
    positiveSecondResampledSecondScaleLoss c = 1 := by
  simp only [positiveSecondResampledSecondScaleLoss, dif_pos hc]
  exact positiveSecondSecondScaleLoss_eq_one ⟨c, hc⟩

/-- Every stopped-resampled colouring remains in the successful event. -/
theorem positiveSecondStoppedResampling_toOuterMeasure_event :
    (saturatedAdaptiveResamplingLaw positiveSecondObservationEmbedding
      positiveSecondStoppingBranch PositiveSecondEvent).toOuterMeasure
        {c | PositiveSecondEvent c} = 1 := by
  rw [positiveSecondStoppedResampling_conditional, PMF.toOuterMeasure_map_apply]
  have hpre : (fun c : {c : Coloring positiveSecondModel // PositiveSecondEvent c} =>
      c.1) ⁻¹' {c | PositiveSecondEvent c} = Set.univ := by
    ext c
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact c.2
  rw [hpre, PMF.toOuterMeasure_apply_eq_one_iff]
  exact Set.subset_univ _

/-- The positive second loss has probability one after the actual stopped
resampling, with no scale-uniform or infinite-volume extrapolation. -/
theorem positiveSecondStoppedResampling_toOuterMeasure_secondLoss :
    (saturatedAdaptiveResamplingLaw positiveSecondObservationEmbedding
      positiveSecondStoppingBranch PositiveSecondEvent).toOuterMeasure
        {c | 0 < positiveSecondResampledSecondScaleLoss c} = 1 := by
  rw [positiveSecondStoppedResampling_conditional, PMF.toOuterMeasure_map_apply]
  have hpre : (fun c : {c : Coloring positiveSecondModel // PositiveSecondEvent c} =>
      c.1) ⁻¹' {c | 0 < positiveSecondResampledSecondScaleLoss c} = Set.univ := by
    ext c
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    rw [positiveSecondResampledSecondScaleLoss_of_event c.2]
    exact Nat.zero_lt_one
  rw [hpre, PMF.toOuterMeasure_apply_eq_one_iff]
  exact Set.subset_univ _

/-- The variant has strictly positive mass in the base colouring's actual
uniform stopped extension fibre.  In particular the retained trace is not a
frozen singleton with a vacuous resampling statement. -/
theorem positiveSecondVariant_fiber_mass_pos :
    0 < fiberResamplingLaw positiveSecondModel
      (positiveSecondObservationEmbedding false)
      (observedPattern positiveSecondModel (positiveSecondObservationEmbedding false)
        positiveSecondBaseColoring) positiveSecondVariantColoring := by
  have hobs : observedPattern positiveSecondModel (positiveSecondObservationEmbedding false)
      positiveSecondVariantColoring = observedPattern positiveSecondModel
        (positiveSecondObservationEmbedding false) positiveSecondBaseColoring := by
    apply Subtype.ext
    exact positiveSecond_two_extensions.2
  rw [fiberResamplingLaw_apply_observed_of, if_pos hobs]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- The stopping rule takes both values on the actual finite model. -/
theorem positiveSecondStoppingBranch_nonconstant :
    ∃ c d : Coloring positiveSecondModel,
      positiveSecondStoppingBranch c ≠ positiveSecondStoppingBranch d := by
  let alt : Coloring positiveSecondModel :=
    alternatingSquareLatticeColoring (diamond 8) (by decide : (0 : ZMod 3) ≠ 1)
  refine ⟨alt, positiveSecondBaseColoring, ?_⟩
  have ha : positiveSecondStoppingBranch alt = true := by
    simp [positiveSecondStoppingBranch, alt, positiveSecondProbe,
      alternatingSquareLatticeColoring, alternatingColor, EvenVertex, parity_simps]
  have hb : positiveSecondStoppingBranch positiveSecondBaseColoring = false := by
    simp only [positiveSecondStoppingBranch, decide_eq_false_iff_not]
    exact positiveSecondEvent_probe_ne_zero positiveSecondFiberWitness.2
  rw [ha, hb]
  decide

end
end SquareIce.RaySpinka
