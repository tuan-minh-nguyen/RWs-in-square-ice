import SquareIce.TorusLimit.FullPlaneColoringIdentificationM7

/-!
# Independent colour fibre and native law identification

A probability law on a product with `ZMod 3`, invariant under translations of
its second coordinate, is necessarily the product of its first marginal and
the uniform law. Transport through `coloringIceMeasurableEquiv` therefore
identifies every globally colour-shift-invariant proper-colouring law as its
anchored square-ice height law with an independent uniform colour.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Uniform independent colour. -/
noncomputable def uniformShiftMeasure : Measure (ZMod 3) :=
  (PMF.uniformOfFintype (ZMod 3)).toMeasure

instance uniformShiftMeasure_isProbability : IsProbabilityMeasure uniformShiftMeasure := by
  unfold uniformShiftMeasure
  infer_instance

/-- Uniform independent colour as a probability measure. -/
noncomputable def uniformShiftProbability : ProbabilityMeasure (ZMod 3) :=
  ⟨uniformShiftMeasure, inferInstance⟩

@[simp] lemma uniformShiftProbability_toMeasure :
    (uniformShiftProbability : Measure (ZMod 3)) = uniformShiftMeasure := rfl

open scoped Classical in
lemma uniformShiftMeasure_apply (T : Set (ZMod 3)) :
    uniformShiftMeasure T = (Fintype.card T : ℝ≥0∞) / 3 := by
  exact PMF.toMeasure_uniformOfFintype_apply T MeasurableSet.of_discrete

/-- Translation of only the colour coordinate. -/
def fiberShift {α : Type*} (t : ZMod 3) (p : α × ZMod 3) : α × ZMod 3 :=
  (p.1, p.2 + t)

lemma measurable_fiberShift {α : Type*} [MeasurableSpace α] (t : ZMod 3) :
    Measurable (fiberShift (α := α) t) := by
  apply measurable_fst.prodMk
  exact (Measurable.of_discrete :
    Measurable (fun p : ZMod 3 × ZMod 3 => p.1 + p.2)).comp
      (measurable_snd.prodMk measurable_const)

private lemma fiberShift_preimage_rectangle {α : Type*} (A : Set α)
    (g t : ZMod 3) :
    fiberShift (α := α) t ⁻¹' (A ×ˢ ({g + t} : Set (ZMod 3))) =
      A ×ˢ ({g} : Set (ZMod 3)) := by
  ext ⟨a, b⟩
  simp [fiberShift]

private lemma sum_fiber_rectangle {α : Type*} [MeasurableSpace α]
    (ν : Measure (α × ZMod 3)) (A : Set α) (hA : MeasurableSet A)
    (T : Finset (ZMod 3)) :
    (∑ g ∈ T, ν (A ×ˢ ({g} : Set (ZMod 3)))) = ν (A ×ˢ (↑T : Set (ZMod 3))) := by
  have hTm : MeasurableSet (↑T : Set (ZMod 3)) := T.finite_toSet.measurableSet
  have hfT : MeasurableSet ((Prod.snd : α × ZMod 3 → ZMod 3) ⁻¹' (↑T : Set (ZMod 3))) :=
    hTm.preimage measurable_snd
  have hf (g : ZMod 3) : MeasurableSet ((Prod.snd : α × ZMod 3 → ZMod 3) ⁻¹' ({g} : Set (ZMod 3))) :=
    (measurableSet_singleton g).preimage measurable_snd
  have hs := sum_measure_preimage_singleton
    (μ := ν.restrict (A ×ˢ (Set.univ : Set (ZMod 3)))) T
    (f := Prod.snd) (fun g _ => hf g)
  simp only [Measure.restrict_apply hfT, Measure.restrict_apply (hf _)] at hs
  have hTinter : Prod.snd ⁻¹' (↑T : Set (ZMod 3)) ∩
      (A ×ˢ (Set.univ : Set (ZMod 3))) = A ×ˢ (↑T : Set (ZMod 3)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ,
      and_true]
    tauto
  have hg (g : ZMod 3) : Prod.snd ⁻¹' ({g} : Set (ZMod 3)) ∩
      (A ×ˢ (Set.univ : Set (ZMod 3))) = A ×ˢ ({g} : Set (ZMod 3)) := by
    ext ⟨a, b⟩
    simp [and_comm]
  rw [hTinter] at hs
  simp only [hg] at hs
  exact hs

/-- A probability law invariant under shifts of a `ZMod 3` product coordinate
is the product of its other marginal and the uniform colour law. -/
theorem eq_prod_uniformShift_of_fiberShift_invariant
    {α : Type*} [MeasurableSpace α] (ν : ProbabilityMeasure (α × ZMod 3))
    (hshift : ∀ t : ZMod 3,
      Measure.map (fiberShift (α := α) t) (ν : Measure (α × ZMod 3)) = ν) :
    (ν : Measure (α × ZMod 3)) =
      (Measure.map Prod.fst (ν : Measure (α × ZMod 3))).prod uniformShiftMeasure := by
  classical
  symm
  apply Measure.prod_eq
  intro A T hA hT
  have hfiber (g t : ZMod 3) :
      (ν : Measure (α × ZMod 3)) (A ×ˢ ({g} : Set (ZMod 3))) =
        (ν : Measure (α × ZMod 3)) (A ×ˢ ({g + t} : Set (ZMod 3))) := by
    have hm := congrArg (fun ρ : Measure (α × ZMod 3) =>
      ρ (A ×ˢ ({g + t} : Set (ZMod 3)))) (hshift t)
    rw [Measure.map_apply (measurable_fiberShift t)
      (hA.prod MeasurableSet.of_discrete), fiberShift_preimage_rectangle] at hm
    exact hm
  have heq (g : ZMod 3) :
      (ν : Measure (α × ZMod 3)) (A ×ˢ ({g} : Set (ZMod 3))) =
        (ν : Measure (α × ZMod 3)) (A ×ˢ ({0} : Set (ZMod 3))) := by
    simpa using (hfiber 0 g).symm
  have hsum := sum_fiber_rectangle (ν : Measure (α × ZMod 3)) A hA Finset.univ
  simp only [Finset.coe_univ, Set.prod_univ] at hsum
  have hfst : Measure.map Prod.fst (ν : Measure (α × ZMod 3)) A =
      (ν : Measure (α × ZMod 3)) (Prod.fst ⁻¹' A) :=
    Measure.map_apply measurable_fst hA
  simp_rw [heq] at hsum
  have hcard : (∑ _g : ZMod 3,
      (ν : Measure (α × ZMod 3)) (A ×ˢ ({0} : Set (ZMod 3)))) =
      3 * (ν : Measure (α × ZMod 3)) (A ×ˢ ({0} : Set (ZMod 3))) := by
    simp [Finset.sum_const, mul_comm]
  rw [hcard, ← hfst] at hsum
  have hzero :
      (ν : Measure (α × ZMod 3)) (A ×ˢ ({0} : Set (ZMod 3))) =
        Measure.map Prod.fst (ν : Measure (α × ZMod 3)) A / 3 := by
    apply (ENNReal.eq_div_iff (by norm_num) (by norm_num)).2
    exact hsum
  have hsingle (g : ZMod 3) :
      (ν : Measure (α × ZMod 3)) (A ×ˢ ({g} : Set (ZMod 3))) =
        Measure.map Prod.fst (ν : Measure (α × ZMod 3)) A / 3 := by
    rw [heq g, hzero]
  let S : Finset (ZMod 3) := T.toFinset
  have hTS : (↑S : Set (ZMod 3)) = T := by simp [S]
  have hsumT := sum_fiber_rectangle (ν : Measure (α × ZMod 3)) A hA S
  rw [hTS] at hsumT
  simp_rw [hsingle] at hsumT
  rw [← hsumT]
  rw [uniformShiftMeasure_apply]
  have hcardS : (Fintype.card T : ℝ≥0∞) = S.card := by simp [S]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← hcardS]
  simp only [div_eq_mul_inv]
  ac_rfl

@[simp] lemma coloringIceMeasurableEquiv_apply (p : Environment × ZMod 3) :
    coloringIceMeasurableEquiv p = shiftedIceColoring p := rfl

/-- Global addition of one colour on proper colourings. -/
def colorTranslation (t : ZMod 3) (c : ProperColoring) : ProperColoring :=
  shiftProperColoring c t

lemma measurable_colorTranslation (t : ZMod 3) : Measurable (colorTranslation t) :=
  measurable_shiftProperColoring.comp (measurable_id.prodMk measurable_const)

/-- The colouring law induced by a native square-ice law and an independent
uniform shift. -/
noncomputable def shiftedColoringLaw (π : ProbabilityMeasure Environment) :
    ProbabilityMeasure ProperColoring :=
  (π.prod uniformShiftProbability).map coloringIceMeasurableEquiv.measurable.aemeasurable

@[simp] lemma shiftedColoringLaw_toMeasure (π : ProbabilityMeasure Environment) :
    (shiftedColoringLaw π : Measure ProperColoring) =
      Measure.map shiftedIceColoring ((π : Measure Environment).prod uniformShiftMeasure) := rfl

/-- The full disintegration of a proper-colouring law into its anchored ice
configuration and its colour at the origin. -/
noncomputable def disintegratedColoringLaw (μ : ProbabilityMeasure ProperColoring) :
    ProbabilityMeasure (Environment × ZMod 3) :=
  μ.map coloringIceMeasurableEquiv.symm.measurable.aemeasurable

@[simp] lemma disintegratedColoringLaw_toMeasure (μ : ProbabilityMeasure ProperColoring) :
    (disintegratedColoringLaw μ : Measure (Environment × ZMod 3)) =
      Measure.map coloringIceMeasurableEquiv.symm (μ : Measure ProperColoring) := rfl

/-- Only the anchored native ice marginal of a proper-colouring law. -/
noncomputable def anchoredEnvironmentLaw (μ : ProbabilityMeasure ProperColoring) :
    ProbabilityMeasure Environment :=
  μ.map measurable_environmentOfColoring.aemeasurable

@[simp] lemma anchoredEnvironmentLaw_toMeasure (μ : ProbabilityMeasure ProperColoring) :
    (anchoredEnvironmentLaw μ : Measure Environment) =
      Measure.map environmentOfColoring (μ : Measure ProperColoring) := rfl

lemma map_fst_disintegratedColoringLaw (μ : ProbabilityMeasure ProperColoring) :
    Measure.map Prod.fst (disintegratedColoringLaw μ : Measure (Environment × ZMod 3)) =
      (anchoredEnvironmentLaw μ : Measure Environment) := by
  change Measure.map Prod.fst (Measure.map coloringIceMeasurableEquiv.symm
    (μ : Measure ProperColoring)) = Measure.map environmentOfColoring μ
  rw [Measure.map_map measurable_fst coloringIceMeasurableEquiv.symm.measurable]
  rfl

lemma colorTranslation_shiftedIceColoring (p : Environment × ZMod 3) (t : ZMod 3) :
    colorTranslation t (shiftedIceColoring p) = shiftedIceColoring (fiberShift t p) := by
  apply Subtype.ext
  funext v
  simp [colorTranslation, shiftedIceColoring, shiftProperColoring, fiberShift, add_assoc]

lemma disintegrated_colorTranslation (c : ProperColoring) (t : ZMod 3) :
    coloringIceMeasurableEquiv.symm (colorTranslation t c) =
      fiberShift t (coloringIceMeasurableEquiv.symm c) := by
  apply coloringIceMeasurableEquiv.injective
  rw [coloringIceMeasurableEquiv.apply_symm_apply]
  simp only [coloringIceMeasurableEquiv_apply]
  calc
    colorTranslation t c = colorTranslation t
        (shiftedIceColoring (coloringIceMeasurableEquiv.symm c)) := by
      rw [show shiftedIceColoring (coloringIceMeasurableEquiv.symm c) = c from
        coloringIceMeasurableEquiv.apply_symm_apply c]
    _ = shiftedIceColoring (fiberShift t (coloringIceMeasurableEquiv.symm c)) :=
      colorTranslation_shiftedIceColoring (coloringIceMeasurableEquiv.symm c) t

lemma map_fiberShift_disintegratedColoringLaw (μ : ProbabilityMeasure ProperColoring)
    (hshift : ∀ t : ZMod 3,
      Measure.map (colorTranslation t) (μ : Measure ProperColoring) = μ) (t : ZMod 3) :
    Measure.map (fiberShift (α := Environment) t)
      (disintegratedColoringLaw μ : Measure (Environment × ZMod 3)) =
        (disintegratedColoringLaw μ : Measure (Environment × ZMod 3)) := by
  change Measure.map (fiberShift (α := Environment) t)
    (Measure.map coloringIceMeasurableEquiv.symm (μ : Measure ProperColoring)) =
      Measure.map coloringIceMeasurableEquiv.symm μ
  have hc := congrArg (fun ρ : Measure ProperColoring =>
    Measure.map coloringIceMeasurableEquiv.symm ρ) (hshift t)
  rw [Measure.map_map coloringIceMeasurableEquiv.symm.measurable
    (measurable_colorTranslation t)] at hc
  have heq : coloringIceMeasurableEquiv.symm ∘ colorTranslation t =
      fiberShift (α := Environment) t ∘ coloringIceMeasurableEquiv.symm := by
    funext c
    exact disintegrated_colorTranslation c t
  rw [heq] at hc
  rw [Measure.map_map (measurable_fiberShift t)
    coloringIceMeasurableEquiv.symm.measurable]
  exact hc

/-- Canonical independent-shift decomposition of every proper-colouring law
invariant under all three global colour translations. -/
theorem shiftedColoringLaw_anchoredEnvironmentLaw (μ : ProbabilityMeasure ProperColoring)
    (hshift : ∀ t : ZMod 3,
      Measure.map (colorTranslation t) (μ : Measure ProperColoring) = μ) :
    shiftedColoringLaw (anchoredEnvironmentLaw μ) = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map coloringIceMeasurableEquiv
    ((anchoredEnvironmentLaw μ : Measure Environment).prod uniformShiftMeasure) = μ
  rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
  calc
    (anchoredEnvironmentLaw μ : Measure Environment).prod uniformShiftMeasure =
        (Measure.map Prod.fst (disintegratedColoringLaw μ :
          Measure (Environment × ZMod 3))).prod uniformShiftMeasure := by
            rw [map_fst_disintegratedColoringLaw]
    _ = (disintegratedColoringLaw μ : Measure (Environment × ZMod 3)) :=
      (eq_prod_uniformShift_of_fiberShift_invariant (disintegratedColoringLaw μ)
        (map_fiberShift_disintegratedColoringLaw μ hshift)).symm

/-- Anchoring the independently shifted native law recovers exactly its
original square-ice law. -/
theorem anchoredEnvironmentLaw_shiftedColoringLaw (π : ProbabilityMeasure Environment) :
    anchoredEnvironmentLaw (shiftedColoringLaw π) = π := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map environmentOfColoring
    (Measure.map shiftedIceColoring ((π : Measure Environment).prod uniformShiftMeasure)) = π
  rw [Measure.map_map measurable_environmentOfColoring measurable_shiftedIceColoring]
  have heq : environmentOfColoring ∘ shiftedIceColoring =
      (Prod.fst : Environment × ZMod 3 → Environment) := by
    funext p
    exact environmentOfColoring_shiftedIceColoring p
  rw [heq, Measure.map_fst_prod]
  simp

theorem shiftedColoringLaw_injective : Function.Injective shiftedColoringLaw := by
  intro π ν h
  have ha := congrArg anchoredEnvironmentLaw h
  simpa only [anchoredEnvironmentLaw_shiftedColoringLaw] using ha

/-- The precise identification criterion: under global colour-shift invariance,
two proper-colouring laws agree exactly when their anchored native ice laws do. -/
theorem eq_of_anchoredEnvironmentLaw_eq
    {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : ∀ t : ZMod 3, Measure.map (colorTranslation t) (μ : Measure ProperColoring) = μ)
    (hν : ∀ t : ZMod 3, Measure.map (colorTranslation t) (ν : Measure ProperColoring) = ν)
    (h : anchoredEnvironmentLaw μ = anchoredEnvironmentLaw ν) : μ = ν := by
  rw [← shiftedColoringLaw_anchoredEnvironmentLaw μ hμ,
    ← shiftedColoringLaw_anchoredEnvironmentLaw ν hν, h]

/-- Law of the extra colour at the origin. -/
noncomputable def originColorLaw (μ : ProbabilityMeasure ProperColoring) :
    ProbabilityMeasure (ZMod 3) :=
  μ.map (((measurable_pi_apply 0).comp measurable_subtype_coe).aemeasurable)

/-- The origin colour of an independently shifted native law is exactly the
uniform colour law, with no dependence on the base environment. -/
theorem originColorLaw_shiftedColoringLaw (π : ProbabilityMeasure Environment) :
    originColorLaw (shiftedColoringLaw π) = uniformShiftProbability := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun c : ProperColoring => c.1 0)
    (Measure.map shiftedIceColoring ((π : Measure Environment).prod uniformShiftMeasure)) =
      uniformShiftMeasure
  have horigin : Measurable (fun c : ProperColoring => c.1 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  rw [Measure.map_map horigin measurable_shiftedIceColoring]
  have heq : (fun c : ProperColoring => c.1 0) ∘ shiftedIceColoring =
      (Prod.snd : Environment × ZMod 3 → ZMod 3) := by
    funext p
    simp [shiftedIceColoring, shiftProperColoring, iceColoring, normalizedHeightField]
  rw [heq, Measure.map_snd_prod]
  simp

/-- Shift invariance forces the origin colour to be uniform; the stronger
independence of the complete height field is
`shiftedColoringLaw_anchoredEnvironmentLaw`. -/
theorem originColorLaw_eq_uniform (μ : ProbabilityMeasure ProperColoring)
    (hshift : ∀ t : ZMod 3,
      Measure.map (colorTranslation t) (μ : Measure ProperColoring) = μ) :
    originColorLaw μ = uniformShiftProbability := by
  rw [← shiftedColoringLaw_anchoredEnvironmentLaw μ hshift,
    originColorLaw_shiftedColoringLaw]

/-- A shift-invariant proper-colouring law is identified with a prescribed
native ice law precisely by equality of their anchored ice marginal. -/
theorem eq_shiftedColoringLaw_iff {μ : ProbabilityMeasure ProperColoring}
    {π : ProbabilityMeasure Environment}
    (hμ : ∀ t : ZMod 3, Measure.map (colorTranslation t) (μ : Measure ProperColoring) = μ) :
    μ = shiftedColoringLaw π ↔ anchoredEnvironmentLaw μ = π := by
  constructor
  · intro h
    rw [h, anchoredEnvironmentLaw_shiftedColoringLaw]
  · intro h
    rw [← shiftedColoringLaw_anchoredEnvironmentLaw μ hμ, h]

end

end SquareIce.TorusLimit.M7
