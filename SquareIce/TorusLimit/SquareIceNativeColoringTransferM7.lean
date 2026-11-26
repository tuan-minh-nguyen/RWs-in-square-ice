import SquareIce.TorusLimit.ShiftedColoringLawM7
import SquareIce.TorusLimit.BalancedPlaneE1

/-!
# Native translation, colour symmetry and balanced-limit transfer

The raw lattice translation of a shifted ice colouring has the gauge formula
`(ω,s) ↦ (translate z ω, s + normalizedHeight ω z)`. In particular its second
coordinate is not constant on the fibres. This gauge preserves the independent
uniform fibre whenever the native law is stationary. Specialization to an
`E1.BalancedPlaneLimit` transfers its actual balanced full limit; no assertion
is made about the torus or both-zero-winding sequences.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Addition by a fixed colour, as an equivalence. -/
def colorAddEquiv (t : ZMod 3) : ZMod 3 ≃ ZMod 3 where
  toFun s := s + t
  invFun s := s - t
  left_inv s := by simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  right_inv s := by simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

lemma uniformShiftMeasure_map_add (t : ZMod 3) :
    Measure.map (fun s : ZMod 3 => s + t) uniformShiftMeasure = uniformShiftMeasure := by
  exact uniformPmfMeasure_map_equiv (colorAddEquiv t)

lemma measurePreserving_fiberShift_product (π : ProbabilityMeasure Environment) (t : ZMod 3) :
    MeasurePreserving (fiberShift (α := Environment) t)
      ((π : Measure Environment).prod uniformShiftMeasure)
      ((π : Measure Environment).prod uniformShiftMeasure) := by
  change MeasurePreserving (fun p : Environment × ZMod 3 => (id p.1, p.2 + t))
    ((π : Measure Environment).prod uniformShiftMeasure)
    ((π : Measure Environment).prod uniformShiftMeasure)
  apply MeasurePreserving.skew_product (g := fun (_ : Environment) (s : ZMod 3) => s + t)
    (μc := uniformShiftMeasure) (μd := uniformShiftMeasure)
    (MeasurePreserving.id (π : Measure Environment))
  · exact (Measurable.of_discrete :
      Measurable (fun p : ZMod 3 × ZMod 3 => p.1 + p.2)).comp
        (measurable_snd.prodMk measurable_const)
  · filter_upwards [] with ω
    exact uniformShiftMeasure_map_add t

/-- Every independently shifted native law is exactly invariant under global
colour translations. -/
theorem measurePreserving_colorTranslation_shiftedColoringLaw
    (π : ProbabilityMeasure Environment) (t : ZMod 3) :
    MeasurePreserving (colorTranslation t)
      (shiftedColoringLaw π : Measure ProperColoring) (shiftedColoringLaw π : Measure ProperColoring) := by
  refine ⟨measurable_colorTranslation t, ?_⟩
  change Measure.map (colorTranslation t)
    (Measure.map shiftedIceColoring ((π : Measure Environment).prod uniformShiftMeasure)) =
      Measure.map shiftedIceColoring ((π : Measure Environment).prod uniformShiftMeasure)
  rw [Measure.map_map (measurable_colorTranslation t) measurable_shiftedIceColoring]
  have hcomm : colorTranslation t ∘ shiftedIceColoring =
      shiftedIceColoring ∘ fiberShift (α := Environment) t := by
    funext p
    exact colorTranslation_shiftedIceColoring p t
  rw [hcomm, ← Measure.map_map measurable_shiftedIceColoring (measurable_fiberShift t)]
  rw [(measurePreserving_fiberShift_product π t).map_eq]

/-- Raw lattice translation on proper colourings (without subtracting a new
origin colour). -/
def nativeColorTranslate (z : Lattice) (c : ProperColoring) : ProperColoring where
  val v := c.1 (v + z)
  property v := by
    have he : east (v + z) = east v + z := by
      rcases v with ⟨a, b⟩
      rcases z with ⟨c, d⟩
      apply Prod.ext <;> simp [east] <;> abel
    have hn : north (v + z) = north v + z := by
      rcases v with ⟨a, b⟩
      rcases z with ⟨c, d⟩
      apply Prod.ext <;> simp [north] <;> abel
    constructor
    · change c.1 (east v + z) ≠ c.1 (v + z)
      rw [← he]
      exact (c.2 (v + z)).1
    · change c.1 (north v + z) ≠ c.1 (v + z)
      rw [← hn]
      exact (c.2 (v + z)).2

lemma measurable_nativeColorTranslate (z : Lattice) : Measurable (nativeColorTranslate z) := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro v
  exact (measurable_pi_apply (v + z)).comp measurable_subtype_coe

/-- The gauge transformation induced on ice plus independent colour by raw
lattice translation. -/
def squareIceGaugeTranslate (z : Lattice) (p : Environment × ZMod 3) :
    Environment × ZMod 3 :=
  (translate z p.1, p.2 + (normalizedHeightField p.1 z : ZMod 3))

lemma nativeColorTranslate_shiftedIceColoring (p : Environment × ZMod 3) (z : Lattice) :
    nativeColorTranslate z (shiftedIceColoring p) =
      shiftedIceColoring (squareIceGaugeTranslate z p) := by
  apply Subtype.ext
  funext v
  change (normalizedHeight p.1 (v + z) : ZMod 3) + p.2 =
    (normalizedHeight (translate z p.1) v : ZMod 3) +
      (p.2 + (normalizedHeight p.1 z : ZMod 3))
  rw [normalizedHeight_translate]
  push_cast
  abel

lemma measurable_squareIceGaugeTranslate (z : Lattice) :
    Measurable (squareIceGaugeTranslate z) := by
  apply (InfiniteVolume.measurable_translate z).comp measurable_fst |>.prodMk
  exact (Measurable.of_discrete :
    Measurable (fun p : ZMod 3 × ZMod 3 => p.1 + p.2)).comp
      (measurable_snd.prodMk
        (((continuous_of_discreteTopology :
          Continuous (fun n : ℤ => (n : ZMod 3))).measurable.comp
            ((measurable_pi_apply z).comp measurable_normalizedHeightField)).comp
              measurable_fst))

/-- The gauge transformation preserves ice times independent colour whenever
its base transformation is stationary. -/
theorem measurePreserving_squareIceGaugeTranslate (π : ProbabilityMeasure Environment)
    (z : Lattice) (hstat : MeasurePreserving (translate z)
      (π : Measure Environment) (π : Measure Environment)) :
    MeasurePreserving (squareIceGaugeTranslate z)
      ((π : Measure Environment).prod uniformShiftMeasure)
      ((π : Measure Environment).prod uniformShiftMeasure) := by
  change MeasurePreserving (fun p : Environment × ZMod 3 =>
      (translate z p.1, p.2 + (normalizedHeightField p.1 z : ZMod 3)))
    ((π : Measure Environment).prod uniformShiftMeasure)
    ((π : Measure Environment).prod uniformShiftMeasure)
  apply hstat.skew_product
    (g := fun (ω : Environment) (s : ZMod 3) =>
      s + (normalizedHeightField ω z : ZMod 3))
    (μc := uniformShiftMeasure) (μd := uniformShiftMeasure)
  · exact (Measurable.of_discrete :
      Measurable (fun p : ZMod 3 × ZMod 3 => p.1 + p.2)).comp
        (measurable_snd.prodMk
          (((continuous_of_discreteTopology :
            Continuous (fun n : ℤ => (n : ZMod 3))).measurable.comp
              ((measurable_pi_apply z).comp measurable_normalizedHeightField)).comp
                measurable_fst))
  · filter_upwards [] with ω
    exact uniformShiftMeasure_map_add (normalizedHeightField ω z : ZMod 3)

/-- Raw lattice translation is stationary for the independently shifted law
of every stationary native ice law. -/
theorem measurePreserving_nativeColorTranslate_shiftedColoringLaw
    (π : ProbabilityMeasure Environment) (z : Lattice)
    (hstat : MeasurePreserving (translate z)
      (π : Measure Environment) (π : Measure Environment)) :
    MeasurePreserving (nativeColorTranslate z)
      (shiftedColoringLaw π : Measure ProperColoring) (shiftedColoringLaw π : Measure ProperColoring) := by
  refine ⟨measurable_nativeColorTranslate z, ?_⟩
  change Measure.map (nativeColorTranslate z)
    (Measure.map shiftedIceColoring ((π : Measure Environment).prod uniformShiftMeasure)) =
      Measure.map shiftedIceColoring ((π : Measure Environment).prod uniformShiftMeasure)
  rw [Measure.map_map (measurable_nativeColorTranslate z) measurable_shiftedIceColoring]
  have hcomm : nativeColorTranslate z ∘ shiftedIceColoring =
      shiftedIceColoring ∘ squareIceGaugeTranslate z := by
    funext p
    exact nativeColorTranslate_shiftedIceColoring p z
  rw [hcomm, ← Measure.map_map measurable_shiftedIceColoring
    (measurable_squareIceGaugeTranslate z)]
  rw [(measurePreserving_squareIceGaugeTranslate π z hstat).map_eq]

private lemma continuous_zmod_add_comp {α : Type*} [TopologicalSpace α]
    {a b : α → ZMod 3} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => a x + b x) :=
  (continuous_of_discreteTopology :
    Continuous (fun p : ZMod 3 × ZMod 3 => p.1 + p.2)).comp (ha.prodMk hb)

lemma continuous_shiftProperColoring :
    Continuous (fun q : ProperColoring × ZMod 3 => shiftProperColoring q.1 q.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  exact continuous_zmod_add_comp
    (((continuous_apply v).comp continuous_subtype_val).comp continuous_fst) continuous_snd

lemma continuous_iceColoring : Continuous iceColoring := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  exact (continuous_of_discreteTopology :
    Continuous (fun z : ℤ => (z : ZMod 3))).comp (continuous_normalizedHeight_int v)

lemma continuous_shiftedIceColoring : Continuous shiftedIceColoring :=
  continuous_shiftProperColoring.comp (continuous_iceColoring.comp continuous_fst |>.prodMk
    continuous_snd)

/-- The independently shifted colouring map takes a weak limit of native ice
laws to the corresponding weak limit of colouring laws. -/
theorem tendsto_shiftedColoringLaw {ι : Type*} {F : Filter ι}
    (πs : ι → ProbabilityMeasure Environment) (π : ProbabilityMeasure Environment)
    (hlim : Tendsto πs F (𝓝 π)) :
    Tendsto (fun i => shiftedColoringLaw (πs i)) F (𝓝 (shiftedColoringLaw π)) := by
  have hc : Continuous (fun κ : ProbabilityMeasure Environment =>
      κ.prod uniformShiftProbability) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const)
  have hprod : Tendsto (fun i => (πs i).prod uniformShiftProbability) F
      (𝓝 (π.prod uniformShiftProbability)) := hc.continuousAt.tendsto.comp hlim
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun i => (πs i).prod uniformShiftProbability) (π.prod uniformShiftProbability)
    hprod continuous_shiftedIceColoring
  have heq (κ : ProbabilityMeasure Environment) : shiftedColoringLaw κ =
      (κ.prod uniformShiftProbability).map
        continuous_shiftedIceColoring.measurable.aemeasurable := by
    apply ProbabilityMeasure.toMeasure_injective
    rfl
  simp_rw [heq]
  exact hm

namespace E1

/-- Precise full-plane identification with the supplied balanced square-ice
limit: a shift-invariant Ray--Spinka candidate is the native law iff its
anchored ice marginal is the balanced limit. -/
theorem balanced_coloring_identification (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit)
    (μ : ProbabilityMeasure ProperColoring)
    (hshift : ∀ t : ZMod 3,
      Measure.map (colorTranslation t) (μ : Measure ProperColoring) = μ)
    (hanchored : anchoredEnvironmentLaw μ = E.law) :
    μ = shiftedColoringLaw E.law :=
  (eq_shiftedColoringLaw_iff hshift).2 hanchored

/-- The shifted balanced sequence converges to the native independently shifted
colouring law obtained from the same full balanced limit. -/
theorem balanced_shiftedColoring_tendsto (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit) :
    Tendsto (fun k => shiftedColoringLaw (balancedProbability k)) atTop
      (𝓝 (shiftedColoringLaw E.law)) :=
  tendsto_shiftedColoringLaw balancedProbability E.law E.limit

/-- Cylinder-level form of the identification. The hypothesis is precisely the
remaining comparison of anchored Ray--Spinka height cylinders with the balanced
square-ice cylinders; it is not a premise asserting the final colouring law. -/
theorem balanced_coloring_identification_of_height_cylinders
    (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit)
    (μ : ProbabilityMeasure ProperColoring)
    (hshift : ∀ t : ZMod 3,
      Measure.map (colorTranslation t) (μ : Measure ProperColoring) = μ)
    (hcyl : ∀ C ∈ finiteHeightCylinders,
      (anchoredEnvironmentLaw μ : Measure Environment).real C =
        (E.law : Measure Environment).real C) :
    μ = shiftedColoringLaw E.law := by
  apply balanced_coloring_identification E μ hshift
  exact probabilityMeasure_eq_of_finiteHeightCylinder_eq
    (anchoredEnvironmentLaw μ) E.law hcyl

/-- The shifted balanced sequence has at most one full weak limit, namely its
native independently shifted colouring law. -/
theorem balanced_shiftedColoringLaw_unique
    (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit)
    {ν : ProbabilityMeasure ProperColoring}
    (hlim : Tendsto (fun k => shiftedColoringLaw (balancedProbability k)) atTop (𝓝 ν)) :
    ν = shiftedColoringLaw E.law := by
  letI : SecondCountableTopology ProperColoring :=
    TopologicalSpace.secondCountableTopology_induced _ _ (Subtype.val : ProperColoring → _)
  letI : PseudoMetrizableSpace ProperColoring := inferInstance
  exact tendsto_nhds_unique hlim (balanced_shiftedColoring_tendsto E)

/-- Global colour-shift symmetry of the balanced limiting colouring law. -/
theorem measurePreserving_balanced_colorTranslation
    (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit) (t : ZMod 3) :
    MeasurePreserving (colorTranslation t)
      (shiftedColoringLaw E.law : Measure ProperColoring)
      (shiftedColoringLaw E.law : Measure ProperColoring) :=
  measurePreserving_colorTranslation_shiftedColoringLaw E.law t

/-- Native lattice-translation symmetry of the same balanced limiting law. -/
theorem measurePreserving_balanced_nativeColorTranslate
    (E : SquareIce.TorusLimit.E1.BalancedPlaneLimit) (z : Lattice) :
    MeasurePreserving (nativeColorTranslate z)
      (shiftedColoringLaw E.law : Measure ProperColoring)
      (shiftedColoringLaw E.law : Measure ProperColoring) := by
  exact measurePreserving_nativeColorTranslate_shiftedColoringLaw E.law z
    (E.model.stationary z)

end E1

end

end SquareIce.TorusLimit.M7
