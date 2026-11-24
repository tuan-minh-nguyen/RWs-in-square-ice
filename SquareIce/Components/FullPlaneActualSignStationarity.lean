import SquareIce.Components.FullPlaneConditionalSigns
import SquareIce.Components.AEPhaseSwitchedActualBand
import SquareIce.Components.ActualBandMeasurability
import SquareIce.Components.BoundedActualBand

/-!
# Actual full-plane component signs and translation covariance

This file couples a supplied stationary full-plane square-ice environment law
to the projective conditional fair-sign law from `FullPlaneConditionalSigns`.
The geometry is the literal `AEActualBandData` finite-component geometry; no
replacement geometry or new full-plane Gibbs law is introduced.

Even translation of a normalized component potential produces an explicit
`evenSpin` gauge.  We flip every auxiliary sign by that same gauge.  The
resulting skew product preserves the environment/sign law and identifies the
shifted-seed radius cutoff with the original cutoff at the translated face.
Every cutoff uses an explicit finite good event and `componentPotentialOrZero`.
`B.finiteComponent_ae` proves the whole finite cylinder good almost surely.
The almost-everywhere DKKLM good law remains an input, and no DCHLRR variance
bound is supplied. This avoids the vacuous all-environment `ActualBandData`
promise, which is refuted by `InfiniteComponentWitness.actualBandData_no_index`.
-/

set_option linter.unusedSectionVars false

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

namespace SquareIce
namespace Components

noncomputable section

/-- The Boolean action of an integer gauge: `+1` fixes a sign and every other
value reverses it.  In the geometric application the gauge is `±1`. -/
def boolGauge (g : ℤ) (b : Bool) : Bool := if g = 1 then b else !b

/-- Apply one common gauge to every component sign. -/
def signGauge {ι : Type*} (g : ℤ) (ε : ι → Bool) : ι → Bool :=
  fun i => boolGauge g (ε i)

@[simp] lemma boolGauge_one (b : Bool) : boolGauge 1 b = b := by
  simp [boolGauge]

@[simp] lemma boolGauge_neg_one (b : Bool) : boolGauge (-1) b = !b := by
  simp [boolGauge]

lemma spin_boolGauge {g : ℤ} (hg : g = 1 ∨ g = -1) (b : Bool) :
    ComponentSigns.spin (boolGauge g b) = (g : ℝ) * ComponentSigns.spin b := by
  rcases hg with rfl | rfl
  · simp
  · cases b <;> norm_num [boolGauge, ComponentSigns.spin]

/-- Fair Boolean signs are invariant under coordinatewise negation. -/
theorem fairSignMeasure_map_not :
    Measure.map (fun b : Bool => !b) fairSignMeasure = fairSignMeasure := by
  unfold fairSignMeasure
  rw [← uniformPMF_toMeasure_eq_uniformOn Bool,
    PMF.toMeasure_map (fun b : Bool => !b) (PMF.uniformOfFintype Bool)
      (measurable_of_finite _)]
  congr 1
  apply PMF.ext
  intro b
  cases b <;>
    simp [PMF.map_apply, PMF.uniformOfFintype_apply]

/-- Any fixed common gauge preserves the fair one-coordinate law. -/
theorem fairSignMeasure_map_boolGauge (g : ℤ) :
    Measure.map (boolGauge g) fairSignMeasure = fairSignMeasure := by
  by_cases hg : g = 1
  · unfold boolGauge
    simp only [hg, if_true]
    exact Measure.map_id
  · unfold boolGauge
    simp only [hg, if_false]
    exact fairSignMeasure_map_not

/-- Any fixed common gauge preserves the arbitrary-index projective sign law. -/
theorem fullSignMeasure_map_signGauge {ι : Type*} (g : ℤ) :
    Measure.map (signGauge (ι := ι) g) (fullSignMeasure ι) = fullSignMeasure ι := by
  unfold signGauge fullSignMeasure
  rw [Measure.infinitePi_map_pi (fun _ : ι => fairSignMeasure)
    (f := fun _ : ι => boolGauge g) (fun _ => measurable_of_finite _)]
  simp only [fairSignMeasure_map_boolGauge]

lemma measurable_boolGauge (g : ℤ) : Measurable (boolGauge g) :=
  measurable_of_finite _

lemma measurable_signGauge {ι : Type*} (g : ℤ) : Measurable (signGauge (ι := ι) g) := by
  exact measurable_pi_lambda _ (fun i => (measurable_boolGauge g).comp (measurable_pi_apply i))

end
end Components
end SquareIce

namespace SquareIce
namespace ComponentBandBridge

open Components ComponentTranslation InfiniteVolume
open SquareIce.Components

noncomputable section

/-- The actual even-spin gauge is an arrow-cylinder observable. -/
lemma measurable_evenSpin_normalizedHeight (z : Lattice) :
    Measurable (fun ω : Environment => evenSpin (normalizedHeight ω) z) := by
  exact (measurable_of_countable (fun h : ℤ => signPow (h / 2))).comp
    (measurable_normalizedHeight z)

/-- Environment times arbitrary-index conditional signs. -/
noncomputable def environmentJointMeasure (D : StationaryModel) (ι : Type*) :
    Measure (Environment × (ι → Bool)) := D.π.prod (fullSignMeasure ι)

instance (D : StationaryModel) (ι : Type*) :
    IsProbabilityMeasure (environmentJointMeasure D ι) := by
  unfold environmentJointMeasure
  infer_instance

/-- Environment translation coupled to the common gauge on all auxiliary signs. -/
def gaugeJointTranslate {ι : Type*} (z : Lattice) :
    Environment × (ι → Bool) → Environment × (ι → Bool) :=
  fun a => (translate z a.1,
    signGauge (evenSpin (normalizedHeight a.1) z) a.2)

lemma measurable_signGauge_join {ι : Type*} (z : Lattice) :
    Measurable (Function.uncurry (fun (ω : Environment) (ε : ι → Bool) =>
      signGauge (evenSpin (normalizedHeight ω) z) ε)) := by
  apply measurable_pi_lambda
  intro i
  let hg : Measurable (fun a : Environment × (ι → Bool) =>
      evenSpin (normalizedHeight a.1) z) :=
    (measurable_evenSpin_normalizedHeight z).comp measurable_fst
  let he : Measurable (fun a : Environment × (ι → Bool) => a.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  change Measurable (fun a : Environment × (ι → Bool) =>
    boolGauge (evenSpin (normalizedHeight a.1) z) (a.2 i))
  unfold boolGauge
  exact Measurable.ite (measurableSet_eq_fun hg measurable_const) he
    ((measurable_of_finite (fun b : Bool => !b)).comp he)

/-- The actual gauge-coupled translation preserves every supplied stationary
full-plane environment law times the projective fair-sign law. -/
theorem measurePreserving_gaugeJointTranslate (D : StationaryModel) {ι : Type*}
    (z : Lattice) :
    MeasurePreserving (gaugeJointTranslate (ι := ι) z)
      (environmentJointMeasure D ι) (environmentJointMeasure D ι) := by
  apply (D.stationary z).skew_product
    (measurable_signGauge_join (ι := ι) z)
  exact ae_of_all _ (fun ω => fullSignMeasure_map_signGauge
    (ι := ι) (evenSpin (normalizedHeight ω) z))

/-- The finite-sign coordinate marginal on the same actual environment law. -/
noncomputable def environmentCylinderMeasure (D : StationaryModel) {ι : Type*}
    (s : Finset ι) : Measure (Environment × (s → Bool)) :=
  D.π.prod (finiteSignMeasure s)

instance (D : StationaryModel) {ι : Type*} (s : Finset ι) :
    IsProbabilityMeasure (environmentCylinderMeasure D s) := by
  unfold environmentCylinderMeasure
  infer_instance

/-- The actual environment/sign law restricts to the corresponding cylinder. -/
theorem map_restrict_environmentJointMeasure (D : StationaryModel) {ι : Type*}
    (s : Finset ι) :
    Measure.map (fun z : Environment × (ι → Bool) => (z.1, s.restrict z.2))
      (environmentJointMeasure D ι) = environmentCylinderMeasure D s := by
  have h := Measure.map_prod_map D.π (fullSignMeasure ι)
    measurable_id (measurable_restrict s)
  rw [Measure.map_id, fullSignMeasure_map_restrict] at h
  change Measure.map (Prod.map id s.restrict)
    (D.π.prod (fullSignMeasure ι)) = D.π.prod (finiteSignMeasure s)
  exact h.symm

namespace AEActualBandData

variable {D : StationaryModel} {ι : Type*} [DecidableEq ι]
  (B : AEActualBandData D ι)

/-- Retain a component exactly on an explicit finite-component event on which
its literal dual radius is at most `L`. Infinite components are not given a
fictitious finite radius and contribute nothing. -/
def IsCutoffActiveAt (i : ι) (L : ℝ) (ω : Environment) : Prop :=
  ∃ hC : FiniteComponentAt (B.seed i) ω,
    dualRadius (normalizedHeight ω) (B.seed i) hC ≤ L

lemma measurableSet_isCutoffActiveAt (i : ι) (L : ℝ) :
    MeasurableSet {ω | B.IsCutoffActiveAt i L ω} := by
  have heq : {ω | B.IsCutoffActiveAt i L ω} =
      {ω | FiniteComponentAt (B.seed i) ω} \
        {ω | FiniteRadiusGtAt (B.seed i) L ω} := by
    ext ω
    constructor
    · rintro ⟨hC, hr⟩
      refine ⟨hC, ?_⟩
      rintro ⟨hC', hL⟩
      exact (not_lt_of_ge hr) hL
    · rintro ⟨hC, hn⟩
      refine ⟨hC, le_of_not_gt fun hL => hn ⟨hC, hL⟩⟩
  rw [heq]
  exact (measurableSet_finiteComponentAt (B.seed i)).diff
    (measurableSet_finiteRadiusGtAt (B.seed i) L)

/-- Every finite component cylinder is good almost surely under the supplied
DKKLM good-law input `B.finiteComponent_ae`. -/
def GoodCylinder (s : Finset ι) (ω : Environment) : Prop :=
  ∀ c : s, FiniteComponentAt (B.seed c.1) ω

theorem ae_goodCylinder (s : Finset ι) :
    ∀ᵐ ω ∂D.π, B.GoodCylinder s ω := by
  apply ae_all_iff.mpr
  intro c
  exact B.finiteComponent_ae c.1

/-- The actual finite-cylinder geometry on a good environment. Unlike the old
all-environment `ActualBandData`, this takes finiteness only at the displayed
environment and is therefore compatible with the infinite-component witness. -/
noncomputable def finiteGeometry (s : Finset ι) {ω : Environment}
    (hgood : B.GoodCylinder s ω) : Geometry s (ℝ × ℝ) Lattice where
  toAmbient := integerToPlane
  potential c := componentPotential (normalizedHeight ω) (B.seed c.1) (hgood c)
  fill c := planeFill (normalizedHeight ω) (B.seed c.1) (hgood c)
  interior c := planeFill (normalizedHeight ω) (B.seed c.1) (hgood c)
  boundarySign _ := 1
  boundarySign_values _ := Or.inl rfl
  fill_bounded c := planeFill_bounded (normalizedHeight ω) (B.seed c.1) (hgood c)

@[simp] lemma finiteGeometry_radius (s : Finset ι) {ω : Environment}
    (hgood : B.GoodCylinder s ω) (c : s) :
    (B.finiteGeometry s hgood).radius c =
      dualRadius (normalizedHeight ω) (B.seed c.1) (hgood c) := rfl

/-- Components retained by the explicit finite good event. -/
noncomputable def cutoffComponents (s : Finset ι) (L : ℝ) (ω : Environment) :
    Finset s := by
  classical
  exact Finset.univ.filter fun c : s => B.IsCutoffActiveAt c.1 L ω

@[simp] lemma mem_cutoffComponents (s : Finset ι) (L : ℝ) (ω : Environment)
    {c : s} : c ∈ B.cutoffComponents s L ω ↔ B.IsCutoffActiveAt c.1 L ω := by
  classical
  simp [cutoffComponents]

lemma finiteGeometry_cutoffComponents (s : Finset ι) {ω : Environment}
    (hgood : B.GoodCylinder s ω) (L : ℝ) :
    (B.finiteGeometry s hgood).cutoffComponents L = B.cutoffComponents s L ω := by
  classical
  apply Finset.ext
  intro c
  rw [Geometry.mem_cutoffComponents, B.mem_cutoffComponents,
    B.finiteGeometry_radius]
  constructor
  · intro hr
    exact ⟨hgood c, hr⟩
  · rintro ⟨hC, hr⟩
    exact hr

/-- Literal signed cutoff on the actual finite-component event, with
`componentPotentialOrZero` as the explicit zero extension off that event. -/
noncomputable def cylinderCutoff (s : Finset ι) (L : ℝ) (x : Lattice) :
    Environment × (s → Bool) → ℝ :=
  fun z => ComponentSigns.band (B.cutoffComponents s L z.1)
    (fun c => (componentPotentialOrZero (normalizedHeight z.1)
      (B.seed c.1) x : ℝ)) z.2

/-- The same random variable lifted to arbitrary-index auxiliary signs. -/
noncomputable def restrictedCutoff (s : Finset ι) (L : ℝ) (x : Lattice) :
    Environment × (ι → Bool) → ℝ :=
  fun z => B.cylinderCutoff s L x (z.1, s.restrict z.2)

/-- The exact finite component energy of the same retained event. -/
noncomputable def cutoffEnergy (s : Finset ι) (L : ℝ) (x : Lattice)
    (ω : Environment) : ℝ :=
  ∑ c ∈ B.cutoffComponents s L ω,
    (componentPotentialOrZero (normalizedHeight ω) (B.seed c.1) x : ℝ) ^ 2

/-- On a good cylinder the new random variable is exactly the literal finite
geometry cutoff, not a surrogate model. -/
theorem cylinderCutoff_eq_finiteGeometry (s : Finset ι) {ω : Environment}
    (hgood : B.GoodCylinder s ω) (L : ℝ) (x : Lattice) (ε : s → Bool) :
    B.cylinderCutoff s L x (ω, ε) =
      (B.finiteGeometry s hgood).cutoff L x ε := by
  classical
  unfold cylinderCutoff Geometry.cutoff
  rw [B.finiteGeometry_cutoffComponents s hgood L]
  apply Finset.sum_congr rfl
  intro c _hc
  change (componentPotentialOrZero (normalizedHeight ω) (B.seed c.1) x : ℝ) *
      ComponentSigns.spin (ε c) =
    (componentPotential (normalizedHeight ω) (B.seed c.1) (hgood c) x : ℝ) *
      ComponentSigns.spin (ε c)
  rw [componentPotentialOrZero_of_finite (hgood c)]

/-- On the same good event the exact retained energy is the literal finite
geometry component energy. -/
theorem cutoffEnergy_eq_finiteGeometry (s : Finset ι) {ω : Environment}
    (hgood : B.GoodCylinder s ω) (L : ℝ) (x : Lattice) :
    B.cutoffEnergy s L x ω =
      ∑ c ∈ (B.finiteGeometry s hgood).cutoffComponents L,
        ((B.finiteGeometry s hgood).potential c x : ℝ) ^ 2 := by
  classical
  unfold cutoffEnergy
  rw [B.finiteGeometry_cutoffComponents s hgood L]
  apply Finset.sum_congr rfl
  intro c _hc
  rw [componentPotentialOrZero_of_finite (hgood c)]
  rfl

lemma measurableSet_mem_cutoffComponents (s : Finset ι) (L : ℝ) (c : s) :
    MeasurableSet {ω | c ∈ B.cutoffComponents s L ω} := by
  simpa only [B.mem_cutoffComponents] using
    B.measurableSet_isCutoffActiveAt c.1 L

/-- Expand the random cutoff as one fixed finite sum with an explicit good-event
membership condition. -/
lemma cylinderCutoff_eq_sum (s : Finset ι) (L : ℝ) (x : Lattice)
    (z : Environment × (s → Bool)) :
    B.cylinderCutoff s L x z = ∑ c : s,
      if c ∈ B.cutoffComponents s L z.1 then
        (componentPotentialOrZero (normalizedHeight z.1) (B.seed c.1) x : ℝ) *
          ComponentSigns.spin (z.2 c)
      else 0 := by
  classical
  unfold cylinderCutoff ComponentSigns.band
  rw [Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr (Finset.subset_univ _)]

lemma measurable_cylinderCutoff (s : Finset ι) (L : ℝ) (x : Lattice) :
    Measurable (B.cylinderCutoff s L x) := by
  classical
  change Measurable (fun z => B.cylinderCutoff s L x z)
  simp only [B.cylinderCutoff_eq_sum]
  apply Finset.measurable_sum
  intro c _hc
  have hc : MeasurableSet {z : Environment × (s → Bool) |
      c ∈ B.cutoffComponents s L z.1} :=
    (B.measurableSet_mem_cutoffComponents s L c).preimage measurable_fst
  apply Measurable.ite hc
  · have hp : Measurable (fun z : Environment × (s → Bool) =>
        (componentPotentialOrZero (normalizedHeight z.1) (B.seed c.1) x : ℝ)) := by
      exact Int.cast_continuous.measurable.comp
        ((measurable_componentPotentialOrZero (B.seed c.1) x).comp measurable_fst)
    have he : Measurable (fun z : Environment × (s → Bool) => z.2 c) :=
      (measurable_pi_apply c).comp measurable_snd
    exact hp.mul ((measurable_of_finite
      (fun b : Bool => ComponentSigns.spin b)).comp he)
  · exact measurable_const

lemma measurable_restrictedCutoff (s : Finset ι) (L : ℝ) (x : Lattice) :
    Measurable (B.restrictedCutoff s L x) := by
  exact (B.measurable_cylinderCutoff s L x).comp (by fun_prop)

/-- Uniform scalar bound at the original radius `L`. -/
noncomputable def cutoffBound (_B : AEActualBandData D ι) (s : Finset ι) (L : ℝ) : ℝ :=
  (s.card : ℝ) * |L|

lemma cutoffBound_nonneg (s : Finset ι) (L : ℝ) : 0 ≤ B.cutoffBound s L := by
  unfold cutoffBound
  positivity

lemma abs_cylinderCutoff_le (s : Finset ι) (L : ℝ) (x : Lattice)
    (z : Environment × (s → Bool)) :
    |B.cylinderCutoff s L x z| ≤ B.cutoffBound s L := by
  classical
  change |∑ c ∈ B.cutoffComponents s L z.1,
    (componentPotentialOrZero (normalizedHeight z.1) (B.seed c.1) x : ℝ) *
      ComponentSigns.spin (z.2 c)| ≤ B.cutoffBound s L
  calc
    _ ≤ ∑ c ∈ B.cutoffComponents s L z.1,
        |(componentPotentialOrZero (normalizedHeight z.1) (B.seed c.1) x : ℝ) *
          ComponentSigns.spin (z.2 c)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c ∈ B.cutoffComponents s L z.1,
        |(componentPotentialOrZero (normalizedHeight z.1) (B.seed c.1) x : ℝ)| := by
      apply Finset.sum_congr rfl
      intro c _hc
      rw [abs_mul, ComponentSigns.spin_abs, mul_one]
    _ ≤ ∑ _c ∈ B.cutoffComponents s L z.1, |L| := by
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨hC, hL⟩ := (B.mem_cutoffComponents s L z.1).mp hc
      rw [componentPotentialOrZero_of_finite hC]
      calc
        _ ≤ dualRadius (normalizedHeight z.1) (B.seed c.1) hC :=
          abs_componentPotential_le_dualRadius _ _ _ _
        _ ≤ L := hL
        _ ≤ |L| := le_abs_self L
    _ = (B.cutoffComponents s L z.1).card * |L| := by
      simp [nsmul_eq_mul]
    _ ≤ B.cutoffBound s L := by
      unfold cutoffBound
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg L)
      have hc : (B.cutoffComponents s L z.1).card ≤ s.card := by
        simpa only [Finset.card_univ, Fintype.card_coe] using
          Finset.card_le_card (Finset.subset_univ (B.cutoffComponents s L z.1))
      exact_mod_cast hc

lemma abs_restrictedCutoff_le (s : Finset ι) (L : ℝ) (x : Lattice)
    (z : Environment × (ι → Bool)) :
    |B.restrictedCutoff s L x z| ≤ B.cutoffBound s L :=
  B.abs_cylinderCutoff_le s L x (z.1, s.restrict z.2)

lemma norm_cylinderCutoff_le (s : Finset ι) (L : ℝ) (x : Lattice)
    (z : Environment × (s → Bool)) :
    ‖B.cylinderCutoff s L x z‖ ≤ B.cutoffBound s L := by
  simpa only [Real.norm_eq_abs] using B.abs_cylinderCutoff_le s L x z

lemma norm_restrictedCutoff_le (s : Finset ι) (L : ℝ) (x : Lattice)
    (z : Environment × (ι → Bool)) :
    ‖B.restrictedCutoff s L x z‖ ≤ B.cutoffBound s L := by
  simpa only [Real.norm_eq_abs] using B.abs_restrictedCutoff_le s L x z

lemma integrable_cylinderCutoff (s : Finset ι) (L : ℝ) (x : Lattice) :
    Integrable (B.cylinderCutoff s L x) (environmentCylinderMeasure D s) := by
  exact Integrable.of_bound (B.measurable_cylinderCutoff s L x).aestronglyMeasurable
    (B.cutoffBound s L) (ae_of_all _ (B.norm_cylinderCutoff_le s L x))

lemma integrable_restrictedCutoff (s : Finset ι) (L : ℝ) (x : Lattice) :
    Integrable (B.restrictedCutoff s L x) (environmentJointMeasure D ι) := by
  exact Integrable.of_bound (B.measurable_restrictedCutoff s L x).aestronglyMeasurable
    (B.cutoffBound s L) (ae_of_all _ (B.norm_restrictedCutoff_le s L x))

lemma integrable_cylinderCutoff_sq (s : Finset ι) (L : ℝ) (x : Lattice) :
    Integrable (fun z => (B.cylinderCutoff s L x z) ^ 2)
      (environmentCylinderMeasure D s) := by
  have h := B.integrable_cylinderCutoff s L x
  simpa only [pow_two] using h.bdd_mul (B.measurable_cylinderCutoff s L x).aestronglyMeasurable
    (ae_of_all _ (B.norm_cylinderCutoff_le s L x))

lemma integrable_restrictedCutoff_sq (s : Finset ι) (L : ℝ) (x : Lattice) :
    Integrable (fun z => (B.restrictedCutoff s L x z) ^ 2)
      (environmentJointMeasure D ι) := by
  have h := B.integrable_restrictedCutoff s L x
  simpa only [pow_two] using h.bdd_mul
    (B.measurable_restrictedCutoff s L x).aestronglyMeasurable
    (ae_of_all _ (B.norm_restrictedCutoff_le s L x))

/-- Conditional fair-sign centering holds at every environment, including any
infinite-component environment where the retained set is empty. -/
theorem expect_cylinderCutoff (s : Finset ι) (L : ℝ) (x : Lattice)
    (ω : Environment) :
    (𝔼 ε : s → Bool, B.cylinderCutoff s L x (ω, ε)) = 0 := by
  unfold cylinderCutoff
  exact ComponentSigns.expect_band_zero (B.cutoffComponents s L ω)
    (fun c : s => (componentPotentialOrZero (normalizedHeight ω) (B.seed c.1) x : ℝ))

/-- Exact conditional second moment on every realization of the good/retained
component event. -/
theorem expect_cylinderCutoff_sq (s : Finset ι) (L : ℝ) (x : Lattice)
    (ω : Environment) :
    (𝔼 ε : s → Bool, (B.cylinderCutoff s L x (ω, ε)) ^ 2) =
      B.cutoffEnergy s L x ω := by
  classical
  simpa only [cylinderCutoff, cutoffEnergy, pow_two, Finset.inter_self] using
    ComponentSigns.expect_band_mul (B.cutoffComponents s L ω)
      (B.cutoffComponents s L ω)
      (fun c => (componentPotentialOrZero (normalizedHeight ω) (B.seed c.1) x : ℝ))
      (fun c => (componentPotentialOrZero (normalizedHeight ω) (B.seed c.1) x : ℝ))

/-- The actual full-law cutoff mean vanishes. -/
theorem integral_restrictedCutoff (s : Finset ι) (L : ℝ) (x : Lattice) :
    (∫ z, B.restrictedCutoff s L x z ∂environmentJointMeasure D ι) = 0 := by
  have hrestrict : Measurable (fun z : Environment × (ι → Bool) =>
      (z.1, s.restrict z.2)) := by fun_prop
  calc
    _ = ∫ w, B.cylinderCutoff s L x w ∂environmentCylinderMeasure D s := by
      rw [← map_restrict_environmentJointMeasure D s]
      exact (integral_map hrestrict.aemeasurable
        (B.measurable_cylinderCutoff s L x).aestronglyMeasurable).symm
    _ = ∫ ω, ∫ ε, B.cylinderCutoff s L x (ω, ε) ∂finiteSignMeasure s ∂D.π := by
      exact integral_prod _ (B.integrable_cylinderCutoff s L x)
    _ = 0 := by
      simp_rw [integral_finiteSignMeasure]
      apply integral_eq_zero_of_ae
      exact ae_of_all _ (fun ω => by
        simpa only [Pi.zero_apply] using B.expect_cylinderCutoff s L x ω)

/-- Exact joint second moment under the supplied full-plane good law. -/
theorem integral_restrictedCutoff_sq (s : Finset ι) (L : ℝ) (x : Lattice) :
    (∫ z, (B.restrictedCutoff s L x z) ^ 2 ∂environmentJointMeasure D ι) =
      ∫ ω, B.cutoffEnergy s L x ω ∂D.π := by
  have hrestrict : Measurable (fun z : Environment × (ι → Bool) =>
      (z.1, s.restrict z.2)) := by fun_prop
  calc
    _ = ∫ w, (B.cylinderCutoff s L x w) ^ 2 ∂environmentCylinderMeasure D s := by
      rw [← map_restrict_environmentJointMeasure D s]
      exact (integral_map hrestrict.aemeasurable
        ((B.measurable_cylinderCutoff s L x).pow_const 2).aestronglyMeasurable).symm
    _ = ∫ ω, ∫ ε, (B.cylinderCutoff s L x (ω, ε)) ^ 2
        ∂finiteSignMeasure s ∂D.π := by
      exact integral_prod _ (B.integrable_cylinderCutoff_sq s L x)
    _ = _ := by
      simp_rw [integral_finiteSignMeasure]
      apply integral_congr_ae
      exact ae_of_all _ (B.expect_cylinderCutoff_sq s L x)

/-- Literal probabilistic cutoff variance on the non-vacuous almost-everywhere
actual component model. -/
theorem variance_restrictedCutoff (s : Finset ι) (L : ℝ) (x : Lattice) :
    variance (B.restrictedCutoff s L x) (environmentJointMeasure D ι) =
      ∫ ω, B.cutoffEnergy s L x ω ∂D.π := by
  rw [variance_of_integral_eq_zero
    (B.measurable_restrictedCutoff s L x).aemeasurable
    (B.integral_restrictedCutoff s L x), B.integral_restrictedCutoff_sq]

/-- The good-event identification also holds almost surely with the actual
finiteness proof carried explicitly at each environment. -/
theorem ae_cylinderCutoff_eq_finiteGeometry (s : Finset ι) (L : ℝ) (x : Lattice) :
    ∀ᵐ ω ∂D.π, ∃ hgood : B.GoodCylinder s ω, ∀ ε : s → Bool,
      B.cylinderCutoff s L x (ω, ε) =
        (B.finiteGeometry s hgood).cutoff L x ε := by
  filter_upwards [B.ae_goodCylinder s] with ω hgood
  exact ⟨hgood, fun ε => B.cylinderCutoff_eq_finiteGeometry s hgood L x ε⟩

/-- Almost surely the exact retained energy is the literal finite geometry
component energy; no all-environment finiteness premise is hidden here. -/
theorem ae_cutoffEnergy_eq_finiteGeometry (s : Finset ι) (L : ℝ) (x : Lattice) :
    ∀ᵐ ω ∂D.π, ∃ hgood : B.GoodCylinder s ω, B.cutoffEnergy s L x ω =
      ∑ c ∈ (B.finiteGeometry s hgood).cutoffComponents L,
        ((B.finiteGeometry s hgood).potential c x : ℝ) ^ 2 := by
  filter_upwards [B.ae_goodCylinder s] with ω hgood
  exact ⟨hgood, B.cutoffEnergy_eq_finiteGeometry s hgood L x⟩

/-- The zero-on-infinite potential has exact even-translation covariance. -/
lemma componentPotentialOrZero_normalizedHeight_translate_of_even
    (ω : Environment) {z : Lattice} (hz : EvenFace z) (seed x : Lattice) :
    componentPotentialOrZero (normalizedHeight (translate z ω)) seed x =
      evenSpin (normalizedHeight ω) z *
        componentPotentialOrZero (normalizedHeight ω) (seed + z) (x + z) := by
  by_cases hC : FiniteComponentAt (seed + z) ω
  · have hCt : FiniteComponentAt seed (translate z ω) :=
      (finiteComponentAt_translate_iff ω hz seed).mpr hC
    rw [componentPotentialOrZero_of_finite hCt,
      componentPotentialOrZero_of_finite hC]
    exact componentPotential_normalizedHeight_translate ω hz seed hC hCt x
  · have hCt : ¬ FiniteComponentAt seed (translate z ω) := fun ht =>
      hC ((finiteComponentAt_translate_iff ω hz seed).mp ht)
    rw [componentPotentialOrZero_of_infinite hCt,
      componentPotentialOrZero_of_infinite hC, mul_zero]

/-- Retained finite components correspond exactly under shifted seeds and even
translation, including at environments where either side is infinite. -/
theorem isCutoffActiveAt_shiftedSeeds_translate_iff (i : ι) (L : ℝ)
    (z : Lattice) (hz : EvenFace z) (ω : Environment) :
    (B.shiftedSeeds z hz).IsCutoffActiveAt i L (translate z ω) ↔
      B.IsCutoffActiveAt i L ω := by
  let seed0 := B.seed i - z
  change (∃ hCt : FiniteComponentAt seed0 (translate z ω),
      dualRadius (normalizedHeight (translate z ω)) seed0 hCt ≤ L) ↔
    ∃ hC : FiniteComponentAt (B.seed i) ω,
      dualRadius (normalizedHeight ω) (B.seed i) hC ≤ L
  constructor
  · rintro ⟨hCt, hr⟩
    have hC0 : FiniteComponentAt (seed0 + z) ω :=
      (finiteComponentAt_translate_iff ω hz seed0).mp hCt
    have hC : FiniteComponentAt (B.seed i) ω := by
      simpa only [seed0, sub_add_cancel] using hC0
    have hr0 := dualRadius_normalizedHeight_translate ω hz seed0 hC0 hCt
    have heq : dualRadius (normalizedHeight (translate z ω)) seed0 hCt =
        dualRadius (normalizedHeight ω) (B.seed i) hC := by
      simpa only [seed0, sub_add_cancel] using hr0
    exact ⟨hC, by rwa [heq] at hr⟩
  · rintro ⟨hC, hr⟩
    have hC0 : FiniteComponentAt (seed0 + z) ω := by
      simpa only [seed0, sub_add_cancel] using hC
    have hCt : FiniteComponentAt seed0 (translate z ω) :=
      (finiteComponentAt_translate_iff ω hz seed0).mpr hC0
    have hr0 := dualRadius_normalizedHeight_translate ω hz seed0 hC0 hCt
    have heq : dualRadius (normalizedHeight (translate z ω)) seed0 hCt =
        dualRadius (normalizedHeight ω) (B.seed i) hC := by
      simpa only [seed0, sub_add_cancel] using hr0
    exact ⟨hCt, by rwa [heq]⟩

/-- The retained component finsets themselves agree after shifted-seed even
translation. -/
theorem cutoffComponents_shiftedSeeds_translate (s : Finset ι) (L : ℝ)
    (z : Lattice) (hz : EvenFace z) (ω : Environment) :
    (B.shiftedSeeds z hz).cutoffComponents s L (translate z ω) =
      B.cutoffComponents s L ω := by
  classical
  apply Finset.ext
  intro c
  rw [B.mem_cutoffComponents, (B.shiftedSeeds z hz).mem_cutoffComponents]
  exact B.isCutoffActiveAt_shiftedSeeds_translate_iff c.1 L z hz ω

/-- Exact pointwise cutoff covariance for the actual almost-everywhere model,
retaining zero-on-infinite fallback and the gauge on auxiliary signs. -/
theorem restrictedCutoff_gaugeJointTranslate (s : Finset ι) (L : ℝ)
    (z : Lattice) (hz : EvenFace z) (x : Lattice) (a : Environment × (ι → Bool)) :
    (B.shiftedSeeds z hz).restrictedCutoff s L x (gaugeJointTranslate z a) =
      B.restrictedCutoff s L (x + z) a := by
  classical
  rcases a with ⟨ω, ε⟩
  let g := evenSpin (normalizedHeight ω) z
  have hg : g = 1 ∨ g = -1 := evenSpin_eq_or (normalizedHeight ω) z
  change ∑ c ∈ (B.shiftedSeeds z hz).cutoffComponents s L (translate z ω),
      (componentPotentialOrZero (normalizedHeight (translate z ω))
        ((B.shiftedSeeds z hz).seed c.1) x : ℝ) *
        ComponentSigns.spin (boolGauge g (ε c.1)) =
    ∑ c ∈ B.cutoffComponents s L ω,
      (componentPotentialOrZero (normalizedHeight ω) (B.seed c.1) (x + z) : ℝ) *
        ComponentSigns.spin (ε c.1)
  rw [B.cutoffComponents_shiftedSeeds_translate s L z hz ω]
  apply Finset.sum_congr rfl
  intro c _hc
  rw [spin_boolGauge hg]
  have hp := componentPotentialOrZero_normalizedHeight_translate_of_even
    ω hz (B.seed c.1 - z) x
  have hp' : componentPotentialOrZero (normalizedHeight (translate z ω))
      ((B.shiftedSeeds z hz).seed c.1) x =
      g * componentPotentialOrZero (normalizedHeight ω) (B.seed c.1) (x + z) := by
    simpa only [shiftedSeeds_seed, sub_add_cancel, g] using hp
  rw [hp']
  have hg2Z : g * g = 1 := by
    rcases hg with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  have hg2 : (g : ℝ) * (g : ℝ) = 1 := by exact_mod_cast hg2Z
  push_cast
  let P : ℝ := (componentPotentialOrZero (normalizedHeight ω) (B.seed c.1)
    (x + z) : ℝ)
  let S : ℝ := ComponentSigns.spin (ε c.1)
  change ((g : ℝ) * P) * ((g : ℝ) * S) = P * S
  calc
    ((g : ℝ) * P) * ((g : ℝ) * S) = ((g : ℝ) * (g : ℝ)) * (P * S) := by ring
    _ = P * S := by rw [hg2, one_mul]

/-- Identical cutoff laws under the actual full-plane gauge-coupled translation. -/
theorem identDistrib_restrictedCutoff_shiftedSeeds (s : Finset ι) (L : ℝ)
    (z : Lattice) (hz : EvenFace z) (x : Lattice) :
    IdentDistrib ((B.shiftedSeeds z hz).restrictedCutoff s L x)
      (B.restrictedCutoff s L (x + z))
      (environmentJointMeasure D ι) (environmentJointMeasure D ι) := by
  let μ := environmentJointMeasure D ι
  let T := gaugeJointTranslate (ι := ι) z
  let F := (B.shiftedSeeds z hz).restrictedCutoff s L x
  let G := B.restrictedCutoff s L (x + z)
  have hT : MeasurePreserving T μ μ := measurePreserving_gaugeJointTranslate D z
  refine ⟨(B.shiftedSeeds z hz).measurable_restrictedCutoff s L x |>.aemeasurable,
    B.measurable_restrictedCutoff s L (x + z) |>.aemeasurable, ?_⟩
  calc
    Measure.map F μ = Measure.map F (Measure.map T μ) := by rw [hT.map_eq]
    _ = Measure.map (F ∘ T) μ :=
      Measure.map_map ((B.shiftedSeeds z hz).measurable_restrictedCutoff s L x) hT.measurable
    _ = Measure.map G μ := by
      apply congrArg (fun H : Environment × (ι → Bool) → ℝ => Measure.map H μ)
      funext a
      exact B.restrictedCutoff_gaugeJointTranslate s L z hz x a

/-- Exact stationarity of the literal physical cutoff variance on the actual
almost-everywhere finite-component model. -/
theorem variance_restrictedCutoff_shiftedSeeds (s : Finset ι) (L : ℝ)
    (z : Lattice) (hz : EvenFace z) (x : Lattice) :
    variance ((B.shiftedSeeds z hz).restrictedCutoff s L x)
        (environmentJointMeasure D ι) =
      variance (B.restrictedCutoff s L (x + z)) (environmentJointMeasure D ι) :=
  (B.identDistrib_restrictedCutoff_shiftedSeeds s L z hz x).variance_eq

end AEActualBandData
end
end ComponentBandBridge
end SquareIce
