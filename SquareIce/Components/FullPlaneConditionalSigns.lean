import SquareIce.Components.PhysicalCutoffVariance
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn

/-!
# Projective conditional signs over an arbitrary component family

`PhysicalCutoffVariance` uses a finite type of components.  This module keeps
exactly the same geometry marginal and conditional fair signs, but allows an
arbitrary component index type.  The infinite product is supplied by Mathlib's
proved `Measure.infinitePi`; its finite-coordinate restrictions are the genuine
projective family of component laws.  In particular, this is not an independent
geometry/sign model replacing square ice: the geometry fields and their weights
are unchanged.

The result is a conditional-sign/full-cylinder interface.  It does not supply
the full-plane DKKLM geometry law, local finiteness of component families,
stationarity of that geometry, height-variance convergence, or DCHLRR bounds.
-/

set_option linter.unusedSectionVars false

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory

namespace SquareIce.Components

noncomputable section

variable {ι A V Ω : Type*}

/-- One unbiased Boolean coordinate. -/
noncomputable def fairSignMeasure : Measure Bool :=
  ProbabilityTheory.uniformOn Set.univ

instance : IsProbabilityMeasure fairSignMeasure := by
  unfold fairSignMeasure
  infer_instance

/-- Fair independent signs on an arbitrary, possibly infinite, component
family.  Measurable sets are the usual product cylinders. -/
noncomputable def fullSignMeasure (ι : Type*) : Measure (ι → Bool) :=
  Measure.infinitePi (fun _ : ι => fairSignMeasure)

instance (ι : Type*) : IsProbabilityMeasure (fullSignMeasure ι) := by
  unfold fullSignMeasure
  infer_instance

/-- The finite-coordinate sign law, with the ordinary finite-product sigma
algebra. -/
noncomputable def finiteSignMeasure (κ : Type*) [Fintype κ] :
    Measure (κ → Bool) :=
  Measure.pi (fun _ : κ => fairSignMeasure)

instance (κ : Type*) [Fintype κ] : IsProbabilityMeasure (finiteSignMeasure κ) := by
  unfold finiteSignMeasure
  infer_instance

/-- The infinite fair-sign process restricts to the finite fair-sign product. -/
theorem fullSignMeasure_map_restrict (s : Finset ι) :
    Measure.map s.restrict (fullSignMeasure ι) = finiteSignMeasure s := by
  exact Measure.infinitePi_map_restrict (fun _ : ι => fairSignMeasure)

/-- Counting-uniform and `uniformOfFintype` measures agree on a finite discrete
measurable space. -/
lemma uniformPMF_toMeasure_eq_uniformOn (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    (PMF.uniformOfFintype α).toMeasure = uniformOn Set.univ := by
  classical
  ext s hs
  rw [PMF.toMeasure_uniformOfFintype_apply s hs, uniformOn_univ,
    Measure.count_apply_finite s (Set.toFinite s),
    Set.fintypeCard_eq_ncard s,
    Set.ncard_eq_toFinset_card s (Set.toFinite s)]

/-- The finite product of fair Boolean coordinates is precisely the uniform law
on all sign functions used by `FiniteGeometryLaw.expect`. -/
theorem finiteSignMeasure_eq_uniformPMF (κ : Type*) [Fintype κ] [DecidableEq κ] :
    finiteSignMeasure κ = (PMF.uniformOfFintype (κ → Bool)).toMeasure := by
  rw [uniformPMF_toMeasure_eq_uniformOn]
  unfold finiteSignMeasure fairSignMeasure
  rw [← uniformOn_pi, Set.pi_univ]

/-- Bochner integration in a finite coordinate cylinder is the finite uniform
expectation from the cutoff modules. -/
theorem integral_finiteSignMeasure (κ : Type*) [Fintype κ] [DecidableEq κ]
    (f : (κ → Bool) → ℝ) :
    (∫ ε, f ε ∂finiteSignMeasure κ) = (𝔼 ε : κ → Bool, f ε) := by
  rw [finiteSignMeasure_eq_uniformPMF, PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  rw [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ε hε
  ring

namespace Geometry

variable [PseudoMetricSpace A]

/-- Restrict every component-dependent field of a geometry to a finite set of
component indices.  The vertex/ambient geometry and potentials are not changed. -/
def reindex (G : Geometry ι A V) (s : Finset ι) : Geometry s A V where
  toAmbient := G.toAmbient
  potential c := G.potential c.1
  fill c := G.fill c.1
  interior c := G.interior c.1
  boundarySign c := G.boundarySign c.1
  boundarySign_values c := G.boundarySign_values c.1
  fill_bounded c := G.fill_bounded c.1

@[simp] lemma reindex_toAmbient (G : Geometry ι A V) (s : Finset ι) :
    (G.reindex s).toAmbient = G.toAmbient := rfl

@[simp] lemma reindex_potential (G : Geometry ι A V) (s : Finset ι)
    (c : s) (x : V) : (G.reindex s).potential c x = G.potential c.1 x := rfl

@[simp] lemma reindex_radius (G : Geometry ι A V) (s : Finset ι) (c : s) :
    (G.reindex s).radius c = G.radius c.1 := rfl

/-- Planar support is preserved by simply forgetting component indices. -/
lemma reindex_support (G : Geometry ι A V) (s : Finset ι)
    (P : PlanarSupportInput G) : PlanarSupportInput (G.reindex s) where
  mem_fill hx := P.mem_fill hx
  mem_interior hx := P.mem_interior hx

end Geometry

namespace FiniteGeometryLaw

variable [PseudoMetricSpace A] {Ω : Type*} [Fintype Ω]

/-- Restrict the component indices of a finite geometry law while retaining the
same geometry sample space and all of its weights. -/
def restrictComponents (Λ : FiniteGeometryLaw ι A V Ω) (s : Finset ι) :
    FiniteGeometryLaw s A V Ω where
  geometry ω := (Λ.geometry ω).reindex s
  weight := Λ.weight
  weight_nonneg := Λ.weight_nonneg
  weight_sum := Λ.weight_sum
  support ω := (Λ.geometry ω).reindex_support s (Λ.support ω)

/-- The fixed finite geometry marginal, independently of the sign index set. -/
noncomputable def geometryPMF (Λ : FiniteGeometryLaw ι A V Ω) : PMF Ω :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (Λ.weight ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => Λ.weight_nonneg ω),
      Λ.weight_sum, ENNReal.ofReal_one])

local instance : MeasurableSpace Ω := ⊤

lemma integral_geometryPMF (Λ : FiniteGeometryLaw ι A V Ω) (f : Ω → ℝ) :
    (∫ ω, f ω ∂Λ.geometryPMF.toMeasure) = ∑ ω, Λ.weight ω * f ω := by
  rw [geometryPMF, PMF.integral_eq_sum]
  simp only [PMF.ofFintype_apply, ENNReal.toReal_ofReal (Λ.weight_nonneg _),
    smul_eq_mul]

/-- Geometry times the full conditional sign process.  No full-plane geometry
existence is asserted by this definition: `Λ` remains an explicit supplied
finite geometry marginal on the chosen global component index type. -/
noncomputable def fullJointMeasure (Λ : FiniteGeometryLaw ι A V Ω) :
    Measure (Ω × (ι → Bool)) :=
  Λ.geometryPMF.toMeasure.prod (fullSignMeasure ι)

instance (Λ : FiniteGeometryLaw ι A V Ω) :
    IsProbabilityMeasure Λ.fullJointMeasure := by
  unfold fullJointMeasure geometryPMF
  infer_instance

/-- The standard finite-cylinder joint law under the same geometry marginal. -/
noncomputable def cylinderJointMeasure (Λ : FiniteGeometryLaw ι A V Ω)
    (s : Finset ι) : Measure (Ω × (s → Bool)) :=
  Λ.geometryPMF.toMeasure.prod (finiteSignMeasure s)

instance (Λ : FiniteGeometryLaw ι A V Ω) (s : Finset ι) :
    IsProbabilityMeasure (Λ.cylinderJointMeasure s) := by
  unfold cylinderJointMeasure geometryPMF
  infer_instance

/-- Exact projectivity of the global geometry/conditional-sign law. -/
theorem map_restrict_fullJointMeasure (Λ : FiniteGeometryLaw ι A V Ω)
    (s : Finset ι) :
    Measure.map (fun z : Ω × (ι → Bool) => (z.1, s.restrict z.2))
      Λ.fullJointMeasure = Λ.cylinderJointMeasure s := by
  have h := Measure.map_prod_map Λ.geometryPMF.toMeasure (fullSignMeasure ι)
    measurable_id (measurable_restrict s)
  rw [Measure.map_id, fullSignMeasure_map_restrict] at h
  change Measure.map (Prod.map id s.restrict)
    (Λ.geometryPMF.toMeasure.prod (fullSignMeasure ι)) =
      Λ.geometryPMF.toMeasure.prod (finiteSignMeasure s)
  exact h.symm

variable [DecidableEq ι]

/-- Integration over a cylinder joint law is the original weighted finite
geometry/sign expectation on the restricted components. -/
theorem integral_cylinderJointMeasure (Λ : FiniteGeometryLaw ι A V Ω)
    (s : Finset ι) (f : Ω × (s → Bool) → ℝ) :
    (∫ z, f z ∂Λ.cylinderJointMeasure s) =
      (Λ.restrictComponents s).expect (fun ω ε => f (ω, ε)) := by
  classical
  rw [cylinderJointMeasure, integral_prod _ Integrable.of_finite]
  simp_rw [integral_finiteSignMeasure]
  rw [integral_geometryPMF]
  rfl

/-- Exact integration formula for every finite-cylinder observable of the full
conditional-sign law. -/
theorem integral_fullJointMeasure_restrict (Λ : FiniteGeometryLaw ι A V Ω)
    (s : Finset ι) (f : Ω × (s → Bool) → ℝ) :
    (∫ z : Ω × (ι → Bool), f (z.1, s.restrict z.2) ∂Λ.fullJointMeasure) =
      (Λ.restrictComponents s).expect (fun ω ε => f (ω, ε)) := by
  classical
  have hmeas : Measurable (fun z : Ω × (ι → Bool) => (z.1, s.restrict z.2)) := by
    fun_prop
  calc
    _ = ∫ z, f z ∂Λ.cylinderJointMeasure s := by
      rw [← Λ.map_restrict_fullJointMeasure s]
      exact (integral_map hmeas.aemeasurable
        (measurable_of_finite f).aestronglyMeasurable).symm
    _ = _ := Λ.integral_cylinderJointMeasure s f

/-- Lift an observable on a finite-coordinate rectangle to the full joint
sample space without modifying the geometry coordinate. -/
def cylinderLift {s : Finset ι} (F : Ω × (s → Bool) → ℝ) :
    Ω × (ι → Bool) → ℝ := fun z => F (z.1, s.restrict z.2)

lemma measurable_cylinderLift {s : Finset ι} (F : Ω × (s → Bool) → ℝ) :
    Measurable (cylinderLift (Ω := Ω) F) := by
  have hF : Measurable F := measurable_of_finite F
  have hmeas : Measurable (fun z : Ω × (ι → Bool) => (z.1, s.restrict z.2)) := by
    fun_prop
  exact hF.comp hmeas

lemma integral_cylinderLift (Λ : FiniteGeometryLaw ι A V Ω)
    {s : Finset ι} (F : Ω × (s → Bool) → ℝ) :
    (∫ z, cylinderLift F z ∂Λ.fullJointMeasure) =
      (Λ.restrictComponents s).expect (fun ω ε => F (ω, ε)) := by
  exact Λ.integral_fullJointMeasure_restrict s F

/-- The physical radius cutoff evaluated on the `s`-coordinate rectangle of
the arbitrary-index joint law. -/
noncomputable def restrictedCutoff (Λ : FiniteGeometryLaw ι A V Ω)
    (s : Finset ι) (L : ℝ) (x : V) : Ω × (ι → Bool) → ℝ :=
  cylinderLift (fun z : Ω × (s → Bool) =>
    ((Λ.restrictComponents s).geometry z.1).cutoff L x z.2)

/-- A physical signed radius band on the `s`-coordinate rectangle. -/
noncomputable def restrictedSignedField (Λ : FiniteGeometryLaw ι A V Ω)
    (s : Finset ι) (I : Set ℝ) (x : V) : Ω × (ι → Bool) → ℝ :=
  cylinderLift (fun z : Ω × (s → Bool) =>
    ((Λ.restrictComponents s).geometry z.1).signedField I x z.2)

lemma measurable_restrictedCutoff (Λ : FiniteGeometryLaw ι A V Ω)
    (s : Finset ι) (L : ℝ) (x : V) : Measurable (Λ.restrictedCutoff s L x) := by
  unfold restrictedCutoff
  apply measurable_cylinderLift

lemma measurable_restrictedSignedField (Λ : FiniteGeometryLaw ι A V Ω)
    (s : Finset ι) (I : Set ℝ) (x : V) :
    Measurable (Λ.restrictedSignedField s I x) := by
  unfold restrictedSignedField
  apply measurable_cylinderLift

/-- Every finite-cylinder cutoff remains centered under the full sign process. -/
theorem integral_restrictedCutoff (Λ : FiniteGeometryLaw ι A V Ω)
    (s : Finset ι) (L : ℝ) (x : V) :
    (∫ z, Λ.restrictedCutoff s L x z ∂Λ.fullJointMeasure) = 0 := by
  unfold restrictedCutoff
  rw [Λ.integral_cylinderLift]
  unfold FiniteGeometryLaw.expect
  apply Finset.sum_eq_zero
  intro ω hω
  rw [((Λ.restrictComponents s).geometry ω).expect_cutoff_zero, mul_zero]

/-- Every finite-cylinder signed radius band is centered as well. -/
theorem integral_restrictedSignedField (Λ : FiniteGeometryLaw ι A V Ω)
    (s : Finset ι) (I : Set ℝ) (x : V) :
    (∫ z, Λ.restrictedSignedField s I x z ∂Λ.fullJointMeasure) = 0 := by
  unfold restrictedSignedField
  rw [Λ.integral_cylinderLift]
  unfold FiniteGeometryLaw.expect
  apply Finset.sum_eq_zero
  intro ω hω
  rw [((Λ.restrictComponents s).geometry ω).expect_signedField_zero, mul_zero]

/-- The full-law second moment of a finite-cylinder cutoff is exactly the
physical cutoff variance of the restricted finite geometry law. -/
theorem integral_restrictedCutoff_sq (Λ : FiniteGeometryLaw ι A V Ω)
    (s : Finset ι) (L : ℝ) (x : V) :
    (∫ z, (Λ.restrictedCutoff s L x z) ^ 2 ∂Λ.fullJointMeasure) =
      (Λ.restrictComponents s).cutoffVariance L x := by
  unfold restrictedCutoff
  change (∫ z, cylinderLift (fun w : Ω × (s → Bool) =>
    (((Λ.restrictComponents s).geometry w.1).cutoff L x w.2) ^ 2) z
      ∂Λ.fullJointMeasure) = _
  rw [Λ.integral_cylinderLift,
    (Λ.restrictComponents s).cutoffVariance_eq_expect_sq]

/-- The full-law second moment of a finite-cylinder signed band is its physical
finite-law variance. -/
theorem integral_restrictedSignedField_sq (Λ : FiniteGeometryLaw ι A V Ω)
    (s : Finset ι) (I : Set ℝ) (x : V) :
    (∫ z, (Λ.restrictedSignedField s I x z) ^ 2 ∂Λ.fullJointMeasure) =
      (Λ.restrictComponents s).signedFieldVariance I x := by
  unfold restrictedSignedField
  change (∫ z, cylinderLift (fun w : Ω × (s → Bool) =>
    (((Λ.restrictComponents s).geometry w.1).signedField I x w.2) ^ 2) z
      ∂Λ.fullJointMeasure) = _
  rw [Λ.integral_cylinderLift,
    (Λ.restrictComponents s).signedFieldVariance_eq_expect_sq]

/-- Literal probabilistic variance on the arbitrary-index joint law: no second
outer expectation and no replacement sign field is introduced. -/
theorem variance_restrictedCutoff (Λ : FiniteGeometryLaw ι A V Ω)
    (s : Finset ι) (L : ℝ) (x : V) :
    variance (Λ.restrictedCutoff s L x) Λ.fullJointMeasure =
      (Λ.restrictComponents s).cutoffVariance L x := by
  rw [variance_of_integral_eq_zero (Λ.measurable_restrictedCutoff s L x).aemeasurable
    (Λ.integral_restrictedCutoff s L x), Λ.integral_restrictedCutoff_sq]

/-- Literal probabilistic band variance on the arbitrary-index joint law. -/
theorem variance_restrictedSignedField (Λ : FiniteGeometryLaw ι A V Ω)
    (s : Finset ι) (I : Set ℝ) (x : V) :
    variance (Λ.restrictedSignedField s I x) Λ.fullJointMeasure =
      (Λ.restrictComponents s).signedFieldVariance I x := by
  rw [variance_of_integral_eq_zero
    (Λ.measurable_restrictedSignedField s I x).aemeasurable
    (Λ.integral_restrictedSignedField s I x), Λ.integral_restrictedSignedField_sq]

/-- Disjoint lower cutoff/open-closed shell covariance vanishes under the full
conditional sign law, for every finite component cylinder. -/
theorem integral_restrictedCutoff_mul_signedField
    (Λ : FiniteGeometryLaw ι A V Ω) (s : Finset ι) (R L : ℝ) (x y : V) :
    (∫ z, Λ.restrictedCutoff s R x z * Λ.restrictedSignedField s (Set.Ioc R L) y z
      ∂Λ.fullJointMeasure) = 0 := by
  unfold restrictedCutoff restrictedSignedField
  change (∫ z, cylinderLift (fun w : Ω × (s → Bool) =>
    ((Λ.restrictComponents s).geometry w.1).cutoff R x w.2 *
      ((Λ.restrictComponents s).geometry w.1).signedField (Set.Ioc R L) y w.2) z
        ∂Λ.fullJointMeasure) = 0
  rw [Λ.integral_cylinderLift]
  exact (Λ.restrictComponents s).expect_cutoff_mul_signedField R L x y

/-- The physical variance decomposition survives on every cylinder of the
arbitrary-index joint law, including its zero cross term. -/
theorem variance_restrictedCutoff_add_signedField
    (Λ : FiniteGeometryLaw ι A V Ω) (s : Finset ι) {R L : ℝ}
    (hRL : R ≤ L) (x : V) :
    variance (Λ.restrictedCutoff s L x) Λ.fullJointMeasure =
      variance (Λ.restrictedCutoff s R x) Λ.fullJointMeasure +
        variance (Λ.restrictedSignedField s (Set.Ioc R L) x) Λ.fullJointMeasure := by
  rw [Λ.variance_restrictedCutoff, Λ.variance_restrictedCutoff,
    Λ.variance_restrictedSignedField]
  exact (Λ.restrictComponents s).cutoffVariance_add_signedFieldVariance hRL x

/-- The finite coordinate products are themselves a projective family. -/
theorem finiteSignMeasure_map_restrict₂ {s t : Finset ι} (hts : t ⊆ s) :
    Measure.map (t.restrict₂ (π := fun _ : ι => Bool) hts) (finiteSignMeasure s) = finiteSignMeasure t := by
  exact (MeasureTheory.isProjectiveMeasureFamily_pi
    (X := fun _ : ι => Bool) (fun _ : ι => fairSignMeasure) s t hts).symm

/-- Nested finite cylinders form the same joint projective family, not merely
separate products with independently chosen geometry samples. -/
theorem map_restrict₂_cylinderJointMeasure (Λ : FiniteGeometryLaw ι A V Ω)
    {s t : Finset ι} (hts : t ⊆ s) :
    Measure.map (fun z : Ω × (s → Bool) => (z.1, t.restrict₂ (π := fun _ : ι => Bool) hts z.2))
      (Λ.cylinderJointMeasure s) = Λ.cylinderJointMeasure t := by
  have h := Measure.map_prod_map Λ.geometryPMF.toMeasure (finiteSignMeasure s)
    measurable_id (measurable_restrict₂ (X := fun _ : ι => Bool) hts)
  rw [Measure.map_id, finiteSignMeasure_map_restrict₂ hts] at h
  change Measure.map (Prod.map id (t.restrict₂ (π := fun _ : ι => Bool) hts))
    (Λ.geometryPMF.toMeasure.prod (finiteSignMeasure s)) =
      Λ.geometryPMF.toMeasure.prod (finiteSignMeasure t)
  exact h.symm

end FiniteGeometryLaw

end
end SquareIce.Components
