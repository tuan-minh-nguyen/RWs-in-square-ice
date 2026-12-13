import SquareIce.Components.Signs.FullPlaneActualSignExhaustion

/-!
# Simultaneously finite actual full-plane component geometry

An `AEActualBandData` family has injective seeds in the countable lattice.
Consequently its marked index type is countable, and the individual
almost-sure finiteness fields intersect to one full-measure event on which
*every* marked complementary component is finite.  On that event this module
constructs the literal global `Geometry` from the actual component potentials
and dual fills.  Its finite-cylinder restrictions are exactly the previously
defined `finiteGeometry`; no replacement geometry or all-environment
finiteness assumption is introduced.

The global geometry has the actual planar support input.  Its complete signed
finite cylinders are the ordinary `Geometry.signedField` on the universal
radius band.  Even translation with shifted seeds preserves the global finite
event and gives the exact gauge covariance of potentials, translation of
fills, and invariance of radii.

No full-plane Gibbs law, DKKLM nesting/sign-alternation input, balanced-torus
limit, DCHLRR estimate, or dominant-potential moment is supplied.  The
projective fair-sign law and its environment product remain those of
`FullPlaneActualSignStationarity`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped BigOperators ENNReal NNReal Topology
open Finset MeasureTheory ProbabilityTheory Filter

namespace SquareIce
namespace ComponentBandBridge
namespace AEActualBandData

open Components ComponentTranslation InfiniteVolume

noncomputable section

variable {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)

/-- The single environment event on which every literally marked component is
finite.  Infinite components are not replaced by finite proxies. -/
def AllFiniteAt (ω : Environment) : Prop :=
  ∀ i, FiniteComponentAt (B.seed i) ω

/-- Seed injectivity makes the marked family countable, so all its finite
component events can be intersected almost surely. -/
theorem ae_allFiniteAt : ∀ᵐ ω ∂D.π, B.AllFiniteAt ω := by
  letI : Countable ι := B.seed_injective.countable
  exact ae_all_iff.mpr B.finiteComponent_ae

/-- The simultaneous finite-component event is genuinely measurable. -/
theorem measurableSet_allFiniteAt : MeasurableSet {ω | B.AllFiniteAt ω} := by
  letI : Countable ι := B.seed_injective.countable
  rw [show {ω | B.AllFiniteAt ω} =
      ⋂ i, {ω | FiniteComponentAt (B.seed i) ω} by
    ext ω
    simp only [Set.mem_iInter]
    rfl]
  exact MeasurableSet.iInter fun i => measurableSet_finiteComponentAt (B.seed i)

/-- Every finite cylinder is good on the simultaneous finite-component event. -/
lemma goodCylinder_of_allFiniteAt [DecidableEq ι] (s : Finset ι) {ω : Environment}
    (hfinite : B.AllFiniteAt ω) : B.GoodCylinder s ω :=
  fun c => hfinite c.1

/-- Every fixed-face geometric candidate is finite on the same event. -/
lemma goodFaceAt_of_allFiniteAt (x : Lattice) {ω : Environment}
    (hfinite : B.AllFiniteAt ω) : B.GoodFaceAt x ω :=
  fun _i _hi => hfinite _

/-- The literal actual geometry of the entire marked family on its
simultaneous finite-component event. -/
noncomputable def fullGeometry {ω : Environment} (hfinite : B.AllFiniteAt ω) :
    Geometry ι (ℝ × ℝ) Lattice where
  toAmbient := integerToPlane
  potential i := componentPotential (normalizedHeight ω) (B.seed i) (hfinite i)
  fill i := planeFill (normalizedHeight ω) (B.seed i) (hfinite i)
  interior i := planeFill (normalizedHeight ω) (B.seed i) (hfinite i)
  boundarySign _ := 1
  boundarySign_values _ := Or.inl rfl
  fill_bounded i := planeFill_bounded (normalizedHeight ω) (B.seed i) (hfinite i)

@[simp] lemma fullGeometry_radius {ω : Environment} (hfinite : B.AllFiniteAt ω)
    (i : ι) :
    (B.fullGeometry hfinite).radius i =
      dualRadius (normalizedHeight ω) (B.seed i) (hfinite i) := rfl

/-- Forgetting all but a finite marked cylinder gives exactly the existing
actual finite-cylinder geometry, including potentials and dual fills. -/
theorem reindex_fullGeometry [DecidableEq ι] (s : Finset ι) {ω : Environment}
    (hfinite : B.AllFiniteAt ω) (hgood : B.GoodCylinder s ω) :
    (B.fullGeometry hfinite).reindex s = B.finiteGeometry s hgood := by
  rfl

/-- The actual dual fill discharges the planar support interface globally on
the simultaneous finite-component event. -/
theorem fullGeometry_planarSupport {ω : Environment} (hfinite : B.AllFiniteAt ω) :
    PlanarSupportInput (B.fullGeometry hfinite) where
  mem_fill {i x} hx := by
    exact ⟨x, mem_dualFill_of_componentPotential_ne_zero (hfinite i) hx, rfl⟩
  mem_interior {i x} hx := by
    exact ⟨x, mem_dualFill_of_componentPotential_ne_zero (hfinite i) hx, rfl⟩

/-- The zero-on-infinite potential is definitionally the global geometric
potential wherever the latter is constructed. -/
lemma componentPotentialOrZero_eq_fullGeometry_potential {ω : Environment}
    (hfinite : B.AllFiniteAt ω) (i : ι) (x : Lattice) :
    componentPotentialOrZero (normalizedHeight ω) (B.seed i) x =
      (B.fullGeometry hfinite).potential i x := by
  exact componentPotentialOrZero_of_finite (hfinite i)

/-- The complete conditional-sign cylinder is exactly the literal global
geometry's signed field with no radius truncation. -/
theorem fullCylinder_eq_reindex_fullGeometry_signedField [DecidableEq ι]
    (s : Finset ι) (x : Lattice) {ω : Environment}
    (hfinite : B.AllFiniteAt ω) (ε : s → Bool) :
    B.fullCylinder s x (ω, ε) =
      ((B.fullGeometry hfinite).reindex s).signedField Set.univ x ε := by
  classical
  unfold fullCylinder Geometry.signedField
  have hband : ((B.fullGeometry hfinite).reindex s).bandComponents Set.univ =
      Finset.univ := by
    ext c
    simp
  rw [hband]
  apply Finset.sum_congr rfl
  intro c _hc
  change (componentPotentialOrZero (normalizedHeight ω) (B.seed c.1) x : ℝ) *
      ComponentSigns.spin (ε c) =
    ((((B.fullGeometry hfinite).reindex s).potential c x : ℤ) : ℝ) *
      ComponentSigns.spin (ε c)
  rw [componentPotentialOrZero_of_finite (hfinite c.1)]
  rfl

/-- Shifted seeds and even translation preserve and reflect the simultaneous
finite-component event for the whole marked family. -/
theorem allFiniteAt_shiftedSeeds_translate_iff (z : Lattice) (hz : EvenFace z)
    (ω : Environment) :
    (B.shiftedSeeds z hz).AllFiniteAt (translate z ω) ↔ B.AllFiniteAt ω := by
  constructor
  · intro ht i
    have hi := (finiteComponentAt_translate_iff ω hz (B.seed i - z)).mp (ht i)
    simpa only [sub_add_cancel] using hi
  · intro h i
    apply (finiteComponentAt_translate_iff ω hz (B.seed i - z)).mpr
    simpa only [sub_add_cancel] using h i

/-- Exact gauge covariance of the global geometric potential under shifted
seeds and even environment translation. -/
theorem fullGeometry_shiftedSeeds_translate_potential (z : Lattice)
    (hz : EvenFace z) {ω : Environment}
    (hfinite : B.AllFiniteAt ω)
    (htranslate : (B.shiftedSeeds z hz).AllFiniteAt (translate z ω))
    (i : ι) (x : Lattice) :
    ((B.shiftedSeeds z hz).fullGeometry htranslate).potential i x =
      evenSpin (normalizedHeight ω) z *
        (B.fullGeometry hfinite).potential i (x + z) := by
  have hbase : FiniteComponentAt ((B.seed i - z) + z) ω := by
    simpa only [sub_add_cancel] using hfinite i
  simpa only [fullGeometry, shiftedSeeds_seed, sub_add_cancel] using
    (componentPotential_normalizedHeight_translate
      ω hz (B.seed i - z) hbase (htranslate i) x)

/-- Exact translation of every global dual fill under shifted seeds and even
environment translation. -/
theorem fullGeometry_shiftedSeeds_translate_fill (z : Lattice)
    (hz : EvenFace z) {ω : Environment}
    (hfinite : B.AllFiniteAt ω)
    (htranslate : (B.shiftedSeeds z hz).AllFiniteAt (translate z ω))
    (i : ι) :
    ((B.shiftedSeeds z hz).fullGeometry htranslate).fill i =
      (fun p => p - integerToPlane z) '' (B.fullGeometry hfinite).fill i := by
  have hbase : FiniteComponentAt ((B.seed i - z) + z) ω := by
    simpa only [sub_add_cancel] using hfinite i
  have hfill := planeFill_normalizedHeight_translate
    ω hz (B.seed i - z) hbase (htranslate i)
  have aux {a b : Lattice} (hab : a = b)
      (ha : FiniteComponentAt a ω) (hb : FiniteComponentAt b ω) :
      planeFill (normalizedHeight ω) a ha = planeFill (normalizedHeight ω) b hb := by
    cases hab
    rfl
  have hcongr : planeFill (normalizedHeight ω) (B.seed i) (hfinite i) =
      planeFill (normalizedHeight ω) (B.seed i - z + z) hbase :=
    aux (sub_add_cancel (B.seed i) z).symm (hfinite i) hbase
  exact hfill.trans (congrArg (fun s : Set (ℝ × ℝ) =>
    (fun p => p - integerToPlane z) '' s) hcongr.symm)

/-- Every global component radius is invariant under shifted-seed even
translation; no cutoff or finite family is needed for this identity. -/
theorem fullGeometry_shiftedSeeds_translate_radius (z : Lattice)
    (hz : EvenFace z) {ω : Environment}
    (hfinite : B.AllFiniteAt ω)
    (htranslate : (B.shiftedSeeds z hz).AllFiniteAt (translate z ω))
    (i : ι) :
    ((B.shiftedSeeds z hz).fullGeometry htranslate).radius i =
      (B.fullGeometry hfinite).radius i := by
  rw [fullGeometry_radius, fullGeometry_radius]
  have hbase : FiniteComponentAt ((B.seed i - z) + z) ω := by
    simpa only [sub_add_cancel] using hfinite i
  have hr := dualRadius_normalizedHeight_translate
    ω hz (B.seed i - z) hbase (htranslate i)
  simpa only [shiftedSeeds_seed, sub_add_cancel] using hr

end
end AEActualBandData
end ComponentBandBridge
end SquareIce
