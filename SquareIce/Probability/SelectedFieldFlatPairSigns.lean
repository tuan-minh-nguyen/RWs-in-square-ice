import SquareIce.TorusLimit.ZeroWindingRemoteConditionalSignLaw
import SquareIce.Components.PinnedFlatStarE3

/-!
# Physical flat-pair signs conditioned on the complete selected field
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.SelectedFieldE3

open InfiniteVolume EnvironmentCompact FlatStar
open SquareIce.ComponentBandBridge
open ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open Components

noncomputable section

set_option maxHeartbeats 800000

/-- Every normalized-height coordinate away from two marked odd centres is
measurable for the remote-height sigma-algebra. -/
lemma measurable_normalizedHeight_remote {x y u : Lattice}
    (hxu : x ≠ u) (hyu : y ≠ u) :
    @Measurable Environment ℤ (remoteHeightMeasurableSpace x y) inferInstance
      (fun ω => normalizedHeight ω u) := by
  refine @measurable_to_countable ℤ Environment inferInstance inferInstance
    (remoteHeightMeasurableSpace x y) _ ?_
  intro η
  apply MeasurableSpace.measurableSet_generateFrom
  let S : Set (({u} : Finset Lattice) → ℤ) :=
    {fun _ => normalizedHeight η u}
  have heq : (fun ω => normalizedHeight ω u) ⁻¹' {normalizedHeight η u} =
      normalizedHeightCylinder {u} S := by
    ext ω
    change normalizedHeight ω u = normalizedHeight η u ↔
      ({u} : Finset Lattice).restrict (normalizedHeight ω) ∈ S
    simp only [S, Set.mem_singleton_iff]
    constructor
    · intro h
      funext z
      rcases z with ⟨z, hz⟩
      simp only [Finset.mem_singleton] at hz
      subst z
      exact h
    · intro h
      exact congrFun h ⟨u, by simp⟩
  rw [heq]
  refine ⟨normalizedHeightCylinder_mem_finiteHeightCylinders {u} S,
    {u}, by simpa, by simpa, ?_⟩
  exact mem_normalizedHeightCylinder_iff_of_eqOn {u} S

/-- The complete selected field is remote-measurable whenever the two flipped
centres are odd: selected coordinates are even and hence avoid both centres. -/
lemma measurable_selectedField_remote {x y : Lattice}
    (hx : OddFace x) (hy : OddFace y) :
    @Measurable Environment (SelectedFaceIndex → ℤ)
      (remoteHeightMeasurableSpace x y) inferInstance selectedField := by
  refine @measurable_pi_lambda Environment SelectedFaceIndex (fun _ => ℤ)
    (remoteHeightMeasurableSpace x y) (fun _ => inferInstance) selectedField ?_
  intro u
  have hxu : x ≠ u.1 := by
    intro h
    exact not_evenFace_of_oddFace (h ▸ hx) u.2
  have hyu : y ≠ u.1 := by
    intro h
    exact not_evenFace_of_oddFace (h ▸ hy) u.2
  exact (measurable_of_countable (fun k : ℤ => signPow (k / 2))).comp
    (measurable_normalizedHeight_remote hxu hyu)

/-- E3's selected-geometry sigma-algebra is contained in the remote height
sigma-algebra for every pair of odd flat-component centres. -/
lemma selectedGeometrySigma_le_remote {x y : Lattice}
    (hx : OddFace x) (hy : OddFace y) :
    selectedGeometrySigma ≤ remoteHeightMeasurableSpace x y :=
  (measurable_selectedField_remote hx hy).comap_le

/-- At any actual zero-winding weak cluster, the two physical flat-component
signs are independent and fair after conditioning on every event of the exact
E3 selected-geometry sigma-algebra. -/
theorem measureReal_flatSigned_inter_selectedGeometry
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    {x y : Lattice} (hx : OddFace x) (hy : OddFace y) (hxy : x ≠ y)
    (s : Bool → Bool) {A : Set Environment}
    (hA : MeasurableSet[selectedGeometrySigma] A) :
    (π : Measure Environment).real (FlatSignedEvent x y s ∩ A) =
      (1 / 4 : ℝ) * (π : Measure Environment).real (FlatPairEvent x y ∩ A) := by
  exact measureReal_flatSigned_inter_of_remoteMeasurable hφ hlim hxy s
    (selectedGeometrySigma_le_remote hx hy A hA)

/-- Normalized conditional form of the selected-field law. -/
theorem cond_flatSigned_real_of_selectedGeometry
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    {x y : Lattice} (hx : OddFace x) (hy : OddFace y) (hxy : x ≠ y)
    (s : Bool → Bool) {A : Set Environment}
    (hA : MeasurableSet[selectedGeometrySigma] A)
    (hpos : 0 < (π : Measure Environment).real (FlatPairEvent x y ∩ A)) :
    ((π : Measure Environment)[|FlatPairEvent x y ∩ A]).real
      (FlatSignedEvent x y s) = (1 / 4 : ℝ) := by
  exact cond_flatSigned_real_of_flatPair_inter_remoteMeasurable
    hφ hlim hxy s (selectedGeometrySigma_le_remote hx hy A hA) hpos

/-- Two flat stars make their marked cylinder good in any full-plane
environment, not only on a finite torus. -/
lemma goodSeeds_flatPair_full {x y : Lattice}
    (hx : OddFace x) (hy : OddFace y) {ω : Environment}
    (hflat : FlatPairAtHeight (normalizedHeight ω) x y) :
    GoodSeeds {⟨x, hx⟩, ⟨y, hy⟩} ω := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact flatStar_finiteComponent hflat.1
  · exact flatStar_finiteComponent hflat.2

/-- On the flat-pair sector the E3 physical-component family is literally the
pair of singleton marked components. -/
lemma physicalComponents_flatPair_full {x y : Lattice}
    (hx : OddFace x) (hy : OddFace y) {ω : Environment}
    (hflat : FlatPairAtHeight (normalizedHeight ω) x y)
    (hgood : GoodSeeds {⟨x, hx⟩, ⟨y, hy⟩} ω) :
    physicalComponents {⟨x, hx⟩, ⟨y, hy⟩} hgood =
      {{⟨x, hx⟩}, {⟨y, hy⟩}} := by
  classical
  unfold physicalComponents
  apply Finset.ext
  intro C
  constructor
  · intro hC
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hC
    have hi : i.1 ∈ ({⟨x, hx⟩, ⟨y, hy⟩} : Finset OddFaceIndex) := i.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hi | hi
    · have hstar : FlatStarAt (normalizedHeight ω) i.1.1 := by
        rw [hi]
        exact hflat.1
      rw [ComponentBandBridge.CompatibleO1.PinnedE3.physicalComponent_eq_singleton_of_flatStar
        i hstar, hi]
      simp
    · have hstar : FlatStarAt (normalizedHeight ω) i.1.1 := by
        rw [hi]
        exact hflat.2
      rw [ComponentBandBridge.CompatibleO1.PinnedE3.physicalComponent_eq_singleton_of_flatStar
        i hstar, hi]
      simp
  · intro hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · let i : ({⟨x, hx⟩, ⟨y, hy⟩} : Finset OddFaceIndex) :=
        ⟨⟨x, hx⟩, by simp⟩
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_attach _ _, ?_⟩
      exact ComponentBandBridge.CompatibleO1.PinnedE3.physicalComponent_eq_singleton_of_flatStar
        i hflat.1
    · let i : ({⟨x, hx⟩, ⟨y, hy⟩} : Finset OddFaceIndex) :=
        ⟨⟨y, hy⟩, by simp⟩
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_attach _ _, ?_⟩
      exact ComponentBandBridge.CompatibleO1.PinnedE3.physicalComponent_eq_singleton_of_flatStar
        i hflat.2

/-- The actual marked family has exactly two E3 physical components whenever
the two flat centres differ. -/
lemma card_physicalComponents_flatPair_full {x y : Lattice}
    (hx : OddFace x) (hy : OddFace y) (hxy : x ≠ y) {ω : Environment}
    (hflat : FlatPairAtHeight (normalizedHeight ω) x y)
    (hgood : GoodSeeds {⟨x, hx⟩, ⟨y, hy⟩} ω) :
    (physicalComponents {⟨x, hx⟩, ⟨y, hy⟩} hgood).card = 2 := by
  rw [physicalComponents_flatPair_full hx hy hflat hgood]
  have hne : ({⟨x, hx⟩} : Finset OddFaceIndex) ≠ {⟨y, hy⟩} := by
    intro heq
    have hmem : (⟨x, hx⟩ : OddFaceIndex) ∈ ({⟨y, hy⟩} : Finset OddFaceIndex) := by
      rw [← heq]
      simp
    have he : (⟨x, hx⟩ : OddFaceIndex) = ⟨y, hy⟩ := by simpa using hmem
    exact hxy (congrArg Subtype.val he)
  simp [hne]

/-- The actual E3 component sign at the first mark is the first physical flat
sign, without any auxiliary seed or independent-label replacement. -/
lemma actualComponentSigns_flatPair_first_full {x y : Lattice}
    (hx : OddFace x) (hy : OddFace y) {ω : Environment}
    (hgood : GoodSeeds {⟨x, hx⟩, ⟨y, hy⟩} ω)
    (i : ({⟨x, hx⟩, ⟨y, hy⟩} : Finset OddFaceIndex)) (hi : i.1 = ⟨x, hx⟩) :
    actualComponentSigns hgood (componentIndex hgood i) =
      PhysicalSignsAt (normalizedHeight ω) x y true := by
  rw [ComponentBandBridge.CompatibleO1.PinnedE3.actualComponentSigns_componentIndex_bool,
    hi]
  rfl

/-- The second actual E3 component sign has the same literal identification. -/
lemma actualComponentSigns_flatPair_second_full {x y : Lattice}
    (hx : OddFace x) (hy : OddFace y) {ω : Environment}
    (hgood : GoodSeeds {⟨x, hx⟩, ⟨y, hy⟩} ω)
    (i : ({⟨x, hx⟩, ⟨y, hy⟩} : Finset OddFaceIndex)) (hi : i.1 = ⟨y, hy⟩) :
    actualComponentSigns hgood (componentIndex hgood i) =
      PhysicalSignsAt (normalizedHeight ω) x y false := by
  rw [ComponentBandBridge.CompatibleO1.PinnedE3.actualComponentSigns_componentIndex_bool,
    hi]
  rfl

end

end SquareIce.TorusLimit.SelectedFieldE3
