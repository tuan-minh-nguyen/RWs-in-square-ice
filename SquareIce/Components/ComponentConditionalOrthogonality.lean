import SquareIce.Components.FullPlaneActualGeometry
import SquareIce.Components.ComponentNormalizedSaturatedBand

/-!
# Conditional orthogonality of physical component bands

A seed-saturated band marks a physical component once for every odd face in
that component.  Thus independent signs on the *marked seeds* would be the
wrong conditional law.  This file instead indexes signs by finsets of marks:
all marks naming one complementary component are identified, while distinct
physical components retain distinct independent fair signs.

On a finite good cylinder this gives an exact finite Rademacher calculation
for the one-copy normalized bands.  Disjoint dyadic bands have zero product
moment at arbitrary pairs of faces, not merely at zero displacement.  The
actual odd spins determine one point of this finite sign space and recover the
literal native band.  The calculation is then integrated over the supplied
full-plane geometry law on its common almost-sure good event.

This is the conditional-kernel calculation required by `qadd`.  It does not
prove that the original full-plane arrow law has the DKKLM conditional sign
law, does not construct a spectral measure, and does not by itself imply
`qadd`, `qhcomp`, or a physical response estimate.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical

namespace SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized SaturatedActualPhase

noncomputable section

/-- The finite marked cylinder is finite on the actual environment. -/
def GoodSeeds (s : Finset OddFaceIndex) (ω : Environment) : Prop :=
  ∀ i ∈ s, FiniteComponentAt i.1 ω

/-- One actual marked component in the same-scale radius band `(t,2t]`. -/
def RadiusActiveAt (t : ℝ) (i : OddFaceIndex) (x : Lattice)
    (ω : Environment) : Prop :=
  ∃ hC : FiniteComponentAt i.1 ω,
    componentPotential (normalizedHeight ω) i.1 hC x ≠ 0 ∧
    t < dualRadius (normalizedHeight ω) i.1 hC ∧
    dualRadius (normalizedHeight ω) i.1 hC ≤ 2 * t

/-- The geometric predicate is literally the native saturated dyadic one. -/
lemma radiusActiveAt_iff_dyadicBand (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (i : OddFaceIndex) (x : Lattice) (ω : Environment) :
    RadiusActiveAt (dyadicScale n) i x ω ↔
      (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω := Iff.rfl

/-- The simultaneous good event for every marked component in `s`. -/
lemma ae_goodSeeds (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (s : Finset OddFaceIndex) : ∀ᵐ ω ∂D.π, GoodSeeds s ω := by
  filter_upwards [(AEActualBandData.dyadicBand D hfinite 0).ae_goodCylinder s]
    with ω hgood
  intro i hi
  exact hgood ⟨i, hi⟩

/-- All odd-face marks of the physical component containing `i`. -/
noncomputable def physicalComponent {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) (i : s) : Finset OddFaceIndex :=
  componentSeeds i.1.2 (hgood i.1 i.2)

/-- The finite set of *physical* components meeting a marked cylinder. -/
noncomputable def physicalComponents (s : Finset OddFaceIndex) {ω : Environment}
    (hgood : GoodSeeds s ω) : Finset (Finset OddFaceIndex) :=
  s.attach.image (physicalComponent hgood)

/-- The physical-component coordinate associated to a marked seed. -/
noncomputable def componentIndex {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) (i : s) : physicalComponents s hgood :=
  ⟨physicalComponent hgood i,
    Finset.mem_image.mpr ⟨i, Finset.mem_attach s i, rfl⟩⟩

/-- The sign-free part of a one-copy normalized marked summand. -/
noncomputable def unsignedNormalizedSummand (i : OddFaceIndex)
    (x : Lattice) (ω : Environment) : ℝ :=
  (componentMultiplicity (normalizedHeight ω) i.1 : ℝ)⁻¹ *
    (componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)

/-- One finite-cylinder physical-component band with conditional signs. -/
noncomputable def conditionalNormalizedBand (t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x : Lattice)
    (ε : physicalComponents s hgood → Bool) : ℝ :=
  ∑ i : s, if RadiusActiveAt t i.1 x ω then
    unsignedNormalizedSummand i.1 x ω * ComponentSigns.spin (ε (componentIndex hgood i))
  else 0

/-- The corresponding literal native band with signs read from the height. -/
noncomputable def normalizedRadiusCylinder (t : ℝ) (s : Finset OddFaceIndex)
    (x : Lattice) (ω : Environment) : ℝ :=
  ∑ i ∈ s, if RadiusActiveAt t i x ω then normalizedSummand i x ω else 0

/-- Choose a marked representative of each physical component in the cylinder. -/
noncomputable def componentRepresentative {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) (c : physicalComponents s hgood) : s :=
  Classical.choose (Finset.mem_image.mp c.2)

lemma physicalComponent_componentRepresentative {s : Finset OddFaceIndex}
    {ω : Environment} (hgood : GoodSeeds s ω) (c : physicalComponents s hgood) :
    physicalComponent hgood (componentRepresentative hgood c) = c.1 :=
  (Classical.choose_spec (Finset.mem_image.mp c.2)).2

/-- The actual odd spins as one compatible sign vector on physical components. -/
noncomputable def actualComponentSigns {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) : physicalComponents s hgood → Bool :=
  fun c => HeightEnsemble.spinBool
    (oddSpin (normalizedHeight ω) (componentRepresentative hgood c).1.1)

lemma representative_mem_component {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) (i : s) :
    (componentRepresentative hgood (componentIndex hgood i)).1.1 ∈
      complementComponent (normalizedHeight ω) i.1.1 := by
  let j := componentRepresentative hgood (componentIndex hgood i)
  have hj : physicalComponent hgood j = physicalComponent hgood i :=
    physicalComponent_componentRepresentative hgood (componentIndex hgood i)
  have hmem : j.1 ∈ physicalComponent hgood i := by
    have hown : j.1 ∈ physicalComponent hgood j :=
      (mem_componentSeeds j.1.2 (hgood j.1 j.2) j.1).mpr
        (seed_mem_complementComponent _ _)
    rwa [hj] at hown
  exact (mem_componentSeeds i.1.2 (hgood i.1 i.2) j.1).mp hmem

lemma spin_actualComponentSigns_componentIndex {s : Finset OddFaceIndex}
    {ω : Environment} (hgood : GoodSeeds s ω) (i : s) :
    ComponentSigns.spin (actualComponentSigns hgood (componentIndex hgood i)) =
      (oddSpin (normalizedHeight ω) i.1.1 : ℝ) := by
  rw [actualComponentSigns, ActualBandData.spin_spinBool
    (oddSpin_eq_or (normalizedHeight ω)
      (componentRepresentative hgood (componentIndex hgood i)).1.1)]
  exact congrArg (fun z : ℤ => (z : ℝ))
    (oddSpin_eq_on_complementComponent (normalizedHeight_zero ω)
      (normalizedHeight_oneLipschitz ω) (representative_mem_component hgood i))

/-- Specializing conditional signs to the actual odd spins recovers the native
one-copy normalized marked band, including its inverse multiplicity. -/
theorem conditionalNormalizedBand_actualComponentSigns (t : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) :
    conditionalNormalizedBand t s hgood x (actualComponentSigns hgood) =
      normalizedRadiusCylinder t s x ω := by
  classical
  unfold conditionalNormalizedBand normalizedRadiusCylinder
  rw [← Finset.sum_coe_sort s (fun i : OddFaceIndex =>
    if RadiusActiveAt t i x ω then normalizedSummand i x ω else 0)]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hactive : RadiusActiveAt t i.1 x ω
  · simp only [if_pos hactive, spin_actualComponentSigns_componentIndex]
    unfold unsignedNormalizedSummand normalizedSummand AEActualBandData.saturatedSummand
    ring
  · simp [hactive]

/-- A finite marked cylinder containing the native candidate box computes the
complete literal normalized value of that dyadic band. -/
lemma normalizedRadiusCylinder_eq_normalizedValue (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment)
    (hs : (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates x ⊆ s) :
    normalizedRadiusCylinder (dyadicScale n) s x ω =
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) x ω := by
  classical
  rw [AEActualBandData.normalizedValue_eq_sum_seedBoxCandidates]
  unfold normalizedRadiusCylinder
  symm
  apply Finset.sum_subset hs
  intro i _hi his
  let B := AEActualBandData.dyadicBand D hfinite n
  have hnB : ¬ B.IsActiveAt i x ω := by
    intro hn
    exact his (B.mem_seedBoxCandidates_of_active hn)
  have hn : ¬ RadiusActiveAt (dyadicScale n) i x ω := hnB
  have hid : (⟨B.seed i, B.oddSeed i⟩ : OddFaceIndex) = i := Subtype.ext rfl
  dsimp only [B] at hnB
  rw [hid]
  simp [hn, hnB]

end
end SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized SaturatedActualPhase

noncomputable section

/-- Radius depends only on the physical component, not on its odd-face mark. -/
private lemma dualRadius_eq_of_mem_on_component {h : Lattice → ℤ} {seed v : Lattice}
    (hv : v ∈ complementComponent h seed)
    (hCv : (complementComponent h v).Finite)
    (hCs : (complementComponent h seed).Finite) :
    dualRadius h v hCv = dualRadius h seed hCs := by
  have heq := SaturatedActualPhase.complementComponent_eq_of_mem hv
  let F : (Σ' C : Set Lattice, C.Finite) → ℝ := fun P =>
    1 + Metric.diam (integerToPlane '' {z | ¬ZeroConnected
      (componentForm 1 (evenSpin h) P.1) z
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) P.2).anchor})
  have hpair : (⟨complementComponent h v, hCv⟩ : Σ' C : Set Lattice, C.Finite) =
      ⟨complementComponent h seed, hCs⟩ :=
    PSigma.ext heq (proof_irrel_heq _ _)
  change F ⟨complementComponent h v, hCv⟩ = F ⟨complementComponent h seed, hCs⟩
  exact congrArg F hpair

/-- Two active marked components at different dyadic levels are different
physical components, even when their potentials are evaluated at two distinct
faces. -/
lemma physicalComponent_ne_of_dyadic_active {s : Finset OddFaceIndex}
    {ω : Environment} (hgood : GoodSeeds s ω) {m n : ℕ} (hmn : m ≠ n)
    (i j : s) (x y : Lattice)
    (hi : RadiusActiveAt (dyadicScale m) i.1 x ω)
    (hj : RadiusActiveAt (dyadicScale n) j.1 y ω) :
    physicalComponent hgood i ≠ physicalComponent hgood j := by
  intro hc
  obtain ⟨hCi, _hpi, hli, hui⟩ := hi
  obtain ⟨hCj, _hpj, hlj, huj⟩ := hj
  have hjmem : j.1.1 ∈ complementComponent (normalizedHeight ω) i.1.1 := by
    have hown : j.1 ∈ physicalComponent hgood j :=
      (mem_componentSeeds j.1.2 (hgood j.1 j.2) j.1).mpr
        (seed_mem_complementComponent _ _)
    rw [← hc] at hown
    exact (mem_componentSeeds i.1.2 (hgood i.1 i.2) j.1).mp hown
  have hr : dualRadius (normalizedHeight ω) j.1.1 hCj =
      dualRadius (normalizedHeight ω) i.1.1 hCi :=
    dualRadius_eq_of_mem_on_component hjmem hCj hCi
  have heq : m = n := mem_dyadicScale_unique ⟨hli, hui⟩
    ⟨by simpa only [hr] using hlj, by simpa only [hr] using huj⟩
  exact hmn heq

/-- Every physical-component band has conditional mean zero.  Duplicate marks
use the same sign coordinate, so this does not assume independent marks. -/
theorem expect_conditionalNormalizedBand (t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x : Lattice) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      conditionalNormalizedBand t s hgood x ε) = 0 := by
  classical
  unfold conditionalNormalizedBand
  rw [Finset.expect_sum_comm]
  apply Finset.sum_eq_zero
  intro i _hi
  by_cases hi : RadiusActiveAt t i.1 x ω
  · simp only [if_pos hi]
    calc
      (𝔼 ε : physicalComponents s hgood → Bool,
          unsignedNormalizedSummand i.1 x ω * ComponentSigns.spin (ε (componentIndex hgood i))) =
          unsignedNormalizedSummand i.1 x ω *
            (𝔼 ε : physicalComponents s hgood → Bool,
              ComponentSigns.spin (ε (componentIndex hgood i))) :=
        (Finset.mul_expect _ _ _).symm
      _ = 0 := by rw [ComponentSigns.expect_spin_eval, mul_zero]
  · simp [hi]

/-- Exact conditional cross moment at arbitrary faces.  Distinct dyadic radii
force distinct physical-component signs, hence the product moment vanishes. -/
theorem expect_conditionalNormalizedBand_mul_of_ne {m n : ℕ} (hmn : m ≠ n)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x y : Lattice) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      conditionalNormalizedBand (dyadicScale m) s hgood x ε *
        conditionalNormalizedBand (dyadicScale n) s hgood y ε) = 0 := by
  classical
  unfold conditionalNormalizedBand
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_eq_zero
  intro i _hi
  rw [Finset.expect_sum_comm]
  apply Finset.sum_eq_zero
  intro j _hj
  by_cases hi : RadiusActiveAt (dyadicScale m) i.1 x ω
  · by_cases hj : RadiusActiveAt (dyadicScale n) j.1 y ω
    · simp only [if_pos hi, if_pos hj]
      have hc : componentIndex hgood i ≠ componentIndex hgood j := by
        intro hc
        exact physicalComponent_ne_of_dyadic_active hgood hmn i j x y hi hj
          (congrArg Subtype.val hc)
      calc
        (𝔼 ε : physicalComponents s hgood → Bool,
            unsignedNormalizedSummand i.1 x ω * ComponentSigns.spin (ε (componentIndex hgood i)) *
              (unsignedNormalizedSummand j.1 y ω * ComponentSigns.spin (ε (componentIndex hgood j)))) =
            unsignedNormalizedSummand i.1 x ω * unsignedNormalizedSummand j.1 y ω *
              (𝔼 ε : physicalComponents s hgood → Bool,
                ComponentSigns.spin (ε (componentIndex hgood i)) *
                  ComponentSigns.spin (ε (componentIndex hgood j))) := by
          rw [Finset.mul_expect]
          apply Finset.expect_congr rfl
          intro ε _hε
          ring
        _ = 0 := by rw [ComponentSigns.expect_spin_pair, if_neg hc, mul_zero]
    · simp [hj]
  · simp [hi]

/-- The two-band conditional second moment is exactly additive at arbitrary
pairs of faces. -/
theorem expect_conditionalNormalizedBand_add_sq_of_ne {m n : ℕ} (hmn : m ≠ n)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x y : Lattice) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      (conditionalNormalizedBand (dyadicScale m) s hgood x ε +
        conditionalNormalizedBand (dyadicScale n) s hgood y ε) ^ 2) =
    (𝔼 ε : physicalComponents s hgood → Bool,
      conditionalNormalizedBand (dyadicScale m) s hgood x ε ^ 2) +
    (𝔼 ε : physicalComponents s hgood → Bool,
      conditionalNormalizedBand (dyadicScale n) s hgood y ε ^ 2) := by
  classical
  let F : (physicalComponents s hgood → Bool) → ℝ :=
    conditionalNormalizedBand (dyadicScale m) s hgood x
  let G : (physicalComponents s hgood → Bool) → ℝ :=
    conditionalNormalizedBand (dyadicScale n) s hgood y
  have hcross : (𝔼 ε, F ε * G ε) = 0 :=
    expect_conditionalNormalizedBand_mul_of_ne hmn s hgood x y
  have hexpand (ε : physicalComponents s hgood → Bool) :
      (F ε + G ε) ^ 2 = F ε ^ 2 + G ε ^ 2 + 2 * (F ε * G ε) := by ring
  change (𝔼 ε, (F ε + G ε) ^ 2) = (𝔼 ε, F ε ^ 2) + (𝔼 ε, G ε ^ 2)
  simp_rw [hexpand]
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, ← Finset.mul_expect,
    hcross]
  ring

end
end SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

open Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented
open ComponentNormalized SaturatedActualPhase

noncomputable section

/-- One finite cylinder containing the geometric candidates of both bands at
both translated supports. -/
noncomputable def commonDyadicCylinder (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (x y : Lattice) : Finset OddFaceIndex :=
  (AEActualBandData.dyadicBand D hfinite m).seedBoxCandidates x ∪
    (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates y

/-- Conditional product moment of the two complete native bands.  Off the
common good event it is zero; on that event it is the exact physical-component
Rademacher average. -/
noncomputable def conditionalDyadicCrossMoment (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (x y : Lattice) (ω : Environment) : ℝ :=
  let s := commonDyadicCylinder D hfinite m n x y
  if h : GoodSeeds s ω then
    𝔼 ε : physicalComponents s h → Bool,
      conditionalNormalizedBand (dyadicScale m) s h x ε *
        conditionalNormalizedBand (dyadicScale n) s h y ε
  else 0

lemma conditionalDyadicCrossMoment_of_good (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (x y : Lattice) {ω : Environment}
    (hgood : GoodSeeds (commonDyadicCylinder D hfinite m n x y) ω) :
    conditionalDyadicCrossMoment D hfinite m n x y ω = 0 := by
  classical
  unfold conditionalDyadicCrossMoment
  dsimp only
  rw [dif_pos hgood]
  exact expect_conditionalNormalizedBand_mul_of_ne hmn _ hgood x y

/-- The same conditional product moment vanishes almost surely on the supplied
full-plane geometry law's common good event. -/
theorem ae_conditionalDyadicCrossMoment_of_ne (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (x y : Lattice) :
    ∀ᵐ ω ∂D.π, conditionalDyadicCrossMoment D hfinite m n x y ω = 0 := by
  filter_upwards [ae_goodSeeds D hfinite (commonDyadicCylinder D hfinite m n x y)]
    with ω hgood
  exact conditionalDyadicCrossMoment_of_good D hfinite hmn x y hgood

/-- Geometry integration of the exact conditional cross moment.  This is not
yet an integral of the original signed field: the remaining E3 input is the
identification of its conditional physical-component sign law. -/
theorem integral_conditionalDyadicCrossMoment_of_ne (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (x y : Lattice) :
    (∫ ω, conditionalDyadicCrossMoment D hfinite m n x y ω ∂D.π) = 0 := by
  apply integral_eq_zero_of_ae
  exact ae_conditionalDyadicCrossMoment_of_ne D hfinite hmn x y

/-- The left conditional field on the common cylinder is the complete native
normalized dyadic value after specializing to the actual component signs. -/
lemma conditionalNormalizedBand_actual_eq_normalizedValue_left
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (x y : Lattice) {ω : Environment}
    (hgood : GoodSeeds (commonDyadicCylinder D hfinite m n x y) ω) :
    conditionalNormalizedBand (dyadicScale m)
        (commonDyadicCylinder D hfinite m n x y) hgood x (actualComponentSigns hgood) =
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite m) x ω := by
  rw [conditionalNormalizedBand_actualComponentSigns]
  exact normalizedRadiusCylinder_eq_normalizedValue D hfinite m _ x ω
    Finset.subset_union_left

/-- The right conditional field likewise recovers the native band at `y`. -/
lemma conditionalNormalizedBand_actual_eq_normalizedValue_right
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (x y : Lattice) {ω : Environment}
    (hgood : GoodSeeds (commonDyadicCylinder D hfinite m n x y) ω) :
    conditionalNormalizedBand (dyadicScale n)
        (commonDyadicCylinder D hfinite m n x y) hgood y (actualComponentSigns hgood) =
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) y ω := by
  rw [conditionalNormalizedBand_actualComponentSigns]
  exact normalizedRadiusCylinder_eq_normalizedValue D hfinite n _ y ω
    Finset.subset_union_right

/-- The common candidate cylinder for a pair of checkerboard-phase fields. -/
noncomputable def commonDyadicPhaseCylinder (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (σ : Phase) (x y : Lattice) : Finset OddFaceIndex :=
  commonDyadicCylinder D hfinite m n (x - phaseAnchor σ) (y - phaseAnchor σ)

/-- The phase-field conditional cross moment is the same kernel calculation on
the phase-translated environment. -/
noncomputable def conditionalPhaseCrossMoment (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (σ : Phase) (x y : Lattice) (ω : Environment) : ℝ :=
  conditionalDyadicCrossMoment D hfinite m n
    (x - phaseAnchor σ) (y - phaseAnchor σ) (translate (phaseAnchor σ) ω)

/-- On the good event, conditional signs recover the literal native phase
value on the left of the cross moment. -/
lemma conditionalNormalizedBand_actual_eq_normalizedPhaseValue_left
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (σ : Phase) (x y : Lattice) {ω : Environment}
    (hgood : GoodSeeds (commonDyadicPhaseCylinder D hfinite m n σ x y)
      (translate (phaseAnchor σ) ω)) :
    conditionalNormalizedBand (dyadicScale m)
        (commonDyadicPhaseCylinder D hfinite m n σ x y) hgood
        (x - phaseAnchor σ) (actualComponentSigns hgood) =
      normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite m) σ x ω := by
  unfold normalizedPhaseValue commonDyadicPhaseCylinder at *
  exact conditionalNormalizedBand_actual_eq_normalizedValue_left
    D hfinite m n (x - phaseAnchor σ) (y - phaseAnchor σ) hgood

/-- The corresponding right native phase value. -/
lemma conditionalNormalizedBand_actual_eq_normalizedPhaseValue_right
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (σ : Phase) (x y : Lattice) {ω : Environment}
    (hgood : GoodSeeds (commonDyadicPhaseCylinder D hfinite m n σ x y)
      (translate (phaseAnchor σ) ω)) :
    conditionalNormalizedBand (dyadicScale n)
        (commonDyadicPhaseCylinder D hfinite m n σ x y) hgood
        (y - phaseAnchor σ) (actualComponentSigns hgood) =
      normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ y ω := by
  unfold normalizedPhaseValue commonDyadicPhaseCylinder at *
  exact conditionalNormalizedBand_actual_eq_normalizedValue_right
    D hfinite m n (x - phaseAnchor σ) (y - phaseAnchor σ) hgood

/-- The cross-band kernel moment is simultaneously zero almost surely at every
chosen phase and pair of translated supports. -/
theorem ae_conditionalPhaseCrossMoment_of_ne (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (σ : Phase) (x y : Lattice) :
    ∀ᵐ ω ∂D.π, conditionalPhaseCrossMoment D hfinite m n σ x y ω = 0 := by
  exact D.ae_translate (phaseAnchor σ)
    (ae_conditionalDyadicCrossMoment_of_ne D hfinite hmn
      (x - phaseAnchor σ) (y - phaseAnchor σ))

/-- Integrated form of the phase covariance calculation. -/
theorem integral_conditionalPhaseCrossMoment_of_ne (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (σ : Phase) (x y : Lattice) :
    (∫ ω, conditionalPhaseCrossMoment D hfinite m n σ x y ω ∂D.π) = 0 := by
  apply integral_eq_zero_of_ae
  exact ae_conditionalPhaseCrossMoment_of_ne D hfinite hmn σ x y

end
end SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized SaturatedActualPhase

noncomputable section

/-- One physical component has only one dyadic level, independently of the
faces at which its nonzero potential is evaluated. -/
lemma dyadicLevel_unique_of_active {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) (i : s) (x y : Lattice) {m n : ℕ}
    (hm : RadiusActiveAt (dyadicScale m) i.1 x ω)
    (hn : RadiusActiveAt (dyadicScale n) i.1 y ω) : m = n := by
  by_contra hmn
  exact physicalComponent_ne_of_dyadic_active hgood hmn i i x y hm hn rfl

/-- A cylinder with only one active mark is exactly one signed normalized
summand. -/
lemma conditionalNormalizedBand_eq_single (t : ℝ) {s : Finset OddFaceIndex}
    {ω : Environment} (hgood : GoodSeeds s ω) (x : Lattice)
    (ε : physicalComponents s hgood → Bool) {i : OddFaceIndex} (hi : i ∈ s)
    (hactive : RadiusActiveAt t i x ω)
    (hunique : ∀ j ∈ s, j ≠ i → ¬ RadiusActiveAt t j x ω) :
    conditionalNormalizedBand t s hgood x ε =
      unsignedNormalizedSummand i x ω *
        ComponentSigns.spin (ε (componentIndex hgood ⟨i, hi⟩)) := by
  classical
  unfold conditionalNormalizedBand
  calc
    _ = (if RadiusActiveAt t i x ω then
        unsignedNormalizedSummand i x ω *
          ComponentSigns.spin (ε (componentIndex hgood ⟨i, hi⟩)) else 0) := by
      let F : s → ℝ := fun j => if RadiusActiveAt t j.1 x ω then
        unsignedNormalizedSummand j.1 x ω * ComponentSigns.spin (ε (componentIndex hgood j))
      else 0
      change (∑ j, F j) = F ⟨i, hi⟩
      refine Finset.sum_eq_single (s := Finset.univ) (f := F) ⟨i, hi⟩ ?_ ?_
      · intro j _hj hji
        have hne : j.1 ≠ i := by
          intro heq
          apply hji
          exact Subtype.ext heq
        dsimp only [F]
        rw [if_neg (hunique j.1 j.2 hne)]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    _ = _ := if_pos hactive

/-- The unsigned normalized summand is nonzero wherever the radius-active
predicate holds. -/
lemma unsignedNormalizedSummand_ne_zero_of_active {t : ℝ}
    {i : OddFaceIndex} {x : Lattice} {ω : Environment}
    (hactive : RadiusActiveAt t i x ω) : unsignedNormalizedSummand i x ω ≠ 0 := by
  obtain ⟨hC, hp, _hl, _hu⟩ := hactive
  have hmpos := componentMultiplicity_pos hC
  have hm : (componentMultiplicity (normalizedHeight ω) i.1 : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmpos))
  apply mul_ne_zero hm
  rw [componentPotentialOrZero_of_finite hC]
  exact_mod_cast hp

/-- Exact positive conditional second moment of a cylinder having one active
mark. -/
theorem expect_conditionalNormalizedBand_sq_eq_single (t : ℝ)
    {s : Finset OddFaceIndex} {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) {i : OddFaceIndex} (hi : i ∈ s)
    (hactive : RadiusActiveAt t i x ω)
    (hunique : ∀ j ∈ s, j ≠ i → ¬ RadiusActiveAt t j x ω) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      conditionalNormalizedBand t s hgood x ε ^ 2) =
      unsignedNormalizedSummand i x ω ^ 2 := by
  classical
  let a := unsignedNormalizedSummand i x ω
  let c := componentIndex hgood ⟨i, hi⟩
  calc
    (𝔼 ε : physicalComponents s hgood → Bool,
        conditionalNormalizedBand t s hgood x ε ^ 2) =
        𝔼 ε : physicalComponents s hgood → Bool,
          (a * ComponentSigns.spin (ε c)) ^ 2 := by
      apply Finset.expect_congr rfl
      intro ε _hε
      rw [conditionalNormalizedBand_eq_single t hgood x ε hi hactive hunique]
    _ = 𝔼 _ε : physicalComponents s hgood → Bool, a ^ 2 := by
      apply Finset.expect_congr rfl
      intro ε _hε
      rw [mul_pow, ComponentSigns.spin_sq, mul_one]
    _ = a ^ 2 := Fintype.expect_const _

/-- Positivity form of the single-active-mark second moment. -/
theorem expect_conditionalNormalizedBand_sq_pos_of_single (t : ℝ)
    {s : Finset OddFaceIndex} {ω : Environment} (hgood : GoodSeeds s ω)
    (x : Lattice) {i : OddFaceIndex} (hi : i ∈ s)
    (hactive : RadiusActiveAt t i x ω)
    (hunique : ∀ j ∈ s, j ≠ i → ¬ RadiusActiveAt t j x ω) :
    0 < (𝔼 ε : physicalComponents s hgood → Bool,
      conditionalNormalizedBand t s hgood x ε ^ 2) := by
  rw [expect_conditionalNormalizedBand_sq_eq_single t hgood x hi hactive hunique]
  exact sq_pos_of_ne_zero (unsignedNormalizedSummand_ne_zero_of_active hactive)

end
end SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
