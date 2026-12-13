import SquareIce.Components.Radius.RealRadiusCutoff
import SquareIce.Components.Signs.CoherentComponentSigns

/-!
# Evaluation of a radius band with prescribed signs

We separate the selected-spin geometry from the finite sign assignment
and identify the evaluation at the actual signs with the cutoff field.
-/

open scoped BigOperators
open Classical MeasureTheory

namespace SquareIce.ComponentBandBridge.RealRadiusCutoff

open SquareIce.Components SquareIce.InfiniteVolume
open ComponentNormalized SaturatedActualPhase ComponentConditionalOrthogonality
open CompatibleO1 CompatibleO1.CoherentE3 CompatibleO1.E3Integrity

noncomputable section

/-- Whether a marked component contributes to a band depends only on the
selected spins. -/
theorem activeAt_iff_of_selectedField_eq {I : Set ℝ} {x : Lattice}
    {ω η : Environment} (hf : selectedField ω = selectedField η)
    {i : OddFaceIndex} : ActiveAt I i x ω ↔ ActiveAt I i x η := by
  have hfin := finiteComponentAt_iff_of_selectedField_eq hf i.1
  constructor
  · rintro ⟨hω, hp, hr⟩
    have hη := hfin.mp hω
    refine ⟨hη, ?_, ?_⟩
    · rwa [← componentPotential_eq_of_selectedField_eq hf i.1 hω hη]
    · rwa [← dualRadius_eq_of_selectedField_eq hf i.1 hω hη]
  · rintro ⟨hη, hp, hr⟩
    have hω := hfin.mpr hη
    refine ⟨hω, ?_, ?_⟩
    · rwa [componentPotential_eq_of_selectedField_eq hf i.1 hω hη]
    · rwa [dualRadius_eq_of_selectedField_eq hf i.1 hω hη]

/-- The sign-free contribution of a marked face, with zero outside the band. -/
def markedCoefficient (I : Set ℝ) (i : OddFaceIndex) (x : Lattice)
    (ω : Environment) : ℝ :=
  if ActiveAt I i x ω then unsignedNormalizedSummand i x ω else 0

/-- Evaluate the normalized band using a prescribed sign at every marked face. -/
def markedValue (I : Set ℝ) (x : Lattice) {s : Finset OddFaceIndex}
    (ω : Environment) (σ : s → Bool) : ℝ :=
  ∑ i : s, markedCoefficient I i.1 x ω * ComponentSigns.spin (σ i)

theorem measurable_markedValue (I : Set ℝ) (x : Lattice) {s : Finset OddFaceIndex}
    (σ : s → Bool) : Measurable (fun ω => markedValue I x ω σ) := by
  apply Finset.measurable_sum
  intro i _
  refine (Measurable.ite (measurableSet_activeAt I i.1 x) ?_ measurable_const).mul
    measurable_const
  unfold unsignedNormalizedSummand
  exact ((Nat.cast_continuous.measurable.comp (measurable_componentMultiplicity i.1.1)).inv).mul
    (Int.cast_continuous.measurable.comp (measurable_componentPotentialOrZero i.1.1 x))

theorem markedValue_eq_of_selectedField_eq (I : Set ℝ) (x : Lattice)
    {s : Finset OddFaceIndex} {ω η : Environment} (hf : selectedField ω = selectedField η)
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η) (σ : s → Bool) :
    markedValue I x ω σ = markedValue I x η σ := by
  apply Finset.sum_congr rfl
  intro i _
  unfold markedCoefficient
  rw [activeAt_iff_of_selectedField_eq hf,
    unsignedNormalizedSummand_eq_of_selectedField_eq hf hω hη i x]

theorem markedValue_eq_of_eq_on_active (I : Set ℝ) (x : Lattice)
    {s : Finset OddFaceIndex} {ω : Environment} {σ τ : s → Bool}
    (h : ∀ i : s, ActiveAt I i.1 x ω → σ i = τ i) :
    markedValue I x ω σ = markedValue I x ω τ := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : ActiveAt I i.1 x ω
  · rw [h i ha]
  · simp [markedCoefficient, ha]

theorem markedValue_actual (I : Set ℝ) (x : Lattice) {s : Finset OddFaceIndex}
    {ω : Environment} (hgood : GoodSeeds s ω) :
    markedValue I x ω (actualComponentSigns hgood ∘ componentIndex hgood) = cylinder I s x ω := by
  unfold markedValue cylinder markedCoefficient
  rw [← Finset.sum_coe_sort s]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases ha : ActiveAt I i.1 x ω
  · simp only [ha, if_true, Function.comp_apply, spin_actualComponentSigns_componentIndex]
    unfold unsignedNormalizedSummand normalizedSummand AEActualBandData.saturatedSummand
    ring
  · simp [ha]

/-- Two marks with the same physical-component index lie in one component. -/
theorem mem_complementComponent_of_componentIndex_eq {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) {i j : s}
    (hij : componentIndex hgood i = componentIndex hgood j) :
    j.1.1 ∈ complementComponent (normalizedHeight ω) i.1.1 := by
  have hj := (mem_componentSeeds j.1.2 (hgood j.1 j.2) j.1).mpr
    (seed_mem_complementComponent (normalizedHeight ω) j.1.1)
  change j.1 ∈ physicalComponent hgood j at hj
  have hc : physicalComponent hgood i = physicalComponent hgood j :=
    congrArg Subtype.val hij
  rw [← hc] at hj
  exact (mem_componentSeeds i.1.2 (hgood i.1 i.2) j.1).mp hj

/-- The dual radius is constant on a finite complementary component. -/
theorem dualRadius_eq_of_mem_complementComponent {h : Lattice → ℤ} {i j : Lattice}
    (hi : (complementComponent h i).Finite) (hj : (complementComponent h j).Finite)
    (hij : j ∈ complementComponent h i) : dualRadius h j hj = dualRadius h i hi := by
  let f : (Σ' C : Set Lattice, C.Finite) → ℝ := fun P =>
    1 + Metric.diam (integerToPlane '' {z | ¬ ZeroConnected
      (componentForm 1 (evenSpin h) P.1) z
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) P.2).anchor})
  have heq : (⟨complementComponent h j, hj⟩ : Σ' C : Set Lattice, C.Finite) =
      ⟨complementComponent h i, hi⟩ :=
    PSigma.ext (SaturatedActualPhase.complementComponent_eq_of_mem hij) (proof_irrel_heq _ _)
  change f ⟨complementComponent h j, hj⟩ = f ⟨complementComponent h i, hi⟩
  exact congrArg f heq

/-- Active marks of one physical component belong to the same radius band. -/
theorem not_activeAt_of_disjoint_of_componentIndex_eq {I J : Set ℝ} {x y : Lattice}
    {s : Finset OddFaceIndex} {ω : Environment} (hgood : GoodSeeds s ω)
    (hIJ : Disjoint I J) {i j : s} (hij : componentIndex hgood i = componentIndex hgood j)
    (hi : ActiveAt I i.1 x ω) (hj : ActiveAt J j.1 y ω) : False := by
  obtain ⟨hCi, _, hri⟩ := hi
  obtain ⟨hCj, _, hrj⟩ := hj
  have hr := dualRadius_eq_of_mem_complementComponent hCi hCj
    (mem_complementComponent_of_componentIndex_eq hgood hij)
  rw [hr] at hrj
  exact Set.disjoint_left.mp hIJ hri hrj

end

end SquareIce.ComponentBandBridge.RealRadiusCutoff
