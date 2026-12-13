import SquareIce.Components.Annuli.ActualPositiveCircuitRadius
import SquareIce.Components.CellSymmetry.ActualCelisoSymmetry

/-!
# Both orientations of the source nested-circuit event

The source protective event has no preferred orientation: it asks for two
nested opposite-sign circuits, either positive outside/negative inside or
negative outside/positive inside. This file keeps those two events and their
probabilities separate. Both give the same inner-circuit radius bound.

Global arrow reversal is not a sign interchange for these events: it negates
normalized height but preserves `evenSpin`. We prove the resulting reversal
invariance explicitly, and do not claim equality of the two orientation masses.
No `ShellConstantAt` inclusion is asserted here.
-/


open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Set Filter Classical

namespace SquareIce

open Components ComponentBandBridge InfiniteVolume

/-- A Jordan-nested pair with the two selected signs kept as parameters. -/
structure JordanNestedSignedCircuits (h : ℤ × ℤ → ℤ) (seed : ℤ × ℤ)
    (r R : ℕ) (outerSign innerSign : ℤ) where
  outer : List (ℤ × ℤ)
  inner : List (ℤ × ℤ)
  outer_ann : CircuitInAnnulus seed r R outer
  inner_ann : CircuitInAnnulus seed r R inner
  outer_signed : SignedAgreementCircuit h outerSign outer
  inner_signed : SignedAgreementCircuit h innerSign inner
  inner_inside : Pick.toReal seed ∈
    boundedComplementInterior (agreementCircuitPolygon inner_signed)
  nested : boundedComplementInterior (agreementCircuitPolygon inner_signed) ⊆
    boundedComplementInterior (agreementCircuitPolygon outer_signed)

/-- The native cylinder event for a prescribed pair of outer/inner signs. -/
def actualNestedSignedCircuitEvent (seed : Lattice) (r R : ℕ)
    (outerSign innerSign : ℤ) : Set Environment :=
  {ω | Nonempty (JordanNestedSignedCircuits
    (normalizedHeight ω) seed r R outerSign innerSign)}

/-- The source-shaped union of the two opposite orientations. -/
def actualTwoOrientationNestedCircuitEvent
    (seed : Lattice) (r R : ℕ) : Set Environment :=
  actualNestedSignedCircuitEvent seed r R 1 (-1) ∪
    actualNestedSignedCircuitEvent seed r R (-1) 1

/-- The existing positive-circuit event is the `+1,-1` orientation. -/
def JordanNestedSignedCircuits.toLegacy
    {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ} {r R : ℕ}
    (A : JordanNestedSignedCircuits h seed r R 1 (-1)) :
    JordanNestedAlternatingCircuits h seed r R where
  outer := A.outer
  inner := A.inner
  outer_ann := A.outer_ann
  inner_ann := A.inner_ann
  outer_signed := A.outer_signed
  inner_signed := A.inner_signed
  inner_inside := A.inner_inside
  nested := A.nested

/-- The legacy positive pair can be viewed in the signed-parametric family. -/
def JordanNestedAlternatingCircuits.toSigned
    {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ} {r R : ℕ}
    (A : JordanNestedAlternatingCircuits h seed r R) :
    JordanNestedSignedCircuits h seed r R 1 (-1) where
  outer := A.outer
  inner := A.inner
  outer_ann := A.outer_ann
  inner_ann := A.inner_ann
  outer_signed := A.outer_signed
  inner_signed := A.inner_signed
  inner_inside := A.inner_inside
  nested := A.nested

@[simp] theorem actualNestedSignedCircuitEvent_one_neg_one (seed : Lattice) (r R : ℕ) :
    actualNestedSignedCircuitEvent seed r R 1 (-1) =
      actualNestedPositiveCircuitEvent seed r R := by
  ext ω
  constructor
  · rintro ⟨A⟩
    exact ⟨A.toLegacy⟩
  · rintro ⟨A⟩
    exact ⟨A.toSigned⟩

/-- Every prescribed-orientation circuit event is an arrow-cylinder event. -/
theorem measurableSet_actualNestedSignedCircuitEvent
    (seed : Lattice) (r R : ℕ) (outerSign innerSign : ℤ) :
    MeasurableSet (actualNestedSignedCircuitEvent seed r R outerSign innerSign) := by
  unfold actualNestedSignedCircuitEvent
  apply measurableSet_of_heightLocallyPersistent
  rintro ω ⟨A⟩
  refine ⟨A.outer.toFinset ∪ A.inner.toFinset, fun η hη => ?_⟩
  obtain ⟨ho, hi⟩ := A.outer_signed.pair_of_height_eq
    (g := normalizedHeight η) A.inner_signed hη
  exact ⟨⟨A.outer, A.inner, A.outer_ann, A.inner_ann, ho, hi, A.inner_inside, A.nested⟩⟩

/-- The union of the two orientations is measurable without a sign-flip law. -/
theorem measurableSet_actualTwoOrientationNestedCircuitEvent
    (seed : Lattice) (r R : ℕ) :
    MeasurableSet (actualTwoOrientationNestedCircuitEvent seed r R) :=
  (measurableSet_actualNestedSignedCircuitEvent seed r R 1 (-1)).union
    (measurableSet_actualNestedSignedCircuitEvent seed r R (-1) 1)

/-- The inner circuit of either orientation traps the component at the root. -/
theorem componentRadiusTop_le_of_mem_actualNestedSignedCircuitEvent
    {seed : Lattice} {L : ℝ} (hL : 64 ≤ L) {ω : Environment}
    {outerSign innerSign : ℤ}
    (hω : ω ∈ actualNestedSignedCircuitEvent
      seed 4 ⌊L / 8⌋₊ outerSign innerSign) :
    componentRadiusTop (normalizedHeight ω) seed ≤ ENNReal.ofReal L := by
  rcases hω with ⟨A⟩
  have hsep : CircuitSeparates (normalizedHeight ω) seed A.inner ⌊L / 8⌋₊ :=
    circuitSeparates_of_mem_boundedComplementInterior
      A.inner_signed A.inner_ann A.inner_inside
  exact componentRadiusTop_le_of_circuitSeparates hL hsep

/-- Both orientations have exactly the same radius conclusion, by geometry. -/
theorem componentRadiusTop_le_of_mem_actualTwoOrientationNestedCircuitEvent
    {seed : Lattice} {L : ℝ} (hL : 64 ≤ L) {ω : Environment}
    (hω : ω ∈ actualTwoOrientationNestedCircuitEvent seed 4 ⌊L / 8⌋₊) :
    componentRadiusTop (normalizedHeight ω) seed ≤ ENNReal.ofReal L := by
  rcases hω with hω | hω <;>
    exact componentRadiusTop_le_of_mem_actualNestedSignedCircuitEvent hL hω

/-- Existing positive-circuit mass also charges the two-orientation event. -/
theorem measure_nestedPositiveCircuit_le_measure_twoOrientation
    (D : StationaryModel) (seed : Lattice) (r R : ℕ) :
    D.π (actualNestedPositiveCircuitEvent seed r R) ≤
      D.π (actualTwoOrientationNestedCircuitEvent seed r R) := by
  rw [← actualNestedSignedCircuitEvent_one_neg_one]
  exact measure_mono Set.subset_union_left

/-- A lower mass bound for either orientation controls failure of their union.
No equality or lower bound for the opposite orientation is inferred. -/
theorem measure_twoOrientation_compl_le_one_sub_of_positive_mass_le
    (D : StationaryModel) (seed : Lattice) (r R : ℕ) {p : ℝ≥0∞}
    (hp : p ≤ D.π (actualNestedPositiveCircuitEvent seed r R)) :
    D.π (actualTwoOrientationNestedCircuitEvent seed r R)ᶜ ≤ 1 - p := by
  have hm : p ≤ D.π (actualTwoOrientationNestedCircuitEvent seed r R) :=
    hp.trans (measure_nestedPositiveCircuit_le_measure_twoOrientation D seed r R)
  rw [measure_compl (measurableSet_actualTwoOrientationNestedCircuitEvent seed r R)
    (measure_ne_top _ _)]
  simp only [measure_univ]
  exact tsub_le_tsub_left hm 1

/-- The corresponding literal component-radius failure estimate. -/
theorem measure_radius_gt_le_one_sub_of_twoOrientation_mass
    (D : StationaryModel) (seed : Lattice) {L : ℝ} (hL : 64 ≤ L) {p : ℝ≥0∞}
    (hp : p ≤ D.π (actualTwoOrientationNestedCircuitEvent seed 4 ⌊L / 8⌋₊)) :
    D.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤
      1 - p := by
  have hsub : {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ⊆
      (actualTwoOrientationNestedCircuitEvent seed 4 ⌊L / 8⌋₊)ᶜ := by
    intro ω hω hA
    exact (not_lt_of_ge
      (componentRadiusTop_le_of_mem_actualTwoOrientationNestedCircuitEvent hL hA)) hω
  calc
    D.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤
        D.π (actualTwoOrientationNestedCircuitEvent seed 4 ⌊L / 8⌋₊)ᶜ :=
      measure_mono hsub
    _ = 1 - D.π (actualTwoOrientationNestedCircuitEvent seed 4 ⌊L / 8⌋₊) := by
      rw [measure_compl (measurableSet_actualTwoOrientationNestedCircuitEvent seed 4 _)
        (measure_ne_top _ _)]
      simp
    _ ≤ 1 - p := tsub_le_tsub_left hp 1

/-- Uniform positive-circuit input controls failure of the complete
source-shaped union, without supplying any opposite-orientation mass. -/
theorem measure_twoOrientation_compl_le_of_uniformPositiveInput
    (D : StationaryModel) (P : ActualUniformPositiveCircuitInput D)
    (seed : Lattice) (L : ℝ) (hL : 512 ≤ L) :
    D.π (actualTwoOrientationNestedCircuitEvent seed 4 ⌊L / 8⌋₊)ᶜ ≤ 1 - P.mass :=
  measure_twoOrientation_compl_le_one_sub_of_positive_mass_le D seed 4 _
    (P.circuit_mass_le seed L hL)

/-- The same existing input also gives the two-orientation radius-tail form. -/
theorem measure_radius_gt_le_of_uniformPositiveInput_twoOrientation
    (D : StationaryModel) (P : ActualUniformPositiveCircuitInput D)
    (seed : Lattice) (L : ℝ) (hL : 512 ≤ L) :
    D.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤
      1 - P.mass := by
  have hp : P.mass ≤
      D.π (actualTwoOrientationNestedCircuitEvent seed 4 ⌊L / 8⌋₊) :=
    (P.circuit_mass_le seed L hL).trans
      (measure_nestedPositiveCircuit_le_measure_twoOrientation D seed 4 _)
  exact measure_radius_gt_le_one_sub_of_twoOrientation_mass D seed (by linarith) hp

/-- Signed agreement circuits are unchanged by global arrow reversal. -/
theorem signedAgreementCircuit_reverse_iff (ω : Environment) (κ : ℤ) (γ : List Lattice) :
    SignedAgreementCircuit (normalizedHeight (SquareIce.reverse ω)) κ γ ↔
      SignedAgreementCircuit (normalizedHeight ω) κ γ := by
  constructor
  · intro C
    exact C.of_evenSpin_eq fun _ _ hz => (CelisoSymmetry.evenSpin_reverse ω hz).symm
  · intro C
    exact C.of_evenSpin_eq fun _ _ hz => CelisoSymmetry.evenSpin_reverse ω hz

/-- Reversal preserves the polygon interiors and all signed-pair data. -/
def JordanNestedSignedCircuits.reverse
    {ω : Environment} {seed : Lattice} {r R : ℕ} {outerSign innerSign : ℤ}
    (A : JordanNestedSignedCircuits (normalizedHeight ω) seed r R outerSign innerSign) :
    JordanNestedSignedCircuits (normalizedHeight (SquareIce.reverse ω))
      seed r R outerSign innerSign where
  outer := A.outer
  inner := A.inner
  outer_ann := A.outer_ann
  inner_ann := A.inner_ann
  outer_signed := (signedAgreementCircuit_reverse_iff ω _ _).mpr A.outer_signed
  inner_signed := (signedAgreementCircuit_reverse_iff ω _ _).mpr A.inner_signed
  inner_inside := A.inner_inside
  nested := A.nested

/-- In particular reversal does not turn positive circuits into negative ones;
it leaves each prescribed-orientation event invariant. -/
theorem actualNestedSignedCircuitEvent_reverse (seed : Lattice) (r R : ℕ)
    (outerSign innerSign : ℤ) (ω : Environment) :
    SquareIce.reverse ω ∈ actualNestedSignedCircuitEvent
      seed r R outerSign innerSign ↔
    ω ∈ actualNestedSignedCircuitEvent seed r R outerSign innerSign := by
  constructor
  · rintro ⟨A⟩
    have h := A.reverse
    rw [SquareIce.reverse_reverse] at h
    exact ⟨h⟩
  · rintro ⟨A⟩
    exact ⟨A.reverse⟩

end SquareIce
