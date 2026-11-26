import SquareIce.Components.ActualPositiveCircuitRadius
import SquareIce.Components.ActualCelisoSymmetry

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

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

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

private def polygonOfSignedCircuitLength (γ : List Lattice) (hγ : 5 ≤ γ.length) :
    Pick.LatticePolygon :=
  closedListPolygon γ.dropLast (by
    rw [List.length_dropLast]
    omega)

private lemma heightLocallyPersistent_signedAgreementCircuit'
    (κ : ℤ) (γ : List Lattice) :
    HeightLocallyPersistent
      (fun ω => SignedAgreementCircuit (normalizedHeight ω) κ γ) := by
  intro ω hC
  refine ⟨γ.toFinset, ?_⟩
  intro η hη
  have hheight (z : Lattice) (hz : z ∈ γ) :
      normalizedHeight η z = normalizedHeight ω z :=
    hη z (List.mem_toFinset.mpr hz)
  have hspin (z : Lattice) (hz : z ∈ γ) :
      evenSpin (normalizedHeight η) z = evenSpin (normalizedHeight ω) z := by
    simp only [evenSpin]
    rw [hheight z hz]
  rcases hC with ⟨⟨hvertices, hchain⟩, hhead, hnodup, hlength⟩
  refine ⟨⟨?_, ?_⟩, hhead, hnodup, hlength⟩
  · rw [List.forall_iff_forall_mem] at hvertices ⊢
    intro z hz
    exact ⟨(hvertices z hz).1, (hspin z hz).trans (hvertices z hz).2⟩
  · apply hchain.imp_of_mem_imp
    intro u v hu hv huv
    refine ⟨huv.1, huv.2.1, ?_⟩
    exact (hspin u hu).trans (huv.2.2.trans (hspin v hv).symm)

private lemma measurableSet_signedAgreementCircuit' (κ : ℤ) (γ : List Lattice) :
    MeasurableSet {ω : Environment |
      SignedAgreementCircuit (normalizedHeight ω) κ γ} :=
  measurableSet_of_heightLocallyPersistent
    (heightLocallyPersistent_signedAgreementCircuit' κ γ)

private def fixedNestedSignedCircuitEvent (seed : Lattice) (r R : ℕ)
    (outerSign innerSign : ℤ) (γ : List Lattice) (hγ : 5 ≤ γ.length)
    (δ : List Lattice) (hδ : 5 ≤ δ.length) : Set Environment :=
  {ω | CircuitInAnnulus seed r R γ ∧ CircuitInAnnulus seed r R δ ∧
    SignedAgreementCircuit (normalizedHeight ω) outerSign γ ∧
    SignedAgreementCircuit (normalizedHeight ω) innerSign δ ∧
    Pick.toReal seed ∈ boundedComplementInterior
      (polygonOfSignedCircuitLength δ hδ) ∧
    boundedComplementInterior (polygonOfSignedCircuitLength δ hδ) ⊆
      boundedComplementInterior (polygonOfSignedCircuitLength γ hγ)}

private lemma measurableSet_fixedNestedSignedCircuitEvent
    (seed : Lattice) (r R : ℕ) (outerSign innerSign : ℤ)
    (γ : List Lattice) (hγ : 5 ≤ γ.length)
    (δ : List Lattice) (hδ : 5 ≤ δ.length) :
    MeasurableSet (fixedNestedSignedCircuitEvent
      seed r R outerSign innerSign γ hγ δ hδ) := by
  let P : Prop := CircuitInAnnulus seed r R γ ∧ CircuitInAnnulus seed r R δ ∧
    Pick.toReal seed ∈ boundedComplementInterior
      (polygonOfSignedCircuitLength δ hδ) ∧
    boundedComplementInterior (polygonOfSignedCircuitLength δ hδ) ⊆
      boundedComplementInterior (polygonOfSignedCircuitLength γ hγ)
  have hset : fixedNestedSignedCircuitEvent
      seed r R outerSign innerSign γ hγ δ hδ =
      if P then
        {ω : Environment | SignedAgreementCircuit (normalizedHeight ω) outerSign γ} ∩
          {ω : Environment | SignedAgreementCircuit (normalizedHeight ω) innerSign δ}
      else ∅ := by
    by_cases hP : P
    · ext ω
      simp only [fixedNestedSignedCircuitEvent, Set.mem_ofPred_eq, if_pos hP,
        Set.mem_inter_iff]
      constructor
      · rintro ⟨hγann, hδann, hγsigned, hδsigned, hinside, hnested⟩
        exact ⟨hγsigned, hδsigned⟩
      · rintro ⟨hγsigned, hδsigned⟩
        rcases hP with ⟨hγann, hδann, hinside, hnested⟩
        exact ⟨hγann, hδann, hγsigned, hδsigned, hinside, hnested⟩
    · ext ω
      simp only [fixedNestedSignedCircuitEvent, Set.mem_ofPred_eq, if_neg hP,
        Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hγann, hδann, _hγsigned, _hδsigned, hinside, hnested⟩
        exact hP ⟨hγann, hδann, hinside, hnested⟩
      · intro h
        exact False.elim h
  rw [hset]
  split_ifs
  · exact (measurableSet_signedAgreementCircuit' outerSign γ).inter
      (measurableSet_signedAgreementCircuit' innerSign δ)
  · exact MeasurableSet.empty

private lemma actualNestedSignedCircuitEvent_eq_iUnion
    (seed : Lattice) (r R : ℕ) (outerSign innerSign : ℤ) :
    actualNestedSignedCircuitEvent seed r R outerSign innerSign =
      ⋃ (γ : List Lattice) (hγ : 5 ≤ γ.length)
        (δ : List Lattice) (hδ : 5 ≤ δ.length),
        fixedNestedSignedCircuitEvent
          seed r R outerSign innerSign γ hγ δ hδ := by
  ext ω
  constructor
  · rintro ⟨A⟩
    have hγ : 5 ≤ A.outer.length := A.outer_signed.2.2.2
    have hδ : 5 ≤ A.inner.length := A.inner_signed.2.2.2
    refine Set.mem_iUnion.mpr ⟨A.outer, Set.mem_iUnion.mpr ⟨hγ,
      Set.mem_iUnion.mpr ⟨A.inner, Set.mem_iUnion.mpr ⟨hδ, ?_⟩⟩⟩⟩
    exact ⟨A.outer_ann, A.inner_ann, A.outer_signed, A.inner_signed,
      A.inner_inside, A.nested⟩
  · intro hω
    simp only [Set.mem_iUnion] at hω
    rcases hω with ⟨γ, hγ, δ, hδ, hγann, hδann, hγsigned, hδsigned,
      hinside, hnested⟩
    exact ⟨{
      outer := γ
      inner := δ
      outer_ann := hγann
      inner_ann := hδann
      outer_signed := hγsigned
      inner_signed := hδsigned
      inner_inside := hinside
      nested := hnested }⟩

/-- Every prescribed-orientation circuit event is an arrow-cylinder event. -/
theorem measurableSet_actualNestedSignedCircuitEvent
    (seed : Lattice) (r R : ℕ) (outerSign innerSign : ℤ) :
    MeasurableSet (actualNestedSignedCircuitEvent seed r R outerSign innerSign) := by
  rw [actualNestedSignedCircuitEvent_eq_iUnion]
  exact MeasurableSet.iUnion fun γ => MeasurableSet.iUnion fun hγ =>
    MeasurableSet.iUnion fun δ => MeasurableSet.iUnion fun hδ =>
      measurableSet_fixedNestedSignedCircuitEvent
        seed r R outerSign innerSign γ hγ δ hδ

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
  · rintro ⟨⟨hvertices, hchain⟩, hhead, hnodup, hlength⟩
    refine ⟨⟨?_, ?_⟩, hhead, hnodup, hlength⟩
    · rw [List.forall_iff_forall_mem] at hvertices ⊢
      intro z hz
      have hs := CelisoSymmetry.evenSpin_reverse ω (hvertices z hz).1
      exact ⟨(hvertices z hz).1, hs.symm.trans (hvertices z hz).2⟩
    · apply hchain.imp_of_mem_imp
      intro u v hu hv huv
      have huv' := huv.2.2
      have hsu := CelisoSymmetry.evenSpin_reverse ω
        (List.forall_iff_forall_mem.mp hvertices u hu).1
      have hsv := CelisoSymmetry.evenSpin_reverse ω
        (List.forall_iff_forall_mem.mp hvertices v hv).1
      exact ⟨huv.1, huv.2.1, hsu.symm.trans (huv'.trans hsv)⟩
  · rintro ⟨⟨hvertices, hchain⟩, hhead, hnodup, hlength⟩
    refine ⟨⟨?_, ?_⟩, hhead, hnodup, hlength⟩
    · rw [List.forall_iff_forall_mem] at hvertices ⊢
      intro z hz
      have hs := CelisoSymmetry.evenSpin_reverse ω (hvertices z hz).1
      exact ⟨(hvertices z hz).1, hs.trans (hvertices z hz).2⟩
    · apply hchain.imp_of_mem_imp
      intro u v hu hv huv
      have huv' := huv.2.2
      have hsu := CelisoSymmetry.evenSpin_reverse ω
        (List.forall_iff_forall_mem.mp hvertices u hu).1
      have hsv := CelisoSymmetry.evenSpin_reverse ω
        (List.forall_iff_forall_mem.mp hvertices v hv).1
      exact ⟨huv.1, huv.2.1, hsu.trans (huv'.trans hsv.symm)⟩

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
