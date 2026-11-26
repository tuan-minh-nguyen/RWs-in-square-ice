import SquareIce.TorusLimit.SourceJordanArm
import SquareIce.Components.ActualFullPlaneComponentStatistics

/-!
# Positive full-plane circuits and an actual component-radius tail

The source-shaped positive-circuit event is kept as an external probabilistic
input. This file proves the native steps which were separate previously:
its measurability, the deterministic trapping consequence for
`componentRadiusTop`, and the resulting explicit probability-mass estimates.

A `JordanNestedAlternatingCircuits` witness has a positive outer and a negative
inner actual signed agreement circuit. The inner circuit separates the seed;
the existing native Jordan/cut theorem therefore bounds the literal radius.
Consequently a lower bound `p` on the circuit event transports to both
`p ≤ π {R ≤ L}` and `π {R > L} ≤ 1 - p`. No polynomial DKKLM tail, Gibbs law,
or uniform positive-circuit theorem is proved here.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Set Filter Classical

namespace SquareIce

open Components ComponentBandBridge InfiniteVolume

/-- The full-plane event carrying a source-shaped positive outer and negative
inner nested pair of literal signed agreement circuits. -/
def actualNestedPositiveCircuitEvent (seed : Lattice) (r R : ℕ) : Set Environment :=
  {ω | Nonempty (JordanNestedAlternatingCircuits (normalizedHeight ω) seed r R)}

private def polygonOfCircuitLength (γ : List Lattice) (hγ : 5 ≤ γ.length) :
    Pick.LatticePolygon :=
  closedListPolygon γ.dropLast (by
    rw [List.length_dropLast]
    omega)

/-- A fixed signed circuit is a finite normalized-height-cylinder condition. -/
private lemma heightLocallyPersistent_signedAgreementCircuit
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

private lemma measurableSet_signedAgreementCircuit (κ : ℤ) (γ : List Lattice) :
    MeasurableSet {ω : Environment |
      SignedAgreementCircuit (normalizedHeight ω) κ γ} :=
  measurableSet_of_heightLocallyPersistent
    (heightLocallyPersistent_signedAgreementCircuit κ γ)

private def fixedNestedPositiveCircuitEvent (seed : Lattice) (r R : ℕ)
    (γ : List Lattice) (hγ : 5 ≤ γ.length)
    (δ : List Lattice) (hδ : 5 ≤ δ.length) : Set Environment :=
  {ω | CircuitInAnnulus seed r R γ ∧ CircuitInAnnulus seed r R δ ∧
    SignedAgreementCircuit (normalizedHeight ω) 1 γ ∧
    SignedAgreementCircuit (normalizedHeight ω) (-1) δ ∧
    Pick.toReal seed ∈ boundedComplementInterior (polygonOfCircuitLength δ hδ) ∧
    boundedComplementInterior (polygonOfCircuitLength δ hδ) ⊆
      boundedComplementInterior (polygonOfCircuitLength γ hγ)}

private lemma measurableSet_fixedNestedPositiveCircuitEvent
    (seed : Lattice) (r R : ℕ) (γ : List Lattice) (hγ : 5 ≤ γ.length)
    (δ : List Lattice) (hδ : 5 ≤ δ.length) :
    MeasurableSet (fixedNestedPositiveCircuitEvent seed r R γ hγ δ hδ) := by
  let P : Prop := CircuitInAnnulus seed r R γ ∧ CircuitInAnnulus seed r R δ ∧
    Pick.toReal seed ∈ boundedComplementInterior (polygonOfCircuitLength δ hδ) ∧
    boundedComplementInterior (polygonOfCircuitLength δ hδ) ⊆
      boundedComplementInterior (polygonOfCircuitLength γ hγ)
  have hset : fixedNestedPositiveCircuitEvent seed r R γ hγ δ hδ =
      if P then
        {ω : Environment | SignedAgreementCircuit (normalizedHeight ω) 1 γ} ∩
          {ω : Environment | SignedAgreementCircuit (normalizedHeight ω) (-1) δ}
      else ∅ := by
    by_cases hP : P
    · ext ω
      simp only [fixedNestedPositiveCircuitEvent, Set.mem_ofPred_eq, if_pos hP,
        Set.mem_inter_iff]
      constructor
      · rintro ⟨hγann, hδann, hγsigned, hδsigned, hinside, hnested⟩
        exact ⟨hγsigned, hδsigned⟩
      · rintro ⟨hγsigned, hδsigned⟩
        rcases hP with ⟨hγann, hδann, hinside, hnested⟩
        exact ⟨hγann, hδann, hγsigned, hδsigned, hinside, hnested⟩
    · ext ω
      simp only [fixedNestedPositiveCircuitEvent, Set.mem_ofPred_eq, if_neg hP,
        Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hγann, hδann, _hγsigned, _hδsigned, hinside, hnested⟩
        exact hP ⟨hγann, hδann, hinside, hnested⟩
      · intro h
        exact False.elim h
  rw [hset]
  split_ifs
  · exact (measurableSet_signedAgreementCircuit 1 γ).inter
      (measurableSet_signedAgreementCircuit (-1) δ)
  · exact MeasurableSet.empty

private lemma actualNestedPositiveCircuitEvent_eq_iUnion
    (seed : Lattice) (r R : ℕ) :
    actualNestedPositiveCircuitEvent seed r R =
      ⋃ (γ : List Lattice) (hγ : 5 ≤ γ.length)
        (δ : List Lattice) (hδ : 5 ≤ δ.length),
        fixedNestedPositiveCircuitEvent seed r R γ hγ δ hδ := by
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

/-- The source-shaped full-plane circuit event is Borel measurable in the
arrow-cylinder sigma algebra. -/
theorem measurableSet_actualNestedPositiveCircuitEvent
    (seed : Lattice) (r R : ℕ) :
    MeasurableSet (actualNestedPositiveCircuitEvent seed r R) := by
  rw [actualNestedPositiveCircuitEvent_eq_iUnion]
  exact MeasurableSet.iUnion fun γ => MeasurableSet.iUnion fun hγ =>
    MeasurableSet.iUnion fun δ => MeasurableSet.iUnion fun hδ =>
      measurableSet_fixedNestedPositiveCircuitEvent seed r R γ hγ δ hδ

/-- A native positive/inner-negative Jordan pair traps the actual component. -/
theorem componentRadiusTop_le_of_mem_actualNestedPositiveCircuitEvent
    {seed : Lattice} {L : ℝ} (hL : 64 ≤ L) {ω : Environment}
    (hω : ω ∈ actualNestedPositiveCircuitEvent seed 4 ⌊L / 8⌋₊) :
    componentRadiusTop (normalizedHeight ω) seed ≤ ENNReal.ofReal L := by
  rcases hω with ⟨A⟩
  rcases alternatingCutCircuits_of_jordanNestedAlternatingCircuits A with
    ⟨γ, δ, _hγann, _hδann, _hγ, _hδ, _hdisjoint, _hγsep, hδsep⟩
  exact componentRadiusTop_le_of_circuitSeparates hL hδsep

/-- Positive circuit mass is a lower bound for actual bounded-radius mass. -/
theorem measure_nestedPositiveCircuit_le_measure_radius_le
    (D : StationaryModel) (seed : Lattice) {L : ℝ} (hL : 64 ≤ L) :
    D.π (actualNestedPositiveCircuitEvent seed 4 ⌊L / 8⌋₊) ≤
      D.π {ω | componentRadiusTop (normalizedHeight ω) seed ≤ ENNReal.ofReal L} := by
  apply measure_mono
  intro ω hω
  exact componentRadiusTop_le_of_mem_actualNestedPositiveCircuitEvent hL hω

/-- A circuit-mass lower bound gives an explicit upper radius-tail bound. -/
theorem measure_radius_gt_le_one_sub_of_circuit_mass_le
    (D : StationaryModel) (seed : Lattice) {L : ℝ} (hL : 64 ≤ L)
    {p : ℝ≥0∞} (hp : p ≤ D.π (actualNestedPositiveCircuitEvent seed 4 ⌊L / 8⌋₊)) :
    D.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤
      1 - p := by
  have hsub : {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ⊆
      (actualNestedPositiveCircuitEvent seed 4 ⌊L / 8⌋₊)ᶜ := by
    intro ω hω hA
    exact (not_lt_of_ge
      (componentRadiusTop_le_of_mem_actualNestedPositiveCircuitEvent hL hA)) hω
  calc
    D.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤
        D.π (actualNestedPositiveCircuitEvent seed 4 ⌊L / 8⌋₊)ᶜ :=
      measure_mono hsub
    _ = 1 - D.π (actualNestedPositiveCircuitEvent seed 4 ⌊L / 8⌋₊) := by
      rw [measure_compl (measurableSet_actualNestedPositiveCircuitEvent seed 4 _)
        (measure_ne_top _ _)]
      simp
    _ ≤ 1 - p := tsub_le_tsub_left hp 1

/-- External uniform positive-circuit input. It asserts no radius estimate. -/
structure ActualUniformPositiveCircuitInput (D : StationaryModel) where
  mass : ℝ≥0∞
  mass_pos : 0 < mass
  circuit_mass_le : ∀ (seed : Lattice) (L : ℝ), 512 ≤ L →
    mass ≤ D.π (actualNestedPositiveCircuitEvent seed 4 ⌊L / 8⌋₊)

namespace ActualUniformPositiveCircuitInput

variable {D : StationaryModel} (P : ActualUniformPositiveCircuitInput D)

/-- The same uniform mass charges every actual bounded-radius event.
The scale restriction leaves room for separated ratio-two inner and outer
annuli in the source circuit estimate. -/
theorem measure_radius_le_ge (seed : Lattice) {L : ℝ} (hL : 512 ≤ L) :
    P.mass ≤ D.π {ω | componentRadiusTop (normalizedHeight ω) seed ≤
      ENNReal.ofReal L} :=
  (P.circuit_mass_le seed L hL).trans
    (measure_nestedPositiveCircuit_le_measure_radius_le D seed (by linarith))

/-- The positive-circuit law also charges actual component finiteness at every
seed. This is a positive-mass assertion, not an almost-sure finiteness proof. -/
theorem measure_finiteComponentAt_ge (seed : Lattice) :
    P.mass ≤ D.π {ω | FiniteComponentAt seed ω} := by
  apply (P.circuit_mass_le seed 512 (by norm_num)).trans
  apply measure_mono
  intro ω hω
  by_contra hC
  have hr := componentRadiusTop_le_of_mem_actualNestedPositiveCircuitEvent
    (show (64 : ℝ) ≤ 512 by norm_num) hω
  have htop : ¬ componentRadiusTop (normalizedHeight ω) seed ≤
      ENNReal.ofReal (512 : ℝ) := by
    rw [componentRadiusTop_of_infinite hC]
    simp
  exact htop hr

include P

/-- In particular, every actual bounded-radius event at the packaged scales
has strictly positive mass. -/
theorem measure_radius_le_pos (seed : Lattice) {L : ℝ} (hL : 512 ≤ L) :
    0 < D.π {ω | componentRadiusTop (normalizedHeight ω) seed ≤ ENNReal.ofReal L} :=
  lt_of_lt_of_le P.mass_pos (P.measure_radius_le_ge seed hL)

/-- Consequently, actual component finiteness has positive mass at every seed. -/
theorem measure_finiteComponentAt_pos (seed : Lattice) :
    0 < D.π {ω | FiniteComponentAt seed ω} :=
  lt_of_lt_of_le P.mass_pos (P.measure_finiteComponentAt_ge seed)

/-- The literal all-seed radius-tail consequence of the positive-circuit law. -/
theorem measure_radius_gt_le (seed : Lattice) {L : ℝ} (hL : 512 ≤ L) :
    D.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤
      1 - P.mass :=
  measure_radius_gt_le_one_sub_of_circuit_mass_le D seed (by linarith)
    (P.circuit_mass_le seed L hL)

end ActualUniformPositiveCircuitInput

end SquareIce
