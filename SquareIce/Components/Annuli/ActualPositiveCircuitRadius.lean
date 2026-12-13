import SquareIce.TorusLimit.SourceJordanArm
import SquareIce.Components.Heights.ActualFullPlaneComponentStatistics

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


open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Set Filter Classical

namespace SquareIce

open Components ComponentBandBridge InfiniteVolume

/-- The full-plane event carrying a source-shaped positive outer and negative
inner nested pair of literal signed agreement circuits. -/
def actualNestedPositiveCircuitEvent (seed : Lattice) (r R : ℕ) : Set Environment :=
  {ω | Nonempty (JordanNestedAlternatingCircuits (normalizedHeight ω) seed r R)}

/-- The source-shaped full-plane circuit event is Borel measurable in the
arrow-cylinder sigma algebra. -/
theorem measurableSet_actualNestedPositiveCircuitEvent
    (seed : Lattice) (r R : ℕ) :
    MeasurableSet (actualNestedPositiveCircuitEvent seed r R) := by
  unfold actualNestedPositiveCircuitEvent
  apply measurableSet_of_heightLocallyPersistent
  rintro ω ⟨A⟩
  refine ⟨A.outer.toFinset ∪ A.inner.toFinset, fun η hη => ?_⟩
  obtain ⟨ho, hi⟩ := A.outer_signed.pair_of_height_eq
    (g := normalizedHeight η) A.inner_signed hη
  exact ⟨⟨A.outer, A.inner, A.outer_ann, A.inner_ann, ho, hi, A.inner_inside, A.nested⟩⟩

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
