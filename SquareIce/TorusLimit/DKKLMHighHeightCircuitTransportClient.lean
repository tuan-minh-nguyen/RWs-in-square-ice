import SquareIce.TorusLimit.DKKLMHighHeightCircuitTransport
import SquareIce.TorusLimit.SmallScaleCircuitWitnesses
import SquareIce.Components.NestedTent

set_option warningAsError true

/-!
# Concrete nonvacuity of the 44-level geometric interface

The Manhattan-radius height is a normalized one-Lipschitz square-ice height.
On it, the 44 concentric even diamonds of radii `12,14,...,98` form an actual
`IntermediateLevelCircuitFamily`.  This is a geometric nonvacuity client only:
it is not a full-plane realization and does not supply the high-height
counting bound on a prescribed square-ice exterior fibre.
-/

open SquareIce Environment.Torus MeasureTheory
open InfiniteVolume
open SquareIce.DKKLMIntermediateLevelGeometry
open SquareIce.TorusLimit.DKKLMAuxiliary.SmallScaleWitnesses
open SquareIce.PartialCircuitBlocking

namespace SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport.Client

/-- The normalized height given by Manhattan distance from the origin. -/
def radialHeight (z : Lattice) : ℤ := NestedTent.radius z

lemma radialHeight_zero : radialHeight 0 = 0 := by
  norm_num [radialHeight, NestedTent.radius]

lemma radialHeight_oneLipschitz : OneLipschitz radialHeight := by
  intro x y hxy
  rw [abs_sub_comm]
  apply (abs_eq (by omega : (0 : ℤ) ≤ 1)).mpr
  rcases NestedTent.radius_adjacent hxy with h | h
  · left
    simp only [radialHeight]
    omega
  · right
    simp only [radialHeight]
    omega

/-- Every vertex of the radius-`n` diamond has radial height `n`. -/
lemma radialHeight_of_mem_diamond {n : ℕ} {z : Lattice} (hz : z ∈ diamond n) :
    radialHeight z = (n : ℤ) := by
  have h := diamond_natAbs_sum hz
  simp only [radialHeight, NestedTent.radius, Int.abs_eq_natAbs]
  exact_mod_cast h

/-- The natural radius of the `i`th intermediate circuit. -/
def intermediateRadius (i : Fin 44) : ℕ := 12 + 2 * (i : ℕ)

lemma intermediateRadius_cast (i : Fin 44) :
    (intermediateRadius i : ℤ) = dkklmIntermediateLevel i := by
  simp [intermediateRadius, dkklmIntermediateLevel]

lemma intermediateRadius_ne_zero (i : Fin 44) : intermediateRadius i ≠ 0 := by
  simp [intermediateRadius]

lemma even_intermediateRadius (i : Fin 44) : Even (intermediateRadius i) := by
  refine ⟨6 + (i : ℕ), ?_⟩
  dsimp [intermediateRadius]
  omega

lemma intermediateRadius_bounds (i : Fin 44) :
    12 ≤ intermediateRadius i ∧ intermediateRadius i ≤ 98 := by
  have hi := i.isLt
  simp only [intermediateRadius]
  omega

/-- An actual signed diamond circuit at its radial height level. -/
lemma signedAgreementCircuit_diamond_radialHeight {n : ℕ}
    (hn : n ≠ 0) (hneven : Even n) :
    SignedAgreementCircuit radialHeight (signPow ((n : ℤ) / 2)) (diamond n) := by
  have hshape := diamond_observationShape hn hneven
  have hspin : ∀ z ∈ diamond n,
      evenSpin radialHeight z = signPow ((n : ℤ) / 2) := by
    intro z hz
    rw [evenSpin, radialHeight_of_mem_diamond hz]
  refine ⟨?_, hshape.2.2.1, hshape.2.2.2.1, hshape.2.2.2.2⟩
  refine ⟨?_, ?_⟩
  · rw [List.forall_iff_forall_mem]
    intro z hz
    exact ⟨List.forall_iff_forall_mem.mp hshape.1 z hz, hspin z hz⟩
  · exact hshape.2.1.imp_of_mem_imp (fun u v hu hv huv =>
      ⟨huv.1, huv.2, (hspin u hu).trans (hspin v hv).symm⟩)

/-- An exact-level circuit on the radial height. -/
lemma exactLevelAgreementCircuit_diamond_radialHeight {n : ℕ}
    (hn : n ≠ 0) (hneven : Even n) :
    ExactLevelAgreementCircuit radialHeight (n : ℤ) (diamond n) := by
  exact ⟨signedAgreementCircuit_diamond_radialHeight hn hneven,
    fun z hz => radialHeight_of_mem_diamond hz⟩

/-- A radius-`n` diamond lies in every annulus with twice the inner radius at
most `n` and outer radius at least `n`. -/
lemma diamond_circuitInAnnulus {n r R : ℕ}
    (hr : 2 * r ≤ n) (hR : n ≤ R) :
    CircuitInAnnulus 0 r R (diamond n) := by
  rw [CircuitInAnnulus, List.forall_iff_forall_mem]
  intro z hz
  have hu : latticeRadius 0 z ≤ R := (latticeRadius_le hz).trans hR
  refine ⟨mem_centeredFaceBox_of_latticeRadius_le hu, ?_⟩
  have hl := two_mul_latticeRadius_ge hz
  omega

/-- A concrete family of 44 nested signed diamonds at the prescribed DKKLM
levels.  The common annulus `[6,98]` contains every circuit. -/
def concreteIntermediateLevelFamily :
    IntermediateLevelCircuitFamily radialHeight 0 6 98 where
  circuit i := diamond (intermediateRadius i)
  exactLevel i := by
    rw [← intermediateRadius_cast i]
    exact exactLevelAgreementCircuit_diamond_radialHeight
      (intermediateRadius_ne_zero i) (even_intermediateRadius i)
  annulus i := by
    have hb := intermediateRadius_bounds i
    exact diamond_circuitInAnnulus (by omega) hb.2
  surrounds i := by
    let n := intermediateRadius i
    have hn : n ≠ 0 := intermediateRadius_ne_zero i
    have he : Even n := even_intermediateRadius i
    have hs := centredDiamond_mem_boundedComplementInterior (0 : Lattice)
      (by norm_num [EvenFace]) hn he
    change Pick.toReal 0 ∈ boundedComplementInterior
      (agreementCircuitPolygon (signedAgreementCircuit_diamond_radialHeight hn he))
    simpa only [agreementCircuitPolygon, signedCircuitPolygon, centredDiamond,
      List.map_map, Function.comp_def, zero_add, List.map_id'] using hs

/-- The concrete family's first odd-index circuit is genuinely negative. -/
theorem concreteIntermediateLevelFamily_negative_one :
    SignedAgreementCircuit radialHeight (-1)
      (concreteIntermediateLevelFamily.circuit ⟨1, by omega⟩) :=
  concreteIntermediateLevelFamily.negative_of_odd_index _ (j := 0) (by decide)

/-- The concrete family uses the accepted unconditional pairwise Jordan
nesting theorem: no outer-vertex premise is needed. -/
theorem concreteIntermediateLevelFamily_nested (i j : Fin 44) :
    boundedComplementInterior
        (agreementCircuitPolygon (concreteIntermediateLevelFamily.exactLevel i).1) ⊆
      boundedComplementInterior
        (agreementCircuitPolygon (concreteIntermediateLevelFamily.exactLevel j).1) ∨
    boundedComplementInterior
        (agreementCircuitPolygon (concreteIntermediateLevelFamily.exactLevel j).1) ⊆
      boundedComplementInterior
        (agreementCircuitPolygon (concreteIntermediateLevelFamily.exactLevel i).1) :=
  concreteIntermediateLevelFamily.nested i j

end SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport.Client
