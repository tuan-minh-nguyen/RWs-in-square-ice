import SquareIce.TorusLimit.E8PlanarCircuitTransport
import SquareIce.TorusLimit.DKKLMIntermediateLevelNesting

set_option warningAsError true

/-!
# The 44-level high-height input for the both-zero circuit law

This module joins the literal DKKLM intermediate-level circuit family to the
accepted exact planar-to-square-ice transport.  It proves the geometric part
of the large-scale reduction: an odd-indexed circuit in an actual nested
44-level family is a canonical planar negative-circuit witness.  Consequently
a uniform counting lower bound for completions carrying such a family gives
the same lower bound for the literal both-zero negative-circuit probability
on the prescribed full exterior fibre.

The high-height counting estimate itself remains an explicit hypothesis.  No
fixed-period estimate, frozen fibre, projected four-point association, or
unconditional positive-reveal mass is introduced.  The source construction is
DKKLM, arXiv:2603.06268v1, Lemma 16.5 and the large-scale step of Theorem 16.4.
-/

open scoped ENNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport

open InfiniteVolume GeometricPartialCircuit DKKLMPolarExplored
open SquareIce.PartialCircuitBlocking
open SquareIce.DKKLMIntermediateLevelGeometry
open SquareIce.TorusLimit.DKKLMAuxiliary.PlanarCircuitTransport

variable {L : ℕ} [NeZero L]

/-- Planar completions carrying the actual DKKLM 44-level circuit family.
Every circuit vertex is in the polar interior and is its selected fundamental
representative; these are exactly the additional compatibility conditions in
`planarNegativeCircuitWitnessEvent`.  The accepted nesting theorem applies to
this family without any extra outer-vertex hypothesis. -/
def intermediateLevelFamilyEvent {D : PolarDomain L}
    (a : ZeroWindingEnvironment L × Bool) (seed : Lattice) (r R : ℕ) :
    Set (PlanarHeightFibre D a) :=
  {f | ∃ F : IntermediateLevelCircuitFamily f.1 seed r R,
    ∀ i z, z ∈ F.circuit i → D.Inside z ∧ vertexRep L (vertexMod L z) = z}

/-- The first odd zero-based index supplies a literal negative circuit.  Its
length, annulus, interior, representative and Jordan-surrounding data are all
taken from the 44-level family; no replacement polygon or support-only event
is used. -/
theorem mem_planarNegativeCircuitWitnessEvent_of_intermediateLevelFamily
    {D : PolarDomain L} {a : ZeroWindingEnvironment L × Bool}
    {f : PlanarHeightFibre D a} {seed : Lattice} {r R : ℕ}
    (F : IntermediateLevelCircuitFamily f.1 seed r R)
    (hcanonical : ∀ i z, z ∈ F.circuit i →
      D.Inside z ∧ vertexRep L (vertexMod L z) = z) :
    f ∈ planarNegativeCircuitWitnessEvent (D := D) a seed r R := by
  let i : Fin 44 := ⟨1, by omega⟩
  let γ := F.circuit i
  have hi : (i : ℕ) = 2 * 0 + 1 := by simp [i]
  have C : SignedAgreementCircuit f.1 (-1) γ := F.negative_of_odd_index i hi
  have hγ : 5 ≤ γ.length := C.2.2.2
  refine ⟨γ, hγ, C, F.annulus i, ?_, ?_, ?_⟩
  · intro z hz
    exact (hcanonical i z hz).1
  · intro z hz
    exact (hcanonical i z hz).2
  · have hs := F.surrounds i
    change Pick.toReal seed ∈ boundedComplementInterior
      (signedCircuitPolygon γ hγ)
    simpa only [signedCircuitPolygon, agreementCircuitPolygon] using hs

/-- The literal 44-level family event is contained in the planar negative
circuit witness event consumed by the exact both-zero transport. -/
theorem intermediateLevelFamilyEvent_subset_planarNegativeCircuitWitnessEvent
    {D : PolarDomain L} (a : ZeroWindingEnvironment L × Bool)
    (seed : Lattice) (r R : ℕ) :
    intermediateLevelFamilyEvent (D := D) a seed r R ⊆
      planarNegativeCircuitWitnessEvent (D := D) a seed r R := by
  rintro f ⟨F, hF⟩
  exact mem_planarNegativeCircuitWitnessEvent_of_intermediateLevelFamily F hF

/-- **Large-scale reduction on the literal both-zero law.**  A uniform counting
lower bound for planar completions with the actual nested 44-level family
implies the same conditional lower bound for the actual negative open-circuit
preimage on the full exterior fibre.  The probability is for the original
unit-weight square-ice law conditioned on both winding numbers being zero. -/
theorem zeroWindingPMF_one_exteriorFibre_negativeCircuit_lower_bound_of_intermediateLevel_counting
    [Nonempty (ZeroWindingEnvironment L)] (hL : Even L)
    {D : PolarDomain L} (hD : InteriorInFundamentalSquare D)
    (a : ZeroWindingEnvironment L × Bool) (seed : Lattice) (r R : ℕ)
    (δ : ℝ≥0∞)
    (hδ : δ * (Nat.card (PlanarHeightFibre D a) : ℝ≥0∞) ≤
      (Nat.card (intermediateLevelFamilyEvent (D := D) a seed r R) : ℝ≥0∞)) :
    let p := (zeroWindingPMF L 1 le_rfl).toOuterMeasure
    let F := polarExteriorFibre D (squareIceAuxiliaryState a)
    δ ≤ p (negativeCircuitPreimage D seed r R ∩ F) / p F := by
  let _ : Finite (PlanarHeightFibre D a) :=
    (planarHeightFibre_finite_and_nonempty hD a).1
  apply zeroWindingPMF_one_exteriorFibre_negativeCircuit_lower_bound_of_counting
    hL hD a seed r R δ
  have hcard : Nat.card (intermediateLevelFamilyEvent (D := D) a seed r R) ≤
      Nat.card (planarNegativeCircuitWitnessEvent (D := D) a seed r R) :=
    Nat.card_le_card_of_injective
      (Set.inclusion
        (intermediateLevelFamilyEvent_subset_planarNegativeCircuitWitnessEvent
          (D := D) a seed r R))
      (Set.inclusion_injective _)
  exact hδ.trans (by exact_mod_cast hcard)

end SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport
