import SquareIce.TorusLimit.DKKLMIntermediateLevelScale
import SquareIce.TorusLimit.DKKLMHighHeightCircuitTransportClient
import SquareIce.TorusLimit.SignedLowHeightObstruction

set_option warningAsError true

/-!
# Native radial instantiation of the intermediate-level scale theorem

The existing radial family sits at outer radius 98.  Rescaling only its outer
box gives an actual 44-level family at every larger radius.  The new general
axis-contact theorem gives the converse obstruction, so 98 is exactly the
least outer radius supporting such a family on `radialHeight`, at inner
radius 6 and seed zero.  This is a geometric threshold only, not a fibre
count or probability bound.
-/

open scoped BigOperators ENNReal
open SquareIce Environment.Torus
open SquareIce.RaySpinka.PlanarDuality
open SquareIce.PartialCircuitBlocking

namespace SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport.Client

open InfiniteVolume
open SquareIce.DKKLMIntermediateLevelGeometry
open SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedLowHeightObstruction
open SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre

/-- The literal radial 44-level family remains a family after enlarging the
outer box beyond radius 98.  All circuits, exact levels and inner radii are
unchanged. -/
def concreteIntermediateLevelFamily_scale (R : ℕ) (hR : 98 ≤ R) :
    IntermediateLevelCircuitFamily radialHeight 0 6 R where
  circuit := concreteIntermediateLevelFamily.circuit
  exactLevel := concreteIntermediateLevelFamily.exactLevel
  surrounds := concreteIntermediateLevelFamily.surrounds
  annulus i := by
    rw [CircuitInAnnulus, List.forall_iff_forall_mem]
    intro z hz
    have old := List.forall_iff_forall_mem.mp
      (show CircuitInAnnulus 0 6 98 (concreteIntermediateLevelFamily.circuit i) from
        concreteIntermediateLevelFamily.annulus i) z hz
    refine ⟨?_, old.2⟩
    simp only [mem_centeredFaceBox] at old ⊢
    have hR' : (98 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
    omega

/-- Exact radial threshold: a 44-level family on `radialHeight` at seed zero
and inner radius 6 exists at outer radius `R` exactly when `98 ≤ R`. -/
theorem nonempty_radialIntermediateLevelFamily_iff_ninetyEight_le (R : ℕ) :
    Nonempty (IntermediateLevelCircuitFamily radialHeight 0 6 R) ↔ 98 ≤ R := by
  constructor
  · rintro ⟨F⟩
    exact ninetyEight_le_outerRadius_of_height_seed_zero
      radialHeight_oneLipschitz F radialHeight_zero
  · intro hR
    exact ⟨concreteIntermediateLevelFamily_scale R hR⟩

/-- Actual horizontal contact of the odd-indexed (negative) radial circuit. -/
theorem concrete_negative_circuit_has_horizontal_contact :
    ∃ z ∈ concreteIntermediateLevelFamily.circuit ⟨1, by omega⟩, z.2 = 0 := by
  let i : Fin 44 := ⟨1, by omega⟩
  change ∃ z ∈ concreteIntermediateLevelFamily.circuit i, z.2 = (0 : Lattice).2
  exact exists_mem_snd_eq_of_mem_boundedComplementInterior
    (concreteIntermediateLevelFamily.exactLevel i).1
    (concreteIntermediateLevelFamily.surrounds i)


/-- Direct literal-fibre instance of the counting obstruction: on the existing
period-32 flat false-gauge fibre, outer radius 97 makes the exact normalized
44-level counting premise collapse to `δ = 0`. -/
theorem flatGauge32_outerRadius97_intermediate_count_delta_zero
    (r : ℕ) {δ : ℝ≥0∞}
    (hδ : δ * (Nat.card (PlanarHeightFibre outerDomain flatGauge32) : ℝ≥0∞) ≤
      (Nat.card (intermediateLevelFamilyEvent (D := outerDomain) flatGauge32 0 r 97) : ℝ≥0∞)) :
    δ = 0 := by
  apply delta_eq_zero_origin_false_of_outerRadius_lt_ninetyEight
    outerDomain_interiorMargin (FiniteComponentFlipDLR.flatOddSample 16) r 97 (by omega)
  simpa only [flatGauge32] using hδ

end SquareIce.TorusLimit.DKKLMAuxiliary.HighHeightCircuitTransport.Client
