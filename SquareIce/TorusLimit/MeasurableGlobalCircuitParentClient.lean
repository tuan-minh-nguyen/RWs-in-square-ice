import SquareIce.TorusLimit.MeasurableGlobalCircuitParent
import SquareIce.TorusLimit.CanonicalActualExternalBoundaries
import SquareIce.TorusLimit.MeasurableFiniteCircuitParentClient

/-!
# Actual canonical-exterior clients of countable global parents

The first construction turns the exhaustive canonical exterior circuits of an
arbitrary marked band into one countable signed-circuit record.  Its global
parent is then consumed in the canonical actual geometry, with the native
potentials, fills and Jordan interiors identified explicitly.  The final
client computes the total map on the genuine two-component NestedTent record.

No cross-record measurable circuit selection or same-sign nesting theorem is
claimed.  Sign reversal retains its explicit nesting/alternation premise.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

open scoped BigOperators ENNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Filter Classical Set
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.AEActualBandData
open SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries
open SquareIce.TorusLimit
open SquareIce.FiniteParentExternalBoundary
open SquareIce.FiniteParentExternalBoundary.MeasurableFiniteCircuitParent
namespace SquareIce.FiniteParentExternalBoundary.MeasurableGlobalCircuitParent.Client

noncomputable section

variable {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)

/-- A circuit polygon depends only on its literal list, not on its proof. -/
private lemma agreementCircuitPolygon_eq_of_list_eq
    {h : Lattice → ℤ} {κ τ : ℤ} {γ δ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) (D : SignedAgreementCircuit h τ δ)
    (hγ : γ = δ) : agreementCircuitPolygon C = agreementCircuitPolygon D := by
  subst δ
  rfl

/-- The actual canonical exterior circuits at one all-finite environment,
retaining every marked component of the band. -/
noncomputable def canonicalGlobalRecord (ω : Environment) (hfinite : B.AllFiniteAt ω) :
    FiniteSignedCircuitRecord ι where
  seed := B.seed
  sign := canonicalBoundarySign B ω
  sign_values := canonicalBoundarySign_values B ω
  circuit := canonicalCircuit B ω
  circuit_pos i := by
    have hlen := (signedCanonicalCircuit B ω hfinite i).2.2.2
    simp only [List.length_dropLast]
    omega

/-- The defining record is valid at exactly the native environment and finite
witness from which it was built. -/
theorem valid_canonicalGlobalRecord (ω : Environment) (hfinite : B.AllFiniteAt ω) :
    (canonicalGlobalRecord B ω hfinite).Valid ω := by
  intro i
  exact ⟨hfinite i, signedCanonicalCircuit B ω hfinite i⟩

/-- The all-finite canonical environment as a valid signed-record subtype. -/
noncomputable def canonicalGlobalRecordEnvironment (ω : Environment)
    (hfinite : B.AllFiniteAt ω) :
    (canonicalGlobalRecord B ω hfinite).EnvironmentOfRecord :=
  ⟨ω, valid_canonicalGlobalRecord B ω hfinite⟩

/-- Every native potential in the record is the canonical actual potential. -/
theorem canonicalGlobalRecord_potential (hcomplete : SeedComplete B)
    (ω : Environment) (hfinite : B.AllFiniteAt ω) (i : ι) :
    ((canonicalGlobalRecord B ω hfinite).geometry
      (canonicalGlobalRecordEnvironment B ω hfinite)).potential i =
    ((canonicalActualExternalBoundaries B hcomplete).geometry hfinite).potential i := rfl

/-- Every discrete dual fill in the record is the canonical actual fill. -/
theorem canonicalGlobalRecord_fill (hcomplete : SeedComplete B)
    (ω : Environment) (hfinite : B.AllFiniteAt ω) (i : ι) :
    ((canonicalGlobalRecord B ω hfinite).geometry
      (canonicalGlobalRecordEnvironment B ω hfinite)).fill i =
    ((canonicalActualExternalBoundaries B hcomplete).geometry hfinite).fill i := rfl

/-- Every record sign is the sign of its exhaustive canonical exterior cycle. -/
theorem canonicalGlobalRecord_boundarySign (hcomplete : SeedComplete B)
    (ω : Environment) (hfinite : B.AllFiniteAt ω) (i : ι) :
    ((canonicalGlobalRecord B ω hfinite).geometry
      (canonicalGlobalRecordEnvironment B ω hfinite)).boundarySign i =
    ((canonicalActualExternalBoundaries B hcomplete).geometry hfinite).boundarySign i := rfl

/-- The record interior is the Jordan bounded side of the very same canonical
exhaustive exterior circuit used by `canonicalActualExternalBoundaries`. -/
theorem canonicalGlobalRecord_interior (hcomplete : SeedComplete B)
    (ω : Environment) (hfinite : B.AllFiniteAt ω) (i : ι) :
    ((canonicalGlobalRecord B ω hfinite).geometry
      (canonicalGlobalRecordEnvironment B ω hfinite)).interior i =
    ((canonicalActualExternalBoundaries B hcomplete).geometry hfinite).interior i := by
  change boundedComplementInterior
    ((canonicalGlobalRecord B ω hfinite).polygon i) = canonicalInterior B ω i
  rw [canonicalInterior_of_finite B ω i (hfinite i)]
  rw [← (canonicalGlobalRecord B ω hfinite).agreementCircuitPolygon_eq
    (canonicalGlobalRecordEnvironment B ω hfinite) i]
  apply congrArg boundedComplementInterior
  apply agreementCircuitPolygon_eq_of_list_eq
  exact canonicalCircuit_of_finite B ω i (hfinite i)

/-- The selected countable-record parent is consecutive in the actual
canonical exterior geometry. -/
theorem canonical_globalParentOrSelf_consecutive [Encodable ι] [Nonempty ι]
    (hcomplete : SeedComplete B) (ω : Environment) (hfinite : B.AllFiniteAt ω)
    (x : Lattice) (c : ι)
    (hparent : (canonicalGlobalRecord B ω hfinite).HasGlobalParentAt x c
      (canonicalGlobalRecordEnvironment B ω hfinite)) :
    ((canonicalActualExternalBoundaries B hcomplete).geometry hfinite).ConsecutiveAt x c
      ((canonicalGlobalRecord B ω hfinite).globalParentOrSelf x c
        (canonicalGlobalRecordEnvironment B ω hfinite)) := by
  let F := canonicalGlobalRecord B ω hfinite
  let ωr := canonicalGlobalRecordEnvironment B ω hfinite
  let p := F.globalParentOrSelf x c ωr
  have h := F.globalParentOrSelf_consecutive ωr hparent
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · unfold Components.Geometry.Prec
    rw [← canonicalGlobalRecord_interior B hcomplete ω hfinite c,
      ← canonicalGlobalRecord_interior B hcomplete ω hfinite p]
    exact h.2.2.1
  · intro e he hbetween
    apply h.2.2.2 e he
    unfold Components.Geometry.Prec at hbetween ⊢
    rw [canonicalGlobalRecord_interior B hcomplete ω hfinite c,
      canonicalGlobalRecord_interior B hcomplete ω hfinite e,
      canonicalGlobalRecord_interior B hcomplete ω hfinite p]
    exact hbetween

/-- The selected parent is strictly nested in the actual canonical Jordan
order, with no metric-ball or support substitute. -/
theorem canonical_globalParentOrSelf_prec [Encodable ι] [Nonempty ι]
    (hcomplete : SeedComplete B) (ω : Environment) (hfinite : B.AllFiniteAt ω)
    (x : Lattice) (c : ι)
    (hparent : (canonicalGlobalRecord B ω hfinite).HasGlobalParentAt x c
      (canonicalGlobalRecordEnvironment B ω hfinite)) :
    ((canonicalActualExternalBoundaries B hcomplete).geometry hfinite).Prec c
      ((canonicalGlobalRecord B ω hfinite).globalParentOrSelf x c
        (canonicalGlobalRecordEnvironment B ω hfinite)) :=
  (canonical_globalParentOrSelf_consecutive B hcomplete ω hfinite x c hparent).2.2.1

/-- Native potential reconstruction for the parent consumed in canonical
actual geometry. -/
theorem canonical_globalParentOrSelf_potential [Encodable ι] [Nonempty ι]
    (hcomplete : SeedComplete B) (ω : Environment) (hfinite : B.AllFiniteAt ω)
    (x : Lattice) (c : ι) :
    ((canonicalActualExternalBoundaries B hcomplete).geometry hfinite).potential
      ((canonicalGlobalRecord B ω hfinite).globalParentOrSelf x c
        (canonicalGlobalRecordEnvironment B ω hfinite)) =
    componentPotential (normalizedHeight ω)
      (B.seed ((canonicalGlobalRecord B ω hfinite).globalParentOrSelf x c
        (canonicalGlobalRecordEnvironment B ω hfinite)))
      (hfinite ((canonicalGlobalRecord B ω hfinite).globalParentOrSelf x c
        (canonicalGlobalRecordEnvironment B ω hfinite))) := rfl

/-- Exact exterior-sign reversal in canonical geometry, with the original
nesting/alternation interface retained on the same signed record. -/
theorem canonical_globalParentOrSelf_sign_reversal [Encodable ι] [Nonempty ι]
    (hcomplete : SeedComplete B) (ω : Environment) (hfinite : B.AllFiniteAt ω)
    (x : Lattice) (c : ι)
    (N : ∀ η : (canonicalGlobalRecord B ω hfinite).EnvironmentOfRecord,
      NestingAlternationInputAt ((canonicalGlobalRecord B ω hfinite).geometry η) x)
    (hparent : (canonicalGlobalRecord B ω hfinite).HasGlobalParentAt x c
      (canonicalGlobalRecordEnvironment B ω hfinite)) :
    ((canonicalActualExternalBoundaries B hcomplete).geometry hfinite).boundarySign
      ((canonicalGlobalRecord B ω hfinite).globalParentOrSelf x c
        (canonicalGlobalRecordEnvironment B ω hfinite)) =
    -((canonicalActualExternalBoundaries B hcomplete).geometry hfinite).boundarySign c :=
  (canonicalGlobalRecord B ω hfinite).globalParentOrSelf_sign_reversal
    (N := N) (canonicalGlobalRecordEnvironment B ω hfinite) hparent

namespace NestedPairTotalClient

/-- The genuine NestedTent record has an immediate parent at its inner face. -/
theorem actual_hasGlobalParent :
    nestedPairRecord.HasGlobalParentAt NestedTent.seedInner 0
      nestedPairRecord.actualRecord :=
  ⟨1, nestedPairRecord.actual_consecutive⟩

/-- The new total parent-or-self map computes the actual outer component. -/
theorem globalParentOrSelf_actual_eq_one :
    nestedPairRecord.globalParentOrSelf NestedTent.seedInner 0
      nestedPairRecord.actualRecord = 1 :=
  nestedPairRecord.globalParentOrSelf_eq_of_consecutive
    (N := fun ω => nestedPairRecord.nestingInput ω)
    nestedPairRecord.actualRecord nestedPairRecord.actual_consecutive

/-- Strict actual Jordan nesting through the total-map consumer. -/
theorem globalParentOrSelf_actual_prec :
    (nestedPairRecord.geometry nestedPairRecord.actualRecord).Prec 0
      (nestedPairRecord.globalParentOrSelf NestedTent.seedInner 0
        nestedPairRecord.actualRecord) := by
  rw [globalParentOrSelf_actual_eq_one]
  exact nestedPairRecord.prec_zero_one nestedPairRecord.actualRecord

/-- Actual positive/negative exterior-sign reversal through the total map. -/
theorem globalParentOrSelf_actual_sign_reversal :
    (nestedPairRecord.geometry nestedPairRecord.actualRecord).boundarySign
      (nestedPairRecord.globalParentOrSelf NestedTent.seedInner 0
        nestedPairRecord.actualRecord) =
    -(nestedPairRecord.geometry nestedPairRecord.actualRecord).boundarySign 0 := by
  rw [globalParentOrSelf_actual_eq_one]
  rfl

/-- The selected outer component's potential is the literal native seeded
component potential, with no independently assigned field. -/
theorem globalParentOrSelf_actual_potential :
    (nestedPairRecord.geometry nestedPairRecord.actualRecord).potential
      (nestedPairRecord.globalParentOrSelf NestedTent.seedInner 0
        nestedPairRecord.actualRecord) =
    componentPotential (normalizedHeight nestedPairRecord.actualRecord.1)
      (nestedPairRecord.seed (nestedPairRecord.globalParentOrSelf NestedTent.seedInner 0
        nestedPairRecord.actualRecord))
      (nestedPairRecord.finite nestedPairRecord.actualRecord
        (nestedPairRecord.globalParentOrSelf NestedTent.seedInner 0
          nestedPairRecord.actualRecord)) := rfl

end NestedPairTotalClient

end
end SquareIce.FiniteParentExternalBoundary.MeasurableGlobalCircuitParent.Client
