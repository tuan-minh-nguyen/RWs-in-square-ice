import SquareIce.TorusLimit.CanonicalActualExternalBoundaries
import SquareIce.Components.FiniteParentExternalBoundary

/-!
# Native source-simple and common-model clients of canonical external data

The finite parent consumer keeps the actual seeds, finite-component proofs,
potentials, dual fills, signed circuits and Jordan interiors together.  Its
nesting/alternation premise is explicit.  The common-model consumer uses the
canonical exhaustive circuits at every dyadic scale, while retaining the full
DKKLM, crossing and positive-circuit inputs of the existing realization.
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

namespace SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.Client

open SquareIce.Environment
open SquareIce.FiniteParentExternalBoundary
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior

noncomputable section

variable {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)

/-- The polygon is determined by the underlying circuit list, independently
of its sign and validity proof. -/
private lemma agreementCircuitPolygon_eq_of_list_eq
    {h : Lattice → ℤ} {κ τ : ℤ} {γ δ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) (D : SignedAgreementCircuit h τ δ)
    (hγ : γ = δ) : agreementCircuitPolygon C = agreementCircuitPolygon D := by
  subst δ
  rfl

/-- Canonical external data form a genuine source-simple finite geometry.
The interior equation is the Jordan bounded side of the very signed circuit
stored in the record; it is not a metric-ball or list-support substitute. -/
noncomputable def canonicalSourceSimpleFiniteGeometry
    (hcomplete : SeedComplete B) {ω : Environment} (hfinite : B.AllFiniteAt ω) :
    SourceSimpleFiniteGeometry (normalizedHeight ω) ι where
  geometry := (canonicalActualExternalBoundaries B hcomplete).geometry hfinite
  seed := B.seed
  finite := hfinite
  circuit := (canonicalActualExternalBoundaries B hcomplete).circuit ω
  signedCircuit i := (canonicalActualExternalBoundaries B hcomplete).signedCircuit ω hfinite i
  potential_eq _ := rfl
  fill_eq _ := rfl
  interior_eq i := by
    change canonicalInterior B ω i = boundedComplementInterior
      (agreementCircuitPolygon (signedCanonicalCircuit B ω hfinite i))
    rw [canonicalInterior_of_finite B ω i (hfinite i)]
    apply congrArg boundedComplementInterior
    apply agreementCircuitPolygon_eq_of_list_eq
    exact (canonicalCircuit_of_finite B ω i (hfinite i)).symm

/-- The enumerated immediate parent is consecutive in the canonical actual
geometry.  The full nesting/alternation input remains an explicit dependent
premise at the same environment and finite-component proofs. -/
theorem canonical_finiteParentEntry_consecutive [Fintype ι]
    (hcomplete : SeedComplete B) {ω : Environment} (hfinite : B.AllFiniteAt ω)
    (N : Components.DKKLMInput ((canonicalActualExternalBoundaries B hcomplete).geometry hfinite))
    (x : Lattice) (i : ℕ)
    (hi : i + 1 < Fintype.card
      (((canonicalActualExternalBoundaries B hcomplete).geometry hfinite).ActiveComponent x)) :
    let G := (canonicalActualExternalBoundaries B hcomplete).geometry hfinite
    let N' := NestingAlternationInputAt.ofDKKLM G N x
    G.ConsecutiveAt x (finiteChildEntry G x N' i hi) (finiteParentEntry G x N' i hi) := by
  exact finiteChildEntry_finiteParentEntry_consecutive _ _ _ _ _

/-- Consecutive parent signs reverse only under the retained DKKLM
alternation premise.  Opposite-sign strict nesting alone does not prove this. -/
theorem canonical_finiteParentEntry_sign_reversal [Fintype ι]
    (hcomplete : SeedComplete B) {ω : Environment} (hfinite : B.AllFiniteAt ω)
    (N : Components.DKKLMInput ((canonicalActualExternalBoundaries B hcomplete).geometry hfinite))
    (x : Lattice) (i : ℕ)
    (hi : i + 1 < Fintype.card
      (((canonicalActualExternalBoundaries B hcomplete).geometry hfinite).ActiveComponent x)) :
    let G := (canonicalActualExternalBoundaries B hcomplete).geometry hfinite
    let N' := NestingAlternationInputAt.ofDKKLM G N x
    G.boundarySign (finiteParentEntry G x N' i hi) =
      -G.boundarySign (finiteChildEntry G x N' i hi) := by
  exact finiteParentEntry_sign_reversal _ _ _ _ _

/-- The existing native common realization instantiated with the canonical
actual exhaustive exterior circuits.  No same-sign nesting or consecutive
sign alternation is manufactured: `hX` is precisely the full interface at
all scales, with its original finiteness proofs and canonical geometry. -/
theorem commonLimit_nativeRealization_canonicalDyadicExterior
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
    let hfinite := actualOddFiniteField E.model A R
    ∀ (_hX : ∀ n : ℕ, DKKLMFullPlaneInterface
      (canonicalDyadicExternalBoundaries E hfinite n))
      (hcross : ActualSameScaleCrossingInterface E.model A)
      (P : ActualUniformPositiveCircuitInput E.model),
      CommonDyadicExteriorRealization E A hfinite hcross P
        (fun n => canonicalDyadicExternalBoundaries E hfinite n) := by
  dsimp only
  intro _hX hcross P
  exact commonLimit_nativeRealization_commonDyadicExterior H U A hK
    (fun n => canonicalDyadicExternalBoundaries _ _ n) _hX hcross P

/-- One common event joins the native realization, all canonical exhaustive
circuits and all genuine finite-record-selected interfaces.  The selected
vertices are measurable by the production theorem; no whole-cycle
measurability assertion is made. -/
theorem commonLimit_canonicalDyadicExterior_ae_nativeCertificates
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
    let hfinite := actualOddFiniteField E.model A R
    ∀ (_hX : ∀ n : ℕ, DKKLMFullPlaneInterface
      (canonicalDyadicExternalBoundaries E hfinite n))
      (hcross : ActualSameScaleCrossingInterface E.model A)
      (P : ActualUniformPositiveCircuitInput E.model),
      CommonDyadicExteriorRealization E A hfinite hcross P
        (fun n => canonicalDyadicExternalBoundaries E hfinite n) ∧
      ∀ᵐ ω ∂E.model.π,
        CommonDyadicExteriorEvent E hfinite
          (fun n => canonicalDyadicExternalBoundaries E hfinite n) ω ∧
        (∀ (n : ℕ) (i : OddFaceIndex),
          NativeExteriorCircuitCertificate
            (AEActualBandData.dyadicBand E.model hfinite n) ω i) ∧
        (∀ (n : ℕ) (i : OddFaceIndex),
          NativeExteriorInterfaceCertificate
            (AEActualBandData.dyadicBand E.model hfinite n) ω i) := by
  dsimp only
  intro _hX hcross P
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
  let hfinite := actualOddFiniteField E.model A R
  let realization := commonLimit_nativeRealization_canonicalDyadicExterior H U A hK _hX hcross P
  have hinterfaces : ∀ᵐ ω ∂E.model.π, ∀ (n : ℕ) (i : OddFaceIndex),
      NativeExteriorInterfaceCertificate
        (AEActualBandData.dyadicBand E.model hfinite n) ω i := by
    apply ae_all_iff.mpr
    intro n
    exact ae_all_nativeExteriorInterfaceCertificates
      (AEActualBandData.dyadicBand E.model hfinite n)
  refine ⟨realization, ?_⟩
  filter_upwards [realization.ae_event,
    ae_all_canonicalDyadicExteriorCircuits E hfinite, hinterfaces] with ω hcommon hcycles hseeds
  exact ⟨hcommon, hcycles, hseeds⟩

end

end SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries.Client
