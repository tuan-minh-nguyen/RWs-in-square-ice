/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.MeasurableWholeExteriorCycleClient
import SquareIce.TorusLimit.CommonLawCanonicalE135

/-!
# Transport of the canonical common-law geometry to measurable whole cycles

The classical and least-code exterior selectors need not return the same
ordered list.  They nevertheless exhaust the same planar external-boundary
edges.  We prove that this identifies their polygon boundaries and hence
their bounded Jordan interiors, with no assertion that the lists coincide.
Consequently the canonical DKKLM nesting interface is an interface for the
measurable whole-cycle realization too, on the same finiteness witness.
-/

set_option warningAsError true

open scoped BigOperators ENNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Filter Classical Set
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.AEActualBandData
open SquareIce.TorusLimit
open SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle
open SquareIce.ComponentBandBridge.CompatibleO1.CanonicalActualExternalBoundaries

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawMeasurableGeometryTransport

open SquareIce.RaySpinka.PlanarDuality

noncomputable section

private lemma val_finEquiv (n k : ℕ) [NeZero n] (hk : k < n) :
    (ZMod.finEquiv n ⟨k, hk⟩).val = k := by
  cases n with
  | zero => omega
  | succ n => rfl

private lemma segment_mem_agreementCircuitPolygon_boundary
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) {p : ℝ × ℝ} {k : ℕ}
    (hk : k + 1 < γ.length)
    (hp : p ∈ segment ℝ (Pick.toReal γ[k]) (Pick.toReal γ[k + 1])) :
    p ∈ (agreementCircuitPolygon C).boundary := by
  let _ : NeZero γ.dropLast.length := ⟨by
    simp only [List.length_dropLast, ne_eq]
    have := C.2.2.2
    omega⟩
  have hkdrop : k < γ.dropLast.length := by
    simp only [List.length_dropLast]
    omega
  let i : ZMod γ.dropLast.length := ZMod.finEquiv _ ⟨k, hkdrop⟩
  have hival : i.val = k := val_finEquiv _ _ hkdrop
  apply Set.mem_iUnion.mpr
  refine ⟨i, ?_⟩
  change p ∈ segment ℝ (Pick.toReal ((agreementCircuitPolygon C).vert i))
    (Pick.toReal ((agreementCircuitPolygon C).vert
      (i + (1 : ZMod γ.dropLast.length))))
  by_cases hi : i.val + 1 < γ.dropLast.length
  · rw [agreementCircuitPolygon_vert C i,
      agreementCircuitPolygon_vert_succ_of_lt C i hi]
    simpa only [List.get_eq_getElem, List.getElem_dropLast, hival] using hp
  · have hlast : i.val + 1 = γ.dropLast.length := by
      rw [hival]
      simp only [List.length_dropLast] at hi ⊢
      omega
    have hnext : (i + (1 : ZMod γ.dropLast.length)).val = 0 := by
      rw [ZMod.val_add, ZMod.val_one'' (by
        have := C.2.2.2
        simp only [List.length_dropLast]
        omega : γ.dropLast.length ≠ 1), hlast, Nat.mod_self]
    have hzero : i + (1 : ZMod γ.dropLast.length) = 0 :=
      (ZMod.val_eq_zero _).mp hnext
    rw [hzero, agreementCircuitPolygon_vert C i,
      agreementCircuitPolygon_vert C 0]
    simp only [List.get_eq_getElem, ZMod.val_zero, List.getElem_dropLast]
    have hi0 : k = γ.length - 2 := by
      rw [hival] at hlast
      simp only [List.length_dropLast] at hlast
      omega
    have hlen : γ.length - 2 + 1 = γ.length - 1 := by
      have := C.2.2.2
      omega
    simp only [hival]
    simpa only [hi0, hlen, ← circuit_first_eq_last C] using hp

private theorem agreementCircuitPolygon_boundary_eq_pathTrace
    {h : Lattice → ℤ} {κ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) :
    (agreementCircuitPolygon C).boundary = PathTrace γ := by
  apply Set.Subset.antisymm
    (PartialCircuitBlocking.agreementCircuitPolygon_boundary_subset_pathTrace C)
  rintro p ⟨u, v, ⟨pre, post, rfl⟩, hp⟩
  have hk : pre.length + 1 < (pre ++ u :: v :: post).length := by simp
  change p ∈ segment ℝ (Pick.toReal u) (Pick.toReal v) at hp
  exact segment_mem_agreementCircuitPolygon_boundary C hk (by simpa using hp)

private theorem mem_circuitEdgeList_of_consecutive {γ : List Lattice} {u v : Lattice}
    (huv : Consecutive γ u v) : s(u, v) ∈ circuitEdgeList γ := by
  obtain ⟨pre, post, rfl⟩ := huv
  change s(u, v) ∈ List.zipWith (s(·, ·)) (pre ++ u :: v :: post)
    (pre ++ u :: v :: post).tail
  have hk : pre.length < (List.zipWith (s(·, ·)) (pre ++ u :: v :: post)
    (pre ++ u :: v :: post).tail).length := by
    simp [List.length_zipWith, List.length_tail]
  have hu : (pre ++ u :: v :: post)[pre.length] = u := by simp
  have hv : (pre ++ u :: v :: post).tail[pre.length] = v := by
    rw [List.getElem_tail]
    simp
  simpa only [List.getElem_zipWith, hu, hv] using List.getElem_mem hk

private theorem consecutive_or_reverse_iff_mem_circuitEdgeSet
    (γ : List Lattice) (u v : Lattice) :
    Consecutive γ u v ∨ Consecutive γ v u ↔ s(u, v) ∈ circuitEdgeList γ := by
  constructor
  · intro h
    rcases h with h | h
    · exact mem_circuitEdgeList_of_consecutive h
    · rw [Sym2.eq_swap]
      exact mem_circuitEdgeList_of_consecutive h
  · intro he
    change s(u, v) ∈ List.zipWith (s(·, ·)) γ γ.tail at he
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp he
    rw [List.length_zipWith] at hk
    have hkt : k < γ.tail.length :=
      lt_of_lt_of_le hk (min_le_right _ _)
    have hklen : k + 1 < γ.length := by
      rw [List.length_tail] at hkt
      omega
    rw [List.getElem_zipWith, List.getElem_tail] at heq
    have hforward : Consecutive γ γ[k] γ[k + 1] := by
      refine ⟨γ.take k, γ.drop (k + 2), ?_⟩
      calc
        γ = γ.take k ++ γ.drop k := (List.take_append_drop k γ).symm
        _ = γ.take k ++ (γ[k] :: γ.drop (k + 1)) := by
          rw [List.drop_eq_getElem_cons (by omega)]
        _ = γ.take k ++ γ[k] :: γ[k + 1] :: γ.drop (k + 2) := by
          rw [List.drop_eq_getElem_cons hklen]
    rcases Sym2.eq_iff.mp heq with h | h
    · exact Or.inl (by simpa only [h.1, h.2] using hforward)
    · exact Or.inr (by simpa only [h.1, h.2] using hforward)

private theorem pathTrace_eq_of_circuitEdgeSet_eq {γ δ : List Lattice}
    (hedges : circuitEdgeSet γ = circuitEdgeSet δ) : PathTrace γ = PathTrace δ := by
  ext p
  constructor <;> rintro ⟨u, v, huv, hp⟩
  · have he : (u, v) ∈ circuitEdgeSet γ :=
      (consecutive_or_reverse_iff_mem_circuitEdgeSet γ u v).mp (Or.inl huv)
    have he' : (u, v) ∈ circuitEdgeSet δ := hedges ▸ he
    rcases (consecutive_or_reverse_iff_mem_circuitEdgeSet δ u v).mpr he' with h | h
    · exact ⟨u, v, h, hp⟩
    · exact ⟨v, u, h, by rwa [segment_symm]⟩
  · have he : (u, v) ∈ circuitEdgeSet δ :=
      (consecutive_or_reverse_iff_mem_circuitEdgeSet δ u v).mp (Or.inl huv)
    have he' : (u, v) ∈ circuitEdgeSet γ := hedges.symm ▸ he
    rcases (consecutive_or_reverse_iff_mem_circuitEdgeSet γ u v).mpr he' with h | h
    · exact ⟨u, v, h, hp⟩
    · exact ⟨v, u, h, by rwa [segment_symm]⟩

/-- Two signed circuits with the same unoriented consecutive-edge set have the
same polygon boundary, regardless of their starting point or orientation. -/
theorem agreementCircuitPolygon_boundary_eq_of_circuitEdgeSet_eq
    {h : Lattice → ℤ} {κ τ : ℤ} {γ δ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) (D : SignedAgreementCircuit h τ δ)
    (hedges : circuitEdgeSet γ = circuitEdgeSet δ) :
    (agreementCircuitPolygon C).boundary = (agreementCircuitPolygon D).boundary := by
  rw [agreementCircuitPolygon_boundary_eq_pathTrace C,
    agreementCircuitPolygon_boundary_eq_pathTrace D,
    pathTrace_eq_of_circuitEdgeSet_eq hedges]

/-- Equality of consecutive-edge sets is enough to identify bounded Jordan
interiors; no equality of circuit lists or orientations is asserted. -/
theorem boundedComplementInterior_eq_of_circuitEdgeSet_eq
    {h : Lattice → ℤ} {κ τ : ℤ} {γ δ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) (D : SignedAgreementCircuit h τ δ)
    (hedges : circuitEdgeSet γ = circuitEdgeSet δ) :
    boundedComplementInterior (agreementCircuitPolygon C) =
      boundedComplementInterior (agreementCircuitPolygon D) := by
  unfold boundedComplementInterior
  rw [agreementCircuitPolygon_boundary_eq_of_circuitEdgeSet_eq C D hedges]


section ActualSelectors

variable {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)

/-- The least-code whole-cycle sign is the canonical exterior sign of the
same native component, including the transparent off-finiteness default. -/
theorem selectedWholeExteriorSignOrOne_eq_canonicalBoundarySign
    (ω : Environment) (i : ι) :
    selectedWholeExteriorSignOrOne (B.seed i) (B.oddSeed i) ω =
      canonicalBoundarySign B ω i := by
  classical
  by_cases hC : FiniteComponentAt (B.seed i) ω
  · rw [selectedWholeExteriorSignOrOne_of_finite (B.seed i) (B.oddSeed i) ω hC,
      canonicalBoundarySign_of_finite B ω i hC]
    exact selectedWholeExteriorSign_eq_componentPotential (B.seed i) (B.oddSeed i) ⟨ω, hC⟩
  · simp [selectedWholeExteriorSignOrOne, canonicalBoundarySign, hC]

/-- The classical and least-code exhaustive cycles for one native component
have exactly the same unoriented exterior-edge set. -/
theorem circuitEdgeSet_selected_eq_native
    (ω : Environment) (i : ι) (hC : FiniteComponentAt (B.seed i) ω) :
    circuitEdgeSet (selectedWholeExteriorCircuit (B.seed i) (B.oddSeed i) ⟨ω, hC⟩) =
      circuitEdgeSet (nativeExteriorCycle B ω i hC).support := by
  let C := nativeComponent B ω i hC
  obtain ⟨r, p, hpc, hps, hsigned, hedges⟩ :=
    selected_orderedWholeExteriorCycle (B.seed i) (B.oddSeed i) ⟨ω, hC⟩
  have hcomp : connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
      (Pick.toReal C.representative) =
      connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
        (Pick.toReal (B.seed i)) :=
    planarComponent_eq_of_complementComponent_eq C.2.2.choose_spec.1
      (B.oddSeed i) C.complementComponent_representative
  ext ⟨u, z⟩
  change (s(u, z) ∈ circuitEdgeList
    (selectedWholeExteriorCircuit (B.seed i) (B.oddSeed i) ⟨ω, hC⟩)) ↔
    s(u, z) ∈ circuitEdgeList (nativeExteriorCycle B ω i hC).support
  constructor
  · intro he
    have hp : s(u, z) ∈ p.edges := by
      rw [SimpleGraph.Walk.edges_eq_zipWith_support, hps]
      exact he
    have hext := hedges.mp hp
    have hc : s(u, z) ∈ (nativeExteriorCycle B ω i hC).edges :=
      (nativeExteriorCycle_edges B ω i hC).mpr (by rwa [hcomp])
    rwa [SimpleGraph.Walk.edges_eq_zipWith_support] at hc
  · intro he
    have hc : s(u, z) ∈ (nativeExteriorCycle B ω i hC).edges := by
      rwa [SimpleGraph.Walk.edges_eq_zipWith_support]
    have hext := (nativeExteriorCycle_edges B ω i hC).mp hc
    rw [hcomp] at hext
    have hp : s(u, z) ∈ p.edges := hedges.mpr hext
    rwa [SimpleGraph.Walk.edges_eq_zipWith_support, hps] at hp

/-- Consequently the two selectors determine the same bounded Jordan
interior, although their ordered circuit lists need not be equal. -/
theorem selectedWholeExteriorInterior_eq_nativeExteriorInterior
    (ω : Environment) (i : ι) (hC : FiniteComponentAt (B.seed i) ω) :
    selectedWholeExteriorInterior (B.seed i) (B.oddSeed i) ω hC =
      nativeExteriorInterior B ω i hC := by
  apply boundedComplementInterior_eq_of_circuitEdgeSet_eq
    (selected_signedWholeExteriorCircuit (B.seed i) (B.oddSeed i) ⟨ω, hC⟩)
    (nativeExteriorCycle_signed B ω i hC)
  exact circuitEdgeSet_selected_eq_native B ω i hC

/-- All interior fields of the two actual external-boundary constructions
agree on every environment. -/
theorem measurableCanonicalActualExternalBoundaries_interior_eq_canonical
    (hcomplete : SeedComplete B) :
    (measurableCanonicalActualExternalBoundaries B hcomplete).interior =
      (canonicalActualExternalBoundaries B hcomplete).interior := by
  funext ω i
  classical
  by_cases hC : FiniteComponentAt (B.seed i) ω
  · change (if hC : FiniteComponentAt (B.seed i) ω then
      selectedWholeExteriorInterior (B.seed i) (B.oddSeed i) ω hC else ∅) =
      canonicalInterior B ω i
    rw [dif_pos hC, canonicalInterior_of_finite B ω i hC]
    exact selectedWholeExteriorInterior_eq_nativeExteriorInterior B ω i hC
  · change (if hC : FiniteComponentAt (B.seed i) ω then
      selectedWholeExteriorInterior (B.seed i) (B.oddSeed i) ω hC else ∅) =
      canonicalInterior B ω i
    simp [canonicalInterior, hC]

/-- The full native exterior sign fields agree as well. -/
theorem measurableCanonicalActualExternalBoundaries_sign_eq_canonical
    (hcomplete : SeedComplete B) :
    (measurableCanonicalActualExternalBoundaries B hcomplete).boundarySign =
      (canonicalActualExternalBoundaries B hcomplete).boundarySign := by
  funext ω i
  exact selectedWholeExteriorSignOrOne_eq_canonicalBoundarySign B ω i

/-- The canonical and measurable constructions are literally the same native
component geometry at every common finiteness witness. -/
theorem measurableCanonicalActualExternalBoundaries_geometry_eq_canonical
    (hcomplete : SeedComplete B) {ω : Environment} (hfinite : B.AllFiniteAt ω) :
    (measurableCanonicalActualExternalBoundaries B hcomplete).geometry hfinite =
      (canonicalActualExternalBoundaries B hcomplete).geometry hfinite := by
  unfold ActualExternalBoundaries.geometry
  simp only [measurableCanonicalActualExternalBoundaries_interior_eq_canonical B hcomplete,
    measurableCanonicalActualExternalBoundaries_sign_eq_canonical B hcomplete]

/-- The full DKKLM nesting/alternation input is invariant under replacing the
classical selector by the measurable whole-cycle selector. -/
theorem dkklmFullPlaneInterface_measurable_of_canonical
    (hcomplete : SeedComplete B)
    (hX : DKKLMFullPlaneInterface (canonicalActualExternalBoundaries B hcomplete)) :
    DKKLMFullPlaneInterface (measurableCanonicalActualExternalBoundaries B hcomplete) := by
  filter_upwards [hX] with ω hω
  intro hfinite
  rw [measurableCanonicalActualExternalBoundaries_geometry_eq_canonical B hcomplete hfinite]
  exact hω hfinite

end ActualSelectors

section CommonLimit

open SquareIce.EnvironmentCompact SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior
open SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle.Client
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawCanonicalE135
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.ComponentNormalized

/-- At each native dyadic scale, the canonical DKKLM premise already applies
to the measurable whole-cycle geometry. -/
theorem dkklmFullPlaneInterface_measurableDyadic_of_canonical
    (E : E1.BalancedPlaneLimit)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω)
    (n : ℕ)
    (hX : DKKLMFullPlaneInterface (canonicalDyadicExternalBoundaries E hfinite n)) :
    DKKLMFullPlaneInterface (measurableCanonicalDyadicExternalBoundaries E hfinite n) := by
  exact dkklmFullPlaneInterface_measurable_of_canonical
    (AEActualBandData.dyadicBand E.model hfinite n)
    (AEActualBandData.seedComplete_of_isSeedSaturated _
      (AEActualBandData.saturated_isSeedSaturated E.model (dyadicScale n) hfinite)) hX

/-- The intended common limiting law supports its measurable whole-cycle
realization using only the original canonical DKKLM interface, not a second
independent premise for a newly chosen geometry. -/
theorem commonLimit_measurableDyadicExterior_of_canonicalInterface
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
        (fun n => measurableCanonicalDyadicExternalBoundaries E hfinite n) := by
  dsimp only
  intro _hX hcross P
  exact commonLimit_nativeRealization_measurableDyadicExterior H U A hK
    (fun n => dkklmFullPlaneInterface_measurableDyadic_of_canonical _ _ n (_hX n))
    hcross P


/-- One common-law E1/E3/E4/E5 package with genuinely measurable exhaustive
whole cycles, the corrected coherent sign law and the actual radius/cutoff
statistics.  The source moments and cumulative bound use the same finiteness
field; no alternate environment or source model is introduced. -/
theorem commonLimit_measurableE135Package_of_canonicalInterface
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
      (CommonDyadicExteriorRealization E A hfinite hcross P
        (fun n => measurableCanonicalDyadicExternalBoundaries E hfinite n)) ∧
      (∀ᵐ ω ∂E.model.π,
        CommonDyadicExteriorEvent E hfinite
          (fun n => measurableCanonicalDyadicExternalBoundaries E hfinite n) ω ∧
        (∀ (n : ℕ) (i : OddFaceIndex),
          OrderedWholeExteriorCycle (normalizedHeight ω)
            ((AEActualBandData.dyadicBand E.model hfinite n).seed i)
            ((measurableCanonicalDyadicExternalBoundaries E hfinite n).boundarySign ω i)
            ((measurableCanonicalDyadicExternalBoundaries E hfinite n).circuit ω i))) ∧
      (∀ p : ℕ, ∃ Cp : ℝ, 0 < Cp ∧ ∀ (x : Lattice) (j : ℕ),
        (∫ ω, (sourceDyadicEnergy (normalizedHeight ω) x j) ^ p ∂E.model.π) ≤ Cp) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x : Lattice),
        0 ≤ (∫ ω, cumulativeOriginalNormalizedValue E.model hfinite N x ω ^ 2
          ∂E.model.π) ∧
        (∫ ω, cumulativeOriginalNormalizedValue E.model hfinite N x ω ^ 2
          ∂E.model.π) ≤ C * (1 + Real.logb 2 ((2 : ℝ) ^ N))) := by
  dsimp only
  intro _hX hcross P
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
  let hfinite := actualOddFiniteField E.model A R
  have hM := commonLimit_measurableDyadicExterior_of_canonicalInterface
    H U A hK _hX hcross P
  have hQ := commonLimit_canonicalE135Assembly H U A hK _hX hcross P
  refine ⟨hM, ?_, hQ.source_moments, hQ.cumulative_log⟩
  filter_upwards [hM.ae_event,
    ae_all_measurableCanonicalDyadicExteriorCycles E hfinite] with ω hcommon hcycles
  exact ⟨hcommon, hcycles⟩

end CommonLimit

end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawMeasurableGeometryTransport
