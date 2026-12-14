import SquareIce.TorusLimit.CommonLimit.PlanarComponents.CommonLawWindowChangingBand
import SquareIce.TorusLimit.CommonLimit.PlanarComponents.CommonLimitInvariantAEPackage
import SquareIce.TorusLimit.ExteriorBoundarySeedMeasurability
import SquareIce.TorusLimit.PlanarBoundary.SideCells

/-!
# One common full-plane law with dyadic exterior geometry

The finiteness proof used by the common native realization is identified with
`actualOddFiniteField`.  Thus the signed exterior circuits, their nesting and
sign alternation, the changing-window estimates and the protective laws all
refer to the same dyadic bands.  Countably many dyadic exterior packages are
intersected on one almost-everywhere event; no finite `NestedTent` witness is
used.  The circuit/nesting construction and the positive protective input
remain explicit cited inputs.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.TorusLimit

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior

open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity
open NativeBoundedComponentDLR NativeJointComponentDLR FullPlaneSignLaw
open SquareIce.EnvironmentCompact SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawWindowChangingBand
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLimitInvariantAEPackage
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentWindowChangingBand
open SquareIce.ComponentBandBridge.O1O3ProtectiveBatch
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail

noncomputable section

/-- At an ordinary odd-face index, the canonical exterior interface of its
bounded component has zero exterior potential and the exact nonzero interior
potential.  The component itself is `ofSeed` at an ordinary odd-face index. -/
def CanonicalExteriorSeedAt (i : OddFaceIndex) (ω : Environment) : Prop :=
  ∃ hC : FiniteComponentAt i.1 ω,
    let C := BoundedOddComponent.ofSeed i.1 i.2 hC
    let S := canonicalExteriorInterfaceSeed C
    (dualBoundaryGraph C.1).Adj S.u S.z ∧
    C.potential S.u = 0 ∧ C.potential S.z = 0 ∧
    S.v ∈ C.1 ∧ C.potential S.v = evenSpin (normalizedHeight ω) S.u ∧
    C.potential S.v ≠ 0

/-- Every literal northeast external edge at an ordinary odd-face index is an
`oddCellCut` and an edge of the `ofSeed` component's actual dual-interface
graph.  The statement quantifies only over genuine planar external edges. -/
def NortheastExternalEdgesAt (i : OddFaceIndex) (ω : Environment) : Prop :=
  ∃ hC : FiniteComponentAt i.1 ω,
    ∀ (v : Lattice) (_hv : OddFace v),
      (v + (1, 0), v + (0, 1)) ∈ planarExternalBoundaryEdges (normalizedHeight ω)
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
          (Pick.toReal i.1)) →
      let C := BoundedOddComponent.ofSeed i.1 i.2 hC
      oddCellCut C.1 v (v + (1, 1)) ∧
        (dualBoundaryGraph C.1).Adj (v + (1, 0)) (v + (0, 1))

/-- One dyadic scale carries its actual signed circuits, planar support,
exterior-interior nesting and consecutive sign reversal. -/
def DyadicExteriorOrderEvent
    (E : E1.BalancedPlaneLimit)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω)
    (X : ∀ n : ℕ, AEActualBandData.ActualExternalBoundaries
      (B := AEActualBandData.dyadicBand E.model hfinite n))
    (ω : Environment) : Prop :=
  ∀ n : ℕ, ∃ hf : (AEActualBandData.dyadicBand E.model hfinite n).AllFiniteAt ω,
    Components.PlanarSupportInput ((X n).geometry hf) ∧
    (∀ i : OddFaceIndex, SignedAgreementCircuit (normalizedHeight ω)
      ((X n).boundarySign ω i) ((X n).circuit ω i)) ∧
    ∃ N : Components.DKKLMInput ((X n).geometry hf), ∀ x : Lattice,
      (X n).SameScaleAlternationAt hf N x

/-- The common pointwise event: all native finite geometry, all ordinary
canonical exterior seeds and the exterior geometry at every dyadic scale. -/
def CommonDyadicExteriorEvent
    (E : E1.BalancedPlaneLimit)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω)
    (X : ∀ n : ℕ, AEActualBandData.ActualExternalBoundaries
      (B := AEActualBandData.dyadicBand E.model hfinite n))
    (ω : Environment) : Prop :=
  NativeFiniteGeometryEvent E hfinite ω ∧
  (∀ i : OddFaceIndex, CanonicalExteriorSeedAt i ω) ∧
  (∀ i : OddFaceIndex, NortheastExternalEdgesAt i ω) ∧
  DyadicExteriorOrderEvent E hfinite X ω

/-- The complete conclusion package on one intended model.  This is a
conclusion structure, not an input record: its fields are proved below. -/
structure CommonDyadicExteriorRealization
    (E : E1.BalancedPlaneLimit)
    (A : CrossingArmTails Environment Lattice Lattice E.model.π)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω)
    (hcross : ActualSameScaleCrossingInterface E.model A)
    (P : ActualUniformPositiveCircuitInput E.model)
    (X : ∀ n : ℕ, AEActualBandData.ActualExternalBoundaries
      (B := AEActualBandData.dyadicBand E.model hfinite n)) : Prop where
  raw_limit : Tendsto evenTorusProbability atTop (𝓝 E.law)
  balanced_limit : Tendsto balancedProbability atTop (𝓝 E.law)
  zeroWinding_limit : Tendsto zeroWindingProbability atTop (𝓝 E.law)
  native_flip : ∀ i : OddFaceIndex,
    MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π
  coherentE3 : CoherentE3Input E.model
  ae_event : ∀ᵐ ω ∂E.model.π, CommonDyadicExteriorEvent E hfinite X ω
  radius_tail : ∀ (i : OddFaceIndex) (L : ℝ), 64 ≤ L →
    E.model.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) i.1} ≤
      ENNReal.ofReal ((2 * (32 : ℝ) ^ A.beta) * L ^ (-A.beta))
  count_tail : ∀ (x : Lattice) {t : ℝ}, 1 ≤ t → ∀ m : ℕ,
    E.model.π {ω | m ≤ sourceSameScaleCount (normalizedHeight ω) x t} ≤
      ENNReal.ofReal (ComponentCountData.uniformTailPrefactor
          (actualComponentCountData E.model A hcross) *
        Real.exp (-ComponentCountData.countRate
          (actualComponentCountData E.model A hcross) * (m : ℝ)))
  window : ∀ i : OddFaceIndex, ∀ᶠ N : ℕ in atTop, ∃ n ≤ N,
    0 < (1 - (2 * (32 : ℝ) ^ A.beta) * ((2 : ℝ) ^ N) ^ (-A.beta)) /
        (N + 1 : ℝ) ∧
    (1 - (2 * (32 : ℝ) ^ A.beta) * ((2 : ℝ) ^ N) ^ (-A.beta)) /
        (N + 1 : ℝ) ≤
      ∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand E.model hfinite n) i.1 ω) ^ 2 ∂E.model.π
  protective : ∀ (n : ℕ) {a x : Lattice} {q : ℕ} (L : ℝ), 512 ≤ L →
    Adjacent a x → x ∈ centeredFaceBox a q → q < 4 →
    a ∈ centeredFaceBox a ⌊L / 8⌋₊ → x ∈ centeredFaceBox a ⌊L / 8⌋₊ →
    1 + 4 * (⌊L / 8⌋₊ : ℝ) ≤
      (AEActualBandData.dyadicBand E.model hfinite n).scale →
    P.mass ≤ E.model.π {ω | ShellConstantBetween
      (AEActualBandData.dyadicBand E.model hfinite n) a x ω}
  unsignedCovariance : ∀ (m n : ℕ) (x y : Lattice),
    (∫ ω, AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand E.model hfinite m) x ω *
      AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand E.model hfinite n) y ω ∂E.model.π) =
    ∫ ω, originalUnsignedCrossKernel E.model hfinite m n x y ω ∂E.model.π
  offDiagonal : ∀ {m n : ℕ}, m ≠ n → ∀ x y : Lattice,
    (∫ ω, AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand E.model hfinite m) x ω *
      AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand E.model hfinite n) y ω ∂E.model.π) = 0
  markedSign : ∀ {s : Finset OddFaceIndex} (σ : s → Bool) (B : Set Environment),
    MeasurableSet[selectedGeometrySigma] B →
    (∫ ω in B, if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0 ∂E.model.π) =
      ∫ ω in B, markSignFairAverage σ ω ∂E.model.π

/-- Assemble all dyadic exterior geometry and all existing statistical laws on
one common full-plane model and one common AE event. -/
theorem commonLimit_nativeRealization_commonDyadicExterior
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
    let hfinite := actualOddFiniteField E.model A R
    ∀ (X : ∀ n : ℕ, AEActualBandData.ActualExternalBoundaries
        (B := AEActualBandData.dyadicBand E.model hfinite n)),
      (∀ n : ℕ, AEActualBandData.DKKLMFullPlaneInterface (X n)) →
      ∀ (hcross : ActualSameScaleCrossingInterface E.model A)
        (P : ActualUniformPositiveCircuitInput E.model),
        CommonDyadicExteriorRealization E A hfinite hcross P X := by
  dsimp only
  intro X hX hcross P
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
  let hcanonical := actualOddFiniteField E.model A R
  obtain ⟨hraw, hbal, hzero, hflip, hE3,
    ⟨hfinite, hAE, hwindow, hprotect, hcov, horth⟩, hsign⟩ :=
    commonLimit_nativeRealization_quantitativeChangingWindows H U A hK P
  have hfield : hfinite = hcanonical := Subsingleton.elim _ _
  subst hfinite
  have hparents : ∀ᵐ ω ∂E.model.π, DyadicExteriorOrderEvent E hcanonical X ω := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [AEActualBandData.ae_sameScale_boundarySign_succ (X n) (hX n)] with ω hω
    obtain ⟨hf, N, hN⟩ := hω
    exact ⟨hf, (X n).geometry_planarSupport hf,
      (X n).signedCircuit ω hf, N, hN⟩
  have hcommon : ∀ᵐ ω ∂E.model.π, CommonDyadicExteriorEvent E hcanonical X ω := by
    filter_upwards [hAE, hparents] with ω hω hp
    refine ⟨hω, ?_, ?_, hp⟩
    · intro i
      let hC : FiniteComponentAt i.1 ω := hω.2.1 i
      let C := BoundedOddComponent.ofSeed i.1 i.2 hC
      refine ⟨hC, ?_⟩
      simpa only [C] using (canonicalExteriorInterfaceSeed_client C)
    · intro i
      let hC : FiniteComponentAt i.1 ω := hω.2.1 i
      refine ⟨hC, ?_⟩
      intro v hv he
      exact ⟨oddCellCut_of_mem_planarExternalBoundary_northeast i.2 hv he,
        mem_dualBoundaryGraph_of_mem_planarExternalBoundary_northeast i.2 hv he⟩
  exact {
    raw_limit := hraw
    balanced_limit := hbal
    zeroWinding_limit := hzero
    native_flip := hflip
    coherentE3 := hE3
    ae_event := hcommon
    radius_tail := by
      intro i L hL
      exact componentRadiusTop_tail_of_crossingArmTails E.model A R i.1 L hL
    count_tail := measure_sourceSameScaleCount_ge_le_exp E.model A hcross
    window := hwindow
    protective := hprotect
    unsignedCovariance := hcov
    offDiagonal := horth
    markedSign := hsign }

end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior
