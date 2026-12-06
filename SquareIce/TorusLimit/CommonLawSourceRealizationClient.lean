/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.CommonLawSourceRealization

set_option autoImplicit false
set_option warningAsError true

/-! A concrete import client for the conditional common-source transports. -/

open scoped BigOperators ENNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Filter Set
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.AEActualBandData
open SquareIce.TorusLimit
open SquareIce.UnpinnedDKKLM
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawSourceRealization
open SquareIce.TorusLimit.O1PhysicalCoherentCommonPlane
open SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}

/-- At natural outer radius eight, the source adapter applies with the
original factor two and exactly the radius-four positive Jordan event. -/
example (D : StationaryModel) (S : SourceInput D μ arrows height) (v : Lattice) :
    D.π {ω | ¬ Nonempty (JordanNestedAlternatingCircuits
      (normalizedHeight ω) v 4 8)} ≤
        ENNReal.ofReal (2 * (4 / (8 : ℝ)) ^ S.beta) :=
  noJordanCircuit_tail_of_source S v 8 (by decide)

/-- The full physical package needs no arguments beyond the existing `H,U,S`.
Its radius field is usable at the literal threshold `L = 64`. -/
example
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (S : SourceInput (commonLimitCertificate H U).balancedPlaneLimit.model
      μ arrows height) (i : OddFaceIndex) :
    (commonLimitCertificate H U).balancedPlaneLimit.model.π
      {ω | ENNReal.ofReal 64 < componentRadiusTop (normalizedHeight ω) i.1} ≤
        ENNReal.ofReal ((2 * (32 : ℝ) ^ S.beta) * 64 ^ (-S.beta)) :=
  (commonLimit_physicalCoherentCommonPlaneStatistics_of_source H U S).radius_tail
    i 64 (by norm_num)

/-- The increment conclusion has the precise common finite-component field,
not a separately supplied finite field or a pointwise crossing premise. -/
example
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (S : SourceInput (commonLimitCertificate H U).balancedPlaneLimit.model
      μ arrows height) (x : Lattice) :
    Summable (fun j => ∫ ω, dyadicIncrement
      (commonLimitCertificate H U).balancedPlaneLimit.model
      (actualOddFiniteField (commonLimitCertificate H U).balancedPlaneLimit.model
        (toCrossingArmTails S) (actualRadiusCircuitInterface_of_source S))
      j x ω ^ 2 ∂(commonLimitCertificate H U).balancedPlaneLimit.model.π) :=
  (commonLimit_physicalCoherentCommonPlaneStatistics_of_source H U S).increment_l2 x

#check @commonLimit_nativeRealization_of_source
#check @commonLimit_physicalCoherentCommonPlaneStatistics_of_source
