/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.MeasurableWholeExteriorCycle
import SquareIce.TorusLimit.CanonicalActualExternalBoundariesClient

/-!
# Common-law clients of measurable whole exterior cycles

The new measurable `ActualExternalBoundaries` is consumed at every native
dyadic scale.  One AE event carries the full ordered-cycle certificates, and
the generic common realization is instantiated with that same new geometry.
All rectangular-limit, DKKLM, crossing and positive-circuit premises remain
explicit; no nesting or statistical theorem is manufactured here.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open scoped BigOperators ENNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Filter Classical Set
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.AEActualBandData
open SquareIce.TorusLimit
open SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle

namespace SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle.Client

open SquareIce.Environment
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawDyadicExterior

noncomputable section

local instance : MeasurableSpace (List Lattice) := ⊤

/-- The intended dyadic object's whole circuit is genuinely measurable at
all scales and all odd-face marks, pointwise on the environment. -/
theorem measurable_measurableCanonicalDyadicExternalBoundaries_circuit
    (E : E1.BalancedPlaneLimit)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω)
    (n : ℕ) (i : OddFaceIndex) :
    Measurable (fun ω =>
      (measurableCanonicalDyadicExternalBoundaries E hfinite n).circuit ω i) := by
  exact measurable_measurableCanonicalActualExternalBoundaries_circuit
    (AEActualBandData.dyadicBand E.model hfinite n)
    (AEActualBandData.seedComplete_of_isSeedSaturated _
      (AEActualBandData.saturated_isSeedSaturated E.model (dyadicScale n) hfinite)) i

/-- One common probability-one event carries the actual ordered exhaustive
exterior cycle at every dyadic scale and every odd-face mark. -/
theorem ae_all_measurableCanonicalDyadicExteriorCycles
    (E : E1.BalancedPlaneLimit)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω) :
    ∀ᵐ ω ∂E.model.π, ∀ (n : ℕ) (i : OddFaceIndex),
      OrderedWholeExteriorCycle (normalizedHeight ω)
        ((AEActualBandData.dyadicBand E.model hfinite n).seed i)
        ((measurableCanonicalDyadicExternalBoundaries E hfinite n).boundarySign ω i)
        ((measurableCanonicalDyadicExternalBoundaries E hfinite n).circuit ω i) := by
  apply ae_all_iff.mpr
  intro n
  exact ae_all_selectedWholeExteriorCycles (AEActualBandData.dyadicBand E.model hfinite n)

/-- The established generic native common realization, applied to the new
measurable exterior geometry.  `_hX` is supplied for that same geometry. -/
theorem commonLimit_nativeRealization_measurableDyadicExterior
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
    let hfinite := actualOddFiniteField E.model A R
    ∀ (_hX : ∀ n : ℕ, DKKLMFullPlaneInterface
      (measurableCanonicalDyadicExternalBoundaries E hfinite n))
      (hcross : ActualSameScaleCrossingInterface E.model A)
      (P : ActualUniformPositiveCircuitInput E.model),
      CommonDyadicExteriorRealization E A hfinite hcross P
        (fun n => measurableCanonicalDyadicExternalBoundaries E hfinite n) := by
  dsimp only
  intro _hX hcross P
  exact commonLimit_nativeRealization_commonDyadicExterior H U A hK
    (fun n => measurableCanonicalDyadicExternalBoundaries _ _ n) _hX hcross P

/-- The common realization and every measurable selected whole cycle coexist
on one event.  This is still conditional on all of the original common-law
inputs and does not assert global parent ordering or nesting. -/
theorem commonLimit_measurableDyadicExterior_ae_wholeCycles
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
    let hfinite := actualOddFiniteField E.model A R
    ∀ (_hX : ∀ n : ℕ, DKKLMFullPlaneInterface
      (measurableCanonicalDyadicExternalBoundaries E hfinite n))
      (hcross : ActualSameScaleCrossingInterface E.model A)
      (P : ActualUniformPositiveCircuitInput E.model),
      CommonDyadicExteriorRealization E A hfinite hcross P
        (fun n => measurableCanonicalDyadicExternalBoundaries E hfinite n) ∧
      ∀ᵐ ω ∂E.model.π,
        CommonDyadicExteriorEvent E hfinite
          (fun n => measurableCanonicalDyadicExternalBoundaries E hfinite n) ω ∧
        (∀ (n : ℕ) (i : OddFaceIndex),
          OrderedWholeExteriorCycle (normalizedHeight ω)
            ((AEActualBandData.dyadicBand E.model hfinite n).seed i)
            ((measurableCanonicalDyadicExternalBoundaries E hfinite n).boundarySign ω i)
            ((measurableCanonicalDyadicExternalBoundaries E hfinite n).circuit ω i)) := by
  dsimp only
  intro _hX hcross P
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  let R := actualRadiusCircuitInterface_of_jordanCutArmK_eq E.model A hK
  let hfinite := actualOddFiniteField E.model A R
  let realization := commonLimit_nativeRealization_measurableDyadicExterior H U A hK _hX hcross P
  refine ⟨realization, ?_⟩
  filter_upwards [realization.ae_event,
    ae_all_measurableCanonicalDyadicExteriorCycles E hfinite] with ω hcommon hcycles
  exact ⟨hcommon, hcycles⟩

end
end SquareIce.ComponentBandBridge.CompatibleO1.MeasurableWholeExteriorCycle.Client
