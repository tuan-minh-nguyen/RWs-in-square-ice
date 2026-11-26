import SquareIce.Components.ActualCrossingArmIncrementTail
import SquareIce.TorusLimit.BalancedPlaneE1
import SquareIce.Components.ComponentNormalizedGlobalGradient

/-!
# E1-compatible client of the actual crossing-arm increment tail

The arm law, radius/circuit interface and all native dyadic fields below live
on one `E1.BalancedPlaneLimit.model`.  At explicit arm exponent `11`, the
client retains the common all-odd-component finite-component and exact height
reconstruction event alongside the quantitative increment bound and
summability.  It does not inhabit E1, the arm law, or the circuit interface.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open SquareIce Environment

namespace SquareIce.ComponentBandBridge.CompatibleO1.ActualCrossingArmClient

open Components InfiniteVolume ComponentBandBridge ComponentNormalized
open SquareIce.TorusLimit E1
open ProtectiveTail ProtectiveTail.ActualCrossingArm

noncomputable section

/-- A common-model, explicit-exponent client: native geometry on one AE event,
plus the actual second-moment tail and its summable majorant. -/
theorem balancedPlane_eleven_commonGeometry_and_summable_increment
    (P : BalancedPlaneLimit)
    (A : CrossingArmTails Environment Lattice Lattice P.model.π)
    (hradius : ActualRadiusCircuitInterface P.model A) (hβ : A.beta = 11)
    (x : Lattice) :
    (∀ᵐ ω ∂P.model.π,
      (∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) ∧
      (∀ {u v : Lattice} (p : ComponentFacePath u v),
        ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) =
          globalNormalizedPathSum ω p)) ∧
    (∀ j : ℕ,
      (∫ ω, dyadicIncrement P.model (actualOddFiniteField P.model A hradius) j x ω ^ 2
        ∂P.model.π) ≤ dyadicIncrementSecondFactor A.beta *
          (dyadicIncrementSecondRate A.beta) ^ j) ∧
    Summable (fun j => ∫ ω,
      dyadicIncrement P.model (actualOddFiniteField P.model A hradius) j x ω ^ 2
        ∂P.model.π) := by
  have hβ10 : 10 < A.beta := by rw [hβ]; norm_num
  have hβ4 : 4 < A.beta := by linarith
  refine ⟨?_, ?_, summable_integral_dyadicIncrement_sq_of_crossingArmTails
    P.model A hradius hβ10 x⟩
  · filter_upwards [ae_allOddFacesFinite_of_crossingArmTails P.model A hradius] with ω hω
    refine ⟨hω, ?_⟩
    intro u v p
    exact height_sub_eq_globalNormalizedPathSum hω p
  · intro j
    exact integral_dyadicIncrement_sq_le_of_crossingArmTails P.model A hradius hβ4 x j

end

end SquareIce.ComponentBandBridge.CompatibleO1.ActualCrossingArmClient
