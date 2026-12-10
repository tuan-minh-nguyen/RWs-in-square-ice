/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaWholeInteriorTranslation
import SquareIce.TorusLimit.SquareIceNativeColoringTransferM7

/-! Translation of the centred coupling under the balanced arrow limit. -/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace SquareIce.RaySpinka.CenteredWholeInteriorCoupling

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.RaySpinka NativeCellCovariance NativeColoringCoupling
open SquareIce.RaySpinka.WholeInteriorLimit

noncomputable section
set_option warningAsError true
set_option autoImplicit false

/-- Balanced full-plane colourings supply the translation invariance without
an additional hypothesis. -/
def balancedCenteredFamily
    (E : E1.BalancedPlaneLimit) (Rext R : ℕ) (ε : ℝ)
    (c₀ : ProperInteriorExteriorCoupling (shiftedColoringLaw E.law)
      (outsideColorCube 0 (Rext - 1)) (observationColorSupport 0 R) ε) :
    ∀ a : Lattice, ProperInteriorExteriorCoupling (shiftedColoringLaw E.law)
      (outsideColorCube a (Rext - 1)) (observationColorSupport a R) ε :=
  centeredFamily (shiftedColoringLaw E.law) Rext R ε
    (fun a => E1.measurePreserving_balanced_nativeColorTranslate E (-a)) c₀

end

end SquareIce.RaySpinka.CenteredWholeInteriorCoupling
