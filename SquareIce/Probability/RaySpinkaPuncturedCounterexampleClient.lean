import SquareIce.Probability.RaySpinkaPuncturedCounterexample

/-!
# Executable checks for the punctured-plane counterexample

These clients are deliberately not used by the main proof.  They expose the
exact numerical colours and independently reapply the final counterexample to
the literal universal statement.
-/

namespace SquareIce.RaySpinkaPlanarCounterexample.Client

open SquareIce SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaPlanarCounterexample

/-- All eight colours on the radius-one cycle, in walk order. -/
theorem radiusOne_color_profile :
    vortexColoring v10 = 1 ∧
    vortexColoring v11 = 2 ∧
    vortexColoring v01 = 1 ∧
    vortexColoring vn11 = 0 ∧
    vortexColoring vn10 = 2 ∧
    vortexColoring vn1n1 = 1 ∧
    vortexColoring v0n1 = 0 ∧
    vortexColoring v1n1 = 2 := by
  decide

/-- The only nontrivial adjustments on that cycle are at its last two vertices. -/
theorem radiusOne_adjustment_profile :
    vortexAdjustment (1, 0) = 0 ∧
    vortexAdjustment (1, 1) = 0 ∧
    vortexAdjustment (0, 1) = 0 ∧
    vortexAdjustment (-1, 1) = 0 ∧
    vortexAdjustment (-1, 0) = 0 ∧
    vortexAdjustment (-1, -1) = 0 ∧
    vortexAdjustment (0, -1) = 1 ∧
    vortexAdjustment (1, -1) = 2 := by
  decide

/-- A direct nonzero-integral client, separate from the curl-free negation. -/
theorem radiusOne_circulation_ne_zero :
    walkIntegral (fun x y : puncturedPlane =>
      colorIncrement (vortexColoring x) (vortexColoring y)) radiusOneWalk ≠ 0 := by
  rw [radiusOneWalk_circulation]
  norm_num

/-- Reapplication to the exact goal signature, using only exported declarations. -/
theorem client_exact_requested_statement_is_false :
    ¬ (∀ {D : Set (ℤ × ℤ)}, RaySpinkaGeneralHeight.IsSimplyConnected D →
      ∀ c : D → ZMod 3, IsProperColoringOn D c → ColorCurlFreeOn D c) :=
  requested_planar_bridge_is_false

end SquareIce.RaySpinkaPlanarCounterexample.Client
