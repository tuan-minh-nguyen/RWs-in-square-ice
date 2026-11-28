/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.ResponseDefectSkewDecomposition
import SquareIce.Probability.NonzeroTiltTimeHessian

/-!
# Full-plane Laplace trace in reversible/skew/gap form

This module composes the proved full-plane Laplace--Green--Kubo identity with
the exact full/reversible-minimizer decomposition.  It is a fixed-mass
operator identity.  It does not estimate the minimizer gap or prove a
small-mass asymptotic.
-/

open scoped BigOperators

namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryModel

noncomputable section

/-- The actual scaled full-plane second-moment Laplace transform, expressed
axis by axis through the reversible energy, dual skew energy, and skew energy
of the full-minus-reversible minimizer gap.  The physical stream mass is
`2 * lambda`; all coefficients and signs are unchanged from the response and
Green--Kubo identities. -/
theorem fullPlane_scaledLaplace_eq_reversible_dualSkew_gap_trace
    (D : StationaryModel) (start : Lattice) {lambda : ℝ} (hlambda : 0 < lambda) :
    lambda ^ 2 * secondMomentLaplace
        (fullPlaneAnnealedSecondMoment D start) lambda =
      2 + ∑ i : Axis,
        2 * (D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i) -
          D.dissipativeSkewPair.dualSkewEnergy hlambda (D.phi i) +
          D.dissipativeSkewPair.hMinusEnergy hlambda
            (D.dissipativeSkewPair.A
              ((D.dissipativeSkewPair.minusEquiv hlambda).symm (D.phi i) -
                (D.dissipativeSkewPair.hEquiv hlambda).symm (D.phi i)))) := by
  rw [fullPlane_scaledLaplace_eq_massiveResponse_trace D start
    (fullPlaneLaplaceGreenKuboIdentity_proved D start) hlambda]
  apply congrArg (fun x : ℝ => 2 + x)
  apply Finset.sum_congr rfl
  intro i _hi
  exact D.massiveResponse_eq_two_hMinusEnergy_sub_two_dualSkewEnergy_add_two_gapSkewEnergy
    hlambda (D.phi i)

end

end SquareIce.FullPlaneWalk
