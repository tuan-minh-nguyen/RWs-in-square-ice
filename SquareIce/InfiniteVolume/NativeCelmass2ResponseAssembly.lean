/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativeTiledTrialU4
import SquareIce.InfiniteVolume.NativeCelmass2N4Bridge
import SquareIce.InfiniteVolume.NativeBoundedCumulativeCutoffBridge
import SquareIce.Probability.BoundedCovariantFiniteRangeBridgeClient

/-!
# Native cumulative-cutoff response assembly

This module joins, on one and the same finite-range field `G`, the existing
square-cell `L⁴` trial estimate, the three-face native `L⁴` estimate, the
three-face native `L²` estimate, and the joint primal/dual response comparison.
The two source-scale tail estimates and the changing-cell `celiso` identity
remain explicit premises.  No logarithmic estimate or physical-response claim
is made.

The final theorem also records the precise limitation of this assembly: an
arbitrary bounded-covariant field cannot be fed to it by choosing a
value-preserving finite-range representative.  The actual east-arrow stream
is a counterexample to such a universal representative section.  This does
not rule out a future cell operator defined directly on bounded-covariant
fields.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2Response

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeTiledTrialU4
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNormalizedQhtail
open SquareIce.CellGrid SquareIce.CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- The full native-budget response comparison on a genuine finite-range
cumulative-cutoff dictionary.  `hβ` is the common `L⁴` exponent threshold;
its `10 < beta` consequence supplies the `L²` bridge.  All eight statistical
and geometric inputs (`C`, `hceliso`, the two tail budgets, scale, square-cell
geometry, unit forcing and the mass/current local statistics used by the
imported comparison) retain their literal normalizations. -/
theorem abs_scaledMassiveResponse_sub_celiso_le_celmass2_commonScale_of_finiteRange_native_budgets
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (G : FiniteRangeFaceField) (C : CumulativeCutoffDictionary D G N)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) {s d : ℝ}
    (hνs : ν ≤ s) (hs : 1 ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    {lambda r B4 C2 : ℝ} (hlambda : 0 < lambda) (hr : 0 < r)
    (hscale : lambda * r ^ 2 * s ^ 2 = 1)
    (hmr : (U.m : ℝ) = r) (hsquare : U.n = U.m)
    (hB4 : 0 ≤ B4) (hC2 : 0 ≤ C2)
    (hbudget4 : (256 / ν) *
      (r * s * (3 * nativeShiftedTailBound4 E.beta N)) ^ 2 ≤
        B4 * (s * d + s⁻¹))
    (hbudget2 : 4 * (r * s *
      ((2 * |(WithLp.fst (FiniteCell.pair p (s • p))).ofLp 0 +
          (WithLp.fst (FiniteCell.pair p (s • p))).ofLp 1| +
        |(WithLp.fst (FiniteCell.pair p (s • p))).ofLp 0 -
          (WithLp.fst (FiniteCell.pair p (s • p))).ofLp 1|) *
        nativeShiftedTailBound E.beta N)) ^ 2 ≤ C2 * (s * d + s⁻¹))
    (hceliso : ∫ a, inner ℝ (FiniteCell.pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (FiniteCell.pair p (s • p))) ∂jointLaw D U = 2 * s + s * d / 2) :
    |D.scaledMassiveResponse hν.le hlambda
        (D.driftXi (fun i => (WithLp.fst (FiniteCell.pair p (s • p))).ofLp i)) -
      (s - ν)| ≤
      (1 + 2 * (2 * ν⁻¹) +
        (4 * (2 * ν⁻¹) + 8 +
          (4 * correctorGradientConstant ν (finiteRangeFaceAmplitude G)) * B4 + C2) +
        2 * Real.sqrt (((2 + ν) * (2 * ν⁻¹)) *
          (4 * (2 * ν⁻¹) + 8 +
            (4 * correctorGradientConstant ν (finiteRangeFaceAmplitude G)) * B4 + C2))) *
        (s * Real.sqrt d + 1) := by
  have hβ10 : 10 < E.beta := by linarith
  have hrs : 0 ≤ r * s := mul_nonneg hr.le (zero_le_one.trans hs)
  have hN4 : (256 / ν) * (r * s * celmass2N4 D G) ^ 2 ≤
      B4 * (s * d + s⁻¹) :=
    celmass2_hN4_of_native_budget D E hradius hβ N G C hν hrs hbudget4
  have hN2 : 4 * (r * s * celmass2N2xi D G (FiniteCell.pair p (s • p))) ^ 2 ≤
      C2 * (s * d + s⁻¹) :=
    celmass2_hN2_of_native_budget D E hradius hβ10 N G C
      (FiniteCell.pair p (s • p)) hrs hbudget2
  exact abs_scaledMassiveResponse_sub_celiso_le_celmass2_commonScale_nativeU4
    D G U ν hν hνs hs hd hd1 p hp hlambda hr hscale hmr hsquare
    hB4 hC2 hN4 hN2 hceliso


end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2Response

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2Response

open SquareIce SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.InfiniteVolume.StationaryModel

/-- There is no universal way to replace a bounded-covariant field by a
finite-range field with exactly the same values.  Instantiating the finite-
range response assembly therefore requires more than bounded covariance.
The proof uses the existing physical east-arrow counterexample. -/
theorem no_valuePreserving_finiteRange_representative_section :
    ¬ ∃ F : BoundedCovariantFaceField → FiniteRangeFaceField,
      ∀ (H : BoundedCovariantFaceField) (ω : Environment) (x : Lattice),
        (F H).data.toFun ω x = H.toFun ω x := by
  rintro ⟨F, hF⟩
  exact no_finiteRange_eastArrowStreamPerturbation
    ⟨F eastArrowStreamPerturbation, hF eastArrowStreamPerturbation⟩

end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2Response
