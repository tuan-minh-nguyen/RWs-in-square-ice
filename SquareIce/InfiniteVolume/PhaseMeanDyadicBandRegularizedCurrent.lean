import SquareIce.InfiniteVolume.NativePhaseMeanBandCurrent

/-!
# Regularized current summation for the native phase-mean dyadic bands

The native geometric `L⁴` bound for the scalar checkerboard phase mean is
instantiated in the actual band-residual current representation. The tail of
the scalar forcing and both represented current components therefore converge
absolutely in `L²`, with explicit dyadic bounds, and the summed stream operator
is the forward divergence of the two summed currents.

This is a theorem about the scalar phase mean of the two genuine fixed-phase
representatives. It does not promote that phase mean to a phase-zero or
unphased field.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.Analysis.O2DyadicSummation

noncomputable section

/-- **Regularized native phase-mean current slice.** For every tail `N`, the
actual scalar forcing and the two current representations of the literal
native phase-mean dyadic bands are absolutely summable in `L²`. Their summed
stream operator is the forward divergence of the summed currents.

The only statistical input is the same actual-radius/crossing-arm interface
used for the native band majorant. The constants retain both the axis weights
and the native factor `6 * dyadicIncrementFourthFactor E.beta`. -/
theorem phaseMeanDyadicBand_regularized_summableSlice
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 26 < E.beta)
    (xi : Axis → ℝ) (u : Lp ℂ 4 D.π) (a N : ℕ) :
    let A := |xi 0 + xi 1| + |xi 0 - xi 1|
    let C := 6 * dyadicIncrementFourthFactor E.beta
    let K := 4 * Real.sqrt 2 * C * ‖u‖
    ∃ c0 c1 : ℕ → D.H,
      (∀ k : ℕ, streamOperator D
        (phaseMeanDyadicBand D (actualOddFiniteField D E hradius) (N + k))
        (fourToTwo D u) = forwardDivergence D (c0 k) (c1 k)) ∧
      Summable (fun k : ℕ => streamForcing D
        (phaseMeanDyadicBand D (actualOddFiniteField D E hradius) (N + k)) xi) ∧
      ‖∑' k : ℕ, streamForcing D
        (phaseMeanDyadicBand D (actualOddFiniteField D E hradius) (N + k)) xi‖ ≤
        (A * C) * dyadicRate a N * dyadicRateSum a ∧
      Summable c0 ∧ Summable c1 ∧
      Summable (fun k : ℕ => streamOperator D
        (phaseMeanDyadicBand D (actualOddFiniteField D E hradius) (N + k))
        (fourToTwo D u)) ∧
      (∑' k : ℕ, streamOperator D
        (phaseMeanDyadicBand D (actualOddFiniteField D E hradius) (N + k))
        (fourToTwo D u)) =
        forwardDivergence D (∑' k : ℕ, c0 k) (∑' k : ℕ, c1 k) ∧
      ‖∑' k : ℕ, c0 k‖ ≤ K * dyadicRate a N * dyadicRateSum a ∧
      ‖∑' k : ℕ, c1 k‖ ≤ K * dyadicRate a N * dyadicRateSum a := by
  dsimp only
  have hC : 0 ≤ 6 * dyadicIncrementFourthFactor E.beta :=
    mul_nonneg (by norm_num) (dyadicIncrementFourthFactor_nonneg E.beta)
  exact actualBandResidualCurrent_regularized_summableSlice D
    (fun n => phaseMeanDyadicBand D (actualOddFiniteField D E hradius) n)
    xi u a N (6 * dyadicIncrementFourthFactor E.beta) hC
    (phaseMeanDyadicBand_current_majorant D E hradius hβ a N)

end

end SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent
