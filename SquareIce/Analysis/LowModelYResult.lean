import SquareIce.Analysis.B1A2LowModelZeroCZ
import SquareIce.Analysis.LowModelYWeakShift

/-!
# LowModelY handoff

Unconditional results: the exact Y/zero Fourier-shift identities, weak-type
transport, and the doubling instance for counting measure on `TwoIndex`.

The final weak-(1,1) theorem below still assumes the genuine CZ class of the
**zero** model.  Neither the Y nor the zero CZ class is manufactured here.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

/-- Weak-(1,1) for the literal low Y model, with lattice doubling proved and
only the original zero-model CZ input remaining. -/
theorem hasWeakType_one_one_b1A2LowModelY_of_zero_cz_final {μ : ℝ} (hμ : 0 < μ)
    [IsTwoSidedKernel 4 (convolutionCZKernel
      (periodicKernel2 (b1A2LowModelZero μ)))] :
    HasWeakType (kernelConvolution (periodicKernel2 (b1A2LowModelY μ))) 1 1
      Measure.count Measure.count (2 * ((C10_0_3 4 : ℝ≥0∞) + 2)) := by
  letI : Measure.IsDoubling (volume : Measure TwoIndex) (defaultA 4) :=
    twoIndexCountIsDoubling
  exact hasWeakType_one_one_b1A2LowModelY_of_zero_cz_y hμ

#print axioms hasWeakType_one_one_b1A2LowModelY_of_zero_cz_final

end
end SquareIce.MassiveMultiplier
