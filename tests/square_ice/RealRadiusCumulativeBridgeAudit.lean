import SquareIce.Analysis.RealRadiusCumulativeBridge

open MeasureTheory
open SquareIce SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.RealRadiusCumulativeBridge

/-- The real cumulative cutoff at radius one retains the zeroth actual band. -/
theorem fieldObservable_radius_one_eq_cumulative_zero (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) :
    fieldObservable D (phaseField (Set.Iic (1 : ℝ)) 0 (Set.Iic_subset_Iic.mpr (by norm_num))) =
      cumulativeObservable D hfinite 0 := by
  simpa only [pow_zero] using
    fieldObservable_Iic_two_pow_eq D hfinite (N := 0) (M := 0) (by norm_num)

#print axioms SquareIce.Analysis.RealRadiusCumulativeBridge.value_Iic_two_pow_eq_sum
#print axioms SquareIce.Analysis.RealRadiusCumulativeBridge.fieldObservable_Iic_two_pow_eq
#print axioms fieldObservable_radius_one_eq_cumulative_zero
