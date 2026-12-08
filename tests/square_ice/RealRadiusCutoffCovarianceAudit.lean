import SquareIce.Components.RealRadiusCutoffCovariance

open MeasureTheory
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

/-- The real cutoff at `5/2` is orthogonal to the interval `(5/2, 17/4]`
at any two lattice faces on the stationary law. -/
theorem half_integer_cutoff_covariance_eq_zero {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (x y : Lattice) :
    (∫ ω, value (Set.Iic ((5 : ℝ) / 2)) 4 x ω *
      value (Set.Ioc ((5 : ℝ) / 2) (17 / 4)) 4 y ω ∂D.π) = 0 := by
  have hI : Set.Iic ((5 : ℝ) / 2) ⊆ Set.Iic ((4 : ℕ) + 1 : ℝ) :=
    Set.Iic_subset_Iic.mpr (by norm_num)
  have hJ : Set.Ioc ((5 : ℝ) / 2) (17 / 4) ⊆ Set.Iic ((4 : ℕ) + 1 : ℝ) :=
    fun _ h => h.2.trans (by norm_num)
  exact integral_value_mul_eq_zero_of_disjoint S hfinite hI hJ (Set.Iic_disjoint_Ioc le_rfl) x y

#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.integral_value_mul_eq_zero_of_disjoint
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.integral_value_mul_eq_zero_of_dist
#print axioms half_integer_cutoff_covariance_eq_zero
