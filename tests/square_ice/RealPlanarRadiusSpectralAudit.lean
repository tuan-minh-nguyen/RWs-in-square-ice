import SquareIce.Analysis.RealPlanarRadiusSpectral

open MeasureTheory
open SquareIce SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealRadiusCutoffSpectral
open SquareIce.Analysis.RealPlanarRadiusSpectral

/-- The planar radius interval `(5/2, 19/4]` contributes exactly the difference
of the two transverse energies on the augmented stationary action. -/
theorem half_integer_planar_transverseEnergy_sub {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω) :
    let V₀ := planarObservable D (Set.Iic ((5 : ℝ) / 2)) 3 (by
      rw [preimage_add_two_Iic]
      exact Set.Iic_subset_Iic.mpr (by norm_num))
    let V₁ := planarObservable D (Set.Ioc ((5 : ℝ) / 2) (19 / 4)) 3 (by
      rw [preimage_add_two_Ioc]
      exact fun _ h => h.2.trans (by norm_num))
    let V₂ := planarObservable D (Set.Iic ((19 : ℝ) / 4)) 3 (by
      rw [preimage_add_two_Iic]
      exact Set.Iic_subset_Iic.mpr (by norm_num))
    transverseEnergy D V₂ - transverseEnergy D V₀ = transverseEnergy D V₁ ∧
      0 ≤ transverseEnergy D V₁ ∧ transverseEnergy D V₁ ≤ 4 * ‖V₁‖ ^ 2 :=
  planar_transverseEnergy_sub S hfinite (by norm_num) (by norm_num)

#print axioms SquareIce.Analysis.RealRadiusCutoffSpectral.observable
#print axioms SquareIce.Analysis.RealRadiusCutoffSpectral.norm_observable_sq_eq_integral
#print axioms SquareIce.Analysis.RealRadiusCutoffSpectral.norm_observable_sq_le_of_integral_le
#print axioms SquareIce.Analysis.RealRadiusCutoffSpectral.inner_translate_eq_zero_of_disjoint
#print axioms SquareIce.Analysis.RealRadiusCutoffSpectral.norm_observable_union_sq
#print axioms SquareIce.Analysis.RealRadiusCutoffSpectral.norm_observable_sq_le_of_subset
#print axioms SquareIce.Analysis.RealRadiusCutoffSpectral.HasCovariance
#print axioms SquareIce.Analysis.RealRadiusCutoffSpectral.exists_spectrum
#print axioms SquareIce.Analysis.RealRadiusCutoffSpectral.exists_additive_spectra
#print axioms SquareIce.Analysis.RealRadiusCutoffSpectral.transverseEnergy
#print axioms SquareIce.Analysis.RealRadiusCutoffSpectral.transverseEnergy_eq_integral
#print axioms SquareIce.Analysis.RealRadiusCutoffSpectral.transverseEnergy_Iic_sub_Iic
#print axioms SquareIce.Analysis.RealPlanarRadiusSpectral.planarObservable
#print axioms SquareIce.Analysis.RealPlanarRadiusSpectral.exists_planar_spectrum
#print axioms SquareIce.Analysis.RealPlanarRadiusSpectral.planarObservable_Iic_eq
#print axioms SquareIce.Analysis.RealPlanarRadiusSpectral.planarObservable_Ioc_eq
#print axioms SquareIce.Analysis.RealPlanarRadiusSpectral.planar_transverseEnergy_sub
#print axioms half_integer_planar_transverseEnergy_sub
