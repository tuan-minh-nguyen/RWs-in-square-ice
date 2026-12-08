import SquareIce.Components.RealRadiusCutoff

open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff

/-- The field for `(2,4]` agrees with the established field at dyadic level two. -/
theorem value_two_four_eq_dyadic_two (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (x : Lattice) (ω : Environment) :
    value (Set.Ioc (2 : ℝ) 4) 3 x ω =
      ComponentNormalized.AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite 2) x ω := by
  have hlo : dyadicScale 2 = 2 := by norm_num [dyadicScale]
  have hhi : 2 * dyadicScale 2 = 4 := by rw [hlo]; norm_num
  have h := value_Ioc_dyadicScale_eq D hfinite 2 3 (by rw [hhi]; norm_num) x ω
  rwa [hhi, hlo] at h

#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.ActiveAt
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.measurableSet_activeAt
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.activeAt_Iic_natFloor_iff
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.candidates
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.mem_candidates
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.mem_candidates_of_active
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.cylinder
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.measurable_cylinder
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.cylinder_eq_of_active_subset
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.cylinder_union
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.cylinder_Iic_union_Ioc
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.value
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.value_eq_of_bounds
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.value_Ioc_dyadicScale_eq
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.value_translate
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.phaseValue
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.phaseValue_translate
#print axioms SquareIce.ComponentBandBridge.RealRadiusCutoff.phaseField
#print axioms value_two_four_eq_dyadic_two
