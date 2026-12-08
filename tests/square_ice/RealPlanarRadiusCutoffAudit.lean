import SquareIce.Components.RealPlanarRadiusCutoff
import SquareIce.Components.SingletonComponent

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.ComponentBandBridge
open Metric

/-- The filled planar region of a singleton odd component has radius three. -/
theorem filledPlanarComponent_radius_singleton {h : Lattice → ℤ} {seed : Lattice}
    (hs : OddFace seed) (hC : (complementComponent h seed).Finite)
    (hone : complementComponent h seed = {seed}) :
    1 + diam (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed))) = 3 := by
  rw [filledPlanarComponent_radius_eq_dualRadius_add_two hs hC,
    SingletonComponent.dualRadius_singleton hs hone hC]
  norm_num

#print axioms SquareIce.TorusLimit.diam_planeFill_eq_diam_oddFaces
#print axioms SquareIce.TorusLimit.filledPlanarComponent_radius_eq_dualRadius_add_two
#print axioms SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.ActiveAt
#print axioms SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.activeAt_iff_dual_activeAt
#print axioms SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.cylinder
#print axioms SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.cylinder_eq_dual_cylinder
#print axioms SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.preimage_add_two_Iic
#print axioms SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.preimage_add_two_Ioc
#print axioms SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.cylinder_Iic_eq_dual
#print axioms SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.cylinder_Ioc_eq_dual
#print axioms SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.phaseField
#print axioms SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff.phaseField_apply_eq_cylinder
#print axioms filledPlanarComponent_radius_singleton
