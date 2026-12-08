import SquareIce.Analysis.RealRadiusQaddActual

open SquareIce SquareIce.Components SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarRadiusSpectral SquareIce.Analysis.RealRadiusCutoffSpectral
open SquareIce.Analysis.RealRadiusQaddActual

/-- The square-ice moment estimate controls the contribution of planar
radii in `(3,15/2]` to the energy. -/
theorem exists_squareIce_planar_band_bound (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : O1AECount.AEInterface D E) (S : CoherentE3Input D) :
    let V := planarObservable D (Set.Ioc (3 : ℝ) (15 / 2)) 6 (by
      rw [preimage_add_two_Ioc]
      exact fun _ h => h.2.trans (by norm_num))
    ∃ C : ℝ, 0 < C ∧ transverseEnergy D V ≤ C * (1 + Real.log ((15 / 2) / 3)) := by
  dsimp only
  obtain ⟨C, hC, h⟩ := exists_qadd_planarRadius_of_ae_crossing D E hradius hcross S
  have hf := h (R := 3) (L := 15 / 2) (by norm_num) (by norm_num) (M := 6) (by norm_num)
  exact ⟨C, hC, hf.2.2.1.trans hf.2.2.2⟩

#print axioms SquareIce.Analysis.RealRadiusQaddActual.exists_qadd_planarRadius_of_ae_crossing
#print axioms exists_squareIce_planar_band_bound
