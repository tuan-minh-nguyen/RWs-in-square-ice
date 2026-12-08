import SquareIce.Analysis.RealRadiusQadd

open MeasureTheory
open SquareIce SquareIce.Components SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealRadiusCutoffSpectral SquareIce.Analysis.RealPlanarRadiusSpectral
open SquareIce.Analysis.RealRadiusQadd

/-- The logarithmic bound includes the planar interval `(2,4]`, which
contains the smallest planar component radius. -/
theorem exists_planar_band_two_four_bound (D : StationaryModel)
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {K : ℝ} (hK : 0 < K) (hband : ∀ n x,
      (∫ ω, (ComponentNormalized.AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π) ≤ K) :
    let V := planarObservable D (Set.Ioc (2 : ℝ) 4) 2 (by
      rw [preimage_add_two_Ioc]
      exact fun _ h => h.2.trans (by norm_num))
    ∃ C : ℝ, 0 < C ∧ transverseEnergy D V ≤ C * (1 + Real.log (4 / 2)) := by
  dsimp only
  obtain ⟨C, hC, h⟩ := exists_qadd_planarRadius D S hfinite hK hband
  have h24 := h (R := 2) (L := 4) le_rfl (by norm_num) (M := 2) (by norm_num)
  exact ⟨C, hC, h24.2.2.1.trans h24.2.2.2⟩

#print axioms SquareIce.Analysis.RealRadiusBandSecondMoment.norm_observable_Ioc_sq_le
#print axioms SquareIce.Analysis.RealRadiusQadd.exists_qadd_realRadius
#print axioms SquareIce.Analysis.RealRadiusQadd.exists_qadd_planarRadius
#print axioms exists_planar_band_two_four_bound
