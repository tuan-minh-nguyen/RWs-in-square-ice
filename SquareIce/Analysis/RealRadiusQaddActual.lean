import SquareIce.Analysis.RealRadiusQadd
import SquareIce.Components.O1AEPhysicalCountMoments

/-! # Real planar radius increments under the square-ice crossing inputs -/

open MeasureTheory

namespace SquareIce.Analysis.RealRadiusQaddActual

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
open RealRadiusCutoffSpectral RealPlanarRadiusSpectral RealRadiusQadd

noncomputable section

/-- The planar cutoff identity and logarithmic bound follow from the actual
radius estimate, almost-sure crossing estimate and coherent sign law. -/
theorem exists_qadd_planarRadius_of_ae_crossing (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : O1AECount.AEInterface D E) (S : CoherentE3Input D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R L : ℝ}, 2 ≤ R → (hRL : R ≤ L) → ∀ {M : ℕ}
      (hL : L - 2 ≤ (M : ℝ) + 1),
      let V₀ := planarObservable D (Set.Iic R) M (by
        rw [preimage_add_two_Iic]
        exact Set.Iic_subset_Iic.mpr ((sub_le_sub_right hRL 2).trans hL))
      let V₁ := planarObservable D (Set.Ioc R L) M (by
        rw [preimage_add_two_Ioc]
        exact fun _ h => h.2.trans hL)
      let V₂ := planarObservable D (Set.Iic L) M (by
        rw [preimage_add_two_Iic]
        exact Set.Iic_subset_Iic.mpr hL)
      transverseEnergy D V₂ - transverseEnergy D V₀ = transverseEnergy D V₁ ∧
        0 ≤ transverseEnergy D V₁ ∧ transverseEnergy D V₁ ≤ 4 * ‖V₁‖ ^ 2 ∧
        4 * ‖V₁‖ ^ 2 ≤ C * (1 + Real.log (L / R)) := by
  obtain ⟨K, hK, hbound⟩ :=
    O2CoherentBandMoments.coherent_exists_uniform_originalEvenMoment_allLevels_bound_ae
      D E hradius hcross S 1
  exact exists_qadd_planarRadius D S (actualOddFiniteField D E hradius) hK
    (fun n x => by simpa only [mul_one] using (hbound n x).2)

end
end SquareIce.Analysis.RealRadiusQaddActual
