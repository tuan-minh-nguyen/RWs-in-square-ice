import SquareIce.Components.RealPlanarRadiusCutoff
import SquareIce.Analysis.RealRadiusCutoffSpectral

/-! # Nonperiodic transverse energy at planar radii -/

open MeasureTheory

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open SquareIce.InfiniteVolume SquareIce.ComponentBandBridge
open PhaseAugmented
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open RealPlanarRadiusCutoff RealRadiusCutoffSpectral
open AugmentedCutoffSpectral O2FiniteSpectralDensity

noncomputable section

theorem exists_planar_spectrum {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {I : Set ℝ} {M : ℕ} (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Set.Iic ((M : ℝ) + 1)) :
    ∃ ν : Measure Torus, IsFiniteMeasure ν ∧ (∀ t, ν {t} = 0) ∧
      HasCovariance D (planarObservable D I M hI) ν :=
  exists_spectrum S hfinite hI

/-- The transverse energy increment for the radii of the filled planar
components is the energy of the planar radius interval. -/
theorem planar_transverseEnergy_sub {D : StationaryModel}
    (S : CoherentE3Input D)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {R L : ℝ} (hRL : R ≤ L) {M : ℕ} (hL : L - 2 ≤ (M : ℝ) + 1) :
    let hR : R - 2 ≤ (M : ℝ) + 1 := (sub_le_sub_right hRL 2).trans hL
    let V₀ := planarObservable D (Set.Iic R) M
      (by rw [preimage_add_two_Iic]; exact Set.Iic_subset_Iic.mpr hR)
    let V₁ := planarObservable D (Set.Ioc R L) M
      (by rw [preimage_add_two_Ioc]; exact fun _ h => h.2.trans hL)
    let V₂ := planarObservable D (Set.Iic L) M
      (by rw [preimage_add_two_Iic]; exact Set.Iic_subset_Iic.mpr hL)
    transverseEnergy D V₂ - transverseEnergy D V₀ = transverseEnergy D V₁ ∧
      0 ≤ transverseEnergy D V₁ ∧ transverseEnergy D V₁ ≤ 4 * ‖V₁‖ ^ 2 := by
  dsimp only
  rw [planarObservable_Iic_eq D L M hL,
    planarObservable_Iic_eq D R M ((sub_le_sub_right hRL 2).trans hL),
    planarObservable_Ioc_eq D R L M hL]
  exact transverseEnergy_Iic_sub_Iic S hfinite (sub_le_sub_right hRL 2) hL

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
