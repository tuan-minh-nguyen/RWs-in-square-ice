import SquareIce.Analysis.PlanarLongScalarComparison
import SquareIce.Analysis.RealPlanarSourceNormalization

/-! # Transverse energy of an interval of planar radii -/

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set
open scoped ENNReal
open SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.Components SquareIce.TorusLimit
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
open SquareIce.Analysis.RealPlanarRadiusSpectral SquareIce.Analysis.RealRadiusCutoffSpectral
open SquareIce.Analysis.RealPlanarTransverseScale

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}

/-- We can take the two cumulative observables with their own candidate boxes. -/
theorem planarCumulativeEnergy_sub
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height) (hS : CoherentE3Input D)
    {r R : ℝ} (hrR : r ≤ R) :
    let u := planarObservable D (Ioc r R) ⌈R⌉₊ (by
      rw [preimage_add_two_Ioc]
      exact fun _ h => h.2.trans (by linarith [Nat.le_ceil R]))
    planarCumulativeEnergy D R - planarCumulativeEnergy D r = transverseEnergy D u ∧
      0 ≤ transverseEnergy D u ∧ transverseEnergy D u ≤ 4 * ‖u‖ ^ 2 := by
  have hR : R - 2 ≤ (⌈R⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil R]
  have hr : (fun t : ℝ => t + 2) ⁻¹' Iic r ⊆ Iic ((⌈R⌉₊ : ℝ) + 1) := by
    rw [preimage_add_two_Iic]
    exact Iic_subset_Iic.mpr ((sub_le_sub_right hrR 2).trans hR)
  have he : planarCumulativeObservable D r = planarObservable D (Iic r) ⌈R⌉₊ hr :=
    observable_eq_of_bounds D _ _
  unfold planarCumulativeEnergy
  rw [he]
  exact planar_transverseEnergy_sub hS (ae_finiteComponentAt_of_source S) hrR hR

private theorem planar_band_count_le {r R : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R) :
    (BandMoments.bandJ r R : ℝ) ≤ (3 + (Real.log 2)⁻¹) * (1 + Real.log (R / r)) := by
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h := Real.log_nonneg ((one_le_div (zero_lt_one.trans_le hr)).2 hrR)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 (R / r) by
    rw [Real.logb]; positivity)
  rw [Real.logb, div_eq_mul_inv] at hceil
  rw [BandMoments.bandJ, Nat.cast_add, Real.logb]
  norm_num
  rw [div_eq_mul_inv (Real.log (R / r))]
  linarith only [hceil, h, inv_nonneg.mpr h₂.le]

/-- The logarithmic increment bound includes all real radii starting at one. -/
theorem exists_planar_energy_increment
    (S : UnpinnedDKKLM.SourceInput D μ₀ arrows height) (hS : CoherentE3Input D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r R : ℝ}, 1 ≤ r → r ≤ R →
      |planarCumulativeEnergy D R - planarCumulativeEnergy D r| ≤ C * (1 + Real.log (R / r)) := by
  let E := UnpinnedDKKLM.toCrossingArmTails S
  have hf := ae_finiteComponentAt_of_source S
  have hcross : O1AECount.AEInterface D E :=
    O1PhysicalNesting.CommonPlane.UnpinnedSource.aeInterface S hf
  obtain ⟨B, hB, hband, _⟩ := exists_planarBand_and_cutoff_moment_bounds D E hcross hS hf 1 (by decide)
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  refine ⟨4 * B * (3 + (Real.log 2)⁻¹), by positivity, ?_⟩
  intro r R hr hrR
  have hI : (fun t : ℝ => t + 2) ⁻¹' Ioc r R ⊆ Iic ((⌈R⌉₊ : ℝ) + 1) := by
    rw [preimage_add_two_Ioc]
    exact fun _ h => h.2.trans (by linarith [Nat.le_ceil R])
  let u := planarObservable D (Ioc r R) ⌈R⌉₊ hI
  have hv : planarObservableLp D (Ioc r R) ⌈R⌉₊ hI 2 = u :=
    Lp.ext (coeFn_planarObservableLp D _ _ _ 2)
  have hu : ‖u‖ ^ 2 ≤ B * (BandMoments.bandJ r R : ℝ) := by
    rw [← hv, ← pow_one (BandMoments.bandJ r R : ℝ)]
    exact norm_planarObservableLp_pow_le D _ _ 1 (by decide) hI (hband r R hr hrR)
  obtain ⟨he, h₀, h₁⟩ := planarCumulativeEnergy_sub S hS hrR
  rw [he, abs_of_nonneg h₀]
  calc
    _ ≤ 4 * ‖u‖ ^ 2 := h₁
    _ ≤ 4 * (B * (BandMoments.bandJ r R : ℝ)) := by gcongr
    _ ≤ 4 * (B * ((3 + (Real.log 2)⁻¹) * (1 + Real.log (R / r)))) := by
      gcongr
      exact planar_band_count_le hr hrR
    _ = _ := by ring

end
end SquareIce.FiniteCell.ShortInterval
