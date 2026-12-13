import SquareIce.Components.Radius.RealRadiusCutoff
import SquareIce.Analysis.HeightSpectrum.CumulativeNonperiodicSpectral

/-!
# Agreement of real and dyadic cumulative cutoffs

At a power of two, the real cutoff contains exactly the components in the
existing cumulative sum, including the components of radius one.
-/

open scoped BigOperators
open MeasureTheory

namespace SquareIce.Analysis.RealRadiusCumulativeBridge

open SquareIce.Components SquareIce.InfiniteVolume
open PhaseAugmented
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.ComponentBandBridge.ComponentNormalized
open AugmentedCutoffSpectral AugmentedCutoffSpectral.TranslationPeriod
open CumulativeNonperiodicSpectral

noncomputable section

/-- The full real cutoff at the upper dyadic endpoint is the sum of the
normalized actual bands from level zero through that endpoint. -/
theorem value_Iic_two_pow_eq_sum (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {N M : ℕ} (hM : (2 : ℝ) ^ N ≤ (M : ℝ) + 1) (x : Lattice) (ω : Environment) :
    value (Set.Iic ((2 : ℝ) ^ N)) M x ω = ∑ n ∈ Finset.range (N + 1),
      ComponentNormalized.AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) x ω := by
  let s := candidates M x
  calc
    _ = normalizedDyadicPartialCylinder D hfinite N s x ω :=
      (normalizedDyadicPartialCylinder_eq_cutoffCylinder D hfinite N s x ω).symm
    _ = _ := by
      unfold normalizedDyadicPartialCylinder
      apply Finset.sum_congr rfl
      intro n hn
      have hnN := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      have hband : 2 * dyadicScale n ≤ (M : ℝ) + 1 := by
        rw [two_mul_dyadicScale]
        exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hnN).trans hM
      exact value_Ioc_dyadicScale_eq D hfinite n M hband x ω

/-- Both constructions give the same augmented observable at a power of
two, on the same stationary law. -/
theorem fieldObservable_Iic_two_pow_eq (D : StationaryModel)
    (hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {N M : ℕ} (hM : (2 : ℝ) ^ N ≤ (M : ℝ) + 1) :
    fieldObservable D (phaseField (Set.Iic ((2 : ℝ) ^ N)) M
      (Set.Iic_subset_Iic.mpr hM)) = cumulativeObservable D hfinite N := by
  have hre := translateLp_fieldObservable D
    (phaseField (Set.Iic ((2 : ℝ) ^ N)) M (Set.Iic_subset_Iic.mpr hM)) 0
  have hcu := translateLp_cumulativeObservable D hfinite N 0
  rw [translateLp_zero] at hre hcu
  apply Lp.ext
  filter_upwards [hre, hcu] with a hr hc
  rw [hr, hc]
  congr 1
  change phaseValue (Set.Iic ((2 : ℝ) ^ N)) M a.2 0 a.1 =
    ∑ n ∈ Finset.range (N + 1), normalizedPhaseValue
      (AEActualBandData.dyadicBand D hfinite n) a.2 0 a.1
  exact value_Iic_two_pow_eq_sum D hfinite hM _ _

end
end SquareIce.Analysis.RealRadiusCumulativeBridge
