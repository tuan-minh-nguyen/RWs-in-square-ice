import SquareIce.Components.O3FiniteSetRealMoments

set_option warningAsError true

/-!
# Native consumers of the real-order finite-set maximum estimate

The first theorem converts the exact interval count to the natural logarithmic
width.  The second specializes it to a singleton and a non-even real moment.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

namespace SquareIce.ComponentBandBridge.O3FiniteSetRealMomentsClient

open SquareIce Components InfiniteVolume Environment
open SquareIce.TorusLimit
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open ActualNormalizedArbitraryBandMoments
open ActualNormalizedSourceEnergy ActualNormalizedHigherBandMoments
open CompatibleO1
open SquareIce.ComponentBandBridge.O3FiniteSetRealMoments
open SquareIce.ComponentBandBridge.O3FiniteSetMaximum

noncomputable section

/-- Exact real-moment bound with `BandMoments.bandJ` replaced by its proved
natural-logarithmic upper envelope. -/
theorem exists_intervalFiniteSetMaxAbs_real_natural_log_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (p : ℝ), 2 ≤ p →
      ∀ (R L : ℝ), 1 ≤ R → R ≤ L → ∀ (V : Finset Lattice) (hV : V.Nonempty),
      lpNorm (finiteSetMaxAbs V hV
        (fun x => normalizedBandBetween R L
          (intervalCylinder D (actualOddFiniteField D E hradius) R L x) x))
        (ENNReal.ofReal p) D.π ≤
        (1 + A) * Real.sqrt (B * ((3 + (Real.log 2)⁻¹) *
          (1 + Real.log (L / R)))) *
          (p + 2 + Real.logb 2 (2 + (V.card : ℝ))) := by
  obtain ⟨A, B, hA, hB, hbound⟩ := exists_intervalFiniteSetMaxAbs_real_bound
    D E hradius hcross S
  refine ⟨A, B, hA, hB, ?_⟩
  intro p hp R L hR hRL V hV
  have hmain := hbound p hp R L hR V hV
  apply hmain.trans
  have hBpos : 0 < B := by linarith
  have hsqrt : Real.sqrt (B * (BandMoments.bandJ R L : ℝ)) ≤
      Real.sqrt (B * ((3 + (Real.log 2)⁻¹) * (1 + Real.log (L / R)))) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (bandJ_le_natural_log_width hR hRL) hBpos.le
  have hell : 0 ≤ Real.logb 2 (2 + (V.card : ℝ)) := by
    apply Real.logb_nonneg (by norm_num)
    have hc : 0 ≤ (V.card : ℝ) := Nat.cast_nonneg _
    linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsqrt (by positivity)) (by positivity)

/-- A singleton native consumer at the real non-even exponent `5/2`. -/
theorem exists_intervalFiniteSetMaxAbs_real_singleton_two_eight
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧
      lpNorm (finiteSetMaxAbs ({0} : Finset Lattice) (Finset.singleton_nonempty 0)
        (fun x => normalizedBandBetween 2 8
          (intervalCylinder D (actualOddFiniteField D E hradius) 2 8 x) x))
        (ENNReal.ofReal (5 / 2 : ℝ)) D.π ≤
        (1 + A) * Real.sqrt (B * ((3 + (Real.log 2)⁻¹) *
          (1 + Real.log 4))) * (9 / 2 + Real.logb 2 3) := by
  obtain ⟨A, B, hA, hB, hbound⟩ :=
    exists_intervalFiniteSetMaxAbs_real_natural_log_bound D E hradius hcross S
  refine ⟨A, B, hA, hB, ?_⟩
  convert hbound (5 / 2 : ℝ) (by norm_num) 2 8 (by norm_num) (by norm_num)
    ({0} : Finset Lattice) (Finset.singleton_nonempty 0) using 1
  all_goals norm_num

end
end SquareIce.ComponentBandBridge.O3FiniteSetRealMomentsClient
