import SquareIce.Components.Moments.ComponentRadiusTopMoments

/-!
# Weighted finite-family moments of the top-valued component radius

The stationary single-seed tail bounds the radius moment at every odd seed.
This module integrates an arbitrary nonnegative weighted sum over a finite set
of odd seeds, and normalizes it when the total weight is positive.  The radius
is kept in `ℝ≥0∞` throughout: no real value is assigned to an infinite
component.  No independence or disjointness of the seed components is needed,
and no infinite-family or uniform total-moment assertion is made.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open SquareIce Environment

namespace SquareIce.ComponentBandBridge

open Components InfiniteVolume

noncomputable section

/-- The nonnegative weighted finite-family moment, using the literal
`ENNReal.rpow` of `componentRadiusTop`. -/
noncomputable def componentRadiusWeightedFamilyMoment
    (s : Finset OddFaceIndex) (w : OddFaceIndex → ℝ) (q : ℝ)
    (ω : Environment) : ℝ≥0∞ :=
  ∑ i ∈ s, ENNReal.ofReal (w i) *
    (componentRadiusTop (normalizedHeight ω) i.1) ^ q

/-- The same weighted family moment divided by its positive total real weight.
The inverse is taken in `ℝ≥0∞`; clients must supply positivity of the total
weight when using the normalized bound. -/
noncomputable def componentRadiusWeightedFamilyMean
    (s : Finset OddFaceIndex) (w : OddFaceIndex → ℝ) (q : ℝ)
    (ω : Environment) : ℝ≥0∞ :=
  (ENNReal.ofReal (∑ i ∈ s, w i))⁻¹ *
    componentRadiusWeightedFamilyMoment s w q ω

private lemma measurable_componentRadiusTop_rpow
    (i : OddFaceIndex) (q : ℝ) :
    Measurable (fun ω : Environment =>
      (componentRadiusTop (normalizedHeight ω) i.1) ^ q) :=
  ENNReal.continuous_rpow_const.measurable.comp
    (measurable_componentRadiusTop i.1 i.2)

private lemma measurable_componentRadiusWeightedFamilyMoment
    (s : Finset OddFaceIndex) (w : OddFaceIndex → ℝ) (q : ℝ) :
    Measurable (componentRadiusWeightedFamilyMoment s w q) := by
  unfold componentRadiusWeightedFamilyMoment
  exact Finset.measurable_sum s fun i _hi =>
    measurable_const.ennreal_ofReal.mul (measurable_componentRadiusTop_rpow i q)

private lemma componentRadiusRealMomentBound_nonneg
    (C β q : ℝ) (hC : 0 ≤ C) :
    0 ≤ componentRadiusRealMomentBound C β q := by
  apply add_nonneg (by norm_num)
  apply tsum_nonneg
  intro n
  exact mul_nonneg
    (mul_nonneg (add_nonneg hC (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (by norm_num) _))
    (Real.rpow_nonneg (by norm_num) _)

/-- A single stationary odd-seed radius tail bounds every nonnegative weighted
finite-family `q`-moment by the total weight times the common per-seed bound.
The sum has no disjointness or collision hypothesis. -/
theorem lintegral_componentRadiusWeightedFamilyMoment_le_of_single_dkklmRadiusTail
    (D : StationaryModel) (seed : Lattice) (hseed : OddFace seed)
    (C β q : ℝ) (hC : 0 ≤ C) (hq0 : 0 < q) (hq : q < β)
    (htail : ∀ L : ℝ, 64 ≤ L → D.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β)))
    (s : Finset OddFaceIndex) (w : OddFaceIndex → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∫⁻ ω, componentRadiusWeightedFamilyMoment s w q ω ∂D.π) ≤
      ENNReal.ofReal ((∑ i ∈ s, w i) * componentRadiusRealMomentBound C β q) := by
  have hB : 0 ≤ componentRadiusRealMomentBound C β q :=
    componentRadiusRealMomentBound_nonneg C β q hC
  calc
    (∫⁻ ω, componentRadiusWeightedFamilyMoment s w q ω ∂D.π) =
        ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (w i) *
          (componentRadiusTop (normalizedHeight ω) i.1) ^ q ∂D.π := by
      exact lintegral_finsetSum s fun i _hi =>
        measurable_const.ennreal_ofReal.mul (measurable_componentRadiusTop_rpow i q)
    _ = ∑ i ∈ s, ENNReal.ofReal (w i) *
          ∫⁻ ω, (componentRadiusTop (normalizedHeight ω) i.1) ^ q ∂D.π := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact lintegral_const_mul _ (measurable_componentRadiusTop_rpow i q)
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (w i) *
          ENNReal.ofReal (componentRadiusRealMomentBound C β q) := by
      apply Finset.sum_le_sum
      intro i _hi
      exact mul_le_mul_right
        (lintegral_componentRadiusTop_rpow_le_of_single_dkklmRadiusTail
          D seed hseed C β q hC hq0 hq htail i) _
    _ = ∑ i ∈ s, ENNReal.ofReal
          (w i * componentRadiusRealMomentBound C β q) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (ENNReal.ofReal_mul (hw i hi)).symm
    _ = ENNReal.ofReal (∑ i ∈ s,
          w i * componentRadiusRealMomentBound C β q) := by
      symm
      apply ENNReal.ofReal_sum_of_nonneg
      intro i hi
      exact mul_nonneg (hw i hi) hB
    _ = ENNReal.ofReal ((∑ i ∈ s, w i) *
          componentRadiusRealMomentBound C β q) := by
      rw [Finset.sum_mul]

/-- With positive total weight, normalization removes the finite-family size
factor: the weighted mean has the same explicit bound as one seed.  This is a
finite-family average, not a uniform moment for an infinite total radius. -/
theorem lintegral_componentRadiusWeightedFamilyMean_le_of_single_dkklmRadiusTail
    (D : StationaryModel) (seed : Lattice) (hseed : OddFace seed)
    (C β q : ℝ) (hC : 0 ≤ C) (hq0 : 0 < q) (hq : q < β)
    (htail : ∀ L : ℝ, 64 ≤ L → D.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β)))
    (s : Finset OddFaceIndex) (w : OddFaceIndex → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hweight : 0 < ∑ i ∈ s, w i) :
    (∫⁻ ω, componentRadiusWeightedFamilyMean s w q ω ∂D.π) ≤
      ENNReal.ofReal (componentRadiusRealMomentBound C β q) := by
  have hraw :=
    lintegral_componentRadiusWeightedFamilyMoment_le_of_single_dkklmRadiusTail
      D seed hseed C β q hC hq0 hq htail s w hw
  have hweight0 : ENNReal.ofReal (∑ i ∈ s, w i) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hweight
  calc
    (∫⁻ ω, componentRadiusWeightedFamilyMean s w q ω ∂D.π) =
        (ENNReal.ofReal (∑ i ∈ s, w i))⁻¹ *
          ∫⁻ ω, componentRadiusWeightedFamilyMoment s w q ω ∂D.π := by
      unfold componentRadiusWeightedFamilyMean
      exact lintegral_const_mul _
        (measurable_componentRadiusWeightedFamilyMoment s w q)
    _ ≤ (ENNReal.ofReal (∑ i ∈ s, w i))⁻¹ *
          ENNReal.ofReal ((∑ i ∈ s, w i) *
            componentRadiusRealMomentBound C β q) :=
      mul_le_mul_right hraw _
    _ = ENNReal.ofReal (componentRadiusRealMomentBound C β q) := by
      rw [ENNReal.ofReal_mul hweight.le, ← mul_assoc,
        ENNReal.inv_mul_cancel hweight0 ENNReal.ofReal_ne_top, one_mul]

end
end SquareIce.ComponentBandBridge
