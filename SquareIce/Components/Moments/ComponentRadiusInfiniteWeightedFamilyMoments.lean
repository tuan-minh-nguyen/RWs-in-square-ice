import SquareIce.Components.Moments.ComponentRadiusWeightedFamilyMoments

/-!
# Infinite summable weighted component-radius moments

Tonelli's theorem lifts the stationary single-seed radius estimate to an
arbitrary countable family with nonnegative summable real weights.  The radius
and every moment remain in `ℝ≥0∞`; infinite radii are never converted to real
numbers.  An explicit geometric family on a diagonal of distinct odd seeds has
total weight two.  No independence, disjointness, uniform total-radius moment,
cell statistic, or DKKLM tail theorem is asserted.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open SquareIce Environment

namespace SquareIce.ComponentBandBridge

open Components InfiniteVolume

noncomputable section

/-- The top-valued weighted moment of a countable odd-seed family.  No
summability condition is needed to form the `ℝ≥0∞` sum. -/
noncomputable def componentRadiusInfiniteWeightedFamilyMoment
    {ι : Type*} [Countable ι] (seeds : ι → OddFaceIndex)
    (w : ι → ℝ) (q : ℝ) (ω : Environment) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (w i) *
    (componentRadiusTop (normalizedHeight ω) (seeds i).1) ^ q

/-- The infinite weighted moment divided by the total real weight.  The bound
below assumes that this total weight is strictly positive. -/
noncomputable def componentRadiusInfiniteWeightedFamilyMean
    {ι : Type*} [Countable ι] (seeds : ι → OddFaceIndex)
    (w : ι → ℝ) (q : ℝ) (ω : Environment) : ℝ≥0∞ :=
  (ENNReal.ofReal (∑' i, w i))⁻¹ *
    componentRadiusInfiniteWeightedFamilyMoment seeds w q ω

private lemma measurable_componentRadiusTop_rpow_infinite
    (i : OddFaceIndex) (q : ℝ) :
    Measurable (fun ω : Environment =>
      (componentRadiusTop (normalizedHeight ω) i.1) ^ q) :=
  ENNReal.continuous_rpow_const.measurable.comp
    (measurable_componentRadiusTop i.1 i.2)

private lemma measurable_componentRadiusInfiniteWeightedFamilyMoment
    {ι : Type*} [Countable ι] (seeds : ι → OddFaceIndex)
    (w : ι → ℝ) (q : ℝ) :
    Measurable (componentRadiusInfiniteWeightedFamilyMoment seeds w q) := by
  unfold componentRadiusInfiniteWeightedFamilyMoment
  exact Measurable.tsum fun i =>
    measurable_const.ennreal_ofReal.mul
      (measurable_componentRadiusTop_rpow_infinite (seeds i) q)

private lemma componentRadiusRealMomentBound_nonneg_infinite
    (C β q : ℝ) (hC : 0 ≤ C) :
    0 ≤ componentRadiusRealMomentBound C β q := by
  apply add_nonneg (by norm_num)
  apply tsum_nonneg
  intro n
  exact mul_nonneg
    (mul_nonneg (add_nonneg hC (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (by norm_num) _))
    (Real.rpow_nonneg (by norm_num) _)

/-- One stationary odd-seed DKKLM tail bounds every nonnegative summable
weighted countable-family moment by total weight times the common per-seed
bound.  Tonelli permits infinite summands; no finite-radius premise is used. -/
theorem lintegral_componentRadiusInfiniteWeightedFamilyMoment_le_of_single_dkklmRadiusTail
    {ι : Type*} [Countable ι]
    (D : StationaryModel) (seed : Lattice) (hseed : OddFace seed)
    (C β q : ℝ) (hC : 0 ≤ C) (hq0 : 0 < q) (hq : q < β)
    (htail : ∀ L : ℝ, 64 ≤ L → D.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β)))
    (seeds : ι → OddFaceIndex) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwsum : Summable w) :
    (∫⁻ ω, componentRadiusInfiniteWeightedFamilyMoment seeds w q ω ∂D.π) ≤
      ENNReal.ofReal ((∑' i, w i) * componentRadiusRealMomentBound C β q) := by
  have hB : 0 ≤ componentRadiusRealMomentBound C β q :=
    componentRadiusRealMomentBound_nonneg_infinite C β q hC
  calc
    (∫⁻ ω, componentRadiusInfiniteWeightedFamilyMoment seeds w q ω ∂D.π) =
        ∑' i, ∫⁻ ω, ENNReal.ofReal (w i) *
          (componentRadiusTop (normalizedHeight ω) (seeds i).1) ^ q ∂D.π := by
      exact lintegral_tsum fun i =>
        (measurable_const.ennreal_ofReal.mul
          (measurable_componentRadiusTop_rpow_infinite (seeds i) q)).aemeasurable
    _ = ∑' i, ENNReal.ofReal (w i) *
          ∫⁻ ω, (componentRadiusTop (normalizedHeight ω) (seeds i).1) ^ q ∂D.π := by
      apply tsum_congr
      intro i
      exact lintegral_const_mul _ (measurable_componentRadiusTop_rpow_infinite (seeds i) q)
    _ ≤ ∑' i, ENNReal.ofReal (w i) *
          ENNReal.ofReal (componentRadiusRealMomentBound C β q) := by
      apply ENNReal.tsum_le_tsum
      intro i
      exact mul_le_mul_right
        (lintegral_componentRadiusTop_rpow_le_of_single_dkklmRadiusTail
          D seed hseed C β q hC hq0 hq htail (seeds i)) _
    _ = ∑' i, ENNReal.ofReal (w i * componentRadiusRealMomentBound C β q) := by
      apply tsum_congr
      intro i
      exact (ENNReal.ofReal_mul (hw i)).symm
    _ = ENNReal.ofReal (∑' i, w i * componentRadiusRealMomentBound C β q) := by
      symm
      apply ENNReal.ofReal_tsum_of_nonneg
      · intro i
        exact mul_nonneg (hw i) hB
      · exact hwsum.mul_right _
    _ = ENNReal.ofReal ((∑' i, w i) * componentRadiusRealMomentBound C β q) := by
      rw [tsum_mul_right]

/-- The integral bound makes the complete uncapped weighted moment finite
almost everywhere, without assigning a real value to an infinite radius. -/
theorem ae_componentRadiusInfiniteWeightedFamilyMoment_lt_top_of_single_dkklmRadiusTail
    {ι : Type*} [Countable ι]
    (D : StationaryModel) (seed : Lattice) (hseed : OddFace seed)
    (C β q : ℝ) (hC : 0 ≤ C) (hq0 : 0 < q) (hq : q < β)
    (htail : ∀ L : ℝ, 64 ≤ L → D.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β)))
    (seeds : ι → OddFaceIndex) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwsum : Summable w) :
    ∀ᵐ ω ∂D.π, componentRadiusInfiniteWeightedFamilyMoment seeds w q ω < ∞ := by
  apply ae_lt_top (measurable_componentRadiusInfiniteWeightedFamilyMoment seeds w q)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lintegral_componentRadiusInfiniteWeightedFamilyMoment_le_of_single_dkklmRadiusTail
      D seed hseed C β q hC hq0 hq htail seeds w hw hwsum)

/-- Positive total weight normalizes the infinite-family bound to the same
explicit bound as for one seed. -/
theorem lintegral_componentRadiusInfiniteWeightedFamilyMean_le_of_single_dkklmRadiusTail
    {ι : Type*} [Countable ι]
    (D : StationaryModel) (seed : Lattice) (hseed : OddFace seed)
    (C β q : ℝ) (hC : 0 ≤ C) (hq0 : 0 < q) (hq : q < β)
    (htail : ∀ L : ℝ, 64 ≤ L → D.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β)))
    (seeds : ι → OddFaceIndex) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwsum : Summable w) (hweight : 0 < ∑' i, w i) :
    (∫⁻ ω, componentRadiusInfiniteWeightedFamilyMean seeds w q ω ∂D.π) ≤
      ENNReal.ofReal (componentRadiusRealMomentBound C β q) := by
  have hraw :=
    lintegral_componentRadiusInfiniteWeightedFamilyMoment_le_of_single_dkklmRadiusTail
      D seed hseed C β q hC hq0 hq htail seeds w hw hwsum
  have hweight0 : ENNReal.ofReal (∑' i, w i) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hweight
  calc
    (∫⁻ ω, componentRadiusInfiniteWeightedFamilyMean seeds w q ω ∂D.π) =
        (ENNReal.ofReal (∑' i, w i))⁻¹ *
          ∫⁻ ω, componentRadiusInfiniteWeightedFamilyMoment seeds w q ω ∂D.π := by
      unfold componentRadiusInfiniteWeightedFamilyMean
      exact lintegral_const_mul _
        (measurable_componentRadiusInfiniteWeightedFamilyMoment seeds w q)
    _ ≤ (ENNReal.ofReal (∑' i, w i))⁻¹ *
          ENNReal.ofReal ((∑' i, w i) * componentRadiusRealMomentBound C β q) :=
      mul_le_mul_right hraw _
    _ = ENNReal.ofReal (componentRadiusRealMomentBound C β q) := by
      rw [ENNReal.ofReal_mul hweight.le, ← mul_assoc,
        ENNReal.inv_mul_cancel hweight0 ENNReal.ofReal_ne_top, one_mul]

/-- The northeast diagonal through an odd seed, packaged as odd-seed indices. -/
def diagonalOddFaceIndex (seed : OddFaceIndex) (n : ℕ) : OddFaceIndex :=
  ⟨(seed.1.1 + (n : ℤ), seed.1.2 + (n : ℤ)), by
    rcases seed.2 with ⟨k, hk⟩
    refine ⟨k + (n : ℤ), ?_⟩
    dsimp
    omega⟩

/-- The diagonal odd-seed family is injective, so its geometric weighting is a
genuinely infinite family rather than a finite family under another name. -/
theorem diagonalOddFaceIndex_injective (seed : OddFaceIndex) :
    Function.Injective (diagonalOddFaceIndex seed) := by
  intro n m h
  have hs := congrArg (fun i : OddFaceIndex => i.1.2) h
  change seed.1.2 + (n : ℤ) = seed.1.2 + (m : ℤ) at hs
  have hnm : (n : ℤ) = (m : ℤ) := add_left_cancel hs
  exact_mod_cast hnm

/-- The explicit nonnegative geometric weights are summable with sum two. -/
theorem geometricOddFaceWeight_summable_and_tsum :
    Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) ∧
      (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 :=
  ⟨summable_geometric_two, tsum_geometric_two⟩

/-- The infinite diagonal family with weights `2⁻ⁿ` has raw moment bound twice
the common per-seed bound. -/
theorem lintegral_componentRadiusGeometricDiagonalMoment_le_of_single_dkklmRadiusTail
    (D : StationaryModel) (seed : Lattice) (hseed : OddFace seed)
    (C β q : ℝ) (hC : 0 ≤ C) (hq0 : 0 < q) (hq : q < β)
    (htail : ∀ L : ℝ, 64 ≤ L → D.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β)))
    (first : OddFaceIndex) :
    (∫⁻ ω, componentRadiusInfiniteWeightedFamilyMoment
        (diagonalOddFaceIndex first) (fun n : ℕ => (1 / 2 : ℝ) ^ n) q ω ∂D.π) ≤
      ENNReal.ofReal (2 * componentRadiusRealMomentBound C β q) := by
  have h :=
    lintegral_componentRadiusInfiniteWeightedFamilyMoment_le_of_single_dkklmRadiusTail
      D seed hseed C β q hC hq0 hq htail (diagonalOddFaceIndex first)
        (fun n : ℕ => (1 / 2 : ℝ) ^ n) (fun n => by positivity)
        geometricOddFaceWeight_summable_and_tsum.1
  rwa [geometricOddFaceWeight_summable_and_tsum.2] at h

/-- Normalizing the same explicit infinite geometric family removes its total
weight, leaving the common per-seed bound. -/
theorem lintegral_componentRadiusGeometricDiagonalMean_le_of_single_dkklmRadiusTail
    (D : StationaryModel) (seed : Lattice) (hseed : OddFace seed)
    (C β q : ℝ) (hC : 0 ≤ C) (hq0 : 0 < q) (hq : q < β)
    (htail : ∀ L : ℝ, 64 ≤ L → D.π (componentRadiusTail seed L) ≤
      ENNReal.ofReal (C * L ^ (-β)))
    (first : OddFaceIndex) :
    (∫⁻ ω, componentRadiusInfiniteWeightedFamilyMean
        (diagonalOddFaceIndex first) (fun n : ℕ => (1 / 2 : ℝ) ^ n) q ω ∂D.π) ≤
      ENNReal.ofReal (componentRadiusRealMomentBound C β q) := by
  apply lintegral_componentRadiusInfiniteWeightedFamilyMean_le_of_single_dkklmRadiusTail
    D seed hseed C β q hC hq0 hq htail (diagonalOddFaceIndex first)
      (fun n : ℕ => (1 / 2 : ℝ) ^ n) (fun n => by positivity)
      geometricOddFaceWeight_summable_and_tsum.1
  rw [geometricOddFaceWeight_summable_and_tsum.2]
  norm_num

end
end SquareIce.ComponentBandBridge
