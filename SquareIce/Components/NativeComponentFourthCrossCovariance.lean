import SquareIce.Components.NativeComponentFourthCovariance

/-!
# Two-point fourth covariance on physical components

The signed band at each face is grouped by physical component before taking
its fourth moment.  For arbitrary radii `t,u` and faces `x,y`, the exact
conditional formula contains the product of the diagonal second moments,
twice the square of the mixed second moment, and a diagonal correction.
The correction retains coherence of all marks in one physical component.

The cited `E3PhysicalComponentSignInput` transports this finite-fibre formula
to the original law on every selected-field measurable event.  The final
theorem specializes to two literal native dyadic bands and proves the needed
integrability from their deterministic bounds.  It assumes neither global or
restricted component-flip invariance.  No construction of E3, DLR, a common
balanced realization, or changing-cell statistics is claimed.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal ProbabilityTheory

namespace SquareIce.ComponentSigns

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact fourth product of two signed bands on one finite Rademacher space.-/
theorem expect_band_sq_mul_band_sq (s : Finset ι) (a b : ι → ℝ) :
    (𝔼 ε : ι → Bool, (band s a ε) ^ 2 * (band s b ε) ^ 2) =
      energy s a * energy s b +
        2 * (∑ i ∈ s, a i * b i) ^ 2 -
        2 * ∑ i ∈ s, (a i * b i) ^ 2 := by
  classical
  have hexpand (ε : ι → Bool) : (band s a ε) ^ 2 * (band s b ε) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s,
        (a i * b j * a k * b l) *
          (spin (ε i) * spin (ε j) * spin (ε k) * spin (ε l)) := by
    unfold band
    rw [show (∑ i ∈ s, a i * spin (ε i)) ^ 2 *
        (∑ i ∈ s, b i * spin (ε i)) ^ 2 =
      ((∑ i ∈ s, a i * spin (ε i)) * (∑ j ∈ s, a j * spin (ε j))) *
        ((∑ k ∈ s, b k * spin (ε k)) * (∑ l ∈ s, b l * spin (ε l))) by ring]
    simp_rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    apply Finset.sum_congr rfl
    intro j _hj
    apply Finset.sum_congr rfl
    intro k _hk
    apply Finset.sum_congr rfl
    intro l _hl
    ring
  simp_rw [hexpand, Finset.expect_sum_comm, ← Finset.mul_expect,
    expect_spin_quad_delta]
  have henergy : (∑ i ∈ s, ∑ j ∈ s, a i * b j * a i * b j) =
      (∑ i ∈ s, a i * a i) * (∑ j ∈ s, b j * b j) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  have hcross₁ : (∑ i ∈ s, ∑ j ∈ s, a i * b i * a j * b j) =
      (∑ i ∈ s, a i * b i) * (∑ j ∈ s, a j * b j) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  have hcross₂ : (∑ i ∈ s, ∑ j ∈ s, a i * b j * a j * b i) =
      (∑ i ∈ s, a i * b i) * (∑ j ∈ s, a j * b j) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [energy, pow_two]
  rw [hcross₁, hcross₂, henergy]
  ring_nf
  have hdiagonal : (∑ i ∈ s, (a i) ^ 2 * (b i) ^ 2) * 2 =
      ∑ i ∈ s, (a i) ^ 2 * (b i) ^ 2 * 2 := by
    rw [Finset.sum_mul]
  rw [hdiagonal]

end SquareIce.ComponentSigns

namespace SquareIce.ComponentBandBridge.CompatibleO1.NativeFourthCrossCovariance

open MeasureTheory ProbabilityTheory
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments

noncomputable section

/-- The mixed physical-component second moment at two radii and two faces. -/
noncomputable def componentMixedMoment (t u : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x y : Lattice) : ℝ :=
  ∑ c : physicalComponents s hgood,
    componentAmplitude t s hgood c x * componentAmplitude u s hgood c y

/-- Exact two-point conditional fourth product on one marked finite-component
cylinder.  No marked-sign independence or product factorization is used. -/
theorem expect_conditionalNormalizedBand_sq_mul_sq (t u : ℝ)
    (s : Finset OddFaceIndex) {ω : Environment} (hgood : GoodSeeds s ω)
    (x y : Lattice) :
    (𝔼 ε : physicalComponents s hgood → Bool,
      (conditionalNormalizedBand t s hgood x ε) ^ 2 *
        (conditionalNormalizedBand u s hgood y ε) ^ 2) =
      componentMoment t s hgood x x * componentMoment u s hgood y y +
        2 * (componentMixedMoment t u s hgood x y) ^ 2 -
        2 * ∑ c : physicalComponents s hgood,
          (componentAmplitude t s hgood c x *
            componentAmplitude u s hgood c y) ^ 2 := by
  classical
  simp_rw [conditionalNormalizedBand_eq_componentAmplitude]
  simpa only [ComponentSigns.band, ComponentSigns.energy, componentMoment,
    componentMixedMoment, pow_two] using
    (ComponentSigns.expect_band_sq_mul_band_sq
      (Finset.univ : Finset (physicalComponents s hgood))
      (fun c => componentAmplitude t s hgood c x)
      (fun c => componentAmplitude u s hgood c y))

/-- Sign-free two-point fourth covariance, extended by zero off the marked
finite-component event. -/
noncomputable def nativeFourthCrossCovariance (t u : ℝ)
    (s : Finset OddFaceIndex) (x y : Lattice) (ω : Environment) : ℝ := by
  classical
  exact if h : GoodSeeds s ω then
    componentMoment t s h x x * componentMoment u s h y y +
      2 * (componentMixedMoment t u s h x y) ^ 2 -
      2 * ∑ c : physicalComponents s h,
        (componentAmplitude t s h c x * componentAmplitude u s h c y) ^ 2
    else 0

/-- The actual conditional fourth product, with the same honest zero extension
off the marked finite-component event. -/
noncomputable def actualConditionalBandFourthProduct (t u : ℝ)
    (s : Finset OddFaceIndex) (x y : Lattice) (ω : Environment) : ℝ := by
  classical
  exact if h : GoodSeeds s ω then
    (conditionalNormalizedBand t s h x (actualComponentSigns h)) ^ 2 *
      (conditionalNormalizedBand u s h y (actualComponentSigns h)) ^ 2
    else 0

/-- The cited physical-component E3 transports the two-point fourth product on
any selected-field measurable event. -/
theorem integral_conditionalBandFourthProduct
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (t u : ℝ) (s : Finset OddFaceIndex) (x y : Lattice)
    {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A)
    (hactual : Integrable (actualConditionalBandFourthProduct t u s x y)
      (D.π.restrict A)) :
    (∫ ω in A, actualConditionalBandFourthProduct t u s x y ω ∂D.π) =
      ∫ ω in A, nativeFourthCrossCovariance t u s x y ω ∂D.π := by
  classical
  let Bt := (s.card : ℝ) * (2 * |t|)
  let Bu := (s.card : ℝ) * (2 * |u|)
  let F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ := fun {ω} h ε =>
    (conditionalNormalizedBand t s h x ε) ^ 2 *
      (conditionalNormalizedBand u s h y ε) ^ 2
  have hbound : ∀ {ω : Environment} (h : GoodSeeds s ω) ε,
      |F h ε| ≤ Bt ^ 2 * Bu ^ 2 := by
    intro ω h ε
    dsimp only [F, Bt, Bu]
    rw [abs_mul, abs_pow, abs_pow]
    exact mul_le_mul
      (pow_le_pow_left₀ (abs_nonneg _)
        (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le
          t s h x ε) 2)
      (pow_le_pow_left₀ (abs_nonneg _)
        (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le
          u s h y ε) 2)
      (sq_nonneg _) (sq_nonneg _)
  have hint : Integrable (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) (D.π.restrict A) := by
    change Integrable (fun ω =>
      actualConditionalBandFourthProduct t u s x y ω) (D.π.restrict A) at hactual
    simpa only [F, actualConditionalBandFourthProduct] using hactual
  have hfair := S.fair_sign_observable s F (Bt ^ 2 * Bu ^ 2) hbound A hA hint
  simp only [F] at hfair
  change (∫ ω in A, if h : GoodSeeds s ω then
    (conditionalNormalizedBand t s h x (actualComponentSigns h)) ^ 2 *
      (conditionalNormalizedBand u s h y (actualComponentSigns h)) ^ 2
    else 0 ∂D.π) = _
  refine hfair.trans ?_
  apply integral_congr_ae
  filter_upwards [] with ω
  by_cases hgood : GoodSeeds s ω
  · rw [dif_pos hgood, nativeFourthCrossCovariance, dif_pos hgood]
    exact expect_conditionalNormalizedBand_sq_mul_sq t u s hgood x y
  · rw [dif_neg hgood, nativeFourthCrossCovariance, dif_neg hgood]

/-- Original-law fourth product of two literal native dyadic bands at arbitrary
faces.  The common marked cylinder contains both candidate boxes. -/
theorem integral_originalFourthCrossMoment
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (x y : Lattice) :
    (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite m) x ω) ^ 2 *
      (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) y ω) ^ 2 ∂D.π) =
      ∫ ω, nativeFourthCrossCovariance (dyadicScale m) (dyadicScale n)
        (commonDyadicCylinder D hfinite m n x y) x y ω ∂D.π := by
  classical
  let Bm := AEActualBandData.dyadicBand D hfinite m
  let Bn := AEActualBandData.dyadicBand D hfinite n
  let s := commonDyadicCylinder D hfinite m n x y
  have hleft (ω : Environment) (hgood : GoodSeeds s ω) :
      actualConditionalBandFourthProduct (dyadicScale m) (dyadicScale n) s x y ω =
      (AEActualBandData.normalizedValue Bm x ω) ^ 2 *
        (AEActualBandData.normalizedValue Bn y ω) ^ 2 := by
    rw [actualConditionalBandFourthProduct, dif_pos hgood]
    dsimp only [Bm, Bn, s]
    rw [conditionalNormalizedBand_actual_eq_normalizedValue_left
      D hfinite m n x y hgood,
      conditionalNormalizedBand_actual_eq_normalizedValue_right
      D hfinite m n x y hgood]
  have hleft_ae : actualConditionalBandFourthProduct
      (dyadicScale m) (dyadicScale n) s x y =ᵐ[D.π]
      fun ω => (AEActualBandData.normalizedValue Bm x ω) ^ 2 *
        (AEActualBandData.normalizedValue Bn y ω) ^ 2 := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hgood
    exact hleft ω hgood
  have hprod : Integrable (fun ω =>
      (AEActualBandData.normalizedValue Bm x ω) ^ 2 *
        (AEActualBandData.normalizedValue Bn y ω) ^ 2) D.π := by
    apply Integrable.of_bound
      (((AEActualBandData.measurable_normalizedValue Bm x).pow_const 2).mul
        ((AEActualBandData.measurable_normalizedValue Bn y).pow_const
          2)).aestronglyMeasurable
      (Bm.sameScaleValueBound ^ 2 * Bn.sameScaleValueBound ^ 2)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs]
    change |(AEActualBandData.normalizedValue Bm x ω) ^ 2 *
      (AEActualBandData.normalizedValue Bn y ω) ^ 2| ≤ _
    rw [abs_mul, abs_pow, abs_pow]
    exact mul_le_mul
      (pow_le_pow_left₀ (abs_nonneg _)
        (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound Bm x ω) 2)
      (pow_le_pow_left₀ (abs_nonneg _)
        (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound Bn y ω) 2)
      (sq_nonneg _) (sq_nonneg _)
  have hactual : Integrable (actualConditionalBandFourthProduct
      (dyadicScale m) (dyadicScale n) s x y) D.π :=
    hprod.congr hleft_ae.symm
  have htransport := integral_conditionalBandFourthProduct S
    (dyadicScale m) (dyadicScale n) s x y MeasurableSet.univ
    (by simpa only [Measure.restrict_univ] using hactual)
  calc
    _ = ∫ ω, actualConditionalBandFourthProduct
        (dyadicScale m) (dyadicScale n) s x y ω ∂D.π := by
      exact integral_congr_ae hleft_ae.symm
    _ = _ := by simpa only [Measure.restrict_univ, s] using htransport

end
end SquareIce.ComponentBandBridge.CompatibleO1.NativeFourthCrossCovariance
