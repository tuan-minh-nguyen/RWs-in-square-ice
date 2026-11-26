import SquareIce.Components.CompatibleSquareIceGeometry
import SquareIce.Components.ComponentConditionalOrthogonality
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Original-law cross-band moments from physical-component E3

The saturated odd-face marks do not form independent coordinates: all marks
of one physical complementary component carry the same sign.  Accordingly the
E3 input here uses the varying finite partitions into physical components and
arbitrary bounded sign observables on those partitions.  Its set-integral
statement is the pinned square-ice specialization of DKKLM Lemma 14.7 and
Theorem 17.1(ii), after the arrow-marginal identification of Lemma 18.7(iii).
It is an explicit cited hypothesis, not a proof of DKKLM.

The native transport turns the existing physical-component Rademacher
calculation into a zero original-law cross moment between distinct dyadic
bands at arbitrary faces.  Stationarity gives the analogous statement at
either checkerboard phase.  No spectral measure, `qadd`, `qhcomp`, response,
or full O1 claim is made.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.CompatibleO1

open Components ComponentTranslation InfiniteVolume
open ComponentNormalized
open ComponentConditionalOrthogonality

noncomputable section

/-- Even faces carrying the selected spins. -/
abbrev SelectedFaceIndex := {x : Lattice // EvenFace x}

/-- The actual pinned selected-spin field. -/
def selectedField (ω : Environment) : SelectedFaceIndex → ℤ :=
  fun u => evenSpin (normalizedHeight ω) u.1

/-- The sigma-field of the actual selected-spin observation. -/
@[instance_reducible] def selectedGeometrySigma : MeasurableSpace Environment :=
  MeasurableSpace.comap selectedField inferInstance

lemma measurable_selectedField : Measurable selectedField := by
  apply measurable_pi_lambda
  intro u
  exact measurable_evenSpin_normalizedHeight u.1

lemma selectedGeometrySigma_le : selectedGeometrySigma ≤
    (inferInstance : MeasurableSpace Environment) :=
  measurable_selectedField.comap_le

/-- **Cited E3 on the actual physical components.**  On every finite marked
cylinder and its simultaneous finite-component event, bounded observables of
the actual odd spins have the fair independent-product expectation on the
varying partition into physical components.  Testing against every selected
set makes this a conditional law.  The integrability premise rules out a
vacuous equality of Lean's default-valued integrals; it is proved below for
the bounded band products. -/
structure E3PhysicalComponentSignInput (D : StationaryModel) : Prop where
  fair_sign_observable :
    ∀ (s : Finset OddFaceIndex)
      (F : ∀ {ω : Environment} (h : GoodSeeds s ω),
        (physicalComponents s h → Bool) → ℝ) (K : ℝ),
      (∀ {ω : Environment} (h : GoodSeeds s ω) ε, |F h ε| ≤ K) →
      ∀ (A : Set Environment), MeasurableSet[selectedGeometrySigma] A →
      Integrable
          (fun ω => if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0)
          (D.π.restrict A) →
      (∫ ω in A, if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0
          ∂D.π) =
        ∫ ω in A, if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
          F h ε) else 0 ∂D.π

namespace E3PhysicalComponentSignInput

variable {D : StationaryModel}

/-- The loose deterministic same-scale bound for a finite conditional physical
band.  It is used only to establish that the E3 observable is bounded and
integrable, not as a moment estimate. -/
lemma abs_conditionalNormalizedBand_le (t : ℝ) (s : Finset OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds s ω) (x : Lattice)
    (ε : physicalComponents s hgood → Bool) :
    |conditionalNormalizedBand t s hgood x ε| ≤ (s.card : ℝ) * (2 * |t|) := by
  classical
  have hterm (i : s) :
      |(if RadiusActiveAt t i.1 x ω then
          unsignedNormalizedSummand i.1 x ω *
            ComponentSigns.spin (ε (componentIndex hgood i)) else 0)| ≤
        2 * |t| := by
    by_cases hi : RadiusActiveAt t i.1 x ω
    · simp only [hi, if_true]
      obtain ⟨hC, hp, _hl, hu⟩ := hi
      rw [abs_mul]
      have hs : |ComponentSigns.spin (ε (componentIndex hgood i))| = 1 := by
        cases ε (componentIndex hgood i) <;> simp [ComponentSigns.spin]
      rw [hs, mul_one]
      have hsat : |unsignedNormalizedSummand i.1 x ω| ≤
          |AEActualBandData.saturatedSummand i.1 x ω| := by
        unfold unsignedNormalizedSummand AEActualBandData.saturatedSummand
        simp only [abs_mul]
        have hmpos := componentMultiplicity_pos hC
        have hmone : (1 : ℝ) ≤ (componentMultiplicity (normalizedHeight ω) i.1 : ℝ) := by
          exact_mod_cast hmpos
        have hinv : |(componentMultiplicity (normalizedHeight ω) i.1 : ℝ)⁻¹| ≤ 1 := by
          rw [abs_inv, abs_of_nonneg (by positivity : (0 : ℝ) ≤
            (componentMultiplicity (normalizedHeight ω) i.1 : ℝ))]
          exact (inv_le_one₀ (by positivity)).mpr hmone
        calc
          |(componentMultiplicity (normalizedHeight ω) i.1 : ℝ)⁻¹| *
              |(componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)| ≤
              1 * |(componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)| :=
            mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
          _ ≤ |(oddSpin (normalizedHeight ω) i.1 : ℝ)| *
              |(componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            rcases oddSpin_eq_or (normalizedHeight ω) i.1 with h | h <;> simp [h]
      apply hsat.trans
      unfold AEActualBandData.saturatedSummand
      rw [abs_mul, componentPotentialOrZero_of_finite hC]
      have hs : |(oddSpin (normalizedHeight ω) i.1 : ℝ)| = 1 := by
        rcases oddSpin_eq_or (normalizedHeight ω) i.1 with h | h <;> simp [h]
      rw [hs, one_mul]
      exact (abs_componentPotential_le_dualRadius
        (normalizedHeight ω) i.1 hC x).trans
        (hu.trans (by linarith [le_abs_self t]))
    · simp [hi, abs_nonneg]
  calc
    |∑ i : s, if RadiusActiveAt t i.1 x ω then
        unsignedNormalizedSummand i.1 x ω *
          ComponentSigns.spin (ε (componentIndex hgood i)) else 0| ≤
        ∑ i : s, 2 * |t| := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _hi => hterm i))
    _ = (s.card : ℝ) * (2 * |t|) := by simp [nsmul_eq_mul]

/-- **Original-law cross-band moment.**  The physical E3 input, not an
independent marked-sign field, makes the native normalized bands at distinct
dyadic radii conditionally orthogonal.  Integrating on the common good event
then gives the original cross moment at arbitrary faces. -/
theorem integral_originalCrossMoment_of_ne
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (x y : Lattice) :
    (∫ ω, AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite m) x ω *
        AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n) y ω
        ∂D.π) = 0 := by
  classical
  let Bm := AEActualBandData.dyadicBand D hfinite m
  let Bn := AEActualBandData.dyadicBand D hfinite n
  let s := commonDyadicCylinder D hfinite m n x y
  let K := ((s.card : ℝ) * (2 * |dyadicScale m|)) *
    ((s.card : ℝ) * (2 * |dyadicScale n|))
  let F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ := fun {ω} h =>
    fun ε => conditionalNormalizedBand (dyadicScale m) s h x ε *
      conditionalNormalizedBand (dyadicScale n) s h y ε
  have hbound : ∀ {ω : Environment} (h : GoodSeeds s ω) ε, |F h ε| ≤ K := by
    intro ω h ε
    dsimp only [F, K]
    rw [abs_mul]
    exact mul_le_mul
      (abs_conditionalNormalizedBand_le (dyadicScale m) s h x ε)
      (abs_conditionalNormalizedBand_le (dyadicScale n) s h y ε)
      (abs_nonneg _) (by positivity)
  have hleft (ω : Environment) (hgood : GoodSeeds s ω) :
      (if h : GoodSeeds s ω then F h (actualComponentSigns h) else 0) =
        AEActualBandData.normalizedValue Bm x ω *
          AEActualBandData.normalizedValue Bn y ω := by
    rw [dif_pos hgood]
    dsimp only [F, Bm, Bn, s]
    rw [conditionalNormalizedBand_actual_eq_normalizedValue_left
      D hfinite m n x y hgood,
      conditionalNormalizedBand_actual_eq_normalizedValue_right
      D hfinite m n x y hgood]
  have hleft_ae : (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) =ᵐ[D.π]
      fun ω => AEActualBandData.normalizedValue Bm x ω *
        AEActualBandData.normalizedValue Bn y ω := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hgood
    exact hleft ω hgood
  have hprod : Integrable (fun ω => AEActualBandData.normalizedValue Bm x ω *
      AEActualBandData.normalizedValue Bn y ω) D.π := by
    apply Integrable.of_bound
      ((AEActualBandData.measurable_normalizedValue Bm x).mul
        (AEActualBandData.measurable_normalizedValue Bn y)).aestronglyMeasurable
      (Bm.sameScaleValueBound * Bn.sameScaleValueBound)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs]
    change |AEActualBandData.normalizedValue Bm x ω *
      AEActualBandData.normalizedValue Bn y ω| ≤ _
    rw [abs_mul]
    exact mul_le_mul
      (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound Bm x ω)
      (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound Bn y ω)
      (abs_nonneg _) Bm.sameScaleValueBound_nonneg
  have hint : Integrable (fun ω => if h : GoodSeeds s ω then
      F h (actualComponentSigns h) else 0) D.π := hprod.congr hleft_ae.symm
  have hfair := S.fair_sign_observable s F K hbound Set.univ
    MeasurableSet.univ (by simpa only [Measure.restrict_univ] using hint)
  rw [Measure.restrict_univ] at hfair
  have hzero : ∀ ω : Environment,
      (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F h ε) else 0) = 0 := by
    intro ω
    by_cases h : GoodSeeds s ω
    · rw [dif_pos h]
      exact expect_conditionalNormalizedBand_mul_of_ne hmn s h x y
    · rw [dif_neg h]
  simp_rw [hzero] at hfair
  simp only [integral_zero] at hfair
  rw [← hfair]
  exact integral_congr_ae hleft_ae.symm

/-- Stationarity transports the original cross moment to every checkerboard
phase and every pair of translated supports.  This remains a covariance
statement, not a spectral-measure construction. -/
theorem integral_originalPhaseCrossMoment_of_ne
    (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (σ : InfiniteVolume.PhaseAugmented.Phase)
    (x y : Lattice) :
    (∫ ω, normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite m) σ x ω *
        normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite n) σ y ω
        ∂D.π) = 0 := by
  let z := phaseAnchor σ
  let f : Environment → ℝ := fun ω =>
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite m)
        (x - z) ω *
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite n)
        (y - z) ω
  have hzero : (∫ ω, f ω ∂D.π) = 0 := by
    exact integral_originalCrossMoment_of_ne S hfinite hmn (x - z) (y - z)
  have htrans : (∫ ω, f (translate z ω) ∂D.π) = ∫ ω, f ω ∂D.π := by
    exact MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z) f
  rw [hzero] at htrans
  simpa only [normalizedPhaseValue, f, z] using htrans

end E3PhysicalComponentSignInput

end

end SquareIce.ComponentBandBridge.CompatibleO1
