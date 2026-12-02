import SquareIce.Probability.ActualRegularizedBandResidualSummation
import SquareIce.InfiniteVolume.NativeCumulativePhaseFourier
import SquareIce.InfiniteVolume.NativeCelmass2N4Bridge

/-!
# Native phase-mean dyadic bands and their current majorant

The scalar Fourier mean of the two honest checkerboard representatives is a
fully covariant bounded face field. Its three stationary increments are
identified with averages of literal fixed-phase shell increments. Stationarity
and the native crossing-arm estimate then give a geometric `L⁴` majorant.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.O2DyadicSummation

noncomputable section

local instance nativePhaseMeanFactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The scalar phase mean of the literal one-copy native dyadic band. -/
noncomputable def phaseMeanDyadicField (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) :
    BoundedCovariantFaceField :=
  phaseMeanField (dyadicNormalizedPhaseField D hfinite n)

/-- That bounded covariant field as the actual stationary stream face used by
`bandFaceL4`. -/
noncomputable def phaseMeanDyadicBand (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) (n : ℕ) :
    StreamBoundedFace D :=
  boundedCutoffFace (phaseMeanDyadicField D hfinite n)

/-- A fixed-phase shell increment, transported back from its literal anchor to
the original stationary law. -/
noncomputable def fixedPhaseIncrementComplex (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (σ : Phase) (z : Lattice) : Lp ℂ 4 D.π :=
  streamTranslateLp D 4 (phaseAnchor σ)
    (complexifyLp4
      (dyadicIncrementLp4 D hfinite n (z - phaseAnchor σ) -
        dyadicIncrementLp4 D hfinite n (0 - phaseAnchor σ)))

/-- The transported definition is exactly the literal fixed-phase increment;
both endpoint anchors are retained. -/
theorem coeFn_fixedPhaseIncrementComplex (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (σ : Phase) (z : Lattice) :
    fixedPhaseIncrementComplex D hfinite n σ z =ᵐ[D.π]
      fun ω => (normalizedPhaseIncrement
        (AEActualBandData.dyadicBand D hfinite n) σ z ω : ℂ) := by
  let a := phaseAnchor σ
  let u := z - a
  let v := (0 : Lattice) - a
  let du := dyadicIncrementLp4 D hfinite n u
  let dv := dyadicIncrementLp4 D hfinite n v
  filter_upwards [coeFn_streamTranslateLp D 4 a (complexifyLp4 (du - dv)),
    D.ae_translate a (coeFn_complexifyLp4 (du - dv)),
    D.ae_translate a (Lp.coeFn_sub du dv),
    D.ae_translate a (coeFn_dyadicIncrementLp4 D hfinite n u),
    D.ae_translate a (coeFn_dyadicIncrementLp4 D hfinite n v)]
    with ω htrans hcomplex hsub hu hv
  change ((streamTranslateLp D 4 a (complexifyLp4 (du - dv))) ω : ℂ) = _
  rw [htrans, hcomplex]
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hu, hv]
  simp only [normalizedPhaseIncrement, normalizedPhaseValue, dyadicIncrement,
    normalizedIncrement, u, v, a]
  push_cast
  ring

/-- The stationary increment of the phase-mean band is exactly the average of
the two fixed-phase increments. -/
theorem phaseMeanDyadicBand_increment_toLp (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (z : Lattice) :
    ((phaseMeanDyadicBand D hfinite n).increment z).toLp 4 =
      (2 : ℂ)⁻¹ • (fixedPhaseIncrementComplex D hfinite n 0 z +
        fixedPhaseIncrementComplex D hfinite n 1 z) := by
  apply Lp.ext
  filter_upwards [((phaseMeanDyadicBand D hfinite n).increment z).coeFn_toLp 4,
    Lp.coeFn_smul (2 : ℂ)⁻¹
      (fixedPhaseIncrementComplex D hfinite n 0 z +
        fixedPhaseIncrementComplex D hfinite n 1 z),
    Lp.coeFn_add (fixedPhaseIncrementComplex D hfinite n 0 z)
      (fixedPhaseIncrementComplex D hfinite n 1 z),
    coeFn_fixedPhaseIncrementComplex D hfinite n 0 z,
    coeFn_fixedPhaseIncrementComplex D hfinite n 1 z]
    with ω hinc hsmul hadd h0 h1
  rw [hsmul]
  simp only [Pi.smul_apply, hadd, Pi.add_apply]
  rw [h0, h1, hinc, StreamBoundedFace.complex_increment]
  unfold phaseMeanDyadicBand
  rw [boundedCutoffFace_complex_translate, boundedCutoffFace_complex]
  simp only [phaseMeanDyadicField, phaseMeanField_apply,
    normalizedPhaseIncrement, dyadicNormalizedPhaseField,
    toBoundedCovariantPhaseFaceField]
  push_cast
  ring

/-- Stationarity turns the native origin-increment estimate into a bound at
both anchored endpoints of every fixed-phase increment. -/
theorem norm_fixedPhaseIncrementComplex_le_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 8 < E.beta)
    (n : ℕ) (σ : Phase) (z : Lattice) :
    ‖fixedPhaseIncrementComplex D (actualOddFiniteField D E hradius) n σ z‖ ≤
      2 * dyadicIncrementFourthFactor E.beta *
        (dyadicIncrementFourthRate E.beta) ^ n := by
  unfold fixedPhaseIncrementComplex
  rw [norm_streamTranslateLp, norm_complexifyLp4]
  calc
    _ ≤ ‖dyadicIncrementLp4 D (actualOddFiniteField D E hradius) n
          (z - phaseAnchor σ)‖ +
        ‖dyadicIncrementLp4 D (actualOddFiniteField D E hradius) n
          (0 - phaseAnchor σ)‖ := norm_sub_le _ _
    _ ≤ (dyadicIncrementFourthFactor E.beta *
          (dyadicIncrementFourthRate E.beta) ^ n) +
        (dyadicIncrementFourthFactor E.beta *
          (dyadicIncrementFourthRate E.beta) ^ n) :=
      add_le_add
        (norm_dyadicIncrementLp4_le_of_crossingArmTails D E hradius hβ _ n)
        (norm_dyadicIncrementLp4_le_of_crossingArmTails D E hradius hβ _ n)
    _ = 2 * dyadicIncrementFourthFactor E.beta *
        (dyadicIncrementFourthRate E.beta) ^ n := by ring

/-- One literal three-stream increment has the native geometric `L⁴` bound. -/
theorem norm_phaseMeanDyadicBand_increment_le_of_crossingArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 8 < E.beta)
    (n : ℕ) (z : Lattice) :
    ‖((phaseMeanDyadicBand D (actualOddFiniteField D E hradius) n).increment z).toLp 4‖ ≤
      2 * dyadicIncrementFourthFactor E.beta *
        (dyadicIncrementFourthRate E.beta) ^ n := by
  rw [phaseMeanDyadicBand_increment_toLp, norm_smul]
  have htwo : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by norm_num
  rw [htwo]
  calc
    _ ≤ (1 / 2 : ℝ) *
        (‖fixedPhaseIncrementComplex D (actualOddFiniteField D E hradius) n 0 z‖ +
          ‖fixedPhaseIncrementComplex D (actualOddFiniteField D E hradius) n 1 z‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) *
        ((2 * dyadicIncrementFourthFactor E.beta *
            (dyadicIncrementFourthRate E.beta) ^ n) +
          (2 * dyadicIncrementFourthFactor E.beta *
            (dyadicIncrementFourthRate E.beta) ^ n)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add
        (norm_fixedPhaseIncrementComplex_le_of_crossingArmTails D E hradius hβ n 0 z)
        (norm_fixedPhaseIncrementComplex_le_of_crossingArmTails D E hradius hβ n 1 z)
    _ = 2 * dyadicIncrementFourthFactor E.beta *
        (dyadicIncrementFourthRate E.beta) ^ n := by ring

/-- The exact three-increment `bandFaceL4` amplitude of the native phase-mean
band is geometrically small. The constant is the full crossing-arm constant;
no same-scale deterministic envelope is substituted for it. -/
theorem phaseMeanDyadicBand_bandFaceL4_le_geometric
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 8 < E.beta) (n : ℕ) :
    bandFaceL4 D (phaseMeanDyadicBand D (actualOddFiniteField D E hradius) n) ≤
      6 * dyadicIncrementFourthFactor E.beta *
        (dyadicIncrementFourthRate E.beta) ^ n := by
  have hy := norm_phaseMeanDyadicBand_increment_le_of_crossingArmTails
    D E hradius hβ n (-step 1)
  have hx := norm_phaseMeanDyadicBand_increment_le_of_crossingArmTails
    D E hradius hβ n (-step 0)
  have hd := norm_phaseMeanDyadicBand_increment_le_of_crossingArmTails
    D E hradius hβ n (-(step 0 + step 1))
  unfold bandFaceL4
  linarith

/-- Once the crossing-arm exponent exceeds twenty-six, the native fourth-root
geometric rate is at most one half. -/
lemma dyadicIncrementFourthRate_le_half {β : ℝ} (hβ : 26 < β) :
    dyadicIncrementFourthRate β ≤ (1 / 2 : ℝ) := by
  rw [dyadicIncrementFourthRate_eq_two_rpow]
  have hexponent : (18 - β) / 8 ≤ (-1 : ℝ) := by linarith
  have h := Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 2) hexponent
  simpa only [Real.rpow_neg_one, Real.rpow_one, one_div] using h

/-- The native geometric summand is dominated by every polynomial-geometric
`dyadicRate`, without changing its index or exponent. -/
lemma dyadicIncrementFourthRate_pow_le_dyadicRate {β : ℝ} (hβ : 26 < β)
    (a n : ℕ) :
    (dyadicIncrementFourthRate β) ^ n ≤ dyadicRate a n := by
  have hpow := pow_le_pow_left₀ (dyadicIncrementFourthRate_nonneg β)
    (dyadicIncrementFourthRate_le_half hβ) n
  have hpoly : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ a :=
    one_le_pow₀ (by have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
  calc
    (dyadicIncrementFourthRate β) ^ n ≤ (1 / 2 : ℝ) ^ n := hpow
    _ = 1 * (1 / 2 : ℝ) ^ n := by rw [one_mul]
    _ ≤ ((n : ℝ) + 1) ^ a * (1 / 2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = dyadicRate a n := rfl

/-- **Native band-current majorant.** The literal `bandFaceL4` of the scalar
phase mean of the native dyadic component band satisfies the exact premise of
`actualBandResidualCurrent_regularized_summableSlice`, with one explicit
constant for every tail `N+k`. -/
theorem phaseMeanDyadicBand_bandFaceL4_le_dyadicRate
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 26 < E.beta)
    (a n : ℕ) :
    bandFaceL4 D (phaseMeanDyadicBand D (actualOddFiniteField D E hradius) n) ≤
      (6 * dyadicIncrementFourthFactor E.beta) * dyadicRate a n := by
  calc
    _ ≤ 6 * dyadicIncrementFourthFactor E.beta *
        (dyadicIncrementFourthRate E.beta) ^ n :=
      phaseMeanDyadicBand_bandFaceL4_le_geometric D E hradius (by linarith) n
    _ = (6 * dyadicIncrementFourthFactor E.beta) *
        (dyadicIncrementFourthRate E.beta) ^ n := by ring
    _ ≤ (6 * dyadicIncrementFourthFactor E.beta) * dyadicRate a n :=
      mul_le_mul_of_nonneg_left
        (dyadicIncrementFourthRate_pow_le_dyadicRate hβ a n)
        (mul_nonneg (by norm_num) (dyadicIncrementFourthFactor_nonneg E.beta))

/-- The shifted form used by the regularized current summation theorem. -/
theorem phaseMeanDyadicBand_current_majorant
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 26 < E.beta)
    (a N : ℕ) :
    ∀ k : ℕ,
      bandFaceL4 D (phaseMeanDyadicBand D
        (actualOddFiniteField D E hradius) (N + k)) ≤
        (6 * dyadicIncrementFourthFactor E.beta) * dyadicRate a (N + k) :=
  fun k => phaseMeanDyadicBand_bandFaceL4_le_dyadicRate D E hradius hβ a (N + k)

end

end SquareIce.InfiniteVolume.StationaryModel.NativePhaseMeanBandCurrent
