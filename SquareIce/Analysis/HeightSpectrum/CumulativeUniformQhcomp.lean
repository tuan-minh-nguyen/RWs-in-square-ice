import SquareIce.Analysis.HeightSpectrum.CumulativePhaseCorrectedMass
import SquareIce.Analysis.HeightSpectrum.CumulativeLargePeriodZeroAtom
import SquareIce.Analysis.HeightSpectrum.CumulativeSpectralGradient

/-!
# Uniform phase tails and retained-atom `qhcomp` errors

The actual crossing-arm second-moment estimate is uniform in the observation
point.  Transporting it to both checkerboard anchors therefore gives a
geometric bound for the augmented phase tail, uniformly in its endpoint.  We
then combine this bound with the masked-gradient sandwich and the exact
large-period zero-atom formula.  The finite-period zero atom is retained as
`4 * M / period^2`; it is not set to zero.

The conclusions concern finite Fourier energies of a supplied exact period of
the actual action.  They do not construct a nonperiodic spectral measure or
identify its transverse energy, and do not assert `qadd`, full `qhcomp`, O1 or
QIP.
-/

open scoped BigOperators ENNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Classical
open ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.Analysis.CumulativeUniformQhcomp

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open InfiniteVolume.PhaseAugmented
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNormalizedQhtail
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativePhysicalOrthogonality
open SquareIce.Analysis.CumulativePhysicalCovarianceRange
open SquareIce.Analysis.CumulativePhaseCorrectedMass
open SquareIce.Analysis.CumulativeLargePeriodZeroAtom
open SquareIce.Analysis.CumulativeSpectralGradient
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.Analysis.PeriodicPhysicalSpectral
open SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

private lemma memLp_normalizedIncrementBetween_uniform
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x y : Lattice) : MemLp (normalizedIncrementBetween B x y) 2 D.π :=
  (memLp_normalizedValue B x 2).sub (memLp_normalizedValue B y 2)

private lemma integral_normalizedIncrementBetween_sq_le_uniform
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x y : Lattice) {A : ℝ}
    (hx : (∫ ω, normalizedIncrement B x ω ^ 2 ∂D.π) ≤ A)
    (hy : (∫ ω, normalizedIncrement B y ω ^ 2 ∂D.π) ≤ A) :
    (∫ ω, normalizedIncrementBetween B x y ω ^ 2 ∂D.π) ≤ 4 * A := by
  have hix : Integrable (fun ω => normalizedIncrement B x ω ^ 2) D.π :=
    ((memLp_normalizedIncrement_four B x).mono_exponent
      (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have hiy : Integrable (fun ω => normalizedIncrement B y ω ^ 2) D.π :=
    ((memLp_normalizedIncrement_four B y).mono_exponent
      (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have hi : Integrable (fun ω => normalizedIncrementBetween B x y ω ^ 2) D.π :=
    (memLp_normalizedIncrementBetween_uniform B x y).integrable_sq
  have hbase : (∫ ω, normalizedIncrementBetween B x y ω ^ 2 ∂D.π) ≤
      2 * (∫ ω, normalizedIncrement B x ω ^ 2 ∂D.π) +
        2 * (∫ ω, normalizedIncrement B y ω ^ 2 ∂D.π) := by
    calc
      (∫ ω, normalizedIncrementBetween B x y ω ^ 2 ∂D.π) ≤
          ∫ ω, (2 * normalizedIncrement B x ω ^ 2 +
            2 * normalizedIncrement B y ω ^ 2) ∂D.π := by
        apply integral_mono hi ((hix.const_mul 2).add (hiy.const_mul 2))
        intro ω
        simp only [Pi.add_apply]
        rw [show normalizedIncrementBetween B x y ω =
          normalizedIncrement B x ω - normalizedIncrement B y ω by
          unfold normalizedIncrementBetween normalizedIncrement
          ring]
        nlinarith [sq_nonneg (normalizedIncrement B x ω + normalizedIncrement B y ω)]
      _ = 2 * (∫ ω, normalizedIncrement B x ω ^ 2 ∂D.π) +
          2 * (∫ ω, normalizedIncrement B y ω ^ 2 ∂D.π) := by
        rw [integral_add (hix.const_mul 2) (hiy.const_mul 2),
          integral_const_mul, integral_const_mul]
  calc
    (∫ ω, normalizedIncrementBetween B x y ω ^ 2 ∂D.π) ≤
        2 * (∫ ω, normalizedIncrement B x ω ^ 2 ∂D.π) +
          2 * (∫ ω, normalizedIncrement B y ω ^ 2 ∂D.π) := hbase
    _ ≤ 2 * A + 2 * A :=
      add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num))
        (mul_le_mul_of_nonneg_left hy (by norm_num))
    _ = 4 * A := by ring

private lemma dyadicRate_nonneg (β : ℝ) : 0 ≤ dyadicIncrementSecondRate β := by
  unfold dyadicIncrementSecondRate
  positivity

private lemma dyadicRate_lt_one {β : ℝ} (hβ : 10 < β) :
    dyadicIncrementSecondRate β < 1 := by
  have hr : (2 : ℝ) ^ (-β) < (1 / 1024 : ℝ) := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show -β < (-10 : ℝ) by linarith)
    norm_num at h ⊢
    exact h
  have hs : Real.sqrt ((2 : ℝ) ^ (-β)) < (1 / 32 : ℝ) := by
    rw [Real.sqrt_lt (Real.rpow_nonneg (by norm_num) _) (by norm_num)]
    convert hr using 1
    norm_num
  unfold dyadicIncrementSecondRate
  linarith

private lemma dyadicFactor_nonneg (β : ℝ) : 0 ≤ dyadicIncrementSecondFactor β := by
  unfold dyadicIncrementSecondFactor
  positivity

/-- Each augmented shell second moment is dominated by one geometric term.
The constant four is the two-endpoint estimate at each of the two phases. -/
theorem phaseShellEnergy_le_four_mul_geometric_of_crossingArmTails
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 4 < E.beta)
    (j : ℕ) (x : Lattice) :
    phaseShellEnergy D (actualOddFiniteField D E hradius) j x ≤
      4 * (dyadicIncrementSecondFactor E.beta * dyadicIncrementSecondRate E.beta ^ j) := by
  let hfinite := actualOddFiniteField D E hradius
  let A := dyadicIncrementSecondFactor E.beta * dyadicIncrementSecondRate E.beta ^ j
  have hbound (z : Lattice) : (∫ ω, dyadicIncrement D hfinite j z ω ^ 2 ∂D.π) ≤ A :=
    integral_dyadicIncrement_sq_le_of_crossingArmTails D E hradius hβ z j
  have hfixed (σ : Phase) : fixedPhaseShellEnergy D hfinite σ j x ≤ 4 * A := by
    unfold fixedPhaseShellEnergy
    rw [integral_normalizedPhaseIncrement_sq_eq_originalBetween]
    exact integral_normalizedIncrementBetween_sq_le_uniform
      (AEActualBandData.dyadicBand D hfinite j)
      (x - phaseAnchor σ) (0 - phaseAnchor σ)
      (hbound (x - phaseAnchor σ)) (hbound (0 - phaseAnchor σ))
  rw [phaseShellEnergy_eq_average]
  have h0 := hfixed 0
  have h1 := hfixed 1
  linarith

/-- Explicit geometric majorant for the omitted phase tail.  This definition
uses the actual crossing-arm exponent rather than introducing a new model. -/
noncomputable def crossingArmPhaseTailBound (β : ℝ) (level : ℕ) : ℝ :=
  (4 * dyadicIncrementSecondFactor β * dyadicIncrementSecondRate β ^ (level + 1)) /
    (1 - dyadicIncrementSecondRate β)

/-- The actual phase-tail bound is quantitative and uniform in the endpoint.
For `10 < β`, its ratio is strictly less than one. -/
theorem phaseTailEnergy_le_crossingArmPhaseTailBound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (level : ℕ) (x : Lattice) :
    phaseTailEnergy D (actualOddFiniteField D E hradius) level x ≤
      crossingArmPhaseTailBound E.beta level := by
  let hfinite := actualOddFiniteField D E hradius
  let F := dyadicIncrementSecondFactor E.beta
  let ρ := dyadicIncrementSecondRate E.beta
  let A := 4 * F * ρ ^ (level + 1)
  have hρ0 : 0 ≤ ρ := dyadicRate_nonneg _
  have hρ1 : ρ < 1 := dyadicRate_lt_one hβ
  have hβ4 : 4 < E.beta := by linarith
  have hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π) := fun z =>
    summable_integral_dyadicIncrement_sq_of_crossingArmTails D E hradius hβ z
  have hf : Summable (fun j => phaseShellEnergy D hfinite (level + 1 + j) x) := by
    have hs := (_root_.summable_nat_add_iff (level + 1)).2
      (summable_phaseShellEnergy D hfinite x hsecond)
    simpa only [Nat.add_comm] using hs
  have hg : Summable (fun j : ℕ => A * ρ ^ j) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left A
  have hpoint (j : ℕ) : phaseShellEnergy D hfinite (level + 1 + j) x ≤ A * ρ ^ j := by
    calc
      phaseShellEnergy D hfinite (level + 1 + j) x ≤
          4 * (F * ρ ^ (level + 1 + j)) :=
        phaseShellEnergy_le_four_mul_geometric_of_crossingArmTails
          D E hradius hβ4 (level + 1 + j) x
      _ = A * ρ ^ j := by
        dsimp [A]
        rw [pow_add]
        ring
  have hsum := hf.tsum_le_tsum hpoint hg
  have hgeom : (∑' j : ℕ, A * ρ ^ j) = A / (1 - ρ) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
  change (∑' j, phaseShellEnergy D hfinite (level + 1 + j) x) ≤ _
  rw [hgeom] at hsum
  exact hsum

/-- Finite-compatible-period retained-atom comparison.  The gradient error is
at most one and the exact large-period zero-atom formula supplies the final
`4 * M / period^2`; neither term is suppressed. -/
theorem cumulativeSpectralEnergy_manuscriptHeightEnergy_abs_le_largePeriod
    {D : StationaryModel} (S : E3PhysicalComponentSignInput D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period) (level : ℕ) (r : ℝ)
    (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsep : (2 : ℝ) ^ level ≤ lInfinityDist ((⌊r⌋, 0) : Lattice) 0)
    (hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π))
    (hperiod : 2 * 2 ^ level ≤ period) :
    |spectralEnergy (n := period) D (cumulativeObservable D hfinite level) -
      manuscriptHeightEnergy (D.π : Measure Environment) r| ≤
        1 + 2 * phaseTailEnergy D hfinite level ((⌊r⌋, 0) : Lattice) +
          4 * ‖cumulativeObservable D hfinite level‖ ^ 2 / (period : ℝ) ^ 2 := by
  let V := cumulativeObservable D hfinite level
  let Z := cumulativeZeroAtom D hfinite period level
  let T := phaseTailEnergy D hfinite level ((⌊r⌋, 0) : Lattice)
  have hs := cumulative_corrected_spectral_sandwich P hfinite level
  have hmass := manuscriptHeightEnergy_eq_four_norm_add_two_phaseTail
    S hfinite r level p hsep hsecond
  have hz0 : 0 ≤ Z := cumulativeZeroAtom_nonneg D hfinite period level
  have ht0 : 0 ≤ T := phaseTailEnergy_nonneg D hfinite level ((⌊r⌋, 0) : Lattice)
  have hz : Z ≤ ‖V‖ ^ 2 / (period : ℝ) ^ 2 :=
    cumulativeZeroAtom_le_norm_sq_div_period_sq S hfinite P level hperiod
  have hz4 : 4 * Z ≤ 4 * ‖V‖ ^ 2 / (period : ℝ) ^ 2 := by
    calc
      4 * Z ≤ 4 * (‖V‖ ^ 2 / (period : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hz (by norm_num)
      _ = 4 * ‖V‖ ^ 2 / (period : ℝ) ^ 2 := by ring
  have hq : 0 ≤ 4 * ‖V‖ ^ 2 / (period : ℝ) ^ 2 := by positivity
  rw [abs_le]
  constructor <;>
    dsimp only [V, Z, T] at hs hmass hz0 ht0 hz hz4 hq ⊢ <;>
    linarith [hs.1, hs.2, hmass, hz0, ht0, hz4, hq]

/-- Uniform finite-period error with an explicit crossing-arm tail constant.
All factors, including the positive finite-period atom, remain visible. -/
theorem cumulativeSpectralEnergy_manuscriptHeightEnergy_abs_le_uniform
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (S : E3PhysicalComponentSignInput D) (hβ : 10 < E.beta)
    {period : ℕ} [NeZero period]
    (P : AugmentedCutoffSpectral.TranslationPeriod D period) (level : ℕ) (r : ℝ)
    (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsep : (2 : ℝ) ^ level ≤ lInfinityDist ((⌊r⌋, 0) : Lattice) 0)
    (hperiod : 2 * 2 ^ level ≤ period) :
    |spectralEnergy (n := period) D
        (cumulativeObservable D (actualOddFiniteField D E hradius) level) -
      manuscriptHeightEnergy (D.π : Measure Environment) r| ≤
        1 + 2 * crossingArmPhaseTailBound E.beta level +
          4 * ‖cumulativeObservable D (actualOddFiniteField D E hradius) level‖ ^ 2 /
            (period : ℝ) ^ 2 := by
  let hfinite := actualOddFiniteField D E hradius
  have hsecond : ∀ z : Lattice, Summable (fun j => ∫ ω,
      dyadicIncrement D hfinite j z ω ^ 2 ∂D.π) := fun z =>
    summable_integral_dyadicIncrement_sq_of_crossingArmTails D E hradius hβ z
  have hmain := cumulativeSpectralEnergy_manuscriptHeightEnergy_abs_le_largePeriod
    S hfinite P level r p hsep hsecond hperiod
  have htail := phaseTailEnergy_le_crossingArmPhaseTailBound
    D E hradius hβ level ((⌊r⌋, 0) : Lattice)
  exact hmain.trans (by linarith)

/-- The explicit tail majorant is nonnegative in the summable regime. -/
theorem crossingArmPhaseTailBound_nonneg {β : ℝ} (hβ : 10 < β) (level : ℕ) :
    0 ≤ crossingArmPhaseTailBound β level := by
  unfold crossingArmPhaseTailBound
  apply div_nonneg
  · exact mul_nonneg
      (mul_nonneg (by norm_num) (dyadicFactor_nonneg β))
      (pow_nonneg (dyadicRate_nonneg β) _)
  · have := dyadicRate_lt_one hβ
    linarith

/-- Along any compatible exact periods tending to infinity on the *same*
actual action, the retained atom becomes arbitrarily small.  No convergence of
the finite Fourier energies and no nonperiodic spectral measure are asserted. -/
theorem eventually_cumulativeSpectralEnergy_manuscriptHeightEnergy_abs_le_uniform
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (S : E3PhysicalComponentSignInput D) (hβ : 10 < E.beta)
    (periods : ℕ → ℕ) [∀ k, NeZero (periods k)]
    (P : ∀ k, AugmentedCutoffSpectral.TranslationPeriod D (periods k))
    (hperiods : Tendsto periods atTop atTop) (level : ℕ) (r : ℝ)
    (p : ComponentFacePath 0 ((⌊r⌋, 0) : Lattice))
    (hsep : (2 : ℝ) ^ level ≤ lInfinityDist ((⌊r⌋, 0) : Lattice) 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      |spectralEnergy (n := periods k) D
          (cumulativeObservable D (actualOddFiniteField D E hradius) level) -
        manuscriptHeightEnergy (D.π : Measure Environment) r| ≤
          1 + 2 * crossingArmPhaseTailBound E.beta level + ε := by
  let hfinite := actualOddFiniteField D E hradius
  let M := ‖cumulativeObservable D hfinite level‖ ^ 2
  have hcast : Tendsto (fun k => (periods k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hperiods
  have hsq : Tendsto (fun k => (periods k : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by norm_num)).comp hcast
  have hzero : Tendsto (fun k => 4 * M / (periods k : ℝ) ^ 2) atTop (𝓝 0) :=
    hsq.const_div_atTop (4 * M)
  have heps : ∀ᶠ k in atTop, 4 * M / (periods k : ℝ) ^ 2 < ε :=
    hzero.eventually (Iio_mem_nhds hε)
  have hlarge : ∀ᶠ k in atTop, 2 * 2 ^ level ≤ periods k :=
    hperiods.eventually (eventually_ge_atTop _)
  filter_upwards [hlarge, heps] with k hk hke
  have hb := cumulativeSpectralEnergy_manuscriptHeightEnergy_abs_le_uniform
    D E hradius S hβ (P k) level r p hsep hk
  dsimp only [hfinite, M] at hke ⊢
  exact hb.trans (by linarith)

end

end SquareIce.Analysis.CumulativeUniformQhcomp
