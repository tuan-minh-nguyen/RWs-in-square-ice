/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ContinuousCorrectedEndpointFourth
import SquareIce.Probability.ContinuousCorrectedNaturalOptionalSampling

/-!
# Fixed-horizon stopped fourth moments of the continuous corrected path

A bounded countable-valued stopping time of the actual corrected natural
filtration is sampled without discarding the unfinished-current correction.
The pointwise fourth-power estimate uses monotonicity of the realized rate-two
clock and one common terminal Poisson majorant.  The resulting uniform
integrability statements are only for the indexed family of such stopping
times at a fixed deterministic horizon; they are not scale-uniform class-DL or
tightness assertions.
-/

open Filter Function MeasurableSpace MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

noncomputable section

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.QuenchedJ1

/-- The exact countable-valued bounded optional-stopping domain used below.
The three fields are deliberately retained rather than asserting optional
sampling for arbitrary stopping times. -/
def CorrectedNaturalCountableStoppingTime
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) : Type :=
  { τ : QuenchedSpace → WithTop ℝ≥0 //
    IsStoppingTime (correctedNaturalFiltration i F ω start) τ ∧
      (∀ z, τ z ≤ (T : WithTop ℝ≥0)) ∧ (Set.range τ).Countable }

/-- One terminal random majorant for every stopped fourth power at horizon `T`.
Its first summand is the fourth power of the actual terminal realized count;
the other two are the bounded-corrector and occupied-drift contributions. -/
noncomputable def continuousCorrectedTerminalFourthMajorant
    (F : BoundedObservable) (T : ℝ≥0) (z : QuenchedSpace) : ℝ :=
  8 * (realizedCount z.1 T : ℝ) ^ 4 +
    64 * (2 * F.bound) ^ 4 +
    64 * ((1 + 8 * F.bound) * (T : ℝ)) ^ 4

private lemma integrable_continuousCorrectedTerminalFourthMajorant
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (T : ℝ≥0) :
    Integrable (continuousCorrectedTerminalFourthMajorant F T)
      (independentQuenchedLaw ω start) := by
  have hN : Integrable (fun z : QuenchedSpace =>
      (realizedCount z.1 T : ℝ) ^ 4) (independentQuenchedLaw ω start) :=
    (integrable_realizedCount_fourth T).comp_fst (skeletonLaw ω start)
  exact (((hN.const_mul 8).add (integrable_const _)).add (integrable_const _))

/-- Realized clock counts at a bounded sampled time are dominated by the one
terminal count.  No stopping-time or finite-range hypothesis is needed for
this pathwise observation. -/
theorem realizedCount_stopped_le_terminal
    {τ : QuenchedSpace → WithTop ℝ≥0} {T : ℝ≥0}
    (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) (z : QuenchedSpace) :
    realizedCount z.1 (τ z).untopA ≤ realizedCount z.1 T :=
  monotone_realizedCount z.1 (WithTop.untopA_le (hτT z))

/-- The literal stopped continuous corrected coordinate, including its
unfinished-current correction, has a fourth power bounded by the common
terminal realized-Poisson/corrector/drift majorant. -/
theorem norm_stoppedValue_realizedContinuousCorrectedProcess_pow_four_le_terminal
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0} {T : ℝ≥0}
    (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0)) (z : QuenchedSpace) :
    ‖stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) τ z‖ ^ 4 ≤
      continuousCorrectedTerminalFourthMajorant F T z := by
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  have ht : (τ z).untopA ≤ T := WithTop.untopA_le (hτT z)
  have hc : realizedCount z.1 (τ z).untopA ≤ realizedCount z.1 T :=
    realizedCount_stopped_le_terminal hτT z
  have hcR : (realizedCount z.1 (τ z).untopA : ℝ) ≤
      (realizedCount z.1 T : ℝ) := by exact_mod_cast hc
  have hc4 : (realizedCount z.1 (τ z).untopA : ℝ) ^ 4 ≤
      (realizedCount z.1 T : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hcR 4
  have htR : (((τ z).untopA : ℝ≥0) : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
  have hF : 0 ≤ F.bound :=
    (norm_nonneg (F.toFun (translate start ω))).trans (F.norm_le _)
  have hdrift : (1 + 8 * F.bound) * (((τ z).untopA : ℝ≥0) : ℝ) ≤
      (1 + 8 * F.bound) * (T : ℝ) :=
    mul_le_mul_of_nonneg_left htR (by linarith)
  have hdrift4 : ((1 + 8 * F.bound) * (((τ z).untopA : ℝ≥0) : ℝ)) ^ 4 ≤
      ((1 + 8 * F.bound) * (T : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) hdrift 4
  change ‖X (τ z).untopA z‖ ^ 4 ≤ _
  calc
    ‖X (τ z).untopA z‖ ^ 4 ≤
        8 * (realizedCount z.1 (τ z).untopA : ℝ) ^ 4 +
          64 * (2 * F.bound) ^ 4 +
          64 * ((1 + 8 * F.bound) * (((τ z).untopA : ℝ≥0) : ℝ)) ^ 4 :=
      norm_continuousCorrectedProcess_pow_four_le i F ω start (τ z).untopA z
    _ ≤ continuousCorrectedTerminalFourthMajorant F T z := by
      unfold continuousCorrectedTerminalFourthMajorant
      nlinarith

/-- Integrability of the stopped fourth power follows from the common
terminal majorant.  Countable range is used only to obtain stopped-value
measurability from the existing natural optional-sampling interface. -/
theorem integrable_stoppedValue_realizedContinuousCorrectedProcess_fourth
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0))
    (hτcount : (Set.range τ).Countable) :
    Integrable (fun z => ‖stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) τ z‖ ^ 4) (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  have hmeas0 : AEStronglyMeasurable (stoppedValue X τ) P :=
    (memLp_stoppedValue_realizedContinuousCorrectedProcess_two
      i F ω start hτ hτT hτcount).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun z => ‖stoppedValue X τ z‖ ^ 4) P :=
    (continuous_norm.pow 4).comp_aestronglyMeasurable hmeas0
  apply (integrable_continuousCorrectedTerminalFourthMajorant F ω start T).mono' hmeas
  filter_upwards with z
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_stoppedValue_realizedContinuousCorrectedProcess_pow_four_le_terminal
    i F ω start hτT z

private lemma integral_continuousCorrectedTerminalFourthMajorant
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (T : ℝ≥0) :
    (∫ z, continuousCorrectedTerminalFourthMajorant F T z
      ∂independentQuenchedLaw ω start) =
      8 * ((2 * (T : ℝ)) ^ 4 + 6 * (2 * (T : ℝ)) ^ 3 +
        7 * (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ)) +
      64 * (2 * F.bound) ^ 4 +
      64 * ((1 + 8 * F.bound) * (T : ℝ)) ^ 4 := by
  let P := independentQuenchedLaw ω start
  have hN : Integrable (fun z : QuenchedSpace =>
      (realizedCount z.1 T : ℝ) ^ 4) P :=
    (integrable_realizedCount_fourth T).comp_fst (skeletonLaw ω start)
  have hNint : (∫ z : QuenchedSpace, (realizedCount z.1 T : ℝ) ^ 4 ∂P) =
      (2 * (T : ℝ)) ^ 4 + 6 * (2 * (T : ℝ)) ^ 3 +
        7 * (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ) := by
    change (∫ z : QuenchedSpace, (realizedCount z.1 T : ℝ) ^ 4
      ∂independentQuenchedLaw ω start) = _
    rw [independentQuenchedLaw, integral_prod _ hN]
    simpa only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul] using
      (integral_realizedCount_fourth T)
  unfold continuousCorrectedTerminalFourthMajorant
  calc
    (∫ z, (8 * (realizedCount z.1 T : ℝ) ^ 4 +
        64 * (2 * F.bound) ^ 4 +
        64 * ((1 + 8 * F.bound) * (T : ℝ)) ^ 4) ∂P) =
        (∫ z : QuenchedSpace, (8 * (realizedCount z.1 T : ℝ) ^ 4 +
          64 * (2 * F.bound) ^ 4) ∂P) +
        ∫ _z : QuenchedSpace, 64 * ((1 + 8 * F.bound) * (T : ℝ)) ^ 4 ∂P :=
      integral_add ((hN.const_mul 8).add (integrable_const _)) (integrable_const _)
    _ = 8 * (∫ z : QuenchedSpace, (realizedCount z.1 T : ℝ) ^ 4 ∂P) +
        (64 * (2 * F.bound) ^ 4 +
          64 * ((1 + 8 * F.bound) * (T : ℝ)) ^ 4) := by
      rw [integral_add (hN.const_mul 8) (integrable_const _), integral_const_mul,
        integral_const, integral_const]
      simp only [probReal_univ, smul_eq_mul]
      ring
    _ = _ := by rw [hNint]; ring

/-- Fixed-horizon fourth-moment budget at a genuine bounded countable-valued
natural stopping time.  The right side is the existing deterministic-time
rate-two Poisson polynomial at `T`, not a polynomial selected using `τ`. -/
theorem integral_stoppedValue_realizedContinuousCorrectedProcess_fourth_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (correctedNaturalFiltration i F ω start) τ)
    {T : ℝ≥0} (hτT : ∀ z, τ z ≤ (T : WithTop ℝ≥0))
    (hτcount : (Set.range τ).Countable) :
    (∫ z, ‖stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) τ z‖ ^ 4 ∂independentQuenchedLaw ω start) ≤
      8 * ((2 * (T : ℝ)) ^ 4 + 6 * (2 * (T : ℝ)) ^ 3 +
        7 * (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ)) +
      64 * (2 * F.bound) ^ 4 +
      64 * ((1 + 8 * F.bound) * (T : ℝ)) ^ 4 := by
  let P := independentQuenchedLaw ω start
  calc
    (∫ z, ‖stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
      continuousCorrectedProcess (realizedJumpClock z.1)
        i F ω start z.2 (t : ℝ)) τ z‖ ^ 4 ∂P) ≤
        ∫ z, continuousCorrectedTerminalFourthMajorant F T z ∂P :=
      integral_mono
        (integrable_stoppedValue_realizedContinuousCorrectedProcess_fourth
          i F ω start hτ hτT hτcount)
        (integrable_continuousCorrectedTerminalFourthMajorant F ω start T)
        (norm_stoppedValue_realizedContinuousCorrectedProcess_pow_four_le_terminal
          i F ω start hτT)
    _ = _ := integral_continuousCorrectedTerminalFourthMajorant F ω start T

private lemma uniformIntegrable_real_of_integrable_norm_bound
    {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ι → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ j, AEStronglyMeasurable (f j) μ) (hg : Integrable g μ)
    (hfg : ∀ j x, ‖f j x‖ ≤ g x) : UniformIntegrable f 1 μ := by
  have hg1 : MemLp g 1 μ := memLp_one_iff_integrable.mpr hg
  have hu : UnifIntegrable (fun _ : ι => g) 1 μ :=
    unifIntegrable_const le_rfl ENNReal.one_ne_top hg1
  refine ⟨hf, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hδbound⟩ := hu hε
    refine ⟨δ, hδ, fun j s hs hμs => ?_⟩
    calc
      eLpNorm (s.indicator (f j)) 1 μ ≤ eLpNorm (s.indicator g) 1 μ := by
        apply eLpNorm_mono
        intro x
        rw [norm_indicator_eq_indicator_norm, norm_indicator_eq_indicator_norm]
        by_cases hx : x ∈ s
        · simp only [Set.indicator_of_mem hx]
          rw [Real.norm_of_nonneg ((norm_nonneg (f j x)).trans (hfg j x))]
          exact hfg j x
        · simp only [Set.indicator_of_notMem hx, le_refl]
      _ ≤ ENNReal.ofReal ε := hδbound j s hs hμs
  · refine ⟨(eLpNorm g 1 μ).toNNReal, fun j => ?_⟩
    calc
      eLpNorm (f j) 1 μ ≤ eLpNorm g 1 μ := by
        apply eLpNorm_mono
        intro x
        rw [Real.norm_of_nonneg ((norm_nonneg (f j x)).trans (hfg j x))]
        exact hfg j x
      _ = (eLpNorm g 1 μ).toNNReal := (ENNReal.coe_toNNReal hg1.2.ne).symm

/-- The family of stopped fourth powers indexed by the *explicit* bounded
countable-valued natural stopping-time domain is uniformly integrable in
L¹.  The single integrable terminal majorant supplies every tail bound. -/
theorem uniformIntegrable_stoppedValue_realizedContinuousCorrectedProcess_fourth
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) :
    UniformIntegrable
      (fun (τ : CorrectedNaturalCountableStoppingTime i F ω start T)
        (z : QuenchedSpace) =>
        ‖stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
          continuousCorrectedProcess (realizedJumpClock z.1)
            i F ω start z.2 (t : ℝ)) τ.1 z‖ ^ 4)
      1 (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let f : CorrectedNaturalCountableStoppingTime i F ω start T → QuenchedSpace → ℝ :=
    fun τ z => ‖stoppedValue X τ.1 z‖ ^ 4
  change UniformIntegrable f 1 P
  refine uniformIntegrable_real_of_integrable_norm_bound f
    (continuousCorrectedTerminalFourthMajorant F T) ?_
    (integrable_continuousCorrectedTerminalFourthMajorant F ω start T) ?_
  · intro τ
    have h := integrable_stoppedValue_realizedContinuousCorrectedProcess_fourth
      (τ := τ.1) i F ω start τ.2.1 τ.2.2.1 τ.2.2.2
    simpa only [f, X, P] using h.aestronglyMeasurable
  · intro τ z
    change ‖‖stoppedValue X τ.1 z‖ ^ 4‖ ≤
      continuousCorrectedTerminalFourthMajorant F T z
    rw [Real.norm_of_nonneg (by positivity)]
    simpa only [X] using
      (norm_stoppedValue_realizedContinuousCorrectedProcess_pow_four_le_terminal
        (τ := τ.1) (T := T) i F ω start τ.2.2.1 z)

/-- In particular, the stopped squared corrected coordinates are L¹-uniformly
integrable on the same explicit optional-stopping domain.  This is the
classical square-UI consequence of the fixed-horizon fourth budget; no
assertion about all real-valued stopping times or scale-uniform class DL is
made. -/
theorem uniformIntegrable_stoppedValue_realizedContinuousCorrectedProcess_sq
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) :
    UniformIntegrable
      (fun (τ : CorrectedNaturalCountableStoppingTime i F ω start T)
        (z : QuenchedSpace) => Complex.normSq
          (stoppedValue (fun (t : ℝ≥0) (z : QuenchedSpace) =>
            continuousCorrectedProcess (realizedJumpClock z.1)
              i F ω start z.2 (t : ℝ)) τ.1 z))
      1 (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let X : ℝ≥0 → QuenchedSpace → ℂ := fun t z =>
    continuousCorrectedProcess (realizedJumpClock z.1) i F ω start z.2 (t : ℝ)
  let f : CorrectedNaturalCountableStoppingTime i F ω start T → QuenchedSpace → ℝ :=
    fun τ z => Complex.normSq (stoppedValue X τ.1 z)
  change UniformIntegrable f 1 P
  refine uniformIntegrable_real_of_integrable_norm_bound f
    (fun z => 1 + continuousCorrectedTerminalFourthMajorant F T z) ?_
    ((integrable_const 1).add
      (integrable_continuousCorrectedTerminalFourthMajorant F ω start T)) ?_
  · intro τ
    have h := (memLp_stoppedValue_realizedContinuousCorrectedProcess_two
      (τ := τ.1) i F ω start τ.2.1 τ.2.2.1 τ.2.2.2).integrable_norm_pow (by norm_num)
    simpa only [f, X, P, Complex.normSq_eq_norm_sq] using h.aestronglyMeasurable
  · intro τ z
    change ‖Complex.normSq (stoppedValue X τ.1 z)‖ ≤
      1 + continuousCorrectedTerminalFourthMajorant F T z
    rw [Real.norm_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
    have hsquare : ‖stoppedValue X τ.1 z‖ ^ 2 ≤
        1 + ‖stoppedValue X τ.1 z‖ ^ 4 := by
      nlinarith [sq_nonneg (‖stoppedValue X τ.1 z‖ ^ 2 - 1)]
    refine hsquare.trans (add_le_add (le_refl 1) ?_)
    simpa only [X] using
      (norm_stoppedValue_realizedContinuousCorrectedProcess_pow_four_le_terminal
        (τ := τ.1) (T := T) i F ω start τ.2.2.1 z)

end
end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
